// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parser for `rust_jni_exports.json` (`schema_version == 1`) and out-of-TCB
//! Rust source extractor for panic-strategy-aware JNI exports.

use serde_json::Value;

use crate::{
    cpp_bundle::{
        as_obj, opt_bool, opt_field, opt_str, parse_jni_lookup, parse_jni_registration, req_arr,
        req_str, req_u64, CppJniLookup, CppJniRegistration, JniLookupKind,
    },
    report::ParseError,
    rust_desc::{parse_panic_analysis, PanicAnalysis, PanicGuardKind, PanicStrategy, RustAbi},
};

/// JNI environment parameter 0 representation on a Rust JNI export.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RustJniEnvKind {
    /// Safe `jni::JNIEnv` wrapper.
    JniEnv,
    /// `jni::EnvUnowned` wrapper (`jni` v0.22+).
    EnvUnowned,
    /// Raw `*mut jni_sys::JNIEnv` pointer.
    RawJniEnvPtr,
    /// Unrecognized parameter 0 type (fails closed).
    Other(String),
}

impl RustJniEnvKind {
    pub fn parse(s: &str) -> Self {
        let trimmed = s.trim();
        if trimmed == "jni_env" {
            return Self::JniEnv;
        }
        if trimmed == "env_unowned" {
            return Self::EnvUnowned;
        }
        if trimmed == "raw_jni_env_ptr" {
            return Self::RawJniEnvPtr;
        }
        // Raw pointer form: strictly `*mut <path>::JNIEnv` (never `*const`,
        // never `&mut`, and never by-value `jni::sys::JNIEnv`).
        if let Some(rest) = strip_raw_mut_ptr_prefix(trimmed) {
            if let Some(parsed) = parse_strict_path_type(rest) {
                let is_safe_jni_wrapper_path = parsed.segments.len() > 1
                    && parsed.segments.contains(&"jni")
                    && !parsed.segments.contains(&"sys")
                    && !parsed.segments.contains(&"jni_sys");
                if parsed.last_segment() == "JNIEnv"
                    && parsed.generic_args.is_empty()
                    && !is_safe_jni_wrapper_path
                {
                    return Self::RawJniEnvPtr;
                }
            }
            return Self::Other(trimmed.to_owned());
        }
        let Some(parsed) = parse_strict_path_type(trimmed) else {
            return Self::Other(trimmed.to_owned());
        };
        // Reject raw `jni::sys::JNIEnv` / `jni_sys::JNIEnv` passed by value
        // without `*mut ` indirection.
        let is_raw_sys_path = parsed.segments.iter().any(|seg| *seg == "sys" || *seg == "jni_sys");
        match parsed.last_segment() {
            "JNIEnv" if !is_raw_sys_path => Self::JniEnv,
            "EnvUnowned" if !is_raw_sys_path => Self::EnvUnowned,
            _ => Self::Other(trimmed.to_owned()),
        }
    }

    pub fn is_valid(&self) -> bool {
        !matches!(self, Self::Other(_))
    }
}

/// JNI receiver parameter 1 representation (`jclass` vs `jobject`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RustJniReceiver {
    /// Static native method receiver (`JClass` / `jni_sys::jclass`).
    JClass,
    /// Instance native method receiver (`JObject` / `jni_sys::jobject`).
    JObject,
    /// Unrecognized receiver type (fails closed).
    Other(String),
}

impl RustJniReceiver {
    pub fn parse(s: &str) -> Self {
        let trimmed = s.trim();
        let Some(parsed) = parse_strict_path_type(trimmed) else {
            return Self::Other(trimmed.to_owned());
        };
        match parsed.last_segment() {
            "JClass" | "jclass" => Self::JClass,
            "JObject" | "jobject" => Self::JObject,
            _ => Self::Other(trimmed.to_owned()),
        }
    }

    pub fn as_str(&self) -> &str {
        match self {
            Self::JClass => "jclass",
            Self::JObject => "jobject",
            Self::Other(s) => s.as_str(),
        }
    }
}

/// Rust-side JNI scalar, reference, or array type on a native export.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RustJniType {
    Void,
    /// Unconditionally safe 8-bit unsigned integer (`u8`) for JNI `Z`.
    U8,
    /// `jboolean` type alias (`u8` in `jni-sys <= 0.3`, `bool` in
    /// `jni-sys >= 0.4`); accepted only when `jboolean_is_u8 == Some(true)`.
    JBoolean,
    /// Incorrect Rust `bool` (`{0, 1}` validity; UB if JVM passes non-0/1).
    RustBool,
    JByte,
    JChar,
    JShort,
    JInt,
    JLong,
    JFloat,
    JDouble,
    JObject,
    JClass,
    JString,
    JThrowable,
    JBooleanArray,
    JByteArray,
    JCharArray,
    JShortArray,
    JIntArray,
    JLongArray,
    JFloatArray,
    JDoubleArray,
    JObjectArray,
    Other(String),
}

impl RustJniType {
    pub fn parse(s: &str) -> Self {
        let trimmed = s.trim();
        if trimmed.is_empty() || trimmed == "()" || trimmed == "void" {
            return Self::Void;
        }
        let Some(parsed) = parse_strict_path_type(trimmed) else {
            return Self::Other(trimmed.to_owned());
        };
        let last = parsed.last_segment();
        if last == "JPrimitiveArray" {
            return parse_primitive_array_elem(&parsed.generic_args, trimmed);
        }
        match last {
            "void" => Self::Void,
            "u8" => Self::U8,
            "jboolean" => Self::JBoolean,
            "bool" => Self::RustBool,
            "jbyte" | "i8" => Self::JByte,
            "jchar" | "u16" => Self::JChar,
            "jshort" | "i16" => Self::JShort,
            "jint" | "i32" => Self::JInt,
            "jlong" | "i64" => Self::JLong,
            "jfloat" | "f32" => Self::JFloat,
            "jdouble" | "f64" => Self::JDouble,
            "JObject" | "jobject" => Self::JObject,
            "JClass" | "jclass" => Self::JClass,
            "JString" | "jstring" => Self::JString,
            "JThrowable" | "jthrowable" => Self::JThrowable,
            "JBooleanArray" | "jbooleanArray" => Self::JBooleanArray,
            "JByteArray" | "jbyteArray" => Self::JByteArray,
            "JCharArray" | "jcharArray" => Self::JCharArray,
            "JShortArray" | "jshortArray" => Self::JShortArray,
            "JIntArray" | "jintArray" => Self::JIntArray,
            "JLongArray" | "jlongArray" => Self::JLongArray,
            "JFloatArray" | "jfloatArray" => Self::JFloatArray,
            "JDoubleArray" | "jdoubleArray" => Self::JDoubleArray,
            "JObjectArray" | "jobjectArray" => Self::JObjectArray,
            _ => Self::Other(trimmed.to_owned()),
        }
    }

    pub fn display_name(&self) -> &str {
        match self {
            Self::Void => "void",
            Self::U8 => "u8",
            Self::JBoolean => "jboolean",
            Self::RustBool => "bool",
            Self::JByte => "jbyte",
            Self::JChar => "jchar",
            Self::JShort => "jshort",
            Self::JInt => "jint",
            Self::JLong => "jlong",
            Self::JFloat => "jfloat",
            Self::JDouble => "jdouble",
            Self::JObject => "jobject",
            Self::JClass => "jclass",
            Self::JString => "jstring",
            Self::JThrowable => "jthrowable",
            Self::JBooleanArray => "jbooleanArray",
            Self::JByteArray => "jbyteArray",
            Self::JCharArray => "jcharArray",
            Self::JShortArray => "jshortArray",
            Self::JIntArray => "jintArray",
            Self::JLongArray => "jlongArray",
            Self::JFloatArray => "jfloatArray",
            Self::JDoubleArray => "jdoubleArray",
            Self::JObjectArray => "jobjectArray",
            Self::Other(s) => s.as_str(),
        }
    }
}

fn parse_primitive_array_elem(generic_args: &[String], full_raw: &str) -> RustJniType {
    // Extract non-lifetime type arguments from `JPrimitiveArray<'local, T>`.
    let type_args: Vec<&str> =
        generic_args.iter().map(String::as_str).filter(|a| !a.starts_with('\'')).collect();
    let [elem] = type_args.as_slice() else {
        return RustJniType::Other(full_raw.to_owned());
    };
    let Some(parsed) = parse_strict_path_type(elem) else {
        return RustJniType::Other(full_raw.to_owned());
    };
    if !parsed.generic_args.is_empty() {
        return RustJniType::Other(full_raw.to_owned());
    }
    match parsed.last_segment() {
        "jboolean" | "u8" => RustJniType::JBooleanArray,
        "jbyte" | "i8" => RustJniType::JByteArray,
        "jchar" | "u16" => RustJniType::JCharArray,
        "jshort" | "i16" => RustJniType::JShortArray,
        "jint" | "i32" => RustJniType::JIntArray,
        "jlong" | "i64" => RustJniType::JLongArray,
        "jfloat" | "f32" => RustJniType::JFloatArray,
        "jdouble" | "f64" => RustJniType::JDoubleArray,
        _ => RustJniType::Other(full_raw.to_owned()),
    }
}

/// One Java-visible parameter (index >= 2 in the C/Rust JNI signature) on a
/// Rust JNI export.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RustJniParam {
    pub name: String,
    pub ty: RustJniType,
}

/// One exported Rust JNI entry point in `rust_jni_exports.json`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RustJniExport {
    pub rust_name: String,
    pub export_symbol: String,
    pub abi: RustAbi,
    pub env_param: RustJniEnvKind,
    pub receiver_param: RustJniReceiver,
    pub params: Vec<RustJniParam>,
    pub return_ty: RustJniType,
    pub panic_analysis: PanicAnalysis,
    pub lookups: Vec<CppJniLookup>,
}

/// Top-level `rust_jni_exports.json` (`schema_version == 1`) document.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RustJniExports {
    pub target_triple: String,
    pub panic_strategy: PanicStrategy,
    /// Optional attestation that `jni_sys::jboolean` is `u8` (true only for
    /// `jni-sys <= 0.3`; in `jni-sys >= 0.4`, `pub type jboolean = bool`).
    /// When `None` or `Some(false)`, `jboolean` spellings fail closed with
    /// `BoolU8Conflation` while `u8` remains unconditionally accepted.
    pub jboolean_is_u8: Option<bool>,
    pub exports: Vec<RustJniExport>,
    /// Optional Rust-side dynamic registrations (`register_native_methods`),
    /// either declared in `rust_jni_exports.json` or detected fail-closed from
    /// `--rust-jni-src` source extraction.
    pub registrations: Vec<CppJniRegistration>,
}

/// Parses a `rust_jni_exports.json` (`schema_version == 1`) string strictly.
pub fn parse_rust_jni_exports_json(text: &str) -> Result<RustJniExports, ParseError> {
    let value: Value = serde_json::from_str(text).map_err(|e| ParseError::Json(e.to_string()))?;
    let root = as_obj(&value, "rust_jni_exports")?;
    let version = req_u64(root, "schema_version", "rust_jni_exports")?;
    if version != 1 {
        return Err(ParseError::Schema(format!(
            "unsupported rust_jni_exports schema_version {version} (expected 1)"
        )));
    }
    let target_triple = req_str(root, "target_triple", "rust_jni_exports")?;
    let ps_str = req_str(root, "panic_strategy", "rust_jni_exports")?;
    let panic_strategy = PanicStrategy::parse(&ps_str).ok_or_else(|| {
        ParseError::Schema(format!(
            "rust_jni_exports: unknown panic_strategy `{ps_str}` \
             (expected `unwind`, `abort`, or `immediate-abort`)"
        ))
    })?;
    let jboolean_is_u8 = opt_bool(root, "jboolean_is_u8", "rust_jni_exports")?;

    let mut exports = Vec::new();
    for item in req_arr(root, "exports", "rust_jni_exports")? {
        exports.push(parse_rust_jni_export(item)?);
    }

    let mut registrations = Vec::new();
    if let Some(rv) = opt_field(root, "registrations") {
        let arr = rv.as_array().ok_or_else(|| {
            ParseError::Schema(
                "rust_jni_exports: field `registrations` must be an array".to_owned(),
            )
        })?;
        for r in arr {
            registrations.push(parse_jni_registration(r)?);
        }
    }

    Ok(RustJniExports { target_triple, panic_strategy, jboolean_is_u8, exports, registrations })
}

fn parse_rust_jni_export(v: &Value) -> Result<RustJniExport, ParseError> {
    let o = as_obj(v, "rust_jni_export")?;
    let rust_name = req_str(o, "rust_name", "rust_jni_export")?;
    let ctx = format!("rust_jni_export `{rust_name}`");
    let export_symbol = opt_str(o, "export_symbol", &ctx)?.unwrap_or_else(|| rust_name.clone());
    let abi_str = req_str(o, "abi", &ctx)?;
    let abi = RustAbi::parse(&abi_str);
    let env_str = req_str(o, "env_param", &ctx)?;
    let env_param = RustJniEnvKind::parse(&env_str);
    let recv_str = req_str(o, "receiver_param", &ctx)?;
    let receiver_param = RustJniReceiver::parse(&recv_str);

    let mut params = Vec::new();
    for p in req_arr(o, "params", &ctx)? {
        let po = as_obj(p, &ctx)?;
        let name = req_str(po, "name", &ctx)?;
        let ty_str = req_str(po, "ty", &ctx)?;
        params.push(RustJniParam { name, ty: RustJniType::parse(&ty_str) });
    }
    let ret_str = req_str(o, "return_ty", &ctx)?;
    let return_ty = RustJniType::parse(&ret_str);

    let panic_analysis = match opt_field(o, "panic_analysis") {
        Some(pv) => parse_panic_analysis(pv, &format!("{ctx}.panic_analysis"))?,
        None => PanicAnalysis {
            guard: PanicGuardKind::None,
            has_fallible_outside_guard: None,
            has_reachable_panic: None,
            panic_sites: Vec::new(),
        },
    };

    let mut lookups = Vec::new();
    if let Some(lv) = opt_field(o, "lookups") {
        let arr = lv
            .as_array()
            .ok_or_else(|| ParseError::Schema(format!("{ctx}: `lookups` must be an array")))?;
        for l in arr {
            lookups.push(parse_jni_lookup(l, &format!("{ctx}.lookups"))?);
        }
    }

    Ok(RustJniExport {
        rust_name,
        export_symbol,
        abi,
        env_param,
        receiver_param,
        params,
        return_ty,
        panic_analysis,
        lookups,
    })
}

/// Strictly parsed Rust path-qualified type (`[::]seg1::seg2[<arg1, arg2>]`),
/// rejecting references (`&T`/`&mut T`), raw pointers (`*const`/`*mut`),
/// function pointers (`fn(...)`), tuples, arrays, and trailing tokens.
struct StrictPathType<'a> {
    segments: Vec<&'a str>,
    generic_args: Vec<String>,
}

impl<'a> StrictPathType<'a> {
    fn last_segment(&self) -> &'a str {
        self.segments.last().copied().unwrap_or("")
    }
}

fn strip_raw_mut_ptr_prefix(s: &str) -> Option<&str> {
    let rest = s.trim().strip_prefix('*')?.trim_start();
    let rest = rest.strip_prefix("mut")?;
    if rest.starts_with("::") {
        return Some(rest);
    }
    let first = rest.chars().next()?;
    if first.is_whitespace() {
        Some(rest.trim_start())
    } else {
        None
    }
}

fn is_valid_rust_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn parse_strict_path_type(raw: &str) -> Option<StrictPathType<'_>> {
    let s = raw.trim();
    if s.is_empty() {
        return None;
    }
    let s = s.strip_prefix("::").unwrap_or(s);
    let (path_part, generic_args) = match s.find('<') {
        None => (s, Vec::new()),
        Some(lt_idx) => {
            if !s.ends_with('>') {
                return None;
            }
            let inner = &s[lt_idx + 1..s.len() - 1];
            let args = split_generic_args(inner)?;
            (&s[..lt_idx], args)
        }
    };
    let path_part = path_part.trim();
    if path_part.is_empty() {
        return None;
    }
    let mut segments = Vec::new();
    for seg in path_part.split("::") {
        let seg = seg.trim();
        if !is_valid_rust_ident(seg) {
            return None;
        }
        segments.push(seg);
    }
    if segments.is_empty() {
        return None;
    }
    Some(StrictPathType { segments, generic_args })
}

fn split_generic_args(inner: &str) -> Option<Vec<String>> {
    let mut args = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in inner.char_indices() {
        match ch {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => {
                depth = depth.checked_sub(1)?;
            }
            ',' if depth == 0 => {
                let piece = inner[start..idx].trim();
                if !piece.is_empty() {
                    args.push(piece.to_owned());
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    if depth != 0 {
        return None;
    }
    let tail = inner[start..].trim();
    if !tail.is_empty() {
        args.push(tail.to_owned());
    }
    Some(args)
}

// ---------------------------------------------------------------------------
// Out-of-TCB Rust source extractor (for `#[no_mangle]` / `#[jni_mangle]`
// `extern "system"|"C"` JNI exports without running `rustc-capture`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Str(String),
    Lit(String),
    Punct(String),
}

fn lex_rust(src: &str) -> Result<Vec<Tok>, ParseError> {
    let mut toks = Vec::new();
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut i = 0;
    while i < n {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Line comment.
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'/' {
            i += 2;
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment.
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'*' {
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if bytes[i] == b'/' && i + 1 < n && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && i + 1 < n && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Raw string literal `r#*"..."#*`, `br#*"..."#*`, or `cr#*"..."#*`.
        let r_start = if (b == b'b' || b == b'c') && i + 1 < n && bytes[i + 1] == b'r' {
            Some(i + 1)
        } else if b == b'r' {
            Some(i)
        } else {
            None
        };
        if let Some(rpos) = r_start {
            let mut p = rpos + 1;
            let mut hashes = 0usize;
            while p < n && bytes[p] == b'#' {
                hashes += 1;
                p += 1;
            }
            if p < n && bytes[p] == b'"' {
                let start = p + 1;
                let mut cur = start;
                let mut found = None;
                while cur < n {
                    if bytes[cur] == b'"' {
                        let mut h = 0usize;
                        while h < hashes && cur + 1 + h < n && bytes[cur + 1 + h] == b'#' {
                            h += 1;
                        }
                        if h == hashes {
                            found = Some(cur);
                            break;
                        }
                    }
                    cur += 1;
                }
                if let Some(end) = found {
                    toks.push(Tok::Str(src[start..end].to_owned()));
                    i = end + 1 + hashes;
                    continue;
                }
                return Err(ParseError::Schema(
                    "unterminated raw string literal in Rust source".to_owned(),
                ));
            }
        }
        // Byte/C string literal `b"..."` / `c"..."`.
        if (b == b'b' || b == b'c') && i + 1 < n && bytes[i + 1] == b'"' {
            let is_c_str = b == b'c';
            i += 2;
            let (s, next) = read_quoted_string(src, i, true, is_c_str)?;
            toks.push(Tok::Str(s));
            i = next;
            continue;
        }
        // Quoted string literal `"..."`.
        if b == b'"' {
            i += 1;
            let (s, next) = read_quoted_string(src, i, false, true)?;
            toks.push(Tok::Str(s));
            i = next;
            continue;
        }
        // Byte char literal `b'...'`.
        if b == b'b' && i + 1 < n && bytes[i + 1] == b'\'' {
            let start = i;
            i = skip_char_literal(src, i + 1);
            toks.push(Tok::Lit(src[start..i].to_owned()));
            continue;
        }
        // Lifetime `'a` or UTF-8 char literal `'é'` / `'\n'` / `'\u{00e9}'`.
        if b == b'\'' {
            if let Some(next) = try_skip_char_literal(src, i) {
                toks.push(Tok::Lit(src[i..next].to_owned()));
                i = next;
                continue;
            }
            i += 1;
            let start = i;
            while i < n {
                let ch = src[i..].chars().next().unwrap();
                if ch.is_alphanumeric() || ch == '_' {
                    i += ch.len_utf8();
                } else {
                    break;
                }
            }
            toks.push(Tok::Punct(format!("'{}", &src[start..i])));
            continue;
        }
        // Numeric literal (integer, radix, float incl. trailing-dot `1.`,
        // exponent, and optional type suffix).
        if b.is_ascii_digit() {
            let start = i;
            if b == b'0'
                && i + 1 < n
                && matches!(bytes[i + 1], b'x' | b'X' | b'b' | b'B' | b'o' | b'O')
            {
                i += 2;
                while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
            } else {
                while i < n && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                }
                if i < n && bytes[i] == b'.' {
                    let next = bytes.get(i + 1).copied();
                    let is_range = next == Some(b'.');
                    let is_method_or_ident =
                        next.is_some_and(|c| c.is_ascii_alphabetic() || c == b'_');
                    if !is_range && !is_method_or_ident {
                        i += 1;
                        while i < n && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                            i += 1;
                        }
                    }
                }
                if i < n && matches!(bytes[i], b'e' | b'E') {
                    let mut k = i + 1;
                    if k < n && matches!(bytes[k], b'+' | b'-') {
                        k += 1;
                    }
                    if k < n && bytes[k].is_ascii_digit() {
                        i = k + 1;
                        while i < n && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                            i += 1;
                        }
                    }
                }
                if i < n && (bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
                    while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                        i += 1;
                    }
                }
            }
            toks.push(Tok::Lit(src[start..i].to_owned()));
            continue;
        }
        // Raw identifier `r#ident`: preserve the `r#` prefix so raw
        // identifiers never collide with Rust keyword checks (`r#in[i]`,
        // `r#if && ...`, `let r#return = ...`, `r#mut: T`).
        if b == b'r' && i + 1 < n && bytes[i + 1] == b'#' {
            let mut j = i + 2;
            while j < n {
                let ch = src[j..].chars().next().unwrap();
                if ch.is_alphanumeric() || ch == '_' {
                    j += ch.len_utf8();
                } else {
                    break;
                }
            }
            if j > i + 2 {
                toks.push(Tok::Ident(src[i..j].to_owned()));
                i = j;
                continue;
            }
        }
        // UTF-8 safe identifier.
        let ch = src[i..].chars().next().unwrap();
        if ch.is_alphabetic() || ch == '_' {
            let start = i;
            i += ch.len_utf8();
            while i < n {
                let c = src[i..].chars().next().unwrap();
                if c.is_alphanumeric() || c == '_' {
                    i += c.len_utf8();
                } else {
                    break;
                }
            }
            toks.push(Tok::Ident(src[start..i].to_owned()));
            continue;
        }
        // Multi-character ASCII punctuation checked on bytes (never slices
        // mid-UTF-8).
        if b == b':' && i + 1 < n && bytes[i + 1] == b':' {
            toks.push(Tok::Punct("::".to_owned()));
            i += 2;
            continue;
        }
        if b == b'-' && i + 1 < n && bytes[i + 1] == b'>' {
            toks.push(Tok::Punct("->".to_owned()));
            i += 2;
            continue;
        }
        if b == b'!' && i + 1 < n && bytes[i + 1] == b'=' {
            toks.push(Tok::Punct("!=".to_owned()));
            i += 2;
            continue;
        }
        toks.push(Tok::Punct(ch.to_string()));
        i += ch.len_utf8();
    }
    Ok(toks)
}

fn read_quoted_string(
    src: &str,
    mut i: usize,
    allow_high_hex: bool,
    allow_unicode_escape: bool,
) -> Result<(String, usize), ParseError> {
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut s = String::new();
    while i < n && bytes[i] != b'"' {
        if bytes[i] == b'\\' {
            if i + 1 >= n {
                return Err(ParseError::Schema(
                    "unterminated escape in Rust string literal".to_owned(),
                ));
            }
            i += 1;
            match bytes[i] {
                b'n' => {
                    s.push('\n');
                    i += 1;
                }
                b'r' => {
                    s.push('\r');
                    i += 1;
                }
                b't' => {
                    s.push('\t');
                    i += 1;
                }
                b'\\' => {
                    s.push('\\');
                    i += 1;
                }
                b'"' => {
                    s.push('"');
                    i += 1;
                }
                b'\'' => {
                    s.push('\'');
                    i += 1;
                }
                b'0' => {
                    s.push('\0');
                    i += 1;
                }
                b'\n' | b'\r' => {
                    // Rust string line continuation: `\` + newline + leading
                    // whitespace.
                    if bytes[i] == b'\r' && i + 1 < n && bytes[i + 1] == b'\n' {
                        i += 2;
                    } else if bytes[i] == b'\n' {
                        i += 1;
                    } else {
                        return Err(ParseError::Schema(
                            "bare `\\r` after `\\` in Rust string literal".to_owned(),
                        ));
                    }
                    while i < n && matches!(bytes[i], b' ' | b'\t' | b'\n' | b'\r') {
                        i += 1;
                    }
                }
                b'x' => {
                    if i + 2 >= n {
                        return Err(ParseError::Schema(
                            "truncated `\\x` escape in Rust string literal".to_owned(),
                        ));
                    }
                    let hex = src.get(i + 1..i + 3).ok_or_else(|| {
                        ParseError::Schema("invalid `\\x` escape in Rust string literal".to_owned())
                    })?;
                    let val = u8::from_str_radix(hex, 16).map_err(|_| {
                        ParseError::Schema(format!(
                            "invalid `\\x{hex}` escape in Rust string literal"
                        ))
                    })?;
                    if !allow_high_hex && val > 0x7f {
                        return Err(ParseError::Schema(format!(
                            "out-of-range `\\x{hex}` escape in Rust UTF-8 string literal"
                        )));
                    }
                    s.push(char::from(val));
                    i += 3;
                }
                b'u' if allow_unicode_escape => {
                    if i + 1 >= n || bytes[i + 1] != b'{' {
                        return Err(ParseError::Schema(
                            "expected `{` after `\\u` in Rust string literal".to_owned(),
                        ));
                    }
                    let mut j = i + 2;
                    let mut hex = String::new();
                    let mut first = true;
                    while j < n && bytes[j] != b'}' {
                        if bytes[j] == b'_' {
                            if first {
                                return Err(ParseError::Schema(
                                    "leading `_` in `\\u{...}` escape".to_owned(),
                                ));
                            }
                            j += 1;
                            continue;
                        }
                        if !bytes[j].is_ascii_hexdigit() {
                            return Err(ParseError::Schema(
                                "invalid digit in `\\u{...}` escape".to_owned(),
                            ));
                        }
                        hex.push(bytes[j] as char);
                        first = false;
                        j += 1;
                    }
                    if j >= n || bytes[j] != b'}' || hex.is_empty() || hex.len() > 6 {
                        return Err(ParseError::Schema(
                            "malformed `\\u{...}` escape in Rust string literal".to_owned(),
                        ));
                    }
                    let code = u32::from_str_radix(&hex, 16).map_err(|_| {
                        ParseError::Schema(format!(
                            "invalid `\\u{{{hex}}}` escape in Rust string literal"
                        ))
                    })?;
                    let ch = char::from_u32(code).ok_or_else(|| {
                        ParseError::Schema(format!(
                            "invalid Unicode scalar `\\u{{{hex}}}` in Rust string literal"
                        ))
                    })?;
                    s.push(ch);
                    i = j + 1;
                }
                _ => {
                    let ch = src[i..].chars().next().unwrap();
                    return Err(ParseError::Schema(format!(
                        "unsupported escape `\\{ch}` in Rust string literal"
                    )));
                }
            }
        } else {
            let ch = src[i..].chars().next().unwrap();
            s.push(ch);
            i += ch.len_utf8();
        }
    }
    if i >= n || bytes[i] != b'"' {
        return Err(ParseError::Schema("unterminated string literal in Rust source".to_owned()));
    }
    Ok((s, i + 1))
}

fn try_skip_char_literal(src: &str, quote_idx: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    let n = bytes.len();
    if quote_idx + 1 >= n {
        return None;
    }
    if bytes[quote_idx + 1] == b'\\' {
        let mut j = quote_idx + 2;
        if j < n {
            let ch = src[j..].chars().next()?;
            j += ch.len_utf8();
        }
        while j < n && bytes[j] != b'\'' && bytes[j] != b'\n' {
            let ch = src[j..].chars().next()?;
            j += ch.len_utf8();
        }
        if j < n && bytes[j] == b'\'' {
            return Some(j + 1);
        }
        return None;
    }
    let ch = src[quote_idx + 1..].chars().next()?;
    let close = quote_idx + 1 + ch.len_utf8();
    if ch != '\n' && ch != '\'' && close < n && bytes[close] == b'\'' {
        Some(close + 1)
    } else {
        None
    }
}

fn skip_char_literal(src: &str, quote_idx: usize) -> usize {
    try_skip_char_literal(src, quote_idx).unwrap_or(quote_idx + 1)
}

/// Extracts `RustJniExports` directly from Rust source text for out-of-TCB
/// Phase-1 signature and panic-strategy checking (independent of
/// `rustc-capture` and cross-crate `--extern` rlib capture).
pub fn extract_rust_jni_exports_from_source(
    source: &str,
    target_triple: &str,
    panic_strategy: PanicStrategy,
) -> Result<RustJniExports, ParseError> {
    let toks = lex_rust(source)?;
    let mut exports = Vec::new();
    let mut registrations = Vec::new();
    let empty = std::collections::HashSet::new();
    extract_exports_in_scope(&toks, &empty, &empty, true, true, &mut exports, &mut registrations)?;
    Ok(RustJniExports {
        target_triple: target_triple.to_owned(),
        panic_strategy,
        jboolean_is_u8: None,
        exports,
        registrations,
    })
}

fn extract_exports_in_scope(
    toks: &[Tok],
    inherited_shadows: &std::collections::HashSet<String>,
    inherited_extern_prelude: &std::collections::HashSet<String>,
    is_crate_root: bool,
    can_emit_exports: bool,
    exports: &mut Vec<RustJniExport>,
    registrations: &mut Vec<CppJniRegistration>,
) -> Result<(), ParseError> {
    let mut extern_prelude_shadows = inherited_extern_prelude.clone();
    let (scope_shadows, _) = collect_hoisted_item_shadows(
        toks,
        inherited_shadows,
        inherited_extern_prelude,
        if is_crate_root { Some(&mut extern_prelude_shadows) } else { None },
    );

    let n = toks.len();
    let mut i = 0;
    let mut pending_no_mangle = false;
    let mut pending_export_name: Option<String> = None;
    let mut pending_is_async = false;
    let mut pending_cfg = false;
    let mut pending_unknown_attr: Option<String> = None;

    while i < n {
        // Parse outer attributes `#[...]`.
        if toks[i] == Tok::Punct("#".to_owned())
            && i + 1 < n
            && toks[i + 1] == Tok::Punct("[".to_owned())
        {
            let attr_start = i + 2;
            let Some(attr_end) = find_matching(toks, i + 1, "[", "]") else {
                return Err(ParseError::Schema(
                    "unterminated `#[...]` attribute in Rust source".to_owned(),
                ));
            };
            let attr = &toks[attr_start..attr_end];
            if is_jni_mangle_attr(attr) {
                return Err(ParseError::Schema(
                    "unsupported proc-macro attribute `#[jni_mangle]` in `--rust-jni-src`: \
                     pass compiler-expanded `--rust-jni-exports <RUST_JNI.json>` or explicit \
                     `#[no_mangle]` / `#[export_name = \"...\"]` `extern \"system\"` declarations"
                        .to_owned(),
                ));
            }
            if attr_path_last_ident(attr) == Some("path") {
                return Err(ParseError::Schema(
                    "out-of-file `#[path = ...]` module attribute is unsupported in single-file \
                     `--rust-jni-src`: pass compiler-expanded `--rust-jni-exports <RUST_JNI.json>`"
                        .to_owned(),
                ));
            }
            if is_cfg_or_cfg_attr(attr) {
                // If `cfg_attr(...)` conditionally applies an export attribute,
                // fail closed immediately rather than silently ignoring or
                // unconditionally accepting it.
                if attr.iter().any(|t| {
                    matches!(
                        t,
                        Tok::Ident(s)
                            if matches!(s.as_str(), "no_mangle" | "export_name" | "jni_mangle")
                    )
                }) {
                    return Err(ParseError::Schema(
                        "conditional export attribute `#[cfg_attr(...)]` is unsupported in \
                         `--rust-jni-src`: pass compiler-expanded `--rust-jni-exports \
                         <RUST_JNI.json>`"
                            .to_owned(),
                    ));
                }
                pending_cfg = true;
            }
            if is_no_mangle_attr(attr) {
                pending_no_mangle = true;
            } else if let Some(name) = extract_export_name_attr(attr) {
                pending_export_name = Some(name);
            } else if !is_cfg_or_cfg_attr(attr) && !is_allowed_inert_attr(attr) {
                pending_unknown_attr.get_or_insert_with(|| format_attr_path(attr));
            }
            i = attr_end + 1;
            continue;
        }
        // Check inner attributes `#![...]` (reject `#![cfg(...)]` fail-closed).
        if toks[i] == Tok::Punct("#".to_owned())
            && toks.get(i + 1) == Some(&Tok::Punct("!".to_owned()))
            && toks.get(i + 2) == Some(&Tok::Punct("[".to_owned()))
        {
            if let Some(attr_end) = find_matching(toks, i + 2, "[", "]") {
                let inner_attr = &toks[i + 3..attr_end];
                if attr_path_last_ident(inner_attr) == Some("cfg") {
                    return Err(ParseError::Schema(
                        "crate/module-level `#![cfg(...)]` is unsupported in `--rust-jni-src`: \
                         pass compiler-expanded `--rust-jni-exports <RUST_JNI.json>`"
                            .to_owned(),
                    ));
                }
                i = attr_end + 1;
                continue;
            }
        }

        // Skip visibility and qualifiers (`pub`, `pub(...)`, `unsafe`,
        // `const`) without clearing pending attributes.
        if toks[i] == Tok::Ident("pub".to_owned()) {
            i += 1;
            if i < n && toks[i] == Tok::Punct("(".to_owned()) {
                if let Some(close) = find_matching(toks, i, "(", ")") {
                    i = close + 1;
                }
            }
            continue;
        }
        if toks[i] == Tok::Ident("async".to_owned()) {
            pending_is_async = true;
            i += 1;
            continue;
        }
        if toks[i] == Tok::Ident("unsafe".to_owned()) || toks[i] == Tok::Ident("const".to_owned()) {
            i += 1;
            continue;
        }

        // `macro_rules! name { ... } | (...) | [...]`: never scan macro
        // templates as live Rust items. Benign helper macros are skipped; any
        // macro definition containing JNI export/registration tokens fails
        // closed because `--rust-jni-src` cannot evaluate macro expansion.
        if toks[i] == Tok::Ident("macro_rules".to_owned())
            && toks.get(i + 1) == Some(&Tok::Punct("!".to_owned()))
            && matches!(toks.get(i + 2), Some(Tok::Ident(_)))
        {
            if let Some(Tok::Punct(open)) = toks.get(i + 3) {
                let close = match open.as_str() {
                    "{" => Some("}"),
                    "(" => Some(")"),
                    "[" => Some("]"),
                    _ => None,
                };
                if let Some(close) = close {
                    let Some(macro_end) = find_matching(toks, i + 3, open, close) else {
                        return Err(ParseError::Schema(
                            "unterminated `macro_rules!` block in Rust source".to_owned(),
                        ));
                    };
                    let macro_body = &toks[i + 4..macro_end];
                    pending_no_mangle = false;
                    pending_export_name = None;
                    pending_is_async = false;
                    pending_cfg = false;
                    pending_unknown_attr = None;
                    if contains_export_or_reg_tokens(macro_body) {
                        return Err(ParseError::Schema(
                            "`macro_rules!` containing JNI export or registration tokens is \
                             unsupported in `--rust-jni-src`: pass compiler-expanded \
                             `--rust-jni-exports <RUST_JNI.json>`"
                                .to_owned(),
                        ));
                    }
                    i = macro_end + 1;
                    if open != "{" && toks.get(i) == Some(&Tok::Punct(";".to_owned())) {
                        i += 1;
                    }
                    continue;
                }
            }
        }

        // Item/scope-level macro invocation `<ident>! { ... } | (...) | [...]`:
        // skip benign invocations (`lazy_static!`, `thread_local!`, etc.) and
        // fail closed if the macro input contains JNI export/registration
        // tokens (e.g. `cfg_if! { ... #[no_mangle] ... }`).
        if let Tok::Ident(mac_name) = &toks[i] {
            if !is_rust_keyword(mac_name) && is_macro_bang_at(toks, i) {
                if let Some(Tok::Punct(open)) = toks.get(i + 2) {
                    let close = match open.as_str() {
                        "{" => "}",
                        "(" => ")",
                        "[" => "]",
                        _ => unreachable!(),
                    };
                    let Some(mac_end) = find_matching(toks, i + 2, open, close) else {
                        return Err(ParseError::Schema(format!(
                            "unterminated macro invocation `{mac_name}!` in Rust source"
                        )));
                    };
                    let mac_body = &toks[i + 3..mac_end];
                    pending_no_mangle = false;
                    pending_export_name = None;
                    pending_is_async = false;
                    pending_cfg = false;
                    pending_unknown_attr = None;
                    if strip_raw_ident(mac_name) == "include" {
                        return Err(ParseError::Schema(
                            "out-of-file `include!(...)` macro is unsupported in single-file \
                             `--rust-jni-src`: pass compiler-expanded `--rust-jni-exports \
                             <RUST_JNI.json>`"
                                .to_owned(),
                        ));
                    }
                    if contains_export_or_reg_tokens(mac_body) {
                        return Err(ParseError::Schema(format!(
                            "macro invocation `{mac_name}!` containing JNI export or registration \
                             tokens is unsupported in `--rust-jni-src`: pass compiler-expanded \
                             `--rust-jni-exports <RUST_JNI.json>`"
                        )));
                    }
                    i = mac_end + 1;
                    if open != "{" && toks.get(i) == Some(&Tok::Punct(";".to_owned())) {
                        i += 1;
                    }
                    continue;
                }
            }
        }

        // Out-of-line module `mod name;` references an external file that
        // single-file `--rust-jni-src` cannot inspect for exports or
        // `register_native_methods`: fail closed so multi-file crates pass
        // compiler-expanded `--rust-jni-exports`.
        if toks[i] == Tok::Ident("mod".to_owned())
            && matches!(toks.get(i + 1), Some(Tok::Ident(_)))
            && toks.get(i + 2) == Some(&Tok::Punct(";".to_owned()))
        {
            return Err(ParseError::Schema(
                "out-of-line `mod <name>;` is unsupported in single-file `--rust-jni-src`: \
                 pass compiler-expanded `--rust-jni-exports <RUST_JNI.json>` for multi-file crates"
                    .to_owned(),
            ));
        }

        // Inline module `mod name { ... }` starts a fresh lexical item scope
        // (inheriting only crate-root extern prelude shadows) so sibling
        // modules cannot pollute each other's guard-shadow sets.
        if toks[i] == Tok::Ident("mod".to_owned())
            && matches!(toks.get(i + 1), Some(Tok::Ident(_)))
            && toks.get(i + 2) == Some(&Tok::Punct("{".to_owned()))
        {
            let mod_cfg = pending_cfg;
            let mod_unknown_attr = pending_unknown_attr.take();
            pending_no_mangle = false;
            pending_export_name = None;
            pending_is_async = false;
            pending_cfg = false;
            let Some(mod_end) = find_matching(toks, i + 2, "{", "}") else {
                return Err(ParseError::Schema(
                    "unterminated `mod` block in Rust source".to_owned(),
                ));
            };
            let mod_body = &toks[i + 3..mod_end];
            if let Some(attr_name) = mod_unknown_attr {
                if contains_export_or_reg_tokens(mod_body) {
                    return Err(ParseError::Schema(format!(
                        "unsupported attribute `#[{attr_name}]` on inline `mod` containing a \
                         JNI export or registration in `--rust-jni-src`: pass compiler-expanded \
                         `--rust-jni-exports <RUST_JNI.json>`"
                    )));
                }
            }
            if mod_cfg {
                if contains_export_or_reg_tokens(mod_body) {
                    return Err(ParseError::Schema(
                        "conditional `#[cfg(...)]` / `#[cfg_attr(...)]` on inline `mod` \
                         containing a JNI export or registration is unsupported in \
                         `--rust-jni-src`: pass compiler-expanded `--rust-jni-exports \
                         <RUST_JNI.json>`"
                            .to_owned(),
                    ));
                }
                i = mod_end + 1;
                continue;
            }
            extract_exports_in_scope(
                mod_body,
                &extern_prelude_shadows,
                &extern_prelude_shadows,
                false,
                can_emit_exports,
                exports,
                registrations,
            )?;
            i = mod_end + 1;
            continue;
        }

        // `trait Name ... { ... }`: rustc never emits symbols for trait default
        // methods (they are generic over `Self`), so recurse with
        // `can_emit_exports = false` (still detecting `register_native_methods`
        // fail-closed).
        if toks[i] == Tok::Ident("trait".to_owned())
            && !(i > 0 && matches!(&toks[i - 1], Tok::Punct(p) if matches!(p.as_str(), "." | "::")))
        {
            let trait_cfg = pending_cfg;
            let trait_unknown_attr = pending_unknown_attr.take();
            pending_no_mangle = false;
            pending_export_name = None;
            pending_is_async = false;
            pending_cfg = false;
            if let Some(brace_idx) = find_item_open_brace(toks, i + 1) {
                let Some(block_end) = find_matching(toks, brace_idx, "{", "}") else {
                    return Err(ParseError::Schema(
                        "unterminated `trait` block in Rust source".to_owned(),
                    ));
                };
                let inner = &toks[brace_idx + 1..block_end];
                if let Some(attr_name) = trait_unknown_attr {
                    if contains_export_or_reg_tokens(inner) {
                        return Err(ParseError::Schema(format!(
                            "unsupported attribute `#[{attr_name}]` on `trait` containing a \
                             JNI export or registration in `--rust-jni-src`: pass \
                             compiler-expanded `--rust-jni-exports <RUST_JNI.json>`"
                        )));
                    }
                }
                if trait_cfg {
                    if contains_export_or_reg_tokens(inner) {
                        return Err(ParseError::Schema(
                            "conditional `#[cfg(...)]` / `#[cfg_attr(...)]` on `trait` \
                             containing a JNI export or registration is unsupported in \
                             `--rust-jni-src`: pass compiler-expanded `--rust-jni-exports \
                             <RUST_JNI.json>`"
                                .to_owned(),
                        ));
                    }
                    i = block_end + 1;
                    continue;
                }
                extract_exports_in_scope(
                    inner,
                    &scope_shadows,
                    &extern_prelude_shadows,
                    false,
                    false,
                    exports,
                    registrations,
                )?;
                i = block_end + 1;
                continue;
            }
        }

        // `impl [<...>] ... { ... }`: concrete (or lifetime-only) `impl` blocks
        // preserve `can_emit_exports`; type/const-generic `impl<T>` blocks do
        // not emit uninstantiated symbols, so recurse with
        // `can_emit_exports = false`.
        if toks[i] == Tok::Ident("impl".to_owned())
            && !(i > 0
                && matches!(
                    &toks[i - 1],
                    Tok::Punct(p)
                        if matches!(
                            p.as_str(),
                            ":" | "->" | "=" | "+" | "(" | "," | "<" | "&" | "." | "::"
                        )
                ))
        {
            let impl_cfg = pending_cfg;
            let mut scan_from = i + 1;
            let mut impl_is_generic = false;
            if toks.get(scan_from) == Some(&Tok::Punct("<".to_owned())) {
                if let Some(angle_close) = find_matching_angle(toks, scan_from) {
                    impl_is_generic =
                        generics_has_non_lifetime_param(&toks[scan_from + 1..angle_close]);
                    scan_from = angle_close + 1;
                }
            }
            if let Some(brace_idx) = find_item_open_brace(toks, scan_from) {
                let impl_unknown_attr = pending_unknown_attr.take();
                pending_no_mangle = false;
                pending_export_name = None;
                pending_is_async = false;
                pending_cfg = false;
                let Some(block_end) = find_matching(toks, brace_idx, "{", "}") else {
                    return Err(ParseError::Schema(
                        "unterminated `impl` block in Rust source".to_owned(),
                    ));
                };
                let inner = &toks[brace_idx + 1..block_end];
                if let Some(attr_name) = impl_unknown_attr {
                    if contains_export_or_reg_tokens(inner) {
                        return Err(ParseError::Schema(format!(
                            "unsupported attribute `#[{attr_name}]` on `impl` containing a \
                             JNI export or registration in `--rust-jni-src`: pass \
                             compiler-expanded `--rust-jni-exports <RUST_JNI.json>`"
                        )));
                    }
                }
                if impl_cfg {
                    if contains_export_or_reg_tokens(inner) {
                        return Err(ParseError::Schema(
                            "conditional `#[cfg(...)]` / `#[cfg_attr(...)]` on `impl` \
                             containing a JNI export or registration is unsupported in \
                             `--rust-jni-src`: pass compiler-expanded `--rust-jni-exports \
                             <RUST_JNI.json>`"
                                .to_owned(),
                        ));
                    }
                    i = block_end + 1;
                    continue;
                }
                extract_exports_in_scope(
                    inner,
                    &scope_shadows,
                    &extern_prelude_shadows,
                    false,
                    can_emit_exports && !impl_is_generic,
                    exports,
                    registrations,
                )?;
                i = block_end + 1;
                continue;
            }
        }

        // Match `extern ["<abi>"] fn <name>(...)` OR a `#[no_mangle]` /
        // `#[export_name = "..."]` `fn <name>(...)` that omits `extern`
        // (default `"Rust"` ABI, so downstream checks catch it fail-closed).
        let fn_start = if toks[i] == Tok::Ident("extern".to_owned()) {
            let mut j = i + 1;
            let abi_str = if j < n {
                if let Tok::Str(s) = &toks[j] {
                    j += 1;
                    s.clone()
                } else {
                    "C".to_owned()
                }
            } else {
                "C".to_owned()
            };
            if j < n && toks[j] == Tok::Ident("fn".to_owned()) {
                Some((j, abi_str))
            } else {
                None
            }
        } else if toks[i] == Tok::Ident("fn".to_owned()) {
            Some((i, "Rust".to_owned()))
        } else {
            None
        };

        if let Some((fn_kw_idx, abi_str)) = fn_start {
            let mut j = fn_kw_idx + 1;
            if let Some(Tok::Ident(fn_name)) = toks.get(j) {
                let fn_name = fn_name.clone();
                j += 1;
                // Optional generics `<...>`. Type/const generic parameters
                // prevent rustc from emitting an uninstantiated concrete
                // symbol (lifetime-only generics like `<'local>` still emit).
                let mut fn_is_generic = false;
                if j < n && toks[j] == Tok::Punct("<".to_owned()) {
                    if let Some(close) = find_matching_angle(toks, j) {
                        fn_is_generic = generics_has_non_lifetime_param(&toks[j + 1..close]);
                        j = close + 1;
                    }
                }
                if j < n && toks[j] == Tok::Punct("(".to_owned()) {
                    let Some(params_end) = find_matching(toks, j, "(", ")") else {
                        return Err(ParseError::Schema(format!(
                            "unterminated parameter list for `{fn_name}`"
                        )));
                    };
                    let raw_params = parse_fn_params(&toks[j + 1..params_end]);
                    if raw_params.iter().any(|(_, ty)| ty.trim_start().starts_with("impl ")) {
                        fn_is_generic = true;
                    }
                    j = params_end + 1;

                    // Optional return type `-> ...` (gate `<`/`>` tracking on
                    // enclosing `()`/`[]`/`{}` depth so shift/comparison ops
                    // like `[u8; 1 << 2]` never imbalance angle depth).
                    let mut ret_tokens = Vec::new();
                    if j < n && toks[j] == Tok::Punct("->".to_owned()) {
                        j += 1;
                        let mut paren_d = 0usize;
                        let mut bracket_d = 0usize;
                        let mut angle_d = 0usize;
                        let mut brace_d = 0usize;
                        while j < n {
                            let delim_zero = paren_d == 0 && bracket_d == 0 && brace_d == 0;
                            let at_top = delim_zero && angle_d == 0;
                            if at_top
                                && (toks[j] == Tok::Punct("{".to_owned())
                                    || toks[j] == Tok::Punct(";".to_owned())
                                    || toks[j] == Tok::Ident("where".to_owned()))
                            {
                                break;
                            }
                            if let Tok::Punct(p) = &toks[j] {
                                match p.as_str() {
                                    "(" => paren_d += 1,
                                    ")" => paren_d = paren_d.saturating_sub(1),
                                    "[" => bracket_d += 1,
                                    "]" => bracket_d = bracket_d.saturating_sub(1),
                                    "{" => brace_d += 1,
                                    "}" => brace_d = brace_d.saturating_sub(1),
                                    "<" if delim_zero => angle_d += 1,
                                    ">" if delim_zero => angle_d = angle_d.saturating_sub(1),
                                    _ => {}
                                }
                            }
                            ret_tokens.push(toks[j].clone());
                            j += 1;
                        }
                    }
                    // Skip optional `where ...` clause before `{` (gating
                    // `<`/`>` tracking on enclosing `()`/`[]`/`{}` depth).
                    {
                        let mut paren_d = 0usize;
                        let mut bracket_d = 0usize;
                        let mut angle_d = 0usize;
                        let mut brace_d = 0usize;
                        while j < n {
                            let delim_zero = paren_d == 0 && bracket_d == 0 && brace_d == 0;
                            let at_top = delim_zero && angle_d == 0;
                            if at_top
                                && (toks[j] == Tok::Punct("{".to_owned())
                                    || toks[j] == Tok::Punct(";".to_owned()))
                            {
                                break;
                            }
                            if let Tok::Punct(p) = &toks[j] {
                                match p.as_str() {
                                    "(" => paren_d += 1,
                                    ")" => paren_d = paren_d.saturating_sub(1),
                                    "[" => bracket_d += 1,
                                    "]" => bracket_d = bracket_d.saturating_sub(1),
                                    "{" => brace_d += 1,
                                    "}" => brace_d = brace_d.saturating_sub(1),
                                    "<" if delim_zero => angle_d += 1,
                                    ">" if delim_zero => angle_d = angle_d.saturating_sub(1),
                                    _ => {}
                                }
                            }
                            j += 1;
                        }
                    }
                    if j < n && toks[j] == Tok::Punct("{".to_owned()) {
                        let Some(body_end) = find_matching(toks, j, "{", "}") else {
                            return Err(ParseError::Schema(format!(
                                "unterminated body for `{fn_name}`"
                            )));
                        };
                        let body_toks = &toks[j + 1..body_end];
                        let fn_can_emit = can_emit_exports && !fn_is_generic;
                        if fn_can_emit && (pending_no_mangle || pending_export_name.is_some()) {
                            if let Some(ref attr_name) = pending_unknown_attr {
                                return Err(ParseError::Schema(format!(
                                    "unsupported attribute `#[{attr_name}]` on exported function \
                                     `{fn_name}` in `--rust-jni-src`: pass compiler-expanded \
                                     `--rust-jni-exports <RUST_JNI.json>`"
                                )));
                            }
                            if pending_cfg {
                                return Err(ParseError::Schema(format!(
                                    "conditional `#[cfg(...)]` / `#[cfg_attr(...)]` on exported \
                                     function `{fn_name}` is unsupported in `--rust-jni-src`: \
                                     pass compiler-expanded `--rust-jni-exports <RUST_JNI.json>`"
                                )));
                            }
                            let export_symbol = pending_export_name
                                .clone()
                                .unwrap_or_else(|| strip_raw_ident(&fn_name).to_owned());
                            let env_param = raw_params
                                .first()
                                .map(|(_, ty)| {
                                    if is_shadowed_jni_type(
                                        ty,
                                        &scope_shadows,
                                        &extern_prelude_shadows,
                                    ) {
                                        RustJniEnvKind::Other(format!("shadowed:{ty}"))
                                    } else {
                                        parse_source_env_param(ty, &scope_shadows)
                                    }
                                })
                                .unwrap_or_else(|| RustJniEnvKind::Other("<missing>".into()));
                            let env_param_name = raw_params
                                .first()
                                .and_then(|(name, _)| (name != "_").then_some(name.as_str()));
                            let mut fn_enclosing = scope_shadows.clone();
                            for (p_name, _) in &raw_params {
                                let norm = strip_raw_ident(p_name);
                                if matches!(norm, "catch_unwind" | "AssertUnwindSafe") {
                                    fn_enclosing.insert(norm.to_owned());
                                }
                            }
                            let param_names: std::collections::HashSet<String> = raw_params
                                .iter()
                                .map(|(name, _)| name.clone())
                                .filter(|name| name != "_")
                                .collect();
                            let (mut panic_analysis, lookups, mut fn_regs) = analyze_rust_body(
                                body_toks,
                                &export_symbol,
                                &env_param,
                                env_param_name,
                                &param_names,
                                &fn_enclosing,
                                &extern_prelude_shadows,
                            );
                            registrations.append(&mut fn_regs);
                            let receiver_param = raw_params
                                .get(1)
                                .map(|(_, ty)| {
                                    if is_shadowed_jni_type(
                                        ty,
                                        &scope_shadows,
                                        &extern_prelude_shadows,
                                    ) {
                                        RustJniReceiver::Other(format!("shadowed:{ty}"))
                                    } else {
                                        RustJniReceiver::parse(ty)
                                    }
                                })
                                .unwrap_or_else(|| RustJniReceiver::Other("<missing>".into()));
                            let params = raw_params
                                .into_iter()
                                .skip(2)
                                .map(|(name, ty)| {
                                    let parsed_ty = if is_shadowed_jni_type(
                                        &ty,
                                        &scope_shadows,
                                        &extern_prelude_shadows,
                                    ) {
                                        RustJniType::Other(format!("shadowed:{ty}"))
                                    } else {
                                        RustJniType::parse(&ty)
                                    };
                                    RustJniParam { name, ty: parsed_ty }
                                })
                                .collect();
                            let ret_rendered = render_type_tokens(&ret_tokens);
                            let return_ty = if pending_is_async {
                                let out_ty =
                                    if ret_rendered.is_empty() { "()" } else { &ret_rendered };
                                if panic_analysis.guard != PanicGuardKind::EnvUnownedWithEnvNoCatch
                                {
                                    panic_analysis.guard = PanicGuardKind::None;
                                }
                                RustJniType::Other(format!(
                                    "async fn -> impl Future<Output = {out_ty}>"
                                ))
                            } else if is_shadowed_jni_type(
                                &ret_rendered,
                                &scope_shadows,
                                &extern_prelude_shadows,
                            ) {
                                RustJniType::Other(format!("shadowed:{ret_rendered}"))
                            } else {
                                RustJniType::parse(&ret_rendered)
                            };
                            exports.push(RustJniExport {
                                rust_name: fn_name,
                                export_symbol,
                                abi: RustAbi::parse(&abi_str),
                                env_param,
                                receiver_param,
                                params,
                                return_ty,
                                panic_analysis,
                                lookups,
                            });
                            // Nested items inside an exported `fn` body (such
                            // as an inner `#[no_mangle]` short symbol inside a
                            // long-symbol export) are independent linker
                            // symbols emitted by `rustc`; extract them while
                            // discarding duplicate registrations already
                            // collected by `analyze_rust_body`.
                            if contains_export_tokens(body_toks) {
                                let mut nested_regs = Vec::new();
                                extract_exports_in_scope(
                                    body_toks,
                                    &scope_shadows,
                                    &extern_prelude_shadows,
                                    false,
                                    true,
                                    exports,
                                    &mut nested_regs,
                                )?;
                            }
                        } else if contains_export_or_reg_tokens(body_toks) {
                            if let Some(ref attr_name) = pending_unknown_attr {
                                return Err(ParseError::Schema(format!(
                                    "unsupported attribute `#[{attr_name}]` on enclosing function \
                                     `{fn_name}` containing a JNI export or registration in \
                                     `--rust-jni-src`: pass compiler-expanded `--rust-jni-exports \
                                     <RUST_JNI.json>`"
                                )));
                            }
                            if pending_cfg {
                                return Err(ParseError::Schema(format!(
                                    "conditional `#[cfg(...)]` / `#[cfg_attr(...)]` on enclosing \
                                     function `{fn_name}` containing a JNI export or registration \
                                     is unsupported in `--rust-jni-src`: pass compiler-expanded \
                                     `--rust-jni-exports <RUST_JNI.json>`"
                                )));
                            }
                            // Nested items inside a function body cannot
                            // capture enclosing `fn`/`trait`/`impl<T>` generics
                            // in Rust, so `rustc` still emits non-generic
                            // `#[no_mangle]`/`#[export_name]` items defined
                            // inside generic function bodies.
                            extract_exports_in_scope(
                                body_toks,
                                &scope_shadows,
                                &extern_prelude_shadows,
                                false,
                                true,
                                exports,
                                registrations,
                            )?;
                        }
                        pending_no_mangle = false;
                        pending_export_name = None;
                        pending_is_async = false;
                        pending_cfg = false;
                        pending_unknown_attr = None;
                        i = body_end + 1;
                        continue;
                    }
                }
            }
        }

        // Recurse into non-`mod` brace blocks (`const _: () = { ... }`, etc.)
        // inheriting enclosing module-scope shadows. If `pending_cfg` is active
        // on the enclosing item header and the block contains JNI
        // export/registration tokens, fail closed; otherwise skip cfg-gated
        // blocks with no exports/registrations.
        if toks[i] == Tok::Punct("{".to_owned()) {
            let block_cfg = pending_cfg;
            let block_unknown_attr = pending_unknown_attr.take();
            pending_no_mangle = false;
            pending_export_name = None;
            pending_is_async = false;
            pending_cfg = false;
            if let Some(block_end) = find_matching(toks, i, "{", "}") {
                let inner = &toks[i + 1..block_end];
                if let Some(attr_name) = block_unknown_attr {
                    if contains_export_or_reg_tokens(inner) {
                        return Err(ParseError::Schema(format!(
                            "unsupported attribute `#[{attr_name}]` on enclosing item containing \
                             a JNI export or registration in `--rust-jni-src`: pass \
                             compiler-expanded `--rust-jni-exports <RUST_JNI.json>`"
                        )));
                    }
                }
                if block_cfg {
                    if contains_export_or_reg_tokens(inner) {
                        return Err(ParseError::Schema(
                            "conditional `#[cfg(...)]` / `#[cfg_attr(...)]` on enclosing item \
                             containing a JNI export or registration is unsupported in \
                             `--rust-jni-src`: pass compiler-expanded `--rust-jni-exports \
                             <RUST_JNI.json>`"
                                .to_owned(),
                        ));
                    }
                    i = block_end + 1;
                    continue;
                }
                extract_exports_in_scope(
                    inner,
                    &scope_shadows,
                    &extern_prelude_shadows,
                    false,
                    true,
                    exports,
                    registrations,
                )?;
                i = block_end + 1;
                continue;
            }
        }

        // Detect Rust-side dynamic registration (`register_native_methods` or
        // raw `jni-sys` `RegisterNatives` / `UnregisterNatives` function-table
        // entries) in non-exported helpers, `impl` methods, or blocks (exported
        // bodies are checked inside `analyze_rust_body`).
        if let Tok::Ident(id) = &toks[i] {
            let is_fn_def = i > 0 && toks[i - 1] == Tok::Ident("fn".to_owned());
            let raw_id = strip_raw_ident(id);
            let is_reg = !is_fn_def
                && ((raw_id == "register_native_methods" && call_open_paren(toks, i).is_some())
                    || matches!(raw_id, "RegisterNatives" | "UnregisterNatives"));
            if is_reg {
                registrations.push(CppJniRegistration {
                    class_name: String::new(),
                    methods: Vec::new(),
                    source_function: Some("<rust_src>".to_owned()),
                    is_dynamic: true,
                });
            }
        }

        // Reset pending export attributes on any non-modifier token; keep
        // `pending_cfg` across item headers (`impl`, `trait`, `const`, `fn`,
        // generics, `where`, `=`) until `;` terminates a non-block item.
        if toks[i] == Tok::Punct(";".to_owned()) {
            pending_cfg = false;
            pending_unknown_attr = None;
        }
        pending_no_mangle = false;
        pending_export_name = None;
        pending_is_async = false;
        i += 1;
    }

    Ok(())
}

fn contains_export_tokens(toks: &[Tok]) -> bool {
    toks.iter().any(|t| {
        matches!(
            t,
            Tok::Ident(s)
                if matches!(strip_raw_ident(s), "no_mangle" | "jni_mangle" | "export_name")
        )
    })
}

fn contains_export_or_reg_tokens(toks: &[Tok]) -> bool {
    toks.iter().any(|t| {
        matches!(
            t,
            Tok::Ident(s)
                if matches!(
                    strip_raw_ident(s),
                    "no_mangle"
                        | "jni_mangle"
                        | "export_name"
                        | "register_native_methods"
                        | "RegisterNatives"
                        | "UnregisterNatives"
                )
        )
    })
}

/// Scans forward from `start` over a `trait` or `impl` item header to find its
/// opening `{` at top-level delimiter depth, returning `None` if `;` ends the
/// item first.
fn find_item_open_brace(toks: &[Tok], start: usize) -> Option<usize> {
    let mut paren_d = 0usize;
    let mut bracket_d = 0usize;
    let mut angle_d = 0usize;
    let mut j = start;
    while j < toks.len() {
        let delim_zero = paren_d == 0 && bracket_d == 0;
        let at_top = delim_zero && angle_d == 0;
        if at_top {
            if toks[j] == Tok::Punct("{".to_owned()) {
                return Some(j);
            }
            if toks[j] == Tok::Punct(";".to_owned()) {
                return None;
            }
        }
        if let Tok::Punct(p) = &toks[j] {
            match p.as_str() {
                "(" => paren_d += 1,
                ")" => paren_d = paren_d.saturating_sub(1),
                "[" => bracket_d += 1,
                "]" => bracket_d = bracket_d.saturating_sub(1),
                "<" if delim_zero => angle_d += 1,
                ">" if delim_zero => angle_d = angle_d.saturating_sub(1),
                _ => {}
            }
        }
        j += 1;
    }
    None
}

/// Returns true if the token slice strictly inside `<...>` declares at least
/// one type or const generic parameter (as opposed to lifetime-only generics
/// such as `<'local>` or `<'a: 'b, 'b>`).
fn generics_has_non_lifetime_param(gen_toks: &[Tok]) -> bool {
    let mut paren_d = 0usize;
    let mut bracket_d = 0usize;
    let mut brace_d = 0usize;
    let mut angle_d = 0usize;
    let mut param_start = 0usize;
    let check_param = |slice: &[Tok]| -> bool {
        let mut k = 0usize;
        // Skip any leading outer attributes `#[...]` on the generic parameter.
        while k + 1 < slice.len()
            && slice[k] == Tok::Punct("#".to_owned())
            && slice[k + 1] == Tok::Punct("[".to_owned())
        {
            if let Some(end) = find_matching(slice, k + 1, "[", "]") {
                k = end + 1;
            } else {
                break;
            }
        }
        match slice.get(k) {
            None => false,
            Some(Tok::Punct(p)) if p.starts_with('\'') => false,
            Some(_) => true,
        }
    };
    for (idx, t) in gen_toks.iter().enumerate() {
        let delim_zero = paren_d == 0 && bracket_d == 0 && brace_d == 0;
        match t {
            Tok::Punct(p) if p == "(" => paren_d += 1,
            Tok::Punct(p) if p == ")" => paren_d = paren_d.saturating_sub(1),
            Tok::Punct(p) if p == "[" => bracket_d += 1,
            Tok::Punct(p) if p == "]" => bracket_d = bracket_d.saturating_sub(1),
            Tok::Punct(p) if p == "{" => brace_d += 1,
            Tok::Punct(p) if p == "}" => brace_d = brace_d.saturating_sub(1),
            Tok::Punct(p) if p == "<" && delim_zero => angle_d += 1,
            Tok::Punct(p) if p == ">" && delim_zero => angle_d = angle_d.saturating_sub(1),
            Tok::Punct(p) if p == "," && delim_zero && angle_d == 0 => {
                if check_param(&gen_toks[param_start..idx]) {
                    return true;
                }
                param_start = idx + 1;
            }
            _ => {}
        }
    }
    check_param(&gen_toks[param_start..])
}

fn attr_path_last_ident(attr: &[Tok]) -> Option<&str> {
    let mut i = 0usize;
    let mut last: Option<&str> = None;
    if attr.get(i) == Some(&Tok::Punct("::".to_owned())) {
        i += 1;
    }
    while i < attr.len() {
        match &attr[i] {
            Tok::Ident(s) => {
                last = Some(s.as_str());
                i += 1;
                if attr.get(i) == Some(&Tok::Punct("::".to_owned())) {
                    i += 1;
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    last
}

fn is_jni_mangle_attr(attr: &[Tok]) -> bool {
    attr_path_last_ident(attr) == Some("jni_mangle")
}

/// Returns true if `ty_str` names a JNI/FFI type through a shadowed local
/// alias, struct/enum/trait definition, `use ... as` rename, relative module
/// path (`self::`/`super::`/`crate::`), or shadowed root crate (`mod jni`).
fn is_shadowed_jni_type(
    ty_str: &str,
    scope_shadows: &std::collections::HashSet<String>,
    extern_prelude_shadows: &std::collections::HashSet<String>,
) -> bool {
    let mut trimmed = ty_str.trim();
    if trimmed.is_empty() || trimmed == "()" {
        return false;
    }
    if let Some(rest) = strip_raw_mut_ptr_prefix(trimmed) {
        trimmed = rest.trim();
    } else if let Some(rest) = trimmed.strip_prefix("*const ") {
        trimmed = rest.trim();
    }
    let Some(parsed) = parse_strict_path_type(trimmed) else {
        return false;
    };
    let Some(&first) = parsed.segments.first() else {
        return false;
    };
    if trimmed.starts_with("::") {
        return extern_prelude_shadows.contains(first);
    }
    if parsed.segments.len() == 1 {
        return scope_shadows.contains(first);
    }
    if matches!(first, "self" | "super" | "crate") {
        return true;
    }
    scope_shadows.contains(first)
}

fn is_cfg_or_cfg_attr(attr: &[Tok]) -> bool {
    matches!(attr_path_last_ident(attr), Some("cfg" | "cfg_attr"))
}

fn attr_path_segments(attr: &[Tok]) -> Vec<&str> {
    let mut i = 0usize;
    let mut segs = Vec::new();
    if attr.get(i) == Some(&Tok::Punct("::".to_owned())) {
        i += 1;
    }
    while i < attr.len() {
        match &attr[i] {
            Tok::Ident(s) => {
                segs.push(s.as_str());
                i += 1;
                if attr.get(i) == Some(&Tok::Punct("::".to_owned())) {
                    i += 1;
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    segs
}

fn format_attr_path(attr: &[Tok]) -> String {
    let segs = attr_path_segments(attr);
    if segs.is_empty() {
        "<unknown>".to_owned()
    } else {
        segs.join("::")
    }
}

fn is_allowed_inert_attr(attr: &[Tok]) -> bool {
    if is_no_mangle_attr(attr) || extract_export_name_attr(attr).is_some() {
        return true;
    }
    if matches!(
        attr,
        [Tok::Ident(u), Tok::Punct(lp), Tok::Ident(k), Tok::Punct(eq), Tok::Str(_), Tok::Punct(rp)]
            if u == "unsafe" && lp == "(" && k == "link_section" && eq == "=" && rp == ")"
    ) {
        return true;
    }
    let has_leading_colon = attr.first() == Some(&Tok::Punct("::".to_owned()));
    let segs = attr_path_segments(attr);
    if has_leading_colon {
        return false;
    }
    match segs.as_slice() {
        [name] => matches!(
            *name,
            "allow"
                | "warn"
                | "deny"
                | "forbid"
                | "expect"
                | "doc"
                | "inline"
                | "cold"
                | "must_use"
                | "deprecated"
                | "link_section"
        ),
        [tool, ..] if segs.len() >= 2 => matches!(*tool, "rustfmt" | "clippy"),
        _ => false,
    }
}

fn is_no_mangle_attr(attr: &[Tok]) -> bool {
    // Accept only unconditional top-level `#[no_mangle]` or Rust 2024
    // `#[unsafe(no_mangle)]` (never `#[cfg_attr(..., no_mangle)]`).
    matches!(attr, [Tok::Ident(s)] if s == "no_mangle")
        || matches!(
            attr,
            [Tok::Ident(u), Tok::Punct(lp), Tok::Ident(nm), Tok::Punct(rp)]
                if u == "unsafe" && lp == "(" && nm == "no_mangle" && rp == ")"
        )
}

fn extract_export_name_attr(attr: &[Tok]) -> Option<String> {
    // Accept only unconditional top-level `#[export_name = "..."]` or Rust 2024
    // `#[unsafe(export_name = "...")]`.
    match attr {
        [Tok::Ident(k), Tok::Punct(eq), Tok::Str(s)] if k == "export_name" && eq == "=" => {
            Some(s.clone())
        }
        [Tok::Ident(u), Tok::Punct(lp), Tok::Ident(k), Tok::Punct(eq), Tok::Str(s), Tok::Punct(rp)]
            if u == "unsafe" && lp == "(" && k == "export_name" && eq == "=" && rp == ")" =>
        {
            Some(s.clone())
        }
        _ => None,
    }
}

fn find_matching(toks: &[Tok], open_idx: usize, open: &str, close: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (idx, t) in toks.iter().enumerate().skip(open_idx) {
        if t == &Tok::Punct(open.to_owned()) {
            depth += 1;
        } else if t == &Tok::Punct(close.to_owned()) {
            depth = depth.checked_sub(1)?;
            if depth == 0 {
                return Some(idx);
            }
        }
    }
    None
}

fn find_matching_angle(toks: &[Tok], open_idx: usize) -> Option<usize> {
    let mut angle_d = 0usize;
    let mut delim_d = 0usize;
    for (idx, t) in toks.iter().enumerate().skip(open_idx) {
        if let Tok::Punct(p) = t {
            match p.as_str() {
                "(" | "[" | "{" => delim_d += 1,
                ")" | "]" | "}" => delim_d = delim_d.saturating_sub(1),
                "<" if delim_d == 0 => angle_d += 1,
                ">" if delim_d == 0 => {
                    angle_d = angle_d.checked_sub(1)?;
                    if angle_d == 0 {
                        return Some(idx);
                    }
                }
                _ => {}
            }
        }
    }
    None
}

fn parse_fn_params(toks: &[Tok]) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut cur = Vec::new();
    let mut delim_d = 0usize;
    let mut angle_d = 0usize;
    for t in toks {
        match t {
            Tok::Punct(p) if matches!(p.as_str(), "(" | "[" | "{") => {
                delim_d += 1;
                cur.push(t.clone());
            }
            Tok::Punct(p) if matches!(p.as_str(), ")" | "]" | "}") => {
                delim_d = delim_d.saturating_sub(1);
                cur.push(t.clone());
            }
            Tok::Punct(p) if p == "<" && delim_d == 0 => {
                angle_d += 1;
                cur.push(t.clone());
            }
            Tok::Punct(p) if p == ">" && delim_d == 0 => {
                angle_d = angle_d.saturating_sub(1);
                cur.push(t.clone());
            }
            Tok::Punct(p) if p == "," && delim_d == 0 && angle_d == 0 => {
                if !cur.is_empty() {
                    out.push(split_param(&cur));
                    cur.clear();
                }
            }
            _ => cur.push(t.clone()),
        }
    }
    if !cur.is_empty() {
        out.push(split_param(&cur));
    }
    out
}

fn split_param(toks: &[Tok]) -> (String, String) {
    let mut delim_d = 0usize;
    let mut angle_d = 0usize;
    let mut colon = None;
    for (idx, t) in toks.iter().enumerate() {
        match t {
            Tok::Punct(p) if matches!(p.as_str(), "(" | "[" | "{") => delim_d += 1,
            Tok::Punct(p) if matches!(p.as_str(), ")" | "]" | "}") => {
                delim_d = delim_d.saturating_sub(1);
            }
            Tok::Punct(p) if p == "<" && delim_d == 0 => angle_d += 1,
            Tok::Punct(p) if p == ">" && delim_d == 0 => {
                angle_d = angle_d.saturating_sub(1);
            }
            Tok::Punct(p) if p == ":" && delim_d == 0 && angle_d == 0 => {
                colon = Some(idx);
                break;
            }
            _ => {}
        }
    }
    let Some(colon) = colon else {
        let name = if toks.iter().any(|t| t == &Tok::Ident("self".to_owned())) {
            "self".to_owned()
        } else {
            "_".to_owned()
        };
        return (name, render_type_tokens(toks));
    };
    let name = toks[..colon]
        .iter()
        .rev()
        .find_map(|t| match t {
            Tok::Ident(s) if s != "mut" => Some(s.clone()),
            _ => None,
        })
        .unwrap_or_else(|| "_".to_owned());
    let ty = render_type_tokens(&toks[colon + 1..]);
    (name, ty)
}

fn render_type_tokens(toks: &[Tok]) -> String {
    let mut out = String::new();
    for (idx, t) in toks.iter().enumerate() {
        match t {
            Tok::Ident(s) => {
                let prev_star = idx > 0 && toks[idx - 1] == Tok::Punct("*".to_owned());
                if idx > 0
                    && !prev_star
                    && !out.ends_with("::")
                    && !out.ends_with('<')
                    && !out.ends_with('&')
                {
                    out.push(' ');
                }
                out.push_str(s);
            }
            Tok::Punct(p) => {
                let needs_leading_space = (p == "*" && idx > 0 && !out.ends_with('*'))
                    || (p == "::"
                        && idx > 0
                        && matches!(
                            &toks[idx - 1],
                            Tok::Ident(prev)
                                if matches!(prev.as_str(), "mut" | "const" | "dyn" | "impl")
                        ));
                if needs_leading_space && !out.ends_with(' ') {
                    out.push(' ');
                }
                out.push_str(p);
            }
            Tok::Str(s) => {
                out.push('"');
                out.push_str(s);
                out.push('"');
            }
            Tok::Lit(s) => {
                if idx > 0
                    && !out.ends_with(' ')
                    && !out.ends_with('<')
                    && !out.ends_with('[')
                    && !out.ends_with('(')
                {
                    out.push(' ');
                }
                out.push_str(s);
            }
        }
    }
    out.trim().to_owned()
}

/// If token `ident_idx` is followed by optional turbofish `::<...>` and then
/// `(`, returns the index of the opening `(`.
fn call_open_paren(toks: &[Tok], ident_idx: usize) -> Option<usize> {
    let mut j = ident_idx + 1;
    if toks.get(j) == Some(&Tok::Punct("::".to_owned()))
        && toks.get(j + 1) == Some(&Tok::Punct("<".to_owned()))
    {
        j = find_matching_angle(toks, j + 1)? + 1;
    }
    if toks.get(j) == Some(&Tok::Punct("(".to_owned())) {
        Some(j)
    } else {
        None
    }
}

enum DirectGuardArg {
    /// Direct closure literal `[move] |...| [-> Ret] <body>`, optionally
    /// wrapped directly in `[path::]AssertUnwindSafe(...)`. `body_range` covers
    /// strictly the closure body tokens (after parameters and optional return
    /// type) so eagerly evaluated setup expressions outside the closure are
    /// never credited as panic-guarded.
    Closure { body_range: (usize, usize), wrapper_ident: Option<usize> },
    /// Bare function path (allowed for `catch_unwind`), optionally wrapped in
    /// `[path::]AssertUnwindSafe(...)`.
    BareFnPath { wrapper_ident: Option<usize> },
}

/// Parses a bare Rust path `[::] ident (:: ident)* [::<...>]` starting at
/// `start` within `start..limit`. Returns `(last_ident_idx, after_path_idx)`.
fn parse_bare_rust_path_end(toks: &[Tok], start: usize, limit: usize) -> Option<(usize, usize)> {
    let mut j = start;
    if j < limit && toks[j] == Tok::Punct("::".to_owned()) {
        j += 1;
    }
    if j >= limit || !matches!(&toks[j], Tok::Ident(_)) {
        return None;
    }
    let mut last_ident = j;
    j += 1;
    while j + 1 < limit && toks[j] == Tok::Punct("::".to_owned()) {
        if matches!(&toks[j + 1], Tok::Ident(_)) {
            last_ident = j + 1;
            j += 2;
        } else if toks[j + 1] == Tok::Punct("<".to_owned()) {
            let close = find_matching_angle(toks, j + 1)?;
            if close >= limit {
                return None;
            }
            j = close + 1;
            break;
        } else {
            break;
        }
    }
    Some((last_ident, j))
}

/// Finds the closing `|` of a Rust closure parameter list starting at
/// `open_bar` within `open_bar..limit`, tracking `(`/`[`/`{` nesting separately
/// from `<`/`>` (so `<<` inside an array length like `[u8; 1 << 2]` does not
/// unbalance generic angle nesting).
fn find_matching_closure_bar(toks: &[Tok], open_bar: usize, limit: usize) -> Option<usize> {
    let mut delim_depth = 0usize;
    let mut angle_depth = 0usize;
    let mut j = open_bar + 1;
    while j < limit {
        match &toks[j] {
            Tok::Punct(p) if matches!(p.as_str(), "(" | "[" | "{") => {
                delim_depth += 1;
            }
            Tok::Punct(p) if matches!(p.as_str(), ")" | "]" | "}") => {
                if delim_depth == 0 {
                    return None;
                }
                delim_depth -= 1;
            }
            Tok::Punct(p)
                if matches!(p.as_str(), "=>" | ";" | "=")
                    && delim_depth == 0
                    && angle_depth == 0 =>
            {
                return None;
            }
            Tok::Punct(p) if p == "<" && delim_depth == 0 => {
                angle_depth += 1;
            }
            Tok::Punct(p) if p == ">" && delim_depth == 0 => {
                angle_depth = angle_depth.saturating_sub(1);
            }
            Tok::Punct(p) if p == "|" && delim_depth == 0 && angle_depth == 0 => {
                return Some(j);
            }
            _ => {}
        }
        j += 1;
    }
    None
}

fn strip_raw_ident(s: &str) -> &str {
    s.strip_prefix("r#").unwrap_or(s)
}

fn ident_names_equal(a: &str, b: &str) -> bool {
    strip_raw_ident(a) == strip_raw_ident(b)
}

fn is_rust_keyword(id: &str) -> bool {
    matches!(
        id,
        "as" | "async"
            | "await"
            | "break"
            | "const"
            | "continue"
            | "crate"
            | "dyn"
            | "else"
            | "enum"
            | "extern"
            | "false"
            | "fn"
            | "for"
            | "if"
            | "impl"
            | "in"
            | "let"
            | "loop"
            | "match"
            | "mod"
            | "move"
            | "mut"
            | "pub"
            | "ref"
            | "return"
            | "self"
            | "Self"
            | "static"
            | "struct"
            | "super"
            | "trait"
            | "true"
            | "type"
            | "unsafe"
            | "use"
            | "where"
            | "while"
            | "yield"
    )
}

fn is_macro_bang_at(toks: &[Tok], ident_idx: usize) -> bool {
    toks.get(ident_idx + 1) == Some(&Tok::Punct("!".to_owned()))
        && matches!(toks.get(ident_idx + 2), Some(Tok::Punct(p)) if matches!(p.as_str(), "(" | "[" | "{"))
}

/// Validates that the argument to `with_env(...)` or `catch_unwind(...)` is
/// directly a closure literal (or, when `allow_bare_path` is true, a bare
/// function path), optionally wrapped directly in `AssertUnwindSafe(...)`.
/// Rejects eagerly evaluated argument expressions such as block expressions
/// (`{ setup(); move |_| ... }`) or helper calls (`make_closure(may_panic())`).
fn extract_direct_guard_arg(
    toks: &[Tok],
    open: usize,
    close: usize,
    allow_bare_path: bool,
    shadowed: &std::collections::HashSet<String>,
    extern_prelude_shadowed: &std::collections::HashSet<String>,
) -> Option<DirectGuardArg> {
    let mut start = open + 1;
    let mut end = close;
    if end > start && toks[end - 1] == Tok::Punct(",".to_owned()) {
        end -= 1;
    }
    if start >= end {
        return None;
    }

    // Optional single `[path::]AssertUnwindSafe(...)` wrapper spanning the
    // entire guard argument (restricted to standard `AssertUnwindSafe` paths).
    let mut wrapper_ident = None;
    if let Some((last_ident, after_path)) = parse_bare_rust_path_end(toks, start, end) {
        if matches!(&toks[last_ident], Tok::Ident(id) if strip_raw_ident(id) == "AssertUnwindSafe")
            && is_valid_assert_unwind_safe_path(
                toks,
                start,
                last_ident,
                shadowed,
                extern_prelude_shadowed,
            )
            && after_path < end
            && toks[after_path] == Tok::Punct("(".to_owned())
            && find_matching(toks, after_path, "(", ")") == Some(end - 1)
        {
            wrapper_ident = Some(last_ident);
            start = after_path + 1;
            end -= 1;
            if end > start && toks[end - 1] == Tok::Punct(",".to_owned()) {
                end -= 1;
            }
            if start >= end {
                return None;
            }
        }
    }

    // Direct closure literal: `[move] || <body>` or `[move] |...| [-> Ret]
    // <body>`.
    let mut p = start;
    if p < end && toks[p] == Tok::Ident("move".to_owned()) {
        p += 1;
    }
    if p < end && toks[p] == Tok::Punct("|".to_owned()) {
        let after_params = if p + 1 < end && toks[p + 1] == Tok::Punct("|".to_owned()) {
            p + 2
        } else {
            let close_bar = find_matching_closure_bar(toks, p, end)?;
            close_bar + 1
        };
        if after_params >= end {
            return None;
        }
        if toks[after_params] == Tok::Punct("->".to_owned()) {
            // Explicit return type on a closure requires a `{ ... }` block body
            // spanning to `end - 1`.
            let mut k = after_params + 1;
            let mut delim_d = 0usize;
            let mut angle_d = 0usize;
            while k < end {
                match &toks[k] {
                    Tok::Punct(s) if matches!(s.as_str(), "(" | "[") => delim_d += 1,
                    Tok::Punct(s) if matches!(s.as_str(), ")" | "]") => {
                        delim_d = delim_d.saturating_sub(1);
                    }
                    Tok::Punct(s) if s == "{" => {
                        if delim_d == 0 && angle_d == 0 {
                            break;
                        }
                        delim_d += 1;
                    }
                    Tok::Punct(s) if s == "}" => {
                        delim_d = delim_d.saturating_sub(1);
                    }
                    Tok::Punct(s) if s == "<" && delim_d == 0 => angle_d += 1,
                    Tok::Punct(s) if s == ">" && delim_d == 0 => {
                        angle_d = angle_d.saturating_sub(1);
                    }
                    _ => {}
                }
                k += 1;
            }
            if k < end
                && toks[k] == Tok::Punct("{".to_owned())
                && find_matching(toks, k, "{", "}") == Some(end - 1)
            {
                return Some(DirectGuardArg::Closure { body_range: (k, end - 1), wrapper_ident });
            }
            return None;
        }
        if toks[after_params] == Tok::Punct("{".to_owned()) {
            if find_matching(toks, after_params, "{", "}") == Some(end - 1) {
                return Some(DirectGuardArg::Closure {
                    body_range: (after_params, end - 1),
                    wrapper_ident,
                });
            }
            return None;
        }
        // Braceless closure body: ensure no extra top-level argument comma
        // follows the closure expression, skipping turbofish `::<...>` spans
        // so `Ok::<_, E>(x)` and `f::<A, B>(x)` are accepted.
        let mut expr_depth = 0usize;
        let mut k = after_params;
        while k < end {
            if expr_depth == 0
                && toks[k] == Tok::Punct("::".to_owned())
                && toks.get(k + 1) == Some(&Tok::Punct("<".to_owned()))
            {
                if let Some(angle_close) = find_matching_angle(toks, k + 1) {
                    if angle_close < end {
                        k = angle_close + 1;
                        continue;
                    }
                }
            }
            match &toks[k] {
                Tok::Punct(s) if matches!(s.as_str(), "(" | "[" | "{") => expr_depth += 1,
                Tok::Punct(s) if matches!(s.as_str(), ")" | "]" | "}") => {
                    expr_depth = expr_depth.saturating_sub(1);
                }
                Tok::Punct(s) if s == "," && expr_depth == 0 => return None,
                _ => {}
            }
            k += 1;
        }
        return Some(DirectGuardArg::Closure {
            body_range: (after_params, end - 1),
            wrapper_ident,
        });
    }

    // Bare function path (for `catch_unwind(helper_fn)`).
    if allow_bare_path {
        if let Some((_, after_path)) = parse_bare_rust_path_end(toks, start, end) {
            if after_path == end {
                return Some(DirectGuardArg::BareFnPath { wrapper_ident });
            }
        }
    }

    None
}

fn prev_tok_allows_closure_start(toks: &[Tok], idx: usize) -> bool {
    if idx == 0 {
        return true;
    }
    match &toks[idx - 1] {
        Tok::Ident(s) => matches!(
            s.as_str(),
            "return"
                | "break"
                | "move"
                | "async"
                | "in"
                | "if"
                | "else"
                | "while"
                | "match"
                | "yield"
        ),
        Tok::Punct(p) => {
            matches!(
                p.as_str(),
                "=" | ";"
                    | ","
                    | "("
                    | "["
                    | "{"
                    | "!"
                    | "!="
                    | "+"
                    | "-"
                    | "*"
                    | "/"
                    | "%"
                    | "<"
                    | "&"
                    | "^"
                    | ":"
            ) || (p == ">" && idx >= 2 && toks[idx - 2] == Tok::Punct("=".to_owned()))
        }
        Tok::Str(_) | Tok::Lit(_) => false,
    }
}

fn prev_tok_ends_expr(toks: &[Tok], idx: usize) -> bool {
    if idx == 0 {
        return false;
    }
    match &toks[idx - 1] {
        Tok::Ident(s) => !matches!(
            s.as_str(),
            "return"
                | "break"
                | "continue"
                | "let"
                | "mut"
                | "ref"
                | "move"
                | "in"
                | "as"
                | "if"
                | "else"
                | "while"
                | "match"
                | "for"
                | "const"
                | "static"
                | "type"
                | "where"
                | "yield"
                | "unsafe"
        ),
        Tok::Punct(p) => {
            matches!(p.as_str(), ")" | "]" | "}")
                || (!p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
        }
        Tok::Str(_) | Tok::Lit(_) => true,
    }
}

fn next_tok_continues_expr_after_block(toks: &[Tok], idx: usize) -> bool {
    match toks.get(idx + 1) {
        None => false,
        Some(Tok::Ident(s)) => matches!(s.as_str(), "else" | "as"),
        Some(Tok::Punct(p)) => matches!(
            p.as_str(),
            "." | "?"
                | "("
                | "["
                | "::"
                | "+"
                | "-"
                | "*"
                | "/"
                | "%"
                | "&"
                | "|"
                | "^"
                | "="
                | "!"
                | "!="
                | "<"
                | ">"
        ),
        Some(Tok::Str(_) | Tok::Lit(_)) => false,
    }
}

/// Validates that `toks[start..=last_ident]` is a standard `AssertUnwindSafe`
/// path (`AssertUnwindSafe`, `panic::AssertUnwindSafe`,
/// `[::]std::panic::AssertUnwindSafe`, or `[::]core::panic::AssertUnwindSafe`)
/// whose head identifier is not shadowed (checking `extern_prelude_shadowed`
/// even for `::`-rooted paths).
fn is_valid_assert_unwind_safe_path(
    toks: &[Tok],
    start: usize,
    last_ident: usize,
    shadowed: &std::collections::HashSet<String>,
    extern_prelude_shadowed: &std::collections::HashSet<String>,
) -> bool {
    let mut p = start;
    let mut leading_colons = false;
    if p < last_ident && toks[p] == Tok::Punct("::".to_owned()) {
        leading_colons = true;
        p += 1;
    }
    let mut segs: Vec<&str> = Vec::new();
    while p < last_ident {
        let Tok::Ident(seg) = &toks[p] else {
            return false;
        };
        if p + 1 >= last_ident || toks[p + 1] != Tok::Punct("::".to_owned()) {
            return false;
        }
        segs.push(strip_raw_ident(seg));
        p += 2;
    }
    let valid = (!leading_colons && (segs.is_empty() || segs == ["panic"]))
        || segs == ["std", "panic"]
        || segs == ["core", "panic"];
    if !valid {
        return false;
    }
    let head = segs.first().copied().unwrap_or("AssertUnwindSafe");
    if leading_colons {
        if extern_prelude_shadowed.contains(head) {
            return false;
        }
    } else if shadowed.contains(head) {
        return false;
    }
    true
}

const GUARD_SHADOW_NAMES: &[&str] = &["catch_unwind", "AssertUnwindSafe", "panic", "std", "core"];
const JNI_TYPE_SHADOW_NAMES: &[&str] = &[
    "JNIEnv",
    "EnvUnowned",
    "JClass",
    "jclass",
    "JObject",
    "jobject",
    "JString",
    "jstring",
    "JByteArray",
    "jbyteArray",
    "JIntArray",
    "jintArray",
    "JLongArray",
    "jlongArray",
    "JObjectArray",
    "jobjectArray",
    "JBooleanArray",
    "jbooleanArray",
    "JCharArray",
    "jcharArray",
    "JShortArray",
    "jshortArray",
    "JFloatArray",
    "jfloatArray",
    "JDoubleArray",
    "jdoubleArray",
    "JArray",
    "jarray",
    "JPrimitiveArray",
    "JThrowable",
    "jthrowable",
    "jboolean",
    "jbyte",
    "jchar",
    "jshort",
    "jint",
    "jlong",
    "jfloat",
    "jdouble",
    "jni",
    "jni_sys",
];

/// Collects hoisted item-level shadow names at depth 0 of a lexical scope
/// (file, `mod`, `impl`, or function body), resolving non-`use` items first
/// and then evaluating `use` statements to a fixed point so order-independent
/// item declarations and shadowed `std`/`core` crates are handled accurately.
fn collect_hoisted_item_shadows(
    toks: &[Tok],
    inherited: &std::collections::HashSet<String>,
    inherited_extern_prelude: &std::collections::HashSet<String>,
    mut record_extern_prelude: Option<&mut std::collections::HashSet<String>>,
) -> (std::collections::HashSet<String>, std::collections::HashSet<String>) {
    let mut local_non_use: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut use_indices: Vec<usize> = Vec::new();
    let mut idx = 0usize;
    while idx < toks.len() {
        // Skip `#[...]` and `#![...]` attributes.
        if toks[idx] == Tok::Punct("#".to_owned()) {
            let bracket_idx = if toks.get(idx + 1) == Some(&Tok::Punct("!".to_owned())) {
                idx + 2
            } else {
                idx + 1
            };
            if toks.get(bracket_idx) == Some(&Tok::Punct("[".to_owned())) {
                if let Some(end) = find_matching(toks, bracket_idx, "[", "]") {
                    idx = end + 1;
                    continue;
                }
            }
        }
        // Skip nested `(...)`, `[...]`, `{...}` so inner blocks and sibling
        // modules do not leak into this scope.
        if let Tok::Punct(p) = &toks[idx] {
            let close = match p.as_str() {
                "(" => Some(")"),
                "[" => Some("]"),
                "{" => Some("}"),
                _ => None,
            };
            if let Some(c) = close {
                if let Some(end) = find_matching(toks, idx, p, c) {
                    idx = end + 1;
                    continue;
                }
            }
        }
        let after_dot_or_path =
            idx > 0 && matches!(&toks[idx - 1], Tok::Punct(p) if p == "." || p == "::");
        if !after_dot_or_path {
            if let Tok::Ident(kw) = &toks[idx] {
                if kw == "const" {
                    // Distinguish `const NAME: T = ...;` from `*const T` raw
                    // pointers, `const fn`, `const unsafe`, and `const {...}`.
                    let after_star = idx > 0 && toks[idx - 1] == Tok::Punct("*".to_owned());
                    if !after_star {
                        if let Some(Tok::Ident(id)) = toks.get(idx + 1) {
                            if !is_rust_keyword(id)
                                && toks.get(idx + 2) == Some(&Tok::Punct(":".to_owned()))
                            {
                                local_non_use.insert(strip_raw_ident(id).to_owned());
                            }
                        }
                    }
                } else if kw == "static" {
                    let mut name_idx = idx + 1;
                    if toks.get(name_idx) == Some(&Tok::Ident("mut".to_owned())) {
                        name_idx += 1;
                    }
                    if let Some(Tok::Ident(id)) = toks.get(name_idx) {
                        if !is_rust_keyword(id)
                            && toks.get(name_idx + 1) == Some(&Tok::Punct(":".to_owned()))
                        {
                            local_non_use.insert(strip_raw_ident(id).to_owned());
                        }
                    }
                } else if matches!(kw.as_str(), "fn" | "mod" | "struct" | "enum" | "type" | "trait")
                {
                    if let Some(Tok::Ident(id)) = toks.get(idx + 1) {
                        if !is_rust_keyword(id) {
                            let norm = strip_raw_ident(id).to_owned();
                            if kw == "mod"
                                && matches!(norm.as_str(), "std" | "core" | "jni" | "jni_sys")
                            {
                                if let Some(ep) = record_extern_prelude.as_deref_mut() {
                                    ep.insert(norm.clone());
                                }
                            }
                            local_non_use.insert(norm);
                        }
                    }
                } else if kw == "union" {
                    if let Some(Tok::Ident(id)) = toks.get(idx + 1) {
                        let is_union_item = !is_rust_keyword(id)
                            && matches!(
                                toks.get(idx + 2),
                                Some(Tok::Punct(p)) if p == "{" || p == "<"
                            )
                            || toks.get(idx + 2) == Some(&Tok::Ident("where".to_owned()));
                        if is_union_item {
                            local_non_use.insert(strip_raw_ident(id).to_owned());
                        }
                    }
                } else if kw == "extern" {
                    if toks.get(idx + 1) == Some(&Tok::Ident("crate".to_owned())) {
                        if let Some(Tok::Ident(c_name)) = toks.get(idx + 2) {
                            let c_norm = strip_raw_ident(c_name);
                            if toks.get(idx + 3) == Some(&Tok::Ident("as".to_owned())) {
                                if let Some(Tok::Ident(alias)) = toks.get(idx + 4) {
                                    let a_norm = strip_raw_ident(alias);
                                    if a_norm != "_"
                                        && !(a_norm == c_norm && matches!(c_norm, "std" | "core"))
                                    {
                                        local_non_use.insert(a_norm.to_owned());
                                        if let Some(ep) = record_extern_prelude.as_deref_mut() {
                                            ep.insert(a_norm.to_owned());
                                        }
                                    }
                                }
                            } else if !matches!(c_norm, "std" | "core") {
                                local_non_use.insert(c_norm.to_owned());
                                if let Some(ep) = record_extern_prelude.as_deref_mut() {
                                    ep.insert(c_norm.to_owned());
                                }
                            }
                        }
                    } else {
                        // `extern ["<abi>"] { fn ...; static ...; }` exposes
                        // its declarations directly in this scope.
                        let mut j = idx + 1;
                        if matches!(toks.get(j), Some(Tok::Str(_))) {
                            j += 1;
                        }
                        if toks.get(j) == Some(&Tok::Punct("{".to_owned())) {
                            if let Some(end) = find_matching(toks, j, "{", "}") {
                                let (_, ext_items) = collect_hoisted_item_shadows(
                                    &toks[j + 1..end],
                                    inherited,
                                    inherited_extern_prelude,
                                    None,
                                );
                                local_non_use.extend(ext_items);
                                idx = end + 1;
                                continue;
                            }
                        }
                    }
                } else if kw == "use" {
                    use_indices.push(idx);
                    let mut end = idx + 1;
                    let mut brace_depth = 0usize;
                    while end < toks.len() {
                        match &toks[end] {
                            Tok::Punct(p) if p == "{" => brace_depth += 1,
                            Tok::Punct(p) if p == "}" => {
                                brace_depth = brace_depth.saturating_sub(1);
                            }
                            Tok::Punct(p) if p == ";" && brace_depth == 0 => break,
                            _ => {}
                        }
                        end += 1;
                    }
                    idx = (end + 1).min(toks.len());
                    continue;
                }
            }
        }
        idx += 1;
    }

    let mut effective_extern_prelude = inherited_extern_prelude.clone();
    if let Some(ep) = record_extern_prelude.as_deref() {
        effective_extern_prelude.extend(ep.iter().cloned());
    }
    let mut all = inherited.clone();
    all.extend(local_non_use.iter().cloned());
    loop {
        let before = all.len();
        for &u_idx in &use_indices {
            record_use_guard_shadows(toks, u_idx, &mut all, &effective_extern_prelude);
        }
        if all.len() == before {
            break;
        }
    }
    (all, local_non_use)
}

/// Collects identifier names bound in a depth-0 `let` pattern (before `=`,
/// top-level `:`, or `;`), skipping qualified path prefixes (`std::...`),
/// tuple/struct constructors (`Wrapping(...)`), and struct field labels.
fn collect_let_pattern_bindings(
    toks: &[Tok],
    let_idx: usize,
    out: &mut std::collections::HashSet<String>,
) {
    let mut k = let_idx + 1;
    let mut p_depth = 0usize;
    while k < toks.len() {
        match &toks[k] {
            Tok::Punct(p) if matches!(p.as_str(), "(" | "[" | "{") => p_depth += 1,
            Tok::Punct(p) if matches!(p.as_str(), ")" | "]" | "}") => {
                p_depth = p_depth.saturating_sub(1);
            }
            Tok::Punct(p) if p_depth == 0 && matches!(p.as_str(), "=" | ":" | ";") => break,
            Tok::Ident(id) if !is_rust_keyword(id) => {
                let after_path_or_dot = k > let_idx + 1
                    && matches!(&toks[k - 1], Tok::Punct(p) if p == "." || p == "::");
                let before_path_or_ctor = matches!(
                    toks.get(k + 1),
                    Some(Tok::Punct(p)) if matches!(p.as_str(), "::" | "(" | "{")
                );
                let is_field_label =
                    p_depth > 0 && toks.get(k + 1) == Some(&Tok::Punct(":".to_owned()));
                if !after_path_or_dot && !before_path_or_ctor && !is_field_label {
                    out.insert(strip_raw_ident(id).to_owned());
                }
            }
            _ => {}
        }
        k += 1;
    }
}

/// Records any `use` bindings at depth 0 that could shadow `catch_unwind`,
/// `AssertUnwindSafe`, `panic`, `std`, or `core` (exempting genuine unaliased
/// imports from `[::]{std,core}::panic` only when the leading `std`/`core`
/// root is not shadowed).
fn record_use_guard_shadows(
    toks: &[Tok],
    use_idx: usize,
    shadowed: &mut std::collections::HashSet<String>,
    extern_prelude_shadowed: &std::collections::HashSet<String>,
) {
    let mut end = use_idx + 1;
    let mut brace_depth = 0usize;
    while end < toks.len() {
        match &toks[end] {
            Tok::Punct(p) if p == "{" => brace_depth += 1,
            Tok::Punct(p) if p == "}" => brace_depth = brace_depth.saturating_sub(1),
            Tok::Punct(p) if p == ";" && brace_depth == 0 => break,
            _ => {}
        }
        end += 1;
    }
    let slice = &toks[use_idx + 1..end];
    if slice.is_empty() {
        return;
    }
    // Check if this is an exact unaliased import from `[::](std|core)::panic`
    // whose leading `std`/`core` segment is not shadowed.
    let has_as_or_glob =
        slice.iter().any(|t| *t == Tok::Ident("as".to_owned()) || *t == Tok::Punct("*".to_owned()));
    if !has_as_or_glob {
        let mut p = 0usize;
        let leading_colons = slice.get(p) == Some(&Tok::Punct("::".to_owned()));
        if leading_colons {
            p += 1;
        }
        let head_std_or_core = match slice.get(p) {
            Some(Tok::Ident(s)) if matches!(strip_raw_ident(s), "std" | "core") => {
                Some(strip_raw_ident(s))
            }
            _ => None,
        };
        let head_unshadowed = head_std_or_core.is_some_and(|head| {
            if leading_colons {
                !extern_prelude_shadowed.contains(head)
            } else {
                !shadowed.contains(head)
            }
        });
        if head_unshadowed
            && slice.get(p + 1) == Some(&Tok::Punct("::".to_owned()))
            && matches!(slice.get(p + 2), Some(Tok::Ident(s)) if strip_raw_ident(s) == "panic")
        {
            if p + 3 == slice.len() {
                // `use std::panic;` imports genuine `panic`.
                return;
            }
            if slice.get(p + 3) == Some(&Tok::Punct("::".to_owned())) {
                let tail = &slice[p + 4..];
                let genuine_leaf = |s: &str| {
                    matches!(strip_raw_ident(s), "catch_unwind" | "AssertUnwindSafe" | "self")
                };
                if tail.len() == 1 && matches!(&tail[0], Tok::Ident(s) if genuine_leaf(s)) {
                    return;
                }
                if tail.first() == Some(&Tok::Punct("{".to_owned()))
                    && tail.last() == Some(&Tok::Punct("}".to_owned()))
                    && tail[1..tail.len() - 1].iter().all(|t| match t {
                        Tok::Ident(s) => genuine_leaf(s),
                        Tok::Punct(p) => p == ",",
                        _ => false,
                    })
                {
                    return;
                }
            }
        }
        // Genuine unaliased imports from `[::](jni|jni_sys)::...` do not shadow
        // JNI types (as long as the leading `jni`/`jni_sys` crate is not
        // shadowed and no guard identifier is imported).
        let head_jni = match slice.get(p) {
            Some(Tok::Ident(s)) if matches!(strip_raw_ident(s), "jni" | "jni_sys") => {
                Some(strip_raw_ident(s))
            }
            _ => None,
        };
        let jni_unshadowed = head_jni.is_some_and(|head| {
            if leading_colons {
                !extern_prelude_shadowed.contains(head)
            } else {
                !shadowed.contains(head)
            }
        });
        let mentions_guard = slice.iter().any(
            |t| matches!(t, Tok::Ident(s) if GUARD_SHADOW_NAMES.contains(&strip_raw_ident(s))),
        );
        if jni_unshadowed && !mentions_guard {
            record_jni_env_use_provenance(&slice[p..], false, false, shadowed);
            return;
        }
    }
    // Any other `use` at depth 0: glob shadows all guard names (and JNI type
    // names unless from an unshadowed `jni`/`jni_sys` crate); explicit aliases
    // (`as <ident>`) and leaf identifiers shadow their bound names.
    if slice.iter().any(|t| *t == Tok::Punct("*".to_owned())) {
        for &g in GUARD_SHADOW_NAMES {
            shadowed.insert(g.to_owned());
        }
        let mut p = 0usize;
        let leading_colons = slice.get(p) == Some(&Tok::Punct("::".to_owned()));
        if leading_colons {
            p += 1;
        }
        let is_genuine_jni_glob = match slice.get(p) {
            Some(Tok::Ident(s)) if matches!(strip_raw_ident(s), "jni" | "jni_sys") => {
                let head = strip_raw_ident(s);
                if leading_colons {
                    !extern_prelude_shadowed.contains(head)
                } else {
                    !shadowed.contains(head)
                }
            }
            _ => false,
        };
        if is_genuine_jni_glob {
            record_jni_env_use_provenance(&slice[p..], false, false, shadowed);
        } else {
            for &t in JNI_TYPE_SHADOW_NAMES {
                shadowed.insert(t.to_owned());
            }
        }
        return;
    }
    let mut k = 0usize;
    let mut group_parent: Vec<Option<String>> = Vec::new();
    while k < slice.len() {
        match &slice[k] {
            Tok::Punct(p) if p == "{" => {
                let parent = if k >= 2 && slice[k - 1] == Tok::Punct("::".to_owned()) {
                    if let Tok::Ident(seg) = &slice[k - 2] {
                        Some(strip_raw_ident(seg).to_owned())
                    } else {
                        None
                    }
                } else {
                    None
                };
                group_parent.push(parent);
            }
            Tok::Punct(p) if p == "}" => {
                group_parent.pop();
            }
            Tok::Ident(s) if s == "as" => {
                if let Some(Tok::Ident(alias)) = slice.get(k + 1) {
                    shadowed.insert(strip_raw_ident(alias).to_owned());
                }
                k += 2;
                continue;
            }
            Tok::Ident(id) => {
                let at_leaf = match slice.get(k + 1) {
                    None => true,
                    Some(Tok::Punct(p)) if p == "," || p == "}" => true,
                    _ => false,
                };
                if at_leaf {
                    if id == "self" {
                        if let Some(Some(parent)) = group_parent.last() {
                            shadowed.insert(parent.clone());
                        }
                    } else if !is_rust_keyword(id) {
                        shadowed.insert(strip_raw_ident(id).to_owned());
                    }
                }
            }
            _ => {}
        }
        k += 1;
    }
}

/// Resolves an export's `env` parameter in `--rust-jni-src` mode using import
/// provenance recorded in `scope_shadows` (`@jni_env_raw` vs `@jni_env_safe`).
///
/// When unqualified `JNIEnv` is imported from `jni::sys` / `jni_sys`, only
/// `*mut JNIEnv` is accepted (by-value `JNIEnv` is rejected as one indirection
/// short of `JNIEnv*`). When imported from `jni` (outside `sys`), only
/// by-value `JNIEnv` is accepted (`*mut JNIEnv` is rejected). Conflicting
/// imports fail closed as ambiguous.
fn parse_source_env_param(
    ty: &str,
    scope_shadows: &std::collections::HashSet<String>,
) -> RustJniEnvKind {
    let trimmed = ty.trim();
    let has_raw = scope_shadows.contains("@jni_env_raw");
    let has_safe = scope_shadows.contains("@jni_env_safe");

    if let Some(rest) = strip_raw_mut_ptr_prefix(trimmed) {
        if let Some(parsed) = parse_strict_path_type(rest) {
            if parsed.segments.len() == 1 && parsed.last_segment() == "JNIEnv" {
                if has_raw && has_safe {
                    return RustJniEnvKind::Other(format!("ambiguous:{trimmed}"));
                }
                if has_safe {
                    return RustJniEnvKind::Other(format!("safe-wrapper-ptr:{trimmed}"));
                }
            }
        }
        return RustJniEnvKind::parse(trimmed);
    }

    if let Some(parsed) = parse_strict_path_type(trimmed) {
        if parsed.segments.len() == 1 && parsed.last_segment() == "JNIEnv" {
            if has_raw && has_safe {
                return RustJniEnvKind::Other(format!("ambiguous:{trimmed}"));
            }
            if has_raw {
                return RustJniEnvKind::Other(format!("raw-by-value:{trimmed}"));
            }
        }
    }

    RustJniEnvKind::parse(trimmed)
}

/// Records whether a genuine unaliased `jni::...` or `jni_sys::...` `use` tree
/// imports `JNIEnv` from raw `jni_sys` / `jni::sys` (`@jni_env_raw`) or from
/// the safe `jni` crate (`@jni_env_safe`).
fn record_jni_env_use_provenance(
    slice: &[Tok],
    mut is_raw: bool,
    mut in_submod: bool,
    out_shadows: &mut std::collections::HashSet<String>,
) {
    // Split top-level `,`-separated branches inside a use-group.
    let mut start = 0usize;
    let mut depth = 0usize;
    let mut branches: Vec<&[Tok]> = Vec::new();
    for (idx, tok) in slice.iter().enumerate() {
        match tok {
            Tok::Punct(p) if p == "{" => depth += 1,
            Tok::Punct(p) if p == "}" => depth = depth.saturating_sub(1),
            Tok::Punct(p) if p == "," && depth == 0 => {
                if idx > start {
                    branches.push(&slice[start..idx]);
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    if start < slice.len() {
        branches.push(&slice[start..]);
    }
    if branches.len() > 1 {
        for br in branches {
            record_jni_env_use_provenance(br, is_raw, in_submod, out_shadows);
        }
        return;
    }

    let mut k = 0usize;
    let mut saw_crate_root = false;
    while k < slice.len() {
        match &slice[k] {
            Tok::Punct(p) if p == "::" => {
                k += 1;
            }
            Tok::Punct(p) if p == "{" => {
                if let Some(close) = find_matching(slice, k, "{", "}") {
                    record_jni_env_use_provenance(
                        &slice[k + 1..close],
                        is_raw,
                        in_submod,
                        out_shadows,
                    );
                    return;
                }
                return;
            }
            Tok::Punct(p) if p == "*" => {
                // `jni_sys::*` and `jni::sys::*` export raw `JNIEnv`;
                // `jni::*` (root only, not `jni::objects::*`) exports safe
                // `JNIEnv`.
                if is_raw {
                    out_shadows.insert("@jni_env_raw".to_owned());
                } else if !in_submod {
                    out_shadows.insert("@jni_env_safe".to_owned());
                }
                return;
            }
            Tok::Ident(s) => {
                let seg = strip_raw_ident(s);
                let next_is_colon = slice.get(k + 1) == Some(&Tok::Punct("::".to_owned()));
                if next_is_colon {
                    if seg == "jni_sys" || seg == "sys" {
                        is_raw = true;
                        in_submod = false;
                    } else if seg == "jni" && !saw_crate_root {
                        saw_crate_root = true;
                    } else {
                        in_submod = true;
                    }
                    k += 2;
                    continue;
                }
                // Leaf item: check for optional `as <alias>`.
                let bound_name = if slice.get(k + 1) == Some(&Tok::Ident("as".to_owned())) {
                    match slice.get(k + 2) {
                        Some(Tok::Ident(alias)) => Some(strip_raw_ident(alias)),
                        _ => None,
                    }
                } else {
                    Some(seg)
                };
                if bound_name == Some("JNIEnv") {
                    if is_raw {
                        out_shadows.insert("@jni_env_raw".to_owned());
                    } else {
                        out_shadows.insert("@jni_env_safe".to_owned());
                    }
                }
                return;
            }
            _ => {
                k += 1;
            }
        }
    }
}

/// Validates that a `catch_unwind` call at `idx` is either a bare
/// `catch_unwind(...)` call or an exact `std::panic::catch_unwind`,
/// `::std::panic::catch_unwind`, or `panic::catch_unwind` path (rejecting
/// method calls like `wrapper.catch_unwind(...)`, unrelated module paths like
/// `my_mod::catch_unwind(...)`, and shadowed head identifiers).
fn is_valid_catch_unwind_path(
    toks: &[Tok],
    idx: usize,
    shadowed: &std::collections::HashSet<String>,
    extern_prelude_shadowed: &std::collections::HashSet<String>,
) -> bool {
    if idx == 0 {
        return !shadowed.contains("catch_unwind");
    }
    if toks[idx - 1] == Tok::Punct(".".to_owned()) {
        return false;
    }
    if toks[idx - 1] != Tok::Punct("::".to_owned()) {
        return !shadowed.contains("catch_unwind");
    }
    let mut segs: Vec<&str> = Vec::new();
    let mut p = idx;
    while p >= 2 && toks[p - 1] == Tok::Punct("::".to_owned()) {
        if let Tok::Ident(seg) = &toks[p - 2] {
            segs.push(strip_raw_ident(seg));
            p -= 2;
        } else {
            return false;
        }
    }
    let mut leading_colons = false;
    if p >= 1 && toks[p - 1] == Tok::Punct("::".to_owned()) {
        leading_colons = true;
        p -= 1;
    }
    if p >= 1 {
        if let Tok::Punct(prev) = &toks[p - 1] {
            if matches!(prev.as_str(), ">" | ")" | "]" | "::") {
                return false;
            }
        }
    }
    segs.reverse();
    let valid = (!leading_colons && segs == ["panic"]) || segs == ["std", "panic"];
    if !valid {
        return false;
    }
    let head = segs.first().copied().unwrap_or("catch_unwind");
    if leading_colons {
        if extern_prelude_shadowed.contains(head) {
            return false;
        }
    } else if shadowed.contains(head) {
        return false;
    }
    true
}

fn path_start_before(toks: &[Tok], ident_idx: usize) -> usize {
    let mut start = ident_idx;
    while start >= 2
        && toks[start - 1] == Tok::Punct("::".to_owned())
        && matches!(&toks[start - 2], Tok::Ident(_))
    {
        start -= 2;
    }
    if start >= 1 && toks[start - 1] == Tok::Punct("::".to_owned()) {
        start -= 1;
    }
    start
}

fn analyze_rust_body(
    toks: &[Tok],
    export_symbol: &str,
    env_param: &RustJniEnvKind,
    env_param_name: Option<&str>,
    param_names: &std::collections::HashSet<String>,
    enclosing_shadows: &std::collections::HashSet<String>,
    extern_prelude_shadows: &std::collections::HashSet<String>,
) -> (PanicAnalysis, Vec<CppJniLookup>, Vec<CppJniRegistration>) {
    let mut guard = PanicGuardKind::None;
    let mut guard_ranges: Vec<(usize, usize)> = Vec::new();
    let mut registrations: Vec<CppJniRegistration> = Vec::new();
    let mut guard_call_starts: Vec<usize> = Vec::new();
    let mut guard_call_closes: Vec<usize> = Vec::new();
    let mut guard_meta_spans: Vec<(usize, usize)> = Vec::new();
    let mut panic_sites = Vec::new();
    let mut has_fallible_outside_guard = false;
    let mut lookups = Vec::new();

    // Pre-collect hoisted item-level shadows across the enclosing scope and
    // the entire function body before Pass 1 (while keeping `let` bindings
    // sequential inside Pass 1).
    let (mut shadowed_guard_names, body_hoisted_items) =
        collect_hoisted_item_shadows(toks, enclosing_shadows, extern_prelude_shadows, None);
    let mut env_shadowed = env_param_name
        .is_some_and(|env_name| body_hoisted_items.contains(strip_raw_ident(env_name)));

    // Pass 1: find top-level catching / non-catching guard call spans
    // (including turbofish invocations such as `env.with_env::<_, _, E>(...)`).
    // Skips `#[...]` / `#![...]` attributes, scans sequentially so nested or
    // argument-position `with_env_no_catch` is never skipped, restricts
    // `guard_ranges` strictly to closure bodies, and tracks depth-0 braceless
    // closures, short-circuiting `&&`/`||`, `else` chains, block-statement
    // boundaries, and post-`return` dead code so conditional or unreached
    // guards cannot forge dominance while block-terminated early returns do not
    // poison subsequent dominating guards.
    let mut depth = 0usize;
    let mut depth0_in_closure = false;
    let mut depth0_shortcircuit_or_else = false;
    let mut depth0_block_stmt = false;
    let mut in_depth0_return = false;
    let mut after_depth0_return = false;
    let mut idx = 0usize;
    while idx < toks.len() {
        if toks[idx] == Tok::Punct("#".to_owned()) {
            let bracket_idx = if toks.get(idx + 1) == Some(&Tok::Punct("!".to_owned())) {
                idx + 2
            } else {
                idx + 1
            };
            if toks.get(bracket_idx) == Some(&Tok::Punct("[".to_owned())) {
                if let Some(end) = find_matching(toks, bracket_idx, "[", "]") {
                    idx = end + 1;
                    continue;
                }
            }
        }
        if depth == 0 {
            // `;` ends the current top-level statement.
            if toks[idx] == Tok::Punct(";".to_owned()) {
                depth0_in_closure = false;
                depth0_shortcircuit_or_else = false;
                depth0_block_stmt = false;
                if in_depth0_return {
                    after_depth0_return = true;
                    in_depth0_return = false;
                }
                idx += 1;
                continue;
            }
            // `||` at depth 0 is either logical OR (after an expression) or a
            // braceless empty closure (in expression-start position).
            if toks[idx] == Tok::Punct("|".to_owned())
                && toks.get(idx + 1) == Some(&Tok::Punct("|".to_owned()))
            {
                if prev_tok_ends_expr(toks, idx) {
                    depth0_shortcircuit_or_else = true;
                } else {
                    depth0_in_closure = true;
                }
                idx += 2;
                continue;
            }
            // `&&` at depth 0 after a value is short-circuiting AND.
            if toks[idx] == Tok::Punct("&".to_owned())
                && toks.get(idx + 1) == Some(&Tok::Punct("&".to_owned()))
                && prev_tok_ends_expr(toks, idx)
            {
                depth0_shortcircuit_or_else = true;
                idx += 2;
                continue;
            }
            // `|...|` at depth 0 in expression-start position is a closure.
            // Fail closed into `depth0_in_closure` even if the closing `|`
            // cannot be matched so malformed/exotic closure param lists never
            // forge guard dominance.
            if toks[idx] == Tok::Punct("|".to_owned()) && prev_tok_allows_closure_start(toks, idx) {
                depth0_in_closure = true;
                if let Some(close_bar) = find_matching_closure_bar(toks, idx, toks.len()) {
                    idx = close_bar + 1;
                    continue;
                }
            }
            // Track depth-0 sequential `let` bindings and block-statement
            // keywords (`if`/`while`/`for`/`match`/`loop` and `else` chains).
            if let Tok::Ident(kw) = &toks[idx] {
                if kw == "let" {
                    let mut bound = std::collections::HashSet::new();
                    collect_let_pattern_bindings(toks, idx, &mut bound);
                    if let Some(env_name) = env_param_name {
                        if bound.contains(strip_raw_ident(env_name)) {
                            env_shadowed = true;
                        }
                    }
                    shadowed_guard_names.extend(bound);
                }
                if kw == "else" {
                    depth0_shortcircuit_or_else = true;
                    if !depth0_in_closure {
                        depth0_block_stmt = true;
                    }
                } else if !depth0_in_closure
                    && matches!(kw.as_str(), "if" | "while" | "for" | "match" | "loop")
                {
                    depth0_block_stmt = true;
                }
            }
            let depth0_conditional = depth0_in_closure || depth0_shortcircuit_or_else;
            if !depth0_conditional && toks[idx] == Tok::Ident("return".to_owned()) {
                in_depth0_return = true;
            }
        }
        match &toks[idx] {
            Tok::Punct(p) if matches!(p.as_str(), "(" | "[" | "{") => {
                depth += 1;
            }
            Tok::Punct(p) if matches!(p.as_str(), ")" | "]" | "}") => {
                let closing_depth0_brace = p == "}" && depth == 1;
                depth = depth.saturating_sub(1);
                if closing_depth0_brace
                    && depth0_block_stmt
                    && !depth0_in_closure
                    && !next_tok_continues_expr_after_block(toks, idx)
                {
                    depth0_shortcircuit_or_else = false;
                    depth0_block_stmt = false;
                }
            }
            Tok::Ident(id) => {
                let depth0_conditional = depth0_in_closure || depth0_shortcircuit_or_else;
                let top_level_unconditional =
                    depth == 0 && !depth0_conditional && !after_depth0_return;
                if strip_raw_ident(id) == "with_env_no_catch"
                    && call_open_paren(toks, idx).is_some()
                {
                    guard = PanicGuardKind::EnvUnownedWithEnvNoCatch;
                } else if top_level_unconditional
                    && strip_raw_ident(id) == "with_env"
                    && !env_shadowed
                    && env_param == &RustJniEnvKind::EnvUnowned
                    && env_param_name.is_some_and(|env_name| {
                        idx >= 2
                            && toks[idx - 1] == Tok::Punct(".".to_owned())
                            && matches!(&toks[idx - 2], Tok::Ident(rcv) if ident_names_equal(rcv, env_name))
                            && (idx < 3
                                || !matches!(
                                    &toks[idx - 3],
                                    Tok::Punct(p) if p == "." || p == "::"
                                ))
                    })
                {
                    if let Some(open) = call_open_paren(toks, idx) {
                        if let Some(close) = find_matching(toks, open, "(", ")") {
                            if let Some(arg) = extract_direct_guard_arg(
                                toks,
                                open,
                                close,
                                false,
                                &shadowed_guard_names,
                                extern_prelude_shadows,
                            ) {
                                if guard != PanicGuardKind::EnvUnownedWithEnvNoCatch {
                                    guard = PanicGuardKind::EnvUnownedWithEnv;
                                }
                                guard_call_starts.push(idx);
                                guard_call_closes.push(close);
                                guard_meta_spans.push((idx.saturating_sub(2), open));
                                match arg {
                                    DirectGuardArg::Closure { body_range, wrapper_ident } => {
                                        if let Some(w) = wrapper_ident {
                                            guard_call_starts.push(w);
                                            guard_meta_spans.push((path_start_before(toks, w), w));
                                        }
                                        if open + 1 < body_range.0
                                            && !toks[open + 1..body_range.0]
                                                .iter()
                                                .any(|t| t == &Tok::Punct("{".to_owned()))
                                        {
                                            guard_meta_spans.push((open + 1, body_range.0 - 1));
                                        }
                                        guard_ranges.push(body_range);
                                    }
                                    DirectGuardArg::BareFnPath { wrapper_ident } => {
                                        if let Some(w) = wrapper_ident {
                                            guard_call_starts.push(w);
                                            guard_meta_spans.push((path_start_before(toks, w), w));
                                        }
                                        if open + 1 < close {
                                            guard_meta_spans.push((open + 1, close - 1));
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else if top_level_unconditional
                    && strip_raw_ident(id) == "catch_unwind"
                    && is_valid_catch_unwind_path(
                        toks,
                        idx,
                        &shadowed_guard_names,
                        extern_prelude_shadows,
                    )
                {
                    if let Some(open) = call_open_paren(toks, idx) {
                        if let Some(close) = find_matching(toks, open, "(", ")") {
                            if let Some(arg) = extract_direct_guard_arg(
                                toks,
                                open,
                                close,
                                true,
                                &shadowed_guard_names,
                                extern_prelude_shadows,
                            ) {
                                if guard == PanicGuardKind::None {
                                    guard = PanicGuardKind::CatchUnwind;
                                }
                                guard_call_starts.push(idx);
                                guard_call_closes.push(close);
                                guard_meta_spans.push((path_start_before(toks, idx), open));
                                match arg {
                                    DirectGuardArg::Closure { body_range, wrapper_ident } => {
                                        if let Some(w) = wrapper_ident {
                                            guard_call_starts.push(w);
                                            guard_meta_spans.push((path_start_before(toks, w), w));
                                        }
                                        if open + 1 < body_range.0
                                            && !toks[open + 1..body_range.0]
                                                .iter()
                                                .any(|t| t == &Tok::Punct("{".to_owned()))
                                        {
                                            guard_meta_spans.push((open + 1, body_range.0 - 1));
                                        }
                                        guard_ranges.push(body_range);
                                    }
                                    DirectGuardArg::BareFnPath { wrapper_ident } => {
                                        if let Some(w) = wrapper_ident {
                                            guard_call_starts.push(w);
                                            guard_meta_spans.push((path_start_before(toks, w), w));
                                        }
                                        if open + 1 < close {
                                            guard_meta_spans.push((open + 1, close - 1));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        idx += 1;
    }

    let has_valid_guard = !guard_call_starts.is_empty();
    let in_guard = |idx: usize| -> bool { guard_ranges.iter().any(|&(s, e)| idx >= s && idx <= e) };
    let is_guard_meta =
        |idx: usize| -> bool { guard_meta_spans.iter().any(|&(s, e)| idx >= s && idx <= e) };
    let is_safe_post_guard_combinator = |idx: usize| -> bool {
        if idx < 2 || toks.get(idx - 1) != Some(&Tok::Punct(".".to_owned())) {
            return false;
        }
        matches!(
            toks.get(idx),
            Some(Tok::Ident(id))
                if matches!(
                    id.as_str(),
                    "resolve" | "unwrap_or" | "unwrap_or_default" | "is_ok" | "is_err" | "ok"
                )
        ) && guard_call_closes.iter().any(|&close| close + 2 == idx)
    };

    // Pass 2: detect explicit panic sites, conservative outside-guard fallible
    // operations (including implicit `Drop` from struct/unit-struct literals or
    // unknown values and `Deref` via field access), and static/dynamic JNI
    // lookups, skipping body attributes (`#[...]` / `#![...]`).
    let mut safe_locals: std::collections::HashSet<String> = param_names.clone();
    let mut i = 0;
    while i < toks.len() {
        // Skip inner/outer attributes (`#![...]` and `#[...]`).
        if toks[i] == Tok::Punct("#".to_owned()) {
            let bracket_idx =
                if toks.get(i + 1) == Some(&Tok::Punct("!".to_owned())) { i + 2 } else { i + 1 };
            if toks.get(bracket_idx) == Some(&Tok::Punct("[".to_owned())) {
                if let Some(end) = find_matching(toks, bracket_idx, "[", "]") {
                    i = end + 1;
                    continue;
                }
            }
        }
        // Consume `||` (logical OR or empty closure) as a single unit so the
        // second `|` is never misclassified as a closure-parameter opener or
        // binary `BitOr` (skipping the middle operand of `a || f() || b`).
        if toks[i] == Tok::Punct("|".to_owned())
            && toks.get(i + 1) == Some(&Tok::Punct("|".to_owned()))
        {
            i += 2;
            continue;
        }
        // Skip closure parameter lists (`|x|`, `|_|`, `|a: T, b: U|`) so
        // closing `|` bars are never misclassified as binary `BitOr`.
        if toks[i] == Tok::Punct("|".to_owned())
            && !prev_tok_ends_expr(toks, i)
            && prev_tok_allows_closure_start(toks, i)
        {
            if let Some(close_bar) = find_matching_closure_bar(toks, i, toks.len()) {
                i = close_bar + 1;
                continue;
            }
        }
        // Outside the catching guard, skip `use ...;` items so imported module
        // paths are not mistaken for value expressions.
        if has_valid_guard && !in_guard(i) && toks[i] == Tok::Ident("use".to_owned()) {
            let mut j = i + 1;
            let mut d = 0usize;
            while j < toks.len() {
                match &toks[j] {
                    Tok::Punct(p) if matches!(p.as_str(), "(" | "[" | "{") => d += 1,
                    Tok::Punct(p) if matches!(p.as_str(), ")" | "]" | "}") => {
                        d = d.saturating_sub(1);
                    }
                    Tok::Punct(p) if p == ";" && d == 0 => {
                        j += 1;
                        break;
                    }
                    _ => {}
                }
                j += 1;
            }
            i = j;
            continue;
        }
        // Outside the catching guard, record simple `let` binding names into
        // `safe_locals` and skip any explicit `: Type` annotation before `=`
        // so type paths (e.g. `Option<i32>`) are not mistaken for unit structs,
        // while still scanning the RHS initializer expression below.
        if has_valid_guard && !in_guard(i) && toks[i] == Tok::Ident("let".to_owned()) {
            let mut j = i + 1;
            let mut pat_d = 0usize;
            let mut simple_pat = true;
            let mut pat_idents = Vec::new();
            while j < toks.len() {
                match &toks[j] {
                    Tok::Punct(p) if p == "(" => pat_d += 1,
                    Tok::Punct(p) if p == ")" => pat_d = pat_d.saturating_sub(1),
                    Tok::Punct(p) if p == "," => {}
                    Tok::Punct(p) if pat_d == 0 && matches!(p.as_str(), ":" | "=" | ";") => break,
                    Tok::Ident(id) if matches!(id.as_str(), "mut" | "ref" | "_") => {}
                    Tok::Ident(id)
                        if !is_rust_keyword(id)
                            && !matches!(
                                toks.get(j + 1),
                                Some(Tok::Punct(q)) if matches!(q.as_str(), "{" | "(" | "::")
                            ) =>
                    {
                        pat_idents.push(id.clone());
                    }
                    _ => {
                        simple_pat = false;
                        break;
                    }
                }
                j += 1;
            }
            if simple_pat {
                for name in pat_idents {
                    safe_locals.insert(name);
                }
                if toks.get(j) == Some(&Tok::Punct(":".to_owned())) {
                    j += 1;
                    let mut td = 0usize;
                    let mut ad = 0usize;
                    while j < toks.len() {
                        match &toks[j] {
                            Tok::Punct(p) if matches!(p.as_str(), "(" | "[" | "{") => td += 1,
                            Tok::Punct(p) if matches!(p.as_str(), ")" | "]" | "}") => {
                                td = td.saturating_sub(1);
                            }
                            Tok::Punct(p) if p == "<" && td == 0 => ad += 1,
                            Tok::Punct(p) if p == ">" && td == 0 => ad = ad.saturating_sub(1),
                            Tok::Punct(p)
                                if td == 0 && ad == 0 && matches!(p.as_str(), "=" | ";") =>
                            {
                                break;
                            }
                            _ => {}
                        }
                        j += 1;
                    }
                }
                i = j;
                continue;
            }
        }
        // Outside the catching guard, skip the target type of primitive `as T`
        // casts (e.g. `x as usize`, `p as *const u8`).
        if has_valid_guard && !in_guard(i) && toks[i] == Tok::Ident("as".to_owned()) {
            let mut j = i + 1;
            while j < toks.len() {
                match &toks[j] {
                    Tok::Punct(p) if matches!(p.as_str(), "*" | "&" | "::") => j += 1,
                    Tok::Ident(id) if matches!(id.as_str(), "const" | "mut") => j += 1,
                    Tok::Ident(_) => {
                        j += 1;
                        if toks.get(j) == Some(&Tok::Punct("::".to_owned())) {
                            j += 1;
                            continue;
                        }
                        if toks.get(j) == Some(&Tok::Punct("<".to_owned())) {
                            if let Some(close) = find_matching_angle(toks, j) {
                                j = close + 1;
                            }
                        }
                        break;
                    }
                    _ => break,
                }
            }
            i = j;
            continue;
        }
        match &toks[i] {
            Tok::Ident(id) => {
                let raw_name = strip_raw_ident(id);
                let is_panic_macro = is_macro_bang_at(toks, i)
                    && (matches!(
                        raw_name,
                        "panic"
                            | "unreachable"
                            | "unimplemented"
                            | "assert"
                            | "assert_eq"
                            | "assert_ne"
                    ) || raw_name.as_bytes() == b"todo");
                if is_panic_macro {
                    panic_sites.push(format!("{raw_name}!"));
                    if !in_guard(i) {
                        has_fallible_outside_guard = true;
                    }
                } else if raw_name == "panic_any" && call_open_paren(toks, i).is_some() {
                    panic_sites.push("panic_any()".to_owned());
                    if !in_guard(i) {
                        has_fallible_outside_guard = true;
                    }
                }
                if i > 0
                    && toks[i - 1] == Tok::Punct(".".to_owned())
                    && matches!(raw_name, "unwrap" | "expect" | "unwrap_err")
                    && call_open_paren(toks, i).is_some()
                {
                    panic_sites.push(format!(".{raw_name}()"));
                    if !in_guard(i) {
                        has_fallible_outside_guard = true;
                    }
                }
                if has_valid_guard && !in_guard(i) && id == "for" {
                    panic_sites.push("for-loop".to_owned());
                    has_fallible_outside_guard = true;
                }
                // Under `-Cpanic=unwind`, recognize simple `Ok(v) =>` /
                // `Some(v) =>` match-arm bindings (e.g. matching the result of
                // `std::panic::catch_unwind`) so the bound variable `v` is
                // tracked in `safe_locals`.
                if has_valid_guard
                    && !in_guard(i)
                    && matches!(raw_name, "Ok" | "Some")
                    && toks.get(i + 1) == Some(&Tok::Punct("(".to_owned()))
                {
                    let mut p = i + 2;
                    if toks.get(p) == Some(&Tok::Ident("mut".to_owned())) {
                        p += 1;
                    }
                    if let Some(Tok::Ident(bound)) = toks.get(p) {
                        if !is_rust_keyword(bound)
                            && bound != "_"
                            && toks.get(p + 1) == Some(&Tok::Punct(")".to_owned()))
                            && toks.get(p + 2) == Some(&Tok::Punct("=".to_owned()))
                            && toks.get(p + 3) == Some(&Tok::Punct(">".to_owned()))
                        {
                            safe_locals.insert(bound.clone());
                            i = p + 4;
                            continue;
                        }
                    }
                }
                // Skip pure type-path turbofish arguments on safe post-guard
                // combinators (e.g. `.resolve::<ThrowRuntimeExAndDefault>()`,
                // the canonical `jni` 0.22 idiom) so policy type paths are not
                // misclassified as unknown values outside the guard, while
                // keeping const-expression blocks/calls fail-closed.
                if has_valid_guard && !in_guard(i) && is_safe_post_guard_combinator(i) {
                    if toks.get(i + 1) == Some(&Tok::Punct("::".to_owned()))
                        && toks.get(i + 2) == Some(&Tok::Punct("<".to_owned()))
                    {
                        if let Some(close) = find_matching_angle(toks, i + 2) {
                            let is_pure_type_args = !toks[i + 3..close].iter().any(|t| {
                                matches!(
                                    t,
                                    Tok::Punct(p) if matches!(p.as_str(), "{" | "(" | "[")
                                )
                            });
                            if is_pure_type_args {
                                i = close + 1;
                                continue;
                            }
                        }
                    }
                    i += 1;
                    continue;
                }
                // Under `-Cpanic=unwind`, treat any non-guard call, macro, or
                // unknown identifier (such as a struct/unit-struct literal,
                // constant, or static that may run a panicking `Drop` impl)
                // outside the catching guard span conservatively as fallible.
                let is_total_ctor = matches!(raw_name, "Ok" | "Err" | "Some" | "None");
                if has_valid_guard
                    && !in_guard(i)
                    && !is_guard_meta(i)
                    && !guard_call_starts.contains(&i)
                    && !is_safe_post_guard_combinator(i)
                    && !is_total_ctor
                    && !is_rust_keyword(id)
                {
                    let is_any_call = call_open_paren(toks, i).is_some();
                    let is_any_macro = is_macro_bang_at(toks, i);
                    let is_unknown_value = id != "_" && !safe_locals.contains(id);
                    if is_any_call || is_any_macro || is_unknown_value {
                        has_fallible_outside_guard = true;
                    }
                }
                // Rust-side dynamic registration (`register_native_methods` or
                // raw `jni-sys` `RegisterNatives` / `UnregisterNatives`
                // function-table entries) fails closed unless statically
                // declared in `rust_jni_exports.json` so a runtime-precedence
                // registration cannot silently shadow a static `Java_*` export.
                let is_fn_def = i > 0 && toks[i - 1] == Tok::Ident("fn".to_owned());
                if !is_fn_def
                    && ((raw_name == "register_native_methods"
                        && call_open_paren(toks, i).is_some())
                        || matches!(raw_name, "RegisterNatives" | "UnregisterNatives"))
                {
                    registrations.push(CppJniRegistration {
                        class_name: String::new(),
                        methods: Vec::new(),
                        source_function: Some(export_symbol.to_owned()),
                        is_dynamic: true,
                    });
                }
                // Raw `jni-sys` function-table lookups (`(**env).FindClass`,
                // `(**env).Get{,Static}{Method,Field}ID`) fail closed as
                // dynamic lookups in `--rust-jni-src`.
                if !is_fn_def
                    && i > 0
                    && toks[i - 1] == Tok::Punct(".".to_owned())
                    && matches!(
                        raw_name,
                        "FindClass"
                            | "GetMethodID"
                            | "GetStaticMethodID"
                            | "GetFieldID"
                            | "GetStaticFieldID"
                    )
                {
                    let kind = match raw_name {
                        "FindClass" => JniLookupKind::FindClass,
                        "GetMethodID" => JniLookupKind::GetMethodId,
                        "GetStaticMethodID" => JniLookupKind::GetStaticMethodId,
                        "GetFieldID" => JniLookupKind::GetFieldId,
                        _ => JniLookupKind::GetStaticFieldId,
                    };
                    lookups.push(CppJniLookup {
                        kind,
                        class_name: None,
                        member_name: None,
                        descriptor: None,
                        source_function: Some(export_symbol.to_owned()),
                        is_dynamic: true,
                        is_static: match kind {
                            JniLookupKind::GetStaticMethodId | JniLookupKind::GetStaticFieldId => {
                                Some(true)
                            }
                            JniLookupKind::GetMethodId | JniLookupKind::GetFieldId => Some(false),
                            _ => None,
                        },
                    });
                }
                // JNI lookup and reflective-dispatch calls (`find_class`,
                // `get_{static_}{method,field}_id`, `call_{static_}method`,
                // `{get,set}_{static_}field`, `new_object`).
                if matches!(
                    raw_name,
                    "find_class"
                        | "get_method_id"
                        | "get_static_method_id"
                        | "get_field_id"
                        | "get_static_field_id"
                        | "call_method"
                        | "call_static_method"
                        | "get_field"
                        | "set_field"
                        | "get_static_field"
                        | "set_static_field"
                        | "new_object"
                ) {
                    if let Some(open) = call_open_paren(toks, i) {
                        if let Some(close) = find_matching(toks, open, "(", ")") {
                            let args = split_top_level_args(&toks[open + 1..close]);
                            let lookup = match raw_name {
                                "find_class" => parse_rust_lookup_args(
                                    JniLookupKind::FindClass,
                                    &args,
                                    export_symbol,
                                ),
                                "get_method_id" => parse_rust_lookup_args(
                                    JniLookupKind::GetMethodId,
                                    &args,
                                    export_symbol,
                                ),
                                "get_static_method_id" | "call_static_method" => {
                                    parse_rust_lookup_args(
                                        JniLookupKind::GetStaticMethodId,
                                        &args,
                                        export_symbol,
                                    )
                                }
                                "get_field_id" => parse_rust_lookup_args(
                                    JniLookupKind::GetFieldId,
                                    &args,
                                    export_symbol,
                                ),
                                "get_static_field_id" | "get_static_field" | "set_static_field" => {
                                    parse_rust_lookup_args(
                                        JniLookupKind::GetStaticFieldId,
                                        &args,
                                        export_symbol,
                                    )
                                }
                                "call_method" | "get_field" | "set_field" => {
                                    let kind = if raw_name == "call_method" {
                                        JniLookupKind::GetMethodId
                                    } else {
                                        JniLookupKind::GetFieldId
                                    };
                                    let m = args.get(1).and_then(|a| single_str_lit(a));
                                    let d = args.get(2).and_then(|a| single_str_lit(a));
                                    match (m, d) {
                                        (Some(mem), Some(desc)) => CppJniLookup {
                                            kind,
                                            class_name: None,
                                            member_name: Some(mem),
                                            descriptor: Some(desc),
                                            is_static: Some(false),
                                            is_dynamic: false,
                                            source_function: Some(export_symbol.to_owned()),
                                        },
                                        _ => CppJniLookup {
                                            kind,
                                            class_name: None,
                                            member_name: None,
                                            descriptor: None,
                                            is_static: Some(false),
                                            is_dynamic: true,
                                            source_function: Some(export_symbol.to_owned()),
                                        },
                                    }
                                }
                                "new_object" => {
                                    let c = args.first().and_then(|a| single_str_lit(a));
                                    let d = args.get(1).and_then(|a| single_str_lit(a));
                                    match (c, d) {
                                        (Some(cls), Some(desc)) => CppJniLookup {
                                            kind: JniLookupKind::GetMethodId,
                                            class_name: Some(cls),
                                            member_name: Some("<init>".to_owned()),
                                            descriptor: Some(desc),
                                            is_static: Some(false),
                                            is_dynamic: false,
                                            source_function: Some(export_symbol.to_owned()),
                                        },
                                        _ => CppJniLookup {
                                            kind: JniLookupKind::GetMethodId,
                                            class_name: None,
                                            member_name: Some("<init>".to_owned()),
                                            descriptor: None,
                                            is_static: Some(false),
                                            is_dynamic: true,
                                            source_function: Some(export_symbol.to_owned()),
                                        },
                                    }
                                }
                                _ => unreachable!(),
                            };
                            lookups.push(lookup);
                        }
                    }
                }
            }
            Tok::Punct(p) if p == "." => {
                // Field access (`x.field`, `x.0`) outside the catching guard
                // can invoke a user `Deref` impl that panics. Allow only
                // ranges (`..`), the guard receiver `.with_env`, and safe
                // post-guard combinators (`.resolve()`, `.unwrap_or()`, etc.).
                let is_range_dot = toks.get(i + 1) == Some(&Tok::Punct(".".to_owned()))
                    || (i > 0 && toks[i - 1] == Tok::Punct(".".to_owned()));
                if has_valid_guard
                    && !in_guard(i)
                    && !is_range_dot
                    && !is_guard_meta(i)
                    && !guard_call_starts.contains(&(i + 1))
                    && !is_safe_post_guard_combinator(i + 1)
                {
                    has_fallible_outside_guard = true;
                }
            }
            Tok::Punct(p) if p == "{" => {
                // Struct literals (`S { ... }`) outside the catching guard can
                // construct a value with a panicking `Drop` impl, even if `S`
                // shares a name with a parameter or local in the value
                // namespace.
                if has_valid_guard
                    && !in_guard(i)
                    && i > 0
                    && matches!(&toks[i - 1], Tok::Ident(prev) if !is_rust_keyword(prev))
                    && (i < 2
                        || matches!(
                            &toks[i - 2],
                            Tok::Punct(pp) if matches!(pp.as_str(), "=" | "(" | "[" | "," | ";" | "{" | "::" | ">")
                        )
                        || matches!(
                            &toks[i - 2],
                            Tok::Ident(kw) if kw == "return"
                        ))
                {
                    has_fallible_outside_guard = true;
                }
            }
            Tok::Punct(p) if p == "(" => {
                // Indirect calls such as `(fp)(x)`, `arr[0](x)`, or
                // `({ get_fn })(x)` outside the catching guard span are
                // conservatively fallible under `-Cpanic=unwind`.
                if has_valid_guard
                    && !in_guard(i)
                    && i > 0
                    && matches!(
                        &toks[i - 1],
                        Tok::Punct(prev) if matches!(prev.as_str(), ")" | "]" | "}")
                    )
                {
                    has_fallible_outside_guard = true;
                }
            }
            Tok::Punct(p) if p == "[" => {
                // Indexing `expr[idx]` can panic on out-of-bounds, excluding
                // keyword-preceded array literals / slice types (e.g.
                // `return [0, 1]`, `for x in [1, 2]`).
                let is_indexing = i > 0
                    && match &toks[i - 1] {
                        Tok::Ident(prev) => !matches!(
                            prev.as_str(),
                            "return"
                                | "break"
                                | "in"
                                | "if"
                                | "else"
                                | "while"
                                | "match"
                                | "for"
                                | "as"
                                | "let"
                                | "mut"
                                | "ref"
                                | "const"
                                | "static"
                                | "type"
                                | "where"
                                | "yield"
                                | "pub"
                                | "unsafe"
                                | "move"
                        ),
                        Tok::Punct(prev) => {
                            matches!(prev.as_str(), ")" | "]" | "}")
                                || (!prev.is_empty() && prev.bytes().all(|b| b.is_ascii_digit()))
                        }
                        Tok::Lit(_) | Tok::Str(_) => true,
                    };
                if is_indexing {
                    panic_sites.push("[idx]".to_owned());
                    if !in_guard(i) {
                        has_fallible_outside_guard = true;
                    }
                }
            }
            Tok::Punct(p) if p == "/" || p == "%" => {
                panic_sites.push(format!("operator `{p}`"));
                if !in_guard(i) {
                    has_fallible_outside_guard = true;
                }
            }
            Tok::Punct(p) if has_valid_guard && !in_guard(i) && p == "?" => {
                let is_unsized_bound = toks.get(i + 1) == Some(&Tok::Ident("Sized".to_owned()));
                if !is_unsized_bound {
                    panic_sites.push("operator `?`".to_owned());
                    has_fallible_outside_guard = true;
                }
            }
            Tok::Punct(p) if has_valid_guard && !in_guard(i) && p == "+" => {
                panic_sites.push("operator `+`".to_owned());
                has_fallible_outside_guard = true;
            }
            Tok::Punct(p) if has_valid_guard && !in_guard(i) && p == "-" => {
                let is_neg_literal =
                    !prev_tok_ends_expr(toks, i) && matches!(toks.get(i + 1), Some(Tok::Lit(_)));
                if !is_neg_literal {
                    panic_sites.push("operator `-`".to_owned());
                    has_fallible_outside_guard = true;
                }
            }
            Tok::Punct(p) if has_valid_guard && !in_guard(i) && p == "*" => {
                let is_raw_ptr = matches!(
                    toks.get(i + 1),
                    Some(Tok::Ident(kw)) if kw == "const" || kw == "mut"
                );
                let is_glob = i > 0 && toks[i - 1] == Tok::Punct("::".to_owned());
                if !is_raw_ptr && !is_glob {
                    panic_sites.push("operator `*`".to_owned());
                    has_fallible_outside_guard = true;
                }
            }
            Tok::Punct(p)
                if has_valid_guard
                    && !in_guard(i)
                    && p == "="
                    && toks.get(i + 1) == Some(&Tok::Punct("=".to_owned())) =>
            {
                panic_sites.push("operator `==`".to_owned());
                has_fallible_outside_guard = true;
                i += 1;
            }
            Tok::Punct(p) if has_valid_guard && !in_guard(i) && p == "!=" => {
                panic_sites.push("operator `!=`".to_owned());
                has_fallible_outside_guard = true;
            }
            Tok::Punct(p)
                if has_valid_guard
                    && !in_guard(i)
                    && p == "!"
                    && toks.get(i + 1) == Some(&Tok::Punct("=".to_owned())) =>
            {
                panic_sites.push("operator `!=`".to_owned());
                has_fallible_outside_guard = true;
                i += 1;
            }
            Tok::Punct(p) if has_valid_guard && !in_guard(i) && p == "!" => {
                panic_sites.push("operator `!`".to_owned());
                has_fallible_outside_guard = true;
            }
            Tok::Punct(p)
                if has_valid_guard
                    && !in_guard(i)
                    && p == "<"
                    && toks.get(i + 1) == Some(&Tok::Punct("=".to_owned())) =>
            {
                panic_sites.push("operator `<=`".to_owned());
                has_fallible_outside_guard = true;
                i += 1;
            }
            Tok::Punct(p)
                if has_valid_guard
                    && !in_guard(i)
                    && p == ">"
                    && toks.get(i + 1) == Some(&Tok::Punct("=".to_owned())) =>
            {
                panic_sites.push("operator `>=`".to_owned());
                has_fallible_outside_guard = true;
                i += 1;
            }
            Tok::Punct(p)
                if has_valid_guard
                    && !in_guard(i)
                    && p == "<"
                    && toks.get(i + 1) == Some(&Tok::Punct("<".to_owned()))
                    && prev_tok_ends_expr(toks, i) =>
            {
                panic_sites.push("operator `<<`".to_owned());
                has_fallible_outside_guard = true;
                i += 1;
            }
            Tok::Punct(p)
                if has_valid_guard
                    && !in_guard(i)
                    && p == "<"
                    && prev_tok_ends_expr(toks, i)
                    && !is_type_generic_lt(toks, i) =>
            {
                panic_sites.push("operator `<`".to_owned());
                has_fallible_outside_guard = true;
            }
            Tok::Punct(p)
                if has_valid_guard
                    && !in_guard(i)
                    && p == ">"
                    && toks.get(i + 1) == Some(&Tok::Punct(">".to_owned()))
                    && prev_tok_ends_expr(toks, i) =>
            {
                let next_is_rhs = matches!(toks.get(i + 2), Some(Tok::Ident(_) | Tok::Lit(_)))
                    || matches!(
                        toks.get(i + 2),
                        Some(Tok::Punct(q)) if matches!(q.as_str(), "(" | "-" | "!")
                    );
                let is_shr_assign = toks.get(i + 2) == Some(&Tok::Punct("=".to_owned())) && {
                    let mut angle_bal = 0isize;
                    let mut k = i;
                    while k > 0 {
                        k -= 1;
                        match &toks[k] {
                            Tok::Punct(q) if matches!(q.as_str(), ";" | "{" | "}" | "(" | "[") => {
                                break;
                            }
                            Tok::Punct(q) if q == "<" => angle_bal += 1,
                            Tok::Punct(q) if q == ">" => angle_bal -= 1,
                            _ => {}
                        }
                    }
                    angle_bal <= 0
                };
                if next_is_rhs || is_shr_assign {
                    panic_sites.push("operator `>>`".to_owned());
                    has_fallible_outside_guard = true;
                    i += 1;
                }
            }
            Tok::Punct(p)
                if has_valid_guard
                    && !in_guard(i)
                    && p == ">"
                    && prev_tok_ends_expr(toks, i)
                    && !is_closing_generic_gt(toks, i) =>
            {
                panic_sites.push("operator `>`".to_owned());
                has_fallible_outside_guard = true;
            }
            Tok::Punct(p)
                if has_valid_guard
                    && !in_guard(i)
                    && matches!(p.as_str(), "&" | "|" | "^")
                    && toks.get(i + 1) == Some(&Tok::Punct("=".to_owned()))
                    && (i == 0 || toks[i - 1] != Tok::Punct(p.clone())) =>
            {
                panic_sites.push(format!("operator `{p}=`"));
                has_fallible_outside_guard = true;
                i += 1;
            }
            Tok::Punct(p) if has_valid_guard && !in_guard(i) && p == "^" => {
                panic_sites.push("operator `^`".to_owned());
                has_fallible_outside_guard = true;
            }
            Tok::Punct(p)
                if has_valid_guard
                    && !in_guard(i)
                    && matches!(p.as_str(), "&" | "|")
                    && prev_tok_ends_expr(toks, i)
                    && toks.get(i + 1) != Some(&Tok::Punct(p.clone()))
                    && (i == 0 || toks[i - 1] != Tok::Punct(p.clone())) =>
            {
                panic_sites.push(format!("operator `{p}`"));
                has_fallible_outside_guard = true;
            }
            _ => {}
        }
        i += 1;
    }

    // A syntactic source scan can confirm reachable panics (`Some(true)`), but
    // MUST NOT certify panic-freedom (`Some(false)`) across callees; return
    // `None` when no syntactic panic site was found so `-Cpanic=abort` /
    // `-Cpanic=immediate-abort` fails closed until compiler/MIR attestation is
    // provided in `rust_jni_exports.json`.
    let has_reachable_panic = if panic_sites.is_empty() { None } else { Some(true) };
    (
        PanicAnalysis {
            guard,
            has_fallible_outside_guard: Some(has_fallible_outside_guard),
            has_reachable_panic,
            panic_sites,
        },
        lookups,
        registrations,
    )
}

fn is_type_generic_lt(toks: &[Tok], i: usize) -> bool {
    if i > 0 && toks[i - 1] == Tok::Punct("::".to_owned()) {
        return true;
    }
    let mut k = i;
    while k > 0 {
        k -= 1;
        match &toks[k] {
            Tok::Punct(q) if matches!(q.as_str(), ";" | "{" | "}" | "(" | "[" | "," | "=") => {
                return false;
            }
            Tok::Punct(q) if q == ":" || q == "->" => return true,
            Tok::Ident(kw) if matches!(kw.as_str(), "as" | "impl" | "dyn") => return true,
            _ => {}
        }
    }
    false
}

fn is_closing_generic_gt(toks: &[Tok], i: usize) -> bool {
    let mut angle_bal = 0isize;
    let mut k = i;
    while k > 0 {
        k -= 1;
        match &toks[k] {
            Tok::Punct(q) if matches!(q.as_str(), ";" | "{" | "}" | "(" | "[" | "=") => {
                break;
            }
            Tok::Punct(q) if q == "<" => angle_bal += 1,
            Tok::Punct(q) if q == ">" => angle_bal -= 1,
            _ => {}
        }
    }
    angle_bal > 0
}

fn split_top_level_args(toks: &[Tok]) -> Vec<Vec<Tok>> {
    let mut out = Vec::new();
    let mut cur = Vec::new();
    let mut depth = 0usize;
    for t in toks {
        match t {
            Tok::Punct(p) if matches!(p.as_str(), "(" | "[" | "{") => {
                depth += 1;
                cur.push(t.clone());
            }
            Tok::Punct(p) if matches!(p.as_str(), ")" | "]" | "}") => {
                depth = depth.saturating_sub(1);
                cur.push(t.clone());
            }
            Tok::Punct(p) if p == "," && depth == 0 => {
                out.push(std::mem::take(&mut cur));
            }
            _ => cur.push(t.clone()),
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

fn single_str_lit(arg: &[Tok]) -> Option<String> {
    if let [Tok::Str(s)] = arg {
        return Some(s.clone());
    }
    // Support `jni_str!("...")`, `jni::jni_str!("...")`, `jni_sig![...]`,
    // `jni::jni_sig!{...}` macro wrappers with any balanced delimiter.
    let bang = arg.iter().position(|t| t == &Tok::Punct("!".to_owned()))?;
    if bang == 0 || arg.len() != bang + 4 {
        return None;
    }
    // Validate macro path: optional leading `::`, alternating `Ident` / `::`,
    // ending with `jni_str` or `jni_sig`.
    let path = &arg[..bang];
    let Some(Tok::Ident(macro_name)) = path.last() else {
        return None;
    };
    if macro_name != "jni_str" && macro_name != "jni_sig" {
        return None;
    }
    let path_valid =
        path.iter().all(|t| matches!(t, Tok::Ident(_)) || t == &Tok::Punct("::".to_owned()));
    if !path_valid {
        return None;
    }
    let delim_ok = matches!(
        (&arg[bang + 1], &arg[bang + 3]),
        (Tok::Punct(o), Tok::Punct(c))
            if (o == "(" && c == ")") || (o == "[" && c == "]") || (o == "{" && c == "}")
    );
    if !delim_ok {
        return None;
    }
    if let Tok::Str(s) = &arg[bang + 2] {
        return Some(s.clone());
    }
    None
}

fn parse_rust_lookup_args(
    kind: JniLookupKind,
    args: &[Vec<Tok>],
    export_symbol: &str,
) -> CppJniLookup {
    match kind {
        JniLookupKind::FindClass => {
            if let Some(cls) = args.first().and_then(|a| single_str_lit(a)) {
                CppJniLookup {
                    kind,
                    class_name: Some(cls),
                    member_name: None,
                    descriptor: None,
                    is_static: None,
                    is_dynamic: false,
                    source_function: Some(export_symbol.to_owned()),
                }
            } else {
                CppJniLookup {
                    kind,
                    class_name: None,
                    member_name: None,
                    descriptor: None,
                    is_static: None,
                    is_dynamic: true,
                    source_function: Some(export_symbol.to_owned()),
                }
            }
        }
        _ => {
            if args.len() >= 3 {
                let c = single_str_lit(&args[0]);
                let m = single_str_lit(&args[1]);
                let d = single_str_lit(&args[2]);
                if let (Some(cls), Some(mem), Some(desc)) = (c, m, d) {
                    return CppJniLookup {
                        kind,
                        class_name: Some(cls),
                        member_name: Some(mem),
                        descriptor: Some(desc),
                        is_static: None,
                        is_dynamic: false,
                        source_function: Some(export_symbol.to_owned()),
                    };
                }
            }
            CppJniLookup {
                kind,
                class_name: None,
                member_name: None,
                descriptor: None,
                is_static: None,
                is_dynamic: true,
                source_function: Some(export_symbol.to_owned()),
            }
        }
    }
}
