// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! JNI Specification §2 symbol name mangling and strict JVM method/field
//! descriptor parsing.

use std::fmt::Write as _;

use crate::report::ParseError;

/// Parsed JVM field or parameter/return type descriptor.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JvmType {
    /// `V` (valid only as a method return type).
    Void,
    /// `Z` (`boolean` -> JNI `jboolean`, unsigned 8-bit integer).
    Boolean,
    /// `B` (`byte` -> JNI `jbyte`, signed 8-bit integer).
    Byte,
    /// `C` (`char` -> JNI `jchar`, unsigned 16-bit UTF-16 code unit).
    Char,
    /// `S` (`short` -> JNI `jshort`, signed 16-bit integer).
    Short,
    /// `I` (`int` -> JNI `jint`, signed 32-bit integer).
    Int,
    /// `J` (`long` -> JNI `jlong`, signed 64-bit integer).
    Long,
    /// `F` (`float` -> JNI `jfloat`, IEEE-754 32-bit float).
    Float,
    /// `D` (`double` -> JNI `jdouble`, IEEE-754 64-bit float).
    Double,
    /// `L<internal_name>;` reference type (e.g. `java/lang/String`).
    Object(String),
    /// `[<elem>` array type (1D primitive array or reference/nested array).
    Array(Box<JvmType>),
}

impl JvmType {
    /// Renders the canonical JVM descriptor string for this type.
    pub fn descriptor(&self) -> String {
        match self {
            JvmType::Void => "V".to_owned(),
            JvmType::Boolean => "Z".to_owned(),
            JvmType::Byte => "B".to_owned(),
            JvmType::Char => "C".to_owned(),
            JvmType::Short => "S".to_owned(),
            JvmType::Int => "I".to_owned(),
            JvmType::Long => "J".to_owned(),
            JvmType::Float => "F".to_owned(),
            JvmType::Double => "D".to_owned(),
            JvmType::Object(cls) => format!("L{cls};"),
            JvmType::Array(elem) => format!("[{}", elem.descriptor()),
        }
    }
}

/// Parsed JVM method descriptor `(<params>)<return_ty>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JvmMethodDescriptor {
    pub params: Vec<JvmType>,
    pub return_ty: JvmType,
}

/// Parses a single non-`Void` JVM field descriptor (fail-closed on trailing
/// characters, empty class names, or `V`).
pub fn parse_jvm_field_descriptor(desc: &str) -> Result<JvmType, ParseError> {
    let bytes = desc.as_bytes();
    let (ty, next) = parse_field_type_at(desc, bytes, 0, false)?;
    if next != bytes.len() {
        return Err(ParseError::Schema(format!(
            "trailing characters in JVM field descriptor `{desc}` at byte {next}"
        )));
    }
    Ok(ty)
}

/// Parses a JVM method descriptor `(<param_types>)<return_type>` strictly.
pub fn parse_jvm_method_descriptor(desc: &str) -> Result<JvmMethodDescriptor, ParseError> {
    let bytes = desc.as_bytes();
    if bytes.first() != Some(&b'(') {
        return Err(ParseError::Schema(format!(
            "JVM method descriptor `{desc}` must start with `(`"
        )));
    }
    let mut pos = 1;
    let mut params = Vec::new();
    while pos < bytes.len() && bytes[pos] != b')' {
        let (ty, next) = parse_field_type_at(desc, bytes, pos, false)?;
        params.push(ty);
        pos = next;
    }
    if pos >= bytes.len() || bytes[pos] != b')' {
        return Err(ParseError::Schema(format!(
            "JVM method descriptor `{desc}` is missing closing `)`"
        )));
    }
    pos += 1;
    if pos >= bytes.len() {
        return Err(ParseError::Schema(format!(
            "JVM method descriptor `{desc}` is missing return type"
        )));
    }
    let (return_ty, next) = parse_field_type_at(desc, bytes, pos, true)?;
    if next != bytes.len() {
        return Err(ParseError::Schema(format!(
            "trailing characters in JVM method descriptor `{desc}` at byte {next}"
        )));
    }
    Ok(JvmMethodDescriptor { params, return_ty })
}

/// Validates a JVMS §4.2.1 internal class name (non-empty `/`-separated
/// segments, no `.`, `;`, or `[`).
pub fn is_valid_jvm_internal_class_name(cls: &str) -> bool {
    !cls.is_empty() && !cls.contains(['.', ';', '[']) && !cls.split('/').any(|seg| seg.is_empty())
}

/// Validates a JVMS §4.2.2 unqualified method name. When `allow_init` is false
/// (for `ACC_NATIVE` methods), `<` and `>` (such as `<init>`/`<clinit>`) are
/// also rejected.
pub fn is_valid_jvm_method_name(name: &str, allow_init: bool) -> bool {
    if name.is_empty() || name.contains(['.', ';', '[', '/']) {
        return false;
    }
    if allow_init && (name == "<init>" || name == "<clinit>") {
        return true;
    }
    !name.contains(['<', '>'])
}

/// Validates a JVMS §4.2.2 unqualified field name.
pub fn is_valid_jvm_field_name(name: &str) -> bool {
    !name.is_empty() && !name.contains(['.', ';', '[', '/', '<', '>'])
}

fn parse_field_type_at(
    full: &str,
    bytes: &[u8],
    pos: usize,
    allow_void: bool,
) -> Result<(JvmType, usize), ParseError> {
    let Some(&ch) = bytes.get(pos) else {
        return Err(ParseError::Schema(format!(
            "unexpected end of JVM descriptor `{full}` at byte {pos}"
        )));
    };
    match ch {
        b'V' if allow_void => Ok((JvmType::Void, pos + 1)),
        b'V' => Err(ParseError::Schema(format!(
            "JVM descriptor `{full}` uses `V` (void) outside return position"
        ))),
        b'Z' => Ok((JvmType::Boolean, pos + 1)),
        b'B' => Ok((JvmType::Byte, pos + 1)),
        b'C' => Ok((JvmType::Char, pos + 1)),
        b'S' => Ok((JvmType::Short, pos + 1)),
        b'I' => Ok((JvmType::Int, pos + 1)),
        b'J' => Ok((JvmType::Long, pos + 1)),
        b'F' => Ok((JvmType::Float, pos + 1)),
        b'D' => Ok((JvmType::Double, pos + 1)),
        b'L' => {
            let start = pos + 1;
            let mut end = start;
            while end < bytes.len() && bytes[end] != b';' {
                end += 1;
            }
            if end >= bytes.len() || bytes[end] != b';' {
                return Err(ParseError::Schema(format!(
                    "unterminated object type in JVM descriptor `{full}`"
                )));
            }
            let cls = &full[start..end];
            if !is_valid_jvm_internal_class_name(cls) {
                return Err(ParseError::Schema(format!(
                    "invalid internal class name `{cls}` in JVM descriptor `{full}`"
                )));
            }
            Ok((JvmType::Object(cls.to_owned()), end + 1))
        }
        b'[' => {
            // Bound array nesting depth to JVM spec maximum (255 dimensions).
            let mut depth = 0usize;
            let mut cur = pos;
            while cur < bytes.len() && bytes[cur] == b'[' {
                depth += 1;
                if depth > 255 {
                    return Err(ParseError::Schema(format!(
                        "JVM array descriptor exceeds 255 dimensions in `{full}`"
                    )));
                }
                cur += 1;
            }
            let (mut ty, next) = parse_field_type_at(full, bytes, cur, false)?;
            for _ in 0..depth {
                ty = JvmType::Array(Box::new(ty));
            }
            Ok((ty, next))
        }
        other => Err(ParseError::Schema(format!(
            "invalid type tag `{}` in JVM descriptor `{full}` at byte {pos}",
            other as char
        ))),
    }
}

/// Escapes one JNI symbol component (internal class name, method name, or
/// parameter descriptor substring) per JNI Specification §2:
/// - `_` -> `_1`
/// - `;` -> `_2`
/// - `[` -> `_3`
/// - `/` -> `_`
/// - ASCII alphanumerics -> unchanged
/// - Any other character -> `_0xxxx` per UTF-16 code unit (lowercase hex).
pub fn jni_mangle_component(input: &str) -> String {
    let mut out = String::with_capacity(input.len() + 8);
    let mut utf16_buf = [0u16; 2];
    for ch in input.chars() {
        match ch {
            '_' => out.push_str("_1"),
            ';' => out.push_str("_2"),
            '[' => out.push_str("_3"),
            '/' => out.push('_'),
            c if c.is_ascii_alphanumeric() => out.push(c),
            other => {
                for unit in other.encode_utf16(&mut utf16_buf) {
                    let _ = write!(out, "_0{unit:04x}");
                }
            }
        }
    }
    out
}

/// Returns `true` if `input` would produce an unescaped `_` immediately
/// followed by ASCII `'0'..='3'` under JNI Spec §2 mangling (`/` -> `_`, or a
/// leading `'0'..='3'` when `preceded_by_underscore` is `true`, such as right
/// after `Java_` or the `_` separator before the method name).
///
/// HotSpot's `NativeLookup::mangle_name_on` rejects such symbols because `_0`,
/// `_1`, `_2`, and `_3` are reserved JNI escape prefixes, causing
/// `UnsatisfiedLinkError` at runtime (and aliasing e.g. `a/1b` with `a_b`).
pub fn has_unbindable_jni_underscore_digit(input: &str, preceded_by_underscore: bool) -> bool {
    let mut prev_sep = preceded_by_underscore;
    for ch in input.chars() {
        if prev_sep && matches!(ch, '0'..='3') {
            return true;
        }
        prev_sep = ch == '/';
    }
    false
}

fn jvm_type_has_unbindable_class_segment(ty: &JvmType) -> Option<&str> {
    match ty {
        JvmType::Object(cls) => {
            has_unbindable_jni_underscore_digit(cls, false).then_some(cls.as_str())
        }
        JvmType::Array(elem) => jvm_type_has_unbindable_class_segment(elem),
        _ => None,
    }
}

/// Validates the JNI Spec §2 / HotSpot 1:1 static-mangling rule for
/// `Java_<class>_<method>` (and `__<params>` when `check_long_params` is
/// true). Returns `Err(reason)` if any checked segment start or `/`-derived
/// `_` is followed by `'0'..='3'`.
///
/// HotSpot `NativeLookup::lookup_entry` resolves the short symbol
/// (`Java_<class>_<method>`) first and only aborts on parameter classes in
/// `long_jni_name()` when the long symbol is required (`effective_overloaded`
/// or a long-symbol export/definition is present).
pub fn validate_jni_static_mangle_bindability(
    class_internal_name: &str,
    method_name: &str,
    parsed: &JvmMethodDescriptor,
    check_long_params: bool,
) -> Result<(), String> {
    if has_unbindable_jni_underscore_digit(class_internal_name, true) {
        return Err(format!(
            "class internal name `{class_internal_name}` places digit `0`-`3` \
             after a JNI `_` separator (HotSpot refuses static `Java_*` binding)"
        ));
    }
    if has_unbindable_jni_underscore_digit(method_name, true) {
        return Err(format!(
            "method name `{method_name}` starts with digit `0`-`3` after a JNI \
             `_` separator (HotSpot refuses static `Java_*` binding)"
        ));
    }
    if check_long_params {
        for param in &parsed.params {
            if let Some(cls) = jvm_type_has_unbindable_class_segment(param) {
                return Err(format!(
                    "parameter class `{cls}` places digit `0`-`3` after a `/`-derived \
                     JNI `_` separator (HotSpot refuses long-symbol static `Java_*` binding)"
                ));
            }
        }
    }
    Ok(())
}

/// Computes the JNI Specification §2 short native symbol name:
/// `Java_<mangled_class>_<mangled_method>`.
pub fn jni_short_symbol(class_internal_name: &str, method_name: &str) -> String {
    format!(
        "Java_{}_{}",
        jni_mangle_component(class_internal_name),
        jni_mangle_component(method_name)
    )
}

/// Computes the JNI Specification §2 overloaded (long) native symbol name:
/// `Java_<mangled_class>_<mangled_method>__<mangled_param_descriptor>`.
///
/// Validates `jvm_descriptor` and excludes the return type per JNI Spec §2.
pub fn jni_long_symbol(
    class_internal_name: &str,
    method_name: &str,
    jvm_descriptor: &str,
) -> Result<String, ParseError> {
    // Parse descriptor strictly and reconstruct the exact parameter descriptor
    // string from `parsed.params` (avoiding naive `.find(')')`, which would
    // truncate an `L...;` class name containing `)`).
    let parsed = parse_jvm_method_descriptor(jvm_descriptor)?;
    let mut param_slice = String::new();
    for p in &parsed.params {
        param_slice.push_str(&p.descriptor());
    }
    Ok(format!(
        "Java_{}_{}__{}",
        jni_mangle_component(class_internal_name),
        jni_mangle_component(method_name),
        jni_mangle_component(&param_slice)
    ))
}
