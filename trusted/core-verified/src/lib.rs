// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Zero-dependency trusted core primitives for standalone verification
//! binaries: strict duplicate-free RFC 8259 JSON parsing and canonical
//! serialization, and final-component symlink-rejecting regular-file reading
//! (`O_NOFOLLOW | O_NONBLOCK`).
//!
//! Documented exception in `skills/README.md` ("Dependencies in `trusted/`")
//! and `docs/trust-model.md` Section 3: this crate intentionally takes zero
//! external Cargo dependencies (strict JSON parsing/canonicalization and
//! final-component symlink-rejecting regular-file reading only; no hand-rolled
//! cryptography) so non-Cargo build systems and independent verifiers can
//! compile standalone verification binaries directly with `rustc` without
//! importing or auditing a third-party `crates.io` transitive dependency graph
//! into the verification TCB.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeMap,
    fmt::Write as _,
    fs,
    io::{self, Read as _},
    path::Path,
};

const MAX_PREALLOC_BYTES: u64 = 1024 * 1024;
const MAX_JSON_DEPTH: usize = 128;

/// Return platform-specific `O_NOFOLLOW | O_NONBLOCK` open flags on verified
/// Unix targets, failing compilation rather than silently omitting flags on
/// unverified Unix targets.
///
/// Header provenance:
/// - `linux/x86_64`: Linux UAPI `include/uapi/asm-generic/fcntl.h`
///   (`O_NOFOLLOW = 00400000 = 0x20000`, `O_NONBLOCK = 00004000 = 0x800`).
/// - `linux/aarch64`: Linux UAPI `arch/arm64/include/uapi/asm/fcntl.h`
///   (`O_NOFOLLOW = 00100000 = 0x8000`) and
///   `include/uapi/asm-generic/fcntl.h` (`O_NONBLOCK = 00004000 = 0x800`).
/// - `macos`: XNU `bsd/sys/fcntl.h` (`O_NOFOLLOW = 0x0100`,
///   `O_NONBLOCK = 0x0004`).
#[cfg(unix)]
pub const fn unix_nofollow_nonblock_flags() -> i32 {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    const FLAGS: i32 = 0x20000 | 0x800; // O_NOFOLLOW | O_NONBLOCK
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    const FLAGS: i32 = 0x8000 | 0x800; // O_NOFOLLOW | O_NONBLOCK
    #[cfg(target_os = "macos")]
    const FLAGS: i32 = 0x100 | 0x4; // O_NOFOLLOW | O_NONBLOCK
    #[cfg(not(any(
        all(target_os = "linux", target_arch = "x86_64"),
        all(target_os = "linux", target_arch = "aarch64"),
        target_os = "macos",
    )))]
    compile_error!(
        "anneal-core-verified requires verified O_NOFOLLOW and O_NONBLOCK constants for this Unix target"
    );

    FLAGS
}

/// Windows `FILE_ATTRIBUTE_REPARSE_POINT` (`winnt.h`), set on symlinks and
/// junctions.
#[cfg(windows)]
const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0000_0400;

/// Windows `FILE_FLAG_OPEN_REPARSE_POINT` (`WinBase.h`), opening a reparse
/// point itself rather than following it.
#[cfg(windows)]
const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;

/// Open a regular file for reading, rejecting final-component symlinks via
/// `symlink_metadata` plus `O_NOFOLLOW | O_NONBLOCK` on verified Unix targets
/// (`linux/{x86_64,aarch64}` and `macos`) or `FILE_FLAG_OPEN_REPARSE_POINT` on
/// Windows (unverified targets fail compilation), verifying `is_file` on the
/// opened handle, and checking pre/post-open file identity (`(dev, ino)` on
/// Unix; non-reparse attributes, timestamps, and size on Windows).
///
/// Note: `symlink_metadata`, `O_NOFOLLOW`, and `FILE_FLAG_OPEN_REPARSE_POINT`
/// apply only to the final path component and follow symlinks in intermediate
/// ancestor directories; callers requiring ancestor-component symlink
/// rejection must validate parent directory components separately.
pub fn open_regular_nofollow_nonblock(path: &Path) -> Result<fs::File, String> {
    let pre_meta =
        fs::symlink_metadata(path).map_err(|e| format!("cannot stat {}: {e}", path.display()))?;
    open_regular_after_lstat(path, &pre_meta).map(|(file, _)| file)
}

fn open_regular_after_lstat(
    path: &Path,
    pre_meta: &fs::Metadata,
) -> Result<(fs::File, fs::Metadata), String> {
    if pre_meta.file_type().is_symlink() {
        return Err(format!("refusing symlink input: {}", path.display()));
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt as _;
        if (pre_meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT) != 0 {
            return Err(format!("refusing reparse-point input: {}", path.display()));
        }
    }
    if !pre_meta.file_type().is_file() {
        return Err(format!("expected regular file: {}", path.display()));
    }

    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        opts.custom_flags(unix_nofollow_nonblock_flags());
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt as _;
        opts.custom_flags(FILE_FLAG_OPEN_REPARSE_POINT);
    }
    #[cfg(not(any(unix, windows)))]
    compile_error!(
        "anneal-core-verified requires verified symlink-rejecting open flags for this target"
    );

    let file = opts.open(path).map_err(|e| format!("cannot open {}: {e}", path.display()))?;
    let meta = file.metadata().map_err(|e| format!("cannot fstat {}: {e}", path.display()))?;
    if !meta.is_file() {
        return Err(format!("expected regular file: {}", path.display()));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        if (pre_meta.dev(), pre_meta.ino()) != (meta.dev(), meta.ino()) {
            return Err(format!("file {} changed between stat and open", path.display()));
        }
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt as _;
        let same_non_reparse = (pre_meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT) == 0
            && (meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT) == 0
            && pre_meta.file_attributes() == meta.file_attributes()
            && pre_meta.creation_time() == meta.creation_time()
            && pre_meta.last_write_time() == meta.last_write_time()
            && pre_meta.file_size() == meta.file_size();
        if !same_non_reparse {
            return Err(format!("file {} changed between stat and open", path.display()));
        }
    }
    Ok((file, meta))
}

fn read_open_regular_bounded(
    mut file: fs::File,
    meta: &fs::Metadata,
    path: &Path,
    max_bytes: u64,
) -> Result<Vec<u8>, String> {
    if meta.len() > max_bytes {
        return Err(format!("file {} exceeds {max_bytes}-byte limit", path.display()));
    }
    let cap = usize::try_from(meta.len().min(max_bytes).min(MAX_PREALLOC_BYTES)).unwrap_or(0);
    let mut buf = Vec::with_capacity(cap);
    file.by_ref()
        .take(max_bytes.saturating_add(1))
        .read_to_end(&mut buf)
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    if buf.len() as u64 > max_bytes {
        return Err(format!("file {} exceeds {max_bytes}-byte limit", path.display()));
    }
    Ok(buf)
}

/// Read a bounded regular file using the same final-component symlink-rejecting
/// open and pre/post-open file-identity checks as
/// [`open_regular_nofollow_nonblock`] (`O_NOFOLLOW | O_NONBLOCK` on verified
/// Unix targets, `FILE_FLAG_OPEN_REPARSE_POINT` and non-reparse identity checks
/// on Windows, compile-time failure on unverified targets), enforcing
/// `max_bytes` on both file metadata and bytes read.
///
/// Note: `symlink_metadata`, `O_NOFOLLOW`, and `FILE_FLAG_OPEN_REPARSE_POINT`
/// apply only to the final path component and follow symlinks in intermediate
/// ancestor directories; callers requiring ancestor-component symlink
/// rejection must validate parent directory components separately.
pub fn read_regular_bounded(path: &Path, max_bytes: u64) -> Result<Vec<u8>, String> {
    let pre_meta =
        fs::symlink_metadata(path).map_err(|e| format!("cannot stat {}: {e}", path.display()))?;
    let (file, meta) = open_regular_after_lstat(path, &pre_meta)?;
    read_open_regular_bounded(file, &meta, path, max_bytes)
}

/// Read a bounded regular file if it exists, returning `Ok(None)` strictly
/// when `symlink_metadata` reports [`io::ErrorKind::NotFound`].
///
/// Symlinks (including dangling symlinks), directories, FIFOs, oversized
/// files, and permission or I/O errors fail closed identically to
/// [`read_regular_bounded`].
pub fn read_regular_bounded_optional(
    path: &Path,
    max_bytes: u64,
) -> Result<Option<Vec<u8>>, String> {
    let pre_meta = match fs::symlink_metadata(path) {
        Ok(meta) => meta,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("cannot stat {}: {e}", path.display())),
    };
    let (file, meta) = open_regular_after_lstat(path, &pre_meta)?;
    read_open_regular_bounded(file, &meta, path, max_bytes).map(Some)
}

/// Strict JSON DOM with deterministic sorted object keys, integers covering
/// `i64::MIN..=u64::MAX`, and zero floating-point values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Int(i128),
    Str(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

impl JsonValue {
    pub fn as_object(&self) -> Option<&BTreeMap<String, JsonValue>> {
        match self {
            Self::Object(m) => Some(m),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[JsonValue]> {
        match self {
            Self::Array(a) => Some(a),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Int(n) => u64::try_from(*n).ok(),
            _ => None,
        }
    }

    /// Serialize compact canonical JSON with lexicographically sorted keys.
    pub fn to_canonical_json(&self) -> String {
        let mut out = String::new();
        self.write_canonical(&mut out);
        out
    }

    fn write_canonical(&self, out: &mut String) {
        match self {
            Self::Null => out.push_str("null"),
            Self::Bool(true) => out.push_str("true"),
            Self::Bool(false) => out.push_str("false"),
            Self::Int(n) => {
                let _ = write!(out, "{n}");
            }
            Self::Str(s) => write_json_str(s, out),
            Self::Array(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write_canonical(out);
                }
                out.push(']');
            }
            Self::Object(map) => {
                out.push('{');
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_json_str(k, out);
                    out.push(':');
                    v.write_canonical(out);
                }
                out.push('}');
            }
        }
    }
}

fn write_json_str(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{0008}' => out.push_str("\\b"),
            '\u{000C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Parse strict RFC 8259 UTF-8 JSON, rejecting duplicate object keys, floats,
/// non-hex `\u` escapes, unpaired surrogates, excessive nesting, and trailing
/// bytes.
pub fn parse_json(input: &str) -> Result<JsonValue, String> {
    let mut p = Parser { input, bytes: input.as_bytes(), pos: 0, depth: 0 };
    let val = p.parse_value()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("trailing characters at byte {}", p.pos));
    }
    Ok(val)
}

struct Parser<'a> {
    input: &'a str,
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\n' | b'\r' | b'\t') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn expect(&mut self, expected: u8) -> Result<(), String> {
        match self.peek() {
            Some(b) if b == expected => {
                self.pos += 1;
                Ok(())
            }
            other => Err(format!(
                "expected {:?} at byte {}, got {:?}",
                expected as char, self.pos, other
            )),
        }
    }

    fn parse_value(&mut self) -> Result<JsonValue, String> {
        self.skip_ws();
        self.depth += 1;
        if self.depth > MAX_JSON_DEPTH {
            return Err("JSON nesting depth limit exceeded".to_owned());
        }
        let res = match self.peek() {
            Some(b'n') => self.parse_lit(b"null", JsonValue::Null),
            Some(b't') => self.parse_lit(b"true", JsonValue::Bool(true)),
            Some(b'f') => self.parse_lit(b"false", JsonValue::Bool(false)),
            Some(b'"') => self.parse_string().map(JsonValue::Str),
            Some(b'[') => self.parse_array(),
            Some(b'{') => self.parse_object(),
            Some(b'-' | b'0'..=b'9') => self.parse_int(),
            other => Err(format!("unexpected byte {:?} at {}", other, self.pos)),
        };
        self.depth -= 1;
        res
    }

    fn parse_lit(&mut self, lit: &[u8], val: JsonValue) -> Result<JsonValue, String> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid literal at byte {}", self.pos))
        }
    }

    fn parse_int(&mut self) -> Result<JsonValue, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let digits_start = self.pos;
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(format!("leading zeros are forbidden at byte {start}"));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(format!("invalid integer at byte {start}")),
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err(format!("floating-point numbers are unsupported at byte {start}"));
        }
        if self.pos == digits_start {
            return Err(format!("empty integer at byte {start}"));
        }
        let slice = &self.input[start..self.pos];
        let n: i128 = slice.parse().map_err(|e| format!("integer overflow `{slice}`: {e}"))?;
        if n < i128::from(i64::MIN) || n > i128::from(u64::MAX) {
            return Err(format!("integer `{slice}` out of supported i64/u64 range"));
        }
        Ok(JsonValue::Int(n))
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        let hex = self
            .bytes
            .get(self.pos..self.pos + 4)
            .ok_or_else(|| "truncated \\u escape".to_owned())?;
        self.pos += 4;
        if !hex.iter().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!("non-hex \\u escape `{}`", String::from_utf8_lossy(hex)));
        }
        let mut acc: u16 = 0;
        for &b in hex {
            let nibble = match b {
                b'0'..=b'9' => (b - b'0') as u16,
                b'a'..=b'f' => (b - b'a' + 10) as u16,
                b'A'..=b'F' => (b - b'A' + 10) as u16,
                _ => unreachable!("validated as ASCII hex digit above"),
            };
            acc = (acc << 4) | nibble;
        }
        Ok(acc)
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect(b'"')?;
        let mut out = String::new();
        let mut chunk_start = self.pos;
        while let Some(&b) = self.bytes.get(self.pos) {
            match b {
                b'"' => {
                    out.push_str(&self.input[chunk_start..self.pos]);
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    out.push_str(&self.input[chunk_start..self.pos]);
                    self.pos += 1;
                    let esc = *self
                        .bytes
                        .get(self.pos)
                        .ok_or_else(|| "unterminated escape".to_owned())?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.parse_hex4()?;
                            let ch = if (0xD800..=0xDBFF).contains(&code) {
                                if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                    return Err(format!(
                                        "unpaired high surrogate \\u{code:04x} in JSON string"
                                    ));
                                }
                                self.pos += 2;
                                let low = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&low) {
                                    return Err(format!(
                                        "invalid low surrogate \\u{low:04x} after \\u{code:04x}"
                                    ));
                                }
                                let scalar = 0x10000
                                    + (((code as u32) - 0xD800) << 10)
                                    + ((low as u32) - 0xDC00);
                                char::from_u32(scalar).ok_or_else(|| {
                                    format!(
                                        "invalid Unicode scalar from surrogate pair U+{scalar:X}"
                                    )
                                })?
                            } else if (0xDC00..=0xDFFF).contains(&code) {
                                return Err(format!(
                                    "unpaired low surrogate \\u{code:04x} in JSON string"
                                ));
                            } else {
                                char::from_u32(code as u32).ok_or_else(|| {
                                    format!("invalid Unicode scalar \\u{code:04x}")
                                })?
                            };
                            out.push(ch);
                        }
                        other => return Err(format!("invalid escape \\{}", other as char)),
                    }
                    chunk_start = self.pos;
                }
                0x00..=0x1f => return Err("unescaped control character in JSON string".to_owned()),
                _ => {
                    self.pos += 1;
                }
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn parse_array(&mut self) -> Result<JsonValue, String> {
        self.expect(b'[')?;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(items));
                }
                other => return Err(format!("expected `,` or `]`, got {other:?}")),
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonValue, String> {
        self.expect(b'{')?;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            self.expect(b':')?;
            let val = self.parse_value()?;
            if map.insert(key.clone(), val).is_some() {
                return Err(format!("duplicate JSON object key `{key}`"));
            }
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                other => return Err(format!("expected `,` or `}}`, got {other:?}")),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_handles_surrogates_u64_canonicalization_and_rejects_malformed_inputs() {
        assert!(parse_json(r#"{"a":1,"a":2}"#).is_err());
        assert!(parse_json(r#"{"x":{"a":1,"a":2}}"#).is_err());
        assert!(parse_json("01").is_err());
        assert!(parse_json("-01").is_err());
        assert!(parse_json("1.5").is_err());
        assert!(parse_json("1e2").is_err());
        assert!(parse_json("123 trailing").is_err());
        assert!(parse_json("\"a\nb\"").is_err());
        assert!(parse_json(r#""\uD83D""#).is_err());
        assert!(parse_json(r#""\uDE00""#).is_err());
        assert!(parse_json(r#""\uD83D\u0041""#).is_err());
        // Strict RFC 8259 `\uXXXX` rejects signs, whitespace, and non-hex.
        assert!(parse_json(r#""\u+041""#).is_err());
        assert!(parse_json(r#""\u-041""#).is_err());
        assert!(parse_json(r#""\u 041""#).is_err());
        assert!(parse_json(r#""\u004g""#).is_err());
        assert!(parse_json(r#""\u041""#).is_err());

        let emoji = parse_json(r#""\uD83D\uDE00""#).unwrap();
        assert_eq!(emoji, JsonValue::Str("😀".to_owned()));

        let u64_max = parse_json("18446744073709551615").unwrap();
        assert_eq!(u64_max.as_u64(), Some(u64::MAX));
        assert_eq!(parse_json("-1").unwrap().as_u64(), None);
        assert!(parse_json("18446744073709551616").is_err());

        let depth_129 = format!("{}{}", "[".repeat(129), "]".repeat(129));
        assert!(parse_json(&depth_129).unwrap_err().contains("nesting depth"));

        let val = parse_json(r#"{"b": [1, true, null, "\b\f\n\r\t\u0001"], "a": "hi"}"#).unwrap();
        let canonical = val.to_canonical_json();
        assert_eq!(canonical, r#"{"a":"hi","b":[1,true,null,"\b\f\n\r\t\u0001"]}"#);
        assert_eq!(parse_json(&canonical).unwrap(), val);
    }

    #[test]
    fn read_regular_bounded_enforces_limits_and_symlink_rejection() {
        let dir =
            std::env::temp_dir().join(format!("anneal-core-verified-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let regular = dir.join("input.json");
        fs::write(&regular, b"12345").unwrap();
        let other_regular = dir.join("other.json");
        fs::write(&other_regular, b"1234567").unwrap();
        let regular_meta = fs::symlink_metadata(&regular).unwrap();

        assert_eq!(read_regular_bounded(&regular, 5).unwrap(), b"12345");
        assert_eq!(read_regular_bounded_optional(&regular, 5).unwrap(), Some(b"12345".to_vec()));
        assert_eq!(read_regular_bounded_optional(&dir.join("missing.json"), 16).unwrap(), None);
        assert!(read_regular_bounded(&regular, 4).unwrap_err().contains("limit"));
        assert!(read_regular_bounded_optional(&regular, 4).unwrap_err().contains("limit"));
        assert!(read_regular_bounded(&dir, 1024).unwrap_err().contains("regular file"));
        assert!(open_regular_nofollow_nonblock(&regular).is_ok());

        // Exercise post-lstat file-identity check against a swapped file.
        assert!(
            open_regular_after_lstat(&other_regular, &regular_meta)
                .unwrap_err()
                .contains("changed between stat and open")
        );

        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt as _;

            let link = dir.join("link.json");
            std::os::unix::fs::symlink(&regular, &link).unwrap();
            assert!(read_regular_bounded(&link, 16).unwrap_err().contains("symlink"));
            assert!(open_regular_nofollow_nonblock(&link).unwrap_err().contains("symlink"));
            assert!(read_regular_bounded_optional(&link, 16).unwrap_err().contains("symlink"));

            // Directly exercise `unix_nofollow_nonblock_flags()` against the
            // host kernel so `O_NOFOLLOW` is not masked by `symlink_metadata`.
            #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
            const ELOOP: i32 = 40;
            #[cfg(target_os = "macos")]
            const ELOOP: i32 = 62;
            let link_open_err = fs::OpenOptions::new()
                .read(true)
                .custom_flags(unix_nofollow_nonblock_flags())
                .open(&link)
                .expect_err("O_NOFOLLOW must reject symlink at open(2)");
            assert_eq!(link_open_err.raw_os_error(), Some(ELOOP));

            // Exercise `open_regular_after_lstat` directly against a swapped
            // symlink so `O_NOFOLLOW` wiring inside the helper is verified.
            assert!(
                open_regular_after_lstat(&link, &regular_meta).unwrap_err().contains("cannot open")
            );

            // A dangling symlink must fail closed, not return `Ok(None)`.
            let dangling = dir.join("dangling.json");
            std::os::unix::fs::symlink(dir.join("does-not-exist"), &dangling).unwrap();
            assert!(read_regular_bounded_optional(&dangling, 16).unwrap_err().contains("symlink"));

            let fifo = dir.join("input.fifo");
            let status =
                std::process::Command::new("mkfifo").arg(&fifo).status().expect("spawn mkfifo");
            assert!(status.success(), "mkfifo failed: {status}");

            // Directly exercise `O_NONBLOCK` against the host kernel so
            // opening a reader-only FIFO returns immediately (`!is_file`).
            let fifo_file = fs::OpenOptions::new()
                .read(true)
                .custom_flags(unix_nofollow_nonblock_flags())
                .open(&fifo)
                .expect("O_NONBLOCK must open FIFO without blocking");
            assert!(!fifo_file.metadata().unwrap().is_file());
            drop(fifo_file);

            // Exercise `open_regular_after_lstat` directly against a swapped
            // FIFO so `O_NONBLOCK` and post-open `!is_file()` are verified.
            assert!(
                open_regular_after_lstat(&fifo, &regular_meta)
                    .unwrap_err()
                    .contains("expected regular file")
            );

            assert!(open_regular_nofollow_nonblock(&fifo).unwrap_err().contains("regular file"));
            assert!(read_regular_bounded(&fifo, 16).unwrap_err().contains("regular file"));
            assert!(read_regular_bounded_optional(&fifo, 16).unwrap_err().contains("regular file"));
        }

        let _ = fs::remove_dir_all(&dir);
    }
}
