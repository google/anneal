// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Zero-external-crate, `serde`-free compiler-independent MIR intermediate
//! representation types shared between Stage O observers (`raw`) and Stage L
//! lowering (`ast`).
//!
//! Documented Ring-0 exception in `skills/README.md` ("Dependencies in
//! `trusted/`") and `docs/trust-model.md` Section 3: this crate depends solely
//! on `anneal-core-verified` (`0` external Cargo registry crates, `0` `serde`,
//! `#![forbid(unsafe_code)]`) so non-Cargo build systems and independent
//! verifiers can compile Stage O/L components directly with `rustc`.

#![forbid(unsafe_code)]

#[cfg(any(feature = "raw", feature = "ast"))]
use std::collections::BTreeMap;

pub use anneal_core_verified::JsonValue;

#[cfg(feature = "ast")]
pub mod ast;
#[cfg(feature = "raw")]
pub mod raw;

/// Maximum object size admitted in 64-bit Rust (`isize::MAX as u64`, i.e.,
/// `2^63 - 1`), matching Rust's single-allocation limit
/// (`src/behavior-considered-undefined.md:149-152`, `rust-lang/reference`
/// `ad35aca481751a06afeb23820a672b0f3b11a476`; cross-referenced in
/// `Trusted.MirSemantics.Memory.allocIdsValid`):
///
/// > "In particular, the dynamic size of a Rust value (as determined by
/// > `size_of_val`) must never exceed `isize::MAX`, since it is impossible for
/// > a single allocation to be larger than `isize::MAX`."
pub const MAX_ISIZE_BYTES: u64 = (1u64 << 63) - 1;

/// Maximum alignment exponent (`2^29` bytes), matching `rustc_abi::Align::MAX`
/// (`compiler/rustc_abi/src/lib.rs:1057-1058`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`; cross-referenced in
/// `Trusted.MirAst.validTargetLayoutProfile` and
/// `Trusted.MirSemantics.Memory.allocIdsValid`):
///
/// > "// LLVM has a maximal supported alignment of 2^29, we inherit that.
/// > pub const MAX: Align = Align { pow2: 29 };"
pub const MAX_ALIGN_LOG2: u32 = 29;

/// Wire schema version for [`raw::RawMirBundle`] (`raw-mir-v1.json`).
pub const RAW_MIR_SCHEMA_VERSION: u64 = 1;

/// Wire schema version for the Phase-1a [`ast::Program`] core subset scaffold
/// (distinct from legacy `anneal-rustc-capture` wire version 5 until full
/// Stage-L lowering graduates all `Trusted.MirAst` constructors).
pub const MIR_IR_AST_SCAFFOLD_VERSION: u64 = 1;

/// Return whether `s` is a 64-character lowercase hexadecimal SHA-256 digest.
pub fn is_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Return whether `s` is a 40-character lowercase hexadecimal Git commit SHA.
pub fn is_sha40_hex(s: &str) -> bool {
    s.len() == 40 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Return whether `s` is a canonical `pkg_key` (`C_<crate>_<maj>_<min>_<patch>`
/// with ASCII alphanumeric or `_` characters).
pub fn is_valid_pkg_key(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("C_") else {
        return false;
    };
    !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// Parse a canonical base-10 `u128` string without leading zeros or sign.
#[cfg(feature = "ast")]
pub(crate) fn parse_u128_decimal(s: &str, ctx: &str) -> Result<u128, String> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("{ctx}: expected base-10 unsigned integer string, got `{s}`"));
    }
    if s.len() > 1 && s.starts_with('0') {
        return Err(format!("{ctx}: leading zeros are forbidden in `{s}`"));
    }
    s.parse::<u128>().map_err(|e| format!("{ctx}: u128 overflow in `{s}`: {e}"))
}

#[cfg(any(feature = "raw", feature = "ast"))]
pub(crate) fn expect_obj<'a>(
    v: &'a JsonValue,
    ctx: &str,
) -> Result<&'a BTreeMap<String, JsonValue>, String> {
    v.as_object().ok_or_else(|| format!("{ctx}: expected JSON object"))
}

#[cfg(any(feature = "raw", feature = "ast"))]
pub(crate) fn check_allowed_keys(
    obj: &BTreeMap<String, JsonValue>,
    allowed: &[&str],
    ctx: &str,
) -> Result<(), String> {
    for k in obj.keys() {
        if !allowed.contains(&k.as_str()) {
            return Err(format!("{ctx}: unexpected key `{k}`"));
        }
    }
    Ok(())
}

#[cfg(any(feature = "raw", feature = "ast"))]
pub(crate) fn req_field<'a>(
    obj: &'a BTreeMap<String, JsonValue>,
    key: &str,
    ctx: &str,
) -> Result<&'a JsonValue, String> {
    obj.get(key).ok_or_else(|| format!("{ctx}: missing required key `{key}`"))
}

#[cfg(any(feature = "raw", feature = "ast"))]
pub(crate) fn req_str<'a>(
    obj: &'a BTreeMap<String, JsonValue>,
    key: &str,
    ctx: &str,
) -> Result<&'a str, String> {
    req_field(obj, key, ctx)?.as_str().ok_or_else(|| format!("{ctx}.{key}: expected JSON string"))
}

#[cfg(feature = "raw")]
pub(crate) fn req_opt_str(
    obj: &BTreeMap<String, JsonValue>,
    key: &str,
    ctx: &str,
) -> Result<Option<String>, String> {
    match req_field(obj, key, ctx)? {
        JsonValue::Null => Ok(None),
        JsonValue::Str(s) => Ok(Some(s.clone())),
        _ => Err(format!("{ctx}.{key}: expected string or null")),
    }
}

#[cfg(any(feature = "raw", feature = "ast"))]
pub(crate) fn req_bool(
    obj: &BTreeMap<String, JsonValue>,
    key: &str,
    ctx: &str,
) -> Result<bool, String> {
    req_field(obj, key, ctx)?.as_bool().ok_or_else(|| format!("{ctx}.{key}: expected JSON boolean"))
}

#[cfg(any(feature = "raw", feature = "ast"))]
pub(crate) fn req_u64(
    obj: &BTreeMap<String, JsonValue>,
    key: &str,
    ctx: &str,
) -> Result<u64, String> {
    req_field(obj, key, ctx)?
        .as_u64()
        .ok_or_else(|| format!("{ctx}.{key}: expected unsigned 64-bit integer"))
}

#[cfg(any(feature = "raw", feature = "ast"))]
pub(crate) fn req_u32(
    obj: &BTreeMap<String, JsonValue>,
    key: &str,
    ctx: &str,
) -> Result<u32, String> {
    let n = req_u64(obj, key, ctx)?;
    u32::try_from(n).map_err(|_| format!("{ctx}.{key}: value {n} exceeds u32::MAX"))
}

#[cfg(any(feature = "raw", feature = "ast"))]
pub(crate) fn req_arr<'a>(
    obj: &'a BTreeMap<String, JsonValue>,
    key: &str,
    ctx: &str,
) -> Result<&'a [JsonValue], String> {
    req_field(obj, key, ctx)?.as_array().ok_or_else(|| format!("{ctx}.{key}: expected JSON array"))
}

#[cfg(feature = "raw")]
pub(crate) fn req_str_vec(
    obj: &BTreeMap<String, JsonValue>,
    key: &str,
    ctx: &str,
) -> Result<Vec<String>, String> {
    let arr = req_arr(obj, key, ctx)?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let s = item.as_str().ok_or_else(|| format!("{ctx}.{key}[{i}]: expected JSON string"))?;
        out.push(s.to_owned());
    }
    Ok(out)
}

#[cfg(feature = "raw")]
pub(crate) fn req_u32_vec(
    obj: &BTreeMap<String, JsonValue>,
    key: &str,
    ctx: &str,
) -> Result<Vec<u32>, String> {
    let arr = req_arr(obj, key, ctx)?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let n =
            item.as_u64().ok_or_else(|| format!("{ctx}.{key}[{i}]: expected unsigned integer"))?;
        out.push(
            u32::try_from(n)
                .map_err(|_| format!("{ctx}.{key}[{i}]: value {n} exceeds u32::MAX"))?,
        );
    }
    Ok(out)
}

#[cfg(any(feature = "raw", feature = "ast"))]
pub(crate) fn req_u64_vec(
    obj: &BTreeMap<String, JsonValue>,
    key: &str,
    ctx: &str,
) -> Result<Vec<u64>, String> {
    let arr = req_arr(obj, key, ctx)?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let n =
            item.as_u64().ok_or_else(|| format!("{ctx}.{key}[{i}]: expected unsigned integer"))?;
        out.push(n);
    }
    Ok(out)
}

#[cfg(any(feature = "raw", feature = "ast"))]
pub(crate) fn j_str(s: &str) -> JsonValue {
    JsonValue::Str(s.to_owned())
}

#[cfg(feature = "raw")]
pub(crate) fn j_opt_str(s: &Option<String>) -> JsonValue {
    match s {
        Some(v) => JsonValue::Str(v.clone()),
        None => JsonValue::Null,
    }
}

#[cfg(any(feature = "raw", feature = "ast"))]
pub(crate) fn j_u64(n: u64) -> JsonValue {
    JsonValue::Int(i128::from(n))
}

#[cfg(any(feature = "raw", feature = "ast"))]
pub(crate) fn j_u32(n: u32) -> JsonValue {
    JsonValue::Int(i128::from(n))
}

#[cfg(feature = "raw")]
pub(crate) fn j_str_vec(items: &[String]) -> JsonValue {
    JsonValue::Array(items.iter().map(|s| JsonValue::Str(s.clone())).collect())
}

#[cfg(feature = "raw")]
pub(crate) fn j_u32_vec(items: &[u32]) -> JsonValue {
    JsonValue::Array(items.iter().map(|&n| j_u32(n)).collect())
}

#[cfg(any(feature = "raw", feature = "ast"))]
pub(crate) fn j_u64_vec(items: &[u64]) -> JsonValue {
    JsonValue::Array(items.iter().map(|&n| j_u64(n)).collect())
}
