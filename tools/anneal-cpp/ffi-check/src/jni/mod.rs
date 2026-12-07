// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Multi-language JNI signature, ABI, receiver, `RegisterNatives`, static
//! lookup, and panic-strategy parity checking (`anneal-ffi-check --jni`).

pub mod check;
pub mod mangle;
pub mod manifest;
pub mod rust_exports;

#[cfg(test)]
mod tests;

pub use check::{check_jni, JniCheckOutcome};
pub use mangle::{
    jni_long_symbol, jni_mangle_component, jni_short_symbol, parse_jvm_field_descriptor,
    parse_jvm_method_descriptor, JvmMethodDescriptor, JvmType,
};
pub use manifest::{
    parse_jni_manifest_json, JniManifest, JniNativeMethodEntry, JvmClassEntry, JvmFieldEntry,
    JvmMethodEntry,
};
pub use rust_exports::{
    extract_rust_jni_exports_from_source, parse_rust_jni_exports_json, RustJniEnvKind,
    RustJniExport, RustJniExports, RustJniParam, RustJniReceiver, RustJniType,
};

use crate::{cpp_bundle::parse_cpp_bundle, report::ParseError, rust_desc::PanicStrategy};

/// High-level entry point for `--jni` mode, accepting `jni_manifest.json`,
/// optional `rust_jni_exports.json` (or raw Rust source + target triple +
/// panic strategy), and optional `RawCppBundle` JSON.
pub fn verify_jni_inputs(
    jni_manifest_json: &str,
    rust_jni_exports_json: Option<&str>,
    rust_jni_source: Option<(&str, &str, PanicStrategy)>,
    cpp_bundle_json: Option<&str>,
) -> Result<JniCheckOutcome, ParseError> {
    if rust_jni_exports_json.is_some() && rust_jni_source.is_some() {
        return Err(ParseError::Schema(
            "cannot combine `--rust-jni-exports` with `--rust-jni-src`".to_owned(),
        ));
    }
    let manifest = parse_jni_manifest_json(jni_manifest_json)?;
    let rust = match (rust_jni_exports_json, rust_jni_source) {
        (Some(json), None) => Some(parse_rust_jni_exports_json(json)?),
        (None, Some((src, triple, strategy))) => {
            Some(extract_rust_jni_exports_from_source(src, triple, strategy)?)
        }
        (None, None) => None,
        (Some(_), Some(_)) => unreachable!(),
    };
    let cpp = match cpp_bundle_json {
        Some(json) => Some(parse_cpp_bundle(json)?),
        None => None,
    };
    Ok(check_jni(&manifest, rust.as_ref(), cpp.as_ref()))
}
