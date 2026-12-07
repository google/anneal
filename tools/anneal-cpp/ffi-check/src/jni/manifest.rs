// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Strict parser for `jni_manifest.json` (`schema_version == 1`), emitted by
//! `tools/anneal-jni-extract/AnnealJniExtract.java`.

use std::collections::BTreeSet;

use serde_json::Value;

use crate::{
    cpp_bundle::{
        as_obj, opt_bool, opt_field, opt_str, parse_jni_lookup, req_arr, req_bool, req_str,
        req_u64, CppJniLookup,
    },
    jni::mangle::{
        is_valid_jvm_field_name, is_valid_jvm_internal_class_name, is_valid_jvm_method_name,
        parse_jvm_field_descriptor, parse_jvm_method_descriptor,
    },
    report::ParseError,
};

/// One JVM method entry in a compiled `.class` file (for verifying static
/// `GetMethodID` / `GetStaticMethodID` / `LazyGet` lookups).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JvmMethodEntry {
    pub name: String,
    pub descriptor: String,
    pub is_static: bool,
    pub is_native: bool,
}

/// One JVM field entry in a compiled `.class` file (for verifying static
/// `GetFieldID` / `GetStaticFieldID` / `LazyGet` lookups).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JvmFieldEntry {
    pub name: String,
    pub descriptor: String,
    pub is_static: bool,
}

/// Compiled `.class` inventory entry inside `jni_manifest.json`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JvmClassEntry {
    pub internal_name: String,
    pub super_name: Option<String>,
    pub interfaces: Vec<String>,
    pub keep_annotations: Vec<String>,
    pub has_kotlin_metadata: bool,
    pub methods: Vec<JvmMethodEntry>,
    pub fields: Vec<JvmFieldEntry>,
}

/// One `ACC_NATIVE` method extracted from a JVM `.class` file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JniNativeMethodEntry {
    pub class_internal_name: String,
    pub method_name: String,
    pub jvm_descriptor: String,
    /// Pins JNI parameter 1 strictly to `jclass` (`true`) vs `jobject`
    /// (`false`).
    pub is_static: bool,
    /// True when two or more `ACC_NATIVE` methods in the same class share
    /// `method_name` (requiring the long mangled symbol for static binding).
    pub is_overloaded: bool,
    pub jni_short_symbol: String,
    pub jni_long_symbol: String,
    pub keep_annotations: Vec<String>,
    /// 0-based Java parameter indices carrying non-null annotations or Kotlin
    /// non-null hints.
    pub kotlin_nonnull_hints: Vec<usize>,
}

/// Top-level `jni_manifest.json` (`schema_version == 1`) document.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JniManifest {
    pub classes: Vec<JvmClassEntry>,
    pub native_methods: Vec<JniNativeMethodEntry>,
    pub static_lookups: Vec<CppJniLookup>,
}

/// Parses a `jni_manifest.json` (`schema_version == 1`) string strictly.
pub fn parse_jni_manifest_json(text: &str) -> Result<JniManifest, ParseError> {
    let value: Value = serde_json::from_str(text).map_err(|e| ParseError::Json(e.to_string()))?;
    let root = as_obj(&value, "jni_manifest")?;
    let version = req_u64(root, "schema_version", "jni_manifest")?;
    if version != 1 {
        return Err(ParseError::Schema(format!(
            "unsupported jni_manifest schema_version {version} (expected 1)"
        )));
    }

    let mut classes = Vec::new();
    let mut seen_classes = BTreeSet::new();
    if let Some(cv) = opt_field(root, "classes") {
        let arr = cv.as_array().ok_or_else(|| {
            ParseError::Schema("jni_manifest: `classes` must be an array".to_owned())
        })?;
        for c in arr {
            let entry = parse_class_entry(c)?;
            if !seen_classes.insert(entry.internal_name.clone()) {
                return Err(ParseError::Schema(format!(
                    "jni_manifest: duplicate class `{}` in `classes`",
                    entry.internal_name
                )));
            }
            classes.push(entry);
        }
    }

    let mut native_methods = Vec::new();
    let mut seen_native = BTreeSet::new();
    for m in req_arr(root, "native_methods", "jni_manifest")? {
        let entry = parse_native_method(m)?;
        let key = (
            entry.class_internal_name.clone(),
            entry.method_name.clone(),
            entry.jvm_descriptor.clone(),
        );
        if !seen_native.insert(key) {
            return Err(ParseError::Schema(format!(
                "jni_manifest: duplicate native method `{}.{}:{}` in \
                 `native_methods`",
                entry.class_internal_name, entry.method_name, entry.jvm_descriptor
            )));
        }
        native_methods.push(entry);
    }

    let mut static_lookups = Vec::new();
    if let Some(lv) = opt_field(root, "static_lookups") {
        let arr = lv.as_array().ok_or_else(|| {
            ParseError::Schema("jni_manifest: `static_lookups` must be an array".to_owned())
        })?;
        for l in arr {
            static_lookups.push(parse_jni_lookup(l, "jni_manifest.static_lookups")?);
        }
    }

    validate_class_native_consistency(&classes, &native_methods)?;

    Ok(JniManifest { classes, native_methods, static_lookups })
}

fn validate_class_native_consistency(
    classes: &[JvmClassEntry],
    native_methods: &[JniNativeMethodEntry],
) -> Result<(), ParseError> {
    let mut native_map = std::collections::BTreeMap::new();
    for nm in native_methods {
        native_map.insert(
            (nm.class_internal_name.as_str(), nm.method_name.as_str(), nm.jvm_descriptor.as_str()),
            nm.is_static,
        );
    }
    let mut class_map = std::collections::BTreeMap::new();
    for cls in classes {
        class_map.insert(cls.internal_name.as_str(), cls);
        for m in &cls.methods {
            if !m.is_native {
                continue;
            }
            let key = (cls.internal_name.as_str(), m.name.as_str(), m.descriptor.as_str());
            match native_map.get(&key) {
                None => {
                    return Err(ParseError::Schema(format!(
                        "jni_manifest: class method `{}.{}:{}` is marked \
                         `is_native: true` in `classes[]` but missing from \
                         `native_methods[]`",
                        cls.internal_name, m.name, m.descriptor
                    )));
                }
                Some(&nm_is_static) if nm_is_static != m.is_static => {
                    return Err(ParseError::Schema(format!(
                        "jni_manifest: method `{}.{}:{}` disagrees on \
                         `is_static` between `classes[]` ({}) and \
                         `native_methods[]` ({nm_is_static})",
                        cls.internal_name, m.name, m.descriptor, m.is_static
                    )));
                }
                Some(_) => {}
            }
        }
    }
    for nm in native_methods {
        if let Some(cls) = class_map.get(nm.class_internal_name.as_str()) {
            let matching = cls
                .methods
                .iter()
                .find(|m| m.name == nm.method_name && m.descriptor == nm.jvm_descriptor);
            match matching {
                None => {
                    return Err(ParseError::Schema(format!(
                        "jni_manifest: native method `{}.{}:{}` appears in \
                         `native_methods[]` but is missing from `classes[]` \
                         entry `{}`",
                        nm.class_internal_name,
                        nm.method_name,
                        nm.jvm_descriptor,
                        cls.internal_name
                    )));
                }
                Some(m) if !m.is_native => {
                    return Err(ParseError::Schema(format!(
                        "jni_manifest: native method `{}.{}:{}` appears in \
                         `native_methods[]` but has `is_native: false` in \
                         `classes[]`",
                        nm.class_internal_name, nm.method_name, nm.jvm_descriptor
                    )));
                }
                Some(m) if m.is_static != nm.is_static => {
                    return Err(ParseError::Schema(format!(
                        "jni_manifest: native method `{}.{}:{}` disagrees on \
                         `is_static` between `classes[]` ({}) and \
                         `native_methods[]` ({})",
                        nm.class_internal_name,
                        nm.method_name,
                        nm.jvm_descriptor,
                        m.is_static,
                        nm.is_static
                    )));
                }
                Some(_) => {}
            }
        }
    }
    Ok(())
}

fn parse_string_list(
    o: &serde_json::Map<String, Value>,
    key: &str,
    ctx: &str,
) -> Result<Vec<String>, ParseError> {
    let Some(v) = opt_field(o, key) else {
        return Ok(Vec::new());
    };
    let arr = v
        .as_array()
        .ok_or_else(|| ParseError::Schema(format!("{ctx}: `{key}` must be an array")))?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let s = item
            .as_str()
            .ok_or_else(|| ParseError::Schema(format!("{ctx}: `{key}` entries must be strings")))?;
        out.push(s.to_owned());
    }
    Ok(out)
}

fn parse_class_entry(v: &Value) -> Result<JvmClassEntry, ParseError> {
    let o = as_obj(v, "jni_manifest.class")?;
    let internal_name = req_str(o, "internal_name", "jni_manifest.class")?;
    if !is_valid_jvm_internal_class_name(&internal_name) {
        return Err(ParseError::Schema(format!(
            "jni_manifest.class: invalid internal_name `{internal_name}`"
        )));
    }
    let ctx = format!("jni_manifest.class `{internal_name}`");
    let super_name = opt_str(o, "super_name", &ctx)?;
    if let Some(ref sup) = super_name {
        if !is_valid_jvm_internal_class_name(sup) {
            return Err(ParseError::Schema(format!("{ctx}: invalid super_name `{sup}`")));
        }
    }
    let interfaces = parse_string_list(o, "interfaces", &ctx)?;
    for iface in &interfaces {
        if !is_valid_jvm_internal_class_name(iface) {
            return Err(ParseError::Schema(format!("{ctx}: invalid interface `{iface}`")));
        }
    }
    let keep_annotations = parse_string_list(o, "keep_annotations", &ctx)?;
    let has_kotlin_metadata = opt_bool(o, "has_kotlin_metadata", &ctx)?.unwrap_or(false);

    let mut methods = Vec::new();
    let mut seen_methods = BTreeSet::new();
    if let Some(mv) = opt_field(o, "methods") {
        let arr = mv
            .as_array()
            .ok_or_else(|| ParseError::Schema(format!("{ctx}: `methods` must be an array")))?;
        for m in arr {
            let mo = as_obj(m, &ctx)?;
            let name = req_str(mo, "name", &ctx)?;
            if !is_valid_jvm_method_name(&name, true) {
                return Err(ParseError::Schema(format!("{ctx}: invalid method name `{name}`")));
            }
            let descriptor = req_str(mo, "descriptor", &ctx)?;
            let _ = parse_jvm_method_descriptor(&descriptor)?;
            if !seen_methods.insert((name.clone(), descriptor.clone())) {
                return Err(ParseError::Schema(format!(
                    "{ctx}: duplicate method `{name}{descriptor}` in `methods`"
                )));
            }
            methods.push(JvmMethodEntry {
                name,
                descriptor,
                is_static: req_bool(mo, "is_static", &ctx)?,
                is_native: opt_bool(mo, "is_native", &ctx)?.unwrap_or(false),
            });
        }
    }

    let mut fields = Vec::new();
    let mut seen_fields = BTreeSet::new();
    if let Some(fv) = opt_field(o, "fields") {
        let arr = fv
            .as_array()
            .ok_or_else(|| ParseError::Schema(format!("{ctx}: `fields` must be an array")))?;
        for f in arr {
            let fo = as_obj(f, &ctx)?;
            let name = req_str(fo, "name", &ctx)?;
            if !is_valid_jvm_field_name(&name) {
                return Err(ParseError::Schema(format!("{ctx}: invalid field name `{name}`")));
            }
            let descriptor = req_str(fo, "descriptor", &ctx)?;
            let _ = parse_jvm_field_descriptor(&descriptor)?;
            if !seen_fields.insert((name.clone(), descriptor.clone())) {
                return Err(ParseError::Schema(format!(
                    "{ctx}: duplicate field `{name}:{descriptor}` in `fields`"
                )));
            }
            fields.push(JvmFieldEntry {
                name,
                descriptor,
                is_static: req_bool(fo, "is_static", &ctx)?,
            });
        }
    }

    Ok(JvmClassEntry {
        internal_name,
        super_name,
        interfaces,
        keep_annotations,
        has_kotlin_metadata,
        methods,
        fields,
    })
}

fn parse_native_method(v: &Value) -> Result<JniNativeMethodEntry, ParseError> {
    let o = as_obj(v, "jni_manifest.native_method")?;
    let class_internal_name = req_str(o, "class_internal_name", "jni_manifest.native_method")?;
    if !is_valid_jvm_internal_class_name(&class_internal_name) {
        return Err(ParseError::Schema(format!(
            "jni_manifest.native_method: invalid class_internal_name \
             `{class_internal_name}`"
        )));
    }
    let method_name = req_str(o, "method_name", "jni_manifest.native_method")?;
    if !is_valid_jvm_method_name(&method_name, false) {
        return Err(ParseError::Schema(format!(
            "jni_manifest.native_method: invalid native method_name \
             `{method_name}`"
        )));
    }
    let ctx = format!("jni_manifest.native_method `{class_internal_name}.{method_name}`");
    let jvm_descriptor = req_str(o, "jvm_descriptor", &ctx)?;
    let is_static = req_bool(o, "is_static", &ctx)?;
    let is_overloaded = req_bool(o, "is_overloaded", &ctx)?;
    let jni_short_symbol = req_str(o, "jni_short_symbol", &ctx)?;
    let jni_long_symbol = req_str(o, "jni_long_symbol", &ctx)?;
    let keep_annotations = parse_string_list(o, "keep_annotations", &ctx)?;
    let mut kotlin_nonnull_hints = Vec::new();
    if let Some(hv) = opt_field(o, "kotlin_nonnull_hints") {
        let arr = hv.as_array().ok_or_else(|| {
            ParseError::Schema(format!("{ctx}: `kotlin_nonnull_hints` must be an array"))
        })?;
        for item in arr {
            let idx = item.as_u64().ok_or_else(|| {
                ParseError::Schema(format!(
                    "{ctx}: `kotlin_nonnull_hints` entries must be non-negative integers"
                ))
            })?;
            kotlin_nonnull_hints.push(usize::try_from(idx).map_err(|_| {
                ParseError::Schema(format!("{ctx}: `kotlin_nonnull_hints` index out of range"))
            })?);
        }
    }
    let _ = opt_str(o, "source_file", &ctx)?;
    Ok(JniNativeMethodEntry {
        class_internal_name,
        method_name,
        jvm_descriptor,
        is_static,
        is_overloaded,
        jni_short_symbol,
        jni_long_symbol,
        keep_annotations,
        kotlin_nonnull_hints,
    })
}
