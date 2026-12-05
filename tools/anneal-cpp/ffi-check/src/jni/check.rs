// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cross-language JNI signature, ABI, receiver, `RegisterNatives`, lookup, and
//! panic-strategy parity engine (`anneal-ffi-check --jni`).

use std::collections::{BTreeMap, BTreeSet};

use crate::{
    check::check_export_panic_strategy,
    cpp_bundle::{CppBundle, CppFunction, CppJniLookup, CppMethodKind, CppType, JniLookupKind},
    jni::{
        mangle::{
            jni_long_symbol, jni_short_symbol, parse_jvm_method_descriptor,
            validate_jni_static_mangle_bindability, JvmMethodDescriptor, JvmType,
        },
        manifest::{JniManifest, JniNativeMethodEntry, JvmClassEntry},
        rust_exports::{RustJniExport, RustJniExports, RustJniReceiver, RustJniType},
    },
    report::{CheckReport, Diagnostic, DiagnosticCategory, DiagnosticCode, Warning},
    rust_desc::{RustAbi, TargetOs},
};

/// Result of running `--jni` parity verification across `jni_manifest.json`,
/// optional `rust_jni_exports.json`, and optional `RawCppBundle`.
#[derive(Debug, Clone)]
pub struct JniCheckOutcome {
    pub report: CheckReport,
    pub native_methods_checked: usize,
    pub rust_exports_checked: usize,
    pub register_natives_checked: usize,
    pub lookups_checked: usize,
}

/// Runs full fail-closed JNI parity checks across a compiled JVM manifest,
/// optional Rust JNI exports, and optional C/C++ `RawCppBundle`.
pub fn check_jni(
    manifest: &JniManifest,
    rust: Option<&RustJniExports>,
    cpp: Option<&CppBundle>,
) -> JniCheckOutcome {
    let mut engine = JniEngine::new(manifest, rust, cpp);
    engine.run();
    engine.finish()
}

struct JniEngine<'a> {
    manifest: &'a JniManifest,
    rust: Option<&'a RustJniExports>,
    cpp: Option<&'a CppBundle>,
    classes_by_name: BTreeMap<&'a str, &'a JvmClassEntry>,
    rust_by_sym: BTreeMap<&'a str, Vec<&'a RustJniExport>>,
    cpp_by_sym: BTreeMap<&'a str, Vec<&'a CppFunction>>,
    matched_rust_syms: BTreeSet<&'a str>,
    matched_cpp_syms: BTreeSet<&'a str>,
    native_methods_checked: usize,
    rust_exports_checked: usize,
    register_natives_checked: usize,
    lookups_checked: usize,
    diagnostics: Vec<Diagnostic>,
    warnings: Vec<Warning>,
}

impl<'a> JniEngine<'a> {
    fn new(
        manifest: &'a JniManifest,
        rust: Option<&'a RustJniExports>,
        cpp: Option<&'a CppBundle>,
    ) -> Self {
        let mut classes_by_name = BTreeMap::new();
        for c in &manifest.classes {
            classes_by_name.insert(c.internal_name.as_str(), c);
        }
        let mut rust_by_sym: BTreeMap<&'a str, Vec<&'a RustJniExport>> = BTreeMap::new();
        if let Some(r) = rust {
            for exp in &r.exports {
                rust_by_sym.entry(exp.export_symbol.as_str()).or_default().push(exp);
            }
        }
        let mut cpp_by_sym: BTreeMap<&'a str, Vec<&'a CppFunction>> = BTreeMap::new();
        if let Some(b) = cpp {
            for f in &b.functions {
                cpp_by_sym.entry(f.symbol.as_str()).or_default().push(f);
            }
        }
        Self {
            manifest,
            rust,
            cpp,
            classes_by_name,
            rust_by_sym,
            cpp_by_sym,
            matched_rust_syms: BTreeSet::new(),
            matched_cpp_syms: BTreeSet::new(),
            native_methods_checked: 0,
            rust_exports_checked: 0,
            register_natives_checked: 0,
            lookups_checked: 0,
            diagnostics: Vec::new(),
            warnings: Vec::new(),
        }
    }

    fn push(
        &mut self,
        code: DiagnosticCode,
        category: DiagnosticCategory,
        subject: impl Into<String>,
        message: impl Into<String>,
        remediation: impl Into<String>,
    ) {
        self.diagnostics.push(Diagnostic {
            code,
            category,
            subject: subject.into(),
            message: message.into(),
            remediation: remediation.into(),
        });
    }

    fn run(&mut self) {
        self.check_target_policy();
        let dyn_bindings = self.check_register_natives();
        self.check_native_methods(&dyn_bindings);
        self.check_orphan_and_rust_exports();
        self.check_all_lookups();
    }

    fn check_target_policy(&mut self) {
        if let (Some(r), Some(c)) = (self.rust, self.cpp) {
            if r.target_triple != c.target_triple {
                self.push(
                    DiagnosticCode::TargetTripleMismatch,
                    DiagnosticCategory::TargetPolicy,
                    "jni:target_policy",
                    format!(
                        "target triple mismatch between rust_jni_exports \
                         (`{}`) and RawCppBundle (`{}`)",
                        r.target_triple, c.target_triple
                    ),
                    "extract both JNI descriptors for the same target triple",
                );
            }
        }
        if let Some(r) = self.rust {
            let os = TargetOs::from_triple(&r.target_triple);
            if !matches!(os, TargetOs::Android | TargetOs::Linux) {
                self.push(
                    DiagnosticCode::CallingConvMismatch,
                    DiagnosticCategory::TargetPolicy,
                    "jni:target_policy",
                    format!(
                        "unsupported JNI target triple `{}` (OS `{}`); only \
                         Linux and Android targets are admitted",
                        r.target_triple,
                        os.as_str()
                    ),
                    "supply a Linux or Android target triple (e.g. \
                     `aarch64-linux-android` or `x86_64-unknown-linux-gnu`)",
                );
            }
        }
        if let Some(c) = self.cpp {
            let os = TargetOs::from_triple(&c.target_triple);
            if !matches!(os, TargetOs::Android | TargetOs::Linux) {
                self.push(
                    DiagnosticCode::CallingConvMismatch,
                    DiagnosticCategory::TargetPolicy,
                    "jni:target_policy",
                    format!(
                        "unsupported RawCppBundle JNI target triple `{}` \
                         (OS `{}`); only Linux and Android targets are \
                         admitted",
                        c.target_triple,
                        os.as_str()
                    ),
                    "supply a Linux or Android RawCppBundle target triple",
                );
            }
        }
    }

    /// Validates all `RegisterNatives` tables in `RawCppBundle` against
    /// `jni_manifest.json`, returning a map from
    /// `(class_internal_name, method_name, jvm_descriptor)` to bound `fn_ptr`
    /// symbols.
    fn check_register_natives(&mut self) -> BTreeMap<(String, String, String), BTreeSet<String>> {
        let mut bound: BTreeMap<(String, String, String), BTreeSet<String>> = BTreeMap::new();
        let mut seen_reg_entries: BTreeSet<(String, String, String, String)> = BTreeSet::new();
        let cpp_regs = self.cpp.map(|c| c.jni_registrations.as_slice()).unwrap_or(&[]);
        let rust_regs = self.rust.map(|r| r.registrations.as_slice()).unwrap_or(&[]);
        if cpp_regs.is_empty() && rust_regs.is_empty() {
            return bound;
        }
        let mut native_index: BTreeMap<(&str, &str, &str), &JniNativeMethodEntry> = BTreeMap::new();
        for nm in &self.manifest.native_methods {
            native_index.insert(
                (
                    nm.class_internal_name.as_str(),
                    nm.method_name.as_str(),
                    nm.jvm_descriptor.as_str(),
                ),
                nm,
            );
        }

        for reg in cpp_regs.iter().chain(rust_regs.iter()) {
            self.register_natives_checked += 1;
            let src_label = reg.source_function.as_deref().unwrap_or("<tu>");
            let reg_subj = format!("jni:RegisterNatives:{src_label}:{}", reg.class_name);
            if reg.is_dynamic {
                self.push(
                    DiagnosticCode::JniDynamicLookupUnsupported,
                    DiagnosticCategory::JniBoundary,
                    &reg_subj,
                    format!(
                        "`RegisterNatives` in `{src_label}` uses a dynamic \
                         class or non-constant `JNINativeMethod` table (fails \
                         closed)"
                    ),
                    "use compile-time string literals for class, method name, \
                     and JVM descriptor in static `JNINativeMethod` tables",
                );
                continue;
            }
            for m in &reg.methods {
                let m_subj = format!("{reg_subj}.{}{}", m.name, m.signature);
                if m.is_dynamic {
                    self.push(
                        DiagnosticCode::JniDynamicLookupUnsupported,
                        DiagnosticCategory::JniBoundary,
                        &m_subj,
                        "runtime-computed `JNINativeMethod` name or signature \
                         cannot be statically verified (fails closed)",
                        "replace dynamic strings with compile-time literals",
                    );
                    continue;
                }
                let parsed = match parse_jvm_method_descriptor(&m.signature) {
                    Ok(d) => d,
                    Err(e) => {
                        self.push(
                            DiagnosticCode::JniRegisterNativesMismatch,
                            DiagnosticCategory::JniBoundary,
                            &m_subj,
                            format!(
                                "malformed `RegisterNatives` descriptor `{}`: {e}",
                                m.signature
                            ),
                            "fix the JVM descriptor string in `JNINativeMethod`",
                        );
                        continue;
                    }
                };
                let key = (reg.class_name.as_str(), m.name.as_str(), m.signature.as_str());
                let Some(nm) = native_index.get(&key).copied() else {
                    self.push(
                        DiagnosticCode::JniRegisterNativesMismatch,
                        DiagnosticCategory::JniBoundary,
                        &m_subj,
                        format!(
                            "`RegisterNatives` registers `{}.{}:{}` -> `{}`, \
                             which does not match any `ACC_NATIVE` method in \
                             `jni_manifest.json`",
                            reg.class_name, m.name, m.signature, m.fn_ptr
                        ),
                        "align `JNINativeMethod` name and descriptor with the \
                         compiled Java `native` declaration",
                    );
                    continue;
                };
                let dedup_key =
                    (reg.class_name.clone(), m.name.clone(), m.signature.clone(), m.fn_ptr.clone());
                if !seen_reg_entries.insert(dedup_key) {
                    continue;
                }
                bound
                    .entry((reg.class_name.clone(), m.name.clone(), m.signature.clone()))
                    .or_default()
                    .insert(m.fn_ptr.clone());

                // Verify `fn_ptr` resolves unambiguously to a Rust export or
                // C/C++ definition (a C/C++ forward declaration alongside a
                // single Rust export is permitted).
                let exps = self.rust_by_sym.get(m.fn_ptr.as_str()).cloned().unwrap_or_default();
                let cfns = self.cpp_by_sym.get(m.fn_ptr.as_str()).cloned().unwrap_or_default();
                let cpp_defs = cfns.iter().filter(|f| f.is_definition).count();
                if exps.len() > 1 || cpp_defs > 1 || (!exps.is_empty() && cpp_defs > 0) {
                    self.push(
                        DiagnosticCode::JniAmbiguousBinding,
                        DiagnosticCategory::JniBoundary,
                        &m_subj,
                        format!(
                            "`RegisterNatives` target `{}` matches multiple \
                             definitions (rust={}, cpp_defs={cpp_defs})",
                            m.fn_ptr,
                            exps.len()
                        ),
                        "ensure each `RegisterNatives` `fnPtr` resolves to \
                         exactly one Rust or C/C++ definition",
                    );
                }
                let has_rust = !exps.is_empty();
                let has_cpp = !cfns.is_empty();
                for exp in exps {
                    self.matched_rust_syms.insert(exp.export_symbol.as_str());
                    self.check_rust_export_against_native(nm, &parsed, exp, &m_subj);
                }
                for cfn in cfns {
                    self.matched_cpp_syms.insert(cfn.symbol.as_str());
                    self.check_cpp_fn_against_native(
                        nm,
                        &parsed,
                        cfn,
                        &m_subj,
                        !has_rust && cpp_defs == 0,
                        true,
                    );
                }
                if !has_rust && !has_cpp {
                    self.push(
                        DiagnosticCode::JniRegisterNativesMismatch,
                        DiagnosticCategory::JniBoundary,
                        &m_subj,
                        format!(
                            "`RegisterNatives` target function `{}` not found \
                             in `RawCppBundle` or `rust_jni_exports`",
                            m.fn_ptr
                        ),
                        "include the defining translation unit or Rust export \
                         for the registered `fnPtr`",
                    );
                }
            }
        }
        bound
    }

    fn check_native_methods(
        &mut self,
        dyn_bindings: &BTreeMap<(String, String, String), BTreeSet<String>>,
    ) {
        let has_native_side = self.rust.is_some() || self.cpp.is_some();

        // Cross-check `classes[].methods` (`is_native` and `is_static`)
        // against `native_methods[]` so programmatically constructed manifests
        // cannot silently omit `is_native: true` methods or disagree on
        // `is_static`.
        let mut native_index: BTreeMap<(&str, &str, &str), bool> = BTreeMap::new();
        for nm in &self.manifest.native_methods {
            native_index.insert(
                (
                    nm.class_internal_name.as_str(),
                    nm.method_name.as_str(),
                    nm.jvm_descriptor.as_str(),
                ),
                nm.is_static,
            );
        }
        let mut class_index: BTreeMap<&str, &super::manifest::JvmClassEntry> = BTreeMap::new();
        for cls in &self.manifest.classes {
            class_index.insert(cls.internal_name.as_str(), cls);
            for m in &cls.methods {
                if !m.is_native {
                    continue;
                }
                let subject = format!("jni:{}.{}:{}", cls.internal_name, m.name, m.descriptor);
                let key = (cls.internal_name.as_str(), m.name.as_str(), m.descriptor.as_str());
                match native_index.get(&key) {
                    None => self.push(
                        DiagnosticCode::JniManglingMismatch,
                        DiagnosticCategory::JniBoundary,
                        &subject,
                        format!(
                            "class method `{}.{}:{}` is marked `is_native: true` \
                             in `classes[]` but missing from `native_methods[]`",
                            cls.internal_name, m.name, m.descriptor
                        ),
                        "regenerate `jni_manifest.json` from the complete class",
                    ),
                    Some(&nm_is_static) if nm_is_static != m.is_static => self.push(
                        DiagnosticCode::JniManglingMismatch,
                        DiagnosticCategory::JniBoundary,
                        &subject,
                        format!(
                            "method `{}.{}:{}` disagrees on `is_static` between \
                             `classes[]` ({}) and `native_methods[]` ({nm_is_static})",
                            cls.internal_name, m.name, m.descriptor, m.is_static
                        ),
                        "regenerate `jni_manifest.json` from the complete class",
                    ),
                    Some(_) => {}
                }
            }
        }
        for nm in &self.manifest.native_methods {
            if let Some(cls) = class_index.get(nm.class_internal_name.as_str()) {
                let subject = format!(
                    "jni:{}.{}:{}",
                    nm.class_internal_name, nm.method_name, nm.jvm_descriptor
                );
                let found = cls
                    .methods
                    .iter()
                    .find(|m| m.name == nm.method_name && m.descriptor == nm.jvm_descriptor);
                match found {
                    None => self.push(
                        DiagnosticCode::JniManglingMismatch,
                        DiagnosticCategory::JniBoundary,
                        &subject,
                        format!(
                            "native method `{}.{}:{}` appears in `native_methods[]` \
                             but is missing from `classes[]`",
                            nm.class_internal_name, nm.method_name, nm.jvm_descriptor
                        ),
                        "regenerate `jni_manifest.json` from the complete class",
                    ),
                    Some(m) if !m.is_native => self.push(
                        DiagnosticCode::JniManglingMismatch,
                        DiagnosticCategory::JniBoundary,
                        &subject,
                        format!(
                            "native method `{}.{}:{}` appears in `native_methods[]` \
                             but has `is_native: false` in `classes[]`",
                            nm.class_internal_name, nm.method_name, nm.jvm_descriptor
                        ),
                        "regenerate `jni_manifest.json` from the complete class",
                    ),
                    Some(_) => {}
                }
            }
        }

        // Compute true per-(class, method_name) overload counts AND detect
        // colliding `jni_long_symbol`s across distinct `ACC_NATIVE` methods
        // (JVMS §4.6 return-type-only overloads share one JNI long symbol and
        // MUST be disambiguated via `RegisterNatives`, never static `Java_*`).
        let mut overload_counts: BTreeMap<(&str, &str), usize> = BTreeMap::new();
        let mut long_sym_counts: BTreeMap<String, usize> = BTreeMap::new();
        for nm in &self.manifest.native_methods {
            *overload_counts
                .entry((nm.class_internal_name.as_str(), nm.method_name.as_str()))
                .or_insert(0) += 1;
            if let Ok(ls) =
                jni_long_symbol(&nm.class_internal_name, &nm.method_name, &nm.jvm_descriptor)
            {
                *long_sym_counts.entry(ls).or_insert(0) += 1;
            }
        }

        for nm in &self.manifest.native_methods {
            self.native_methods_checked += 1;
            let subject =
                format!("jni:{}.{}:{}", nm.class_internal_name, nm.method_name, nm.jvm_descriptor);

            // 1. Validate JVM descriptor, overload flag, and canonical JNI
            // Spec §2 mangling.
            let observed_overloaded = overload_counts
                .get(&(nm.class_internal_name.as_str(), nm.method_name.as_str()))
                .copied()
                .unwrap_or(0)
                > 1;
            if observed_overloaded != nm.is_overloaded {
                self.push(
                    DiagnosticCode::JniManglingMismatch,
                    DiagnosticCategory::JniBoundary,
                    &subject,
                    format!(
                        "manifest `is_overloaded` ({}) disagrees with \
                         observed `ACC_NATIVE` overload count for `{}.{}` \
                         (overloaded={observed_overloaded})",
                        nm.is_overloaded, nm.class_internal_name, nm.method_name
                    ),
                    "regenerate `jni_manifest.json` from the complete class",
                );
            }
            let effective_overloaded = nm.is_overloaded || observed_overloaded;

            let parsed = match parse_jvm_method_descriptor(&nm.jvm_descriptor) {
                Ok(d) => d,
                Err(e) => {
                    self.push(
                        DiagnosticCode::JniManglingMismatch,
                        DiagnosticCategory::JniBoundary,
                        &subject,
                        format!("invalid JVM method descriptor `{}`: {e}", nm.jvm_descriptor),
                        "re-extract `jni_manifest.json` from valid `.class` \
                         bytecode",
                    );
                    continue;
                }
            };
            let expected_short = jni_short_symbol(&nm.class_internal_name, &nm.method_name);
            if nm.jni_short_symbol != expected_short {
                self.push(
                    DiagnosticCode::JniManglingMismatch,
                    DiagnosticCategory::JniBoundary,
                    &subject,
                    format!(
                        "manifest `jni_short_symbol` `{}` disagrees with \
                         JNI Spec §2 mangling `{expected_short}`",
                        nm.jni_short_symbol
                    ),
                    "regenerate `jni_manifest.json` using JNI Spec §2 escaping",
                );
            }
            let expected_long =
                match jni_long_symbol(&nm.class_internal_name, &nm.method_name, &nm.jvm_descriptor)
                {
                    Ok(long_sym) => {
                        if nm.jni_long_symbol != long_sym {
                            self.push(
                                DiagnosticCode::JniManglingMismatch,
                                DiagnosticCategory::JniBoundary,
                                &subject,
                                format!(
                                    "manifest `jni_long_symbol` `{}` disagrees \
                                     with JNI Spec §2 mangling `{long_sym}`",
                                    nm.jni_long_symbol
                                ),
                                "regenerate `jni_manifest.json` using JNI Spec \
                                 §2 overloaded escaping",
                            );
                        }
                        long_sym
                    }
                    Err(e) => {
                        self.push(
                            DiagnosticCode::JniManglingMismatch,
                            DiagnosticCategory::JniBoundary,
                            &subject,
                            format!("cannot compute JNI long symbol: {e}"),
                            "fix JVM method descriptor in `jni_manifest.json`",
                        );
                        nm.jni_long_symbol.clone()
                    }
                };

            if !has_native_side {
                continue;
            }

            // 2. Check dynamic `RegisterNatives` bindings first.
            let key =
                (nm.class_internal_name.clone(), nm.method_name.clone(), nm.jvm_descriptor.clone());
            let dyn_matches = dyn_bindings.get(&key);
            if let Some(fns) = dyn_matches {
                if fns.len() > 1 {
                    self.push(
                        DiagnosticCode::JniAmbiguousBinding,
                        DiagnosticCategory::JniBoundary,
                        &subject,
                        format!("multiple `RegisterNatives` entries bind `{subject}`: {fns:?}"),
                        "deduplicate `RegisterNatives` registrations for this \
                         native method",
                    );
                }
            }
            let dyn_sym_set: BTreeSet<&str> =
                dyn_matches.into_iter().flat_map(|v| v.iter().map(String::as_str)).collect();

            // 3. Check static `Java_*` symbol resolution (Rust & C/C++).
            let short_rust =
                self.rust_by_sym.get(expected_short.as_str()).cloned().unwrap_or_default();
            let long_rust =
                self.rust_by_sym.get(expected_long.as_str()).cloned().unwrap_or_default();
            let short_cpp =
                self.cpp_by_sym.get(expected_short.as_str()).cloned().unwrap_or_default();
            let long_cpp = self.cpp_by_sym.get(expected_long.as_str()).cloned().unwrap_or_default();

            let short_cpp_defs = short_cpp.iter().filter(|f| f.is_definition).count();
            let long_cpp_defs = long_cpp.iter().filter(|f| f.is_definition).count();
            let has_short = !short_rust.is_empty() || !short_cpp.is_empty();
            let has_long = !long_rust.is_empty() || !long_cpp.is_empty();
            let has_short_def = !short_rust.is_empty() || short_cpp_defs > 0;
            let has_long_def = !long_rust.is_empty() || long_cpp_defs > 0;
            let has_dyn = !dyn_sym_set.is_empty();
            let has_long_collision = long_sym_counts.get(&expected_long).copied().unwrap_or(0) > 1;

            if has_short || has_long {
                let check_long_params = effective_overloaded || has_long;
                if let Err(reason) = validate_jni_static_mangle_bindability(
                    &nm.class_internal_name,
                    &nm.method_name,
                    &parsed,
                    check_long_params,
                ) {
                    self.push(
                        DiagnosticCode::JniManglingMismatch,
                        DiagnosticCategory::JniBoundary,
                        &subject,
                        reason,
                        "remove static `Java_*` exports and bind explicitly via `RegisterNatives`",
                    );
                }
            }

            // JVMS §4.6 return-type-only native overloads share one
            // `jni_long_symbol` and cannot be bound statically via `Java_*`.
            if has_long_collision && (has_short || has_long) {
                self.push(
                    DiagnosticCode::JniAmbiguousBinding,
                    DiagnosticCategory::JniBoundary,
                    &subject,
                    format!(
                        "`ACC_NATIVE` method `{}.{}:{}` collides with another \
                         native method on JNI long symbol `{expected_long}` \
                         (return-type-only overload); static `Java_*` binding \
                         is ambiguous",
                        nm.class_internal_name, nm.method_name, nm.jvm_descriptor
                    ),
                    "remove static `Java_*` exports and bind each overload \
                     explicitly via `RegisterNatives`",
                );
            }

            // Per JNI Spec §2, the JVM searches the short symbol first, so
            // exporting a short symbol for an overloaded method shadows all
            // long overloads even if long symbols or `RegisterNatives` exist.
            if effective_overloaded && has_short {
                self.push(
                    DiagnosticCode::JniOverloadedShortSymbol,
                    DiagnosticCategory::JniBoundary,
                    &subject,
                    format!(
                        "overloaded `ACC_NATIVE` method `{}.{}:{}` has a \
                         matching short JNI symbol `{expected_short}`, which \
                         shadows overloaded long symbols per JNI Spec §2; JVM \
                         requires overloaded long symbol `{expected_long}`",
                        nm.class_internal_name, nm.method_name, nm.jvm_descriptor
                    ),
                    format!(
                        "remove `{expected_short}` and export only \
                         `{expected_long}` (or bind solely via \
                         `RegisterNatives`)"
                    ),
                );
            }

            // Count only actual definitions (Rust exports + C/C++
            // `is_definition == true`) so a `javac -h` C/C++ forward
            // declaration alongside a Rust export does not trigger a false
            // ambiguity error.
            let total_static_defs =
                short_rust.len() + long_rust.len() + short_cpp_defs + long_cpp_defs;
            let long_defs = long_rust.len() + long_cpp_defs;
            if total_static_defs > 1 && (!effective_overloaded || long_defs > 1) {
                self.push(
                    DiagnosticCode::JniAmbiguousBinding,
                    DiagnosticCategory::JniBoundary,
                    &subject,
                    format!(
                        "ambiguous static JNI binding for `{}.{}:{}` \
                         ({total_static_defs} matching definitions across \
                         short/long symbols)",
                        nm.class_internal_name, nm.method_name, nm.jvm_descriptor
                    ),
                    "expose exactly one native definition per `ACC_NATIVE` \
                     method",
                );
            }

            let has_distinct_static_def = (has_short_def
                && !dyn_sym_set.contains(expected_short.as_str()))
                || (has_long_def && !dyn_sym_set.contains(expected_long.as_str()));
            if has_dyn && has_distinct_static_def {
                self.push(
                    DiagnosticCode::JniAmbiguousBinding,
                    DiagnosticCategory::JniBoundary,
                    &subject,
                    format!(
                        "`ACC_NATIVE` method `{}.{}:{}` is bound both by \
                         `RegisterNatives` and by a static `Java_*` export",
                        nm.class_internal_name, nm.method_name, nm.jvm_descriptor
                    ),
                    "bind each native method exclusively via `RegisterNatives` \
                     or via a single static `Java_*` symbol",
                );
            }

            if !has_dyn && !has_short && !has_long {
                self.push(
                    DiagnosticCode::JniMissingNativeImpl,
                    DiagnosticCategory::JniBoundary,
                    &subject,
                    format!(
                        "`ACC_NATIVE` method `{}.{}:{}` has no matching \
                         `RegisterNatives` entry or static symbol \
                         (`{expected_short}` / `{expected_long}`)",
                        nm.class_internal_name, nm.method_name, nm.jvm_descriptor
                    ),
                    "implement and export the matching native function or add \
                     a static `RegisterNatives` entry",
                );
                continue;
            }

            // Skip symbols already verified through `RegisterNatives` to avoid
            // duplicating diagnostics for the same symbol.
            let has_static_rust = !short_rust.is_empty() || !long_rust.is_empty();
            let total_cpp_defs = short_cpp_defs + long_cpp_defs;
            for exp in short_rust.into_iter().chain(long_rust) {
                self.matched_rust_syms.insert(exp.export_symbol.as_str());
                if !dyn_sym_set.contains(exp.export_symbol.as_str()) {
                    self.check_rust_export_against_native(nm, &parsed, exp, &subject);
                }
            }
            for cfn in short_cpp.into_iter().chain(long_cpp) {
                self.matched_cpp_syms.insert(cfn.symbol.as_str());
                if !dyn_sym_set.contains(cfn.symbol.as_str()) {
                    self.check_cpp_fn_against_native(
                        nm,
                        &parsed,
                        cfn,
                        &subject,
                        !has_dyn && !has_static_rust && total_cpp_defs == 0,
                        false,
                    );
                }
            }
        }
    }

    fn check_rust_jni_abi(
        &mut self,
        exp: &RustJniExport,
        rust_root: &RustJniExports,
        subject: &str,
    ) {
        let os = TargetOs::from_triple(&rust_root.target_triple);
        match &exp.abi {
            RustAbi::System | RustAbi::C if exp.abi.is_c_compatible_on(&os) => {}
            RustAbi::SystemUnwind | RustAbi::CUnwind => {
                self.push(
                    DiagnosticCode::UnwindAbiMismatch,
                    DiagnosticCategory::JniBoundary,
                    subject,
                    format!(
                        "Rust JNI export `{}` uses unwinding ABI \
                         `extern \"{}\"`; unwinding across JNI into the JVM \
                         is immediate undefined behavior",
                        exp.export_symbol,
                        exp.abi.as_str()
                    ),
                    "export JNI entry points with non-unwinding \
                     `extern \"system\"`",
                );
            }
            other => {
                self.push(
                    DiagnosticCode::CallingConvMismatch,
                    DiagnosticCategory::JniBoundary,
                    subject,
                    format!(
                        "Rust JNI export `{}` uses unsupported ABI \
                         `extern \"{}\"` on target `{}`",
                        exp.export_symbol,
                        other.as_str(),
                        rust_root.target_triple
                    ),
                    "use `extern \"system\"` for JNI native exports",
                );
            }
        }
    }

    fn check_rust_export_against_native(
        &mut self,
        nm: &JniNativeMethodEntry,
        desc: &JvmMethodDescriptor,
        exp: &RustJniExport,
        subject: &str,
    ) {
        self.rust_exports_checked += 1;
        let rust_root = self.rust.expect("rust exports present");

        // ABI check: admit `extern "system"` (and `"C"` on Linux/Android);
        // refuse unwinding and unsupported ABIs fail-closed.
        self.check_rust_jni_abi(exp, rust_root, subject);

        // Panic-strategy-aware export check (`with_env` vs `with_env_no_catch`
        // vs Android `-Cpanic=immediate-abort` panic-freedom).
        check_export_panic_strategy(
            &exp.export_symbol,
            &exp.abi,
            rust_root.panic_strategy,
            &exp.panic_analysis,
            subject,
            true,
            &mut self.diagnostics,
            &mut self.warnings,
        );

        // Parameter 0: `JNIEnv` / `EnvUnowned` / `*mut JNIEnv`.
        if !exp.env_param.is_valid() {
            self.push(
                DiagnosticCode::JniEnvParamMismatch,
                DiagnosticCategory::JniBoundary,
                subject,
                format!(
                    "Rust JNI export `{}` parameter 0 is `{:?}` (expected \
                     `JNIEnv`, `EnvUnowned`, or `*mut JNIEnv`)",
                    exp.export_symbol, exp.env_param
                ),
                "declare parameter 0 as `JNIEnv`, `EnvUnowned`, or \
                 `*mut JNIEnv`",
            );
        }

        // Parameter 1: receiver `jclass` (`is_static == true`) vs `jobject`
        // (`is_static == false`).
        let expected_recv =
            if nm.is_static { RustJniReceiver::JClass } else { RustJniReceiver::JObject };
        if exp.receiver_param != expected_recv {
            let method_kind = if nm.is_static { "static" } else { "instance" };
            self.push(
                DiagnosticCode::JniReceiverMismatch,
                DiagnosticCategory::JniBoundary,
                subject,
                format!(
                    "JNI receiver mismatch on {method_kind} native method \
                     `{}.{}`: JVM passes `{}`, but Rust export `{}` declares \
                     `{}`",
                    nm.class_internal_name,
                    nm.method_name,
                    expected_recv.as_str(),
                    exp.export_symbol,
                    exp.receiver_param.as_str()
                ),
                format!(
                    "change parameter 1 of `{}` to `{}`",
                    exp.export_symbol,
                    expected_recv.as_str()
                ),
            );
        }

        // Java parameter count parity.
        if exp.params.len() != desc.params.len() {
            self.push(
                DiagnosticCode::ParamCountMismatch,
                DiagnosticCategory::JniBoundary,
                subject,
                format!(
                    "JNI parameter count mismatch on `{}`: JVM descriptor \
                     `{}` has {} Java params, Rust export declares {}",
                    exp.export_symbol,
                    nm.jvm_descriptor,
                    desc.params.len(),
                    exp.params.len()
                ),
                "match Rust JNI parameters 2..N to the JVM method descriptor",
            );
        }

        // Parameter type parity (including `jboolean` vs Rust `bool`).
        for (idx, (jvm_ty, rust_p)) in desc.params.iter().zip(exp.params.iter()).enumerate() {
            let psub = format!("{subject}.param[{idx}:{}]", rust_p.name);
            self.check_jvm_rust_type_parity(jvm_ty, &rust_p.ty, &psub);
        }

        // Return type parity.
        let rsub = format!("{subject}.return");
        self.check_jvm_rust_type_parity(&desc.return_ty, &exp.return_ty, &rsub);
    }

    fn check_jvm_rust_type_parity(&mut self, jvm: &JvmType, rust: &RustJniType, subject: &str) {
        if *rust == RustJniType::RustBool {
            self.push(
                DiagnosticCode::BoolU8Conflation,
                DiagnosticCategory::JniBoundary,
                subject,
                format!(
                    "Rust JNI signature uses Rust `bool` for JVM type `{}`; \
                     JNI `jboolean` is an 8-bit unsigned integer (`u8`) and \
                     passing values outside {{0, 1}} into Rust `bool` is UB",
                    jvm.descriptor()
                ),
                "use `u8` across the JNI boundary (note: `jni-sys >= 0.4` \
                 aliases `jboolean = bool`, so `u8` is the only version-\
                 independent safe type) and compare `!= 0` in Rust",
            );
            return;
        }
        if *rust == RustJniType::JBoolean {
            let attested_u8 = self.rust.and_then(|r| r.jboolean_is_u8) == Some(true);
            if !attested_u8 {
                self.push(
                    DiagnosticCode::BoolU8Conflation,
                    DiagnosticCategory::JniBoundary,
                    subject,
                    format!(
                        "Rust JNI signature uses unattested `jboolean` for JVM type `{}`; \
                         `jni-sys >= 0.4` (used by `jni >= 0.22`) defines `pub type jboolean = bool`, \
                         so `jboolean` carries Rust `bool` {{0, 1}} UB unless attested as `u8`",
                        jvm.descriptor()
                    ),
                    "use `u8` across the JNI boundary and compare `!= 0` in Rust \
                     (or attest `\"jboolean_is_u8\": true` in `rust_jni_exports.json` \
                     only when targeting `jni-sys <= 0.3` where `pub type jboolean = u8`)",
                );
                return;
            }
        }
        let ok = match (jvm, rust) {
            (JvmType::Void, RustJniType::Void) => true,
            (JvmType::Boolean, RustJniType::U8 | RustJniType::JBoolean) => true,
            (JvmType::Byte, RustJniType::JByte) => true,
            (JvmType::Char, RustJniType::JChar) => true,
            (JvmType::Short, RustJniType::JShort) => true,
            (JvmType::Int, RustJniType::JInt) => true,
            (JvmType::Long, RustJniType::JLong) => true,
            (JvmType::Float, RustJniType::JFloat) => true,
            (JvmType::Double, RustJniType::JDouble) => true,
            (JvmType::Object(cls), RustJniType::JString) if cls == "java/lang/String" => true,
            (JvmType::Object(cls), RustJniType::JClass) if cls == "java/lang/Class" => true,
            (JvmType::Object(cls), RustJniType::JThrowable) if cls == "java/lang/Throwable" => true,
            (JvmType::Object(_), RustJniType::JObject) => true,
            (JvmType::Array(elem), rty) => match elem.as_ref() {
                JvmType::Boolean => {
                    matches!(rty, RustJniType::JBooleanArray | RustJniType::JObject)
                }
                JvmType::Byte => matches!(rty, RustJniType::JByteArray | RustJniType::JObject),
                JvmType::Char => matches!(rty, RustJniType::JCharArray | RustJniType::JObject),
                JvmType::Short => matches!(rty, RustJniType::JShortArray | RustJniType::JObject),
                JvmType::Int => matches!(rty, RustJniType::JIntArray | RustJniType::JObject),
                JvmType::Long => matches!(rty, RustJniType::JLongArray | RustJniType::JObject),
                JvmType::Float => matches!(rty, RustJniType::JFloatArray | RustJniType::JObject),
                JvmType::Double => matches!(rty, RustJniType::JDoubleArray | RustJniType::JObject),
                JvmType::Object(_) | JvmType::Array(_) => {
                    matches!(rty, RustJniType::JObjectArray | RustJniType::JObject)
                }
                JvmType::Void => false,
            },
            _ => false,
        };
        if !ok {
            self.push(
                DiagnosticCode::JniTypeMismatch,
                DiagnosticCategory::JniBoundary,
                subject,
                format!(
                    "JNI type mismatch: JVM descriptor `{}` is incompatible \
                     with Rust JNI type `{}`",
                    jvm.descriptor(),
                    rust.display_name()
                ),
                format!("align the Rust JNI type with JVM descriptor `{}`", jvm.descriptor()),
            );
        }
    }

    /// Checks a C/C++ function implementing a JNI native method (via static
    /// `Java_*` symbol or `RegisterNatives`) for C/C++ unwind safety, calling
    /// convention, prototype presence, `JNIEnv*`, receiver, and parameter/
    /// return type parity.
    fn check_cpp_fn_against_native(
        &mut self,
        nm: &JniNativeMethodEntry,
        desc: &JvmMethodDescriptor,
        cfn: &'a CppFunction,
        subject: &str,
        require_definition: bool,
        via_register_natives: bool,
    ) {
        let cpp = self.cpp.expect("cpp bundle present");

        // C/C++ JNI entry points must be defined (unless paired with a Rust
        // export), free, non-variadic `extern "C"` functions with default C
        // calling convention, prototyped in C, and compiled without C++
        // exceptions unwinding into the JVM.
        if require_definition && !cfn.is_definition {
            self.push(
                DiagnosticCode::UnwindAbiMismatch,
                DiagnosticCategory::JniBoundary,
                subject,
                format!(
                    "C/C++ JNI function `{}` is declaration-only \
                     (`is_definition == false`); the defining TU may be \
                     missing or built with `-fexceptions`",
                    cfn.symbol
                ),
                "extract the defining `-fno-exceptions` C/C++ translation unit \
                 for this JNI entrypoint",
            );
        }
        if cpp.lang_policy.exceptions_enabled && (cfn.is_definition || require_definition) {
            self.push(
                DiagnosticCode::UnwindAbiMismatch,
                DiagnosticCategory::JniBoundary,
                subject,
                format!(
                    "C/C++ JNI function `{}` is compiled with \
                     `exceptions_enabled == true`; C++ exceptions unwinding \
                     across JNI into the JVM are undefined behavior",
                    cfn.symbol
                ),
                "compile the JNI bridge translation unit with `-fno-exceptions`",
            );
        } else if cfn.is_definition {
            self.check_cpp_jni_unwind_closure(cfn, subject);
        }
        // Static `Java_*` symbol resolution via `dlsym` requires an unmangled
        // `extern "C"` free function. Functions bound via `RegisterNatives`
        // pass a function pointer directly (called with the platform C calling
        // convention, verified via `abi_witness.cc == "c"` below), so C++
        // `static` free functions and `static` class methods without `this`
        // are valid, while non-static methods, ctors, dtors, and virtual
        // methods remain rejected.
        if !via_register_natives && !cfn.is_extern_c && !cfn.symbol.is_empty() {
            self.push(
                DiagnosticCode::NotExternC,
                DiagnosticCategory::JniBoundary,
                subject,
                format!(
                    "C/C++ JNI implementation `{}` is not declared \
                     `extern \"C\"`",
                    cfn.symbol
                ),
                "declare static `Java_*` JNI entry points `extern \"C\"` \
                 (e.g. via `JNIEXPORT`), or bind via `RegisterNatives`",
            );
        }
        let invalid_method = if via_register_natives {
            cfn.is_virtual
                || cfn.params.iter().any(|p| p.is_this)
                || matches!(cfn.method_kind, CppMethodKind::Ctor | CppMethodKind::Dtor)
        } else {
            cfn.method_kind != CppMethodKind::Free
                || cfn.is_virtual
                || cfn.params.iter().any(|p| p.is_this)
        };
        if invalid_method {
            self.push(
                DiagnosticCode::CxxMethodAsExternC,
                DiagnosticCategory::JniBoundary,
                subject,
                format!(
                    "C++ non-free method `{}` (kind={:?}, virtual={}) cannot \
                     serve as a JNI native entrypoint",
                    cfn.symbol, cfn.method_kind, cfn.is_virtual
                ),
                "expose a free `extern \"C\"` JNI function or trampoline",
            );
        }
        if cfn.is_variadic {
            self.push(
                DiagnosticCode::VariadicMismatch,
                DiagnosticCategory::JniBoundary,
                subject,
                format!("C/C++ JNI entrypoint `{}` must not be C-variadic", cfn.symbol),
                "use fixed-arity JNI parameters matching the JVM descriptor",
            );
        }
        if cfn.abi_witness.cc != "c" {
            self.push(
                DiagnosticCode::CallingConvMismatch,
                DiagnosticCategory::JniBoundary,
                subject,
                format!(
                    "C/C++ JNI entrypoint `{}` has abi_witness.cc `{}` \
                     (expected `\"c\"`)",
                    cfn.symbol, cfn.abi_witness.cc
                ),
                "ensure the JNI function uses the platform C/JNI calling \
                 convention",
            );
        }
        match cfn.has_prototype {
            Some(false) => {
                self.push(
                    DiagnosticCode::UnprototypedDeclaration,
                    DiagnosticCategory::JniBoundary,
                    subject,
                    format!(
                        "C JNI entrypoint `{}` has an unprototyped declaration \
                         (`FunctionNoProtoType`)",
                        cfn.symbol
                    ),
                    "provide a strict prototype for the C JNI function",
                );
            }
            None if !cpp.lang_policy.is_cplusplus => {
                self.push(
                    DiagnosticCode::MissingAbiField,
                    DiagnosticCategory::JniBoundary,
                    subject,
                    format!(
                        "C JNI entrypoint `{}` omits `has_prototype` in \
                         RawCppBundle (fails closed)",
                        cfn.symbol
                    ),
                    "re-extract the C translation unit so `has_prototype` is \
                     attested",
                );
            }
            _ => {}
        }

        let expected_c_params = desc.params.len() + 2;
        if cfn.params.len() != expected_c_params {
            self.push(
                DiagnosticCode::ParamCountMismatch,
                DiagnosticCategory::JniBoundary,
                subject,
                format!(
                    "C/C++ JNI implementation `{}` has {} params, expected {} \
                     (`JNIEnv*`, receiver, + {} Java params)",
                    cfn.symbol,
                    cfn.params.len(),
                    expected_c_params,
                    desc.params.len()
                ),
                "match C/C++ JNI parameters to `(JNIEnv*, jclass|jobject, ...)`",
            );
            return;
        }

        // Parameter 0: `JNIEnv*` (C++ `JNIEnv_*`/`_JNIEnv*`, or C double
        // pointer to `JNINativeInterface_`/`JNINativeInterface`).
        // Reject unrelated pointer targets such as `int*` or `void*`.
        if !is_cpp_jni_env_ptr(&cfn.params[0].ty, cpp.lang_policy.is_cplusplus) {
            self.push(
                DiagnosticCode::JniEnvParamMismatch,
                DiagnosticCategory::JniBoundary,
                subject,
                format!(
                    "C/C++ JNI function `{}` parameter 0 `{:?}` is not a \
                     valid `JNIEnv*` pointer",
                    cfn.symbol, cfn.params[0].ty
                ),
                "declare parameter 0 as `JNIEnv*`",
            );
        }

        // Parameter 1: `jclass` (static) vs `jobject` (instance).
        if !is_cpp_jni_receiver_ptr(&cfn.params[1].ty, nm.is_static, cpp.lang_policy.is_cplusplus) {
            let expected = if nm.is_static { "jclass" } else { "jobject" };
            self.push(
                DiagnosticCode::JniReceiverMismatch,
                DiagnosticCategory::JniBoundary,
                subject,
                format!(
                    "C/C++ JNI function `{}` parameter 1 `{:?}` does not \
                     match expected receiver `{expected}` (is_static={})",
                    cfn.symbol, cfn.params[1].ty, nm.is_static
                ),
                format!("declare parameter 1 as `{expected}`"),
            );
        }

        // Check Java scalar/pointer parameter widths and JNI reference types.
        for (idx, (jvm_ty, cp)) in desc.params.iter().zip(cfn.params.iter().skip(2)).enumerate() {
            let psub = format!("{subject}.cpp_param[{idx}:{}]", cp.name);
            self.check_jvm_cpp_type_parity(jvm_ty, &cp.ty, cpp.lang_policy.is_cplusplus, &psub);
        }
        self.check_jvm_cpp_type_parity(
            &desc.return_ty,
            &cfn.return_ty,
            cpp.lang_policy.is_cplusplus,
            &format!("{subject}.cpp_return"),
        );
    }

    fn check_jvm_cpp_type_parity(
        &mut self,
        jvm: &JvmType,
        cpp: &CppType,
        is_cplusplus: bool,
        subject: &str,
    ) {
        if matches!(cpp, CppType::Bool) {
            self.push(
                DiagnosticCode::BoolU8Conflation,
                DiagnosticCategory::JniBoundary,
                subject,
                format!(
                    "C/C++ JNI function uses `bool`/`_Bool` for JVM `{}`; \
                     JNI `jboolean` is `uint8_t` (`unsigned char`)",
                    jvm.descriptor()
                ),
                "use `jboolean` instead of `bool` in the JNI signature",
            );
            return;
        }
        if let CppType::Int { enum_id, enum_name, c_spelling, .. } = cpp {
            let spelling_is_bool = matches!(c_spelling.as_deref(), Some("bool" | "_Bool"));
            let resolved_enum = self.cpp.and_then(|b| {
                enum_id
                    .as_deref()
                    .and_then(|id| b.enums.iter().find(|e| e.id.as_deref() == Some(id)))
                    .or_else(|| {
                        enum_name
                            .as_deref()
                            .and_then(|name| b.enums.iter().find(|e| e.name == name))
                    })
            });
            let enum_is_bool = resolved_enum.is_some_and(|e| e.underlying_is_bool);
            if spelling_is_bool || enum_is_bool {
                self.push(
                    DiagnosticCode::BoolU8Conflation,
                    DiagnosticCategory::JniBoundary,
                    subject,
                    format!(
                        "C/C++ JNI function uses `bool`-backed type/enum for JVM `{}`; \
                         JNI `jboolean` is `uint8_t` (`unsigned char`)",
                        jvm.descriptor()
                    ),
                    "use `jboolean` instead of a `bool`-backed type or enum in the JNI signature",
                );
                return;
            }
            if enum_id.is_some() || enum_name.is_some() {
                let ename = enum_name.as_deref().or(enum_id.as_deref()).unwrap_or("<enum>");
                self.push(
                    DiagnosticCode::EnumTypeMismatch,
                    DiagnosticCategory::JniBoundary,
                    subject,
                    format!(
                        "C/C++ JNI function uses enum `{ename}` for JVM primitive `{}`; \
                         JNI primitives require exact integer types (not C/C++ enums)",
                        jvm.descriptor()
                    ),
                    "use the exact JNI primitive integer type (`jint`, `jlong`, etc.) in the JNI signature",
                );
                return;
            }
        }
        let ok = match (jvm, cpp) {
            (JvmType::Void, CppType::Void) => true,
            (JvmType::Boolean, CppType::Int { bits: 8, signed: false, .. }) => true,
            (JvmType::Byte, CppType::Int { bits: 8, signed: true, .. }) => true,
            (JvmType::Char, CppType::Int { bits: 16, signed: false, .. }) => true,
            (JvmType::Short, CppType::Int { bits: 16, signed: true, .. }) => true,
            (JvmType::Int, CppType::Int { bits: 32, signed: true, .. }) => true,
            (JvmType::Long, CppType::Int { bits: 64, signed: true, .. }) => true,
            (JvmType::Object(_) | JvmType::Array(_), cty) => {
                is_cpp_jni_ref_ptr(jvm, cty, is_cplusplus)
            }
            (JvmType::Float, CppType::Unsupported { desc }) => is_exact_c_float_desc(desc),
            (JvmType::Double, CppType::Unsupported { desc }) => is_exact_c_double_desc(desc),
            _ => false,
        };
        if !ok {
            self.push(
                DiagnosticCode::JniTypeMismatch,
                DiagnosticCategory::JniBoundary,
                subject,
                format!(
                    "C/C++ JNI type `{cpp:?}` disagrees with JVM descriptor `{}`",
                    jvm.descriptor()
                ),
                format!("use the JNI C type matching `{}`", jvm.descriptor()),
            );
        }
    }

    /// Flags orphan `Java_*` Rust exports and C/C++ definitions that do not
    /// correspond to any `ACC_NATIVE` method in `jni_manifest.json` and runs
    /// full ABI + panic checks on every unmatched Rust export.
    fn check_orphan_and_rust_exports(&mut self) {
        if let Some(rust) = self.rust {
            for exp in &rust.exports {
                if self.matched_rust_syms.contains(exp.export_symbol.as_str()) {
                    continue;
                }
                let subj = format!("jni:orphan_rust_export:{}", exp.export_symbol);
                if exp.export_symbol.starts_with("Java_") {
                    self.push(
                        DiagnosticCode::JniOrphanNativeExport,
                        DiagnosticCategory::JniBoundary,
                        &subj,
                        format!(
                            "Rust JNI export `{}` matches no `ACC_NATIVE` \
                             method in `jni_manifest.json` (likely misspelled \
                             class, method, or overload suffix)",
                            exp.export_symbol
                        ),
                        "verify the Java `native` declaration and JNI Spec §2 \
                         symbol name",
                    );
                }
                self.check_rust_jni_abi(exp, rust, &subj);
                check_export_panic_strategy(
                    &exp.export_symbol,
                    &exp.abi,
                    rust.panic_strategy,
                    &exp.panic_analysis,
                    &subj,
                    true,
                    &mut self.diagnostics,
                    &mut self.warnings,
                );
            }
        }
        if let Some(cpp) = self.cpp {
            let mut expected_manifest_syms: BTreeSet<String> = BTreeSet::new();
            for nm in &self.manifest.native_methods {
                if !nm.is_overloaded {
                    expected_manifest_syms.insert(nm.jni_short_symbol.clone());
                    expected_manifest_syms
                        .insert(jni_short_symbol(&nm.class_internal_name, &nm.method_name));
                }
                expected_manifest_syms.insert(nm.jni_long_symbol.clone());
                if let Ok(l) =
                    jni_long_symbol(&nm.class_internal_name, &nm.method_name, &nm.jvm_descriptor)
                {
                    expected_manifest_syms.insert(l);
                }
            }
            for cfn in &cpp.functions {
                if !cfn.is_definition || self.matched_cpp_syms.contains(cfn.symbol.as_str()) {
                    continue;
                }
                let is_jni_lifecycle = matches!(cfn.symbol.as_str(), "JNI_OnLoad" | "JNI_OnUnload")
                    || (!cfn.is_extern_c
                        && cfn.method_kind == CppMethodKind::Free
                        && matches!(cfn.unmangled_name.as_str(), "JNI_OnLoad" | "JNI_OnUnload"));
                if is_jni_lifecycle {
                    let subj = format!("jni:cpp_lifecycle:{}", cfn.symbol);
                    if !cfn.is_extern_c {
                        self.push(
                            DiagnosticCode::NotExternC,
                            DiagnosticCategory::JniBoundary,
                            &subj,
                            format!(
                                "C/C++ JNI lifecycle entrypoint `{}` is not declared `extern \"C\"`",
                                cfn.symbol
                            ),
                            "declare `JNI_OnLoad` / `JNI_OnUnload` `extern \"C\"` (e.g. via `JNIEXPORT`)",
                        );
                    }
                    if cfn.is_variadic {
                        self.push(
                            DiagnosticCode::VariadicMismatch,
                            DiagnosticCategory::JniBoundary,
                            &subj,
                            format!(
                                "C/C++ JNI lifecycle entrypoint `{}` must not be C-variadic",
                                cfn.symbol
                            ),
                            "declare fixed-arity `(JavaVM*, void*)` parameters",
                        );
                    }
                    if cfn.abi_witness.cc != "c" {
                        self.push(
                            DiagnosticCode::CallingConvMismatch,
                            DiagnosticCategory::JniBoundary,
                            &subj,
                            format!(
                                "C/C++ JNI lifecycle entrypoint `{}` has abi_witness.cc `{}` \
                                 (expected `\"c\"`)",
                                cfn.symbol, cfn.abi_witness.cc
                            ),
                            "ensure `JNI_OnLoad` / `JNI_OnUnload` uses the platform C/JNI calling \
                             convention",
                        );
                    }
                    if cpp.lang_policy.exceptions_enabled {
                        self.push(
                            DiagnosticCode::UnwindAbiMismatch,
                            DiagnosticCategory::JniBoundary,
                            &subj,
                            format!(
                                "C++ JNI lifecycle entrypoint `{}` is compiled with C++ exceptions \
                                 enabled (unwinding into the JVM is UB)",
                                cfn.symbol
                            ),
                            "compile JNI translation units with `-fno-exceptions`",
                        );
                    } else {
                        self.check_cpp_jni_unwind_closure(cfn, &subj);
                    }
                    continue;
                }
                if cfn.symbol.starts_with("Java_") {
                    let subj = format!("jni:orphan_cpp_export:{}", cfn.symbol);
                    if !cfn.is_extern_c {
                        self.push(
                            DiagnosticCode::NotExternC,
                            DiagnosticCategory::JniBoundary,
                            &subj,
                            format!(
                                "C/C++ JNI definition `{}` is not declared \
                                 `extern \"C\"`",
                                cfn.symbol
                            ),
                            "declare JNI entry points `extern \"C\"` (e.g. \
                             via `JNIEXPORT`)",
                        );
                    }
                    self.push(
                        DiagnosticCode::JniOrphanNativeExport,
                        DiagnosticCategory::JniBoundary,
                        &subj,
                        format!(
                            "C/C++ JNI definition `{}` matches no \
                             `ACC_NATIVE` method in `jni_manifest.json`",
                            cfn.symbol
                        ),
                        "verify the Java `native` declaration and JNI Spec §2 \
                         symbol name",
                    );
                } else if !cfn.is_extern_c
                    && cfn.method_kind == CppMethodKind::Free
                    && cfn.unmangled_name.starts_with("Java_")
                {
                    let subj = format!("jni:orphan_cpp_export:{}", cfn.symbol);
                    self.push(
                        DiagnosticCode::NotExternC,
                        DiagnosticCategory::JniBoundary,
                        &subj,
                        format!(
                            "C++ JNI definition `{}` (mangled `{}`) is not \
                             declared `extern \"C\"`",
                            cfn.unmangled_name, cfn.symbol
                        ),
                        "declare JNI entry points `extern \"C\"` (e.g. via \
                         `JNIEXPORT`)",
                    );
                    if !expected_manifest_syms.contains(cfn.unmangled_name.as_str()) {
                        self.push(
                            DiagnosticCode::JniOrphanNativeExport,
                            DiagnosticCategory::JniBoundary,
                            &subj,
                            format!(
                                "C++ JNI definition `{}` (mangled `{}`) \
                                 matches no `ACC_NATIVE` method in \
                                 `jni_manifest.json`",
                                cfn.unmangled_name, cfn.symbol
                            ),
                            "verify the Java `native` declaration and JNI \
                             Spec §2 symbol name",
                        );
                    }
                }
            }
        }
    }

    /// Resolves every static `FindClass` / `Get{,Static}MethodID` /
    /// `Get{,Static}FieldID` / `LazyGet` lookup across `jni_manifest.json`,
    /// `RawCppBundle`, and `rust_jni_exports.json` against the compiled
    /// `.class` tables, failing closed on dynamic or unresolved targets.
    fn check_all_lookups(&mut self) {
        let mut all_lookups: Vec<&CppJniLookup> = Vec::new();
        for l in &self.manifest.static_lookups {
            all_lookups.push(l);
        }
        if let Some(cpp) = self.cpp {
            for l in &cpp.jni_lookups {
                all_lookups.push(l);
            }
        }
        if let Some(rust) = self.rust {
            for exp in &rust.exports {
                for l in &exp.lookups {
                    all_lookups.push(l);
                }
            }
        }

        for lookup in all_lookups {
            self.lookups_checked += 1;
            let src = lookup.source_function.as_deref().unwrap_or("<manifest>");
            let subj = format!(
                "jni:lookup:{src}:{}:{}.{}",
                lookup.kind.as_str(),
                lookup.class_name.as_deref().unwrap_or("<dynamic>"),
                lookup.member_name.as_deref().unwrap_or("*")
            );
            if lookup.is_dynamic {
                self.push(
                    DiagnosticCode::JniDynamicLookupUnsupported,
                    DiagnosticCategory::JniBoundary,
                    &subj,
                    format!(
                        "JNI `{}` in `{src}` uses runtime-computed class, \
                         member, or descriptor strings (fails closed)",
                        lookup.kind.as_str()
                    ),
                    "replace dynamic JNI lookup strings with compile-time \
                     constant literals",
                );
                continue;
            }
            let Some(cls_name) = lookup.class_name.as_deref() else {
                self.push(
                    DiagnosticCode::JniDynamicLookupUnsupported,
                    DiagnosticCategory::JniBoundary,
                    &subj,
                    format!(
                        "JNI `{}` in `{src}` omits a statically resolved \
                         `class_name` (fails closed)",
                        lookup.kind.as_str()
                    ),
                    "provide the constant internal class name for the JNI \
                     lookup",
                );
                continue;
            };
            let Some(cls) = self.classes_by_name.get(cls_name).copied() else {
                self.push(
                    DiagnosticCode::JniLookupTargetMissing,
                    DiagnosticCategory::JniBoundary,
                    &subj,
                    format!(
                        "JNI `{}` targets class `{cls_name}`, which is absent \
                         from `jni_manifest.json` classes inventory",
                        lookup.kind.as_str()
                    ),
                    "verify the internal class name (slash-separated) and \
                     include the target `.class` in `anneal-jni-extract`",
                );
                continue;
            };
            if lookup.kind == JniLookupKind::FindClass {
                continue;
            }
            let (Some(member), Some(desc)) =
                (lookup.member_name.as_deref(), lookup.descriptor.as_deref())
            else {
                self.push(
                    DiagnosticCode::JniDynamicLookupUnsupported,
                    DiagnosticCategory::JniBoundary,
                    &subj,
                    format!(
                        "JNI `{}` in `{src}` omits a static member name or \
                         JVM descriptor (fails closed)",
                        lookup.kind.as_str()
                    ),
                    "supply constant member name and descriptor literals",
                );
                continue;
            };

            // For non-`LazyGet` lookup kinds, `expected_static()` is
            // authoritative; reject any contradictory explicit `is_static`.
            let fixed_static = lookup.kind.expected_static();
            if let (Some(fixed), Some(explicit)) = (fixed_static, lookup.is_static) {
                if fixed != explicit {
                    self.push(
                        DiagnosticCode::JniLookupStaticMismatch,
                        DiagnosticCategory::JniBoundary,
                        &subj,
                        format!(
                            "JNI `{}` has contradictory `is_static: {explicit}` \
                             (kind `{}` fixes static={fixed})",
                            lookup.kind.as_str(),
                            lookup.kind.as_str()
                        ),
                        "remove the contradictory `is_static` override or use \
                         the matching JNI lookup kind",
                    );
                }
            }
            let Some(req_static) = fixed_static.or(lookup.is_static) else {
                self.push(
                    DiagnosticCode::MissingAbiField,
                    DiagnosticCategory::JniBoundary,
                    &subj,
                    format!(
                        "JNI `{}` omits `is_static` attestation (fails closed \
                         so static-vs-instance mismatches cannot be skipped)",
                        lookup.kind.as_str()
                    ),
                    "set `is_static: true` or `is_static: false` on `LazyGet` \
                     lookups",
                );
                continue;
            };

            if lookup.kind.is_field() {
                match self.resolve_field_in_hierarchy(cls, member, desc, req_static) {
                    Err(missing_ancestors) => {
                        let msg = if missing_ancestors.is_empty() {
                            format!(
                                "JNI `{}` targets field `{cls_name}.{member}:{desc}`, which does \
                                 not exist in compiled class `{cls_name}` or its hierarchy",
                                lookup.kind.as_str()
                            )
                        } else {
                            format!(
                                "JNI `{}` targets field `{cls_name}.{member}:{desc}`, which was \
                                 not found on `{cls_name}` and could not be resolved across \
                                 absent ancestor(s) {missing_ancestors:?} (fails closed)",
                                lookup.kind.as_str()
                            )
                        };
                        self.push(
                            DiagnosticCode::JniLookupTargetMissing,
                            DiagnosticCategory::JniBoundary,
                            &subj,
                            msg,
                            "align field name and JVM field descriptor with the compiled \
                             `.class` file, or include missing superclass/interface `.class` \
                             files in `anneal-jni-extract`",
                        );
                    }
                    Ok(field) => {
                        if field.is_static != req_static {
                            self.push(
                                DiagnosticCode::JniLookupStaticMismatch,
                                DiagnosticCategory::JniBoundary,
                                &subj,
                                format!(
                                    "JNI `{}` expects static={req_static} \
                                     for field `{cls_name}.{member}:{desc}`, \
                                     but compiled field has static={}",
                                    lookup.kind.as_str(),
                                    field.is_static
                                ),
                                "use `GetStaticFieldID` for static fields \
                                 and `GetFieldID` for instance fields",
                            );
                        }
                    }
                }
            } else {
                match self.resolve_method_in_hierarchy(cls, member, desc, req_static) {
                    Err(missing_ancestors) => {
                        let msg = if missing_ancestors.is_empty() {
                            format!(
                                "JNI `{}` targets method `{cls_name}.{member}{desc}`, which does \
                                 not exist in compiled class `{cls_name}` or its hierarchy",
                                lookup.kind.as_str()
                            )
                        } else {
                            format!(
                                "JNI `{}` targets method `{cls_name}.{member}{desc}`, which was \
                                 not found on `{cls_name}` and could not be resolved across \
                                 absent ancestor(s) {missing_ancestors:?} (fails closed)",
                                lookup.kind.as_str()
                            )
                        };
                        self.push(
                            DiagnosticCode::JniLookupTargetMissing,
                            DiagnosticCategory::JniBoundary,
                            &subj,
                            msg,
                            "align method name and JVM descriptor with the compiled `.class` \
                             file, or include missing superclass/interface `.class` files in \
                             `anneal-jni-extract`",
                        );
                    }
                    Ok(method) => {
                        if method.is_static != req_static {
                            self.push(
                                DiagnosticCode::JniLookupStaticMismatch,
                                DiagnosticCategory::JniBoundary,
                                &subj,
                                format!(
                                    "JNI `{}` expects static={req_static} \
                                     for method `{cls_name}.{member}{desc}`, \
                                     but compiled method has static={}",
                                    lookup.kind.as_str(),
                                    method.is_static
                                ),
                                "use `GetStaticMethodID` for static \
                                 methods and `GetMethodID` for instance \
                                 methods",
                            );
                        }
                    }
                }
            }
        }
    }

    /// Walks `root`'s transitive in-TU call graph for a defined C/C++ JNI
    /// entry point, failing closed on missing `body_stmt`, indirect/virtual/
    /// unmodeled non-JNI calls, and declaration-only or unresolved callees
    /// that could throw C++ exceptions into the JVM.
    fn check_cpp_jni_unwind_closure(&mut self, root: &'a CppFunction, subject: &str) {
        let mut visited: BTreeSet<&'a str> = BTreeSet::new();
        let mut worklist: Vec<&'a CppFunction> = vec![root];
        visited.insert(root.symbol.as_str());

        while let Some(cur) = worklist.pop() {
            if !cur.has_body_stmt {
                self.push(
                    DiagnosticCode::UnwindAbiMismatch,
                    DiagnosticCategory::JniBoundary,
                    subject,
                    format!(
                        "C/C++ JNI function `{}` omits `body_stmt` in RawCppBundle; transitive \
                         callees cannot be audited for C++ exceptions unwinding into the JVM",
                        cur.symbol
                    ),
                    "supply a full `anneal-clang-dump` bundle with `body_stmt` for every \
                     reachable C/C++ JNI callee",
                );
                return;
            }
            if cur.has_jni_opaque_call {
                self.push(
                    DiagnosticCode::UnwindAbiMismatch,
                    DiagnosticCategory::JniBoundary,
                    subject,
                    format!(
                        "C/C++ JNI function `{}` performs an indirect, virtual, or unmodeled \
                         non-JNI call/statement that may invoke a throwing out-of-TU callee \
                         across JNI into the JVM (UB)",
                        cur.symbol
                    ),
                    "restrict C/C++ JNI entrypoints to direct in-TU `-fno-exceptions` callees \
                     and JNIEnv/JavaVM function-table calls",
                );
                return;
            }
            for callee_sym in &cur.jni_direct_callees {
                let cfns = self.cpp_by_sym.get(callee_sym.as_str());
                let defs: Vec<&'a CppFunction> = cfns
                    .map(|list| list.iter().copied().filter(|f| f.is_definition).collect())
                    .unwrap_or_default();
                if defs.len() == 1 {
                    let callee = defs[0];
                    if visited.insert(callee.symbol.as_str()) {
                        worklist.push(callee);
                    }
                } else if defs.is_empty() && cfns.is_some_and(|l| !l.is_empty()) {
                    self.push(
                        DiagnosticCode::UnwindAbiMismatch,
                        DiagnosticCategory::JniBoundary,
                        subject,
                        format!(
                            "C/C++ JNI function `{}` transitively calls declaration-only callee \
                             `{callee_sym}` (`is_definition == false`); an out-of-TU definition \
                             built with exceptions can unwind through a `-fno-exceptions` frame \
                             into the JVM (UB)",
                            root.symbol
                        ),
                        "include an attested `-fno-exceptions` definition in `RawCppBundle` for \
                         every reachable C/C++ JNI callee",
                    );
                    return;
                } else {
                    self.push(
                        DiagnosticCode::UnwindAbiMismatch,
                        DiagnosticCategory::JniBoundary,
                        subject,
                        format!(
                            "C/C++ JNI function `{}` transitively calls unresolved or ambiguous \
                             callee `{callee_sym}` that may unwind across JNI into the JVM",
                            root.symbol
                        ),
                        format!(
                            "include a unique in-TU `-fno-exceptions` definition for `{callee_sym}`"
                        ),
                    );
                    return;
                }
            }
        }
    }

    fn resolve_field_in_hierarchy(
        &self,
        start: &'a super::manifest::JvmClassEntry,
        name: &str,
        desc: &str,
        req_static: bool,
    ) -> Result<&'a super::manifest::JvmFieldEntry, Vec<&'a str>> {
        // Match HotSpot `InstanceKlass::find_field(name, sig, is_static, fd)`
        // and ART `FindStaticField` / `FindInstanceField`:
        // 1. Check `cur`'s local fields for a name+descriptor match with
        //    `is_static == req_static` (skipping fields of opposite
        //    static-ness, while recording the first opposite-static match so
        //    we still diagnose `JniLookupStaticMismatch` when no matching
        //    field exists anywhere in the complete hierarchy).
        // 2. For static lookups only (`req_static == true`), search `cur`'s
        //    superinterfaces recursively BEFORE descending to `cur`'s
        //    superclass.
        // 3. Recurse to `cur`'s superclass.
        let mut visited: BTreeSet<&'a str> = BTreeSet::new();
        let mut missing: BTreeSet<&'a str> = BTreeSet::new();
        let mut wrong_static: Option<&'a super::manifest::JvmFieldEntry> = None;
        if let Some(found) = self.find_field_in_class_rec(
            start,
            name,
            desc,
            req_static,
            true,
            &mut visited,
            &mut missing,
            &mut wrong_static,
        ) {
            return Ok(found);
        }
        if !missing.is_empty() {
            return Err(missing.into_iter().collect());
        }
        if let Some(wrong) = wrong_static {
            return Ok(wrong);
        }
        Err(Vec::new())
    }

    #[allow(clippy::too_many_arguments)]
    fn find_field_in_class_rec(
        &self,
        cur: &'a super::manifest::JvmClassEntry,
        name: &str,
        desc: &str,
        req_static: bool,
        walk_super: bool,
        visited: &mut BTreeSet<&'a str>,
        missing: &mut BTreeSet<&'a str>,
        wrong_static: &mut Option<&'a super::manifest::JvmFieldEntry>,
    ) -> Option<&'a super::manifest::JvmFieldEntry> {
        if !visited.insert(cur.internal_name.as_str()) {
            return None;
        }
        for f in &cur.fields {
            if f.name == name && f.descriptor == desc {
                if f.is_static == req_static {
                    return Some(f);
                }
                if wrong_static.is_none() {
                    *wrong_static = Some(f);
                }
            }
        }
        if req_static {
            for iface in &cur.interfaces {
                if let Some(&iface_cls) = self.classes_by_name.get(iface.as_str()) {
                    if let Some(found) = self.find_field_in_class_rec(
                        iface_cls,
                        name,
                        desc,
                        true,
                        false,
                        visited,
                        missing,
                        wrong_static,
                    ) {
                        return Some(found);
                    }
                } else {
                    missing.insert(iface.as_str());
                }
            }
        }
        if walk_super {
            if let Some(sup) = cur.super_name.as_deref() {
                if let Some(&sup_cls) = self.classes_by_name.get(sup) {
                    if let Some(found) = self.find_field_in_class_rec(
                        sup_cls,
                        name,
                        desc,
                        req_static,
                        true,
                        visited,
                        missing,
                        wrong_static,
                    ) {
                        return Some(found);
                    }
                } else if sup != "java/lang/Object" {
                    missing.insert(sup);
                }
            }
        }
        None
    }

    fn resolve_method_in_hierarchy(
        &self,
        start: &'a super::manifest::JvmClassEntry,
        name: &str,
        desc: &str,
        req_static: bool,
    ) -> Result<&'a super::manifest::JvmMethodEntry, Vec<&'a str>> {
        // Per the JNI spec and HotSpot `get_method_id`, constructors
        // (`<init>`) and class initializers (`<clinit>`) are never inherited.
        if name == "<init>" || name == "<clinit>" {
            return start
                .methods
                .iter()
                .find(|m| m.name == name && m.descriptor == desc)
                .ok_or_else(Vec::new);
        }
        // Match HotSpot `GetMethodID` / `GetStaticMethodID` lookup order:
        // 1. Walk the complete superclass chain first (`start` -> `super_name`
        //    -> ...), returning the first name+descriptor match (regardless of
        //    static-ness, so the caller's static-ness check catches a
        //    superclass static method even if an interface declares a default
        //    instance method). If any non-`java/lang/Object` superclass in the
        //    chain is missing from the manifest, fail closed immediately
        //    before consulting interfaces.
        // 2. Only when `req_static == false` and the superclass chain had no
        //    match, search superinterfaces (ignoring static interface methods,
        //    which are never inherited by implementing classes).
        let mut class_chain = Vec::new();
        let mut visited_classes: BTreeSet<&'a str> = BTreeSet::new();
        let mut missing: BTreeSet<&'a str> = BTreeSet::new();
        let mut cur_opt = Some(start);
        while let Some(cur) = cur_opt {
            if !visited_classes.insert(cur.internal_name.as_str()) {
                break;
            }
            if let Some(m) = cur.methods.iter().find(|m| m.name == name && m.descriptor == desc) {
                return Ok(m);
            }
            class_chain.push(cur);
            cur_opt = match cur.super_name.as_deref() {
                Some(sup) => {
                    if let Some(&sup_cls) = self.classes_by_name.get(sup) {
                        Some(sup_cls)
                    } else if sup == "java/lang/Object" {
                        missing.insert(sup);
                        None
                    } else {
                        return Err(vec![sup]);
                    }
                }
                None => None,
            };
        }
        if req_static {
            return Err(missing.into_iter().collect());
        }
        let mut iface_queue = std::collections::VecDeque::new();
        let mut visited_ifaces: BTreeSet<&'a str> = BTreeSet::new();
        for cls in class_chain {
            for iface in &cls.interfaces {
                if let Some(&iface_cls) = self.classes_by_name.get(iface.as_str()) {
                    if visited_ifaces.insert(iface_cls.internal_name.as_str()) {
                        iface_queue.push_back(iface_cls);
                    }
                } else {
                    missing.insert(iface.as_str());
                }
            }
        }
        while let Some(iface_cls) = iface_queue.pop_front() {
            if let Some(m) = iface_cls
                .methods
                .iter()
                .find(|m| m.name == name && m.descriptor == desc && !m.is_static)
            {
                return Ok(m);
            }
            for super_iface in &iface_cls.interfaces {
                if let Some(&next_cls) = self.classes_by_name.get(super_iface.as_str()) {
                    if visited_ifaces.insert(next_cls.internal_name.as_str()) {
                        iface_queue.push_back(next_cls);
                    }
                } else {
                    missing.insert(super_iface.as_str());
                }
            }
        }
        Err(missing.into_iter().collect())
    }

    fn finish(self) -> JniCheckOutcome {
        let target_triple = self
            .rust
            .map(|r| r.target_triple.clone())
            .or_else(|| self.cpp.map(|c| c.target_triple.clone()))
            .unwrap_or_else(|| "jvm-manifest-only".to_owned());
        let ok = self.diagnostics.is_empty();
        let report = CheckReport {
            schema_version: 1,
            ok,
            target_triple,
            records_checked: 0,
            enums_checked: 0,
            functions_checked: self.native_methods_checked,
            padding_regions: Vec::new(),
            diagnostics: self.diagnostics,
            warnings: self.warnings,
        };
        JniCheckOutcome {
            report,
            native_methods_checked: self.native_methods_checked,
            rust_exports_checked: self.rust_exports_checked,
            register_natives_checked: self.register_natives_checked,
            lookups_checked: self.lookups_checked,
        }
    }
}

fn normalize_c_type_desc(desc: &str) -> String {
    desc.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn is_exact_c_float_desc(desc: &str) -> bool {
    matches!(
        normalize_c_type_desc(desc).as_str(),
        "float" | "const float" | "jfloat" | "const jfloat"
    )
}

fn is_exact_c_double_desc(desc: &str) -> bool {
    matches!(
        normalize_c_type_desc(desc).as_str(),
        "double" | "const double" | "jdouble" | "const jdouble"
    )
}

fn cpp_record_short_name(id: &str) -> &str {
    id.rsplit('.').next().unwrap_or(id).rsplit("::").next().unwrap_or(id)
}

fn is_cpp_jni_env_ptr(ty: &CppType, is_cplusplus: bool) -> bool {
    let CppType::Ptr { pointee, .. } = ty else {
        return false;
    };
    match pointee.as_ref() {
        // Single-pointer `JNIEnv*` in C++ (`struct JNIEnv_*` /
        // `struct _JNIEnv*` on Android NDK). Never accept a single pointer
        // to `JNINativeInterface_` or `void*` (Android NDK C `jobject`).
        CppType::Record { id } if is_cplusplus => {
            matches!(cpp_record_short_name(id), "JNIEnv_" | "_JNIEnv" | "JNIEnv")
        }
        // C `jni.h` defines `typedef const struct JNINativeInterface_* JNIEnv;`
        // (and Android NDK `JNINativeInterface`), so `JNIEnv*` is strictly a
        // double pointer to `JNINativeInterface_` / `JNINativeInterface`.
        CppType::Ptr { pointee: inner, .. } if !is_cplusplus => match inner.as_ref() {
            CppType::Record { id } => {
                matches!(cpp_record_short_name(id), "JNINativeInterface_" | "JNINativeInterface")
            }
            CppType::Unsupported { desc } => matches!(
                normalize_c_type_desc(desc).as_str(),
                "struct JNINativeInterface_"
                    | "const struct JNINativeInterface_"
                    | "struct JNINativeInterface"
                    | "const struct JNINativeInterface"
                    | "JNINativeInterface_"
                    | "JNINativeInterface"
            ),
            _ => false,
        },
        _ => false,
    }
}

fn is_c_incomplete_jobject(desc: &str) -> bool {
    matches!(normalize_c_type_desc(desc).as_str(), "struct _jobject" | "_jobject")
}

fn is_cpp_jni_receiver_ptr(ty: &CppType, is_static: bool, is_cplusplus: bool) -> bool {
    let CppType::Ptr { pointee, .. } = ty else {
        return false;
    };
    match pointee.as_ref() {
        CppType::Void => !is_cplusplus,
        CppType::Unsupported { desc } if !is_cplusplus => is_c_incomplete_jobject(desc),
        CppType::Record { id } => {
            let short = cpp_record_short_name(id);
            if is_static {
                short == "_jclass" || short == "jclass" || (!is_cplusplus && short == "_jobject")
            } else {
                short == "_jobject" || short == "jobject"
            }
        }
        _ => false,
    }
}

fn is_cpp_jni_ref_ptr(jvm: &JvmType, ty: &CppType, is_cplusplus: bool) -> bool {
    let CppType::Ptr { pointee, .. } = ty else {
        return false;
    };
    match pointee.as_ref() {
        CppType::Void => !is_cplusplus,
        CppType::Unsupported { desc } if !is_cplusplus => is_c_incomplete_jobject(desc),
        CppType::Record { id } => {
            let short = cpp_record_short_name(id);
            if !is_cplusplus && (short == "_jobject" || short == "jobject") {
                return true;
            }
            match jvm {
                JvmType::Object(cls) if cls == "java/lang/String" => {
                    matches!(short, "_jstring" | "jstring" | "_jobject" | "jobject")
                }
                JvmType::Object(cls) if cls == "java/lang/Class" => {
                    matches!(short, "_jclass" | "jclass" | "_jobject" | "jobject")
                }
                JvmType::Object(cls) if cls == "java/lang/Throwable" => {
                    matches!(short, "_jthrowable" | "jthrowable" | "_jobject" | "jobject")
                }
                JvmType::Object(_) => matches!(short, "_jobject" | "jobject"),
                JvmType::Array(elem) => match elem.as_ref() {
                    JvmType::Boolean => {
                        matches!(short, "_jbooleanArray" | "_jarray" | "_jobject")
                    }
                    JvmType::Byte => matches!(short, "_jbyteArray" | "_jarray" | "_jobject"),
                    JvmType::Char => matches!(short, "_jcharArray" | "_jarray" | "_jobject"),
                    JvmType::Short => matches!(short, "_jshortArray" | "_jarray" | "_jobject"),
                    JvmType::Int => matches!(short, "_jintArray" | "_jarray" | "_jobject"),
                    JvmType::Long => matches!(short, "_jlongArray" | "_jarray" | "_jobject"),
                    JvmType::Float => matches!(short, "_jfloatArray" | "_jarray" | "_jobject"),
                    JvmType::Double => matches!(short, "_jdoubleArray" | "_jarray" | "_jobject"),
                    JvmType::Object(_) | JvmType::Array(_) => {
                        matches!(short, "_jobjectArray" | "_jarray" | "_jobject")
                    }
                    JvmType::Void => false,
                },
                _ => false,
            }
        }
        _ => false,
    }
}
