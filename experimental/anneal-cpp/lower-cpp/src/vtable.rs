// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Configurable allowlists for fixed-vtable host-call lifting, C-variadic
//! call-site monomorphization, and 4-origin `JNIEnv*` / `JavaVM*` provenance.
//!
//! All lifting runs strictly outside the TCB and emits ordinary static
//! `Trusted.CppAst.CppTerminator.call` edges to synthesized external
//! `CppBody` declarations, keeping `Trusted.CppAst` free of general function
//! pointers and variadic signatures.
//!
//! ## Opaque / incomplete vtable record contract
//!
//! Because `Trusted.CppAst` omits function-pointer fields, vtable records such
//! as `struct.JNINativeInterface_`, `struct.JNIInvokeInterface_`, and generic
//! ops tables are omitted from `prog.records` as opaque pointees. For pointers
//! whose pointee has a complete layout in `prog.records` (such as `_JNIEnv*`,
//! `JavaVM*`, or a complete wrapper record), lowering emits both an explicit
//! null-pointer branch (`Terminator::Unreachable`) and `Expr::AddrOf(Deref)`
//! so `Trusted.CppSemantics` enforces null, lifetime, bounds, and alignment
//! checks. For opaque/incomplete vtable records omitted from `prog.records`,
//! lowering preserves null-pointer UB via the explicit branch guard while
//! non-null allocation validity, alignment, and bounds of the vtable table
//! pointer itself are a precondition of the lifted external stub contract.

use std::collections::BTreeMap;

/// Semantics domain of an allowlisted fixed-vtable slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VtableSlotKind {
    /// General C/C++ fixed operations table slot (for example `EVP_MD`,
    /// `file_operations`, or a custom ops struct).
    Generic,
    /// `JNINativeInterface_` slot requiring verified 4-origin `JNIEnv*`
    /// provenance on the receiver and first argument.
    JniEnv,
    /// `JNIInvokeInterface_` slot requiring verified `JavaVM*` provenance on
    /// the receiver and first argument.
    JniInvoke,
}

/// Lifting rule for one allowlisted fixed-vtable slot `(record_id, slot_name)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VtableSlotRule {
    /// Target external stub symbol (base name before monomorphization for
    /// variadic slots), e.g. `jni::GetArrayLength` or `OpsTable::read`.
    pub stub_name: String,
    /// Permits call-site C-variadic monomorphization with default promotions.
    pub is_variadic: bool,
    /// Permits constant UTF-8 `StringLiteral` arguments in `const char *`
    /// parameter positions to lift to read-only `anneal.cstr.*` stubs.
    pub allow_const_cstr: bool,
    /// Domain-specific receiver/provenance checks.
    pub kind: VtableSlotKind,
}

/// Lifting rule for an allowlisted external C-variadic function called
/// directly (for example a C++ `JNIEnv::NewObject` wrapper).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirectVariadicRule {
    pub stub_name: String,
    pub allow_const_cstr: bool,
    pub requires_jni_env_arg0: bool,
}

/// Kind of monotonic constant-string lazy JNI cache helper (`MethodID::LazyGet`
/// / `LazyGetMethodID` / `LazyGetStaticMethodID` / `LazyGetFieldID` /
/// `LazyGetStaticFieldID`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LazyGetKind {
    MethodId,
    StaticMethodId,
    FieldId,
    StaticFieldId,
    /// Templated `MethodID::LazyGet<TYPE_STATIC | TYPE_INSTANCE>`, resolved at
    /// lowering time from `template_args` / Itanium mangling (`4TypeE0E` vs
    /// `4TypeE1E`); fails closed if indeterminate.
    TemplatedMethodId,
    /// Templated `FieldID::LazyGet<TYPE_STATIC | TYPE_INSTANCE>`, resolved at
    /// lowering time from `template_args` / Itanium mangling (`4TypeE0E` vs
    /// `4TypeE1E`); fails closed if indeterminate.
    TemplatedFieldId,
}

impl LazyGetKind {
    pub fn stub_prefix(self) -> Option<&'static str> {
        match self {
            LazyGetKind::MethodId => Some("jni::LazyGetMethodID::"),
            LazyGetKind::StaticMethodId => Some("jni::LazyGetStaticMethodID::"),
            LazyGetKind::FieldId => Some("jni::LazyGetFieldID::"),
            LazyGetKind::StaticFieldId => Some("jni::LazyGetStaticFieldID::"),
            LazyGetKind::TemplatedMethodId | LazyGetKind::TemplatedFieldId => None,
        }
    }
}

/// Provenance origin of a verified `JNIEnv*` handle.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum JniEnvOrigin {
    /// Entry parameter of a JNI function or helper receiving `JNIEnv*`.
    EntryParam,
    /// Fused `JavaVM::GetEnv` out-parameter `void*` cast to `JNIEnv*`.
    VmGetEnv,
    /// Fused `JavaVM::AttachCurrentThread*` out-parameter `void*` cast.
    VmAttachCurrentThread,
    /// Allowlisted thread-local JNI environment getter.
    ThreadLocalCache,
    /// Non-escaping stack-scoped RAII wrapper member initialized from a
    /// tracked `JNIEnv*`.
    StackRaiiWrapper,
}

/// Allowlist configuration controlling fixed-vtable host-call lifting,
/// call-site variadic monomorphization, and JNI provenance/helper recognition.
///
/// [`Default`] leaves all allowlists empty so unconfigured lowering fails
/// closed on every indirect call and variadic call.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct VtableLiftConfig {
    /// Allowlisted `(record_id, slot_name) -> rule` table.
    pub slots: BTreeMap<(String, String), VtableSlotRule>,
    /// Allowlisted direct external C-variadic callee symbol or unmangled name.
    pub direct_variadics: BTreeMap<String, DirectVariadicRule>,
    /// Enforces 4-origin `JNIEnv*` / `JavaVM*` provenance tracking and
    /// fail-closed confinement guards (no arbitrary casts, pointer arithmetic,
    /// vtable overwrites, or global loads/escapes).
    pub jni_provenance: bool,
    /// Allowlisted thread-local `JNIEnv*` getter symbol/name -> lifted stub.
    pub tls_env_getters: BTreeMap<String, String>,
    /// Allowlisted monotonic constant-string `LazyGet` helper symbol/name.
    pub lazy_get_helpers: BTreeMap<String, LazyGetKind>,
    /// Invalid slot rules recorded by builder calls (for example attempting to
    /// register a JNI interface record as a `Generic` slot) so lowering fails
    /// closed even if the caller did not go through `add_cli_slot`.
    pub invalid_rules: Vec<String>,
}

/// Returns `true` for the JNI function-table interface and handle-wrapper
/// record IDs (`JNINativeInterface[_]`, `JNIInvokeInterface[_]`, `_JNIEnv`,
/// `JNIEnv_`, `_JavaVM`, and `JavaVM_`, with or without a `struct.` prefix).
/// These records must never be lifted as `Generic` vtable slots because doing
/// so would bypass `JNIEnv*`/`JavaVM*` receiver and provenance enforcement.
pub fn is_jni_interface_record(record_id: &str) -> bool {
    matches!(
        record_id,
        "struct.JNINativeInterface_"
            | "struct.JNINativeInterface"
            | "struct.JNIInvokeInterface_"
            | "struct.JNIInvokeInterface"
            | "struct._JNIEnv"
            | "struct.JNIEnv_"
            | "struct._JavaVM"
            | "struct.JavaVM_"
            | "JNINativeInterface_"
            | "JNINativeInterface"
            | "JNIInvokeInterface_"
            | "JNIInvokeInterface"
            | "_JNIEnv"
            | "JNIEnv_"
            | "_JavaVM"
            | "JavaVM_"
    )
}

/// Non-variadic `JNINativeInterface_` slots admitted by
/// [`VtableLiftConfig::jni`].
///
/// Explicitly excludes `DefineClass` (dynamic classloading), `*MethodV` /
/// `*MethodA` / `NewObjectV` / `NewObjectA` (`va_list` / `jvalue*` dynamic
/// dispatch), and floating-point field/array slots outside Rung-0 `CppAst`.
const JNI_ENV_FIXED_SLOTS: &[&str] = &[
    "GetVersion",
    "FindClass",
    "GetSuperclass",
    "IsAssignableFrom",
    "Throw",
    "ThrowNew",
    "ExceptionOccurred",
    "ExceptionDescribe",
    "ExceptionClear",
    "FatalError",
    "PushLocalFrame",
    "PopLocalFrame",
    "NewGlobalRef",
    "DeleteGlobalRef",
    "DeleteLocalRef",
    "IsSameObject",
    "NewLocalRef",
    "EnsureLocalCapacity",
    "AllocObject",
    "GetObjectClass",
    "IsInstanceOf",
    "GetMethodID",
    "GetFieldID",
    "GetObjectField",
    "GetBooleanField",
    "GetByteField",
    "GetCharField",
    "GetShortField",
    "GetIntField",
    "GetLongField",
    "SetObjectField",
    "SetBooleanField",
    "SetByteField",
    "SetCharField",
    "SetShortField",
    "SetIntField",
    "SetLongField",
    "GetStaticMethodID",
    "GetStaticFieldID",
    "GetStaticObjectField",
    "GetStaticBooleanField",
    "GetStaticByteField",
    "GetStaticCharField",
    "GetStaticShortField",
    "GetStaticIntField",
    "GetStaticLongField",
    "SetStaticObjectField",
    "SetStaticBooleanField",
    "SetStaticByteField",
    "SetStaticCharField",
    "SetStaticShortField",
    "SetStaticIntField",
    "SetStaticLongField",
    "NewString",
    "GetStringLength",
    "GetStringChars",
    "ReleaseStringChars",
    "NewStringUTF",
    "GetStringUTFLength",
    "GetStringUTFChars",
    "ReleaseStringUTFChars",
    "GetArrayLength",
    "NewObjectArray",
    "GetObjectArrayElement",
    "SetObjectArrayElement",
    "NewBooleanArray",
    "NewByteArray",
    "NewCharArray",
    "NewShortArray",
    "NewIntArray",
    "NewLongArray",
    "GetBooleanArrayElements",
    "GetByteArrayElements",
    "GetCharArrayElements",
    "GetShortArrayElements",
    "GetIntArrayElements",
    "GetLongArrayElements",
    "ReleaseBooleanArrayElements",
    "ReleaseByteArrayElements",
    "ReleaseCharArrayElements",
    "ReleaseShortArrayElements",
    "ReleaseIntArrayElements",
    "ReleaseLongArrayElements",
    "GetBooleanArrayRegion",
    "GetByteArrayRegion",
    "GetCharArrayRegion",
    "GetShortArrayRegion",
    "GetIntArrayRegion",
    "GetLongArrayRegion",
    "SetBooleanArrayRegion",
    "SetByteArrayRegion",
    "SetCharArrayRegion",
    "SetShortArrayRegion",
    "SetIntArrayRegion",
    "SetLongArrayRegion",
    "RegisterNatives",
    "UnregisterNatives",
    "MonitorEnter",
    "MonitorExit",
    "GetJavaVM",
    "GetStringRegion",
    "GetStringUTFRegion",
    "GetPrimitiveArrayCritical",
    "ReleasePrimitiveArrayCritical",
    "GetStringCritical",
    "ReleaseStringCritical",
    "NewWeakGlobalRef",
    "DeleteWeakGlobalRef",
    "ExceptionCheck",
    "GetObjectRefType",
];

/// C-variadic `JNINativeInterface_` slots admitted for call-site
/// monomorphization with default argument promotions.
const JNI_ENV_VARIADIC_SLOTS: &[&str] = &[
    "NewObject",
    "CallObjectMethod",
    "CallBooleanMethod",
    "CallByteMethod",
    "CallCharMethod",
    "CallShortMethod",
    "CallIntMethod",
    "CallLongMethod",
    "CallVoidMethod",
    "CallNonvirtualObjectMethod",
    "CallNonvirtualBooleanMethod",
    "CallNonvirtualByteMethod",
    "CallNonvirtualCharMethod",
    "CallNonvirtualShortMethod",
    "CallNonvirtualIntMethod",
    "CallNonvirtualLongMethod",
    "CallNonvirtualVoidMethod",
    "CallStaticObjectMethod",
    "CallStaticBooleanMethod",
    "CallStaticByteMethod",
    "CallStaticCharMethod",
    "CallStaticShortMethod",
    "CallStaticIntMethod",
    "CallStaticLongMethod",
    "CallStaticVoidMethod",
];

/// `JNIInvokeInterface_` (`JavaVM*`) slots admitted by
/// [`VtableLiftConfig::jni`].
const JNI_INVOKE_SLOTS: &[(&str, &str)] = &[
    ("DestroyJavaVM", "jni::VmDestroyJavaVM"),
    ("AttachCurrentThread", "jni::VmAttachCurrentThread"),
    ("DetachCurrentThread", "jni::VmDetachCurrentThread"),
    ("GetEnv", "jni::VmGetEnv"),
    ("AttachCurrentThreadAsDaemon", "jni::VmAttachCurrentThreadAsDaemon"),
];

impl VtableLiftConfig {
    /// Returns the standard JNI lifting preset (`JNINativeInterface_` /
    /// `JNINativeInterface` and `JNIInvokeInterface_` / `JNIInvokeInterface`,
    /// 4-origin `JNIEnv*` provenance, TLS env getters, and `LazyGet`
    /// recognition).
    pub fn jni() -> Self {
        let mut cfg = Self { jni_provenance: true, ..Self::default() };
        for rec in ["struct.JNINativeInterface_", "struct.JNINativeInterface"] {
            for &slot in JNI_ENV_FIXED_SLOTS {
                cfg.slots.insert(
                    (rec.to_owned(), slot.to_owned()),
                    VtableSlotRule {
                        stub_name: format!("jni::{slot}"),
                        is_variadic: false,
                        allow_const_cstr: true,
                        kind: VtableSlotKind::JniEnv,
                    },
                );
            }
            for &slot in JNI_ENV_VARIADIC_SLOTS {
                cfg.slots.insert(
                    (rec.to_owned(), slot.to_owned()),
                    VtableSlotRule {
                        stub_name: format!("jni::{slot}"),
                        is_variadic: true,
                        allow_const_cstr: true,
                        kind: VtableSlotKind::JniEnv,
                    },
                );
            }
        }
        for &slot in JNI_ENV_VARIADIC_SLOTS {
            for cls in ["_JNIEnv", "JNIEnv_"] {
                cfg.direct_variadics.insert(
                    format!("{cls}::{slot}"),
                    DirectVariadicRule {
                        stub_name: format!("jni::{slot}"),
                        allow_const_cstr: true,
                        requires_jni_env_arg0: true,
                    },
                );
            }
        }
        for rec in ["struct.JNIInvokeInterface_", "struct.JNIInvokeInterface"] {
            for &(slot, stub) in JNI_INVOKE_SLOTS {
                cfg.slots.insert(
                    (rec.to_owned(), slot.to_owned()),
                    VtableSlotRule {
                        stub_name: stub.to_owned(),
                        is_variadic: false,
                        allow_const_cstr: false,
                        kind: VtableSlotKind::JniInvoke,
                    },
                );
            }
        }
        for getter in ["GetThreadLocalJniEnv", "JniHelper::GetThreadLocalJniEnv"] {
            cfg.tls_env_getters.insert(getter.to_owned(), "jni::GetThreadLocalEnv".to_owned());
        }
        cfg.lazy_get_helpers.insert("LazyGetMethodID".to_owned(), LazyGetKind::MethodId);
        cfg.lazy_get_helpers
            .insert("LazyGetStaticMethodID".to_owned(), LazyGetKind::StaticMethodId);
        for m in ["base::android::MethodID::LazyGet", "jni_zero::MethodID::LazyGet"] {
            cfg.lazy_get_helpers.insert(m.to_owned(), LazyGetKind::TemplatedMethodId);
        }
        cfg.lazy_get_helpers.insert("LazyGetFieldID".to_owned(), LazyGetKind::FieldId);
        cfg.lazy_get_helpers.insert("LazyGetStaticFieldID".to_owned(), LazyGetKind::StaticFieldId);
        for f in ["base::android::FieldID::LazyGet", "jni_zero::FieldID::LazyGet"] {
            cfg.lazy_get_helpers.insert(f.to_owned(), LazyGetKind::TemplatedFieldId);
        }
        cfg
    }

    /// Allows lifting a non-variadic fixed-vtable slot on `record_id`.
    ///
    /// Attempting to register a `Generic` rule on a JNI interface record
    /// (`struct.JNINativeInterface[_]` / `struct.JNIInvokeInterface[_]`) is
    /// recorded as an invalid rule so lowering fails closed instead of
    /// silently downgrading JNI provenance enforcement.
    pub fn with_slot(
        mut self,
        record_id: impl Into<String>,
        slot_name: impl Into<String>,
        stub_name: impl Into<String>,
    ) -> Self {
        let record_id = record_id.into();
        let slot_name = slot_name.into();
        let stub_name = stub_name.into();
        if is_jni_interface_record(&record_id) {
            self.invalid_rules.push(format!(
                "cannot register JNI interface record `{record_id}::{slot_name}` as a generic \
                 vtable slot; use `VtableLiftConfig::jni()`"
            ));
            return self;
        }
        if is_reserved_non_jni_stub_name(&stub_name) {
            self.invalid_rules.push(format!(
                "cannot register generic vtable slot `{record_id}::{slot_name}` with reserved \
                 stub name `{stub_name}`"
            ));
            return self;
        }
        self.slots.insert(
            (record_id, slot_name),
            VtableSlotRule {
                stub_name,
                is_variadic: false,
                allow_const_cstr: true,
                kind: VtableSlotKind::Generic,
            },
        );
        self
    }

    /// Allows lifting and call-site monomorphizing a C-variadic fixed-vtable
    /// slot on `record_id`.
    ///
    /// Attempting to register a `Generic` rule on a JNI interface record is
    /// recorded as an invalid rule so lowering fails closed.
    pub fn with_variadic_slot(
        mut self,
        record_id: impl Into<String>,
        slot_name: impl Into<String>,
        stub_name: impl Into<String>,
    ) -> Self {
        let record_id = record_id.into();
        let slot_name = slot_name.into();
        let stub_name = stub_name.into();
        if is_jni_interface_record(&record_id) {
            self.invalid_rules.push(format!(
                "cannot register JNI interface record `{record_id}::{slot_name}` as a generic \
                 variadic vtable slot; use `VtableLiftConfig::jni()`"
            ));
            return self;
        }
        if is_reserved_non_jni_stub_name(&stub_name) {
            self.invalid_rules.push(format!(
                "cannot register generic variadic vtable slot `{record_id}::{slot_name}` with \
                 reserved stub name `{stub_name}`"
            ));
            return self;
        }
        self.slots.insert(
            (record_id, slot_name),
            VtableSlotRule {
                stub_name,
                is_variadic: true,
                allow_const_cstr: true,
                kind: VtableSlotKind::Generic,
            },
        );
        self
    }

    /// Allows call-site monomorphization of a direct external C-variadic
    /// function. Rejects JNI interface/wrapper member symbols so provenance
    /// enforcement cannot be bypassed with a generic direct-variadic rule.
    pub fn with_direct_variadic(
        mut self,
        symbol: impl Into<String>,
        stub_name: impl Into<String>,
    ) -> Self {
        let symbol = symbol.into();
        let stub_name = stub_name.into();
        if is_jni_wrapper_member_symbol(&symbol) {
            self.invalid_rules.push(format!(
                "cannot register JNI interface member `{symbol}` as a generic direct variadic; \
                 use `VtableLiftConfig::jni()`"
            ));
            return self;
        }
        if is_reserved_non_jni_stub_name(&stub_name) {
            self.invalid_rules.push(format!(
                "cannot register generic direct variadic `{symbol}` with reserved stub name \
                 `{stub_name}`"
            ));
            return self;
        }
        self.direct_variadics.insert(
            symbol,
            DirectVariadicRule { stub_name, allow_const_cstr: true, requires_jni_env_arg0: false },
        );
        self
    }

    /// Registers an additional thread-local `JNIEnv*` getter symbol.
    pub fn with_tls_env_getter(
        mut self,
        symbol: impl Into<String>,
        stub_name: impl Into<String>,
    ) -> Self {
        let symbol = symbol.into();
        let stub_name = stub_name.into();
        if symbol.is_empty() || stub_name.is_empty() {
            self.invalid_rules.push(format!(
                "cannot register tls_env_getter with empty symbol `{symbol}` or stub name \
                 `{stub_name}`"
            ));
            return self;
        }
        if is_reserved_internal_stub_name(&stub_name) {
            self.invalid_rules.push(format!(
                "cannot register tls_env_getter `{symbol}` with reserved internal stub name \
                 `{stub_name}`"
            ));
            return self;
        }
        self.tls_env_getters.insert(symbol, stub_name);
        self
    }

    /// Registers an additional `LazyGet` helper symbol.
    pub fn with_lazy_get(mut self, symbol: impl Into<String>, kind: LazyGetKind) -> Self {
        self.lazy_get_helpers.insert(symbol.into(), kind);
        self
    }

    /// Parses a CLI slot specification `RECORD_ID:SLOT_NAME[=STUB_NAME]` and
    /// inserts it into `self.slots`.
    pub fn add_cli_slot(&mut self, spec: &str, is_variadic: bool) -> Result<(), String> {
        let (lhs, stub_opt) = match spec.split_once('=') {
            Some((l, r)) if !r.is_empty() => (l, Some(r)),
            Some(_) => return Err(format!("empty stub name in `{spec}`")),
            None => (spec, None),
        };
        let Some((record_id, slot_name)) = lhs.rsplit_once(':') else {
            return Err(format!("expected RECORD_ID:SLOT_NAME[=STUB_NAME], got `{spec}`"));
        };
        if record_id.is_empty()
            || slot_name.is_empty()
            || record_id.ends_with(':')
            || slot_name.contains(':')
        {
            return Err(format!("invalid record_id or slot_name in `{spec}`"));
        }
        if is_jni_interface_record(record_id) {
            return Err(format!(
                "cannot register JNI interface record `{record_id}` as a generic vtable slot; \
                 use `--lift-jni`"
            ));
        }
        let stub_name = stub_opt.map_or_else(
            || {
                let rec = record_id
                    .strip_prefix("struct.")
                    .or_else(|| record_id.strip_prefix("union."))
                    .unwrap_or(record_id);
                format!("{rec}::{slot_name}")
            },
            str::to_owned,
        );
        if is_reserved_non_jni_stub_name(&stub_name) {
            return Err(format!(
                "cannot register generic vtable slot `{record_id}:{slot_name}` with reserved stub \
                 name `{stub_name}`"
            ));
        }
        self.slots.insert(
            (record_id.to_owned(), slot_name.to_owned()),
            VtableSlotRule {
                stub_name,
                is_variadic,
                allow_const_cstr: true,
                kind: VtableSlotKind::Generic,
            },
        );
        Ok(())
    }

    /// True if any record-level allowlist rule exists for `record_id`.
    pub fn has_record(&self, record_id: &str) -> bool {
        self.slots.keys().any(|(r, _)| r == record_id)
    }

    /// Looks up a fixed-vtable slot rule by `(record_id, slot_name)`.
    pub fn lookup_slot(&self, record_id: &str, slot_name: &str) -> Option<&VtableSlotRule> {
        self.slots.get(&(record_id.to_owned(), slot_name.to_owned()))
    }
}

/// Returns true if `symbol` names a member function of a JNI interface or
/// C++ JNI wrapper record (`_JNIEnv::`, `JNIEnv_::`, `_JavaVM::`, `JavaVM_::`,
/// `JNINativeInterface_::`, `JNIInvokeInterface_::`, or Itanium-mangled
/// equivalents). Generic direct-variadic rules on these symbols must fail
/// closed so `JNIEnv*` provenance enforcement cannot be bypassed.
pub(crate) fn is_jni_wrapper_member_symbol(symbol: &str) -> bool {
    let trimmed = symbol.trim_start_matches("::");
    if let Some((prefix, _)) = trimmed.split_once("::") {
        if is_jni_interface_record(prefix) {
            return true;
        }
    }
    if let Some(after_zn) = trimmed.strip_prefix("_ZN") {
        let after_cv = after_zn.trim_start_matches(['r', 'V', 'K', 'R', 'O']);
        return after_cv.starts_with("7_JNIEnv")
            || after_cv.starts_with("7JNIEnv_")
            || after_cv.starts_with("7_JavaVM")
            || after_cv.starts_with("7JavaVM_")
            || after_cv.starts_with("19JNINativeInterface_")
            || after_cv.starts_with("18JNINativeInterface")
            || after_cv.starts_with("19JNIInvokeInterface_")
            || after_cv.starts_with("18JNIInvokeInterface");
    }
    false
}

/// Returns true if `stub` uses a reserved internal Anneal stub prefix
/// (`anneal.cstr.` or `anneal.global_load.`).
pub(crate) fn is_reserved_internal_stub_name(stub: &str) -> bool {
    stub.starts_with("anneal.cstr.") || stub.starts_with("anneal.global_load.")
}

/// Returns true if `stub` uses a prefix reserved for provenance-checked JNI
/// stubs (`jni::`) or internal Anneal stubs (`anneal.cstr.`,
/// `anneal.global_load.`).
pub(crate) fn is_reserved_non_jni_stub_name(stub: &str) -> bool {
    stub.starts_with("jni::") || is_reserved_internal_stub_name(stub)
}
