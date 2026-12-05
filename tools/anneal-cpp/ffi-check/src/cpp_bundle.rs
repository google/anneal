// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Strict parser for `RawCppBundle` (schema v1) JSON emitted by
//! `tools/anneal-clang-dump/main.cc`.
//!
//! Unlike `anneal-lower-cpp`, this parser retains every FFI-relevant layout,
//! C++ object-model, and LLVM ABI passing fact (`is_packed`, `sign_ext`,
//! `indirect.byval`, `has_non_trivial_dtor`, `is_polymorphic`, `bases`,
//! `has_mutable`) and extracts direct/opaque call targets from `body_stmt`
//! for transitive `extern "C"` unwind-safety auditing.

use std::collections::BTreeSet;

use serde_json::{Map, Value};

use crate::report::ParseError;

/// Language policy emitted by `anneal-clang-dump` (`langPolicyJson`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CppLangPolicy {
    pub is_cplusplus: bool,
    pub lang_standard: String,
    pub pointer_width_bits: u64,
    pub c_long_bits: Option<u64>,
    pub char_is_signed: bool,
    pub strict_aliasing: bool,
    pub signed_overflow: String,
    pub exceptions_enabled: bool,
    pub fast_math: bool,
    pub little_endian: Option<bool>,
}

/// Structural C/C++ type emitted by `typeJson`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CppType {
    Void,
    Bool,
    Int {
        bits: u64,
        signed: bool,
        is_char_like: bool,
        enum_id: Option<String>,
        enum_name: Option<String>,
        /// Canonical built-in C/C++ integer spelling (e.g. `long`, `long long`,
        /// `signed char`) emitted by `anneal-clang-dump`, preserving exact C
        /// prototype compatibility on platforms where fixed-width typedefs
        /// differ from `long`/`long long`.
        c_spelling: Option<String>,
    },
    Ptr {
        pointee: Box<CppType>,
        is_const: bool,
        is_restrict: bool,
        may_alias: bool,
    },
    Ref {
        pointee: Box<CppType>,
        is_const: bool,
        is_rvalue: bool,
        may_alias: bool,
    },
    Array {
        elem: Box<CppType>,
        len: u64,
    },
    Record {
        id: String,
    },
    /// Forward-declared incomplete record emitted behind pointers with
    /// `is_incomplete: true` and no layout entry in `RawCppBundle.records`.
    IncompleteRecord {
        id: String,
    },
    NullPtrT,
    Unsupported {
        desc: String,
    },
}

/// One field in a C/C++ record (`recordJson`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CppField {
    pub name: String,
    pub offset_bits: u64,
    pub bit_width: Option<u64>,
    pub ty: CppType,
    /// Optional member `const`-qualification (`fields[].is_const`). `None`
    /// when omitted by older schema v1 bundles; `--emit-lean` fails closed
    /// unless explicitly present.
    pub is_const: Option<bool>,
}

/// Direct C++ base subobject (`recordJson`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CppBase {
    pub record_id: String,
    pub is_virtual: bool,
    pub offset_bytes: Option<u64>,
}

/// Record layout and C++ object-model facts (`recordJson`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CppRecord {
    pub id: String,
    pub name: String,
    /// Fully qualified C++ record name (e.g. `ns::Point`) when emitted for a
    /// C++ translation unit.
    pub qualified_name: Option<String>,
    /// True when the C/C++ record was declared as an anonymous
    /// `typedef struct { ... } Name;` (so C assertions must spell `Name`, not
    /// `struct Name`).
    pub is_anonymous_typedef: bool,
    pub is_union: bool,
    pub size_bytes: u64,
    pub align_bytes: u64,
    pub is_packed: bool,
    pub fields: Vec<CppField>,
    pub is_cxx_record: bool,
    pub is_polymorphic: bool,
    pub is_trivially_copyable: bool,
    pub has_non_trivial_dtor: bool,
    pub dtor_symbol: Option<String>,
    /// Transitive `mutable` subobject flag (`has_mutable`) emitted by
    /// `anneal-clang-dump` for `CXXRecordDecl`s. `None` when omitted on a
    /// C++ record; `const T&` -> Rust `&T` binding fails closed unless
    /// explicitly `Some(false)`.
    pub has_mutable: Option<bool>,
    pub bases: Vec<CppBase>,
}

/// LLVM/Clang `ABIArgInfo` passing class (`abiArgJson`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AbiPassing {
    DirectInt { bits: u64 },
    ExtendInt { bits: u64, sign_ext: bool },
    DirectPtr,
    DirectOther { desc: String },
    Ignore,
    Indirect { byval: bool },
    Other { desc: String },
}

/// Per-function ABI witness (`abiWitnessJson`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CppAbiWitness {
    pub cc: String,
    pub return_passing: Option<AbiPassing>,
    pub param_passing: Vec<AbiPassing>,
}

/// Function parameter entry (`functionJson`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CppParam {
    pub name: String,
    pub ty: CppType,
    pub is_this: bool,
    pub dtor_symbol: Option<String>,
}

/// C++ method classification (`cxxFunctionFacts`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CppMethodKind {
    Free,
    Method,
    Ctor,
    Dtor,
}

/// Function signature and ABI metadata (`functionJson`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CppFunction {
    pub symbol: String,
    pub unmangled_name: String,
    /// Fully qualified C++ function name (e.g. `api::apply_mode`) emitted by
    /// `anneal-clang-dump` for C++ translation units.
    pub qualified_name: Option<String>,
    pub is_extern_c: bool,
    pub is_definition: bool,
    pub is_variadic: bool,
    /// `Some(true)` for a prototyped declaration (`FunctionProtoType`),
    /// `Some(false)` for an unprototyped C declaration (`FunctionNoProtoType`,
    /// e.g. `int f()`), or `None` when omitted by older schema v1 bundles.
    pub has_prototype: Option<bool>,
    pub return_ty: CppType,
    pub params: Vec<CppParam>,
    pub abi_witness: CppAbiWitness,
    pub method_kind: CppMethodKind,
    pub is_virtual: bool,
    /// True iff `body_stmt` was present and non-null in `RawCppBundle`.
    pub has_body_stmt: bool,
    /// Deterministic sorted list of direct callee/ctor/dtor linker symbols
    /// referenced by this function's body, initializers, or parameter cleanup.
    pub direct_callees: Vec<String>,
    /// True iff the function body contains an indirect call, virtual call, or
    /// unmodeled statement/expression that could invoke a throwing callee.
    pub has_opaque_call: bool,
    /// Direct callees excluding known non-throwing JNI interface wrapper calls
    /// (`_JNIEnv::*`, `JNIEnv_::*`, `_JavaVM::*`, `JavaVM_::*`), used for
    /// transitive C/C++ JNI unwind closure auditing.
    pub jni_direct_callees: Vec<String>,
    /// True iff the function body contains an indirect, virtual, or unmodeled
    /// call/statement that is NOT a non-throwing `JNIEnv*`/`JavaVM*` function
    /// table call, used for transitive C/C++ JNI unwind closure auditing.
    pub has_jni_opaque_call: bool,
}

/// One enumerator constant in a C/C++ enum definition (`enums[].enumerators`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CppEnumerator {
    pub name: String,
    pub value_str: String,
}

/// C/C++ enum underlying-type and enumerator descriptor in
/// `RawCppBundle.enums`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CppEnum {
    pub id: Option<String>,
    pub name: String,
    /// Fully qualified C++ enum name (e.g. `ns::Mode`) when emitted for a C++
    /// translation unit.
    pub qualified_name: Option<String>,
    /// True when declared as `typedef enum { ... } Name;` without an enum tag.
    pub is_anonymous_typedef: bool,
    pub bits: u64,
    pub signed: bool,
    /// True when the C++ enum has fixed underlying type `bool` (valid values
    /// restricted to `{0, 1}`; must never bind as an unrestricted integer).
    pub underlying_is_bool: bool,
    pub is_fixed: Option<bool>,
    pub is_scoped: Option<bool>,
    pub enumerators: Option<Vec<CppEnumerator>>,
}

/// One `JNINativeMethod` entry registered via `RegisterNatives`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CppJniNativeMethod {
    pub name: String,
    pub signature: String,
    pub fn_ptr: String,
    /// True when the name or signature could not be resolved to a compile-time
    /// string literal (fails closed).
    pub is_dynamic: bool,
}

/// Static or dynamic `RegisterNatives` registration group extracted from a
/// C/C++ translation unit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CppJniRegistration {
    pub class_name: String,
    pub methods: Vec<CppJniNativeMethod>,
    pub source_function: Option<String>,
    /// True when the target class or method table could not be resolved
    /// statically (fails closed).
    pub is_dynamic: bool,
}

/// Kind of JNI class/method/field lookup performed in C/C++ or Rust code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum JniLookupKind {
    FindClass,
    GetMethodId,
    GetStaticMethodId,
    GetFieldId,
    GetStaticFieldId,
    LazyGetMethodId,
    LazyGetFieldId,
}

impl JniLookupKind {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "find_class" | "FindClass" => Some(Self::FindClass),
            "get_method_id" | "GetMethodID" => Some(Self::GetMethodId),
            "get_static_method_id" | "GetStaticMethodID" => Some(Self::GetStaticMethodId),
            "get_field_id" | "GetFieldID" => Some(Self::GetFieldId),
            "get_static_field_id" | "GetStaticFieldID" => Some(Self::GetStaticFieldId),
            "lazy_get_method_id" | "LazyGetMethodID" => Some(Self::LazyGetMethodId),
            "lazy_get_field_id" | "LazyGetFieldID" => Some(Self::LazyGetFieldId),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::FindClass => "find_class",
            Self::GetMethodId => "get_method_id",
            Self::GetStaticMethodId => "get_static_method_id",
            Self::GetFieldId => "get_field_id",
            Self::GetStaticFieldId => "get_static_field_id",
            Self::LazyGetMethodId => "lazy_get_method_id",
            Self::LazyGetFieldId => "lazy_get_field_id",
        }
    }

    pub fn is_field(self) -> bool {
        matches!(self, Self::GetFieldId | Self::GetStaticFieldId | Self::LazyGetFieldId)
    }

    pub fn expected_static(self) -> Option<bool> {
        match self {
            Self::FindClass => None,
            Self::GetMethodId | Self::GetFieldId => Some(false),
            Self::GetStaticMethodId | Self::GetStaticFieldId => Some(true),
            // `LazyGet` may be specialized as static or instance; explicit
            // `is_static` on the lookup overrides when known.
            Self::LazyGetMethodId | Self::LazyGetFieldId => None,
        }
    }
}

/// One static (or fail-closed dynamic) JNI lookup extracted from C/C++, Rust,
/// or a manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CppJniLookup {
    pub kind: JniLookupKind,
    pub class_name: Option<String>,
    pub member_name: Option<String>,
    pub descriptor: Option<String>,
    /// Explicit staticness when known (e.g. `MethodID::TYPE_STATIC` vs
    /// `MethodID::TYPE_INSTANCE` on `LazyGet`).
    pub is_static: Option<bool>,
    /// True when any required class, member, or descriptor argument is
    /// runtime-computed rather than a constant string literal (fails closed).
    pub is_dynamic: bool,
    pub source_function: Option<String>,
}

/// Top-level `RawCppBundle` v1 view for FFI verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CppBundle {
    pub tu_main_file: String,
    pub target_triple: String,
    pub lang_policy: CppLangPolicy,
    pub records: Vec<CppRecord>,
    pub enums: Vec<CppEnum>,
    pub functions: Vec<CppFunction>,
    /// `RegisterNatives` tables parsed from explicit additive metadata or
    /// extracted from function `body_stmt`s.
    pub jni_registrations: Vec<CppJniRegistration>,
    /// `FindClass` / `Get{,Static}{Method,Field}ID` / `LazyGet` lookups
    /// parsed from explicit additive metadata or extracted from `body_stmt`s.
    pub jni_lookups: Vec<CppJniLookup>,
}

impl CppBundle {
    /// Unambiguously resolves a C/C++ record by exact `id`, short `name`, or
    /// `struct.<key>` / `union.<key>` prefix.
    pub(crate) fn find_record(&self, key: &str) -> Option<&CppRecord> {
        let exact: Vec<&CppRecord> = self.records.iter().filter(|r| r.id == key).collect();
        if let [only] = exact.as_slice() {
            return Some(*only);
        }
        if !exact.is_empty() {
            return None;
        }
        let matches: Vec<&CppRecord> = self
            .records
            .iter()
            .filter(|r| {
                r.name == key || r.id == format!("struct.{key}") || r.id == format!("union.{key}")
            })
            .collect();
        match matches.as_slice() {
            [only] => Some(*only),
            _ => None,
        }
    }
}

/// Parses a `RawCppBundle` schema v1 JSON string, failing closed on missing
/// required ABI or layout fields.
pub fn parse_cpp_bundle(text: &str) -> Result<CppBundle, ParseError> {
    let value: Value = serde_json::from_str(text).map_err(|e| ParseError::Json(e.to_string()))?;
    let root = as_obj(&value, "bundle")?;
    let version = req_u64(root, "schema_version", "bundle")?;
    if version != 1 {
        return Err(ParseError::Schema(format!(
            "unsupported RawCppBundle schema_version {version} (expected 1)"
        )));
    }
    let tu_main_file = req_str(root, "tu_main_file", "bundle")?;
    let target_triple = req_str(root, "target_triple", "bundle")?;
    let lp = as_obj(req_field(root, "lang_policy", "bundle")?, "lang_policy")?;
    let lang_policy = CppLangPolicy {
        is_cplusplus: req_bool(lp, "is_cplusplus", "lang_policy")?,
        lang_standard: req_str(lp, "lang_standard", "lang_policy")?,
        pointer_width_bits: req_u64(lp, "pointer_width_bits", "lang_policy")?,
        c_long_bits: opt_u64(lp, "c_long_bits", "lang_policy")?,
        char_is_signed: req_bool(lp, "char_is_signed", "lang_policy")?,
        strict_aliasing: req_bool(lp, "strict_aliasing", "lang_policy")?,
        signed_overflow: req_str(lp, "signed_overflow", "lang_policy")?,
        exceptions_enabled: req_bool(lp, "exceptions_enabled", "lang_policy")?,
        fast_math: req_bool(lp, "fast_math", "lang_policy")?,
        little_endian: opt_bool(lp, "little_endian", "lang_policy")?,
    };

    let mut records = Vec::new();
    for r in req_arr(root, "records", "bundle")? {
        records.push(parse_record(r)?);
    }
    let mut enums = Vec::new();
    if let Some(ev) = opt_field(root, "enums") {
        let arr = ev.as_array().ok_or_else(|| {
            ParseError::Schema("bundle: field `enums` must be an array".to_owned())
        })?;
        for e in arr {
            let eo = as_obj(e, "cpp enum")?;
            let id = opt_str(eo, "id", "cpp enum")?;
            let name = req_str(eo, "name", "cpp enum")?;
            let ctx = format!("cpp enum `{name}`");
            let enumerators = match opt_field(eo, "enumerators") {
                None => None,
                Some(ev_arr) => {
                    let items = ev_arr.as_array().ok_or_else(|| {
                        ParseError::Schema(format!("{ctx}: field `enumerators` must be an array"))
                    })?;
                    let mut parsed = Vec::with_capacity(items.len());
                    for item in items {
                        let io = as_obj(item, &ctx)?;
                        parsed.push(CppEnumerator {
                            name: req_str(io, "name", &ctx)?,
                            value_str: req_str(io, "value_str", &ctx)?,
                        });
                    }
                    Some(parsed)
                }
            };
            enums.push(CppEnum {
                id,
                name,
                qualified_name: opt_str(eo, "qualified_name", &ctx)?,
                is_anonymous_typedef: opt_bool(eo, "is_anonymous_typedef", &ctx)?.unwrap_or(false),
                bits: req_u64(eo, "bits", &ctx)?,
                signed: req_bool(eo, "signed", &ctx)?,
                underlying_is_bool: opt_bool(eo, "underlying_is_bool", &ctx)?.unwrap_or(false),
                is_fixed: opt_bool(eo, "is_fixed", &ctx)?,
                is_scoped: opt_bool(eo, "is_scoped", &ctx)?,
                enumerators,
            });
        }
    }
    let mut functions = Vec::new();
    let mut jni_registrations = Vec::new();
    let mut jni_lookups = Vec::new();
    for f in req_arr(root, "functions", "bundle")? {
        if let Some(fo) = f.as_object() {
            let fn_sym = fo.get("symbol").and_then(Value::as_str);
            // Skip `jni.h` inline `_JNIEnv::*` / `_JavaVM::*` wrapper bodies
            // whose implementations delegate to `functions->X(this, ...)` with
            // non-literal parameters; lookups are attributed at call sites.
            if !fn_sym.is_some_and(is_non_throwing_jni_interface_symbol) {
                for key in ["body_stmt", "ctor_inits", "member_dtors", "base_dtors"] {
                    if let Some(node) = opt_field(fo, key) {
                        extract_body_jni_facts(
                            node,
                            fn_sym,
                            &mut jni_registrations,
                            &mut jni_lookups,
                        );
                    }
                }
            }
        }
        functions.push(parse_function(f)?);
    }

    if let Some(rv) = opt_field(root, "jni_registrations") {
        let arr = rv.as_array().ok_or_else(|| {
            ParseError::Schema("bundle: field `jni_registrations` must be an array".to_owned())
        })?;
        for r in arr {
            jni_registrations.push(parse_jni_registration(r)?);
        }
    }
    if let Some(lv) = opt_field(root, "jni_lookups") {
        let arr = lv.as_array().ok_or_else(|| {
            ParseError::Schema("bundle: field `jni_lookups` must be an array".to_owned())
        })?;
        for l in arr {
            jni_lookups.push(parse_jni_lookup(l, "bundle.jni_lookups")?);
        }
    }

    Ok(CppBundle {
        tu_main_file,
        target_triple,
        lang_policy,
        records,
        enums,
        functions,
        jni_registrations,
        jni_lookups,
    })
}

pub(crate) fn parse_jni_registration(v: &Value) -> Result<CppJniRegistration, ParseError> {
    let o = as_obj(v, "jni_registration")?;
    let class_name = opt_str(o, "class_name", "jni_registration")?.unwrap_or_default();
    let is_dynamic = opt_bool(o, "is_dynamic", "jni_registration")?.unwrap_or(false);
    let source_function = opt_str(o, "source_function", "jni_registration")?;
    let mut methods = Vec::new();
    if let Some(mv) = opt_field(o, "methods") {
        let arr = mv.as_array().ok_or_else(|| {
            ParseError::Schema("jni_registration: `methods` must be an array".to_owned())
        })?;
        for m in arr {
            let mo = as_obj(m, "jni_registration.method")?;
            let m_dyn = opt_bool(mo, "is_dynamic", "jni_registration.method")?.unwrap_or(false);
            let name = opt_str(mo, "name", "jni_registration.method")?.unwrap_or_default();
            let signature =
                opt_str(mo, "signature", "jni_registration.method")?.unwrap_or_default();
            let fn_ptr = opt_str(mo, "fn_ptr", "jni_registration.method")?.unwrap_or_default();
            if !m_dyn && (name.is_empty() || signature.is_empty() || fn_ptr.is_empty()) {
                return Err(ParseError::Schema(
                    "jni_registration.method: non-dynamic entry requires \
                     non-empty `name`, `signature`, and `fn_ptr`"
                        .to_owned(),
                ));
            }
            methods.push(CppJniNativeMethod { name, signature, fn_ptr, is_dynamic: m_dyn });
        }
    }
    if !is_dynamic && class_name.is_empty() {
        return Err(ParseError::Schema(
            "jni_registration: non-dynamic entry requires non-empty \
             `class_name`"
                .to_owned(),
        ));
    }
    if !is_dynamic && methods.is_empty() {
        return Err(ParseError::Schema(
            "jni_registration: non-dynamic entry requires non-empty `methods`".to_owned(),
        ));
    }
    Ok(CppJniRegistration { class_name, methods, source_function, is_dynamic })
}

pub(crate) fn parse_jni_lookup(v: &Value, ctx: &str) -> Result<CppJniLookup, ParseError> {
    let o = as_obj(v, ctx)?;
    let kind_str = req_str(o, "kind", ctx)?;
    let kind = JniLookupKind::parse(&kind_str).ok_or_else(|| {
        ParseError::Schema(format!("{ctx}: unknown JNI lookup kind `{kind_str}`"))
    })?;
    let class_name = opt_str(o, "class_name", ctx)?;
    let member_name = opt_str(o, "member_name", ctx)?;
    let descriptor = opt_str(o, "descriptor", ctx)?;
    let is_static = opt_bool(o, "is_static", ctx)?;
    let is_dynamic = opt_bool(o, "is_dynamic", ctx)?.unwrap_or(false);
    let source_function = opt_str(o, "source_function", ctx)?;
    Ok(CppJniLookup {
        kind,
        class_name,
        member_name,
        descriptor,
        is_static,
        is_dynamic,
        source_function,
    })
}

/// Extracts a non-negative integer literal value from a `RawCppBundle`
/// expression node, unwrapping transparent implicit casts and parentheses.
fn expr_int_literal(v: &Value) -> Option<usize> {
    let map = v.as_object()?;
    match map.get("kind").and_then(Value::as_str)? {
        "int_lit" => {
            if let Some(s) = map.get("value_str").and_then(Value::as_str) {
                let val: i128 = s.parse().ok()?;
                return usize::try_from(val).ok();
            }
            if let Some(u) = map.get("value").and_then(Value::as_u64) {
                return usize::try_from(u).ok();
            }
            if let Some(i) = map.get("value").and_then(Value::as_i64) {
                return usize::try_from(i).ok();
            }
            None
        }
        "cast" | "paren" => map.get("sub").and_then(expr_int_literal),
        _ => None,
    }
}

/// Extracts constant-string literal value from a `RawCppBundle` expression
/// node, unwrapping transparent implicit casts and parentheses.
fn expr_string_literal(v: &Value) -> Option<String> {
    let map = v.as_object()?;
    match map.get("kind").and_then(Value::as_str)? {
        "string_lit" => map.get("value").and_then(Value::as_str).map(str::to_owned),
        "cast" | "paren" => map.get("sub").and_then(expr_string_literal),
        _ => None,
    }
}

/// Extracts a referenced static function symbol from a `JNINativeMethod.fnPtr`
/// initializer expression, unwrapping casts, parens, and address-of `&`.
/// Local `var_ref` variables and dereference unary operators fail closed.
fn expr_fn_symbol(v: &Value) -> Option<String> {
    let map = v.as_object()?;
    match map.get("kind").and_then(Value::as_str)? {
        "cast" | "paren" => map.get("sub").and_then(expr_fn_symbol),
        "unary_op" | "unary" => {
            let op = map.get("op").and_then(Value::as_str)?;
            if matches!(op, "&" | "addr_of") {
                map.get("sub").and_then(expr_fn_symbol)
            } else {
                None
            }
        }
        "fn_ref" | "global_ref" => map
            .get("symbol")
            .and_then(Value::as_str)
            .or_else(|| map.get("name").and_then(Value::as_str))
            .map(str::to_owned),
        _ => None,
    }
}

/// Returns the initializer elements array of an `init_list` node, unwrapping
/// transparent `paren`, `cast`, and `compound_literal` nodes and supporting
/// `anneal-clang-dump`'s `"inits"` key (with fallback to `"elems"`).
fn init_list_items(v: &Value) -> Option<&Vec<Value>> {
    let o = v.as_object()?;
    match o.get("kind").and_then(Value::as_str)? {
        "init_list" => o
            .get("inits")
            .and_then(Value::as_array)
            .or_else(|| o.get("elems").and_then(Value::as_array)),
        "paren" | "cast" => o.get("sub").and_then(init_list_items),
        "compound_literal" => o.get("init").and_then(init_list_items),
        _ => None,
    }
}

/// Classifies a C/C++ call node's JNI lookup or `RegisterNatives` target from
/// explicit `jni_op`, bare `callee_symbol`/`member`, or Itanium-mangled
/// `_JNIEnv` / `JNIEnv_` member symbols (e.g. `_ZN7_JNIEnv9FindClassEPKc`).
fn classify_cpp_jni_callee(callee: &str) -> Option<Result<JniLookupKind, ()>> {
    // Strip any C++ template argument suffix (e.g.
    // `base::android::MethodID::LazyGet<MethodID::TYPE_STATIC>`) before
    // splitting on `::` so qualified template args do not obscure the callee.
    let base = callee.split('<').next().unwrap_or(callee);
    let short = base.rsplit("::").next().unwrap_or(base);
    match short {
        "FindClass" => return Some(Ok(JniLookupKind::FindClass)),
        "GetMethodID" => return Some(Ok(JniLookupKind::GetMethodId)),
        "GetStaticMethodID" => return Some(Ok(JniLookupKind::GetStaticMethodId)),
        "GetFieldID" => return Some(Ok(JniLookupKind::GetFieldId)),
        "GetStaticFieldID" => return Some(Ok(JniLookupKind::GetStaticFieldId)),
        "LazyGetMethodID" => return Some(Ok(JniLookupKind::LazyGetMethodId)),
        "LazyGetFieldID" => return Some(Ok(JniLookupKind::LazyGetFieldId)),
        "RegisterNatives" => return Some(Err(())),
        _ => {}
    }
    // Narrow `LazyGet` matching strictly to JNI `MethodID::LazyGet` /
    // `FieldID::LazyGet` symbols so unrelated `Foo::LazyGet` callees never
    // trigger false JNI diagnostics.
    if short.contains("LazyGet") {
        if base.contains("FieldID") {
            return Some(Ok(JniLookupKind::LazyGetFieldId));
        }
        if base.contains("MethodID") {
            return Some(Ok(JniLookupKind::LazyGetMethodId));
        }
    }
    // Match Itanium C++ mangled `_JNIEnv::*` / `JNIEnv_::*` member symbols
    // strictly on the nested-name prefix (`_ZN[rVK]* (7_JNIEnv | 7JNIEnv_)
    // <len><Method>E...`) so wrapper functions taking `_JNIEnv*` as a parameter
    // (e.g. `_ZN7android15RegisterNativesEP7_JNIEnv`) are never misclassified.
    if let Some(after_zn) = callee.strip_prefix("_ZN") {
        let after_cv = after_zn.trim_start_matches(['r', 'V', 'K']);
        let member_part =
            after_cv.strip_prefix("7_JNIEnv").or_else(|| after_cv.strip_prefix("7JNIEnv_"));
        if let Some(rest) = member_part {
            if rest.starts_with("9FindClassE") {
                return Some(Ok(JniLookupKind::FindClass));
            }
            if rest.starts_with("11GetMethodIDE") {
                return Some(Ok(JniLookupKind::GetMethodId));
            }
            if rest.starts_with("17GetStaticMethodIDE") {
                return Some(Ok(JniLookupKind::GetStaticMethodId));
            }
            if rest.starts_with("10GetFieldIDE") {
                return Some(Ok(JniLookupKind::GetFieldId));
            }
            if rest.starts_with("16GetStaticFieldIDE") {
                return Some(Ok(JniLookupKind::GetStaticFieldId));
            }
            if rest.starts_with("15RegisterNativesE") {
                return Some(Err(()));
            }
        }
    }
    None
}

fn is_jni_native_method_arg_ty(ty: &Value) -> bool {
    let Some(o) = ty.as_object() else {
        return false;
    };
    let elem = match o.get("kind").and_then(Value::as_str) {
        Some("ptr") => o.get("pointee"),
        Some("array") => o.get("elem").or_else(|| o.get("element")),
        _ => None,
    };
    let Some(eo) = elem.and_then(Value::as_object) else {
        return false;
    };
    if eo.get("kind").and_then(Value::as_str) != Some("record") {
        return false;
    }
    let Some(id) = eo.get("id").and_then(Value::as_str) else {
        return false;
    };
    let short = id.strip_prefix("struct.").or_else(|| id.strip_prefix("class.")).unwrap_or(id);
    short == "JNINativeMethod"
}

fn is_raw_jni_env_ty(ty: &Value) -> bool {
    let mut cur = ty;
    for _ in 0..2 {
        let Some(o) = cur.as_object() else {
            return false;
        };
        if o.get("kind").and_then(Value::as_str) != Some("ptr") {
            return false;
        }
        let Some(pointee) = o.get("pointee") else {
            return false;
        };
        if let Some(po) = pointee.as_object() {
            if po.get("kind").and_then(Value::as_str) == Some("record") {
                if let Some(id) = po.get("id").and_then(Value::as_str) {
                    let short = id
                        .strip_prefix("struct.")
                        .or_else(|| id.strip_prefix("class."))
                        .unwrap_or(id);
                    if matches!(
                        short,
                        "JNINativeInterface_"
                            | "JNINativeInterface"
                            | "JNIInvokeInterface_"
                            | "JNIInvokeInterface"
                            | "_JNIEnv"
                            | "JNIEnv_"
                            | "_JavaVM"
                            | "JavaVM_"
                    ) {
                        return true;
                    }
                }
            }
        }
        cur = pointee;
    }
    false
}

/// Walks a `RawCppBundle` `body_stmt` tree to extract static/dynamic JNI
/// `FindClass` / `Get{,Static}{Method,Field}ID` / `LazyGet` calls and static
/// `JNINativeMethod` registration tables.
fn extract_body_jni_facts(
    v: &Value,
    fn_sym: Option<&str>,
    registrations: &mut Vec<CppJniRegistration>,
    lookups: &mut Vec<CppJniLookup>,
) {
    match v {
        Value::Object(map) => {
            if map.get("kind").and_then(Value::as_str) == Some("call") {
                let callee = map
                    .get("jni_op")
                    .and_then(Value::as_str)
                    .or_else(|| map.get("callee_symbol").and_then(Value::as_str))
                    .or_else(|| map.get("member").and_then(Value::as_str))
                    .or_else(|| {
                        map.get("vtable_slot")
                            .and_then(Value::as_object)
                            .and_then(|vs| vs.get("slot_name"))
                            .and_then(Value::as_str)
                    })
                    .unwrap_or("");
                let args = map.get("args").and_then(Value::as_array);
                let is_indirect = map.get("is_indirect").and_then(Value::as_bool).unwrap_or(false);
                if let Some(Ok(kind)) = classify_cpp_jni_callee(callee) {
                    let mut lits = Vec::new();
                    let mut non_lit_string_arg = false;
                    if let Some(arg_list) = args {
                        for a in arg_list {
                            if let Some(s) = expr_string_literal(a) {
                                lits.push(s);
                            } else if let Some(ty) =
                                a.as_object().and_then(|o| o.get("ty")).and_then(Value::as_object)
                            {
                                // Non-literal `const char*` argument marks the
                                // lookup dynamic so it fails closed.
                                if ty.get("kind").and_then(Value::as_str) == Some("ptr") {
                                    let pointee_char = ty
                                        .get("pointee")
                                        .and_then(Value::as_object)
                                        .and_then(|p| p.get("is_char_like"))
                                        .and_then(Value::as_bool)
                                        .unwrap_or(false);
                                    if pointee_char {
                                        non_lit_string_arg = true;
                                    }
                                }
                            }
                        }
                    }
                    let (class_name, member_name, descriptor, is_dynamic) = match kind {
                        JniLookupKind::FindClass => {
                            if lits.len() == 1 && !non_lit_string_arg {
                                (Some(lits[0].clone()), None, None, false)
                            } else {
                                (None, None, None, true)
                            }
                        }
                        _ => {
                            if lits.len() >= 3 && !non_lit_string_arg {
                                (
                                    Some(lits[0].clone()),
                                    Some(lits[1].clone()),
                                    Some(lits[2].clone()),
                                    false,
                                )
                            } else if lits.len() == 2 && !non_lit_string_arg {
                                // `GetMethodID(env, cls, "name", "(sig)V")`
                                // has class via `jclass` parameter; record
                                // `class_name: None` if class literal absent.
                                let cls = map
                                    .get("jni_class_name")
                                    .and_then(Value::as_str)
                                    .map(str::to_owned);
                                (cls, Some(lits[0].clone()), Some(lits[1].clone()), false)
                            } else {
                                (None, None, None, true)
                            }
                        }
                    };
                    lookups.push(CppJniLookup {
                        kind,
                        class_name,
                        member_name,
                        descriptor,
                        is_static: map.get("is_static").and_then(Value::as_bool),
                        is_dynamic,
                        source_function: fn_sym.map(str::to_owned),
                    });
                } else if matches!(classify_cpp_jni_callee(callee), Some(Err(()))) {
                    let cls = map
                        .get("jni_class_name")
                        .and_then(Value::as_str)
                        .map(str::to_owned)
                        .unwrap_or_default();
                    let mut methods = Vec::new();
                    let mut is_dynamic = cls.is_empty();
                    if let Some(arg_list) = args {
                        let table_positions: Vec<(usize, &Vec<Value>)> = arg_list
                            .iter()
                            .enumerate()
                            .filter_map(|(idx, a)| init_list_items(a).map(|elems| (idx, elems)))
                            .collect();
                        if table_positions.len() != 1 {
                            is_dynamic = true;
                        } else {
                            let (table_idx, elems) = table_positions[0];
                            // Read the `nMethods` count argument immediately
                            // following the table. Fail closed if missing,
                            // non-literal, negative, zero, or larger than the
                            // table; otherwise register only the first `n`
                            // entries so excess table rows cannot silently
                            // suppress `JniMissingNativeImpl`.
                            match arg_list.get(table_idx + 1).and_then(expr_int_literal) {
                                Some(count) if count > 0 && count <= elems.len() => {
                                    for elem in &elems[..count] {
                                        if let Some(fields) = init_list_items(elem) {
                                            if fields.len() == 3 {
                                                let n = expr_string_literal(&fields[0]);
                                                let s = expr_string_literal(&fields[1]);
                                                let f = expr_fn_symbol(&fields[2]);
                                                match (n, s, f) {
                                                    (Some(name), Some(signature), Some(fn_ptr)) => {
                                                        methods.push(CppJniNativeMethod {
                                                            name,
                                                            signature,
                                                            fn_ptr,
                                                            is_dynamic: false,
                                                        });
                                                    }
                                                    _ => {
                                                        methods.push(CppJniNativeMethod {
                                                            name: String::new(),
                                                            signature: String::new(),
                                                            fn_ptr: String::new(),
                                                            is_dynamic: true,
                                                        });
                                                        is_dynamic = true;
                                                    }
                                                }
                                            } else {
                                                is_dynamic = true;
                                            }
                                        } else {
                                            is_dynamic = true;
                                        }
                                    }
                                }
                                _ => {
                                    is_dynamic = true;
                                }
                            }
                        }
                    }
                    if methods.is_empty() {
                        is_dynamic = true;
                    }
                    registrations.push(CppJniRegistration {
                        class_name: cls,
                        methods,
                        source_function: fn_sym.map(str::to_owned),
                        is_dynamic,
                    });
                } else if args.is_some_and(|al| {
                    al.iter().any(|a| {
                        a.as_object()
                            .and_then(|o| o.get("ty"))
                            .is_some_and(is_jni_native_method_arg_ty)
                    })
                }) {
                    // Calls to unrecognized registration helpers (such as
                    // `jniRegisterNativeMethods` or
                    // `AndroidRuntime::registerNativeMethods`) passing a
                    // `JNINativeMethod*` or `JNINativeMethod[]` argument
                    // cannot be statically resolved; fail closed as a dynamic
                    // registration so runtime-precedence bindings cannot
                    // silently shadow static `Java_*` exports.
                    registrations.push(CppJniRegistration {
                        class_name: String::new(),
                        methods: Vec::new(),
                        source_function: fn_sym.map(str::to_owned),
                        is_dynamic: true,
                    });
                } else if is_indirect
                    && callee.is_empty()
                    && args.is_some_and(|al| {
                        al.iter().any(|a| {
                            a.as_object().and_then(|o| o.get("ty")).is_some_and(is_raw_jni_env_ty)
                        })
                    })
                {
                    // Real C function-table calls (`(*env)->FindClass(...)`)
                    // emitted without `vtable_slot`/`jni_op`/`member` metadata
                    // cannot be verified statically; fail closed as a dynamic
                    // lookup rather than silently passing.
                    lookups.push(CppJniLookup {
                        kind: JniLookupKind::FindClass,
                        class_name: None,
                        member_name: None,
                        descriptor: None,
                        is_static: None,
                        is_dynamic: true,
                        source_function: fn_sym.map(str::to_owned),
                    });
                }
            }
            for (k, child) in map {
                if k == "ty" {
                    continue;
                }
                extract_body_jni_facts(child, fn_sym, registrations, lookups);
            }
        }
        Value::Array(items) => {
            for item in items {
                extract_body_jni_facts(item, fn_sym, registrations, lookups);
            }
        }
        _ => {}
    }
}

fn parse_record(v: &Value) -> Result<CppRecord, ParseError> {
    let o = as_obj(v, "record")?;
    let id = req_str(o, "id", "record")?;
    let ctx = format!("record `{id}`");
    let name = opt_str(o, "name", &ctx)?.unwrap_or_default();
    let qualified_name = opt_str(o, "qualified_name", &ctx)?;
    let is_anonymous_typedef = opt_bool(o, "is_anonymous_typedef", &ctx)?.unwrap_or(false);
    let is_union = req_bool(o, "is_union", &ctx)?;
    let size_bytes = req_u64(o, "size_bytes", &ctx)?;
    let align_bytes = req_u64(o, "align_bytes", &ctx)?;
    let is_packed = opt_bool(o, "is_packed", &ctx)?.unwrap_or(false);

    let mut fields = Vec::new();
    for f in req_arr(o, "fields", &ctx)? {
        let fo = as_obj(f, &ctx)?;
        let bit_width = match opt_field(fo, "bit_width") {
            None => None,
            Some(bv) => match bv.as_u64() {
                Some(n) => Some(n),
                None => {
                    return Err(ParseError::Schema(format!(
                        "{ctx}: field `bit_width` must be a non-negative \
                         integer or null"
                    )));
                }
            },
        };
        fields.push(CppField {
            name: req_str(fo, "name", &ctx)?,
            offset_bits: req_u64(fo, "offset_bits", &ctx)?,
            bit_width,
            ty: parse_cpp_type(req_field(fo, "ty", &ctx)?)?,
            is_const: opt_bool(fo, "is_const", &ctx)?,
        });
    }

    let is_cxx_record = opt_bool(o, "is_cxx_record", &ctx)?.unwrap_or(false);
    let is_polymorphic = if is_cxx_record {
        req_bool(o, "is_polymorphic", &ctx)?
    } else {
        opt_bool(o, "is_polymorphic", &ctx)?.unwrap_or(false)
    };
    let is_trivially_copyable = if is_cxx_record {
        req_bool(o, "is_trivially_copyable", &ctx)?
    } else {
        opt_bool(o, "is_trivially_copyable", &ctx)?.unwrap_or(true)
    };
    let has_non_trivial_dtor = if is_cxx_record {
        req_bool(o, "has_non_trivial_dtor", &ctx)?
    } else {
        opt_bool(o, "has_non_trivial_dtor", &ctx)?.unwrap_or(false)
    };
    let dtor_symbol = opt_str(o, "dtor_symbol", &ctx)?;
    let has_mutable = opt_bool(o, "has_mutable", &ctx)?;

    let mut bases = Vec::new();
    if let Some(bases_val) = opt_field(o, "bases") {
        let arr = bases_val
            .as_array()
            .ok_or_else(|| ParseError::Schema(format!("{ctx}: `bases` must be an array")))?;
        for b in arr {
            let bo = as_obj(b, &ctx)?;
            let is_virtual = req_bool(bo, "is_virtual", &ctx)?;
            let offset_bytes = match opt_field(bo, "offset_bytes") {
                None => None,
                Some(ov) => match ov.as_u64() {
                    Some(n) => Some(n),
                    None => {
                        return Err(ParseError::Schema(format!(
                            "{ctx}: base `offset_bytes` must be a non-negative \
                             integer or null"
                        )));
                    }
                },
            };
            bases.push(CppBase {
                record_id: req_str(bo, "record_id", &ctx)?,
                is_virtual,
                offset_bytes,
            });
        }
    }

    Ok(CppRecord {
        id,
        name,
        qualified_name,
        is_anonymous_typedef,
        is_union,
        size_bytes,
        align_bytes,
        is_packed,
        fields,
        is_cxx_record,
        is_polymorphic,
        is_trivially_copyable,
        has_non_trivial_dtor,
        dtor_symbol,
        has_mutable,
        bases,
    })
}

fn parse_function(v: &Value) -> Result<CppFunction, ParseError> {
    let o = as_obj(v, "function")?;
    let symbol = req_str(o, "symbol", "function")?;
    let ctx = format!("function `{symbol}`");
    let unmangled_name = req_str(o, "unmangled_name", &ctx)?;
    let qualified_name = opt_str(o, "qualified_name", &ctx)?;
    let is_extern_c = req_bool(o, "is_extern_c", &ctx)?;
    let is_definition = req_bool(o, "is_definition", &ctx)?;
    let is_variadic = req_bool(o, "is_variadic", &ctx)?;
    let has_prototype = opt_bool(o, "has_prototype", &ctx)?;
    let return_ty = parse_cpp_type(req_field(o, "return_ty", &ctx)?)?;

    let mut params = Vec::new();
    for p in req_arr(o, "params", &ctx)? {
        let po = as_obj(p, &ctx)?;
        params.push(CppParam {
            name: req_str(po, "name", &ctx)?,
            ty: parse_cpp_type(req_field(po, "ty", &ctx)?)?,
            is_this: opt_bool(po, "is_this", &ctx)?.unwrap_or(false),
            dtor_symbol: opt_str(po, "dtor_symbol", &ctx)?,
        });
    }

    let abi = as_obj(req_field(o, "abi_witness", &ctx)?, &ctx)?;
    let cc = req_str(abi, "cc", &ctx)?;
    let return_passing = if cc == "unknown" {
        None
    } else {
        Some(parse_abi_passing(
            req_field(abi, "return_passing", &ctx)?,
            &format!("{ctx}.abi_witness.return_passing"),
        )?)
    };
    let mut param_passing = Vec::new();
    if cc != "unknown" {
        for (i, pp) in req_arr(abi, "param_passing", &ctx)?.iter().enumerate() {
            param_passing
                .push(parse_abi_passing(pp, &format!("{ctx}.abi_witness.param_passing[{i}]"))?);
        }
    }

    let method_kind = match opt_str(o, "method_kind", &ctx)?.as_deref() {
        None | Some("free") => CppMethodKind::Free,
        Some("method") => CppMethodKind::Method,
        Some("ctor") => CppMethodKind::Ctor,
        Some("dtor") => CppMethodKind::Dtor,
        Some(other) => {
            return Err(ParseError::Schema(format!("{ctx}: unknown method_kind `{other}`")));
        }
    };
    let is_virtual = opt_bool(o, "is_virtual", &ctx)?.unwrap_or(false);

    let mut callees = BTreeSet::new();
    let mut has_opaque_call = false;
    let mut jni_callees = BTreeSet::new();
    let mut has_jni_opaque_call = false;
    for p in &params {
        if let Some(dtor) = &p.dtor_symbol {
            callees.insert(dtor.clone());
            jni_callees.insert(dtor.clone());
        }
    }
    let has_body_stmt = match opt_field(o, "body_stmt") {
        Some(body) => {
            collect_body_callees(
                body,
                &mut callees,
                &mut has_opaque_call,
                &mut jni_callees,
                &mut has_jni_opaque_call,
            );
            true
        }
        None => false,
    };
    for extra_key in ["ctor_inits", "member_dtors", "base_dtors"] {
        if let Some(extra) = opt_field(o, extra_key) {
            collect_body_callees(
                extra,
                &mut callees,
                &mut has_opaque_call,
                &mut jni_callees,
                &mut has_jni_opaque_call,
            );
        }
    }

    Ok(CppFunction {
        symbol,
        unmangled_name,
        qualified_name,
        is_extern_c,
        is_definition,
        is_variadic,
        has_prototype,
        return_ty,
        params,
        abi_witness: CppAbiWitness { cc, return_passing, param_passing },
        method_kind,
        is_virtual,
        has_body_stmt,
        direct_callees: callees.into_iter().collect(),
        has_opaque_call,
        jni_direct_callees: jni_callees.into_iter().collect(),
        has_jni_opaque_call,
    })
}

fn is_non_throwing_jni_interface_symbol(sym: &str) -> bool {
    if let Some(after_zn) = sym.strip_prefix("_ZN") {
        let after_cv = after_zn.trim_start_matches(['r', 'V', 'K', 'R', 'O']);
        return after_cv.starts_with("7_JNIEnv")
            || after_cv.starts_with("7JNIEnv_")
            || after_cv.starts_with("7_JavaVM")
            || after_cv.starts_with("7JavaVM_");
    }
    let trimmed = sym.trim_start_matches("::");
    trimmed.starts_with("_JNIEnv::")
        || trimmed.starts_with("JNIEnv_::")
        || trimmed.starts_with("_JavaVM::")
        || trimmed.starts_with("JavaVM_::")
}

fn is_non_throwing_jni_table_call(map: &serde_json::Map<String, Value>) -> bool {
    if let Some(sym) = map.get("callee_symbol").and_then(Value::as_str) {
        return is_non_throwing_jni_interface_symbol(sym);
    }
    if let Some(vs) = map.get("vtable_slot").and_then(Value::as_object) {
        let rec = vs
            .get("record_id")
            .and_then(Value::as_str)
            .or_else(|| vs.get("record_name").and_then(Value::as_str))
            .unwrap_or("");
        let short =
            rec.strip_prefix("struct.").or_else(|| rec.strip_prefix("class.")).unwrap_or(rec);
        if matches!(
            short,
            "JNINativeInterface_"
                | "JNINativeInterface"
                | "JNIInvokeInterface_"
                | "JNIInvokeInterface"
                | "_JNIEnv"
                | "JNIEnv_"
                | "_JavaVM"
                | "JavaVM_"
        ) {
            return true;
        }
    }
    false
}

fn collect_body_callees(
    v: &Value,
    callees: &mut BTreeSet<String>,
    has_opaque_call: &mut bool,
    jni_callees: &mut BTreeSet<String>,
    has_jni_opaque_call: &mut bool,
) {
    match v {
        Value::Object(map) => {
            let kind_str = map.get("kind").and_then(Value::as_str);
            if let Some(kind) = kind_str {
                match kind {
                    "call" => {
                        let is_builtin =
                            map.get("is_builtin").and_then(Value::as_bool).unwrap_or(false);
                        let trivial_assign =
                            map.get("trivial_assign").and_then(Value::as_bool).unwrap_or(false);
                        let is_jni_table_call = is_non_throwing_jni_table_call(map);
                        if trivial_assign {
                            // Trivial copy/move assignment lowers inline and
                            // cannot unwind.
                        } else if is_builtin {
                            // Clang sets `is_builtin: true` on `LIBBUILTIN`s
                            // such as `longjmp` and global `operator new`
                            // (`_Znwm`), which can non-locally jump or throw
                            // across Rust `extern "C"` frames. Allowlist only
                            // pure non-unwinding intrinsics.
                            let sym = map.get("callee_symbol").and_then(Value::as_str);
                            if sym != Some("__builtin_expect") {
                                *has_opaque_call = true;
                                *has_jni_opaque_call = true;
                            }
                        } else {
                            let is_indirect =
                                map.get("is_indirect").and_then(Value::as_bool).unwrap_or(false);
                            let is_virtual =
                                map.get("is_virtual").and_then(Value::as_bool).unwrap_or(false);
                            if is_indirect || is_virtual {
                                *has_opaque_call = true;
                                if !is_jni_table_call {
                                    *has_jni_opaque_call = true;
                                }
                            } else if let Some(sym) =
                                map.get("callee_symbol").and_then(Value::as_str)
                            {
                                callees.insert(sym.to_owned());
                                if !is_jni_table_call {
                                    jni_callees.insert(sym.to_owned());
                                }
                            } else {
                                *has_opaque_call = true;
                                if !is_jni_table_call {
                                    *has_jni_opaque_call = true;
                                }
                            }
                        }
                    }
                    "unsupported_stmt" | "unsupported_expr" | "unsupported" => {
                        *has_opaque_call = true;
                        *has_jni_opaque_call = true;
                    }
                    _ => {}
                }
            }
            // Trivial `construct` expressions (`is_trivial: true`) are lowered
            // inline without a `bundle.functions` entry and cannot throw.
            let is_trivial_construct = kind_str == Some("construct")
                && map.get("is_trivial").and_then(Value::as_bool).unwrap_or(false);
            if !is_trivial_construct {
                if let Some(sym) = map.get("ctor_symbol").and_then(Value::as_str) {
                    callees.insert(sym.to_owned());
                    jni_callees.insert(sym.to_owned());
                }
            }
            if let Some(sym) = map.get("dtor_symbol").and_then(Value::as_str) {
                callees.insert(sym.to_owned());
                jni_callees.insert(sym.to_owned());
            }
            for (k, child) in map {
                if k == "ty" {
                    continue;
                }
                collect_body_callees(
                    child,
                    callees,
                    has_opaque_call,
                    jni_callees,
                    has_jni_opaque_call,
                );
            }
        }
        Value::Array(items) => {
            for item in items {
                collect_body_callees(
                    item,
                    callees,
                    has_opaque_call,
                    jni_callees,
                    has_jni_opaque_call,
                );
            }
        }
        _ => {}
    }
}

/// Parses an `abi_witness` passing descriptor (`abiArgJson` schema).
pub fn parse_abi_passing(v: &Value, ctx: &str) -> Result<AbiPassing, ParseError> {
    let o = as_obj(v, ctx)?;
    let kind = req_str(o, "kind", ctx)?;
    match kind.as_str() {
        "direct_int" => Ok(AbiPassing::DirectInt { bits: req_u64(o, "bits", ctx)? }),
        "extend_int" => Ok(AbiPassing::ExtendInt {
            bits: req_u64(o, "bits", ctx)?,
            sign_ext: req_bool(o, "sign_ext", ctx)?,
        }),
        "direct_ptr" => Ok(AbiPassing::DirectPtr),
        "direct_other" => Ok(AbiPassing::DirectOther { desc: req_str(o, "desc", ctx)? }),
        "ignore" => Ok(AbiPassing::Ignore),
        "indirect" => Ok(AbiPassing::Indirect { byval: req_bool(o, "byval", ctx)? }),
        "other" => Ok(AbiPassing::Other { desc: req_str(o, "desc", ctx)? }),
        other => {
            Err(ParseError::Schema(format!("{ctx}: unknown abi_witness passing kind `{other}`")))
        }
    }
}

fn parse_cpp_type(v: &Value) -> Result<CppType, ParseError> {
    let o = as_obj(v, "cpp type")?;
    let kind = req_str(o, "kind", "cpp type")?;
    match kind.as_str() {
        "void" => Ok(CppType::Void),
        "bool" => Ok(CppType::Bool),
        "int" => Ok(CppType::Int {
            bits: req_u64(o, "bits", "int type")?,
            signed: req_bool(o, "signed", "int type")?,
            is_char_like: opt_bool(o, "is_char_like", "int type")?.unwrap_or(false),
            enum_id: opt_str(o, "enum_id", "int type")?,
            enum_name: opt_str(o, "enum_name", "int type")?,
            c_spelling: opt_str(o, "c_spelling", "int type")?,
        }),
        "ptr" => Ok(CppType::Ptr {
            pointee: Box::new(parse_cpp_type(req_field(o, "pointee", "ptr type")?)?),
            is_const: req_bool(o, "is_const", "ptr type")?,
            is_restrict: req_bool(o, "is_restrict", "ptr type")?,
            may_alias: req_bool(o, "may_alias", "ptr type")?,
        }),
        "ref" => Ok(CppType::Ref {
            pointee: Box::new(parse_cpp_type(req_field(o, "pointee", "ref type")?)?),
            is_const: req_bool(o, "is_const", "ref type")?,
            is_rvalue: req_bool(o, "is_rvalue", "ref type")?,
            may_alias: opt_bool(o, "may_alias", "ref type")?.unwrap_or(false),
        }),
        "array" => Ok(CppType::Array {
            elem: Box::new(parse_cpp_type(req_field(o, "elem", "array type")?)?),
            len: req_u64(o, "len", "array type")?,
        }),
        "record" => {
            let id = req_str(o, "id", "record type")?;
            if opt_bool(o, "is_incomplete", "record type")?.unwrap_or(false) {
                Ok(CppType::IncompleteRecord { id })
            } else {
                Ok(CppType::Record { id })
            }
        }
        "nullptr_t" => Ok(CppType::NullPtrT),
        "unsupported" => Ok(CppType::Unsupported { desc: req_str(o, "desc", "unsupported type")? }),
        other => Err(ParseError::Schema(format!("cpp type: unknown kind `{other}`"))),
    }
}

pub(crate) fn as_obj<'a>(v: &'a Value, ctx: &str) -> Result<&'a Map<String, Value>, ParseError> {
    v.as_object().ok_or_else(|| ParseError::Schema(format!("{ctx}: expected JSON object")))
}

pub(crate) fn req_field<'a>(
    o: &'a Map<String, Value>,
    key: &str,
    ctx: &str,
) -> Result<&'a Value, ParseError> {
    o.get(key).ok_or_else(|| ParseError::Schema(format!("{ctx}: missing required `{key}`")))
}

pub(crate) fn opt_field<'a>(o: &'a Map<String, Value>, key: &str) -> Option<&'a Value> {
    match o.get(key) {
        None | Some(Value::Null) => None,
        Some(v) => Some(v),
    }
}

pub(crate) fn req_str(o: &Map<String, Value>, key: &str, ctx: &str) -> Result<String, ParseError> {
    req_field(o, key, ctx)?
        .as_str()
        .map(str::to_owned)
        .ok_or_else(|| ParseError::Schema(format!("{ctx}: field `{key}` must be a string")))
}

pub(crate) fn opt_str(
    o: &Map<String, Value>,
    key: &str,
    ctx: &str,
) -> Result<Option<String>, ParseError> {
    match opt_field(o, key) {
        None => Ok(None),
        Some(v) => v.as_str().map(|s| Some(s.to_owned())).ok_or_else(|| {
            ParseError::Schema(format!("{ctx}: field `{key}` must be a string or null"))
        }),
    }
}

pub(crate) fn req_bool(o: &Map<String, Value>, key: &str, ctx: &str) -> Result<bool, ParseError> {
    req_field(o, key, ctx)?
        .as_bool()
        .ok_or_else(|| ParseError::Schema(format!("{ctx}: field `{key}` must be a bool")))
}

pub(crate) fn opt_bool(
    o: &Map<String, Value>,
    key: &str,
    ctx: &str,
) -> Result<Option<bool>, ParseError> {
    match opt_field(o, key) {
        None => Ok(None),
        Some(v) => v.as_bool().map(Some).ok_or_else(|| {
            ParseError::Schema(format!("{ctx}: field `{key}` must be a bool or null"))
        }),
    }
}

pub(crate) fn req_u64(o: &Map<String, Value>, key: &str, ctx: &str) -> Result<u64, ParseError> {
    req_field(o, key, ctx)?.as_u64().ok_or_else(|| {
        ParseError::Schema(format!("{ctx}: field `{key}` must be a non-negative integer"))
    })
}

pub(crate) fn opt_u64(
    o: &Map<String, Value>,
    key: &str,
    ctx: &str,
) -> Result<Option<u64>, ParseError> {
    match opt_field(o, key) {
        None => Ok(None),
        Some(v) => v.as_u64().map(Some).ok_or_else(|| {
            ParseError::Schema(format!(
                "{ctx}: field `{key}` must be a non-negative integer or null"
            ))
        }),
    }
}

pub(crate) fn req_arr<'a>(
    o: &'a Map<String, Value>,
    key: &str,
    ctx: &str,
) -> Result<&'a Vec<Value>, ParseError> {
    req_field(o, key, ctx)?
        .as_array()
        .ok_or_else(|| ParseError::Schema(format!("{ctx}: field `{key}` must be an array")))
}
