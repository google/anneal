// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Export ABI manifest extraction (`ffi_exports.json`) for admitted foreign-ABI
//! function definitions, emitted from the same `rustc` invocation that produces
//! `capture.json` and `Captured.lean`.
//!
//! Records symbol identity, `ExternAbi` + unwind flag, HIR source-level C type
//! alias tags (`core::ffi::c_char`, `c_long`, etc.), `layout_of` sizes,
//! alignments, field offsets, `repr` flags, enum discriminant sets, and
//! `fn_abi_of_instance` pass modes for every admitted non-Rust-ABI definition.
//!
//! Pinned upstream `rustc` & Rust Reference citations:
//! - `ExternAbi` & `PassMode` / `fn_abi_of_instance`:
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/extern_abi.rs#L20-L65
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/callconv/mod.rs#L53-L110
//! - Codegen symbol attributes (`#[no_mangle]`, `#[export_name]`) and C ABI:
//!   https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/items/external-blocks.md
//!   https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/behavior-considered-undefined.md

use std::collections::{BTreeMap, BTreeSet};

use rustc_abi::{
    BackendRepr, ExternAbi, FieldsShape, Integer, IntegerType, Primitive, Size, TagEncoding,
    Variants,
};
use rustc_hir as hir;
use rustc_hir::def::{DefKind, Res};
use rustc_middle::{
    middle::codegen_fn_attrs::CodegenFnAttrFlags,
    ty::{self, TyCtxt, TypingEnv},
};
use rustc_span::def_id::{CRATE_DEF_INDEX, DefId, LocalDefId};
use rustc_target::callconv::{ArgAbi, ArgExtension, PassMode};
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::ir;

pub const FFI_EXPORTS_SCHEMA_VERSION: u32 = 1;

/// Residual caller/linker obligation recorded in `ffi_exports.json`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FfiAmbientObligation {
    pub id: &'static str,
    pub status: &'static str,
    pub statement: &'static str,
}

/// Top-level `ffi_exports.json` manifest emitted alongside `capture.json` and
/// `Captured.lean` whenever at least one foreign-ABI definition is captured.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FfiExportsManifest {
    pub schema_version: u32,
    pub target: String,
    pub pointer_bits: u64,
    pub c_char_signed: bool,
    pub ambient_obligations: Vec<FfiAmbientObligation>,
    pub exports: Vec<FfiExportEntry>,
    pub records: Vec<FfiRecordLayout>,
    pub enums: Vec<FfiEnumLayout>,
}

/// How an exported symbol name was bound by `rustc`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SymbolBindingKind {
    ExportName,
    NoMangle,
    Mangled,
}

/// Calling-convention metadata for one exported definition.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FfiExportAbi {
    pub kind: &'static str,
    pub unwind: bool,
    pub c_variadic: bool,
}

/// One admitted foreign-ABI export entry.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FfiExportEntry {
    pub rust_identity: String,
    pub symbol: String,
    pub symbol_binding: SymbolBindingKind,
    pub is_unsafe: bool,
    pub abi: FfiExportAbi,
    pub params: Vec<FfiParamEntry>,
    pub ret: FfiReturnEntry,
    pub signature_sha256: String,
}

/// Validity classification for a foreign-ABI parameter.
///
/// Both classes carry Rust validity obligations: `BaselineInitialized` types
/// (integers, raw pointers, `Option<extern "C" fn>`, and `#[repr(C)]`
/// aggregates of these) still require all non-padding bytes to be initialized
/// (in contrast to `MaybeUninit<T>`), while `ExtraValidity` types additionally
/// impose bit-pattern, alignment, non-null, or aliasing requirements.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ParamValidityClass {
    BaselineInitialized,
    ExtraValidity,
}

/// One parameter of an exported definition.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FfiParamEntry {
    pub index: usize,
    pub name: String,
    pub ty: FfiType,
    pub pass_mode: FfiPassMode,
    pub validity_class: ParamValidityClass,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extra_validity_reasons: Vec<String>,
}

/// Return value metadata of an exported definition.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FfiReturnEntry {
    pub ty: FfiType,
    pub pass_mode: FfiPassMode,
}

/// Target psABI pass mode reported by `rustc`'s `fn_abi_of_instance`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "mode", rename_all = "snake_case")]
pub enum FfiPassMode {
    Ignore,
    Direct {
        #[serde(skip_serializing_if = "Option::is_none")]
        ext: Option<&'static str>,
    },
    Pair,
    Cast {
        pad_i32: bool,
    },
    Indirect {
        on_stack: bool,
    },
}

/// Structural Rust type description for export ABI manifests, preserving HIR
/// source-level C type alias paths (such as `core::ffi::c_char` and
/// `core::ffi::c_long`) erased in MIR.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum FfiType {
    Void {
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Bool {
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Char {
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Int {
        bits: u64,
        signed: bool,
        #[serde(skip_serializing_if = "Option::is_none")]
        c_alias: Option<String>,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Float {
        bits: u64,
        #[serde(skip_serializing_if = "Option::is_none")]
        c_alias: Option<String>,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Ptr {
        pointee: Box<FfiType>,
        is_const: bool,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Ref {
        pointee: Box<FfiType>,
        is_mut: bool,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    NonNull {
        pointee: Box<FfiType>,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Box {
        pointee: Box<FfiType>,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Vec {
        elem: Box<FfiType>,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    FnPtr {
        abi: String,
        is_unsafe: bool,
        optional: bool,
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        c_variadic: bool,
        params: Vec<FfiType>,
        ret: Box<FfiType>,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Array {
        elem: Box<FfiType>,
        len: u64,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Slice {
        elem: Box<FfiType>,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Str {
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Tuple {
        elems: Vec<FfiType>,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Record {
        rust_name: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Enum {
        rust_name: String,
        is_fieldless: bool,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Option {
        inner: Box<FfiType>,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Opaque {
        description: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
}

/// Representation attributes extracted from `AdtDef::repr()`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FfiReprFlags {
    pub c: bool,
    pub transparent: bool,
    pub packed: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub align_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pack_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub int_repr: Option<String>,
}

/// One field layout of a `#[repr(..)]` struct or union.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FfiFieldLayout {
    pub name: String,
    pub offset_bytes: u64,
    pub size_bytes: u64,
    pub align_bytes: u64,
    pub ty: FfiType,
}

/// Layout and representation metadata for a struct or union appearing by-value
/// or behind a pointer in an export signature.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FfiRecordLayout {
    pub rust_name: String,
    pub is_union: bool,
    pub repr: FfiReprFlags,
    pub size_bytes: u64,
    pub align_bytes: u64,
    pub fields: Vec<FfiFieldLayout>,
    #[serde(skip)]
    pub has_restricted_validity: bool,
}

/// One enum variant discriminant entry (plus payload field layouts, when any).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FfiEnumVariant {
    pub name: String,
    pub value_str: String,
    pub raw_bits_hex: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fields: Vec<FfiFieldLayout>,
}

/// Concrete in-memory discriminant tag representation extracted directly from
/// `rustc`'s `layout_of` (`Variants::{Empty, Single, Multiple}`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum FfiEnumTagEncoding {
    /// Zero-variant uninhabited enum (`Variants::Empty`, e.g. `Infallible`).
    Empty,
    /// Single inhabited variant (`Variants::Single { index }`).
    Single {
        inhabited_variant: usize,
    },
    /// Explicit runtime tag stored at `tag_offset_bytes`
    /// (`TagEncoding::Direct`).
    Direct {
        tag_offset_bytes: u64,
        tag_bits: u64,
        tag_signed: bool,
    },
    /// Niche-encoded runtime tag stored at `tag_offset_bytes`
    /// (`TagEncoding::Niche`): `untagged_variant` stores its payload directly,
    /// while variants `niche_variants_start..=niche_variants_end` occupy values
    /// starting at `niche_start` modulo `2^tag_bits`.
    Niche {
        tag_offset_bytes: u64,
        tag_bits: u64,
        tag_signed: bool,
        untagged_variant: usize,
        niche_variants_start: usize,
        niche_variants_end: usize,
        niche_start: String,
    },
}

/// Layout, representation, tag encoding, declared discriminant set, and variant
/// payload layouts for an enum appearing by-value or behind a pointer in an
/// export signature.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FfiEnumLayout {
    pub rust_name: String,
    pub is_fieldless: bool,
    pub repr: FfiReprFlags,
    pub size_bytes: u64,
    pub align_bytes: u64,
    pub discr_bits: u64,
    pub discr_signed: bool,
    pub tag_encoding: FfiEnumTagEncoding,
    pub discriminants: Vec<FfiEnumVariant>,
}

/// Per-body extracted export record plus all referenced aggregate layouts,
/// prior to final `signature_sha256` hashing in [`assemble_manifest`].
#[derive(Clone, Debug)]
pub(crate) struct ExtractedFfiExport {
    pub(crate) rust_identity: String,
    pub(crate) symbol: String,
    pub(crate) symbol_binding: SymbolBindingKind,
    pub(crate) is_unsafe: bool,
    pub(crate) abi: FfiExportAbi,
    pub(crate) params: Vec<FfiParamEntry>,
    pub(crate) ret: FfiReturnEntry,
    pub(crate) records: BTreeMap<String, FfiRecordLayout>,
    pub(crate) enums: BTreeMap<String, FfiEnumLayout>,
    pub(crate) record_identity_keys: BTreeMap<String, String>,
    pub(crate) enum_identity_keys: BTreeMap<String, String>,
}

/// Reserved exact symbol names (best-effort defense-in-depth subset of
/// compiler-builtins, C runtime/startup, and POSIX/libc primitives called by
/// compiler-generated code or `std`) that a verified export must not interpose.
/// Emitted `ffi_exports.json` manifests additionally record the residual
/// `ambient.symbol_binding` obligation in `ambient_obligations` (see
/// `docs/trust-model.md`).
/// Combined with the C11 §7.1.3 reserved-identifier prefix rule (`__` and
/// `_[A-Z]`) and the `rust_` runtime prefix, this guard complements the
/// residual `ambient.symbol_binding` non-interposition clause.
const RESERVED_EXPORT_SYMBOL_NAMES: &[&str] = &[
    "memcpy",
    "memmove",
    "memset",
    "memcmp",
    "bcmp",
    "memchr",
    "strlen",
    "strnlen",
    "strcmp",
    "strncmp",
    "strcpy",
    "strncpy",
    "malloc",
    "calloc",
    "realloc",
    "free",
    "posix_memalign",
    "aligned_alloc",
    "abort",
    "exit",
    "_exit",
    "atexit",
    "main",
    "_start",
    "_init",
    "_fini",
    "mmap",
    "munmap",
    "mprotect",
    "brk",
    "sbrk",
    "write",
    "read",
    "open",
    "close",
    "syscall",
    "dl_iterate_phdr",
    "getauxval",
    "sigaltstack",
    "getenv",
    "pthread_create",
    "pthread_exit",
    "pthread_mutex_lock",
    "pthread_mutex_unlock",
    "pthread_key_create",
    "pthread_getspecific",
    "pthread_setspecific",
    "signal",
    "sigaction",
    "raise",
    "kill",
    "longjmp",
    "setjmp",
    "siglongjmp",
    "sigsetjmp",
    "fmod",
    "fmodf",
    "floor",
    "floorf",
    "ceil",
    "ceilf",
    "trunc",
    "truncf",
    "round",
    "roundf",
    "sqrt",
    "sqrtf",
    "fma",
    "fmaf",
    "exp",
    "expf",
    "log",
    "logf",
    "pow",
    "powf",
    "memrchr",
    "getrandom",
    "sysconf",
];

/// Fail closed on invalid or reserved `#[no_mangle]` / `#[export_name]`
/// foreign-ABI export symbol names.
///
/// Requires a plain ASCII C identifier (`^[A-Za-z_][A-Za-z0-9_]*$`, rejecting
/// ELF symbol-versioning `@`/`@@` suffixes, `.`, and non-ASCII bytes), rejects
/// every C11 §7.1.3 implementation-reserved identifier (`__*` and `_[A-Z]*`,
/// covering compiler-builtins, `__atomic_*`, `__sync_*`, `__rust_*`,
/// `_Unwind_*`, and `_Z`/`_R` mangled namespaces) plus `rust_*`, and rejects
/// the exact compiler-builtin/startup/libc subset in
/// [`RESERVED_EXPORT_SYMBOL_NAMES`]. This check is defense-in-depth behind the
/// residual `ambient.symbol_binding` non-interposition obligation emitted in
/// `FfiExportsManifest.ambient_obligations` and documented in
/// `docs/trust-model.md`.
pub(crate) fn check_foreign_export_symbol_name(name: &str) -> Result<(), String> {
    let bytes = name.as_bytes();
    let is_c_ident = !bytes.is_empty()
        && (bytes[0].is_ascii_alphabetic() || bytes[0] == b'_')
        && bytes[1..].iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_');
    if !is_c_ident {
        return Err(format!(
            "exported symbol name `{name}` is invalid: foreign exports must use a plain ASCII C \
             identifier (`[A-Za-z_][A-Za-z0-9_]*`, no `@`/versioning or special characters)"
        ));
    }
    let is_c_reserved_prefix = bytes.starts_with(b"__")
        || (bytes[0] == b'_' && bytes.get(1).is_some_and(u8::is_ascii_uppercase));
    if is_c_reserved_prefix
        || name.starts_with("rust_")
        || RESERVED_EXPORT_SYMBOL_NAMES.contains(&name)
    {
        return Err(format!(
            "exported symbol name `{name}` is reserved: defining implementation-reserved (`__` / \
             `_[A-Z]`), `rust_*`, or compiler-builtin/startup/libc symbols would interpose calls \
             from verified bodies"
        ));
    }
    Ok(())
}

/// Extract the [`ExtractedFfiExport`] metadata for one admitted foreign-ABI
/// function definition using the active verifying `TyCtxt`.
pub(crate) fn extract_export<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    instance_opt: Option<ty::Instance<'tcx>>,
    signature: ty::FnSig<'tcx>,
    rust_identity: &str,
    abi: ir::AbiKind,
    typing_env: TypingEnv<'tcx>,
) -> Result<ExtractedFfiExport, String> {
    let instance = match instance_opt {
        Some(inst) => inst,
        None => ty::Instance::mono(tcx, def.to_def_id()),
    };

    let codegen_attrs = tcx.codegen_fn_attrs(def.to_def_id());
    let is_generic_mono = instance_opt.is_some() && !instance.args.is_empty();
    let (symbol, symbol_binding) = if let Some(sym) = codegen_attrs.symbol_name {
        if is_generic_mono {
            return Err(format!(
                "#[export_name = `{sym}`] on generic foreign-ABI instantiation `{rust_identity}` \
                 is unsupported: distinct instantiations would collide on one link symbol"
            ));
        }
        check_foreign_export_symbol_name(sym.as_str())?;
        (sym.as_str().to_owned(), SymbolBindingKind::ExportName)
    } else if codegen_attrs.flags.contains(CodegenFnAttrFlags::NO_MANGLE) {
        if is_generic_mono {
            return Err(format!(
                "#[no_mangle] on generic foreign-ABI instantiation `{rust_identity}` is \
                 unsupported: distinct instantiations would collide on one link symbol"
            ));
        }
        let name = tcx.item_name(def.to_def_id());
        check_foreign_export_symbol_name(name.as_str())?;
        (name.as_str().to_owned(), SymbolBindingKind::NoMangle)
    } else {
        (tcx.symbol_name(instance).name.to_owned(), SymbolBindingKind::Mangled)
    };

    let (abi_kind_str, unwind) = match abi {
        ir::AbiKind::C { unwind } => ("c", unwind),
        ir::AbiKind::System { unwind } => ("system", unwind),
        ir::AbiKind::Rust => {
            return Err("internal error: extract_export called on Rust-ABI body".into());
        }
    };
    let abi_info = FfiExportAbi { kind: abi_kind_str, unwind, c_variadic: signature.c_variadic() };

    // Query rustc's own target psABI classification for this instance.
    let fn_abi =
        tcx.fn_abi_of_instance(typing_env.as_query_input((instance, ty::List::empty()))).map_err(
            |err| format!("failed to compute fn_abi_of_instance for `{rust_identity}`: {err:?}"),
        )?;

    // Extract HIR parameter names and syntactic HIR types so C alias paths
    // (`core::ffi::c_char`, `c_long`, ...) survive MIR type alias erasure.
    let hir_node = tcx.hir_node_by_def_id(def);
    let hir_fn_decl = hir_node.fn_decl();
    let hir_param_names = extract_hir_param_names(tcx, def);

    let mut collector = LayoutCollector {
        tcx,
        typing_env,
        records: BTreeMap::new(),
        enums: BTreeMap::new(),
        record_tys: BTreeMap::new(),
        enum_tys: BTreeMap::new(),
        depth: 0,
    };

    // Normalize erased signature types for layout queries.
    if fn_abi.args.len() != signature.inputs().len() {
        return Err(format!(
            "fn_abi_of_instance arg count ({}) disagrees with MIR signature inputs ({}) for `{rust_identity}`",
            fn_abi.args.len(),
            signature.inputs().len()
        ));
    }
    let param_names = synthesize_param_names(&hir_param_names, signature.inputs().len());
    let mut params = Vec::with_capacity(signature.inputs().len());
    for (idx, &param_ty) in signature.inputs().iter().enumerate() {
        let param_ty = tcx.erase_and_anonymize_regions(param_ty);
        let hir_ty = hir_fn_decl.and_then(|decl| decl.inputs.get(idx));
        let ffi_ty = collector.lower_ty(param_ty, hir_ty)?;
        let pass_mode = classify_pass_mode(&fn_abi.args[idx]);
        let name = param_names[idx].clone();
        let mut reasons = Vec::new();
        let mut reason_collector = ValidityReasonCollector {
            records: &collector.records,
            enums: &collector.enums,
            visiting: BTreeSet::new(),
            memo: BTreeMap::new(),
            enum_visiting: BTreeSet::new(),
            enum_memo: BTreeMap::new(),
        };
        reason_collector.collect(&ffi_ty, &mut reasons);
        // Always run the layout-level restricted-range / niche check on the
        // parameter itself as a fail-closed safety net for non-Record shapes
        // (while Record/Ref/Box/Option<&...> subtrees also inspect each
        // nested record's `has_restricted_validity`).
        if layout_has_restricted_validity(tcx, typing_env, param_ty)? && reasons.is_empty() {
            reasons.push(
                "parameter layout carries a restricted scalar valid range or niche (not all \
                 initialized bit patterns are valid)"
                    .into(),
            );
        }
        let validity_class = if reasons.is_empty() {
            ParamValidityClass::BaselineInitialized
        } else {
            ParamValidityClass::ExtraValidity
        };
        params.push(FfiParamEntry {
            index: idx,
            name,
            ty: ffi_ty,
            pass_mode,
            validity_class,
            extra_validity_reasons: reasons,
        });
    }

    let ret_ty = tcx.erase_and_anonymize_regions(signature.output());
    let ret_hir_ty = hir_fn_decl.and_then(|decl| match decl.output {
        hir::FnRetTy::Return(ty) => Some(ty),
        hir::FnRetTy::DefaultReturn(_) => None,
    });
    let ret_ffi_ty = collector.lower_ty(ret_ty, ret_hir_ty)?;
    let ret = FfiReturnEntry { ty: ret_ffi_ty, pass_mode: classify_pass_mode(&fn_abi.ret) };

    let record_identity_keys = collector
        .record_tys
        .into_iter()
        .map(|(k, ty)| Ok((k, canonical_ty_identity_key(tcx, ty)?)))
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    let enum_identity_keys = collector
        .enum_tys
        .into_iter()
        .map(|(k, ty)| Ok((k, canonical_ty_identity_key(tcx, ty)?)))
        .collect::<Result<BTreeMap<_, _>, String>>()?;

    Ok(ExtractedFfiExport {
        rust_identity: rust_identity.to_owned(),
        symbol,
        symbol_binding,
        is_unsafe: signature.safety().is_unsafe(),
        abi: abi_info,
        params,
        ret,
        records: collector.records,
        enums: collector.enums,
        record_identity_keys,
        enum_identity_keys,
    })
}

/// Query `core::ffi::c_char` directly in the authenticated sysroot `core` crate
/// so `c_char_signed` matches the active target without triple heuristics and
/// cannot be spoofed or ICE when an untrusted crate compiles with
/// `--crate-name=core`.
fn resolve_core_c_char_signed(tcx: TyCtxt<'_>) -> Result<bool, String> {
    let core_krate = crate::extract::sysroot_core_crate(tcx).ok_or_else(|| {
        "cannot resolve `core::ffi::c_char`: sysroot `core` crate not loaded".to_owned()
    })?;
    let core_root = DefId { krate: core_krate, index: CRATE_DEF_INDEX };
    let ffi_mod = tcx
        .module_children(core_root)
        .iter()
        .find_map(|child| {
            if child.ident.as_str() == "ffi"
                && let Res::Def(DefKind::Mod, def_id) = child.res
            {
                Some(def_id)
            } else {
                None
            }
        })
        .ok_or_else(|| "cannot resolve `core::ffi` module for `c_char_signed`".to_owned())?;
    let c_char_def = tcx
        .module_children(ffi_mod)
        .iter()
        .find_map(|child| {
            if child.ident.as_str() == "c_char"
                && let Res::Def(DefKind::TyAlias, def_id) = child.res
            {
                Some(def_id)
            } else {
                None
            }
        })
        .ok_or_else(|| "cannot resolve `core::ffi::c_char` type alias".to_owned())?;
    let c_char_ty = tcx
        .try_normalize_erasing_regions(
            TypingEnv::fully_monomorphized(),
            tcx.type_of(c_char_def).instantiate_identity(),
        )
        .map_err(|_| "failed to normalize `core::ffi::c_char` type".to_owned())?;
    match c_char_ty.kind() {
        ty::Int(ty::IntTy::I8) => Ok(true),
        ty::Uint(ty::UintTy::U8) => Ok(false),
        other => Err(format!("unexpected `core::ffi::c_char` underlying type `{other:?}`")),
    }
}

/// Fixed residual ambient obligations emitted into every `ffi_exports.json`
/// manifest so downstream consumers can discover non-interposition requirements
/// directly from capture artifacts.
fn manifest_ambient_obligations() -> Vec<FfiAmbientObligation> {
    vec![FfiAmbientObligation {
        id: "ambient.symbol_binding",
        status: "residual",
        statement: "Exported symbols (`#[no_mangle]` / `#[export_name]`) must bind uniquely in \
                    the final link unit and must not collide with or interpose symbols invoked by \
                    verified code, compiler builtins, C runtime startup, or libc/std; capture's \
                    reserved-symbol denylist is defense-in-depth only.",
    }]
}

/// Assemble a deterministic [`FfiExportsManifest`] from extracted exports,
/// returning `Ok(None)` when the capture contains no foreign-ABI definitions.
pub(crate) fn assemble_manifest(
    tcx: TyCtxt<'_>,
    target: &str,
    pointer_bits: u64,
    exports: Vec<ExtractedFfiExport>,
) -> Result<Option<FfiExportsManifest>, String> {
    if exports.is_empty() {
        return Ok(None);
    }
    let c_char_signed = resolve_core_c_char_signed(tcx)?;
    let mut entries = Vec::with_capacity(exports.len());
    let mut records: BTreeMap<String, FfiRecordLayout> = BTreeMap::new();
    let mut enums: BTreeMap<String, FfiEnumLayout> = BTreeMap::new();
    let mut record_identities: BTreeMap<String, String> = BTreeMap::new();
    let mut enum_identities: BTreeMap<String, String> = BTreeMap::new();
    let mut seen_symbols = BTreeSet::new();
    for item in exports {
        if !seen_symbols.insert(item.symbol.clone()) {
            return Err(format!(
                "duplicate foreign-ABI exported symbol `{}` (e.g. `{}`)",
                item.symbol, item.rust_identity
            ));
        }
        let signature_sha256 = compute_signature_sha256(
            target,
            pointer_bits,
            c_char_signed,
            &item.rust_identity,
            &item.symbol,
            item.symbol_binding,
            item.is_unsafe,
            &item.abi,
            &item.params,
            &item.ret,
            &item.records,
            &item.enums,
        )?;
        entries.push(FfiExportEntry {
            rust_identity: item.rust_identity,
            symbol: item.symbol,
            symbol_binding: item.symbol_binding,
            is_unsafe: item.is_unsafe,
            abi: item.abi,
            params: item.params,
            ret: item.ret,
            signature_sha256,
        });
        for (k, v) in item.records {
            let id_key = item.record_identity_keys.get(&k).ok_or_else(|| {
                format!("missing FFI record identity key for `{k}`")
            })?;
            if let Some(existing_id) = record_identities.get(&k) {
                if existing_id != id_key {
                    return Err(format!(
                        "conflicting FFI record identity for printed name `{k}` across foreign \
                         exports"
                    ));
                }
            } else {
                record_identities.insert(k.clone(), id_key.clone());
            }
            if let Some(existing) = records.get(&k) {
                if existing != &v {
                    return Err(format!(
                        "inconsistent FFI record layout for `{k}` across foreign exports"
                    ));
                }
            } else {
                records.insert(k, v);
            }
        }
        for (k, v) in item.enums {
            let id_key = item.enum_identity_keys.get(&k).ok_or_else(|| {
                format!("missing FFI enum identity key for `{k}`")
            })?;
            if let Some(existing_id) = enum_identities.get(&k) {
                if existing_id != id_key {
                    return Err(format!(
                        "conflicting FFI enum identity for printed name `{k}` across foreign \
                         exports"
                    ));
                }
            } else {
                enum_identities.insert(k.clone(), id_key.clone());
            }
            if let Some(existing) = enums.get(&k) {
                if existing != &v {
                    return Err(format!(
                        "inconsistent FFI enum layout for `{k}` across foreign exports"
                    ));
                }
            } else {
                enums.insert(k, v);
            }
        }
    }
    entries.sort_by(|a, b| a.rust_identity.cmp(&b.rust_identity));
    Ok(Some(FfiExportsManifest {
        schema_version: FFI_EXPORTS_SCHEMA_VERSION,
        target: target.to_owned(),
        pointer_bits,
        c_char_signed,
        ambient_obligations: manifest_ambient_obligations(),
        exports: entries,
        records: records.into_values().collect(),
        enums: enums.into_values().collect(),
    }))
}

#[allow(clippy::too_many_arguments)]
fn compute_signature_sha256(
    target: &str,
    pointer_bits: u64,
    c_char_signed: bool,
    rust_identity: &str,
    symbol: &str,
    symbol_binding: SymbolBindingKind,
    is_unsafe: bool,
    abi: &FfiExportAbi,
    params: &[FfiParamEntry],
    ret: &FfiReturnEntry,
    records: &BTreeMap<String, FfiRecordLayout>,
    enums: &BTreeMap<String, FfiEnumLayout>,
) -> Result<String, String> {
    #[derive(Serialize)]
    struct CanonicalSig<'a> {
        target: &'a str,
        pointer_bits: u64,
        c_char_signed: bool,
        rust_identity: &'a str,
        symbol: &'a str,
        symbol_binding: SymbolBindingKind,
        is_unsafe: bool,
        abi: &'a FfiExportAbi,
        params: &'a [FfiParamEntry],
        ret: &'a FfiReturnEntry,
        records: &'a BTreeMap<String, FfiRecordLayout>,
        enums: &'a BTreeMap<String, FfiEnumLayout>,
    }
    let bytes = serde_json::to_vec(&CanonicalSig {
        target,
        pointer_bits,
        c_char_signed,
        rust_identity,
        symbol,
        symbol_binding,
        is_unsafe,
        abi,
        params,
        ret,
        records,
        enums,
    })
    .map_err(|e| format!("failed to serialize export signature for hashing: {e}"))?;
    let digest = Sha256::digest(&bytes);
    Ok(format!("{digest:x}"))
}

fn extract_hir_param_names(tcx: TyCtxt<'_>, def: LocalDefId) -> Vec<String> {
    let Some(body_id) = tcx.hir_node_by_def_id(def).body_id() else {
        return Vec::new();
    };
    let body = tcx.hir_body(body_id);
    body.params
        .iter()
        .map(|param| match param.pat.kind {
            hir::PatKind::Binding(_, _, ident, _) => ident.as_str().to_owned(),
            _ => String::new(),
        })
        .collect()
}

/// Produce unique, collision-free parameter names for `count` parameters,
/// keeping explicit HIR binding identifiers and synthesizing non-colliding
/// names for anonymous (`_`) or destructured parameters (so e.g.
/// `fn f(_: u32, arg0: u32)` never collides on `arg0`).
fn synthesize_param_names(hir_names: &[String], count: usize) -> Vec<String> {
    let mut used: BTreeSet<String> =
        hir_names.iter().take(count).filter(|s| !s.is_empty()).cloned().collect();
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        if let Some(explicit) = hir_names.get(idx).filter(|s| !s.is_empty()) {
            out.push(explicit.clone());
        } else {
            let mut candidate = format!("arg{idx}");
            let mut suffix = 1usize;
            while !used.insert(candidate.clone()) {
                candidate = format!("arg{idx}_{suffix}");
                suffix += 1;
            }
            out.push(candidate);
        }
    }
    out
}

fn classify_pass_mode<'tcx>(arg: &ArgAbi<'tcx, ty::Ty<'tcx>>) -> FfiPassMode {
    match &arg.mode {
        PassMode::Ignore => FfiPassMode::Ignore,
        PassMode::Direct(attrs) => {
            let ext = match attrs.arg_ext {
                ArgExtension::Sext => Some("sext"),
                ArgExtension::Zext => Some("zext"),
                ArgExtension::None => None,
            };
            FfiPassMode::Direct { ext }
        }
        PassMode::Pair(_, _) => FfiPassMode::Pair,
        PassMode::Cast { pad_i32, .. } => FfiPassMode::Cast { pad_i32: *pad_i32 },
        PassMode::Indirect { on_stack, .. } => FfiPassMode::Indirect { on_stack: *on_stack },
    }
}

fn canonical_def_path(tcx: TyCtxt<'_>, def_id: DefId) -> String {
    rustc_middle::ty::print::with_no_trimmed_paths!(
        rustc_middle::ty::print::with_no_visible_paths!(tcx.def_path_str(def_id))
    )
}

fn hir_source_alias(tcx: TyCtxt<'_>, hir_ty: Option<&hir::Ty<'_>>) -> Option<(DefId, String)> {
    let hir_ty = hir_ty?;
    if let hir::TyKind::Path(hir::QPath::Resolved(_, path)) = hir_ty.kind
        && let Res::Def(DefKind::TyAlias, alias_def_id) = path.res
    {
        return Some((alias_def_id, canonical_def_path(tcx, alias_def_id)));
    }
    None
}

fn is_trusted_c_alias_crate(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    if def_id.is_local() {
        return false;
    }
    if Some(def_id.krate) == crate::extract::sysroot_core_crate(tcx) {
        return true;
    }
    matches!(tcx.crate_name(def_id.krate).as_str(), "std" | "libc")
}

/// Pin canonical C type alias tags to authenticated sysroot `core` or external
/// `std`/`libc` crates (preventing local `mod core`/`mod libc` or untrusted
/// `--crate-name=core` spoofing) and verify that the resolved MIR primitive
/// matches the C alias's width and signedness.
fn canonical_c_alias_tag_for_int(
    tcx: TyCtxt<'_>,
    alias: Option<(DefId, &str)>,
    bits: u64,
    signed: bool,
) -> Option<String> {
    let (def_id, path) = alias?;
    if !is_trusted_c_alias_crate(tcx, def_id) {
        return None;
    }
    let leaf = path.rsplit("::").next()?;
    let ptr_bits = tcx.data_layout.pointer_size().bits();
    let expected_matches = match leaf {
        "c_char" => bits == 8,
        "c_schar" => bits == 8 && signed,
        "c_uchar" => bits == 8 && !signed,
        "c_short" => bits == 16 && signed,
        "c_ushort" => bits == 16 && !signed,
        "c_int" => bits == 32 && signed,
        "c_uint" => bits == 32 && !signed,
        "c_long" => (bits == 32 || bits == 64) && signed,
        "c_ulong" => (bits == 32 || bits == 64) && !signed,
        "c_longlong" => bits == 64 && signed,
        "c_ulonglong" => bits == 64 && !signed,
        "size_t" | "uintptr_t" => bits == ptr_bits && !signed,
        "ssize_t" | "ptrdiff_t" | "intptr_t" => bits == ptr_bits && signed,
        _ => false,
    };
    if expected_matches { Some(leaf.to_owned()) } else { None }
}

fn canonical_c_alias_tag_for_float(
    tcx: TyCtxt<'_>,
    alias: Option<(DefId, &str)>,
    bits: u64,
) -> Option<String> {
    let (def_id, path) = alias?;
    if !is_trusted_c_alias_crate(tcx, def_id) {
        return None;
    }
    let leaf = path.rsplit("::").next()?;
    let expected_matches = match leaf {
        "c_float" => bits == 32,
        "c_double" => bits == 64,
        _ => false,
    };
    if expected_matches { Some(leaf.to_owned()) } else { None }
}

fn repr_flags_from_adt(adt: ty::AdtDef<'_>) -> FfiReprFlags {
    let repr = adt.repr();
    let int_repr = repr.int.map(|int_ty| match int_ty {
        IntegerType::Pointer(true) => "isize".to_owned(),
        IntegerType::Pointer(false) => "usize".to_owned(),
        IntegerType::Fixed(Integer::I8, true) => "i8".to_owned(),
        IntegerType::Fixed(Integer::I8, false) => "u8".to_owned(),
        IntegerType::Fixed(Integer::I16, true) => "i16".to_owned(),
        IntegerType::Fixed(Integer::I16, false) => "u16".to_owned(),
        IntegerType::Fixed(Integer::I32, true) => "i32".to_owned(),
        IntegerType::Fixed(Integer::I32, false) => "u32".to_owned(),
        IntegerType::Fixed(Integer::I64, true) => "i64".to_owned(),
        IntegerType::Fixed(Integer::I64, false) => "u64".to_owned(),
        IntegerType::Fixed(Integer::I128, true) => "i128".to_owned(),
        IntegerType::Fixed(Integer::I128, false) => "u128".to_owned(),
    });
    FfiReprFlags {
        c: repr.c(),
        transparent: repr.transparent(),
        packed: repr.packed(),
        align_bytes: repr.align.map(|a| a.bytes()),
        pack_bytes: repr.pack.map(|a| a.bytes()),
        int_repr,
    }
}

fn format_discriminant_value(val: u128, bits: u64, signed: bool) -> (String, String) {
    if bits == 0 {
        return ("0".to_owned(), "0x0".to_owned());
    }
    let mask = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
    let raw = val & mask;
    let hex = format!("0x{raw:x}");
    let dec = if signed {
        let shift = 128u32.saturating_sub(bits as u32);
        let signed_val = ((raw << shift) as i128) >> shift;
        signed_val.to_string()
    } else {
        raw.to_string()
    };
    (dec, hex)
}

/// Maximum type-lowering recursion depth when traversing pointees/fields in
/// `ffi_exports.json`, preventing unbounded recursion on polymorphic
/// self-referential pointer chains.
const MAX_FFI_TYPE_DEPTH: usize = 64;

/// Compute a crate-disambiguated structural identity key for a region-erased
/// `Ty<'tcx>` using `DefPathHash` for every ADT and foreign type so distinct
/// definitions sharing a printed `def_path_str_with_args` (e.g.
/// `::core::cmp::Ordering` vs local `crate::core::cmp::Ordering`) never collide
/// across exports. Fails closed on any unmodeled or unnormalized `TyKind`.
fn canonical_ty_identity_key<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw_ty: ty::Ty<'tcx>,
) -> Result<String, String> {
    let raw_ty = tcx.erase_and_anonymize_regions(raw_ty);
    match *raw_ty.kind() {
        ty::Bool | ty::Char | ty::Str | ty::Never | ty::Int(_) | ty::Uint(_) | ty::Float(_) => {
            Ok(format!("prim({raw_ty:?})"))
        }
        ty::Foreign(def_id) => Ok(format!("foreign({:?})", tcx.def_path_hash(def_id))),
        ty::Adt(def, args) => {
            let mut parts = Vec::with_capacity(args.len());
            for arg in args.iter() {
                match arg.kind() {
                    ty::GenericArgKind::Type(t) => parts.push(canonical_ty_identity_key(tcx, t)?),
                    ty::GenericArgKind::Const(c) => match c.kind() {
                        ty::ConstKind::Value(val) => parts.push(format!("const({val:?})")),
                        other => {
                            return Err(format!(
                                "unsupported unnormalized const generic argument `{other:?}` in \
                                 FFI identity key for `{raw_ty:?}`"
                            ));
                        }
                    },
                    ty::GenericArgKind::Lifetime(_) => parts.push("lt".to_owned()),
                }
            }
            Ok(format!("adt({:?},[{}])", tcx.def_path_hash(def.did()), parts.join(",")))
        }
        ty::RawPtr(t, m) => Ok(format!("ptr({m:?},{})", canonical_ty_identity_key(tcx, t)?)),
        ty::Ref(_, t, m) => Ok(format!("ref({m:?},{})", canonical_ty_identity_key(tcx, t)?)),
        ty::Array(t, len) => {
            let len_val = len.try_to_target_usize(tcx).ok_or_else(|| {
                format!("non-constant array length in FFI identity key for `{raw_ty:?}`")
            })?;
            Ok(format!("arr({},{len_val})", canonical_ty_identity_key(tcx, t)?))
        }
        ty::Slice(t) => Ok(format!("slice({})", canonical_ty_identity_key(tcx, t)?)),
        ty::Tuple(ts) => {
            let mut parts = Vec::with_capacity(ts.len());
            for t in ts.iter() {
                parts.push(canonical_ty_identity_key(tcx, t)?);
            }
            Ok(format!("tup([{}])", parts.join(",")))
        }
        ty::FnPtr(sig_tys, hdr) => {
            let sig = tcx.instantiate_bound_regions_with_erased(sig_tys.with(hdr));
            let mut ins = Vec::with_capacity(sig.inputs().len());
            for &t in sig.inputs() {
                ins.push(canonical_ty_identity_key(tcx, t)?);
            }
            Ok(format!(
                "fnptr({:?},{:?},{},[{}],{})",
                sig.abi(),
                sig.safety(),
                sig.c_variadic(),
                ins.join(","),
                canonical_ty_identity_key(tcx, sig.output())?
            ))
        }
        ref other => Err(format!(
            "unsupported type kind in FFI identity key: `{other:?}` (`{raw_ty:?}`)"
        )),
    }
}

struct LayoutCollector<'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    records: BTreeMap<String, FfiRecordLayout>,
    enums: BTreeMap<String, FfiEnumLayout>,
    record_tys: BTreeMap<String, ty::Ty<'tcx>>,
    enum_tys: BTreeMap<String, ty::Ty<'tcx>>,
    depth: usize,
}

impl<'tcx> LayoutCollector<'tcx> {
    fn lower_ty(
        &mut self,
        raw_ty: ty::Ty<'tcx>,
        hir_ty: Option<&hir::Ty<'_>>,
    ) -> Result<FfiType, String> {
        if self.depth >= MAX_FFI_TYPE_DEPTH {
            return Err(format!(
                "export FFI type nesting exceeded maximum depth ({MAX_FFI_TYPE_DEPTH}) at `{raw_ty:?}`"
            ));
        }
        self.depth += 1;
        let res = self.lower_ty_inner(raw_ty, hir_ty);
        self.depth -= 1;
        res
    }

    fn lower_ty_inner(
        &mut self,
        raw_ty: ty::Ty<'tcx>,
        hir_ty: Option<&hir::Ty<'_>>,
    ) -> Result<FfiType, String> {
        let hir_alias = hir_source_alias(self.tcx, hir_ty);
        let source_alias = hir_alias.as_ref().map(|(_, p)| p.clone());
        // If the HIR syntax is a type alias, do not try to destructure its
        // syntactic children against the expanded MIR type.
        let structural_hir = if source_alias.is_some() { None } else { hir_ty };

        match *raw_ty.kind() {
            ty::Tuple(elems) if elems.is_empty() => Ok(FfiType::Void { source_alias }),
            ty::Bool => Ok(FfiType::Bool { source_alias }),
            ty::Char => Ok(FfiType::Char { source_alias }),
            ty::Int(i) => {
                let bits = i.bit_width().unwrap_or(self.tcx.data_layout.pointer_size().bits());
                let c_alias = canonical_c_alias_tag_for_int(
                    self.tcx,
                    hir_alias.as_ref().map(|(d, p)| (*d, p.as_str())),
                    bits,
                    true,
                );
                Ok(FfiType::Int { bits, signed: true, c_alias, source_alias })
            }
            ty::Uint(u) => {
                let bits = u.bit_width().unwrap_or(self.tcx.data_layout.pointer_size().bits());
                let c_alias = canonical_c_alias_tag_for_int(
                    self.tcx,
                    hir_alias.as_ref().map(|(d, p)| (*d, p.as_str())),
                    bits,
                    false,
                );
                Ok(FfiType::Int { bits, signed: false, c_alias, source_alias })
            }
            ty::Float(f) => {
                let bits = f.bit_width();
                let c_alias = canonical_c_alias_tag_for_float(
                    self.tcx,
                    hir_alias.as_ref().map(|(d, p)| (*d, p.as_str())),
                    bits,
                );
                Ok(FfiType::Float { bits, c_alias, source_alias })
            }
            ty::RawPtr(pointee, mutbl) => {
                let child_hir = structural_hir.and_then(|h| match h.kind {
                    hir::TyKind::Ptr(mt) => Some(mt.ty),
                    _ => None,
                });
                let lowered_pointee = self.lower_ty(pointee, child_hir)?;
                Ok(FfiType::Ptr {
                    pointee: Box::new(lowered_pointee),
                    is_const: mutbl.is_not(),
                    source_alias,
                })
            }
            ty::Ref(_, pointee, mutbl) => {
                let child_hir = structural_hir.and_then(|h| match h.kind {
                    hir::TyKind::Ref(_, mt) => Some(mt.ty),
                    _ => None,
                });
                let lowered_pointee = self.lower_ty(pointee, child_hir)?;
                Ok(FfiType::Ref {
                    pointee: Box::new(lowered_pointee),
                    is_mut: mutbl.is_mut(),
                    source_alias,
                })
            }
            ty::FnPtr(sig_tys, hdr) => {
                let sig = self.tcx.instantiate_bound_regions_with_erased(sig_tys.with(hdr));
                let mut params = Vec::with_capacity(sig.inputs().len());
                for &in_ty in sig.inputs() {
                    params.push(self.lower_ty(in_ty, None)?);
                }
                let ret = self.lower_ty(sig.output(), None)?;
                Ok(FfiType::FnPtr {
                    abi: format_extern_abi(sig.abi()),
                    is_unsafe: sig.safety().is_unsafe(),
                    optional: false,
                    c_variadic: sig.c_variadic(),
                    params,
                    ret: Box::new(ret),
                    source_alias,
                })
            }
            ty::Array(elem, len) => {
                let child_hir = structural_hir.and_then(|h| match h.kind {
                    hir::TyKind::Array(elem_hir, _) => Some(elem_hir),
                    _ => None,
                });
                let len_val = len.try_to_target_usize(self.tcx).ok_or_else(|| {
                    format!("non-constant array length in export type {raw_ty:?}")
                })?;
                Ok(FfiType::Array {
                    elem: Box::new(self.lower_ty(elem, child_hir)?),
                    len: len_val,
                    source_alias,
                })
            }
            ty::Slice(elem) => {
                let child_hir = structural_hir.and_then(|h| match h.kind {
                    hir::TyKind::Slice(elem_hir) => Some(elem_hir),
                    _ => None,
                });
                Ok(FfiType::Slice {
                    elem: Box::new(self.lower_ty(elem, child_hir)?),
                    source_alias,
                })
            }
            ty::Str => Ok(FfiType::Str { source_alias }),
            ty::Tuple(elems) => {
                let hir_elems = structural_hir.and_then(|h| match h.kind {
                    hir::TyKind::Tup(list) => Some(list),
                    _ => None,
                });
                let mut lowered = Vec::with_capacity(elems.len());
                for (i, elem) in elems.iter().enumerate() {
                    let h = hir_elems.and_then(|list| list.get(i));
                    lowered.push(self.lower_ty(elem, h)?);
                }
                Ok(FfiType::Tuple { elems: lowered, source_alias })
            }
            ty::Adt(adt_def, args) => {
                let path = canonical_def_path(self.tcx, adt_def.did());
                let is_core = !adt_def.did().is_local()
                    && Some(adt_def.did().krate) == crate::extract::sysroot_core_crate(self.tcx);
                let is_alloc = !adt_def.did().is_local()
                    && self.tcx.crate_name(adt_def.did().krate).as_str() == "alloc";
                if is_core && path == "core::ffi::c_void" {
                    return Ok(FfiType::Void { source_alias: source_alias.or_else(|| Some(path)) });
                }
                if is_core
                    && path == "core::ptr::non_null::NonNull"
                    && let Some(inner) = args.types().next()
                {
                    return Ok(FfiType::NonNull {
                        pointee: Box::new(self.lower_ty(inner, None)?),
                        source_alias,
                    });
                }
                if is_alloc
                    && path == "alloc::boxed::Box"
                    && let Some(inner) = args.types().next()
                {
                    return Ok(FfiType::Box {
                        pointee: Box::new(self.lower_ty(inner, None)?),
                        source_alias,
                    });
                }
                if is_alloc
                    && path == "alloc::vec::Vec"
                    && let Some(inner) = args.types().next()
                {
                    return Ok(FfiType::Vec {
                        elem: Box::new(self.lower_ty(inner, None)?),
                        source_alias,
                    });
                }
                if is_core
                    && path == "core::option::Option"
                    && let Some(inner) = args.types().next()
                {
                    if let ty::FnPtr(sig_tys, hdr) = *inner.kind() {
                        let sig = self.tcx.instantiate_bound_regions_with_erased(sig_tys.with(hdr));
                        let mut params = Vec::with_capacity(sig.inputs().len());
                        for &in_ty in sig.inputs() {
                            params.push(self.lower_ty(in_ty, None)?);
                        }
                        let ret = self.lower_ty(sig.output(), None)?;
                        return Ok(FfiType::FnPtr {
                            abi: format_extern_abi(sig.abi()),
                            is_unsafe: sig.safety().is_unsafe(),
                            optional: true,
                            c_variadic: sig.c_variadic(),
                            params,
                            ret: Box::new(ret),
                            source_alias,
                        });
                    }
                    return Ok(FfiType::Option {
                        inner: Box::new(self.lower_ty(inner, None)?),
                        source_alias,
                    });
                }

                let rust_name = rustc_middle::ty::print::with_no_trimmed_paths!(
                    rustc_middle::ty::print::with_no_visible_paths!(
                        self.tcx.def_path_str_with_args(adt_def.did(), args)
                    )
                );

                if adt_def.is_struct() || adt_def.is_union() {
                    self.record_adt_layout(raw_ty, adt_def, args, &rust_name)?;
                    Ok(FfiType::Record { rust_name, source_alias })
                } else if adt_def.is_enum() {
                    let is_fieldless = adt_def.variants().iter().all(|v| v.fields.is_empty());
                    self.enum_adt_layout(raw_ty, adt_def, args, &rust_name, is_fieldless)?;
                    Ok(FfiType::Enum { rust_name, is_fieldless, source_alias })
                } else {
                    Err(format!("unsupported ADT kind in foreign export signature: `{rust_name}`"))
                }
            }
            ty::Never => Ok(FfiType::Opaque { description: "!".to_owned(), source_alias }),
            ty::Foreign(def_id) => Ok(FfiType::Opaque {
                description: canonical_def_path(self.tcx, def_id),
                source_alias,
            }),
            other => Err(format!(
                "unsupported type kind in foreign export signature: `{other:?}` (`{raw_ty:?}`)"
            )),
        }
    }

    fn record_adt_layout(
        &mut self,
        raw_ty: ty::Ty<'tcx>,
        adt_def: ty::AdtDef<'tcx>,
        args: ty::GenericArgsRef<'tcx>,
        rust_name: &str,
    ) -> Result<(), String> {
        let raw_ty = self.tcx.erase_and_anonymize_regions(raw_ty);
        if let Some(&prev_ty) = self.record_tys.get(rust_name) {
            if prev_ty != raw_ty {
                return Err(format!(
                    "conflicting FFI record identity for printed name `{rust_name}` \
                     (`{prev_ty:?}` vs `{raw_ty:?}`)"
                ));
            }
            return Ok(());
        }
        self.record_tys.insert(rust_name.to_owned(), raw_ty);
        let layout = self
            .tcx
            .layout_of(self.typing_env.as_query_input(raw_ty))
            .map_err(|err| format!("failed to compute layout_of for `{rust_name}`: {err:?}"))?;
        let variant = adt_def.non_enum_variant();
        let mut fields = Vec::with_capacity(variant.fields.len());
        for (idx, field_def) in variant.fields.iter_enumerated() {
            let field_ty = self
                .tcx
                .try_normalize_erasing_regions(self.typing_env, field_def.ty(self.tcx, args))
                .map_err(|_| {
                    format!("failed to normalize field type for `{}.{}`", rust_name, field_def.name)
                })?;
            let field_layout =
                self.tcx.layout_of(self.typing_env.as_query_input(field_ty)).map_err(|err| {
                    format!(
                        "failed to compute layout_of for field `{}.{}`: {err:?}",
                        rust_name, field_def.name
                    )
                })?;
            let offset_bytes = layout.fields.offset(idx.as_usize()).bytes();
            let lowered = self.lower_ty(field_ty, None)?;
            fields.push(FfiFieldLayout {
                name: field_def.name.as_str().to_owned(),
                offset_bytes,
                size_bytes: field_layout.size.bytes(),
                align_bytes: field_layout.align.abi.bytes(),
                ty: lowered,
            });
        }
        let has_restricted_validity =
            layout_has_restricted_validity(self.tcx, self.typing_env, raw_ty)?;
        self.records.insert(
            rust_name.to_owned(),
            FfiRecordLayout {
                rust_name: rust_name.to_owned(),
                is_union: adt_def.is_union(),
                repr: repr_flags_from_adt(adt_def),
                size_bytes: layout.size.bytes(),
                align_bytes: layout.align.abi.bytes(),
                fields,
                has_restricted_validity,
            },
        );
        Ok(())
    }

    fn enum_adt_layout(
        &mut self,
        raw_ty: ty::Ty<'tcx>,
        adt_def: ty::AdtDef<'tcx>,
        args: ty::GenericArgsRef<'tcx>,
        rust_name: &str,
        is_fieldless: bool,
    ) -> Result<(), String> {
        let raw_ty = self.tcx.erase_and_anonymize_regions(raw_ty);
        if let Some(&prev_ty) = self.enum_tys.get(rust_name) {
            if prev_ty != raw_ty {
                return Err(format!(
                    "conflicting FFI enum identity for printed name `{rust_name}` \
                     (`{prev_ty:?}` vs `{raw_ty:?}`)"
                ));
            }
            return Ok(());
        }
        self.enum_tys.insert(rust_name.to_owned(), raw_ty);
        let layout = self.tcx.layout_of(self.typing_env.as_query_input(raw_ty)).map_err(|err| {
            format!("failed to compute layout_of for enum `{rust_name}`: {err:?}")
        })?;
        // Extract the exact in-memory tag representation from `layout_of`
        // without falling back to `discriminant_ty` (`isize`), so niche,
        // direct-tagged, single-variant, and uninhabited enums faithfully
        // record tag placement, width, signedness, and bit patterns (or fail
        // closed on any unrecognized layout).
        let (tag_encoding, discr_bits, discr_signed) = match &layout.variants {
            Variants::Empty => (FfiEnumTagEncoding::Empty, 0, false),
            Variants::Single { index } => {
                let inhabited_variant = index.as_usize();
                if is_fieldless && layout.size.bytes() > 0 {
                    match layout.backend_repr {
                        BackendRepr::Scalar(scalar) => match scalar.primitive() {
                            Primitive::Int(int, signed) => (
                                FfiEnumTagEncoding::Single { inhabited_variant },
                                int.size().bits(),
                                signed,
                            ),
                            other => {
                                return Err(format!(
                                    "unsupported scalar primitive {other:?} for single-variant \
                                     enum `{rust_name}`"
                                ));
                            }
                        },
                        other => {
                            return Err(format!(
                                "unsupported backend repr {other:?} for non-ZST single-variant \
                                 field-less enum `{rust_name}`"
                            ));
                        }
                    }
                } else {
                    (FfiEnumTagEncoding::Single { inhabited_variant }, 0, false)
                }
            }
            Variants::Multiple { tag, tag_encoding, tag_field, .. } => {
                let tag_offset_bytes = match &layout.fields {
                    FieldsShape::Arbitrary { offsets, .. } => offsets
                        .get(*tag_field)
                        .ok_or_else(|| format!("missing tag field offset for enum `{rust_name}`"))?
                        .bytes(),
                    FieldsShape::Primitive => 0,
                    other => {
                        return Err(format!(
                            "unexpected enum tag field shape {other:?} for `{rust_name}`"
                        ));
                    }
                };
                let (tag_bits, tag_signed) = match tag.primitive() {
                    Primitive::Int(int, signed) => (int.size().bits(), signed),
                    Primitive::Pointer(_) => (self.tcx.data_layout.pointer_size().bits(), false),
                    other => {
                        return Err(format!(
                            "unsupported enum tag primitive {other:?} for `{rust_name}`"
                        ));
                    }
                };
                match tag_encoding {
                    TagEncoding::Direct => (
                        FfiEnumTagEncoding::Direct { tag_offset_bytes, tag_bits, tag_signed },
                        tag_bits,
                        tag_signed,
                    ),
                    TagEncoding::Niche { untagged_variant, niche_variants, niche_start } => (
                        FfiEnumTagEncoding::Niche {
                            tag_offset_bytes,
                            tag_bits,
                            tag_signed,
                            untagged_variant: untagged_variant.as_usize(),
                            niche_variants_start: niche_variants.start.as_usize(),
                            niche_variants_end: niche_variants.last.as_usize(),
                            niche_start: niche_start.to_string(),
                        },
                        tag_bits,
                        tag_signed,
                    ),
                }
            }
        };
        let (logical_bits, logical_signed) = match *raw_ty.discriminant_ty(self.tcx).kind() {
            ty::Int(i) => (i.bit_width().unwrap_or(self.tcx.data_layout.pointer_size().bits()), true),
            ty::Uint(u) => {
                (u.bit_width().unwrap_or(self.tcx.data_layout.pointer_size().bits()), false)
            }
            _ => (64, false),
        };
        let cx = rustc_middle::ty::layout::LayoutCx::new(self.tcx, self.typing_env);
        let mut discriminants = Vec::with_capacity(adt_def.variants().len());
        for (vidx, variant) in adt_def.variants().iter_enumerated() {
            let discr = adt_def.discriminant_for_variant(self.tcx, vidx);
            let vlayout = (!matches!(tag_encoding, FfiEnumTagEncoding::Empty))
                .then(|| layout.for_variant(&cx, vidx));
            let variant_uninhabited = vlayout.as_ref().is_none_or(|vl| vl.is_uninhabited());
            let (value_str, raw_bits_hex) = if variant_uninhabited {
                let (val_str, _) =
                    format_discriminant_value(discr.val, logical_bits, logical_signed);
                (val_str, "uninhabited".to_owned())
            } else {
                match &tag_encoding {
                    FfiEnumTagEncoding::Direct { .. } => {
                        format_discriminant_value(discr.val, discr_bits, discr_signed)
                    }
                    FfiEnumTagEncoding::Niche {
                        tag_bits,
                        untagged_variant,
                        niche_variants_start,
                        niche_variants_end,
                        niche_start,
                        ..
                    } => {
                        let (val_str, _) =
                            format_discriminant_value(discr.val, logical_bits, logical_signed);
                        let idx = vidx.as_usize();
                        let raw_hex = if idx == *untagged_variant {
                            "untagged".to_owned()
                        } else if idx >= *niche_variants_start && idx <= *niche_variants_end {
                            let start: u128 = niche_start.parse().map_err(|err| {
                                format!("failed to parse niche_start for `{rust_name}`: {err}")
                            })?;
                            let niche_val =
                                start.wrapping_add((idx - *niche_variants_start) as u128);
                            format_discriminant_value(niche_val, *tag_bits, false).1
                        } else {
                            return Err(format!(
                                "inhabited variant `{rust_name}::{}` outside niche range",
                                variant.name
                            ));
                        };
                        (val_str, raw_hex)
                    }
                    FfiEnumTagEncoding::Single { inhabited_variant } => {
                        let (val_str, _) =
                            format_discriminant_value(discr.val, logical_bits, logical_signed);
                        let raw_hex = if vidx.as_usize() == *inhabited_variant {
                            if discr_bits > 0 {
                                format_discriminant_value(discr.val, discr_bits, discr_signed).1
                            } else {
                                "none".to_owned()
                            }
                        } else {
                            return Err(format!(
                                "unexpected inhabited variant `{rust_name}::{}` in single-variant \
                                 enum",
                                variant.name
                            ));
                        };
                        (val_str, raw_hex)
                    }
                    FfiEnumTagEncoding::Empty => {
                        return Err(format!(
                            "unexpected inhabited variant `{rust_name}::{}` in empty enum",
                            variant.name
                        ));
                    }
                }
            };
            let mut fields = Vec::with_capacity(variant.fields.len());
            if !variant.fields.is_empty()
                && let Some(vlayout) = vlayout.as_ref()
            {
                for (fidx, field_def) in variant.fields.iter_enumerated() {
                    let field_ty = self
                        .tcx
                        .try_normalize_erasing_regions(
                            self.typing_env,
                            field_def.ty(self.tcx, args),
                        )
                        .map_err(|_| {
                            format!(
                                "failed to normalize field type for `{rust_name}::{}::{}`",
                                variant.name, field_def.name
                            )
                        })?;
                    let field_layout = self
                        .tcx
                        .layout_of(self.typing_env.as_query_input(field_ty))
                        .map_err(|err| {
                            format!(
                                "failed to compute layout_of for field `{rust_name}::{}::{}`: \
                                 {err:?}",
                                variant.name, field_def.name
                            )
                        })?;
                    let offset_bytes = match &vlayout.fields {
                        FieldsShape::Arbitrary { offsets, .. } => offsets
                            .get(fidx)
                            .ok_or_else(|| {
                                format!(
                                    "missing field offset for `{rust_name}::{}::{}`",
                                    variant.name, field_def.name
                                )
                            })?
                            .bytes(),
                        FieldsShape::Union(_) => 0,
                        FieldsShape::Primitive if variant.fields.len() == 1 => 0,
                        other => {
                            return Err(format!(
                                "unexpected enum variant field shape {other:?} for \
                                 `{rust_name}::{}`",
                                variant.name
                            ));
                        }
                    };
                    let lowered = self.lower_ty(field_ty, None)?;
                    fields.push(FfiFieldLayout {
                        name: field_def.name.as_str().to_owned(),
                        offset_bytes,
                        size_bytes: field_layout.size.bytes(),
                        align_bytes: field_layout.align.abi.bytes(),
                        ty: lowered,
                    });
                }
            }
            discriminants.push(FfiEnumVariant {
                name: variant.name.as_str().to_owned(),
                value_str,
                raw_bits_hex,
                fields,
            });
        }
        self.enums.insert(
            rust_name.to_owned(),
            FfiEnumLayout {
                rust_name: rust_name.to_owned(),
                is_fieldless,
                repr: repr_flags_from_adt(adt_def),
                size_bytes: layout.size.bytes(),
                align_bytes: layout.align.abi.bytes(),
                discr_bits,
                discr_signed,
                tag_encoding,
                discriminants,
            },
        );
        Ok(())
    }
}

fn format_extern_abi(abi: ExternAbi) -> String {
    match abi {
        ExternAbi::Rust => "Rust".to_owned(),
        ExternAbi::C { unwind: false } => "C".to_owned(),
        ExternAbi::C { unwind: true } => "C-unwind".to_owned(),
        ExternAbi::System { unwind: false } => "system".to_owned(),
        ExternAbi::System { unwind: true } => "system-unwind".to_owned(),
        other => format!("{other:?}"),
    }
}

/// Fail-closed layout validity check: returns `true` whenever `rustc`'s
/// `layout_of` reports a restricted scalar valid range (e.g. `NonZero*`,
/// `#[rustc_layout_scalar_valid_range_*]`, or `#[repr(transparent)]` wrappers
/// around them) or a non-empty niche (`largest_niche.is_some()`), ensuring
/// extra validity obligations never fail open as `baseline_initialized`.
fn layout_has_restricted_validity<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    ty: ty::Ty<'tcx>,
) -> Result<bool, String> {
    let layout = tcx
        .layout_of(typing_env.as_query_input(ty))
        .map_err(|err| format!("failed to compute layout_of for `{ty:?}`: {err:?}"))?;
    if layout.largest_niche.is_some() {
        return Ok(true);
    }
    match layout.backend_repr {
        BackendRepr::Scalar(scalar) => Ok(!scalar.is_always_valid(&tcx)),
        BackendRepr::ScalarPair(a, b) => Ok(!a.is_always_valid(&tcx) || !b.is_always_valid(&tcx)),
        BackendRepr::SimdVector { element, .. } => Ok(!element.is_always_valid(&tcx)),
        BackendRepr::SimdScalableVector { element, .. } => Ok(!element.is_always_valid(&tcx)),
        BackendRepr::Memory { .. } => Ok(false),
    }
}

/// Memoized collector for extra-validity obligations beyond Rust's baseline
/// byte-initialization requirement for a parameter type.
///
/// Extra-validity-bearing types: `bool`, field-less enums, `char`,
/// `&T`/`&mut T`, `NonNull<T>`, non-optional function pointers, `Box<T>`,
/// `Opaque`/unmodeled types, `str`, niche/range-restricted layouts (caught via
/// `layout_has_restricted_validity`), and by-value
/// aggregates/arrays/tuples/slices containing any of these. Raw pointers
/// (`*const T`/`*mut T`), integers, `Option<extern "C" fn>`,
/// `Option<NonNull<T>>`, and aggregates of baseline-initialized fields emit no
/// extra-validity reasons here, while still carrying the baseline
/// byte-initialization validity requirement (in contrast to `MaybeUninit<T>`).
///
/// Per-record analysis is memoized across acyclic subgraphs (so deep diamond
/// record DAGs execute in linear time) while active cycles skip caching so
/// recursive self-references stay exact, and emitted reasons are deduplicated.
struct ValidityReasonCollector<'a> {
    records: &'a BTreeMap<String, FfiRecordLayout>,
    enums: &'a BTreeMap<String, FfiEnumLayout>,
    visiting: BTreeSet<String>,
    memo: BTreeMap<String, Vec<String>>,
    enum_visiting: BTreeSet<String>,
    enum_memo: BTreeMap<String, Vec<String>>,
}

impl ValidityReasonCollector<'_> {
    fn push_unique(reasons: &mut Vec<String>, msg: String) {
        if !reasons.contains(&msg) {
            reasons.push(msg);
        }
    }

    fn collect(&mut self, ty: &FfiType, reasons: &mut Vec<String>) -> bool {
        let mut hit_cycle = false;
        match ty {
            FfiType::Bool { .. } => {
                Self::push_unique(
                    reasons,
                    "`bool` requires bit pattern in {0, 1} (absent type punning)".into(),
                );
            }
            FfiType::Char { .. } => {
                Self::push_unique(
                    reasons,
                    "`char` requires a valid Unicode scalar value (0x0..=0xD7FF or \
                     0xE000..=0x10FFFF)"
                        .into(),
                );
            }
            FfiType::Enum { rust_name, is_fieldless, .. } => {
                if let Some(cached) = self.enum_memo.get(rust_name) {
                    for msg in cached.clone() {
                        Self::push_unique(reasons, msg);
                    }
                    return false;
                }
                if !self.enum_visiting.insert(rust_name.clone()) {
                    return true;
                }
                let mut local_reasons = Vec::new();
                let mut sub_cycle = false;
                if let Some(en) = self.enums.get(rust_name) {
                    let msg = if *is_fieldless {
                        let vals: Vec<&str> =
                            en.discriminants.iter().map(|v| v.value_str.as_str()).collect();
                        format!(
                            "field-less enum `{rust_name}` requires discriminant in {{{}}}",
                            vals.join(", ")
                        )
                    } else {
                        format!(
                            "enum `{rust_name}` requires a valid discriminant tag and active \
                             variant payload"
                        )
                    };
                    Self::push_unique(&mut local_reasons, msg);
                    if !*is_fieldless {
                        for variant in &en.discriminants {
                            for field in &variant.fields {
                                sub_cycle |= self.collect(&field.ty, &mut local_reasons);
                            }
                        }
                    }
                } else {
                    let msg = if *is_fieldless {
                        format!(
                            "field-less enum `{rust_name}` requires discriminant in {{<declared \
                             discriminants>}}"
                        )
                    } else {
                        format!(
                            "enum `{rust_name}` layout is missing from manifest (extra validity \
                             assumed fail-closed)"
                        )
                    };
                    Self::push_unique(&mut local_reasons, msg);
                }
                self.enum_visiting.remove(rust_name);
                if !sub_cycle {
                    self.enum_memo.insert(rust_name.clone(), local_reasons.clone());
                }
                for msg in local_reasons {
                    Self::push_unique(reasons, msg);
                }
                hit_cycle |= sub_cycle;
            }
            FfiType::Ref { pointee, is_mut, .. } => {
                let msg = if *is_mut {
                    "`&mut T` requires non-null, properly aligned, dereferenceable, initialized, \
                     and exclusively aliased (disjoint) pointee"
                        .into()
                } else {
                    "`&T` requires non-null, properly aligned, dereferenceable, initialized, \
                     and immutable pointee for the duration of the call"
                        .into()
                };
                Self::push_unique(reasons, msg);
                hit_cycle |= self.collect(pointee, reasons);
            }
            FfiType::NonNull { .. } => {
                Self::push_unique(reasons, "`NonNull<T>` requires a non-null pointer value".into());
            }
            FfiType::Box { pointee, .. } => {
                Self::push_unique(
                    reasons,
                    "`Box<T>` requires a non-null, properly aligned, Rust-allocator-owned \
                     allocation holding a valid `T`"
                        .into(),
                );
                hit_cycle |= self.collect(pointee, reasons);
            }
            FfiType::Vec { elem, .. } => {
                Self::push_unique(
                    reasons,
                    "`Vec<T>` requires a valid Rust-allocator-owned buffer (`len <= cap`, \
                     properly aligned non-null pointer) holding `len` valid `T` elements"
                        .into(),
                );
                hit_cycle |= self.collect(elem, reasons);
            }
            FfiType::FnPtr { optional, .. } => {
                if !*optional {
                    Self::push_unique(
                        reasons,
                        "non-optional function pointer requires a non-null function address".into(),
                    );
                }
            }
            FfiType::Array { elem, .. } | FfiType::Slice { elem, .. } => {
                hit_cycle |= self.collect(elem, reasons);
            }
            FfiType::Tuple { elems, .. } => {
                for elem in elems {
                    hit_cycle |= self.collect(elem, reasons);
                }
            }
            FfiType::Record { rust_name, .. } => {
                if let Some(cached) = self.memo.get(rust_name) {
                    for msg in cached.clone() {
                        Self::push_unique(reasons, msg);
                    }
                    return false;
                }
                if !self.visiting.insert(rust_name.clone()) {
                    return true;
                }
                let mut local_reasons = Vec::new();
                let mut sub_cycle = false;
                if let Some(rec) = self.records.get(rust_name) {
                    if !rec.is_union {
                        for field in &rec.fields {
                            sub_cycle |= self.collect(&field.ty, &mut local_reasons);
                        }
                    }
                    if rec.has_restricted_validity && local_reasons.is_empty() {
                        Self::push_unique(
                            &mut local_reasons,
                            format!(
                                "record `{rust_name}` carries a restricted scalar valid range or \
                                 niche (not all initialized bit patterns are valid)"
                            ),
                        );
                    }
                } else {
                    // Fail closed if a lowered record is unexpectedly absent
                    // from the layout map rather than treating it as
                    // validity-free.
                    Self::push_unique(
                        &mut local_reasons,
                        format!(
                            "record `{rust_name}` layout is missing from manifest \
                             (extra validity assumed fail-closed)"
                        ),
                    );
                }
                self.visiting.remove(rust_name);
                if !sub_cycle {
                    self.memo.insert(rust_name.clone(), local_reasons.clone());
                }
                for msg in local_reasons {
                    Self::push_unique(reasons, msg);
                }
                hit_cycle |= sub_cycle;
            }
            // `Option<T>`: `Option<NonNull<T>>` (and non-nested
            // `Option<extern "C" fn>` lowered to `FnPtr { optional: true }`)
            // admit every initialized pointer bit pattern. Nested
            // `Option<Option<extern "C" fn>>` (`inner` has `optional: true`)
            // DOES carry a Rust discriminant tag and falls into `other` below.
            // `Option<&T>`, `Option<&mut T>`, and `Option<Box<T>>` allow null
            // (`None`) while imposing alignment/aliasing/ownership obligations
            // on `Some`.
            FfiType::Option { inner, .. } => match inner.as_ref() {
                FfiType::NonNull { pointee, .. }
                    if !matches!(pointee.as_ref(), FfiType::Opaque { .. }) => {}
                FfiType::FnPtr { optional: false, .. } => {}
                FfiType::Ref { pointee, is_mut, .. } => {
                    let msg = if *is_mut {
                        "`Option<&mut T>` requires either null (`None`) or a properly aligned, \
                         dereferenceable, initialized, exclusively aliased pointee (`Some`)"
                            .into()
                    } else {
                        "`Option<&T>` requires either null (`None`) or a properly aligned, \
                         dereferenceable, initialized, immutable pointee (`Some`)"
                            .into()
                    };
                    Self::push_unique(reasons, msg);
                    hit_cycle |= self.collect(pointee, reasons);
                }
                FfiType::Box { pointee, .. } => {
                    Self::push_unique(
                        reasons,
                        "`Option<Box<T>>` requires either null (`None`) or a properly aligned, \
                         Rust-allocator-owned allocation holding a valid `T` (`Some`)"
                            .into(),
                    );
                    hit_cycle |= self.collect(pointee, reasons);
                }
                other => {
                    Self::push_unique(
                        reasons,
                        "`Option<T>` requires a valid discriminant tag and, when `Some`, a valid \
                         `T`"
                        .into(),
                    );
                    hit_cycle |= self.collect(other, reasons);
                }
            },
            FfiType::Str { .. } => {
                Self::push_unique(reasons, "`str` requires valid UTF-8 encoded bytes".into());
            }
            FfiType::Opaque { description, .. } => {
                Self::push_unique(
                    reasons,
                    format!(
                        "opaque or unmodeled FFI type `{description}` carries unverified Rust \
                         validity obligations"
                    ),
                );
            }
            FfiType::Void { .. }
            | FfiType::Int { .. }
            | FfiType::Float { .. }
            | FfiType::Ptr { .. } => {}
        }
        hit_cycle
    }
}

#[cfg(test)]
fn collect_extra_validity_reasons(
    ty: &FfiType,
    records: &BTreeMap<String, FfiRecordLayout>,
    enums: &BTreeMap<String, FfiEnumLayout>,
    _visited_records: &mut BTreeSet<String>,
    reasons: &mut Vec<String>,
) {
    let mut collector = ValidityReasonCollector {
        records,
        enums,
        visiting: BTreeSet::new(),
        memo: BTreeMap::new(),
        enum_visiting: BTreeSet::new(),
        enum_memo: BTreeMap::new(),
    };
    let _ = collector.collect(ty, reasons);
}

/// Silence unused import warning when `Size` is referenced via layout methods.
const _: fn(Size) -> u64 = Size::bytes;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reserved_export_symbol_names_fail_closed() {
        for sym in [
            "",
            "bad name",
            "0leading_digit",
            "memcpy@@GLIBC_2.14",
            "malloc@GLIBC_2.2.5",
            "foo.bar",
            "memcpy",
            "memmove",
            "memset",
            "memchr",
            "dl_iterate_phdr",
            "__rust_alloc",
            "__rdl_alloc",
            "__rg_alloc",
            "__atomic_load_8",
            "__sync_fetch_and_add_4",
            "__probestack",
            "__eqsf2",
            "__tls_get_addr",
            "rust_begin_unwind",
            "rust_eh_personality",
            "_Unwind_Resume",
            "_Znwm",
            "_ZdlPv",
            "_ZN4core3fooE",
            "_RNvCs123_4core3foo",
            "main",
            "_start",
            "malloc",
            "free",
        ] {
            assert!(
                check_foreign_export_symbol_name(sym).is_err(),
                "expected `{sym}` to be refused"
            );
        }
        for ok in ["color_to_pix_fmt_canary", "anneal_export_v1", "my_lib_decode"] {
            assert!(check_foreign_export_symbol_name(ok).is_ok(), "expected `{ok}` to be admitted");
        }
    }

    #[test]
    fn extra_validity_classifier_handles_options_and_opaque_fail_closed() {
        let empty_rec = BTreeMap::new();
        let empty_enum = BTreeMap::new();
        let u32_ty = FfiType::Int { bits: 32, signed: false, c_alias: None, source_alias: None };

        // `Option<NonNull<u32>>` and `Option<extern "C" fn>` are baseline.
        for baseline_ty in [
            FfiType::Option {
                inner: Box::new(FfiType::NonNull {
                    pointee: Box::new(u32_ty.clone()),
                    source_alias: None,
                }),
                source_alias: None,
            },
            FfiType::FnPtr {
                abi: "C".into(),
                is_unsafe: false,
                optional: true,
                c_variadic: false,
                params: vec![],
                ret: Box::new(FfiType::Void { source_alias: None }),
                source_alias: None,
            },
        ] {
            let mut reasons = Vec::new();
            collect_extra_validity_reasons(
                &baseline_ty,
                &empty_rec,
                &empty_enum,
                &mut BTreeSet::new(),
                &mut reasons,
            );
            assert!(reasons.is_empty(), "expected baseline, got {reasons:?}");
        }

        // `Option<&u32>` uses Option-aware wording (never "requires non-null").
        let mut opt_ref_reasons = Vec::new();
        collect_extra_validity_reasons(
            &FfiType::Option {
                inner: Box::new(FfiType::Ref {
                    pointee: Box::new(u32_ty),
                    is_mut: false,
                    source_alias: None,
                }),
                source_alias: None,
            },
            &empty_rec,
            &empty_enum,
            &mut BTreeSet::new(),
            &mut opt_ref_reasons,
        );
        assert_eq!(opt_ref_reasons.len(), 1);
        assert!(opt_ref_reasons[0].contains("either null (`None`)"));
        assert!(!opt_ref_reasons[0].contains("requires non-null"));

        // `Opaque` fails closed as `ExtraValidity`.
        let mut opaque_reasons = Vec::new();
        collect_extra_validity_reasons(
            &FfiType::Opaque { description: "!".into(), source_alias: None },
            &empty_rec,
            &empty_enum,
            &mut BTreeSet::new(),
            &mut opaque_reasons,
        );
        assert_eq!(opaque_reasons.len(), 1);
        assert!(opaque_reasons[0].contains("opaque"));
    }

    #[test]
    fn extra_validity_discloses_niche_records_inside_refs_options_and_structs() {
        let u32_ty = FfiType::Int { bits: 32, signed: false, c_alias: None, source_alias: None };
        let empty_repr = FfiReprFlags {
            c: false,
            transparent: true,
            packed: false,
            align_bytes: None,
            pack_bytes: None,
            int_repr: None,
        };
        let mut records = BTreeMap::new();
        records.insert(
            "core::num::nonzero::NonZero<u32>".into(),
            FfiRecordLayout {
                rust_name: "core::num::nonzero::NonZero<u32>".into(),
                is_union: false,
                repr: empty_repr.clone(),
                size_bytes: 4,
                align_bytes: 4,
                fields: vec![FfiFieldLayout {
                    name: "0".into(),
                    offset_bytes: 0,
                    size_bytes: 4,
                    align_bytes: 4,
                    ty: u32_ty,
                }],
                has_restricted_validity: true,
            },
        );
        records.insert(
            "MixedStruct".into(),
            FfiRecordLayout {
                rust_name: "MixedStruct".into(),
                is_union: false,
                repr: FfiReprFlags { c: true, transparent: false, ..empty_repr.clone() },
                size_bytes: 8,
                align_bytes: 4,
                fields: vec![
                    FfiFieldLayout {
                        name: "flag".into(),
                        offset_bytes: 0,
                        size_bytes: 1,
                        align_bytes: 1,
                        ty: FfiType::Bool { source_alias: None },
                    },
                    FfiFieldLayout {
                        name: "n".into(),
                        offset_bytes: 4,
                        size_bytes: 4,
                        align_bytes: 4,
                        ty: FfiType::Record {
                            rust_name: "core::num::nonzero::NonZero<u32>".into(),
                            source_alias: None,
                        },
                    },
                ],
                has_restricted_validity: true,
            },
        );
        let empty_enum = BTreeMap::new();

        // `&NonZeroU32` must disclose BOTH the `&T` obligations AND the
        // `NonZero<u32>` restricted valid range.
        let mut ref_nz_reasons = Vec::new();
        collect_extra_validity_reasons(
            &FfiType::Ref {
                pointee: Box::new(FfiType::Record {
                    rust_name: "core::num::nonzero::NonZero<u32>".into(),
                    source_alias: None,
                }),
                is_mut: false,
                source_alias: None,
            },
            &records,
            &empty_enum,
            &mut BTreeSet::new(),
            &mut ref_nz_reasons,
        );
        assert!(ref_nz_reasons.iter().any(|r| r.contains("`&T`")), "{ref_nz_reasons:?}");
        assert!(
            ref_nz_reasons.iter().any(|r| r.contains("NonZero<u32>") && r.contains("restricted")),
            "{ref_nz_reasons:?}"
        );

        // `struct MixedStruct { flag: bool, n: NonZeroU32 }` must disclose BOTH
        // `bool` AND `NonZero<u32>`.
        let mut mixed_reasons = Vec::new();
        collect_extra_validity_reasons(
            &FfiType::Record { rust_name: "MixedStruct".into(), source_alias: None },
            &records,
            &empty_enum,
            &mut BTreeSet::new(),
            &mut mixed_reasons,
        );
        assert!(mixed_reasons.iter().any(|r| r.contains("`bool`")), "{mixed_reasons:?}");
        assert!(
            mixed_reasons.iter().any(|r| r.contains("NonZero<u32>") && r.contains("restricted")),
            "{mixed_reasons:?}"
        );

        // `Option<&NonZeroU32>` must disclose Option-aware `&T` AND
        // `NonZero<u32>`.
        let mut opt_ref_nz = Vec::new();
        collect_extra_validity_reasons(
            &FfiType::Option {
                inner: Box::new(FfiType::Ref {
                    pointee: Box::new(FfiType::Record {
                        rust_name: "core::num::nonzero::NonZero<u32>".into(),
                        source_alias: None,
                    }),
                    is_mut: false,
                    source_alias: None,
                }),
                source_alias: None,
            },
            &records,
            &empty_enum,
            &mut BTreeSet::new(),
            &mut opt_ref_nz,
        );
        assert!(opt_ref_nz.iter().any(|r| r.contains("either null (`None`)")), "{opt_ref_nz:?}");
        assert!(
            opt_ref_nz.iter().any(|r| r.contains("NonZero<u32>") && r.contains("restricted")),
            "{opt_ref_nz:?}"
        );

        // `&[bool]` and `&[NonZeroU32]` must recurse through `Slice` and
        // disclose element-level validity obligations.
        let mut slice_bool = Vec::new();
        collect_extra_validity_reasons(
            &FfiType::Ref {
                pointee: Box::new(FfiType::Slice {
                    elem: Box::new(FfiType::Bool { source_alias: None }),
                    source_alias: None,
                }),
                is_mut: false,
                source_alias: None,
            },
            &records,
            &empty_enum,
            &mut BTreeSet::new(),
            &mut slice_bool,
        );
        assert!(slice_bool.iter().any(|r| r.contains("`&T`")), "{slice_bool:?}");
        assert!(slice_bool.iter().any(|r| r.contains("`bool`")), "{slice_bool:?}");

        let mut slice_nz = Vec::new();
        collect_extra_validity_reasons(
            &FfiType::Ref {
                pointee: Box::new(FfiType::Slice {
                    elem: Box::new(FfiType::Record {
                        rust_name: "core::num::nonzero::NonZero<u32>".into(),
                        source_alias: None,
                    }),
                    source_alias: None,
                }),
                is_mut: false,
                source_alias: None,
            },
            &records,
            &empty_enum,
            &mut BTreeSet::new(),
            &mut slice_nz,
        );
        assert!(slice_nz.iter().any(|r| r.contains("`&T`")), "{slice_nz:?}");
        assert!(
            slice_nz.iter().any(|r| r.contains("NonZero<u32>") && r.contains("restricted")),
            "{slice_nz:?}"
        );

        // `Option<Option<extern "C" fn()>>` has `optional: true` inner FnPtr
        // and must NOT match the null-free `Option<FnPtr>` exemption.
        let mut opt_opt_fn = Vec::new();
        collect_extra_validity_reasons(
            &FfiType::Option {
                inner: Box::new(FfiType::FnPtr {
                    abi: "C".into(),
                    is_unsafe: false,
                    optional: true,
                    c_variadic: false,
                    params: vec![],
                    ret: Box::new(FfiType::Void { source_alias: None }),
                    source_alias: None,
                }),
                source_alias: None,
            },
            &records,
            &empty_enum,
            &mut BTreeSet::new(),
            &mut opt_opt_fn,
        );
        assert!(
            opt_opt_fn.iter().any(|r| r.contains("discriminant tag")),
            "expected Option<Option<fn>> validity obligation: {opt_opt_fn:?}"
        );

        // Diamond record DAG of depth 64 must run in linear time via
        // memoization and deduplicate repeated reasons.
        let mut dag = BTreeMap::new();
        dag.insert(
            "D0".into(),
            FfiRecordLayout {
                rust_name: "D0".into(),
                is_union: false,
                repr: empty_repr.clone(),
                size_bytes: 1,
                align_bytes: 1,
                fields: vec![FfiFieldLayout {
                    name: "flag".into(),
                    offset_bytes: 0,
                    size_bytes: 1,
                    align_bytes: 1,
                    ty: FfiType::Bool { source_alias: None },
                }],
                has_restricted_validity: true,
            },
        );
        for level in 1..=60 {
            let prev = format!("D{}", level - 1);
            let cur = format!("D{level}");
            dag.insert(
                cur.clone(),
                FfiRecordLayout {
                    rust_name: cur,
                    is_union: false,
                    repr: empty_repr.clone(),
                    size_bytes: 2,
                    align_bytes: 1,
                    fields: vec![
                        FfiFieldLayout {
                            name: "left".into(),
                            offset_bytes: 0,
                            size_bytes: 1,
                            align_bytes: 1,
                            ty: FfiType::Record { rust_name: prev.clone(), source_alias: None },
                        },
                        FfiFieldLayout {
                            name: "right".into(),
                            offset_bytes: 1,
                            size_bytes: 1,
                            align_bytes: 1,
                            ty: FfiType::Record { rust_name: prev, source_alias: None },
                        },
                    ],
                    has_restricted_validity: true,
                },
            );
        }
        let mut dag_reasons = Vec::new();
        collect_extra_validity_reasons(
            &FfiType::Record { rust_name: "D60".into(), source_alias: None },
            &dag,
            &empty_enum,
            &mut BTreeSet::new(),
            &mut dag_reasons,
        );
        assert_eq!(dag_reasons.len(), 1, "{dag_reasons:?}");
        assert!(dag_reasons[0].contains("`bool`"), "{dag_reasons:?}");
    }

    #[test]
    fn extra_validity_classifier_recurses_into_payload_enums_cycles_and_vec() {
        let empty_rec = BTreeMap::new();
        let mut enums = BTreeMap::new();
        enums.insert(
            "RecList".into(),
            FfiEnumLayout {
                rust_name: "RecList".into(),
                is_fieldless: false,
                repr: FfiReprFlags {
                    c: true,
                    transparent: false,
                    packed: false,
                    align_bytes: None,
                    pack_bytes: None,
                    int_repr: None,
                },
                size_bytes: 16,
                align_bytes: 8,
                discr_bits: 32,
                discr_signed: true,
                tag_encoding: FfiEnumTagEncoding::Direct {
                    tag_offset_bytes: 0,
                    tag_bits: 32,
                    tag_signed: true,
                },
                discriminants: vec![
                    FfiEnumVariant {
                        name: "Cons".into(),
                        value_str: "0".into(),
                        raw_bits_hex: "0x00000000".into(),
                        fields: vec![
                            FfiFieldLayout {
                                name: "0".into(),
                                offset_bytes: 4,
                                size_bytes: 1,
                                align_bytes: 1,
                                ty: FfiType::Bool { source_alias: None },
                            },
                            FfiFieldLayout {
                                name: "1".into(),
                                offset_bytes: 8,
                                size_bytes: 8,
                                align_bytes: 8,
                                ty: FfiType::Box {
                                    pointee: Box::new(FfiType::Enum {
                                        rust_name: "RecList".into(),
                                        is_fieldless: false,
                                        source_alias: None,
                                    }),
                                    source_alias: None,
                                },
                            },
                        ],
                    },
                    FfiEnumVariant {
                        name: "Nil".into(),
                        value_str: "1".into(),
                        raw_bits_hex: "0x00000001".into(),
                        fields: vec![],
                    },
                ],
            },
        );
        let mut enum_reasons = Vec::new();
        collect_extra_validity_reasons(
            &FfiType::Enum {
                rust_name: "RecList".into(),
                is_fieldless: false,
                source_alias: None,
            },
            &empty_rec,
            &enums,
            &mut BTreeSet::new(),
            &mut enum_reasons,
        );
        assert!(enum_reasons.iter().any(|r| r.contains("enum `RecList`")), "{enum_reasons:?}");
        assert!(enum_reasons.iter().any(|r| r.contains("`bool`")), "{enum_reasons:?}");
        assert!(enum_reasons.iter().any(|r| r.contains("`Box<T>`")), "{enum_reasons:?}");

        let mut vec_reasons = Vec::new();
        collect_extra_validity_reasons(
            &FfiType::Vec {
                elem: Box::new(FfiType::Bool { source_alias: None }),
                source_alias: None,
            },
            &empty_rec,
            &enums,
            &mut BTreeSet::new(),
            &mut vec_reasons,
        );
        assert!(vec_reasons.iter().any(|r| r.contains("`Vec<T>`")), "{vec_reasons:?}");
        assert!(vec_reasons.iter().any(|r| r.contains("`bool`")), "{vec_reasons:?}");
    }

    #[test]
    fn enum_adt_layout_marks_uninhabited_direct_and_niche_variants() {
        struct EnumProbeCallbacks {
            ran: bool,
        }

        impl rustc_driver::Callbacks for EnumProbeCallbacks {
            fn after_analysis(
                &mut self,
                _compiler: &rustc_interface::interface::Compiler,
                tcx: TyCtxt<'_>,
            ) -> rustc_driver::Compilation {
                let typing_env = TypingEnv::fully_monomorphized();
                let mut collector = LayoutCollector {
                    tcx,
                    typing_env,
                    records: BTreeMap::new(),
                    enums: BTreeMap::new(),
                    record_tys: BTreeMap::new(),
                    enum_tys: BTreeMap::new(),
                    depth: 0,
                };
                for item_id in tcx.hir_free_items() {
                    let def_id = item_id.owner_id.def_id.to_def_id();
                    if matches!(tcx.def_kind(def_id), DefKind::Enum) {
                        let raw_ty = tcx
                            .try_normalize_erasing_regions(
                                typing_env,
                                tcx.type_of(def_id).instantiate_identity(),
                            )
                            .expect("normalize enum ty");
                        let _ = collector.lower_ty(raw_ty, None).expect("lower enum layout");
                    }
                }

                // 1. `#[repr(u8)]` direct-tagged enum with uninhabited `B`.
                let direct = collector
                    .enums
                    .get("DirectWithUninhabited")
                    .expect("DirectWithUninhabited layout");
                assert!(
                    matches!(direct.tag_encoding, FfiEnumTagEncoding::Direct { .. }),
                    "{direct:?}"
                );
                assert_eq!(direct.discriminants[0].name, "A");
                assert_eq!(direct.discriminants[0].raw_bits_hex, "0x1");
                assert_eq!(direct.discriminants[1].name, "B");
                assert_eq!(direct.discriminants[1].raw_bits_hex, "uninhabited");
                assert_eq!(direct.discriminants[2].name, "C");
                assert_eq!(direct.discriminants[2].raw_bits_hex, "0x2");

                // 2. `#[repr(Rust)]` direct-tagged enum with uninhabited `Z`.
                let rust_direct = collector
                    .enums
                    .get("RustDirectWithUninhabited")
                    .expect("RustDirectWithUninhabited layout");
                assert!(
                    matches!(rust_direct.tag_encoding, FfiEnumTagEncoding::Direct { .. }),
                    "{rust_direct:?}"
                );
                assert_eq!(rust_direct.discriminants[0].name, "Z");
                assert_eq!(rust_direct.discriminants[0].raw_bits_hex, "uninhabited");
                assert_ne!(rust_direct.discriminants[1].raw_bits_hex, "uninhabited");
                assert_ne!(rust_direct.discriminants[2].raw_bits_hex, "uninhabited");

                // 3. Niche-encoded enum with mid-range uninhabited `Z`.
                let niche = collector
                    .enums
                    .get("NicheMiddleUninhabited")
                    .expect("NicheMiddleUninhabited layout");
                assert!(
                    matches!(niche.tag_encoding, FfiEnumTagEncoding::Niche { .. }),
                    "{niche:?}"
                );
                assert_eq!(niche.discriminants[0].name, "A");
                assert_eq!(niche.discriminants[0].raw_bits_hex, "untagged");
                assert_eq!(niche.discriminants[1].name, "B");
                assert_eq!(niche.discriminants[1].raw_bits_hex, "0x2");
                assert_eq!(niche.discriminants[2].name, "Z");
                assert_eq!(niche.discriminants[2].raw_bits_hex, "uninhabited");
                assert_eq!(niche.discriminants[3].name, "C");
                assert_eq!(niche.discriminants[3].raw_bits_hex, "0x4");

                self.ran = true;
                rustc_driver::Compilation::Stop
            }
        }

        let dir = tempfile::tempdir().unwrap();
        let src_path = dir.path().join("enum_uninhabited_probe.rs");
        std::fs::write(
            &src_path,
            "#![allow(internal_features, dead_code)]\n\
             #![feature(no_core, lang_items)]\n\
             #![no_core]\n\
             #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
             #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
             #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
             #[lang = \"copy\"] pub trait Copy {}\n\
             pub enum Never {}\n\
             #[repr(u8)]\n\
             pub enum DirectWithUninhabited {\n\
                 A(u8) = 1,\n\
                 B(Never) = 5,\n\
                 C(u16) = 2,\n\
             }\n\
             pub enum RustDirectWithUninhabited {\n\
                 Z(Never),\n\
                 A(u8),\n\
                 B,\n\
             }\n\
             pub enum NicheMiddleUninhabited {\n\
                 A(bool),\n\
                 B,\n\
                 Z(Never),\n\
                 C,\n\
             }\n",
        )
        .unwrap();
        let args = vec![
            "rustc".to_string(),
            src_path.to_str().unwrap().to_string(),
            "--crate-type=lib".to_string(),
            "--edition=2021".to_string(),
            format!("--sysroot={}", dir.path().display()),
        ];
        let mut callbacks = EnumProbeCallbacks { ran: false };
        rustc_driver::run_compiler(&args, &mut callbacks);
        assert!(callbacks.ran, "after_analysis callback must run");
    }

    #[test]
    fn lower_ty_and_identity_key_fail_closed_on_unmodeled_ty_kinds() {
        struct UnmodeledTyCallbacks {
            ran: bool,
        }

        impl rustc_driver::Callbacks for UnmodeledTyCallbacks {
            fn after_analysis(
                &mut self,
                _compiler: &rustc_interface::interface::Compiler,
                tcx: TyCtxt<'_>,
            ) -> rustc_driver::Compilation {
                let typing_env = TypingEnv::fully_monomorphized();
                let mut collector = LayoutCollector {
                    tcx,
                    typing_env,
                    records: BTreeMap::new(),
                    enums: BTreeMap::new(),
                    record_tys: BTreeMap::new(),
                    enum_tys: BTreeMap::new(),
                    depth: 0,
                };

                // 1. Explicitly enumerated `ty::Never` lowers to `Opaque("!")`
                //    and succeeds in `canonical_ty_identity_key`.
                let never_ty = tcx.types.never;
                let lowered_never = collector.lower_ty(never_ty, None).expect("lower `!`");
                assert_eq!(
                    lowered_never,
                    FfiType::Opaque { description: "!".to_owned(), source_alias: None }
                );
                assert!(canonical_ty_identity_key(tcx, never_ty).is_ok());

                // 2. Unmodeled/unnormalized `TyKind`s (`ty::Param`,
                //    `ty::Alias`, `ty::Dynamic`) must fail closed rather than
                //    falling back to `FfiType::Opaque` or raw Debug strings.
                let mut checked = 0usize;
                for item_id in tcx.hir_free_items() {
                    let def_id = item_id.owner_id.def_id.to_def_id();
                    if matches!(tcx.def_kind(def_id), DefKind::Fn) {
                        let sig = tcx.fn_sig(def_id).skip_binder().skip_binder();
                        for &param_ty in sig.inputs() {
                            let err_lower = collector.lower_ty(param_ty, None).unwrap_err();
                            assert!(
                                err_lower.contains("unsupported type kind"),
                                "expected fail-closed lower_ty error for `{param_ty:?}`, \
                                 got `{err_lower}`"
                            );
                            let err_key = canonical_ty_identity_key(tcx, param_ty).unwrap_err();
                            assert!(
                                err_key.contains("unsupported type kind"),
                                "expected fail-closed identity key error for `{param_ty:?}`, \
                                 got `{err_key}`"
                            );
                            checked += 1;
                        }
                    }
                }
                assert_eq!(checked, 3, "expected Param, Alias, and Dynamic probes");
                self.ran = true;
                rustc_driver::Compilation::Stop
            }
        }

        let dir = tempfile::tempdir().unwrap();
        let src_path = dir.path().join("unmodeled_ty_probe.rs");
        std::fs::write(
            &src_path,
            "#![allow(internal_features, dead_code)]\n\
             #![feature(no_core, lang_items)]\n\
             #![no_core]\n\
             #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
             #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
             #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
             #[lang = \"copy\"] pub trait Copy {}\n\
             pub trait Tr { type Assoc; }\n\
             pub struct S;\n\
             impl Tr for S { type Assoc = u32; }\n\
             pub fn take_param<T>(_x: T) {}\n\
             pub fn take_alias(_x: <S as Tr>::Assoc) {}\n\
             pub fn take_dyn(_x: *const dyn Tr<Assoc = u32>) {}\n",
        )
        .unwrap();
        let args = vec![
            "rustc".to_string(),
            src_path.to_str().unwrap().to_string(),
            "--crate-type=lib".to_string(),
            "--edition=2021".to_string(),
            format!("--sysroot={}", dir.path().display()),
        ];
        let mut callbacks = UnmodeledTyCallbacks { ran: false };
        rustc_driver::run_compiler(&args, &mut callbacks);
        assert!(callbacks.ran, "after_analysis callback must run");
    }
}
