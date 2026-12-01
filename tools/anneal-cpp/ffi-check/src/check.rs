// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Core C/C++ <-> Rust FFI layout, scalar/enum, ABI passing, and unwind-safety
//! verification engine.

use std::collections::{BTreeMap, BTreeSet};

use crate::{
    cpp_bundle::{AbiPassing, CppBundle, CppFunction, CppMethodKind, CppRecord, CppType},
    report::{
        CheckReport, Diagnostic, DiagnosticCategory, DiagnosticCode, PaddingKind,
        PaddingRegionReport, PaddingResolution,
    },
    rust_desc::{
        RustAbi, RustEnum, RustFfiDescriptor, RustField, RustFunction, RustRecord, RustType,
    },
};

/// Result of verifying a `CppBundle` against a `RustFfiDescriptor`, together
/// with matched record pairs for optional Lean parity emission.
#[derive(Debug, Clone)]
pub struct CheckOutcome {
    pub report: CheckReport,
    pub matched_records: Vec<MatchedRecord>,
}

/// Verified C/C++ and Rust record pair.
#[derive(Debug, Clone)]
pub struct MatchedRecord {
    pub rust: RustRecord,
    pub cpp: CppRecord,
}

/// Runs all FFI layout, padding, scalar/enum, calling-convention, ABI passing,
/// unwind-ABI, and C++ object-model checks.
pub fn check_ffi(bundle: &CppBundle, rust: &RustFfiDescriptor) -> CheckOutcome {
    let mut ctx = Checker::new(bundle, rust);
    ctx.check_target_policy();
    ctx.check_records();
    ctx.check_enums();
    ctx.check_functions();
    ctx.finish()
}

struct Checker<'a> {
    bundle: &'a CppBundle,
    rust: &'a RustFfiDescriptor,
    cpp_records_by_id: BTreeMap<&'a str, &'a CppRecord>,
    rust_records_by_name: BTreeMap<&'a str, &'a RustRecord>,
    cpp_fns_by_sym: BTreeMap<&'a str, &'a CppFunction>,
    matched_records: Vec<MatchedRecord>,
    padding_regions: Vec<PaddingRegionReport>,
    diagnostics: Vec<Diagnostic>,
}

impl<'a> Checker<'a> {
    fn new(bundle: &'a CppBundle, rust: &'a RustFfiDescriptor) -> Self {
        let cpp_records_by_id = bundle.records.iter().map(|r| (r.id.as_str(), r)).collect();
        let rust_records_by_name = rust.records.iter().map(|r| (r.rust_name.as_str(), r)).collect();
        let cpp_fns_by_sym = bundle.functions.iter().map(|f| (f.symbol.as_str(), f)).collect();
        Self {
            bundle,
            rust,
            cpp_records_by_id,
            rust_records_by_name,
            cpp_fns_by_sym,
            matched_records: Vec::new(),
            padding_regions: Vec::new(),
            diagnostics: Vec::new(),
        }
    }

    fn finish(self) -> CheckOutcome {
        let ok = self.diagnostics.is_empty();
        let report = CheckReport {
            schema_version: 1,
            ok,
            target_triple: self.bundle.target_triple.clone(),
            records_checked: self.rust.records.len(),
            enums_checked: self.rust.enums.len(),
            functions_checked: self.rust.functions.len(),
            padding_regions: self.padding_regions,
            diagnostics: self.diagnostics,
        };
        CheckOutcome { report, matched_records: self.matched_records }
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

    // ---------------------------------------------------------------------
    // 1. Target and language-policy checks
    // ---------------------------------------------------------------------

    fn check_target_policy(&mut self) {
        if self.bundle.target_triple != self.rust.target_triple {
            self.push(
                DiagnosticCode::TargetTripleMismatch,
                DiagnosticCategory::TargetPolicy,
                "target",
                format!(
                    "C/C++ target_triple `{}` != Rust target_triple `{}`",
                    self.bundle.target_triple, self.rust.target_triple
                ),
                "compile both C/C++ and Rust for the exact same target triple",
            );
        }
        if self.bundle.lang_policy.pointer_width_bits != self.rust.pointer_width_bits {
            self.push(
                DiagnosticCode::PointerWidthMismatch,
                DiagnosticCategory::TargetPolicy,
                "target.pointer_width",
                format!(
                    "C/C++ pointer_width_bits ({}) != Rust pointer_width_bits \
                     ({})",
                    self.bundle.lang_policy.pointer_width_bits, self.rust.pointer_width_bits
                ),
                "match pointer widths across both toolchains",
            );
        }
        if self.bundle.lang_policy.char_is_signed != self.rust.c_char_is_signed {
            self.push(
                DiagnosticCode::CCharSignednessMismatch,
                DiagnosticCategory::ScalarAndEnum,
                "target.c_char",
                format!(
                    "C/C++ char_is_signed ({}) != Rust c_char_is_signed ({})",
                    self.bundle.lang_policy.char_is_signed, self.rust.c_char_is_signed
                ),
                "use `core::ffi::c_char` compiled for the same target or \
                 explicit `i8`/`u8` matching `signed char`/`unsigned char`",
            );
        }
        if let Some(expected_long) = inferred_target_c_long_bits(&self.bundle.target_triple) {
            if let Some(rust_long) = self.rust.c_long_bits {
                if rust_long != expected_long {
                    self.push(
                        DiagnosticCode::CLongWidthMismatch,
                        DiagnosticCategory::ScalarAndEnum,
                        "target.c_long",
                        format!(
                            "Rust c_long_bits ({rust_long}) != C/C++ target \
                             data-model c_long width ({expected_long}) for `{}`",
                            self.bundle.target_triple
                        ),
                        "use `core::ffi::c_long` for the exact target \
                         LP64/LLP64 model or fixed-width `i32`/`i64`",
                    );
                }
            }
        }
    }

    fn effective_c_long_bits(&self) -> Option<u64> {
        self.rust.c_long_bits.or_else(|| inferred_target_c_long_bits(&self.rust.target_triple))
    }

    // ---------------------------------------------------------------------
    // 2. Aggregate geometry, padding, and C++ object-model checks
    // ---------------------------------------------------------------------

    fn check_records(&mut self) {
        for rrec in &self.rust.records {
            let subject = format!("record:{}<->{}", rrec.rust_name, rrec.cpp_record);
            let Some(crec) = self.resolve_cpp_record(&rrec.cpp_record, &subject) else {
                continue;
            };
            self.check_single_record(rrec, crec, &subject);
            self.matched_records.push(MatchedRecord { rust: rrec.clone(), cpp: crec.clone() });
        }
    }

    fn resolve_cpp_record(&mut self, key: &str, subject: &str) -> Option<&'a CppRecord> {
        if let Some(r) = self.cpp_records_by_id.get(key) {
            return Some(*r);
        }
        let matches: Vec<&CppRecord> = self
            .bundle
            .records
            .iter()
            .filter(|r| {
                r.name == key || r.id == format!("struct.{key}") || r.id == format!("union.{key}")
            })
            .collect();
        match matches.as_slice() {
            [only] => Some(*only),
            [] => {
                self.push(
                    DiagnosticCode::MissingCppRecord,
                    DiagnosticCategory::AggregateGeometry,
                    subject,
                    format!("C/C++ record `{key}` not found in RawCppBundle"),
                    "verify the record name/id or include a function using it \
                     in `anneal-clang-dump`",
                );
                None
            }
            _ => {
                self.push(
                    DiagnosticCode::AmbiguousCppRecord,
                    DiagnosticCategory::AggregateGeometry,
                    subject,
                    format!("C/C++ record name `{key}` matches multiple records"),
                    "specify the exact Clang record id (e.g. `struct.Foo`)",
                );
                None
            }
        }
    }

    fn check_single_record(&mut self, rrec: &RustRecord, crec: &CppRecord, subject: &str) {
        let repr_ok = matches!(rrec.repr.as_str(), "C" | "c" | "transparent");
        if !repr_ok {
            self.push(
                DiagnosticCode::ReprNotC,
                DiagnosticCategory::AggregateGeometry,
                subject,
                format!(
                    "Rust record `{}` has repr `{}`; FFI requires `#[repr(C)]` \
                     or `#[repr(transparent)]`",
                    rrec.rust_name, rrec.repr
                ),
                "annotate the Rust struct/union with `#[repr(C)]`",
            );
        }

        // C++ object-model boundary checks on `#[repr(C)]` layout bindings.
        self.check_cpp_record_by_value_safety(crec, subject);

        if rrec.is_union != crec.is_union {
            self.push(
                DiagnosticCode::UnionMismatch,
                DiagnosticCategory::AggregateGeometry,
                subject,
                format!(
                    "union kind mismatch: Rust is_union={} vs C/C++ \
                     is_union={}",
                    rrec.is_union, crec.is_union
                ),
                "match `struct` with `struct` and `union` with `union`",
            );
        }
        if rrec.is_packed != crec.is_packed {
            self.push(
                DiagnosticCode::PackedMismatch,
                DiagnosticCategory::AggregateGeometry,
                subject,
                format!(
                    "packed attribute mismatch: Rust is_packed={} vs C/C++ \
                     is_packed={}",
                    rrec.is_packed, crec.is_packed
                ),
                "match `#[repr(C, packed)]` with `__attribute__((packed))`",
            );
        }
        if rrec.size_bytes != crec.size_bytes {
            self.push(
                DiagnosticCode::SizeMismatch,
                DiagnosticCategory::AggregateGeometry,
                subject,
                format!(
                    "size_bytes mismatch: Rust={} vs C/C++={}",
                    rrec.size_bytes, crec.size_bytes
                ),
                "align field types, padding, and target data model",
            );
        }
        if rrec.align_bytes != crec.align_bytes {
            self.push(
                DiagnosticCode::AlignMismatch,
                DiagnosticCategory::AggregateGeometry,
                subject,
                format!(
                    "align_bytes mismatch: Rust={} vs C/C++={}",
                    rrec.align_bytes, crec.align_bytes
                ),
                "match `#[repr(C, align(N))]` / field alignments to C/C++",
            );
        }

        // Reject C/C++ bitfields fail-closed.
        let mut has_bitfield = false;
        for cf in &crec.fields {
            if let Some(bw) = cf.bit_width {
                has_bitfield = true;
                self.push(
                    DiagnosticCode::BitfieldUnsupported,
                    DiagnosticCategory::AggregateGeometry,
                    format!("{subject}.{}", cf.name),
                    format!(
                        "C/C++ bitfield `{}` ({bw} bits at bit offset {}) has \
                         no guaranteed Rust `#[repr(C)]` parity",
                        cf.name, cf.offset_bits
                    ),
                    "replace bitfields across FFI with explicit integer masks",
                );
            }
        }

        // Separate Rust value fields from explicit `MaybeUninit<u8>` padding
        // fields.
        let rust_value_fields: Vec<&RustField> =
            rrec.fields.iter().filter(|f| !f.is_padding).collect();
        let rust_pad_fields: Vec<&RustField> =
            rrec.fields.iter().filter(|f| f.is_padding).collect();

        if rust_value_fields.len() != crec.fields.len() {
            self.push(
                DiagnosticCode::FieldCountMismatch,
                DiagnosticCategory::AggregateGeometry,
                subject,
                format!(
                    "value field count mismatch: Rust has {} non-padding \
                     fields vs C/C++ {}",
                    rust_value_fields.len(),
                    crec.fields.len()
                ),
                "ensure every C/C++ field maps 1:1 to a Rust value field \
                 (padding bytes belong in `MaybeUninit<u8>` fields)",
            );
        }

        for (rf, cf) in rust_value_fields.iter().zip(crec.fields.iter()) {
            let fsub = format!("{subject}.{}<->{}", rf.name, cf.name);
            if rf.offset_bits != cf.offset_bits {
                self.push(
                    DiagnosticCode::FieldOffsetMismatch,
                    DiagnosticCategory::AggregateGeometry,
                    &fsub,
                    format!(
                        "offset_bits mismatch: Rust={} vs C/C++={}",
                        rf.offset_bits, cf.offset_bits
                    ),
                    "check preceding field sizes, alignment, and packed attrs",
                );
            }
            let cpp_sz = self.cpp_type_size_bytes(&cf.ty);
            if let (Some(rsz), Some(csz)) = (rf.size_bytes, cpp_sz) {
                if rsz != csz {
                    self.push(
                        DiagnosticCode::FieldSizeMismatch,
                        DiagnosticCategory::AggregateGeometry,
                        &fsub,
                        format!("field size_bytes mismatch: Rust={rsz} vs C/C++={csz}"),
                        "match field storage widths on both sides of FFI",
                    );
                }
            }
            if let Some(rty) = &rf.ty {
                self.check_type_parity(rty, &cf.ty, &fsub);
            }
        }

        // Compute and audit interior & tail padding for non-union records.
        if !crec.is_union && !has_bitfield {
            self.check_record_padding(rrec, crec, &rust_pad_fields, subject);
        }
    }

    fn check_cpp_record_by_value_safety(&mut self, crec: &CppRecord, subject: &str) {
        if crec.is_polymorphic {
            self.push(
                DiagnosticCode::PolymorphicRecordByValue,
                DiagnosticCategory::UnwindAndObjectModel,
                subject,
                format!(
                    "C++ record `{}` is polymorphic (contains hidden vptr) and \
                     cannot cross `#[repr(C)]` FFI by value",
                    crec.id
                ),
                "pass polymorphic C++ objects strictly behind opaque handles",
            );
        }
        if crec.has_non_trivial_dtor || crec.dtor_symbol.is_some() {
            self.push(
                DiagnosticCode::NonTrivialDtorByValue,
                DiagnosticCategory::UnwindAndObjectModel,
                subject,
                format!(
                    "C++ record `{}` has a non-trivial destructor and cannot \
                     cross `#[repr(C)]` FFI by value",
                    crec.id
                ),
                "pass RAII C++ types behind opaque pointers with explicit \
                 create/destroy `extern \"C\"` functions",
            );
        }
        if !crec.is_trivially_copyable {
            self.push(
                DiagnosticCode::NonTriviallyCopyableByValue,
                DiagnosticCategory::UnwindAndObjectModel,
                subject,
                format!(
                    "C++ record `{}` is not trivially copyable (Itanium ABI \
                     forbids bitwise value passing across `#[repr(C)]`)",
                    crec.id
                ),
                "restrict by-value FFI structs to trivially copyable C++ PODs",
            );
        }
        if !crec.bases.is_empty() {
            self.push(
                DiagnosticCode::CxxBasesUnsupported,
                DiagnosticCategory::UnwindAndObjectModel,
                subject,
                format!(
                    "C++ record `{}` has {} base class(es), which have no \
                     `#[repr(C)]` layout equivalent",
                    crec.id,
                    crec.bases.len()
                ),
                "flatten inherited data into a plain C-compatible struct or \
                 use an opaque pointer",
            );
        }
    }

    fn check_record_padding(
        &mut self,
        rrec: &RustRecord,
        crec: &CppRecord,
        rust_pad_fields: &[&RustField],
        subject: &str,
    ) {
        // Build byte coverage map for C/C++ value fields.
        let mut cpp_value_bytes = BTreeSet::new();
        let mut last_value_end = 0u64;
        for cf in &crec.fields {
            if !cf.offset_bits.is_multiple_of(8) {
                return;
            }
            let start = cf.offset_bits / 8;
            let Some(sz) = self.cpp_type_size_bytes(&cf.ty) else {
                return;
            };
            let end = start.saturating_add(sz);
            for b in start..end {
                cpp_value_bytes.insert(b);
            }
            if end > last_value_end {
                last_value_end = end;
            }
        }

        // Build byte coverage map for Rust explicit `MaybeUninit<u8>` padding
        // fields, checking none overlap live C value bytes.
        let mut rust_maybe_uninit_bytes = BTreeSet::new();
        for pf in rust_pad_fields {
            let start = pf.offset_bits / 8;
            let sz = pf.size_bytes.or_else(|| {
                pf.ty.as_ref().and_then(|t| match t {
                    RustType::MaybeUninitBytes { len } => Some(*len),
                    _ => None,
                })
            });
            let Some(sz) = sz else {
                self.push(
                    DiagnosticCode::MissingAbiField,
                    DiagnosticCategory::Padding,
                    format!("{subject}.{}", pf.name),
                    "Rust padding field lacks byte size",
                    "set `size_bytes` or `ty: { kind: \"maybe_uninit_bytes\", \
                     len }`",
                );
                continue;
            };
            for b in start..start.saturating_add(sz) {
                if cpp_value_bytes.contains(&b) {
                    self.push(
                        DiagnosticCode::PaddingOverlapsValue,
                        DiagnosticCategory::Padding,
                        format!("{subject}.{}", pf.name),
                        format!(
                            "Rust MaybeUninit padding field `{}` overlaps C/C++ \
                             value byte {b}",
                            pf.name
                        ),
                        "restrict padding fields strictly to C/C++ padding bytes",
                    );
                }
                rust_maybe_uninit_bytes.insert(b);
            }
        }

        // Build set of explicitly declared unread padding bytes.
        let mut unread_bytes = BTreeSet::new();
        for r in &rrec.unread_padding_ranges {
            for b in r.start_byte..r.end_byte {
                unread_bytes.insert(b);
            }
        }

        // Group uncovered C bytes into contiguous interior / tail spans.
        let total = crec.size_bytes;
        let mut idx = 0u64;
        while idx < total {
            if cpp_value_bytes.contains(&idx) {
                idx += 1;
                continue;
            }
            let start = idx;
            while idx < total && !cpp_value_bytes.contains(&idx) {
                idx += 1;
            }
            let end = idx;
            let kind =
                if start < last_value_end { PaddingKind::Interior } else { PaddingKind::Tail };
            let all_maybe_uninit = (start..end).all(|b| rust_maybe_uninit_bytes.contains(&b));
            let all_unread = (start..end)
                .all(|b| rust_maybe_uninit_bytes.contains(&b) || unread_bytes.contains(&b));
            let resolution = if all_maybe_uninit {
                PaddingResolution::CoveredByMaybeUninit
            } else if all_unread {
                PaddingResolution::DeclaredUnread
            } else {
                PaddingResolution::Exposed
            };
            self.padding_regions.push(PaddingRegionReport {
                record: subject.to_owned(),
                kind,
                start_byte: start,
                end_byte: end,
                resolution,
            });
            if resolution == PaddingResolution::Exposed {
                let code = match kind {
                    PaddingKind::Interior => DiagnosticCode::InteriorPaddingExposed,
                    PaddingKind::Tail => DiagnosticCode::TailPaddingExposed,
                };
                let label = match kind {
                    PaddingKind::Interior => "interior",
                    PaddingKind::Tail => "tail",
                };
                self.push(
                    code,
                    DiagnosticCategory::Padding,
                    subject,
                    format!(
                        "uninitialized C/C++ {label} padding bytes \
                         [{start}..{end}) ({} bytes) are not mapped to \
                         `MaybeUninit<u8>` or marked unread across FFI",
                        end - start
                    ),
                    format!(
                        "add a `[MaybeUninit<u8>; {}]` field at byte offset \
                         {start} or declare [{start}..{end}) in \
                         `unread_padding_ranges`",
                        end - start
                    ),
                );
            }
        }
    }

    fn cpp_type_size_bytes(&self, ty: &CppType) -> Option<u64> {
        match ty {
            CppType::Void => Some(0),
            CppType::Bool => Some(1),
            CppType::Int { bits, .. } if bits.is_multiple_of(8) => Some(bits / 8),
            CppType::Int { .. } => None,
            CppType::Ptr { .. } | CppType::Ref { .. } | CppType::NullPtrT => {
                Some(self.bundle.lang_policy.pointer_width_bits / 8)
            }
            CppType::Array { elem, len } => self.cpp_type_size_bytes(elem)?.checked_mul(*len),
            CppType::Record { id } => self.cpp_records_by_id.get(id.as_str()).map(|r| r.size_bytes),
            CppType::Unsupported { .. } => None,
        }
    }

    // ---------------------------------------------------------------------
    // 3. Scalar, enum, and recursive type parity
    // ---------------------------------------------------------------------

    fn check_enums(&mut self) {
        for en in &self.rust.enums {
            self.check_single_enum(en);
        }
    }

    fn check_single_enum(&mut self, en: &RustEnum) {
        let subject = format!("enum:{}<->{}", en.rust_name, en.cpp_name);
        if en.repr_bits != en.cpp_bits {
            self.push(
                DiagnosticCode::EnumWidthMismatch,
                DiagnosticCategory::ScalarAndEnum,
                &subject,
                format!(
                    "enum width mismatch: Rust #[repr] is {}-bit vs C/C++ \
                     underlying {}-bit",
                    en.repr_bits, en.cpp_bits
                ),
                format!(
                    "change Rust `#[repr(...)]` to a {}-bit integer type \
                     matching C/C++",
                    en.cpp_bits
                ),
            );
        }
        if en.repr_signed != en.cpp_signed {
            self.push(
                DiagnosticCode::EnumSignednessMismatch,
                DiagnosticCategory::ScalarAndEnum,
                &subject,
                format!(
                    "enum signedness mismatch: Rust signed={} vs C/C++ \
                     signed={}",
                    en.repr_signed, en.cpp_signed
                ),
                "match Rust `#[repr(iN/uN)]` signedness to the C/C++ enum's \
                 underlying integer type",
            );
        }
    }

    fn check_type_parity(&mut self, rty: &RustType, cty: &CppType, subject: &str) {
        match (rty, cty) {
            (RustType::Void, CppType::Void) => {}
            (RustType::Bool, CppType::Bool) => {}
            (RustType::Bool, CppType::Int { bits: 8, .. }) => {
                self.push(
                    DiagnosticCode::BoolU8Conflation,
                    DiagnosticCategory::ScalarAndEnum,
                    subject,
                    "Rust `bool` bound to C/C++ 8-bit integer (invalid bit \
                     patterns outside {0, 1} cause immediate Rust UB)",
                    "bind C/C++ `uint8_t`/`int8_t` to Rust `u8`/`i8`, or use \
                     C99 `_Bool` / C++ `bool` on the C/C++ side",
                );
            }
            (RustType::Int { bits: 8, .. }, CppType::Bool) => {
                self.push(
                    DiagnosticCode::BoolU8Conflation,
                    DiagnosticCategory::ScalarAndEnum,
                    subject,
                    "Rust 8-bit integer bound to C/C++ `bool` (ABI passing \
                     uses `extend_int { bits: 1, sign_ext: false }`)",
                    "bind C99 `_Bool` / C++ `bool` to Rust `bool`",
                );
            }
            (RustType::CChar, CppType::Int { bits, signed, is_char_like }) => {
                if *bits != 8 || !is_char_like {
                    self.push(
                        DiagnosticCode::FieldTypeMismatch,
                        DiagnosticCategory::ScalarAndEnum,
                        subject,
                        format!(
                            "Rust `c_char` bound to non-char C/C++ int \
                             (bits={bits}, is_char_like={is_char_like})"
                        ),
                        "match `c_char` only to C/C++ `char`",
                    );
                } else if *signed != self.rust.c_char_is_signed {
                    self.push(
                        DiagnosticCode::CCharSignednessMismatch,
                        DiagnosticCategory::ScalarAndEnum,
                        subject,
                        format!(
                            "Rust `c_char` signedness ({}) != C/C++ char \
                             signedness ({signed})",
                            self.rust.c_char_is_signed
                        ),
                        "use explicit `i8`/`u8` or align target `c_char` \
                         signedness",
                    );
                }
            }
            (RustType::CLong | RustType::CULong, CppType::Int { bits, signed, .. }) => {
                let rust_signed = matches!(rty, RustType::CLong);
                let Some(rust_bits) = self.effective_c_long_bits() else {
                    self.push(
                        DiagnosticCode::MissingAbiField,
                        DiagnosticCategory::ScalarAndEnum,
                        subject,
                        "cannot determine `c_long` width for target triple",
                        "set `c_long_bits` explicitly in the Rust FFI \
                         descriptor",
                    );
                    return;
                };
                if rust_bits != *bits {
                    self.push(
                        DiagnosticCode::CLongWidthMismatch,
                        DiagnosticCategory::ScalarAndEnum,
                        subject,
                        format!(
                            "Rust `c_long`/`c_ulong` width ({rust_bits} bits) \
                             != C/C++ integer width ({bits} bits)"
                        ),
                        "verify LP64 vs LLP64 data model or use fixed-width \
                         `int32_t`/`int64_t`",
                    );
                }
                if rust_signed != *signed {
                    self.push(
                        DiagnosticCode::IntSignednessMismatch,
                        DiagnosticCategory::ScalarAndEnum,
                        subject,
                        format!(
                            "signedness mismatch: Rust signed={rust_signed} vs \
                             C/C++ signed={signed}"
                        ),
                        "match `c_long` to `long` and `c_ulong` to \
                         `unsigned long`",
                    );
                }
            }
            (RustType::Int { bits: rb, signed: rs }, CppType::Int { bits: cb, signed: cs, .. }) => {
                if rb != cb {
                    self.push(
                        DiagnosticCode::IntWidthMismatch,
                        DiagnosticCategory::ScalarAndEnum,
                        subject,
                        format!(
                            "integer width mismatch: Rust {rb}-bit vs C/C++ \
                             {cb}-bit"
                        ),
                        "use matching fixed-width integer types on both sides",
                    );
                }
                if rs != cs {
                    self.push(
                        DiagnosticCode::IntSignednessMismatch,
                        DiagnosticCategory::ScalarAndEnum,
                        subject,
                        format!(
                            "integer signedness mismatch: Rust signed={rs} vs \
                             C/C++ signed={cs}"
                        ),
                        "match signedness (`iN` <-> `intN_t`, `uN` <-> \
                         `uintN_t`)",
                    );
                }
            }
            (
                RustType::Enum { name, bits: rb, signed: rs },
                CppType::Int { bits: cb, signed: cs, .. },
            ) => {
                if rb != cb {
                    self.push(
                        DiagnosticCode::EnumWidthMismatch,
                        DiagnosticCategory::ScalarAndEnum,
                        subject,
                        format!(
                            "enum `{name}` width mismatch: Rust #[repr] is \
                             {rb}-bit vs C/C++ underlying {cb}-bit"
                        ),
                        format!(
                            "set `#[repr(...)]` on `{name}` to match C/C++ \
                             {cb}-bit enum width"
                        ),
                    );
                }
                if rs != cs {
                    self.push(
                        DiagnosticCode::EnumSignednessMismatch,
                        DiagnosticCategory::ScalarAndEnum,
                        subject,
                        format!(
                            "enum `{name}` signedness mismatch: Rust \
                             signed={rs} vs C/C++ signed={cs}"
                        ),
                        format!("match signedness of `#[repr]` on `{name}` to C/C++"),
                    );
                }
            }
            (
                RustType::Ptr { pointee: rp, is_const: rc, .. },
                CppType::Ptr { pointee: cp, is_const: cc, .. },
            ) => {
                if *cc && !*rc {
                    self.push(
                        DiagnosticCode::PointerMutOrNullMismatch,
                        DiagnosticCategory::ScalarAndEnum,
                        subject,
                        "Rust `*mut` pointer bound to C/C++ `const` pointer",
                        "change the Rust pointer to `*const T`",
                    );
                }
                // Allow opaque handle pointers `*const Opaque` / `*mut Opaque`
                // to point to any C++ record without requiring `#[repr(C)]`.
                if !matches!(rp.as_ref(), RustType::Opaque { .. }) {
                    self.check_type_parity(rp, cp, &format!("{subject}.*pointee"));
                }
            }
            (
                RustType::Ptr { pointee: rp, is_const: rc, non_null },
                CppType::Ref { pointee: cp, is_const: cc, .. },
            ) => {
                if !*non_null {
                    self.push(
                        DiagnosticCode::PointerMutOrNullMismatch,
                        DiagnosticCategory::ScalarAndEnum,
                        subject,
                        "nullable Rust raw pointer bound to C++ reference \
                         (`T&`/`T&&` must be non-null)",
                        "mark the Rust pointer `non_null: true` (`NonNull<T>` \
                         or `&T`/`&mut T`)",
                    );
                }
                if *cc && !*rc {
                    self.push(
                        DiagnosticCode::PointerMutOrNullMismatch,
                        DiagnosticCategory::ScalarAndEnum,
                        subject,
                        "mutable Rust reference/pointer bound to C++ `const&`",
                        "bind C++ `const T&` as `is_const: true`",
                    );
                }
                if !matches!(rp.as_ref(), RustType::Opaque { .. }) {
                    self.check_type_parity(rp, cp, &format!("{subject}.&pointee"));
                }
            }
            (RustType::Array { elem: re, len: rl }, CppType::Array { elem: ce, len: cl }) => {
                if rl != cl {
                    self.push(
                        DiagnosticCode::ArrayLenMismatch,
                        DiagnosticCategory::AggregateGeometry,
                        subject,
                        format!("array length mismatch: Rust [{rl}] vs C/C++ [{cl}]"),
                        "match array element counts across FFI",
                    );
                }
                self.check_type_parity(re, ce, &format!("{subject}[]"));
            }
            (RustType::Record { name }, CppType::Record { id }) => {
                let matched = self
                    .rust_records_by_name
                    .get(name.as_str())
                    .map(|r| {
                        r.cpp_record == *id
                            || format!("struct.{}", r.cpp_record) == *id
                            || format!("union.{}", r.cpp_record) == *id
                    })
                    .unwrap_or(false)
                    || name == id
                    || format!("struct.{name}") == *id
                    || format!("union.{name}") == *id;
                if !matched {
                    self.push(
                        DiagnosticCode::FieldTypeMismatch,
                        DiagnosticCategory::AggregateGeometry,
                        subject,
                        format!(
                            "Rust record `{name}` does not map to C/C++ record \
                             `{id}`"
                        ),
                        "align the record types in both signatures",
                    );
                }
            }
            (_, CppType::Unsupported { desc }) => {
                self.push(
                    DiagnosticCode::UnsupportedType,
                    DiagnosticCategory::ScalarAndEnum,
                    subject,
                    format!(
                        "C/C++ type `{desc}` is unsupported by `anneal-clang-dump` \
                         (e.g. volatile, float, or incomplete)"
                    ),
                    "avoid unsupported types across the checked FFI boundary",
                );
            }
            (RustType::Opaque { name }, _) => {
                self.push(
                    DiagnosticCode::UnsupportedType,
                    DiagnosticCategory::AggregateGeometry,
                    subject,
                    format!(
                        "opaque Rust type `{name}` cannot be passed by value \
                         across FFI"
                    ),
                    "pass opaque types behind pointers",
                );
            }
            _ => {
                self.push(
                    DiagnosticCode::FieldTypeMismatch,
                    DiagnosticCategory::ScalarAndEnum,
                    subject,
                    format!(
                        "incompatible FFI types: Rust `{rty:?}` vs C/C++ \
                         `{cty:?}`"
                    ),
                    "use ABI-compatible Rust and C/C++ types",
                );
            }
        }
    }

    // ---------------------------------------------------------------------
    // 4. Calling convention, ABI passing, unwind-ABI, and by-value C++ checks
    // ---------------------------------------------------------------------

    fn check_functions(&mut self) {
        for rfn in &self.rust.functions {
            let subject = format!("fn:{}<->{}", rfn.rust_name, rfn.cpp_symbol);
            let Some(cfn) = self.resolve_cpp_function(&rfn.cpp_symbol, &subject) else {
                continue;
            };
            self.check_single_function(rfn, cfn, &subject);
        }
    }

    fn resolve_cpp_function(&mut self, symbol: &str, subject: &str) -> Option<&'a CppFunction> {
        if let Some(f) = self.cpp_fns_by_sym.get(symbol) {
            return Some(*f);
        }
        // Fall back to unmangled name so we catch a Rust binding trying to
        // call a mangled C++ function without `extern "C"`.
        let by_unmangled: Vec<&CppFunction> =
            self.bundle.functions.iter().filter(|f| f.unmangled_name == symbol).collect();
        if let [only] = by_unmangled.as_slice() {
            return Some(*only);
        }
        self.push(
            DiagnosticCode::MissingCppFunction,
            DiagnosticCategory::CallingConvention,
            subject,
            format!("C/C++ symbol `{symbol}` not found in RawCppBundle"),
            "ensure `anneal-clang-dump` includes the target function",
        );
        None
    }

    fn check_single_function(&mut self, rfn: &RustFunction, cfn: &CppFunction, subject: &str) {
        // 4a. `is_extern_c == true` and free-function requirement.
        if !cfn.is_extern_c {
            self.push(
                DiagnosticCode::NotExternC,
                DiagnosticCategory::CallingConvention,
                subject,
                format!(
                    "C++ function `{}` (symbol `{}`) is not `extern \"C\"`",
                    cfn.unmangled_name, cfn.symbol
                ),
                "declare the C++ function with `extern \"C\"` so its symbol \
                 and ABI are unmangled",
            );
        }
        if cfn.method_kind != CppMethodKind::Free
            || cfn.is_virtual
            || cfn.params.iter().any(|p| p.is_this)
        {
            self.push(
                DiagnosticCode::CxxMethodAsExternC,
                DiagnosticCategory::CallingConvention,
                subject,
                format!(
                    "C++ non-free method `{}` (kind={:?}, virtual={}) cannot \
                     be bound directly as `extern \"C\"`",
                    cfn.symbol, cfn.method_kind, cfn.is_virtual
                ),
                "expose a free `extern \"C\"` trampoline taking an explicit \
                 opaque pointer",
            );
        }

        // 4b. Unwind-ABI boundary (`exceptions_enabled` vs `extern "C"`).
        match &rfn.abi {
            RustAbi::C => {
                if self.bundle.lang_policy.exceptions_enabled {
                    self.push(
                        DiagnosticCode::UnwindAbiMismatch,
                        DiagnosticCategory::UnwindAndObjectModel,
                        subject,
                        "C/C++ TU has `exceptions_enabled == true`, but Rust \
                         binding uses `extern \"C\"` (unwinding across \
                         `extern \"C\"` is UB)",
                        "compile C++ with `-fno-exceptions` or bind the \
                         function as `extern \"C-unwind\"` in Rust",
                    );
                }
            }
            RustAbi::CUnwind => {}
            RustAbi::Other(other) => {
                self.push(
                    DiagnosticCode::CallingConvMismatch,
                    DiagnosticCategory::CallingConvention,
                    subject,
                    format!(
                        "unsupported Rust FFI ABI `extern \"{other}\"` \
                         (expected `C` or `C-unwind`)"
                    ),
                    "use `extern \"C\"` or `extern \"C-unwind\"`",
                );
            }
        }

        // 4c. Calling convention and variadic parity.
        if cfn.abi_witness.cc != "c" {
            self.push(
                DiagnosticCode::CallingConvMismatch,
                DiagnosticCategory::CallingConvention,
                subject,
                format!("C/C++ abi_witness.cc is `{}` (expected `\"c\"`)", cfn.abi_witness.cc),
                "ensure the C/C++ function uses the default C calling \
                 convention",
            );
        }
        if rfn.is_variadic != cfn.is_variadic {
            self.push(
                DiagnosticCode::VariadicMismatch,
                DiagnosticCategory::CallingConvention,
                subject,
                format!(
                    "variadic mismatch: Rust is_variadic={} vs C/C++ \
                     is_variadic={}",
                    rfn.is_variadic, cfn.is_variadic
                ),
                "match `...` variadic signatures identically on both sides",
            );
        }

        // 4d. Parameter count & signature type parity + by-value C++ checks.
        if rfn.params.len() != cfn.params.len() {
            self.push(
                DiagnosticCode::ParamCountMismatch,
                DiagnosticCategory::CallingConvention,
                subject,
                format!(
                    "parameter count mismatch: Rust has {} vs C/C++ {}",
                    rfn.params.len(),
                    cfn.params.len()
                ),
                "align parameter counts between Rust `extern` block and C/C++ \
                 header",
            );
        }

        self.check_type_parity(&rfn.return_ty, &cfn.return_ty, &format!("{subject}.return"));
        self.check_by_value_cpp_type(&cfn.return_ty, &format!("{subject}.return"));

        for (idx, (rp, cp)) in rfn.params.iter().zip(cfn.params.iter()).enumerate() {
            let psub = format!("{subject}.param[{idx}:{}]", rp.name);
            self.check_type_parity(&rp.ty, &cp.ty, &psub);
            self.check_by_value_cpp_type(&cp.ty, &psub);
            if cp.dtor_symbol.is_some() {
                self.push(
                    DiagnosticCode::NonTrivialDtorByValue,
                    DiagnosticCategory::UnwindAndObjectModel,
                    &psub,
                    format!(
                        "by-value parameter `{}` runs non-trivial C++ \
                         destructor `{}`",
                        cp.name,
                        cp.dtor_symbol.as_deref().unwrap_or("")
                    ),
                    "pass types with non-trivial destructors by pointer",
                );
            }
        }

        // 4e. `abi_witness` return & parameter passing parity.
        self.check_abi_witness(rfn, cfn, subject);
    }

    fn check_by_value_cpp_type(&mut self, cty: &CppType, subject: &str) {
        if let CppType::Record { id } = cty {
            if let Some(crec) = self.cpp_records_by_id.get(id.as_str()) {
                self.check_cpp_record_by_value_safety(crec, subject);
            }
        }
    }

    fn check_abi_witness(&mut self, rfn: &RustFunction, cfn: &CppFunction, subject: &str) {
        let Some(cpp_ret_pass) = &cfn.abi_witness.return_passing else {
            self.push(
                DiagnosticCode::MissingAbiField,
                DiagnosticCategory::CallingConvention,
                format!("{subject}.abi_witness"),
                "C/C++ abi_witness is missing `return_passing` (cc=unknown)",
                "re-extract the C/C++ bundle with full Clang CodeGen ABI info",
            );
            return;
        };

        if cfn.abi_witness.param_passing.len() != cfn.params.len() {
            self.push(
                DiagnosticCode::MissingAbiField,
                DiagnosticCategory::CallingConvention,
                format!("{subject}.abi_witness"),
                format!(
                    "C/C++ abi_witness.param_passing length ({}) != params \
                     length ({})",
                    cfn.abi_witness.param_passing.len(),
                    cfn.params.len()
                ),
                "re-extract a complete RawCppBundle ABI witness",
            );
        }

        // If the Rust descriptor provides an explicit ABI witness, require
        // exact passing equality for return and every parameter.
        if let Some(rw) = &rfn.abi_witness {
            self.compare_passing(
                &rw.return_passing,
                cpp_ret_pass,
                &format!("{subject}.return_passing"),
                true,
            );
            if rw.param_passing.len() != cfn.abi_witness.param_passing.len() {
                self.push(
                    DiagnosticCode::ParamCountMismatch,
                    DiagnosticCategory::CallingConvention,
                    format!("{subject}.abi_witness.param_passing"),
                    format!(
                        "Rust abi_witness.param_passing count ({}) != C/C++ \
                         ({})",
                        rw.param_passing.len(),
                        cfn.abi_witness.param_passing.len()
                    ),
                    "ensure Rust and C/C++ abi_witness parameter counts match",
                );
            }
            for (i, (rp, cp)) in
                rw.param_passing.iter().zip(cfn.abi_witness.param_passing.iter()).enumerate()
            {
                self.compare_passing(rp, cp, &format!("{subject}.param_passing[{i}]"), false);
            }
        } else {
            // Even without an explicit Rust `abi_witness`, verify the C/C++
            // `abi_witness` is consistent with the Rust signature types
            // (catching bool/u8 `extend_int`, signedness `sign_ext`, pointer,
            // and `>16 B` `indirect/byval`/`sret` mismatches).
            self.check_inferred_passing(
                &rfn.return_ty,
                cpp_ret_pass,
                &format!("{subject}.return_passing"),
                true,
            );
            for (i, (rp, cp)) in
                rfn.params.iter().zip(cfn.abi_witness.param_passing.iter()).enumerate()
            {
                self.check_inferred_passing(
                    &rp.ty,
                    cp,
                    &format!("{subject}.param_passing[{i}]"),
                    false,
                );
            }
        }
    }

    fn compare_passing(
        &mut self,
        rust_pass: &AbiPassing,
        cpp_pass: &AbiPassing,
        subject: &str,
        is_return: bool,
    ) {
        if rust_pass == cpp_pass {
            return;
        }
        match (rust_pass, cpp_pass) {
            (
                AbiPassing::ExtendInt { bits: rb, sign_ext: rs },
                AbiPassing::ExtendInt { bits: cb, sign_ext: cs },
            ) if rb == cb && rs != cs => {
                self.push(
                    DiagnosticCode::ExtendSignMismatch,
                    DiagnosticCategory::CallingConvention,
                    subject,
                    format!(
                        "extend_int sign_ext mismatch on {rb}-bit value: \
                         Rust sign_ext={rs} vs C/C++ sign_ext={cs}"
                    ),
                    "match signed vs unsigned sub-word integer / bool ABI \
                     types",
                );
            }
            _ => {
                let role = if is_return { "return (sret/direct)" } else { "param" };
                self.push(
                    DiagnosticCode::AbiPassingMismatch,
                    DiagnosticCategory::CallingConvention,
                    subject,
                    format!(
                        "{role} ABI passing mismatch: Rust `{rust_pass:?}` vs \
                         C/C++ `{cpp_pass:?}`"
                    ),
                    "align aggregate size/layout (`>16 B` indirect/byval/sret) \
                     and scalar passing conventions",
                );
            }
        }
    }

    fn check_inferred_passing(
        &mut self,
        rty: &RustType,
        cpp_pass: &AbiPassing,
        subject: &str,
        is_return: bool,
    ) {
        match rty {
            RustType::Void => {
                if *cpp_pass != AbiPassing::Ignore {
                    self.push(
                        DiagnosticCode::AbiPassingMismatch,
                        DiagnosticCategory::CallingConvention,
                        subject,
                        format!(
                            "Rust `()` expects `ignore`, but C/C++ uses \
                             `{cpp_pass:?}`"
                        ),
                        "match `void` return to `()`",
                    );
                }
            }
            RustType::Bool => {
                let ok = matches!(
                    cpp_pass,
                    AbiPassing::ExtendInt { bits: 1, sign_ext: false }
                        | AbiPassing::ExtendInt { bits: 8, sign_ext: false }
                );
                // Strictly require zero-extension (`sign_ext: false`); flag
                // `bits: 8` when paired with non-bool or sign-extended passing.
                if !ok {
                    let code = match cpp_pass {
                        AbiPassing::ExtendInt { sign_ext: true, .. } => {
                            DiagnosticCode::ExtendSignMismatch
                        }
                        _ => DiagnosticCode::AbiPassingMismatch,
                    };
                    self.push(
                        code,
                        DiagnosticCategory::CallingConvention,
                        subject,
                        format!(
                            "Rust `bool` requires zero-extended `extend_int`, \
                             but C/C++ uses `{cpp_pass:?}`"
                        ),
                        "ensure both sides use C/C++ `bool` (`extend_int \
                         {{ bits: 1, sign_ext: false }}`)",
                    );
                }
            }
            RustType::Ptr { .. } => {
                if *cpp_pass != AbiPassing::DirectPtr {
                    self.push(
                        DiagnosticCode::AbiPassingMismatch,
                        DiagnosticCategory::CallingConvention,
                        subject,
                        format!(
                            "Rust pointer expects `direct_ptr`, but C/C++ uses \
                             `{cpp_pass:?}`"
                        ),
                        "check pointer vs by-value parameter passing",
                    );
                }
            }
            RustType::Int { bits, signed } | RustType::Enum { bits, signed, .. } => {
                self.check_int_passing(*bits, *signed, cpp_pass, subject);
            }
            RustType::CChar => {
                self.check_int_passing(8, self.rust.c_char_is_signed, cpp_pass, subject);
            }
            RustType::CLong => {
                if let Some(bits) = self.effective_c_long_bits() {
                    self.check_int_passing(bits, true, cpp_pass, subject);
                }
            }
            RustType::CULong => {
                if let Some(bits) = self.effective_c_long_bits() {
                    self.check_int_passing(bits, false, cpp_pass, subject);
                }
            }
            RustType::Record { name } => {
                if let Some(rrec) = self.rust_records_by_name.get(name.as_str()) {
                    if is_sysv_x86_64(&self.bundle.target_triple) && rrec.size_bytes > 16 {
                        let expected = AbiPassing::Indirect { byval: !is_return };
                        if *cpp_pass != expected {
                            self.push(
                                DiagnosticCode::AbiPassingMismatch,
                                DiagnosticCategory::CallingConvention,
                                subject,
                                format!(
                                    "Rust `#[repr(C)]` struct `{name}` is {} B \
                                     (> 16 B) and passes as `{expected:?}`, \
                                     but C/C++ uses `{cpp_pass:?}`",
                                    rrec.size_bytes
                                ),
                                "align struct size (`<= 16 B` vs `> 16 B` \
                                 byval/sret) or pass by pointer",
                            );
                        }
                    } else if is_sysv_x86_64(&self.bundle.target_triple)
                        && rrec.size_bytes <= 16
                        && matches!(cpp_pass, AbiPassing::Indirect { .. })
                    {
                        self.push(
                            DiagnosticCode::AbiPassingMismatch,
                            DiagnosticCategory::CallingConvention,
                            subject,
                            format!(
                                "Rust `#[repr(C)]` struct `{name}` is {} B \
                                 (<= 16 B, register-passed), but C/C++ uses \
                                 `{cpp_pass:?}`",
                                rrec.size_bytes
                            ),
                            "check struct size or non-trivial C++ copy/dtor \
                             causing hidden indirect/sret ABI",
                        );
                    }
                }
            }
            RustType::Array { .. }
            | RustType::MaybeUninitBytes { .. }
            | RustType::Opaque { .. } => {}
        }
    }

    fn check_int_passing(&mut self, bits: u64, signed: bool, cpp_pass: &AbiPassing, subject: &str) {
        match cpp_pass {
            AbiPassing::DirectInt { bits: cb } => {
                if *cb != bits {
                    self.push(
                        DiagnosticCode::AbiPassingMismatch,
                        DiagnosticCategory::CallingConvention,
                        subject,
                        format!(
                            "integer ABI width mismatch: Rust {bits}-bit vs \
                             C/C++ direct_int({cb})"
                        ),
                        "match integer widths across FFI",
                    );
                }
            }
            AbiPassing::ExtendInt { bits: cb, sign_ext } => {
                if *cb != bits {
                    let code = if *cb == 1 && bits == 8 {
                        DiagnosticCode::BoolU8Conflation
                    } else {
                        DiagnosticCode::AbiPassingMismatch
                    };
                    self.push(
                        code,
                        DiagnosticCategory::CallingConvention,
                        subject,
                        format!(
                            "extended integer ABI width mismatch: Rust \
                             {bits}-bit vs C/C++ extend_int(bits={cb}, \
                             sign_ext={sign_ext})"
                        ),
                        "match scalar integer / bool types across FFI",
                    );
                } else if *sign_ext != signed {
                    self.push(
                        DiagnosticCode::ExtendSignMismatch,
                        DiagnosticCategory::CallingConvention,
                        subject,
                        format!(
                            "extend_int sign_ext mismatch: Rust signed={signed} \
                             vs C/C++ sign_ext={sign_ext} ({bits}-bit)"
                        ),
                        "match signedness on sub-word FFI integer types",
                    );
                }
            }
            other => {
                self.push(
                    DiagnosticCode::AbiPassingMismatch,
                    DiagnosticCategory::CallingConvention,
                    subject,
                    format!(
                        "Rust {bits}-bit integer cannot match C/C++ passing \
                         `{other:?}`"
                    ),
                    "align scalar and ABI passing types across FFI",
                );
            }
        }
    }
}

/// Infers C `long` bit-width for standard LP64 / LLP64 / ILP32 target triples.
pub fn inferred_target_c_long_bits(triple: &str) -> Option<u64> {
    let lower = triple.to_ascii_lowercase();
    if lower.contains("windows") || lower.contains("mingw") {
        // Windows x86_64/aarch64/i686 are LLP64 or ILP32: `long` is 32 bits.
        return Some(32);
    }
    if lower.starts_with("x86_64-")
        || lower.starts_with("aarch64-")
        || lower.starts_with("riscv64")
        || lower.starts_with("powerpc64")
        || lower.starts_with("s390x-")
    {
        return Some(64);
    }
    if lower.starts_with("i686-")
        || lower.starts_with("i386-")
        || lower.starts_with("arm-")
        || lower.starts_with("armv7")
        || lower.starts_with("wasm32-")
    {
        return Some(32);
    }
    None
}

fn is_sysv_x86_64(triple: &str) -> bool {
    let lower = triple.to_ascii_lowercase();
    lower.starts_with("x86_64-") && !lower.contains("windows") && !lower.contains("mingw")
}
