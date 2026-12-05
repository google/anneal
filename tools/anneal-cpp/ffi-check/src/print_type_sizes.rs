// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parser and cross-checker for `rustc -Z print-type-sizes` output.
//!
//! Recognizes struct, union, and enum layout blocks emitted by nightly
//! `rustc -Z print-type-sizes` (including `field`, `padding`, `end padding`,
//! `discriminant`, and `variant` lines) and validates running field/padding
//! byte accounting against each type's declared total size.
//!
//! Because `rustc -Z print-type-sizes` omits `#[repr(...)]`, target triples,
//! pointer widths, `c_char` signedness, packed attributes, and field types,
//! standalone mode never fabricates those facts and fails closed unless paired
//! with a `--rust-ffi` descriptor.

use std::collections::{BTreeMap, BTreeSet};

use crate::{
    check::{
        inferred_target_c_long_bits, is_supported_c_long_bits, is_supported_int_bits,
        is_supported_pointer_width_bits,
    },
    cpp_bundle::CppBundle,
    report::{Diagnostic, DiagnosticCategory, DiagnosticCode, PaddingKind, ParseError},
    rust_desc::{RustFfiDescriptor, RustField, RustRecord, RustType},
};

/// Kind of Rust type inferred from `rustc -Z print-type-sizes`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeSizeKind {
    Struct,
    Union,
    /// Single-variant block matching the base type name with `<= 1` field,
    /// where `rustc -Z print-type-sizes` cannot distinguish a 1-field union
    /// from a 1-variant enum sharing its type name.
    SingleVariantOrUnion,
    Enum,
}

/// One field parsed from `rustc -Z print-type-sizes`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeSizeField {
    pub name: String,
    pub offset_bytes: u64,
    pub size_bytes: u64,
    pub align_bytes: Option<u64>,
    pub explicit_offset: Option<u64>,
}

/// One explicit `padding:` or `end padding:` span emitted by `rustc`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeSizePadding {
    pub kind: PaddingKind,
    pub start_byte: u64,
    pub end_byte: u64,
}

/// One parsed `print-type-size type: ...` block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeSizeRecord {
    pub name: String,
    pub kind: TypeSizeKind,
    pub size_bytes: u64,
    pub align_bytes: u64,
    pub discriminant_bytes: Option<u64>,
    pub fields: Vec<TypeSizeField>,
    pub padding: Vec<TypeSizePadding>,
}

impl TypeSizeRecord {
    /// Returns the unqualified tail of a Rust type path (preserving generic
    /// arguments, e.g. `foo::GenU<u32>` -> `GenU<u32>`).
    pub fn short_name(&self) -> &str {
        short_name_preserving_generics(&self.name)
    }

    /// Returns the unqualified base identifier without generic arguments
    /// (e.g. `foo::GenU<bar::T>` -> `GenU`).
    pub fn base_short_name(&self) -> &str {
        base_short_name(&self.name)
    }
}

fn base_short_name(full: &str) -> &str {
    let without_generics = full.split('<').next().unwrap_or(full);
    without_generics.rsplit("::").next().unwrap_or(without_generics)
}

fn short_name_preserving_generics(full: &str) -> &str {
    let prefix_end = full.find('<').unwrap_or(full.len());
    let prefix = &full[..prefix_end];
    match prefix.rfind("::") {
        Some(idx) => &full[idx + 2..],
        None => full,
    }
}

/// Parses `rustc -Z print-type-sizes` stdout into structured layout records.
///
/// Non-`print-type-size` lines (such as compiler warnings or blank lines) are
/// ignored, while empty inputs or malformed `print-type-size` lines fail
/// closed.
pub fn parse_print_type_sizes(text: &str) -> Result<Vec<TypeSizeRecord>, ParseError> {
    let mut records = Vec::new();
    let mut cur: Option<Builder> = None;

    for (line_idx, raw_line) in text.lines().enumerate() {
        let line_no = line_idx + 1;
        let trimmed = raw_line.trim_start();
        let Some(rest) = trimmed.strip_prefix("print-type-size") else {
            continue;
        };
        let body = rest.trim_start();
        if let Some(after_type) = body.strip_prefix("type:") {
            if let Some(prev) = cur.take() {
                records.push(prev.finish()?);
            }
            cur = Some(parse_type_header(after_type.trim(), line_no)?);
            continue;
        }
        let b = cur.as_mut().ok_or_else(|| {
            ParseError::TypeSizes(format!("line {line_no}: detail line before any `type:` header"))
        })?;
        if let Some(after_field) = body.strip_prefix("field") {
            let f = parse_field_line(after_field.trim(), b.cursor, line_no)?;
            if b.in_variant {
                b.variant_field_count += 1;
                if b.variant_field_count > 1 && f.explicit_offset == Some(0) {
                    b.has_overlapping_zero_field = true;
                }
            }
            let field_end = f.offset_bytes.checked_add(f.size_bytes).ok_or_else(|| {
                ParseError::TypeSizes(format!(
                    "line {line_no}: byte offset overflow in `{}`",
                    b.name
                ))
            })?;
            if field_end > b.max_field_end {
                b.max_field_end = field_end;
            }
            if !b.has_overlapping_zero_field && b.discriminant_bytes.is_none() {
                b.cursor = field_end;
            }
            b.fields.push(f);
        } else if let Some(after_pad) = body.strip_prefix("padding:") {
            let n = parse_bytes_token(after_pad.trim(), line_no)?;
            let start = b.cursor;
            let end = start.checked_add(n).ok_or_else(|| {
                ParseError::TypeSizes(format!("line {line_no}: padding overflow in `{}`", b.name))
            })?;
            b.padding.push(TypeSizePadding {
                kind: PaddingKind::Interior,
                start_byte: start,
                end_byte: end,
            });
            b.cursor = end;
            if end > b.max_field_end {
                b.max_field_end = end;
            }
        } else if let Some(after_end) = body.strip_prefix("end padding:") {
            let n = parse_bytes_token(after_end.trim(), line_no)?;
            let start = if b.has_overlapping_zero_field { b.max_field_end } else { b.cursor };
            let end = start.checked_add(n).ok_or_else(|| {
                ParseError::TypeSizes(format!(
                    "line {line_no}: end padding overflow in `{}`",
                    b.name
                ))
            })?;
            b.padding.push(TypeSizePadding {
                kind: PaddingKind::Tail,
                start_byte: start,
                end_byte: end,
            });
            b.cursor = end;
            if end > b.max_field_end {
                b.max_field_end = end;
            }
        } else if let Some(after_disc) = body.strip_prefix("discriminant:") {
            let n = parse_bytes_token(after_disc.trim(), line_no)?;
            b.discriminant_bytes = Some(n);
        } else if let Some(after_var) = body.strip_prefix("variant") {
            let vname = parse_backtick_name(after_var.trim(), line_no)?;
            b.variant_count += 1;
            b.in_variant = true;
            b.variant_field_count = 0;
            if b.variant_count == 1 {
                b.first_variant_name = Some(vname);
            }
            b.cursor = 0;
            b.max_field_end = 0;
        } else if body.starts_with("local ") || body.starts_with("upvar ") {
            continue;
        } else {
            return Err(ParseError::TypeSizes(format!(
                "line {line_no}: unrecognized print-type-size entry `{body}`"
            )));
        }
    }
    if let Some(last) = cur.take() {
        records.push(last.finish()?);
    }
    if records.is_empty() {
        return Err(ParseError::TypeSizes(
            "no `print-type-size` records found in input".to_owned(),
        ));
    }
    Ok(records)
}

struct Builder {
    name: String,
    size_bytes: u64,
    align_bytes: u64,
    discriminant_bytes: Option<u64>,
    variant_count: usize,
    first_variant_name: Option<String>,
    in_variant: bool,
    variant_field_count: usize,
    has_overlapping_zero_field: bool,
    cursor: u64,
    max_field_end: u64,
    fields: Vec<TypeSizeField>,
    padding: Vec<TypeSizePadding>,
}

impl Builder {
    fn finish(self) -> Result<TypeSizeRecord, ParseError> {
        let kind = if self.discriminant_bytes.is_some() || self.variant_count > 1 {
            TypeSizeKind::Enum
        } else if self.variant_count == 1 {
            let base = base_short_name(&self.name);
            let name_matches = self.first_variant_name.as_deref() == Some(base);
            let has_sequential_layout = self.fields.iter().any(|f| f.offset_bytes > 0)
                || self.padding.iter().any(|p| p.kind == PaddingKind::Interior);
            if !name_matches {
                TypeSizeKind::Enum
            } else if self.fields.len() >= 2 && self.has_overlapping_zero_field {
                TypeSizeKind::Union
            } else if self.fields.len() >= 2 && has_sequential_layout {
                // Sequential non-overlapping fields inside a single variant
                // belong to a single-variant enum rather than a union.
                TypeSizeKind::Enum
            } else {
                // `<= 1` field, or multiple fields all at offset 0 (e.g. a
                // union starting with a zero-sized field):
                // `rustc -Z print-type-sizes` uses identical syntax for a
                // union and a single-variant enum sharing its type name.
                TypeSizeKind::SingleVariantOrUnion
            }
        } else {
            TypeSizeKind::Struct
        };
        if kind == TypeSizeKind::Struct && !self.fields.is_empty() && self.cursor != self.size_bytes
        {
            return Err(ParseError::TypeSizes(format!(
                "struct `{}` field/padding byte sum ({}) != declared size ({})",
                self.name, self.cursor, self.size_bytes
            )));
        }
        Ok(TypeSizeRecord {
            name: self.name,
            kind,
            size_bytes: self.size_bytes,
            align_bytes: self.align_bytes,
            discriminant_bytes: self.discriminant_bytes,
            fields: self.fields,
            padding: self.padding,
        })
    }
}

fn parse_type_header(s: &str, line_no: usize) -> Result<Builder, ParseError> {
    let rest = s.strip_prefix('`').ok_or_else(|| {
        ParseError::TypeSizes(format!(
            "line {line_no}: expected backtick-quoted type name in `{s}`"
        ))
    })?;
    let end_tick = rest.find("`:").ok_or_else(|| {
        ParseError::TypeSizes(format!("line {line_no}: missing closing `` `: `` in `{s}`"))
    })?;
    let name = rest[..end_tick].to_owned();
    let tail = rest[end_tick + 2..].trim();
    let (size_part, align_part) = tail.split_once(',').ok_or_else(|| {
        ParseError::TypeSizes(format!("line {line_no}: missing `, alignment:` in `{s}`"))
    })?;
    let size_bytes = parse_bytes_token(size_part.trim(), line_no)?;
    let align_str = align_part.trim().strip_prefix("alignment:").ok_or_else(|| {
        ParseError::TypeSizes(format!("line {line_no}: expected `alignment:` in `{s}`"))
    })?;
    let align_bytes = parse_bytes_token(align_str.trim(), line_no)?;
    Ok(Builder {
        name,
        size_bytes,
        align_bytes,
        discriminant_bytes: None,
        variant_count: 0,
        first_variant_name: None,
        in_variant: false,
        variant_field_count: 0,
        has_overlapping_zero_field: false,
        cursor: 0,
        max_field_end: 0,
        fields: Vec::new(),
        padding: Vec::new(),
    })
}

fn parse_backtick_name(s: &str, line_no: usize) -> Result<String, ParseError> {
    let rest = s.strip_prefix('`').ok_or_else(|| {
        ParseError::TypeSizes(format!("line {line_no}: expected backtick-quoted name in `{s}`"))
    })?;
    let end = rest.find('`').ok_or_else(|| {
        ParseError::TypeSizes(format!("line {line_no}: unterminated backtick name in `{s}`"))
    })?;
    Ok(rest[..end].to_owned())
}

fn parse_field_line(
    s: &str,
    default_offset: u64,
    line_no: usize,
) -> Result<TypeSizeField, ParseError> {
    let rest = s.strip_prefix('`').ok_or_else(|| {
        ParseError::TypeSizes(format!(
            "line {line_no}: expected backtick-quoted field name in `{s}`"
        ))
    })?;
    let end_tick = rest.find("`:").ok_or_else(|| {
        ParseError::TypeSizes(format!("line {line_no}: missing `` `: `` in field `{s}`"))
    })?;
    let raw_name = &rest[..end_tick];
    let name = raw_name.strip_prefix('.').unwrap_or(raw_name).to_owned();
    let tail = rest[end_tick + 2..].trim();
    let mut parts = tail.split(',').map(str::trim);
    let size_part = parts
        .next()
        .ok_or_else(|| ParseError::TypeSizes(format!("line {line_no}: missing field size")))?;
    let size_bytes = parse_bytes_token(size_part, line_no)?;
    let mut offset_bytes = default_offset;
    let mut explicit_offset = None;
    let mut align_bytes = None;
    for part in parts {
        if let Some(off) = part.strip_prefix("offset:") {
            let parsed = parse_bytes_token(off.trim(), line_no)?;
            offset_bytes = parsed;
            explicit_offset = Some(parsed);
        } else if let Some(al) = part.strip_prefix("alignment:") {
            align_bytes = Some(parse_bytes_token(al.trim(), line_no)?);
        } else if !part.is_empty() {
            return Err(ParseError::TypeSizes(format!(
                "line {line_no}: unknown field attribute `{part}`"
            )));
        }
    }
    Ok(TypeSizeField { name, offset_bytes, size_bytes, align_bytes, explicit_offset })
}

fn parse_bytes_token(s: &str, line_no: usize) -> Result<u64, ParseError> {
    let num = s.strip_suffix(" bytes").or_else(|| s.strip_suffix(" byte")).ok_or_else(|| {
        ParseError::TypeSizes(format!("line {line_no}: expected `<N> bytes`, got `{s}`"))
    })?;
    num.trim()
        .parse::<u64>()
        .map_err(|_| ParseError::TypeSizes(format!("line {line_no}: invalid byte count `{num}`")))
}

enum LookupResult<'a> {
    Found(&'a TypeSizeRecord),
    Missing,
    Ambiguous(Vec<&'a str>),
}

fn lookup_type_size_record<'a>(
    ts_records: &'a [TypeSizeRecord],
    rust_name: &str,
) -> LookupResult<'a> {
    let exact: Vec<&TypeSizeRecord> = ts_records.iter().filter(|r| r.name == rust_name).collect();
    if exact.len() == 1 {
        return LookupResult::Found(exact[0]);
    }
    if exact.len() > 1 {
        return LookupResult::Ambiguous(exact.iter().map(|r| r.name.as_str()).collect());
    }
    let short: Vec<&TypeSizeRecord> =
        ts_records.iter().filter(|r| r.short_name() == rust_name).collect();
    match short.as_slice() {
        [only] => LookupResult::Found(only),
        [] => LookupResult::Missing,
        many => LookupResult::Ambiguous(many.iter().map(|r| r.name.as_str()).collect()),
    }
}

/// Cross-verifies every record and enum in a `RustFfiDescriptor` against real
/// `rustc -Z print-type-sizes` output, failing closed on missing, ambiguous,
/// or disagreeing entries.
pub fn cross_check_print_type_sizes(
    desc: &RustFfiDescriptor,
    ts_records: &[TypeSizeRecord],
) -> Vec<Diagnostic> {
    cross_check_print_type_sizes_with_bundle(desc, ts_records, None)
}

/// Cross-verifies every record and enum in a `RustFfiDescriptor` against real
/// `rustc -Z print-type-sizes` output, using `bundle` (when supplied) to
/// resolve short `cpp_record` names against templated or namespaced C++ IDs.
pub fn cross_check_print_type_sizes_with_bundle(
    desc: &RustFfiDescriptor,
    ts_records: &[TypeSizeRecord],
    bundle: Option<&CppBundle>,
) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    for rec in &desc.records {
        let subject = format!("record:{} (print-type-sizes)", rec.rust_name);
        let ts = match lookup_type_size_record(ts_records, &rec.rust_name) {
            LookupResult::Found(r) => r,
            LookupResult::Missing => {
                diags.push(Diagnostic {
                    code: DiagnosticCode::PrintTypeSizesMismatch,
                    category: DiagnosticCategory::CrossCheck,
                    subject,
                    message: format!(
                        "descriptor record `{}` is missing from rustc \
                         print-type-sizes output",
                        rec.rust_name
                    ),
                    remediation: "ensure the type is monomorphized/used in \
                                  the `rustc -Z print-type-sizes` run or use \
                                  its full type path"
                        .to_owned(),
                });
                continue;
            }
            LookupResult::Ambiguous(names) => {
                diags.push(Diagnostic {
                    code: DiagnosticCode::PrintTypeSizesMismatch,
                    category: DiagnosticCategory::CrossCheck,
                    subject,
                    message: format!(
                        "descriptor record `{}` ambiguously matches multiple \
                         print-type-sizes entries: {}",
                        rec.rust_name,
                        names.join(", ")
                    ),
                    remediation: "use the fully qualified Rust type path in \
                                  `rust_name`"
                        .to_owned(),
                });
                continue;
            }
        };

        if ts.size_bytes != rec.size_bytes {
            diags.push(Diagnostic {
                code: DiagnosticCode::PrintTypeSizesMismatch,
                category: DiagnosticCategory::CrossCheck,
                subject: subject.clone(),
                message: format!(
                    "descriptor size_bytes ({}) disagrees with rustc \
                     print-type-sizes ({})",
                    rec.size_bytes, ts.size_bytes
                ),
                remediation: "regenerate the Rust FFI descriptor from the \
                              target compiler probe"
                    .to_owned(),
            });
        }
        if ts.align_bytes != rec.align_bytes {
            diags.push(Diagnostic {
                code: DiagnosticCode::PrintTypeSizesMismatch,
                category: DiagnosticCategory::CrossCheck,
                subject: subject.clone(),
                message: format!(
                    "descriptor align_bytes ({}) disagrees with rustc \
                     print-type-sizes ({})",
                    rec.align_bytes, ts.align_bytes
                ),
                remediation: "regenerate the Rust FFI descriptor from the \
                              target compiler probe"
                    .to_owned(),
            });
        }
        let kind_ok = match rec.is_union {
            Some(true) => {
                matches!(ts.kind, TypeSizeKind::Union | TypeSizeKind::SingleVariantOrUnion)
            }
            Some(false) => ts.kind == TypeSizeKind::Struct,
            None => false,
        };
        if !kind_ok {
            diags.push(Diagnostic {
                code: DiagnosticCode::PrintTypeSizesMismatch,
                category: DiagnosticCategory::CrossCheck,
                subject: subject.clone(),
                message: format!(
                    "descriptor is_union ({:?}) disagrees with rustc \
                     print-type-sizes ({:?})",
                    rec.is_union, ts.kind
                ),
                remediation: "ensure struct/union kind matches the Rust \
                              definition"
                    .to_owned(),
            });
        }

        if ts.fields.len() != rec.fields.len() {
            diags.push(Diagnostic {
                code: DiagnosticCode::PrintTypeSizesMismatch,
                category: DiagnosticCategory::CrossCheck,
                subject: subject.clone(),
                message: format!(
                    "descriptor field count ({}) disagrees with rustc \
                     print-type-sizes ({})",
                    rec.fields.len(),
                    ts.fields.len()
                ),
                remediation: "list every Rust struct/union field (including \
                              explicit padding fields) in the descriptor"
                    .to_owned(),
            });
        }

        let mut seen_desc_names: BTreeSet<&str> = BTreeSet::new();
        let mut matched_ts = vec![false; ts.fields.len()];
        for rf in &rec.fields {
            let fsub = format!("{subject}.{}", rf.name);
            if !seen_desc_names.insert(rf.name.as_str()) {
                diags.push(Diagnostic {
                    code: DiagnosticCode::PrintTypeSizesMismatch,
                    category: DiagnosticCategory::CrossCheck,
                    subject: fsub,
                    message: format!(
                        "duplicate descriptor field `{}` in record `{}`",
                        rf.name, rec.rust_name
                    ),
                    remediation: "list each Rust struct/union field exactly once".to_owned(),
                });
                continue;
            }
            let matching_indices: Vec<usize> = ts
                .fields
                .iter()
                .enumerate()
                .filter_map(|(i, f)| (f.name == rf.name).then_some(i))
                .collect();
            let tf = match matching_indices.as_slice() {
                [idx] => {
                    matched_ts[*idx] = true;
                    &ts.fields[*idx]
                }
                [] => {
                    diags.push(Diagnostic {
                        code: DiagnosticCode::PrintTypeSizesMismatch,
                        category: DiagnosticCategory::CrossCheck,
                        subject: fsub,
                        message: format!(
                            "descriptor field `{}` is absent from rustc \
                             print-type-sizes output",
                            rf.name
                        ),
                        remediation: "synchronize field names with the Rust \
                                      type definition"
                            .to_owned(),
                    });
                    continue;
                }
                _ => {
                    diags.push(Diagnostic {
                        code: DiagnosticCode::PrintTypeSizesMismatch,
                        category: DiagnosticCategory::CrossCheck,
                        subject: fsub,
                        message: format!(
                            "rustc print-type-sizes lists multiple fields \
                             named `{}`",
                            rf.name
                        ),
                        remediation: "ensure each field name is unique within \
                                      the record"
                            .to_owned(),
                    });
                    continue;
                }
            };
            let ts_off_bits = tf.offset_bytes.saturating_mul(8);
            if ts_off_bits != rf.offset_bits {
                diags.push(Diagnostic {
                    code: DiagnosticCode::PrintTypeSizesMismatch,
                    category: DiagnosticCategory::CrossCheck,
                    subject: fsub.clone(),
                    message: format!(
                        "descriptor offset_bits ({}) disagrees with rustc \
                         print-type-sizes ({ts_off_bits})",
                        rf.offset_bits
                    ),
                    remediation: "regenerate field offsets using \
                                  `core::mem::offset_of!`"
                        .to_owned(),
                });
            }
            let derived_size = rf
                .ty
                .as_ref()
                .and_then(|t| rust_type_size_bytes(t, desc, bundle, &mut BTreeSet::new()));
            if let (Some(explicit_sz), Some(ty_sz)) = (rf.size_bytes, derived_size) {
                if explicit_sz != ty_sz {
                    diags.push(Diagnostic {
                        code: DiagnosticCode::PrintTypeSizesMismatch,
                        category: DiagnosticCategory::CrossCheck,
                        subject: fsub.clone(),
                        message: format!(
                            "descriptor size_bytes ({explicit_sz}) disagrees \
                             with declared field type size ({ty_sz})"
                        ),
                        remediation: "align `size_bytes` and `ty` in the \
                                      descriptor"
                            .to_owned(),
                    });
                }
            }
            match rf.size_bytes.or(derived_size) {
                Some(rsz) if rsz != tf.size_bytes => {
                    diags.push(Diagnostic {
                        code: DiagnosticCode::PrintTypeSizesMismatch,
                        category: DiagnosticCategory::CrossCheck,
                        subject: fsub,
                        message: format!(
                            "descriptor field size ({rsz}) disagrees with \
                             rustc print-type-sizes ({})",
                            tf.size_bytes
                        ),
                        remediation: "regenerate field sizes and types from \
                                      the target compiler"
                            .to_owned(),
                    });
                }
                None => {
                    diags.push(Diagnostic {
                        code: DiagnosticCode::PrintTypeSizesMismatch,
                        category: DiagnosticCategory::CrossCheck,
                        subject: fsub,
                        message: "cannot cross-check field size against rustc \
                                  print-type-sizes without `size_bytes` or a \
                                  sized `ty`"
                            .to_owned(),
                        remediation: "specify `size_bytes` and/or a sized `ty` \
                                      on every descriptor field"
                            .to_owned(),
                    });
                }
                Some(_) => {}
            }
        }
        for (idx, tf) in ts.fields.iter().enumerate() {
            if !matched_ts[idx] {
                diags.push(Diagnostic {
                    code: DiagnosticCode::PrintTypeSizesMismatch,
                    category: DiagnosticCategory::CrossCheck,
                    subject: format!("{subject}.{}", tf.name),
                    message: format!(
                        "rustc print-type-sizes field `{}` is missing from \
                         the Rust FFI descriptor",
                        tf.name
                    ),
                    remediation: "include every field reported by rustc in \
                                  the Rust FFI descriptor"
                        .to_owned(),
                });
            }
        }

        // Any implicit `padding:` or `end padding:` emitted by rustc must be
        // explicitly accounted for in `unread_padding_ranges`.
        for pad in &ts.padding {
            let covered = is_range_covered_by_unread(
                pad.start_byte,
                pad.end_byte,
                &rec.unread_padding_ranges,
            );
            if !covered {
                let code = match pad.kind {
                    PaddingKind::Interior => DiagnosticCode::InteriorPaddingExposed,
                    PaddingKind::Tail => DiagnosticCode::TailPaddingExposed,
                };
                diags.push(Diagnostic {
                    code,
                    category: DiagnosticCategory::Padding,
                    subject: subject.clone(),
                    message: format!(
                        "rustc print-type-sizes reports {:?} padding \
                         [{}..{}) not covered by MaybeUninit<u8> or \
                         unread_padding_ranges",
                        pad.kind, pad.start_byte, pad.end_byte
                    ),
                    remediation: "add explicit `[MaybeUninit<u8>; N]` padding \
                                  fields or declare the byte range unread"
                        .to_owned(),
                });
            }
        }
    }

    for en in &desc.enums {
        let subject = format!("enum:{} (print-type-sizes)", en.rust_name);
        let ts = match lookup_type_size_record(ts_records, &en.rust_name) {
            LookupResult::Found(r) => r,
            LookupResult::Missing => {
                diags.push(Diagnostic {
                    code: DiagnosticCode::PrintTypeSizesMismatch,
                    category: DiagnosticCategory::CrossCheck,
                    subject,
                    message: format!(
                        "descriptor enum `{}` is missing from rustc \
                         print-type-sizes output",
                        en.rust_name
                    ),
                    remediation: "ensure the enum appears in the \
                                  `rustc -Z print-type-sizes` output"
                        .to_owned(),
                });
                continue;
            }
            LookupResult::Ambiguous(names) => {
                diags.push(Diagnostic {
                    code: DiagnosticCode::PrintTypeSizesMismatch,
                    category: DiagnosticCategory::CrossCheck,
                    subject,
                    message: format!(
                        "descriptor enum `{}` ambiguously matches: {}",
                        en.rust_name,
                        names.join(", ")
                    ),
                    remediation: "use the fully qualified Rust enum path".to_owned(),
                });
                continue;
            }
        };
        let expected_kind =
            if en.is_transparent_wrapper { TypeSizeKind::Struct } else { TypeSizeKind::Enum };
        if ts.kind != expected_kind {
            diags.push(Diagnostic {
                code: DiagnosticCode::PrintTypeSizesMismatch,
                category: DiagnosticCategory::CrossCheck,
                subject: subject.clone(),
                message: format!(
                    "descriptor enum `{}` has rustc print-type-sizes kind \
                     {:?} (expected {:?})",
                    en.rust_name, ts.kind, expected_kind
                ),
                remediation: if en.is_transparent_wrapper {
                    "verify the Rust type is a `#[repr(transparent)]` struct \
                     wrapper (or set `is_transparent_wrapper: false` for a \
                     closed Rust `enum`)"
                } else {
                    "verify the Rust type is an enum (or set \
                     `is_transparent_wrapper: true` for a `#[repr(transparent)]` \
                     `c_enum` wrapper)"
                }
                .to_owned(),
            });
        }
        if !is_supported_int_bits(en.repr_bits) {
            diags.push(Diagnostic {
                code: DiagnosticCode::PrintTypeSizesMismatch,
                category: DiagnosticCategory::CrossCheck,
                subject,
                message: format!(
                    "descriptor enum `{}` repr_bits ({}) is unsupported \
                     (expected 8, 16, 32, 64, or 128)",
                    en.rust_name, en.repr_bits
                ),
                remediation: "set `repr_bits` to a supported integer width \
                              (8, 16, 32, 64, or 128)"
                    .to_owned(),
            });
            continue;
        }
        let expected_bytes = en.repr_bits / 8;
        let bad_size_or_disc = if en.is_transparent_wrapper {
            ts.size_bytes != expected_bytes || ts.discriminant_bytes.is_some()
        } else {
            ts.size_bytes != expected_bytes
                || ts.discriminant_bytes.is_some_and(|d| d != expected_bytes)
        };
        if bad_size_or_disc {
            diags.push(Diagnostic {
                code: DiagnosticCode::PrintTypeSizesMismatch,
                category: DiagnosticCategory::CrossCheck,
                subject,
                message: format!(
                    "descriptor enum `{}` repr_bits ({}) disagrees with rustc \
                     print-type-sizes (size={}, discriminant={:?})",
                    en.rust_name, en.repr_bits, ts.size_bytes, ts.discriminant_bytes
                ),
                remediation: "match `repr_bits` to the Rust `#[repr(...)]` \
                              discriminant width"
                    .to_owned(),
            });
        }
    }

    // Defense in depth: also cross-check any `RustType::CEnum` referenced in
    // record fields or function signatures that was omitted from `desc.enums`,
    // so a closed Rust `enum` mislabeled as `c_enum` cannot bypass the `Struct`
    // kind check in `--rust-type-sizes`.
    let covered_enums: BTreeSet<&str> = desc.enums.iter().map(|e| e.rust_name.as_str()).collect();
    let mut c_enum_refs: BTreeMap<&str, u64> = BTreeMap::new();
    for rec in &desc.records {
        for field in &rec.fields {
            if let Some(ty) = &field.ty {
                collect_c_enum_refs(ty, &mut c_enum_refs);
            }
        }
    }
    for func in &desc.functions {
        collect_c_enum_refs(&func.return_ty, &mut c_enum_refs);
        for p in &func.params {
            collect_c_enum_refs(&p.ty, &mut c_enum_refs);
        }
    }
    for (name, bits) in c_enum_refs {
        if covered_enums.contains(name) {
            continue;
        }
        let subject = format!("c_enum:{name}");
        let ts = match lookup_type_size_record(ts_records, name) {
            LookupResult::Found(ts) => ts,
            LookupResult::Missing => {
                diags.push(Diagnostic {
                    code: DiagnosticCode::PrintTypeSizesMismatch,
                    category: DiagnosticCategory::CrossCheck,
                    subject,
                    message: format!(
                        "referenced `c_enum` `{name}` is missing from rustc \
                         print-type-sizes output"
                    ),
                    remediation: "ensure the transparent `c_enum` wrapper \
                                  appears in `rustc -Z print-type-sizes` output"
                        .to_owned(),
                });
                continue;
            }
            LookupResult::Ambiguous(names) => {
                diags.push(Diagnostic {
                    code: DiagnosticCode::PrintTypeSizesMismatch,
                    category: DiagnosticCategory::CrossCheck,
                    subject,
                    message: format!(
                        "referenced `c_enum` `{name}` ambiguously matches: {}",
                        names.join(", ")
                    ),
                    remediation: "use the fully qualified Rust type path".to_owned(),
                });
                continue;
            }
        };
        if ts.kind != TypeSizeKind::Struct {
            diags.push(Diagnostic {
                code: DiagnosticCode::PrintTypeSizesMismatch,
                category: DiagnosticCategory::CrossCheck,
                subject: subject.clone(),
                message: format!(
                    "referenced `c_enum` `{name}` has rustc print-type-sizes \
                     kind {:?} (expected Struct; closed Rust enums cannot be \
                     labeled `c_enum`)",
                    ts.kind
                ),
                remediation: "use a `#[repr(transparent)]` struct wrapper for \
                              `c_enum` or declare it as `kind: \"enum\"`"
                    .to_owned(),
            });
        }
        if is_supported_int_bits(bits) {
            let expected_bytes = bits / 8;
            if ts.size_bytes != expected_bytes || ts.discriminant_bytes.is_some() {
                diags.push(Diagnostic {
                    code: DiagnosticCode::PrintTypeSizesMismatch,
                    category: DiagnosticCategory::CrossCheck,
                    subject,
                    message: format!(
                        "referenced `c_enum` `{name}` width ({bits} bits) \
                         disagrees with rustc print-type-sizes (size={}, \
                         discriminant={:?})",
                        ts.size_bytes, ts.discriminant_bytes
                    ),
                    remediation: "match `c_enum` width to the transparent \
                                  struct wrapper size"
                        .to_owned(),
                });
            }
        }
    }
    diags
}

fn collect_c_enum_refs<'a>(ty: &'a RustType, out: &mut BTreeMap<&'a str, u64>) {
    match ty {
        RustType::CEnum { name, bits, .. } => {
            out.entry(name.as_str()).or_insert(*bits);
        }
        RustType::Ptr { pointee, .. } => collect_c_enum_refs(pointee, out),
        RustType::Array { elem, .. } => collect_c_enum_refs(elem, out),
        _ => {}
    }
}

fn rust_type_size_bytes<'a>(
    ty: &'a RustType,
    desc: &'a RustFfiDescriptor,
    bundle: Option<&'a CppBundle>,
    visited: &mut BTreeSet<&'a str>,
) -> Option<u64> {
    match ty {
        RustType::Void => Some(0),
        RustType::Bool | RustType::CChar => Some(1),
        RustType::Int { bits, .. } | RustType::Enum { bits, .. } | RustType::CEnum { bits, .. } => {
            is_supported_int_bits(*bits).then_some(bits / 8)
        }
        RustType::CLong | RustType::CULong => {
            let bits = desc
                .c_long_bits
                .or_else(|| desc.target_triple.as_deref().and_then(inferred_target_c_long_bits))?;
            is_supported_c_long_bits(bits).then_some(bits / 8)
        }
        RustType::Ptr { .. } => {
            let bits = desc.pointer_width_bits?;
            is_supported_pointer_width_bits(bits).then_some(bits / 8)
        }
        RustType::Array { elem, len } => {
            rust_type_size_bytes(elem, desc, bundle, visited)?.checked_mul(*len)
        }
        RustType::Record { name } => {
            if !visited.insert(name.as_str()) {
                return None;
            }
            let exact: Vec<&RustRecord> =
                desc.records.iter().filter(|r| r.rust_name == *name).collect();
            let rec = if exact.len() == 1 {
                Some(exact[0])
            } else if exact.is_empty() {
                let target_cpp_id = bundle.and_then(|b| b.find_record(name)).map(|c| c.id.as_str());
                let by_cpp: Vec<&RustRecord> = desc
                    .records
                    .iter()
                    .filter(|r| {
                        r.cpp_record == *name
                            || format!("struct.{}", r.cpp_record) == *name
                            || format!("union.{}", r.cpp_record) == *name
                            || target_cpp_id.is_some_and(|tid| {
                                bundle
                                    .and_then(|b| b.find_record(&r.cpp_record))
                                    .is_some_and(|c| c.id == tid)
                            })
                    })
                    .collect();
                if by_cpp.len() == 1 {
                    Some(by_cpp[0])
                } else {
                    None
                }
            } else {
                None
            };
            visited.remove(name.as_str());
            rec.map(|r| r.size_bytes)
        }
        RustType::MaybeUninitBytes { len } => Some(*len),
        RustType::Opaque { .. } => None,
    }
}

fn is_range_covered_by_unread(
    start: u64,
    end: u64,
    ranges: &[crate::rust_desc::ByteRange],
) -> bool {
    let mut intervals: Vec<(u64, u64)> = ranges
        .iter()
        .filter_map(|r| {
            let s = r.start_byte.max(start);
            let e = r.end_byte.min(end);
            (s < e).then_some((s, e))
        })
        .collect();
    intervals.sort_unstable();
    let mut cur = start;
    for (s, e) in intervals {
        if s > cur {
            return false;
        }
        cur = cur.max(e);
        if cur >= end {
            return true;
        }
    }
    cur >= end
}

/// Builds a diagnostic-only `RustFfiDescriptor` from standalone
/// `rustc -Z print-type-sizes` records paired against a `CppBundle`.
///
/// Fails closed if any `--map` entry is unmatched or if zero C/C++ records
/// match. Target policy, `#[repr(C)]`, `is_packed`, and field types are left
/// unattested (`None` / `"unattested(print-type-sizes)"`) so the checker
/// surfaces every layout/padding mismatch without ever fabricating compliance.
pub fn descriptor_from_print_type_sizes(
    bundle: &CppBundle,
    ts_records: &[TypeSizeRecord],
    explicit_maps: &BTreeMap<String, String>,
) -> Result<RustFfiDescriptor, ParseError> {
    for rust_key in explicit_maps.keys() {
        let matched = ts_records.iter().any(|ts| {
            ts.kind != TypeSizeKind::Enum
                && (ts.name == *rust_key
                    || ts.short_name() == rust_key.as_str()
                    || ts.base_short_name() == rust_key.as_str())
        });
        if !matched {
            return Err(ParseError::TypeSizes(format!(
                "--map entry `{rust_key}` did not match any record in \
                 print-type-sizes input"
            )));
        }
    }

    let mut records = Vec::new();
    for ts in ts_records {
        if ts.kind == TypeSizeKind::Enum {
            continue;
        }
        let cpp_match = explicit_maps
            .get(&ts.name)
            .or_else(|| explicit_maps.get(ts.short_name()))
            .or_else(|| explicit_maps.get(ts.base_short_name()))
            .cloned()
            .or_else(|| {
                let short = ts.base_short_name();
                let hits: Vec<&str> = bundle
                    .records
                    .iter()
                    .filter(|cr| {
                        cr.name == short
                            || cr.id == short
                            || cr.id == format!("struct.{short}")
                            || cr.id == format!("union.{short}")
                    })
                    .map(|cr| cr.id.as_str())
                    .collect();
                if hits.len() == 1 {
                    Some(hits[0].to_owned())
                } else {
                    None
                }
            });
        let Some(cpp_record) = cpp_match else {
            continue;
        };
        let is_union = match ts.kind {
            TypeSizeKind::Struct => Some(false),
            TypeSizeKind::Union => Some(true),
            TypeSizeKind::SingleVariantOrUnion | TypeSizeKind::Enum => None,
        };
        let fields = ts
            .fields
            .iter()
            .map(|f| RustField {
                name: f.name.clone(),
                offset_bits: f.offset_bytes.saturating_mul(8),
                size_bytes: Some(f.size_bytes),
                ty: None,
                is_padding: false,
            })
            .collect();
        records.push(RustRecord {
            rust_name: ts.name.clone(),
            cpp_record,
            repr: "unattested(print-type-sizes)".to_owned(),
            is_packed: None,
            is_union,
            size_bytes: ts.size_bytes,
            align_bytes: ts.align_bytes,
            fields,
            unread_padding_ranges: Vec::new(),
        });
    }
    if records.is_empty() {
        return Err(ParseError::TypeSizes(
            "standalone print-type-sizes matched zero records in RawCppBundle".to_owned(),
        ));
    }
    Ok(RustFfiDescriptor {
        target_triple: None,
        pointer_width_bits: None,
        c_char_is_signed: None,
        c_long_bits: None,
        panic_strategy: None,
        records,
        enums: Vec::new(),
        functions: Vec::new(),
    })
}
