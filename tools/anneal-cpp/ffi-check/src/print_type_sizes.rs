// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parser for `rustc -Z print-type-sizes` output.
//!
//! Recognizes struct, union, and enum layout blocks emitted by nightly
//! `rustc -Z print-type-sizes` (including `field`, `padding`, `end padding`,
//! `discriminant`, and `variant` lines) and validates running field/padding
//! byte accounting against each type's declared total size.

use std::collections::BTreeMap;

use crate::{
    cpp_bundle::CppBundle,
    report::{Diagnostic, DiagnosticCategory, DiagnosticCode, PaddingKind, ParseError},
    rust_desc::{RustFfiDescriptor, RustField, RustRecord},
};

/// Kind of Rust type inferred from `rustc -Z print-type-sizes`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeSizeKind {
    Struct,
    Union,
    Enum,
}

/// One field parsed from `rustc -Z print-type-sizes`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeSizeField {
    pub name: String,
    pub offset_bytes: u64,
    pub size_bytes: u64,
    pub align_bytes: Option<u64>,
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
    /// Returns the unqualified tail of a Rust type path (e.g. `foo::Bar` ->
    /// `Bar`).
    pub fn short_name(&self) -> &str {
        self.name.rsplit("::").next().unwrap_or(self.name.as_str())
    }
}

/// Parses `rustc -Z print-type-sizes` stdout into structured layout records.
///
/// Non-`print-type-size` lines (such as compiler warnings or blank lines) are
/// ignored, while any malformed `print-type-size` line fails closed.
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
            if !b.in_union && b.discriminant_bytes.is_none() {
                b.cursor = f.offset_bytes.checked_add(f.size_bytes).ok_or_else(|| {
                    ParseError::TypeSizes(format!(
                        "line {line_no}: byte offset overflow in `{}`",
                        b.name
                    ))
                })?;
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
        } else if let Some(after_end) = body.strip_prefix("end padding:") {
            let n = parse_bytes_token(after_end.trim(), line_no)?;
            let start = b.cursor;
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
        } else if let Some(after_disc) = body.strip_prefix("discriminant:") {
            let n = parse_bytes_token(after_disc.trim(), line_no)?;
            b.discriminant_bytes = Some(n);
            b.in_union = false;
        } else if let Some(after_var) = body.strip_prefix("variant") {
            let vname = parse_backtick_name(after_var.trim(), line_no)?;
            b.variant_count += 1;
            let short = b.name.rsplit("::").next().unwrap_or(b.name.as_str());
            b.in_union = b.discriminant_bytes.is_none() && b.variant_count == 1 && vname == short;
            b.cursor = 0;
        } else if body.starts_with("local ") || body.starts_with("upvar ") {
            // Closure / coroutine metadata lines are not FFI fields.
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
    Ok(records)
}

struct Builder {
    name: String,
    size_bytes: u64,
    align_bytes: u64,
    discriminant_bytes: Option<u64>,
    variant_count: usize,
    in_union: bool,
    cursor: u64,
    fields: Vec<TypeSizeField>,
    padding: Vec<TypeSizePadding>,
}

impl Builder {
    fn finish(self) -> Result<TypeSizeRecord, ParseError> {
        let kind = if self.discriminant_bytes.is_some() || self.variant_count > 1 {
            TypeSizeKind::Enum
        } else if self.in_union {
            TypeSizeKind::Union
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
        in_union: false,
        cursor: 0,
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
    let mut align_bytes = None;
    for part in parts {
        if let Some(off) = part.strip_prefix("offset:") {
            offset_bytes = parse_bytes_token(off.trim(), line_no)?;
        } else if let Some(al) = part.strip_prefix("alignment:") {
            align_bytes = Some(parse_bytes_token(al.trim(), line_no)?);
        } else if !part.is_empty() {
            return Err(ParseError::TypeSizes(format!(
                "line {line_no}: unknown field attribute `{part}`"
            )));
        }
    }
    Ok(TypeSizeField { name, offset_bytes, size_bytes, align_bytes })
}

fn parse_bytes_token(s: &str, line_no: usize) -> Result<u64, ParseError> {
    let num = s.strip_suffix(" bytes").or_else(|| s.strip_suffix(" byte")).ok_or_else(|| {
        ParseError::TypeSizes(format!("line {line_no}: expected `<N> bytes`, got `{s}`"))
    })?;
    num.trim()
        .parse::<u64>()
        .map_err(|_| ParseError::TypeSizes(format!("line {line_no}: invalid byte count `{num}`")))
}

/// Cross-verifies every record in a `RustFfiDescriptor` against real
/// `rustc -Z print-type-sizes` output when a matching type entry is present.
pub fn cross_check_print_type_sizes(
    desc: &RustFfiDescriptor,
    ts_records: &[TypeSizeRecord],
) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    for rec in &desc.records {
        let Some(ts) = find_type_size_record(ts_records, &rec.rust_name) else {
            continue;
        };
        let subject = format!("record:{} (print-type-sizes)", rec.rust_name);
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
        let ts_is_union = ts.kind == TypeSizeKind::Union;
        if ts_is_union != rec.is_union {
            diags.push(Diagnostic {
                code: DiagnosticCode::PrintTypeSizesMismatch,
                category: DiagnosticCategory::CrossCheck,
                subject: subject.clone(),
                message: format!(
                    "descriptor is_union ({}) disagrees with rustc \
                     print-type-sizes ({:?})",
                    rec.is_union, ts.kind
                ),
                remediation: "ensure struct/union kind matches the Rust \
                              definition"
                    .to_owned(),
            });
        }
        for rf in &rec.fields {
            if let Some(tf) = ts.fields.iter().find(|f| f.name == rf.name) {
                let ts_off_bits = tf.offset_bytes.saturating_mul(8);
                if ts_off_bits != rf.offset_bits {
                    diags.push(Diagnostic {
                        code: DiagnosticCode::PrintTypeSizesMismatch,
                        category: DiagnosticCategory::CrossCheck,
                        subject: format!("{subject}.{}", rf.name),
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
            }
        }
        // Any implicit `padding:` or `end padding:` emitted by rustc must be
        // explicitly accounted for in `unread_padding_ranges`.
        for pad in &ts.padding {
            let covered = (pad.start_byte..pad.end_byte).all(|b| {
                rec.unread_padding_ranges.iter().any(|r| b >= r.start_byte && b < r.end_byte)
            });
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
    diags
}

fn find_type_size_record<'a>(
    ts_records: &'a [TypeSizeRecord],
    rust_name: &str,
) -> Option<&'a TypeSizeRecord> {
    ts_records
        .iter()
        .find(|r| r.name == rust_name)
        .or_else(|| ts_records.iter().find(|r| r.short_name() == rust_name))
}

/// Builds a standalone `RustFfiDescriptor` from `rustc -Z print-type-sizes`
/// records paired against a `CppBundle`.
///
/// `explicit_maps` maps `rust_name -> cpp_record_id_or_name`. Unmapped records
/// match by exact C/C++ record `name` or `struct.<name>` / `union.<name>`.
pub fn descriptor_from_print_type_sizes(
    bundle: &CppBundle,
    ts_records: &[TypeSizeRecord],
    explicit_maps: &BTreeMap<String, String>,
) -> RustFfiDescriptor {
    let mut records = Vec::new();
    for ts in ts_records {
        if ts.kind == TypeSizeKind::Enum {
            continue;
        }
        let cpp_match = explicit_maps
            .get(&ts.name)
            .or_else(|| explicit_maps.get(ts.short_name()))
            .cloned()
            .or_else(|| {
                let short = ts.short_name();
                bundle
                    .records
                    .iter()
                    .find(|cr| {
                        cr.name == short
                            || cr.id == short
                            || cr.id == format!("struct.{short}")
                            || cr.id == format!("union.{short}")
                    })
                    .map(|cr| cr.id.clone())
            });
        let Some(cpp_record) = cpp_match else {
            continue;
        };
        let is_packed = ts.kind == TypeSizeKind::Struct
            && ts.align_bytes == 1
            && ts.fields.iter().any(|f| f.size_bytes > 1);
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
            repr: "C".to_owned(),
            is_packed,
            is_union: ts.kind == TypeSizeKind::Union,
            size_bytes: ts.size_bytes,
            align_bytes: ts.align_bytes,
            fields,
            unread_padding_ranges: Vec::new(),
        });
    }
    RustFfiDescriptor {
        target_triple: bundle.target_triple.clone(),
        pointer_width_bits: bundle.lang_policy.pointer_width_bits,
        c_char_is_signed: bundle.lang_policy.char_is_signed,
        c_long_bits: None,
        records,
        enums: Vec::new(),
        functions: Vec::new(),
    }
}
