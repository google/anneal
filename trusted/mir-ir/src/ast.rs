// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Phase-1a core compiler-independent MIR AST scaffold with deterministic
//! canonical JSON encoding and zero `serde` dependencies.
//!
//! This module provides an intentionally scoped Phase-1a core subset (target
//! layout profile, scalar/struct/enum types, places, core rvalues, statements,
//! and terminators) under its own scaffold version
//! ([`MIR_IR_AST_SCAFFOLD_VERSION`]) rather than claiming full constructor
//! parity with `Trusted.MirAst` or legacy `anneal-rustc-capture` wire version
//! 5; full constructor parity lands with Stage-L lowering in a subsequent wave.

use std::collections::{BTreeMap, BTreeSet};

use anneal_core_verified::{JsonValue, parse_json};

use crate::{
    MAX_ALIGN_LOG2, MAX_ISIZE_BYTES, MIR_IR_AST_SCAFFOLD_VERSION, check_allowed_keys, expect_obj,
    j_str, j_u32, j_u64, j_u64_vec, parse_u128_decimal, req_arr, req_bool, req_field, req_str,
    req_u32, req_u64, req_u64_vec,
};

/// Pointer width (`p32` or `p64`) for [`TargetLayoutProfile`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PtrWidth {
    P32,
    P64,
}

impl PtrWidth {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::P32 => "p32",
            Self::P64 => "p64",
        }
    }

    pub const fn bits(self) -> u32 {
        match self {
            Self::P32 => 32,
            Self::P64 => 64,
        }
    }

    pub const fn max_align_log2(self) -> u32 {
        match self {
            Self::P32 => 2,
            Self::P64 => 3,
        }
    }

    pub const fn max_isize_bytes(self) -> u64 {
        match self {
            Self::P32 => (1u64 << 31) - 1,
            Self::P64 => MAX_ISIZE_BYTES,
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "p32" => Ok(Self::P32),
            "p64" => Ok(Self::P64),
            other => Err(format!("invalid ptr_width `{other}`")),
        }
    }
}

/// Byte order mirroring `Trusted.MirAst.TargetEndian`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TargetEndian {
    Little,
    Big,
}

impl TargetEndian {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Little => "little",
            Self::Big => "big",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "little" => Ok(Self::Little),
            "big" => Ok(Self::Big),
            other => Err(format!("invalid endian `{other}`")),
        }
    }
}

/// Explicit ABI alignment table (log2 bytes) mirroring
/// `Trusted.MirAst.AbiAlignTable`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AbiAlignTable {
    pub i8_align_log2: u32,
    pub i16_align_log2: u32,
    pub i32_align_log2: u32,
    pub i64_align_log2: u32,
    pub i128_align_log2: u32,
    pub ptr_align_log2: u32,
    pub aggregate_align_log2: u32,
}

impl AbiAlignTable {
    /// Enforce the exact alignment monotonicity and upper bounds from
    /// `Trusted.MirAst.AbiAlignTable.valid`.
    pub fn validate(&self, ptr_width: PtrWidth, max_align_log2: u32) -> Result<(), String> {
        if self.i8_align_log2 != 0
            || self.i16_align_log2 > 1
            || self.i32_align_log2 > 2
            || self.i64_align_log2 > 3
            || self.i128_align_log2 > 4
            || self.i8_align_log2 > self.i16_align_log2
            || self.i16_align_log2 > self.i32_align_log2
            || self.i32_align_log2 > self.i64_align_log2
            || self.i64_align_log2 > self.i128_align_log2
            || self.ptr_align_log2 > ptr_width.max_align_log2()
            || self.i128_align_log2 > max_align_log2
            || self.ptr_align_log2 > max_align_log2
            || self.aggregate_align_log2 > max_align_log2
        {
            return Err("invalid abi_align_table monotonicity or bounds".to_owned());
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("aggregate_align_log2".to_owned(), j_u32(self.aggregate_align_log2));
        m.insert("i128_align_log2".to_owned(), j_u32(self.i128_align_log2));
        m.insert("i16_align_log2".to_owned(), j_u32(self.i16_align_log2));
        m.insert("i32_align_log2".to_owned(), j_u32(self.i32_align_log2));
        m.insert("i64_align_log2".to_owned(), j_u32(self.i64_align_log2));
        m.insert("i8_align_log2".to_owned(), j_u32(self.i8_align_log2));
        m.insert("ptr_align_log2".to_owned(), j_u32(self.ptr_align_log2));
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "abi_align_table")?;
        check_allowed_keys(
            obj,
            &[
                "aggregate_align_log2",
                "i128_align_log2",
                "i16_align_log2",
                "i32_align_log2",
                "i64_align_log2",
                "i8_align_log2",
                "ptr_align_log2",
            ],
            "abi_align_table",
        )?;
        Ok(Self {
            i8_align_log2: req_u32(obj, "i8_align_log2", "abi_align_table")?,
            i16_align_log2: req_u32(obj, "i16_align_log2", "abi_align_table")?,
            i32_align_log2: req_u32(obj, "i32_align_log2", "abi_align_table")?,
            i64_align_log2: req_u32(obj, "i64_align_log2", "abi_align_table")?,
            i128_align_log2: req_u32(obj, "i128_align_log2", "abi_align_table")?,
            ptr_align_log2: req_u32(obj, "ptr_align_log2", "abi_align_table")?,
            aggregate_align_log2: req_u32(obj, "aggregate_align_log2", "abi_align_table")?,
        })
    }
}

/// Capture-verified `alloc::vec::Vec<T>` handle field word indices mirroring
/// `Trusted.MirAst.VecHandleLayout`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VecHandleLayout {
    pub cap_word_idx: u32,
    pub ptr_word_idx: u32,
    pub len_word_idx: u32,
}

impl VecHandleLayout {
    pub fn validate(&self) -> Result<(), String> {
        let mut sorted = [self.cap_word_idx, self.ptr_word_idx, self.len_word_idx];
        sorted.sort_unstable();
        if sorted != [0, 1, 2] {
            return Err(format!(
                "vec_layout indices ({}, {}, {}) must be a permutation of {{0, 1, 2}}",
                self.cap_word_idx, self.ptr_word_idx, self.len_word_idx
            ));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("cap_word_idx".to_owned(), j_u32(self.cap_word_idx));
        m.insert("len_word_idx".to_owned(), j_u32(self.len_word_idx));
        m.insert("ptr_word_idx".to_owned(), j_u32(self.ptr_word_idx));
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "vec_layout")?;
        check_allowed_keys(obj, &["cap_word_idx", "len_word_idx", "ptr_word_idx"], "vec_layout")?;
        let out = Self {
            cap_word_idx: req_u32(obj, "cap_word_idx", "vec_layout")?,
            ptr_word_idx: req_u32(obj, "ptr_word_idx", "vec_layout")?,
            len_word_idx: req_u32(obj, "len_word_idx", "vec_layout")?,
        };
        out.validate()?;
        Ok(out)
    }
}

/// Target data-layout profile mirroring `Trusted.MirAst.TargetLayoutProfile`
/// and `rustc_abi::TargetDataLayout` (`compiler/rustc_abi/src/lib.rs`,
/// `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, identical at
/// `8144389c895da997dbdecaa635e41d6a50be6ffd`):
///
/// > "pub struct TargetDataLayout { pub endian: Endian, pub i1_align: Align,
/// > pub i8_align: Align, pub i16_align: Align, pub i32_align: Align,
/// > pub i64_align: Align, pub i128_align: Align, ...,
/// > pub aggregate_align: Align, ... }"
///
/// `max_align_log2` is bounded by [`MAX_ALIGN_LOG2`] (`29`, matching
/// `rustc_abi::Align::MAX`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TargetLayoutProfile {
    pub ptr_width: PtrWidth,
    pub endian: TargetEndian,
    pub aligns: AbiAlignTable,
    pub vec_layout: VecHandleLayout,
    pub max_align_log2: u32,
}

impl TargetLayoutProfile {
    pub fn validate(&self) -> Result<(), String> {
        if self.max_align_log2 > MAX_ALIGN_LOG2 {
            return Err(format!("max_align_log2 {} exceeds {MAX_ALIGN_LOG2}", self.max_align_log2));
        }
        self.aligns.validate(self.ptr_width, self.max_align_log2)?;
        self.vec_layout.validate()?;
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("aligns".to_owned(), self.aligns.to_json());
        m.insert("endian".to_owned(), j_str(self.endian.as_str()));
        m.insert("max_align_log2".to_owned(), j_u32(self.max_align_log2));
        m.insert("ptr_width".to_owned(), j_str(self.ptr_width.as_str()));
        m.insert("vec_layout".to_owned(), self.vec_layout.to_json());
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "target_profile")?;
        check_allowed_keys(
            obj,
            &["aligns", "endian", "max_align_log2", "ptr_width", "vec_layout"],
            "target_profile",
        )?;
        let out = Self {
            ptr_width: PtrWidth::parse(req_str(obj, "ptr_width", "target_profile")?)?,
            endian: TargetEndian::parse(req_str(obj, "endian", "target_profile")?)?,
            aligns: AbiAlignTable::from_json(req_field(obj, "aligns", "target_profile")?)?,
            vec_layout: VecHandleLayout::from_json(req_field(
                obj,
                "vec_layout",
                "target_profile",
            )?)?,
            max_align_log2: req_u32(obj, "max_align_log2", "target_profile")?,
        };
        out.validate()?;
        Ok(out)
    }
}

/// Integer width mirroring `Trusted.MirAst.IntWidth`.
///
/// In `rustc` (`compiler/rustc_middle/src/ty/layout.rs` and
/// `compiler/rustc_abi/src/lib.rs`, `rust-lang/rust`
/// `8144389c895da997dbdecaa635e41d6a50be6ffd`), `isize`/`usize` follow the
/// target pointer width:
///
/// > "ty::IntTy::Isize => cx.data_layout().ptr_sized_integer(),"
/// > "match self.pointer_offset().bits() { 16 => I16, 32 => I32, 64 => I64, .."
///
/// Matching `Trusted.MirAst.Body` (which fixes `IntWidth.byteSize` for
/// `isize`/`usize` at 8 bytes on 64-bit targets), [`Self::bits_for`] computes
/// `isize`/`usize` width from [`PtrWidth`], and [`Self::bits`] defaults to
/// [`PtrWidth::P64`] when no [`TargetLayoutProfile`] is available.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntWidth {
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
}

impl IntWidth {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::I128 => "i128",
            Self::Isize => "isize",
        }
    }

    pub const fn bits_for(self, ptr_width: PtrWidth) -> u32 {
        match self {
            Self::I8 => 8,
            Self::I16 => 16,
            Self::I32 => 32,
            Self::I64 => 64,
            Self::I128 => 128,
            Self::Isize => ptr_width.bits(),
        }
    }

    pub const fn bits(self) -> u32 {
        self.bits_for(PtrWidth::P64)
    }

    pub const fn mask_for(self, ptr_width: PtrWidth) -> u128 {
        let b = self.bits_for(ptr_width);
        if b == 128 { u128::MAX } else { (1u128 << b) - 1 }
    }

    pub const fn mask(self) -> u128 {
        self.mask_for(PtrWidth::P64)
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "i8" => Ok(Self::I8),
            "i16" => Ok(Self::I16),
            "i32" => Ok(Self::I32),
            "i64" => Ok(Self::I64),
            "i128" => Ok(Self::I128),
            "isize" => Ok(Self::Isize),
            other => Err(format!("invalid int width `{other}`")),
        }
    }
}

/// Signedness-paired integer type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntTy {
    pub width: IntWidth,
    pub signed: bool,
}

impl IntTy {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("signed".to_owned(), JsonValue::Bool(self.signed));
        m.insert("width".to_owned(), j_str(self.width.as_str()));
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "int_ty")?;
        check_allowed_keys(obj, &["signed", "width"], "int_ty")?;
        Ok(Self {
            width: IntWidth::parse(req_str(obj, "width", "int_ty")?)?,
            signed: req_bool(obj, "signed", "int_ty")?,
        })
    }
}

/// Mutability mirroring `Trusted.MirAst.Mutability`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mutability {
    Not,
    Mut,
}

impl Mutability {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Not => "not",
            Self::Mut => "mut",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "not" => Ok(Self::Not),
            "mut" => Ok(Self::Mut),
            other => Err(format!("invalid mutability `{other}`")),
        }
    }
}

/// Struct layout metadata mirroring `Trusted.MirAst.StructLayout`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructLayout {
    pub id: u32,
    pub size: u64,
    pub align_log2: u32,
    pub field_offsets: Vec<u64>,
}

impl StructLayout {
    pub fn validate(&self) -> Result<(), String> {
        self.validate_with_limits(PtrWidth::P64, MAX_ALIGN_LOG2)
    }

    pub fn validate_with_max_align(&self, max_align_log2: u32) -> Result<(), String> {
        self.validate_with_limits(PtrWidth::P64, max_align_log2)
    }

    pub fn validate_with_limits(
        &self,
        ptr_width: PtrWidth,
        max_align_log2: u32,
    ) -> Result<(), String> {
        let max_isize = ptr_width.max_isize_bytes();
        if self.size > max_isize {
            return Err(format!(
                "struct layout size {} exceeds {}-bit target max_isize_bytes ({max_isize})",
                self.size,
                ptr_width.bits()
            ));
        }
        if max_align_log2 > MAX_ALIGN_LOG2 {
            return Err(format!(
                "target max_align_log2 {max_align_log2} exceeds MAX_ALIGN_LOG2 ({MAX_ALIGN_LOG2})"
            ));
        }
        if self.align_log2 > max_align_log2 {
            return Err(format!(
                "struct layout align_log2 {} exceeds target max_align_log2 {max_align_log2}",
                self.align_log2
            ));
        }
        let align = 1u64 << self.align_log2;
        if !self.size.is_multiple_of(align) {
            return Err(format!(
                "struct layout size {} is not a multiple of alignment {align} (2^{})",
                self.size, self.align_log2
            ));
        }
        for (i, &offset) in self.field_offsets.iter().enumerate() {
            if offset > self.size {
                return Err(format!(
                    "struct layout field_offsets[{i}] ({offset}) exceeds struct size {}",
                    self.size
                ));
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("align_log2".to_owned(), j_u32(self.align_log2));
        m.insert("field_offsets".to_owned(), j_u64_vec(&self.field_offsets));
        m.insert("id".to_owned(), j_u32(self.id));
        m.insert("size".to_owned(), j_u64(self.size));
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "struct_layout")?;
        check_allowed_keys(obj, &["align_log2", "field_offsets", "id", "size"], "struct_layout")?;
        let out = Self {
            id: req_u32(obj, "id", "struct_layout")?,
            size: req_u64(obj, "size", "struct_layout")?,
            align_log2: req_u32(obj, "align_log2", "struct_layout")?,
            field_offsets: req_u64_vec(obj, "field_offsets", "struct_layout")?,
        };
        out.validate()?;
        Ok(out)
    }
}

/// Fieldless enum tag representation mirroring `Trusted.MirAst.EnumTagRepr`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnumTagRepr {
    ZeroSized,
    Scalar(IntTy),
}

impl EnumTagRepr {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        match self {
            Self::ZeroSized => {
                m.insert("kind".to_owned(), j_str("zero_sized"));
            }
            Self::Scalar(ity) => {
                m.insert("int_ty".to_owned(), ity.to_json());
                m.insert("kind".to_owned(), j_str("scalar"));
            }
        }
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "enum_tag_repr")?;
        match req_str(obj, "kind", "enum_tag_repr")? {
            "zero_sized" => {
                check_allowed_keys(obj, &["kind"], "enum_tag_repr")?;
                Ok(Self::ZeroSized)
            }
            "scalar" => {
                check_allowed_keys(obj, &["int_ty", "kind"], "enum_tag_repr")?;
                Ok(Self::Scalar(IntTy::from_json(req_field(obj, "int_ty", "enum_tag_repr")?)?))
            }
            other => Err(format!("invalid enum_tag_repr.kind `{other}`")),
        }
    }
}

/// Recover discriminant bits from raw tag bits as `rustc` does for
/// `TagEncoding::Direct` ("Cast bits from tag layout to discriminant layout",
/// sign-extending when the tag primitive is signed and then truncating to the
/// discriminant width), mirroring `Trusted.MirSemantics.tagBitsToDiscrBits`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/discriminant.rs#L95-L96
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/cast.rs#L266-L286
fn tag_bits_to_discr_bits_for(
    tag: IntTy,
    discr_width: IntWidth,
    ptr_width: PtrWidth,
    raw_tag: u128,
) -> u128 {
    let tag_bits = tag.width.bits_for(ptr_width);
    let masked_tag = raw_tag & tag.width.mask_for(ptr_width);
    let extended = if tag.signed {
        let shift = 128 - tag_bits;
        (((masked_tag << shift) as i128) >> shift) as u128
    } else {
        masked_tag
    };
    extended & discr_width.mask_for(ptr_width)
}

fn scalar_tag_round_trips_for(
    tag: IntTy,
    discr_width: IntWidth,
    discriminants: &[u128],
    ptr_width: PtrWidth,
) -> bool {
    let discr_mask = discr_width.mask_for(ptr_width);
    let tag_mask = tag.width.mask_for(ptr_width);
    discriminants.iter().all(|&d| {
        d <= discr_mask
            && tag_bits_to_discr_bits_for(tag, discr_width, ptr_width, d & tag_mask) == d
    })
}

/// Validated fieldless enum descriptor mirroring `Trusted.MirAst.EnumTy` and
/// `Trusted.MirSemantics.enumAdmitted`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnumTy {
    id: u32,
    discr: IntTy,
    tag_repr: EnumTagRepr,
    discriminants: Vec<u128>,
}

impl EnumTy {
    pub fn try_new(
        id: u32,
        discr: IntTy,
        tag_repr: EnumTagRepr,
        discriminants: Vec<u128>,
    ) -> Result<Self, String> {
        if discriminants.is_empty() {
            return Err("enum must have at least one variant".to_owned());
        }
        if u64::try_from(discriminants.len()).unwrap_or(u64::MAX) >= (1u64 << 32) {
            return Err("enum variant count is at or above 2^32".to_owned());
        }
        let mask = discr.width.mask();
        let mut seen = BTreeSet::new();
        for &d in &discriminants {
            if d > mask {
                return Err(format!(
                    "enum discriminant {d} exceeds width {}",
                    discr.width.as_str()
                ));
            }
            if !seen.insert(d) {
                return Err(format!("duplicate enum discriminant {d}"));
            }
        }
        match tag_repr {
            EnumTagRepr::ZeroSized => {
                if discriminants.len() != 1 {
                    return Err("zero-sized enum tag requires exactly one variant".to_owned());
                }
            }
            EnumTagRepr::Scalar(tag) => {
                let ok = if discr.width == IntWidth::Isize || tag.width == IntWidth::Isize {
                    scalar_tag_round_trips_for(tag, discr.width, &discriminants, PtrWidth::P64)
                        || scalar_tag_round_trips_for(
                            tag,
                            discr.width,
                            &discriminants,
                            PtrWidth::P32,
                        )
                } else {
                    scalar_tag_round_trips_for(tag, discr.width, &discriminants, PtrWidth::P64)
                };
                if !ok {
                    return Err(
                        "enum discriminant does not round-trip through its tag representation"
                            .to_owned(),
                    );
                }
            }
        }
        Ok(Self { id, discr, tag_repr, discriminants })
    }

    pub fn validate_with_ptr_width(&self, ptr_width: PtrWidth) -> Result<(), String> {
        if u64::try_from(self.discriminants.len()).unwrap_or(u64::MAX) >= (1u64 << 32) {
            return Err("enum variant count is at or above 2^32".to_owned());
        }
        let mask = self.discr.width.mask_for(ptr_width);
        for &d in &self.discriminants {
            if d > mask {
                return Err(format!(
                    "enum discriminant {d} exceeds width {} ({}-bit target)",
                    self.discr.width.as_str(),
                    ptr_width.bits()
                ));
            }
        }
        if let EnumTagRepr::Scalar(tag) = self.tag_repr
            && !scalar_tag_round_trips_for(tag, self.discr.width, &self.discriminants, ptr_width)
        {
            return Err(format!(
                "enum discriminant does not round-trip through its tag representation ({}-bit target)",
                ptr_width.bits()
            ));
        }
        Ok(())
    }

    pub fn id(&self) -> u32 {
        self.id
    }

    pub fn discr(&self) -> IntTy {
        self.discr
    }

    pub fn tag_repr(&self) -> EnumTagRepr {
        self.tag_repr
    }

    pub fn discriminants(&self) -> &[u128] {
        &self.discriminants
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("discr".to_owned(), self.discr.to_json());
        m.insert(
            "discriminants".to_owned(),
            JsonValue::Array(
                self.discriminants.iter().map(|d| JsonValue::Str(d.to_string())).collect(),
            ),
        );
        m.insert("id".to_owned(), j_u32(self.id));
        m.insert("tag_repr".to_owned(), self.tag_repr.to_json());
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "enum_ty")?;
        check_allowed_keys(obj, &["discr", "discriminants", "id", "tag_repr"], "enum_ty")?;
        let id = req_u32(obj, "id", "enum_ty")?;
        let discr = IntTy::from_json(req_field(obj, "discr", "enum_ty")?)?;
        let tag_repr = EnumTagRepr::from_json(req_field(obj, "tag_repr", "enum_ty")?)?;
        let raw_discrs = req_arr(obj, "discriminants", "enum_ty")?;
        let mut discriminants = Vec::with_capacity(raw_discrs.len());
        for (i, item) in raw_discrs.iter().enumerate() {
            let s = item
                .as_str()
                .ok_or_else(|| format!("enum_ty.discriminants[{i}]: expected decimal string"))?;
            discriminants.push(parse_u128_decimal(s, "enum_ty.discriminants")?);
        }
        Self::try_new(id, discr, tag_repr, discriminants)
    }
}

/// Phase-1a core MIR type subset (scaffold version 1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MirTy {
    Bool,
    Char,
    Ordering,
    Unit,
    Never,
    Int(IntTy),
    Tuple(Vec<MirTy>),
    Ref { mutability: Mutability, pointee: Box<MirTy> },
    RawPtr { mutability: Mutability, pointee: Box<MirTy> },
    Slice(Box<MirTy>),
    Str,
    Array { elem: Box<MirTy>, len: u64 },
    Option(Box<MirTy>),
    Struct { layout: StructLayout, fields: Vec<MirTy> },
    Enum(EnumTy),
    Unsupported(String),
}

impl MirTy {
    pub fn validate_with_max_align(&self, max_align_log2: u32) -> Result<(), String> {
        self.validate_with_limits(PtrWidth::P64, max_align_log2)
    }

    pub fn validate_with_limits(
        &self,
        ptr_width: PtrWidth,
        max_align_log2: u32,
    ) -> Result<(), String> {
        match self {
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Str
            | Self::Int(_)
            | Self::Unsupported(_) => Ok(()),
            Self::Enum(enum_ty) => enum_ty.validate_with_ptr_width(ptr_width),
            Self::Tuple(fields) => {
                for f in fields {
                    f.validate_with_limits(ptr_width, max_align_log2)?;
                }
                Ok(())
            }
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } => {
                pointee.validate_with_limits(ptr_width, max_align_log2)
            }
            Self::Slice(elem) | Self::Array { elem, .. } | Self::Option(elem) => {
                elem.validate_with_limits(ptr_width, max_align_log2)
            }
            Self::Struct { layout, fields } => {
                layout.validate_with_limits(ptr_width, max_align_log2)?;
                if layout.field_offsets.len() != fields.len() {
                    return Err(format!(
                        "struct layout field_offsets length {} != fields length {}",
                        layout.field_offsets.len(),
                        fields.len()
                    ));
                }
                for f in fields {
                    f.validate_with_limits(ptr_width, max_align_log2)?;
                }
                Ok(())
            }
        }
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        match self {
            Self::Bool => {
                m.insert("kind".to_owned(), j_str("bool"));
            }
            Self::Char => {
                m.insert("kind".to_owned(), j_str("char"));
            }
            Self::Ordering => {
                m.insert("kind".to_owned(), j_str("ordering"));
            }
            Self::Unit => {
                m.insert("kind".to_owned(), j_str("unit"));
            }
            Self::Never => {
                m.insert("kind".to_owned(), j_str("never"));
            }
            Self::Str => {
                m.insert("kind".to_owned(), j_str("str"));
            }
            Self::Int(ity) => {
                m.insert("int_ty".to_owned(), ity.to_json());
                m.insert("kind".to_owned(), j_str("int"));
            }
            Self::Tuple(fields) => {
                m.insert(
                    "fields".to_owned(),
                    JsonValue::Array(fields.iter().map(Self::to_json).collect()),
                );
                m.insert("kind".to_owned(), j_str("tuple"));
            }
            Self::Ref { mutability, pointee } => {
                m.insert("kind".to_owned(), j_str("ref"));
                m.insert("mutability".to_owned(), j_str(mutability.as_str()));
                m.insert("pointee".to_owned(), pointee.to_json());
            }
            Self::RawPtr { mutability, pointee } => {
                m.insert("kind".to_owned(), j_str("raw_ptr"));
                m.insert("mutability".to_owned(), j_str(mutability.as_str()));
                m.insert("pointee".to_owned(), pointee.to_json());
            }
            Self::Slice(elem) => {
                m.insert("elem".to_owned(), elem.to_json());
                m.insert("kind".to_owned(), j_str("slice"));
            }
            Self::Array { elem, len } => {
                m.insert("elem".to_owned(), elem.to_json());
                m.insert("kind".to_owned(), j_str("array"));
                m.insert("len".to_owned(), j_u64(*len));
            }
            Self::Option(elem) => {
                m.insert("elem".to_owned(), elem.to_json());
                m.insert("kind".to_owned(), j_str("option"));
            }
            Self::Struct { layout, fields } => {
                m.insert(
                    "fields".to_owned(),
                    JsonValue::Array(fields.iter().map(Self::to_json).collect()),
                );
                m.insert("kind".to_owned(), j_str("struct"));
                m.insert("layout".to_owned(), layout.to_json());
            }
            Self::Enum(e) => {
                m.insert("enum_ty".to_owned(), e.to_json());
                m.insert("kind".to_owned(), j_str("enum"));
            }
            Self::Unsupported(reason) => {
                m.insert("kind".to_owned(), j_str("unsupported"));
                m.insert("reason".to_owned(), j_str(reason));
            }
        }
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "mir_ty")?;
        match req_str(obj, "kind", "mir_ty")? {
            "bool" => {
                check_allowed_keys(obj, &["kind"], "mir_ty")?;
                Ok(Self::Bool)
            }
            "char" => {
                check_allowed_keys(obj, &["kind"], "mir_ty")?;
                Ok(Self::Char)
            }
            "ordering" => {
                check_allowed_keys(obj, &["kind"], "mir_ty")?;
                Ok(Self::Ordering)
            }
            "unit" => {
                check_allowed_keys(obj, &["kind"], "mir_ty")?;
                Ok(Self::Unit)
            }
            "never" => {
                check_allowed_keys(obj, &["kind"], "mir_ty")?;
                Ok(Self::Never)
            }
            "str" => {
                check_allowed_keys(obj, &["kind"], "mir_ty")?;
                Ok(Self::Str)
            }
            "int" => {
                check_allowed_keys(obj, &["int_ty", "kind"], "mir_ty")?;
                Ok(Self::Int(IntTy::from_json(req_field(obj, "int_ty", "mir_ty")?)?))
            }
            "tuple" => {
                check_allowed_keys(obj, &["fields", "kind"], "mir_ty")?;
                let fields = req_arr(obj, "fields", "mir_ty")?
                    .iter()
                    .map(Self::from_json)
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Self::Tuple(fields))
            }
            "ref" => {
                check_allowed_keys(obj, &["kind", "mutability", "pointee"], "mir_ty")?;
                Ok(Self::Ref {
                    mutability: Mutability::parse(req_str(obj, "mutability", "mir_ty")?)?,
                    pointee: Box::new(Self::from_json(req_field(obj, "pointee", "mir_ty")?)?),
                })
            }
            "raw_ptr" => {
                check_allowed_keys(obj, &["kind", "mutability", "pointee"], "mir_ty")?;
                Ok(Self::RawPtr {
                    mutability: Mutability::parse(req_str(obj, "mutability", "mir_ty")?)?,
                    pointee: Box::new(Self::from_json(req_field(obj, "pointee", "mir_ty")?)?),
                })
            }
            "slice" => {
                check_allowed_keys(obj, &["elem", "kind"], "mir_ty")?;
                Ok(Self::Slice(Box::new(Self::from_json(req_field(obj, "elem", "mir_ty")?)?)))
            }
            "array" => {
                check_allowed_keys(obj, &["elem", "kind", "len"], "mir_ty")?;
                Ok(Self::Array {
                    elem: Box::new(Self::from_json(req_field(obj, "elem", "mir_ty")?)?),
                    len: req_u64(obj, "len", "mir_ty")?,
                })
            }
            "option" => {
                check_allowed_keys(obj, &["elem", "kind"], "mir_ty")?;
                Ok(Self::Option(Box::new(Self::from_json(req_field(obj, "elem", "mir_ty")?)?)))
            }
            "struct" => {
                check_allowed_keys(obj, &["fields", "kind", "layout"], "mir_ty")?;
                let layout = StructLayout::from_json(req_field(obj, "layout", "mir_ty")?)?;
                let fields = req_arr(obj, "fields", "mir_ty")?
                    .iter()
                    .map(Self::from_json)
                    .collect::<Result<Vec<_>, _>>()?;
                if layout.field_offsets.len() != fields.len() {
                    return Err(format!(
                        "struct layout has {} offsets for {} fields",
                        layout.field_offsets.len(),
                        fields.len()
                    ));
                }
                Ok(Self::Struct { layout, fields })
            }
            "enum" => {
                check_allowed_keys(obj, &["enum_ty", "kind"], "mir_ty")?;
                Ok(Self::Enum(EnumTy::from_json(req_field(obj, "enum_ty", "mir_ty")?)?))
            }
            "unsupported" => {
                check_allowed_keys(obj, &["kind", "reason"], "mir_ty")?;
                Ok(Self::Unsupported(req_str(obj, "reason", "mir_ty")?.to_owned()))
            }
            other => Err(format!("invalid mir_ty.kind `{other}`")),
        }
    }
}

/// Phase-1a core place projection element subset.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PlaceElem {
    Deref,
    Field { index: u32, ty: MirTy },
    Index(u32),
    Downcast(u32),
}

impl PlaceElem {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        match self {
            Self::Deref => {
                m.insert("kind".to_owned(), j_str("deref"));
            }
            Self::Field { index, ty } => {
                m.insert("index".to_owned(), j_u32(*index));
                m.insert("kind".to_owned(), j_str("field"));
                m.insert("ty".to_owned(), ty.to_json());
            }
            Self::Index(local) => {
                m.insert("kind".to_owned(), j_str("index"));
                m.insert("local".to_owned(), j_u32(*local));
            }
            Self::Downcast(variant) => {
                m.insert("kind".to_owned(), j_str("downcast"));
                m.insert("variant".to_owned(), j_u32(*variant));
            }
        }
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "place_elem")?;
        match req_str(obj, "kind", "place_elem")? {
            "deref" => {
                check_allowed_keys(obj, &["kind"], "place_elem")?;
                Ok(Self::Deref)
            }
            "field" => {
                check_allowed_keys(obj, &["index", "kind", "ty"], "place_elem")?;
                Ok(Self::Field {
                    index: req_u32(obj, "index", "place_elem")?,
                    ty: MirTy::from_json(req_field(obj, "ty", "place_elem")?)?,
                })
            }
            "index" => {
                check_allowed_keys(obj, &["kind", "local"], "place_elem")?;
                Ok(Self::Index(req_u32(obj, "local", "place_elem")?))
            }
            "downcast" => {
                check_allowed_keys(obj, &["kind", "variant"], "place_elem")?;
                Ok(Self::Downcast(req_u32(obj, "variant", "place_elem")?))
            }
            other => Err(format!("invalid place_elem.kind `{other}`")),
        }
    }
}

/// MIR place (`local` + projection chain).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub local: u32,
    pub projection: Vec<PlaceElem>,
}

impl Place {
    pub fn validate(&self, local_count: usize, max_align_log2: u32) -> Result<(), String> {
        self.validate_with_limits(local_count, PtrWidth::P64, max_align_log2)
    }

    pub fn validate_with_limits(
        &self,
        local_count: usize,
        ptr_width: PtrWidth,
        max_align_log2: u32,
    ) -> Result<(), String> {
        if (self.local as usize) >= local_count {
            return Err(format!(
                "place local {} out of bounds for {local_count} locals",
                self.local
            ));
        }
        for elem in &self.projection {
            match elem {
                PlaceElem::Deref | PlaceElem::Downcast(_) => {}
                PlaceElem::Field { ty, .. } => {
                    ty.validate_with_limits(ptr_width, max_align_log2)?
                }
                PlaceElem::Index(idx_local) => {
                    if (*idx_local as usize) >= local_count {
                        return Err(format!(
                            "place index local {idx_local} out of bounds for {local_count} locals"
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("local".to_owned(), j_u32(self.local));
        m.insert(
            "projection".to_owned(),
            JsonValue::Array(self.projection.iter().map(PlaceElem::to_json).collect()),
        );
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "place")?;
        check_allowed_keys(obj, &["local", "projection"], "place")?;
        let projection = req_arr(obj, "projection", "place")?
            .iter()
            .map(PlaceElem::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self { local: req_u32(obj, "local", "place")?, projection })
    }
}

/// Scalar constant literal using decimal strings for 128-bit payloads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstLit {
    Bool(bool),
    Unit,
    Scalar { ty: IntTy, bits: u128 },
    Unsupported(String),
}

impl ConstLit {
    pub fn validate(&self) -> Result<(), String> {
        self.validate_with_ptr_width(PtrWidth::P64)
    }

    pub fn validate_with_ptr_width(&self, ptr_width: PtrWidth) -> Result<(), String> {
        if let Self::Scalar { ty, bits } = self
            && *bits > ty.width.mask_for(ptr_width)
        {
            return Err(format!(
                "const_lit scalar bits {bits} exceed width {} ({}-bit target)",
                ty.width.as_str(),
                ptr_width.bits()
            ));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        match self {
            Self::Bool(b) => {
                m.insert("kind".to_owned(), j_str("bool"));
                m.insert("value".to_owned(), JsonValue::Bool(*b));
            }
            Self::Unit => {
                m.insert("kind".to_owned(), j_str("unit"));
            }
            Self::Scalar { ty, bits } => {
                m.insert("bits".to_owned(), JsonValue::Str(bits.to_string()));
                m.insert("kind".to_owned(), j_str("scalar"));
                m.insert("ty".to_owned(), ty.to_json());
            }
            Self::Unsupported(reason) => {
                m.insert("kind".to_owned(), j_str("unsupported"));
                m.insert("reason".to_owned(), j_str(reason));
            }
        }
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "const_lit")?;
        match req_str(obj, "kind", "const_lit")? {
            "bool" => {
                check_allowed_keys(obj, &["kind", "value"], "const_lit")?;
                Ok(Self::Bool(req_bool(obj, "value", "const_lit")?))
            }
            "unit" => {
                check_allowed_keys(obj, &["kind"], "const_lit")?;
                Ok(Self::Unit)
            }
            "scalar" => {
                check_allowed_keys(obj, &["bits", "kind", "ty"], "const_lit")?;
                let ty = IntTy::from_json(req_field(obj, "ty", "const_lit")?)?;
                let bits =
                    parse_u128_decimal(req_str(obj, "bits", "const_lit")?, "const_lit.bits")?;
                if bits > ty.width.mask() {
                    return Err(format!(
                        "const_lit scalar bits {bits} exceed width {}",
                        ty.width.as_str()
                    ));
                }
                Ok(Self::Scalar { ty, bits })
            }
            "unsupported" => {
                check_allowed_keys(obj, &["kind", "reason"], "const_lit")?;
                Ok(Self::Unsupported(req_str(obj, "reason", "const_lit")?.to_owned()))
            }
            other => Err(format!("invalid const_lit.kind `{other}`")),
        }
    }
}

/// MIR operand (`copy`, `move`, or `constant`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Operand {
    Copy(Place),
    Move(Place),
    Constant(ConstLit),
}

impl Operand {
    pub fn validate(&self, local_count: usize, max_align_log2: u32) -> Result<(), String> {
        self.validate_with_limits(local_count, PtrWidth::P64, max_align_log2)
    }

    pub fn validate_with_limits(
        &self,
        local_count: usize,
        ptr_width: PtrWidth,
        max_align_log2: u32,
    ) -> Result<(), String> {
        match self {
            Self::Copy(p) | Self::Move(p) => {
                p.validate_with_limits(local_count, ptr_width, max_align_log2)
            }
            Self::Constant(c) => c.validate_with_ptr_width(ptr_width),
        }
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        match self {
            Self::Copy(p) => {
                m.insert("kind".to_owned(), j_str("copy"));
                m.insert("place".to_owned(), p.to_json());
            }
            Self::Move(p) => {
                m.insert("kind".to_owned(), j_str("move"));
                m.insert("place".to_owned(), p.to_json());
            }
            Self::Constant(c) => {
                m.insert("const".to_owned(), c.to_json());
                m.insert("kind".to_owned(), j_str("constant"));
            }
        }
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "operand")?;
        match req_str(obj, "kind", "operand")? {
            "copy" => {
                check_allowed_keys(obj, &["kind", "place"], "operand")?;
                Ok(Self::Copy(Place::from_json(req_field(obj, "place", "operand")?)?))
            }
            "move" => {
                check_allowed_keys(obj, &["kind", "place"], "operand")?;
                Ok(Self::Move(Place::from_json(req_field(obj, "place", "operand")?)?))
            }
            "constant" => {
                check_allowed_keys(obj, &["const", "kind"], "operand")?;
                Ok(Self::Constant(ConstLit::from_json(req_field(obj, "const", "operand")?)?))
            }
            other => Err(format!("invalid operand.kind `{other}`")),
        }
    }
}

/// Phase-1a core MIR binary operator subset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    AddUnchecked,
    Sub,
    SubUnchecked,
    Mul,
    MulUnchecked,
    Div,
    Rem,
    BitXor,
    BitAnd,
    BitOr,
    Shl,
    Shr,
    Eq,
    Lt,
    Le,
    Ne,
    Ge,
    Gt,
    AddWithOverflow,
    SubWithOverflow,
    MulWithOverflow,
    Cmp,
}

impl BinOp {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::AddUnchecked => "add_unchecked",
            Self::Sub => "sub",
            Self::SubUnchecked => "sub_unchecked",
            Self::Mul => "mul",
            Self::MulUnchecked => "mul_unchecked",
            Self::Div => "div",
            Self::Rem => "rem",
            Self::BitXor => "bit_xor",
            Self::BitAnd => "bit_and",
            Self::BitOr => "bit_or",
            Self::Shl => "shl",
            Self::Shr => "shr",
            Self::Eq => "eq",
            Self::Lt => "lt",
            Self::Le => "le",
            Self::Ne => "ne",
            Self::Ge => "ge",
            Self::Gt => "gt",
            Self::AddWithOverflow => "add_with_overflow",
            Self::SubWithOverflow => "sub_with_overflow",
            Self::MulWithOverflow => "mul_with_overflow",
            Self::Cmp => "cmp",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "add" => Ok(Self::Add),
            "add_unchecked" => Ok(Self::AddUnchecked),
            "sub" => Ok(Self::Sub),
            "sub_unchecked" => Ok(Self::SubUnchecked),
            "mul" => Ok(Self::Mul),
            "mul_unchecked" => Ok(Self::MulUnchecked),
            "div" => Ok(Self::Div),
            "rem" => Ok(Self::Rem),
            "bit_xor" => Ok(Self::BitXor),
            "bit_and" => Ok(Self::BitAnd),
            "bit_or" => Ok(Self::BitOr),
            "shl" => Ok(Self::Shl),
            "shr" => Ok(Self::Shr),
            "eq" => Ok(Self::Eq),
            "lt" => Ok(Self::Lt),
            "le" => Ok(Self::Le),
            "ne" => Ok(Self::Ne),
            "ge" => Ok(Self::Ge),
            "gt" => Ok(Self::Gt),
            "add_with_overflow" => Ok(Self::AddWithOverflow),
            "sub_with_overflow" => Ok(Self::SubWithOverflow),
            "mul_with_overflow" => Ok(Self::MulWithOverflow),
            "cmp" => Ok(Self::Cmp),
            other => Err(format!("invalid bin_op `{other}`")),
        }
    }
}

/// MIR unary operator mirroring `Trusted.MirAst.UnOp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Not,
    Neg,
}

impl UnOp {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Not => "not",
            Self::Neg => "neg",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "not" => Ok(Self::Not),
            "neg" => Ok(Self::Neg),
            other => Err(format!("invalid un_op `{other}`")),
        }
    }
}

/// Phase-1a core MIR cast kind subset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CastKind {
    IntToInt,
    PtrToPtr,
    PointerExposeProvenance,
    PointerWithExposedProvenance,
}

impl CastKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::IntToInt => "int_to_int",
            Self::PtrToPtr => "ptr_to_ptr",
            Self::PointerExposeProvenance => "pointer_expose_provenance",
            Self::PointerWithExposedProvenance => "pointer_with_exposed_provenance",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "int_to_int" => Ok(Self::IntToInt),
            "ptr_to_ptr" => Ok(Self::PtrToPtr),
            "pointer_expose_provenance" => Ok(Self::PointerExposeProvenance),
            "pointer_with_exposed_provenance" => Ok(Self::PointerWithExposedProvenance),
            other => Err(format!("invalid cast_kind `{other}`")),
        }
    }
}

/// Phase-1a core MIR rvalue subset.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rvalue {
    Use(Operand),
    Binary { op: BinOp, lhs: Operand, rhs: Operand },
    Unary { op: UnOp, operand: Operand },
    Cast { kind: CastKind, operand: Operand, ty: MirTy },
    Ref { mutability: Mutability, place: Place },
    Unsupported(String),
}

impl Rvalue {
    pub fn validate(&self, local_count: usize, max_align_log2: u32) -> Result<(), String> {
        self.validate_with_limits(local_count, PtrWidth::P64, max_align_log2)
    }

    pub fn validate_with_limits(
        &self,
        local_count: usize,
        ptr_width: PtrWidth,
        max_align_log2: u32,
    ) -> Result<(), String> {
        match self {
            Self::Use(op) => op.validate_with_limits(local_count, ptr_width, max_align_log2),
            Self::Binary { lhs, rhs, .. } => {
                lhs.validate_with_limits(local_count, ptr_width, max_align_log2)?;
                rhs.validate_with_limits(local_count, ptr_width, max_align_log2)
            }
            Self::Unary { operand, .. } => {
                operand.validate_with_limits(local_count, ptr_width, max_align_log2)
            }
            Self::Cast { operand, ty, .. } => {
                operand.validate_with_limits(local_count, ptr_width, max_align_log2)?;
                ty.validate_with_limits(ptr_width, max_align_log2)
            }
            Self::Ref { place, .. } => {
                place.validate_with_limits(local_count, ptr_width, max_align_log2)
            }
            Self::Unsupported(_) => Ok(()),
        }
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        match self {
            Self::Use(op) => {
                m.insert("kind".to_owned(), j_str("use"));
                m.insert("operand".to_owned(), op.to_json());
            }
            Self::Binary { op, lhs, rhs } => {
                m.insert("kind".to_owned(), j_str("binary"));
                m.insert("lhs".to_owned(), lhs.to_json());
                m.insert("op".to_owned(), j_str(op.as_str()));
                m.insert("rhs".to_owned(), rhs.to_json());
            }
            Self::Unary { op, operand } => {
                m.insert("kind".to_owned(), j_str("unary"));
                m.insert("op".to_owned(), j_str(op.as_str()));
                m.insert("operand".to_owned(), operand.to_json());
            }
            Self::Cast { kind, operand, ty } => {
                m.insert("cast_kind".to_owned(), j_str(kind.as_str()));
                m.insert("kind".to_owned(), j_str("cast"));
                m.insert("operand".to_owned(), operand.to_json());
                m.insert("ty".to_owned(), ty.to_json());
            }
            Self::Ref { mutability, place } => {
                m.insert("kind".to_owned(), j_str("ref"));
                m.insert("mutability".to_owned(), j_str(mutability.as_str()));
                m.insert("place".to_owned(), place.to_json());
            }
            Self::Unsupported(reason) => {
                m.insert("kind".to_owned(), j_str("unsupported"));
                m.insert("reason".to_owned(), j_str(reason));
            }
        }
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "rvalue")?;
        match req_str(obj, "kind", "rvalue")? {
            "use" => {
                check_allowed_keys(obj, &["kind", "operand"], "rvalue")?;
                Ok(Self::Use(Operand::from_json(req_field(obj, "operand", "rvalue")?)?))
            }
            "binary" => {
                check_allowed_keys(obj, &["kind", "lhs", "op", "rhs"], "rvalue")?;
                Ok(Self::Binary {
                    op: BinOp::parse(req_str(obj, "op", "rvalue")?)?,
                    lhs: Operand::from_json(req_field(obj, "lhs", "rvalue")?)?,
                    rhs: Operand::from_json(req_field(obj, "rhs", "rvalue")?)?,
                })
            }
            "unary" => {
                check_allowed_keys(obj, &["kind", "op", "operand"], "rvalue")?;
                Ok(Self::Unary {
                    op: UnOp::parse(req_str(obj, "op", "rvalue")?)?,
                    operand: Operand::from_json(req_field(obj, "operand", "rvalue")?)?,
                })
            }
            "cast" => {
                check_allowed_keys(obj, &["cast_kind", "kind", "operand", "ty"], "rvalue")?;
                Ok(Self::Cast {
                    kind: CastKind::parse(req_str(obj, "cast_kind", "rvalue")?)?,
                    operand: Operand::from_json(req_field(obj, "operand", "rvalue")?)?,
                    ty: MirTy::from_json(req_field(obj, "ty", "rvalue")?)?,
                })
            }
            "ref" => {
                check_allowed_keys(obj, &["kind", "mutability", "place"], "rvalue")?;
                Ok(Self::Ref {
                    mutability: Mutability::parse(req_str(obj, "mutability", "rvalue")?)?,
                    place: Place::from_json(req_field(obj, "place", "rvalue")?)?,
                })
            }
            "unsupported" => {
                check_allowed_keys(obj, &["kind", "reason"], "rvalue")?;
                Ok(Self::Unsupported(req_str(obj, "reason", "rvalue")?.to_owned()))
            }
            other => Err(format!("invalid rvalue.kind `{other}`")),
        }
    }
}

/// Phase-1a core MIR statement subset.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StatementKind {
    Assign { place: Place, rvalue: Rvalue },
    StorageLive(u32),
    StorageDead(u32),
    Nop,
    Unsupported(String),
}

impl StatementKind {
    pub fn validate(&self, local_count: usize, max_align_log2: u32) -> Result<(), String> {
        self.validate_with_limits(local_count, PtrWidth::P64, max_align_log2)
    }

    pub fn validate_with_limits(
        &self,
        local_count: usize,
        ptr_width: PtrWidth,
        max_align_log2: u32,
    ) -> Result<(), String> {
        match self {
            Self::Assign { place, rvalue } => {
                place.validate_with_limits(local_count, ptr_width, max_align_log2)?;
                rvalue.validate_with_limits(local_count, ptr_width, max_align_log2)
            }
            Self::StorageLive(l) => {
                if (*l as usize) >= local_count {
                    return Err(format!(
                        "storage_live local {l} out of bounds for {local_count} locals"
                    ));
                }
                Ok(())
            }
            Self::StorageDead(l) => {
                if (*l as usize) >= local_count {
                    return Err(format!(
                        "storage_dead local {l} out of bounds for {local_count} locals"
                    ));
                }
                Ok(())
            }
            Self::Nop | Self::Unsupported(_) => Ok(()),
        }
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        match self {
            Self::Assign { place, rvalue } => {
                m.insert("kind".to_owned(), j_str("assign"));
                m.insert("place".to_owned(), place.to_json());
                m.insert("rvalue".to_owned(), rvalue.to_json());
            }
            Self::StorageLive(local) => {
                m.insert("kind".to_owned(), j_str("storage_live"));
                m.insert("local".to_owned(), j_u32(*local));
            }
            Self::StorageDead(local) => {
                m.insert("kind".to_owned(), j_str("storage_dead"));
                m.insert("local".to_owned(), j_u32(*local));
            }
            Self::Nop => {
                m.insert("kind".to_owned(), j_str("nop"));
            }
            Self::Unsupported(reason) => {
                m.insert("kind".to_owned(), j_str("unsupported"));
                m.insert("reason".to_owned(), j_str(reason));
            }
        }
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "statement")?;
        match req_str(obj, "kind", "statement")? {
            "assign" => {
                check_allowed_keys(obj, &["kind", "place", "rvalue"], "statement")?;
                Ok(Self::Assign {
                    place: Place::from_json(req_field(obj, "place", "statement")?)?,
                    rvalue: Rvalue::from_json(req_field(obj, "rvalue", "statement")?)?,
                })
            }
            "storage_live" => {
                check_allowed_keys(obj, &["kind", "local"], "statement")?;
                Ok(Self::StorageLive(req_u32(obj, "local", "statement")?))
            }
            "storage_dead" => {
                check_allowed_keys(obj, &["kind", "local"], "statement")?;
                Ok(Self::StorageDead(req_u32(obj, "local", "statement")?))
            }
            "nop" => {
                check_allowed_keys(obj, &["kind"], "statement")?;
                Ok(Self::Nop)
            }
            "unsupported" => {
                check_allowed_keys(obj, &["kind", "reason"], "statement")?;
                Ok(Self::Unsupported(req_str(obj, "reason", "statement")?.to_owned()))
            }
            other => Err(format!("invalid statement.kind `{other}`")),
        }
    }
}

/// Phase-1a core MIR terminator subset.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TerminatorKind {
    Return,
    Goto(u32),
    Unreachable,
    SwitchInt { discr: Operand, targets: Vec<(u128, u32)>, otherwise: u32 },
    Call { callee: String, args: Vec<Operand>, destination: Place, target: Option<u32> },
    Unsupported(String),
}

impl TerminatorKind {
    pub fn validate(
        &self,
        local_count: usize,
        block_count: usize,
        max_align_log2: u32,
    ) -> Result<(), String> {
        self.validate_with_limits(local_count, block_count, PtrWidth::P64, max_align_log2)
    }

    pub fn validate_with_limits(
        &self,
        local_count: usize,
        block_count: usize,
        ptr_width: PtrWidth,
        max_align_log2: u32,
    ) -> Result<(), String> {
        match self {
            Self::Return | Self::Unreachable | Self::Unsupported(_) => Ok(()),
            Self::Goto(bb) => {
                if (*bb as usize) >= block_count {
                    return Err(format!(
                        "goto target block {bb} out of bounds for {block_count} basic blocks"
                    ));
                }
                Ok(())
            }
            Self::SwitchInt { discr, targets, otherwise } => {
                discr.validate_with_limits(local_count, ptr_width, max_align_log2)?;
                if (*otherwise as usize) >= block_count {
                    return Err(format!(
                        "switch_int otherwise block {otherwise} out of bounds for {block_count} basic blocks"
                    ));
                }
                let mut seen_vals = BTreeSet::new();
                for &(val, bb) in targets {
                    if !seen_vals.insert(val) {
                        return Err(format!("duplicate switch_int target value {val}"));
                    }
                    if (bb as usize) >= block_count {
                        return Err(format!(
                            "switch_int target block {bb} out of bounds for {block_count} basic blocks"
                        ));
                    }
                }
                Ok(())
            }
            Self::Call { callee, args, destination, target } => {
                if callee.is_empty() {
                    return Err("call terminator callee must be non-empty".to_owned());
                }
                for arg in args {
                    arg.validate_with_limits(local_count, ptr_width, max_align_log2)?;
                }
                destination.validate_with_limits(local_count, ptr_width, max_align_log2)?;
                if let Some(bb) = target
                    && (*bb as usize) >= block_count
                {
                    return Err(format!(
                        "call target block {bb} out of bounds for {block_count} basic blocks"
                    ));
                }
                Ok(())
            }
        }
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        match self {
            Self::Return => {
                m.insert("kind".to_owned(), j_str("return"));
            }
            Self::Goto(target) => {
                m.insert("kind".to_owned(), j_str("goto"));
                m.insert("target".to_owned(), j_u32(*target));
            }
            Self::Unreachable => {
                m.insert("kind".to_owned(), j_str("unreachable"));
            }
            Self::SwitchInt { discr, targets, otherwise } => {
                m.insert("discr".to_owned(), discr.to_json());
                m.insert("kind".to_owned(), j_str("switch_int"));
                m.insert("otherwise".to_owned(), j_u32(*otherwise));
                m.insert(
                    "targets".to_owned(),
                    JsonValue::Array(
                        targets
                            .iter()
                            .map(|(val, bb)| {
                                JsonValue::Array(vec![JsonValue::Str(val.to_string()), j_u32(*bb)])
                            })
                            .collect(),
                    ),
                );
            }
            Self::Call { callee, args, destination, target } => {
                m.insert(
                    "args".to_owned(),
                    JsonValue::Array(args.iter().map(Operand::to_json).collect()),
                );
                m.insert("callee".to_owned(), j_str(callee));
                m.insert("destination".to_owned(), destination.to_json());
                m.insert("kind".to_owned(), j_str("call"));
                m.insert(
                    "target".to_owned(),
                    match target {
                        Some(bb) => j_u32(*bb),
                        None => JsonValue::Null,
                    },
                );
            }
            Self::Unsupported(reason) => {
                m.insert("kind".to_owned(), j_str("unsupported"));
                m.insert("reason".to_owned(), j_str(reason));
            }
        }
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "terminator")?;
        match req_str(obj, "kind", "terminator")? {
            "return" => {
                check_allowed_keys(obj, &["kind"], "terminator")?;
                Ok(Self::Return)
            }
            "goto" => {
                check_allowed_keys(obj, &["kind", "target"], "terminator")?;
                Ok(Self::Goto(req_u32(obj, "target", "terminator")?))
            }
            "unreachable" => {
                check_allowed_keys(obj, &["kind"], "terminator")?;
                Ok(Self::Unreachable)
            }
            "switch_int" => {
                check_allowed_keys(obj, &["discr", "kind", "otherwise", "targets"], "terminator")?;
                let raw_targets = req_arr(obj, "targets", "terminator")?;
                let mut targets = Vec::with_capacity(raw_targets.len());
                for (i, item) in raw_targets.iter().enumerate() {
                    let pair = item.as_array().ok_or_else(|| {
                        format!("terminator.targets[{i}]: expected [val_str, bb] pair")
                    })?;
                    if pair.len() != 2 {
                        return Err(format!("terminator.targets[{i}]: expected 2 elements"));
                    }
                    let val_s = pair[0].as_str().ok_or_else(|| {
                        format!("terminator.targets[{i}][0]: expected decimal string")
                    })?;
                    let val = parse_u128_decimal(val_s, "terminator.targets")?;
                    let bb_u64 = pair[1].as_u64().ok_or_else(|| {
                        format!("terminator.targets[{i}][1]: expected unsigned block index")
                    })?;
                    let bb = u32::try_from(bb_u64).map_err(|_| {
                        format!("terminator.targets[{i}][1]: block index exceeds u32::MAX")
                    })?;
                    targets.push((val, bb));
                }
                Ok(Self::SwitchInt {
                    discr: Operand::from_json(req_field(obj, "discr", "terminator")?)?,
                    targets,
                    otherwise: req_u32(obj, "otherwise", "terminator")?,
                })
            }
            "call" => {
                check_allowed_keys(
                    obj,
                    &["args", "callee", "destination", "kind", "target"],
                    "terminator",
                )?;
                let args = req_arr(obj, "args", "terminator")?
                    .iter()
                    .map(Operand::from_json)
                    .collect::<Result<Vec<_>, _>>()?;
                let target = match req_field(obj, "target", "terminator")? {
                    JsonValue::Null => None,
                    other => {
                        let bb = other.as_u64().ok_or_else(|| {
                            "terminator.target: expected unsigned integer or null".to_owned()
                        })?;
                        Some(u32::try_from(bb).map_err(|_| "terminator.target exceeds u32::MAX")?)
                    }
                };
                Ok(Self::Call {
                    callee: req_str(obj, "callee", "terminator")?.to_owned(),
                    args,
                    destination: Place::from_json(req_field(obj, "destination", "terminator")?)?,
                    target,
                })
            }
            "unsupported" => {
                check_allowed_keys(obj, &["kind", "reason"], "terminator")?;
                Ok(Self::Unsupported(req_str(obj, "reason", "terminator")?.to_owned()))
            }
            other => Err(format!("invalid terminator.kind `{other}`")),
        }
    }
}

/// Phase-1a scaffold MIR basic block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BasicBlock {
    pub statements: Vec<StatementKind>,
    pub terminator: TerminatorKind,
    pub cleanup: bool,
}

impl BasicBlock {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("cleanup".to_owned(), JsonValue::Bool(self.cleanup));
        m.insert(
            "statements".to_owned(),
            JsonValue::Array(self.statements.iter().map(StatementKind::to_json).collect()),
        );
        m.insert("terminator".to_owned(), self.terminator.to_json());
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "basic_block")?;
        check_allowed_keys(obj, &["cleanup", "statements", "terminator"], "basic_block")?;
        let statements = req_arr(obj, "statements", "basic_block")?
            .iter()
            .map(StatementKind::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            statements,
            terminator: TerminatorKind::from_json(req_field(obj, "terminator", "basic_block")?)?,
            cleanup: req_bool(obj, "cleanup", "basic_block")?,
        })
    }
}

/// Phase-1a scaffold MIR function body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Body {
    pub identity: String,
    pub argument_count: u32,
    pub locals: Vec<MirTy>,
    pub basic_blocks: Vec<BasicBlock>,
    pub is_unsafe: bool,
    pub is_external: bool,
}

impl Body {
    pub fn validate(&self) -> Result<(), String> {
        self.validate_with_limits(PtrWidth::P64, MAX_ALIGN_LOG2)
    }

    pub fn validate_with_profile(&self, profile: &TargetLayoutProfile) -> Result<(), String> {
        self.validate_with_limits(profile.ptr_width, profile.max_align_log2)
    }

    fn validate_with_limits(&self, ptr_width: PtrWidth, max_align_log2: u32) -> Result<(), String> {
        if self.identity.is_empty() {
            return Err("body.identity must be non-empty".to_owned());
        }
        let min_locals = usize::try_from(self.argument_count)
            .ok()
            .and_then(|c| c.checked_add(1))
            .ok_or_else(|| "body.argument_count overflow".to_owned())?;
        if self.locals.len() < min_locals {
            return Err(format!(
                "body `{}` has {} locals, fewer than return + {} args",
                self.identity,
                self.locals.len(),
                self.argument_count
            ));
        }
        if self.is_external && !self.basic_blocks.is_empty() {
            return Err(format!(
                "external stub body `{}` must have empty basic_blocks",
                self.identity
            ));
        }
        for local_ty in &self.locals {
            local_ty.validate_with_limits(ptr_width, max_align_log2)?;
        }
        let local_count = self.locals.len();
        let block_count = self.basic_blocks.len();
        for (bb_idx, bb) in self.basic_blocks.iter().enumerate() {
            for stmt in &bb.statements {
                stmt.validate_with_limits(local_count, ptr_width, max_align_log2)
                    .map_err(|e| format!("body `{}` bb{bb_idx}: {e}", self.identity))?;
            }
            bb.terminator
                .validate_with_limits(local_count, block_count, ptr_width, max_align_log2)
                .map_err(|e| format!("body `{}` bb{bb_idx}: {e}", self.identity))?;
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("argument_count".to_owned(), j_u32(self.argument_count));
        m.insert(
            "basic_blocks".to_owned(),
            JsonValue::Array(self.basic_blocks.iter().map(BasicBlock::to_json).collect()),
        );
        m.insert("identity".to_owned(), j_str(&self.identity));
        m.insert("is_external".to_owned(), JsonValue::Bool(self.is_external));
        m.insert("is_unsafe".to_owned(), JsonValue::Bool(self.is_unsafe));
        m.insert(
            "locals".to_owned(),
            JsonValue::Array(self.locals.iter().map(MirTy::to_json).collect()),
        );
        JsonValue::Object(m)
    }

    fn from_json_unchecked(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "body")?;
        check_allowed_keys(
            obj,
            &["argument_count", "basic_blocks", "identity", "is_external", "is_unsafe", "locals"],
            "body",
        )?;
        let locals = req_arr(obj, "locals", "body")?
            .iter()
            .map(MirTy::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let basic_blocks = req_arr(obj, "basic_blocks", "body")?
            .iter()
            .map(BasicBlock::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            identity: req_str(obj, "identity", "body")?.to_owned(),
            argument_count: req_u32(obj, "argument_count", "body")?,
            locals,
            basic_blocks,
            is_unsafe: req_bool(obj, "is_unsafe", "body")?,
            is_external: req_bool(obj, "is_external", "body")?,
        })
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let out = Self::from_json_unchecked(v)?;
        out.validate()?;
        Ok(out)
    }

    pub fn from_json_with_profile(
        v: &JsonValue,
        profile: &TargetLayoutProfile,
    ) -> Result<Self, String> {
        let out = Self::from_json_unchecked(v)?;
        out.validate_with_profile(profile)?;
        Ok(out)
    }
}

/// Capture scope mirroring `Trusted.MirAst.ProgramScope`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProgramScope {
    Unit,
    Crate,
}

impl ProgramScope {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Unit => "unit",
            Self::Crate => "crate",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "unit" => Ok(Self::Unit),
            "crate" => Ok(Self::Crate),
            other => Err(format!("invalid program_scope `{other}`")),
        }
    }
}

/// Phase-1a core MIR program container (scaffold version
/// [`MIR_IR_AST_SCAFFOLD_VERSION`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub schema_version: u64,
    pub scope: ProgramScope,
    pub target_profile: TargetLayoutProfile,
    pub bodies: Vec<Body>,
}

impl Program {
    pub fn validate(&self) -> Result<(), String> {
        if self.schema_version != MIR_IR_AST_SCAFFOLD_VERSION {
            return Err(format!(
                "unsupported mir-ir ast scaffold schema_version {} (expected {MIR_IR_AST_SCAFFOLD_VERSION})",
                self.schema_version
            ));
        }
        self.target_profile.validate()?;
        let mut seen = BTreeSet::new();
        for body in &self.bodies {
            body.validate_with_profile(&self.target_profile)?;
            if !seen.insert(body.identity.as_str()) {
                return Err(format!("duplicate body identity `{}` in program", body.identity));
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert(
            "bodies".to_owned(),
            JsonValue::Array(self.bodies.iter().map(Body::to_json).collect()),
        );
        m.insert("schema_version".to_owned(), j_u64(self.schema_version));
        m.insert("scope".to_owned(), j_str(self.scope.as_str()));
        m.insert("target_profile".to_owned(), self.target_profile.to_json());
        JsonValue::Object(m)
    }

    pub fn to_canonical_json(&self) -> String {
        self.to_json().to_canonical_json()
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "program")?;
        check_allowed_keys(
            obj,
            &["bodies", "schema_version", "scope", "target_profile"],
            "program",
        )?;
        let schema_version = req_u64(obj, "schema_version", "program")?;
        let scope = ProgramScope::parse(req_str(obj, "scope", "program")?)?;
        let target_profile =
            TargetLayoutProfile::from_json(req_field(obj, "target_profile", "program")?)?;
        let bodies = req_arr(obj, "bodies", "program")?
            .iter()
            .map(|b| Body::from_json_with_profile(b, &target_profile))
            .collect::<Result<Vec<_>, _>>()?;
        let out = Self { schema_version, scope, target_profile, bodies };
        out.validate()?;
        Ok(out)
    }

    pub fn from_json_str(input: &str) -> Result<Self, String> {
        let val = parse_json(input)?;
        Self::from_json(&val)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lp64_profile() -> TargetLayoutProfile {
        TargetLayoutProfile {
            ptr_width: PtrWidth::P64,
            endian: TargetEndian::Little,
            aligns: AbiAlignTable {
                i8_align_log2: 0,
                i16_align_log2: 1,
                i32_align_log2: 2,
                i64_align_log2: 3,
                i128_align_log2: 4,
                ptr_align_log2: 3,
                aggregate_align_log2: 0,
            },
            vec_layout: VecHandleLayout { cap_word_idx: 0, ptr_word_idx: 1, len_word_idx: 2 },
            max_align_log2: 29,
        }
    }

    fn sample_program() -> Program {
        let u128_ty = IntTy { width: IntWidth::I128, signed: false };
        let enum_ty = EnumTy::try_new(
            7,
            IntTy { width: IntWidth::I8, signed: false },
            EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: false }),
            vec![0, 1],
        )
        .unwrap();
        Program {
            schema_version: MIR_IR_AST_SCAFFOLD_VERSION,
            scope: ProgramScope::Unit,
            target_profile: lp64_profile(),
            bodies: vec![Body {
                identity: "demo::switch_u128".to_owned(),
                argument_count: 1,
                locals: vec![MirTy::Enum(enum_ty), MirTy::Int(u128_ty)],
                basic_blocks: vec![
                    BasicBlock {
                        statements: vec![StatementKind::Assign {
                            place: Place { local: 0, projection: vec![] },
                            rvalue: Rvalue::Use(Operand::Constant(ConstLit::Scalar {
                                ty: u128_ty,
                                bits: u128::MAX,
                            })),
                        }],
                        terminator: TerminatorKind::SwitchInt {
                            discr: Operand::Copy(Place { local: 1, projection: vec![] }),
                            targets: vec![(u128::MAX, 1)],
                            otherwise: 1,
                        },
                        cleanup: false,
                    },
                    BasicBlock {
                        statements: vec![StatementKind::Nop],
                        terminator: TerminatorKind::Return,
                        cleanup: false,
                    },
                ],
                is_unsafe: false,
                is_external: false,
            }],
        }
    }

    #[test]
    fn mir_ast_program_round_trips_u128_canonically() {
        let prog = sample_program();
        let canonical = prog.to_canonical_json();
        assert!(canonical.contains("340282366920938463463374607431768211455"));
        let parsed = Program::from_json_str(&canonical).unwrap();
        assert_eq!(parsed, prog);
        assert_eq!(parsed.to_canonical_json(), canonical);
    }

    #[test]
    fn mir_ast_rejects_invalid_enum_duplicate_identities_and_bad_vec_layout() {
        let mut dup = sample_program();
        let clone = dup.bodies[0].clone();
        dup.bodies.push(clone);
        assert!(
            Program::from_json(&dup.to_json()).unwrap_err().contains("duplicate body identity")
        );

        let mut bad_vec = sample_program();
        bad_vec.target_profile.vec_layout =
            VecHandleLayout { cap_word_idx: 0, ptr_word_idx: 0, len_word_idx: 2 };
        assert!(Program::from_json(&bad_vec.to_json()).unwrap_err().contains("permutation"));

        let mut bad_align = sample_program();
        bad_align.target_profile.aligns.i8_align_log2 = 1;
        assert!(Program::from_json(&bad_align.to_json()).unwrap_err().contains("abi_align_table"));

        let mut bad_ptr_align = sample_program();
        bad_ptr_align.target_profile.ptr_width = PtrWidth::P32;
        bad_ptr_align.target_profile.aligns.ptr_align_log2 = 3;
        assert!(
            Program::from_json(&bad_ptr_align.to_json()).unwrap_err().contains("abi_align_table")
        );

        let err = EnumTy::try_new(
            1,
            IntTy { width: IntWidth::I8, signed: false },
            EnumTagRepr::ZeroSized,
            vec![0, 1],
        )
        .unwrap_err();
        assert!(err.contains("single variant") || err.contains("one variant"));

        let err = EnumTy::try_new(
            2,
            IntTy { width: IntWidth::I8, signed: false },
            EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: false }),
            vec![256],
        )
        .unwrap_err();
        assert!(err.contains("exceeds width"));

        // Lossy Scalar tag round-trips must fail closed (enumAdmitted).
        let err = EnumTy::try_new(
            3,
            IntTy { width: IntWidth::I32, signed: true },
            EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: false }),
            vec![0, 300],
        )
        .unwrap_err();
        assert!(err.contains("round-trip"), "unexpected error: {err}");

        let err = EnumTy::try_new(
            4,
            IntTy { width: IntWidth::I32, signed: true },
            EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: true }),
            vec![200],
        )
        .unwrap_err();
        assert!(err.contains("round-trip"), "unexpected error: {err}");

        // Valid signed i8 tag (-56i32 == 0xFFFF_FFC8) round-trips losslessly.
        let valid_signed_i8 = EnumTy::try_new(
            5,
            IntTy { width: IntWidth::I32, signed: true },
            EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: true }),
            vec![0, 0xFFFF_FFC8],
        )
        .unwrap();
        assert!(valid_signed_i8.validate_with_ptr_width(PtrWidth::P64).is_ok());
        assert!(valid_signed_i8.validate_with_ptr_width(PtrWidth::P32).is_ok());

        // Target-dependent `isize` tag and discriminant round-trip checks.
        let isize_tag_big = EnumTy::try_new(
            6,
            IntTy { width: IntWidth::I64, signed: false },
            EnumTagRepr::Scalar(IntTy { width: IntWidth::Isize, signed: false }),
            vec![0, 1u128 << 32],
        )
        .unwrap();
        assert!(isize_tag_big.validate_with_ptr_width(PtrWidth::P64).is_ok());
        let err = isize_tag_big.validate_with_ptr_width(PtrWidth::P32).unwrap_err();
        assert!(err.contains("round-trip") && err.contains("32-bit target"), "{err}");

        let p32_neg_isize = EnumTy::try_new(
            7,
            IntTy { width: IntWidth::Isize, signed: true },
            EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: true }),
            vec![0xFFFF_FFFF],
        )
        .unwrap();
        assert!(p32_neg_isize.validate_with_ptr_width(PtrWidth::P32).is_ok());
        let err = p32_neg_isize.validate_with_ptr_width(PtrWidth::P64).unwrap_err();
        assert!(err.contains("round-trip") && err.contains("64-bit target"), "{err}");

        // Mixed 32-bit and 64-bit `-1isize` discriminants fail at construction.
        let err = EnumTy::try_new(
            8,
            IntTy { width: IntWidth::Isize, signed: true },
            EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: true }),
            vec![0xFFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFF],
        )
        .unwrap_err();
        assert!(err.contains("round-trip"), "unexpected error: {err}");
    }

    #[test]
    fn mir_ast_rejects_broken_body_refs_duplicate_switch_and_bad_struct_layout() {
        // Out-of-bounds Goto target block.
        let mut bad_goto = sample_program();
        bad_goto.bodies[0].basic_blocks[1].terminator = TerminatorKind::Goto(9);
        assert!(bad_goto.validate().unwrap_err().contains("goto target block 9"));
        assert!(Program::from_json(&bad_goto.to_json()).is_err());

        // Out-of-bounds SwitchInt target and duplicate SwitchInt values.
        let mut bad_sw_bb = sample_program();
        bad_sw_bb.bodies[0].basic_blocks[0].terminator = TerminatorKind::SwitchInt {
            discr: Operand::Copy(Place { local: 1, projection: vec![] }),
            targets: vec![(0, 5)],
            otherwise: 1,
        };
        assert!(bad_sw_bb.validate().unwrap_err().contains("switch_int target block 5"));

        let mut dup_sw = sample_program();
        dup_sw.bodies[0].basic_blocks[0].terminator = TerminatorKind::SwitchInt {
            discr: Operand::Copy(Place { local: 1, projection: vec![] }),
            targets: vec![(7, 1), (7, 0)],
            otherwise: 1,
        };
        assert!(dup_sw.validate().unwrap_err().contains("duplicate switch_int target value 7"));

        // Out-of-bounds Call target block.
        let mut bad_call = sample_program();
        bad_call.bodies[0].basic_blocks[1].terminator = TerminatorKind::Call {
            callee: "demo::helper".to_owned(),
            args: vec![],
            destination: Place { local: 0, projection: vec![] },
            target: Some(4),
        };
        assert!(bad_call.validate().unwrap_err().contains("call target block 4"));

        // Out-of-bounds Place.local, StorageLive/StorageDead, and Index local.
        let mut bad_place = sample_program();
        bad_place.bodies[0].basic_blocks[0].statements.push(StatementKind::Assign {
            place: Place { local: 99, projection: vec![] },
            rvalue: Rvalue::Unsupported("x".to_owned()),
        });
        assert!(bad_place.validate().unwrap_err().contains("place local 99"));

        let mut bad_storage = sample_program();
        bad_storage.bodies[0].basic_blocks[1].statements.push(StatementKind::StorageLive(8));
        assert!(bad_storage.validate().unwrap_err().contains("storage_live local 8"));

        let mut bad_index = sample_program();
        bad_index.bodies[0].basic_blocks[0].statements.push(StatementKind::Assign {
            place: Place { local: 0, projection: vec![PlaceElem::Index(7)] },
            rvalue: Rvalue::Unsupported("x".to_owned()),
        });
        assert!(bad_index.validate().unwrap_err().contains("place index local 7"));

        // StructLayout align_log2 > target_profile.max_align_log2.
        let mut bad_s_align = sample_program();
        bad_s_align.target_profile.max_align_log2 = 4;
        bad_s_align.bodies[0].locals.push(MirTy::Struct {
            layout: StructLayout { id: 1, size: 64, align_log2: 5, field_offsets: vec![0] },
            fields: vec![MirTy::Bool],
        });
        assert!(bad_s_align.validate().unwrap_err().contains("exceeds target max_align_log2"));

        // StructLayout size not multiple of alignment.
        let mut bad_s_rem = sample_program();
        bad_s_rem.bodies[0].locals.push(MirTy::Struct {
            layout: StructLayout { id: 2, size: 6, align_log2: 2, field_offsets: vec![0] },
            fields: vec![MirTy::Bool],
        });
        assert!(bad_s_rem.validate().unwrap_err().contains("not a multiple of alignment"));

        // StructLayout field_offset > size.
        let mut bad_s_off = sample_program();
        bad_s_off.bodies[0].locals.push(MirTy::Struct {
            layout: StructLayout { id: 3, size: 8, align_log2: 2, field_offsets: vec![12] },
            fields: vec![MirTy::Bool],
        });
        assert!(bad_s_off.validate().unwrap_err().contains("exceeds struct size"));

        // Direct StructLayout / MirTy validation rejects max_align_log2 >
        // MAX_ALIGN_LOG2 (rustc_abi::Align::MAX = 2^29).
        let huge_align =
            StructLayout { id: 4, size: 1u64 << 30, align_log2: 30, field_offsets: vec![] };
        assert!(huge_align.validate_with_max_align(30).unwrap_err().contains("MAX_ALIGN_LOG2"));
        let huge_ty = MirTy::Struct { layout: huge_align, fields: vec![] };
        assert!(huge_ty.validate_with_max_align(30).unwrap_err().contains("MAX_ALIGN_LOG2"));

        // 32-bit target profile enforces 32-bit bounds for `isize` scalars and
        // enum discriminants.
        let mut p32_prog = sample_program();
        p32_prog.target_profile.ptr_width = PtrWidth::P32;
        p32_prog.target_profile.aligns.ptr_align_log2 = 2;
        assert!(p32_prog.validate().is_ok());

        let mut p32_big_scalar = p32_prog.clone();
        p32_big_scalar.bodies[0].basic_blocks[0].statements.push(StatementKind::Assign {
            place: Place { local: 0, projection: vec![] },
            rvalue: Rvalue::Use(Operand::Constant(ConstLit::Scalar {
                ty: IntTy { width: IntWidth::Isize, signed: false },
                bits: u128::from(u32::MAX) + 1,
            })),
        });
        let err = p32_big_scalar.validate().unwrap_err();
        assert!(err.contains("32-bit target"), "unexpected error: {err}");
        let p32_err_roundtrip = Program::from_json(&p32_big_scalar.to_json()).unwrap_err();
        assert!(p32_err_roundtrip.contains("32-bit target"), "{p32_err_roundtrip}");

        let mut p32_big_enum = p32_prog.clone();
        p32_big_enum.bodies[0].locals.push(MirTy::Enum(
            EnumTy::try_new(
                9,
                IntTy { width: IntWidth::Isize, signed: false },
                EnumTagRepr::Scalar(IntTy { width: IntWidth::Isize, signed: false }),
                vec![u128::from(u32::MAX) + 1],
            )
            .unwrap(),
        ));
        let err = p32_big_enum.validate().unwrap_err();
        assert!(err.contains("32-bit target"), "unexpected error: {err}");

        let mut p32_isize_tag_enum = p32_prog.clone();
        p32_isize_tag_enum.bodies[0].locals.push(MirTy::Enum(
            EnumTy::try_new(
                11,
                IntTy { width: IntWidth::I64, signed: false },
                EnumTagRepr::Scalar(IntTy { width: IntWidth::Isize, signed: false }),
                vec![0, 1u128 << 32],
            )
            .unwrap(),
        ));
        let err = p32_isize_tag_enum.validate().unwrap_err();
        assert!(err.contains("round-trip") && err.contains("32-bit target"), "{err}");
        let rt_err = Program::from_json(&p32_isize_tag_enum.to_json()).unwrap_err();
        assert!(rt_err.contains("round-trip") && rt_err.contains("32-bit target"), "{rt_err}");

        // Valid 32-bit signed-isize enum with a narrower signed scalar tag
        // (`-1isize == 0xFFFF_FFFF` on 32-bit) must round-trip cleanly through
        // `Program::from_json` and `Program::from_json_str`, while failing
        // under a 64-bit target profile.
        let mut p32_neg_isize_prog = p32_prog.clone();
        p32_neg_isize_prog.bodies[0].locals.push(MirTy::Enum(
            EnumTy::try_new(
                12,
                IntTy { width: IntWidth::Isize, signed: true },
                EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: true }),
                vec![0xFFFF_FFFF],
            )
            .unwrap(),
        ));
        assert!(p32_neg_isize_prog.validate().is_ok());
        let rt_p32 = Program::from_json(&p32_neg_isize_prog.to_json()).unwrap();
        assert_eq!(rt_p32, p32_neg_isize_prog);
        let rt_p32_str = Program::from_json_str(&p32_neg_isize_prog.to_canonical_json()).unwrap();
        assert_eq!(rt_p32_str, p32_neg_isize_prog);

        let mut p64_bad_neg_isize_prog = sample_program();
        p64_bad_neg_isize_prog.bodies[0].locals.push(MirTy::Enum(
            EnumTy::try_new(
                12,
                IntTy { width: IntWidth::Isize, signed: true },
                EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: true }),
                vec![0xFFFF_FFFF],
            )
            .unwrap(),
        ));
        let err = p64_bad_neg_isize_prog.validate().unwrap_err();
        assert!(err.contains("round-trip") && err.contains("64-bit target"), "{err}");
        let rt_p64_err = Program::from_json(&p64_bad_neg_isize_prog.to_json()).unwrap_err();
        assert!(
            rt_p64_err.contains("round-trip") && rt_p64_err.contains("64-bit target"),
            "{rt_p64_err}"
        );

        let mut p32_big_struct = p32_prog;
        p32_big_struct.bodies[0].locals.push(MirTy::Struct {
            layout: StructLayout {
                id: 10,
                size: 1u64 << 31,
                align_log2: 2,
                field_offsets: vec![0],
            },
            fields: vec![MirTy::Bool],
        });
        let err = p32_big_struct.validate().unwrap_err();
        assert!(err.contains("32-bit target max_isize_bytes"), "unexpected error: {err}");
        let p32_struct_rt = Program::from_json(&p32_big_struct.to_json()).unwrap_err();
        assert!(p32_struct_rt.contains("32-bit target max_isize_bytes"), "{p32_struct_rt}");
    }
}
