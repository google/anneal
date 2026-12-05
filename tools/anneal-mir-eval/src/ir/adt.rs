// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schema v5 struct and payload-enum layout descriptors mirroring
//! `anneal-rustc-capture` and `Trusted.MirAst`.

use alloc::vec::Vec;

use serde::{Deserialize, Serialize};

use super::{
    IntTy, Ty, deserialize_u128_decimal, deserialize_u128_vec_decimal, serialize_u128_decimal,
    serialize_u128_slice_decimal,
};

/// Struct layout descriptor matching `Trusted.MirAst.StructLayout`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct StructLayout {
    pub id: u32,
    pub size: usize,
    pub align_log2: u32,
    pub field_offsets: Vec<usize>,
}

/// Crate-local struct (or layout-lowered tuple) type matching
/// `Trusted.MirAst.MirTy.struct_`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct StructTy {
    pub layout: StructLayout,
    pub fields: Vec<Ty>,
}

/// Tag encoding of a payload enum matching `Trusted.MirAst.AdtTagEncoding`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AdtTagEncoding {
    Single,
    Direct,
    Niche {
        untagged: u32,
        first: u32,
        last: u32,
        #[serde(
            serialize_with = "serialize_u128_decimal",
            deserialize_with = "deserialize_u128_decimal"
        )]
        start: u128,
    },
}

/// Layout of a payload enum matching `Trusted.MirAst.AdtEnumLayout`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct AdtEnumLayout {
    pub id: u32,
    pub size: usize,
    pub align_log2: u32,
    pub discr: IntTy,
    #[serde(
        serialize_with = "serialize_u128_slice_decimal",
        deserialize_with = "deserialize_u128_vec_decimal"
    )]
    pub discriminants: Vec<u128>,
    pub tag_offset: usize,
    pub tag: IntTy,
    #[serde(
        serialize_with = "serialize_u128_decimal",
        deserialize_with = "deserialize_u128_decimal"
    )]
    pub tag_valid_start: u128,
    #[serde(
        serialize_with = "serialize_u128_decimal",
        deserialize_with = "deserialize_u128_decimal"
    )]
    pub tag_valid_end: u128,
    pub encoding: AdtTagEncoding,
}

/// Payload enum type descriptor matching `Trusted.MirAst.MirTy.adtEnum`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct AdtEnumTy {
    pub layout: AdtEnumLayout,
    #[serde(default)]
    pub local: bool,
    pub variants: Vec<Ty>,
}
