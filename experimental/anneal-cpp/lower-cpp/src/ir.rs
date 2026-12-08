// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rust mirror of `Trusted.CppAst` (one variant per Lean constructor, with
//! identical field order) and its deterministic Lean rendering.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
};

use anneal_lower_common::{chunk, scc};

mod cfg_and_program;
mod lean_program;
mod lean_terms;

pub use self::cfg_and_program::{
    BinOp, Block, Body, EmitMeta, Expr, LocalDecl, Program, Signature, Stmt, Terminator, UnOp,
};
pub(crate) use self::lean_terms::comment_text;
use self::lean_terms::{lean_bool, lean_ident_suffix, lean_list, lean_str};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Width {
    W8,
    W16,
    W32,
    W64,
    W128,
}

impl Width {
    pub fn from_bits(bits: u64) -> Option<Width> {
        Some(match bits {
            8 => Width::W8,
            16 => Width::W16,
            32 => Width::W32,
            64 => Width::W64,
            128 => Width::W128,
            _ => return None,
        })
    }

    pub fn bits(self) -> u32 {
        match self {
            Width::W8 => 8,
            Width::W16 => 16,
            Width::W32 => 32,
            Width::W64 => 64,
            Width::W128 => 128,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Sign {
    Signed,
    Unsigned,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SignedOverflowMode {
    IsoUB,
    Wrapv,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AbiAlignTable {
    pub i8_align_log2: u8,
    pub i16_align_log2: u8,
    pub i32_align_log2: u8,
    pub i64_align_log2: u8,
    pub i128_align_log2: u8,
    pub ptr_align_log2: u8,
    pub aggregate_align_log2: u8,
}

impl AbiAlignTable {
    /// Natural LP64 ABI alignments (`i8:1`, `i16:2`, `i32:4`, `i64:8`,
    /// `i128:16`, `ptr:8`, `agg:1`).
    pub const LP64_NATURAL: Self = Self {
        i8_align_log2: 0,
        i16_align_log2: 1,
        i32_align_log2: 2,
        i64_align_log2: 3,
        i128_align_log2: 4,
        ptr_align_log2: 3,
        aggregate_align_log2: 0,
    };
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LangPolicy {
    pub pointer_width_bits: u64,
    pub char_is_signed: bool,
    pub strict_aliasing: bool,
    pub signed_overflow: SignedOverflowMode,
    pub exceptions_off: bool,
    pub little_endian: bool,
    pub int_aligns: AbiAlignTable,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Ty {
    Void,
    Bool,
    Int(Width, Sign, bool),
    Ptr(Box<Ty>, bool, bool, bool),
    Array(Box<Ty>, u64),
    Record(String),
}

impl Ty {
    pub const I32: Ty = Ty::Int(Width::W32, Sign::Signed, false);
    pub const U32: Ty = Ty::Int(Width::W32, Sign::Unsigned, false);
    pub const I64: Ty = Ty::Int(Width::W64, Sign::Signed, false);

    pub fn int_parts(&self) -> Option<(Width, Sign, bool)> {
        match self {
            Ty::Int(w, s, c) => Some((*w, *s, *c)),
            _ => None,
        }
    }

    pub fn pointee(&self) -> Option<&Ty> {
        match self {
            Ty::Ptr(p, ..) => Some(p),
            _ => None,
        }
    }

    /// True for C `JNIEnv *` (`const struct JNINativeInterface[_] **`) or C++
    /// `JNIEnv *` (`struct _JNIEnv *` / `struct JNIEnv_ *`).
    pub fn is_jni_env_ptr(&self) -> bool {
        match self.pointee() {
            Some(Ty::Record(id)) => matches!(id.as_str(), "struct._JNIEnv" | "struct.JNIEnv_"),
            Some(inner) => matches!(
                inner.pointee(),
                Some(Ty::Record(id))
                    if matches!(
                        id.as_str(),
                        "struct.JNINativeInterface_" | "struct.JNINativeInterface"
                    )
            ),
            None => false,
        }
    }

    /// True for C `JavaVM *` (`const struct JNIInvokeInterface[_] **`) or C++
    /// `JavaVM *` (`struct _JavaVM *` / `struct JavaVM_ *`).
    pub fn is_java_vm_ptr(&self) -> bool {
        match self.pointee() {
            Some(Ty::Record(id)) => matches!(id.as_str(), "struct._JavaVM" | "struct.JavaVM_"),
            Some(inner) => matches!(
                inner.pointee(),
                Some(Ty::Record(id))
                    if matches!(
                        id.as_str(),
                        "struct.JNIInvokeInterface_" | "struct.JNIInvokeInterface"
                    )
            ),
            None => false,
        }
    }

    /// True for `const char *` (`is_char_like` 8-bit integer pointer with
    /// `is_const == true`).
    pub fn is_c_char_ptr(&self) -> bool {
        matches!(self, Ty::Ptr(p, true, _, _) if matches!(&**p, Ty::Int(Width::W8, _, true)))
    }

    /// Deterministic, injective type-signature key used to monomorphize
    /// C-variadic call sites into distinct fixed-arity `CppBody` stubs without
    /// altering `Trusted.CppAst`.
    pub fn monomorph_key(&self) -> String {
        match self {
            Ty::Void => "void".to_owned(),
            Ty::Bool => "bool".to_owned(),
            Ty::Int(w, s, c) => {
                let prefix = match s {
                    Sign::Signed => "i",
                    Sign::Unsigned => "u",
                };
                let char_tag = if *c { "c" } else { "" };
                format!("{prefix}{}{char_tag}", w.bits())
            }
            Ty::Ptr(p, is_const, is_restrict, may_alias) => {
                let mut q = String::new();
                if *is_const {
                    q.push('c');
                }
                if *is_restrict {
                    q.push('r');
                }
                if *may_alias {
                    q.push('a');
                }
                format!("p{q}_{}", p.monomorph_key())
            }
            Ty::Array(elem, len) => format!("arr{len}_{}", elem.monomorph_key()),
            Ty::Record(id) => {
                let mut out = String::with_capacity(id.len() + 6);
                out.push_str("rec");
                let _ = write!(out, "{}_", id.len());
                for b in id.bytes() {
                    if b.is_ascii_alphanumeric() {
                        out.push(b as char);
                    } else {
                        let _ = write!(out, "_{b:02x}_");
                    }
                }
                out
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldDecl {
    pub name: String,
    pub offset_bits: u64,
    pub bit_width: Option<u64>,
    pub ty: Ty,
    pub is_const: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordDef {
    pub record_id: String,
    pub is_union: bool,
    pub size_bytes: u64,
    pub align_bytes: u64,
    pub fields: Vec<FieldDecl>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Proj {
    Deref,
    Field(String, u32, Ty),
    Index(Ty, usize),
    /// Bit-field `(record, field index, offset bits, width, signed)`; last
    /// projection only.
    Bitfield(String, u32, u64, u64, bool),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Place {
    pub base: usize,
    pub projs: Vec<Proj>,
}

impl Place {
    pub fn local(base: usize) -> Place {
        Place { base, projs: vec![] }
    }

    pub fn with(mut self, p: Proj) -> Place {
        self.projs.push(p);
        self
    }
}
