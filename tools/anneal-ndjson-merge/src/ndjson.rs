// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Compact, streaming Lean 4 `3.1.0` NDJSON parser and parallel chunk loader.
//!
//! Sealed chunks are streamed line-by-line through SHA-256 hashing readers and
//! streaming zstd decoders (or directly for uncompressed `.ndjson`) into
//! compact integer-indexed tables without buffering whole raw chunks or
//! allocating `serde_json::Value` trees. Single-thread mode (`--threads 1` or
//! 1-chunk seals) computes both per-chunk and concatenated-archive digests in
//! one sequential pass; multi-thread mode (`--threads > 1`) parses chunks in
//! parallel across `<= threads` workers (feeding chunk 0 directly into the
//! archive hashers) and verifies ordered concatenated archive digests over the
//! pinned file descriptors of chunks `1..n`.

use std::{
    cell::Cell,
    collections::{BTreeMap, HashMap},
    fmt,
    fs::{self, File},
    io::{self, BufRead, BufReader, Read, Seek, SeekFrom},
    path::Path,
    rc::Rc,
    thread,
};

use serde::{
    Deserialize,
    de::{self, DeserializeSeed, Deserializer, MapAccess, SeqAccess, Visitor},
};
use sha2::{Digest, Sha256};

use crate::{
    error::MergeError,
    seal::{
        PrefixChunkEntry, PrefixSealV2, SUPPORTED_EXPORT_FORMAT_VERSION, encode_hex,
        is_valid_sha256_hex,
    },
};

/// Maximum number of components accepted in a Lean `Name`.
pub const MAX_NAME_DEPTH: usize = 512;

/// Maximum dotted byte length accepted in a Lean `Name`.
pub const MAX_NAME_BYTES: usize = 16 * 1024;

/// Maximum number of lines accepted in a single NDJSON stream.
pub const MAX_NDJSON_LINES: usize = 20_000_000;

/// Maximum raw byte size accepted for a single-file `--cache` stream (512 MiB).
pub const MAX_SINGLE_CACHE_RAW_BYTES: u64 = 512 * 1024 * 1024;

/// Metadata header emitted on line 1 of a Lean `3.1.0` NDJSON export.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportMeta {
    pub exporter_name: String,
    pub exporter_version: String,
    pub format_version: String,
    pub lean_version: String,
    pub lean_githash: String,
}

/// Compact Lean `Name` entry (`in` table; index 0 is `Anonymous`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompactName {
    Anonymous,
    Str(u32, Box<str>),
    Num(u32, u64),
}

/// Structural path component of a canonical Lean `Name`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NameSegment {
    Str(Box<str>),
    Num(u64),
}

/// Structural index-independent Lean `Name` key (prevents dotted-string
/// collisions such as `Str(Anonymous, "A.B")` vs `Str(Str(Anonymous, "A"),
/// "B")` or `Num(pre, 0)` vs `Str(pre, "0")`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CanonName(pub Vec<NameSegment>);

impl CanonName {
    /// Construct a canonical name from dot-separated string segments
    /// (ASCII/UTF-8).
    pub fn from_dotted(dotted: &str) -> Self {
        if dotted.is_empty() {
            return Self(Vec::new());
        }
        Self(dotted.split('.').map(|s| NameSegment::Str(s.into())).collect())
    }

    /// Parse a Lean dotted name (supporting `«...»` guillemet-quoted components
    /// and numeric segments after component 0) into a structural [`CanonName`].
    pub fn parse_lean_name(raw: &str) -> Option<Self> {
        if raw.is_empty() {
            return None;
        }
        let mut segs = Vec::new();
        let mut chars = raw.chars().peekable();
        while chars.peek().is_some() {
            if chars.peek() == Some(&'«') {
                chars.next();
                let mut part = String::new();
                let mut closed = false;
                for c in chars.by_ref() {
                    if c == '»' {
                        closed = true;
                        break;
                    }
                    if c == '«' || c == '\n' || c == '\r' {
                        return None;
                    }
                    part.push(c);
                }
                if !closed || part.is_empty() {
                    return None;
                }
                segs.push(NameSegment::Str(part.into_boxed_str()));
                match chars.next() {
                    None => break,
                    Some('.') => {
                        chars.peek()?;
                    }
                    Some(_) => return None,
                }
            } else {
                let mut part = String::new();
                let mut saw_dot = false;
                for c in chars.by_ref() {
                    if c == '.' {
                        saw_dot = true;
                        break;
                    }
                    if c == '«' || c == '»' || c == '\n' || c == '\r' {
                        return None;
                    }
                    part.push(c);
                }
                if part.is_empty() {
                    return None;
                }
                let is_canonical_num = !segs.is_empty()
                    && (part == "0"
                        || (!part.starts_with('0') && part.bytes().all(|b| b.is_ascii_digit())));
                if is_canonical_num {
                    if let Ok(n) = part.parse::<u64>() {
                        segs.push(NameSegment::Num(n));
                    } else {
                        segs.push(NameSegment::Str(part.into_boxed_str()));
                    }
                } else {
                    segs.push(NameSegment::Str(part.into_boxed_str()));
                }
                if saw_dot && chars.peek().is_none() {
                    return None;
                }
            }
        }
        Some(Self(segs))
    }

    /// Render this name as a Lean name literal accepted by `leanexport`'s
    /// `Syntax.decodeNameLit` (matching
    /// `ndjson_comparator::render_leanexport_name`), returning `None` if no
    /// valid literal spelling exists.
    pub fn render_leanexport_name(&self) -> Option<String> {
        if self.0.is_empty() {
            return None;
        }
        let mut out = String::new();
        for (i, seg) in self.0.iter().enumerate() {
            if i > 0 {
                out.push('.');
            }
            match seg {
                NameSegment::Num(n) => {
                    if i == 0 {
                        return None;
                    }
                    out.push_str(&n.to_string());
                }
                NameSegment::Str(s) => {
                    if s.is_empty() || s.contains(['«', '»', '\n', '\r']) {
                        return None;
                    }
                    let plain =
                        s.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                            && s.as_ref() != "_"
                            && s.chars().all(|c| {
                                c.is_ascii_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?')
                            });
                    if plain {
                        out.push_str(s);
                    } else {
                        out.push('«');
                        out.push_str(s);
                        out.push('»');
                    }
                }
            }
        }
        Some(out)
    }

    /// Render the standard dotted Lean spelling used for diagnostics.
    pub fn to_dotted(&self) -> String {
        let mut out = String::new();
        for (i, seg) in self.0.iter().enumerate() {
            if i > 0 {
                out.push('.');
            }
            match seg {
                NameSegment::Str(s) => out.push_str(s),
                NameSegment::Num(n) => out.push_str(&n.to_string()),
            }
        }
        out
    }
}

/// Compact Lean `Level` entry (`il` table; index 0 is `Zero`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompactLevel {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

/// Lean binder visibility annotation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

impl BinderInfo {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Default => "default",
            Self::Implicit => "implicit",
            Self::StrictImplicit => "strictImplicit",
            Self::InstImplicit => "instImplicit",
        }
    }
}

/// Compact Lean `Expr` entry (`ie` table, 0-indexed).
///
/// Variable-length payloads (`const.us`, literal strings, and `mdata` maps) are
/// stored in side pools so each `CompactExpr` stays compact (~24 bytes) with
/// zero per-node heap allocations for `App`, `Lam`, `ForallE`, `LetE`, `BVar`,
/// `Sort`, `Const`, and `Proj`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompactExpr {
    BVar(u64),
    Sort(u32),
    Const { name: u32, us_start: u32, us_len: u32 },
    App { fn_expr: u32, arg: u32 },
    Lam { name: u32, binder_info: BinderInfo, ty: u32, body: u32 },
    ForallE { name: u32, binder_info: BinderInfo, ty: u32, body: u32 },
    LetE { name: u32, nondep: bool, ty: u32, value: u32, body: u32 },
    Proj { type_name: u32, idx: u64, struct_expr: u32 },
    NatVal(u32),
    StrVal(u32),
    MData { expr: u32 },
}

/// Lean definition reducibility hints.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ReducibilityHints {
    Opaque,
    Abbrev,
    Regular(u32),
}

/// Lean definition safety classification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DefinitionSafety {
    Safe,
    Unsafe,
    Partial,
}

impl DefinitionSafety {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Safe => "safe",
            Self::Unsafe => "unsafe",
            Self::Partial => "partial",
        }
    }
}

/// Lean quotient primitive classification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum QuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}

impl QuotKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Type => "type",
            Self::Ctor => "ctor",
            Self::Lift => "lift",
            Self::Ind => "ind",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InductTypeDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    pub ty: u32,
    pub num_params: u64,
    pub num_indices: u64,
    pub all: Vec<u32>,
    pub ctors: Vec<u32>,
    pub num_nested: u64,
    pub is_rec: bool,
    pub is_unsafe: bool,
    pub is_reflexive: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InductCtorDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    pub ty: u32,
    pub induct: u32,
    pub cidx: u64,
    pub num_params: u64,
    pub num_fields: u64,
    pub is_unsafe: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecursorRuleDecl {
    pub ctor: u32,
    pub nfields: u64,
    pub rhs: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InductRecDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    pub ty: u32,
    pub all: Vec<u32>,
    pub num_params: u64,
    pub num_indices: u64,
    pub num_motives: u64,
    pub num_minors: u64,
    pub rules: Vec<RecursorRuleDecl>,
    pub k: bool,
    pub is_unsafe: bool,
}

/// Compact Lean declaration record.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompactDecl {
    Axiom {
        name: u32,
        level_params: Vec<u32>,
        ty: u32,
        is_unsafe: bool,
    },
    Def {
        name: u32,
        level_params: Vec<u32>,
        ty: u32,
        value: u32,
        hints: ReducibilityHints,
        safety: DefinitionSafety,
        all: Vec<u32>,
    },
    Thm {
        name: u32,
        level_params: Vec<u32>,
        ty: u32,
        value: u32,
        all: Vec<u32>,
    },
    Opaque {
        name: u32,
        level_params: Vec<u32>,
        ty: u32,
        value: u32,
        is_unsafe: bool,
        all: Vec<u32>,
    },
    Quot {
        name: u32,
        level_params: Vec<u32>,
        ty: u32,
        kind: QuotKind,
    },
    Inductive {
        types: Vec<InductTypeDecl>,
        ctors: Vec<InductCtorDecl>,
        recs: Vec<InductRecDecl>,
    },
}

impl CompactDecl {
    /// Append every constant name ID introduced by this declaration record.
    pub fn introduced_name_ids(&self, out: &mut Vec<u32>) {
        match self {
            Self::Axiom { name, .. }
            | Self::Def { name, .. }
            | Self::Thm { name, .. }
            | Self::Opaque { name, .. }
            | Self::Quot { name, .. } => out.push(*name),
            Self::Inductive { types, ctors, recs } => {
                for t in types {
                    out.push(t.name);
                }
                for c in ctors {
                    out.push(c.name);
                }
                for r in recs {
                    out.push(r.name);
                }
            }
        }
    }

    /// Append every constant name ID structurally referenced by an inductive
    /// declaration (mutual inductive `all` siblings, inductive `ctors`,
    /// constructor `induct`, and recursor `all` / `rule.ctor` targets) required
    /// by `ndjson_comparator`.
    ///
    /// For `Def`, `Thm`, and `Opaque`, Lean 4's `leanexport` exports `val.all`
    /// as metadata names only (omitted mutual peers are not required
    /// declarations in the stream), so those `all` lists are intentionally not
    /// treated as required dependencies.
    pub fn structural_const_name_ids(&self, out: &mut Vec<u32>) {
        if let Self::Inductive { types, ctors, recs } = self {
            for t in types {
                out.extend_from_slice(&t.all);
                out.extend_from_slice(&t.ctors);
            }
            for c in ctors {
                out.push(c.induct);
            }
            for r in recs {
                out.extend_from_slice(&r.all);
                for rule in &r.rules {
                    out.push(rule.ctor);
                }
            }
        }
    }

    /// Append every root expression ID owned by this declaration record.
    pub fn root_expr_ids(&self, out: &mut Vec<u32>) {
        match self {
            Self::Axiom { ty, .. } | Self::Quot { ty, .. } => out.push(*ty),
            Self::Def { ty, value, .. }
            | Self::Thm { ty, value, .. }
            | Self::Opaque { ty, value, .. } => {
                out.push(*ty);
                out.push(*value);
            }
            Self::Inductive { types, ctors, recs } => {
                for t in types {
                    out.push(t.ty);
                }
                for c in ctors {
                    out.push(c.ty);
                }
                for r in recs {
                    out.push(r.ty);
                    for rule in &r.rules {
                        out.push(rule.rhs);
                    }
                }
            }
        }
    }
}

/// Complete, validated in-memory representation of a Lean `3.1.0` NDJSON source
/// (prefix cache, suffix stream, or clean-sysroot supplement).
#[derive(Debug)]
pub struct NdjsonSource {
    pub label: String,
    pub meta: ExportMeta,
    pub names: Vec<CompactName>,
    pub levels: Vec<CompactLevel>,
    pub exprs: Vec<CompactExpr>,
    pub const_us_pool: Vec<u32>,
    pub nat_lits: Vec<Box<str>>,
    pub str_lits: Vec<Box<str>>,
    pub decls: Vec<CompactDecl>,
    pub decl_of: HashMap<CanonName, usize>,
    pub raw_bytes: u64,
    pub raw_sha256: Option<String>,
    pub max_line_bytes: usize,
}

impl NdjsonSource {
    /// Reconstruct the structural [`CanonName`] for name index `id`.
    pub fn canon_name(&self, id: u32) -> CanonName {
        let mut segs = Vec::new();
        let mut cur = id;
        loop {
            match &self.names[cur as usize] {
                CompactName::Anonymous => break,
                CompactName::Str(pre, s) => {
                    segs.push(NameSegment::Str(s.clone()));
                    cur = *pre;
                }
                CompactName::Num(pre, n) => {
                    segs.push(NameSegment::Num(*n));
                    cur = *pre;
                }
            }
        }
        segs.reverse();
        CanonName(segs)
    }

    /// Render the dotted string spelling for name index `id`.
    pub fn name_str(&self, id: u32) -> String {
        self.canon_name(id).to_dotted()
    }

    /// Return the slice of level indices for `CompactExpr::Const`.
    pub fn const_us(&self, start: u32, len: u32) -> &[u32] {
        let s = start as usize;
        &self.const_us_pool[s..s + len as usize]
    }

    /// Walk expression DAGs starting at `roots` (skipping indices already in
    /// `visited`) and collect every referenced constant's canonical name plus
    /// whether any `natVal` or `strVal` literal was encountered.
    pub fn collect_consts(
        &self,
        roots: &[u32],
        visited: &mut [bool],
        out_consts: &mut Vec<CanonName>,
    ) -> (bool, bool) {
        let mut has_nat = false;
        let mut has_str = false;
        let mut stack: Vec<u32> = roots.to_vec();
        while let Some(eid) = stack.pop() {
            let idx = eid as usize;
            if visited[idx] {
                continue;
            }
            visited[idx] = true;
            match self.exprs[idx] {
                CompactExpr::App { fn_expr, arg } => {
                    stack.push(fn_expr);
                    stack.push(arg);
                }
                CompactExpr::Lam { ty, body, .. } | CompactExpr::ForallE { ty, body, .. } => {
                    stack.push(ty);
                    stack.push(body);
                }
                CompactExpr::LetE { ty, value, body, .. } => {
                    stack.push(ty);
                    stack.push(value);
                    stack.push(body);
                }
                CompactExpr::Proj { type_name, struct_expr, .. } => {
                    stack.push(struct_expr);
                    out_consts.push(self.canon_name(type_name));
                }
                CompactExpr::MData { expr, .. } => {
                    stack.push(expr);
                }
                CompactExpr::Const { name, .. } => {
                    out_consts.push(self.canon_name(name));
                }
                CompactExpr::NatVal(_) => {
                    has_nat = true;
                }
                CompactExpr::StrVal(_) => {
                    has_str = true;
                }
                CompactExpr::BVar(_) | CompactExpr::Sort(_) => {}
            }
        }
        (has_nat, has_str)
    }

    /// Bottom-up linear pass over `self.exprs` returning a mask of expressions
    /// whose sub-DAG transitively references at least one constant matching
    /// `is_target` (including `Nat` for `NatVal` and `String` / `Char.ofNat` /
    /// `String.ofList` for `StrVal`). Valid because NDJSON expressions strictly
    /// back-reference smaller indices.
    pub fn compute_expr_reaches_mask(&self, is_target: impl Fn(&CanonName) -> bool) -> Vec<bool> {
        let nat_hit = is_target(&CanonName::from_dotted("Nat"));
        let str_hit = is_target(&CanonName::from_dotted("String"))
            || is_target(&CanonName::from_dotted("Char.ofNat"))
            || is_target(&CanonName::from_dotted("String.ofList"));
        let mut mask = vec![false; self.exprs.len()];
        for (idx, expr) in self.exprs.iter().enumerate() {
            mask[idx] = match *expr {
                CompactExpr::App { fn_expr, arg } => mask[fn_expr as usize] || mask[arg as usize],
                CompactExpr::Lam { ty, body, .. } | CompactExpr::ForallE { ty, body, .. } => {
                    mask[ty as usize] || mask[body as usize]
                }
                CompactExpr::LetE { ty, value, body, .. } => {
                    mask[ty as usize] || mask[value as usize] || mask[body as usize]
                }
                CompactExpr::Proj { type_name, struct_expr, .. } => {
                    mask[struct_expr as usize] || is_target(&self.canon_name(type_name))
                }
                CompactExpr::MData { expr, .. } => mask[expr as usize],
                CompactExpr::Const { name, .. } => is_target(&self.canon_name(name)),
                CompactExpr::NatVal(_) => nat_hit,
                CompactExpr::StrVal(_) => str_hit,
                CompactExpr::BVar(_) | CompactExpr::Sort(_) => false,
            };
        }
        mask
    }

    /// Like [`Self::collect_consts`], using a reusable epoch stamp array
    /// (`vis_epoch`) and optional sub-DAG pruning mask (`expr_mask`) so callers
    /// avoid `O(|exprs|)` per-declaration allocation and redundant walks.
    pub fn collect_consts_filtered_epoch(
        &self,
        roots: &[u32],
        expr_mask: Option<&[bool]>,
        vis_epoch: &mut [u32],
        epoch: &mut u32,
        out_consts: &mut Vec<CanonName>,
    ) -> (bool, bool) {
        if *epoch == u32::MAX {
            vis_epoch.fill(0);
            *epoch = 1;
        } else {
            *epoch += 1;
        }
        let cur_epoch = *epoch;
        let mut has_nat = false;
        let mut has_str = false;
        let mut stack: Vec<u32> = roots.to_vec();
        while let Some(eid) = stack.pop() {
            let idx = eid as usize;
            if let Some(mask) = expr_mask
                && !mask[idx]
            {
                continue;
            }
            if vis_epoch[idx] == cur_epoch {
                continue;
            }
            vis_epoch[idx] = cur_epoch;
            match self.exprs[idx] {
                CompactExpr::App { fn_expr, arg } => {
                    stack.push(fn_expr);
                    stack.push(arg);
                }
                CompactExpr::Lam { ty, body, .. } | CompactExpr::ForallE { ty, body, .. } => {
                    stack.push(ty);
                    stack.push(body);
                }
                CompactExpr::LetE { ty, value, body, .. } => {
                    stack.push(ty);
                    stack.push(value);
                    stack.push(body);
                }
                CompactExpr::Proj { type_name, struct_expr, .. } => {
                    stack.push(struct_expr);
                    out_consts.push(self.canon_name(type_name));
                }
                CompactExpr::MData { expr, .. } => {
                    stack.push(expr);
                }
                CompactExpr::Const { name, .. } => {
                    out_consts.push(self.canon_name(name));
                }
                CompactExpr::NatVal(_) => {
                    has_nat = true;
                }
                CompactExpr::StrVal(_) => {
                    has_str = true;
                }
                CompactExpr::BVar(_) | CompactExpr::Sort(_) => {}
            }
        }
        (has_nat, has_str)
    }
}

// ---------------------------------------------------------------------------
// Single-pass hashing & capped-byte streaming readers
// ---------------------------------------------------------------------------

struct HashingReader<'a, R> {
    inner: R,
    hasher: Sha256,
    extra_hasher: Option<&'a mut Sha256>,
    extra_hasher2: Option<&'a mut Sha256>,
    bytes_read: u64,
    max_bytes: Option<u64>,
    cap_label: &'static str,
    cap_exceeded: Rc<Cell<bool>>,
    first_read_err: Option<String>,
}

impl<'a, R: Read> HashingReader<'a, R> {
    fn new(
        inner: R,
        max_bytes: Option<u64>,
        cap_label: &'static str,
        cap_exceeded: Rc<Cell<bool>>,
        extra_hasher: Option<&'a mut Sha256>,
        extra_hasher2: Option<&'a mut Sha256>,
    ) -> Self {
        Self {
            inner,
            hasher: Sha256::new(),
            extra_hasher,
            extra_hasher2,
            bytes_read: 0,
            max_bytes,
            cap_label,
            cap_exceeded,
            first_read_err: None,
        }
    }

    fn finish(self) -> (String, u64, Option<String>) {
        (encode_hex(&self.hasher.finalize()), self.bytes_read, self.first_read_err)
    }

    fn finish_into_inner(self) -> (String, u64, Option<String>, R) {
        (encode_hex(&self.hasher.finalize()), self.bytes_read, self.first_read_err, self.inner)
    }
}

impl<R: Read> Read for HashingReader<'_, R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = match self.inner.read(buf) {
            Ok(n) => n,
            Err(e) => {
                if self.first_read_err.is_none() {
                    self.first_read_err = Some(e.to_string());
                }
                return Err(e);
            }
        };
        if n > 0 {
            self.bytes_read = self.bytes_read.saturating_add(n as u64);
            if let Some(limit) = self.max_bytes
                && self.bytes_read > limit
            {
                self.cap_exceeded.set(true);
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "{} exceeded hard cap ({} > {limit} bytes)",
                        self.cap_label, self.bytes_read
                    ),
                ));
            }
            self.hasher.update(&buf[..n]);
            if let Some(h) = self.extra_hasher.as_deref_mut() {
                h.update(&buf[..n]);
            }
            if let Some(h) = self.extra_hasher2.as_deref_mut() {
                h.update(&buf[..n]);
            }
        }
        Ok(n)
    }
}

/// Shared handle to a `HashingReader` used beneath `zstd::Decoder` so we can
/// retrieve the exact compressed digest & byte count after streaming decode
/// finishes.
struct SharedHashingReader<'a, R> {
    inner: R,
    hasher: Sha256,
    extra_hasher: Option<&'a mut Sha256>,
    bytes_read: u64,
}

impl<'a, R: Read> SharedHashingReader<'a, R> {
    fn new(inner: R, extra_hasher: Option<&'a mut Sha256>) -> Self {
        Self { inner, hasher: Sha256::new(), extra_hasher, bytes_read: 0 }
    }

    fn finish(self) -> (String, u64) {
        (encode_hex(&self.hasher.finalize()), self.bytes_read)
    }

    fn finish_into_inner(self) -> (String, u64, R) {
        (encode_hex(&self.hasher.finalize()), self.bytes_read, self.inner)
    }
}

impl<R: Read> Read for SharedHashingReader<'_, R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.inner.read(buf)?;
        if n > 0 {
            self.bytes_read = self.bytes_read.saturating_add(n as u64);
            self.hasher.update(&buf[..n]);
            if let Some(h) = self.extra_hasher.as_deref_mut() {
                h.update(&buf[..n]);
            }
        }
        Ok(n)
    }
}

// ---------------------------------------------------------------------------
// Per-chunk parsed buffer (supports lock-free 2-thread parallel parsing)
// ---------------------------------------------------------------------------

struct ChunkBuffer {
    meta: Option<ExportMeta>,
    in_start: Option<u32>,
    in_next: u32,
    il_start: Option<u32>,
    il_next: u32,
    ie_start: Option<u32>,
    ie_next: u32,
    names: Vec<CompactName>,
    levels: Vec<CompactLevel>,
    exprs: Vec<CompactExpr>,
    const_us_pool: Vec<u32>,
    nat_lits: Vec<Box<str>>,
    str_lits: Vec<Box<str>>,
    decls: Vec<CompactDecl>,
    lines_read: usize,
    max_line_bytes: usize,
}

impl ChunkBuffer {
    fn new() -> Self {
        Self {
            meta: None,
            in_start: None,
            in_next: 0,
            il_start: None,
            il_next: 0,
            ie_start: None,
            ie_next: 0,
            names: Vec::new(),
            levels: Vec::new(),
            exprs: Vec::new(),
            const_us_pool: Vec::new(),
            nat_lits: Vec::new(),
            str_lits: Vec::new(),
            decls: Vec::new(),
            lines_read: 0,
            max_line_bytes: 0,
        }
    }
}

// ---------------------------------------------------------------------------
// Strict zero-Value single-pass NDJSON record parser
// ---------------------------------------------------------------------------

enum ParsedRecord {
    Meta(ExportMeta),
    Name(u32, CompactName),
    Level(u32, CompactLevel),
    Expr(u32, CompactExpr),
    Decl(CompactDecl),
}

fn to_u32_idx<E: de::Error>(v: u64, what: &str) -> Result<u32, E> {
    u32::try_from(v).map_err(|_| E::custom(format!("{what} index {v} exceeds u32")))
}

struct MetaSeed;

impl<'de> DeserializeSeed<'de> for MetaSeed {
    type Value = ExportMeta;

    fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<ExportMeta, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct ExporterObj {
            name: String,
            version: String,
        }
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct FormatObj {
            version: String,
        }
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct LeanObj {
            version: String,
            githash: String,
        }
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct MetaObj {
            exporter: ExporterObj,
            format: FormatObj,
            lean: LeanObj,
        }
        let m = MetaObj::deserialize(deserializer)?;
        if m.format.version != SUPPORTED_EXPORT_FORMAT_VERSION {
            return Err(de::Error::custom(format!(
                "unsupported NDJSON format version `{}` (expected `{SUPPORTED_EXPORT_FORMAT_VERSION}`)",
                m.format.version
            )));
        }
        Ok(ExportMeta {
            exporter_name: m.exporter.name,
            exporter_version: m.exporter.version,
            format_version: m.format.version,
            lean_version: m.lean.version,
            lean_githash: m.lean.githash,
        })
    }
}

struct RecordSeed<'a> {
    const_us_pool: &'a mut Vec<u32>,
    nat_lits: &'a mut Vec<Box<str>>,
    str_lits: &'a mut Vec<Box<str>>,
}

impl<'de, 'a> DeserializeSeed<'de> for RecordSeed<'a> {
    type Value = ParsedRecord;

    fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<ParsedRecord, D::Error> {
        deserializer.deserialize_map(RecordVisitor {
            const_us_pool: self.const_us_pool,
            nat_lits: self.nat_lits,
            str_lits: self.str_lits,
        })
    }
}

struct RecordVisitor<'a> {
    const_us_pool: &'a mut Vec<u32>,
    nat_lits: &'a mut Vec<Box<str>>,
    str_lits: &'a mut Vec<Box<str>>,
}

fn parse_binder_info<E: de::Error>(s: &str) -> Result<BinderInfo, E> {
    match s {
        "default" => Ok(BinderInfo::Default),
        "implicit" => Ok(BinderInfo::Implicit),
        "strictImplicit" => Ok(BinderInfo::StrictImplicit),
        "instImplicit" => Ok(BinderInfo::InstImplicit),
        other => Err(de::Error::custom(format!("invalid binderInfo `{other}`"))),
    }
}

struct HintsValue(ReducibilityHints);

impl<'de> Deserialize<'de> for HintsValue {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct HintsVisitor;
        impl<'de> Visitor<'de> for HintsVisitor {
            type Value = HintsValue;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("\"opaque\", \"abbrev\", or {\"regular\": u32}")
            }

            fn visit_str<E: de::Error>(self, v: &str) -> Result<HintsValue, E> {
                match v {
                    "opaque" => Ok(HintsValue(ReducibilityHints::Opaque)),
                    "abbrev" => Ok(HintsValue(ReducibilityHints::Abbrev)),
                    other => Err(E::custom(format!("invalid hints string `{other}`"))),
                }
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<HintsValue, A::Error> {
                let mut reg: Option<u32> = None;
                while let Some(key) = map.next_key::<&str>()? {
                    if key != "regular" {
                        return Err(de::Error::custom(format!("unexpected hints key `{key}`")));
                    }
                    if reg.is_some() {
                        return Err(de::Error::custom("duplicate `regular` key in hints"));
                    }
                    reg = Some(map.next_value::<u32>()?);
                }
                let r = reg.ok_or_else(|| de::Error::custom("missing `regular` key in hints"))?;
                Ok(HintsValue(ReducibilityHints::Regular(r)))
            }
        }
        deserializer.deserialize_any(HintsVisitor)
    }
}

/// JSON object mapping strings to strings while rejecting duplicate keys.
pub(crate) struct StrictStringMap(pub(crate) BTreeMap<Box<str>, Box<str>>);

impl<'de> Deserialize<'de> for StrictStringMap {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct V;
        impl<'de> Visitor<'de> for V {
            type Value = StrictStringMap;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("JSON object mapping strings to strings with unique keys")
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut out: BTreeMap<Box<str>, Box<str>> = BTreeMap::new();
                while let Some(k) = map.next_key::<String>()? {
                    let kb: Box<str> = k.into_boxed_str();
                    if out.contains_key(&kb) {
                        return Err(de::Error::custom(format!("duplicate JSON key `{kb}`")));
                    }
                    let v: String = map.next_value()?;
                    out.insert(kb, v.into_boxed_str());
                }
                Ok(StrictStringMap(out))
            }
        }
        deserializer.deserialize_map(V)
    }
}

struct U32SeqSeed<'a>(&'a mut Vec<u32>);

impl<'de, 'a> DeserializeSeed<'de> for U32SeqSeed<'a> {
    type Value = (u32, u32);

    fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<(u32, u32), D::Error> {
        struct V<'a>(&'a mut Vec<u32>);
        impl<'de, 'a> Visitor<'de> for V<'a> {
            type Value = (u32, u32);

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("array of u32 indices")
            }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<(u32, u32), A::Error> {
                let start = u32::try_from(self.0.len())
                    .map_err(|_| de::Error::custom("const_us_pool overflow"))?;
                let mut count = 0u32;
                while let Some(v) = seq.next_element::<u64>()? {
                    self.0.push(to_u32_idx(v, "level")?);
                    count = count
                        .checked_add(1)
                        .ok_or_else(|| de::Error::custom("const level args overflow"))?;
                }
                Ok((start, count))
            }
        }
        deserializer.deserialize_seq(V(self.0))
    }
}

struct ConstObjSeed<'a>(&'a mut Vec<u32>);

impl<'de, 'a> DeserializeSeed<'de> for ConstObjSeed<'a> {
    type Value = CompactExpr;

    fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<CompactExpr, D::Error> {
        struct V<'a>(&'a mut Vec<u32>);
        impl<'de, 'a> Visitor<'de> for V<'a> {
            type Value = CompactExpr;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("Expr.const object")
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<CompactExpr, A::Error> {
                let mut name: Option<u32> = None;
                let mut us: Option<(u32, u32)> = None;
                while let Some(k) = map.next_key::<&str>()? {
                    match k {
                        "name" => {
                            if name.is_some() {
                                return Err(de::Error::custom("duplicate `name` in Expr.const"));
                            }
                            name = Some(to_u32_idx(map.next_value::<u64>()?, "const.name")?);
                        }
                        "us" => {
                            if us.is_some() {
                                return Err(de::Error::custom("duplicate `us` in Expr.const"));
                            }
                            us = Some(map.next_value_seed(U32SeqSeed(self.0))?);
                        }
                        other => {
                            return Err(de::Error::custom(format!(
                                "unexpected key `{other}` in Expr.const"
                            )));
                        }
                    }
                }
                let name = name.ok_or_else(|| de::Error::custom("missing `name` in Expr.const"))?;
                let (us_start, us_len) =
                    us.ok_or_else(|| de::Error::custom("missing `us` in Expr.const"))?;
                Ok(CompactExpr::Const { name, us_start, us_len })
            }
        }
        deserializer.deserialize_map(V(self.0))
    }
}

impl<'de, 'a> Visitor<'de> for RecordVisitor<'a> {
    type Value = ParsedRecord;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Lean 3.1.0 NDJSON record object")
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<ParsedRecord, A::Error> {
        let mut in_id: Option<u32> = None;
        let mut il_id: Option<u32> = None;
        let mut ie_id: Option<u32> = None;
        let mut name_payload: Option<CompactName> = None;
        let mut level_payload: Option<CompactLevel> = None;
        let mut expr_payload: Option<CompactExpr> = None;
        let mut decl_payload: Option<CompactDecl> = None;
        let mut meta_payload: Option<ExportMeta> = None;
        let mut key_count = 0usize;

        while let Some(key) = map.next_key::<&str>()? {
            key_count += 1;
            match key {
                "meta" => {
                    if meta_payload.is_some() {
                        return Err(de::Error::custom("duplicate `meta` key"));
                    }
                    meta_payload = Some(map.next_value_seed(MetaSeed)?);
                }
                "in" => {
                    if in_id.is_some() {
                        return Err(de::Error::custom("duplicate `in` key"));
                    }
                    in_id = Some(to_u32_idx(map.next_value::<u64>()?, "in")?);
                }
                "str" => {
                    if name_payload.is_some() {
                        return Err(de::Error::custom("duplicate name payload"));
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct StrName {
                        pre: u64,
                        str: String,
                    }
                    let s: StrName = map.next_value()?;
                    if s.str.is_empty() {
                        return Err(de::Error::custom("empty Name.str component"));
                    }
                    name_payload = Some(CompactName::Str(
                        to_u32_idx(s.pre, "Name.str.pre")?,
                        s.str.into_boxed_str(),
                    ));
                }
                "num" => {
                    if name_payload.is_some() {
                        return Err(de::Error::custom("duplicate name payload"));
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct NumName {
                        pre: u64,
                        i: u64,
                    }
                    let n: NumName = map.next_value()?;
                    name_payload = Some(CompactName::Num(to_u32_idx(n.pre, "Name.num.pre")?, n.i));
                }
                "il" => {
                    if il_id.is_some() {
                        return Err(de::Error::custom("duplicate `il` key"));
                    }
                    il_id = Some(to_u32_idx(map.next_value::<u64>()?, "il")?);
                }
                "succ" => {
                    if level_payload.is_some() {
                        return Err(de::Error::custom("duplicate level payload"));
                    }
                    level_payload =
                        Some(CompactLevel::Succ(to_u32_idx(map.next_value::<u64>()?, "succ")?));
                }
                "max" => {
                    if level_payload.is_some() {
                        return Err(de::Error::custom("duplicate level payload"));
                    }
                    let arr: [u64; 2] = map.next_value()?;
                    level_payload = Some(CompactLevel::Max(
                        to_u32_idx(arr[0], "max[0]")?,
                        to_u32_idx(arr[1], "max[1]")?,
                    ));
                }
                "imax" => {
                    if level_payload.is_some() {
                        return Err(de::Error::custom("duplicate level payload"));
                    }
                    let arr: [u64; 2] = map.next_value()?;
                    level_payload = Some(CompactLevel::IMax(
                        to_u32_idx(arr[0], "imax[0]")?,
                        to_u32_idx(arr[1], "imax[1]")?,
                    ));
                }
                "param" => {
                    if level_payload.is_some() {
                        return Err(de::Error::custom("duplicate level payload"));
                    }
                    level_payload =
                        Some(CompactLevel::Param(to_u32_idx(map.next_value::<u64>()?, "param")?));
                }
                "ie" => {
                    if ie_id.is_some() {
                        return Err(de::Error::custom("duplicate `ie` key"));
                    }
                    ie_id = Some(to_u32_idx(map.next_value::<u64>()?, "ie")?);
                }
                "bvar" => {
                    if expr_payload.is_some() {
                        return Err(de::Error::custom("duplicate expr payload"));
                    }
                    expr_payload = Some(CompactExpr::BVar(map.next_value::<u64>()?));
                }
                "sort" => {
                    if expr_payload.is_some() {
                        return Err(de::Error::custom("duplicate expr payload"));
                    }
                    expr_payload =
                        Some(CompactExpr::Sort(to_u32_idx(map.next_value::<u64>()?, "sort")?));
                }
                "const" => {
                    if expr_payload.is_some() {
                        return Err(de::Error::custom("duplicate expr payload"));
                    }
                    expr_payload = Some(map.next_value_seed(ConstObjSeed(self.const_us_pool))?);
                }
                "app" => {
                    if expr_payload.is_some() {
                        return Err(de::Error::custom("duplicate expr payload"));
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct AppObj {
                        #[serde(rename = "fn")]
                        fn_expr: u64,
                        arg: u64,
                    }
                    let a: AppObj = map.next_value()?;
                    expr_payload = Some(CompactExpr::App {
                        fn_expr: to_u32_idx(a.fn_expr, "app.fn")?,
                        arg: to_u32_idx(a.arg, "app.arg")?,
                    });
                }
                "lam" | "forallE" => {
                    if expr_payload.is_some() {
                        return Err(de::Error::custom("duplicate expr payload"));
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct BinderObj {
                        name: u64,
                        #[serde(rename = "binderInfo")]
                        binder_info: String,
                        #[serde(rename = "type")]
                        ty: u64,
                        body: u64,
                    }
                    let b: BinderObj = map.next_value()?;
                    let name = to_u32_idx(b.name, "binder.name")?;
                    let binder_info = parse_binder_info(&b.binder_info)?;
                    let ty = to_u32_idx(b.ty, "binder.type")?;
                    let body = to_u32_idx(b.body, "binder.body")?;
                    expr_payload = Some(if key == "lam" {
                        CompactExpr::Lam { name, binder_info, ty, body }
                    } else {
                        CompactExpr::ForallE { name, binder_info, ty, body }
                    });
                }
                "letE" => {
                    if expr_payload.is_some() {
                        return Err(de::Error::custom("duplicate expr payload"));
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct LetObj {
                        name: u64,
                        nondep: bool,
                        #[serde(rename = "type")]
                        ty: u64,
                        value: u64,
                        body: u64,
                    }
                    let l: LetObj = map.next_value()?;
                    expr_payload = Some(CompactExpr::LetE {
                        name: to_u32_idx(l.name, "letE.name")?,
                        nondep: l.nondep,
                        ty: to_u32_idx(l.ty, "letE.type")?,
                        value: to_u32_idx(l.value, "letE.value")?,
                        body: to_u32_idx(l.body, "letE.body")?,
                    });
                }
                "proj" => {
                    if expr_payload.is_some() {
                        return Err(de::Error::custom("duplicate expr payload"));
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct ProjObj {
                        #[serde(rename = "typeName")]
                        type_name: u64,
                        idx: u64,
                        #[serde(rename = "struct")]
                        struct_expr: u64,
                    }
                    let p: ProjObj = map.next_value()?;
                    expr_payload = Some(CompactExpr::Proj {
                        type_name: to_u32_idx(p.type_name, "proj.typeName")?,
                        idx: p.idx,
                        struct_expr: to_u32_idx(p.struct_expr, "proj.struct")?,
                    });
                }
                "natVal" => {
                    if expr_payload.is_some() {
                        return Err(de::Error::custom("duplicate expr payload"));
                    }
                    let s: String = map.next_value()?;
                    if s.is_empty()
                        || !s.bytes().all(|b| b.is_ascii_digit())
                        || (s.len() > 1 && s.starts_with('0'))
                    {
                        return Err(de::Error::custom(format!(
                            "non-canonical or non-decimal natVal `{s}`"
                        )));
                    }
                    let idx = u32::try_from(self.nat_lits.len())
                        .map_err(|_| de::Error::custom("natVal pool overflow"))?;
                    self.nat_lits.push(s.into_boxed_str());
                    expr_payload = Some(CompactExpr::NatVal(idx));
                }
                "strVal" => {
                    if expr_payload.is_some() {
                        return Err(de::Error::custom("duplicate expr payload"));
                    }
                    let s: String = map.next_value()?;
                    let idx = u32::try_from(self.str_lits.len())
                        .map_err(|_| de::Error::custom("strVal pool overflow"))?;
                    self.str_lits.push(s.into_boxed_str());
                    expr_payload = Some(CompactExpr::StrVal(idx));
                }
                "mdata" => {
                    if expr_payload.is_some() {
                        return Err(de::Error::custom("duplicate expr payload"));
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct MDataObj {
                        #[serde(rename = "data")]
                        _data: StrictStringMap,
                        expr: u64,
                    }
                    let m: MDataObj = map.next_value()?;
                    // Validate `mdata.data` strictly during parsing, then drop
                    // the metadata payload because Lean's `Expr.eqv` treats
                    // `mdata` wrappers as definitionally transparent.
                    expr_payload =
                        Some(CompactExpr::MData { expr: to_u32_idx(m.expr, "mdata.expr")? });
                }
                "axiom" => {
                    if decl_payload.is_some() {
                        return Err(de::Error::custom("duplicate decl payload"));
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct AxiomObj {
                        name: u64,
                        #[serde(rename = "levelParams")]
                        level_params: Vec<u64>,
                        #[serde(rename = "type")]
                        ty: u64,
                        #[serde(rename = "isUnsafe")]
                        is_unsafe: bool,
                    }
                    let a: AxiomObj = map.next_value()?;
                    decl_payload = Some(CompactDecl::Axiom {
                        name: to_u32_idx(a.name, "axiom.name")?,
                        level_params: a
                            .level_params
                            .into_iter()
                            .map(|v| to_u32_idx(v, "axiom.levelParams"))
                            .collect::<Result<_, _>>()?,
                        ty: to_u32_idx(a.ty, "axiom.type")?,
                        is_unsafe: a.is_unsafe,
                    });
                }
                "def" => {
                    if decl_payload.is_some() {
                        return Err(de::Error::custom("duplicate decl payload"));
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct DefObj {
                        name: u64,
                        #[serde(rename = "levelParams")]
                        level_params: Vec<u64>,
                        #[serde(rename = "type")]
                        ty: u64,
                        value: u64,
                        hints: HintsValue,
                        safety: String,
                        all: Vec<u64>,
                    }
                    let d: DefObj = map.next_value()?;
                    let safety = match d.safety.as_str() {
                        "safe" => DefinitionSafety::Safe,
                        "unsafe" => DefinitionSafety::Unsafe,
                        "partial" => DefinitionSafety::Partial,
                        other => {
                            return Err(de::Error::custom(format!("unknown def safety `{other}`")));
                        }
                    };
                    decl_payload = Some(CompactDecl::Def {
                        name: to_u32_idx(d.name, "def.name")?,
                        level_params: d
                            .level_params
                            .into_iter()
                            .map(|v| to_u32_idx(v, "def.levelParams"))
                            .collect::<Result<_, _>>()?,
                        ty: to_u32_idx(d.ty, "def.type")?,
                        value: to_u32_idx(d.value, "def.value")?,
                        hints: d.hints.0,
                        safety,
                        all: d
                            .all
                            .into_iter()
                            .map(|v| to_u32_idx(v, "def.all"))
                            .collect::<Result<_, _>>()?,
                    });
                }
                "thm" => {
                    if decl_payload.is_some() {
                        return Err(de::Error::custom("duplicate decl payload"));
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct ThmObj {
                        name: u64,
                        #[serde(rename = "levelParams")]
                        level_params: Vec<u64>,
                        #[serde(rename = "type")]
                        ty: u64,
                        value: u64,
                        all: Vec<u64>,
                    }
                    let t: ThmObj = map.next_value()?;
                    decl_payload = Some(CompactDecl::Thm {
                        name: to_u32_idx(t.name, "thm.name")?,
                        level_params: t
                            .level_params
                            .into_iter()
                            .map(|v| to_u32_idx(v, "thm.levelParams"))
                            .collect::<Result<_, _>>()?,
                        ty: to_u32_idx(t.ty, "thm.type")?,
                        value: to_u32_idx(t.value, "thm.value")?,
                        all: t
                            .all
                            .into_iter()
                            .map(|v| to_u32_idx(v, "thm.all"))
                            .collect::<Result<_, _>>()?,
                    });
                }
                "opaque" => {
                    if decl_payload.is_some() {
                        return Err(de::Error::custom("duplicate decl payload"));
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct OpaqueObj {
                        name: u64,
                        #[serde(rename = "levelParams")]
                        level_params: Vec<u64>,
                        #[serde(rename = "type")]
                        ty: u64,
                        value: u64,
                        #[serde(default, rename = "isUnsafe")]
                        is_unsafe: bool,
                        all: Vec<u64>,
                    }
                    let o: OpaqueObj = map.next_value()?;
                    decl_payload = Some(CompactDecl::Opaque {
                        name: to_u32_idx(o.name, "opaque.name")?,
                        level_params: o
                            .level_params
                            .into_iter()
                            .map(|v| to_u32_idx(v, "opaque.levelParams"))
                            .collect::<Result<_, _>>()?,
                        ty: to_u32_idx(o.ty, "opaque.type")?,
                        value: to_u32_idx(o.value, "opaque.value")?,
                        is_unsafe: o.is_unsafe,
                        all: o
                            .all
                            .into_iter()
                            .map(|v| to_u32_idx(v, "opaque.all"))
                            .collect::<Result<_, _>>()?,
                    });
                }
                "quot" => {
                    if decl_payload.is_some() {
                        return Err(de::Error::custom("duplicate decl payload"));
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct QuotObj {
                        name: u64,
                        #[serde(rename = "levelParams")]
                        level_params: Vec<u64>,
                        #[serde(rename = "type")]
                        ty: u64,
                        kind: String,
                    }
                    let q: QuotObj = map.next_value()?;
                    let kind = match q.kind.as_str() {
                        "type" => QuotKind::Type,
                        "ctor" => QuotKind::Ctor,
                        "lift" => QuotKind::Lift,
                        "ind" => QuotKind::Ind,
                        other => {
                            return Err(de::Error::custom(format!("unknown quot kind `{other}`")));
                        }
                    };
                    decl_payload = Some(CompactDecl::Quot {
                        name: to_u32_idx(q.name, "quot.name")?,
                        level_params: q
                            .level_params
                            .into_iter()
                            .map(|v| to_u32_idx(v, "quot.levelParams"))
                            .collect::<Result<_, _>>()?,
                        ty: to_u32_idx(q.ty, "quot.type")?,
                        kind,
                    });
                }
                "inductive" => {
                    if decl_payload.is_some() {
                        return Err(de::Error::custom("duplicate decl payload"));
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct TypeObj {
                        name: u64,
                        #[serde(rename = "levelParams")]
                        level_params: Vec<u64>,
                        #[serde(rename = "type")]
                        ty: u64,
                        #[serde(rename = "numParams")]
                        num_params: u64,
                        #[serde(rename = "numIndices")]
                        num_indices: u64,
                        all: Vec<u64>,
                        ctors: Vec<u64>,
                        #[serde(rename = "numNested")]
                        num_nested: u64,
                        #[serde(rename = "isRec")]
                        is_rec: bool,
                        #[serde(rename = "isUnsafe")]
                        is_unsafe: bool,
                        #[serde(rename = "isReflexive")]
                        is_reflexive: bool,
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct CtorObj {
                        name: u64,
                        #[serde(rename = "levelParams")]
                        level_params: Vec<u64>,
                        #[serde(rename = "type")]
                        ty: u64,
                        induct: u64,
                        cidx: u64,
                        #[serde(rename = "numParams")]
                        num_params: u64,
                        #[serde(rename = "numFields")]
                        num_fields: u64,
                        #[serde(rename = "isUnsafe")]
                        is_unsafe: bool,
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct RuleObj {
                        ctor: u64,
                        nfields: u64,
                        rhs: u64,
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct RecObj {
                        name: u64,
                        #[serde(rename = "levelParams")]
                        level_params: Vec<u64>,
                        #[serde(rename = "type")]
                        ty: u64,
                        all: Vec<u64>,
                        #[serde(rename = "numParams")]
                        num_params: u64,
                        #[serde(rename = "numIndices")]
                        num_indices: u64,
                        #[serde(rename = "numMotives")]
                        num_motives: u64,
                        #[serde(rename = "numMinors")]
                        num_minors: u64,
                        rules: Vec<RuleObj>,
                        k: bool,
                        #[serde(rename = "isUnsafe")]
                        is_unsafe: bool,
                    }
                    #[derive(Deserialize)]
                    #[serde(deny_unknown_fields)]
                    struct IndObj {
                        types: Vec<TypeObj>,
                        ctors: Vec<CtorObj>,
                        recs: Vec<RecObj>,
                    }
                    let ind: IndObj = map.next_value()?;
                    if ind.types.is_empty() {
                        return Err(de::Error::custom("inductive record has empty `types`"));
                    }
                    if ind.recs.is_empty() {
                        return Err(de::Error::custom("inductive record has empty `recs`"));
                    }
                    let mut types = Vec::with_capacity(ind.types.len());
                    for t in ind.types {
                        types.push(InductTypeDecl {
                            name: to_u32_idx(t.name, "induct.name")?,
                            level_params: t
                                .level_params
                                .into_iter()
                                .map(|v| to_u32_idx(v, "induct.levelParams"))
                                .collect::<Result<_, _>>()?,
                            ty: to_u32_idx(t.ty, "induct.type")?,
                            num_params: t.num_params,
                            num_indices: t.num_indices,
                            all: t
                                .all
                                .into_iter()
                                .map(|v| to_u32_idx(v, "induct.all"))
                                .collect::<Result<_, _>>()?,
                            ctors: t
                                .ctors
                                .into_iter()
                                .map(|v| to_u32_idx(v, "induct.ctors"))
                                .collect::<Result<_, _>>()?,
                            num_nested: t.num_nested,
                            is_rec: t.is_rec,
                            is_unsafe: t.is_unsafe,
                            is_reflexive: t.is_reflexive,
                        });
                    }
                    let mut ctors = Vec::with_capacity(ind.ctors.len());
                    for c in ind.ctors {
                        ctors.push(InductCtorDecl {
                            name: to_u32_idx(c.name, "ctor.name")?,
                            level_params: c
                                .level_params
                                .into_iter()
                                .map(|v| to_u32_idx(v, "ctor.levelParams"))
                                .collect::<Result<_, _>>()?,
                            ty: to_u32_idx(c.ty, "ctor.type")?,
                            induct: to_u32_idx(c.induct, "ctor.induct")?,
                            cidx: c.cidx,
                            num_params: c.num_params,
                            num_fields: c.num_fields,
                            is_unsafe: c.is_unsafe,
                        });
                    }
                    let mut recs = Vec::with_capacity(ind.recs.len());
                    for r in ind.recs {
                        let mut rules = Vec::with_capacity(r.rules.len());
                        for ru in r.rules {
                            rules.push(RecursorRuleDecl {
                                ctor: to_u32_idx(ru.ctor, "rec.rule.ctor")?,
                                nfields: ru.nfields,
                                rhs: to_u32_idx(ru.rhs, "rec.rule.rhs")?,
                            });
                        }
                        recs.push(InductRecDecl {
                            name: to_u32_idx(r.name, "rec.name")?,
                            level_params: r
                                .level_params
                                .into_iter()
                                .map(|v| to_u32_idx(v, "rec.levelParams"))
                                .collect::<Result<_, _>>()?,
                            ty: to_u32_idx(r.ty, "rec.type")?,
                            all: r
                                .all
                                .into_iter()
                                .map(|v| to_u32_idx(v, "rec.all"))
                                .collect::<Result<_, _>>()?,
                            num_params: r.num_params,
                            num_indices: r.num_indices,
                            num_motives: r.num_motives,
                            num_minors: r.num_minors,
                            rules,
                            k: r.k,
                            is_unsafe: r.is_unsafe,
                        });
                    }
                    decl_payload = Some(CompactDecl::Inductive { types, ctors, recs });
                }
                other => {
                    return Err(de::Error::custom(format!("unexpected top-level key `{other}`")));
                }
            }
        }

        match (
            key_count,
            meta_payload,
            in_id,
            name_payload,
            il_id,
            level_payload,
            ie_id,
            expr_payload,
            decl_payload,
        ) {
            (1, Some(m), None, None, None, None, None, None, None) => Ok(ParsedRecord::Meta(m)),
            (2, None, Some(id), Some(n), None, None, None, None, None) => {
                Ok(ParsedRecord::Name(id, n))
            }
            (2, None, None, None, Some(id), Some(l), None, None, None) => {
                Ok(ParsedRecord::Level(id, l))
            }
            (2, None, None, None, None, None, Some(id), Some(e), None) => {
                Ok(ParsedRecord::Expr(id, e))
            }
            (1, None, None, None, None, None, None, None, Some(d)) => Ok(ParsedRecord::Decl(d)),
            _ => Err(de::Error::custom("malformed NDJSON record key combination")),
        }
    }
}

/// Classification of an NDJSON stream used to route cap, ID-contiguity, and
/// decode errors to the exact exit-code contract.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StreamRole {
    SealedChunk,
    SingleCache,
    Suffix,
    Supplement,
}

fn parse_chunk_reader<R: BufRead>(
    mut reader: R,
    label: &str,
    expect_meta_first: bool,
    cap_exceeded: Option<&Cell<bool>>,
    role: StreamRole,
) -> Result<ChunkBuffer, MergeError> {
    let cap_error = |msg: String| match role {
        StreamRole::SealedChunk | StreamRole::SingleCache => MergeError::IntegrityMismatch(msg),
        StreamRole::Suffix => MergeError::MalformedNdjson(msg),
        StreamRole::Supplement => MergeError::SupplementFailed(msg),
    };
    let id_error = |msg: String| match role {
        StreamRole::SealedChunk => MergeError::IntegrityMismatch(msg),
        StreamRole::SingleCache | StreamRole::Suffix | StreamRole::Supplement => {
            MergeError::MalformedNdjson(msg)
        }
    };

    let mut chunk = ChunkBuffer::new();
    let mut line = String::with_capacity(4096);
    loop {
        line.clear();
        let n = reader.read_line(&mut line).map_err(|e| {
            if cap_exceeded.is_some_and(Cell::get) {
                cap_error(format!("{label}: {e}"))
            } else if e.kind() == io::ErrorKind::InvalidData {
                MergeError::MalformedNdjson(format!("{label}: invalid UTF-8 or stream data: {e}"))
            } else {
                MergeError::Io(format!("{label}: read error: {e}"))
            }
        })?;
        if n == 0 {
            break;
        }
        chunk.lines_read += 1;
        if chunk.lines_read > MAX_NDJSON_LINES {
            return Err(MergeError::MalformedNdjson(format!(
                "{label}: exceeds maximum line count ({MAX_NDJSON_LINES})"
            )));
        }
        chunk.max_line_bytes = chunk.max_line_bytes.max(n);
        let trimmed = line.trim_end_matches('\n');
        if trimmed.ends_with('\r') {
            return Err(MergeError::MalformedNdjson(format!(
                "{label}:{}: unexpected CR in NDJSON line",
                chunk.lines_read
            )));
        }
        if trimmed.is_empty() {
            return Err(MergeError::MalformedNdjson(format!(
                "{label}:{}: empty NDJSON line",
                chunk.lines_read
            )));
        }
        let seed = RecordSeed {
            const_us_pool: &mut chunk.const_us_pool,
            nat_lits: &mut chunk.nat_lits,
            str_lits: &mut chunk.str_lits,
        };
        let mut de = serde_json::Deserializer::from_str(trimmed);
        let rec = seed.deserialize(&mut de).map_err(|e| {
            MergeError::MalformedNdjson(format!("{label}:{}: {e}", chunk.lines_read))
        })?;
        de.end().map_err(|e| {
            MergeError::MalformedNdjson(format!("{label}:{}: trailing data: {e}", chunk.lines_read))
        })?;

        if expect_meta_first && chunk.lines_read == 1 {
            match rec {
                ParsedRecord::Meta(m) => {
                    chunk.meta = Some(m);
                    continue;
                }
                _ => {
                    return Err(MergeError::MalformedNdjson(format!(
                        "{label}:1: expected `meta` header on first line"
                    )));
                }
            }
        }

        match rec {
            ParsedRecord::Meta(_) => {
                return Err(MergeError::MalformedNdjson(format!(
                    "{label}:{}: unexpected `meta` record after line 1",
                    chunk.lines_read
                )));
            }
            ParsedRecord::Name(id, name) => {
                if let Some(expected) = chunk.in_start.map(|_| chunk.in_next) {
                    if id != expected {
                        return Err(id_error(format!(
                            "{label}:{}: non-contiguous name id {id} (expected {expected})",
                            chunk.lines_read
                        )));
                    }
                } else {
                    if id == 0 {
                        return Err(MergeError::MalformedNdjson(format!(
                            "{label}:{}: name id 0 is reserved for anonymous",
                            chunk.lines_read
                        )));
                    }
                    if expect_meta_first && id != 1 {
                        return Err(id_error(format!(
                            "{label}:{}: first name id must be 1, got {id}",
                            chunk.lines_read
                        )));
                    }
                    chunk.in_start = Some(id);
                }
                let pre = match &name {
                    CompactName::Str(p, _) | CompactName::Num(p, _) => *p,
                    CompactName::Anonymous => 0,
                };
                if pre >= id {
                    return Err(MergeError::MalformedNdjson(format!(
                        "{label}:{}: name {id} forward-references prefix {pre}",
                        chunk.lines_read
                    )));
                }
                chunk.in_next = id
                    .checked_add(1)
                    .ok_or_else(|| MergeError::MalformedNdjson("name id overflow".into()))?;
                chunk.names.push(name);
            }
            ParsedRecord::Level(id, level) => {
                if let Some(expected) = chunk.il_start.map(|_| chunk.il_next) {
                    if id != expected {
                        return Err(id_error(format!(
                            "{label}:{}: non-contiguous level id {id} (expected {expected})",
                            chunk.lines_read
                        )));
                    }
                } else {
                    if id == 0 {
                        return Err(MergeError::MalformedNdjson(format!(
                            "{label}:{}: level id 0 is reserved for zero",
                            chunk.lines_read
                        )));
                    }
                    if expect_meta_first && id != 1 {
                        return Err(id_error(format!(
                            "{label}:{}: first level id must be 1, got {id}",
                            chunk.lines_read
                        )));
                    }
                    chunk.il_start = Some(id);
                }
                match level {
                    CompactLevel::Succ(a) if a >= id => {
                        return Err(MergeError::MalformedNdjson(format!(
                            "{label}:{}: level {id} forward-references {a}",
                            chunk.lines_read
                        )));
                    }
                    CompactLevel::Max(a, b) | CompactLevel::IMax(a, b) if a >= id || b >= id => {
                        return Err(MergeError::MalformedNdjson(format!(
                            "{label}:{}: level {id} forward-references ({a}, {b})",
                            chunk.lines_read
                        )));
                    }
                    _ => {}
                }
                chunk.il_next = id
                    .checked_add(1)
                    .ok_or_else(|| MergeError::MalformedNdjson("level id overflow".into()))?;
                chunk.levels.push(level);
            }
            ParsedRecord::Expr(id, expr) => {
                if let Some(expected) = chunk.ie_start.map(|_| chunk.ie_next) {
                    if id != expected {
                        return Err(id_error(format!(
                            "{label}:{}: non-contiguous expr id {id} (expected {expected})",
                            chunk.lines_read
                        )));
                    }
                } else {
                    if expect_meta_first && id != 0 {
                        return Err(id_error(format!(
                            "{label}:{}: first expr id must be 0, got {id}",
                            chunk.lines_read
                        )));
                    }
                    chunk.ie_start = Some(id);
                }
                let bad_child = match expr {
                    CompactExpr::App { fn_expr, arg } => fn_expr >= id || arg >= id,
                    CompactExpr::Lam { ty, body, .. } | CompactExpr::ForallE { ty, body, .. } => {
                        ty >= id || body >= id
                    }
                    CompactExpr::LetE { ty, value, body, .. } => {
                        ty >= id || value >= id || body >= id
                    }
                    CompactExpr::Proj { struct_expr, .. } => struct_expr >= id,
                    CompactExpr::MData { expr: inner, .. } => inner >= id,
                    CompactExpr::BVar(_)
                    | CompactExpr::Sort(_)
                    | CompactExpr::Const { .. }
                    | CompactExpr::NatVal(_)
                    | CompactExpr::StrVal(_) => false,
                };
                if bad_child {
                    return Err(MergeError::MalformedNdjson(format!(
                        "{label}:{}: expr {id} contains non-backward expr reference",
                        chunk.lines_read
                    )));
                }
                chunk.ie_next = id
                    .checked_add(1)
                    .ok_or_else(|| MergeError::MalformedNdjson("expr id overflow".into()))?;
                chunk.exprs.push(expr);
            }
            ParsedRecord::Decl(decl) => {
                chunk.decls.push(decl);
            }
        }
    }
    if expect_meta_first && chunk.meta.is_none() {
        return Err(MergeError::MalformedNdjson(format!("{label}: empty NDJSON stream")));
    }
    Ok(chunk)
}

/// Stitch one or more sequential [`ChunkBuffer`]s into a verified
/// [`NdjsonSource`].
fn stitch_chunks(
    chunks: Vec<ChunkBuffer>,
    label: String,
    raw_bytes: u64,
    raw_sha256: Option<String>,
) -> Result<NdjsonSource, MergeError> {
    let total_names: usize = 1 + chunks.iter().map(|c| c.names.len()).sum::<usize>();
    let total_levels: usize = 1 + chunks.iter().map(|c| c.levels.len()).sum::<usize>();
    let total_exprs: usize = chunks.iter().map(|c| c.exprs.len()).sum();
    let total_us: usize = chunks.iter().map(|c| c.const_us_pool.len()).sum();
    let total_decls: usize = chunks.iter().map(|c| c.decls.len()).sum();

    let mut meta: Option<ExportMeta> = None;
    let mut names = Vec::with_capacity(total_names);
    names.push(CompactName::Anonymous);
    let mut levels = Vec::with_capacity(total_levels);
    levels.push(CompactLevel::Zero);
    let mut exprs = Vec::with_capacity(total_exprs);
    let mut const_us_pool = Vec::with_capacity(total_us);
    let mut nat_lits = Vec::new();
    let mut str_lits = Vec::new();
    let mut decls = Vec::with_capacity(total_decls);
    let mut max_line_bytes = 0usize;

    for (cidx, chunk) in chunks.into_iter().enumerate() {
        max_line_bytes = max_line_bytes.max(chunk.max_line_bytes);
        if cidx == 0 {
            meta = chunk.meta;
        } else if chunk.meta.is_some() {
            return Err(MergeError::MalformedNdjson(format!(
                "{label}: unexpected `meta` header in chunk {cidx}"
            )));
        }

        if let Some(start) = chunk.in_start
            && start as usize != names.len()
        {
            return Err(MergeError::IntegrityMismatch(format!(
                "{label}: chunk {cidx} name id gap: starts at {start}, expected {}",
                names.len()
            )));
        }
        if let Some(start) = chunk.il_start
            && start as usize != levels.len()
        {
            return Err(MergeError::IntegrityMismatch(format!(
                "{label}: chunk {cidx} level id gap: starts at {start}, expected {}",
                levels.len()
            )));
        }
        if let Some(start) = chunk.ie_start
            && start as usize != exprs.len()
        {
            return Err(MergeError::IntegrityMismatch(format!(
                "{label}: chunk {cidx} expr id gap: starts at {start}, expected {}",
                exprs.len()
            )));
        }

        let us_offset = u32::try_from(const_us_pool.len())
            .map_err(|_| MergeError::MalformedNdjson("const_us_pool overflow".into()))?;
        let nat_offset = u32::try_from(nat_lits.len())
            .map_err(|_| MergeError::MalformedNdjson("nat_lits overflow".into()))?;
        let str_offset = u32::try_from(str_lits.len())
            .map_err(|_| MergeError::MalformedNdjson("str_lits overflow".into()))?;

        names.extend(chunk.names);
        levels.extend(chunk.levels);
        const_us_pool.extend(chunk.const_us_pool);
        nat_lits.extend(chunk.nat_lits);
        str_lits.extend(chunk.str_lits);
        if us_offset == 0 && nat_offset == 0 && str_offset == 0 {
            exprs.extend(chunk.exprs);
        } else {
            exprs.extend(chunk.exprs.into_iter().map(|e| match e {
                CompactExpr::Const { name, us_start, us_len } => {
                    CompactExpr::Const { name, us_start: us_start + us_offset, us_len }
                }
                CompactExpr::NatVal(i) => CompactExpr::NatVal(i + nat_offset),
                CompactExpr::StrVal(i) => CompactExpr::StrVal(i + str_offset),
                other => other,
            }));
        }
        decls.extend(chunk.decls);
    }

    let meta = meta.ok_or_else(|| {
        MergeError::MalformedNdjson(format!("{label}: missing `meta` header on line 1"))
    })?;

    // Validate name depth/byte bounds and cross-table references in O(N).
    let n_names = names.len() as u32;
    let n_levels = levels.len() as u32;
    let n_exprs = exprs.len() as u32;

    let mut name_depths = vec![0u32; names.len()];
    let mut name_lens = vec![0u32; names.len()];
    for (idx, nm) in names.iter().enumerate().skip(1) {
        let (pre, part_len) = match nm {
            CompactName::Anonymous => unreachable!(),
            CompactName::Str(pre, s) => (*pre, s.len()),
            CompactName::Num(pre, n) => (*pre, n.checked_ilog10().unwrap_or(0) as usize + 1),
        };
        if pre as usize >= idx {
            return Err(MergeError::MalformedNdjson(format!(
                "{label}: name {idx} invalid prefix {pre}"
            )));
        }
        let depth = name_depths[pre as usize].saturating_add(1);
        let rendered = if pre == 0 {
            part_len as u32
        } else {
            name_lens[pre as usize].saturating_add(1).saturating_add(part_len as u32)
        };
        if depth as usize > MAX_NAME_DEPTH {
            return Err(MergeError::MalformedNdjson(format!(
                "{label}: name {idx} exceeds maximum depth ({MAX_NAME_DEPTH})"
            )));
        }
        if rendered as usize > MAX_NAME_BYTES {
            return Err(MergeError::MalformedNdjson(format!(
                "{label}: name {idx} exceeds maximum byte length ({MAX_NAME_BYTES})"
            )));
        }
        name_depths[idx] = depth;
        name_lens[idx] = rendered;
    }

    for (idx, lv) in levels.iter().enumerate().skip(1) {
        if let CompactLevel::Param(nid) = *lv
            && nid >= n_names
        {
            return Err(MergeError::MalformedNdjson(format!(
                "{label}: level {idx} references out-of-range name {nid}"
            )));
        }
    }

    for (idx, ex) in exprs.iter().enumerate() {
        let ok = match *ex {
            CompactExpr::Sort(l) => l < n_levels,
            CompactExpr::Const { name, us_start, us_len } => {
                let s = us_start as usize;
                let us = &const_us_pool[s..s + us_len as usize];
                name < n_names && us.iter().all(|&u| u < n_levels)
            }
            CompactExpr::Lam { name, .. }
            | CompactExpr::ForallE { name, .. }
            | CompactExpr::LetE { name, .. } => name < n_names,
            CompactExpr::Proj { type_name, .. } => type_name < n_names,
            CompactExpr::BVar(_)
            | CompactExpr::App { .. }
            | CompactExpr::NatVal(_)
            | CompactExpr::StrVal(_)
            | CompactExpr::MData { .. } => true,
        };
        if !ok {
            return Err(MergeError::MalformedNdjson(format!(
                "{label}: expr {idx} contains out-of-range table reference"
            )));
        }
    }

    let check_n = |id: u32, what: &str| -> Result<(), MergeError> {
        if id < n_names {
            Ok(())
        } else {
            Err(MergeError::MalformedNdjson(format!(
                "{label}: {what} references out-of-range name {id}"
            )))
        }
    };
    let check_e = |id: u32, what: &str| -> Result<(), MergeError> {
        if id < n_exprs {
            Ok(())
        } else {
            Err(MergeError::MalformedNdjson(format!(
                "{label}: {what} references out-of-range expr {id}"
            )))
        }
    };

    for d in &decls {
        match d {
            CompactDecl::Axiom { name, level_params, ty, .. }
            | CompactDecl::Quot { name, level_params, ty, .. } => {
                check_n(*name, "decl.name")?;
                for &p in level_params {
                    check_n(p, "decl.levelParams")?;
                }
                check_e(*ty, "decl.type")?;
            }
            CompactDecl::Def { name, level_params, ty, value, all, .. }
            | CompactDecl::Thm { name, level_params, ty, value, all }
            | CompactDecl::Opaque { name, level_params, ty, value, all, .. } => {
                check_n(*name, "decl.name")?;
                for &p in level_params {
                    check_n(p, "decl.levelParams")?;
                }
                for &a in all {
                    check_n(a, "decl.all")?;
                }
                check_e(*ty, "decl.type")?;
                check_e(*value, "decl.value")?;
            }
            CompactDecl::Inductive { types, ctors, recs } => {
                for t in types {
                    check_n(t.name, "induct.name")?;
                    for &p in &t.level_params {
                        check_n(p, "induct.levelParams")?;
                    }
                    for &a in &t.all {
                        check_n(a, "induct.all")?;
                    }
                    for &c in &t.ctors {
                        check_n(c, "induct.ctors")?;
                    }
                    check_e(t.ty, "induct.type")?;
                }
                for c in ctors {
                    check_n(c.name, "ctor.name")?;
                    check_n(c.induct, "ctor.induct")?;
                    for &p in &c.level_params {
                        check_n(p, "ctor.levelParams")?;
                    }
                    check_e(c.ty, "ctor.type")?;
                }
                for r in recs {
                    check_n(r.name, "rec.name")?;
                    for &p in &r.level_params {
                        check_n(p, "rec.levelParams")?;
                    }
                    for &a in &r.all {
                        check_n(a, "rec.all")?;
                    }
                    check_e(r.ty, "rec.type")?;
                    for ru in &r.rules {
                        check_n(ru.ctor, "rec.rule.ctor")?;
                        check_e(ru.rhs, "rec.rule.rhs")?;
                    }
                }
            }
        }
    }

    let mut source = NdjsonSource {
        label,
        meta,
        names,
        levels,
        exprs,
        const_us_pool,
        nat_lits,
        str_lits,
        decls,
        decl_of: HashMap::with_capacity(total_decls),
        raw_bytes,
        raw_sha256,
        max_line_bytes,
    };

    let mut ids_buf = Vec::new();
    for i in 0..source.decls.len() {
        ids_buf.clear();
        source.decls[i].introduced_name_ids(&mut ids_buf);
        for &nid in &ids_buf {
            let cn = source.canon_name(nid);
            if source.decl_of.insert(cn.clone(), i).is_some() {
                return Err(MergeError::Conflict(format!(
                    "{}: duplicate declaration `{}`",
                    source.label,
                    cn.to_dotted()
                )));
            }
        }
    }

    Ok(source)
}

// ---------------------------------------------------------------------------
// Streaming chunk & single-stream loaders
// ---------------------------------------------------------------------------

struct VerifiedChunk {
    buffer: Result<ChunkBuffer, MergeError>,
    zstd_bytes: u64,
    raw_bytes: u64,
    pinned_file: Option<File>,
}

fn open_regular_no_symlink(
    path: &Path,
    label: &str,
    missing_is_integrity: bool,
) -> Result<(File, u64), MergeError> {
    let md = fs::symlink_metadata(path).map_err(|e| {
        if e.kind() == io::ErrorKind::NotFound {
            if missing_is_integrity {
                MergeError::IntegrityMismatch(format!(
                    "missing {label} `{}` -> fallback to Tier-3 overlay",
                    path.display()
                ))
            } else {
                MergeError::Io(format!("{label}: missing file `{}`", path.display()))
            }
        } else {
            MergeError::Io(format!("cannot stat {label} `{}`: {e}", path.display()))
        }
    })?;
    if md.file_type().is_symlink() || !md.is_file() {
        return Err(MergeError::SealPolicy(format!(
            "{label} `{}` must be a regular file (symlinks are disallowed)",
            path.display()
        )));
    }
    let file = File::open(path)
        .map_err(|e| MergeError::Io(format!("cannot open {label} `{}`: {e}", path.display())))?;
    let fmd = file
        .metadata()
        .map_err(|e| MergeError::Io(format!("cannot fstat {label} `{}`: {e}", path.display())))?;
    if !fmd.is_file() {
        return Err(MergeError::SealPolicy(format!(
            "{label} `{}` changed to non-regular file",
            path.display()
        )));
    }
    Ok((file, fmd.len()))
}

fn load_and_verify_chunk(
    file: File,
    expected: &PrefixChunkEntry,
    is_first: bool,
    chunk_max_raw_bytes: u64,
    archive_zstd_hasher: Option<&mut Sha256>,
    archive_raw_hasher: Option<&mut Sha256>,
    retain_file: bool,
) -> Result<VerifiedChunk, MergeError> {
    let label = format!("cache:{}", expected.file);
    let cap_exceeded = Rc::new(Cell::new(false));

    let (parsed, decode_err, zstd_sha256, zstd_bytes, raw_sha256, raw_bytes, file_back) =
        if expected.file.ends_with(".zst") {
            let mut zstd_reader =
                SharedHashingReader::new(file.take(expected.zstd_bytes + 1), archive_zstd_hasher);
            let mut drain_buf = [0u8; 4096];
            let (parsed, decode_err, raw_sha, raw_len) = match zstd::stream::read::Decoder::new(
                &mut zstd_reader,
            ) {
                Ok(dec) => {
                    let mut raw_reader = HashingReader::new(
                        dec,
                        Some(chunk_max_raw_bytes),
                        "chunk raw_bytes",
                        Rc::clone(&cap_exceeded),
                        archive_raw_hasher,
                        None,
                    );
                    let buf_reader = BufReader::with_capacity(256 * 1024, &mut raw_reader);
                    let parsed = parse_chunk_reader(
                        buf_reader,
                        &label,
                        is_first,
                        Some(cap_exceeded.as_ref()),
                        StreamRole::SealedChunk,
                    );
                    // Always drain remaining decompressed bytes so raw_sha256
                    // covers the full chunk.
                    let mut drain_err = None;
                    loop {
                        match raw_reader.read(&mut drain_buf) {
                            Ok(0) => break,
                            Ok(_) => {}
                            Err(e) => {
                                drain_err = Some(e.to_string());
                                break;
                            }
                        }
                    }
                    let (rsha, rlen, first_err) = raw_reader.finish();
                    (parsed, first_err.or(drain_err), rsha, rlen)
                }
                Err(e) => (
                    Err(MergeError::IntegrityMismatch(format!(
                        "chunk `{}` zstd header decode failed: {e} -> fallback to Tier-3 overlay",
                        expected.file
                    ))),
                    Some(e.to_string()),
                    String::new(),
                    0,
                ),
            };
            // Always drain remaining compressed bytes so zstd_sha256 covers the
            // entire file.
            loop {
                let n = zstd_reader.read(&mut drain_buf).map_err(|e| {
                    MergeError::Io(format!("chunk `{}` tail read failed: {e}", expected.file))
                })?;
                if n == 0 {
                    break;
                }
            }
            let (zstd_sha, zstd_len, taken) = zstd_reader.finish_into_inner();
            (parsed, decode_err, zstd_sha, zstd_len, raw_sha, raw_len, taken.into_inner())
        } else {
            let mut raw_reader = HashingReader::new(
                file.take(expected.zstd_bytes + 1),
                Some(chunk_max_raw_bytes),
                "chunk raw_bytes",
                Rc::clone(&cap_exceeded),
                archive_zstd_hasher,
                archive_raw_hasher,
            );
            let buf_reader = BufReader::with_capacity(256 * 1024, &mut raw_reader);
            let parsed = parse_chunk_reader(
                buf_reader,
                &label,
                is_first,
                Some(cap_exceeded.as_ref()),
                StreamRole::SealedChunk,
            );
            let mut drain_buf = [0u8; 4096];
            let mut drain_err = None;
            loop {
                match raw_reader.read(&mut drain_buf) {
                    Ok(0) => break,
                    Ok(_) => {}
                    Err(e) => {
                        drain_err = Some(e.to_string());
                        break;
                    }
                }
            }
            let (raw_sha, raw_len, first_err, taken) = raw_reader.finish_into_inner();
            (
                parsed,
                first_err.or(drain_err),
                raw_sha.clone(),
                raw_len,
                raw_sha,
                raw_len,
                taken.into_inner(),
            )
        };

    // Normative check order: zstd_bytes -> chunk zstd_sha256 -> chunk
    // raw_sha256 -> chunk raw_bytes. All integrity checks run BEFORE surfacing
    // parse errors so any 1-byte tamper exits rc=4.
    if zstd_bytes != expected.zstd_bytes {
        return Err(MergeError::IntegrityMismatch(format!(
            "chunk `{}` zstd_bytes {zstd_bytes} != sealed {} -> fallback to Tier-3 overlay",
            expected.file, expected.zstd_bytes
        )));
    }
    if zstd_sha256 != expected.zstd_sha256 {
        return Err(MergeError::IntegrityMismatch(format!(
            "chunk `{}` zstd sha256 mismatch: got {zstd_sha256}, expected {} -> fallback to Tier-3 overlay",
            expected.file, expected.zstd_sha256
        )));
    }
    if let Some(err_msg) = decode_err {
        return Err(MergeError::IntegrityMismatch(format!(
            "chunk `{}` stream decode failed: {err_msg} -> fallback to Tier-3 overlay",
            expected.file
        )));
    }
    if raw_sha256 != expected.raw_sha256 {
        return Err(MergeError::IntegrityMismatch(format!(
            "chunk `{}` raw sha256 mismatch: got {raw_sha256}, expected {} -> fallback to Tier-3 overlay",
            expected.file, expected.raw_sha256
        )));
    }
    if raw_bytes != expected.raw_bytes {
        return Err(MergeError::IntegrityMismatch(format!(
            "chunk `{}` raw_bytes {raw_bytes} != sealed {} -> fallback to Tier-3 overlay",
            expected.file, expected.raw_bytes
        )));
    }

    Ok(VerifiedChunk {
        buffer: parsed,
        zstd_bytes,
        raw_bytes,
        pinned_file: retain_file.then_some(file_back),
    })
}

/// Complete ordered concatenated archive digest verification across the pinned
/// file descriptors of chunks `1..n` (chunk 0 already fed `zstd_hasher` and
/// `raw_hasher` during Pass 1), re-verifying each chunk's per-chunk digests on
/// the same pinned FD to prevent any path-reopen TOCTOU.
fn verify_archive_digests_tail(
    tail_chunks: &[PrefixChunkEntry],
    tail_files: Vec<File>,
    chunk_max_raw_bytes: u64,
    mut zstd_hasher: Sha256,
    mut raw_hasher: Sha256,
    expected_zstd_sha256: &str,
    expected_raw_sha256: &str,
) -> Result<(), MergeError> {
    let mut buf = vec![0u8; 256 * 1024];

    for (c, mut file) in tail_chunks.iter().zip(tail_files) {
        file.seek(SeekFrom::Start(0)).map_err(|e| {
            MergeError::Io(format!("seek(0) failed on pinned chunk `{}`: {e}", c.file))
        })?;
        let mut bounded_file = file.take(c.zstd_bytes + 1);
        let mut chunk_zstd_h = Sha256::new();
        let mut chunk_raw_h = Sha256::new();
        if c.file.ends_with(".zst") {
            struct TeeHasher<'a, R> {
                inner: R,
                archive_h: &'a mut Sha256,
                chunk_h: &'a mut Sha256,
                bytes: u64,
            }
            impl<R: Read> Read for TeeHasher<'_, R> {
                fn read(&mut self, dst: &mut [u8]) -> io::Result<usize> {
                    let n = self.inner.read(dst)?;
                    if n > 0 {
                        self.bytes = self.bytes.saturating_add(n as u64);
                        self.archive_h.update(&dst[..n]);
                        self.chunk_h.update(&dst[..n]);
                    }
                    Ok(n)
                }
            }
            let mut tee = TeeHasher {
                inner: &mut bounded_file,
                archive_h: &mut zstd_hasher,
                chunk_h: &mut chunk_zstd_h,
                bytes: 0,
            };
            let mut dec = zstd::stream::read::Decoder::new(&mut tee).map_err(|e| {
                MergeError::IntegrityMismatch(format!(
                    "chunk `{}` zstd decode failed during archive check: {e}",
                    c.file
                ))
            })?;
            let mut chunk_raw = 0u64;
            loop {
                let n = dec.read(&mut buf).map_err(|e| {
                    MergeError::IntegrityMismatch(format!(
                        "chunk `{}` zstd stream error during archive check: {e}",
                        c.file
                    ))
                })?;
                if n == 0 {
                    break;
                }
                chunk_raw = chunk_raw.saturating_add(n as u64);
                if chunk_raw > chunk_max_raw_bytes {
                    return Err(MergeError::IntegrityMismatch(format!(
                        "chunk `{}` decompressed size exceeded cap ({chunk_max_raw_bytes})",
                        c.file
                    )));
                }
                raw_hasher.update(&buf[..n]);
                chunk_raw_h.update(&buf[..n]);
            }
            // Drain any trailing bytes past the zstd frame.
            while tee
                .read(&mut buf)
                .map_err(|e| MergeError::Io(format!("read error on pinned `{}`: {e}", c.file)))?
                > 0
            {}
            if tee.bytes != c.zstd_bytes {
                return Err(MergeError::IntegrityMismatch(format!(
                    "chunk `{}` zstd_bytes {} != sealed {} -> fallback to Tier-3 overlay",
                    c.file, tee.bytes, c.zstd_bytes
                )));
            }
            if chunk_raw != c.raw_bytes {
                return Err(MergeError::IntegrityMismatch(format!(
                    "chunk `{}` raw_bytes {chunk_raw} != sealed {} -> fallback to Tier-3 overlay",
                    c.file, c.raw_bytes
                )));
            }
        } else {
            let mut read_bytes = 0u64;
            loop {
                let n = bounded_file.read(&mut buf).map_err(|e| {
                    MergeError::Io(format!("read error on pinned `{}`: {e}", c.file))
                })?;
                if n == 0 {
                    break;
                }
                read_bytes = read_bytes.saturating_add(n as u64);
                if read_bytes > chunk_max_raw_bytes {
                    return Err(MergeError::IntegrityMismatch(format!(
                        "chunk `{}` raw size exceeded cap ({chunk_max_raw_bytes})",
                        c.file
                    )));
                }
                zstd_hasher.update(&buf[..n]);
                chunk_zstd_h.update(&buf[..n]);
                raw_hasher.update(&buf[..n]);
                chunk_raw_h.update(&buf[..n]);
            }
            if read_bytes != c.zstd_bytes {
                return Err(MergeError::IntegrityMismatch(format!(
                    "chunk `{}` zstd_bytes {read_bytes} != sealed {} -> fallback to Tier-3 overlay",
                    c.file, c.zstd_bytes
                )));
            }
        }
        let got_cz = encode_hex(&chunk_zstd_h.finalize());
        if got_cz != c.zstd_sha256 {
            return Err(MergeError::IntegrityMismatch(format!(
                "chunk `{}` zstd sha256 changed on pinned FD: got {got_cz}, expected {} -> fallback to Tier-3 overlay",
                c.file, c.zstd_sha256
            )));
        }
        let got_cr = encode_hex(&chunk_raw_h.finalize());
        if got_cr != c.raw_sha256 {
            return Err(MergeError::IntegrityMismatch(format!(
                "chunk `{}` raw sha256 changed on pinned FD: got {got_cr}, expected {} -> fallback to Tier-3 overlay",
                c.file, c.raw_sha256
            )));
        }
    }

    let got_zstd = encode_hex(&zstd_hasher.finalize());
    if got_zstd != expected_zstd_sha256 {
        return Err(MergeError::IntegrityMismatch(format!(
            "archive (concatenated chunks) zstd sha256 mismatch: got {got_zstd}, expected {expected_zstd_sha256} -> fallback to Tier-3 overlay"
        )));
    }
    let got_raw = encode_hex(&raw_hasher.finalize());
    if got_raw != expected_raw_sha256 {
        return Err(MergeError::IntegrityMismatch(format!(
            "archive (concatenated chunks) raw sha256 mismatch: got {got_raw}, expected {expected_raw_sha256} -> fallback to Tier-3 overlay"
        )));
    }
    Ok(())
}

/// Load and verify a sealed chunked prefix NDJSON cache using at most `threads`
/// concurrent worker threads (default `2`).
///
/// All chunk files are opened once up front as non-symlink regular files to
/// prevent path-reopen TOCTOU. When `worker_count == 1`, per-chunk and
/// concatenated archive digests (`zstd_sha256` and `raw_sha256`) are computed
/// in a single sequential pass. When `worker_count > 1`, chunks are parsed in
/// parallel across `worker_count` workers (`<= threads`), with chunk 0 feeding
/// the archive hashers directly during Pass 1 and chunks `1..n` completing
/// ordered archive verification over their pinned file descriptors after
/// workers join.
pub fn load_sealed_cache(
    seal: &PrefixSealV2,
    seal_dir: &Path,
    threads: usize,
) -> Result<NdjsonSource, MergeError> {
    let cache_meta = &seal.prefix_ndjson_cache;
    let n_chunks = cache_meta.chunks.len();
    let worker_count = threads.max(1).min(n_chunks);

    // Pre-open every chunk path once up front so symlinks, non-regular files,
    // and missing/resized chunks fail closed before spawning threads and every
    // subsequent read operates on the pinned File descriptor.
    let mut open_files: Vec<Option<File>> = Vec::with_capacity(n_chunks);
    for entry in &cache_meta.chunks {
        let p = seal_dir.join(&entry.file);
        let (file, len) = open_regular_no_symlink(&p, "prefix chunk", true)?;
        if len != entry.zstd_bytes {
            return Err(MergeError::IntegrityMismatch(format!(
                "chunk `{}` zstd_bytes {len} != sealed {} -> fallback to Tier-3 overlay",
                entry.file, entry.zstd_bytes
            )));
        }
        open_files.push(Some(file));
    }

    let verified: Vec<VerifiedChunk> = if worker_count == 1 {
        let mut archive_zstd = Sha256::new();
        let mut archive_raw = Sha256::new();
        let mut out = Vec::with_capacity(n_chunks);
        for (idx, (entry, file_slot)) in cache_meta.chunks.iter().zip(open_files).enumerate() {
            out.push(load_and_verify_chunk(
                file_slot.expect("pre-opened file"),
                entry,
                idx == 0,
                cache_meta.chunk_max_raw_bytes,
                Some(&mut archive_zstd),
                Some(&mut archive_raw),
                false,
            )?);
        }
        let got_zstd = encode_hex(&archive_zstd.finalize());
        if got_zstd != cache_meta.zstd_sha256 {
            return Err(MergeError::IntegrityMismatch(format!(
                "archive (concatenated chunks) zstd sha256 mismatch: got {got_zstd}, expected {} -> fallback to Tier-3 overlay",
                cache_meta.zstd_sha256
            )));
        }
        let got_raw = encode_hex(&archive_raw.finalize());
        if got_raw != cache_meta.raw_sha256 {
            return Err(MergeError::IntegrityMismatch(format!(
                "archive (concatenated chunks) raw sha256 mismatch: got {got_raw}, expected {} -> fallback to Tier-3 overlay",
                cache_meta.raw_sha256
            )));
        }
        out
    } else {
        // Partition chunk indices and pre-opened FDs across `worker_count`
        // threads (`<= threads`). Worker 0 streams chunk 0 directly into
        // `archive_zstd`/`archive_raw` during Pass 1 so chunk 0 is never
        // decompressed twice.
        let mut worker_assignments: Vec<Vec<(usize, File)>> =
            (0..worker_count).map(|_| Vec::new()).collect();
        for (idx, file_slot) in open_files.into_iter().enumerate() {
            worker_assignments[idx % worker_count].push((idx, file_slot.expect("pre-opened file")));
        }

        let mut archive_zstd = Sha256::new();
        let mut archive_raw = Sha256::new();
        let mut results: Vec<Option<Result<VerifiedChunk, MergeError>>> =
            (0..n_chunks).map(|_| None).collect();
        thread::scope(|scope| {
            let mut handles = Vec::with_capacity(worker_count);
            let mut archive_pair = Some((&mut archive_zstd, &mut archive_raw));
            for (wid, assigned) in worker_assignments.into_iter().enumerate() {
                let mut chunk0_hashers = if wid == 0 { archive_pair.take() } else { None };
                handles.push(scope.spawn(move || {
                    let mut local = Vec::with_capacity(assigned.len());
                    for (idx, file) in assigned {
                        let entry = &cache_meta.chunks[idx];
                        let r = if idx == 0 {
                            let (az, ar) = chunk0_hashers.take().expect("worker 0 owns chunk 0");
                            load_and_verify_chunk(
                                file,
                                entry,
                                true,
                                cache_meta.chunk_max_raw_bytes,
                                Some(az),
                                Some(ar),
                                false,
                            )
                        } else {
                            load_and_verify_chunk(
                                file,
                                entry,
                                false,
                                cache_meta.chunk_max_raw_bytes,
                                None,
                                None,
                                true,
                            )
                        };
                        local.push((idx, r));
                    }
                    local
                }));
            }
            for h in handles {
                let pairs = h
                    .join()
                    .map_err(|_| MergeError::Io("prefix chunk parser thread panicked".into()))?;
                for (idx, r) in pairs {
                    results[idx] = Some(r);
                }
            }
            Ok::<(), MergeError>(())
        })?;

        // Surface per-chunk integrity failures deterministically before
        // verifying ordered concatenated archive digests over pinned FDs
        // `1..n`.
        let mut out = Vec::with_capacity(n_chunks);
        for slot in results {
            out.push(slot.expect("every chunk index was assigned")?);
        }
        let tail_files: Vec<File> = out
            .iter_mut()
            .skip(1)
            .map(|v| v.pinned_file.take().expect("chunk 1..n retains pinned file"))
            .collect();
        verify_archive_digests_tail(
            &cache_meta.chunks[1..],
            tail_files,
            cache_meta.chunk_max_raw_bytes,
            archive_zstd,
            archive_raw,
            &cache_meta.zstd_sha256,
            &cache_meta.raw_sha256,
        )?;
        out
    };

    let total_raw: u64 = verified.iter().map(|v| v.raw_bytes).sum();
    let total_zstd: u64 = verified.iter().map(|v| v.zstd_bytes).sum();
    if total_raw != cache_meta.raw_bytes {
        return Err(MergeError::IntegrityMismatch(format!(
            "total raw_bytes {total_raw} != sealed {}",
            cache_meta.raw_bytes
        )));
    }
    if total_zstd != cache_meta.zstd_bytes {
        return Err(MergeError::IntegrityMismatch(format!(
            "total zstd_bytes {total_zstd} != sealed {}",
            cache_meta.zstd_bytes
        )));
    }

    let mut buffers = Vec::with_capacity(verified.len());
    for v in verified {
        buffers.push(v.buffer?);
    }
    let source =
        stitch_chunks(buffers, "cache".to_owned(), total_raw, Some(cache_meta.raw_sha256.clone()))?;

    if source.decls.len() as u64 != cache_meta.decl_count {
        return Err(MergeError::IntegrityMismatch(format!(
            "prefix decl_count {} != sealed {} -> fallback to Tier-3 overlay",
            source.decls.len(),
            cache_meta.decl_count
        )));
    }

    Ok(source)
}

/// Load a standalone `.ndjson` or `.ndjson.zst` file (used for suffix streams
/// and single-file `--cache` mode) with an explicit raw-byte cap and
/// digest-before-parse error precedence.
pub fn load_single_stream(
    path: &Path,
    expect_zstd_sha256: Option<&str>,
    label: &str,
    max_raw_bytes: Option<u64>,
) -> Result<NdjsonSource, MergeError> {
    let role = if expect_zstd_sha256.is_some() || label == "cache" {
        StreamRole::SingleCache
    } else {
        StreamRole::Suffix
    };
    load_single_stream_with_role(path, expect_zstd_sha256, label, max_raw_bytes, role)
}

/// Role-aware standalone stream loader enforcing distinct exit codes for
/// single-file caches vs suffix streams.
pub(crate) fn load_single_stream_with_role(
    path: &Path,
    expect_zstd_sha256: Option<&str>,
    label: &str,
    max_raw_bytes: Option<u64>,
    role: StreamRole,
) -> Result<NdjsonSource, MergeError> {
    if let Some(hex) = expect_zstd_sha256
        && !is_valid_sha256_hex(hex)
    {
        return Err(MergeError::Usage(format!("invalid sha256 hex digest `{hex}`")));
    }
    let (file, _) = open_regular_no_symlink(path, label, false)?;

    let is_zst = path.extension().and_then(|s| s.to_str()) == Some("zst");
    let cap_exceeded = Rc::new(Cell::new(false));
    let mut drain = [0u8; 4096];

    let (parsed, decode_err, file_sha, raw_sha, raw_len) = if is_zst {
        let mut zstd_reader = SharedHashingReader::new(file, None);
        let (parsed, decode_err, rsha, rlen) =
            match zstd::stream::read::Decoder::new(&mut zstd_reader) {
                Ok(dec) => {
                    let mut raw_reader = HashingReader::new(
                        dec,
                        max_raw_bytes,
                        "stream raw_bytes",
                        Rc::clone(&cap_exceeded),
                        None,
                        None,
                    );
                    let buf_reader = BufReader::with_capacity(256 * 1024, &mut raw_reader);
                    let parsed = parse_chunk_reader(
                        buf_reader,
                        label,
                        true,
                        Some(cap_exceeded.as_ref()),
                        role,
                    );
                    let mut drain_err = None;
                    loop {
                        match raw_reader.read(&mut drain) {
                            Ok(0) => break,
                            Ok(_) => {}
                            Err(e) => {
                                drain_err = Some(e.to_string());
                                break;
                            }
                        }
                    }
                    let (rsha, rlen, first_err) = raw_reader.finish();
                    (parsed, first_err.or(drain_err), rsha, rlen)
                }
                Err(e) => (
                    Err(if role == StreamRole::SingleCache {
                        MergeError::IntegrityMismatch(format!(
                            "{label}: zstd decode failed for `{}`: {e}",
                            path.display()
                        ))
                    } else {
                        MergeError::MalformedNdjson(format!(
                            "{label}: zstd decode failed for `{}`: {e}",
                            path.display()
                        ))
                    }),
                    Some(e.to_string()),
                    String::new(),
                    0,
                ),
            };
        // Always drain remaining compressed bytes so expect_zstd_sha256 is
        // verified before surfacing decode/parse errors.
        while zstd_reader
            .read(&mut drain)
            .map_err(|e| MergeError::Io(format!("{label}: tail read failed: {e}")))?
            > 0
        {}
        let (zsha, _) = zstd_reader.finish();
        (parsed, decode_err, zsha, rsha, rlen)
    } else {
        let mut raw_reader = HashingReader::new(
            file,
            max_raw_bytes,
            "stream raw_bytes",
            Rc::clone(&cap_exceeded),
            None,
            None,
        );
        let buf_reader = BufReader::with_capacity(256 * 1024, &mut raw_reader);
        let parsed = parse_chunk_reader(buf_reader, label, true, Some(cap_exceeded.as_ref()), role);
        let mut drain_err = None;
        loop {
            match raw_reader.read(&mut drain) {
                Ok(0) => break,
                Ok(_) => {}
                Err(e) => {
                    drain_err = Some(e.to_string());
                    break;
                }
            }
        }
        let (rsha, rlen, first_err) = raw_reader.finish();
        (parsed, first_err.or(drain_err), rsha.clone(), rsha, rlen)
    };

    if let Some(expected) = expect_zstd_sha256
        && file_sha != expected
    {
        return Err(MergeError::IntegrityMismatch(format!(
            "{label}: zstd/file sha256 mismatch: got {file_sha}, expected {expected} -> fallback to Tier-3 overlay"
        )));
    }
    if cap_exceeded.get() {
        let msg = format!("{label}: raw stream exceeded maximum byte cap ({:?})", max_raw_bytes);
        return Err(match role {
            StreamRole::SingleCache | StreamRole::SealedChunk => MergeError::IntegrityMismatch(msg),
            StreamRole::Suffix => MergeError::MalformedNdjson(msg),
            StreamRole::Supplement => MergeError::SupplementFailed(msg),
        });
    }
    if let Some(err_msg) = decode_err {
        if !is_zst {
            return Err(MergeError::Io(format!(
                "{label}: read failed for `{}`: {err_msg}",
                path.display()
            )));
        }
        let msg = format!("{label}: stream decode failed for `{}`: {err_msg}", path.display());
        return Err(match role {
            StreamRole::SingleCache | StreamRole::SealedChunk => MergeError::IntegrityMismatch(msg),
            StreamRole::Suffix => MergeError::MalformedNdjson(msg),
            StreamRole::Supplement => MergeError::SupplementFailed(msg),
        });
    }

    let chunk = parsed?;
    stitch_chunks(vec![chunk], label.to_owned(), raw_len, Some(raw_sha))
}

/// Parse an in-memory NDJSON stream (used for clean-sysroot supplement stdout)
/// with an explicit maximum byte cap.
pub fn parse_ndjson_bytes(
    bytes: &[u8],
    label: &str,
    max_raw_bytes: u64,
) -> Result<NdjsonSource, MergeError> {
    if bytes.len() as u64 > max_raw_bytes {
        return Err(MergeError::SupplementFailed(format!(
            "{label}: stream size ({} B) exceeds cap ({max_raw_bytes} B)",
            bytes.len()
        )));
    }
    let raw_sha = encode_hex(&Sha256::digest(bytes));
    let reader = BufReader::new(bytes);
    let chunk = parse_chunk_reader(reader, label, true, None, StreamRole::Supplement)?;
    stitch_chunks(vec![chunk], label.to_owned(), bytes.len() as u64, Some(raw_sha))
}
