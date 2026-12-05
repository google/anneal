// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture-side elision and local-table compaction for configured unit-local
//! proof-hint marker expansions, paired with the `mir_span_map.json` sideband.
//!
//! Under [`HintMode::Compact`], this module recognizes only statements whose
//! macro expansion chain matches an explicitly configured `--hint-marker-path`
//! and lowers to the exact 3-statement isolated unit-local marker triple:
//!
//! ```text
//! StorageLive(_k)
//! _k = ()          // Rvalue::AggregateTuple([]) or unit zero-sized const
//! StorageDead(_k)
//! ```
//!
//! where `_k` is a non-return, non-argument unit local (`k > arg_count`,
//! `local_tys[k] == ()`) with zero remaining mentions anywhere in the body.
//! Any deviation—extra statements, non-unit locals, reused locals, duplicate
//! triples from a single expansion, or marker-emitted terminators—fails closed.
//!
//! Soundness of normalizing `AggregateTuple []` marker triples to unit-constant
//! form (`evalStepV2`) and eliding isolated unit-marker triples + compacting
//! `local_tys` on both Profile v1 and Profile v2 bodies is proven in
//! `Trusted.Correspondence.HintMarkerCompactionClaim`.
//!
//! `rustc` MIR local-table numbering, `SourceScope` / `VarDebugInfo` lexical
//! scope metadata, `MaybeUninitializedPlaces` dataflow, and macro expansion
//! chain provenance:
//! - https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L207-L209
//! - https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/hygiene.rs#L1185-L1200

use std::{
    collections::{BTreeMap, BTreeSet, HashSet},
    path::Path,
};

use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_index::bit_set::MixedBitSet;
use rustc_middle::{mir, ty::TyCtxt};
use rustc_mir_dataflow::{
    Analysis,
    impls::MaybeUninitializedPlaces,
    move_paths::{LookupResult, MoveData, MovePathIndex},
};
use rustc_span::{ExpnId, FileName, Span};
use serde::Serialize;

use crate::{extract::RawTerminator, ir};

/// Schema version of the `mir_span_map.json` sideband artifact emitted by this
/// capture-side writer.
///
/// Schema v2 adds per-body span bounds (`captured_body_spans`), outer macro
/// call-site metadata (`hint_invocation_span`, `macro_ordinal`,
/// `macro_def_site`, `expansion_depth`), and per-site lexical/dataflow local
/// tables (`in_scope_locals`). The in-tree consumer in
/// `tools/anneal-spec/lower/src/hint_sites.rs` currently enforces schema v1
/// fail-closed (`MIR_SPAN_MAP_SCHEMA_VERSION = 1`) and is intentionally left
/// for the follow-up spec-lowering PR that wires the hint-lowering pipeline
/// onto schema v2 (including duplicate `(body, call_site)` disambiguation via
/// `macro_ordinal`).
pub const HINT_SPAN_MAP_SCHEMA_VERSION: u32 = 2;

/// Hint compaction mode controlled by `--hint-mode`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum HintMode {
    /// Leave all MIR statements and locals untouched and omit
    /// `mir_span_map.json`.
    #[default]
    None,
    /// Elide validated isolated unit-local marker triples for configured
    /// `--hint-marker-path` macros, compact `local_tys`, and publish
    /// `mir_span_map.json`.
    Compact,
}

impl HintMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Compact => "compact",
        }
    }
}

/// Configured marker-compaction policy for a capture run.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HintConfig {
    pub mode: HintMode,
    pub marker_paths: BTreeSet<String>,
}

impl HintConfig {
    pub fn validate(&self) -> Result<(), String> {
        match self.mode {
            HintMode::None => {
                if !self.marker_paths.is_empty() {
                    return Err("--hint-marker-path requires --hint-mode compact".to_owned());
                }
            }
            HintMode::Compact => {
                if self.marker_paths.is_empty() {
                    return Err(
                        "--hint-mode compact requires at least one --hint-marker-path".to_owned()
                    );
                }
                for path in &self.marker_paths {
                    validate_marker_path(path)?;
                }
            }
        }
        Ok(())
    }
}

fn is_valid_rust_path_segment(segment: &str) -> bool {
    if segment.is_empty() {
        return false;
    }
    let mut chars = segment.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    let valid_start = first == '_' || first.is_alphabetic();
    let valid_rest = chars.all(|c| c == '_' || c.is_alphanumeric());
    valid_start && valid_rest && segment != "_"
}

fn validate_marker_path(path: &str) -> Result<(), String> {
    if path.is_empty() || path.trim() != path || path.chars().any(char::is_whitespace) {
        return Err(format!("invalid --hint-marker-path `{path}`"));
    }
    let segments: Vec<&str> = path.split("::").collect();
    if segments.len() < 2 || segments[0] == "crate" {
        return Err(format!(
            "invalid --hint-marker-path `{path}`: expected canonical crate-qualified path \
             `<crate_name>::<macro_path>`"
        ));
    }
    for seg in &segments {
        if *seg == "crate" || !is_valid_rust_path_segment(seg) {
            return Err(format!("invalid --hint-marker-path `{path}`"));
        }
    }
    Ok(())
}

/// User-source span (raw unnormalized byte offsets, 1-based line and column).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct HintCallSite {
    pub file: String,
    pub lo: u32,
    pub hi: u32,
    pub line: u32,
    pub col: u32,
}

/// Source span of a captured body for scoping ignored-hint and tail-position
/// checks strictly to captured functions.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CapturedBodySpan {
    pub body: String,
    pub file: String,
    pub lo: u32,
    pub hi: u32,
}

/// Entry-block projection mapping a destructured parameter binding back to its
/// unnamed MIR argument local (`1..=arg_count`) and field path.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ArgProjection {
    pub param_local: u32,
    pub fields: Vec<u32>,
}

/// Move-path initializedness state of an in-scope local at a hint anchor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum LocalInitState {
    Initialized,
    PartiallyUninit,
    MaybeUninit,
    Untracked,
}

/// Lexical local-variable binding visible at a hint anchor point.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum InScopeLocal {
    Ok {
        name: String,
        local_id: u32,
        ty_index: u32,
        scope: u32,
        is_arg: bool,
        arg_projection: Option<ArgProjection>,
        init_state: LocalInitState,
        uninit_projections: Vec<String>,
    },
    PoisonedMacroBinding {
        name: String,
        scope: u32,
    },
    UnsupportedProjection {
        name: String,
        scope: u32,
    },
    ConstDebuginfo {
        name: String,
        scope: u32,
    },
}

/// One elided hint marker site recorded in `mir_span_map.json`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HintSpanMapEntry {
    pub body: String,
    pub block: usize,
    pub stmt: usize,
    pub call_site: HintCallSite,
    pub hint_invocation_span: HintCallSite,
    pub macro_ordinal: u32,
    pub macro_def_site: Option<HintCallSite>,
    pub expansion_depth: u32,
    pub macro_path: String,
    pub in_scope_locals: Vec<InScopeLocal>,
}

/// Top-level `mir_span_map.json` sideband document.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HintSpanMap {
    pub schema_version: u32,
    pub hint_mode: &'static str,
    pub captured_body_spans: Vec<CapturedBodySpan>,
    pub entries: Vec<HintSpanMapEntry>,
}

impl HintSpanMap {
    pub fn compact(
        captured_body_spans: Vec<CapturedBodySpan>,
        entries: Vec<HintSpanMapEntry>,
    ) -> Self {
        Self {
            schema_version: HINT_SPAN_MAP_SCHEMA_VERSION,
            hint_mode: HintMode::Compact.as_str(),
            captured_body_spans,
            entries,
        }
    }
}

#[derive(Clone, Debug)]
struct MatchedMarker {
    expn_id: ExpnId,
    macro_def_id: DefId,
    macro_path: String,
    call_site: Span,
    hint_invocation_span: Span,
    expansion_depth: u32,
}

/// Crate-qualified canonical definition path of a macro `DefId`.
fn canonical_macro_path(tcx: TyCtxt<'_>, def: DefId) -> String {
    let raw = crate::extract::canonical_def_path(tcx, def);
    if def.is_local() { format!("{}::{raw}", tcx.crate_name(def.krate)) } else { raw }
}

/// Walk `span`'s macro expansion chain outward and return the innermost
/// expansion whose defining macro matches `config.marker_paths`.
fn match_hint_expansion(tcx: TyCtxt<'_>, span: Span, config: &HintConfig) -> Option<MatchedMarker> {
    let mut cur = span;
    while cur.from_expansion() {
        let expn_id = cur.ctxt().outer_expn();
        let expn_data = expn_id.expn_data();
        if let Some(def_id) = expn_data.macro_def_id {
            let path = canonical_macro_path(tcx, def_id);
            if config.marker_paths.contains(&path) {
                let mut expansion_depth = 1u32;
                let mut outer = expn_data.call_site;
                while outer.from_expansion() {
                    expansion_depth = expansion_depth.saturating_add(1);
                    outer = outer.ctxt().outer_expn_data().call_site;
                }
                return Some(MatchedMarker {
                    expn_id,
                    macro_def_id: def_id,
                    macro_path: path,
                    call_site: expn_data.call_site.source_callsite(),
                    hint_invocation_span: expn_data.call_site,
                    expansion_depth,
                });
            }
        }
        cur = expn_data.call_site;
    }
    None
}

/// Resolve the innermost span along `span`'s expansion chain that lies inside
/// the configured local source tree, falling back to `fallback`.
fn resolve_hint_invocation_span(
    tcx: TyCtxt<'_>,
    span: Span,
    fallback: &HintCallSite,
    source_root: Option<&Path>,
) -> HintCallSite {
    let mut cur = span;
    loop {
        if let Ok(resolved) = resolve_call_site(tcx, cur, source_root) {
            return resolved;
        }
        if !cur.from_expansion() {
            return fallback.clone();
        }
        cur = cur.ctxt().outer_expn_data().call_site;
    }
}

/// Convert a resolved body span into a [`CapturedBodySpan`], failing closed on
/// any span-resolution error so a captured body is never silently omitted from
/// `captured_body_spans`.
fn finalize_captured_body_span(
    body_identity: &str,
    resolved: Result<HintCallSite, String>,
) -> Result<CapturedBodySpan, String> {
    let site = resolved.map_err(|err| {
        format!("failed to resolve captured body span for `{body_identity}`: {err}")
    })?;
    Ok(CapturedBodySpan {
        body: body_identity.to_owned(),
        file: site.file,
        lo: site.lo,
        hi: site.hi,
    })
}

/// Extract the source span of a captured body for `captured_body_spans`.
///
/// Under [`HintMode::Compact`], resolution failures fail closed (matching
/// per-site `resolve_call_site` errors) so a captured body is never silently
/// omitted from `captured_body_spans`.
pub(crate) fn extract_captured_body_span<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    mir_body: &mir::Body<'tcx>,
    body_identity: &str,
    config: &HintConfig,
    source_root: Option<&Path>,
) -> Result<Option<CapturedBodySpan>, String> {
    if config.mode == HintMode::None {
        return Ok(None);
    }
    let span = match tcx.hir_maybe_body_owned_by(def) {
        Some(hir_body) => hir_body.value.span.source_callsite(),
        None => mir_body.span.source_callsite(),
    };
    let resolved = resolve_call_site(tcx, span, source_root);
    Ok(Some(finalize_captured_body_span(body_identity, resolved)?))
}

fn resolve_call_site(
    tcx: TyCtxt<'_>,
    call_site: Span,
    source_root: Option<&Path>,
) -> Result<HintCallSite, String> {
    if call_site.is_dummy() {
        return Err("hint marker call site has a dummy span".to_owned());
    }
    let sm = tcx.sess.source_map();
    let lo_pos = sm.lookup_char_pos(call_site.lo());
    let hi_pos = sm.lookup_char_pos(call_site.hi());
    if lo_pos.file.start_pos != hi_pos.file.start_pos || call_site.lo() > call_site.hi() {
        return Err("hint marker call site span crosses source files or is inverted".to_owned());
    }
    let FileName::Real(real) = &lo_pos.file.name else {
        return Err("hint marker call site does not lie in a real source file".to_owned());
    };
    let local_path = real
        .local_path()
        .ok_or_else(|| "hint marker call site lacks a local source path".to_owned())?;
    let canonical = local_path
        .canonicalize()
        .map_err(|err| format!("failed to canonicalize hint marker source path: {err}"))?;
    let manifest_rel = crate::manifest_path(&canonical, source_root)
        .map_err(|failure| failure.first_diagnostic().to_owned())?;
    let file = manifest_rel
        .to_str()
        .ok_or_else(|| "hint marker source path is not valid UTF-8".to_owned())?
        .to_owned();
    // Convert rustc's LF-normalized SourceMap byte positions back to raw
    // on-disk byte offsets so consumers can slice raw UTF-8 source files even
    // when they contain CRLF (`\r\n`) line endings.
    let lo = lo_pos.file.original_relative_byte_pos(call_site.lo()).0;
    let hi = lo_pos.file.original_relative_byte_pos(call_site.hi()).0;
    if lo > hi {
        return Err("hint marker call site raw byte offsets are inverted".to_owned());
    }
    let line = u32::try_from(lo_pos.line)
        .map_err(|_| "hint marker call site line overflows u32".to_owned())?;
    let col = u32::try_from(lo_pos.col.0.saturating_add(1))
        .map_err(|_| "hint marker call site column overflows u32".to_owned())?;
    Ok(HintCallSite { file, lo, hi, line, col })
}

/// Assignment form of an elided unit-local marker triple (`_k = ()`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum UnitMarkerAssignKind {
    /// `Rvalue::AggregateTuple { fields: [] }` — a Profile v2 rvalue whose
    /// normalization and compaction equivalence holds under `evalV2`.
    AggregateTuple,
    /// `Rvalue::Use { operand: Operand::Constant { ty: Unit, lit: ZeroSized } }`
    /// — admitted in both Profile v1 (`eval`) and Profile v2 (`evalV2`).
    ZeroSizedConst,
}

/// Output of [`elide_and_compact_body`].
pub(crate) struct CompactedHints {
    pub(crate) entries: Vec<HintSpanMapEntry>,
    /// Whether any elided triple used [`UnitMarkerAssignKind::AggregateTuple`],
    /// requiring the published `Program` to keep `mir_profile_version >= 2` so
    /// no unproven v2-to-v1 cross-profile step is introduced.
    pub(crate) removed_tuple_marker: bool,
}

/// Whether `stmt` assigns `()` to unprojected local `local`, returning which
/// of the two unit-marker assignment forms proven in
/// `Trusted.Correspondence.HintMarkerCompactionClaim` matched.
fn classify_unit_marker_assign(stmt: &ir::Statement, local: u32) -> Option<UnitMarkerAssignKind> {
    match stmt {
        ir::Statement::Assign { local: dst, value: ir::Rvalue::AggregateTuple { fields } }
            if *dst == local && fields.is_empty() =>
        {
            Some(UnitMarkerAssignKind::AggregateTuple)
        }
        ir::Statement::Assign {
            local: dst,
            value:
                ir::Rvalue::Use {
                    operand:
                        ir::Operand::Constant { ty: ir::Ty::Unit, lit: ir::ConstLit::ZeroSized },
                    ..
                },
        } if *dst == local => Some(UnitMarkerAssignKind::ZeroSizedConst),
        _ => None,
    }
}

/// Validate the exact 3-statement unit-local marker triple
/// `[StorageLive(_k), _k = (), StorageDead(_k)]`, returning `Some(kind)` iff
/// all three statements match local `k`.
fn match_exact_unit_marker_triple(
    s0: &ir::Statement,
    s1: &ir::Statement,
    s2: &ir::Statement,
    k: u32,
) -> Option<UnitMarkerAssignKind> {
    if !matches!(s0, ir::Statement::StorageLive { local } if *local == k) {
        return None;
    }
    let kind = classify_unit_marker_assign(s1, k)?;
    if !matches!(s2, ir::Statement::StorageDead { local } if *local == k) {
        return None;
    }
    Some(kind)
}

struct PendingHintEntry {
    block: usize,
    raw_stmt: usize,
    stmt: usize,
    anchor_scope: mir::SourceScope,
    expn_sort_key: (u32, u32),
    call_site: HintCallSite,
    hint_invocation_span: HintCallSite,
    macro_def_site: Option<HintCallSite>,
    expansion_depth: u32,
    macro_path: String,
}

fn collect_uninit_descendants<'tcx>(
    move_data: &MoveData<'tcx>,
    ustate: &MixedBitSet<MovePathIndex>,
    mpi: MovePathIndex,
    prefix: &str,
    out: &mut Vec<String>,
) {
    let mut child = move_data.move_paths[mpi].first_child;
    while let Some(ci) = child {
        let mp = &move_data.move_paths[ci];
        let seg = match mp.place.projection.last() {
            Some(mir::PlaceElem::Field(f, _)) => format!(".{}", f.as_u32()),
            Some(mir::PlaceElem::Deref) => ".*".to_owned(),
            Some(other) => format!(".{other:?}"),
            None => String::new(),
        };
        let path_str = format!("{prefix}{seg}");
        if ustate.contains(ci) {
            out.push(path_str.clone());
        }
        collect_uninit_descendants(move_data, ustate, ci, &path_str, out);
        child = mp.next_sibling;
    }
}

fn check_place_init<'tcx>(
    move_data: &MoveData<'tcx>,
    ustate: &MixedBitSet<MovePathIndex>,
    place: mir::Place<'tcx>,
) -> (LocalInitState, Vec<String>) {
    let mpi = match move_data.rev_lookup.find(place.as_ref()) {
        LookupResult::Exact(i) | LookupResult::Parent(Some(i)) => i,
        LookupResult::Parent(None) => return (LocalInitState::Untracked, Vec::new()),
    };
    let mut cur = Some(mpi);
    while let Some(idx) = cur {
        if ustate.contains(idx) {
            return (LocalInitState::MaybeUninit, Vec::new());
        }
        cur = move_data.move_paths[idx].parent;
    }
    let mut uninit_projections = Vec::new();
    collect_uninit_descendants(move_data, ustate, mpi, "", &mut uninit_projections);
    if uninit_projections.is_empty() {
        (LocalInitState::Initialized, Vec::new())
    } else {
        (LocalInitState::PartiallyUninit, uninit_projections)
    }
}

fn collect_hir_param_bindings(tcx: TyCtxt<'_>, def: LocalDefId) -> Vec<(String, Span)> {
    let mut bindings = Vec::new();
    if let Some(hir_body) = tcx.hir_maybe_body_owned_by(def) {
        for param in hir_body.params {
            param.pat.walk_always(|pat| {
                if let rustc_hir::PatKind::Binding(_, _, ident, _) = pat.kind {
                    bindings.push((ident.name.to_string(), pat.span));
                }
            });
        }
    }
    bindings
}

fn collect_entry_arg_projections(
    mir_body: &mir::Body<'_>,
    arg_count: usize,
) -> BTreeMap<u32, ArgProjection> {
    let mut entry_copy: BTreeMap<u32, ArgProjection> = BTreeMap::new();
    for stmt in &mir_body.basic_blocks[mir::START_BLOCK].statements {
        let mir::StatementKind::Assign(bx) = &stmt.kind else {
            continue;
        };
        let (dest, rv) = &**bx;
        let mir::Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _) = rv else {
            continue;
        };
        if !dest.projection.is_empty() || src.projection.is_empty() {
            continue;
        }
        let base = if src.local.as_usize() >= 1 && src.local.as_usize() <= arg_count {
            ArgProjection { param_local: src.local.as_u32(), fields: Vec::new() }
        } else if let Some(parent) = entry_copy.get(&src.local.as_u32()) {
            parent.clone()
        } else {
            continue;
        };
        let mut fields = base.fields;
        let mut all_fields = true;
        for elem in src.projection.iter() {
            match elem {
                mir::PlaceElem::Field(field_idx, _) => fields.push(field_idx.as_u32()),
                _ => {
                    all_fields = false;
                    break;
                }
            }
        }
        if all_fields && !fields.is_empty() {
            entry_copy
                .entry(dest.local.as_u32())
                .or_insert(ArgProjection { param_local: base.param_local, fields });
        }
    }
    entry_copy
}

/// Validate, elide, and compact all configured hint-marker triples in a
/// lowered body, returning the post-elision `mir_span_map.json` entries and
/// whether any elided triple used the Profile v2 `AggregateTuple([])` form.
#[allow(clippy::too_many_arguments)]
pub(crate) fn elide_and_compact_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    mir_body: &mir::Body<'tcx>,
    body_identity: &str,
    arg_count: usize,
    local_tys: &mut Vec<ir::Ty>,
    blocks: &mut [(Vec<ir::Statement>, RawTerminator)],
    config: &HintConfig,
    source_root: Option<&Path>,
) -> Result<CompactedHints, String> {
    if config.mode == HintMode::None {
        return Ok(CompactedHints { entries: Vec::new(), removed_tuple_marker: false });
    }
    if blocks.len() != mir_body.basic_blocks.len() {
        return Err(format!(
            "hint compaction block count mismatch: lowered {} vs MIR {}",
            blocks.len(),
            mir_body.basic_blocks.len()
        ));
    }

    // 1. Fail closed if any terminator came from a configured marker macro.
    for (bb_idx, mir_bb) in mir_body.basic_blocks.iter().enumerate() {
        if let Some(term) = &mir_bb.terminator
            && let Some(matched) = match_hint_expansion(tcx, term.source_info.span, config)
        {
            return Err(format!(
                "hint marker `{}` emitted a terminator in bb{bb_idx}; \
                 hint markers must expand only to an isolated unit-local marker triple",
                matched.macro_path
            ));
        }
    }

    // 2. Scan blocks and elide exact 3-statement unit-marker triples.
    let mut seen_expns: HashSet<ExpnId> = HashSet::new();
    let mut compacted_locals: BTreeSet<u32> = BTreeSet::new();
    let mut pending: Vec<PendingHintEntry> = Vec::new();
    let mut removed_tuple_marker = false;

    for (bb_idx, ((stmts, _term), mir_bb)) in
        blocks.iter_mut().zip(mir_body.basic_blocks.iter()).enumerate()
    {
        if stmts.len() != mir_bb.statements.len() {
            return Err(format!(
                "hint compaction statement count mismatch in bb{bb_idx}: \
                 lowered {} vs MIR {}",
                stmts.len(),
                mir_bb.statements.len()
            ));
        }

        let mut new_stmts = Vec::with_capacity(stmts.len());
        let mut i = 0usize;
        while i < stmts.len() {
            let Some(m0) = match_hint_expansion(tcx, mir_bb.statements[i].source_info.span, config)
            else {
                new_stmts.push(stmts[i].clone());
                i += 1;
                continue;
            };

            let ir::Statement::StorageLive { local: k } = stmts[i] else {
                return Err(format!(
                    "hint marker `{}` at bb{bb_idx}:{i} did not start with StorageLive(_k) \
                     of an isolated unit-local marker triple",
                    m0.macro_path
                ));
            };

            if i + 2 >= stmts.len() {
                return Err(format!(
                    "hint marker `{}` at bb{bb_idx}:{i} produced an incomplete marker triple \
                     on local _{k}",
                    m0.macro_path
                ));
            }

            let m1 = match_hint_expansion(tcx, mir_bb.statements[i + 1].source_info.span, config);
            let m2 = match_hint_expansion(tcx, mir_bb.statements[i + 2].source_info.span, config);
            let same_expn = m1.as_ref().is_some_and(|m| m.expn_id == m0.expn_id)
                && m2.as_ref().is_some_and(|m| m.expn_id == m0.expn_id);
            let marker_kind =
                match_exact_unit_marker_triple(&stmts[i], &stmts[i + 1], &stmts[i + 2], k);

            let Some(marker_kind) = marker_kind.filter(|_| same_expn) else {
                return Err(format!(
                    "hint marker `{}` at bb{bb_idx}:{i} did not lower to an exact \
                     3-statement unit-local marker triple [StorageLive(_{k}), _{k} = (), \
                     StorageDead(_{k})] from one expansion",
                    m0.macro_path
                ));
            };
            if marker_kind == UnitMarkerAssignKind::AggregateTuple {
                removed_tuple_marker = true;
            }

            if !seen_expns.insert(m0.expn_id) {
                return Err(format!(
                    "hint marker `{}` at bb{bb_idx}:{i} emitted multiple statements/triples \
                     from a single invocation",
                    m0.macro_path
                ));
            }

            if (k as usize) <= arg_count {
                return Err(format!(
                    "hint marker `{}` at bb{bb_idx}:{i} targets return or argument local _{k} \
                     (arg_count={arg_count})",
                    m0.macro_path
                ));
            }

            match local_tys.get(k as usize) {
                Some(ir::Ty::Unit) => {}
                Some(other) => {
                    return Err(format!(
                        "hint marker `{}` at bb{bb_idx}:{i} local _{k} has non-unit type {other:?}",
                        m0.macro_path
                    ));
                }
                None => {
                    return Err(format!(
                        "hint marker `{}` at bb{bb_idx}:{i} local _{k} is out of bounds \
                         (locals.len()={})",
                        m0.macro_path,
                        local_tys.len()
                    ));
                }
            }

            let call_site = resolve_call_site(tcx, m0.call_site, source_root)?;
            let hint_invocation_span = resolve_hint_invocation_span(
                tcx,
                m0.hint_invocation_span,
                &call_site,
                source_root,
            );
            let macro_def_site =
                resolve_call_site(tcx, tcx.def_span(m0.macro_def_id), source_root).ok();
            compacted_locals.insert(k);
            pending.push(PendingHintEntry {
                block: bb_idx,
                raw_stmt: i,
                stmt: new_stmts.len(),
                anchor_scope: mir_bb.statements[i].source_info.scope,
                expn_sort_key: (m0.expn_id.krate.as_u32(), m0.expn_id.local_id.as_u32()),
                call_site,
                hint_invocation_span,
                macro_def_site,
                expansion_depth: m0.expansion_depth,
                macro_path: m0.macro_path,
            });
            i += 3;
        }

        *stmts = new_stmts;
    }

    // 3. Verify complete isolation of compacted locals, compact `local_tys`,
    //    and densely renumber all remaining local references.
    let remap = compact_locals_and_renumber(arg_count, local_tys, blocks, &compacted_locals)?;

    if pending.is_empty() {
        return Ok(CompactedHints { entries: Vec::new(), removed_tuple_marker: false });
    }

    // 4. Compute deterministic 0-based `macro_ordinal` per
    //    `(call_site, hint_invocation_span)` sorted by `(krate, local_id)`.
    let mut ordinal_groups: BTreeMap<(HintCallSite, HintCallSite), Vec<usize>> = BTreeMap::new();
    for (idx, p) in pending.iter().enumerate() {
        ordinal_groups
            .entry((p.call_site.clone(), p.hint_invocation_span.clone()))
            .or_default()
            .push(idx);
    }
    let mut ordinals = vec![0u32; pending.len()];
    for indices in ordinal_groups.values_mut() {
        indices.sort_by_key(|&idx| {
            let p = &pending[idx];
            (p.expn_sort_key, p.block, p.raw_stmt)
        });
        for (ord, &idx) in indices.iter().enumerate() {
            ordinals[idx] = u32::try_from(ord)
                .map_err(|_| "hint macro_ordinal overflows u32".to_owned())?;
        }
    }

    // 5. Run `MaybeUninitializedPlaces` on a `LocalInfo::Boring`-restored clone
    //    of `mir_body`. `run_runtime_cleanup_passes` clears
    //    `LocalDecl.local_info` to `ClearCrossCrate::Clear`, which causes
    //    `MoveData::gather_moves` to ICE in `is_deref_temp`; `EraseDerefTemps`
    //    has already run before `Runtime(PostCleanup)`, so restoring
    //    `LocalInfo::Boring` is exact.
    let mut cloned_body = mir_body.clone();
    for decl in cloned_body.local_decls.iter_mut() {
        decl.local_info = mir::ClearCrossCrate::Set(Box::new(mir::LocalInfo::Boring));
    }
    let move_data = MoveData::gather_moves(&cloned_body, tcx, |_| true);
    let mut uninit_cursor = MaybeUninitializedPlaces::new(tcx, &cloned_body, &move_data)
        .iterate_to_fixpoint(tcx, &cloned_body, None)
        .into_results_cursor(&cloned_body);

    let hir_param_bindings = collect_hir_param_bindings(tcx, def);
    let entry_arg_projections = collect_entry_arg_projections(mir_body, arg_count);

    // 6. Populate lexical `in_scope_locals` for each hint anchor.
    let mut entries = Vec::with_capacity(pending.len());
    for (idx, p) in pending.into_iter().enumerate() {
        uninit_cursor.seek_before_primary_effect(mir::Location {
            block: mir::BasicBlock::from_usize(p.block),
            statement_index: p.raw_stmt,
        });
        let ustate = uninit_cursor.get().clone();

        let mut scope_chain = Vec::new();
        let mut cur_scope = Some(p.anchor_scope);
        while let Some(sc) = cur_scope {
            scope_chain.push(sc);
            cur_scope = mir_body.source_scopes[sc].parent_scope;
        }

        let mut seen_names: HashSet<String> = HashSet::new();
        let mut in_scope_locals: Vec<InScopeLocal> = Vec::new();
        for sc in scope_chain {
            for vdi in &mir_body.var_debug_info {
                if vdi.source_info.scope != sc {
                    continue;
                }
                // Rule 2a: drop compiler desugaring locals (`ForLoop` `iter`,
                // `QuestionMark` `residual`, etc.).
                if vdi.source_info.span.desugaring_kind().is_some() {
                    continue;
                }
                let name = vdi.name.to_string();
                // Rule 2c: innermost lexical binding wins.
                if !seen_names.insert(name.clone()) {
                    continue;
                }
                // Rule 2b: fail closed by poisoning macro-introduced bindings.
                if vdi.source_info.span.from_expansion() {
                    in_scope_locals.push(InScopeLocal::PoisonedMacroBinding {
                        name,
                        scope: sc.as_u32(),
                    });
                    continue;
                }
                match &vdi.value {
                    mir::VarDebugInfoContents::Place(place) if place.projection.is_empty() => {
                        let raw_local = place.local.as_u32();
                        let compacted = remap
                            .get(raw_local as usize)
                            .copied()
                            .flatten()
                            .ok_or_else(|| {
                                format!(
                                    "debug local `{name}` at bb{}:{} points to elided hint \
                                     marker local _{raw_local}",
                                    p.block, p.raw_stmt
                                )
                            })?;
                        let direct_arg =
                            (raw_local as usize) >= 1 && (raw_local as usize) <= arg_count;
                        let hir_param = hir_param_bindings
                            .iter()
                            .any(|(n, sp)| *n == name && sp.contains(vdi.source_info.span));
                        let is_arg = direct_arg || hir_param;
                        let arg_projection = if direct_arg {
                            None
                        } else if hir_param {
                            entry_arg_projections.get(&raw_local).cloned()
                        } else {
                            None
                        };
                        let (init_state, uninit_projections) =
                            check_place_init(&move_data, &ustate, mir::Place::from(place.local));
                        in_scope_locals.push(InScopeLocal::Ok {
                            name,
                            local_id: compacted,
                            ty_index: compacted,
                            scope: sc.as_u32(),
                            is_arg,
                            arg_projection,
                            init_state,
                            uninit_projections,
                        });
                    }
                    mir::VarDebugInfoContents::Place(_) => {
                        in_scope_locals.push(InScopeLocal::UnsupportedProjection {
                            name,
                            scope: sc.as_u32(),
                        });
                    }
                    mir::VarDebugInfoContents::Const(_) => {
                        in_scope_locals.push(InScopeLocal::ConstDebuginfo {
                            name,
                            scope: sc.as_u32(),
                        });
                    }
                }
            }
        }

        entries.push(HintSpanMapEntry {
            body: body_identity.to_owned(),
            block: p.block,
            stmt: p.stmt,
            call_site: p.call_site,
            hint_invocation_span: p.hint_invocation_span,
            macro_ordinal: ordinals[idx],
            macro_def_site: p.macro_def_site,
            expansion_depth: p.expansion_depth,
            macro_path: p.macro_path,
            in_scope_locals,
        });
    }

    Ok(CompactedHints { entries, removed_tuple_marker })
}

/// Pure, compiler-independent verification + compaction + renumbering step.
///
/// Mirrors the preconditions of
/// `Trusted.Correspondence.HintMarkerCompactionClaim`: every compacted local
/// `k` must satisfy `k > arg_count`, `local_tys[k] == Unit`, and zero
/// remaining references anywhere in `blocks`. Returns the dense
/// `old_local -> Option<new_local>` map.
pub(crate) fn compact_locals_and_renumber(
    arg_count: usize,
    local_tys: &mut Vec<ir::Ty>,
    blocks: &mut [(Vec<ir::Statement>, RawTerminator)],
    compacted_locals: &BTreeSet<u32>,
) -> Result<Vec<Option<u32>>, String> {
    if compacted_locals.is_empty() {
        let identity = (0..local_tys.len())
            .map(|i| {
                u32::try_from(i)
                    .map(Some)
                    .map_err(|_| "local index overflows u32 during hint compaction".to_owned())
            })
            .collect::<Result<Vec<_>, _>>()?;
        return Ok(identity);
    }

    for &k in compacted_locals {
        if (k as usize) <= arg_count {
            return Err(format!(
                "cannot compact return or argument local _{k} (arg_count={arg_count})"
            ));
        }
        match local_tys.get(k as usize) {
            Some(ir::Ty::Unit) => {}
            Some(other) => {
                return Err(format!("cannot compact non-unit local _{k} of type {other:?}"));
            }
            None => {
                return Err(format!(
                    "cannot compact out-of-bounds local _{k} (locals.len()={})",
                    local_tys.len()
                ));
            }
        }
    }

    // Fail closed if any remaining statement or terminator still references a
    // compacted local (including projected places or `PlaceElem::Index`).
    for (bb_idx, (stmts, term)) in blocks.iter().enumerate() {
        for (stmt_idx, stmt) in stmts.iter().enumerate() {
            let mut found = None;
            visit_statement_locals(stmt, &mut |local| {
                if found.is_none() && compacted_locals.contains(&local) {
                    found = Some(local);
                }
            });
            if let Some(k) = found {
                return Err(format!(
                    "hint-compacted unit local _{k} is still referenced at bb{bb_idx}:{stmt_idx}"
                ));
            }
        }
        let mut found = None;
        visit_raw_terminator_locals(term, &mut |local| {
            if found.is_none() && compacted_locals.contains(&local) {
                found = Some(local);
            }
        });
        if let Some(k) = found {
            return Err(format!(
                "hint-compacted unit local _{k} is still referenced by terminator in bb{bb_idx}"
            ));
        }
    }

    // Build dense old -> new local index map.
    let mut remap: Vec<Option<u32>> = Vec::with_capacity(local_tys.len());
    let mut new_local_tys: Vec<ir::Ty> =
        Vec::with_capacity(local_tys.len().saturating_sub(compacted_locals.len()));
    let mut next_id: u32 = 0;
    for (old_idx, ty) in local_tys.iter().enumerate() {
        let old_u32 = u32::try_from(old_idx)
            .map_err(|_| "local index overflows u32 during hint compaction".to_owned())?;
        if compacted_locals.contains(&old_u32) {
            remap.push(None);
        } else {
            remap.push(Some(next_id));
            new_local_tys.push(ty.clone());
            next_id = next_id
                .checked_add(1)
                .ok_or_else(|| "remapped local index overflows u32".to_owned())?;
        }
    }

    let remap_local = |local: &mut u32| -> Result<(), String> {
        let old = *local;
        let new = remap
            .get(old as usize)
            .copied()
            .flatten()
            .ok_or_else(|| format!("cannot remap removed or out-of-bounds local _{old}"))?;
        *local = new;
        Ok(())
    };

    for (stmts, term) in blocks.iter_mut() {
        for stmt in stmts.iter_mut() {
            remap_statement_locals(stmt, &remap_local)?;
        }
        remap_raw_terminator_locals(term, &remap_local)?;
    }

    *local_tys = new_local_tys;
    Ok(remap)
}

fn visit_place_locals(place: &ir::Place, f: &mut impl FnMut(u32)) {
    f(place.local);
    for elem in &place.projection {
        if let ir::PlaceElem::Index { local } = elem {
            f(*local);
        }
    }
}

fn visit_operand_locals(op: &ir::Operand, f: &mut impl FnMut(u32)) {
    match op {
        ir::Operand::Copy { local } | ir::Operand::Move { local } => f(*local),
        ir::Operand::CopyPlace { place } | ir::Operand::MovePlace { place } => {
            visit_place_locals(place, f);
        }
        ir::Operand::Constant { .. } => {}
    }
}

fn visit_rvalue_locals(rv: &ir::Rvalue, f: &mut impl FnMut(u32)) {
    match rv {
        ir::Rvalue::Use { operand, .. }
        | ir::Rvalue::UseRetag { operand }
        | ir::Rvalue::Unary { operand, .. }
        | ir::Rvalue::Cast { operand, .. }
        | ir::Rvalue::Repeat { operand, .. } => visit_operand_locals(operand, f),
        ir::Rvalue::Binary { left, right, .. } => {
            visit_operand_locals(left, f);
            visit_operand_locals(right, f);
        }
        ir::Rvalue::Discriminant { place }
        | ir::Rvalue::Ref { place, .. }
        | ir::Rvalue::AddressOf { place, .. }
        | ir::Rvalue::FakeAddressOf { place } => visit_place_locals(place, f),
        ir::Rvalue::AggregateTuple { fields }
        | ir::Rvalue::AggregateStruct { fields, .. }
        | ir::Rvalue::AggregateAdtEnum { fields, .. } => {
            for field in fields {
                visit_operand_locals(field, f);
            }
        }
        ir::Rvalue::AggregateArray { elems, .. } => {
            for elem in elems {
                visit_operand_locals(elem, f);
            }
        }
        ir::Rvalue::AggregateRangeTo { end, .. } => visit_operand_locals(end, f),
        ir::Rvalue::AggregateRangeFrom { start, .. } => visit_operand_locals(start, f),
        ir::Rvalue::AggregateRange { start, end, .. } => {
            visit_operand_locals(start, f);
            visit_operand_locals(end, f);
        }
        ir::Rvalue::AggregateOption { payload, .. } => {
            if let Some(op) = payload {
                visit_operand_locals(op, f);
            }
        }
        ir::Rvalue::AggregateOrdering { .. } => {}
    }
}

fn visit_statement_locals(stmt: &ir::Statement, f: &mut impl FnMut(u32)) {
    match stmt {
        ir::Statement::Assign { local, value } => {
            f(*local);
            visit_rvalue_locals(value, f);
        }
        ir::Statement::AssignPlace { place, value } => {
            visit_place_locals(place, f);
            visit_rvalue_locals(value, f);
        }
        ir::Statement::StorageLive { local }
        | ir::Statement::StorageDead { local }
        | ir::Statement::PlaceMention { local } => f(*local),
        ir::Statement::PlaceMentionPlace { place } => visit_place_locals(place, f),
        ir::Statement::Nop => {}
    }
}

fn visit_terminator_locals(term: &ir::Terminator, f: &mut impl FnMut(u32)) {
    match term {
        ir::Terminator::Goto { .. }
        | ir::Terminator::Ret
        | ir::Terminator::Unreachable
        | ir::Terminator::Unsupported => {}
        ir::Terminator::SwitchInt { operand, .. } => visit_operand_locals(operand, f),
        ir::Terminator::Assert { cond, .. } => visit_operand_locals(cond, f),
        ir::Terminator::CoreCall { args, dst, .. } => {
            for arg in args {
                visit_operand_locals(arg, f);
            }
            visit_place_locals(dst, f);
        }
        ir::Terminator::Call { args, dst, .. }
        | ir::Terminator::SysrootCall { args, dst, .. }
        | ir::Terminator::CallNe { args, dst, .. }
        | ir::Terminator::CallVia { args, dst, .. } => {
            for arg in args {
                visit_operand_locals(arg, f);
            }
            f(*dst);
        }
        ir::Terminator::Drop { place, .. } => visit_place_locals(place, f),
    }
}

fn visit_raw_terminator_locals(term: &RawTerminator, f: &mut impl FnMut(u32)) {
    match term {
        RawTerminator::Resolved(resolved) => visit_terminator_locals(resolved, f),
        RawTerminator::LocalCall { args, dst, .. }
        | RawTerminator::InstanceCall { args, dst, .. }
        | RawTerminator::LocalCallNe { args, dst, .. }
        | RawTerminator::LocalCallVia { args, dst, .. } => {
            for arg in args {
                visit_operand_locals(arg, f);
            }
            f(*dst);
        }
    }
}

fn remap_place_locals(
    place: &mut ir::Place,
    remap: &impl Fn(&mut u32) -> Result<(), String>,
) -> Result<(), String> {
    remap(&mut place.local)?;
    for elem in &mut place.projection {
        if let ir::PlaceElem::Index { local } = elem {
            remap(local)?;
        }
    }
    Ok(())
}

fn remap_operand_locals(
    op: &mut ir::Operand,
    remap: &impl Fn(&mut u32) -> Result<(), String>,
) -> Result<(), String> {
    match op {
        ir::Operand::Copy { local } | ir::Operand::Move { local } => remap(local),
        ir::Operand::CopyPlace { place } | ir::Operand::MovePlace { place } => {
            remap_place_locals(place, remap)
        }
        ir::Operand::Constant { .. } => Ok(()),
    }
}

fn remap_rvalue_locals(
    rv: &mut ir::Rvalue,
    remap: &impl Fn(&mut u32) -> Result<(), String>,
) -> Result<(), String> {
    match rv {
        ir::Rvalue::Use { operand, .. }
        | ir::Rvalue::UseRetag { operand }
        | ir::Rvalue::Unary { operand, .. }
        | ir::Rvalue::Cast { operand, .. }
        | ir::Rvalue::Repeat { operand, .. } => remap_operand_locals(operand, remap),
        ir::Rvalue::Binary { left, right, .. } => {
            remap_operand_locals(left, remap)?;
            remap_operand_locals(right, remap)
        }
        ir::Rvalue::Discriminant { place }
        | ir::Rvalue::Ref { place, .. }
        | ir::Rvalue::AddressOf { place, .. }
        | ir::Rvalue::FakeAddressOf { place } => remap_place_locals(place, remap),
        ir::Rvalue::AggregateTuple { fields }
        | ir::Rvalue::AggregateStruct { fields, .. }
        | ir::Rvalue::AggregateAdtEnum { fields, .. } => {
            for field in fields {
                remap_operand_locals(field, remap)?;
            }
            Ok(())
        }
        ir::Rvalue::AggregateArray { elems, .. } => {
            for elem in elems {
                remap_operand_locals(elem, remap)?;
            }
            Ok(())
        }
        ir::Rvalue::AggregateRangeTo { end, .. } => remap_operand_locals(end, remap),
        ir::Rvalue::AggregateRangeFrom { start, .. } => remap_operand_locals(start, remap),
        ir::Rvalue::AggregateRange { start, end, .. } => {
            remap_operand_locals(start, remap)?;
            remap_operand_locals(end, remap)
        }
        ir::Rvalue::AggregateOption { payload, .. } => {
            if let Some(op) = payload {
                remap_operand_locals(op, remap)?;
            }
            Ok(())
        }
        ir::Rvalue::AggregateOrdering { .. } => Ok(()),
    }
}

fn remap_statement_locals(
    stmt: &mut ir::Statement,
    remap: &impl Fn(&mut u32) -> Result<(), String>,
) -> Result<(), String> {
    match stmt {
        ir::Statement::Assign { local, value } => {
            remap(local)?;
            remap_rvalue_locals(value, remap)
        }
        ir::Statement::AssignPlace { place, value } => {
            remap_place_locals(place, remap)?;
            remap_rvalue_locals(value, remap)
        }
        ir::Statement::StorageLive { local }
        | ir::Statement::StorageDead { local }
        | ir::Statement::PlaceMention { local } => remap(local),
        ir::Statement::PlaceMentionPlace { place } => remap_place_locals(place, remap),
        ir::Statement::Nop => Ok(()),
    }
}

fn remap_terminator_locals(
    term: &mut ir::Terminator,
    remap: &impl Fn(&mut u32) -> Result<(), String>,
) -> Result<(), String> {
    match term {
        ir::Terminator::Goto { .. }
        | ir::Terminator::Ret
        | ir::Terminator::Unreachable
        | ir::Terminator::Unsupported => Ok(()),
        ir::Terminator::SwitchInt { operand, .. } => remap_operand_locals(operand, remap),
        ir::Terminator::Assert { cond, .. } => remap_operand_locals(cond, remap),
        ir::Terminator::CoreCall { args, dst, .. } => {
            for arg in args {
                remap_operand_locals(arg, remap)?;
            }
            remap_place_locals(dst, remap)
        }
        ir::Terminator::Call { args, dst, .. }
        | ir::Terminator::SysrootCall { args, dst, .. }
        | ir::Terminator::CallNe { args, dst, .. }
        | ir::Terminator::CallVia { args, dst, .. } => {
            for arg in args {
                remap_operand_locals(arg, remap)?;
            }
            remap(dst)
        }
        ir::Terminator::Drop { place, .. } => remap_place_locals(place, remap),
    }
}

fn remap_raw_terminator_locals(
    term: &mut RawTerminator,
    remap: &impl Fn(&mut u32) -> Result<(), String>,
) -> Result<(), String> {
    match term {
        RawTerminator::Resolved(resolved) => remap_terminator_locals(resolved, remap),
        RawTerminator::LocalCall { args, dst, .. }
        | RawTerminator::InstanceCall { args, dst, .. }
        | RawTerminator::LocalCallNe { args, dst, .. }
        | RawTerminator::LocalCallVia { args, dst, .. } => {
            for arg in args {
                remap_operand_locals(arg, remap)?;
            }
            remap(dst)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn u32_ty() -> ir::Ty {
        ir::Ty::Int(ir::IntTy { width: ir::IntWidth::I32, signed: false })
    }

    #[test]
    fn config_validation_fails_closed() {
        let mut none_with_path = HintConfig::default();
        none_with_path.marker_paths.insert("crate::m".to_owned());
        assert!(none_with_path.validate().is_err());

        let compact_empty = HintConfig { mode: HintMode::Compact, marker_paths: BTreeSet::new() };
        assert!(compact_empty.validate().is_err());

        for bad in [
            "",
            " ",
            "solo",
            "a::",
            "::a",
            "a::::b",
            "a:::b",
            "a:b",
            "123::b",
            "a::m!()",
            "a b",
            "crate",
            "crate::internal_marker",
            "a::crate",
            "a::crate::b",
            "crate::crate",
        ] {
            let mut cfg = HintConfig { mode: HintMode::Compact, marker_paths: BTreeSet::new() };
            cfg.marker_paths.insert(bad.to_owned());
            assert!(cfg.validate().is_err(), "expected `{bad}` to fail");
        }

        let mut ok = HintConfig { mode: HintMode::Compact, marker_paths: BTreeSet::new() };
        ok.marker_paths.insert("my_crate::internal_marker".to_owned());
        assert!(ok.validate().is_ok());
    }

    #[test]
    fn compact_rejects_return_and_arg_locals() {
        let mut tys = vec![ir::Ty::Unit, ir::Ty::Unit, u32_ty()];
        let mut blocks = vec![(vec![], RawTerminator::Resolved(ir::Terminator::Ret))];

        for bad_local in [0u32, 1u32] {
            let mut set = BTreeSet::new();
            set.insert(bad_local);
            let err = compact_locals_and_renumber(1, &mut tys, &mut blocks, &set).unwrap_err();
            assert!(err.contains("return or argument local"), "unexpected: {err}");
        }
    }

    #[test]
    fn compact_rejects_non_unit_local() {
        let mut tys = vec![u32_ty(), u32_ty(), u32_ty()];
        let mut blocks = vec![(vec![], RawTerminator::Resolved(ir::Terminator::Ret))];
        let mut set = BTreeSet::new();
        set.insert(2);
        let err = compact_locals_and_renumber(1, &mut tys, &mut blocks, &set).unwrap_err();
        assert!(err.contains("non-unit local"), "unexpected: {err}");
    }

    #[test]
    fn compact_rejects_remaining_use_in_stmt_index_or_terminator() {
        // Remaining use in statement `PlaceElem::Index`
        let mut tys = vec![u32_ty(), u32_ty(), ir::Ty::Unit, u32_ty()];
        let mut blocks = vec![(
            vec![ir::Statement::Assign {
                local: 3,
                value: ir::Rvalue::Use {
                    operand: ir::Operand::CopyPlace {
                        place: ir::Place {
                            local: 1,
                            projection: vec![ir::PlaceElem::Index { local: 2 }],
                        },
                    },
                    with_retag: false,
                },
            }],
            RawTerminator::Resolved(ir::Terminator::Ret),
        )];
        let mut set = BTreeSet::new();
        set.insert(2);
        let err = compact_locals_and_renumber(1, &mut tys, &mut blocks, &set).unwrap_err();
        assert!(err.contains("still referenced at bb0:0"), "unexpected: {err}");

        // Remaining use in terminator
        let mut blocks2 = vec![(
            vec![],
            RawTerminator::Resolved(ir::Terminator::SwitchInt {
                operand: ir::Operand::Copy { local: 2 },
                targets: vec![],
                otherwise: 0,
            }),
        )];
        let err2 = compact_locals_and_renumber(1, &mut tys, &mut blocks2, &set).unwrap_err();
        assert!(err2.contains("still referenced by terminator"), "unexpected: {err2}");
    }

    #[test]
    fn compact_multi_local_renumbers_densely() {
        // _0: u32, _1: u32 (arg), _2: (), _3: u32, _4: (), _5: u32
        // Compact _2 and _4 -> _3 becomes _2, _5 becomes _3.
        let mut tys = vec![u32_ty(), u32_ty(), ir::Ty::Unit, u32_ty(), ir::Ty::Unit, u32_ty()];
        let mut blocks = vec![(
            vec![
                ir::Statement::StorageLive { local: 3 },
                ir::Statement::Assign {
                    local: 3,
                    value: ir::Rvalue::Use {
                        operand: ir::Operand::Copy { local: 1 },
                        with_retag: false,
                    },
                },
                ir::Statement::StorageLive { local: 5 },
                ir::Statement::Assign {
                    local: 5,
                    value: ir::Rvalue::Binary {
                        op: ir::BinOp::Add,
                        left: ir::Operand::Copy { local: 3 },
                        right: ir::Operand::Copy { local: 1 },
                    },
                },
                ir::Statement::Assign {
                    local: 0,
                    value: ir::Rvalue::Use {
                        operand: ir::Operand::Move { local: 5 },
                        with_retag: false,
                    },
                },
                ir::Statement::StorageDead { local: 5 },
                ir::Statement::StorageDead { local: 3 },
            ],
            RawTerminator::Resolved(ir::Terminator::Ret),
        )];
        let set: BTreeSet<u32> = [2, 4].into_iter().collect();
        compact_locals_and_renumber(1, &mut tys, &mut blocks, &set).expect("compact");
        assert_eq!(tys, vec![u32_ty(), u32_ty(), u32_ty(), u32_ty()]);
        assert_eq!(
            blocks[0].0,
            vec![
                ir::Statement::StorageLive { local: 2 },
                ir::Statement::Assign {
                    local: 2,
                    value: ir::Rvalue::Use {
                        operand: ir::Operand::Copy { local: 1 },
                        with_retag: false,
                    },
                },
                ir::Statement::StorageLive { local: 3 },
                ir::Statement::Assign {
                    local: 3,
                    value: ir::Rvalue::Binary {
                        op: ir::BinOp::Add,
                        left: ir::Operand::Copy { local: 2 },
                        right: ir::Operand::Copy { local: 1 },
                    },
                },
                ir::Statement::Assign {
                    local: 0,
                    value: ir::Rvalue::Use {
                        operand: ir::Operand::Move { local: 3 },
                        with_retag: false,
                    },
                },
                ir::Statement::StorageDead { local: 3 },
                ir::Statement::StorageDead { local: 2 },
            ]
        );
    }

    #[test]
    fn match_exact_unit_marker_triple_rejects_malformed_triples() {
        let live2 = ir::Statement::StorageLive { local: 2 };
        let live3 = ir::Statement::StorageLive { local: 3 };
        let dead2 = ir::Statement::StorageDead { local: 2 };
        let dead3 = ir::Statement::StorageDead { local: 3 };
        let tuple_unit = ir::Statement::Assign {
            local: 2,
            value: ir::Rvalue::AggregateTuple { fields: vec![] },
        };
        let zst_unit = ir::Statement::Assign {
            local: 2,
            value: ir::Rvalue::Use {
                operand: ir::Operand::Constant { ty: ir::Ty::Unit, lit: ir::ConstLit::ZeroSized },
                with_retag: false,
            },
        };
        let non_empty_tuple = ir::Statement::Assign {
            local: 2,
            value: ir::Rvalue::AggregateTuple { fields: vec![ir::Operand::Copy { local: 1 }] },
        };
        let wrong_local_assign = ir::Statement::Assign {
            local: 3,
            value: ir::Rvalue::AggregateTuple { fields: vec![] },
        };

        assert_eq!(
            match_exact_unit_marker_triple(&live2, &tuple_unit, &dead2, 2),
            Some(UnitMarkerAssignKind::AggregateTuple)
        );
        assert_eq!(
            match_exact_unit_marker_triple(&live2, &zst_unit, &dead2, 2),
            Some(UnitMarkerAssignKind::ZeroSizedConst)
        );
        assert_eq!(match_exact_unit_marker_triple(&live3, &tuple_unit, &dead2, 2), None);
        assert_eq!(match_exact_unit_marker_triple(&live2, &non_empty_tuple, &dead2, 2), None);
        assert_eq!(match_exact_unit_marker_triple(&live2, &wrong_local_assign, &dead2, 2), None);
        assert_eq!(match_exact_unit_marker_triple(&live2, &tuple_unit, &dead3, 2), None);
    }

    #[test]
    fn preserve_profile_v2_prevents_v1_downgrade() {
        let body = ir::Body::try_new(
            1,
            false,
            vec![u32_ty(), u32_ty()],
            vec![ir::Block {
                statements: vec![ir::Statement::Assign {
                    local: 0,
                    value: ir::Rvalue::Use {
                        operand: ir::Operand::Copy { local: 1 },
                        with_retag: false,
                    },
                }],
                terminator: ir::Terminator::Ret,
            }],
            "rust-path-v1::id".to_owned(),
        )
        .expect("valid v1 body");
        let mut program = ir::Program::try_new_with_options(
            ir::Scope::Crate { excluded_traits: BTreeSet::new() },
            false,
            ir::PanicStrategy::Unwind,
            false,
            vec![body],
        )
        .expect("valid v1 program");
        assert_eq!(program.mir_profile_version(), 1);
        program.preserve_profile_v2();
        assert_eq!(program.mir_profile_version(), 2);
    }

    #[test]
    fn finalize_captured_body_span_fails_closed_on_resolution_error() {
        let ok = finalize_captured_body_span(
            "rust-path-v1::selected",
            Ok(HintCallSite { file: "input.rs".to_owned(), lo: 10, hi: 42, line: 2, col: 1 }),
        )
        .expect("resolved span must succeed");
        assert_eq!(
            ok,
            CapturedBodySpan {
                body: "rust-path-v1::selected".to_owned(),
                file: "input.rs".to_owned(),
                lo: 10,
                hi: 42,
            }
        );

        let err = finalize_captured_body_span(
            "rust-path-v1::selected",
            Err("hint marker call site has a dummy span".to_owned()),
        )
        .expect_err("unresolved body span must fail closed");
        assert!(err.contains("failed to resolve captured body span"), "unexpected: {err}");
        assert!(err.contains("rust-path-v1::selected"), "unexpected: {err}");
    }
}
