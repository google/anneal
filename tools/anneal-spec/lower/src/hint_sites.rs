// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Internal `mir_span_map.json` sideband consumer and [`HintSiteTable`]
//! binding elided capture-side marker sites to captured MIR blocks and
//! statements.
//!
//! Supports both schema v1 (`entries` with `body`, `block`, `stmt`,
//! `call_site`, and `macro_path`) and schema v2 (`captured_body_spans`,
//! `hint_invocation_span`, `macro_ordinal`, `macro_def_site`,
//! `expansion_depth`, and `in_scope_locals`).

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};

use serde_json::{Map, Value};

/// Supported `mir_span_map.json` schema version 1 (legacy).
pub const MIR_SPAN_MAP_SCHEMA_VERSION: u32 = 1;

/// Supported `mir_span_map.json` schema version 2 (with `captured_body_spans`,
/// `macro_ordinal`, and `in_scope_locals`).
pub const MIR_SPAN_MAP_SCHEMA_VERSION_V2: u32 = 2;

/// User-source call site or macro invocation span of an elided marker.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct HintCallSite {
    pub file: String,
    pub lo: u32,
    pub hi: u32,
    pub line: u32,
    pub col: u32,
}

/// Source byte span of one captured function body (`mir_span_map.json` v2).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct CapturedBodySpan {
    pub body: String,
    pub file: String,
    pub lo: u32,
    pub hi: u32,
}

/// Entry parameter projection for destructured pattern parameters (`old(a)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArgProjection {
    pub param_local: u32,
    pub fields: Vec<u32>,
}

/// Initializedness state of an in-scope local at a hint anchor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalInitState {
    Initialized,
    PartiallyUninit,
    MaybeUninit,
    Untracked,
}

/// Resolution status of one local name at a hint anchor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InScopeLocalStatus {
    Ok {
        local_id: u32,
        ty_index: u32,
        is_arg: bool,
        arg_projection: Option<ArgProjection>,
        init_state: LocalInitState,
        uninit_projections: Vec<String>,
    },
    PoisonedMacroBinding,
    UnsupportedProjection,
    ConstDebuginfo,
}

/// One in-scope local entry from `mir_span_map.json` v2 `in_scope_locals`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InScopeLocal {
    pub name: String,
    pub scope: u32,
    pub status: InScopeLocalStatus,
}

/// One elided marker site from `mir_span_map.json`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HintSite {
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

/// Parsed `mir_span_map.json` document.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirSpanMap {
    pub schema_version: u32,
    pub hint_mode: String,
    pub captured_body_spans: Vec<CapturedBodySpan>,
    pub entries: Vec<HintSite>,
}

/// Captured MIR basic-block statement counts for a single body, used to
/// validate that every [`HintSite`] binds to an in-bounds `(block, stmt)`
/// insertion point (`stmt <= block_stmt_counts[block]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BodyBlockLayout {
    pub block_stmt_counts: Vec<usize>,
}

/// Type classification extracted from `capture.json` `local_tys` entries for
/// hint lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CaptureLocalTy {
    Int,
    Bool,
    Tuple(Vec<CaptureLocalTy>),
    Ptr(Box<CaptureLocalTy>),
    UnsizedSlice,
    SizedSeq,
    Other,
}

impl CaptureLocalTy {
    /// Resolves a field projection chain (e.g., `&[0, 1]`) on a tuple type.
    pub fn project_fields(&self, fields: &[u32]) -> Option<&CaptureLocalTy> {
        let mut cur = self;
        for &f in fields {
            match cur {
                Self::Tuple(elems) => cur = elems.get(f as usize)?,
                _ => return None,
            }
        }
        Some(cur)
    }

    /// Returns the pointee type when `self` is a reference, raw pointer, or
    /// `Box`.
    pub fn pointee(&self) -> Option<&CaptureLocalTy> {
        match self {
            Self::Ptr(inner) => Some(inner),
            _ => None,
        }
    }
}

/// Captured MIR basic-block statement counts, normal-flow CFG successors, and
/// local MIR type shapes for a single body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BodyCfg {
    pub block_stmt_counts: Vec<usize>,
    pub block_succs: Vec<Vec<usize>>,
    pub local_tys: Vec<CaptureLocalTy>,
}

/// A [`HintSite`] verified against a captured body's basic-block layout.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundHintSite {
    pub site: HintSite,
    /// Number of remaining statements in `site.block` after compaction.
    /// Invariant: `site.stmt <= block_stmt_count`.
    pub block_stmt_count: usize,
}

impl BoundHintSite {
    /// Whether this hint site sits immediately before the block terminator
    /// (after the last remaining statement in the block).
    pub fn is_at_block_end(&self) -> bool {
        self.site.stmt == self.block_stmt_count
    }
}

/// Fail-closed error returned when parsing or binding `mir_span_map.json`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HintSiteError {
    InvalidJson(String),
    InvalidSchema(String),
    InvalidCaptureJson(String),
    InvalidCaptureSchema(String),
    DuplicateCallSite { body: String, call_site: HintCallSite },
    UnknownBody { body: String },
    BlockOutOfBounds { body: String, block: usize, block_count: usize },
    StmtOutOfBounds { body: String, block: usize, stmt: usize, stmt_count: usize },
}

impl fmt::Display for HintSiteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidJson(msg) => write!(f, "invalid mir_span_map.json JSON: {msg}"),
            Self::InvalidSchema(msg) => write!(f, "invalid mir_span_map.json schema: {msg}"),
            Self::InvalidCaptureJson(msg) => write!(f, "invalid capture.json JSON: {msg}"),
            Self::InvalidCaptureSchema(msg) => write!(f, "invalid capture.json schema: {msg}"),
            Self::DuplicateCallSite { body, call_site } => write!(
                f,
                "duplicate hint call site in body `{body}` at {}:{}:{} ({}..{})",
                call_site.file, call_site.line, call_site.col, call_site.lo, call_site.hi
            ),
            Self::UnknownBody { body } => {
                write!(f, "hint site references unknown captured body `{body}`")
            }
            Self::BlockOutOfBounds { body, block, block_count } => write!(
                f,
                "hint site in `{body}` references bb{block}, but body has only {block_count} blocks"
            ),
            Self::StmtOutOfBounds { body, block, stmt, stmt_count } => write!(
                f,
                "hint site in `{body}` bb{block} references statement index {stmt}, \
                 but block has only {stmt_count} statements"
            ),
        }
    }
}

impl std::error::Error for HintSiteError {}

fn validate_span_obj(span: &HintCallSite, ctx: &str) -> Result<(), HintSiteError> {
    validate_non_empty_trimmed(&span.file, "file", ctx)?;
    if span.lo > span.hi {
        return Err(HintSiteError::InvalidSchema(format!(
            "{ctx}: lo ({}) > hi ({})",
            span.lo, span.hi
        )));
    }
    if span.line == 0 || span.col == 0 {
        return Err(HintSiteError::InvalidSchema(format!(
            "{ctx}: line ({}) and col ({}) must be 1-based",
            span.line, span.col
        )));
    }
    Ok(())
}

/// Returns whether `s` is a canonical numeric field projection path matching
/// `.N(.N)*` (for example `.0` or `.0.1`).
pub(crate) fn is_canonical_field_projection(s: &str) -> bool {
    let Some(rest) = s.strip_prefix('.') else {
        return false;
    };
    !rest.is_empty()
        && rest.split('.').all(|seg| {
            !seg.is_empty()
                && (seg.len() == 1 || !seg.starts_with('0'))
                && seg.bytes().all(|b| b.is_ascii_digit())
                && seg.parse::<u32>().is_ok()
        })
}

/// Validate all schema, span, and macro-path invariants on a [`MirSpanMap`].
pub fn validate_span_map(map: &MirSpanMap) -> Result<(), HintSiteError> {
    if !matches!(map.schema_version, MIR_SPAN_MAP_SCHEMA_VERSION | MIR_SPAN_MAP_SCHEMA_VERSION_V2) {
        return Err(HintSiteError::InvalidSchema(format!(
            "unsupported schema_version {} (expected {MIR_SPAN_MAP_SCHEMA_VERSION} or \
             {MIR_SPAN_MAP_SCHEMA_VERSION_V2})",
            map.schema_version
        )));
    }
    if map.hint_mode != "compact" {
        return Err(HintSiteError::InvalidSchema(format!(
            "unsupported hint_mode `{}` (expected `compact`)",
            map.hint_mode
        )));
    }
    if map.schema_version == MIR_SPAN_MAP_SCHEMA_VERSION && !map.captured_body_spans.is_empty() {
        return Err(HintSiteError::InvalidSchema(
            "schema_version 1 must not carry captured_body_spans".to_owned(),
        ));
    }
    for (idx, bs) in map.captured_body_spans.iter().enumerate() {
        let ctx = format!("captured_body_spans[{idx}]");
        validate_non_empty_trimmed(&bs.body, "body", &ctx)?;
        validate_non_empty_trimmed(&bs.file, "file", &ctx)?;
        if bs.lo > bs.hi {
            return Err(HintSiteError::InvalidSchema(format!(
                "{ctx}: lo ({}) > hi ({})",
                bs.lo, bs.hi
            )));
        }
    }
    for (idx, site) in map.entries.iter().enumerate() {
        let ctx = format!("entries[{idx}]");
        validate_non_empty_trimmed(&site.body, "body", &ctx)?;
        validate_non_empty_trimmed(&site.macro_path, "macro_path", &ctx)?;
        validate_macro_path(&site.macro_path, &ctx)?;
        validate_span_obj(&site.call_site, &format!("{ctx}.call_site"))?;
        validate_span_obj(&site.hint_invocation_span, &format!("{ctx}.hint_invocation_span"))?;
        if let Some(def_site) = &site.macro_def_site {
            validate_span_obj(def_site, &format!("{ctx}.macro_def_site"))?;
        }
        if site.expansion_depth == 0 {
            return Err(HintSiteError::InvalidSchema(format!(
                "{ctx}.expansion_depth must be >= 1"
            )));
        }
        let mut seen_local_names = BTreeSet::new();
        for (l_idx, local) in site.in_scope_locals.iter().enumerate() {
            let l_ctx = format!("{ctx}.in_scope_locals[{l_idx}]");
            validate_non_empty_trimmed(&local.name, "name", &l_ctx)?;
            if !seen_local_names.insert(local.name.as_str()) {
                return Err(HintSiteError::InvalidSchema(format!(
                    "{l_ctx}: duplicate in-scope local name `{}`",
                    local.name
                )));
            }
            if let InScopeLocalStatus::Ok {
                local_id,
                is_arg,
                arg_projection,
                init_state,
                uninit_projections,
                ..
            } = &local.status
            {
                if *is_arg && arg_projection.as_ref().map_or(*local_id, |ap| ap.param_local) == 0 {
                    return Err(HintSiteError::InvalidSchema(format!(
                        "{l_ctx}: `is_arg` projection cannot target MIR return place `_0`"
                    )));
                }
                if *init_state == LocalInitState::PartiallyUninit {
                    if uninit_projections.is_empty() {
                        return Err(HintSiteError::InvalidSchema(format!(
                            "{l_ctx}.uninit_projections must be non-empty when init_state is `partially_uninit`"
                        )));
                    }
                    for (p_idx, proj) in uninit_projections.iter().enumerate() {
                        if !is_canonical_field_projection(proj) {
                            return Err(HintSiteError::InvalidSchema(format!(
                                "{l_ctx}.uninit_projections[{p_idx}] `{proj}` must match `.N(.N)*`"
                            )));
                        }
                    }
                } else if !uninit_projections.is_empty() {
                    return Err(HintSiteError::InvalidSchema(format!(
                        "{l_ctx}.uninit_projections must be empty unless init_state is `partially_uninit`"
                    )));
                }
            }
        }
    }
    Ok(())
}

type SiteDedupKey = (String, HintCallSite, HintCallSite, u32);

/// Indexed table of parsed [`HintSite`] entries, grouped by body identity and
/// ordered deterministically by
/// `(block, stmt, call_site, hint_invocation_span, macro_ordinal, macro_path)`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HintSiteTable {
    schema_version: u32,
    captured_body_spans: Vec<CapturedBodySpan>,
    sites: Vec<HintSite>,
    by_body: BTreeMap<String, Vec<usize>>,
    by_key: BTreeMap<SiteDedupKey, usize>,
    by_call_site: BTreeMap<(String, HintCallSite), Vec<usize>>,
}

impl HintSiteTable {
    /// Parse `mir_span_map.json` and build an indexed [`HintSiteTable`].
    pub fn from_json_str(raw: &str) -> Result<Self, HintSiteError> {
        let map = parse_mir_span_map(raw)?;
        Self::from_span_map(map)
    }

    /// Validate a [`MirSpanMap`] and build an indexed [`HintSiteTable`],
    /// rejecting schema/span violations and duplicate
    /// `(body, call_site, hint_invocation_span, macro_ordinal)` keys.
    pub fn from_span_map(map: MirSpanMap) -> Result<Self, HintSiteError> {
        validate_span_map(&map)?;
        let schema_version = map.schema_version;
        let captured_body_spans = map.captured_body_spans;
        let mut sites = map.entries;
        sites.sort_by(|a, b| {
            (
                &a.body,
                a.block,
                a.stmt,
                &a.call_site,
                &a.hint_invocation_span,
                a.macro_ordinal,
                &a.macro_path,
            )
                .cmp(&(
                    &b.body,
                    b.block,
                    b.stmt,
                    &b.call_site,
                    &b.hint_invocation_span,
                    b.macro_ordinal,
                    &b.macro_path,
                ))
        });

        let mut by_body: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut by_key: BTreeMap<SiteDedupKey, usize> = BTreeMap::new();
        let mut by_call_site: BTreeMap<(String, HintCallSite), Vec<usize>> = BTreeMap::new();

        for (idx, site) in sites.iter().enumerate() {
            let key = (
                site.body.clone(),
                site.call_site.clone(),
                site.hint_invocation_span.clone(),
                site.macro_ordinal,
            );
            if by_key.insert(key, idx).is_some() {
                return Err(HintSiteError::DuplicateCallSite {
                    body: site.body.clone(),
                    call_site: site.call_site.clone(),
                });
            }
            by_body.entry(site.body.clone()).or_default().push(idx);
            by_call_site.entry((site.body.clone(), site.call_site.clone())).or_default().push(idx);
        }

        Ok(Self { schema_version, captured_body_spans, sites, by_body, by_key, by_call_site })
    }

    pub fn schema_version(&self) -> u32 {
        self.schema_version
    }

    pub fn captured_body_spans(&self) -> &[CapturedBodySpan] {
        &self.captured_body_spans
    }

    pub fn is_empty(&self) -> bool {
        self.sites.is_empty()
    }

    pub fn len(&self) -> usize {
        self.sites.len()
    }

    pub fn sites(&self) -> &[HintSite] {
        &self.sites
    }

    /// Return all hint sites belonging to `body`, ordered by `(block, stmt)`.
    pub fn for_body(&self, body: &str) -> Vec<&HintSite> {
        self.by_body
            .get(body)
            .map(|indices| indices.iter().map(|&idx| &self.sites[idx]).collect())
            .unwrap_or_default()
    }

    /// Return all hint sites belonging to `(body, block)`, ordered by `stmt`.
    pub fn for_block(&self, body: &str, block: usize) -> Vec<&HintSite> {
        self.for_body(body).into_iter().filter(|site| site.block == block).collect()
    }

    /// Return all hint sites anchored at exact `(body, block, stmt)`.
    /// Multiple consecutive elided hints in source share the same post-elision
    /// `(block, stmt)` anchor and stay in deterministic call-site order.
    pub fn at_stmt(&self, body: &str, block: usize, stmt: usize) -> Vec<&HintSite> {
        self.for_body(body)
            .into_iter()
            .filter(|site| site.block == block && site.stmt == stmt)
            .collect()
    }

    /// Look up the first hint site matching `(body, call_site)`.
    pub fn by_call_site(&self, body: &str, call_site: &HintCallSite) -> Option<&HintSite> {
        let key = (body.to_owned(), call_site.clone());
        self.by_call_site.get(&key).and_then(|indices| indices.first()).map(|&idx| &self.sites[idx])
    }

    /// Look up all hint sites matching `(body, call_site)` (e.g. macro-expanded
    /// sites sharing an outer call site).
    pub fn all_by_call_site(&self, body: &str, call_site: &HintCallSite) -> Vec<&HintSite> {
        let key = (body.to_owned(), call_site.clone());
        self.by_call_site
            .get(&key)
            .map(|indices| indices.iter().map(|&idx| &self.sites[idx]).collect())
            .unwrap_or_default()
    }

    /// Look up a hint site by full v2 4-tuple key.
    pub fn by_full_key(
        &self,
        body: &str,
        call_site: &HintCallSite,
        hint_invocation_span: &HintCallSite,
        macro_ordinal: u32,
    ) -> Option<&HintSite> {
        let key = (body.to_owned(), call_site.clone(), hint_invocation_span.clone(), macro_ordinal);
        self.by_key.get(&key).map(|&idx| &self.sites[idx])
    }

    /// Validate and bind every site in this table against the captured MIR
    /// block layouts keyed by canonical body identity.
    pub fn bind_to_bodies(
        &self,
        layouts: &BTreeMap<String, BodyBlockLayout>,
    ) -> Result<Vec<BoundHintSite>, HintSiteError> {
        let mut bound = Vec::with_capacity(self.sites.len());
        for site in &self.sites {
            let Some(layout) = layouts.get(&site.body) else {
                return Err(HintSiteError::UnknownBody { body: site.body.clone() });
            };
            let Some(&stmt_count) = layout.block_stmt_counts.get(site.block) else {
                return Err(HintSiteError::BlockOutOfBounds {
                    body: site.body.clone(),
                    block: site.block,
                    block_count: layout.block_stmt_counts.len(),
                });
            };
            if site.stmt > stmt_count {
                return Err(HintSiteError::StmtOutOfBounds {
                    body: site.body.clone(),
                    block: site.block,
                    stmt: site.stmt,
                    stmt_count,
                });
            }
            bound.push(BoundHintSite { site: site.clone(), block_stmt_count: stmt_count });
        }
        Ok(bound)
    }
}

/// Extract per-body basic-block statement counts from a `capture.json`
/// manifest so [`HintSiteTable::bind_to_bodies`] can validate sideband anchors
/// directly against a capture output.
///
/// Only `statements` is required on each basic block so minimal v1 layout-only
/// fixtures that omit `terminator` remain accepted; CFG validation in
/// [`body_cfgs_from_capture_json`] fails closed on missing or malformed
/// terminators.
pub fn body_layouts_from_capture_json(
    raw_capture_json: &str,
) -> Result<BTreeMap<String, BodyBlockLayout>, HintSiteError> {
    let root = parse_json_no_duplicate_keys(raw_capture_json)
        .map_err(HintSiteError::InvalidCaptureJson)?;
    let bodies =
        root.get("program").and_then(|p| p.get("bodies")).and_then(Value::as_array).ok_or_else(
            || {
                HintSiteError::InvalidCaptureSchema(
                    "capture.json missing `program.bodies` array".to_owned(),
                )
            },
        )?;
    let mut layouts = BTreeMap::new();
    for (idx, body) in bodies.iter().enumerate() {
        let obj = body.as_object().ok_or_else(|| {
            HintSiteError::InvalidCaptureSchema(format!("program.bodies[{idx}] must be an object"))
        })?;
        let identity =
            obj.get("identity").and_then(Value::as_str).filter(|s| !s.is_empty()).ok_or_else(
                || {
                    HintSiteError::InvalidCaptureSchema(format!(
                        "program.bodies[{idx}] missing non-empty `identity`"
                    ))
                },
            )?;
        let blocks = obj.get("blocks").and_then(Value::as_array).ok_or_else(|| {
            HintSiteError::InvalidCaptureSchema(format!(
                "program.bodies[{idx}] (`{identity}`) missing `blocks` array"
            ))
        })?;
        let mut counts = Vec::with_capacity(blocks.len());
        for (bb_idx, block) in blocks.iter().enumerate() {
            let stmts = block.get("statements").and_then(Value::as_array).ok_or_else(|| {
                HintSiteError::InvalidCaptureSchema(format!(
                    "program.bodies[{idx}].blocks[{bb_idx}] missing `statements` array"
                ))
            })?;
            counts.push(stmts.len());
        }
        if layouts
            .insert(identity.to_owned(), BodyBlockLayout { block_stmt_counts: counts })
            .is_some()
        {
            return Err(HintSiteError::InvalidCaptureSchema(format!(
                "duplicate body identity `{identity}` in capture.json"
            )));
        }
    }
    Ok(layouts)
}

fn parse_block_index(
    val: &Value,
    block_count: usize,
    ctx: &str,
    field: &str,
) -> Result<usize, HintSiteError> {
    let raw = val.as_u64().ok_or_else(|| {
        HintSiteError::InvalidCaptureSchema(format!(
            "{ctx}: terminator `{field}` must be a non-negative integer block index"
        ))
    })?;
    let idx = usize::try_from(raw).map_err(|_| {
        HintSiteError::InvalidCaptureSchema(format!(
            "{ctx}: terminator `{field}` block index {raw} overflows usize"
        ))
    })?;
    if idx >= block_count {
        return Err(HintSiteError::InvalidCaptureSchema(format!(
            "{ctx}: terminator `{field}` block index {idx} out of bounds (blocks.len() == {block_count})"
        )));
    }
    Ok(idx)
}

fn terminator_succs(
    term: Option<&Value>,
    block_count: usize,
    ctx: &str,
) -> Result<Vec<usize>, HintSiteError> {
    let obj = term.and_then(Value::as_object).ok_or_else(|| {
        HintSiteError::InvalidCaptureSchema(format!("{ctx} missing `terminator` object"))
    })?;
    let kind = obj.get("kind").and_then(Value::as_str).ok_or_else(|| {
        HintSiteError::InvalidCaptureSchema(format!("{ctx}: terminator missing string `kind`"))
    })?;
    let mut succs = Vec::new();
    match kind {
        "goto" => {
            let v = obj.get("block").ok_or_else(|| {
                HintSiteError::InvalidCaptureSchema(format!("{ctx}: `goto` missing `block`"))
            })?;
            succs.push(parse_block_index(v, block_count, ctx, "block")?);
        }
        "switch_int" => {
            let targets = obj.get("targets").and_then(Value::as_array).ok_or_else(|| {
                HintSiteError::InvalidCaptureSchema(format!(
                    "{ctx}: `switch_int` missing `targets` array"
                ))
            })?;
            for (ti, pair) in targets.iter().enumerate() {
                let arr = pair.as_array().ok_or_else(|| {
                    HintSiteError::InvalidCaptureSchema(format!(
                        "{ctx}: `switch_int` targets[{ti}] must be a 2-element array"
                    ))
                })?;
                if arr.len() != 2 {
                    return Err(HintSiteError::InvalidCaptureSchema(format!(
                        "{ctx}: `switch_int` targets[{ti}] must have length 2"
                    )));
                }
                succs.push(parse_block_index(&arr[1], block_count, ctx, "targets")?);
            }
            let otherwise = obj.get("otherwise").ok_or_else(|| {
                HintSiteError::InvalidCaptureSchema(format!(
                    "{ctx}: `switch_int` missing `otherwise`"
                ))
            })?;
            succs.push(parse_block_index(otherwise, block_count, ctx, "otherwise")?);
        }
        "assert" | "drop" => {
            let v = obj.get("target").ok_or_else(|| {
                HintSiteError::InvalidCaptureSchema(format!("{ctx}: `{kind}` missing `target`"))
            })?;
            succs.push(parse_block_index(v, block_count, ctx, "target")?);
        }
        "core_call" | "call" | "sysroot_call" | "call_ne" | "call_via" => {
            // Capture always emits `target`; explicit `null` means a diverging
            // call, while a missing or non-block field fails closed.
            let v = obj.get("target").ok_or_else(|| {
                HintSiteError::InvalidCaptureSchema(format!("{ctx}: `{kind}` missing `target`"))
            })?;
            if !v.is_null() {
                succs.push(parse_block_index(v, block_count, ctx, "target")?);
            }
        }
        "ret" | "unreachable" | "unwind_resume" | "unsupported" => {}
        other => {
            return Err(HintSiteError::InvalidCaptureSchema(format!(
                "{ctx}: unknown terminator kind `{other}`"
            )));
        }
    }
    Ok(succs)
}

fn parse_capture_local_ty(val: &Value) -> CaptureLocalTy {
    let Some(obj) = val.as_object() else {
        return CaptureLocalTy::Other;
    };
    match obj.get("kind").and_then(Value::as_str).unwrap_or("") {
        "int" | "uint" => CaptureLocalTy::Int,
        "bool" => CaptureLocalTy::Bool,
        "tuple" | "struct" => {
            let fields = obj
                .get("fields")
                .and_then(Value::as_array)
                .map(|arr| arr.iter().map(parse_capture_local_ty).collect())
                .unwrap_or_default();
            CaptureLocalTy::Tuple(fields)
        }
        "overflow_pair" => CaptureLocalTy::Tuple(vec![CaptureLocalTy::Int, CaptureLocalTy::Bool]),
        "rec_adt" => obj.get("defn").map(parse_capture_local_ty).unwrap_or(CaptureLocalTy::Other),
        "ref" | "raw_ptr" | "box" => {
            let inner = obj
                .get("pointee")
                .or_else(|| obj.get("elem"))
                .map(parse_capture_local_ty)
                .unwrap_or(CaptureLocalTy::Other);
            CaptureLocalTy::Ptr(Box::new(inner))
        }
        "slice" | "str" => CaptureLocalTy::UnsizedSlice,
        "vec" | "array" => CaptureLocalTy::SizedSeq,
        _ => CaptureLocalTy::Other,
    }
}

/// Extract per-body basic-block statement counts and normal-flow CFG
/// successors from `capture.json`.
pub fn body_cfgs_from_capture_json(
    raw_capture_json: &str,
) -> Result<BTreeMap<String, BodyCfg>, HintSiteError> {
    let root = parse_json_no_duplicate_keys(raw_capture_json)
        .map_err(HintSiteError::InvalidCaptureJson)?;
    let bodies =
        root.get("program").and_then(|p| p.get("bodies")).and_then(Value::as_array).ok_or_else(
            || {
                HintSiteError::InvalidCaptureSchema(
                    "capture.json missing `program.bodies` array".to_owned(),
                )
            },
        )?;
    let mut cfgs = BTreeMap::new();
    for (idx, body) in bodies.iter().enumerate() {
        let obj = body.as_object().ok_or_else(|| {
            HintSiteError::InvalidCaptureSchema(format!("program.bodies[{idx}] must be an object"))
        })?;
        let identity =
            obj.get("identity").and_then(Value::as_str).filter(|s| !s.is_empty()).ok_or_else(
                || {
                    HintSiteError::InvalidCaptureSchema(format!(
                        "program.bodies[{idx}] missing non-empty `identity`"
                    ))
                },
            )?;
        let blocks = obj.get("blocks").and_then(Value::as_array).ok_or_else(|| {
            HintSiteError::InvalidCaptureSchema(format!(
                "program.bodies[{idx}] (`{identity}`) missing `blocks` array"
            ))
        })?;
        let mut counts = Vec::with_capacity(blocks.len());
        let mut succs = Vec::with_capacity(blocks.len());
        for (bb_idx, block) in blocks.iter().enumerate() {
            let stmts = block.get("statements").and_then(Value::as_array).ok_or_else(|| {
                HintSiteError::InvalidCaptureSchema(format!(
                    "program.bodies[{idx}].blocks[{bb_idx}] missing `statements` array"
                ))
            })?;
            counts.push(stmts.len());
            let bb_ctx = format!("program.bodies[{idx}].blocks[{bb_idx}]");
            succs.push(terminator_succs(block.get("terminator"), blocks.len(), &bb_ctx)?);
        }
        let local_tys = obj
            .get("local_tys")
            .and_then(Value::as_array)
            .map(|arr| arr.iter().map(parse_capture_local_ty).collect())
            .unwrap_or_default();
        if cfgs
            .insert(
                identity.to_owned(),
                BodyCfg { block_stmt_counts: counts, block_succs: succs, local_tys },
            )
            .is_some()
        {
            return Err(HintSiteError::InvalidCaptureSchema(format!(
                "duplicate body identity `{identity}` in capture.json"
            )));
        }
    }
    Ok(cfgs)
}

pub(crate) fn parse_span_obj(
    parent: &Map<String, Value>,
    field: &str,
    ctx: &str,
) -> Result<HintCallSite, HintSiteError> {
    let sub_ctx = format!("{ctx}.{field}");
    let obj = parent
        .get(field)
        .and_then(Value::as_object)
        .ok_or_else(|| HintSiteError::InvalidSchema(format!("{sub_ctx} must be an object")))?;
    check_exact_keys(obj, &["file", "lo", "hi", "line", "col"], &sub_ctx)?;
    let file = require_non_empty_str(obj, "file", &sub_ctx)?;
    let lo = require_u32(obj, "lo", &sub_ctx)?;
    let hi = require_u32(obj, "hi", &sub_ctx)?;
    let line = require_u32(obj, "line", &sub_ctx)?;
    let col = require_u32(obj, "col", &sub_ctx)?;
    let span = HintCallSite { file, lo, hi, line, col };
    validate_span_obj(&span, &sub_ctx)?;
    Ok(span)
}

fn parse_in_scope_local(val: &Value, ctx: &str) -> Result<InScopeLocal, HintSiteError> {
    let obj = val
        .as_object()
        .ok_or_else(|| HintSiteError::InvalidSchema(format!("{ctx} must be an object")))?;
    let name = require_non_empty_str(obj, "name", ctx)?;
    let status_str = require_non_empty_str(obj, "status", ctx)?;
    let scope = require_u32(obj, "scope", ctx)?;
    let status = match status_str.as_str() {
        "ok" => {
            check_exact_keys(
                obj,
                &[
                    "name",
                    "status",
                    "local_id",
                    "ty_index",
                    "scope",
                    "is_arg",
                    "arg_projection",
                    "init_state",
                    "uninit_projections",
                ],
                ctx,
            )?;
            let local_id = require_u32(obj, "local_id", ctx)?;
            let ty_index = require_u32(obj, "ty_index", ctx)?;
            let is_arg = obj.get("is_arg").and_then(Value::as_bool).ok_or_else(|| {
                HintSiteError::InvalidSchema(format!("{ctx}.is_arg must be a boolean"))
            })?;
            let arg_projection = match obj.get("arg_projection") {
                Some(Value::Null) => None,
                Some(Value::Object(ap)) => {
                    let ap_ctx = format!("{ctx}.arg_projection");
                    check_exact_keys(ap, &["param_local", "fields"], &ap_ctx)?;
                    let param_local = require_u32(ap, "param_local", &ap_ctx)?;
                    let raw_fields =
                        ap.get("fields").and_then(Value::as_array).ok_or_else(|| {
                            HintSiteError::InvalidSchema(format!(
                                "{ap_ctx}.fields must be an array"
                            ))
                        })?;
                    let mut fields = Vec::with_capacity(raw_fields.len());
                    for (fi, fv) in raw_fields.iter().enumerate() {
                        let n = fv.as_u64().ok_or_else(|| {
                            HintSiteError::InvalidSchema(format!(
                                "{ap_ctx}.fields[{fi}] must be a non-negative integer"
                            ))
                        })?;
                        let u = u32::try_from(n).map_err(|_| {
                            HintSiteError::InvalidSchema(format!(
                                "{ap_ctx}.fields[{fi}] overflows u32"
                            ))
                        })?;
                        fields.push(u);
                    }
                    Some(ArgProjection { param_local, fields })
                }
                _ => {
                    return Err(HintSiteError::InvalidSchema(format!(
                        "{ctx}.arg_projection must be null or an object"
                    )));
                }
            };
            let init_state = match require_non_empty_str(obj, "init_state", ctx)?.as_str() {
                "initialized" => LocalInitState::Initialized,
                "partially_uninit" => LocalInitState::PartiallyUninit,
                "maybe_uninit" => LocalInitState::MaybeUninit,
                "untracked" => LocalInitState::Untracked,
                other => {
                    return Err(HintSiteError::InvalidSchema(format!(
                        "{ctx}.init_state has unsupported value `{other}`"
                    )));
                }
            };
            let raw_uninit =
                obj.get("uninit_projections").and_then(Value::as_array).ok_or_else(|| {
                    HintSiteError::InvalidSchema(format!(
                        "{ctx}.uninit_projections must be an array"
                    ))
                })?;
            let mut uninit_projections = Vec::with_capacity(raw_uninit.len());
            for (ui, uv) in raw_uninit.iter().enumerate() {
                let s = uv.as_str().ok_or_else(|| {
                    HintSiteError::InvalidSchema(format!(
                        "{ctx}.uninit_projections[{ui}] must be a string"
                    ))
                })?;
                validate_non_empty_trimmed(s, &format!("uninit_projections[{ui}]"), ctx)?;
                uninit_projections.push(s.to_owned());
            }
            InScopeLocalStatus::Ok {
                local_id,
                ty_index,
                is_arg,
                arg_projection,
                init_state,
                uninit_projections,
            }
        }
        "poisoned_macro_binding" => {
            check_exact_keys(obj, &["name", "status", "scope"], ctx)?;
            InScopeLocalStatus::PoisonedMacroBinding
        }
        "unsupported_projection" => {
            check_exact_keys(obj, &["name", "status", "scope"], ctx)?;
            InScopeLocalStatus::UnsupportedProjection
        }
        "const_debuginfo" => {
            check_exact_keys(obj, &["name", "status", "scope"], ctx)?;
            InScopeLocalStatus::ConstDebuginfo
        }
        other => {
            return Err(HintSiteError::InvalidSchema(format!(
                "{ctx}.status has unsupported value `{other}`"
            )));
        }
    };
    Ok(InScopeLocal { name, scope, status })
}

/// Fail-closed parser for `mir_span_map.json` (schema v1 and v2).
pub fn parse_mir_span_map(raw: &str) -> Result<MirSpanMap, HintSiteError> {
    let root = parse_json_no_duplicate_keys(raw).map_err(HintSiteError::InvalidJson)?;
    let obj = root
        .as_object()
        .ok_or_else(|| HintSiteError::InvalidSchema("root must be a JSON object".to_owned()))?;
    let schema_version = require_u32(obj, "schema_version", "root")?;
    match schema_version {
        MIR_SPAN_MAP_SCHEMA_VERSION => {
            check_exact_keys(obj, &["schema_version", "hint_mode", "entries"], "root")?;
        }
        MIR_SPAN_MAP_SCHEMA_VERSION_V2 => {
            check_exact_keys(
                obj,
                &["schema_version", "hint_mode", "captured_body_spans", "entries"],
                "root",
            )?;
        }
        _ => {
            return Err(HintSiteError::InvalidSchema(format!(
                "unsupported schema_version {schema_version} (expected {MIR_SPAN_MAP_SCHEMA_VERSION} \
                 or {MIR_SPAN_MAP_SCHEMA_VERSION_V2})"
            )));
        }
    }

    let hint_mode = require_non_empty_str(obj, "hint_mode", "root")?;
    if hint_mode != "compact" {
        return Err(HintSiteError::InvalidSchema(format!(
            "unsupported hint_mode `{hint_mode}` (expected `compact`)"
        )));
    }

    let mut captured_body_spans = Vec::new();
    if schema_version == MIR_SPAN_MAP_SCHEMA_VERSION_V2 {
        let raw_spans =
            obj.get("captured_body_spans").and_then(Value::as_array).ok_or_else(|| {
                HintSiteError::InvalidSchema("`captured_body_spans` must be an array".to_owned())
            })?;
        for (idx, raw_bs) in raw_spans.iter().enumerate() {
            let ctx = format!("captured_body_spans[{idx}]");
            let bs_obj = raw_bs
                .as_object()
                .ok_or_else(|| HintSiteError::InvalidSchema(format!("{ctx} must be an object")))?;
            check_exact_keys(bs_obj, &["body", "file", "lo", "hi"], &ctx)?;
            let body = require_non_empty_str(bs_obj, "body", &ctx)?;
            let file = require_non_empty_str(bs_obj, "file", &ctx)?;
            let lo = require_u32(bs_obj, "lo", &ctx)?;
            let hi = require_u32(bs_obj, "hi", &ctx)?;
            if lo > hi {
                return Err(HintSiteError::InvalidSchema(format!("{ctx}: lo ({lo}) > hi ({hi})")));
            }
            captured_body_spans.push(CapturedBodySpan { body, file, lo, hi });
        }
    }

    let raw_entries = obj
        .get("entries")
        .and_then(Value::as_array)
        .ok_or_else(|| HintSiteError::InvalidSchema("`entries` must be an array".to_owned()))?;

    let mut entries = Vec::with_capacity(raw_entries.len());
    for (idx, raw_entry) in raw_entries.iter().enumerate() {
        let ctx = format!("entries[{idx}]");
        let entry_obj = raw_entry
            .as_object()
            .ok_or_else(|| HintSiteError::InvalidSchema(format!("{ctx} must be an object")))?;
        if schema_version == MIR_SPAN_MAP_SCHEMA_VERSION {
            check_exact_keys(
                entry_obj,
                &["body", "block", "stmt", "call_site", "macro_path"],
                &ctx,
            )?;
        } else {
            check_exact_keys(
                entry_obj,
                &[
                    "body",
                    "block",
                    "stmt",
                    "call_site",
                    "hint_invocation_span",
                    "macro_ordinal",
                    "macro_def_site",
                    "expansion_depth",
                    "macro_path",
                    "in_scope_locals",
                ],
                &ctx,
            )?;
        }
        let body = require_non_empty_str(entry_obj, "body", &ctx)?;
        let block = require_usize(entry_obj, "block", &ctx)?;
        let stmt = require_usize(entry_obj, "stmt", &ctx)?;
        let macro_path = require_non_empty_str(entry_obj, "macro_path", &ctx)?;
        validate_macro_path(&macro_path, &ctx)?;
        let call_site = parse_span_obj(entry_obj, "call_site", &ctx)?;

        let (hint_invocation_span, macro_ordinal, macro_def_site, expansion_depth, in_scope_locals) =
            if schema_version == MIR_SPAN_MAP_SCHEMA_VERSION {
                (call_site.clone(), 0, None, 1, Vec::new())
            } else {
                let hint_invocation_span = parse_span_obj(entry_obj, "hint_invocation_span", &ctx)?;
                let macro_ordinal = require_u32(entry_obj, "macro_ordinal", &ctx)?;
                let macro_def_site = match entry_obj.get("macro_def_site") {
                    Some(Value::Null) => None,
                    Some(Value::Object(_)) => {
                        Some(parse_span_obj(entry_obj, "macro_def_site", &ctx)?)
                    }
                    _ => {
                        return Err(HintSiteError::InvalidSchema(format!(
                            "{ctx}.macro_def_site must be null or an object"
                        )));
                    }
                };
                let expansion_depth = require_u32(entry_obj, "expansion_depth", &ctx)?;
                let raw_locals = entry_obj
                    .get("in_scope_locals")
                    .and_then(Value::as_array)
                    .ok_or_else(|| {
                        HintSiteError::InvalidSchema(format!(
                            "{ctx}.in_scope_locals must be an array"
                        ))
                    })?;
                let mut locals = Vec::with_capacity(raw_locals.len());
                for (li, lv) in raw_locals.iter().enumerate() {
                    locals.push(parse_in_scope_local(lv, &format!("{ctx}.in_scope_locals[{li}]"))?);
                }
                (hint_invocation_span, macro_ordinal, macro_def_site, expansion_depth, locals)
            };

        entries.push(HintSite {
            body,
            block,
            stmt,
            call_site,
            hint_invocation_span,
            macro_ordinal,
            macro_def_site,
            expansion_depth,
            macro_path,
            in_scope_locals,
        });
    }

    let map = MirSpanMap { schema_version, hint_mode, captured_body_spans, entries };
    validate_span_map(&map)?;
    Ok(map)
}

pub(crate) fn check_exact_keys(
    obj: &Map<String, Value>,
    expected: &[&str],
    ctx: &str,
) -> Result<(), HintSiteError> {
    let expected_set: BTreeSet<&str> = expected.iter().copied().collect();
    for key in obj.keys() {
        if !expected_set.contains(key.as_str()) {
            return Err(HintSiteError::InvalidSchema(format!("{ctx}: unexpected field `{key}`")));
        }
    }
    for &key in expected {
        if !obj.contains_key(key) {
            return Err(HintSiteError::InvalidSchema(format!(
                "{ctx}: missing required field `{key}`"
            )));
        }
    }
    Ok(())
}

fn validate_non_empty_trimmed(val: &str, field: &str, ctx: &str) -> Result<(), HintSiteError> {
    if val.is_empty() || val.trim() != val || val.chars().any(char::is_control) {
        return Err(HintSiteError::InvalidSchema(format!(
            "{ctx}.{field} must be a non-empty trimmed string without control characters"
        )));
    }
    Ok(())
}

pub(crate) fn require_non_empty_str(
    obj: &Map<String, Value>,
    field: &str,
    ctx: &str,
) -> Result<String, HintSiteError> {
    let val = obj
        .get(field)
        .and_then(Value::as_str)
        .ok_or_else(|| HintSiteError::InvalidSchema(format!("{ctx}.{field} must be a string")))?;
    validate_non_empty_trimmed(val, field, ctx)?;
    Ok(val.to_owned())
}

pub(crate) fn require_u32(
    obj: &Map<String, Value>,
    field: &str,
    ctx: &str,
) -> Result<u32, HintSiteError> {
    let raw = obj.get(field).and_then(Value::as_u64).ok_or_else(|| {
        HintSiteError::InvalidSchema(format!("{ctx}.{field} must be a non-negative integer"))
    })?;
    u32::try_from(raw)
        .map_err(|_| HintSiteError::InvalidSchema(format!("{ctx}.{field} overflows u32")))
}

fn require_usize(obj: &Map<String, Value>, field: &str, ctx: &str) -> Result<usize, HintSiteError> {
    let raw = obj.get(field).and_then(Value::as_u64).ok_or_else(|| {
        HintSiteError::InvalidSchema(format!("{ctx}.{field} must be a non-negative integer"))
    })?;
    usize::try_from(raw)
        .map_err(|_| HintSiteError::InvalidSchema(format!("{ctx}.{field} overflows usize")))
}

fn validate_macro_path(path: &str, ctx: &str) -> Result<(), HintSiteError> {
    if path.is_empty() || path.chars().any(char::is_whitespace) {
        return Err(HintSiteError::InvalidSchema(format!(
            "{ctx}.macro_path `{path}` is not a valid Rust path"
        )));
    }
    let segments: Vec<&str> = path.split("::").collect();
    for (idx, segment) in segments.iter().enumerate() {
        if segment.is_empty() {
            return Err(HintSiteError::InvalidSchema(format!(
                "{ctx}.macro_path `{path}` contains an empty path segment"
            )));
        }
        let is_leading_crate = idx == 0 && *segment == "crate" && segments.len() > 1;
        let is_exact_ident =
            matches!(syn::parse_str::<syn::Ident>(segment), Ok(ident) if ident == *segment);
        if !is_leading_crate && !is_exact_ident {
            return Err(HintSiteError::InvalidSchema(format!(
                "{ctx}.macro_path `{path}` has invalid path segment `{segment}`"
            )));
        }
    }
    Ok(())
}

/// Deserialize a JSON document into [`Value`], failing closed on duplicate
/// object keys at any nesting depth (unlike `serde_json::from_str::<Value>`,
/// which silently keeps the last key).
pub(crate) fn parse_json_no_duplicate_keys(input: &str) -> Result<Value, String> {
    use serde::de::{self, DeserializeSeed, MapAccess, SeqAccess, Visitor};

    struct StrictValueSeed;

    impl<'de> DeserializeSeed<'de> for StrictValueSeed {
        type Value = Value;

        fn deserialize<D>(self, deserializer: D) -> Result<Value, D::Error>
        where
            D: serde::Deserializer<'de>,
        {
            struct StrictVisitor;

            impl<'de> Visitor<'de> for StrictVisitor {
                type Value = Value;

                fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                    f.write_str("any valid JSON value with unique object keys")
                }

                fn visit_bool<E: de::Error>(self, v: bool) -> Result<Value, E> {
                    Ok(Value::Bool(v))
                }

                fn visit_i64<E: de::Error>(self, v: i64) -> Result<Value, E> {
                    Ok(Value::Number(v.into()))
                }

                fn visit_u64<E: de::Error>(self, v: u64) -> Result<Value, E> {
                    Ok(Value::Number(v.into()))
                }

                fn visit_f64<E: de::Error>(self, v: f64) -> Result<Value, E> {
                    serde_json::Number::from_f64(v)
                        .map(Value::Number)
                        .ok_or_else(|| de::Error::custom("non-finite JSON number"))
                }

                fn visit_str<E: de::Error>(self, v: &str) -> Result<Value, E> {
                    Ok(Value::String(v.to_owned()))
                }

                fn visit_string<E: de::Error>(self, v: String) -> Result<Value, E> {
                    Ok(Value::String(v))
                }

                fn visit_unit<E: de::Error>(self) -> Result<Value, E> {
                    Ok(Value::Null)
                }

                fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Value, A::Error> {
                    let mut out = Vec::new();
                    while let Some(elem) = seq.next_element_seed(StrictValueSeed)? {
                        out.push(elem);
                    }
                    Ok(Value::Array(out))
                }

                fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Value, A::Error> {
                    let mut out = Map::new();
                    while let Some(key) = map.next_key::<String>()? {
                        if out.contains_key(&key) {
                            return Err(de::Error::custom(format!("duplicate JSON key `{key}`")));
                        }
                        let val = map.next_value_seed(StrictValueSeed)?;
                        out.insert(key, val);
                    }
                    Ok(Value::Object(out))
                }
            }

            deserializer.deserialize_any(StrictVisitor)
        }
    }

    let mut de = serde_json::Deserializer::from_str(input);
    let val = StrictValueSeed.deserialize(&mut de).map_err(|e| e.to_string())?;
    de.end().map_err(|e| e.to_string())?;
    Ok(val)
}
