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
//! This module is intentionally syntax-agnostic: it parses only the generic
//! sideband schema (`schema_version`, `hint_mode`, `entries[]` with
//! `{body, block, stmt, call_site: {file, lo, hi, line, col}, macro_path}`)
//! and validates site bindings against captured MIR block layouts without
//! hardcoding any user-facing hint macro names or surface grammar.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};

use serde_json::{Map, Value};

/// Supported `mir_span_map.json` schema version.
pub const MIR_SPAN_MAP_SCHEMA_VERSION: u32 = 1;

/// User-source call site of an elided marker invocation.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct HintCallSite {
    pub file: String,
    pub lo: u32,
    pub hi: u32,
    pub line: u32,
    pub col: u32,
}

/// One elided marker site from `mir_span_map.json`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HintSite {
    pub body: String,
    pub block: usize,
    pub stmt: usize,
    pub call_site: HintCallSite,
    pub macro_path: String,
}

/// Parsed `mir_span_map.json` document.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirSpanMap {
    pub schema_version: u32,
    pub hint_mode: String,
    pub entries: Vec<HintSite>,
}

/// Captured MIR basic-block statement counts for a single body, used to
/// validate that every [`HintSite`] binds to an in-bounds `(block, stmt)`
/// insertion point (`stmt <= block_stmt_counts[block]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BodyBlockLayout {
    pub block_stmt_counts: Vec<usize>,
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

/// Validate all schema, span, and macro-path invariants on a [`MirSpanMap`].
pub fn validate_span_map(map: &MirSpanMap) -> Result<(), HintSiteError> {
    if map.schema_version != MIR_SPAN_MAP_SCHEMA_VERSION {
        return Err(HintSiteError::InvalidSchema(format!(
            "unsupported schema_version {} (expected {MIR_SPAN_MAP_SCHEMA_VERSION})",
            map.schema_version
        )));
    }
    if map.hint_mode != "compact" {
        return Err(HintSiteError::InvalidSchema(format!(
            "unsupported hint_mode `{}` (expected `compact`)",
            map.hint_mode
        )));
    }
    for (idx, site) in map.entries.iter().enumerate() {
        let ctx = format!("entries[{idx}]");
        validate_non_empty_trimmed(&site.body, "body", &ctx)?;
        validate_non_empty_trimmed(&site.macro_path, "macro_path", &ctx)?;
        validate_macro_path(&site.macro_path, &ctx)?;
        let cs_ctx = format!("{ctx}.call_site");
        validate_non_empty_trimmed(&site.call_site.file, "file", &cs_ctx)?;
        if site.call_site.lo > site.call_site.hi {
            return Err(HintSiteError::InvalidSchema(format!(
                "{cs_ctx}: lo ({}) > hi ({})",
                site.call_site.lo, site.call_site.hi
            )));
        }
        if site.call_site.line == 0 || site.call_site.col == 0 {
            return Err(HintSiteError::InvalidSchema(format!(
                "{cs_ctx}: line ({}) and col ({}) must be 1-based",
                site.call_site.line, site.call_site.col
            )));
        }
    }
    Ok(())
}

/// Indexed table of parsed [`HintSite`] entries, grouped by body identity and
/// ordered deterministically by `(block, stmt, call_site, macro_path)`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HintSiteTable {
    sites: Vec<HintSite>,
    by_body: BTreeMap<String, Vec<usize>>,
    by_call_site: BTreeMap<(String, HintCallSite), usize>,
}

impl HintSiteTable {
    /// Parse `mir_span_map.json` and build an indexed [`HintSiteTable`].
    pub fn from_json_str(raw: &str) -> Result<Self, HintSiteError> {
        let map = parse_mir_span_map(raw)?;
        Self::from_span_map(map)
    }

    /// Validate a [`MirSpanMap`] and build an indexed [`HintSiteTable`],
    /// rejecting schema/span violations and duplicate `(body, call_site)` keys.
    pub fn from_span_map(map: MirSpanMap) -> Result<Self, HintSiteError> {
        validate_span_map(&map)?;
        let mut sites = map.entries;
        sites.sort_by(|a, b| {
            (&a.body, a.block, a.stmt, &a.call_site, &a.macro_path).cmp(&(
                &b.body,
                b.block,
                b.stmt,
                &b.call_site,
                &b.macro_path,
            ))
        });

        let mut by_body: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut by_call_site: BTreeMap<(String, HintCallSite), usize> = BTreeMap::new();

        for (idx, site) in sites.iter().enumerate() {
            let key = (site.body.clone(), site.call_site.clone());
            if by_call_site.insert(key, idx).is_some() {
                return Err(HintSiteError::DuplicateCallSite {
                    body: site.body.clone(),
                    call_site: site.call_site.clone(),
                });
            }
            by_body.entry(site.body.clone()).or_default().push(idx);
        }

        Ok(Self { sites, by_body, by_call_site })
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

    /// Look up a hint site by exact `(body, call_site)`.
    pub fn by_call_site(&self, body: &str, call_site: &HintCallSite) -> Option<&HintSite> {
        let key = (body.to_owned(), call_site.clone());
        self.by_call_site.get(&key).map(|&idx| &self.sites[idx])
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

/// Fail-closed parser for `mir_span_map.json`.
pub fn parse_mir_span_map(raw: &str) -> Result<MirSpanMap, HintSiteError> {
    let root = parse_json_no_duplicate_keys(raw).map_err(HintSiteError::InvalidJson)?;
    let obj = root
        .as_object()
        .ok_or_else(|| HintSiteError::InvalidSchema("root must be a JSON object".to_owned()))?;
    check_exact_keys(obj, &["schema_version", "hint_mode", "entries"], "root")?;

    let schema_version = require_u32(obj, "schema_version", "root")?;
    if schema_version != MIR_SPAN_MAP_SCHEMA_VERSION {
        return Err(HintSiteError::InvalidSchema(format!(
            "unsupported schema_version {schema_version} (expected {MIR_SPAN_MAP_SCHEMA_VERSION})"
        )));
    }

    let hint_mode = require_non_empty_str(obj, "hint_mode", "root")?;
    if hint_mode != "compact" {
        return Err(HintSiteError::InvalidSchema(format!(
            "unsupported hint_mode `{hint_mode}` (expected `compact`)"
        )));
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
        check_exact_keys(entry_obj, &["body", "block", "stmt", "call_site", "macro_path"], &ctx)?;
        let body = require_non_empty_str(entry_obj, "body", &ctx)?;
        let block = require_usize(entry_obj, "block", &ctx)?;
        let stmt = require_usize(entry_obj, "stmt", &ctx)?;
        let macro_path = require_non_empty_str(entry_obj, "macro_path", &ctx)?;
        validate_macro_path(&macro_path, &ctx)?;

        let cs_ctx = format!("{ctx}.call_site");
        let cs_obj = entry_obj
            .get("call_site")
            .and_then(Value::as_object)
            .ok_or_else(|| HintSiteError::InvalidSchema(format!("{cs_ctx} must be an object")))?;
        check_exact_keys(cs_obj, &["file", "lo", "hi", "line", "col"], &cs_ctx)?;
        let file = require_non_empty_str(cs_obj, "file", &cs_ctx)?;
        let lo = require_u32(cs_obj, "lo", &cs_ctx)?;
        let hi = require_u32(cs_obj, "hi", &cs_ctx)?;
        if lo > hi {
            return Err(HintSiteError::InvalidSchema(format!("{cs_ctx}: lo ({lo}) > hi ({hi})")));
        }
        let line = require_u32(cs_obj, "line", &cs_ctx)?;
        let col = require_u32(cs_obj, "col", &cs_ctx)?;
        if line == 0 || col == 0 {
            return Err(HintSiteError::InvalidSchema(format!(
                "{cs_ctx}: line ({line}) and col ({col}) must be 1-based"
            )));
        }

        entries.push(HintSite {
            body,
            block,
            stmt,
            call_site: HintCallSite { file, lo, hi, line, col },
            macro_path,
        });
    }

    let map = MirSpanMap { schema_version, hint_mode, entries };
    validate_span_map(&map)?;
    Ok(map)
}

fn check_exact_keys(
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
    if val.is_empty() || val.trim() != val {
        return Err(HintSiteError::InvalidSchema(format!(
            "{ctx}.{field} must be a non-empty trimmed string"
        )));
    }
    Ok(())
}

fn require_non_empty_str(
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

fn require_u32(obj: &Map<String, Value>, field: &str, ctx: &str) -> Result<u32, HintSiteError> {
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
fn parse_json_no_duplicate_keys(input: &str) -> Result<Value, String> {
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
