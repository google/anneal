// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Zero-external-crate, zero-TCB Stage-E elaborator staging tool
//! (`anneal-stage-elab`).
//!
//! Reads canonical NDJSON `3.1.0` `captured.ndjson` streams emitted by Stage L
//! (`Safe` `Defn` constants strictly under `Captured.*`), applies uniform
//! single-TU/phase (`Captured.[<tu>.][<phase>.]*`) or dependency
//! (`Deps.<pkg_key>.Captured.*`) rebasing, computes deterministic iterative
//! Tarjan SCC condensation + Kahn min-heap shard plans, and emits
//! elaborator-staged Lean 4 `module` files (whose elaborated kernel output is
//! cross-checked against `captured.ndjson` by the standalone comparator).
//!
//! Surface-syntax staging fidelity notes:
//! - `DefHints::Abbrev` renders as `abbrev` and `DefHints::Regular(_)` renders
//!   as `def` (Lean recomputes the regular reducibility height from referenced
//!   declarations, and the standalone comparator cross-checks the result);
//!   `opaque` hints fail closed at parse time.
//! - `Expr.letE` renders `nondep: false` as `@(let ...)` and `nondep: true` as
//!   `@(have ...)`.
//! - `Expr.proj` fails closed at parse time because Lean elaborates `.N`
//!   syntax to projection-function applications rather than kernel `Expr.proj`.
//! - Emitted modules set `set_option checkBinderAnnotations false` so valid
//!   kernel `BinderInfo.instImplicit` binders over non-class or polymorphic
//!   domains elaborate cleanly under Lean 4 surface syntax.
//! - `Expr.const` and `Expr.bvar` render with `@` (`@_root_.<name>`, `@__bN`),
//!   and standalone `App`/`Lam`/`LetE` wrap in `@(...)` (disabling implicit
//!   lambdas). Application spines headed by `Lam` bind non-default leading
//!   parameters via explicit named arguments (`(__bN := arg)`) and fail closed
//!   if over-applied or stopped before an implicit binder; non-identifier
//!   `LetE`/non-function spine heads fail closed. Because surface staging runs
//!   without Lean's typing environment, a saturated `Lam`-headed spine whose
//!   unwrapped body happens to have a trailing implicit-Pi type (e.g.
//!   `(fun (x : Nat) => @id.{1}) 0`) cannot be pre-flagged statically and
//!   relies on Lean elaboration rejecting unsolved metavariables/type
//!   mismatches plus the standalone comparator backstop.

#![forbid(unsafe_code)]

use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet, BinaryHeap},
    fmt::Write as _,
};

use anneal_core_verified::{JsonValue, parse_json};

/// Supported NDJSON export format version.
pub const SUPPORTED_EXPORT_FORMAT_VERSION: &str = "3.1.0";

/// Current shard plan schema version.
pub const SHARD_PLAN_SCHEMA_VERSION: u64 = 1;

/// Maximum input file size for CLI reads (64 MiB).
pub const MAX_NDJSON_BYTES: u64 = 64 * 1024 * 1024;

/// Maximum name nesting depth accepted from NDJSON.
pub const MAX_NAME_DEPTH: usize = 512;

/// Maximum expression tree rendering depth to guard against hostile DAGs.
pub const MAX_EXPR_RENDER_DEPTH: usize = 2048;

/// Maximum expanded expression nodes permitted for a single declaration
/// (checked in `O(V)` via memoized DAG accounting before rendering).
pub const MAX_EXPANDED_EXPR_NODES: usize = 250_000;

/// Maximum expanded universe level nodes permitted for any single level DAG
/// record (checked in `O(1)` per record at parse time to block `Max`/`IMax`
/// exponential sharing blowups).
pub const MAX_EXPANDED_LEVEL_NODES: usize = 4_096;

/// Maximum rendered Lean bytes permitted for a single declaration.
pub const MAX_DECL_RENDER_BYTES: usize = 1024 * 1024;

/// Capture phase within a translation unit (`single`, `pre`, or `post`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapturePhase {
    Single,
    Pre,
    Post,
}

impl CapturePhase {
    /// Return the canonical CLI/label string for this capture phase.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Single => "single",
            Self::Pre => "pre",
            Self::Post => "post",
        }
    }

    /// Parse a capture phase name (`single`, `pre`, or `post`).
    ///
    /// # Errors
    ///
    /// Returns an error string if `s` is not `single`, `pre`, or `post`.
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "single" => Ok(Self::Single),
            "pre" => Ok(Self::Pre),
            "post" => Ok(Self::Post),
            other => Err(format!("invalid phase `{other}` (expected single|pre|post)")),
        }
    }
}

/// Rebasing target for `Captured.*` declarations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RebaseTarget {
    /// Subject translation unit and phase (`rho_tu` rebasing).
    Capture { tu: String, phase: CapturePhase },
    /// Verified upstream dependency (`Deps.<pkg_key>.Captured.*`).
    Dependency { pkg_key: String },
}

impl RebaseTarget {
    /// Validate and return the dotted Lean namespace prefix for declarations
    /// (e.g. `Captured`, `Captured.pre`, `Captured.foo.post`, or
    /// `Deps.C_core_0_0_0.Captured`).
    pub fn namespace_prefix(&self) -> Result<String, String> {
        match self {
            Self::Capture { tu, phase } => {
                if !is_valid_lean_ident_segment(tu) {
                    return Err(format!("invalid translation unit identifier `{tu}`"));
                }
                if tu != "main" && (tu == "pre" || tu == "post" || is_reserved_shard_name(tu)) {
                    return Err(format!(
                        "translation unit name `{tu}` is reserved for phases or shard modules"
                    ));
                }
                let mut prefix = String::from("Captured");
                if tu != "main" {
                    prefix.push('.');
                    prefix.push_str(tu);
                }
                if *phase != CapturePhase::Single {
                    prefix.push('.');
                    prefix.push_str(phase.as_str());
                }
                Ok(prefix)
            }
            Self::Dependency { pkg_key } => {
                if !is_valid_pkg_key(pkg_key) {
                    return Err(format!(
                        "invalid dependency pkg_key `{pkg_key}` (expected C_<crate>_<maj>_<min>_<patch>)"
                    ));
                }
                Ok(format!("Deps.{pkg_key}.Captured"))
            }
        }
    }
}

/// Sharding budget configuration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShardConfig {
    pub max_decls_per_shard: usize,
    pub max_expr_nodes_per_shard: usize,
}

impl Default for ShardConfig {
    fn default() -> Self {
        Self { max_decls_per_shard: 20, max_expr_nodes_per_shard: 2_500 }
    }
}

impl ShardConfig {
    pub fn validate(&self) -> Result<(), String> {
        if self.max_decls_per_shard == 0 {
            return Err("max_decls_per_shard must be at least 1".to_owned());
        }
        if self.max_expr_nodes_per_shard == 0 {
            return Err("max_expr_nodes_per_shard must be at least 1".to_owned());
        }
        Ok(())
    }
}

/// Arena-stored hierarchical Lean name entry (`O(1)` per record; avoids
/// deep-cloning parent chains).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NdjsonName {
    Anonymous,
    Str { pre: u64, segment: String, depth: usize },
    Num { pre: u64, num: u64, depth: usize },
}

impl NdjsonName {
    pub const fn depth(&self) -> usize {
        match self {
            Self::Anonymous => 0,
            Self::Str { depth, .. } | Self::Num { depth, .. } => *depth,
        }
    }
}

/// Resolve arena name `idx` into root-to-leaf string components.
fn name_components(names: &BTreeMap<u64, NdjsonName>, idx: u64) -> Result<Vec<String>, String> {
    let mut parts = Vec::new();
    let mut cur = idx;
    let mut steps = 0usize;
    loop {
        let entry = names.get(&cur).ok_or_else(|| format!("unknown name index {cur}"))?;
        match entry {
            NdjsonName::Anonymous => break,
            NdjsonName::Str { pre, segment, .. } => {
                parts.push(segment.clone());
                cur = *pre;
            }
            NdjsonName::Num { pre, num, .. } => {
                parts.push(num.to_string());
                cur = *pre;
            }
        }
        steps += 1;
        if steps > MAX_NAME_DEPTH {
            return Err(format!("name index {idx} exceeds MAX_NAME_DEPTH ({MAX_NAME_DEPTH})"));
        }
    }
    parts.reverse();
    Ok(parts)
}

/// Render arena name `idx` as a dotted identifier string.
fn name_to_dotted(names: &BTreeMap<u64, NdjsonName>, idx: u64) -> Result<String, String> {
    Ok(name_components(names, idx)?.join("."))
}

/// Return whether any component of arena name `idx` is `_private` or `_root_`.
fn name_has_reserved_prefix_component(
    names: &BTreeMap<u64, NdjsonName>,
    idx: u64,
) -> Result<bool, String> {
    let mut cur = idx;
    let mut steps = 0usize;
    loop {
        let entry = names.get(&cur).ok_or_else(|| format!("unknown name index {cur}"))?;
        match entry {
            NdjsonName::Anonymous => return Ok(false),
            NdjsonName::Str { pre, segment, .. } => {
                if segment == "_private" || segment == "_root_" {
                    return Ok(true);
                }
                cur = *pre;
            }
            NdjsonName::Num { pre, .. } => {
                cur = *pre;
            }
        }
        steps += 1;
        if steps > MAX_NAME_DEPTH {
            return Err(format!("name index {idx} exceeds MAX_NAME_DEPTH ({MAX_NAME_DEPTH})"));
        }
    }
}

/// Return the suffix after `Captured.` if arena name `idx` lives strictly
/// beneath `Captured.*`.
fn name_captured_tail(
    names: &BTreeMap<u64, NdjsonName>,
    idx: u64,
) -> Result<Option<String>, String> {
    let parts = name_components(names, idx)?;
    if parts.len() >= 2 && parts[0] == "Captured" {
        Ok(Some(parts[1..].join(".")))
    } else {
        Ok(None)
    }
}

/// Parsed Lean universe level.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NdjsonLevel {
    Zero,
    Succ(u64),
    Max(u64, u64),
    IMax(u64, u64),
    Param(u64),
}

/// Lean binder info preserved on lambda and `forallE` expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

impl BinderInfo {
    fn parse(s: &str, line_no: usize) -> Result<Self, String> {
        match s {
            "default" => Ok(Self::Default),
            "implicit" => Ok(Self::Implicit),
            "strictImplicit" => Ok(Self::StrictImplicit),
            "instImplicit" => Ok(Self::InstImplicit),
            other => Err(format!("line {line_no}: invalid binderInfo `{other}`")),
        }
    }

    const fn delimiters(self) -> (&'static str, &'static str) {
        match self {
            Self::Default => ("(", ")"),
            Self::Implicit => ("{", "}"),
            Self::StrictImplicit => ("⦃", "⦄"),
            Self::InstImplicit => ("[", "]"),
        }
    }
}

/// Reducibility hint parsed from a `captured.ndjson` `def` record.
///
/// `Abbrev` renders as `abbrev`; `Regular(_)` renders as `def` (with Lean's
/// elaborator computing the regular reducibility height, later cross-checked
/// by the standalone comparator). `opaque` hints fail closed at parse time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefHints {
    Abbrev,
    Regular(u64),
}

/// Parsed Lean kernel expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NdjsonExpr {
    BVar(u64),
    Sort(u64),
    Const { name: u64, us: Vec<u64> },
    App { func: u64, arg: u64 },
    Lam { binder_info: BinderInfo, ty: u64, body: u64 },
    ForallE { binder_info: BinderInfo, ty: u64, body: u64 },
    LetE { nondep: bool, ty: u64, value: u64, body: u64 },
    NatLit(String),
    StrLit(String),
}

/// One `Safe` `Defn` declaration from `captured.ndjson`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapturedDefn {
    pub name_idx: u64,
    pub raw_name: String,
    pub hints: DefHints,
    pub level_params: Vec<String>,
    pub ty_expr: u64,
    pub value_expr: u64,
}

/// Validated `captured.ndjson` stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapturedNdjson {
    pub names: BTreeMap<u64, NdjsonName>,
    pub levels: BTreeMap<u64, NdjsonLevel>,
    pub exprs: BTreeMap<u64, NdjsonExpr>,
    pub defns: Vec<CapturedDefn>,
}

/// One shard entry inside [`ShardPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardPlanEntry {
    pub shard_idx: usize,
    pub module_name: String,
    pub decl_names: Vec<String>,
    pub expr_nodes: usize,
    pub callee_shards: Vec<usize>,
    pub has_cycle: bool,
    pub oversized_scc: bool,
}

impl ShardPlanEntry {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert(
            "callee_shards".to_owned(),
            JsonValue::Array(
                self.callee_shards.iter().map(|&s| JsonValue::Int(s as i128)).collect(),
            ),
        );
        m.insert(
            "decl_names".to_owned(),
            JsonValue::Array(self.decl_names.iter().map(|s| JsonValue::Str(s.clone())).collect()),
        );
        m.insert("expr_nodes".to_owned(), JsonValue::Int(self.expr_nodes as i128));
        m.insert("has_cycle".to_owned(), JsonValue::Bool(self.has_cycle));
        m.insert("module_name".to_owned(), JsonValue::Str(self.module_name.clone()));
        m.insert("oversized_scc".to_owned(), JsonValue::Bool(self.oversized_scc));
        m.insert("shard_idx".to_owned(), JsonValue::Int(self.shard_idx as i128));
        JsonValue::Object(m)
    }
}

/// Deterministic Tarjan-SCC shard plan emitted by `anneal-stage-elab`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardPlan {
    pub schema_version: u64,
    pub target_prefix: String,
    pub total_decls: usize,
    pub total_sccs: usize,
    pub total_shards: usize,
    pub shards: Vec<ShardPlanEntry>,
}

impl ShardPlan {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("schema_version".to_owned(), JsonValue::Int(i128::from(self.schema_version)));
        m.insert(
            "shards".to_owned(),
            JsonValue::Array(self.shards.iter().map(ShardPlanEntry::to_json).collect()),
        );
        m.insert("target_prefix".to_owned(), JsonValue::Str(self.target_prefix.clone()));
        m.insert("total_decls".to_owned(), JsonValue::Int(self.total_decls as i128));
        m.insert("total_sccs".to_owned(), JsonValue::Int(self.total_sccs as i128));
        m.insert("total_shards".to_owned(), JsonValue::Int(self.total_shards as i128));
        JsonValue::Object(m)
    }

    pub fn to_canonical_json(&self) -> String {
        self.to_json().to_canonical_json()
    }
}

/// Rendered Lean 4 files and deterministic shard plan produced by
/// [`stage_elaboration`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EmittedStageElab {
    /// Map from relative `.lean` file path (e.g. `Captured.lean` or
    /// `Captured/Shard0.lean`) to file contents.
    pub files: BTreeMap<String, String>,
    /// Deterministic Tarjan-SCC shard plan.
    pub shard_plan: ShardPlan,
}

/// Reserved Lean 4 term/command keywords and Anneal internal prefixes
/// rejected as unescaped identifier components. Level-parser-only keywords
/// (`max`, `imax`) live in [`LEAN_LEVEL_RESERVED_KEYWORDS`] so valid Init
/// constants such as `Nat.max` / `Max.max` remain representable in
/// `Expr.const`.
const LEAN_RESERVED_KEYWORDS: &[&str] = &[
    "_",
    "_private",
    "_root_",
    "abbrev",
    "add_decl_doc",
    "assert_not_exists",
    "assert_not_imported",
    "attribute",
    "axiom",
    "binder_predicate",
    "break",
    "builtin_initialize",
    "by",
    "calc",
    "catch",
    "class",
    "coinductive",
    "coinductive_fixpoint",
    "continue",
    "dbg_trace",
    "declare_syntax_cat",
    "decreasing_by",
    "def",
    "deprecated_module",
    "deprecated_syntax",
    "deriving",
    "do",
    "docs_to_verso",
    "elab",
    "elab_rules",
    "else",
    "end",
    "eval",
    "example",
    "exists",
    "export",
    "extends",
    "finally",
    "for",
    "forall",
    "from",
    "fun",
    "generalizing",
    "grind_pattern",
    "have",
    "haveI",
    "hiding",
    "idbg",
    "if",
    "import",
    "in",
    "include",
    "inductive",
    "inductive_fixpoint",
    "inferInstanceAs",
    "infix",
    "infixl",
    "infixr",
    "init_grind_norm",
    "init_quot",
    "initialize",
    "instance",
    "leading_parser",
    "lemma",
    "let",
    "letI",
    "let_delayed",
    "let_expr",
    "let_fun",
    "let_tmp",
    "local",
    "logNamedError",
    "logNamedErrorAt",
    "logNamedWarning",
    "logNamedWarningAt",
    "macro",
    "macro_rules",
    "match",
    "match_expr",
    "meta",
    "module",
    "monotonicity_by",
    "mut",
    "mutual",
    "namespace",
    "nat_lit",
    "no_index",
    "nofun",
    "nomatch",
    "noncomputable",
    "nonrec",
    "notation",
    "omit",
    "opaque",
    "open",
    "partial",
    "partial_fixpoint",
    "postfix",
    "prefix",
    "prelude",
    "private",
    "Prop",
    "protected",
    "public",
    "recall",
    "recommended_spelling",
    "register_error_explanation",
    "register_tactic_tag",
    "renaming",
    "repeat",
    "return",
    "run_cmd",
    "scoped",
    "section",
    "set_option",
    "show",
    "show_term_elab",
    "sorry",
    "Sort",
    "StateRefT",
    "structure",
    "suffices",
    "syntax",
    "tactic_alt",
    "tactic_extension",
    "tactic_name",
    "tactic_tag",
    "termination_by",
    "then",
    "theorem",
    "throwNamedError",
    "throwNamedErrorAt",
    "trailing_parser",
    "try",
    "Type",
    "universe",
    "unless",
    "unlock_limits",
    "unsafe",
    "until",
    "using",
    "variable",
    "where",
    "while",
    "with",
    "with_weak_namespace",
];

/// Level-expression keywords rejected as bare universe parameter names in
/// `def.levelParams` and `Level.param`.
const LEAN_LEVEL_RESERVED_KEYWORDS: &[&str] = &["imax", "max"];

fn is_reserved_shard_name(s: &str) -> bool {
    s.strip_prefix("Shard")
        .is_some_and(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()))
}

fn is_valid_ascii_lean_segment(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_') {
        return false;
    }
    if matches!(s, "_" | "_private" | "_root_") {
        return false;
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn is_valid_lean_ident_segment(s: &str) -> bool {
    is_valid_ascii_lean_segment(s) && !LEAN_RESERVED_KEYWORDS.contains(&s)
}

fn is_valid_lean_level_param(s: &str) -> bool {
    is_valid_lean_ident_segment(s) && !LEAN_LEVEL_RESERVED_KEYWORDS.contains(&s)
}

fn validate_nat_lit(digits: &str, ctx: &str) -> Result<(), String> {
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("{ctx}: non-decimal natVal `{digits}`"));
    }
    if digits.len() > 1 && digits.starts_with('0') {
        return Err(format!("{ctx}: leading zeros forbidden in natVal `{digits}`"));
    }
    Ok(())
}

/// Validate a flat captured declaration name (`Captured.<ident>`, disallowing
/// nested dots, reserved phase/shard tails, and invalid identifier segments).
fn validate_captured_decl_name(raw_name: &str, ctx: &str) -> Result<(), String> {
    let Some(tail) = raw_name.strip_prefix("Captured.") else {
        return Err(format!(
            "{ctx}: declaration `{raw_name}` must live strictly under `Captured.*`"
        ));
    };
    if tail.contains('.') {
        return Err(format!(
            "{ctx}: captured declaration `{raw_name}` must be a flat `Captured.<ident>` leaf to prevent rebasing collisions"
        ));
    }
    if !is_valid_lean_ident_segment(tail) {
        return Err(format!(
            "{ctx}: captured declaration `{raw_name}` contains invalid or reserved identifier segment `{tail:?}`"
        ));
    }
    if tail == "pre" || tail == "post" || is_reserved_shard_name(tail) {
        return Err(format!(
            "{ctx}: captured declaration tail `{tail}` is reserved for phases or shards"
        ));
    }
    Ok(())
}

/// Validate every component of an arena Lean name before it can be emitted
/// into `.lean` source: rejects anonymous names, numeric (`Name.num`)
/// components, `_`/`_private`/`_root_`, control characters, guillemets, and
/// non-identifier characters.
///
/// When `allow_qualified_keywords` is true (for `Expr.const` emitted under
/// `@_root_.`), qualified components (`pre != Anonymous`, e.g.
/// `Trusted.MirAst.Mutability.mut`, `Trusted.MirAst.Place.local`, `Nat.max`)
/// may be Lean keywords because Lean's lexer parses `_root_.a.b` as a single
/// hierarchical identifier token; unqualified roots (`pre == Anonymous`) still
/// reject [`LEAN_RESERVED_KEYWORDS`].
fn validate_rendered_name(
    names: &BTreeMap<u64, NdjsonName>,
    idx: u64,
    ctx: &str,
    allow_qualified_keywords: bool,
) -> Result<(), String> {
    let first = names.get(&idx).ok_or_else(|| format!("{ctx}: unknown name index {idx}"))?;
    if matches!(first, NdjsonName::Anonymous) {
        return Err(format!("{ctx}: anonymous name is forbidden in rendered Lean source"));
    }
    let mut cur = idx;
    let mut steps = 0usize;
    loop {
        let entry = names.get(&cur).ok_or_else(|| format!("{ctx}: unknown name index {cur}"))?;
        match entry {
            NdjsonName::Anonymous => break,
            NdjsonName::Num { num, .. } => {
                return Err(format!(
                    "{ctx}: numeric Name.num component `{num}` is unsupported in rendered Lean source"
                ));
            }
            NdjsonName::Str { pre, segment, .. } => {
                let is_root = matches!(names.get(pre), Some(NdjsonName::Anonymous));
                let ok = if allow_qualified_keywords && !is_root {
                    is_valid_ascii_lean_segment(segment)
                } else {
                    is_valid_lean_ident_segment(segment)
                };
                if !ok {
                    return Err(format!(
                        "{ctx}: invalid or reserved Lean identifier component `{segment:?}`"
                    ));
                }
                cur = *pre;
            }
        }
        steps += 1;
        if steps > MAX_NAME_DEPTH {
            return Err(format!("{ctx}: name depth exceeds {MAX_NAME_DEPTH}"));
        }
    }
    Ok(())
}

fn is_valid_pkg_key(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("C_") else {
        return false;
    };
    !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn check_keys(
    obj: &BTreeMap<String, JsonValue>,
    allowed: &[&str],
    line_no: usize,
    ctx: &str,
) -> Result<(), String> {
    for k in obj.keys() {
        if !allowed.contains(&k.as_str()) {
            return Err(format!("line {line_no}: unexpected key `{k}` in {ctx}"));
        }
    }
    Ok(())
}

fn req_obj<'a>(
    v: &'a JsonValue,
    line_no: usize,
    ctx: &str,
) -> Result<&'a BTreeMap<String, JsonValue>, String> {
    v.as_object().ok_or_else(|| format!("line {line_no}: expected JSON object for {ctx}"))
}

fn req_u64(
    obj: &BTreeMap<String, JsonValue>,
    key: &str,
    line_no: usize,
    ctx: &str,
) -> Result<u64, String> {
    obj.get(key)
        .and_then(JsonValue::as_u64)
        .ok_or_else(|| format!("line {line_no}: missing/invalid u64 `{key}` in {ctx}"))
}

fn req_str<'a>(
    obj: &'a BTreeMap<String, JsonValue>,
    key: &str,
    line_no: usize,
    ctx: &str,
) -> Result<&'a str, String> {
    obj.get(key)
        .and_then(JsonValue::as_str)
        .ok_or_else(|| format!("line {line_no}: missing/invalid string `{key}` in {ctx}"))
}

fn req_arr<'a>(
    obj: &'a BTreeMap<String, JsonValue>,
    key: &str,
    line_no: usize,
    ctx: &str,
) -> Result<&'a [JsonValue], String> {
    obj.get(key)
        .and_then(JsonValue::as_array)
        .ok_or_else(|| format!("line {line_no}: missing/invalid array `{key}` in {ctx}"))
}

/// Parse and validate a canonical `captured.ndjson` (`3.1.0`) stream.
///
/// Enforces:
/// - LF-only newlines and byte-exact canonical JSON per line
///   (`parse_json(line).to_canonical_json() == line`).
/// - Line 1 `meta` header with `format.version == "3.1.0"`.
/// - Strictly monotonic duplicate-free `in`/`il`/`ie` table indices.
/// - Only `Safe` `def` declarations strictly beneath `Captured.*` with zero
///   `_private`/`_root_` components and zero `axiom`/`thm`/`opaque`/
///   `quot`/`inductive` records.
pub fn parse_captured_ndjson(input: &str) -> Result<CapturedNdjson, String> {
    if input.contains('\r') {
        return Err("captured.ndjson must use LF-only line endings".to_owned());
    }
    let mut names: BTreeMap<u64, NdjsonName> = BTreeMap::new();
    names.insert(0, NdjsonName::Anonymous);
    let mut validated_names: BTreeSet<u64> = BTreeSet::new();
    let mut validated_const_names: BTreeSet<u64> = BTreeSet::new();
    let mut levels: BTreeMap<u64, NdjsonLevel> = BTreeMap::new();
    levels.insert(0, NdjsonLevel::Zero);
    let mut level_expanded_nodes: BTreeMap<u64, usize> = BTreeMap::new();
    level_expanded_nodes.insert(0, 1);
    let mut exprs: BTreeMap<u64, NdjsonExpr> = BTreeMap::new();
    let mut expr_aliases: BTreeMap<u64, u64> = BTreeMap::new();
    let mut defns: Vec<CapturedDefn> = Vec::new();
    let mut seen_decl_names: BTreeSet<String> = BTreeSet::new();

    let mut lines = input.split('\n').enumerate().peekable();
    let mut saw_meta = false;
    let mut next_name_idx: u64 = 1;
    let mut next_level_idx: u64 = 1;
    let mut next_expr_idx: u64 = 0;

    while let Some((idx0, line)) = lines.next() {
        let line_no = idx0 + 1;
        if line.is_empty() {
            if lines.peek().is_none() {
                break;
            }
            return Err(format!("line {line_no}: blank line inside captured.ndjson"));
        }
        let val = parse_json(line).map_err(|e| format!("line {line_no}: invalid JSON: {e}"))?;
        if val.to_canonical_json() != line {
            return Err(format!(
                "line {line_no}: non-canonical NDJSON line (must equal serialize_canonical(parse(line)))"
            ));
        }
        let obj = req_obj(&val, line_no, "record")?;

        if !saw_meta {
            check_keys(obj, &["meta"], line_no, "meta header")?;
            let meta = obj
                .get("meta")
                .ok_or_else(|| format!("line {line_no}: first line must be `meta` record"))?;
            let meta_obj = req_obj(meta, line_no, "meta")?;
            let fmt = meta_obj
                .get("format")
                .ok_or_else(|| format!("line {line_no}: meta missing `format`"))?;
            let fmt_obj = req_obj(fmt, line_no, "meta.format")?;
            let ver = req_str(fmt_obj, "version", line_no, "meta.format")?;
            if ver != SUPPORTED_EXPORT_FORMAT_VERSION {
                return Err(format!(
                    "line {line_no}: unsupported NDJSON format version `{ver}` (expected {SUPPORTED_EXPORT_FORMAT_VERSION})"
                ));
            }
            saw_meta = true;
            continue;
        }

        if let Some(in_val) = obj.get("in") {
            if obj.len() != 2 {
                return Err(format!("line {line_no}: name record must have exactly 2 keys"));
            }
            let n_idx =
                in_val.as_u64().ok_or_else(|| format!("line {line_no}: invalid `in` index"))?;
            if n_idx != next_name_idx {
                return Err(format!(
                    "line {line_no}: non-contiguous `in` index {n_idx} (expected {next_name_idx})"
                ));
            }
            let name = if let Some(sv) = obj.get("str") {
                let d = req_obj(sv, line_no, "Name.str")?;
                check_keys(d, &["pre", "str"], line_no, "Name.str")?;
                let pre_idx = req_u64(d, "pre", line_no, "Name.str")?;
                let pre_depth = names
                    .get(&pre_idx)
                    .ok_or_else(|| format!("line {line_no}: unknown name pre {pre_idx}"))?
                    .depth();
                let depth = pre_depth + 1;
                if depth > MAX_NAME_DEPTH {
                    return Err(format!("line {line_no}: name depth exceeds {MAX_NAME_DEPTH}"));
                }
                let segment = req_str(d, "str", line_no, "Name.str")?.to_owned();
                NdjsonName::Str { pre: pre_idx, segment, depth }
            } else if let Some(nv) = obj.get("num") {
                let d = req_obj(nv, line_no, "Name.num")?;
                check_keys(d, &["i", "pre"], line_no, "Name.num")?;
                let pre_idx = req_u64(d, "pre", line_no, "Name.num")?;
                let pre_depth = names
                    .get(&pre_idx)
                    .ok_or_else(|| format!("line {line_no}: unknown name pre {pre_idx}"))?
                    .depth();
                let depth = pre_depth + 1;
                if depth > MAX_NAME_DEPTH {
                    return Err(format!("line {line_no}: name depth exceeds {MAX_NAME_DEPTH}"));
                }
                let num = req_u64(d, "i", line_no, "Name.num")?;
                NdjsonName::Num { pre: pre_idx, num, depth }
            } else {
                return Err(format!("line {line_no}: unknown name variant"));
            };
            names.insert(n_idx, name);
            next_name_idx =
                next_name_idx.checked_add(1).ok_or_else(|| "name index overflow".to_owned())?;
            continue;
        }

        if let Some(il_val) = obj.get("il") {
            if obj.len() != 2 {
                return Err(format!("line {line_no}: level record must have exactly 2 keys"));
            }
            let l_idx =
                il_val.as_u64().ok_or_else(|| format!("line {line_no}: invalid `il` index"))?;
            if l_idx != next_level_idx {
                return Err(format!(
                    "line {line_no}: non-contiguous `il` index {l_idx} (expected {next_level_idx})"
                ));
            }
            let (lvl, lvl_nodes) = if let Some(v) = obj.get("succ") {
                let inner =
                    v.as_u64().ok_or_else(|| format!("line {line_no}: invalid Level.succ"))?;
                let Some(&inner_sz) = level_expanded_nodes.get(&inner) else {
                    return Err(format!("line {line_no}: unknown level {inner}"));
                };
                (NdjsonLevel::Succ(inner), 1usize.saturating_add(inner_sz))
            } else if let Some(v) = obj.get("max") {
                let pair = parse_level_pair(v, &levels, line_no, "Level.max")?;
                let sz = 1usize
                    .saturating_add(level_expanded_nodes[&pair.0])
                    .saturating_add(level_expanded_nodes[&pair.1]);
                (NdjsonLevel::Max(pair.0, pair.1), sz)
            } else if let Some(v) = obj.get("imax") {
                let pair = parse_level_pair(v, &levels, line_no, "Level.imax")?;
                let sz = 1usize
                    .saturating_add(level_expanded_nodes[&pair.0])
                    .saturating_add(level_expanded_nodes[&pair.1]);
                (NdjsonLevel::IMax(pair.0, pair.1), sz)
            } else if let Some(v) = obj.get("param") {
                let n = v.as_u64().ok_or_else(|| format!("line {line_no}: invalid Level.param"))?;
                let lp_entry = names
                    .get(&n)
                    .ok_or_else(|| format!("line {line_no}: unknown name {n} in Level.param"))?;
                if !validated_names.contains(&n) {
                    validate_rendered_name(
                        &names,
                        n,
                        &format!("line {line_no}: Level.param"),
                        false,
                    )?;
                    validated_names.insert(n);
                }
                if lp_entry.depth() != 1 {
                    return Err(format!(
                        "line {line_no}: Level.param `{}` must be a single identifier",
                        name_to_dotted(&names, n)?
                    ));
                }
                let lp_name = name_to_dotted(&names, n)?;
                if !is_valid_lean_level_param(&lp_name) {
                    return Err(format!(
                        "line {line_no}: invalid or reserved Level.param `{lp_name}`"
                    ));
                }
                (NdjsonLevel::Param(n), 1)
            } else {
                return Err(format!("line {line_no}: unknown level variant"));
            };
            if lvl_nodes > MAX_EXPANDED_LEVEL_NODES {
                return Err(format!(
                    "line {line_no}: expanded universe level size ({lvl_nodes} nodes) exceeds MAX_EXPANDED_LEVEL_NODES ({MAX_EXPANDED_LEVEL_NODES})"
                ));
            }
            levels.insert(l_idx, lvl);
            level_expanded_nodes.insert(l_idx, lvl_nodes);
            next_level_idx =
                next_level_idx.checked_add(1).ok_or_else(|| "level index overflow".to_owned())?;
            continue;
        }

        if let Some(ie_val) = obj.get("ie") {
            if obj.len() != 2 {
                return Err(format!("line {line_no}: expr record must have exactly 2 keys"));
            }
            let e_idx =
                ie_val.as_u64().ok_or_else(|| format!("line {line_no}: invalid `ie` index"))?;
            if e_idx != next_expr_idx {
                return Err(format!(
                    "line {line_no}: non-contiguous `ie` index {e_idx} (expected {next_expr_idx})"
                ));
            }
            if let Some(v) = obj.get("mdata") {
                let d = req_obj(v, line_no, "Expr.mdata")?;
                check_keys(d, &["data", "expr"], line_no, "Expr.mdata")?;
                let inner = resolve_expr_idx(
                    req_u64(d, "expr", line_no, "Expr.mdata")?,
                    &exprs,
                    &expr_aliases,
                    line_no,
                )?;
                let data_obj = req_obj(
                    d.get("data").ok_or_else(|| format!("line {line_no}: mdata missing data"))?,
                    line_no,
                    "Expr.mdata.data",
                )?;
                for mv in data_obj.values() {
                    if mv.as_str().is_none() {
                        return Err(format!("line {line_no}: non-string value in Expr.mdata.data"));
                    }
                }
                expr_aliases.insert(e_idx, inner);
            } else {
                let expr = parse_expr(
                    obj,
                    &names,
                    &mut validated_const_names,
                    &levels,
                    &exprs,
                    &expr_aliases,
                    line_no,
                )?;
                exprs.insert(e_idx, expr);
            }
            next_expr_idx =
                next_expr_idx.checked_add(1).ok_or_else(|| "expr index overflow".to_owned())?;
            continue;
        }

        if obj.len() != 1 {
            return Err(format!("line {line_no}: unexpected top-level keys in declaration"));
        }
        let Some(def_val) = obj.get("def") else {
            let kind = obj.keys().next().map(String::as_str).unwrap_or("<empty>");
            return Err(format!(
                "line {line_no}: captured.ndjson admits only `def` declarations, got `{kind}`"
            ));
        };
        let d = req_obj(def_val, line_no, "def")?;
        check_keys(
            d,
            &["all", "hints", "levelParams", "name", "safety", "type", "value"],
            line_no,
            "def",
        )?;
        let safety = req_str(d, "safety", line_no, "def")?;
        if safety != "safe" {
            return Err(format!(
                "line {line_no}: captured.ndjson rejects non-safe definition (`{safety}`)"
            ));
        }
        let hints = parse_hints(d.get("hints"), line_no)?;
        let name_idx = req_u64(d, "name", line_no, "def")?;
        if !names.contains_key(&name_idx) {
            return Err(format!("line {line_no}: unknown def name index {name_idx}"));
        }
        if name_has_reserved_prefix_component(&names, name_idx)? {
            return Err(format!(
                "line {line_no}: `_private` and `_root_` names are forbidden in captured.ndjson"
            ));
        }
        if !validated_names.contains(&name_idx) {
            validate_rendered_name(&names, name_idx, &format!("line {line_no}: def.name"), false)?;
            validated_names.insert(name_idx);
        }
        let raw_name = name_to_dotted(&names, name_idx)?;
        if let Some(tail) = name_captured_tail(&names, name_idx)? {
            let _ = tail;
            validate_captured_decl_name(&raw_name, &format!("line {line_no}"))?;
        } else {
            return Err(format!(
                "line {line_no}: declaration `{raw_name}` must live strictly under `Captured.*`"
            ));
        }
        if !seen_decl_names.insert(raw_name.clone()) {
            return Err(format!("line {line_no}: duplicate declaration `{raw_name}`"));
        }

        let all_arr = req_arr(d, "all", line_no, "def")?;
        if all_arr.len() != 1 || all_arr[0].as_u64() != Some(name_idx) {
            return Err(format!(
                "line {line_no}: captured def `{raw_name}` must have singleton `all: [name]`"
            ));
        }

        let lp_arr = req_arr(d, "levelParams", line_no, "def")?;
        let mut level_params = Vec::with_capacity(lp_arr.len());
        let mut seen_level_params = BTreeSet::new();
        for lp in lp_arr {
            let lp_idx =
                lp.as_u64().ok_or_else(|| format!("line {line_no}: invalid levelParam index"))?;
            let lp_entry = names
                .get(&lp_idx)
                .ok_or_else(|| format!("line {line_no}: unknown levelParam name {lp_idx}"))?;
            if !validated_names.contains(&lp_idx) {
                validate_rendered_name(
                    &names,
                    lp_idx,
                    &format!("line {line_no}: def.levelParams"),
                    false,
                )?;
                validated_names.insert(lp_idx);
            }
            if lp_entry.depth() != 1 {
                return Err(format!(
                    "line {line_no}: def.levelParams `{}` must be a single identifier",
                    name_to_dotted(&names, lp_idx)?
                ));
            }
            let lp_name = name_to_dotted(&names, lp_idx)?;
            if !is_valid_lean_level_param(&lp_name) {
                return Err(format!(
                    "line {line_no}: invalid or reserved def.levelParams `{lp_name}`"
                ));
            }
            if !seen_level_params.insert(lp_name.clone()) {
                return Err(format!("line {line_no}: duplicate def.levelParams entry `{lp_name}`"));
            }
            level_params.push(lp_name);
        }

        let ty_expr =
            resolve_expr_idx(req_u64(d, "type", line_no, "def")?, &exprs, &expr_aliases, line_no)?;
        let value_expr =
            resolve_expr_idx(req_u64(d, "value", line_no, "def")?, &exprs, &expr_aliases, line_no)?;
        defns.push(CapturedDefn { name_idx, raw_name, hints, level_params, ty_expr, value_expr });
    }

    if !saw_meta {
        return Err("captured.ndjson is empty (missing `meta` header)".to_owned());
    }
    if defns.is_empty() {
        return Err("captured.ndjson contains zero `Captured.*` declarations".to_owned());
    }
    Ok(CapturedNdjson { names, levels, exprs, defns })
}

fn parse_hints(v: Option<&JsonValue>, line_no: usize) -> Result<DefHints, String> {
    let Some(val) = v else {
        return Err(format!("line {line_no}: def missing `hints`"));
    };
    match val {
        JsonValue::Str(s) if s == "abbrev" => Ok(DefHints::Abbrev),
        JsonValue::Str(s) if s == "opaque" => Err(format!(
            "line {line_no}: opaque reducibility hints cannot be faithfully reproduced by surface `def`"
        )),
        JsonValue::Object(m) if m.len() == 1 => {
            if let Some(h) = m.get("regular").and_then(JsonValue::as_u64) {
                Ok(DefHints::Regular(h))
            } else {
                Err(format!("line {line_no}: invalid def `hints`"))
            }
        }
        _ => Err(format!("line {line_no}: invalid def `hints`")),
    }
}

fn parse_level_pair(
    v: &JsonValue,
    levels: &BTreeMap<u64, NdjsonLevel>,
    line_no: usize,
    ctx: &str,
) -> Result<(u64, u64), String> {
    let arr = v.as_array().ok_or_else(|| format!("line {line_no}: invalid {ctx} array"))?;
    if arr.len() != 2 {
        return Err(format!("line {line_no}: {ctx} requires 2 elements"));
    }
    let a = arr[0].as_u64().ok_or_else(|| format!("line {line_no}: invalid {ctx}[0]"))?;
    let b = arr[1].as_u64().ok_or_else(|| format!("line {line_no}: invalid {ctx}[1]"))?;
    if !levels.contains_key(&a) || !levels.contains_key(&b) {
        return Err(format!("line {line_no}: unknown level index in {ctx}"));
    }
    Ok((a, b))
}

fn resolve_expr_idx(
    idx: u64,
    exprs: &BTreeMap<u64, NdjsonExpr>,
    aliases: &BTreeMap<u64, u64>,
    line_no: usize,
) -> Result<u64, String> {
    let resolved = aliases.get(&idx).copied().unwrap_or(idx);
    if exprs.contains_key(&resolved) {
        Ok(resolved)
    } else {
        Err(format!("line {line_no}: unknown expr index {idx}"))
    }
}

fn parse_expr(
    obj: &BTreeMap<String, JsonValue>,
    names: &BTreeMap<u64, NdjsonName>,
    validated_const_names: &mut BTreeSet<u64>,
    levels: &BTreeMap<u64, NdjsonLevel>,
    exprs: &BTreeMap<u64, NdjsonExpr>,
    aliases: &BTreeMap<u64, u64>,
    line_no: usize,
) -> Result<NdjsonExpr, String> {
    if let Some(v) = obj.get("bvar") {
        let db = v.as_u64().ok_or_else(|| format!("line {line_no}: invalid Expr.bvar"))?;
        Ok(NdjsonExpr::BVar(db))
    } else if let Some(v) = obj.get("sort") {
        let u = v.as_u64().ok_or_else(|| format!("line {line_no}: invalid Expr.sort"))?;
        if !levels.contains_key(&u) {
            return Err(format!("line {line_no}: unknown level {u} in Expr.sort"));
        }
        Ok(NdjsonExpr::Sort(u))
    } else if let Some(v) = obj.get("const") {
        let d = req_obj(v, line_no, "Expr.const")?;
        check_keys(d, &["name", "us"], line_no, "Expr.const")?;
        let name = req_u64(d, "name", line_no, "Expr.const")?;
        if !names.contains_key(&name) {
            return Err(format!("line {line_no}: unknown name {name} in Expr.const"));
        }
        if !validated_const_names.contains(&name) {
            validate_rendered_name(names, name, &format!("line {line_no}: Expr.const"), true)?;
            validated_const_names.insert(name);
        }
        let us_arr = req_arr(d, "us", line_no, "Expr.const")?;
        let mut us = Vec::with_capacity(us_arr.len());
        for u in us_arr {
            let uidx =
                u.as_u64().ok_or_else(|| format!("line {line_no}: invalid level in Expr.const"))?;
            if !levels.contains_key(&uidx) {
                return Err(format!("line {line_no}: unknown level {uidx} in Expr.const"));
            }
            us.push(uidx);
        }
        Ok(NdjsonExpr::Const { name, us })
    } else if let Some(v) = obj.get("app") {
        let d = req_obj(v, line_no, "Expr.app")?;
        check_keys(d, &["arg", "fn"], line_no, "Expr.app")?;
        let func =
            resolve_expr_idx(req_u64(d, "fn", line_no, "Expr.app")?, exprs, aliases, line_no)?;
        let arg =
            resolve_expr_idx(req_u64(d, "arg", line_no, "Expr.app")?, exprs, aliases, line_no)?;
        Ok(NdjsonExpr::App { func, arg })
    } else if let Some(v) = obj.get("lam") {
        let d = req_obj(v, line_no, "Expr.lam")?;
        check_keys(d, &["binderInfo", "body", "name", "type"], line_no, "Expr.lam")?;
        let binder_info =
            BinderInfo::parse(req_str(d, "binderInfo", line_no, "Expr.lam")?, line_no)?;
        let n = req_u64(d, "name", line_no, "Expr.lam")?;
        if !names.contains_key(&n) {
            return Err(format!("line {line_no}: unknown binder name {n} in Expr.lam"));
        }
        let ty =
            resolve_expr_idx(req_u64(d, "type", line_no, "Expr.lam")?, exprs, aliases, line_no)?;
        let body =
            resolve_expr_idx(req_u64(d, "body", line_no, "Expr.lam")?, exprs, aliases, line_no)?;
        Ok(NdjsonExpr::Lam { binder_info, ty, body })
    } else if let Some(v) = obj.get("forallE") {
        let d = req_obj(v, line_no, "Expr.forallE")?;
        check_keys(d, &["binderInfo", "body", "name", "type"], line_no, "Expr.forallE")?;
        let binder_info =
            BinderInfo::parse(req_str(d, "binderInfo", line_no, "Expr.forallE")?, line_no)?;
        let n = req_u64(d, "name", line_no, "Expr.forallE")?;
        if !names.contains_key(&n) {
            return Err(format!("line {line_no}: unknown binder name {n} in Expr.forallE"));
        }
        let ty = resolve_expr_idx(
            req_u64(d, "type", line_no, "Expr.forallE")?,
            exprs,
            aliases,
            line_no,
        )?;
        let body = resolve_expr_idx(
            req_u64(d, "body", line_no, "Expr.forallE")?,
            exprs,
            aliases,
            line_no,
        )?;
        Ok(NdjsonExpr::ForallE { binder_info, ty, body })
    } else if let Some(v) = obj.get("letE") {
        let d = req_obj(v, line_no, "Expr.letE")?;
        check_keys(d, &["body", "name", "nondep", "type", "value"], line_no, "Expr.letE")?;
        let n = req_u64(d, "name", line_no, "Expr.letE")?;
        if !names.contains_key(&n) {
            return Err(format!("line {line_no}: unknown name {n} in Expr.letE"));
        }
        let Some(nondep) = d.get("nondep").and_then(JsonValue::as_bool) else {
            return Err(format!("line {line_no}: invalid nondep in Expr.letE"));
        };
        let ty =
            resolve_expr_idx(req_u64(d, "type", line_no, "Expr.letE")?, exprs, aliases, line_no)?;
        let value =
            resolve_expr_idx(req_u64(d, "value", line_no, "Expr.letE")?, exprs, aliases, line_no)?;
        let body =
            resolve_expr_idx(req_u64(d, "body", line_no, "Expr.letE")?, exprs, aliases, line_no)?;
        Ok(NdjsonExpr::LetE { nondep, ty, value, body })
    } else if obj.contains_key("proj") {
        Err(format!(
            "line {line_no}: Expr.proj is not supported by surface-syntax staging \
             (Lean elaborates `.N` projections to projection-function applications rather than kernel Expr.proj)"
        ))
    } else if let Some(v) = obj.get("natVal") {
        let s = v.as_str().ok_or_else(|| format!("line {line_no}: invalid Expr.natVal"))?;
        validate_nat_lit(s, &format!("line {line_no}"))?;
        Ok(NdjsonExpr::NatLit(s.to_owned()))
    } else if let Some(v) = obj.get("strVal") {
        let s = v.as_str().ok_or_else(|| format!("line {line_no}: invalid Expr.strVal"))?;
        Ok(NdjsonExpr::StrLit(s.to_owned()))
    } else {
        Err(format!("line {line_no}: unknown expr record variant"))
    }
}

/// Collect all `Level.param` identifiers reachable from a universe level DAG.
fn collect_level_params(
    ndjson: &CapturedNdjson,
    root_lvl: u64,
    visited: &mut BTreeSet<u64>,
    out_params: &mut BTreeSet<String>,
) -> Result<(), String> {
    let mut stack = vec![root_lvl];
    while let Some(lid) = stack.pop() {
        if !visited.insert(lid) {
            continue;
        }
        let Some(lvl) = ndjson.levels.get(&lid) else {
            return Err(format!("missing level {lid} during universe parameter check"));
        };
        match lvl {
            NdjsonLevel::Zero => {}
            NdjsonLevel::Succ(inner) => stack.push(*inner),
            NdjsonLevel::Max(a, b) | NdjsonLevel::IMax(a, b) => {
                stack.push(*a);
                stack.push(*b);
            }
            NdjsonLevel::Param(name_idx) => {
                out_params.insert(name_to_dotted(&ndjson.names, *name_idx)?);
            }
        }
    }
    Ok(())
}

/// Collect referenced constant names, referenced `Level.param` names, and
/// memoized expanded expression node count reachable from `roots`. Fails closed
/// in `O(V)` if shared-subterm expansion would exceed
/// [`MAX_EXPANDED_EXPR_NODES`].
fn collect_expr_refs_and_size(
    ndjson: &CapturedNdjson,
    roots: &[u64],
) -> Result<(BTreeSet<String>, BTreeSet<String>, usize), String> {
    let mut const_refs = BTreeSet::new();
    let mut level_param_refs = BTreeSet::new();
    let mut visited_levels = BTreeSet::new();
    let mut memo: BTreeMap<u64, usize> = BTreeMap::new();
    let mut total_expanded: usize = 0;

    for &root in roots {
        let mut stack: Vec<(u64, bool)> = vec![(root, false)];
        let mut active = BTreeSet::new();
        while let Some((eid, expanded)) = stack.pop() {
            if memo.contains_key(&eid) {
                continue;
            }
            let Some(expr) = ndjson.exprs.get(&eid) else {
                return Err(format!("missing expr {eid} during DAG size accounting"));
            };
            if !expanded {
                if !active.insert(eid) {
                    return Err(format!("cyclic expression graph at expr {eid}"));
                }
                stack.push((eid, true));
                match expr {
                    NdjsonExpr::BVar(_) | NdjsonExpr::NatLit(_) | NdjsonExpr::StrLit(_) => {}
                    NdjsonExpr::Sort(lvl_idx) => {
                        collect_level_params(
                            ndjson,
                            *lvl_idx,
                            &mut visited_levels,
                            &mut level_param_refs,
                        )?;
                    }
                    NdjsonExpr::Const { name, us } => {
                        const_refs.insert(name_to_dotted(&ndjson.names, *name)?);
                        for &u in us {
                            collect_level_params(
                                ndjson,
                                u,
                                &mut visited_levels,
                                &mut level_param_refs,
                            )?;
                        }
                    }
                    NdjsonExpr::App { func, arg } => {
                        stack.push((*func, false));
                        stack.push((*arg, false));
                    }
                    NdjsonExpr::Lam { ty, body, .. } | NdjsonExpr::ForallE { ty, body, .. } => {
                        stack.push((*ty, false));
                        stack.push((*body, false));
                    }
                    NdjsonExpr::LetE { ty, value, body, .. } => {
                        stack.push((*ty, false));
                        stack.push((*value, false));
                        stack.push((*body, false));
                    }
                }
            } else {
                active.remove(&eid);
                let sz: usize = match expr {
                    NdjsonExpr::BVar(_)
                    | NdjsonExpr::Sort(_)
                    | NdjsonExpr::Const { .. }
                    | NdjsonExpr::NatLit(_)
                    | NdjsonExpr::StrLit(_) => 1,
                    NdjsonExpr::App { func, arg } => {
                        1usize.saturating_add(memo[func]).saturating_add(memo[arg])
                    }
                    NdjsonExpr::Lam { ty, body, .. } | NdjsonExpr::ForallE { ty, body, .. } => {
                        1usize.saturating_add(memo[ty]).saturating_add(memo[body])
                    }
                    NdjsonExpr::LetE { ty, value, body, .. } => 1usize
                        .saturating_add(memo[ty])
                        .saturating_add(memo[value])
                        .saturating_add(memo[body]),
                };
                if sz > MAX_EXPANDED_EXPR_NODES {
                    return Err(format!(
                        "expanded expression size ({sz} nodes) exceeds MAX_EXPANDED_EXPR_NODES ({MAX_EXPANDED_EXPR_NODES})"
                    ));
                }
                memo.insert(eid, sz);
            }
        }
        total_expanded = total_expanded.saturating_add(memo[&root]);
        if total_expanded > MAX_EXPANDED_EXPR_NODES {
            return Err(format!(
                "declaration expanded expression size ({total_expanded} nodes) exceeds MAX_EXPANDED_EXPR_NODES ({MAX_EXPANDED_EXPR_NODES})"
            ));
        }
    }
    Ok((const_refs, level_param_refs, total_expanded))
}

struct Scc {
    members: Vec<usize>,
    is_cyclic: bool,
    min_name: String,
    expr_nodes: usize,
}

/// Iterative Tarjan SCC condensation + Kahn lexicographic min-heap callee-first
/// topological ordering over captured declarations.
fn compute_sccs_and_shards(
    ndjson: &CapturedNdjson,
    target_prefix: &str,
    config: ShardConfig,
) -> Result<(ShardPlan, Vec<Vec<usize>>), String> {
    config.validate()?;
    if ndjson.defns.is_empty() {
        return Err("captured stream contains zero `Captured.*` declarations".to_owned());
    }
    let mut seen_decl_names = BTreeSet::new();
    for def in &ndjson.defns {
        validate_captured_decl_name(&def.raw_name, "stage_elaboration")?;
        if !seen_decl_names.insert(def.raw_name.as_str()) {
            return Err(format!("duplicate declaration `{}` in captured stream", def.raw_name));
        }
    }
    let n = ndjson.defns.len();
    let mut sorted_indices: Vec<usize> = (0..n).collect();
    sorted_indices.sort_by(|&a, &b| ndjson.defns[a].raw_name.cmp(&ndjson.defns[b].raw_name));

    let name_to_pos: BTreeMap<&str, usize> = sorted_indices
        .iter()
        .enumerate()
        .map(|(pos, &orig_idx)| (ndjson.defns[orig_idx].raw_name.as_str(), pos))
        .collect();

    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut has_self = vec![false; n];
    let mut decl_sizes = vec![0usize; n];
    for (pos, &orig_idx) in sorted_indices.iter().enumerate() {
        let def = &ndjson.defns[orig_idx];
        let mut declared_lps = BTreeSet::new();
        for lp in &def.level_params {
            if !declared_lps.insert(lp.as_str()) {
                return Err(format!(
                    "captured declaration `{}` has duplicate level parameter `{lp}`",
                    def.raw_name
                ));
            }
        }
        let (refs, lp_refs, sz) =
            collect_expr_refs_and_size(ndjson, &[def.ty_expr, def.value_expr])?;
        for lp in lp_refs {
            if !declared_lps.contains(lp.as_str()) {
                return Err(format!(
                    "captured declaration `{}` references undeclared universe parameter `{lp}`",
                    def.raw_name
                ));
            }
        }
        decl_sizes[pos] = sz.max(1);
        for r in refs {
            if let Some(&callee_pos) = name_to_pos.get(r.as_str()) {
                if callee_pos == pos {
                    has_self[pos] = true;
                }
                adj[pos].push(callee_pos);
            } else if r == "Captured" || r.starts_with("Captured.") {
                return Err(format!(
                    "captured declaration `{}` references missing captured declaration `{r}`",
                    def.raw_name
                ));
            }
        }
        adj[pos].sort_unstable();
        adj[pos].dedup();
    }

    // Explicit-stack iterative Tarjan SCC.
    let mut index_counter = 0usize;
    let mut indices: Vec<Option<usize>> = vec![None; n];
    let mut lowlink: Vec<usize> = vec![0; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut raw_sccs: Vec<Vec<usize>> = Vec::new();

    for start in 0..n {
        if indices[start].is_some() {
            continue;
        }
        let mut call_stack: Vec<(usize, usize)> = vec![(start, 0)];
        indices[start] = Some(index_counter);
        lowlink[start] = index_counter;
        index_counter += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;

        while let Some((v, next_edge)) = call_stack.last_mut() {
            let v_node = *v;
            if *next_edge < adj[v_node].len() {
                let w = adj[v_node][*next_edge];
                *next_edge += 1;
                if indices[w].is_none() {
                    indices[w] = Some(index_counter);
                    lowlink[w] = index_counter;
                    index_counter += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v_node] = lowlink[v_node].min(indices[w].unwrap());
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[v_node]);
                }
                if lowlink[v_node] == indices[v_node].unwrap() {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v_node {
                            break;
                        }
                    }
                    comp.sort_unstable();
                    raw_sccs.push(comp);
                }
            }
        }
    }

    let num_sccs = raw_sccs.len();
    let mut node_scc = vec![0usize; n];
    let mut sccs: Vec<Scc> = Vec::with_capacity(num_sccs);
    for (sid, comp) in raw_sccs.into_iter().enumerate() {
        for &u in &comp {
            node_scc[u] = sid;
        }
        let is_cyclic = comp.len() > 1 || (comp.len() == 1 && has_self[comp[0]]);
        if is_cyclic {
            let cycle_names: Vec<&str> =
                comp.iter().map(|&u| ndjson.defns[sorted_indices[u]].raw_name.as_str()).collect();
            return Err(format!(
                "cyclic dependency among captured declarations (non-recursive kernel `def`s cannot elaborate cycles): {}",
                cycle_names.join(" -> ")
            ));
        }
        let min_name = ndjson.defns[sorted_indices[comp[0]]].raw_name.clone();
        let expr_nodes = comp.iter().map(|&u| decl_sizes[u]).sum();
        sccs.push(Scc { members: comp, is_cyclic, min_name, expr_nodes });
    }

    // Kahn callee-first topological ordering: edge callee_scc -> caller_scc.
    let mut dependents: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); num_sccs];
    let mut indegree = vec![0usize; num_sccs];
    for u in 0..n {
        let su = node_scc[u];
        for &v in &adj[u] {
            let sv = node_scc[v];
            if su != sv && dependents[sv].insert(su) {
                indegree[su] += 1;
            }
        }
    }
    let mut ready: BinaryHeap<Reverse<(String, usize)>> = BinaryHeap::new();
    for sid in 0..num_sccs {
        if indegree[sid] == 0 {
            ready.push(Reverse((sccs[sid].min_name.clone(), sid)));
        }
    }
    let mut topo_sccs: Vec<usize> = Vec::with_capacity(num_sccs);
    while let Some(Reverse((_, sid))) = ready.pop() {
        topo_sccs.push(sid);
        for &dep in &dependents[sid] {
            indegree[dep] -= 1;
            if indegree[dep] == 0 {
                ready.push(Reverse((sccs[dep].min_name.clone(), dep)));
            }
        }
    }
    if topo_sccs.len() != num_sccs {
        return Err("internal error: cycle remained after Tarjan SCC condensation".to_owned());
    }

    // Contiguous bucket coarsening preserving topological callee-first order.
    let mut shard_buckets: Vec<Vec<usize>> = Vec::new();
    let mut shard_meta: Vec<(usize, bool, bool)> = Vec::new();
    let mut cur_sccs: Vec<usize> = Vec::new();
    let mut cur_decls = 0usize;
    let mut cur_nodes = 0usize;
    let mut cur_cycle = false;
    let mut cur_oversized = false;

    for sid in topo_sccs {
        let s = &sccs[sid];
        let s_decls = s.members.len();
        let s_nodes = s.expr_nodes;
        let would_overflow = !cur_sccs.is_empty()
            && (cur_decls + s_decls > config.max_decls_per_shard
                || cur_nodes + s_nodes > config.max_expr_nodes_per_shard);
        if would_overflow {
            shard_buckets.push(std::mem::take(&mut cur_sccs));
            shard_meta.push((cur_nodes, cur_cycle, cur_oversized));
            cur_decls = 0;
            cur_nodes = 0;
            cur_cycle = false;
            cur_oversized = false;
        }
        cur_sccs.push(sid);
        cur_decls += s_decls;
        cur_nodes += s_nodes;
        cur_cycle |= s.is_cyclic;
        cur_oversized |=
            s_decls > config.max_decls_per_shard || s_nodes > config.max_expr_nodes_per_shard;
    }
    if !cur_sccs.is_empty() {
        shard_buckets.push(cur_sccs);
        shard_meta.push((cur_nodes, cur_cycle, cur_oversized));
    }

    let total_shards = shard_buckets.len();
    let mut node_to_shard = vec![0usize; n];
    let mut shard_orig_indices: Vec<Vec<usize>> = Vec::with_capacity(total_shards);
    for (sh_idx, bucket) in shard_buckets.iter().enumerate() {
        let mut orig_list = Vec::new();
        for &sid in bucket {
            for &pos in &sccs[sid].members {
                node_to_shard[pos] = sh_idx;
                orig_list.push(sorted_indices[pos]);
            }
        }
        shard_orig_indices.push(orig_list);
    }

    let mut entries = Vec::with_capacity(total_shards);
    for (sh_idx, bucket) in shard_buckets.iter().enumerate() {
        let mut callee_shards = BTreeSet::new();
        let mut decl_names = Vec::new();
        for &sid in bucket {
            for &pos in &sccs[sid].members {
                let raw = &ndjson.defns[sorted_indices[pos]].raw_name;
                decl_names.push(rebase_captured_name(raw, target_prefix));
                for &v in &adj[pos] {
                    let target_sh = node_to_shard[v];
                    if target_sh != sh_idx {
                        callee_shards.insert(target_sh);
                    }
                }
            }
        }
        let module_name = if total_shards == 1 {
            target_prefix.to_owned()
        } else {
            format!("{target_prefix}.Shard{sh_idx}")
        };
        let (expr_nodes, has_cycle, oversized_scc) = shard_meta[sh_idx];
        entries.push(ShardPlanEntry {
            shard_idx: sh_idx,
            module_name,
            decl_names,
            expr_nodes,
            callee_shards: callee_shards.into_iter().collect(),
            has_cycle,
            oversized_scc,
        });
    }

    let plan = ShardPlan {
        schema_version: SHARD_PLAN_SCHEMA_VERSION,
        target_prefix: target_prefix.to_owned(),
        total_decls: n,
        total_sccs: num_sccs,
        total_shards,
        shards: entries,
    };
    Ok((plan, shard_orig_indices))
}

fn rebase_captured_name(raw_name: &str, target_prefix: &str) -> String {
    if let Some(tail) = raw_name.strip_prefix("Captured.") {
        format!("{target_prefix}.{tail}")
    } else {
        raw_name.to_owned()
    }
}

/// Append `s` into `out` while enforcing that total bytes written for the
/// current declaration never exceed `max_end` (`O(size)` exact accounting).
fn push_bounded(out: &mut String, s: &str, max_end: usize) -> Result<(), String> {
    if out.len().saturating_add(s.len()) > max_end {
        return Err(format!(
            "rendered declaration size exceeds MAX_DECL_RENDER_BYTES ({MAX_DECL_RENDER_BYTES})"
        ));
    }
    out.push_str(s);
    Ok(())
}

enum LevelTask {
    Level { lvl_idx: u64, depth: usize },
    Lit(&'static str),
}

fn render_level_into(
    ndjson: &CapturedNdjson,
    root_lvl: u64,
    out: &mut String,
    max_end: usize,
) -> Result<(), String> {
    let mut stack = vec![LevelTask::Level { lvl_idx: root_lvl, depth: 0 }];
    while let Some(task) = stack.pop() {
        match task {
            LevelTask::Lit(s) => push_bounded(out, s, max_end)?,
            LevelTask::Level { lvl_idx, depth } => {
                if depth > MAX_EXPR_RENDER_DEPTH {
                    return Err("universe level nesting depth exceeded".to_owned());
                }
                let lvl = ndjson
                    .levels
                    .get(&lvl_idx)
                    .ok_or_else(|| format!("missing level {lvl_idx}"))?;
                match lvl {
                    NdjsonLevel::Zero => push_bounded(out, "0", max_end)?,
                    NdjsonLevel::Succ(inner) => {
                        stack.push(LevelTask::Lit(" + 1)"));
                        stack.push(LevelTask::Level { lvl_idx: *inner, depth: depth + 1 });
                        stack.push(LevelTask::Lit("("));
                    }
                    NdjsonLevel::Max(a, b) => {
                        stack.push(LevelTask::Lit(")"));
                        stack.push(LevelTask::Level { lvl_idx: *b, depth: depth + 1 });
                        stack.push(LevelTask::Lit(" "));
                        stack.push(LevelTask::Level { lvl_idx: *a, depth: depth + 1 });
                        stack.push(LevelTask::Lit("(max "));
                    }
                    NdjsonLevel::IMax(a, b) => {
                        stack.push(LevelTask::Lit(")"));
                        stack.push(LevelTask::Level { lvl_idx: *b, depth: depth + 1 });
                        stack.push(LevelTask::Lit(" "));
                        stack.push(LevelTask::Level { lvl_idx: *a, depth: depth + 1 });
                        stack.push(LevelTask::Lit("(imax "));
                    }
                    NdjsonLevel::Param(n_idx) => {
                        validate_rendered_name(&ndjson.names, *n_idx, "Level.param", false)?;
                        let dotted = name_to_dotted(&ndjson.names, *n_idx)?;
                        if !is_valid_lean_level_param(&dotted) {
                            return Err(format!("invalid or reserved Level.param `{dotted}`"));
                        }
                        push_bounded(out, &dotted, max_end)?;
                    }
                }
            }
        }
    }
    Ok(())
}

fn push_escaped_lean_string(out: &mut String, s: &str, max_end: usize) -> Result<(), String> {
    push_bounded(out, "\"", max_end)?;
    let mut buf = [0u8; 4];
    for ch in s.chars() {
        match ch {
            '"' => push_bounded(out, "\\\"", max_end)?,
            '\\' => push_bounded(out, "\\\\", max_end)?,
            '\n' => push_bounded(out, "\\n", max_end)?,
            '\r' => push_bounded(out, "\\r", max_end)?,
            '\t' => push_bounded(out, "\\t", max_end)?,
            c if (c as u32) < 0x20 || (c as u32) == 0x7f => {
                let esc = format!("\\x{:02x}", c as u32);
                push_bounded(out, &esc, max_end)?;
            }
            c => push_bounded(out, c.encode_utf8(&mut buf), max_end)?,
        }
    }
    push_bounded(out, "\"", max_end)
}

enum ExprTask {
    Expr { expr_idx: u64, depth: usize, allow_leading_at: bool },
    Lit(&'static str),
    Owned(String),
    PushBinder(String),
    PopBinder,
}

fn render_expr_into(
    ndjson: &CapturedNdjson,
    root_expr: u64,
    target_prefix: &str,
    out: &mut String,
    max_end: usize,
) -> Result<(), String> {
    let mut binders: Vec<String> = Vec::new();
    let mut stack = vec![ExprTask::Expr { expr_idx: root_expr, depth: 0, allow_leading_at: true }];
    while let Some(task) = stack.pop() {
        match task {
            ExprTask::Lit(s) => push_bounded(out, s, max_end)?,
            ExprTask::Owned(s) => push_bounded(out, &s, max_end)?,
            ExprTask::PushBinder(b) => binders.push(b),
            ExprTask::PopBinder => {
                binders.pop();
            }
            ExprTask::Expr { expr_idx, depth, allow_leading_at } => {
                if depth > MAX_EXPR_RENDER_DEPTH {
                    return Err("expression rendering depth limit exceeded".to_owned());
                }
                let expr = ndjson
                    .exprs
                    .get(&expr_idx)
                    .ok_or_else(|| format!("missing expr {expr_idx}"))?;
                match expr {
                    NdjsonExpr::BVar(db) => {
                        let db_usize = usize::try_from(*db)
                            .map_err(|_| format!("bvar index {db} exceeds addressable stack"))?;
                        if db_usize >= binders.len() {
                            return Err(format!(
                                "unbound de Bruijn index {db} with binder depth {}",
                                binders.len()
                            ));
                        }
                        push_bounded(out, "@", max_end)?;
                        push_bounded(out, &binders[binders.len() - 1 - db_usize], max_end)?;
                    }
                    NdjsonExpr::Sort(lvl_idx) => {
                        if *lvl_idx == 0 {
                            push_bounded(out, "Prop", max_end)?;
                        } else {
                            push_bounded(out, "(Sort ", max_end)?;
                            render_level_into(ndjson, *lvl_idx, out, max_end)?;
                            push_bounded(out, ")", max_end)?;
                        }
                    }
                    NdjsonExpr::Const { name, us } => {
                        validate_rendered_name(&ndjson.names, *name, "Expr.const", true)?;
                        let raw = name_to_dotted(&ndjson.names, *name)?;
                        let full = rebase_captured_name(&raw, target_prefix);
                        push_bounded(out, "@_root_.", max_end)?;
                        push_bounded(out, &full, max_end)?;
                        if !us.is_empty() {
                            push_bounded(out, ".{", max_end)?;
                            for (i, &u) in us.iter().enumerate() {
                                if i > 0 {
                                    push_bounded(out, ", ", max_end)?;
                                }
                                render_level_into(ndjson, u, out, max_end)?;
                            }
                            push_bounded(out, "}", max_end)?;
                        }
                    }
                    NdjsonExpr::App { .. } => {
                        // Unwind the full left-nested application spine so
                        // Lean's `@` explicit mode on identifier heads
                        // (`@_root_.<name>` / `@__bN`) applies across all
                        // arguments, and outer `@(...)` suppresses implicit
                        // lambdas on the result.
                        let mut spine_args = Vec::new();
                        let mut head_idx = expr_idx;
                        let mut spine_depth = depth;
                        while let Some(NdjsonExpr::App { func, arg }) = ndjson.exprs.get(&head_idx)
                        {
                            spine_depth += 1;
                            if spine_depth > MAX_EXPR_RENDER_DEPTH {
                                return Err("expression rendering depth limit exceeded".to_owned());
                            }
                            spine_args.push(*arg);
                            head_idx = *func;
                        }
                        spine_args.reverse();
                        let head_expr = ndjson
                            .exprs
                            .get(&head_idx)
                            .ok_or_else(|| format!("missing expr {head_idx}"))?;
                        let open_app = if allow_leading_at { "@(" } else { "(" };
                        match head_expr {
                            NdjsonExpr::Const { .. } | NdjsonExpr::BVar(_) => {
                                stack.push(ExprTask::Lit(")"));
                                for &arg_idx in spine_args.iter().rev() {
                                    stack.push(ExprTask::Expr {
                                        expr_idx: arg_idx,
                                        depth: depth + 1,
                                        allow_leading_at: true,
                                    });
                                    stack.push(ExprTask::Lit(" "));
                                }
                                stack.push(ExprTask::Expr {
                                    expr_idx: head_idx,
                                    depth: depth + 1,
                                    allow_leading_at: true,
                                });
                                stack.push(ExprTask::Lit(open_app));
                            }
                            NdjsonExpr::Lam { .. } => {
                                // Lean 4's `elabAppFn` rejects `@(...)` on
                                // non-identifier application heads. Collect
                                // the leading `Lam` prefix and bind any
                                // non-default parameters via explicit named
                                // arguments `(__bN := arg)` so implicit and
                                // instance arguments are passed verbatim.
                                let mut lam_binders = Vec::new();
                                let mut cur = head_idx;
                                let mut lam_depth = depth;
                                while let Some(NdjsonExpr::Lam { binder_info, body, .. }) =
                                    ndjson.exprs.get(&cur)
                                {
                                    lam_depth += 1;
                                    if lam_depth > MAX_EXPR_RENDER_DEPTH {
                                        return Err(
                                            "expression rendering depth limit exceeded".to_owned()
                                        );
                                    }
                                    lam_binders.push(*binder_info);
                                    cur = *body;
                                }
                                if spine_args.len() > lam_binders.len() {
                                    return Err(format!(
                                        "over-applied lambda spine at expr {expr_idx} ({} args > {} leading binders) cannot guarantee explicit-mode argument passing under Lean 4 surface syntax",
                                        spine_args.len(),
                                        lam_binders.len()
                                    ));
                                }
                                if spine_args.len() < lam_binders.len()
                                    && lam_binders[spine_args.len()] != BinderInfo::Default
                                {
                                    return Err(format!(
                                        "partially applied lambda spine at expr {expr_idx} stopped before a non-default binder cannot suppress implicit insertion under Lean 4 surface syntax"
                                    ));
                                }
                                let base_binder = binders.len();
                                stack.push(ExprTask::Lit(")"));
                                for (i, &arg_idx) in spine_args.iter().enumerate().rev() {
                                    if lam_binders[i] != BinderInfo::Default {
                                        stack.push(ExprTask::Lit(")"));
                                        stack.push(ExprTask::Expr {
                                            expr_idx: arg_idx,
                                            depth: depth + 1,
                                            allow_leading_at: true,
                                        });
                                        stack.push(ExprTask::Owned(format!(
                                            " (__b{} := ",
                                            base_binder + i
                                        )));
                                    } else {
                                        stack.push(ExprTask::Expr {
                                            expr_idx: arg_idx,
                                            depth: depth + 1,
                                            allow_leading_at: true,
                                        });
                                        stack.push(ExprTask::Lit(" "));
                                    }
                                }
                                stack.push(ExprTask::Expr {
                                    expr_idx: head_idx,
                                    depth: depth + 1,
                                    allow_leading_at: false,
                                });
                                stack.push(ExprTask::Lit(open_app));
                            }
                            _ => {
                                return Err(format!(
                                    "unsupported non-identifier application spine head at expr {head_idx} (Lean 4 rejects `@(...)` on non-identifier application heads)"
                                ));
                            }
                        }
                    }
                    NdjsonExpr::Lam { binder_info, ty, body } => {
                        let (open, close) = binder_info.delimiters();
                        let bname = format!("__b{}", binders.len());
                        let prefix = if allow_leading_at { "@(fun " } else { "(fun " };
                        stack.push(ExprTask::Lit(")"));
                        stack.push(ExprTask::PopBinder);
                        stack.push(ExprTask::Expr {
                            expr_idx: *body,
                            depth: depth + 1,
                            allow_leading_at: true,
                        });
                        stack.push(ExprTask::PushBinder(bname.clone()));
                        stack.push(ExprTask::Lit(" => "));
                        stack.push(ExprTask::Lit(close));
                        stack.push(ExprTask::Expr {
                            expr_idx: *ty,
                            depth: depth + 1,
                            allow_leading_at: true,
                        });
                        stack.push(ExprTask::Owned(format!("{prefix}{open}{bname} : ")));
                    }
                    NdjsonExpr::ForallE { binder_info, ty, body } => {
                        let (open, close) = binder_info.delimiters();
                        let bname = format!("__b{}", binders.len());
                        stack.push(ExprTask::Lit(")"));
                        stack.push(ExprTask::PopBinder);
                        stack.push(ExprTask::Expr {
                            expr_idx: *body,
                            depth: depth + 1,
                            allow_leading_at: true,
                        });
                        stack.push(ExprTask::PushBinder(bname.clone()));
                        stack.push(ExprTask::Lit(", "));
                        stack.push(ExprTask::Lit(close));
                        stack.push(ExprTask::Expr {
                            expr_idx: *ty,
                            depth: depth + 1,
                            allow_leading_at: true,
                        });
                        stack.push(ExprTask::Owned(format!("(∀ {open}{bname} : ")));
                    }
                    NdjsonExpr::LetE { nondep, ty, value, body } => {
                        let bname = format!("__b{}", binders.len());
                        let kw = if *nondep { "have" } else { "let" };
                        let prefix = if allow_leading_at { "@(" } else { "(" };
                        stack.push(ExprTask::Lit(")"));
                        stack.push(ExprTask::PopBinder);
                        stack.push(ExprTask::Expr {
                            expr_idx: *body,
                            depth: depth + 1,
                            allow_leading_at: true,
                        });
                        stack.push(ExprTask::PushBinder(bname.clone()));
                        stack.push(ExprTask::Lit("; "));
                        stack.push(ExprTask::Expr {
                            expr_idx: *value,
                            depth: depth + 1,
                            allow_leading_at: true,
                        });
                        stack.push(ExprTask::Lit(" := "));
                        stack.push(ExprTask::Expr {
                            expr_idx: *ty,
                            depth: depth + 1,
                            allow_leading_at: true,
                        });
                        stack.push(ExprTask::Owned(format!("{prefix}{kw} {bname} : ")));
                    }
                    NdjsonExpr::NatLit(digits) => {
                        validate_nat_lit(digits, "render_expr_into")?;
                        push_bounded(out, "(nat_lit ", max_end)?;
                        push_bounded(out, digits, max_end)?;
                        push_bounded(out, ")", max_end)?;
                    }
                    NdjsonExpr::StrLit(s) => push_escaped_lean_string(out, s, max_end)?,
                }
            }
        }
    }
    Ok(())
}

fn render_lean_header(imports: &[String]) -> String {
    let mut out = String::from(
        "-- Generated by anneal-stage-elab (0-TCB Stage-E elaborator staging).\n\
         module\n\
         prelude\n",
    );
    for imp in imports {
        let _ = writeln!(out, "public import {imp}");
    }
    out.push_str("\nset_option checkBinderAnnotations false\n\n@[expose] public section\n\n");
    out
}

fn module_to_rel_path(module_name: &str) -> String {
    format!("{}.lean", module_name.replace('.', "/"))
}

/// Transform a parsed [`CapturedNdjson`] stream into sharded
/// elaborator-staged Lean 4 module sources and a deterministic [`ShardPlan`].
///
/// Note: For saturated `Lam`-headed application spines, surface staging cannot
/// statically infer whether the unwrapped body has a trailing implicit-Pi type
/// without Lean's typing environment; any mismatch is caught by Lean
/// elaboration and the standalone comparator cross-check.
pub fn stage_elaboration(
    ndjson: &CapturedNdjson,
    target: &RebaseTarget,
    extra_imports: &[String],
    config: ShardConfig,
) -> Result<EmittedStageElab, String> {
    let target_prefix = target.namespace_prefix()?;
    for imp in extra_imports {
        if imp.is_empty() || !imp.split('.').all(is_valid_lean_ident_segment) {
            return Err(format!("invalid Lean import module name `{imp}`"));
        }
    }
    let (plan, shard_orig_indices) = compute_sccs_and_shards(ndjson, &target_prefix, config)?;

    let mut base_imports = BTreeSet::new();
    base_imports.insert("Init.Notation".to_owned());
    base_imports.insert("Init.Prelude".to_owned());
    for imp in extra_imports {
        base_imports.insert(imp.clone());
    }
    let base_imports_vec: Vec<String> = base_imports.into_iter().collect();

    let mut files = BTreeMap::new();
    for (sh_idx, entry) in plan.shards.iter().enumerate() {
        let mut imports = base_imports_vec.clone();
        for &callee_sh in &entry.callee_shards {
            imports.push(plan.shards[callee_sh].module_name.clone());
        }
        let mut src = render_lean_header(&imports);
        for &orig_idx in &shard_orig_indices[sh_idx] {
            let def = &ndjson.defns[orig_idx];
            let full_name = rebase_captured_name(&def.raw_name, &target_prefix);
            for lp in &def.level_params {
                if !is_valid_lean_level_param(lp) {
                    return Err(format!("invalid or reserved level parameter `{lp}`"));
                }
            }
            let kw = match def.hints {
                DefHints::Abbrev => "abbrev",
                DefHints::Regular(_) => "def",
            };
            let decl_start = src.len();
            let max_end = decl_start.saturating_add(MAX_DECL_RENDER_BYTES);
            push_bounded(&mut src, kw, max_end)?;
            push_bounded(&mut src, " _root_.", max_end)?;
            push_bounded(&mut src, &full_name, max_end)?;
            if !def.level_params.is_empty() {
                push_bounded(&mut src, ".{", max_end)?;
                push_bounded(&mut src, &def.level_params.join(", "), max_end)?;
                push_bounded(&mut src, "}", max_end)?;
            }
            push_bounded(&mut src, " : ", max_end)?;
            render_expr_into(ndjson, def.ty_expr, &target_prefix, &mut src, max_end)?;
            push_bounded(&mut src, " :=\n  ", max_end)?;
            render_expr_into(ndjson, def.value_expr, &target_prefix, &mut src, max_end)?;
            push_bounded(&mut src, "\n\n", max_end)?;
        }
        files.insert(module_to_rel_path(&entry.module_name), src);
    }

    if plan.total_shards > 1 {
        let shard_imports: Vec<String> =
            plan.shards.iter().map(|s| s.module_name.clone()).collect();
        let root_src = render_lean_header(&shard_imports);
        files.insert(module_to_rel_path(&target_prefix), root_src);
    }

    Ok(EmittedStageElab { files, shard_plan: plan })
}

#[cfg(test)]
mod tests {
    use std::{path::PathBuf, process::Command};

    use super::*;

    const META_LINE: &str = r#"{"meta":{"exporter":{"name":"anneal-lower","version":"0.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"eb6cafb7290e8bd5f2937522d8d804f58f02bafc","version":"4.35.0"}}}"#;

    fn sample_multi_decl_ndjson() -> String {
        // Declares three Safe Defn constants:
        //   Captured.leaf : Nat := Nat.zero
        //   Captured.mid  : Nat := Nat.succ Captured.leaf
        //   Captured.top  : Nat := Nat.add Captured.mid 1
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"zero"}}"#,
            r#"{"in":3,"str":{"pre":1,"str":"succ"}}"#,
            r#"{"in":4,"str":{"pre":1,"str":"add"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":6,"str":{"pre":5,"str":"leaf"}}"#,
            r#"{"in":7,"str":{"pre":5,"str":"mid"}}"#,
            r#"{"in":8,"str":{"pre":5,"str":"top"}}"#,
            r#"{"const":{"name":1,"us":[]},"ie":0}"#,
            r#"{"const":{"name":2,"us":[]},"ie":1}"#,
            r#"{"const":{"name":3,"us":[]},"ie":2}"#,
            r#"{"const":{"name":4,"us":[]},"ie":3}"#,
            r#"{"const":{"name":6,"us":[]},"ie":4}"#,
            r#"{"app":{"arg":4,"fn":2},"ie":5}"#,
            r#"{"const":{"name":7,"us":[]},"ie":6}"#,
            r#"{"ie":7,"natVal":"1"}"#,
            r#"{"app":{"arg":6,"fn":3},"ie":8}"#,
            r#"{"app":{"arg":7,"fn":8},"ie":9}"#,
            r#"{"def":{"all":[6],"hints":"abbrev","levelParams":[],"name":6,"safety":"safe","type":0,"value":1}}"#,
            r#"{"def":{"all":[7],"hints":"abbrev","levelParams":[],"name":7,"safety":"safe","type":0,"value":5}}"#,
            r#"{"def":{"all":[8],"hints":{"regular":1},"levelParams":[],"name":8,"safety":"safe","type":0,"value":9}}"#,
        ]
        .join("\n")
            + "\n"
    }

    #[test]
    fn single_tu_sharded_and_dep_rebasing_are_deterministic() {
        let parsed = parse_captured_ndjson(&sample_multi_decl_ndjson()).unwrap();
        assert_eq!(parsed.defns.len(), 3);

        // Sharded single-TU (1 decl per shard -> 3 shards in callee-first
        // order).
        let sharded = stage_elaboration(
            &parsed,
            &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig { max_decls_per_shard: 1, max_expr_nodes_per_shard: 1000 },
        )
        .unwrap();
        assert_eq!(sharded.shard_plan.total_shards, 3);
        assert_eq!(sharded.shard_plan.shards[0].decl_names, vec!["Captured.leaf"]);
        assert_eq!(sharded.shard_plan.shards[0].callee_shards, Vec::<usize>::new());
        assert_eq!(sharded.shard_plan.shards[1].decl_names, vec!["Captured.mid"]);
        assert_eq!(sharded.shard_plan.shards[1].callee_shards, vec![0]);
        assert_eq!(sharded.shard_plan.shards[2].decl_names, vec!["Captured.top"]);
        assert_eq!(sharded.shard_plan.shards[2].callee_shards, vec![1]);
        assert!(sharded.files.contains_key("Captured.lean"));
        assert!(sharded.files.contains_key("Captured/Shard0.lean"));
        assert!(sharded.files.contains_key("Captured/Shard1.lean"));
        assert!(sharded.files.contains_key("Captured/Shard2.lean"));

        // Track-B phase rebasing (`("main", Post)` -> `Captured.post.*`).
        let post = stage_elaboration(
            &parsed,
            &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Post },
            &[],
            ShardConfig::default(),
        )
        .unwrap();
        assert!(post.files.contains_key("Captured/post.lean"));
        let post_src = &post.files["Captured/post.lean"];
        assert!(post_src.contains("abbrev _root_.Captured.post.leaf"));
        assert!(post_src.contains("def _root_.Captured.post.top"));
        assert!(post_src.contains("@_root_.Captured.post.mid"));
        assert!(post_src.contains("(nat_lit 1)"));

        // Dependency rebasing (`Deps.C_demo_0_1_0.Captured.*`).
        let dep = stage_elaboration(
            &parsed,
            &RebaseTarget::Dependency { pkg_key: "C_demo_0_1_0".to_owned() },
            &[],
            ShardConfig::default(),
        )
        .unwrap();
        assert!(dep.files.contains_key("Deps/C_demo_0_1_0/Captured.lean"));
        let dep_src = &dep.files["Deps/C_demo_0_1_0/Captured.lean"];
        assert!(dep_src.contains("abbrev _root_.Deps.C_demo_0_1_0.Captured.leaf"));
        assert!(dep_src.contains("@_root_.Deps.C_demo_0_1_0.Captured.leaf"));
    }

    #[test]
    fn rejects_non_canonical_axioms_private_names_and_non_captured_roots() {
        // Non-canonical whitespace.
        let non_canon =
            format!("{META_LINE}\n{{\"in\": 1, \"str\": {{\"pre\": 0, \"str\": \"Nat\"}}}}\n");
        assert!(parse_captured_ndjson(&non_canon).unwrap_err().contains("non-canonical"));

        // Axiom record forbidden in captured.ndjson.
        let with_axiom = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"bad"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#,
        ]
        .join("\n");
        assert!(parse_captured_ndjson(&with_axiom).unwrap_err().contains("admits only `def`"));

        // Unsafe def forbidden.
        let with_unsafe = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"bad"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"unsafe","type":0,"value":0}}"#,
        ]
        .join("\n");
        assert!(parse_captured_ndjson(&with_unsafe).unwrap_err().contains("non-safe"));

        // `_private` name component forbidden.
        let with_priv = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"_private"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Captured"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"x"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":0}}"#,
        ]
        .join("\n");
        assert!(parse_captured_ndjson(&with_priv).unwrap_err().contains("_private"));

        // Non-`Captured.*` root forbidden.
        let wrong_root = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Trusted"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"spoof"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"safe","type":0,"value":0}}"#,
        ]
        .join("\n");
        assert!(parse_captured_ndjson(&wrong_root).unwrap_err().contains("Captured.*"));

        // Reserved TU name `pre` rejected to prevent collision with
        // `("main", Pre)`.
        let parsed = parse_captured_ndjson(&sample_multi_decl_ndjson()).unwrap();
        let err = stage_elaboration(
            &parsed,
            &RebaseTarget::Capture { tu: "pre".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig::default(),
        )
        .unwrap_err();
        assert!(err.contains("reserved"));
    }

    #[test]
    fn rejects_lean_injection_diamond_blowup_and_rebase_collisions() {
        // 1. P1-1: Lean source injection via Expr.const name component.
        let injected_const = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat\n\naxiom Captured.pwn : False\n#eval IO.println \"pwned\"\n"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"x"}}"#,
            r#"{"const":{"name":1,"us":[]},"ie":0}"#,
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":0}}"#,
        ]
        .join("\n");
        let err = parse_captured_ndjson(&injected_const).unwrap_err();
        assert!(err.contains("Expr.const"), "unexpected error: {err}");

        // 2. P1-1: Numeric (Name.num) component in Expr.const rejected.
        let numeric_const = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"num":{"i":1,"pre":1}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":4,"str":{"pre":3,"str":"x"}}"#,
            r#"{"const":{"name":2,"us":[]},"ie":0}"#,
            r#"{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":0,"value":0}}"#,
        ]
        .join("\n");
        let err = parse_captured_ndjson(&numeric_const).unwrap_err();
        assert!(err.contains("Name.num"), "unexpected error: {err}");

        // 3. P1-1: Lean keyword or guillemets in Expr.const, Level.param, or
        // def.levelParams.
        let kw_const = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"axiom"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"x"}}"#,
            r#"{"const":{"name":1,"us":[]},"ie":0}"#,
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":0}}"#,
        ]
        .join("\n");
        assert!(parse_captured_ndjson(&kw_const).unwrap_err().contains("invalid or reserved"));

        let guillemet_const = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"«bad»"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"x"}}"#,
            r#"{"const":{"name":1,"us":[]},"ie":0}"#,
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":0}}"#,
        ]
        .join("\n");
        assert!(
            parse_captured_ndjson(&guillemet_const).unwrap_err().contains("invalid or reserved")
        );

        let bad_level_param = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"u\naxiom bad : False"}}"#,
            r#"{"il":1,"param":1}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"x"}}"#,
            r#"{"ie":0,"sort":1}"#,
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":0}}"#,
        ]
        .join("\n");
        assert!(parse_captured_ndjson(&bad_level_param).unwrap_err().contains("Level.param"));

        let kw_def_level_param = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"where"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"x"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[1],"name":3,"safety":"safe","type":0,"value":0}}"#,
        ]
        .join("\n");
        assert!(
            parse_captured_ndjson(&kw_def_level_param).unwrap_err().contains("def.levelParams")
        );

        // 4. P2-1: 22-level diamond DAG `app(e_k, e_k)` (23 unique nodes,
        // 2^23 - 1 expanded nodes) rejected in O(V) before rendering.
        let mut diamond_lines = vec![
            META_LINE.to_owned(),
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#.to_owned(),
            r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#.to_owned(),
            r#"{"in":3,"str":{"pre":2,"str":"boom"}}"#.to_owned(),
            r#"{"const":{"name":1,"us":[]},"ie":0}"#.to_owned(),
        ];
        for k in 0..22u64 {
            diamond_lines.push(format!(r#"{{"app":{{"arg":{k},"fn":{k}}},"ie":{}}}"#, k + 1));
        }
        diamond_lines.push(
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":22}}"#
                .to_owned(),
        );
        let diamond_ndjson = diamond_lines.join("\n") + "\n";
        let diamond_parsed = parse_captured_ndjson(&diamond_ndjson).unwrap();
        let err = stage_elaboration(
            &diamond_parsed,
            &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig::default(),
        )
        .unwrap_err();
        assert!(err.contains("MAX_EXPANDED_EXPR_NODES"), "unexpected error: {err}");

        // 4b. Universe-level diamond DAG `Level.max(l_k, l_k)` (22 levels ->
        // 2^23 - 1 expanded level nodes) rejected at parse time in O(1)/line.
        let mut lvl_diamond = vec![
            META_LINE.to_owned(),
            r#"{"in":1,"str":{"pre":0,"str":"Captured"}}"#.to_owned(),
            r#"{"in":2,"str":{"pre":1,"str":"lvl_boom"}}"#.to_owned(),
        ];
        for k in 0..22u64 {
            lvl_diamond.push(format!(r#"{{"il":{},"max":[{k},{k}]}}"#, k + 1));
        }
        lvl_diamond.push(r#"{"ie":0,"sort":22}"#.to_owned());
        lvl_diamond.push(
            r#"{"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"safe","type":0,"value":0}}"#
                .to_owned(),
        );
        let lvl_err = parse_captured_ndjson(&(lvl_diamond.join("\n") + "\n")).unwrap_err();
        assert!(lvl_err.contains("MAX_EXPANDED_LEVEL_NODES"), "unexpected error: {lvl_err}");

        // 5. P2-2: Rebasing collision vectors rejected (nested
        // `Captured.pre.x`, reserved leaf `Captured.Shard0`, reserved TU
        // `Shard0`).
        let nested_pre = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"pre"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"x"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":0}}"#,
        ]
        .join("\n");
        assert!(parse_captured_ndjson(&nested_pre).unwrap_err().contains("flat"));

        let reserved_shard_leaf = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Shard0"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"safe","type":0,"value":0}}"#,
        ]
        .join("\n");
        assert!(parse_captured_ndjson(&reserved_shard_leaf).unwrap_err().contains("reserved"));

        let parsed = parse_captured_ndjson(&sample_multi_decl_ndjson()).unwrap();
        let err = stage_elaboration(
            &parsed,
            &RebaseTarget::Capture { tu: "Shard0".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig::default(),
        )
        .unwrap_err();
        assert!(err.contains("reserved"));
    }

    #[test]
    fn deep_let_chain_uses_linear_byte_budget_and_oversized_decl_fails_closed() {
        // 1000-deep letE chain (~40 KB) must succeed cleanly under the 1 MiB
        // declaration byte budget (catching O(size * depth) over-charging).
        let mut lines = vec![
            META_LINE.to_owned(),
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#.to_owned(),
            r#"{"in":2,"str":{"pre":0,"str":"x"}}"#.to_owned(),
            r#"{"in":3,"str":{"pre":0,"str":"Captured"}}"#.to_owned(),
            r#"{"in":4,"str":{"pre":3,"str":"deep_let"}}"#.to_owned(),
            r#"{"const":{"name":1,"us":[]},"ie":0}"#.to_owned(),
            r#"{"ie":1,"natVal":"0"}"#.to_owned(),
            r#"{"bvar":0,"ie":2}"#.to_owned(),
        ];
        let mut body_idx = 2u64;
        for step in 0..1000u64 {
            let next_ie = 3 + step;
            lines.push(format!(
                r#"{{"ie":{next_ie},"letE":{{"body":{body_idx},"name":2,"nondep":false,"type":0,"value":1}}}}"#
            ));
            body_idx = next_ie;
        }
        lines.push(format!(
            r#"{{"def":{{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":0,"value":{body_idx}}}}}"#
        ));
        let parsed = parse_captured_ndjson(&(lines.join("\n") + "\n")).unwrap();
        let emitted = stage_elaboration(
            &parsed,
            &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig::default(),
        )
        .unwrap();
        let src = &emitted.files["Captured.lean"];
        assert!(src.contains("let __b999"), "expected 1000 nested let binders");
        assert!(src.len() < MAX_DECL_RENDER_BYTES);

        // Oversized declaration (> MAX_DECL_RENDER_BYTES) still fails closed.
        let big = "a".repeat(MAX_DECL_RENDER_BYTES + 16);
        let big_ndjson = [
            META_LINE.to_owned(),
            r#"{"in":1,"str":{"pre":0,"str":"String"}}"#.to_owned(),
            r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#.to_owned(),
            r#"{"in":3,"str":{"pre":2,"str":"huge"}}"#.to_owned(),
            r#"{"const":{"name":1,"us":[]},"ie":0}"#.to_owned(),
            format!(r#"{{"ie":1,"strVal":"{big}"}}"#),
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":1}}"#.to_owned(),
        ]
        .join("\n")
            + "\n";
        let big_parsed = parse_captured_ndjson(&big_ndjson).unwrap();
        let err = stage_elaboration(
            &big_parsed,
            &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig::default(),
        )
        .unwrap_err();
        assert!(err.contains("MAX_DECL_RENDER_BYTES"), "unexpected error: {err}");
    }

    #[test]
    fn handles_binders_strings_mdata_and_rejects_cycles_and_dangling_refs() {
        // Valid binder/string/mdata leaf `Captured.id_str`.
        let valid_ndjson = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"String"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"id_str"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"x"}}"#,
            r#"{"const":{"name":1,"us":[]},"ie":0}"#,
            r#"{"forallE":{"binderInfo":"default","body":0,"name":4,"type":0},"ie":1}"#,
            r#"{"bvar":0,"ie":2}"#,
            r#"{"ie":3,"lam":{"binderInfo":"default","body":2,"name":4,"type":0}}"#,
            r#"{"ie":4,"strVal":"hi\n\"there\""}"#,
            r#"{"ie":5,"mdata":{"data":{"k":"v"},"expr":4}}"#,
            r#"{"ie":6,"letE":{"body":2,"name":4,"nondep":false,"type":0,"value":5}}"#,
            r#"{"app":{"arg":6,"fn":3},"ie":7}"#,
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":7}}"#,
        ]
        .join("\n")
            + "\n";
        let parsed = parse_captured_ndjson(&valid_ndjson).unwrap();
        let emitted = stage_elaboration(
            &parsed,
            &RebaseTarget::Capture { tu: "rust_tu".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig::default(),
        )
        .unwrap();
        assert_eq!(emitted.shard_plan.total_sccs, 1);
        assert_eq!(emitted.shard_plan.total_shards, 1);
        let id_src =
            emitted.files.values().find(|s| s.contains("Captured.rust_tu.id_str")).unwrap();
        assert!(id_src.contains("let __b0"));
        assert!(id_src.contains("fun (__b0"));
        assert!(id_src.contains(r#""hi\n\"there\"""#));

        // Mutual cycle `Captured.a <-> Captured.b` must fail closed.
        let mutual_cycle = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"a"}}"#,
            r#"{"in":4,"str":{"pre":2,"str":"b"}}"#,
            r#"{"const":{"name":1,"us":[]},"ie":0}"#,
            r#"{"const":{"name":4,"us":[]},"ie":1}"#,
            r#"{"const":{"name":3,"us":[]},"ie":2}"#,
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":1}}"#,
            r#"{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":0,"value":2}}"#,
        ]
        .join("\n")
            + "\n";
        let err = stage_elaboration(
            &parse_captured_ndjson(&mutual_cycle).unwrap(),
            &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig::default(),
        )
        .unwrap_err();
        assert!(err.contains("cyclic dependency"), "unexpected error: {err}");

        // Self cycle `Captured.loop -> Captured.loop` must fail closed.
        let self_cycle = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"self_ref"}}"#,
            r#"{"const":{"name":1,"us":[]},"ie":0}"#,
            r#"{"const":{"name":3,"us":[]},"ie":1}"#,
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":1}}"#,
        ]
        .join("\n")
            + "\n";
        let err = stage_elaboration(
            &parse_captured_ndjson(&self_cycle).unwrap(),
            &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig::default(),
        )
        .unwrap_err();
        assert!(err.contains("cyclic dependency"), "unexpected error: {err}");

        // Dangling reference to missing `Captured.missing` must fail closed.
        let dangling_ref = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"caller"}}"#,
            r#"{"in":4,"str":{"pre":2,"str":"missing"}}"#,
            r#"{"const":{"name":1,"us":[]},"ie":0}"#,
            r#"{"const":{"name":4,"us":[]},"ie":1}"#,
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":1}}"#,
        ]
        .join("\n")
            + "\n";
        let err = stage_elaboration(
            &parse_captured_ndjson(&dangling_ref).unwrap(),
            &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig::default(),
        )
        .unwrap_err();
        assert!(err.contains("missing captured declaration"), "unexpected error: {err}");
    }

    fn sample_implicit_and_instance_binder_ndjson() -> String {
        // Exercises flat `@`-explicit application spines across non-leading
        // implicit and typeclass instance binders, implicit-binder lambda
        // heads, BVars of implicit-Pi type, and non-dependent `have`:
        //   Captured.hadd_val       : Nat :=
        //     @HAdd.hAdd.{0,0,0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) 1 2
        //   Captured.pair_val       : Prod.{0,0} Nat Nat :=
        //     @Prod.mk.{0,0} Nat Nat Captured.hadd_val 3
        //   Captured.ite_val        : Nat :=
        //     @ite.{1} Nat True instDecidableTrue Captured.hadd_val 0
        //   Captured.lam_impl_head  : Nat :=
        //     (fun {α : Sort 1} (x : α) => x) Nat 42
        //   Captured.bvar_impl_head : (∀ (f : ∀ {α : Sort 1}, α → α), Nat) :=
        //     fun f => @f Nat 7
        //   Captured.have_impl_val  : (∀ {α : Sort 1}, α → α) :=
        //     have g : (∀ {α : Sort 1}, α → α) := fun {α} x => x; @g
        //   Captured.max_dot_const  : (∀ (m : Max Nat), Nat) :=
        //     fun m => @Max.max.{0} Nat m 1 2
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"HAdd"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"hAdd"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"instHAdd"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"instAddNat"}}"#,
            r#"{"in":6,"str":{"pre":0,"str":"Prod"}}"#,
            r#"{"in":7,"str":{"pre":6,"str":"mk"}}"#,
            r#"{"in":8,"str":{"pre":0,"str":"ite"}}"#,
            r#"{"in":9,"str":{"pre":0,"str":"True"}}"#,
            r#"{"in":10,"str":{"pre":0,"str":"instDecidableTrue"}}"#,
            r#"{"in":11,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":12,"str":{"pre":11,"str":"hadd_val"}}"#,
            r#"{"in":13,"str":{"pre":11,"str":"pair_val"}}"#,
            r#"{"in":14,"str":{"pre":11,"str":"ite_val"}}"#,
            r#"{"in":15,"str":{"pre":11,"str":"lam_impl_head"}}"#,
            r#"{"in":16,"str":{"pre":11,"str":"bvar_impl_head"}}"#,
            r#"{"in":17,"str":{"pre":11,"str":"have_impl_val"}}"#,
            r#"{"in":18,"str":{"pre":0,"str":"a"}}"#,
            r#"{"in":19,"str":{"pre":0,"str":"x"}}"#,
            r#"{"in":20,"str":{"pre":0,"str":"f"}}"#,
            r#"{"in":21,"str":{"pre":0,"str":"Max"}}"#,
            r#"{"in":22,"str":{"pre":21,"str":"max"}}"#,
            r#"{"in":23,"str":{"pre":11,"str":"max_dot_const"}}"#,
            r#"{"in":24,"str":{"pre":0,"str":"m"}}"#,
            // Level 1 = succ(0)
            r#"{"il":1,"succ":0}"#,
            // Exprs:
            r#"{"const":{"name":1,"us":[]},"ie":0}"#, // Nat
            r#"{"const":{"name":3,"us":[0,0,0]},"ie":1}"#, // HAdd.hAdd.{0,0,0}
            r#"{"const":{"name":4,"us":[0]},"ie":2}"#, // instHAdd.{0}
            r#"{"const":{"name":5,"us":[]},"ie":3}"#, // instAddNat
            r#"{"app":{"arg":0,"fn":2},"ie":4}"#, // instHAdd Nat
            r#"{"app":{"arg":3,"fn":4},"ie":5}"#, // instHAdd Nat instAddNat
            r#"{"ie":6,"natVal":"1"}"#,
            r#"{"ie":7,"natVal":"2"}"#,
            r#"{"app":{"arg":0,"fn":1},"ie":8}"#,
            r#"{"app":{"arg":0,"fn":8},"ie":9}"#,
            r#"{"app":{"arg":0,"fn":9},"ie":10}"#,
            r#"{"app":{"arg":5,"fn":10},"ie":11}"#,
            r#"{"app":{"arg":6,"fn":11},"ie":12}"#,
            r#"{"app":{"arg":7,"fn":12},"ie":13}"#, // hadd_val body
            r#"{"const":{"name":6,"us":[0,0]},"ie":14}"#, // Prod.{0,0}
            r#"{"app":{"arg":0,"fn":14},"ie":15}"#,
            r#"{"app":{"arg":0,"fn":15},"ie":16}"#, // Prod Nat Nat
            r#"{"const":{"name":7,"us":[0,0]},"ie":17}"#, // Prod.mk.{0,0}
            r#"{"const":{"name":12,"us":[]},"ie":18}"#, // Captured.hadd_val
            r#"{"ie":19,"natVal":"3"}"#,
            r#"{"app":{"arg":0,"fn":17},"ie":20}"#,
            r#"{"app":{"arg":0,"fn":20},"ie":21}"#,
            r#"{"app":{"arg":18,"fn":21},"ie":22}"#,
            r#"{"app":{"arg":19,"fn":22},"ie":23}"#, // pair_val body
            r#"{"const":{"name":8,"us":[1]},"ie":24}"#, // ite.{1}
            r#"{"const":{"name":9,"us":[]},"ie":25}"#, // True
            r#"{"const":{"name":10,"us":[]},"ie":26}"#, // instDecidableTrue
            r#"{"ie":27,"natVal":"0"}"#,
            r#"{"app":{"arg":0,"fn":24},"ie":28}"#,
            r#"{"app":{"arg":25,"fn":28},"ie":29}"#,
            r#"{"app":{"arg":26,"fn":29},"ie":30}"#,
            r#"{"app":{"arg":18,"fn":30},"ie":31}"#,
            r#"{"app":{"arg":27,"fn":31},"ie":32}"#, // ite_val body
            // Implicit-binder lambda head, BVar of implicit-Pi type, and have:
            r#"{"ie":33,"sort":1}"#, // Type = Sort 1
            r#"{"bvar":0,"ie":34}"#, // bvar 0
            r#"{"bvar":1,"ie":35}"#, // bvar 1
            // inner `∀ (x : bvar 0), bvar 1` -> `a → a`
            r#"{"forallE":{"binderInfo":"default","body":35,"name":19,"type":34},"ie":36}"#,
            // poly_id_ty = `∀ {a : Sort 1}, a → a`
            r#"{"forallE":{"binderInfo":"implicit","body":36,"name":18,"type":33},"ie":37}"#,
            // poly_id_fn = `fun {a : Sort 1} (x : a) => x`
            r#"{"ie":38,"lam":{"binderInfo":"default","body":34,"name":19,"type":34}}"#,
            r#"{"ie":39,"lam":{"binderInfo":"implicit","body":38,"name":18,"type":33}}"#,
            r#"{"ie":40,"natVal":"42"}"#,
            r#"{"app":{"arg":0,"fn":39},"ie":41}"#, // poly_id_fn Nat
            r#"{"app":{"arg":40,"fn":41},"ie":42}"#, // poly_id_fn Nat 42 (lam_impl_head body)
            // bvar_impl_head_ty = `∀ (f : poly_id_ty), Nat`
            r#"{"forallE":{"binderInfo":"default","body":0,"name":20,"type":37},"ie":43}"#,
            r#"{"ie":44,"natVal":"7"}"#,
            r#"{"app":{"arg":0,"fn":34},"ie":45}"#, // f Nat
            r#"{"app":{"arg":44,"fn":45},"ie":46}"#, // f Nat 7
            r#"{"ie":47,"lam":{"binderInfo":"default","body":46,"name":20,"type":37}}"#, // fun f => @f Nat 7
            // have_impl_val = `have f : poly_id_ty := poly_id_fn; @f`
            r#"{"ie":48,"letE":{"body":34,"name":20,"nondep":true,"type":37,"value":39}}"#,
            // Max.max constant usage (permitted because `max` is level-only):
            r#"{"const":{"name":21,"us":[0]},"ie":49}"#, // Max.{0}
            r#"{"app":{"arg":0,"fn":49},"ie":50}"#, // Max Nat
            r#"{"forallE":{"binderInfo":"default","body":0,"name":24,"type":50},"ie":51}"#,
            r#"{"const":{"name":22,"us":[0]},"ie":52}"#, // Max.max.{0}
            r#"{"app":{"arg":0,"fn":52},"ie":53}"#, // Max.max Nat
            r#"{"app":{"arg":34,"fn":53},"ie":54}"#, // Max.max Nat m
            r#"{"app":{"arg":6,"fn":54},"ie":55}"#, // Max.max Nat m 1
            r#"{"app":{"arg":7,"fn":55},"ie":56}"#, // Max.max Nat m 1 2
            r#"{"ie":57,"lam":{"binderInfo":"default","body":56,"name":24,"type":50}}"#,
            r#"{"def":{"all":[12],"hints":"abbrev","levelParams":[],"name":12,"safety":"safe","type":0,"value":13}}"#,
            r#"{"def":{"all":[13],"hints":"abbrev","levelParams":[],"name":13,"safety":"safe","type":16,"value":23}}"#,
            r#"{"def":{"all":[14],"hints":"abbrev","levelParams":[],"name":14,"safety":"safe","type":0,"value":32}}"#,
            r#"{"def":{"all":[15],"hints":"abbrev","levelParams":[],"name":15,"safety":"safe","type":0,"value":42}}"#,
            r#"{"def":{"all":[16],"hints":"abbrev","levelParams":[],"name":16,"safety":"safe","type":43,"value":47}}"#,
            r#"{"def":{"all":[17],"hints":"abbrev","levelParams":[],"name":17,"safety":"safe","type":37,"value":48}}"#,
            r#"{"def":{"all":[23],"hints":"abbrev","levelParams":[],"name":23,"safety":"safe","type":51,"value":57}}"#,
        ]
        .join("\n")
            + "\n"
    }

    #[test]
    fn rejects_proj_opaque_hints_and_non_explicit_app_heads() {
        // 1. Expr.proj fails closed at parse time.
        let with_proj = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Prod"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":4,"str":{"pre":3,"str":"p"}}"#,
            r#"{"const":{"name":2,"us":[]},"ie":0}"#,
            r#"{"ie":1,"proj":{"idx":0,"struct":0,"typeName":1}}"#,
            r#"{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":0,"value":1}}"#,
        ]
        .join("\n");
        let err = parse_captured_ndjson(&with_proj).unwrap_err();
        assert!(err.contains("Expr.proj"), "unexpected error: {err}");

        // 2. Opaque reducibility hints fail closed at parse time.
        let with_opaque = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"op"}}"#,
            r#"{"const":{"name":1,"us":[]},"ie":0}"#,
            r#"{"ie":1,"natVal":"0"}"#,
            r#"{"def":{"all":[3],"hints":"opaque","levelParams":[],"name":3,"safety":"safe","type":0,"value":1}}"#,
        ]
        .join("\n");
        let err = parse_captured_ndjson(&with_opaque).unwrap_err();
        assert!(err.contains("opaque"), "unexpected error: {err}");

        // 3. LetE application spine head fails closed at stage time.
        let let_head = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"x"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":4,"str":{"pre":3,"str":"lh"}}"#,
            r#"{"const":{"name":1,"us":[]},"ie":0}"#,
            r#"{"ie":1,"natVal":"0"}"#,
            r#"{"bvar":0,"ie":2}"#,
            r#"{"ie":3,"letE":{"body":2,"name":2,"nondep":false,"type":0,"value":1}}"#,
            r#"{"app":{"arg":1,"fn":3},"ie":4}"#,
            r#"{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":0,"value":4}}"#,
        ]
        .join("\n");
        let err = stage_elaboration(
            &parse_captured_ndjson(&let_head).unwrap(),
            &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig::default(),
        )
        .unwrap_err();
        assert!(err.contains("non-identifier application spine head"), "unexpected error: {err}");

        // 4. Over-applied lambda spine fails closed at stage time.
        let over_lam = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"x"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":4,"str":{"pre":3,"str":"ol"}}"#,
            r#"{"const":{"name":1,"us":[]},"ie":0}"#,
            r#"{"ie":1,"natVal":"0"}"#,
            r#"{"bvar":0,"ie":2}"#,
            r#"{"ie":3,"lam":{"binderInfo":"default","body":2,"name":2,"type":0}}"#,
            r#"{"app":{"arg":1,"fn":3},"ie":4}"#,
            r#"{"app":{"arg":1,"fn":4},"ie":5}"#,
            r#"{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":0,"value":5}}"#,
        ]
        .join("\n");
        let err = stage_elaboration(
            &parse_captured_ndjson(&over_lam).unwrap(),
            &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig::default(),
        )
        .unwrap_err();
        assert!(err.contains("over-applied lambda spine"), "unexpected error: {err}");

        // 5. Partially-applied lambda spine stopping before an implicit binder
        // fails closed.
        let partial_impl_lam = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"x"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"a"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":5,"str":{"pre":4,"str":"pl"}}"#,
            r#"{"const":{"name":1,"us":[]},"ie":0}"#,
            r#"{"ie":1,"natVal":"0"}"#,
            r#"{"bvar":0,"ie":2}"#,
            r#"{"ie":3,"lam":{"binderInfo":"implicit","body":2,"name":3,"type":0}}"#,
            r#"{"ie":4,"lam":{"binderInfo":"default","body":3,"name":2,"type":0}}"#,
            r#"{"app":{"arg":1,"fn":4},"ie":5}"#,
            r#"{"def":{"all":[5],"hints":"abbrev","levelParams":[],"name":5,"safety":"safe","type":0,"value":5}}"#,
        ]
        .join("\n");
        let err = stage_elaboration(
            &parse_captured_ndjson(&partial_impl_lam).unwrap(),
            &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig::default(),
        )
        .unwrap_err();
        assert!(err.contains("non-default binder"), "unexpected error: {err}");

        // 6. Duplicate def.levelParams entries fail closed at parse time.
        let dup_lp = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"dl"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[1,1],"name":3,"safety":"safe","type":0,"value":0}}"#,
        ]
        .join("\n");
        let err = parse_captured_ndjson(&dup_lp).unwrap_err();
        assert!(err.contains("duplicate def.levelParams"), "unexpected error: {err}");

        // 7. Undeclared Level.param in def type/value fails closed at stage
        // time.
        let undecl_lp = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"il":1,"param":1}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"ul"}}"#,
            r#"{"ie":0,"sort":1}"#,
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":0}}"#,
        ]
        .join("\n");
        let err = stage_elaboration(
            &parse_captured_ndjson(&undecl_lp).unwrap(),
            &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig::default(),
        )
        .unwrap_err();
        assert!(err.contains("undeclared universe parameter"), "unexpected error: {err}");

        // 8. Reserved Lean level/term keywords rejected as Level.param and
        // def.levelParams, while Expr.const accepts `Nat.max` / `Max.max`.
        for kw in [
            "max",
            "imax",
            "sorry",
            "nat_lit",
            "nomatch",
            "nofun",
            "suffices",
            "from",
            "meta",
            "return",
            "let_fun",
            "coinductive",
            "initialize",
            "builtin_initialize",
            "elab_rules",
            "termination_by",
            "decreasing_by",
        ] {
            let kw_lp = [
                META_LINE.to_owned(),
                format!(r#"{{"in":1,"str":{{"pre":0,"str":"{kw}"}}}}"#),
                r#"{"il":1,"param":1}"#.to_owned(),
                r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#.to_owned(),
                r#"{"in":3,"str":{"pre":2,"str":"kl"}}"#.to_owned(),
                r#"{"ie":0,"sort":1}"#.to_owned(),
                r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[1],"name":3,"safety":"safe","type":0,"value":0}}"#.to_owned(),
            ]
            .join("\n");
            let err = parse_captured_ndjson(&kw_lp).unwrap_err();
            assert!(
                err.contains("invalid or reserved"),
                "keyword `{kw}` should be rejected as Level.param, got: {err}"
            );

            let kw_def_lp = [
                META_LINE.to_owned(),
                format!(r#"{{"in":1,"str":{{"pre":0,"str":"{kw}"}}}}"#),
                r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#.to_owned(),
                r#"{"in":3,"str":{"pre":2,"str":"dlk"}}"#.to_owned(),
                r#"{"ie":0,"sort":0}"#.to_owned(),
                r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[1],"name":3,"safety":"safe","type":0,"value":0}}"#.to_owned(),
            ]
            .join("\n");
            let err2 = parse_captured_ndjson(&kw_def_lp).unwrap_err();
            assert!(
                err2.contains("invalid or reserved"),
                "keyword `{kw}` should be rejected as def.levelParams, got: {err2}"
            );
        }

        // Valid qualified Init / MirAst constructor names (`Nat.max`,
        // `Trusted.MirAst.Mutability.mut`, `Trusted.MirAst.Place.local`) remain
        // permitted.
        let mut_and_max_const = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"max"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":4,"str":{"pre":3,"str":"ok_max"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"Trusted"}}"#,
            r#"{"in":6,"str":{"pre":5,"str":"MirAst"}}"#,
            r#"{"in":7,"str":{"pre":6,"str":"Mutability"}}"#,
            r#"{"in":8,"str":{"pre":7,"str":"mut"}}"#,
            r#"{"in":9,"str":{"pre":6,"str":"Place"}}"#,
            r#"{"in":10,"str":{"pre":9,"str":"local"}}"#,
            r#"{"in":11,"str":{"pre":3,"str":"ok_mut"}}"#,
            r#"{"in":12,"str":{"pre":3,"str":"ok_local"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"const":{"name":2,"us":[]},"ie":1}"#,
            r#"{"const":{"name":8,"us":[]},"ie":2}"#,
            r#"{"const":{"name":10,"us":[]},"ie":3}"#,
            r#"{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":0,"value":1}}"#,
            r#"{"def":{"all":[11],"hints":"abbrev","levelParams":[],"name":11,"safety":"safe","type":0,"value":2}}"#,
            r#"{"def":{"all":[12],"hints":"abbrev","levelParams":[],"name":12,"safety":"safe","type":0,"value":3}}"#,
        ]
        .join("\n");
        assert!(parse_captured_ndjson(&mut_and_max_const).is_ok());
    }

    #[test]
    fn stage_elaboration_revalidates_captured_decl_names_directly() {
        let base = parse_captured_ndjson(&sample_multi_decl_ndjson()).unwrap();
        for bad_name in
            ["Other.x", "Captured.pre.x", "Captured.Shard0", "Captured.mut", "Captured.x\ny"]
        {
            let mut mutated = base.clone();
            mutated.defns[0].raw_name = bad_name.to_owned();
            assert!(
                stage_elaboration(
                    &mutated,
                    &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Single },
                    &[],
                    ShardConfig::default(),
                )
                .is_err(),
                "expected direct stage_elaboration to reject `{bad_name:?}`"
            );
        }
        let mut dup = base.clone();
        dup.defns[1].raw_name = dup.defns[0].raw_name.clone();
        let err = stage_elaboration(
            &dup,
            &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig::default(),
        )
        .unwrap_err();
        assert!(err.contains("duplicate declaration"), "unexpected error: {err}");

        for bad_nat in ["", "01", "1_0", "-5", "1)\n#eval 0", "0xff"] {
            let mut mutated = base.clone();
            mutated.exprs.insert(99_999, NdjsonExpr::NatLit(bad_nat.to_owned()));
            mutated.defns[0].value_expr = 99_999;
            assert!(
                stage_elaboration(
                    &mutated,
                    &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Single },
                    &[],
                    ShardConfig::default(),
                )
                .is_err(),
                "expected direct stage_elaboration to reject invalid NatLit `{bad_nat:?}`"
            );
        }
    }

    fn find_pinned_lean_v4_35_0() -> Option<PathBuf> {
        if let Ok(explicit) = std::env::var("ANNEAL_LEAN") {
            let p = PathBuf::from(explicit);
            if p.is_file() {
                return Some(p);
            }
        }
        if let Ok(home) = std::env::var("HOME") {
            let candidate =
                PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
        None
    }

    #[test]
    fn emitted_sharded_and_rebased_lean_elaborates_under_pinned_lean_v4_35_0() {
        let Some(lean_bin) = find_pinned_lean_v4_35_0() else {
            if std::env::var("ANNEAL_REQUIRE_LEAN").as_deref() == Ok("1") {
                panic!(
                    "ANNEAL_REQUIRE_LEAN=1 is set, but pinned Lean v4.35.0 was not found \
                     via ANNEAL_LEAN or ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"
                );
            }
            return;
        };
        let ver_out = Command::new(&lean_bin)
            .arg("--version")
            .output()
            .expect("failed to query lean --version");
        assert!(ver_out.status.success(), "lean --version failed");
        let ver_str = String::from_utf8_lossy(&ver_out.stdout);
        assert!(ver_str.contains("version 4.35.0"), "expected Lean v4.35.0, got: {ver_str}");
        let parsed = parse_captured_ndjson(&sample_multi_decl_ndjson()).unwrap();
        let implicit_parsed =
            parse_captured_ndjson(&sample_implicit_and_instance_binder_ndjson()).unwrap();
        let tmp = std::env::temp_dir()
            .join(format!("anneal-stage-elab-lean-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();

        let sharded = stage_elaboration(
            &parsed,
            &RebaseTarget::Capture { tu: "main".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig { max_decls_per_shard: 1, max_expr_nodes_per_shard: 1000 },
        )
        .unwrap();
        let dep = stage_elaboration(
            &parsed,
            &RebaseTarget::Dependency { pkg_key: "C_demo_0_1_0".to_owned() },
            &[],
            ShardConfig::default(),
        )
        .unwrap();
        let implicit_tu = stage_elaboration(
            &implicit_parsed,
            &RebaseTarget::Capture { tu: "explicit_spine".to_owned(), phase: CapturePhase::Single },
            &["Init.Core".to_owned()],
            ShardConfig::default(),
        )
        .unwrap();
        let spine_src = &implicit_tu.files["Captured/explicit_spine.lean"];
        assert!(
            spine_src.contains("(@_root_.HAdd.hAdd.{0, 0, 0} @_root_.Nat @_root_.Nat @_root_.Nat"),
            "expected flat @HAdd.hAdd spine, got:\n{spine_src}"
        );
        assert!(
            spine_src.contains("(@_root_.Prod.mk.{0, 0} @_root_.Nat @_root_.Nat"),
            "expected flat @Prod.mk spine, got:\n{spine_src}"
        );
        assert!(
            spine_src.contains("(@_root_.ite.{(0 + 1)} @_root_.Nat @_root_.True"),
            "expected flat @ite spine, got:\n{spine_src}"
        );
        assert!(
            spine_src.contains("(__b0 := @_root_.Nat) (nat_lit 42)"),
            "expected explicit named-arg implicit lambda spine, got:\n{spine_src}"
        );
        assert!(
            spine_src.contains("@(@__b0 @_root_.Nat (nat_lit 7))"),
            "expected @-explicit BVar spine, got:\n{spine_src}"
        );
        assert!(
            spine_src.contains("@(have __b0 : "),
            "expected nondep letE rendered as @(have ...), got:\n{spine_src}"
        );
        assert!(
            spine_src.contains("(@_root_.Max.max.{0} @_root_.Nat @__b0 (nat_lit 1) (nat_lit 2))"),
            "expected Init constant `Max.max` rendered cleanly, got:\n{spine_src}"
        );

        for (rel, content) in
            sharded.files.iter().chain(dep.files.iter()).chain(implicit_tu.files.iter())
        {
            let p = tmp.join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, content).unwrap();
        }

        // Exercise a qualified `.mut` / `.local` inductive constructor constant
        // under real Lean v4.35.0 (`@_root_.TestMirAst.Mutability.mut` /
        // `.local`), matching `Trusted.MirAst.Mutability.mut`.
        let mut_env_src = "-- Test helper module with `.mut` and `.local` constructors.\n\
                           module\n\
                           prelude\n\
                           public import Init.Prelude\n\
                           public import Init.Notation\n\
                           @[expose] public section\n\
                           namespace TestMirAst\n\
                           inductive Mutability where\n\
                             | not\n\
                             | mut\n\
                             | local\n\
                           end TestMirAst\n";
        let mut_env_lean = tmp.join("TestMirAst.lean");
        std::fs::write(&mut_env_lean, mut_env_src).unwrap();
        let mut_env_olean = tmp.join("TestMirAst.olean");
        let mut_env_status = Command::new(&lean_bin)
            .env("LEAN_PATH", &tmp)
            .arg("-R")
            .arg(&tmp)
            .arg("-o")
            .arg(&mut_env_olean)
            .arg(&mut_env_lean)
            .output()
            .expect("failed to invoke lean on TestMirAst.lean");
        assert!(
            mut_env_status.status.success(),
            "lean failed on TestMirAst.lean:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&mut_env_status.stdout),
            String::from_utf8_lossy(&mut_env_status.stderr),
        );

        let mut_ndjson = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"TestMirAst"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Mutability"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"mut"}}"#,
            r#"{"in":4,"str":{"pre":2,"str":"local"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":6,"str":{"pre":5,"str":"use_mut"}}"#,
            r#"{"in":7,"str":{"pre":5,"str":"use_local"}}"#,
            r#"{"const":{"name":2,"us":[]},"ie":0}"#,
            r#"{"const":{"name":3,"us":[]},"ie":1}"#,
            r#"{"const":{"name":4,"us":[]},"ie":2}"#,
            r#"{"def":{"all":[6],"hints":"abbrev","levelParams":[],"name":6,"safety":"safe","type":0,"value":1}}"#,
            r#"{"def":{"all":[7],"hints":"abbrev","levelParams":[],"name":7,"safety":"safe","type":0,"value":2}}"#,
        ]
        .join("\n")
            + "\n";
        let mut_parsed = parse_captured_ndjson(&mut_ndjson).unwrap();
        let mut_emitted = stage_elaboration(
            &mut_parsed,
            &RebaseTarget::Capture { tu: "mut_ctor".to_owned(), phase: CapturePhase::Single },
            &["TestMirAst".to_owned()],
            ShardConfig::default(),
        )
        .unwrap();
        let mut_src = &mut_emitted.files["Captured/mut_ctor.lean"];
        assert!(mut_src.contains("@_root_.TestMirAst.Mutability.mut"));
        assert!(mut_src.contains("@_root_.TestMirAst.Mutability.local"));
        let mut_out_path = tmp.join("Captured/mut_ctor.lean");
        std::fs::create_dir_all(mut_out_path.parent().unwrap()).unwrap();
        std::fs::write(&mut_out_path, mut_src).unwrap();

        // Exercise `ForallE` and `Lam` with `BinderInfo::InstImplicit` over
        // both a concrete non-class type (`Nat`) and a polymorphic type
        // variable (`∀ {α : Type}, ∀ [x : α], α`), which require
        // `set_option checkBinderAnnotations false` to elaborate cleanly.
        let inst_nonclass_ndjson = [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"inst_nat"}}"#,
            r#"{"in":4,"str":{"pre":2,"str":"inst_poly"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"x"}}"#,
            r#"{"in":6,"str":{"pre":0,"str":"alpha"}}"#,
            r#"{"il":1,"succ":0}"#,
            r#"{"const":{"name":1,"us":[]},"ie":0}"#,
            r#"{"bvar":0,"ie":1}"#,
            r#"{"forallE":{"binderInfo":"instImplicit","body":0,"name":5,"type":0},"ie":2}"#,
            r#"{"ie":3,"lam":{"binderInfo":"instImplicit","body":1,"name":5,"type":0}}"#,
            r#"{"ie":4,"sort":1}"#,
            r#"{"bvar":1,"ie":5}"#,
            r#"{"forallE":{"binderInfo":"instImplicit","body":5,"name":5,"type":1},"ie":6}"#,
            r#"{"forallE":{"binderInfo":"implicit","body":6,"name":6,"type":4},"ie":7}"#,
            r#"{"ie":8,"lam":{"binderInfo":"instImplicit","body":1,"name":5,"type":1}}"#,
            r#"{"ie":9,"lam":{"binderInfo":"implicit","body":8,"name":6,"type":4}}"#,
            r#"{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":2,"value":3}}"#,
            r#"{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":7,"value":9}}"#,
        ]
        .join("\n")
            + "\n";
        let inst_parsed = parse_captured_ndjson(&inst_nonclass_ndjson).unwrap();
        let inst_emitted = stage_elaboration(
            &inst_parsed,
            &RebaseTarget::Capture { tu: "inst_nonclass".to_owned(), phase: CapturePhase::Single },
            &[],
            ShardConfig::default(),
        )
        .unwrap();
        let inst_src = &inst_emitted.files["Captured/inst_nonclass.lean"];
        assert!(inst_src.contains("set_option checkBinderAnnotations false"));
        assert!(inst_src.contains("(∀ [__b0 : @_root_.Nat], @_root_.Nat)"));
        assert!(inst_src.contains("(∀ {__b0 : (Sort (0 + 1))}, (∀ [__b1 : @__b0], @__b0))"));
        let inst_out_path = tmp.join("Captured/inst_nonclass.lean");
        std::fs::create_dir_all(inst_out_path.parent().unwrap()).unwrap();
        std::fs::write(&inst_out_path, inst_src).unwrap();

        // Compile shards in topological order, root `Captured.lean`,
        // `Deps/C_demo_0_1_0/Captured.lean`, explicit-spine module,
        // `.mut`/`.local` constructor module, and non-class `instImplicit`.
        for rel in [
            "Captured/Shard0.lean",
            "Captured/Shard1.lean",
            "Captured/Shard2.lean",
            "Captured.lean",
            "Deps/C_demo_0_1_0/Captured.lean",
            "Captured/explicit_spine.lean",
            "Captured/mut_ctor.lean",
            "Captured/inst_nonclass.lean",
        ] {
            let src_path = tmp.join(rel);
            let olean_path = tmp.join(rel.strip_suffix(".lean").unwrap()).with_extension("olean");
            let status = Command::new(&lean_bin)
                .env("LEAN_PATH", &tmp)
                .arg("-R")
                .arg(&tmp)
                .arg("-o")
                .arg(&olean_path)
                .arg(&src_path)
                .output()
                .expect("failed to invoke lean");
            assert!(
                status.status.success(),
                "lean failed on {rel}:\nstdout: {}\nstderr: {}",
                String::from_utf8_lossy(&status.stdout),
                String::from_utf8_lossy(&status.stderr),
            );
        }

        let _ = std::fs::remove_dir_all(&tmp);
    }
}
