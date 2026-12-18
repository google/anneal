// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! External evidence records (`anneal-external-evidence/1`), four-axis
//! assurance algebra, digest-chained composite claims
//! (`anneal-composite-claim/1`), census tier projection, and statement
//! rendering.

use std::collections::{BTreeMap, BTreeSet};

use crate::{
    sha256::{json_quote, sha256_hex},
    spec_core::StateBridgeMode,
};

pub const EXTERNAL_EVIDENCE_SCHEMA: &str = "anneal-external-evidence/1";
pub const COMPOSITE_CLAIM_SCHEMA: &str = "anneal-composite-claim/1";
pub const LEAN_KERNEL_COMPONENT: &str = "lean-kernel";

/// Returns true iff the whole identifier OR any `@`-separated part of `id`,
/// after keeping ASCII letters only or folding digit look-alikes (`0->o`,
/// `1->l`, `3->e`, `4->a`, `5->s`, `7->t`), contains both `lean` and `kernel`.
pub fn is_reserved_kernel_identity(id: &str) -> bool {
    let matches_kernel = |part: &str| -> bool {
        let alpha_only: String = part
            .chars()
            .filter(|c| c.is_ascii_alphabetic())
            .map(|c| c.to_ascii_lowercase())
            .collect();
        let folded: String = part
            .chars()
            .filter_map(|c| match c.to_ascii_lowercase() {
                '0' => Some('o'),
                '1' => Some('l'),
                '3' => Some('e'),
                '4' => Some('a'),
                '5' => Some('s'),
                '7' => Some('t'),
                ch if ch.is_ascii_alphabetic() => Some(ch),
                _ => None,
            })
            .collect();
        (alpha_only.contains("lean") && alpha_only.contains("kernel"))
            || (folded.contains("lean") && folded.contains("kernel"))
    };
    let trimmed = id.trim();
    matches_kernel(trimmed) || trimmed.split('@').any(matches_kernel)
}

/// Validates a safe path/version segment: starts and ends with `[a-z0-9]`,
/// interior separators `[._-]` never consecutive.
pub fn validate_safe_path_segment(name: &str, label: &str) -> Result<(), String> {
    let bytes = name.as_bytes();
    if bytes.is_empty()
        || !bytes[0].is_ascii_lowercase() && !bytes[0].is_ascii_digit()
        || !bytes[bytes.len() - 1].is_ascii_lowercase() && !bytes[bytes.len() - 1].is_ascii_digit()
    {
        return Err(format!("invalid {label} `{name}`"));
    }
    let mut prev_sep = false;
    for &b in bytes {
        let is_alnum = b.is_ascii_lowercase() || b.is_ascii_digit();
        let is_sep = matches!(b, b'.' | b'_' | b'-');
        if !is_alnum && !is_sep {
            return Err(format!("invalid {label} `{name}`"));
        }
        if is_sep && prev_sep {
            return Err(format!("invalid {label} `{name}`"));
        }
        prev_sep = is_sep;
    }
    Ok(())
}

/// Validates a safe adapter/component identifier: `<seg>` or `<seg>@<seg>`,
/// where each `<seg>` satisfies `validate_safe_path_segment`.
pub fn validate_safe_component_name(name: &str, label: &str) -> Result<(), String> {
    let mut parts = name.split('@');
    let first = parts.next().unwrap_or("");
    validate_safe_path_segment(first, label)?;
    if let Some(second) = parts.next() {
        validate_safe_path_segment(second, label)?;
    }
    if parts.next().is_some() {
        return Err(format!("invalid {label} `{name}`"));
    }
    Ok(())
}

/// Validates a safe statement label (`property`, clause name, bound key):
/// non-empty ASCII `[A-Za-z0-9_.:/-]` (no whitespace, commas, or quotes).
pub fn validate_safe_label(s: &str, label: &str) -> Result<(), String> {
    if s.is_empty()
        || !s.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | ':' | '/' | '-'))
    {
        return Err(format!("invalid {label} `{s}`"));
    }
    Ok(())
}

/// Validates a strict SHA-256 digest token (`sha256:<64 lowercase hex>`).
pub fn validate_safe_digest(s: &str, label: &str) -> Result<(), String> {
    let rest = s.strip_prefix("sha256:").ok_or_else(|| format!("invalid {label} `{s}`"))?;
    if rest.len() != 64 || !rest.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(format!("invalid {label} `{s}`"));
    }
    Ok(())
}

/// Classification of sampled evidence carried inside `Coverage::Sampled`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SampledKind {
    FuzzOnly,
    RuntimeChecks,
    RuntimeChecksAndFuzz,
}

impl SampledKind {
    pub fn as_str(self) -> &'static str {
        match self {
            SampledKind::FuzzOnly => "fuzz_only",
            SampledKind::RuntimeChecks => "runtime_checks",
            SampledKind::RuntimeChecksAndFuzz => "runtime_checks_and_fuzz",
        }
    }

    pub fn combine(self, other: Self) -> Self {
        match (self, other) {
            (SampledKind::FuzzOnly, _) | (_, SampledKind::FuzzOnly) => SampledKind::FuzzOnly,
            (SampledKind::RuntimeChecks, _) | (_, SampledKind::RuntimeChecks) => {
                SampledKind::RuntimeChecks
            }
            (SampledKind::RuntimeChecksAndFuzz, SampledKind::RuntimeChecksAndFuzz) => {
                SampledKind::RuntimeChecksAndFuzz
            }
        }
    }
}

/// Coverage axis ordered weakest to strongest:
/// `Sampled < ExhaustiveWithin(bounds) < Universal`.
/// `Sampled` preserves optional `bounds` and sorted `generators` so
/// `Coverage::combine` is commutative and retains finite bounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Coverage {
    Sampled {
        samples: u64,
        generators: BTreeSet<String>,
        kind: SampledKind,
        bounds: BTreeMap<String, i64>,
    },
    ExhaustiveWithin {
        bounds: BTreeMap<String, i64>,
    },
    Universal,
}

impl Coverage {
    pub fn sampled_single(samples: u64, generator: impl Into<String>, kind: SampledKind) -> Self {
        Coverage::Sampled {
            samples,
            generators: BTreeSet::from([generator.into()]),
            kind,
            bounds: BTreeMap::new(),
        }
    }

    pub fn rank(&self) -> u8 {
        match self {
            Coverage::Sampled { .. } => 0,
            Coverage::ExhaustiveWithin { .. } => 1,
            Coverage::Universal => 2,
        }
    }

    pub fn is_sampled(&self) -> bool {
        matches!(self, Coverage::Sampled { .. })
    }

    pub fn phrase(&self) -> String {
        match self {
            Coverage::Sampled { samples, generators, bounds, .. } => {
                let gens: Vec<&str> = generators.iter().map(String::as_str).collect();
                let mut base = format!("{samples} sampled inputs ({})", gens.join(", "));
                if !bounds.is_empty() {
                    let b: Vec<String> = bounds.iter().map(|(k, v)| format!("{k} = {v}")).collect();
                    base.push_str(&format!(" within ({})", b.join(", ")));
                }
                base
            }
            Coverage::ExhaustiveWithin { bounds } => {
                let parts: Vec<String> = bounds.iter().map(|(k, v)| format!("{k} = {v}")).collect();
                if parts.is_empty() {
                    "bounded configuration".to_string()
                } else {
                    format!("bounded configuration ({})", parts.join(", "))
                }
            }
            Coverage::Universal => "all inputs".to_string(),
        }
    }

    pub fn to_canonical_json(&self) -> String {
        let fmt_b = |bs: &BTreeMap<String, i64>| {
            bs.iter().map(|(k, v)| format!("{}:{v}", json_quote(k))).collect::<Vec<_>>().join(",")
        };
        match self {
            Coverage::Sampled { samples, generators, kind, bounds } => {
                let gens: Vec<String> = generators.iter().map(|g| json_quote(g)).collect();
                format!(
                    "{{\"kind\":\"sampled\",\"samples\":{samples},\"generators\":[{}],\"sampled_kind\":{},\"bounds\":{{{}}}}}",
                    gens.join(","), json_quote(kind.as_str()), fmt_b(bounds)
                )
            }
            Coverage::ExhaustiveWithin { bounds } => {
                format!("{{\"kind\":\"exhaustive_within\",\"bounds\":{{{}}}}}", fmt_b(bounds))
            }
            Coverage::Universal => "{\"kind\":\"universal\"}".to_string(),
        }
    }

    pub fn combine(&self, other: &Coverage) -> Coverage {
        match (self, other) {
            (
                Coverage::Sampled { samples: s1, generators: g1, kind: k1, bounds: b1 },
                Coverage::Sampled { samples: s2, generators: g2, kind: k2, bounds: b2 },
            ) => {
                let mut generators = g1.clone();
                generators.extend(g2.iter().cloned());
                Coverage::Sampled {
                    samples: (*s1).min(*s2),
                    generators,
                    kind: k1.combine(*k2),
                    bounds: merge_bounds(b1, b2),
                }
            }
            (
                Coverage::Sampled { samples, generators, kind, bounds },
                Coverage::ExhaustiveWithin { bounds: eb },
            )
            | (
                Coverage::ExhaustiveWithin { bounds: eb },
                Coverage::Sampled { samples, generators, kind, bounds },
            ) => Coverage::Sampled {
                samples: *samples,
                generators: generators.clone(),
                kind: *kind,
                bounds: merge_bounds(bounds, eb),
            },
            (Coverage::Sampled { samples, generators, kind, bounds }, Coverage::Universal)
            | (Coverage::Universal, Coverage::Sampled { samples, generators, kind, bounds }) => {
                Coverage::Sampled {
                    samples: *samples,
                    generators: generators.clone(),
                    kind: *kind,
                    bounds: bounds.clone(),
                }
            }
            (
                Coverage::ExhaustiveWithin { bounds: b1 },
                Coverage::ExhaustiveWithin { bounds: b2 },
            ) => Coverage::ExhaustiveWithin { bounds: merge_bounds(b1, b2) },
            (Coverage::ExhaustiveWithin { bounds }, Coverage::Universal)
            | (Coverage::Universal, Coverage::ExhaustiveWithin { bounds }) => {
                Coverage::ExhaustiveWithin { bounds: bounds.clone() }
            }
            (Coverage::Universal, Coverage::Universal) => Coverage::Universal,
        }
    }
}

fn merge_bounds(b1: &BTreeMap<String, i64>, b2: &BTreeMap<String, i64>) -> BTreeMap<String, i64> {
    let mut merged = b1.clone();
    for (k, v) in b2 {
        merged.entry(k.clone()).and_modify(|cur| *cur = (*cur).min(*v)).or_insert(*v);
    }
    merged
}

/// Target axis: exported model check vs. real Rust implementation execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TargetKind {
    ModelOnly,
    Implementation,
}

impl TargetKind {
    pub fn as_str(self) -> &'static str {
        match self {
            TargetKind::ModelOnly => "model_only",
            TargetKind::Implementation => "implementation",
        }
    }
}

/// Specification link connecting the checked artifact back to its authored
/// digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpecLink {
    SameSpec { digest: String },
    Exported { from: String, to: String, exporter: String },
    Refines { from: String, to: String, link_ref: String },
}

impl SpecLink {
    pub fn to_canonical_json(&self) -> String {
        match self {
            SpecLink::SameSpec { digest } => {
                format!("{{\"kind\":\"same_spec\",\"digest\":{}}}", json_quote(digest))
            }
            SpecLink::Exported { from, to, exporter } => format!(
                "{{\"kind\":\"exported\",\"from\":{},\"to\":{},\"exporter\":{}}}",
                json_quote(from),
                json_quote(to),
                json_quote(exporter)
            ),
            SpecLink::Refines { from, to, link_ref } => format!(
                "{{\"kind\":\"refines\",\"from\":{},\"to\":{},\"link_ref\":{}}}",
                json_quote(from),
                json_quote(to),
                json_quote(link_ref)
            ),
        }
    }
}

/// Non-vacuity axis result (`shown` or `not_shown`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VacuityAxis {
    pub shown: bool,
    pub detail: String,
}

/// Two-axis non-vacuity record (habitation + discrimination).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NonVacuity {
    pub habitation: VacuityAxis,
    pub discrimination: VacuityAxis,
}

/// Outcome of a single tool run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Pass,
    Violated,
    Incomplete,
}

impl Outcome {
    pub fn as_str(self) -> &'static str {
        match self {
            Outcome::Pass => "pass",
            Outcome::Violated => "violated",
            Outcome::Incomplete => "incomplete",
        }
    }
}

/// Replay status attached when `outcome == Outcome::Violated`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayStatus {
    Reproduced,
    Unsupported,
}

impl ReplayStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            ReplayStatus::Reproduced => "reproduced",
            ReplayStatus::Unsupported => "unsupported",
        }
    }
}

/// Obligations census tier (weakest first), extending the existing 8 tiers
/// with a proposed `ExternallyChecked` tier between `CheckedFuzz` and
/// `EnvelopeMinted`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CensusTier {
    Uncontracted,
    Deferred,
    Assumed,
    RuntimeChecked,
    CheckedFuzz,
    ExternallyChecked,
    EnvelopeMinted,
    ProvenConditional,
    ProvenClosed,
}

impl CensusTier {
    pub fn as_str(self) -> &'static str {
        match self {
            CensusTier::Uncontracted => "Uncontracted",
            CensusTier::Deferred => "Deferred",
            CensusTier::Assumed => "Assumed",
            CensusTier::RuntimeChecked => "RuntimeChecked",
            CensusTier::CheckedFuzz => "CheckedFuzz",
            CensusTier::ExternallyChecked => "ExternallyChecked",
            CensusTier::EnvelopeMinted => "EnvelopeMinted",
            CensusTier::ProvenConditional => "ProvenConditional",
            CensusTier::ProvenClosed => "ProvenClosed",
        }
    }
}

/// Content-addressed external evidence sidecar (`anneal-external-evidence/1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExternalEvidenceRecord {
    pub schema: String,
    pub tool_name: String,
    pub tool_version: String,
    pub adapter: String,
    pub subject_kind: String,
    pub spec_digest: String,
    pub sources: BTreeMap<String, String>,
    pub cfg: Vec<String>,
    pub target: TargetKind,
    pub state_projection: Option<StateBridgeMode>,
    pub property: String,
    pub clauses_checked: Vec<String>,
    pub clauses_unchecked: Vec<(String, String)>,
    pub coverage: Coverage,
    pub trusted_components: Vec<String>,
    pub spec_link: SpecLink,
    pub non_vacuity: NonVacuity,
    pub outcome: Outcome,
    pub replay_status: Option<ReplayStatus>,
    pub proposed_tier: Option<CensusTier>,
    pub reproduce: String,
}

impl ExternalEvidenceRecord {
    /// Checks freshness: `sources` is non-empty and matches `live_sources`
    /// exactly, and `spec_digest` matches `live_spec_digest`.
    pub fn is_fresh(
        &self,
        live_spec_digest: &str,
        live_sources: &BTreeMap<String, String>,
    ) -> bool {
        !self.sources.is_empty()
            && self.spec_digest == live_spec_digest
            && &self.sources == live_sources
    }

    /// Returns the effective trusted component set, always including the tool
    /// identity, adapter identity, and any link exporter.
    pub fn effective_trusted(&self) -> BTreeSet<String> {
        let mut set: BTreeSet<String> = self.trusted_components.iter().cloned().collect();
        if !self.tool_name.is_empty() {
            let tool_id = if self.tool_version.is_empty() {
                self.tool_name.clone()
            } else {
                format!("{}@{}", self.tool_name, self.tool_version)
            };
            set.insert(tool_id);
        }
        if !self.adapter.is_empty() {
            set.insert(self.adapter.clone());
        }
        if let SpecLink::Exported { exporter, .. } = &self.spec_link {
            if !exporter.is_empty() {
                set.insert(exporter.clone());
            }
        }
        set
    }

    /// Exhaustively serializes every field of `ExternalEvidenceRecord` into
    /// canonical `anneal-external-evidence/1` JSON.
    pub fn to_canonical_json(&self) -> String {
        let ExternalEvidenceRecord {
            schema,
            tool_name,
            tool_version,
            adapter,
            subject_kind,
            spec_digest,
            sources,
            cfg,
            target,
            state_projection,
            property,
            clauses_checked,
            clauses_unchecked,
            coverage,
            trusted_components,
            spec_link,
            non_vacuity,
            outcome,
            replay_status,
            proposed_tier,
            reproduce,
        } = self;
        let sources_json: Vec<String> = sources
            .iter()
            .map(|(p, h)| format!("{{\"path\":{},\"sha256\":{}}}", json_quote(p), json_quote(h)))
            .collect();
        let cfg_json: Vec<String> = cfg.iter().map(|c| json_quote(c)).collect();
        let checked_json: Vec<String> = clauses_checked.iter().map(|c| json_quote(c)).collect();
        let unchecked_json: Vec<String> = clauses_unchecked
            .iter()
            .map(|(c, r)| format!("{{\"clause\":{},\"reason\":{}}}", json_quote(c), json_quote(r)))
            .collect();
        let trusted_json: Vec<String> = trusted_components.iter().map(|c| json_quote(c)).collect();
        let proj = state_projection.map_or_else(|| "null".to_string(), |m| json_quote(m.as_str()));
        let replay = replay_status.map_or_else(|| "null".to_string(), |r| json_quote(r.as_str()));
        let tier = proposed_tier.map_or_else(|| "null".to_string(), |t| json_quote(t.as_str()));
        let hab_s = if non_vacuity.habitation.shown { "shown" } else { "not_shown" };
        let disc_s = if non_vacuity.discrimination.shown { "shown" } else { "not_shown" };
        format!(
            concat!(
                "{{\"schema\":{},\"tool\":{{\"name\":{},\"version\":{},\"adapter\":{}}},",
                "\"subject\":{{\"kind\":{},\"spec_digest\":{},\"sources\":[{}],",
                "\"cfg\":[{}],\"target\":{},\"state_projection\":{}}},",
                "\"claim\":{{\"property\":{},\"clauses_checked\":[{}],\"clauses_unchecked\":[{}]}},",
                "\"coverage\":{},\"trust\":{{\"components\":[{}]}},\"spec_link\":{},",
                "\"non_vacuity\":{{\"habitation\":{{\"status\":{},\"detail\":{}}},",
                "\"discrimination\":{{\"status\":{},\"detail\":{}}}}},",
                "\"outcome\":{},\"replay_status\":{},\"proposed_tier\":{},\"reproduce\":{}}}"
            ),
            json_quote(schema), json_quote(tool_name), json_quote(tool_version),
            json_quote(adapter), json_quote(subject_kind), json_quote(spec_digest),
            sources_json.join(","), cfg_json.join(","), json_quote(target.as_str()),
            proj, json_quote(property), checked_json.join(","), unchecked_json.join(","),
            coverage.to_canonical_json(), trusted_json.join(","),
            spec_link.to_canonical_json(), json_quote(hab_s),
            json_quote(&non_vacuity.habitation.detail), json_quote(disc_s),
            json_quote(&non_vacuity.discrimination.detail), json_quote(outcome.as_str()),
            replay, tier, json_quote(reproduce),
        )
    }

    /// Content-addressed sidecar relative path:
    /// `external-evidence/<tool>/<record_sha256>.json`. Fails closed if
    /// `tool_name` contains path-traversal or disallowed characters.
    pub fn sidecar_rel_path(&self) -> Result<String, String> {
        validate_safe_path_segment(&self.tool_name, "tool.name")?;
        let digest = sha256_hex(self.to_canonical_json().as_bytes());
        Ok(format!("external-evidence/{}/{digest}.json", self.tool_name))
    }

    /// Renders an honest statement sentence for a validated passing record.
    pub fn render_statement(&self) -> Result<String, String> {
        if self.outcome != Outcome::Pass {
            return Err(format!(
                "cannot render passing statement for outcome `{}`",
                self.outcome.as_str()
            ));
        }
        validate_external_record(self, true)?;
        if matches!(self.spec_link, SpecLink::Refines { .. }) {
            return Err(
                "cannot render unqualified standalone statement for undischarged `refines` link; compose via `combine_composite`"
                    .to_string(),
            );
        }
        let trusted: Vec<String> =
            self.effective_trusted().into_iter().map(|c| format!("external:{c}")).collect();
        let target_note = match self.target {
            TargetKind::ModelOnly => " over the exported model",
            TargetKind::Implementation => "",
        };
        let unchecked_note = if self.clauses_unchecked.is_empty() {
            String::new()
        } else {
            let names: Vec<&str> = self.clauses_unchecked.iter().map(|(c, _)| c.as_str()).collect();
            format!(" (unchecked clauses: {})", names.join(", "))
        };
        Ok(format!(
            "{} holds for {}{} as checked by {}{}",
            self.property,
            self.coverage.phrase(),
            target_note,
            trusted.join(", "),
            unchecked_note
        ))
    }
}

fn validate_spec_link(spec_digest: &str, link: &SpecLink) -> Result<(), String> {
    validate_safe_digest(spec_digest, "spec_digest")?;
    match link {
        SpecLink::SameSpec { digest } => {
            validate_safe_digest(digest, "same_spec.digest")?;
            if digest != spec_digest {
                return Err(format!(
                    "same_spec digest `{digest}` mismatches spec_digest `{spec_digest}`"
                ));
            }
        }
        SpecLink::Exported { from, to, exporter } => {
            validate_safe_digest(from, "exported.from")?;
            validate_safe_digest(to, "exported.to")?;
            if from != spec_digest {
                return Err(format!(
                    "exported.from `{from}` mismatches spec_digest `{spec_digest}`"
                ));
            }
            validate_safe_component_name(exporter, "exported.exporter")?;
            if is_reserved_kernel_identity(exporter) {
                return Err(
                    "exported.exporter must be a non-empty non-kernel component".to_string()
                );
            }
        }
        SpecLink::Refines { from, to, link_ref } => {
            validate_safe_digest(from, "refines.from")?;
            validate_safe_digest(to, "refines.to")?;
            if from != spec_digest || from == to {
                return Err("invalid refines link endpoints".to_string());
            }
            validate_safe_label(link_ref, "refines.link_ref")?;
        }
    }
    Ok(())
}

fn compute_projected_tier_unchecked(rec: &ExternalEvidenceRecord) -> Option<CensusTier> {
    if rec.outcome != Outcome::Pass || rec.target != TargetKind::Implementation {
        return None;
    }
    if matches!(rec.spec_link, SpecLink::Refines { .. }) {
        return None;
    }
    if !rec.clauses_unchecked.is_empty() {
        return None;
    }
    match rec.coverage {
        Coverage::Sampled { kind: SampledKind::FuzzOnly, .. } => None,
        Coverage::Sampled { kind: SampledKind::RuntimeChecks, .. } => {
            Some(CensusTier::RuntimeChecked)
        }
        Coverage::Sampled { kind: SampledKind::RuntimeChecksAndFuzz, .. } => {
            Some(CensusTier::CheckedFuzz)
        }
        Coverage::ExhaustiveWithin { .. } | Coverage::Universal => {
            Some(CensusTier::ExternallyChecked)
        }
    }
}

/// Validates an external evidence record against schema, safe path/component
/// names, effective-trust `lean-kernel` impersonation checks, link
/// well-formedness, proposed-tier consistency, and tiered non-vacuity gates.
pub fn validate_external_record(
    rec: &ExternalEvidenceRecord,
    require_discrimination: bool,
) -> Result<(), String> {
    if rec.schema != EXTERNAL_EVIDENCE_SCHEMA {
        return Err(format!("invalid schema `{}`", rec.schema));
    }
    validate_safe_path_segment(&rec.tool_name, "tool.name")?;
    if !rec.tool_version.is_empty() {
        validate_safe_path_segment(&rec.tool_version, "tool.version")?;
    }
    validate_safe_component_name(&rec.adapter, "tool.adapter")?;
    validate_safe_label(&rec.subject_kind, "subject.kind")?;
    validate_safe_label(&rec.property, "claim.property")?;
    for c in &rec.clauses_checked {
        validate_safe_label(c, "claim.clauses_checked entry")?;
    }
    for (c, _) in &rec.clauses_unchecked {
        validate_safe_label(c, "claim.clauses_unchecked entry")?;
    }
    match &rec.coverage {
        Coverage::Sampled { generators, bounds, .. } => {
            if generators.is_empty() {
                return Err("sampled coverage requires non-empty generator names".to_string());
            }
            for g in generators {
                validate_safe_component_name(g, "coverage.generators entry")?;
                if is_reserved_kernel_identity(g) {
                    return Err(format!("generator cannot claim kernel identity `{g}`"));
                }
            }
            for k in bounds.keys() {
                validate_safe_label(k, "coverage.bounds key")?;
            }
        }
        Coverage::ExhaustiveWithin { bounds } => {
            for k in bounds.keys() {
                validate_safe_label(k, "coverage.bounds key")?;
            }
        }
        Coverage::Universal => {}
    }
    if rec.trusted_components.is_empty() {
        return Err("trust.components must be non-empty".to_string());
    }
    for comp in &rec.trusted_components {
        validate_safe_component_name(comp, "trust.components entry")?;
    }
    // Validate the ENTIRE effective trusted set (tool_name, adapter, exporter,
    // and declared components) against safe charset and kernel impersonation.
    for comp in rec.effective_trusted() {
        validate_safe_component_name(&comp, "effective trusted component")?;
        if is_reserved_kernel_identity(&comp) {
            return Err(format!("external record cannot claim reserved kernel identity `{comp}`"));
        }
    }
    validate_spec_link(&rec.spec_digest, &rec.spec_link)?;
    for (path, sha) in &rec.sources {
        validate_safe_label(path, "subject.sources path")?;
        if path.starts_with('/') || path.contains("..") {
            return Err(format!("subject.sources path `{path}` must be relative"));
        }
        validate_safe_digest(sha, "subject.sources sha256")?;
    }

    if rec.outcome == Outcome::Violated && rec.replay_status.is_none() {
        return Err("violated outcome requires explicit replay_status".to_string());
    }
    if rec.outcome != Outcome::Violated && rec.replay_status.is_some() {
        return Err(format!(
            "replay_status is only permitted for violated outcomes, got `{}`",
            rec.outcome.as_str()
        ));
    }
    if rec.outcome == Outcome::Pass {
        if let Coverage::Sampled { samples: 0, .. } = rec.coverage {
            return Err("passing sampled record requires samples > 0".to_string());
        }
        if rec.sources.is_empty() {
            return Err("passing record requires non-empty subject.sources".to_string());
        }
        if rec.clauses_checked.is_empty() {
            return Err("passing record requires non-empty claim.clauses_checked".to_string());
        }
        if !rec.non_vacuity.habitation.shown {
            return Err("habitation is not_shown; passing record cannot be counted".to_string());
        }
        if require_discrimination && !rec.non_vacuity.discrimination.shown {
            return Err(
                "discrimination is not_shown; required for statements and reports".to_string()
            );
        }
    }
    if let Some(tier) = rec.proposed_tier {
        if matches!(tier, CensusTier::ProvenConditional | CensusTier::ProvenClosed) {
            return Err(format!("external record cannot map to proof tier {tier:?}"));
        }
        let expected = compute_projected_tier_unchecked(rec);
        if expected != Some(tier) {
            return Err(format!(
                "proposed_tier {tier:?} does not match projected tier {expected:?}"
            ));
        }
    }
    Ok(())
}

/// Projects a validated, fresh, passing implementation-targeted external
/// record (with zero unchecked clauses) into its obligations census tier.
pub fn project_census_tier(
    rec: &ExternalEvidenceRecord,
    live_spec_digest: &str,
    live_sources: &BTreeMap<String, String>,
    require_discrimination: bool,
) -> Option<CensusTier> {
    if !rec.is_fresh(live_spec_digest, live_sources) {
        return None;
    }
    if validate_external_record(rec, require_discrimination).is_err() {
        return None;
    }
    compute_projected_tier_unchecked(rec)
}

/// Input component to `combine_composite`: either a kernel-checked Lean receipt
/// summary or an external evidence sidecar.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClaimPart {
    LeanReceipt {
        spec_digest: String,
        target: TargetKind,
        spec_link: SpecLink,
        non_vacuity: NonVacuity,
        property: String,
    },
    External(ExternalEvidenceRecord),
}

impl ClaimPart {
    pub fn property(&self) -> &str {
        match self {
            ClaimPart::LeanReceipt { property, .. } => property,
            ClaimPart::External(rec) => &rec.property,
        }
    }
}

/// Combined composite claim manifest (`anneal-composite-claim/1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompositeClaim {
    pub schema: String,
    pub subject_digest: String,
    pub property: String,
    pub coverage: Coverage,
    pub trusted_components: BTreeSet<String>,
    pub target: TargetKind,
    pub unchecked_clauses: Vec<(String, String)>,
    pub habitation_shown: bool,
    pub discrimination_shown: bool,
    pub is_kernel_checked: bool,
}

impl CompositeClaim {
    /// Renders an honest composite statement gated on both habitation and
    /// discrimination, re-validating every field invariant (preventing direct
    /// struct-mutation laundering) and disclosing unchecked clauses explicitly.
    pub fn render_statement(&self) -> Result<String, String> {
        if self.schema != COMPOSITE_CLAIM_SCHEMA {
            return Err(format!("invalid composite schema `{}`", self.schema));
        }
        validate_safe_digest(&self.subject_digest, "composite subject_digest")?;
        validate_safe_label(&self.property, "composite property")?;
        match &self.coverage {
            Coverage::Sampled { samples, generators, bounds, .. } => {
                if *samples == 0 {
                    return Err("composite sampled coverage requires samples > 0".to_string());
                }
                if generators.is_empty() {
                    return Err(
                        "composite sampled coverage requires non-empty generators".to_string()
                    );
                }
                for g in generators {
                    validate_safe_component_name(g, "composite coverage.generators entry")?;
                    if is_reserved_kernel_identity(g) {
                        return Err(format!("generator cannot claim kernel identity `{g}`"));
                    }
                }
                for k in bounds.keys() {
                    validate_safe_label(k, "composite coverage.bounds key")?;
                }
            }
            Coverage::ExhaustiveWithin { bounds } => {
                for k in bounds.keys() {
                    validate_safe_label(k, "composite coverage.bounds key")?;
                }
            }
            Coverage::Universal => {}
        }
        if self.trusted_components.is_empty() {
            return Err("composite trusted_components must be non-empty".to_string());
        }
        for c in &self.trusted_components {
            validate_safe_component_name(c, "composite trusted_components entry")?;
            if c != LEAN_KERNEL_COMPONENT && is_reserved_kernel_identity(c) {
                return Err(format!("composite cannot claim forged kernel identity `{c}`"));
            }
        }
        for (c, _) in &self.unchecked_clauses {
            validate_safe_label(c, "composite unchecked_clauses entry")?;
        }
        if self.is_kernel_checked
            && !(self.target == TargetKind::Implementation
                && self.coverage == Coverage::Universal
                && self.unchecked_clauses.is_empty()
                && self.trusted_components.len() == 1
                && self.trusted_components.contains(LEAN_KERNEL_COMPONENT))
        {
            return Err(
                "is_kernel_checked requires universal implementation claim trusted only by lean-kernel with no unchecked clauses"
                    .to_string(),
            );
        }
        if !self.habitation_shown || !self.discrimination_shown {
            return Err(
                "composite statement requires both habitation and discrimination shown".to_string()
            );
        }
        let scope = match self.target {
            TargetKind::ModelOnly => "model_only",
            TargetKind::Implementation => "implementation",
        };
        let checker_phrase = if self.is_kernel_checked {
            "as kernel-checked by lean-kernel".to_string()
        } else {
            let tagged: Vec<String> =
                self.trusted_components
                    .iter()
                    .map(|c| {
                        if c == LEAN_KERNEL_COMPONENT {
                            c.clone()
                        } else {
                            format!("external:{c}")
                        }
                    })
                    .collect();
            format!("as checked by {}", tagged.join(", "))
        };
        let unchecked_note = if self.unchecked_clauses.is_empty() {
            String::new()
        } else {
            let names: Vec<&str> = self.unchecked_clauses.iter().map(|(c, _)| c.as_str()).collect();
            format!(" (unchecked clauses: {})", names.join(", "))
        };
        Ok(format!(
            "{} [{}] holds for {} ({scope}) {checker_phrase}{unchecked_note}",
            self.property,
            self.subject_digest,
            self.coverage.phrase(),
        ))
    }
}

/// Combines evidence parts under the four-axis assurance algebra.
///
/// Enforces:
/// - `property` must match at least one component part's property;
/// - link well-formedness on every `LeanReceipt` and `External` part;
/// - single implementation digest and exact set equality between `refines.to`
///   targets and `model_only` digests in mixed composites (plus non-sampled
///   model coverage);
/// - `is_kernel_checked` only when EVERY part is a `LeanReceipt` with universal
///   coverage, implementation target, habitation, and kernel-only trust.
pub fn combine_composite(
    property: impl Into<String>,
    parts: &[ClaimPart],
    require_discrimination: bool,
) -> Result<CompositeClaim, String> {
    if parts.is_empty() {
        return Err("composite claim requires at least one part".to_string());
    }
    let prop = property.into();
    if !parts.iter().any(|p| p.property() == prop) {
        return Err(format!("composite property `{prop}` matches no component part"));
    }

    let (mut model_parts, mut impl_parts) = (Vec::new(), Vec::new());
    let mut combined_cov: Option<Coverage> = None;
    let mut trusted: BTreeSet<String> = BTreeSet::new();
    let mut unchecked_clauses: Vec<(String, String)> = Vec::new();
    let (mut hab_all, mut disc_all, mut any_exporter, mut all_lean_receipts) =
        (true, true, false, true);

    for part in parts {
        match part {
            ClaimPart::LeanReceipt { spec_digest, target, spec_link, non_vacuity, property } => {
                validate_safe_label(property, "lean receipt property")?;
                validate_spec_link(spec_digest, spec_link)?;
                if !non_vacuity.habitation.shown {
                    return Err("lean receipt habitation not_shown".to_string());
                }
                if require_discrimination && !non_vacuity.discrimination.shown {
                    return Err("lean receipt discrimination not_shown".to_string());
                }
                trusted.insert(LEAN_KERNEL_COMPONENT.to_string());
                if let SpecLink::Exported { exporter, .. } = spec_link {
                    any_exporter = true;
                    trusted.insert(exporter.clone());
                }
                hab_all &= non_vacuity.habitation.shown;
                disc_all &= non_vacuity.discrimination.shown;
                combined_cov = Some(match combined_cov {
                    None => Coverage::Universal,
                    Some(c) => c.combine(&Coverage::Universal),
                });
                match target {
                    TargetKind::ModelOnly => {
                        model_parts.push((spec_digest.as_str(), spec_link, false))
                    }
                    TargetKind::Implementation => {
                        impl_parts.push((spec_digest.as_str(), spec_link))
                    }
                }
            }
            ClaimPart::External(rec) => {
                all_lean_receipts = false;
                if rec.outcome != Outcome::Pass {
                    return Err(format!(
                        "cannot compose non-passing record ({})",
                        rec.outcome.as_str()
                    ));
                }
                validate_external_record(rec, require_discrimination)?;
                trusted.extend(rec.effective_trusted());
                unchecked_clauses.extend(rec.clauses_unchecked.iter().cloned());
                if matches!(rec.spec_link, SpecLink::Exported { .. }) {
                    any_exporter = true;
                }
                hab_all &= rec.non_vacuity.habitation.shown;
                disc_all &= rec.non_vacuity.discrimination.shown;
                combined_cov = Some(match combined_cov {
                    None => rec.coverage.clone(),
                    Some(c) => c.combine(&rec.coverage),
                });
                match rec.target {
                    TargetKind::ModelOnly => model_parts.push((
                        rec.spec_digest.as_str(),
                        &rec.spec_link,
                        rec.coverage.is_sampled(),
                    )),
                    TargetKind::Implementation => {
                        impl_parts.push((rec.spec_digest.as_str(), &rec.spec_link))
                    }
                }
            }
        }
    }

    let (target, subject_digest) = if model_parts.is_empty() {
        let base = impl_parts[0].0;
        for (digest, link) in &impl_parts {
            if matches!(link, SpecLink::Refines { .. }) {
                return Err("undischarged refines link without model_only record".to_string());
            }
            if *digest != base {
                return Err("implementation parts have disjoint specification digests".to_string());
            }
        }
        (TargetKind::Implementation, base.to_string())
    } else if impl_parts.is_empty() {
        let base = model_parts[0].0;
        for (digest, link, _) in &model_parts {
            if matches!(link, SpecLink::Refines { .. }) {
                return Err("model_only part cannot carry undischarged refines".to_string());
            }
            if *digest != base {
                return Err("model_only parts have disjoint specification digests".to_string());
            }
        }
        (TargetKind::ModelOnly, base.to_string())
    } else {
        let mut model_digests: BTreeSet<&str> = BTreeSet::new();
        for (proto_digest, mlink, is_sampled) in &model_parts {
            if matches!(mlink, SpecLink::Refines { .. }) {
                return Err("model_only part in mixed composite must be discharged".to_string());
            }
            if *is_sampled {
                return Err("sampled model_only simulation cannot bridge via refines".to_string());
            }
            model_digests.insert(*proto_digest);
        }
        let base_impl = impl_parts[0].0;
        let mut refines_targets: BTreeSet<&str> = BTreeSet::new();
        for (impl_digest, link) in &impl_parts {
            if *impl_digest != base_impl {
                return Err("mixed composite impl parts must share one spec digest".to_string());
            }
            match link {
                SpecLink::Refines { from, to, .. } if *impl_digest == from.as_str() => {
                    refines_targets.insert(to.as_str());
                }
                other => {
                    return Err(format!("mixed composite requires refines link, got {other:?}"))
                }
            }
        }
        if refines_targets != model_digests {
            return Err("refines targets must equal discharged model_only digests".to_string());
        }
        (TargetKind::Implementation, base_impl.to_string())
    };

    let coverage = combined_cov.unwrap_or(Coverage::Universal);
    let kernel_only = trusted.len() == 1 && trusted.contains(LEAN_KERNEL_COMPONENT);
    let is_kernel_checked = all_lean_receipts
        && matches!(coverage, Coverage::Universal)
        && kernel_only
        && target == TargetKind::Implementation
        && hab_all
        && !any_exporter;

    Ok(CompositeClaim {
        schema: COMPOSITE_CLAIM_SCHEMA.to_string(),
        subject_digest,
        property: prop,
        coverage,
        trusted_components: trusted,
        target,
        unchecked_clauses,
        habitation_shown: hab_all,
        discrimination_shown: disc_all,
        is_kernel_checked,
    })
}
