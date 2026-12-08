// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Zero-external-crate verifier library implementing `cartridges.lock.json`
//! validation (`lock-seal`) and fail-closed Receipt v3 unstable-channel
//! admission checking (`check-unstable-channel`).
//!
//! Note: [`audit_receipt_unstable_channel`] validates only Receipt v3 envelope
//! status, taint, sandbox, `experimental` / `candidate_features`, and
//! `observed_anneal_unstable_features[]` admission; it is NOT a standalone full
//! Receipt v3 validator and must be composed with full receipt validation (such
//! as `cargo anneal inspect --check`).
//!
//! Documented exception in `skills/README.md` ("Dependencies in `trusted/`")
//! and `docs/trust-model.md` Section 3: depends solely on
//! `anneal-core-verified` (`0` external Cargo dependencies; strict JSON
//! parsing/canonicalization and final-component symlink-rejecting regular-file
//! reading only, no hand-rolled cryptography) so non-Cargo build systems and
//! independent verifiers can compile standalone verification binaries directly
//! with `rustc` without importing or auditing a third-party `crates.io`
//! transitive dependency graph into the verification TCB.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use anneal_core_verified::JsonValue;

/// Maximum number of cartridges permitted in a single `cartridges.lock.json`
/// document so ancestor and incompatibility bitset closures stay strictly
/// bounded in stack (`O(1)`) and memory (`<= 6 MiB`).
pub const MAX_CARTRIDGES: usize = 4096;

/// Receipt schema version supported by [`audit_receipt_unstable_channel`].
pub const EXPECTED_RECEIPT_SCHEMA_VERSION: u64 = 3;

/// Cartridge stability classification inside `cartridges.lock.json`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CartridgeStability {
    Vetted,
    Candidate(String),
}

/// One cartridge declaration in `cartridges.lock.json`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CartridgeEntry {
    pub id: String,
    pub namespace_prefix: String,
    pub stability: CartridgeStability,
    pub parents: Vec<String>,
    pub incompatible_with: Vec<String>,
    pub stage_l_required: bool,
    pub required_semantic_epoch: Option<u64>,
    pub decl_map_sha256: Option<String>,
}

/// Validated `cartridges.lock.json` registry.
///
/// Fields are private so callers can only construct a [`CartridgesLock`] via
/// [`parse_and_validate_cartridges_lock`], guaranteeing acyclic parents,
/// valid references, domain chaining, and symmetric exclusions by construction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CartridgesLock {
    reference_lean_id: String,
    polarized_bridge_rustc_commit: Option<String>,
    cartridges: BTreeMap<String, CartridgeEntry>,
}

impl CartridgesLock {
    /// Return the pinned reference Lean toolchain identifier.
    pub fn reference_lean_id(&self) -> &str {
        &self.reference_lean_id
    }

    /// Return the optional 40-hex polarized-bridge `rustc` commit SHA.
    pub fn polarized_bridge_rustc_commit(&self) -> Option<&str> {
        self.polarized_bridge_rustc_commit.as_deref()
    }

    /// Return the validated map of cartridge entries keyed by cartridge ID.
    pub fn cartridges(&self) -> &BTreeMap<String, CartridgeEntry> {
        &self.cartridges
    }
}

/// Surface through which verification observed an unstable feature.
///
/// Ordered lexicographically by canonical JSON string (`"capture"` <
/// `"cartridge"` < `"dependency"` < `"spec_prelude"`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ObservedSource {
    Capture,
    Cartridge,
    Dependency,
    SpecPrelude,
}

impl ObservedSource {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Capture => "capture",
            Self::Cartridge => "cartridge",
            Self::Dependency => "dependency",
            Self::SpecPrelude => "spec_prelude",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "capture" => Some(Self::Capture),
            "cartridge" => Some(Self::Cartridge),
            "dependency" => Some(Self::Dependency),
            "spec_prelude" => Some(Self::SpecPrelude),
            _ => None,
        }
    }
}

/// One entry in `receipt.json`'s `observed_anneal_unstable_features[]`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ObservedFeature {
    pub id: String,
    pub source: ObservedSource,
}

/// Audit verdict over a Receipt v3 envelope and its
/// `observed_anneal_unstable_features[]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnstableAuditVerdict {
    pub stability_channel: &'static str,
    pub allowed_anneal_unstable: Vec<String>,
    pub blocking_taints: Vec<String>,
}

/// Error kind distinguishing malformed/unsupported inputs (CLI exit 2) from
/// valid receipts rejected by policy (CLI exit 1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiptAuditError {
    Malformed(String),
    Policy(String),
}

/// Validated Receipt v3 envelope fields needed for fail-closed auditing.
///
/// Fields are private so callers can only construct a
/// [`ReceiptEnvelopeSummary`] via [`parse_and_validate_receipt_envelope`],
/// guaranteeing consistent schema version, status, taint, and sandbox
/// invariants by construction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceiptEnvelopeSummary {
    schema_version: u64,
    status: String,
    taint_reasons: Vec<String>,
    elaboration_sandbox: Option<String>,
    experimental: bool,
    candidate_features: Vec<String>,
    observed_unstable_features: Vec<ObservedFeature>,
}

impl ReceiptEnvelopeSummary {
    /// Receipt schema version (always [`EXPECTED_RECEIPT_SCHEMA_VERSION`]).
    pub fn schema_version(&self) -> u64 {
        self.schema_version
    }

    /// Receipt status string.
    pub fn status(&self) -> &str {
        &self.status
    }

    /// Taint reasons reported by the receipt envelope.
    pub fn taint_reasons(&self) -> &[String] {
        &self.taint_reasons
    }

    /// Elaboration sandbox identifier reported by the receipt envelope, if any.
    pub fn elaboration_sandbox(&self) -> Option<&str> {
        self.elaboration_sandbox.as_deref()
    }

    /// Receipt v3 `experimental` flag reported by the receipt envelope.
    pub fn experimental(&self) -> bool {
        self.experimental
    }

    /// Receipt v3 `candidate_features` list reported by the receipt envelope.
    pub fn candidate_features(&self) -> &[String] {
        &self.candidate_features
    }

    /// Validated `observed_anneal_unstable_features[]` entries.
    pub fn observed_unstable_features(&self) -> &[ObservedFeature] {
        &self.observed_unstable_features
    }

    /// True iff this receipt reports an untainted, positively sandboxed
    /// passing verification result under [`EXPECTED_RECEIPT_SCHEMA_VERSION`].
    ///
    /// Receipts carrying Receipt v3 `candidate_features` (such as
    /// `["refinement"]`) remain untainted passing receipts; their
    /// unstable-channel admission is governed separately by
    /// [`audit_receipt_unstable_channel`] against the caller's allowlist.
    pub fn is_untainted_passing(&self) -> bool {
        self.schema_version == EXPECTED_RECEIPT_SCHEMA_VERSION
            && matches!(self.status.as_str(), "crate_verified" | "selected_unit_verified")
            && self.taint_reasons.is_empty()
            && matches!(
                self.elaboration_sandbox.as_deref(),
                Some("linux_bwrap" | "linux_landlock_seccomp")
            )
    }
}

/// Validate lowercase `snake_case` unstable feature identifier
/// (`^[a-z][a-z0-9_]{0,63}$`).
pub fn is_valid_feature_id(s: &str) -> bool {
    let mut bytes = s.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_lowercase()
        && s.len() <= 64
        && bytes.all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
}

/// Validate cartridge identifier (`^[A-Za-z][A-Za-z0-9._-]{0,63}$`).
fn is_valid_cartridge_id(s: &str) -> bool {
    let mut bytes = s.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_alphabetic()
        && s.len() <= 64
        && bytes.all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
}

/// Validate Lean namespace prefix (`^Trusted(?:\.[A-Za-z][A-Za-z0-9_]*)*$`).
fn is_valid_namespace_prefix(s: &str) -> bool {
    let mut segs = s.split('.');
    if segs.next() != Some("Trusted") {
        return false;
    }
    segs.all(|seg| {
        let mut bytes = seg.bytes();
        let Some(first) = bytes.next() else {
            return false;
        };
        first.is_ascii_alphabetic() && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
    })
}

fn is_lower_hex(s: &str, expected_len: usize) -> bool {
    s.len() == expected_len && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Matches Python `str.isspace()` across all Unicode scalar values so
/// `reference_lean_id` non-emptiness agrees identically with
/// `ci/check_cartridges_lock.py`.
fn is_python_whitespace(c: char) -> bool {
    c.is_whitespace() || matches!(c, '\u{001c}'..='\u{001f}')
}

fn prefix_contains(parent: &str, child: &str) -> bool {
    child == parent
        || (child.len() > parent.len()
            && child.starts_with(parent)
            && child.as_bytes()[parent.len()] == b'.')
}

/// Parse and validate `cartridges.lock.json` enforcing all schema and
/// cartridge-composition invariants from `ci/check_cartridges_lock.py` and
/// `ci/schemas/cartridges.lock.schema.json`, plus bounded Ring-0 resource caps
/// (`MAX_CARTRIDGES`, strict integer/no-float JSON, and nesting depth limits).
pub fn parse_and_validate_cartridges_lock(val: &JsonValue) -> Result<CartridgesLock, String> {
    const ALLOWED_TOP_KEYS: &[&str] =
        &["schema_version", "reference_lean_id", "polarized_bridge_rustc_commit", "cartridges"];
    const ALLOWED_CARTRIDGE_KEYS: &[&str] = &[
        "id",
        "namespace_prefix",
        "stability",
        "parents",
        "incompatible_with",
        "stage_l_required",
        "required_semantic_epoch",
        "decl_map_sha256",
    ];

    let root =
        val.as_object().ok_or_else(|| "cartridges.lock.json must be an object".to_owned())?;
    for key in root.keys() {
        if !ALLOWED_TOP_KEYS.contains(&key.as_str()) {
            return Err(format!("unexpected top-level key `{key}` in cartridges.lock.json"));
        }
    }
    let schema_ver = root
        .get("schema_version")
        .and_then(JsonValue::as_u64)
        .ok_or_else(|| "missing integer `schema_version`".to_owned())?;
    if schema_ver != 1 {
        return Err(format!("unsupported cartridges.lock schema_version `{schema_ver}`"));
    }
    let reference_lean_id = root
        .get("reference_lean_id")
        .and_then(JsonValue::as_str)
        .filter(|s| !s.trim_matches(is_python_whitespace).is_empty())
        .ok_or_else(|| "missing non-empty `reference_lean_id`".to_owned())?
        .to_owned();
    let polarized_bridge_rustc_commit = match root.get("polarized_bridge_rustc_commit") {
        None | Some(JsonValue::Null) => None,
        Some(JsonValue::Str(s)) if is_lower_hex(s, 40) => Some(s.clone()),
        _ => {
            return Err(
                "`polarized_bridge_rustc_commit` must be a 40-char lowercase hex SHA or null"
                    .to_owned(),
            );
        }
    };
    let raw_list = root
        .get("cartridges")
        .and_then(JsonValue::as_array)
        .ok_or_else(|| "missing `cartridges` array".to_owned())?;
    if raw_list.is_empty() {
        return Err("`cartridges` must be non-empty".to_owned());
    }
    if raw_list.len() > MAX_CARTRIDGES {
        return Err(format!(
            "`cartridges` count {} exceeds maximum {MAX_CARTRIDGES}",
            raw_list.len()
        ));
    }

    let mut cartridges = BTreeMap::new();
    let mut prefixes = BTreeSet::new();
    for item in raw_list {
        let obj = item.as_object().ok_or_else(|| "cartridge entry must be an object".to_owned())?;
        for key in obj.keys() {
            if !ALLOWED_CARTRIDGE_KEYS.contains(&key.as_str()) {
                return Err(format!("unexpected cartridge key `{key}`"));
            }
        }
        let id = obj
            .get("id")
            .and_then(JsonValue::as_str)
            .filter(|s| is_valid_cartridge_id(s))
            .ok_or_else(|| "cartridge missing or invalid `id`".to_owned())?
            .to_owned();
        let namespace_prefix = obj
            .get("namespace_prefix")
            .and_then(JsonValue::as_str)
            .filter(|s| is_valid_namespace_prefix(s))
            .ok_or_else(|| format!("cartridge `{id}` invalid `namespace_prefix`"))?
            .to_owned();
        if !prefixes.insert(namespace_prefix.clone()) {
            return Err(format!("duplicate `namespace_prefix` `{namespace_prefix}`"));
        }
        let stab_raw = obj
            .get("stability")
            .and_then(JsonValue::as_str)
            .ok_or_else(|| format!("cartridge `{id}` missing `stability`"))?;
        let stability = if stab_raw == "vetted" {
            CartridgeStability::Vetted
        } else if let Some(fid) = stab_raw.strip_prefix("candidate:") {
            if !is_valid_feature_id(fid) {
                return Err(format!("cartridge `{id}` invalid candidate ID `{fid}`"));
            }
            CartridgeStability::Candidate(fid.to_owned())
        } else {
            return Err(format!("cartridge `{id}` invalid stability `{stab_raw}`"));
        };
        let parents = parse_unique_cartridge_id_array(
            obj.get("parents"),
            &format!("cartridge `{id}` parents"),
        )?;
        let incompatible_with = match obj.get("incompatible_with") {
            Some(v) => parse_unique_cartridge_id_array(
                Some(v),
                &format!("cartridge `{id}` incompatible_with"),
            )?,
            None => Vec::new(),
        };
        let stage_l_required = obj
            .get("stage_l_required")
            .and_then(JsonValue::as_bool)
            .ok_or_else(|| format!("cartridge `{id}` missing boolean `stage_l_required`"))?;
        let required_semantic_epoch = match obj.get("required_semantic_epoch") {
            None | Some(JsonValue::Null) => None,
            Some(v) => match v.as_u64() {
                Some(n) if n >= 1 => Some(n),
                _ => return Err(format!("cartridge `{id}` invalid `required_semantic_epoch`")),
            },
        };
        if stage_l_required && required_semantic_epoch.is_none() {
            return Err(format!(
                "cartridge `{id}` requires positive `required_semantic_epoch` when stage_l_required"
            ));
        }
        let decl_map_sha256 = match obj.get("decl_map_sha256") {
            None | Some(JsonValue::Null) => None,
            Some(JsonValue::Str(s)) if is_lower_hex(s, 64) => Some(s.clone()),
            _ => {
                return Err(format!(
                    "cartridge `{id}` `decl_map_sha256` must be a 64-char lowercase hex SHA-256 or null"
                ));
            }
        };
        let entry = CartridgeEntry {
            id: id.clone(),
            namespace_prefix,
            stability,
            parents,
            incompatible_with,
            stage_l_required,
            required_semantic_epoch,
            decl_map_sha256,
        };
        if cartridges.insert(id.clone(), entry).is_some() {
            return Err(format!("duplicate cartridge id `{id}`"));
        }
    }

    // Root `Trusted` / `Trusted.Core` cartridges must be vetted with no
    // parents.
    for (id, entry) in &cartridges {
        if id == "Trusted.Core"
            || entry.namespace_prefix == "Trusted"
            || entry.namespace_prefix == "Trusted.Core"
        {
            if entry.stability != CartridgeStability::Vetted {
                return Err(format!(
                    "core cartridge `{id}` ({}) must be vetted",
                    entry.namespace_prefix
                ));
            }
            if !entry.parents.is_empty() {
                return Err(format!(
                    "core cartridge `{id}` ({}) must not declare parents",
                    entry.namespace_prefix
                ));
            }
        }
    }

    for (id, entry) in &cartridges {
        for p in &entry.parents {
            let parent = cartridges
                .get(p)
                .ok_or_else(|| format!("cartridge `{id}` references unknown parent `{p}`"))?;
            if entry.stability == CartridgeStability::Vetted
                && parent.stability != CartridgeStability::Vetted
            {
                return Err(format!(
                    "vetted cartridge `{id}` may not depend on candidate parent `{p}`"
                ));
            }
        }
    }

    // Iterative topological cycle detection and bitset ancestor closure.
    let ids: Vec<&str> = cartridges.keys().map(String::as_str).collect();
    let idx_by_id: BTreeMap<&str, usize> = ids.iter().enumerate().map(|(i, &id)| (id, i)).collect();
    let (anc_bits, topo_order) = compute_ancestors_iterative(&ids, &idx_by_id, &cartridges)?;

    // Sub-namespace domain chaining:
    // - Vetted cartridges may never nest inside a candidate's namespace.
    // - Candidate refinements inside enclosing cartridge(s) must declare every
    //   enclosing cartridge as an ancestor, and all parents must lie within the
    //   immediate (longest-prefix) enclosing domain or its ancestors.
    for (id, entry) in &cartridges {
        let id_idx = idx_by_id[id.as_str()];
        let strict_containers: Vec<&CartridgeEntry> = cartridges
            .values()
            .filter(|other| {
                other.id != *id
                    && prefix_contains(&other.namespace_prefix, &entry.namespace_prefix)
                    && other.namespace_prefix != entry.namespace_prefix
            })
            .collect();
        if strict_containers.is_empty() {
            continue;
        }
        if entry.stability == CartridgeStability::Vetted {
            for enc in &strict_containers {
                if enc.stability != CartridgeStability::Vetted {
                    return Err(format!(
                        "vetted cartridge `{id}` ({}) may not nest inside candidate cartridge `{}` ({})",
                        entry.namespace_prefix, enc.id, enc.namespace_prefix
                    ));
                }
            }
            continue;
        }
        for enc in &strict_containers {
            let enc_idx = idx_by_id[enc.id.as_str()];
            if !bitset_contains(&anc_bits[id_idx], enc_idx) {
                return Err(format!(
                    "candidate refinement `{id}` ({}) must declare enclosing domain `{}` ({}) as an ancestor",
                    entry.namespace_prefix, enc.id, enc.namespace_prefix
                ));
            }
        }
        let domain = strict_containers
            .iter()
            .copied()
            .max_by_key(|enc| enc.namespace_prefix.len())
            .expect("strict_containers is non-empty");
        let domain_idx = idx_by_id[domain.id.as_str()];
        for parent_id in &entry.parents {
            let parent_idx = idx_by_id[parent_id.as_str()];
            let p_prefix = &cartridges[parent_id].namespace_prefix;
            let in_domain = prefix_contains(&domain.namespace_prefix, p_prefix);
            if !in_domain && !bitset_contains(&anc_bits[domain_idx], parent_idx) {
                return Err(format!(
                    "candidate refinement `{id}` may not declare cross-domain parent `{parent_id}` outside `{}`",
                    domain.id
                ));
            }
        }
    }

    // Build bitset adjacency for `incompatible_with` and verify non-self,
    // known-target, non-ancestor, and symmetry invariants in `O(|E_incompat|)`.
    let n = ids.len();
    let words = n.div_ceil(64);
    let mut incompat_bits: Vec<Vec<u64>> = vec![vec![0u64; words]; n];
    for (id_idx, &id) in ids.iter().enumerate() {
        for other in &cartridges[id].incompatible_with {
            if other == id {
                return Err(format!("cartridge `{id}` cannot be incompatible with itself"));
            }
            let &other_idx = idx_by_id.get(other.as_str()).ok_or_else(|| {
                format!("cartridge `{id}` lists unknown incompatible cartridge `{other}`")
            })?;
            if bitset_contains(&anc_bits[id_idx], other_idx)
                || bitset_contains(&anc_bits[other_idx], id_idx)
            {
                return Err(format!(
                    "cartridge `{id}` cannot be incompatible with ancestor/descendant `{other}`"
                ));
            }
            bitset_insert(&mut incompat_bits[id_idx], other_idx);
        }
    }
    for (id_idx, &id) in ids.iter().enumerate() {
        for other in &cartridges[id].incompatible_with {
            let other_idx = idx_by_id[other.as_str()];
            if !bitset_contains(&incompat_bits[other_idx], id_idx) {
                return Err(format!("asymmetric `incompatible_with` between `{id}` and `{other}`"));
            }
        }
    }

    // Reject cartridges whose ancestor closure contains an incompatible pair.
    // Propagate `forbidden_anc[x] = union_{u in anc[x]} incompat_bits[u]` in
    // topological order in `O((n + |E_parents|) * ceil(n / 64))` word ops.
    let mut forbidden_anc: Vec<Vec<u64>> = vec![vec![0u64; words]; n];
    for &child_idx in &topo_order {
        for p in &cartridges[ids[child_idx]].parents {
            let p_idx = idx_by_id[p.as_str()];
            // `p_idx != child_idx` holds because the parent graph is acyclic.
            let (p_forb, child_forb) = if p_idx < child_idx {
                let (left, right) = forbidden_anc.split_at_mut(child_idx);
                (&left[p_idx], &mut right[0])
            } else {
                let (left, right) = forbidden_anc.split_at_mut(p_idx);
                (&right[0], &mut left[child_idx])
            };
            for ((dst, &pf), &pi) in
                child_forb.iter_mut().zip(p_forb.iter()).zip(incompat_bits[p_idx].iter())
            {
                *dst |= pf | pi;
            }
        }
    }
    for (idx, &id) in ids.iter().enumerate() {
        for (w, (&anc_w, &forb_w)) in
            anc_bits[idx].iter().zip(forbidden_anc[idx].iter()).enumerate()
        {
            let hit = anc_w & forb_w;
            if hit != 0 {
                let v = w * 64 + hit.trailing_zeros() as usize;
                let u = (0..n)
                    .find(|&cand| {
                        bitset_contains(&anc_bits[idx], cand)
                            && bitset_contains(&incompat_bits[cand], v)
                    })
                    .expect("forbidden_anc bit implies an incompatible ancestor");
                let (lo, hi) = if u < v { (u, v) } else { (v, u) };
                return Err(format!(
                    "cartridge `{id}` depends on mutually incompatible ancestors `{}` and `{}`",
                    ids[lo], ids[hi]
                ));
            }
        }
    }

    Ok(CartridgesLock { reference_lean_id, polarized_bridge_rustc_commit, cartridges })
}

#[inline]
fn bitset_contains(bits: &[u64], idx: usize) -> bool {
    (bits[idx / 64] & (1u64 << (idx % 64))) != 0
}

#[inline]
fn bitset_insert(bits: &mut [u64], idx: usize) {
    bits[idx / 64] |= 1u64 << (idx % 64);
}

/// Iterative Kahn topological sort computing transitive ancestor bitsets and
/// topological order in `O(1)` stack space (immune to deep parent-chain stack
/// overflow).
fn compute_ancestors_iterative(
    ids: &[&str],
    idx_by_id: &BTreeMap<&str, usize>,
    cartridges: &BTreeMap<String, CartridgeEntry>,
) -> Result<(Vec<Vec<u64>>, Vec<usize>), String> {
    let n = ids.len();
    let words = n.div_ceil(64);
    let mut children: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut in_degree: Vec<usize> = vec![0; n];

    for (child_idx, &id) in ids.iter().enumerate() {
        let parents = &cartridges[id].parents;
        in_degree[child_idx] = parents.len();
        for p in parents {
            let parent_idx = idx_by_id[p.as_str()];
            children[parent_idx].push(child_idx);
        }
    }

    let mut queue = VecDeque::new();
    for (idx, &deg) in in_degree.iter().enumerate() {
        if deg == 0 {
            queue.push_back(idx);
        }
    }

    let mut anc_bits: Vec<Vec<u64>> = vec![vec![0u64; words]; n];
    let mut topo_order: Vec<usize> = Vec::with_capacity(n);
    while let Some(u) = queue.pop_front() {
        topo_order.push(u);
        for &child in &children[u] {
            bitset_insert(&mut anc_bits[child], u);
            // `u != child` holds because `in_degree[u] == 0` when popped.
            let (src_bits, dst_bits) = if u < child {
                let (left, right) = anc_bits.split_at_mut(child);
                (&left[u], &mut right[0])
            } else {
                let (left, right) = anc_bits.split_at_mut(u);
                (&right[0], &mut left[child])
            };
            for (dst, &src) in dst_bits.iter_mut().zip(src_bits.iter()) {
                *dst |= src;
            }
            in_degree[child] -= 1;
            if in_degree[child] == 0 {
                queue.push_back(child);
            }
        }
    }

    if topo_order.len() != n {
        let cycle_idx = in_degree.iter().position(|&deg| deg > 0).unwrap_or(0);
        return Err(format!(
            "cycle detected in cartridge parent graph involving `{}`",
            ids[cycle_idx]
        ));
    }
    Ok((anc_bits, topo_order))
}

fn parse_str_array(val: Option<&JsonValue>, label: &str) -> Result<Vec<String>, String> {
    let arr = val
        .and_then(JsonValue::as_array)
        .ok_or_else(|| format!("{label} must be an array of strings"))?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let s = item.as_str().ok_or_else(|| format!("{label} entries must be strings"))?;
        out.push(s.to_owned());
    }
    Ok(out)
}

fn parse_unique_cartridge_id_array(
    val: Option<&JsonValue>,
    label: &str,
) -> Result<Vec<String>, String> {
    let items = parse_str_array(val, label)?;
    let mut seen = BTreeSet::new();
    for item in &items {
        if !is_valid_cartridge_id(item) {
            return Err(format!("{label} contains invalid cartridge ID `{item}`"));
        }
        if !seen.insert(item.as_str()) {
            return Err(format!("{label} contains duplicate entry `{item}`"));
        }
    }
    Ok(items)
}

/// Strictly parse `observed_anneal_unstable_features[]` from a receipt JSON
/// object, failing closed on non-array values, unknown entry keys, malformed
/// IDs/sources, duplicates, or non-canonical ordering.
pub fn parse_observed_unstable_features_json(
    receipt: &JsonValue,
) -> Result<Vec<ObservedFeature>, String> {
    let obj = receipt.as_object().ok_or_else(|| "receipt must be a JSON object".to_owned())?;
    let Some(raw) = obj.get("observed_anneal_unstable_features") else {
        return Ok(Vec::new());
    };
    let arr = raw
        .as_array()
        .ok_or_else(|| "`observed_anneal_unstable_features` must be a JSON array".to_owned())?;
    let mut observed = Vec::with_capacity(arr.len());
    let mut prev: Option<ObservedFeature> = None;
    for (idx, item) in arr.iter().enumerate() {
        let entry = item
            .as_object()
            .ok_or_else(|| format!("observed_anneal_unstable_features[{idx}] must be an object"))?;
        for key in entry.keys() {
            if key != "id" && key != "source" {
                return Err(format!(
                    "observed_anneal_unstable_features[{idx}] has unexpected key `{key}`"
                ));
            }
        }
        let id = entry
            .get("id")
            .and_then(JsonValue::as_str)
            .filter(|s| is_valid_feature_id(s))
            .ok_or_else(|| format!("observed_anneal_unstable_features[{idx}] has invalid `id`"))?
            .to_owned();
        let source = entry
            .get("source")
            .and_then(JsonValue::as_str)
            .and_then(ObservedSource::parse)
            .ok_or_else(|| {
                format!("observed_anneal_unstable_features[{idx}] has invalid `source`")
            })?;
        let feature = ObservedFeature { id, source };
        if let Some(ref p) = prev
            && p >= &feature
        {
            return Err(format!(
                "observed_anneal_unstable_features[{idx}] violates strict ascending `(id, source)` order (`{}:{}` after `{}:{}`)",
                feature.id,
                feature.source.as_str(),
                p.id,
                p.source.as_str()
            ));
        }
        prev = Some(feature.clone());
        observed.push(feature);
    }
    Ok(observed)
}

/// Parse and validate Receipt Schema v3 envelope fields required for
/// fail-closed unstable-channel auditing.
///
/// Rejects arbitrary JSON objects, unsupported schema versions, unrecognized
/// statuses, inconsistent status/taint or experimental and candidate flags,
/// unrecognized sandbox names, and malformed unstable-feature lists.
pub fn parse_and_validate_receipt_envelope(
    receipt: &JsonValue,
) -> Result<ReceiptEnvelopeSummary, String> {
    const PASSING_UNTAINTED_STATUSES: &[&str] = &["crate_verified", "selected_unit_verified"];
    const PASSING_TAINTED_STATUSES: &[&str] =
        &["tainted_crate_verified", "tainted_selected_unit_verified"];
    const FAILURE_STATUSES: &[&str] =
        &["unsupported", "proof_failed", "compiler_failed", "tool_failed"];
    const ALLOWED_SANDBOXES: &[&str] = &["linux_bwrap", "linux_landlock_seccomp", "none"];

    let obj = receipt.as_object().ok_or_else(|| "receipt must be a JSON object".to_owned())?;
    let schema_version = obj
        .get("schema_version")
        .and_then(JsonValue::as_u64)
        .ok_or_else(|| "receipt missing integer `schema_version`".to_owned())?;
    if schema_version != EXPECTED_RECEIPT_SCHEMA_VERSION {
        return Err(format!(
            "unsupported receipt `schema_version` `{schema_version}` (expected {EXPECTED_RECEIPT_SCHEMA_VERSION})"
        ));
    }
    let status = obj
        .get("status")
        .and_then(JsonValue::as_str)
        .ok_or_else(|| "receipt missing string `status`".to_owned())?
        .to_owned();
    let taint_reasons = parse_str_array(obj.get("taint_reasons"), "receipt `taint_reasons`")?;

    let is_untainted_success = PASSING_UNTAINTED_STATUSES.contains(&status.as_str());
    let is_tainted_success = PASSING_TAINTED_STATUSES.contains(&status.as_str());
    let is_failure = FAILURE_STATUSES.contains(&status.as_str());
    if !is_untainted_success && !is_tainted_success && !is_failure {
        return Err(format!("unrecognized receipt `status` `{status}`"));
    }

    if is_failure {
        let elaboration_sandbox = match obj.get("elaboration_sandbox") {
            None | Some(JsonValue::Null) => None,
            Some(v) => {
                let sb = v
                    .as_str()
                    .filter(|s| ALLOWED_SANDBOXES.contains(s))
                    .ok_or_else(|| "invalid `elaboration_sandbox` in failure receipt".to_owned())?;
                if sb == "none" && !taint_reasons.iter().any(|t| t == "unsandboxed_elaboration") {
                    return Err(
                        "`elaboration_sandbox == \"none\"` requires `unsandboxed_elaboration` in `taint_reasons`"
                            .to_owned(),
                    );
                }
                Some(sb.to_owned())
            }
        };
        let observed_unstable_features = parse_observed_unstable_features_json(receipt)?;
        return Ok(ReceiptEnvelopeSummary {
            schema_version,
            status,
            taint_reasons,
            elaboration_sandbox,
            experimental: false,
            candidate_features: Vec::new(),
            observed_unstable_features,
        });
    }

    if is_tainted_success && taint_reasons.is_empty() {
        return Err(format!("tainted status `{status}` requires non-empty `taint_reasons`"));
    }
    if is_untainted_success && !taint_reasons.is_empty() {
        return Err(format!("untainted status `{status}` contradicts non-empty `taint_reasons`"));
    }

    let elaboration_sandbox = obj
        .get("elaboration_sandbox")
        .and_then(JsonValue::as_str)
        .filter(|s| ALLOWED_SANDBOXES.contains(s))
        .ok_or_else(|| "receipt missing valid `elaboration_sandbox`".to_owned())?
        .to_owned();
    let has_unsandboxed_taint = taint_reasons.iter().any(|t| t == "unsandboxed_elaboration");
    if (elaboration_sandbox == "none") != has_unsandboxed_taint {
        return Err(format!(
            "`elaboration_sandbox` (`{elaboration_sandbox}`) contradicts `taint_reasons`"
        ));
    }

    let experimental = obj
        .get("experimental")
        .and_then(JsonValue::as_bool)
        .ok_or_else(|| "receipt missing boolean `experimental`".to_owned())?;
    let candidate_features = match obj.get("candidate_features") {
        None | Some(JsonValue::Null) => Vec::new(),
        Some(v) => {
            let list = parse_str_array(Some(v), "receipt `candidate_features`")?;
            let mut prev: Option<&str> = None;
            for feat in &list {
                if !is_valid_feature_id(feat) {
                    return Err(format!("receipt has invalid `candidate_features` entry `{feat}`"));
                }
                if let Some(p) = prev
                    && feat.as_str() <= p
                {
                    return Err(
                        "receipt `candidate_features` must be strictly sorted and duplicate-free"
                            .to_owned(),
                    );
                }
                prev = Some(feat.as_str());
            }
            if experimental != !list.is_empty() {
                return Err(format!(
                    "receipt `experimental` ({experimental}) disagrees with `candidate_features`"
                ));
            }
            list
        }
    };
    let observed_unstable_features = parse_observed_unstable_features_json(receipt)?;

    Ok(ReceiptEnvelopeSummary {
        schema_version,
        status,
        taint_reasons,
        elaboration_sandbox: Some(elaboration_sandbox),
        experimental,
        candidate_features,
        observed_unstable_features,
    })
}

/// Fail-closed unstable-channel admission check over a Receipt v3 JSON object
/// and its dependency receipts.
///
/// Scope boundary: this check validates only Receipt v3 envelope status,
/// taint-freedom, sandbox containment, `experimental` / `candidate_features`
/// allowlist admission, `observed_anneal_unstable_features[]` allowlist
/// admission, and `--dep-receipt` coverage. It does **not** validate full
/// Receipt v3 cryptographic digests, scope, toolchain identity, or kernel
/// replay fields, and must be composed with full receipt validation (such as
/// `cargo anneal inspect --check`).
///
/// Rejects:
/// - Missing or unsupported `schema_version`, unrecognized `status`, invalid
///   or unsorted `candidate_features`, or internally contradictory envelope
///   fields (`ReceiptAuditError::Malformed`).
/// - Any failed, tainted, unsandboxed, or unnamed `experimental: true`
///   subject receipt, or any `candidate_features` /
///   `observed_anneal_unstable_features[]` ID absent from `allowed` (returned
///   as a rejected verdict with explicit `blocking_taints`).
/// - Any failed, tainted, unsandboxed, or unnamed `experimental: true`
///   dependency receipt (`ReceiptAuditError::Policy`).
/// - Any dependency `observed_anneal_unstable_features[]` entry not attributed
///   in the subject receipt with [`ObservedSource::Dependency`], or any
///   dependency `candidate_features` entry not folded into the subject receipt
///   (`ReceiptAuditError::Policy`).
pub fn audit_receipt_unstable_channel(
    subject_receipt: &JsonValue,
    dep_receipts: &[JsonValue],
    allowed: &BTreeSet<String>,
) -> Result<UnstableAuditVerdict, ReceiptAuditError> {
    for id in allowed {
        if !is_valid_feature_id(id) {
            return Err(ReceiptAuditError::Malformed(format!(
                "invalid allowed unstable feature ID `{id}`"
            )));
        }
    }
    let subject = parse_and_validate_receipt_envelope(subject_receipt)
        .map_err(|e| ReceiptAuditError::Malformed(format!("receipt: {e}")))?;

    let subject_cand: BTreeSet<&str> =
        subject.candidate_features.iter().map(String::as_str).collect();
    let subject_dep_ids: BTreeSet<&str> = subject
        .observed_unstable_features
        .iter()
        .filter(|f| f.source == ObservedSource::Dependency)
        .map(|f| f.id.as_str())
        .collect();

    let mut dep_observed = Vec::with_capacity(dep_receipts.len());
    for (idx, dep_json) in dep_receipts.iter().enumerate() {
        let dep = parse_and_validate_receipt_envelope(dep_json)
            .map_err(|e| ReceiptAuditError::Malformed(format!("dep_receipt[{idx}]: {e}")))?;
        if !dep.is_untainted_passing() {
            return Err(ReceiptAuditError::Policy(format!(
                "dep_receipt[{idx}] is not an untainted passing receipt (status=`{}`)",
                dep.status
            )));
        }
        if dep.experimental && dep.candidate_features.is_empty() {
            return Err(ReceiptAuditError::Policy(format!(
                "dep_receipt[{idx}] sets `experimental: true` without named `candidate_features`"
            )));
        }
        for feat in &dep.candidate_features {
            if !subject_cand.contains(feat.as_str()) && !subject_dep_ids.contains(feat.as_str()) {
                return Err(ReceiptAuditError::Policy(format!(
                    "dep_receipt[{idx}] candidate feature `{feat}` is not folded into subject receipt"
                )));
            }
        }
        dep_observed.push(dep.observed_unstable_features);
    }

    let mut verdict =
        audit_unstable_features(&subject.observed_unstable_features, &dep_observed, allowed)
            .map_err(ReceiptAuditError::Policy)?;

    let mut blocking = BTreeSet::new();
    for taint in verdict.blocking_taints {
        blocking.insert(taint);
    }
    if !matches!(subject.status.as_str(), "crate_verified" | "selected_unit_verified") {
        blocking.insert(format!("receipt_status:{}", subject.status));
    }
    for reason in &subject.taint_reasons {
        blocking.insert(format!("receipt_taint:{reason}"));
    }
    if !matches!(
        subject.elaboration_sandbox.as_deref(),
        Some("linux_bwrap" | "linux_landlock_seccomp")
    ) && matches!(subject.status.as_str(), "crate_verified" | "selected_unit_verified")
    {
        blocking.insert("receipt_sandbox:uncontained".to_owned());
    }
    if subject.experimental || !subject.candidate_features.is_empty() {
        verdict.stability_channel = "unstable";
        if subject.candidate_features.is_empty() {
            blocking.insert("unallowed_experimental_receipt".to_owned());
        } else {
            for feat in &subject.candidate_features {
                if !allowed.contains(feat) {
                    blocking.insert(format!("unallowed_candidate_feature:{feat}"));
                }
            }
        }
    }
    verdict.blocking_taints = blocking.into_iter().collect();
    Ok(verdict)
}

/// Evaluate unstable-channel policy and `--dep-receipt` coverage.
///
/// Every unstable feature observed in any dependency receipt must appear in
/// `subject_observed` with [`ObservedSource::Dependency`].
pub fn audit_unstable_features(
    subject_observed: &[ObservedFeature],
    dep_receipt_observed: &[Vec<ObservedFeature>],
    allowed: &BTreeSet<String>,
) -> Result<UnstableAuditVerdict, String> {
    for feat in subject_observed {
        if !is_valid_feature_id(&feat.id) {
            return Err(format!("subject receipt has invalid unstable feature ID `{}`", feat.id));
        }
    }
    for id in allowed {
        if !is_valid_feature_id(id) {
            return Err(format!("invalid allowed unstable feature ID `{id}`"));
        }
    }
    let subject_ids: BTreeSet<&str> = subject_observed.iter().map(|f| f.id.as_str()).collect();
    let subject_dep_ids: BTreeSet<&str> = subject_observed
        .iter()
        .filter(|f| f.source == ObservedSource::Dependency)
        .map(|f| f.id.as_str())
        .collect();
    for (idx, dep_list) in dep_receipt_observed.iter().enumerate() {
        for dep in dep_list {
            if !is_valid_feature_id(&dep.id) {
                return Err(format!(
                    "dep_receipt[{idx}] has invalid unstable feature ID `{}`",
                    dep.id
                ));
            }
            if !subject_dep_ids.contains(dep.id.as_str()) {
                return Err(format!(
                    "dep_receipt[{idx}] observed unstable feature `{}` is not folded into subject receipt with source `dependency`",
                    dep.id
                ));
            }
        }
    }
    let stability_channel = if subject_observed.is_empty() { "stable" } else { "unstable" };
    let blocking_taints = subject_ids
        .into_iter()
        .filter(|id| !allowed.contains(*id))
        .map(|id| format!("unallowed_unstable_feature:{id}"))
        .collect();
    Ok(UnstableAuditVerdict {
        stability_channel,
        allowed_anneal_unstable: allowed.iter().cloned().collect(),
        blocking_taints,
    })
}

#[cfg(test)]
mod tests {
    use anneal_core_verified::parse_json;

    use super::*;

    fn parse_lock_err(json: &str) -> String {
        let val = parse_json(json).unwrap();
        parse_and_validate_cartridges_lock(&val).unwrap_err()
    }

    #[test]
    fn observed_source_ordering_is_lexicographic() {
        let ordered = [
            ObservedSource::Capture,
            ObservedSource::Cartridge,
            ObservedSource::Dependency,
            ObservedSource::SpecPrelude,
        ];
        for pair in ordered.windows(2) {
            assert!(pair[0] < pair[1]);
            assert!(pair[0].as_str() < pair[1].as_str());
        }
    }

    #[test]
    fn dep_receipt_coverage_requires_dependency_source_attribution() {
        let subject_cartridge_only =
            vec![ObservedFeature { id: "mir_alloc".to_owned(), source: ObservedSource::Cartridge }];
        let dep =
            vec![ObservedFeature { id: "mir_alloc".to_owned(), source: ObservedSource::Cartridge }];
        let allow = BTreeSet::from(["mir_alloc".to_owned()]);

        let err =
            audit_unstable_features(&subject_cartridge_only, std::slice::from_ref(&dep), &allow)
                .unwrap_err();
        assert!(err.contains("source `dependency`"), "{err}");

        let subject_with_dep = vec![
            ObservedFeature { id: "mir_alloc".to_owned(), source: ObservedSource::Cartridge },
            ObservedFeature { id: "mir_alloc".to_owned(), source: ObservedSource::Dependency },
        ];
        let ok = audit_unstable_features(&subject_with_dep, &[dep], &allow).unwrap();
        assert!(ok.blocking_taints.is_empty());
    }

    #[test]
    fn receipt_envelope_is_untainted_passing_uses_positive_allowlist_and_schema_check() {
        let base = ReceiptEnvelopeSummary {
            schema_version: EXPECTED_RECEIPT_SCHEMA_VERSION,
            status: "crate_verified".to_owned(),
            taint_reasons: Vec::new(),
            elaboration_sandbox: Some("linux_bwrap".to_owned()),
            experimental: false,
            candidate_features: Vec::new(),
            observed_unstable_features: Vec::new(),
        };
        assert!(base.is_untainted_passing());
        assert_eq!(base.schema_version(), EXPECTED_RECEIPT_SCHEMA_VERSION);
        assert_eq!(base.status(), "crate_verified");
        assert!(base.taint_reasons().is_empty());
        assert_eq!(base.elaboration_sandbox(), Some("linux_bwrap"));
        assert!(!base.experimental());
        assert!(base.candidate_features().is_empty());
        assert!(base.observed_unstable_features().is_empty());

        let mut landlock = base.clone();
        landlock.elaboration_sandbox = Some("linux_landlock_seccomp".to_owned());
        assert!(landlock.is_untainted_passing());

        // Positive sandbox allowlist fails closed on `None`, `"none"`, and
        // unrecognized sandbox names.
        for bad_sb in [None, Some("none".to_owned()), Some("bogus".to_owned())] {
            let mut s = base.clone();
            s.elaboration_sandbox = bad_sb;
            assert!(!s.is_untainted_passing());
        }

        // Schema version mismatch fails closed.
        let mut bad_ver = base.clone();
        bad_ver.schema_version = EXPECTED_RECEIPT_SCHEMA_VERSION + 1;
        assert!(!bad_ver.is_untainted_passing());

        // Non-passing status or taint fail closed, whereas untainted passing
        // receipts carrying live Receipt v3 `candidate_features` remain
        // untainted passing (and are allowlist-gated by
        // `audit_receipt_unstable_channel`).
        let mut bad_status = base.clone();
        bad_status.status = "proof_failed".to_owned();
        assert!(!bad_status.is_untainted_passing());

        let mut tainted = base.clone();
        tainted.taint_reasons.push("sorry_in_proof".to_owned());
        assert!(!tainted.is_untainted_passing());

        let mut cand = base;
        cand.experimental = true;
        cand.candidate_features.push("refinement".to_owned());
        assert!(cand.is_untainted_passing());
    }

    #[test]
    fn enforces_every_cartridge_lock_admission_guard_and_iterative_depth() {
        // Schema version, unknown keys, and whitespace `reference_lean_id`
        // (including `U+001C`).
        assert!(
            parse_lock_err(
                r#"{"schema_version":2,"reference_lean_id":"v4","cartridges":[{"id":"Trusted.Core","namespace_prefix":"Trusted","stability":"vetted","parents":[],"stage_l_required":false}]}"#
            )
            .contains("schema_version")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","bogus":1,"cartridges":[{"id":"Trusted.Core","namespace_prefix":"Trusted","stability":"vetted","parents":[],"stage_l_required":false}]}"#
            )
            .contains("unexpected top-level key")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"\u001c","cartridges":[{"id":"Trusted.Core","namespace_prefix":"Trusted","stability":"vetted","parents":[],"stage_l_required":false}]}"#
            )
            .contains("reference_lean_id")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","polarized_bridge_rustc_commit":"ZZZZ","cartridges":[{"id":"Trusted.Core","namespace_prefix":"Trusted","stability":"vetted","parents":[],"stage_l_required":false}]}"#
            )
            .contains("polarized_bridge_rustc_commit")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"Trusted.Core","namespace_prefix":"Trusted","stability":"vetted","parents":[],"stage_l_required":false,"extra":1}]}"#
            )
            .contains("unexpected cartridge key")
        );

        // Grammar & duplicate checks.
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"1bad","namespace_prefix":"Trusted","stability":"vetted","parents":[],"stage_l_required":false}]}"#
            )
            .contains("id")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted..Bad","stability":"vetted","parents":[],"stage_l_required":false}]}"#
            )
            .contains("namespace_prefix")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"candidate:BadID","parents":[],"stage_l_required":false}]}"#
            )
            .contains("candidate ID")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":true}]}"#
            )
            .contains("required_semantic_epoch")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false,"decl_map_sha256":"short"}]}"#
            )
            .contains("decl_map_sha256")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false},{"id":"C2","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false}]}"#
            )
            .contains("duplicate `namespace_prefix`")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false},{"id":"C1","namespace_prefix":"Trusted.B","stability":"vetted","parents":[],"stage_l_required":false}]}"#
            )
            .contains("duplicate cartridge id")
        );

        // Core cartridge rules, unknown parent, vetted-on-candidate, cycle.
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"Trusted.Core","namespace_prefix":"Trusted.Core","stability":"candidate:bad","parents":[],"stage_l_required":false}]}"#
            )
            .contains("must be vetted")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"Root","namespace_prefix":"Trusted","stability":"vetted","parents":["Other"],"stage_l_required":false},{"id":"Other","namespace_prefix":"Trusted.Other","stability":"vetted","parents":[],"stage_l_required":false}]}"#
            )
            .contains("must not declare parents")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":["Missing"],"stage_l_required":false}]}"#
            )
            .contains("unknown parent")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"candidate:feat_a","parents":[],"stage_l_required":false},{"id":"C2","namespace_prefix":"Trusted.B","stability":"vetted","parents":["C1"],"stage_l_required":false}]}"#
            )
            .contains("candidate parent")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":["C2"],"stage_l_required":false},{"id":"C2","namespace_prefix":"Trusted.B","stability":"vetted","parents":["C1"],"stage_l_required":false}]}"#
            )
            .contains("cycle detected")
        );

        // Domain chaining and incompatibility rules.
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"Trusted.Core","namespace_prefix":"Trusted.Framework","stability":"vetted","parents":[],"stage_l_required":false},{"id":"C-Cand","namespace_prefix":"Trusted.Cand","stability":"candidate:cand_a","parents":["Trusted.Core"],"stage_l_required":false},{"id":"C-Inner","namespace_prefix":"Trusted.Cand.Inner","stability":"vetted","parents":["Trusted.Core"],"stage_l_required":false}]}"#
            )
            .contains("may not nest inside candidate")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"Trusted.Core","namespace_prefix":"Trusted.Framework","stability":"vetted","parents":[],"stage_l_required":false},{"id":"C-MIR","namespace_prefix":"Trusted.MirSemantics","stability":"vetted","parents":["Trusted.Core"],"stage_l_required":false},{"id":"C-Sub","namespace_prefix":"Trusted.MirSemantics.Sub","stability":"candidate:mir_sub","parents":["Trusted.Core"],"stage_l_required":false}]}"#
            )
            .contains("enclosing domain")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"Trusted.Core","namespace_prefix":"Trusted.Framework","stability":"vetted","parents":[],"stage_l_required":false},{"id":"C-MIR","namespace_prefix":"Trusted.MirSemantics","stability":"vetted","parents":["Trusted.Core"],"stage_l_required":false},{"id":"C-Cpp","namespace_prefix":"Trusted.Cpp","stability":"vetted","parents":["Trusted.Core"],"stage_l_required":false},{"id":"C-Sub","namespace_prefix":"Trusted.MirSemantics.Sub","stability":"candidate:mir_sub","parents":["C-MIR","C-Cpp"],"stage_l_required":false}]}"#
            )
            .contains("cross-domain parent")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"incompatible_with":["C1"],"stage_l_required":false}]}"#
            )
            .contains("incompatible with itself")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"incompatible_with":["Ghost"],"stage_l_required":false}]}"#
            )
            .contains("unknown incompatible")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"incompatible_with":["C2"],"stage_l_required":false},{"id":"C2","namespace_prefix":"Trusted.B","stability":"vetted","parents":["C1"],"incompatible_with":["C1"],"stage_l_required":false}]}"#
            )
            .contains("ancestor/descendant")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"incompatible_with":["C2"],"stage_l_required":false},{"id":"C2","namespace_prefix":"Trusted.B","stability":"vetted","parents":[],"stage_l_required":false}]}"#
            )
            .contains("asymmetric")
        );
        assert!(
            parse_lock_err(
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"Trusted.Core","namespace_prefix":"Trusted.Framework","stability":"vetted","parents":[],"stage_l_required":false},{"id":"C-A","namespace_prefix":"Trusted.A","stability":"candidate:feat_a","parents":["Trusted.Core"],"incompatible_with":["C-B"],"stage_l_required":false},{"id":"C-B","namespace_prefix":"Trusted.B","stability":"candidate:feat_b","parents":["Trusted.Core"],"incompatible_with":["C-A"],"stage_l_required":false},{"id":"C-Join","namespace_prefix":"Trusted.Join","stability":"candidate:feat_join","parents":["C-A","C-B"],"stage_l_required":false}]}"#
            )
            .contains("mutually incompatible ancestors")
        );

        // Deep 1,000-node parent chain succeeds iteratively (no recursion).
        let mut chain = Vec::with_capacity(1000);
        for i in 0..1000usize {
            let parents = if i == 0 {
                Vec::new()
            } else {
                vec![JsonValue::Str(format!("C{prev}", prev = i - 1))]
            };
            let mut obj = BTreeMap::new();
            obj.insert("id".to_owned(), JsonValue::Str(format!("C{i}")));
            obj.insert("namespace_prefix".to_owned(), JsonValue::Str(format!("Trusted.N{i}")));
            obj.insert("stability".to_owned(), JsonValue::Str("vetted".to_owned()));
            obj.insert("parents".to_owned(), JsonValue::Array(parents));
            obj.insert("stage_l_required".to_owned(), JsonValue::Bool(false));
            chain.push(JsonValue::Object(obj));
        }
        let mut root = BTreeMap::new();
        root.insert("schema_version".to_owned(), JsonValue::Int(1));
        root.insert("reference_lean_id".to_owned(), JsonValue::Str("v4.34.1".to_owned()));
        root.insert("cartridges".to_owned(), JsonValue::Array(chain));
        let deep_lock = parse_and_validate_cartridges_lock(&JsonValue::Object(root)).unwrap();
        assert_eq!(deep_lock.cartridges().len(), 1000);

        // Dense 200-node symmetric incompatibility clique validates via bitset
        // adjacency without quadratic Vec::contains or n * |E| closure blowup.
        let mut clique = Vec::with_capacity(200);
        for i in 0..200usize {
            let incompat = (0..200usize)
                .filter(|&j| j != i)
                .map(|j| JsonValue::Str(format!("K{j}")))
                .collect();
            let mut obj = BTreeMap::new();
            obj.insert("id".to_owned(), JsonValue::Str(format!("K{i}")));
            obj.insert("namespace_prefix".to_owned(), JsonValue::Str(format!("Trusted.K{i}")));
            obj.insert("stability".to_owned(), JsonValue::Str("vetted".to_owned()));
            obj.insert("parents".to_owned(), JsonValue::Array(Vec::new()));
            obj.insert("incompatible_with".to_owned(), JsonValue::Array(incompat));
            obj.insert("stage_l_required".to_owned(), JsonValue::Bool(false));
            clique.push(JsonValue::Object(obj));
        }
        let mut clique_root = BTreeMap::new();
        clique_root.insert("schema_version".to_owned(), JsonValue::Int(1));
        clique_root.insert("reference_lean_id".to_owned(), JsonValue::Str("v4.34.1".to_owned()));
        clique_root.insert("cartridges".to_owned(), JsonValue::Array(clique));
        let clique_lock =
            parse_and_validate_cartridges_lock(&JsonValue::Object(clique_root)).unwrap();
        assert_eq!(clique_lock.cartridges().len(), 200);
    }

    #[test]
    fn receipt_audit_fails_closed_on_failed_tainted_experimental_and_non_receipts() {
        // Empty JSON object -> malformed.
        assert!(matches!(
            audit_receipt_unstable_channel(&parse_json(r#"{}"#).unwrap(), &[], &BTreeSet::new()),
            Err(ReceiptAuditError::Malformed(_))
        ));

        // FailureReceipt (including explicit JSON `null` for optional
        // `elaboration_sandbox`) -> rejected (never malformed or admitted).
        for raw_fail in [
            r#"{"schema_version":3,"status":"proof_failed","taint_reasons":[],"phase":"audit","detail":"boom"}"#,
            r#"{"schema_version":3,"status":"proof_failed","taint_reasons":[],"elaboration_sandbox":null,"phase":"audit","detail":"boom"}"#,
        ] {
            let fail_rec = parse_json(raw_fail).unwrap();
            let fail_verdict =
                audit_receipt_unstable_channel(&fail_rec, &[], &BTreeSet::new()).unwrap();
            assert!(!fail_verdict.blocking_taints.is_empty());
        }
        let fail_rec = parse_json(
            r#"{"schema_version":3,"status":"proof_failed","taint_reasons":[],"phase":"audit","detail":"boom"}"#,
        )
        .unwrap();

        // Tainted receipt -> rejected.
        let tainted_rec = parse_json(
            r#"{"schema_version":3,"status":"tainted_crate_verified","taint_reasons":["sorry_in_proof"],"elaboration_sandbox":"linux_bwrap","experimental":false}"#,
        )
        .unwrap();
        let tainted_verdict =
            audit_receipt_unstable_channel(&tainted_rec, &[], &BTreeSet::new()).unwrap();
        assert!(tainted_verdict.blocking_taints.iter().any(|t| t.contains("sorry_in_proof")));

        // Live Receipt v3 `candidate_features` (such as `["refinement"]`) is
        // rejected by default on the stable channel, and admitted once
        // explicitly allowlisted via `allowed`.
        let ref_rec = parse_json(
            r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":true,"candidate_features":["refinement"]}"#,
        )
        .unwrap();
        let ref_rej = audit_receipt_unstable_channel(&ref_rec, &[], &BTreeSet::new()).unwrap();
        assert_eq!(ref_rej.stability_channel, "unstable");
        assert!(
            ref_rej.blocking_taints.iter().any(|t| t == "unallowed_candidate_feature:refinement")
        );

        let allow_ref: BTreeSet<String> = ["refinement".to_owned()].into_iter().collect();
        let ref_ok = audit_receipt_unstable_channel(&ref_rec, &[], &allow_ref).unwrap();
        assert_eq!(ref_ok.stability_channel, "unstable");
        assert!(ref_ok.blocking_taints.is_empty());

        // Unnamed `experimental: true` (no `candidate_features`) still fails
        // closed even when `allowed` is non-empty.
        let unnamed_exp = parse_json(
            r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":true}"#,
        )
        .unwrap();
        let unnamed_verdict =
            audit_receipt_unstable_channel(&unnamed_exp, &[], &allow_ref).unwrap();
        assert_eq!(unnamed_verdict.stability_channel, "unstable");
        assert!(
            unnamed_verdict.blocking_taints.iter().any(|t| t == "unallowed_experimental_receipt")
        );

        // Invalid or unsorted `candidate_features` fails closed as malformed.
        for bad_cf in [
            r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":true,"candidate_features":["BadID"]}"#,
            r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":true,"candidate_features":["refinement","memory"]}"#,
        ] {
            let parsed = parse_json(bad_cf).unwrap();
            assert!(matches!(
                audit_receipt_unstable_channel(&parsed, &[], &allow_ref),
                Err(ReceiptAuditError::Malformed(_))
            ));
        }

        // Clean untainted v3 envelope (omitted or explicit `null` for optional
        // `candidate_features`) -> unstable-channel admitted & stable.
        for raw_clean in [
            r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":false}"#,
            r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":false,"candidate_features":null}"#,
        ] {
            let clean_rec = parse_json(raw_clean).unwrap();
            let ok = audit_receipt_unstable_channel(&clean_rec, &[], &BTreeSet::new()).unwrap();
            assert_eq!(ok.stability_channel, "stable");
            assert!(ok.blocking_taints.is_empty());
        }
        let clean_rec = parse_json(
            r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":false}"#,
        )
        .unwrap();

        // Dependency receipt carrying `candidate_features: ["refinement"]`:
        // - Rejected when omitted from subject receipt (`Policy`).
        // - Admitted when folded into subject's `candidate_features` or
        //   `observed_anneal_unstable_features` (`source: "dependency"`) and
        //   explicitly allowlisted.
        assert!(matches!(
            audit_receipt_unstable_channel(&clean_rec, std::slice::from_ref(&ref_rec), &allow_ref),
            Err(ReceiptAuditError::Policy(_))
        ));
        let ref_dep_covered =
            audit_receipt_unstable_channel(&ref_rec, std::slice::from_ref(&ref_rec), &allow_ref)
                .unwrap();
        assert_eq!(ref_dep_covered.stability_channel, "unstable");
        assert!(ref_dep_covered.blocking_taints.is_empty());

        let dep_folded_via_observed = parse_json(
            r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":false,"observed_anneal_unstable_features":[{"id":"refinement","source":"dependency"}]}"#,
        )
        .unwrap();
        let ref_obs_ok =
            audit_receipt_unstable_channel(&dep_folded_via_observed, &[ref_rec], &allow_ref)
                .unwrap();
        assert_eq!(ref_obs_ok.stability_channel, "unstable");
        assert!(ref_obs_ok.blocking_taints.is_empty());

        // Failed or unnamed-experimental dependency receipts fail closed even
        // when subject is clean.
        assert!(matches!(
            audit_receipt_unstable_channel(&clean_rec, &[fail_rec], &BTreeSet::new()),
            Err(ReceiptAuditError::Policy(_))
        ));
        assert!(matches!(
            audit_receipt_unstable_channel(&clean_rec, &[unnamed_exp], &allow_ref),
            Err(ReceiptAuditError::Policy(_))
        ));

        // Ring-0 unconditional `capture_alpha` (`source: "capture"`) keeps a
        // receipt on the `unstable` channel and fails closed even when
        // `experimental: false` and `candidate_features: []` (vetted Lean
        // cartridges only).
        let cap_alpha_rec = parse_json(
            r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":false,"candidate_features":[],"observed_anneal_unstable_features":[{"id":"capture_alpha","source":"capture"}]}"#,
        )
        .unwrap();
        let cap_rej =
            audit_receipt_unstable_channel(&cap_alpha_rec, &[], &BTreeSet::new()).unwrap();
        assert_eq!(cap_rej.stability_channel, "unstable");
        assert_eq!(cap_rej.blocking_taints, ["unallowed_unstable_feature:capture_alpha"]);

        let allow_cap: BTreeSet<String> = ["capture_alpha".to_owned()].into_iter().collect();
        let cap_ok = audit_receipt_unstable_channel(&cap_alpha_rec, &[], &allow_cap).unwrap();
        assert_eq!(cap_ok.stability_channel, "unstable");
        assert!(cap_ok.blocking_taints.is_empty());

        // Dependency carrying `capture_alpha` must be folded with
        // `source: "dependency"`.
        assert!(matches!(
            audit_receipt_unstable_channel(
                &cap_alpha_rec,
                std::slice::from_ref(&cap_alpha_rec),
                &allow_cap
            ),
            Err(ReceiptAuditError::Policy(_))
        ));
    }

    #[test]
    fn parse_observed_unstable_features_fails_closed_on_malformed_or_unsorted() {
        let absent = parse_json(r#"{}"#).unwrap();
        assert!(parse_observed_unstable_features_json(&absent).unwrap().is_empty());

        let null_field = parse_json(r#"{"observed_anneal_unstable_features": null}"#).unwrap();
        assert!(parse_observed_unstable_features_json(&null_field).is_err());

        let unsorted = parse_json(
            r#"{"observed_anneal_unstable_features":[{"id":"b","source":"capture"},{"id":"a","source":"capture"}]}"#,
        )
        .unwrap();
        assert!(parse_observed_unstable_features_json(&unsorted).unwrap_err().contains("order"));

        let extra_key = parse_json(
            r#"{"observed_anneal_unstable_features":[{"id":"a","source":"capture","extra":1}]}"#,
        )
        .unwrap();
        assert!(
            parse_observed_unstable_features_json(&extra_key)
                .unwrap_err()
                .contains("unexpected key")
        );

        let valid = parse_json(
            r#"{"observed_anneal_unstable_features":[{"id":"a","source":"capture"},{"id":"a","source":"cartridge"}]}"#,
        )
        .unwrap();
        assert_eq!(parse_observed_unstable_features_json(&valid).unwrap().len(), 2);
    }

    /// Verifies Rust and Python cartridge-lock validator agreement across the
    /// 34-case corpus below. Outside this corpus,
    /// `anneal_core_verified::parse_json` is intentionally stricter than
    /// CPython's `json.loads` on lone UTF-16 surrogate escapes and integers
    /// outside `i64::MIN..=u64::MAX`.
    #[test]
    fn rust_and_python_cartridges_lock_validators_agree_on_parity_corpus() {
        use std::{
            ffi::OsString,
            io::Write as _,
            path::Path,
            process::{Command, Stdio},
        };

        let script =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../ci/check_cartridges_lock.py");
        assert!(script.is_file(), "missing {}", script.display());

        let cases: &[(&str, &str, bool)] = &[
            (
                "minimal_valid_core",
                r#"{"schema_version":1,"reference_lean_id":"v4.34.1","cartridges":[{"id":"Trusted.Core","namespace_prefix":"Trusted.Framework","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                true,
            ),
            (
                "valid_with_optional_digests_and_candidate_chain",
                r#"{"schema_version":1,"reference_lean_id":"v4.34.1","polarized_bridge_rustc_commit":"0123456789abcdef0123456789abcdef01234567","cartridges":[{"id":"Trusted.Core","namespace_prefix":"Trusted.Framework","stability":"vetted","parents":[],"stage_l_required":false,"decl_map_sha256":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"},{"id":"C-MIR","namespace_prefix":"Trusted.MirSemantics","stability":"vetted","parents":["Trusted.Core"],"stage_l_required":true,"required_semantic_epoch":1},{"id":"C-Alloc","namespace_prefix":"Trusted.MirSemantics.Alloc","stability":"candidate:mir_alloc","parents":["C-MIR"],"incompatible_with":["C-AllocAlt"],"stage_l_required":true,"required_semantic_epoch":1},{"id":"C-AllocAlt","namespace_prefix":"Trusted.MirSemantics.AllocAlt","stability":"candidate:mir_alloc_alt","parents":["C-MIR"],"incompatible_with":["C-Alloc"],"stage_l_required":true,"required_semantic_epoch":1}]}"#,
                true,
            ),
            (
                "valid_null_optional_fields",
                r#"{"schema_version":1,"reference_lean_id":"v4.34.1","polarized_bridge_rustc_commit":null,"cartridges":[{"id":"Trusted.Core","namespace_prefix":"Trusted.Framework","stability":"vetted","parents":[],"stage_l_required":false,"required_semantic_epoch":null,"decl_map_sha256":null}]}"#,
                true,
            ),
            (
                "reject_duplicate_json_key",
                r#"{"schema_version":1,"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_non_rfc_unicode_plus_escape",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"Trusted.C\u+06Fre","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_schema_version_2",
                r#"{"schema_version":2,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_extra_top_key",
                r#"{"schema_version":1,"reference_lean_id":"v4","extra":true,"cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_whitespace_only_reference_lean_id",
                r#"{"schema_version":1,"reference_lean_id":"   \t\n ","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_u001c_reference_lean_id",
                r#"{"schema_version":1,"reference_lean_id":"\u001c","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_bad_bridge_commit_uppercase",
                r#"{"schema_version":1,"reference_lean_id":"v4","polarized_bridge_rustc_commit":"ABCDEF0123456789abcdef0123456789abcdef01","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_empty_cartridges",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[]}"#,
                false,
            ),
            (
                "reject_extra_cartridge_key",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false,"unknown":1}]}"#,
                false,
            ),
            (
                "reject_bad_cartridge_id",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"9bad","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_bad_namespace_prefix_empty_seg",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted..A","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_bad_namespace_prefix_non_trusted",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Anneal.A","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_duplicate_namespace_prefix",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false},{"id":"C2","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_duplicate_cartridge_id",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false},{"id":"C1","namespace_prefix":"Trusted.B","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_bad_stability",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"candidate:BadCase","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_duplicate_parent",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C0","namespace_prefix":"Trusted.Zero","stability":"vetted","parents":[],"stage_l_required":false},{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":["C0","C0"],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_stage_l_missing_epoch",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":true}]}"#,
                false,
            ),
            (
                "reject_zero_epoch",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":true,"required_semantic_epoch":0}]}"#,
                false,
            ),
            (
                "reject_bad_decl_map_sha256",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false,"decl_map_sha256":"zzzz"}]}"#,
                false,
            ),
            (
                "reject_candidate_trusted_core",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"Trusted.Core","namespace_prefix":"Trusted.Core","stability":"candidate:bad","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_core_with_parents",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"Root","namespace_prefix":"Trusted","stability":"vetted","parents":["Other"],"stage_l_required":false},{"id":"Other","namespace_prefix":"Trusted.Other","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_unknown_parent",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":["Missing"],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_vetted_depends_on_candidate",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"candidate:feat_a","parents":[],"stage_l_required":false},{"id":"C2","namespace_prefix":"Trusted.B","stability":"vetted","parents":["C1"],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_parent_cycle",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":["C2"],"stage_l_required":false},{"id":"C2","namespace_prefix":"Trusted.B","stability":"vetted","parents":["C1"],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_vetted_inside_candidate_namespace",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.Cand","stability":"candidate:feat_a","parents":[],"stage_l_required":false},{"id":"C2","namespace_prefix":"Trusted.Cand.Inner","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_candidate_missing_enclosing_domain_ancestor",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C0","namespace_prefix":"Trusted.Core","stability":"vetted","parents":[],"stage_l_required":false},{"id":"C1","namespace_prefix":"Trusted.Mir","stability":"vetted","parents":["C0"],"stage_l_required":false},{"id":"C2","namespace_prefix":"Trusted.Mir.Sub","stability":"candidate:mir_sub","parents":["C0"],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_candidate_cross_domain_parent",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C0","namespace_prefix":"Trusted.Core","stability":"vetted","parents":[],"stage_l_required":false},{"id":"C1","namespace_prefix":"Trusted.Mir","stability":"vetted","parents":["C0"],"stage_l_required":false},{"id":"C2","namespace_prefix":"Trusted.Cpp","stability":"vetted","parents":["C0"],"stage_l_required":false},{"id":"C3","namespace_prefix":"Trusted.Mir.Sub","stability":"candidate:mir_sub","parents":["C1","C2"],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_self_incompatible",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"incompatible_with":["C1"],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_asymmetric_incompatible",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"incompatible_with":["C2"],"stage_l_required":false},{"id":"C2","namespace_prefix":"Trusted.B","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_ancestor_incompatible",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"incompatible_with":["C2"],"stage_l_required":false},{"id":"C2","namespace_prefix":"Trusted.B","stability":"vetted","parents":["C1"],"incompatible_with":["C1"],"stage_l_required":false}]}"#,
                false,
            ),
            (
                "reject_transitive_incompatible_ancestors",
                r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"C0","namespace_prefix":"Trusted.Core","stability":"vetted","parents":[],"stage_l_required":false},{"id":"C1","namespace_prefix":"Trusted.A","stability":"candidate:feat_a","parents":["C0"],"incompatible_with":["C2"],"stage_l_required":false},{"id":"C2","namespace_prefix":"Trusted.B","stability":"candidate:feat_b","parents":["C0"],"incompatible_with":["C1"],"stage_l_required":false},{"id":"C3","namespace_prefix":"Trusted.Join","stability":"candidate:feat_join","parents":["C1","C2"],"stage_l_required":false}]}"#,
                false,
            ),
        ];

        // Catch only JSON/duplicate-key parse errors so any unexpected
        // exception inside the Python validator fails the test loudly.
        let helper = r#"
import importlib.util, json, sys
spec = importlib.util.spec_from_file_location("check_cartridges_lock", sys.argv[1])
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
payload = json.loads(sys.stdin.read())
out = []
for raw in payload:
    try:
        data = mod._load_json_no_duplicate_keys(raw)
    except (json.JSONDecodeError, ValueError):
        out.append(False)
        continue
    errs = mod.validate_cartridges_lock(data)
    out.append(len(errs) == 0)
print(json.dumps(out))
"#;
        let mut stdin_json = String::from("[");
        for (i, &(_, doc, _)) in cases.iter().enumerate() {
            if i > 0 {
                stdin_json.push(',');
            }
            stdin_json.push_str(&JsonValue::Str(doc.to_owned()).to_canonical_json());
        }
        stdin_json.push(']');

        let python_bin = std::env::var_os("PYTHON").unwrap_or_else(|| {
            if Path::new("/usr/bin/python3").is_file() {
                OsString::from("/usr/bin/python3")
            } else {
                OsString::from("python3")
            }
        });
        let mut child = Command::new(&python_bin)
            .args(["-I", "-B", "-c", helper])
            .arg(&script)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn python3 for lockstep parity");
        child.stdin.as_mut().unwrap().write_all(stdin_json.as_bytes()).unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "python parity runner failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let parsed = parse_json(std::str::from_utf8(&output.stdout).unwrap()).unwrap();
        let py_results: Vec<bool> =
            parsed.as_array().unwrap().iter().map(|v| v.as_bool().unwrap()).collect();
        assert_eq!(py_results.len(), cases.len());

        for (&(name, doc, expected), py_ok) in cases.iter().zip(py_results) {
            let rust_ok =
                parse_json(doc).and_then(|v| parse_and_validate_cartridges_lock(&v)).is_ok();
            assert_eq!(rust_ok, expected, "Rust mismatch on `{name}`");
            assert_eq!(py_ok, expected, "Python mismatch on `{name}`");
            assert_eq!(rust_ok, py_ok, "Rust/Python divergence on `{name}`");
        }
    }
}
