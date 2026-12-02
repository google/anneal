// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Line-deduplicated multi-construct Pareto ranking across corpus reports.
//!
//! Blocker attribution operates at physical `(crate_name, file, line)`
//! granularity rather than raw AST-node counts so overlapping functions or
//! macro wrappers never inflate unlock impact. Distinct blocker sets are
//! collapsed into a weighted multiset before greedy plateau search and bundle
//! scoring.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    string::String,
    vec,
    vec::Vec,
};
use core::cmp::Ordering;

use serde::{Deserialize, Serialize};

use crate::{CrateScanReport, SYNTHETIC_BLOCKER_IDS};

/// Maximum number of greedy unlock steps recorded in [`ParetoReport`].
pub const MAX_GREEDY_STEPS: usize = 25;

/// Maximum number of coupled bundles retained in [`ParetoReport`].
pub const MAX_ACTIONABLE_BUNDLES: usize = 10;

/// Per-construct attribution metrics over physical blocked lines.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ParetoEntry {
    /// Blocking taxonomy construct or atomic sub-code identifier.
    pub construct_id: String,
    /// Blocked lines where this construct is the sole blocker.
    pub sole_blocker_loc: usize,
    /// Total blocked lines where this construct appears (alone or coupled).
    pub occurrence_loc: usize,
    /// Approximate equal-split attribution (`sum of 1/k` per blocked line).
    pub equal_split_credit_loc: f64,
}

/// One step in the greedy unlock sequence (single construct or plateau jump).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GreedyUnlockStep {
    /// 1-based step index in [`ParetoReport::greedy_sequence`].
    pub rank: usize,
    /// `true` when every remaining line has `>= 2` blockers and this step
    /// unlocks a coupled bundle (`false` for a single construct).
    pub is_bundle: bool,
    /// Construct IDs unlocked at this step (`len == 1` unless `is_bundle`).
    pub construct_ids: Vec<String>,
    /// Incremental blocked lines unlocked at this step given all prior steps.
    pub exact_unlock_loc: usize,
}

/// Actionable coupled blocker bundle (`2 <= |S| <= 4`) ranked by efficiency.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct CoupledBundle {
    /// Construct IDs forming the coupled blocker set on at least one line.
    pub construct_ids: Vec<String>,
    /// Blocked lines across the whole corpus unlocked by solving this bundle
    /// from scratch.
    pub exact_unlock_loc: usize,
    /// Efficiency ratio (`exact_unlock_loc / construct_ids.len()`).
    pub unlock_per_construct_loc: f64,
}

/// Line-deduplicated multi-blocker Pareto summary across scanned crates.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ParetoReport {
    /// Physical lines blocked by at least one non-synthetic blocker.
    pub total_blocked_loc: usize,
    /// Physical lines excluded because they had only synthetic scanner/compiler
    /// blockers (`SYNTHETIC_BLOCKER_IDS`).
    pub synthetic_only_blocked_loc: usize,
    /// `true` when blocked lines remained after [`MAX_GREEDY_STEPS`] steps.
    pub greedy_truncated: bool,
    /// Per-construct attribution sorted by exact rational credit, then
    /// `sole_blocker_loc`, then `construct_id`.
    pub entries: Vec<ParetoEntry>,
    /// Capped greedy unlock sequence (up to [`MAX_GREEDY_STEPS`] steps).
    pub greedy_sequence: Vec<GreedyUnlockStep>,
    /// Top coupled blocker bundles of size `2..=4` (up to
    /// [`MAX_ACTIONABLE_BUNDLES`]).
    pub actionable_bundles: Vec<CoupledBundle>,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a.max(1)
}

fn add_fraction(num: u128, den: u128, add_n: u128, add_d: u128) -> Option<(u128, u128)> {
    let g = gcd_u128(den, add_d);
    let den_s = den / g;
    let add_s = add_d / g;
    let lhs = num.checked_mul(add_s)?;
    let rhs = add_n.checked_mul(den_s)?;
    let sum_n = lhs.checked_add(rhs)?;
    let new_d = den.checked_mul(add_s)?;
    let g2 = gcd_u128(sum_n, new_d);
    Some((sum_n / g2, new_d / g2))
}

fn rational_sum(counts: &BTreeMap<usize, usize>) -> Option<(u128, u128)> {
    let (mut num, mut den) = (0u128, 1u128);
    for (&k, &cnt) in counts {
        (num, den) = add_fraction(num, den, cnt as u128, k as u128)?;
    }
    Some((num, den))
}

fn cmp_bundle_efficiency(a_gain: usize, a_len: usize, b_gain: usize, b_len: usize) -> Ordering {
    let lhs = (a_gain as u128).saturating_mul(b_len as u128);
    let rhs = (b_gain as u128).saturating_mul(a_len as u128);
    lhs.cmp(&rhs)
}

/// Compute physical-line-deduplicated Pareto attribution, greedy unlock
/// sequence (up to [`MAX_GREEDY_STEPS`] steps, jumping plateaus when every
/// remaining line has `>= 2` blockers), and top-[`MAX_ACTIONABLE_BUNDLES`]
/// coupled bundles (`2 <= |S| <= 4`).
///
/// Entries in [`SYNTHETIC_BLOCKER_IDS`] (compiler crashes, version mismatches,
/// duplicate or missing function indices) are stripped before attribution and
/// synthetic-only lines are tracked separately in `synthetic_only_blocked_loc`.
/// Real crate/unit taxonomy gates (such as `crate_gate_native_libs`) stay
/// included because they appear in `canonical_taxonomy_v1.json` and genuinely
/// block every line of that unit.
pub fn compute_line_dedup_pareto(reports: &[CrateScanReport]) -> ParetoReport {
    let mut line_blockers: BTreeMap<(String, String, u32), BTreeSet<String>> = BTreeMap::new();
    let mut synthetic_lines: BTreeSet<(String, String, u32)> = BTreeSet::new();
    for r in reports {
        for f in &r.functions {
            if f.transitive_admissible || f.transitive_blockers.is_empty() {
                continue;
            }
            let non_syn: Vec<&str> = f
                .transitive_blockers
                .iter()
                .map(String::as_str)
                .filter(|b| !SYNTHETIC_BLOCKER_IDS.contains(b))
                .collect();
            for (file, line) in &f.unique_source_lines {
                let key = (r.crate_name.clone(), file.clone(), *line);
                if non_syn.is_empty() {
                    if !line_blockers.contains_key(&key) {
                        synthetic_lines.insert(key);
                    }
                } else {
                    synthetic_lines.remove(&key);
                    line_blockers
                        .entry(key)
                        .or_default()
                        .extend(non_syn.iter().map(|s| (*s).into()));
                }
            }
        }
    }

    let synthetic_only_blocked_loc = synthetic_lines.len();
    let mut set_counts: BTreeMap<BTreeSet<String>, usize> = BTreeMap::new();
    for bset in line_blockers.into_values() {
        *set_counts.entry(bset).or_default() += 1;
    }

    let total_blocked_loc: usize = set_counts.values().copied().sum();
    let mut sole: BTreeMap<String, usize> = BTreeMap::new();
    let mut freq: BTreeMap<String, usize> = BTreeMap::new();
    let mut credit_f: BTreeMap<String, f64> = BTreeMap::new();
    let mut credit_r: BTreeMap<String, BTreeMap<usize, usize>> = BTreeMap::new();
    let mut distinct_bundles: BTreeSet<Vec<String>> = BTreeSet::new();

    for (bset, count) in &set_counts {
        let k = bset.len();
        if k == 1
            && let Some(only) = bset.iter().next()
        {
            *sole.entry(only.clone()).or_default() += *count;
        } else if (2..=4).contains(&k) {
            distinct_bundles.insert(bset.iter().cloned().collect());
        }
        for c in bset {
            *freq.entry(c.clone()).or_default() += *count;
            *credit_f.entry(c.clone()).or_default() += (*count as f64) / (k as f64);
            *credit_r.entry(c.clone()).or_default().entry(k).or_default() += *count;
        }
    }

    // Precompute exact rationals for the full sort so every comparison uses one
    // consistent total order (never mixing exact rational and `f64` fallback).
    let exact_credits: Option<BTreeMap<&str, (u128, u128)>> = (|| {
        let mut map = BTreeMap::new();
        let (mut max_n, mut max_d) = (0u128, 1u128);
        for (cid, counts) in &credit_r {
            let (n, d) = rational_sum(counts)?;
            max_n = max_n.max(n);
            max_d = max_d.max(d);
            map.insert(cid.as_str(), (n, d));
        }
        max_n.checked_mul(max_d)?;
        Some(map)
    })();

    let mut entries: Vec<ParetoEntry> = freq
        .keys()
        .map(|cid| ParetoEntry {
            construct_id: cid.clone(),
            sole_blocker_loc: *sole.get(cid).unwrap_or(&0),
            occurrence_loc: *freq.get(cid).unwrap_or(&0),
            equal_split_credit_loc: *credit_f.get(cid).unwrap_or(&0.0),
        })
        .collect();
    entries.sort_by(|a, b| {
        let credit_ord = if let Some(ex) = &exact_credits {
            let (bn, bd) = ex[b.construct_id.as_str()];
            let (an, ad) = ex[a.construct_id.as_str()];
            bn.saturating_mul(ad).cmp(&an.saturating_mul(bd))
        } else {
            b.equal_split_credit_loc.total_cmp(&a.equal_split_credit_loc)
        };
        credit_ord
            .then_with(|| b.sole_blocker_loc.cmp(&a.sole_blocker_loc))
            .then_with(|| a.construct_id.cmp(&b.construct_id))
    });

    // Greedy unlock sequence over collapsed multiset `(set, line_count)`.
    let mut remaining: BTreeMap<BTreeSet<String>, usize> = set_counts.clone();
    let mut greedy_sequence = Vec::new();
    for rank in 1..=MAX_GREEDY_STEPS {
        if remaining.is_empty() {
            break;
        }
        let mut delta1: BTreeMap<String, usize> = BTreeMap::new();
        for (bset, &count) in &remaining {
            if bset.len() == 1
                && let Some(c) = bset.iter().next()
            {
                *delta1.entry(c.clone()).or_default() += count;
            }
        }
        let step_unlocked: BTreeSet<String>;
        if let Some((best_c, best_w)) =
            delta1.into_iter().max_by(|(c1, w1), (c2, w2)| w1.cmp(w2).then_with(|| c2.cmp(c1)))
        {
            step_unlocked = BTreeSet::from([best_c.clone()]);
            greedy_sequence.push(GreedyUnlockStep {
                rank,
                is_bundle: false,
                construct_ids: vec![best_c],
                exact_unlock_loc: best_w,
            });
        } else {
            let mut best: Option<(Vec<String>, usize)> = None;
            for cand_set in remaining.keys() {
                let cand: Vec<String> = cand_set.iter().cloned().collect();
                let gain: usize =
                    remaining.iter().filter(|(r, _)| r.is_subset(cand_set)).map(|(_, &c)| c).sum();
                let replace = match &best {
                    None => true,
                    Some((bc, bg)) => cmp_bundle_efficiency(gain, cand.len(), *bg, bc.len())
                        .then_with(|| gain.cmp(bg))
                        .then_with(|| bc.cmp(&cand))
                        .is_gt(),
                };
                if replace {
                    best = Some((cand, gain));
                }
            }
            let Some((bundle, gain)) = best else { break };
            step_unlocked = bundle.iter().cloned().collect();
            greedy_sequence.push(GreedyUnlockStep {
                rank,
                is_bundle: true,
                construct_ids: bundle,
                exact_unlock_loc: gain,
            });
        }

        let mut next_rem: BTreeMap<BTreeSet<String>, usize> = BTreeMap::new();
        for (mut bset, count) in remaining {
            bset.retain(|c| !step_unlocked.contains(c));
            if !bset.is_empty() {
                *next_rem.entry(bset).or_default() += count;
            }
        }
        remaining = next_rem;
    }
    let greedy_truncated = !remaining.is_empty();

    let mut actionable_bundles: Vec<CoupledBundle> = distinct_bundles
        .into_iter()
        .map(|s| {
            let sset: BTreeSet<String> = s.iter().cloned().collect();
            let exact: usize =
                set_counts.iter().filter(|(it, _)| it.is_subset(&sset)).map(|(_, &c)| c).sum();
            CoupledBundle {
                unlock_per_construct_loc: (exact as f64) / (s.len() as f64),
                construct_ids: s,
                exact_unlock_loc: exact,
            }
        })
        .collect();
    actionable_bundles.sort_by(|a, b| {
        cmp_bundle_efficiency(
            b.exact_unlock_loc,
            b.construct_ids.len(),
            a.exact_unlock_loc,
            a.construct_ids.len(),
        )
        .then_with(|| b.exact_unlock_loc.cmp(&a.exact_unlock_loc))
        .then_with(|| a.construct_ids.cmp(&b.construct_ids))
    });
    actionable_bundles.truncate(MAX_ACTIONABLE_BUNDLES);

    ParetoReport {
        total_blocked_loc,
        synthetic_only_blocked_loc,
        greedy_truncated,
        entries,
        greedy_sequence,
        actionable_bundles,
    }
}
