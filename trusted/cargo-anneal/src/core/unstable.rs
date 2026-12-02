// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure receipt data types and verdict-channel evaluation for opt-in Anneal
//! unstable features (`observed_anneal_unstable_features[]`).

use std::{cmp::Ordering, collections::BTreeSet};

use serde::{Deserialize, Serialize};

/// Surface through which verification observed an unstable feature.
///
/// Ordered lexicographically by canonical JSON string (`"capture"` <
/// `"cartridge"` < `"dependency"` < `"spec_prelude"`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(into = "String", from = "String")]
pub enum ObservedUnstableSource {
    /// Recorded in `capture_unstable_features[]` by Stage O / Stage L.
    Capture,
    /// Derived from a `candidate:<id>` cartridge owning an exported declaration
    /// (or one of its declared ancestors).
    Cartridge,
    /// Folded transitively from a verified dependency.
    Dependency,
    /// Derived from a `Specs.Unstable.<id>` declaration in the pinned
    /// specification cone.
    SpecPrelude,
    /// Unrecognized source kind recorded by a malformed or newer receipt
    /// (flagged as an invariant violation while preserved in
    /// `observed_anneal_unstable_features` so channel, render, and diff gates
    /// never downgrade to `Stable`).
    Unknown(String),
}

impl ObservedUnstableSource {
    /// Return the canonical JSON string representation of this source.
    pub fn as_str(&self) -> &str {
        match self {
            Self::Capture => "capture",
            Self::Cartridge => "cartridge",
            Self::Dependency => "dependency",
            Self::SpecPrelude => "spec_prelude",
            Self::Unknown(raw) => raw.as_str(),
        }
    }

    /// Parse a known canonical JSON string representation of this source.
    pub fn parse_str(raw: &str) -> Option<Self> {
        match raw {
            "capture" => Some(Self::Capture),
            "cartridge" => Some(Self::Cartridge),
            "dependency" => Some(Self::Dependency),
            "spec_prelude" => Some(Self::SpecPrelude),
            _ => None,
        }
    }
}

impl Ord for ObservedUnstableSource {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.as_str(), matches!(self, Self::Unknown(_)))
            .cmp(&(other.as_str(), matches!(other, Self::Unknown(_))))
    }
}

impl PartialOrd for ObservedUnstableSource {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl From<ObservedUnstableSource> for String {
    fn from(source: ObservedUnstableSource) -> Self {
        source.as_str().to_owned()
    }
}

impl From<String> for ObservedUnstableSource {
    fn from(raw: String) -> Self {
        Self::parse_str(&raw).unwrap_or(Self::Unknown(raw))
    }
}

/// One unstable feature observed directly from verified artifacts.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ObservedUnstableFeature {
    pub id: String,
    pub source: ObservedUnstableSource,
}

/// Stability channel computed by auditing
/// `observed_anneal_unstable_features[]`.
/// Orthogonal to `status` and `taint_reasons`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StabilityChannel {
    Stable,
    Unstable,
}

impl StabilityChannel {
    /// Return the canonical lowercase channel identifier (`"stable"` or
    /// `"unstable"`).
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Stable => "stable",
            Self::Unstable => "unstable",
        }
    }
}

/// Result of evaluating observed unstable features against an auditor's
/// `--allow-anneal-unstable` allowlist.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct UnstableChannelAudit {
    pub stability_channel: StabilityChannel,
    pub allowed_anneal_unstable: Vec<String>,
    /// Blocking policy failures (`unallowed_unstable_feature:<id>`) that must
    /// be explicitly admitted via `--allow-anneal-unstable=<id>`.
    pub blocking_taints: Vec<String>,
}

/// Fold dependency observed features into a consumer's observed set, tagging
/// every folded ID with [`ObservedUnstableSource::Dependency`].
pub fn fold_observed_features(
    direct: &[ObservedUnstableFeature],
    dep_observed: &[ObservedUnstableFeature],
) -> Vec<ObservedUnstableFeature> {
    let mut set: BTreeSet<ObservedUnstableFeature> = direct.iter().cloned().collect();
    for dep in dep_observed {
        set.insert(ObservedUnstableFeature {
            id: dep.id.clone(),
            source: ObservedUnstableSource::Dependency,
        });
    }
    set.into_iter().collect()
}

/// Evaluate `observed` against the relying party's `allowed` set.
///
/// Any observed feature ID absent from `allowed` emits a blocking policy
/// failure `unallowed_unstable_feature:<id>`. When `observed` is empty, the
/// channel is [`StabilityChannel::Stable`]; otherwise
/// [`StabilityChannel::Unstable`].
pub fn evaluate_unstable_channel(
    observed: &[ObservedUnstableFeature],
    allowed: &BTreeSet<String>,
) -> UnstableChannelAudit {
    let stability_channel =
        if observed.is_empty() { StabilityChannel::Stable } else { StabilityChannel::Unstable };
    let observed_ids: BTreeSet<&str> = observed.iter().map(|entry| entry.id.as_str()).collect();
    let blocking_taints: Vec<String> = observed_ids
        .into_iter()
        .filter(|id| !allowed.contains(*id))
        .map(|id| format!("unallowed_unstable_feature:{id}"))
        .collect();
    UnstableChannelAudit {
        stability_channel,
        allowed_anneal_unstable: allowed.iter().cloned().collect(),
        blocking_taints,
    }
}
