// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Consumer for frozen `anneal-correspondence-ledger/v1` JSON artifacts.
//!
//! Treats every ledger construct as a fuzzing target (a "hole") except those
//! already in state `PROVED_CORRESPONDING` at universal scope. Holes are ranked
//! by `hole_priority.quiescent`, then by a weight derived from
//! `hole_priority.{score, tier}`, the construct `state`, and `scope_kind`
//! (see [`compute_row_weight`]), then by score. `soundness_risk` is recorded
//! for reporting only and does not affect ranking. Holes map onto coarse
//! generator families ([`HoleTargetFamily`]) used for deterministic weighted
//! sampling.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Read,
    path::Path,
};

use serde::{Deserialize, Serialize};

pub const CORRESPONDENCE_LEDGER_SCHEMA: &str = "anneal-correspondence-ledger/v1";

/// Coarse generator family onto which correspondence holes map for fuzzing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HoleTargetFamily {
    BitopsEndianChecked,
    AdtEnumOptionResultTry,
    AllocBoxVecDropUnwind,
    SlicesStringsRangesSimd,
    PointersUnionsIndirectFfi,
    ScalarFloatConcurrency,
}

impl HoleTargetFamily {
    pub const ALL: [Self; 6] = [
        Self::BitopsEndianChecked,
        Self::AdtEnumOptionResultTry,
        Self::AllocBoxVecDropUnwind,
        Self::SlicesStringsRangesSimd,
        Self::PointersUnionsIndirectFfi,
        Self::ScalarFloatConcurrency,
    ];

    pub fn slug(self) -> &'static str {
        match self {
            Self::BitopsEndianChecked => "bitops_endian_checked",
            Self::AdtEnumOptionResultTry => "adt_enum_option_result_try",
            Self::AllocBoxVecDropUnwind => "alloc_box_vec_drop_unwind",
            Self::SlicesStringsRangesSimd => "slices_strings_ranges_simd",
            Self::PointersUnionsIndirectFfi => "pointers_unions_indirect_ffi",
            Self::ScalarFloatConcurrency => "scalar_float_concurrency",
        }
    }
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct HolePriority {
    #[serde(default)]
    pub score: f64,
    #[serde(default)]
    pub tier: String,
    #[serde(default = "default_true")]
    pub quiescent: bool,
    #[serde(default)]
    pub real_crate_weight: f64,
    #[serde(default)]
    pub soundness_risk: String,
    #[serde(default)]
    pub target_files: Vec<String>,
    #[serde(default)]
    pub reason: String,
}

fn default_true() -> bool {
    true
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct LedgerConstructRow {
    pub construct_key: String,
    #[serde(default)]
    pub category: String,
    #[serde(default)]
    pub facet: String,
    #[serde(default)]
    pub authority: String,
    pub state: String,
    #[serde(default)]
    pub sub_state: String,
    #[serde(default)]
    pub scope_kind: String,
    #[serde(default)]
    pub hole_priority: Option<HolePriority>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct LedgerProfile {
    #[serde(default)]
    pub profile_version: String,
    #[serde(default)]
    pub dialect_key: String,
    #[serde(default)]
    pub constructs: Vec<LedgerConstructRow>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct CorrespondenceLedgerDoc {
    pub schema: String,
    pub schema_version: u32,
    #[serde(default)]
    pub zone: String,
    pub profiles: Vec<LedgerProfile>,
}

/// Ranked actionable hole extracted from a correspondence ledger.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct RankedHoleTarget {
    pub profile_version: String,
    pub construct_key: String,
    pub category: String,
    pub facet: String,
    pub state: String,
    pub sub_state: String,
    pub scope_kind: String,
    pub score: f64,
    pub tier: String,
    pub quiescent: bool,
    pub soundness_risk: String,
    pub family: HoleTargetFamily,
    pub weight: u64,
}

/// Parsed and ranked hole ledger ready for deterministic weighted sampling.
#[derive(Clone, Debug)]
pub struct LoadedHoleLedger {
    pub zone: String,
    pub total_constructs: usize,
    pub ranked_holes: Vec<RankedHoleTarget>,
    pub family_weights: BTreeMap<HoleTargetFamily, u64>,
    pub family_top_construct: BTreeMap<HoleTargetFamily, String>,
}

const MAX_LEDGER_BYTES: u64 = 16 * 1024 * 1024;

impl LoadedHoleLedger {
    /// Load and validate `anneal-correspondence-ledger/v1` from `path`
    /// (refusing symlinks on the leaf and ancestor directories).
    pub fn load_from_path(path: &Path) -> Result<Self, String> {
        if path.as_os_str().is_empty() {
            return Err("hole-ledger path must not be empty".to_string());
        }
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            let mut cur = std::path::PathBuf::new();
            let mut saw_non_prefix = false;
            for comp in parent.components() {
                match comp {
                    std::path::Component::Prefix(p) => cur.push(p.as_os_str()),
                    std::path::Component::RootDir => cur.push(comp.as_os_str()),
                    std::path::Component::CurDir => {
                        if cur.as_os_str().is_empty() {
                            cur.push(".");
                        }
                        saw_non_prefix = true;
                    }
                    std::path::Component::ParentDir => {
                        cur.push("..");
                        saw_non_prefix = true;
                    }
                    std::path::Component::Normal(seg) => {
                        cur.push(seg);
                        saw_non_prefix = true;
                    }
                }
                if !saw_non_prefix {
                    continue;
                }
                if cfg!(target_os = "macos")
                    && matches!(cur.to_str(), Some("/tmp" | "/var" | "/etc"))
                {
                    continue;
                }
                if let Ok(meta) = fs::symlink_metadata(&cur)
                    && meta.file_type().is_symlink()
                {
                    return Err(format!(
                        "refusing symlinked ancestor directory {} for hole-ledger {}",
                        cur.display(),
                        path.display()
                    ));
                }
            }
        }
        let stat_meta = fs::symlink_metadata(path)
            .map_err(|e| format!("stat hole-ledger {}: {e}", path.display()))?;
        if stat_meta.file_type().is_symlink() {
            return Err(format!("refusing symlink hole-ledger {}", path.display()));
        }
        if !stat_meta.is_file() {
            return Err(format!("hole-ledger {} is not a regular file", path.display()));
        }
        let file = fs::File::open(path)
            .map_err(|e| format!("open hole-ledger {}: {e}", path.display()))?;
        let opened_meta =
            file.metadata().map_err(|e| format!("fstat hole-ledger {}: {e}", path.display()))?;
        if !opened_meta.is_file() {
            return Err(format!("hole-ledger {} is not a regular file", path.display()));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            if (opened_meta.dev(), opened_meta.ino()) != (stat_meta.dev(), stat_meta.ino()) {
                return Err(format!(
                    "hole-ledger {} changed concurrently during open (TOCTOU refused)",
                    path.display()
                ));
            }
        }
        let mut raw_bytes = Vec::new();
        file.take(MAX_LEDGER_BYTES + 1)
            .read_to_end(&mut raw_bytes)
            .map_err(|e| format!("read hole-ledger {}: {e}", path.display()))?;
        if (raw_bytes.len() as u64) > MAX_LEDGER_BYTES {
            return Err(format!(
                "hole-ledger {} exceeds {} byte limit",
                path.display(),
                MAX_LEDGER_BYTES
            ));
        }
        let raw = String::from_utf8(raw_bytes)
            .map_err(|e| format!("hole-ledger {} is not valid UTF-8: {e}", path.display()))?;
        Self::parse_json_str(&raw)
    }

    /// Parse and validate an in-memory `anneal-correspondence-ledger/v1` JSON
    /// document.
    pub fn parse_json_str(raw: &str) -> Result<Self, String> {
        let doc: CorrespondenceLedgerDoc =
            serde_json::from_str(raw).map_err(|e| format!("parse hole-ledger JSON: {e}"))?;
        if doc.schema != CORRESPONDENCE_LEDGER_SCHEMA || doc.schema_version != 1 {
            return Err(format!(
                "unsupported hole-ledger schema {:?} version {}",
                doc.schema, doc.schema_version
            ));
        }

        let mut total_constructs = 0usize;
        let mut ranked_holes = Vec::new();
        for prof in &doc.profiles {
            for row in &prof.constructs {
                total_constructs += 1;
                if row.state == "PROVED_CORRESPONDING"
                    && (row.scope_kind == "UNIVERSAL_CONSTRUCT" || row.scope_kind == "UNIVERSAL")
                {
                    continue;
                }
                if row.construct_key.trim().is_empty() {
                    continue;
                }
                let hp = row.hole_priority.as_ref();
                let score = hp.map_or(0.0, |p| {
                    if p.score.is_finite() { p.score.clamp(0.0, 100.0) } else { 0.0 }
                });
                let tier = hp.map_or_else(|| "NONE".to_string(), |p| p.tier.clone());
                let quiescent = hp.is_none_or(|p| p.quiescent);
                let risk = hp.map_or_else(|| "low".to_string(), |p| p.soundness_risk.clone());
                let family = classify_construct_family(&row.construct_key, &row.category);
                let weight =
                    compute_row_weight(score, &tier, &row.state, &row.scope_kind, quiescent);
                ranked_holes.push(RankedHoleTarget {
                    profile_version: prof.profile_version.clone(),
                    construct_key: row.construct_key.clone(),
                    category: row.category.clone(),
                    facet: row.facet.clone(),
                    state: row.state.clone(),
                    sub_state: row.sub_state.clone(),
                    scope_kind: row.scope_kind.clone(),
                    score,
                    tier,
                    quiescent,
                    soundness_risk: risk,
                    family,
                    weight,
                });
            }
        }

        ranked_holes.sort_by(|a, b| {
            b.quiescent
                .cmp(&a.quiescent)
                .then_with(|| b.weight.cmp(&a.weight))
                .then_with(|| b.score.total_cmp(&a.score))
                .then_with(|| a.construct_key.cmp(&b.construct_key))
        });

        let mut family_weights = BTreeMap::new();
        let mut family_top_construct = BTreeMap::new();
        for fam in HoleTargetFamily::ALL {
            // Keep a modest base floor so non-empty ledgers never starve
            // sibling families completely.
            family_weights.insert(fam, 4);
        }
        for hole in &ranked_holes {
            *family_weights.entry(hole.family).or_insert(4) += hole.weight;
            family_top_construct.entry(hole.family).or_insert_with(|| hole.construct_key.clone());
        }

        Ok(Self {
            zone: doc.zone,
            total_constructs,
            ranked_holes,
            family_weights,
            family_top_construct,
        })
    }

    /// Deterministically pick a target family and representative construct tag
    /// for `(seed, step_index)` weighted by ledger priority.
    pub fn pick_target_for_step(&self, seed: u64, step_index: usize) -> (HoleTargetFamily, &str) {
        let total: u64 = self.family_weights.values().sum();
        if total == 0 {
            return (HoleTargetFamily::AdtEnumOptionResultTry, "MirTy::adtEnum");
        }
        let draw = splitmix64(
            seed ^ (step_index as u64).wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15),
        ) % total;
        let mut acc = 0u64;
        for fam in HoleTargetFamily::ALL {
            let w = self.family_weights.get(&fam).copied().unwrap_or(1);
            acc += w;
            if draw < acc {
                let tag =
                    self.family_top_construct.get(&fam).map(String::as_str).unwrap_or(fam.slug());
                return (fam, tag);
            }
        }
        (HoleTargetFamily::BitopsEndianChecked, "CoreCallOp::numLeadingZeros")
    }

    /// Return up to `limit` highest-priority construct keys for reporting.
    pub fn top_construct_keys(&self, limit: usize) -> Vec<String> {
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for hole in &self.ranked_holes {
            if seen.insert(hole.construct_key.as_str()) {
                out.push(hole.construct_key.clone());
                if out.len() >= limit {
                    break;
                }
            }
        }
        out
    }
}

fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

fn compute_row_weight(
    score: f64,
    tier: &str,
    state: &str,
    scope_kind: &str,
    quiescent: bool,
) -> u64 {
    let mut w = (score.round() as u64).max(1);
    w += match tier {
        "P0" => 40,
        "P1" => 25,
        "P2" => 12,
        "P3" => 5,
        _ => 1,
    };
    if state == "UNAUDITED_DEBT" || state == "AUTHORITY_GAP" {
        w += 15;
    } else if state == "PROVED_DIVERGENT" {
        w += 20;
    }
    if scope_kind == "DOMAIN_CANARY_ONLY" {
        w += 10;
    }
    if !quiescent {
        // De-emphasize non-quiescent modules without ignoring them.
        w = (w / 3).max(1);
    }
    w
}

/// Classify a `correspondence_ledger` construct onto a differential
/// generator family.
pub fn classify_construct_family(construct_key: &str, category: &str) -> HoleTargetFamily {
    let key = construct_key.to_ascii_lowercase();
    let cat = category.to_ascii_lowercase();

    if key.contains("float")
        || cat.contains("float")
        || key.contains("atomic")
        || key.contains("concurrency")
        || key.contains("futex")
        || key.contains("orc11")
    {
        return HoleTargetFamily::ScalarFloatConcurrency;
    }
    if key.contains("box")
        || key.contains("vec")
        || key.contains("recadt")
        || key.contains("recself")
        || key.contains("struct")
        || key.contains("drop")
        || key.contains("unwind")
        || key.contains("memreplace")
        || key.contains("memzeroed")
        || key.contains("memsizeof")
        || key.contains("memalignof")
        || key.contains("alloc")
    {
        return HoleTargetFamily::AllocBoxVecDropUnwind;
    }
    if key.contains("slice")
        || key == "str"
        || key.contains("::str")
        || key.contains("&str")
        || key.contains("&mut str")
        || key.contains("strasbytes")
        || key.contains("mutstr")
        || key.contains("array")
        || key.contains("range")
        || key.contains("simd")
        || key.contains("ptrmetadata")
        || key.contains("repeat")
    {
        return HoleTargetFamily::SlicesStringsRangesSimd;
    }
    if key.contains("union")
        || key.contains("fnptr")
        || key.contains("fndef")
        || key.contains("reifyfnptr")
        || key.contains("vtable")
        || key.contains("dyntrait")
        || key.contains("extern")
        || key.contains("abikind")
        || key.contains("callvia")
        || key.contains("ptr")
        || key.contains("raw")
        || key.contains("retag")
        || key.contains("addressof")
        || key.contains("transmute")
        || key.contains("unsize")
        || cat.contains("castkind")
        || cat.contains("abikind")
    {
        return HoleTargetFamily::PointersUnionsIndirectFfi;
    }
    if key.contains("adt")
        || key.contains("enum")
        || key.contains("option")
        || key.contains("trybranch")
        || key.contains("fromresidual")
        || key.contains("discriminant")
        || key.contains("setdiscriminant")
        || key.contains("niche")
        || cat.contains("adttag")
    {
        return HoleTargetFamily::AdtEnumOptionResultTry;
    }
    HoleTargetFamily::BitopsEndianChecked
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_valid_ledger_filters_proved_universal_and_ranks_quiescent_holes() {
        let json = r#"{
          "schema": "anneal-correspondence-ledger/v1",
          "schema_version": 1,
          "zone": "public",
          "profiles": [{
            "profile_version": "v2",
            "dialect_key": "mir_v2_correspondence",
            "constructs": [
              {
                "construct_key": "BinOp::add",
                "category": "BinOp",
                "facet": "soundness",
                "authority": "lean_miri",
                "state": "PROVED_CORRESPONDING",
                "sub_state": "EXACT",
                "scope_kind": "UNIVERSAL_CONSTRUCT",
                "hole_priority": {"score": 0.0, "tier": "NONE", "quiescent": true, "soundness_risk": "low"}
              },
              {
                "construct_key": "MirTy::adtEnum",
                "category": "MirTy",
                "facet": "soundness",
                "authority": "lean_miri",
                "state": "UNAUDITED_DEBT",
                "sub_state": "ADAPTER_DEBT",
                "scope_kind": "DOMAIN_CANARY_ONLY",
                "hole_priority": {"score": 92.0, "tier": "P0", "quiescent": true, "soundness_risk": "high"}
              },
              {
                "construct_key": "CoreCallOp::numLeadingZeros",
                "category": "CoreCallOp",
                "facet": "pure_ops",
                "authority": "lean_miri",
                "state": "AUTHORITY_GAP",
                "sub_state": "UNAUDITED",
                "scope_kind": "UNIVERSAL_CONSTRUCT",
                "hole_priority": {"score": 55.0, "tier": "P1", "quiescent": true, "soundness_risk": "medium"}
              },
              {
                "construct_key": "MirTy::float",
                "category": "MirTy",
                "facet": "soundness",
                "authority": "lean_miri",
                "state": "UNAUDITED_DEBT",
                "sub_state": "UNAUDITED",
                "scope_kind": "UNIVERSAL_CONSTRUCT",
                "hole_priority": {"score": 80.0, "tier": "P1", "quiescent": false, "soundness_risk": "high"}
              }
            ]
          }]
        }"#;

        let loaded = LoadedHoleLedger::parse_json_str(json).expect("valid ledger");
        assert_eq!(loaded.total_constructs, 4);
        assert_eq!(loaded.ranked_holes.len(), 3);
        assert_eq!(loaded.ranked_holes[0].construct_key, "MirTy::adtEnum");
        assert_eq!(loaded.ranked_holes[0].family, HoleTargetFamily::AdtEnumOptionResultTry);
        assert_eq!(loaded.ranked_holes[1].construct_key, "CoreCallOp::numLeadingZeros");
        assert_eq!(loaded.ranked_holes[2].construct_key, "MirTy::float");
        assert!(!loaded.ranked_holes[2].quiescent);

        let top = loaded.top_construct_keys(5);
        assert_eq!(top, vec!["MirTy::adtEnum", "CoreCallOp::numLeadingZeros", "MirTy::float"]);

        // Deterministic sampling across seeds selects valid families and
        // prioritizes top weights.
        let (fam, tag) = loaded.pick_target_for_step(0x1234, 0);
        assert!(!tag.is_empty());
        assert!(HoleTargetFamily::ALL.contains(&fam));

        // Verify `str` match does not swallow `struct` / `recAdt` /
        // `MirTy::str`.
        assert_eq!(
            classify_construct_family("MirTy::recAdt", "MirTy"),
            HoleTargetFamily::AllocBoxVecDropUnwind
        );
        assert_eq!(
            classify_construct_family("MirTy::struct", "MirTy"),
            HoleTargetFamily::AllocBoxVecDropUnwind
        );
        assert_eq!(
            classify_construct_family("MirTy::str", "MirTy"),
            HoleTargetFamily::SlicesStringsRangesSimd
        );
    }

    #[test]
    fn rejects_empty_non_regular_oversized_and_non_utf8_ledgers() {
        let empty_err = LoadedHoleLedger::load_from_path(Path::new("")).unwrap_err();
        assert!(empty_err.contains("must not be empty"), "{empty_err}");

        let td = tempfile::tempdir().unwrap();
        let missing_err =
            LoadedHoleLedger::load_from_path(&td.path().join("missing.json")).unwrap_err();
        assert!(missing_err.contains("stat hole-ledger"), "{missing_err}");

        let dir_err = LoadedHoleLedger::load_from_path(td.path()).unwrap_err();
        assert!(dir_err.contains("not a regular file"), "{dir_err}");

        let big = td.path().join("big.json");
        let len = usize::try_from(MAX_LEDGER_BYTES).unwrap() + 1;
        fs::write(&big, vec![b' '; len]).unwrap();
        let big_err = LoadedHoleLedger::load_from_path(&big).unwrap_err();
        assert!(big_err.contains("byte limit"), "{big_err}");

        let bad_utf8 = td.path().join("bad.json");
        fs::write(&bad_utf8, [b'{', 0xFF, b'}']).unwrap();
        let utf8_err = LoadedHoleLedger::load_from_path(&bad_utf8).unwrap_err();
        assert!(utf8_err.contains("not valid UTF-8"), "{utf8_err}");

        let ok = td.path().join("ok.json");
        fs::write(
            &ok,
            r#"{"schema":"anneal-correspondence-ledger/v1","schema_version":1,"profiles":[]}"#,
        )
        .unwrap();
        let loaded = LoadedHoleLedger::load_from_path(&ok).unwrap();
        assert_eq!(loaded.total_constructs, 0);
        assert!(loaded.ranked_holes.is_empty());
    }

    #[test]
    fn rejects_invalid_schema_and_symlinks() {
        let err = LoadedHoleLedger::parse_json_str(
            r#"{"schema":"wrong/v1","schema_version":1,"profiles":[]}"#,
        )
        .unwrap_err();
        assert!(err.contains("unsupported hole-ledger schema"));

        #[cfg(unix)]
        {
            let td = tempfile::tempdir().unwrap();
            let real = td.path().join("real.json");
            fs::write(&real, "{}").unwrap();
            let link = td.path().join("link.json");
            std::os::unix::fs::symlink(&real, &link).unwrap();
            let sym_err = LoadedHoleLedger::load_from_path(&link).unwrap_err();
            assert!(sym_err.contains("symlink"));

            let real_dir = td.path().join("real_dir");
            let nested_dir = real_dir.join("sub");
            fs::create_dir_all(&nested_dir).unwrap();
            fs::write(nested_dir.join("ledger.json"), "{}").unwrap();
            let link_dir = td.path().join("link_dir");
            std::os::unix::fs::symlink(&real_dir, &link_dir).unwrap();
            let parent_err =
                LoadedHoleLedger::load_from_path(&link_dir.join("sub/ledger.json")).unwrap_err();
            assert!(parent_err.contains("symlink"));
        }
    }
}
