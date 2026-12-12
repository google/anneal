// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Structure-preserving two-phase witness shrinker (`keep_noinline_boundary`)
//! and quarantined reproducer bundle emitter.

use std::{fs, path::Path};

use crate::json_mini::{create_private_leaf_dir_0700, digest128_hex, json_str};

/// Boundary topology between driver and target kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundaryTopology {
    SingleFileNoinline,
    SeparateCrateNoinline,
}

impl BoundaryTopology {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::SingleFileNoinline => "SingleFileNoinline",
            Self::SeparateCrateNoinline => "SeparateCrateNoinline",
        }
    }
}

/// Locked failure signature preventing witness drift during shrinking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RealCrateShrinkSig {
    pub target_id: String,
    pub harness_mode: String,
    pub boundary_topology: BoundaryTopology,
    pub verdict_class: String,
    pub o0_o3_diverged: bool,
    pub miri_tb_ub_class: Option<String>,
    pub miri_sb_ub_class: Option<String>,
    pub shadow_tb_outcome: Option<String>,
    pub expected_precondition_ub: bool,
}

/// Structural witness item reduced by Phase 1 while locking causal guards.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShrinkStatement {
    pub code: String,
    pub pinned_noinline_boundary: bool,
    pub pinned_raw_order: bool,
    pub pinned_two_phase_site: bool,
}

/// Reducible synthetic/generated driver representation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReducibleWitness {
    pub keep_noinline_boundary: bool,
    pub keep_raw_before_reborrow_order: bool,
    pub keep_two_phase_site: bool,
    pub statements: Vec<ShrinkStatement>,
    pub payload_len: usize,
}

impl ReducibleWitness {
    pub fn render_statements(&self) -> String {
        self.statements.iter().map(|s| s.code.as_str()).collect::<Vec<_>>().join("\n")
    }
}

/// Telemetry counters recorded across two-phase shrinking.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ShrinkStats {
    pub evals: usize,
    pub accepted_reductions: usize,
    pub rejected_signature_drift: usize,
}

/// Shrink `witness` with fast-leg-first verification, preserving pinned causal
/// guards and exact [`RealCrateShrinkSig`] parity.
pub fn shrink_witness<F>(
    initial: &ReducibleWitness,
    locked_sig: &RealCrateShrinkSig,
    max_evals: usize,
    mut eval_sig: F,
) -> (ReducibleWitness, ShrinkStats)
where
    F: FnMut(&ReducibleWitness) -> Option<RealCrateShrinkSig>,
{
    let mut best = initial.clone();
    let mut stats = ShrinkStats::default();

    // Phase 1: reverse deletion of unpinned statements (preserves
    // `#[inline(never)]`, raw-before-reborrow ordering, and two-phase sites).
    let mut idx = best.statements.len();
    while idx > 0 && stats.evals < max_evals {
        idx -= 1;
        let stmt = &best.statements[idx];
        let guarded = (best.keep_noinline_boundary && stmt.pinned_noinline_boundary)
            || (best.keep_raw_before_reborrow_order && stmt.pinned_raw_order)
            || (best.keep_two_phase_site && stmt.pinned_two_phase_site);
        if guarded {
            continue;
        }
        let mut cand = best.clone();
        cand.statements.remove(idx);
        stats.evals += 1;
        if eval_sig(&cand).as_ref() == Some(locked_sig) {
            best = cand;
            stats.accepted_reductions += 1;
        } else {
            stats.rejected_signature_drift += 1;
        }
    }

    // Phase 2: payload minimization toward `{0, 1, 2, 4}` preserving locked
    // sig.
    for target_len in [0usize, 1, 2, 4] {
        if stats.evals >= max_evals || target_len >= best.payload_len {
            continue;
        }
        let mut cand = best.clone();
        cand.payload_len = target_len;
        stats.evals += 1;
        if eval_sig(&cand).as_ref() == Some(locked_sig) {
            best = cand;
            stats.accepted_reductions += 1;
            break;
        }
        stats.rejected_signature_drift += 1;
    }

    (best, stats)
}

fn write_private_file_atomic(dir: &Path, filename: &str, content: &[u8]) -> Result<(), String> {
    use std::{
        io::Write as _,
        sync::atomic::{AtomicU64, Ordering},
    };
    static SEQ: AtomicU64 = AtomicU64::new(0);

    let target = dir.join(filename);
    if let Ok(meta) = fs::symlink_metadata(&target)
        && (meta.file_type().is_symlink() || !meta.is_file())
    {
        return Err(format!("refusing symlink or non-file target: {}", target.display()));
    }

    let pid = std::process::id();
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = dir.join(format!(".tmp-{filename}-{pid}-{seq}"));
    let mut opts = fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let mut file =
        opts.open(&tmp).map_err(|e| format!("create temp file {}: {e}", tmp.display()))?;
    if let Err(e) = file.write_all(content) {
        let _ = fs::remove_file(&tmp);
        return Err(format!("write {}: {e}", tmp.display()));
    }
    drop(file);
    fs::rename(&tmp, &target).map_err(|e| {
        let _ = fs::remove_file(&tmp);
        format!("rename to {}: {e}", target.display())
    })
}

/// Emit a quarantined reproducer bundle strictly inside a caller-supplied
/// runtime `--quarantine-dir` (`0o700`, refusing symlinks and permissive
/// modes).
pub fn write_quarantined_repro_bundle(
    quarantine_dir: &Path,
    witness: &ReducibleWitness,
    sig: &RealCrateShrinkSig,
    tb_trace_jsonl: &str,
) -> Result<String, String> {
    create_private_leaf_dir_0700(quarantine_dir)
        .map_err(|e| format!("invalid quarantine_dir {}: {e}", quarantine_dir.display()))?;
    let body = witness.render_statements();
    let hash =
        digest128_hex(format!("{}|{}|{}", sig.target_id, sig.verdict_class, body).as_bytes());
    let bundle_dir = quarantine_dir.join(format!("repro_{hash}"));
    create_private_leaf_dir_0700(&bundle_dir)
        .map_err(|e| format!("create bundle {}: {e}", bundle_dir.display()))?;
    write_private_file_atomic(&bundle_dir, &format!("repro_{hash}.rs"), body.as_bytes())?;
    write_private_file_atomic(&bundle_dir, "tb_trace.jsonl", tb_trace_jsonl.as_bytes())?;
    let manifest = format!(
        "{{\"bundle_hash\":{},\"target_id\":{},\"harness_mode\":{},\"boundary_topology\":{},\"verdict_class\":{},\"o0_o3_diverged\":{},\"expected_precondition_ub\":{}}}\n",
        json_str(&hash),
        json_str(&sig.target_id),
        json_str(&sig.harness_mode),
        json_str(sig.boundary_topology.as_str()),
        json_str(&sig.verdict_class),
        sig.o0_o3_diverged,
        sig.expected_precondition_ub,
    );
    write_private_file_atomic(&bundle_dir, "manifest.json", manifest.as_bytes())?;
    Ok(hash)
}
