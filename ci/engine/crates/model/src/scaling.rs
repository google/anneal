// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tiered Lean worker scaling formula (`spec/SPEC.md` §3.5).
//!
//! - `eff_mem_mib <= 16384`:
//!   - Pass 1 (`-M2048`): `min(nproc, 4)`
//!   - Pass 2 (`-M4096`): `min(nproc, 3)`
//! - `eff_mem_mib > 16384`:
//!   - Pass 1 (`-M2048`): `min(nproc, floor(0.70 * eff_mem_mib / 2048))`
//!   - Pass 2 (`-M4096`): `min(nproc, floor(0.65 * eff_mem_mib / 4096))`

use serde::{Deserialize, Serialize};

/// Memory threshold (in MiB) separating the constrained and large-runner tiers.
pub const TIER_THRESHOLD_MIB: u64 = 16_384;
/// Per-worker Lean heap ceiling for Pass 1 (`-M2048`).
pub const PASS1_MEM_LIMIT_MIB: u32 = 2_048;
/// Per-worker Lean heap ceiling for Pass 2 (`-M4096`).
pub const PASS2_MEM_LIMIT_MIB: u32 = 4_096;

/// Computed Lean worker concurrency and per-worker memory ceilings.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanWorkerPlan {
    pub pass1_workers: u32,
    pub pass1_mem_mib: u32,
    pub pass2_workers: u32,
    pub pass2_mem_mib: u32,
}

/// Compute exact Pass-1 and Pass-2 Lean worker counts using overflow-safe
/// integer math.
///
/// Uses exact rational arithmetic so floating-point rounding cannot drift
/// across platforms:
/// - `floor(0.70 * M / 2048) == (M * 7) / 20480`
/// - `floor(0.65 * M / 4096) == (M * 13) / 81920`
pub fn compute_lean_workers(eff_mem_mib: u64, nproc: u32) -> LeanWorkerPlan {
    let nproc_u128 = u128::from(nproc);
    let mem = u128::from(eff_mem_mib);

    let (pass1_cap, pass2_cap) = if eff_mem_mib <= TIER_THRESHOLD_MIB {
        (4u128, 3u128)
    } else {
        let p1 = (mem * 7) / 20_480;
        let p2 = (mem * 13) / 81_920;
        (p1, p2)
    };

    let pass1_workers = nproc_u128.min(pass1_cap) as u32;
    let pass2_workers = nproc_u128.min(pass2_cap) as u32;

    LeanWorkerPlan {
        pass1_workers,
        pass1_mem_mib: PASS1_MEM_LIMIT_MIB,
        pass2_workers,
        pass2_mem_mib: PASS2_MEM_LIMIT_MIB,
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    #[test]
    fn constrained_tier_boundary() {
        // Exactly 16384 MiB (16 GiB): Pass 1 = min(nproc, 4), Pass 2 =
        // min(nproc, 3)
        let plan = compute_lean_workers(16_384, 8);
        assert_eq!(plan.pass1_workers, 4);
        assert_eq!(plan.pass1_mem_mib, 2048);
        assert_eq!(plan.pass2_workers, 3);
        assert_eq!(plan.pass2_mem_mib, 4096);

        // Smaller nproc caps both passes
        let small = compute_lean_workers(16_384, 2);
        assert_eq!(small.pass1_workers, 2);
        assert_eq!(small.pass2_workers, 2);
    }

    #[test]
    fn large_tier_scaling() {
        // Just above threshold: 16385 MiB
        // floor(0.70 * 16385 / 2048) = floor(5.60034) = 5
        // floor(0.65 * 16385 / 4096) = floor(2.60016) = 2
        let edge = compute_lean_workers(16_385, 16);
        assert_eq!(edge.pass1_workers, 5);
        assert_eq!(edge.pass2_workers, 2);

        // 64 GiB (65536 MiB), 16c runner:
        // floor(0.70 * 65536 / 2048) = floor(22.4) = 22 -> min(16, 22) = 16
        // floor(0.65 * 65536 / 4096) = floor(10.4) = 10 -> min(16, 10) = 10
        let r16 = compute_lean_workers(65_536, 16);
        assert_eq!(r16.pass1_workers, 16);
        assert_eq!(r16.pass2_workers, 10);

        // 128 GiB (131072 MiB), 32c runner:
        // floor(0.70 * 131072 / 2048) = floor(44.8) = 44 -> min(32, 44) = 32
        // floor(0.65 * 131072 / 4096) = floor(20.8) = 20 -> min(32, 20) = 20
        let r32 = compute_lean_workers(131_072, 32);
        assert_eq!(r32.pass1_workers, 32);
        assert_eq!(r32.pass2_workers, 20);
    }
}
