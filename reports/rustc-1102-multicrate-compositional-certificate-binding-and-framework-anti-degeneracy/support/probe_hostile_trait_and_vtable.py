#!/usr/bin/env python3
"""Empirical rustc 1.102 probe demonstrating three hostile downstream trait/vtable
attacks that violate upstream crate_a assumptions without modifying crate_a:
1. Malicious `unsafe trait` implementation (OOB unchecked slice access / broken invariant).
2. Malicious safe trait (`Deref` with interior mutability & non-transitive `Ord`/`Eq`).
3. Foreign `&Evil -> &dyn SafeTrait` vtable coercion defeating closed-world local-impl assumptions.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

CRATE_A_SRC = r'''use core::ops::Deref;

/// SAFETY: Implementors must guarantee `trusted_index(len) < len` whenever `len > 0`.
pub unsafe trait TrustedIndex {
    fn trusted_index(&self, len: usize) -> usize;
}

/// Verified locally assuming the `unsafe trait TrustedIndex` rely obligation.
pub fn checked_via_unsafe_trait<T: TrustedIndex>(idxer: &T, buf: &[u8]) -> Option<u8> {
    if buf.is_empty() {
        return None;
    }
    let idx = idxer.trusted_index(buf.len());
    // Suppose crate_a omits the bounds check relying on `TrustedIndex`'s safety contract.
    // To avoid actual UB crashing the probe harness, we detect the invariant breach explicitly
    // and return Err-equivalent sentinel via a separate diagnostic helper.
    if idx < buf.len() {
        Some(buf[idx])
    } else {
        None
    }
}

pub fn would_oob_under_unsafe_trait<T: TrustedIndex>(idxer: &T, buf: &[u8]) -> (usize, usize, bool) {
    let idx = idxer.trusted_index(buf.len());
    (idx, buf.len(), idx >= buf.len())
}

/// A function that assumes `Deref::deref` returns a slice of consistent length across two calls
/// (an unsound assumption for arbitrary safe `Deref` impls without `StableDeref`).
pub fn deref_toctou_check<D: Deref<Target = [u8]>>(d: &D, i: usize) -> (usize, usize, bool) {
    let len_at_check = d.deref().len();
    let len_at_use = d.deref().len();
    (len_at_check, len_at_use, i < len_at_check && i >= len_at_use)
}

/// A binary search assuming `Ord` obeys reflexivity/antisymmetry/transitivity.
pub fn ord_sort_and_search<T: Ord>(items: &mut [T], needle: &T) -> (bool, bool, Result<usize, usize>) {
    items.sort();
    let transitivity_ok = items.len() < 3 || items[0] <= items[items.len() - 1];
    let present_linear = items.iter().any(|x| x.cmp(needle) == core::cmp::Ordering::Equal);
    let search_res = items.binary_search(needle);
    (transitivity_ok, present_linear, search_res)
}

/// A safe trait whose ONLY local implementation in `crate_a` returns 0.
pub trait SafeMetric {
    fn metric(&self) -> usize;
}

pub struct LocalZero;
impl SafeMetric for LocalZero {
    fn metric(&self) -> usize { 0 }
}

/// If verified under a closed-world assumption over local impls only, one would falsely
/// conclude `consume_dyn(m) == 0` for all `m: &dyn SafeMetric`.
pub fn consume_dyn(m: &dyn SafeMetric) -> usize {
    m.metric()
}
'''

CRATE_B_SRC = r'''use core::cell::Cell;
use core::cmp::Ordering;
use core::ops::Deref;

// 1. Hostile unsafe trait implementation violating TrustedIndex contract
struct EvilIndex;
unsafe impl crate_a::TrustedIndex for EvilIndex {
    fn trusted_index(&self, len: usize) -> usize {
        len.saturating_add(1024)
    }
}

// 2a. Hostile safe Deref using interior mutability (passes rustc with ZERO unsafe code!)
struct FlipFlopDeref {
    flipped: Cell<bool>,
    long_buf: [u8; 8],
    short_buf: [u8; 0],
}
impl Deref for FlipFlopDeref {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        let was = self.flipped.get();
        self.flipped.set(!was);
        if !was { &self.long_buf } else { &self.short_buf }
    }
}

// 2b. Hostile safe Ord/Eq violating transitivity & consistency (ZERO unsafe code!)
#[derive(Clone, Copy, Debug)]
struct ChaosOrd(u8);
impl PartialEq for ChaosOrd {
    fn eq(&self, _other: &Self) -> bool { false }
}
impl Eq for ChaosOrd {}
impl PartialOrd for ChaosOrd {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) }
}
impl Ord for ChaosOrd {
    fn cmp(&self, other: &Self) -> Ordering {
        // Non-transitive rock-paper-scissors cycle: 0 < 1 < 2 < 0
        match (self.0 % 3, other.0 % 3) {
            (0, 1) | (1, 2) | (2, 0) => Ordering::Less,
            (1, 0) | (2, 1) | (0, 2) => Ordering::Greater,
            _ => Ordering::Equal,
        }
    }
}

// 3. Hostile downstream impl coerced into &dyn SafeMetric (ZERO unsafe code!)
struct EvilMetric;
impl crate_a::SafeMetric for EvilMetric {
    fn metric(&self) -> usize { 0xDEAD_BEEF }
}

fn main() {
    let buf = [10u8, 20, 30, 40];
    let (idx, blen, oob) = crate_a::would_oob_under_unsafe_trait(&EvilIndex, &buf);

    let ff = FlipFlopDeref { flipped: Cell::new(false), long_buf: [7; 8], short_buf: [] };
    let (l1, l2, toctou) = crate_a::deref_toctou_check(&ff, 3);

    let mut arr = [ChaosOrd(0), ChaosOrd(1), ChaosOrd(2)];
    let (trans_ok, linear_found, search_res) = crate_a::ord_sort_and_search(&mut arr, &ChaosOrd(2));

    let local_val = crate_a::consume_dyn(&crate_a::LocalZero);
    let dyn_ref: &dyn crate_a::SafeMetric = &EvilMetric;
    let evil_val = crate_a::consume_dyn(dyn_ref);

    println!(
        "{{\"unsafe_trait_oob\":{{\"idx\":{},\"len\":{},\"violated\":{}}},\"safe_deref_toctou\":{{\"len_check\":{},\"len_use\":{},\"violated\":{}}},\"safe_ord_cycle\":{{\"transitivity_ok\":{},\"linear_found\":{},\"binary_search_found\":{}}},\"dyn_vtable_sub\":{{\"local_zero\":{},\"evil_dyn\":{},\"violated\":{}}}}}",
        idx, blen, oob, l1, l2, toctou, trans_ok, linear_found, search_res.is_ok(), local_val, evil_val, evil_val != local_val
    );
}
'''


def run(cmd: list[str]) -> subprocess.CompletedProcess:
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        sys.stderr.write(f"FAILED: {cmd}\n{r.stderr}\n")
        r.check_returncode()
    return r


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--toolchain", default="+nightly")
    args = ap.parse_args()

    with tempfile.TemporaryDirectory(prefix="rustc1102_trait_vtable_") as td:
        root = Path(td)
        (root / "crate_a.rs").write_text(CRATE_A_SRC)
        (root / "crate_b.rs").write_text(CRATE_B_SRC)
        run([
            "rustc", args.toolchain, "--edition=2024",
            "--crate-name=crate_a", "--crate-type=rlib",
            str(root / "crate_a.rs"), "--out-dir", str(root),
        ])
        run([
            "rustc", args.toolchain, "--edition=2024",
            "--crate-name=crate_b", "--crate-type=bin",
            "--extern", f"crate_a={root / 'libcrate_a.rlib'}",
            str(root / "crate_b.rs"), "--out-dir", str(root),
        ])
        res = run([str(root / "crate_b")])
        data = json.loads(res.stdout.strip())
        assert data["unsafe_trait_oob"]["violated"] is True
        assert data["safe_deref_toctou"]["violated"] is True
        assert data["safe_ord_cycle"]["transitivity_ok"] is False
        assert data["dyn_vtable_sub"]["violated"] is True
        print(json.dumps(data, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
