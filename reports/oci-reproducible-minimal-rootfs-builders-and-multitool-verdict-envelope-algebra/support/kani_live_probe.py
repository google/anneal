#!/usr/bin/env python3
"""Self-contained live probe of Kani CLI output and exit-code behavior.

Tests four critical outer-gate scenarios:
  1. Zero-harness Rust file -> exits 0 ("No proof harnesses ... were found to verify.")
  2. Loop exceeding --default-unwind 4 with default unwinding assertions -> exits 1 (FAILURE)
  3. Same loop with --default-unwind 4 --no-unwinding-checks -> exits 0 (VERIFICATION:- SUCCESSFUL!)
  4. Loop terminating within --default-unwind 5 with default checks -> exits 0
  5. Failing assertion -> exits 1 (VERIFICATION:- FAILED)
"""

from __future__ import annotations

import json
import subprocess
import tempfile
from pathlib import Path


def run_probe() -> dict:
    with tempfile.TemporaryDirectory(prefix="kani_live_probe_") as td:
        root = Path(td)
        f_zero = root / "zero.rs"
        f_zero.write_text("pub fn add(a: u32, b: u32) -> u32 { a.wrapping_add(b) }\n")

        f_loop = root / "bounded_loop.rs"
        f_loop.write_text(
            "#[kani::proof]\n"
            "fn check_loop_5() {\n"
            "    let mut s: u32 = 0;\n"
            "    for i in 0..5u32 { s += i; }\n"
            "    assert!(s == 10);\n"
            "}\n"
        )

        f_pass = root / "pass_loop.rs"
        f_pass.write_text(
            "#[kani::proof]\n"
            "fn check_loop_3() {\n"
            "    let mut s: u32 = 0;\n"
            "    for i in 0..3u32 { s += i; }\n"
            "    assert!(s == 3);\n"
            "}\n"
        )

        f_fail = root / "fail_assert.rs"
        f_fail.write_text(
            "#[kani::proof]\n"
            "fn check_bug() {\n"
            "    let x: u8 = kani::any();\n"
            "    assert!(x < 200);\n"
            "}\n"
        )

        cases = [
            ("zero_harness", ["kani", str(f_zero)]),
            ("loop5_unwind4_default_checks", ["kani", "--default-unwind", "4", str(f_loop)]),
            ("loop5_unwind4_no_unwinding_checks", ["kani", "--default-unwind", "4", "--no-unwinding-checks", str(f_loop)]),
            ("loop3_unwind5_default_checks", ["kani", "--default-unwind", "5", str(f_pass)]),
            ("failing_assertion", ["kani", str(f_fail)]),
        ]
        results = {}
        for name, cmd in cases:
            res = subprocess.run(cmd, cwd=root, capture_output=True, text=True)
            key_lines = [
                line
                for line in res.stdout.splitlines()
                if any(
                    tok in line
                    for tok in (
                        "SUMMARY:",
                        "VERIFICATION:-",
                        "Complete -",
                        "No proof harnesses",
                        "Failed Checks:",
                        "unwinding assertion",
                    )
                )
            ]
            results[name] = {"rc": res.returncode, "summary_lines": key_lines}
        return results


if __name__ == "__main__":
    print(json.dumps(run_probe(), indent=2))
