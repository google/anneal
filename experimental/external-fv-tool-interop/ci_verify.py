#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Offline sandbox CI verifier for `experimental/external-fv-tool-interop`.

Runs inside `ci/run_experimental_ci.py`'s hardened offline `bwrap` sandbox:
1. When `rustc` is present on `$PATH`, compiles and executes the zero-dep
   Rust library test suite directly into `$TMPDIR` without network access.
   When `rustc` is absent in the offline sandbox, prints a
   `NOTICE: rustc not on sandbox PATH` skip banner (note:
   `ci/run_experimental_ci.py` suppresses stdout on passing runs, so that
   banner is visible only when invoking `./ci.sh` directly, and a green
   experimental CI run provides no Rust compile, test, or emitter-vs-golden
   parity signal).
2. Shape-checks the committed Rust-emitted golden TLA+ artifact under
   `fixtures/` (`DstLayout.golden.tla`).
"""

from __future__ import annotations

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

SLUG_DIR = Path(__file__).resolve().parent
FIXTURES_DIR = SLUG_DIR / "fixtures"


def run_rustc_tests_if_available() -> str:
    rustc = shutil.which("rustc")
    if not rustc:
        print(
            "NOTICE: rustc not on sandbox PATH; skipping Rust compilation "
            "(run `cargo test --offline` locally per README.md)."
        )
        return "skipped (rustc not on sandbox PATH)"
    with tempfile.TemporaryDirectory() as td:
        bin_path = Path(td) / "ext_fv_interop_tests"
        compile_proc = subprocess.run(
            [
                rustc,
                "--edition=2021",
                "--test",
                str(SLUG_DIR / "src" / "lib.rs"),
                "-o",
                str(bin_path),
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        if compile_proc.returncode != 0:
            raise AssertionError(
                f"rustc --test failed ({compile_proc.returncode}):\n"
                f"{compile_proc.stdout}\n{compile_proc.stderr}"
            )
        test_proc = subprocess.run(
            [str(bin_path), "--nocapture"],
            capture_output=True,
            text=True,
            check=False,
        )
        if test_proc.returncode != 0:
            raise AssertionError(
                f"Rust test binary failed ({test_proc.returncode}):\n"
                f"{test_proc.stdout}\n{test_proc.stderr}"
            )
        return f"passed ({rustc})"


def run_golden_shape_checks() -> None:
    golden_tla = (FIXTURES_DIR / "DstLayout.golden.tla").read_text(encoding="utf-8")
    assert "EXTENDS Integers, Sequences" in golden_tla
    assert "CONSTANTS MaxFields" in golden_tla
    assert "View == <<align, size, fields, finalized>>" in golden_tla
    assert "NextPadToAlignBugControl ==" in golden_tla
    assert "NextBugControl ==" not in golden_tla


def main() -> int:
    rust_status = run_rustc_tests_if_available()
    run_golden_shape_checks()
    print(f"external-fv-tool-interop CI OK (rust={rust_status}, fixture_shape=passed)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
