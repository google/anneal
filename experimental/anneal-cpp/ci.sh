#!/usr/bin/env bash
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.
#
# Offline-safe incubator sanity check executed in `anneal-experimental.yml`'s
# read-only, network-isolated `bwrap` sandbox. Validates workspace manifest,
# lockfile, and relocated C/C++ Lean module layout without requiring crates.io
# access or an external Lean/Cargo toolchain. See `README.md` for full local
# `cargo test` and Lean reproduction commands.

set -euo pipefail

python3 -I -B - <<'PY'
from pathlib import Path
import sys
import tomllib

root = Path.cwd()
ws_toml = tomllib.loads((root / "Cargo.toml").read_text(encoding="utf-8"))
members = ws_toml.get("workspace", {}).get("members", [])
expected_members = [
    "lower-common",
    "lower-cpp",
    "cpp-diff",
    "ffi-check",
    "isa-oracle",
    "postlink",
]
if members != expected_members:
    sys.exit(f"unexpected workspace members: {members!r}")

for member in members:
    m_path = root / member / "Cargo.toml"
    if not m_path.is_file():
        sys.exit(f"missing member manifest: {m_path}")
    m_data = tomllib.loads(m_path.read_text(encoding="utf-8"))
    if m_data.get("package", {}).get("publish") is not False:
        sys.exit(f"{m_path}: expected publish = false")

lock = tomllib.loads((root / "Cargo.lock").read_text(encoding="utf-8"))
if not isinstance(lock.get("package"), list) or not lock["package"]:
    sys.exit("Cargo.lock: expected non-empty [[package]] list")

expected_lean = [
    "lean/Trusted/CppAst.lean",
    "lean/Trusted/CppSemantics.lean",
    "lean/Trusted/CppSemantics/Eval.lean",
    "lean/Trusted/CppSemantics/Memory.lean",
    "lean/Trusted/CppSemantics/State.lean",
    "lean/Trusted/CppSemantics/Step.lean",
    "lean/Anneal/CppEquiv.lean",
    "lean/Anneal/CppEquivCanaries.lean",
    "lean/Anneal/Framework/MixedBinaryCanary.lean",
    "lean/Anneal/PureLift/CppBridge.lean",
    "lean/Anneal/SafeTwin/Refines.lean",
    "lean/Anneal/SafeTwin/SymBridge.lean",
    "lean/Anneal/SafeTwin/SymBridgeCanaries.lean",
]
for rel in expected_lean:
    p = root / rel
    if not p.is_file():
        sys.exit(f"missing relocated Lean module: {rel}")
    if not p.read_text(encoding="utf-8").strip():
        sys.exit(f"empty relocated Lean module: {rel}")

print(
    f"experimental/anneal-cpp sanity check: OK "
    f"({len(members)} crates, {len(expected_lean)} Lean modules)"
)
PY
