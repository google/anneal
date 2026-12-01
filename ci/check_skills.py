#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Verify Anneal agent skills parity, self-containment, and module families.

Checks:
1. Byte parity between `skills/{spec-authoring,proof-scaling}/SKILL.md` and
   `trusted/cargo-anneal/assets/skills/{spec-authoring,proof-scaling}/SKILL.md`.
2. Every backticked `Anneal.*` module named in `skills/proof-scaling/SKILL.md`
   exists in `theory/bundle-manifest.json`, and all 8 core conceptual Pass-1
   families remain documented.
3. Bundled skills (`cargo-anneal`, `spec-authoring`, `proof-scaling`) contain
   zero checkout-only `anneal/` paths (`share/anneal/theory/` permitted) and
   zero stale `google/zerocopy` operational references.
4. Every entry in `.agents/skills.json` resolves strictly inside the repository
   root and contains at least one `SKILL.md`.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys

COMPANION_SKILLS = ("spec-authoring", "proof-scaling")
BUNDLED_SKILL_PATHS = (
    "trusted/cargo-anneal/skills/cargo-anneal/SKILL.md",
    "trusted/cargo-anneal/assets/skills/spec-authoring/SKILL.md",
    "trusted/cargo-anneal/assets/skills/proof-scaling/SKILL.md",
)
REQUIRED_PASS1_FAMILIES = (
    "Anneal.LinearArith",
    "Anneal.BitTrieLrat",
    "Anneal.ClassicalEm",
    "Anneal.Firewall",
    "Anneal.PTree",
    "Anneal.SpineForce",
    "Anneal.NatBitwise",
    "Anneal.InitLemmas",
)
CHECKOUT_ONLY_PATTERNS = (
    re.compile(
        r"(?<!share/)anneal/(?:ci|theory|trusted|docs|correspondence|tools)/"
    ),
    re.compile(r"\.\./\.\./skills"),
)
STALE_OPERATIONAL_PATTERNS = (
    re.compile(r"github\.com/google/zerocopy/(?:blob|tree)/main/(?!skills/)"),
    re.compile(r"google\.github\.io/zerocopy/anneal"),
    re.compile(r"(?i)\bzerocopy (?:source )?checkout\b"),
    re.compile(r"in a `google/zerocopy`(?: source)? checkout"),
    re.compile(r"trusted publisher for `?google/zerocopy`?"),
)
ANNEAL_MOD_RE = re.compile(r"`(Anneal(?:\.[A-Z][A-Za-z0-9_]*)+)`")


def check_skills(root: Path) -> list[str]:
    """Run all skill integrity checks and return human-readable findings."""
    findings: list[str] = []

    # 1. Exact byte parity between canonical skills and packaged crate copies.
    for name in COMPANION_SKILLS:
        canonical = root / "skills" / name / "SKILL.md"
        bundled = root / "trusted/cargo-anneal/assets/skills" / name / "SKILL.md"
        if not canonical.is_file():
            findings.append(f"missing canonical skill: {canonical}")
            continue
        if not bundled.is_file():
            findings.append(f"missing bundled skill copy: {bundled}")
            continue
        if canonical.read_bytes() != bundled.read_bytes():
            findings.append(
                f"byte-parity mismatch: skills/{name}/SKILL.md != "
                f"trusted/cargo-anneal/assets/skills/{name}/SKILL.md"
            )

    # 2. Verify every Anneal.* family named in proof-scaling exists in
    #    theory/bundle-manifest.json (zero CF churn on additions, fail-closed
    #    on renames or removals).
    manifest_path = root / "theory/bundle-manifest.json"
    if not manifest_path.is_file():
        findings.append("missing theory/bundle-manifest.json")
    else:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        bundled_mods = {
            "Anneal."
            + entry["path"]
            .removeprefix("theory/Anneal/")
            .removesuffix(".lean")
            .replace("/", ".")
            for entry in manifest.get("modules", [])
        }
        proof_skill_path = root / "skills/proof-scaling/SKILL.md"
        if proof_skill_path.is_file():
            proof_text = proof_skill_path.read_text(encoding="utf-8")
            named_mods = sorted(set(ANNEAL_MOD_RE.findall(proof_text)))
            for mod in named_mods:
                if mod not in bundled_mods:
                    findings.append(
                        f"skills/proof-scaling/SKILL.md names `{mod}` which is "
                        f"not in theory/bundle-manifest.json"
                    )
            for req in REQUIRED_PASS1_FAMILIES:
                if req not in named_mods:
                    findings.append(
                        f"skills/proof-scaling/SKILL.md must mention core "
                        f"Pass-1 family `{req}`"
                    )

    # 3. Installed-skill self-containment (no checkout-only paths or stale
    #    zerocopy operational strings).
    for rel in BUNDLED_SKILL_PATHS:
        path = root / rel
        if not path.is_file():
            findings.append(f"missing bundled skill: {rel}")
            continue
        for lineno, line in enumerate(
            path.read_text(encoding="utf-8").splitlines(), 1
        ):
            for pat in CHECKOUT_ONLY_PATTERNS:
                if pat.search(line):
                    findings.append(
                        f"{rel}:{lineno}: checkout-only path matched "
                        f"`{pat.pattern}`"
                    )
            for pat in STALE_OPERATIONAL_PATTERNS:
                if pat.search(line):
                    findings.append(
                        f"{rel}:{lineno}: stale operational reference matched "
                        f"`{pat.pattern}`"
                    )

    # 4. Validate .agents/skills.json paths stay inside repo root and contain
    #    at least one SKILL.md.
    skills_json = root / ".agents/skills.json"
    if not skills_json.is_file():
        findings.append("missing .agents/skills.json")
    else:
        data = json.loads(skills_json.read_text(encoding="utf-8"))
        entries = data.get("entries")
        if not isinstance(entries, list) or not entries:
            findings.append(".agents/skills.json must have non-empty `entries`")
        else:
            root_str = str(root.resolve())
            for entry in entries:
                raw_path = entry.get("path") if isinstance(entry, dict) else None
                if not isinstance(raw_path, str) or not raw_path:
                    findings.append(
                        f".agents/skills.json has invalid entry: {entry!r}"
                    )
                    continue
                resolved = (skills_json.parent / raw_path).resolve()
                if not (
                    str(resolved) == root_str
                    or str(resolved).startswith(root_str + "/")
                ):
                    findings.append(
                        f".agents/skills.json entry {raw_path!r} escapes repo "
                        f"root ({resolved})"
                    )
                    continue
                if not resolved.is_dir():
                    findings.append(
                        f".agents/skills.json entry {raw_path!r} is not a "
                        f"directory"
                    )
                    continue
                has_skill = any(resolved.glob("SKILL.md")) or any(
                    resolved.glob("*/SKILL.md")
                )
                if not has_skill:
                    findings.append(
                        f".agents/skills.json entry {raw_path!r} contains no "
                        f"SKILL.md"
                    )

    return findings


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Check Anneal skill parity, containment, and registry."
    )
    parser.add_argument(
        "--repo-root",
        default=".",
        help="repository root directory (default: .)",
    )
    args = parser.parse_args(argv)
    findings = check_skills(Path(args.repo_root).resolve())
    if findings:
        for finding in findings:
            print(f"check_skills: {finding}", file=sys.stderr)
        return 1
    print("check_skills: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
