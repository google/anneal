#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Offline self-check for experimental/isa-generic-live-jit (stdlib only).

Designed to run inside the hardened offline `bwrap` sandbox without network
access or external toolchains. Verifies Milestone 0 file layout, manifest
schema, license headers, Lean namespace and proof-hygiene source invariants,
negative-control presence, and public-sink hygiene.
"""

from __future__ import annotations

import pathlib
import re
import sys
import tomllib

SLUG_ROOT = pathlib.Path(__file__).resolve().parent.parent

REQUIRED_FILES = (
    "EXPERIMENT.toml",
    "README.md",
    "ci.sh",
    "tests/check_milestone0.py",
    "tests/verify_lean.py",
    "tests/qemu_diff_and_bench.py",
    "lean/IsaCore.lean",
    "lean/IsaCore/Outcome.lean",
    "lean/IsaCore/OpDesc.lean",
    "lean/IsaCore/EffectTree.lean",
    "lean/IsaCore/Spec.lean",
    "lean/Generic.lean",
    "lean/Riscv.lean",
    "lean/RiscvStencil.lean",
    "lean/X86_64.lean",
    "lean/X86_64Stencil.lean",
    "lean/AArch64.lean",
    "lean/AArch64Stencil.lean",
    "lean/Arm32.lean",
    "lean/Arm32Stencil.lean",
    "lean/Audit.lean",
    "rust/Cargo.toml",
    "rust/src/lib.rs",
    "rust/src/sidecar.rs",
    "rust/src/codecs.rs",
    "rust/src/profiles.rs",
    "rust/src/gate.rs",
    "rust/tests/gate_cross_isa.rs",
    "runtime/Cargo.toml",
    "runtime/src/lib.rs",
    "runtime/src/slab.rs",
    "runtime/src/icache.rs",
    "runtime/src/unwind.rs",
    "runtime/src/epoch.rs",
    "runtime/examples/bench_and_emit.rs",
    "runtime/tests/runtime_mdwe_and_dispatch.rs",
)

EXPECTED_NEGATIVES = (
    "NegCfiClobber.lean",
    "NegMisaligned.lean",
    "NegNoAntiVac.lean",
    "NegNoDiv.lean",
    "NegOutOfBounds.lean",
    "NegOverlap.lean",
    "NegPartialOverlap.lean",
    "NegUnsorted.lean",
    "NegVacuousEntry.lean",
    "NegVacuousSide.lean",
    "NegWrongDir.lean",
    "NegWrongDirStmt.lean",
)

HEADER_RE = re.compile(
    r"Copyright \d{4} The Fuchsia Authors.*"
    r"Licensed under a BSD-style license <LICENSE-BSD>, Apache License, "
    r"Version 2\.0",
    re.DOTALL,
)

FORBIDDEN_PUBLIC_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("private host", re.compile(r"\b[A-Za-z0-9._-]+\.(?:corp|internal|local)\b")),
    ("workstation path", re.compile(r"(?:^|[\s'\"(`])(?:/Users/|/home/)")),
    ("file URI", re.compile(r"\bfile:///[A-Za-z0-9._/-]+")),
    (
        "compiler replacement framing",
        re.compile(r"\breplac(?:e|es|ing)\s+(?:rustc|LLVM)\b", re.IGNORECASE),
    ),
)

FORBIDDEN_LEAN_TOKENS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom declaration", re.compile(r"(?m)^\s*(?:private\s+)?axiom\s+")),
    ("_unsafe_rec", re.compile(r"_unsafe_rec")),
    ("_sparseCasesOn", re.compile(r"_sparseCasesOn")),
)

NAMESPACE_DECL_RE = re.compile(r"(?m)^\s*namespace\s+([A-Za-z0-9_.]+)\b")
LEAN_IMPORT_RE = re.compile(
    r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)\b"
)

ISA_CARTRIDGE_GROUPS: dict[str, tuple[str, ...]] = {
    "riscv": ("Riscv", "RiscvStencil"),
    "x86_64": ("X86_64", "X86_64Stencil"),
    "aarch64": ("AArch64", "AArch64Stencil"),
    "arm32": ("Arm32", "Arm32Stencil"),
}

ISA_MODULE_TO_GROUP: dict[str, str] = {
    mod: grp for grp, mods in ISA_CARTRIDGE_GROUPS.items() for mod in mods
}

CARTRIDGE_LEAN_FILES: frozenset[str] = frozenset(
    f"lean/{mod}.lean" for mod in ISA_MODULE_TO_GROUP
)


def _strip_lean_comments_and_strings(text: str) -> str:
    """Strip Lean comments and string literals, emitting whitespace separators."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        if depth > 0:
            if ch == "/" and i + 1 < n and text[i + 1] == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and i + 1 < n and text[i + 1] == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if ch == '"':
                in_str = True
                out.append(" ")
                i += 1
            elif ch == "/" and i + 1 < n and text[i + 1] == "-":
                depth = 1
                out.append("  ")
                i += 2
            elif ch == "-" and i + 1 < n and text[i + 1] == "-":
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def _check_lean_namespaces_and_imports(
    rel: str, code: str, errors: list[str]
) -> None:
    """Enforce `Experimental.IsaGenericLiveJit.*` namespace and cartridge isolation."""
    prefix = "Experimental.IsaGenericLiveJit"
    file_mod = rel[len("lean/") : -len(".lean")] if rel.startswith("lean/") else ""
    own_group = ISA_MODULE_TO_GROUP.get(file_mod)
    is_core = rel == "lean/Generic.lean" or rel.startswith("lean/IsaCore")

    for m in LEAN_IMPORT_RE.finditer(code):
        mod = m.group(1)
        if mod.lower().startswith("experimental.") and not mod.startswith(
            prefix + "."
        ):
            errors.append(f"{rel}: forbidden experimental import `{mod}`")
        if mod.startswith(prefix + "."):
            sub = mod[len(prefix) + 1 :]
            imported_group = ISA_MODULE_TO_GROUP.get(sub)
            if imported_group is not None:
                if is_core:
                    errors.append(
                        f"{rel}: core module must not import ISA cartridge `{mod}`"
                    )
                elif own_group is not None and imported_group != own_group:
                    errors.append(
                        f"{rel}: ISA cartridge `{own_group}` must not import "
                        f"sibling ISA cartridge `{mod}`"
                    )
    # Barrel `IsaCore.lean` only re-exports submodules; `Audit.lean` is a
    # script.
    if rel in ("lean/IsaCore.lean", "lean/Audit.lean"):
        return
    ns_matches = NAMESPACE_DECL_RE.findall(code)
    if not ns_matches:
        errors.append(
            f"{rel}: missing `namespace {prefix}.*` declaration"
        )
        return
    for ns in ns_matches:
        if ns != prefix and not ns.startswith(prefix + "."):
            errors.append(
                f"{rel}: namespace `{ns}` must live under `{prefix}.*`"
            )


def main() -> int:
    errors: list[str] = []

    for rel in REQUIRED_FILES:
        if not (SLUG_ROOT / rel).is_file():
            errors.append(f"missing required file: {rel}")

    neg_dir = SLUG_ROOT / "lean" / "Neg"
    for neg in EXPECTED_NEGATIVES:
        if not (neg_dir / neg).is_file():
            errors.append(f"missing expected negative control: {neg}")

    # Validate EXPERIMENT.toml schema.
    toml_path = SLUG_ROOT / "EXPERIMENT.toml"
    if toml_path.is_file():
        data = tomllib.loads(toml_path.read_text(encoding="utf-8"))
        for key in ("owners", "tracking_issue", "expires_on", "ci_command"):
            if key not in data:
                errors.append(f"EXPERIMENT.toml missing key: {key}")

    # Validate README banner.
    readme_path = SLUG_ROOT / "README.md"
    if readme_path.is_file():
        top = "\n".join(readme_path.read_text(encoding="utf-8").splitlines()[:30])
        if "[!NOTE]" not in top or "experimental incubator" not in top.lower():
            errors.append("README.md missing [!NOTE] Experimental incubator banner")

    # Validate zero-dependency `#![no_std] #![forbid(unsafe_code)]` Rust gate.
    rust_toml = SLUG_ROOT / "rust" / "Cargo.toml"
    if rust_toml.is_file():
        cargo_data = tomllib.loads(rust_toml.read_text(encoding="utf-8"))
        pkg = cargo_data.get("package", {})
        if pkg.get("publish") is not False:
            errors.append("rust/Cargo.toml must set `publish = false`")
        for dep_key in ("dependencies", "dev-dependencies", "build-dependencies"):
            if cargo_data.get(dep_key):
                errors.append(
                    f"rust/Cargo.toml must keep `[{dep_key}]` empty (zero external deps)"
                )
    rust_lib = SLUG_ROOT / "rust" / "src" / "lib.rs"
    if rust_lib.is_file():
        lib_txt = rust_lib.read_text(encoding="utf-8")
        if "#![no_std]" not in lib_txt:
            errors.append("rust/src/lib.rs must declare `#![no_std]`")
        if "#![forbid(unsafe_code)]" not in lib_txt:
            errors.append("rust/src/lib.rs must declare `#![forbid(unsafe_code)]`")

    # Validate zero-external-dep OS/arch runtime shim crate.
    rt_toml = SLUG_ROOT / "runtime" / "Cargo.toml"
    if rt_toml.is_file():
        rt_data = tomllib.loads(rt_toml.read_text(encoding="utf-8"))
        rt_pkg = rt_data.get("package", {})
        if rt_pkg.get("publish") is not False:
            errors.append("runtime/Cargo.toml must set `publish = false`")
        for dep_key in ("dev-dependencies", "build-dependencies"):
            if rt_data.get(dep_key):
                errors.append(
                    f"runtime/Cargo.toml must keep `[{dep_key}]` empty"
                )
        deps = rt_data.get("dependencies", {})
        if set(deps.keys()) != {"isa-generic-live-jit"} or deps.get(
            "isa-generic-live-jit"
        ) != {"path": "../rust"}:
            errors.append(
                "runtime/Cargo.toml must depend only on intra-slug `../rust`"
            )

    # Scan all tracked text files in slug.
    for fpath in sorted(SLUG_ROOT.rglob("*")):
        if not fpath.is_file():
            continue
        rel = fpath.relative_to(SLUG_ROOT).as_posix()
        try:
            raw = fpath.read_bytes()
        except OSError as exc:
            errors.append(f"{rel}: unreadable file: {exc}")
            continue
        if b"\x00" in raw:
            errors.append(f"{rel}: binary content is forbidden in experiment")
            continue
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            errors.append(f"{rel}: non-UTF-8 file is forbidden in experiment")
            continue

        head = "\n".join(text.splitlines()[:20])
        if fpath.name.lower() != "cargo.lock" and not HEADER_RE.search(head):
            errors.append(f"{rel}: missing Fuchsia license header")

        # Skip self when checking regex literal definitions.
        if rel != "tests/check_milestone0.py":
            for label, pat in FORBIDDEN_PUBLIC_PATTERNS:
                m = pat.search(text)
                if m:
                    errors.append(f"{rel}: forbidden {label}: {m.group(0)!r}")

        if fpath.suffix == ".lean":
            code = _strip_lean_comments_and_strings(text)
            for label, pat in FORBIDDEN_LEAN_TOKENS:
                m = pat.search(code)
                if m:
                    errors.append(f"{rel}: forbidden Lean token ({label})")
            _check_lean_namespaces_and_imports(rel, code, errors)
            if rel in CARTRIDGE_LEAN_FILES and (
                "&&&" in code
                or "|||" in code
                or "UInt64.land" in code
                or "UInt64.lor" in code
                or "UInt32.land" in code
                or "UInt32.lor" in code
            ):
                errors.append(
                    f"{rel}: use Nat.land/Nat.lor + UInt64.ofNat/UInt32.ofNat "
                    f"instead of Quot.sound bitwise ops"
                )

    if errors:
        for err in errors:
            print(f"FAIL: {err}", file=sys.stderr)
        return 1

    print(
        f"MILESTONE0_OFFLINE_CHECK=OK "
        f"(required={len(REQUIRED_FILES)}, negatives={len(EXPECTED_NEGATIVES)})"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
