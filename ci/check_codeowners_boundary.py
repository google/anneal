#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Fail closed on files under `trusted/` or `ci/` that `CODEOWNERS` misses.

`.github/CODEOWNERS` owns paths with positive rules only, so a new file that
no rule matches merges without a code owner's approval. Under `trusted/` and
`ci/` that is allowed only for the candidate surfaces in `UNOWNED_ALLOWLIST`:
candidate Lean modules, the sources of the candidate Rust crates, and the
data that describes candidate code to CI. This check fails if:

- an unowned file under `trusted/` or `ci/` is outside the allowlist (for
  example a new crate, a build script, a script in `ci/`, or a module under
  `trusted/lean/Trusted/Vetted/`);
- an unowned `.lean` file under `trusted/` declares
  `-- anneal-trust-tier: vetted`, since only owned modules may be vetted;
- a `.lean` file under `trusted/lean/` or `trusted/correspondence/`, other
  than `trusted/lean/Trusted.lean`, declares the vetted tier while a file
  under `trusted/rustc-capture/src/` or `trusted/mir-ir/src/` is unowned,
  since capture code generates the statement every vetted result checks,
  and declares no tier that receipts report;
- a `.lean` file that this check reads (any under `trusted/lean/` or
  `trusted/correspondence/`, and any unowned one under `trusted/`) has a
  trust-tier directive that it might read differently from the Lean
  boundary audit (see `trust_tier`); or
- an owned crate under `trusted/` has a path dependency, direct or
  transitive (inline, or inherited with `workspace = true` from the root
  manifest's `[workspace.dependencies]`), with an unowned file, since an
  owned crate is only as reviewed as its dependencies. A crate is owned
  unless it has files besides its manifest and every one of them is unowned.

Changing `.github/CODEOWNERS` or this file needs a code owner's approval.

The matcher mirrors `ci-core`'s reading of `CODEOWNERS`, and rejects syntax
outside the subset `ci-core` accepts. Last match wins; `*` and `?` match
within one path segment and `**` matches any number of segments; a pattern
with a leading or inner `/` is anchored at the repository root, and any
other pattern matches at any depth; a trailing `/` owns everything below a
directory, as does a leading-`/` pattern with no wildcards.

It also rejects a trailing-`/` pattern with an inner `/` but no leading `/`
or `**/` (such as `a/b/`): GitHub anchors it at the root, but `ci-core`
matches it at any depth, so the matcher could count a file as owned that
GitHub leaves unowned. Write `/a/b/` or `**/a/b/` instead.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import posixpath
import re
import sys
import tomllib
from typing import Iterable

CHECKED_ROOTS = ("trusted", "ci")

UNOWNED_ALLOWLIST = re.compile(
    r"^(?:"
    # Candidate Lean semantics, candidate registry, and correspondence modules.
    r"trusted/lean/Trusted/(?!Vetted/|Vetted\.lean$).*\.lean"
    r"|trusted/lean/candidate-manifest\.json"
    r"|trusted/correspondence/.*\.lean"
    # Rust sources of the candidate crates (manifests stay owned).
    r"|trusted/(?:rustc-capture|mir-ir)/src/.*\.rs"
    # Guard-mutation catalogs and fixtures for candidate code.
    r"|ci/fixtures/guard_mutation/.*\.lean"
    r"|ci/guard_mutation/(?:mir|extract)_[^/]*\.toml"
    # Declarative intrinsic registry, validated by an owned generator.
    r"|ci/stdlib_intrinsics\.toml"
    r")$"
)

CANDIDATE_MANIFEST = "trusted/lean/candidate-manifest.json"
CANDIDATE_LEAN_PATH = re.compile(
    r"^trusted/lean/Trusted/(?!Vetted/|Vetted\.lean$)(?:[A-Za-z][A-Za-z0-9_]*/)*"
    r"[A-Za-z][A-Za-z0-9_]*\.lean$"
)

# How `extractSourceRole` in `trusted/audit/TrustedBoundary/Preflight.lean`
# reads a module's tier: it trims each line with `trimAscii`, which strips
# exactly Lean's `Char.isWhitespace` set, and takes the rest of a line that
# starts with `TIER_DIRECTIVE`.
TIER_DIRECTIVE = "-- anneal-trust-tier:"
LEAN_WHITESPACE = " \t\r\n"
# A line the audit ignores but a reader would take for a directive.
NEAR_DIRECTIVE = re.compile(r"\s*--\s*anneal-trust-tier\b")
CANDIDATE_TIER = re.compile(r"candidate:[a-z][a-z0-9_]*")

# Lean modules that declare a tier, and the one that may be vetted while
# capture code is unowned.
TIERED_ROOTS = ("trusted/lean/", "trusted/correspondence/")
ROOT_MODULE = "trusted/lean/Trusted.lean"
CAPTURE_SOURCES = ("trusted/rustc-capture/src/", "trusted/mir-ir/src/")
DEP_TABLES = ("dependencies", "dev-dependencies", "build-dependencies",
              "dev_dependencies", "build_dependencies")

Rule = tuple[list[re.Pattern[str]], tuple[str, ...]]


def _glob_regex(glob: str) -> str:
    """Translate a `/`-separated glob, as `ci-core`'s `globset` reads it."""
    out = []
    segs = glob.split("/")
    for i, seg in enumerate(segs):
        last = i == len(segs) - 1
        if seg == "**":
            out.append(".+" if last else "(?:.+/)?")
            continue
        out.append("".join(
            "[^/]*" if ch == "*" else "[^/]" if ch == "?" else re.escape(ch)
            for ch in seg
        ) + ("" if last else "/"))
    return "".join(out)


def _rule_globs(pattern: str) -> list[str]:
    """The globs `ci-core` matches a `CODEOWNERS` pattern against."""
    if pattern.endswith("/"):
        body = pattern[:-1]
        if body.startswith("/"):
            return [f"{body[1:]}/**"]
        if "/" in body and not body.startswith("**/"):
            # GitHub and `ci-core` disagree; see the module docstring.
            raise ValueError("ambiguous trailing-`/` pattern")
        return [f"{body}/**", f"**/{body}/**"]
    if pattern.startswith("/"):
        body = pattern[1:]
        if "*" in body or "?" in body:
            return [body]
        return [body, f"{body}/**"]
    if "/" in pattern:
        return [pattern]
    return [pattern, f"**/{pattern}"]


def parse_codeowners(text: str) -> list[Rule]:
    """Parse `CODEOWNERS` into `(regexes, owners)` rules."""
    rules: list[Rule] = []
    for lineno, raw in enumerate(text.splitlines(), start=1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        pattern, *owners = line.split()
        body = pattern.removeprefix("/").removesuffix("/")
        segs = body.split("/")
        if (any(ch in pattern for ch in "\\![]{}") or not owners
                or not all(o.startswith("@") for o in owners)
                or any(s in ("", ".", "..") or ("**" in s and s != "**")
                       for s in segs)
                or pattern in ("*", "**", "/*", "/**", "/")):
            raise ValueError(f"CODEOWNERS:{lineno}: unsupported rule `{line}`")
        try:
            globs = _rule_globs(pattern)
        except ValueError as exc:
            raise ValueError(
                f"CODEOWNERS:{lineno}: unsupported rule `{line}` ({exc}; "
                f"anchor it with a leading `/` or `**/`)") from exc
        regexes = [re.compile(_glob_regex(g)) for g in globs]
        rules.append((regexes, tuple(owners)))
    return rules


def owners_of(path: str, rules: Iterable[Rule]) -> tuple[str, ...]:
    """Owners of `path` under last-match-wins, or `()` if unowned."""
    result: tuple[str, ...] = ()
    for regexes, owners in rules:
        if any(r.fullmatch(path) for r in regexes):
            result = owners
    return result


def tree_files(repo_root: Path, roots: Iterable[str]) -> list[str]:
    """Repository-relative paths of every file under `roots`.

    A symlink counts as a file even if it points to a directory, as it does
    in Git and `CODEOWNERS`, and is never followed. `__pycache__` directories
    are scanned like any other: `CODEOWNERS` owns them everywhere, so stray
    bytecode is owned rather than skipped.
    """
    files: list[str] = []
    for root in roots:
        for dirpath, dirnames, filenames in os.walk(repo_root / root):
            links = [d for d in dirnames if os.path.islink(
                os.path.join(dirpath, d))]
            dirnames[:] = sorted(d for d in dirnames if d not in links)
            rel_dir = Path(dirpath).relative_to(repo_root).as_posix()
            files.extend(f"{rel_dir}/{name}"
                         for name in sorted(filenames + links))
    return files


def trust_tier(text: str) -> str | None:
    """The tier a Lean module's `-- anneal-trust-tier:` directive declares.

    Reads the directive as the Lean boundary audit does (see
    `TIER_DIRECTIVE`), and returns `None` if there is none. Raises
    `ValueError`, so that a header this check could misread fails closed,
    for more than one directive, for a tier other than `vetted` or
    `candidate:<feature>`, and for a line the audit would ignore but that
    looks like a directive (such as `--anneal-trust-tier: vetted`).
    """
    tiers = []
    for raw in text.split("\n"):
        line = raw.strip(LEAN_WHITESPACE)
        if line.startswith(TIER_DIRECTIVE):
            tiers.append(line[len(TIER_DIRECTIVE):].strip(LEAN_WHITESPACE))
        elif NEAR_DIRECTIVE.match(line):
            raise ValueError(f"malformed trust-tier directive `{line}`")
    if len(tiers) > 1:
        raise ValueError("more than one trust-tier directive")
    if not tiers:
        return None
    if tiers[0] != "vetted" and not CANDIDATE_TIER.fullmatch(tiers[0]):
        raise ValueError(f"unknown trust tier `{tiers[0]}`")
    return tiers[0]


def _table(value: object, what: str) -> dict:
    if not isinstance(value, dict):
        raise ValueError(f"{what} is not a table")
    return value


def _workspace_dependencies(repo_root: Path) -> dict[str, object]:
    """The root manifest's `[workspace.dependencies]`, or `{}`."""
    manifest = repo_root / "Cargo.toml"
    if not manifest.is_file():
        return {}
    data = tomllib.loads(manifest.read_text(encoding="utf-8"))
    workspace = _table(data.get("workspace", {}), "`Cargo.toml` `[workspace]`")
    return _table(workspace.get("dependencies", {}),
                  "`Cargo.toml` `[workspace.dependencies]`")


def _path_dependencies(crate: str, manifest_text: str,
                       workspace_deps: dict[str, object]) -> list[str]:
    """Repository-relative directories of `crate`'s path dependencies.

    A `workspace = true` entry resolves through `workspace_deps`, whose paths
    are relative to the repository root. Raises `ValueError` for an entry
    that `workspace_deps` lacks, or for a malformed table, so an unresolvable
    dependency fails closed.
    """
    where = f"`{crate}/Cargo.toml`"
    data = tomllib.loads(manifest_text)
    tables = [_table(data.get(k, {}), f"{where} `[{k}]`") for k in DEP_TABLES]
    for cfg, target in _table(data.get("target", {}),
                              f"{where} `[target]`").items():
        target = _table(target, f"{where} `[target.{cfg}]`")
        tables.extend(_table(target.get(k, {}), f"{where} `[target.{cfg}.{k}]`")
                      for k in DEP_TABLES)
    dirs = []
    for table in tables:
        for name, spec in table.items():
            if not isinstance(spec, dict):
                continue
            if spec.get("workspace") is True:
                if name not in workspace_deps:
                    raise ValueError(
                        f"{where} inherits `{name}` from "
                        f"`[workspace.dependencies]`, which lacks it")
                inherited = workspace_deps[name]
                if (isinstance(inherited, dict)
                        and isinstance(inherited.get("path"), str)):
                    dirs.append(posixpath.normpath(inherited["path"]))
            elif isinstance(spec.get("path"), str):
                dirs.append(posixpath.normpath(
                    posixpath.join(crate, spec["path"])))
    return sorted(dirs)


def _is_plain_subdir(repo_root: Path, rel: str) -> bool:
    """Whether `rel` names a directory inside the repository, reached
    without following a symlink."""
    if rel in (".", "..") or rel.startswith(("../", "/")):
        return False
    path = repo_root / rel
    return (path.is_dir() and not any(
        (repo_root / Path(*Path(rel).parts[:i])).is_symlink()
        for i in range(1, len(Path(rel).parts) + 1)))


def violations(repo_root: Path, codeowners_text: str) -> list[str]:
    """Every boundary violation in the tree at `repo_root`."""
    rules = parse_codeowners(codeowners_text)
    files = tree_files(repo_root, CHECKED_ROOTS)
    owned = {p for p in files if owners_of(p, rules)}
    out = [
        f"`{p}` is unowned and not on the candidate allowlist"
        for p in files
        if p not in owned and not UNOWNED_ALLOWLIST.fullmatch(p)
    ]
    if CANDIDATE_MANIFEST in files:
        manifest_path = repo_root / CANDIDATE_MANIFEST
        if manifest_path.is_symlink() or not manifest_path.is_file():
            out.append(f"`{CANDIDATE_MANIFEST}` must be a regular non-symlink file")
        else:
            try:
                manifest = json.loads(manifest_path.read_bytes().decode("utf-8"))
            except (OSError, ValueError) as exc:
                out.append(f"`{CANDIDATE_MANIFEST}`: malformed JSON ({exc})")
                manifest = None
            if manifest is not None:
                if (
                    not isinstance(manifest, dict)
                    or set(manifest.keys()) != {"schema_version", "modules"}
                    or manifest.get("schema_version") != 1
                    or isinstance(manifest.get("schema_version"), bool)
                    or not isinstance(manifest.get("modules"), list)
                ):
                    out.append(
                        f"`{CANDIDATE_MANIFEST}` must be a schema_version 1 object "
                        "with a `modules` array"
                    )
                else:
                    for entry in manifest["modules"]:
                        if not isinstance(entry, str) or not CANDIDATE_LEAN_PATH.fullmatch(entry):
                            out.append(
                                f"`{CANDIDATE_MANIFEST}` contains invalid candidate path `{entry}`"
                            )
                        elif owners_of(entry, rules):
                            out.append(
                                f"`{CANDIDATE_MANIFEST}` lists owned path `{entry}`; "
                                "owned/graduated modules must move to Ring-0 `TRUSTED_BUNDLE_SOURCES`"
                            )
    unowned_capture = [p for p in files
                       if p.startswith(CAPTURE_SOURCES) and p not in owned]
    for p in files:
        if not (p.endswith(".lean") and (p.startswith(TIERED_ROOTS) or (
                p.startswith("trusted/") and p not in owned))):
            continue
        # Decode the bytes, as Lean does, rather than reading text with
        # universal newlines, which would split lines at a lone `\r`.
        try:
            tier = trust_tier((repo_root / p).read_bytes().decode("utf-8"))
        except ValueError as exc:
            out.append(f"`{p}`: {exc}")
            continue
        if tier != "vetted":
            continue
        if p not in owned:
            out.append(f"`{p}` declares the vetted tier but is unowned")
        elif (p.startswith(TIERED_ROOTS) and p != ROOT_MODULE
              and unowned_capture):
            out.append(
                f"`{p}` declares the vetted tier while "
                f"`{unowned_capture[0]}` is unowned; capture sources must be "
                f"owned before any module besides `{ROOT_MODULE}` is vetted")
    workspace_deps = _workspace_dependencies(repo_root)
    checked: set[str] = set()
    for manifest in sorted(p for p in files if p.startswith("trusted/")
                           and posixpath.basename(p) == "Cargo.toml"):
        crate = posixpath.dirname(manifest)
        rest = [p for p in files
                if p.startswith(f"{crate}/") and p != manifest]
        if rest and not any(p in owned for p in rest):
            continue  # A candidate crate may depend on anything.
        # Walk path dependencies transitively: an owned crate is only as
        # reviewed as everything it builds.
        pending = [(crate, manifest)]
        while pending:
            owner_dir, dep_manifest = pending.pop()
            text = (repo_root / dep_manifest).read_text(encoding="utf-8")
            for dep_dir in _path_dependencies(owner_dir, text, workspace_deps):
                if dep_dir in checked:
                    continue
                checked.add(dep_dir)
                if not _is_plain_subdir(repo_root, dep_dir):
                    out.append(f"owned `{crate}` depends on `{dep_dir}`, "
                               f"which is not a subdirectory of the "
                               f"repository (or is reached via a symlink)")
                    continue
                out.extend(
                    f"owned `{crate}` depends on `{dep_dir}`, whose `{p}` is "
                    f"unowned"
                    for p in tree_files(repo_root, [dep_dir])
                    if not owners_of(p, rules)
                )
                if (repo_root / dep_dir / "Cargo.toml").is_file():
                    pending.append((dep_dir, f"{dep_dir}/Cargo.toml"))
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--repo-root", type=Path,
                        default=Path(__file__).resolve().parent.parent)
    args = parser.parse_args(argv)
    root = args.repo_root
    try:
        text = (root / ".github" / "CODEOWNERS").read_text(encoding="utf-8")
        bad = violations(root, text)
    except (OSError, ValueError) as exc:
        # `tomllib.TOMLDecodeError` and `UnicodeDecodeError` are `ValueError`s.
        print(f"error: {exc}", file=sys.stderr)
        return 1
    for msg in bad:
        print(f"error: {msg} (see `ci/check_codeowners_boundary.py`)",
              file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
