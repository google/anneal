#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Validator for `trusted/locks/cartridges.lock.json` invariants.

Enforces cartridge stability and composition rules:
- `stability` is `"vetted"` or `"candidate:<snake_case_id>"`.
- `Trusted.Core` (when present) must be `"vetted"` with no parents.
- Vetted cartridges may never depend on a candidate parent.
- Parent edges form a strict DAG (acyclic).
- Candidate refinements own unique longest-prefix sub-namespaces of their
  domain cartridge and declare parents within that domain (or its ancestors).
- `incompatible_with` names valid sibling cartridges, never self or ancestors,
  and is symmetric across declared pairs.
- Deriving active cartridges from exported declaration names closes over
  declared ancestors and rejects co-occurring incompatible cartridges.

When checking this repository's own lock (or a checkout named by
`--repo-root`), it also checks that the lock agrees with the Lean sources:

- Leg A (tier parity): every candidate feature is one the Lean auditor
  accepts, and every `Trusted.*` module under `trusted/lean/` and
  `trusted/correspondence/` declares exactly the stability of the cartridge
  that owns it. The root cartridge owns only the module `Trusted` itself; any
  other module must fall under a more specific cartridge, so a new module
  cannot claim `vetted` without a lock change.
- Leg B (ownership parity): every `.lean` file under `trusted/` that declares
  `vetted` is owned by a rule in `.github/CODEOWNERS`, so promoting a module to
  `vetted` always requires code-owner review.
- Leg C (dependency parity): every cartridge's `parents` equals the set derived
  from the Lean `import` graph (see `derive_required_parents`), so the
  vetted-never-depends-on-candidate rule and ancestor closure above are applied
  to the dependencies the sources actually have.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import sys
from typing import Any, Iterable

CARTRIDGE_ID_RE = re.compile(r"^[A-Za-z][A-Za-z0-9._-]{0,63}$")
NAMESPACE_PREFIX_RE = re.compile(r"^Trusted(?:\.[A-Za-z][A-Za-z0-9_]*)*$")
STABILITY_RE = re.compile(r"^(?:vetted|candidate:[a-z][a-z0-9_]{0,63})$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
SHA40_RE = re.compile(r"^[0-9a-f]{40}$")

ALLOWED_TOP_KEYS = frozenset({
    "schema_version",
    "reference_lean_id",
    "polarized_bridge_rustc_commit",
    "cartridges",
})
ALLOWED_CARTRIDGE_KEYS = frozenset({
    "id",
    "namespace_prefix",
    "stability",
    "parents",
    "incompatible_with",
    "stage_l_required",
    "required_semantic_epoch",
    "decl_map_sha256",
})


def candidate_feature_id(stability: str) -> str | None:
    """Return `<id>` when `stability == 'candidate:<id>'`, else `None`."""
    if stability.startswith("candidate:"):
        return stability[len("candidate:"):]
    return None


def _prefix_contains(parent_prefix: str, child_prefix: str) -> bool:
    return (
        child_prefix == parent_prefix
        or child_prefix.startswith(parent_prefix + ".")
    )


def validate_cartridges_lock(data: Any) -> list[str]:
    """Validate a parsed `cartridges.lock.json` object; return error list."""
    errors: list[str] = []
    if not isinstance(data, dict):
        return ["root value must be a JSON object"]

    extra_top = sorted(set(data.keys()) - ALLOWED_TOP_KEYS)
    if extra_top:
        errors.append(f"unexpected top-level keys: {', '.join(extra_top)}")
    schema_ver = data.get("schema_version")
    if (
        not isinstance(schema_ver, int)
        or isinstance(schema_ver, bool)
        or schema_ver != 1
    ):
        errors.append("`schema_version` must be integer 1")
    ref_lean = data.get("reference_lean_id")
    if not isinstance(ref_lean, str) or not ref_lean.strip():
        errors.append("`reference_lean_id` must be a non-empty string")
    bridge_commit = data.get("polarized_bridge_rustc_commit")
    if bridge_commit is not None and (
        not isinstance(bridge_commit, str)
        or not SHA40_RE.fullmatch(bridge_commit)
    ):
        errors.append("`polarized_bridge_rustc_commit` must be a 40-hex SHA or null")

    raw_carts = data.get("cartridges")
    if not isinstance(raw_carts, list) or not raw_carts:
        errors.append("`cartridges` must be a non-empty list")
        return errors

    by_id: dict[str, dict[str, Any]] = {}
    by_prefix: dict[str, str] = {}
    for idx, entry in enumerate(raw_carts):
        label = f"cartridges[{idx}]"
        if not isinstance(entry, dict):
            errors.append(f"{label}: must be an object")
            continue
        extra = sorted(set(entry.keys()) - ALLOWED_CARTRIDGE_KEYS)
        if extra:
            errors.append(f"{label}: unexpected keys: {', '.join(extra)}")
        cid = entry.get("id")
        if not isinstance(cid, str) or not CARTRIDGE_ID_RE.fullmatch(cid):
            errors.append(f"{label}: invalid `id` {cid!r}")
            continue
        if cid in by_id:
            errors.append(f"{label}: duplicate cartridge id `{cid}`")
            continue
        label = f"cartridge `{cid}`"

        prefix = entry.get("namespace_prefix")
        if not isinstance(prefix, str) or not NAMESPACE_PREFIX_RE.fullmatch(prefix):
            errors.append(f"{label}: invalid `namespace_prefix` {prefix!r}")
        elif prefix in by_prefix:
            errors.append(
                f"{label}: duplicate `namespace_prefix` `{prefix}` "
                f"(already owned by `{by_prefix[prefix]}`)"
            )
        else:
            by_prefix[prefix] = cid

        stability = entry.get("stability")
        if not isinstance(stability, str) or not STABILITY_RE.fullmatch(stability):
            errors.append(f"{label}: invalid `stability` {stability!r}")

        parents = entry.get("parents")
        if (
            not isinstance(parents, list)
            or not all(isinstance(p, str) for p in parents)
            or len(set(parents)) != len(parents)
        ):
            errors.append(f"{label}: `parents` must be a duplicate-free list of strings")

        incompat = entry.get("incompatible_with", [])
        if (
            not isinstance(incompat, list)
            or not all(isinstance(x, str) for x in incompat)
            or len(set(incompat)) != len(incompat)
        ):
            errors.append(
                f"{label}: `incompatible_with` must be a duplicate-free list of strings"
            )

        stage_l_req = entry.get("stage_l_required")
        if not isinstance(stage_l_req, bool):
            errors.append(f"{label}: `stage_l_required` must be a boolean")

        epoch = entry.get("required_semantic_epoch")
        if stage_l_req is True:
            if not isinstance(epoch, int) or isinstance(epoch, bool) or epoch < 1:
                errors.append(
                    f"{label}: `required_semantic_epoch` must be a positive integer "
                    "when `stage_l_required` is true"
                )
        elif epoch is not None and (
            not isinstance(epoch, int) or isinstance(epoch, bool) or epoch < 1
        ):
            errors.append(
                f"{label}: `required_semantic_epoch` must be a positive integer or null"
            )

        decl_sha = entry.get("decl_map_sha256")
        if decl_sha is not None and (
            not isinstance(decl_sha, str) or not SHA256_RE.fullmatch(decl_sha)
        ):
            errors.append(f"{label}: `decl_map_sha256` must be a 64-hex SHA-256 or null")

        by_id[cid] = entry

    if errors:
        return errors

    # Root `Trusted` / `Trusted.Core` cartridges must be vetted with no parents.
    for cid, entry in by_id.items():
        if cid == "Trusted.Core" or entry["namespace_prefix"] in (
            "Trusted",
            "Trusted.Core",
        ):
            if entry["stability"] != "vetted":
                errors.append(
                    f"core cartridge `{cid}` ({entry['namespace_prefix']}) "
                    "must have stability `vetted`"
                )
            if entry["parents"]:
                errors.append(
                    f"core cartridge `{cid}` ({entry['namespace_prefix']}) "
                    "must not declare parents"
                )

    # Validate parent existence, vetted-never-depends-on-candidate, and cycles.
    for cid, entry in by_id.items():
        for parent_id in entry["parents"]:
            if parent_id not in by_id:
                errors.append(f"cartridge `{cid}` references unknown parent `{parent_id}`")
                continue
            if entry["stability"] == "vetted" and by_id[parent_id]["stability"] != "vetted":
                errors.append(
                    f"vetted cartridge `{cid}` may not depend on candidate parent `{parent_id}`"
                )

    # Cycle detection and ancestor closure.
    visiting: set[str] = set()
    visited: set[str] = set()
    ancestors: dict[str, set[str]] = {}

    def dfs(cid: str) -> set[str]:
        if cid in ancestors:
            return ancestors[cid]
        if cid in visiting:
            errors.append(f"cycle detected in cartridge parent graph involving `{cid}`")
            return set()
        visiting.add(cid)
        anc: set[str] = set()
        for parent_id in by_id[cid]["parents"]:
            if parent_id in by_id:
                anc.add(parent_id)
                anc |= dfs(parent_id)
        visiting.remove(cid)
        visited.add(cid)
        ancestors[cid] = anc
        return anc

    for cid in sorted(by_id):
        dfs(cid)

    # Validate sub-namespace domain chaining:
    # - A vetted cartridge may never sit inside a candidate's namespace
    #   (otherwise longest-prefix ownership would drop the enclosing candidate
    #   feature from derived observations).
    # - If a candidate cartridge's namespace_prefix is a strict sub-prefix of
    #   one or more enclosing cartridges, every enclosing cartridge must be an
    #   ancestor, and all parents must lie within the most-specific
    #   (longest-prefix) enclosing cartridge or its declared ancestors.
    for cid, entry in by_id.items():
        prefix = entry["namespace_prefix"]
        strict_containers = [
            other_id
            for other_id, other in by_id.items()
            if other_id != cid
            and _prefix_contains(other["namespace_prefix"], prefix)
            and other["namespace_prefix"] != prefix
        ]
        if not strict_containers:
            continue
        if entry["stability"] == "vetted":
            for enc_id in sorted(strict_containers):
                if by_id[enc_id]["stability"] != "vetted":
                    errors.append(
                        f"vetted cartridge `{cid}` ({prefix}) may not nest inside "
                        f"candidate cartridge `{enc_id}` "
                        f"({by_id[enc_id]['namespace_prefix']})"
                    )
            continue
        cid_anc = ancestors.get(cid, set())
        # Every enclosing cartridge must be an ancestor.
        for enc_id in sorted(
            strict_containers,
            key=lambda oid: len(by_id[oid]["namespace_prefix"]),
            reverse=True,
        ):
            if enc_id not in cid_anc:
                enc_prefix = by_id[enc_id]["namespace_prefix"]
                errors.append(
                    f"candidate refinement `{cid}` ({prefix}) must declare "
                    f"enclosing domain `{enc_id}` ({enc_prefix}) as an ancestor"
                )
        # Longest-prefix strict container is the immediate enclosing domain.
        domain_id = max(
            strict_containers, key=lambda oid: len(by_id[oid]["namespace_prefix"])
        )
        domain_prefix = by_id[domain_id]["namespace_prefix"]
        domain_anc = ancestors.get(domain_id, set())
        for parent_id in entry["parents"]:
            if parent_id not in by_id:
                continue
            p_prefix = by_id[parent_id]["namespace_prefix"]
            in_domain = _prefix_contains(domain_prefix, p_prefix)
            if not (in_domain or parent_id in domain_anc):
                errors.append(
                    f"candidate refinement `{cid}` may not declare cross-domain "
                    f"parent `{parent_id}` outside `{domain_id}`"
                )

    # Validate `incompatible_with` symmetry, non-ancestor rule, and that no
    # cartridge's own ancestor closure contains an incompatible pair.
    for cid, entry in by_id.items():
        for other_id in entry.get("incompatible_with", []):
            if other_id not in by_id:
                errors.append(
                    f"cartridge `{cid}` lists unknown incompatible cartridge `{other_id}`"
                )
                continue
            if other_id == cid:
                errors.append(f"cartridge `{cid}` cannot be incompatible with itself")
                continue
            if other_id in ancestors.get(cid, set()) or cid in ancestors.get(other_id, set()):
                errors.append(
                    f"cartridge `{cid}` cannot be incompatible with ancestor/descendant "
                    f"`{other_id}`"
                )
                continue
            if cid not in by_id[other_id].get("incompatible_with", []):
                errors.append(
                    f"asymmetric `incompatible_with`: `{cid}` lists `{other_id}` "
                    f"but `{other_id}` does not list `{cid}`"
                )

    for cid in sorted(by_id):
        anc = ancestors.get(cid, set())
        for u in sorted(anc):
            for v in by_id[u].get("incompatible_with", []):
                if v in anc and u < v:
                    errors.append(
                        f"cartridge `{cid}` depends on mutually incompatible "
                        f"ancestors `{u}` and `{v}`"
                    )

    return errors


def derive_observed_candidates(
    data: dict[str, Any], exported_decls: Iterable[str]
) -> tuple[list[str], list[str]]:
    """Derive active cartridge IDs and candidate feature IDs from declarations.

    Assigns each `Trusted.*` declaration to its longest-prefix owning cartridge,
    closes over declared ancestors, rejects incompatible co-occurring pairs,
    and returns `(sorted_cartridge_ids, sorted_candidate_feature_ids)`.

    Declaration names need not follow module names: for example, the module
    `Trusted.MirSemantics` declares `Trusted.CrateTheorem` directly in
    `namespace Trusted`. A cartridge whose `namespace_prefix` is the root
    `Trusted` owns only the declaration `Trusted` itself here (as it owns only
    the module `Trusted` in the repository's tier check), so any other
    declaration that no more specific cartridge owns raises `ValueError`
    rather than being reported as depending on nothing but the root.
    """
    errs = validate_cartridges_lock(data)
    if errs:
        raise ValueError("invalid cartridges.lock.json: " + "; ".join(errs))

    by_id: dict[str, dict[str, Any]] = {c["id"]: c for c in data["cartridges"]}
    ordered = sorted(
        data["cartridges"],
        key=lambda c: len(c["namespace_prefix"]),
        reverse=True,
    )

    active: set[str] = set()
    for decl in exported_decls:
        if decl != "Trusted" and not decl.startswith("Trusted."):
            continue
        owner: str | None = None
        for cart in ordered:
            if _prefix_contains(cart["namespace_prefix"], decl):
                owner = cart["id"]
                break
        if owner is None:
            raise ValueError(f"unowned Trusted declaration `{decl}`")
        if by_id[owner]["namespace_prefix"] == "Trusted" and decl != "Trusted":
            raise ValueError(
                f"declaration `{decl}` falls under no cartridge more specific "
                f"than the root `{owner}`, so its features cannot be derived "
                "from its name"
            )
        active.add(owner)

    # Close over declared ancestors.
    stack = list(active)
    while stack:
        cur = stack.pop()
        for parent_id in by_id[cur]["parents"]:
            if parent_id not in active:
                active.add(parent_id)
                stack.append(parent_id)

    # Check pairwise incompatibility.
    for cid in sorted(active):
        for other_id in by_id[cid].get("incompatible_with", []):
            if other_id in active:
                raise ValueError(
                    f"incompatible cartridges co-occur in proof export: "
                    f"`{cid}` and `{other_id}`"
                )

    features = sorted({
        feat
        for cid in active
        if (feat := candidate_feature_id(by_id[cid]["stability"])) is not None
    })
    return sorted(active), features


def _load_json_no_duplicate_keys(text: str) -> Any:
    def _reject_duplicates(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for key, value in pairs:
            if key in out:
                raise ValueError(f"duplicate JSON key `{key}`")
            out[key] = value
        return out

    return json.loads(text, object_pairs_hook=_reject_duplicates)


def _find_boundary_prefix(
    raw_abs: Path, stop_at: Path
) -> tuple[Path, tuple[str, ...]] | None:
    """Return `(prefix, remaining_parts)` for the shallowest prefix matching `stop_at`."""
    parts = raw_abs.parts
    if not parts:
        return None
    try:
        stop_resolved = stop_at.resolve()
    except OSError:
        stop_resolved = stop_at
    cur = Path(parts[0])
    try:
        cur_resolved = cur.resolve()
    except OSError:
        cur_resolved = None
    if cur == stop_at or cur_resolved == stop_resolved:
        return cur, parts[1:]
    for idx in range(1, len(parts)):
        cur = cur / parts[idx]
        try:
            cur_resolved = cur.resolve()
        except OSError:
            cur_resolved = None
        if cur == stop_at or cur_resolved == stop_resolved:
            return cur, parts[idx + 1 :]
    return None


def _has_symlink_component(path: Path, stop_at: Path | None = None) -> bool:
    """True when `path` or any component below `stop_at` (or CWD if relative) is a symlink."""
    if stop_at is not None:
        raw_abs = path if path.is_absolute() else (Path.cwd() / path)
        boundary = _find_boundary_prefix(raw_abs, stop_at)
        if boundary is not None:
            cur, remaining = boundary
            for part in remaining:
                cur = cur / part
                if cur.is_symlink():
                    return True
            return False
        if raw_abs.is_symlink():
            return True
        try:
            if raw_abs.resolve().is_relative_to(stop_at.resolve()):
                return True
        except OSError:
            return False
        return False

    if not path.is_absolute():
        cur = Path.cwd()
        for part in path.parts:
            cur = cur / part
            if cur.is_symlink():
                return True
        return False
    # Without a repository root boundary, avoid walking host/OS ancestors (such
    # as `/var -> private/var` or symlinked `TMPDIR`); still reject a symlink
    # leaf.
    return path.is_symlink()


def _infer_repo_root(lock_path: Path, default_root: Path) -> Path | None:
    """Return `default_root` when `lock_path` is lexically or effectively inside it."""
    raw_abs = lock_path if lock_path.is_absolute() else (Path.cwd() / lock_path)
    norm_abs = Path(os.path.normpath(str(raw_abs)))
    if _find_boundary_prefix(norm_abs, default_root) is not None:
        return default_root
    try:
        if raw_abs.resolve().is_relative_to(default_root.resolve()):
            return default_root
    except OSError:
        pass
    return None


def check_file(
    path: Path,
    *,
    require_exists: bool = False,
    repo_root: Path | None = None,
) -> list[str]:
    if _has_symlink_component(path, stop_at=repo_root):
        return [f"{path}: symlinks are forbidden"]
    if repo_root is not None:
        try:
            resolved_path = path.resolve()
            resolved_root = repo_root.resolve()
        except OSError as exc:
            return [f"{path}: cannot resolve path: {exc}"]
        if not resolved_path.is_relative_to(resolved_root):
            return [f"{path}: escapes repository root"]
    if not path.exists():
        if require_exists:
            return [f"{path}: required lock file is missing"]
        return []
    if not path.is_file():
        return [f"{path}: expected a regular file"]
    try:
        data = _load_json_no_duplicate_keys(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        return [f"{path}: cannot parse JSON: {exc}"]
    return validate_cartridges_lock(data)


# Mirrors `validCandidateFeatures` in `trusted/audit/TrustedBoundary/Types.lean`
# (kept in sync by `ci/test_check_cartridges_lock.py`).
VALID_CANDIDATE_FEATURES = frozenset({
    "refinement",
    "step_result",
    "memory",
    "mir_ast",
    "mir_semantics",
    "rustc_capture",
})
TRUST_TIER_DIRECTIVE = "-- anneal-trust-tier:"
# `String.trimAscii` in `TrustedBoundary.extractSourceRole` trims these.
_LEAN_TRIM_CHARS = " \t\r\n"
# Other ASCII whitespace that a looser parser might also trim. A directive line
# whose meaning depends on the difference is rejected rather than guessed at.
_LOOSE_TRIM_CHARS = _LEAN_TRIM_CHARS + "\x0b\x0c"
LOCK_REL = Path("trusted/locks/cartridges.lock.json")
CODEOWNERS_REL = Path(".github/CODEOWNERS")
# Source roots whose files compile to `Trusted.*` modules.
TRUSTED_LEAN_ROOTS = (Path("trusted/lean"), Path("trusted/correspondence"))
ROOT_MODULE = "Trusted"
ROOT_MODULE_PATH = Path("trusted/lean/Trusted.lean")


def extract_trust_tiers(text: str) -> list[str] | None:
    """Return the `-- anneal-trust-tier:` values declared in `text`.

    Ports `TrustedBoundary.extractSourceRole`
    (`trusted/audit/TrustedBoundary/Preflight.lean`): split on `\\n`, trim
    ASCII whitespace from each line, and take the trimmed remainder of every
    line that then starts with the directive, wherever the line is indented.
    Returns `None` when a line is a directive only under a looser whitespace
    definition, since the auditor and this check could then disagree.
    """
    tiers: list[str] = []
    for raw in text.split("\n"):
        strict = raw.strip(_LEAN_TRIM_CHARS)
        loose = raw.strip(_LOOSE_TRIM_CHARS)
        is_strict = strict.startswith(TRUST_TIER_DIRECTIVE)
        if is_strict != loose.startswith(TRUST_TIER_DIRECTIVE):
            return None
        if is_strict:
            tiers.append(strict[len(TRUST_TIER_DIRECTIVE):].strip(_LEAN_TRIM_CHARS))
    return tiers


def _require_real_dir(repo_root: Path, rel_dir: Path) -> str | None:
    """Return an error unless `rel_dir` is a directory reached without symlinks."""
    cur = repo_root
    for part in rel_dir.parts:
        cur = cur / part
        if cur.is_symlink():
            return f"{Path(*cur.relative_to(repo_root).parts)}: symlinks are forbidden"
    if not cur.is_dir():
        return f"{rel_dir}: required directory is missing"
    return None


def _walk_lean_files(repo_root: Path, rel_dir: Path) -> tuple[list[Path], list[str]]:
    """Return repo-relative `.lean` paths under `rel_dir` and any errors.

    Skips hidden directories (such as Lake's `.lake/` build output), whose
    files cannot compile to `Trusted.*` modules. Fails closed when `rel_dir`
    is missing or reached through a symlink, or when it contains a symlinked
    directory; a symlinked `.lean` file is returned so that reading it fails
    closed.
    """
    err = _require_real_dir(repo_root, rel_dir)
    if err is not None:
        return [], [err]
    found: list[Path] = []
    errors: list[str] = []
    for dirpath, dirnames, filenames in os.walk(repo_root / rel_dir, followlinks=False):
        kept = []
        for d in sorted(dirnames):
            if d.startswith("."):
                continue
            if Path(dirpath, d).is_symlink():
                errors.append(
                    f"{Path(dirpath, d).relative_to(repo_root)}: symlinked "
                    "directories are forbidden"
                )
                continue
            kept.append(d)
        dirnames[:] = kept
        for name in filenames:
            if name.endswith(".lean"):
                found.append(Path(dirpath, name).relative_to(repo_root))
    return sorted(found), errors


def _read_utf8_exact(path: Path) -> str:
    """Return the UTF-8 text of `path` with its line endings untouched.

    Python's text mode turns a lone `\\r` into a line break, but neither Lean's
    `IO.FS.readFile` nor GitHub's CODEOWNERS parser does: a lone `\\r` can
    continue a Lean `--` comment or a CODEOWNERS comment line, so translating
    it could expose an import or an ownership rule that does not exist.
    """
    return path.read_bytes().decode("utf-8")


def _read_lean_tiers(repo_root: Path, rel: Path) -> tuple[list[str] | None, str | None]:
    """Return `(tiers, error)` for the `.lean` file at `rel`."""
    path = repo_root / rel
    if path.is_symlink() or not path.is_file():
        return None, f"{rel}: expected a regular (non-symlink) file"
    try:
        text = _read_utf8_exact(path)
    except (OSError, UnicodeDecodeError) as exc:
        return None, f"{rel}: cannot read as UTF-8: {exc}"
    tiers = extract_trust_tiers(text)
    if tiers is None:
        return None, (
            f"{rel}: ambiguous `{TRUST_TIER_DIRECTIVE}` line "
            "(vertical tab or form feed around the directive)"
        )
    return tiers, None


def _owning_cartridge(module: str, prefixes: dict[str, str]) -> str | None:
    """Return the longest non-root namespace prefix that owns `module`."""
    best: str | None = None
    for prefix in prefixes:
        if prefix == ROOT_MODULE:
            continue
        if _prefix_contains(prefix, module) and (best is None or len(prefix) > len(best)):
            best = prefix
    return best


def check_tier_parity(repo_root: Path, data: dict[str, Any]) -> list[str]:
    """Leg A: check lock features and `Trusted.*` module headers."""
    errors: list[str] = []
    stability_by_prefix: dict[str, str] = {}
    for cart in data["cartridges"]:
        stability = cart["stability"]
        feature = candidate_feature_id(stability)
        if feature is not None and feature not in VALID_CANDIDATE_FEATURES:
            errors.append(
                f"cartridge `{cart['id']}`: candidate feature `{feature}` is not "
                "accepted by the Lean auditor (`validCandidateFeatures`)"
            )
        stability_by_prefix[cart["namespace_prefix"]] = stability
    if ROOT_MODULE not in stability_by_prefix:
        errors.append(f"lock has no root `{ROOT_MODULE}` cartridge")
        return errors

    seen_modules: dict[str, Path] = {}
    for lean_root in TRUSTED_LEAN_ROOTS:
        files, walk_errors = _walk_lean_files(repo_root, lean_root)
        errors.extend(walk_errors)
        for rel in files:
            module = ".".join(rel.relative_to(lean_root).with_suffix("").parts)
            if module != ROOT_MODULE and not module.startswith(ROOT_MODULE + "."):
                errors.append(
                    f"{rel}: module `{module}` is outside the `{ROOT_MODULE}` "
                    f"namespace in a trusted Lean source root"
                )
                continue
            if module in seen_modules:
                errors.append(
                    f"{rel}: module `{module}` is also defined by {seen_modules[module]}"
                )
                continue
            seen_modules[module] = rel
            tiers, err = _read_lean_tiers(repo_root, rel)
            if err is not None:
                errors.append(err)
                continue
            assert tiers is not None
            if len(tiers) != 1:
                errors.append(
                    f"{rel}: expected exactly one `{TRUST_TIER_DIRECTIVE}` line, "
                    f"found {len(tiers)}"
                )
                continue
            if module == ROOT_MODULE:
                if rel != ROOT_MODULE_PATH:
                    errors.append(
                        f"{rel}: root module `{ROOT_MODULE}` must live at "
                        f"{ROOT_MODULE_PATH}"
                    )
                    continue
                owner = ROOT_MODULE
            else:
                owner = _owning_cartridge(module, stability_by_prefix)
                if owner is None:
                    errors.append(
                        f"{rel}: unmapped_trusted_namespace: no cartridge more "
                        f"specific than `{ROOT_MODULE}` owns module `{module}` "
                        "(add a cartridge to trusted/locks/cartridges.lock.json)"
                    )
                    continue
            expected = stability_by_prefix[owner]
            if tiers[0] != expected:
                errors.append(
                    f"{rel}: tier_mismatch: header declares `{tiers[0]}` but "
                    f"cartridge `{owner}` has stability `{expected}`"
                )
    if seen_modules.get(ROOT_MODULE) != ROOT_MODULE_PATH:
        errors.append(f"{ROOT_MODULE_PATH}: root module `{ROOT_MODULE}` is missing")
    return errors


# After Lean's CRLF normalization, these are the only characters its lexer
# skips as whitespace between header tokens. Tabs and isolated carriage
# returns are lexer errors (`Lean.Parser.whitespace`).
_LEAN_HEADER_WS = " \n"
_LEAN_HEADER_WS_ERRORS = {
    "\t": "tab in module header (Lean rejects tabs between tokens)",
    "\r": "isolated carriage return in module header",
}
_LEAN_IMPORT_MODIFIERS = frozenset({"public", "private", "meta"})
_LEAN_MODULE_NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def parse_lean_imports(text: str) -> tuple[list[str] | None, str | None]:
    """Return `(imports, error)` for the module header of Lean source `text`.

    Lean accepts `import` commands only in the header: optional `module` and
    `prelude`, then `[public] [private] [meta] import [all] <Module>` commands,
    separated by whitespace and comments. The header ends at the first other
    token. Every token this reads must be printable ASCII and every import
    target a plain dotted name; anything else (guillemet-quoted names, a byte
    order mark, form feeds or other characters that Lean does not treat as
    whitespace) is an error rather than a guess, so a header this check
    misreads can never hide an import.

    Comments are skipped exactly as `Lean.Parser.whitespace` and
    `finishCommentBlock` (Lean v4.35.0) skip them, after the same CRLF to LF
    normalization that `Lean.Parser.mkInputContext` applies. In particular, a
    block comment opener `/-` always consumes the character after it, so
    `/-/-/` is one complete comment rather than the start of a nested one.
    `/--` and `/-!` open doc comments, which are tokens rather than
    whitespace, so they end the header. Lean then rejects any header command
    that follows the doc comment; this check reports that as an error too,
    rather than silently dropping the import.
    """
    text = text.replace("\r\n", "\n")
    n = len(text)
    pos = 0
    doc_openers = ("/--", "/-!")

    def block_comment_end(i: int) -> int:
        # Ports `finishCommentBlock 1`, starting just after the opener.
        depth = 1
        while depth:
            if i >= n:
                raise ValueError("unterminated block comment in module header")
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        return i

    def skip_trivia(i: int) -> int:
        while i < n:
            ch = text[i]
            if ch in _LEAN_HEADER_WS:
                i += 1
            elif ch in _LEAN_HEADER_WS_ERRORS:
                raise ValueError(_LEAN_HEADER_WS_ERRORS[ch])
            elif text.startswith("--", i):
                nl = text.find("\n", i)
                i = n if nl < 0 else nl + 1
            elif text.startswith("/-", i):
                if text.startswith(doc_openers, i):
                    break
                if i + 2 >= n:
                    raise ValueError("unterminated block comment in module header")
                # Lean consumes the opener and the character after it before
                # looking for nested openers or the closing `-/`.
                i = block_comment_end(i + 3)
            else:
                break
        return i

    def read_token(start: int, validate: bool) -> tuple[str, int] | None:
        end = start
        while (
            end < n
            and text[end] not in _LEAN_HEADER_WS
            and text[end] not in _LEAN_HEADER_WS_ERRORS
            and not text.startswith("--", end)
            and not text.startswith("/-", end)
        ):
            end += 1
        if start == end:
            return None
        tok = text[start:end]
        if validate and not all("!" <= ch <= "~" for ch in tok):
            raise ValueError(f"unsupported character in module header token {tok!r}")
        return tok, end

    def header_command_follows_doc_comment(i: int) -> bool:
        while text.startswith(doc_openers, i):
            i = skip_trivia(block_comment_end(i + 3))
        pair = read_token(i, validate=False)
        while pair is not None and pair[0] in _LEAN_IMPORT_MODIFIERS:
            pair = read_token(skip_trivia(pair[1]), validate=False)
        return pair is not None and pair[0] in ("module", "prelude", "import")

    def next_token(i: int) -> tuple[str, int] | None:
        start = skip_trivia(i)
        if text.startswith(doc_openers, start):
            # A doc comment is a token, so the header ends here.
            if header_command_follows_doc_comment(start):
                raise ValueError(
                    "doc comment before a module header command (Lean ends "
                    "the header at a doc comment and rejects the later command)"
                )
            return None
        return read_token(start, validate=True)

    imports: list[str] = []
    saw_import = False
    saw_header_keyword: set[str] = set()
    try:
        while True:
            pair = next_token(pos)
            if pair is None:
                break
            tok, after = pair
            if not saw_import and tok in ("module", "prelude") and tok not in saw_header_keyword:
                saw_header_keyword.add(tok)
                pos = after
                continue
            # Modifiers belong to the header only when an `import` follows.
            look = after
            while tok in _LEAN_IMPORT_MODIFIERS:
                nxt = next_token(look)
                if nxt is None:
                    break
                tok, look = nxt
            if tok != "import":
                break
            target_pair = next_token(look)
            if target_pair is not None and target_pair[0] == "all":
                target_pair = next_token(target_pair[1])
            if target_pair is None:
                return None, "`import` without a module name"
            target, pos = target_pair
            if not _LEAN_MODULE_NAME_RE.fullmatch(target):
                return None, f"unsupported import target `{target}`"
            imports.append(target)
            saw_import = True
    except ValueError as exc:
        return None, str(exc)
    return imports, None


def _enclosing_cartridge(cid: str, by_id: dict[str, dict[str, Any]]) -> str | None:
    """Return the cartridge with the longest prefix strictly containing `cid`'s."""
    prefix = by_id[cid]["namespace_prefix"]
    best: str | None = None
    for other_id, other in by_id.items():
        o_prefix = other["namespace_prefix"]
        if (
            o_prefix != prefix
            and _prefix_contains(o_prefix, prefix)
            and (best is None or len(o_prefix) > len(by_id[best]["namespace_prefix"]))
        ):
            best = other_id
    return best


def _ancestor_closure(edges: dict[str, set[str]], start: str) -> set[str]:
    seen: set[str] = set()
    stack = list(edges[start])
    while stack:
        cur = stack.pop()
        if cur not in seen:
            seen.add(cur)
            stack.extend(edges[cur])
    return seen


def derive_required_parents(
    repo_root: Path, data: dict[str, Any]
) -> tuple[dict[str, dict[str, str]], list[str]]:
    """Derive each cartridge's required `parents` from the Lean sources.

    Returns `({cartridge: {parent: reason}}, errors)`. A cartridge requires,
    as parents:

    1. every other cartridge that owns a module imported by one of its
       modules (module ownership as in Leg A);
    2. its immediate enclosing cartridge (the longest strictly containing
       namespace prefix), which the lock validator requires as an ancestor;
    3. every cross-domain parent of a candidate cartridge nested directly
       inside it. The lock validator lets a nested candidate cartridge take a
       parent outside its enclosing cartridge's namespace only if that parent
       is already an ancestor of the enclosing cartridge, so such an edge is
       lifted onto the enclosing cartridge (repeatedly, until nothing
       changes). This over-approximates the enclosing cartridge's
       dependencies, which can only add features to derived observations and
       never lets a candidate dependency go unrecorded.

    Assumes Leg A passed, so every module has an owning cartridge.
    """
    errors: list[str] = []
    carts = data["cartridges"]
    by_id: dict[str, dict[str, Any]] = {c["id"]: c for c in carts}
    id_by_prefix = {c["namespace_prefix"]: c["id"] for c in carts}
    root_id = id_by_prefix[ROOT_MODULE]

    modules: dict[str, Path] = {}
    for lean_root in TRUSTED_LEAN_ROOTS:
        files, walk_errors = _walk_lean_files(repo_root, lean_root)
        errors.extend(walk_errors)
        for rel in files:
            modules[".".join(rel.relative_to(lean_root).with_suffix("").parts)] = rel

    def owner_id(module: str) -> str:
        if module == ROOT_MODULE:
            return root_id
        prefix = _owning_cartridge(module, id_by_prefix)
        assert prefix is not None, module
        return id_by_prefix[prefix]

    required: dict[str, dict[str, str]] = {cid: {} for cid in by_id}
    for module in sorted(modules):
        rel = modules[module]
        try:
            text = _read_utf8_exact(repo_root / rel)
        except (OSError, UnicodeDecodeError) as exc:
            errors.append(f"{rel}: cannot read as UTF-8: {exc}")
            continue
        imports, err = parse_lean_imports(text)
        if err is not None:
            errors.append(f"{rel}: cannot read Lean imports: {err}")
            continue
        assert imports is not None
        src = owner_id(module)
        for target in imports:
            if target != ROOT_MODULE and not target.startswith(ROOT_MODULE + "."):
                continue
            if target not in modules:
                errors.append(
                    f"{rel}: imports `{target}`, which is not a module under "
                    + " or ".join(str(r) for r in TRUSTED_LEAN_ROOTS)
                )
                continue
            dst = owner_id(target)
            if dst != src:
                required[src].setdefault(dst, f"`{module}` imports `{target}`")

    for cid in sorted(by_id):
        enc = _enclosing_cartridge(cid, by_id)
        if enc is not None:
            required[cid].setdefault(enc, "it is the enclosing cartridge")

    changed = True
    while changed:
        changed = False
        edges = {cid: set(parents) for cid, parents in required.items()}
        for cid in sorted(by_id):
            enc = _enclosing_cartridge(cid, by_id)
            if enc is None or by_id[cid]["stability"] == "vetted":
                continue
            enc_prefix = by_id[enc]["namespace_prefix"]
            enc_anc = _ancestor_closure(edges, enc)
            for parent in sorted(required[cid]):
                if parent == enc or parent in enc_anc or parent in required[enc]:
                    continue
                if _prefix_contains(enc_prefix, by_id[parent]["namespace_prefix"]):
                    continue
                required[enc][parent] = (
                    f"nested cartridge `{cid}` depends on it, and the lock validator "
                    f"only allows that through `{enc}`"
                )
                changed = True
    return required, errors


def check_parent_parity(repo_root: Path, data: dict[str, Any]) -> list[str]:
    """Leg C: each cartridge's `parents` equals its derived required parents."""
    required, errors = derive_required_parents(repo_root, data)
    if errors:
        return errors
    for cart in data["cartridges"]:
        cid = cart["id"]
        declared = set(cart["parents"])
        for parent, reason in sorted(required[cid].items()):
            if parent not in declared:
                errors.append(
                    f"cartridge `{cid}`: missing_parent `{parent}` ({reason})"
                )
        for parent in sorted(declared - set(required[cid])):
            errors.append(
                f"cartridge `{cid}`: unjustified_parent `{parent}` (no import, "
                "enclosing namespace, or nested cartridge requires it)"
            )
    return errors


_UNSUPPORTED_CODEOWNERS_CHARS = frozenset("\\[]?!")


def _codeowners_pattern_regex(pattern: str) -> re.Pattern[str] | None:
    """Compile a CODEOWNERS path pattern into a conservative regex.

    The regex matches a subset of the paths that GitHub matches: a pattern
    ending in `/` or `/**` matches everything below that directory, and any
    other pattern matches only whole paths (an unanchored pattern without a
    slash matches a path's final components at any depth). `*` never crosses
    `/`, and `**` is supported only as a whole path segment. Matching less
    than GitHub can only make Leg B report a `vetted` file as unowned, never
    the reverse, because `parse_codeowners` rejects rules without owners.
    Returns `None` for patterns whose GitHub meaning this does not model
    (empty, `.`, or `..` segments, repeated slashes, or `**` inside a
    segment), so the caller can fail closed.
    """
    body = pattern
    lead_slash = body.startswith("/")
    if lead_slash:
        body = body[1:]
    descendants = body.endswith("/")
    if descendants:
        body = body[:-1]
    anchored = lead_slash or "/" in body
    segments = body.split("/")
    if any(seg in ("", ".", "..") for seg in segments):
        return None
    if any("**" in seg and seg != "**" for seg in segments):
        return None
    if segments[-1] == "**":
        # `x/**/` (descendant directories only) is not modeled.
        if descendants or len(segments) == 1:
            return None
        segments, descendants = segments[:-1], True
    out: list[str] = []
    for idx, seg in enumerate(segments):
        if seg == "**":
            out.append("(?:[^/]+/)*")
            continue
        out.append("".join("[^/]*" if c == "*" else re.escape(c) for c in seg))
        if idx != len(segments) - 1:
            out.append("/")
    core = "".join(out)
    prefix = "" if anchored else "(?:[^/]+/)*"
    suffix = "/.+" if descendants else ""
    return re.compile(f"{prefix}{core}{suffix}")


# GitHub CODEOWNERS owners: `@user`, `@org/team`, or an email address.
_GITHUB_LOGIN = r"[A-Za-z0-9](?:[A-Za-z0-9]|-(?=[A-Za-z0-9])){0,38}"
_CODEOWNERS_OWNER_RE = re.compile(
    rf"@{_GITHUB_LOGIN}"
    rf"|@{_GITHUB_LOGIN}/[A-Za-z0-9][A-Za-z0-9_.-]*"
    # `#` is left out of the email local-part, as it is from `@` owners, so a
    # token containing a comment marker is never read as an owner.
    r"|[A-Za-z0-9.!$%&'*+/=?^_`{|}~-]+@[A-Za-z0-9](?:[A-Za-z0-9-]*[A-Za-z0-9])?"
    r"(?:\.[A-Za-z0-9](?:[A-Za-z0-9-]*[A-Za-z0-9])?)+"
)


def parse_codeowners(text: str) -> tuple[list[tuple[re.Pattern[str], str]], list[str]]:
    """Parse CODEOWNERS into `(regex, pattern)` rules (in file order).

    Fails closed (returns errors) on syntax this check does not model:
    backslashes, character classes, `?`, negation, irregular segments, rules
    with no owners, owners that are not `@user`, `@org/team`, or an email
    address, indented rules, and any whitespace or control character other
    than spaces and tabs between fields. Lines end only at `\\n` (with an
    optional preceding `\\r`); a bare `\\r` elsewhere is rejected rather than
    treated as a line break. Whether an owner exists or has write access is
    not checked here.
    """
    rules: list[tuple[re.Pattern[str], str]] = []
    errors: list[str] = []
    for lineno, raw in enumerate(text.split("\n"), start=1):
        line = raw[:-1] if raw.endswith("\r") else raw
        where = f"{CODEOWNERS_REL}:{lineno}"
        if any(
            ch not in " \t" and (ch.isspace() or not ch.isprintable()) for ch in line
        ):
            errors.append(
                f"{where}: unsupported whitespace or control character "
                "(only spaces and tabs may separate fields)"
            )
            continue
        stripped = line.strip(" \t")
        if not stripped or stripped.startswith("#"):
            continue
        if stripped != line.rstrip(" \t"):
            errors.append(f"{where}: indented rules are not supported")
            continue
        tokens = re.split(r"[ \t]+", stripped)
        pattern, owners = tokens[0], []
        bad_owner = None
        for tok in tokens[1:]:
            if tok.startswith("#"):
                break
            if not _CODEOWNERS_OWNER_RE.fullmatch(tok):
                bad_owner = tok
                break
            owners.append(tok)
        if bad_owner is not None:
            errors.append(
                f"{where}: invalid owner `{bad_owner}` (expected `@user`, "
                "`@org/team`, or an email address)"
            )
            continue
        regex = (
            None
            if _UNSUPPORTED_CODEOWNERS_CHARS & set(pattern)
            else _codeowners_pattern_regex(pattern)
        )
        if regex is None:
            errors.append(
                f"{CODEOWNERS_REL}:{lineno}: unsupported pattern syntax in `{pattern}`"
            )
            continue
        if not owners:
            errors.append(
                f"{CODEOWNERS_REL}:{lineno}: rule `{pattern}` has no owners "
                "(ownership-stripping rules are not supported)"
            )
            continue
        rules.append((regex, pattern))
    return rules, errors


def codeowners_owned(rules: list[tuple[re.Pattern[str], str]], rel: str) -> bool:
    """True when some (owner-bearing) rule matches repo-relative `rel`."""
    return any(regex.fullmatch(rel) for regex, _ in rules)


def check_vetted_ownership(repo_root: Path) -> list[str]:
    """Leg B: every `vetted` `.lean` file under `trusted/` must be owned."""
    vetted: list[Path] = []
    files, errors = _walk_lean_files(repo_root, Path("trusted"))
    for rel in files:
        tiers, err = _read_lean_tiers(repo_root, rel)
        if err is not None:
            errors.append(err)
        elif tiers is not None and "vetted" in tiers:
            vetted.append(rel)
    if errors or not vetted:
        return errors
    dir_err = _require_real_dir(repo_root, CODEOWNERS_REL.parent)
    if dir_err is not None:
        return [dir_err]
    co_path = repo_root / CODEOWNERS_REL
    if co_path.is_symlink() or not co_path.is_file():
        return [f"{CODEOWNERS_REL}: required to check `vetted` ownership but missing"]
    try:
        rules, co_errors = parse_codeowners(_read_utf8_exact(co_path))
    except (OSError, UnicodeDecodeError) as exc:
        return [f"{CODEOWNERS_REL}: cannot read as UTF-8: {exc}"]
    if co_errors:
        return co_errors
    for rel in vetted:
        if not codeowners_owned(rules, rel.as_posix()):
            errors.append(
                f"{rel}: declares `vetted` but no {CODEOWNERS_REL} rule owns it "
                "(vetted Lean files require code-owner review)"
            )
    return errors


def check_tree(repo_root: Path, lock_path: Path) -> list[str]:
    """Run Legs A, B, and C for the checkout at `repo_root`."""
    data = _load_json_no_duplicate_keys(lock_path.read_text(encoding="utf-8"))
    lock_errors = validate_cartridges_lock(data)
    if lock_errors:
        return lock_errors
    tier_errors = check_tier_parity(repo_root, data)
    # Leg C assigns modules to cartridges, which needs Leg A to pass first.
    parent_errors = [] if tier_errors else check_parent_parity(repo_root, data)
    return tier_errors + check_vetted_ownership(repo_root) + parent_errors


def _print_required_parents(repo_root: Path, lock: Path) -> int:
    try:
        data = _load_json_no_duplicate_keys(lock.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        print(f"cartridges-lock: {lock}: cannot read lock: {exc}", file=sys.stderr)
        return 1
    errors = validate_cartridges_lock(data) or check_tier_parity(repo_root, data)
    required: dict[str, dict[str, str]] = {}
    if not errors:
        required, errors = derive_required_parents(repo_root, data)
    if errors:
        for err in errors:
            print(f"cartridges-lock: {err}", file=sys.stderr)
        return 1
    out = {cid: sorted(parents) for cid, parents in required.items()}
    print(json.dumps(out, indent=2))
    return 0


def main(argv: Iterable[str] | None = None) -> int:
    default_root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--lock",
        type=Path,
        default=None,
        help="path to cartridges.lock.json (default: the lock in the repository root)",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=None,
        help=(
            "check Lean tier and CODEOWNERS parity for this checkout "
            "(default: this repository, when --lock is its own lock)"
        ),
    )
    parser.add_argument(
        "--require-exists",
        action="store_true",
        help="fail if the lock file does not exist",
    )
    parser.add_argument(
        "--print-required-parents",
        action="store_true",
        help=(
            "print each cartridge's `parents` as derived from the Lean sources "
            "(as JSON) instead of checking the lock"
        ),
    )
    args = parser.parse_args(list(argv) if argv is not None else None)
    base_root = args.repo_root if args.repo_root is not None else default_root
    lock = args.lock if args.lock is not None else base_root / LOCK_REL
    if args.print_required_parents:
        return _print_required_parents(base_root, lock)
    root = _infer_repo_root(lock, base_root)
    # Checking a checkout's sources needs its lock, so `--repo-root` implies
    # `--require-exists`.
    require_exists = args.require_exists or args.repo_root is not None
    errors = check_file(lock, require_exists=require_exists, repo_root=root)
    tree_root: Path | None = None
    if not errors and lock.exists():
        if args.repo_root is not None:
            tree_root = args.repo_root
        else:
            try:
                if lock.resolve() == (default_root / LOCK_REL).resolve():
                    tree_root = default_root
            except (OSError, RuntimeError) as exc:
                errors = [f"{lock}: cannot resolve path: {exc}"]
    if tree_root is not None:
        errors = check_tree(tree_root, lock)
    if errors:
        for err in errors:
            print(f"cartridges-lock: {err}", file=sys.stderr)
        return 1
    print("cartridges-lock: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
