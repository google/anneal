#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Extract public capabilities and sync checked-in agent documentation.

Reads only the checked-out working tree (never `.git` and never compiles Rust
or Lean) and keeps these low-churn public artifacts synchronized with source
truth:

- `docs/generated/capabilities.json` (count-free, deterministic JSON)
- `site/static/llms.txt` (absolute-URL navigation index, zero volatile counts)
- Directive-managed blocks (`<!-- anneal-facts: <id>:begin/end -->`) in
  `docs/alpha.md` and `docs/guide/faq.md`

Also verifies that `site/static/llms.txt` exists and matches the `<head>`
`<link rel="alternate">` tag in `site/templates/index.html`. Human-gated front
doors (`README.md`, `docs/how-anneal-earns-trust.md`) and `skills/` are never
rewritten by this script.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
import tomllib
from typing import Any

# Human-gated front-door documents that automated sync must never modify.
FORBIDDEN_SYNC_TARGETS = frozenset({
    "README.md",
    "docs/how-anneal-earns-trust.md",
})

# Adopter docs permitted to host directive-managed `anneal-facts` blocks.
MANAGED_MARKDOWN_FILES = (
    "docs/alpha.md",
    "docs/guide/faq.md",
)

ARCH_OS_TRIPLE = {
    ("x86_64", "linux"): "x86_64-unknown-linux-gnu",
    ("aarch64", "linux"): "aarch64-unknown-linux-gnu",
    ("x86_64", "macos"): "x86_64-apple-darwin",
    ("aarch64", "macos"): "aarch64-apple-darwin",
}

LEAN_TOP_LEVEL_RE = re.compile(
    r"^(inductive|structure|def|theorem|abbrev|instance|namespace|end|"
    r"section|open|@\[|private|noncomputable|mutual|class)\b"
)
LEAN_CTOR_LINE_RE = re.compile(
    r"^\s+\|\s*([a-z_][A-Za-z0-9_']*)(?:\s+\(.*\))*\s*$"
)
LEAN_DERIVING_RE = re.compile(r"^\s+deriving\b")
LEAN_CONTINUATION_RE = re.compile(r"^\s{4,}\(.*\)\s*$")
LEAN_CTOR_CROSS_RE = re.compile(r"^\s+\|\s*([a-z_][A-Za-z0-9_']*)", re.M)
INDEX_ALTERNATE_RE = re.compile(
    r"""<link\b[^>]*\brel=["']alternate["'][^>]*\btype=["']text/plain["']"""
    r"""[^>]*\bhref=["']\{\{\s*get_url\(path=['"]llms\.txt['"]\)\s*\}\}["']""",
    re.S,
)
MANAGED_BLOCK_RE = re.compile(
    r"(<!-- anneal-facts: ([a-z0-9_]+):begin -->\n)"
    r"(.*?)"
    r"(<!-- anneal-facts: \2:end -->)",
    re.S,
)


class SyncError(RuntimeError):
    """Fail-closed extraction or synchronization error."""


def strip_lean_comments(src: str) -> str:
    """Strip nested `/- ... -/` block comments and `--` line comments."""
    out: list[str] = []
    i = 0
    depth = 0
    n = len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth:
            out.append("\n" if src[i] == "\n" else "")
            i += 1
            continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        out.append(src[i])
        i += 1
    if depth != 0:
        raise SyncError("unterminated Lean block comment in Terminators.lean")
    return "".join(out)


def extract_lean_inductive_ctors(src: str, inductive_name: str) -> list[str]:
    """Strictly parse constructors of a Lean `inductive` block, failing closed."""
    stripped = strip_lean_comments(src)
    lines = stripped.splitlines()
    header_re = re.compile(
        rf"^inductive {re.escape(inductive_name)} where\s*$"
    )
    start = next(
        (idx for idx, line in enumerate(lines) if header_re.match(line)),
        None,
    )
    if start is None:
        raise SyncError(f"Lean inductive `{inductive_name}` not found")

    names: list[str] = []
    idx = start + 1
    while idx < len(lines):
        line = lines[idx]
        if not line.strip():
            idx += 1
            continue
        if LEAN_TOP_LEVEL_RE.match(line):
            break
        match = LEAN_CTOR_LINE_RE.match(line)
        if match:
            names.append(match.group(1))
        elif LEAN_DERIVING_RE.match(line):
            idx += 1
            break
        elif LEAN_CONTINUATION_RE.match(line):
            pass
        else:
            raise SyncError(
                f"unexpected line {idx + 1} in Lean inductive "
                f"`{inductive_name}`: {line!r}"
            )
        idx += 1

    if not names:
        raise SyncError(
            f"Lean inductive `{inductive_name}` yielded zero constructors"
        )
    block = "\n".join(lines[start + 1:idx])
    cross = LEAN_CTOR_CROSS_RE.findall(block)
    if cross != names:
        raise SyncError(
            f"constructor cross-check mismatch for `{inductive_name}`: "
            f"parsed={len(names)}, regex={len(cross)}"
        )
    return sorted(names)


def extract_rust_str_array(src: str, const_name: str) -> list[str]:
    """Extract string literals from a `const NAME: &[&str] = &[...];` slice."""
    match = re.search(
        rf"const {re.escape(const_name)}\s*:\s*&\[&str\]\s*=\s*&\[(.*?)\];",
        src,
        re.S,
    )
    if not match:
        raise SyncError(f"Rust constant `{const_name}` not found")
    values = re.findall(r'"([^"]*)"', match.group(1))
    if not values:
        raise SyncError(f"Rust constant `{const_name}` is empty")
    return sorted(values)


def extract_rust_u64(src: str, const_name: str) -> int:
    """Extract an integer literal from `const NAME: u64 = N;`."""
    match = re.search(
        rf"const {re.escape(const_name)}\s*:\s*u64\s*=\s*(\d+);",
        src,
    )
    if not match:
        raise SyncError(f"Rust constant `{const_name}` not found")
    return int(match.group(1))


def extract_root_manifest_entries(src: str) -> list[str]:
    """Extract tracked filenames from `trusted/root-manifest.sha256`."""
    entries: list[str] = []
    for raw in src.splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) != 2 or not re.fullmatch(r"[0-9a-f]{64}", parts[0]):
            raise SyncError(f"malformed root-manifest line: {raw!r}")
        entries.append(parts[1])
    if not entries:
        raise SyncError("trusted/root-manifest.sha256 contains no entries")
    return sorted(entries)


def extract_ci_sandbox_targets(
    root: Path, checks_toml: dict[str, Any]
) -> list[str]:
    """Read `site/platform_support.toml` and cross-check `ci/checks.toml`."""
    support_path = root / "site/platform_support.toml"
    if not support_path.is_file():
        raise SyncError(f"missing {support_path}")
    support = tomllib.loads(support_path.read_text(encoding="utf-8"))
    live_check_ids = {c["id"] for c in checks_toml.get("checks", [])}
    targets: list[str] = []
    entries = support.get("ci_sandbox_tested", [])
    if not entries:
        raise SyncError("site/platform_support.toml has no ci_sandbox_tested")
    for entry in entries:
        target = entry.get("target")
        check_ids = entry.get("check_ids", [])
        if not target or not check_ids:
            raise SyncError(
                f"invalid ci_sandbox_tested entry in platform_support.toml: "
                f"{entry!r}"
            )
        missing = [cid for cid in check_ids if cid not in live_check_ids]
        if missing:
            raise SyncError(
                f"site/platform_support.toml references unknown ci/checks.toml "
                f"check IDs for {target}: {missing}"
            )
        targets.append(target)
    return sorted(set(targets))


def extract_capabilities(root: Path) -> dict[str, Any]:
    """Extract count-free `capabilities.json` (v1) from authoritative files."""
    terminators = (
        root / "trusted/lean/Trusted/MirAst/Terminators.lean"
    ).read_text(encoding="utf-8")
    schema_rs = (
        root / "trusted/cargo-anneal/src/core/inspect/schema.rs"
    ).read_text(encoding="utf-8")
    rust_pins = tomllib.loads(
        (root / "ci/pins/rust-toolchains.toml").read_text(encoding="utf-8")
    )
    dogfood_pin = json.loads(
        (root / "ci/pins/zerocopy-dogfood.json").read_text(encoding="utf-8")
    )
    lean_toolchain = (
        root / "trusted/lean/lean-toolchain"
    ).read_text(encoding="utf-8").strip()
    foundation_lock = json.loads(
        (root / "trusted/lean/foundation-lock.json").read_text(encoding="utf-8")
    )
    cargo_toml = tomllib.loads(
        (root / "trusted/cargo-anneal/Cargo.toml").read_text(encoding="utf-8")
    )
    checks_toml = tomllib.loads(
        (root / "ci/checks.toml").read_text(encoding="utf-8")
    )
    bundle_manifest = json.loads(
        (root / "theory/bundle-manifest.json").read_text(encoding="utf-8")
    )
    root_manifest = (
        root / "trusted/root-manifest.sha256"
    ).read_text(encoding="utf-8")
    miri_pin = json.loads(
        (root / "vendor/lean-miri/UPSTREAM_PIN.json").read_text(
            encoding="utf-8"
        )
    )
    minirust_pin = json.loads(
        (root / "vendor/minirust/UPSTREAM_PIN.json").read_text(encoding="utf-8")
    )

    if "experimental != !list.is_empty()" not in schema_rs:
        raise SyncError(
            "expected `experimental != !list.is_empty()` invariant in schema.rs"
        )

    bundled_modules: list[str] = []
    for entry in bundle_manifest.get("modules", []):
        path = entry["path"]
        if not path.startswith("theory/Anneal/") or not path.endswith(".lean"):
            raise SyncError(f"unexpected bundle-manifest path: {path!r}")
        mod = (
            "Anneal."
            + path.removeprefix("theory/Anneal/")
            .removesuffix(".lean")
            .replace("/", ".")
        )
        bundled_modules.append(mod)
    bundled_modules.sort()

    lean_dists: list[str] = []
    for dist_key in foundation_lock.get("distributions", {}):
        match = re.search(r"version [^,]+, ([^,]+),", dist_key)
        if not match:
            raise SyncError(
                f"could not parse target triple from foundation-lock key: "
                f"{dist_key!r}"
            )
        lean_dists.append(match.group(1))
    lean_dists.sort()

    exocrate_entries = (
        cargo_toml.get("package", {})
        .get("metadata", {})
        .get("exocrate", [])
    )
    omnibus_platforms = sorted(
        ARCH_OS_TRIPLE.get(
            (e["arch"], e["os"]), f"{e['arch']}-{e['os']}"
        )
        for e in exocrate_entries
    )
    ci_sandbox_tested = extract_ci_sandbox_targets(root, checks_toml)

    foundation_init_modules = sorted(
        k for k in foundation_lock.get("graph", {}) if k.startswith("Init")
    )
    if not foundation_init_modules:
        raise SyncError("foundation-lock.json has no Init.* graph entries")

    assurance_stages = extract_rust_str_array(
        schema_rs, "ALLOWED_ASSURANCE_STAGES"
    )

    return {
        "schema_version": 1,
        "repository": checks_toml["repo"]["slug"],
        "assurance_stage": assurance_stages[0],
        "toolchains": {
            "rust_stable": rust_pins["stable"],
            "rust_nightly": rust_pins["nightly"],
            "lean_toolchain": lean_toolchain,
            "lean_miri_commit": miri_pin["commit"],
            "minirust_commit": minirust_pin["commit"],
            "zerocopy_dogfood_commit": dogfood_pin["revision"],
        },
        "platforms": {
            "published_omnibus_archive": omnibus_platforms,
            "ci_sandbox_tested": ci_sandbox_tested,
            "lean_foundation_locked": lean_dists,
        },
        "tcb_and_receipt": {
            "receipt_schema_version": extract_rust_u64(
                schema_rs, "EXPECTED_RECEIPT_SCHEMA_VERSION"
            ),
            "experimental_flag_rule": "!candidate_features.is_empty()",
            "root_manifest_entries": extract_root_manifest_entries(
                root_manifest
            ),
            "foundation_axioms": sorted(
                a[0] for a in foundation_lock.get("axioms", [])
            ),
            "foundation_init_modules": foundation_init_modules,
            "allowed_taint_atoms": extract_rust_str_array(
                schema_rs, "ALLOWED_TAINT_ATOMS"
            ),
            "allowed_sandboxes": extract_rust_str_array(
                schema_rs, "ALLOWED_SANDBOXES"
            ),
            "allowed_failure_reasons": extract_rust_str_array(
                schema_rs, "ALLOWED_FAILURE_REASONS"
            ),
            "allowed_assurance_stages": assurance_stages,
        },
        "mir_surface": {
            "core_call_ops": extract_lean_inductive_ctors(
                terminators, "CoreCallOp"
            ),
            "sysroot_num_kinds": extract_lean_inductive_ctors(
                terminators, "SysrootNumKind"
            ),
        },
        "bundled_theory": {
            "bundled_modules": bundled_modules,
        },
        "cli": {
            "$ref": "trusted/cargo-anneal/assets/cli-schema.json",
        },
    }


def render_capabilities_json(caps: dict[str, Any]) -> str:
    """Serialize count-free capabilities JSON with sorted keys."""
    for key in _iter_all_keys(caps):
        if key.endswith("_count") or key.startswith("total_"):
            raise SyncError(
                f"derived count field {key!r} is forbidden in checked-in "
                f"capabilities.json"
            )
    return json.dumps(caps, indent=2, sort_keys=True) + "\n"


def _iter_all_keys(obj: Any) -> list[str]:
    keys: list[str] = []
    if isinstance(obj, dict):
        for k, v in obj.items():
            keys.append(k)
            keys.extend(_iter_all_keys(v))
    elif isinstance(obj, list):
        for item in obj:
            keys.extend(_iter_all_keys(item))
    return keys


def render_llms_txt(
    root: Path,
    *,
    base_url_override: str | None = None,
    prefer_pages_urls: bool = False,
    pending_paths: frozenset[str] = frozenset(),
) -> str:
    """Render `llms.txt` from `site/llms_manifest.toml` with absolute URLs."""
    manifest = tomllib.loads(
        (root / "site/llms_manifest.toml").read_text(encoding="utf-8")
    )
    zola = tomllib.loads(
        (root / "site/zola.toml").read_text(encoding="utf-8")
    )
    cargo = tomllib.loads(
        (root / "trusted/cargo-anneal/Cargo.toml").read_text(encoding="utf-8")
    )

    site_base = (base_url_override or zola["base_url"]).rstrip("/")
    repo_base = manifest["repository_blob_base"].rstrip("/")
    crate_version = cargo["package"]["version"]

    lines: list[str] = [
        f"# {manifest['title']}",
        "",
        f"> {manifest['summary']}",
        "",
        f"Canonical site: {site_base}/",
        f"Source repository: https://github.com/{manifest['repository']}",
        f"Crate version (main): `{crate_version}`",
        "",
    ]

    for section in manifest.get("sections", []):
        lines.append(f"## {section['heading']}")
        lines.append("")
        if "note" in section:
            lines.append(f"> {section['note']}")
            lines.append("")
        for link in section.get("links", []):
            repo_path = link.get("repo_path")
            pages_path = link.get("pages_path")
            if (
                repo_path
                and repo_path not in pending_paths
                and not (root / repo_path).is_file()
            ):
                raise SyncError(
                    f"site/llms_manifest.toml references missing repo file: "
                    f"{repo_path}"
                )
            if prefer_pages_urls and pages_path:
                url = f"{site_base}/{pages_path.lstrip('/')}"
            elif repo_path:
                url = f"{repo_base}/{repo_path.lstrip('/')}"
            elif pages_path:
                url = f"{site_base}/{pages_path.lstrip('/')}"
            else:
                raise SyncError(
                    f"link {link.get('title')!r} needs repo_path or pages_path"
                )
            desc = link["description"]
            if (
                not prefer_pages_urls
                and repo_path
                and pages_path
            ):
                pages_url = f"{site_base}/{pages_path.lstrip('/')}"
                desc = f"{desc} (Pages endpoint: {pages_url})"
            lines.append(f"- [{link['title']}]({url}): {desc}")
        lines.append("")

    rendered = "\n".join(lines).rstrip() + "\n"
    max_bytes = manifest["budgets"]["llms_txt_max_bytes"]
    actual_bytes = len(rendered.encode("utf-8"))
    if actual_bytes > max_bytes:
        raise SyncError(
            f"llms.txt exceeds budget: {actual_bytes} B > {max_bytes} B"
        )
    return rendered


def render_managed_blocks(
    root: Path, caps: dict[str, Any]
) -> dict[str, str]:
    """Render deterministic Markdown tables for `anneal-facts` blocks."""
    cli_schema_path = root / "trusted/cargo-anneal/assets/cli-schema.json"
    if not cli_schema_path.is_file():
        raise SyncError(f"missing {cli_schema_path}")
    cli_schema = json.loads(cli_schema_path.read_text(encoding="utf-8"))

    tc = caps["toolchains"]
    plat = caps["platforms"]
    tcb = caps["tcb_and_receipt"]

    toolchains_block = "\n".join([
        "| Surface | Pinned Value |",
        "| :--- | :--- |",
        f"| **Rust stable / nightly** | `{tc['rust_stable']}` / `{tc['rust_nightly']}` |",
        f"| **Lean 4 toolchain** | `{tc['lean_toolchain']}` |",
        f"| **Published omnibus archive (`cargo anneal setup`)** | {', '.join(f'`{p}`' for p in plat['published_omnibus_archive'])} |",
        f"| **CI sandbox-tested hosts** | {', '.join(f'`{p}`' for p in plat['ci_sandbox_tested'])} |",
        f"| **Lean foundation-locked hosts** | {', '.join(f'`{p}`' for p in plat['lean_foundation_locked'])} |",
        "",
        "For the complete machine-readable capability catalog (including every",
        "modeled `CoreCallOp`, `SysrootNumKind`, pinned `Init.*` foundation",
        "module, and bundled `Anneal.*` theory module), see",
        "[`docs/generated/capabilities.json`](generated/capabilities.json).",
    ]) + "\n"

    exit_rows = [
        "| Exit Code | Meaning |",
        "| :---: | :--- |",
    ]
    for item in cli_schema.get("exit_codes", []):
        exit_rows.append(f"| `{item['code']}` | {item['meaning']} |")

    receipt_block = "\n".join([
        f"- **Receipt schema version:** `{tcb['receipt_schema_version']}`",
        "- **Assurance stages:** "
        + ", ".join(f"`{s}`" for s in tcb["allowed_assurance_stages"])
        + "\n  "
        + f"(current default: `{caps['assurance_stage']}`)",
        f"- **`experimental` boolean rule:** `{tcb['experimental_flag_rule']}`\n"
        "  (derived from active candidate features, not hardcoded to Stage 0)",
        "- **Allowed foundation axioms:** "
        + ", ".join(f"`{a}`" for a in tcb["foundation_axioms"]),
        "- **Allowed taint atoms:**\n  "
        + ", ".join(f"`{a}`" for a in tcb["allowed_taint_atoms"][:2])
        + ",\n  "
        + ", ".join(f"`{a}`" for a in tcb["allowed_taint_atoms"][2:]),
        "- **Allowed sandboxes:** "
        + ", ".join(f"`{s}`" for s in tcb["allowed_sandboxes"]),
        "- **Allowed failure reasons:**\n  "
        + ", ".join(f"`{r}`" for r in tcb["allowed_failure_reasons"]),
        "",
        *exit_rows,
    ]) + "\n"

    return {
        "toolchains_and_platforms": toolchains_block,
        "receipt_and_exit_codes": receipt_block,
    }


def apply_managed_blocks(
    rel_path: str, content: str, blocks: dict[str, str]
) -> str:
    """Replace `<!-- anneal-facts: <id>:begin/end -->` blocks in `content`."""
    if rel_path in FORBIDDEN_SYNC_TARGETS or rel_path.startswith("skills/"):
        raise SyncError(
            f"refusing to rewrite protected path {rel_path!r}"
        )

    def _replace(match: re.Match[str]) -> str:
        block_id = match.group(2)
        if block_id not in blocks:
            raise SyncError(
                f"{rel_path}: unknown anneal-facts block `{block_id}`"
            )
        return f"{match.group(1)}{blocks[block_id]}{match.group(4)}"

    return MANAGED_BLOCK_RE.sub(_replace, content)


def verify_index_alternate_link(root: Path) -> None:
    """Assert `site/static/llms.txt` exists and matches `index.html` `<head>`."""
    index_path = root / "site/templates/index.html"
    llms_path = root / "site/static/llms.txt"
    if not index_path.is_file():
        raise SyncError(f"missing {index_path}")
    html = index_path.read_text(encoding="utf-8")
    if not INDEX_ALTERNATE_RE.search(html):
        raise SyncError(
            "site/templates/index.html is missing `<link rel=\"alternate\" "
            "type=\"text/plain\" ... href=\"{{ get_url(path='llms.txt') }}\">` "
            "in <head>"
        )
    if not llms_path.is_file():
        raise SyncError(
            "site/static/llms.txt is missing while site/templates/index.html "
            "links to it"
        )


def sync(root: Path, *, write: bool) -> list[str]:
    """Run sync in write or check mode; return list of drifted paths."""
    caps = extract_capabilities(root)
    caps_json = render_capabilities_json(caps)
    llms_txt = render_llms_txt(
        root,
        pending_paths=frozenset({"docs/generated/capabilities.json"})
        if write
        else frozenset(),
    )
    blocks = render_managed_blocks(root, caps)

    planned: dict[str, str] = {
        "docs/generated/capabilities.json": caps_json,
        "site/static/llms.txt": llms_txt,
    }
    for rel_path in MANAGED_MARKDOWN_FILES:
        file_path = root / rel_path
        if file_path.is_file():
            original = file_path.read_text(encoding="utf-8")
            updated = apply_managed_blocks(rel_path, original, blocks)
            planned[rel_path] = updated

    drifted: list[str] = []
    for rel_path, expected in planned.items():
        target = root / rel_path
        current = target.read_text(encoding="utf-8") if target.is_file() else None
        if current != expected:
            drifted.append(rel_path)
            if write:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(expected, encoding="utf-8")

    verify_index_alternate_link(root)
    return drifted


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Sync or check code-derived public agent docs."
    )
    parser.add_argument(
        "--repo-root",
        default=".",
        help="repository root directory (default: .)",
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        action="store_true",
        help="fail if checked-in artifacts are out of date (default)",
    )
    mode.add_argument(
        "--write",
        action="store_true",
        help="regenerate checked-in artifacts in place",
    )
    args = parser.parse_args(argv)

    root = Path(args.repo_root).resolve()
    try:
        drifted = sync(root, write=args.write)
    except (SyncError, OSError, KeyError, ValueError) as exc:
        print(f"sync_public_docs: error: {exc}", file=sys.stderr)
        return 3

    if args.write:
        if drifted:
            print(f"sync_public_docs: updated {', '.join(drifted)}")
        else:
            print("sync_public_docs: already up to date")
        return 0

    if drifted:
        print(
            "sync_public_docs: out-of-date generated docs: "
            + ", ".join(drifted)
            + "; run `python3 -I -B ci/sync_public_docs.py --write`",
            file=sys.stderr,
        )
        return 1

    print("sync_public_docs: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
