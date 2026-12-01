#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Static hygiene checks for public Anneal documentation and site templates.

Checks:
1. Relative Markdown file links and same-file `#heading` anchors across
   `README.md`, `AGENTS.md`, `docs/**`, and `skills/**`.
2. Post-spinout stale `google/zerocopy` operational references and context-aware
   `cd anneal` invocations across `docs/**`, `skills/**`, `site/**`, and
   `AGENTS.md`.
3. Public-sink internal-identifier firewall across `README.md`, `AGENTS.md`,
   `docs/**`, `skills/**`, and `site/**` (also reused by
   `ci/build_site_agent_bundle.py` to sanitize `recent-changes.{json,md}`).
4. Positioning lexicon checks across `README.md`, `docs/**`, `skills/**`, and
   `site/**` (allowing backticked code identifier `` `DisclosedGap` `` inside
   technical architecture/trust documents).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import sys

SCAN_ROOTS = ("README.md", "AGENTS.md", "docs", "skills", "site")
SCAN_EXTS = frozenset({".md", ".html", ".toml", ".json", ".txt"})

STALE_PATTERNS = (
    re.compile(
        r"github\.com/google/zerocopy/(?:blob|tree)/main/"
        r"(?!skills/|ci/README\.md|AGENTS\.md)"
    ),
    re.compile(r"google\.github\.io/zerocopy/anneal"),
    re.compile(r"""github\.repository\s*==\s*['"]google/zerocopy['"]"""),
    re.compile(r"trusted publisher for `?google/zerocopy`?"),
    re.compile(r"(?i)\bzerocopy (?:source )?checkout\b"),
    re.compile(r'"repo_url":\s*"https://github\.com/google/zerocopy"'),
    re.compile(r"github\.com/google/zerocopy/commit/<sha>"),
    re.compile(r"Only trusted runs on `?google/zerocopy`?"),
    re.compile(r"the run belongs to `?google/zerocopy`?"),
)
CD_SUBSHELL_RE = re.compile(r"\(\s*cd\s+anneal\b")
CD_STANDALONE_RE = re.compile(r"(?<![A-Za-z0-9_/-])cd\s+anneal\b")
CLONE_ANNEAL_RE = re.compile(
    r"(?:git\s+clone|gh\s+repo\s+clone)\s+\S*google/anneal\b"
)
STALE_ALLOWLIST = (
    re.compile(r"github\.com/google/zerocopy/tree/[0-9a-f]{40}/"),
    re.compile(r"google/zerocopy@[0-9a-f]{7,40}"),
    re.compile(
        r"github\.com/google/zerocopy/(?:blob|tree)/main/"
        r"(?:skills/|ci/README\.md|AGENTS\.md)"
    ),
    re.compile(r"google/zerocopy/issues/\d+"),
)

# Public-sink firewall patterns preventing private hostnames, local machine
# paths, and private shortlinks from entering public documentation.
INTERNAL_LEAK_PATTERNS = (
    re.compile(r"\.internal\b"),
    re.compile(r"\.corp(?:\.[a-z]+)?\b"),
    re.compile(r"/Users/[A-Za-z0-9_.-]+/"),
    re.compile(r"/home/[A-Za-z0-9_.-]+/"),
    re.compile(r"(?<![A-Za-z0-9_./:-])go/[a-z0-9_-]+"),
    re.compile(r"\b(?:b|cl|xid)/\d+"),
)

LEXICON_PATTERNS = (
    ("Ring-0", re.compile(r"\bRing-0\b")),
    ("DisclosedGap", re.compile(r"\bDisclosedGap\b")),
    ("INT-v2", re.compile(r"\bINT-v2\b")),
    (
        "extension of the Rust type system",
        re.compile(r"extension of the Rust type system", re.I),
    ),
    ("will not compile", re.compile(r"\bwill not compile\b", re.I)),
    (
        "independent authorities we did not write",
        re.compile(r"independent authorities we did not write", re.I),
    ),
    (
        "unqualified never read Proof/",
        re.compile(r"\bnever read `?(?:Proof|proof)/`?", re.I),
    ),
)
LEXICON_TECH_FILES = frozenset({"docs/architecture.md", "docs/trust-model.md"})
LEXICON_TECH_DIRS = ("docs/trust/", "docs/architecture/")

FENCE_RE = re.compile(r"^([ \t]*)(`{3,}|~{3,})(.*)$")
HEADING_RE = re.compile(r"^(#{1,6})\s+(.+?)\s*#*\s*$")
MD_LINK_RE = re.compile(r"(?<!!)\[[^\]]+\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
URL_SCHEME_RE = re.compile(r"^[A-Za-z][A-Za-z0-9+.-]*:")
INLINE_CODE_RE = re.compile(r"`[^`]*`")


@dataclass(frozen=True)
class HygieneFinding:
    check: str
    path: str
    line: int
    message: str

    def render(self) -> str:
        return f"[{self.check}] {self.path}:{self.line}: {self.message}"


def contains_internal_leak(text: str) -> str | None:
    """Return the first matching firewall pattern if `text` leaks corp data."""
    for pat in INTERNAL_LEAK_PATTERNS:
        if pat.search(text):
            return pat.pattern
    return None


def github_slug(heading: str) -> str:
    """Approximate GitHub Flavored Markdown heading anchor slug."""
    cleaned = re.sub(r"`([^`]*)`", r"\1", heading)
    cleaned = re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", cleaned)
    cleaned = re.sub(r"<[^>]+>", "", cleaned)
    cleaned = cleaned.strip().lower()
    out: list[str] = []
    for ch in cleaned:
        if ch.isalnum() or ch in (" ", "-", "_"):
            out.append("-" if ch == " " else ch)
    return "".join(out)


def _iter_unquoted_lines(lines: list[str]):
    """Yield `(lineno, line)` outside fenced code blocks."""
    fence_char = ""
    fence_len = 0
    for lineno, line in enumerate(lines, 1):
        match = FENCE_RE.match(line)
        if match and not (
            match.group(2)[0] == "`" and "`" in match.group(3)
        ):
            marker = match.group(2)
            if not fence_char:
                fence_char = marker[0]
                fence_len = len(marker)
                continue
            if marker[0] == fence_char and len(marker) >= fence_len:
                fence_char = ""
                fence_len = 0
                continue
        if not fence_char:
            yield lineno, line


def collect_headings(lines: list[str]) -> set[str]:
    """Collect GitHub-style `#anchor` slugs (including `-1`, `-2` suffixes)."""
    counts: dict[str, int] = {}
    anchors: set[str] = set()
    for _, line in _iter_unquoted_lines(lines):
        match = HEADING_RE.match(line)
        if not match:
            continue
        base = github_slug(match.group(2))
        if not base:
            continue
        seen = counts.get(base, 0)
        counts[base] = seen + 1
        anchors.add(base if seen == 0 else f"{base}-{seen}")
    return anchors


def scan_links(root: Path, rel: str, text: str) -> list[HygieneFinding]:
    """Check relative file links and same-file `#heading` anchors."""
    findings: list[HygieneFinding] = []
    lines = text.splitlines()
    local_anchors = collect_headings(lines)
    file_dir = (root / rel).parent
    root_resolved = root.resolve()

    for lineno, line in _iter_unquoted_lines(lines):
        scrubbed = INLINE_CODE_RE.sub("", line)
        for match in MD_LINK_RE.finditer(scrubbed):
            target = match.group(1)
            if target.startswith("<") and target.endswith(">"):
                target = target[1:-1]
            if not target or URL_SCHEME_RE.match(target):
                continue
            if target.startswith("#"):
                anchor = target[1:]
                if anchor and anchor not in local_anchors:
                    findings.append(
                        HygieneFinding(
                            "broken-anchor",
                            rel,
                            lineno,
                            f"missing same-file heading anchor `{target}`",
                        )
                    )
                continue
            path_part = target.split("#", 1)[0].split("?", 1)[0]
            if not path_part:
                continue
            resolved = (file_dir / path_part).resolve()
            if not (
                resolved == root_resolved
                or str(resolved).startswith(str(root_resolved) + "/")
            ):
                findings.append(
                    HygieneFinding(
                        "broken-link",
                        rel,
                        lineno,
                        f"relative link `{target}` escapes repository root",
                    )
                )
            elif not resolved.exists():
                findings.append(
                    HygieneFinding(
                        "broken-link",
                        rel,
                        lineno,
                        f"relative link target `{target}` does not exist",
                    )
                )
    return findings


def scan_text(
    rel: str, text: str, *, check_links: bool = False, root: Path | None = None
) -> list[HygieneFinding]:
    """Scan a single file's text for stale refs, internal leaks, and lexicon."""
    findings: list[HygieneFinding] = []
    lines = text.splitlines()
    stale_scope = (
        rel.startswith(("docs/", "skills/", "site/")) or rel == "AGENTS.md"
    )
    lex_scope = rel == "README.md" or rel.startswith(
        ("docs/", "skills/", "site/")
    )
    firewall_scope = lex_scope or rel == "AGENTS.md"

    for lineno, line in enumerate(lines, 1):
        if stale_scope:
            for pat in STALE_PATTERNS:
                for match in pat.finditer(line):
                    window = line[
                        max(0, match.start() - 80): match.end() + 80
                    ]
                    if not any(a.search(window) for a in STALE_ALLOWLIST):
                        findings.append(
                            HygieneFinding(
                                "stale-ref",
                                rel,
                                lineno,
                                f"stale reference matched `{pat.pattern}`",
                            )
                        )
            if CD_SUBSHELL_RE.search(line):
                findings.append(
                    HygieneFinding(
                        "stale-cd",
                        rel,
                        lineno,
                        "obsolete subshell `(cd anneal ...)` invocation",
                    )
                )
            elif CD_STANDALONE_RE.search(line):
                ctx = "\n".join(lines[max(0, lineno - 4): lineno])
                if not CLONE_ANNEAL_RE.search(ctx):
                    findings.append(
                        HygieneFinding(
                            "stale-cd",
                            rel,
                            lineno,
                            "standalone `cd anneal` without preceding "
                            "`git clone` or `gh repo clone` of google/anneal",
                        )
                    )
        if firewall_scope:
            for pat in INTERNAL_LEAK_PATTERNS:
                if pat.search(line):
                    findings.append(
                        HygieneFinding(
                            "internal-leak",
                            rel,
                            lineno,
                            f"disallowed internal identifier matched "
                            f"`{pat.pattern}`",
                        )
                    )
        if lex_scope:
            for label, pat in LEXICON_PATTERNS:
                for match in pat.finditer(line):
                    if label == "DisclosedGap":
                        backticked = (
                            match.start() > 0
                            and line[match.start() - 1] == "`"
                            and match.end() < len(line)
                            and line[match.end()] == "`"
                        )
                        in_tech = rel in LEXICON_TECH_FILES or rel.startswith(
                            LEXICON_TECH_DIRS
                        )
                        if backticked and in_tech:
                            continue
                    if label == "unqualified never read Proof/":
                        low = line.lower()
                        if (
                            "stage-1" in low
                            or "stage 1" in low
                            or "target" in low
                            or "rather than" in low
                            or "not an unqualified" in low
                        ):
                            continue
                    findings.append(
                        HygieneFinding(
                            "lexicon",
                            rel,
                            lineno,
                            f"disallowed positioning phrase `{label}`",
                        )
                    )

    if check_links and root is not None and rel.endswith(".md"):
        findings.extend(scan_links(root, rel, text))
    return findings


def iter_doc_files(root: Path):
    """Yield all in-scope documentation and site source files."""
    for entry in SCAN_ROOTS:
        path = root / entry
        if path.is_file():
            yield path
        elif path.is_dir():
            for child in sorted(path.rglob("*")):
                if child.is_file() and child.suffix in SCAN_EXTS:
                    yield child


def scan_repo(root: Path) -> list[HygieneFinding]:
    """Run all documentation hygiene checks across `root`."""
    findings: list[HygieneFinding] = []
    for path in iter_doc_files(root):
        rel = path.relative_to(root).as_posix()
        text = path.read_text(encoding="utf-8", errors="replace")
        check_links = rel in ("README.md", "AGENTS.md") or rel.startswith(
            ("docs/", "skills/")
        )
        findings.extend(scan_text(rel, text, check_links=check_links, root=root))
    return findings


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Check public docs for link, spinout, privacy, and tone hygiene."
    )
    parser.add_argument(
        "--repo-root",
        default=".",
        help="repository root directory (default: .)",
    )
    args = parser.parse_args(argv)
    findings = scan_repo(Path(args.repo_root).resolve())
    if findings:
        for f in findings:
            print(f.render(), file=sys.stderr)
        print(
            f"check_docs_hygiene: {len(findings)} finding(s)",
            file=sys.stderr,
        )
        return 1
    print("check_docs_hygiene: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
