#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Two-lane fail-closed Zone-2 public sanitizer for staged telemetry."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tomllib
from typing import Any

_CI_DIR = Path(__file__).resolve().parent
DEFAULT_POLICY_PATH = _CI_DIR / "zone2_denylist.toml"
DEFAULT_HASHED_PATH = _CI_DIR / "zone2_hashed_tokens.toml"
EXIT_SANITIZER_FAILED = 3
SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")
COMPOUND_TOKEN_RE = re.compile(r"[A-Za-z0-9]+(?:[-_][A-Za-z0-9]+)+")
NON_ALNUM_RE = re.compile(r"[^A-Za-z0-9]+")
INLINE_DATA_SCRIPT_RE = re.compile(
    r'(<script\s+id="anneal-perf-inline-data"\s+type="application/json">)'
    r"(.*?)(</script>)",
    re.DOTALL,
)
_ZONE_REQUIRED_SCHEMAS = frozenset({
    "anneal-perf-record/v2",
    "anneal-bench-suites/v1",
    "anneal-perf-manifest/v2",
    "anneal-perf-suite/v2",
    "anneal-perf-summary/v2",
    "anneal-perf-latest/v1",
    "anneal-perf-commits/v1",
})
_SAFE_DIAGNOSTIC_KEYS = frozenset({
    "schema",
    "zone",
    "commit",
    "latest_commit",
    "commits",
    "subject",
    "environment",
    "sampling",
    "metrics",
    "descriptors",
    "feed",
    "items",
    "weeks",
    "months",
    "records",
    "series",
    "summaries",
    "anomalies",
    "label",
    "unit",
})


class _DuplicateJsonKeyError(ValueError):
    """Raised when strict JSON parsing detects a duplicate object key."""


@dataclass(frozen=True)
class SanitizerPolicy:
    """Compiled two-lane Zone-2 sanitizer rules and token registry."""

    required_zone: str
    redaction_marker: str
    lane1_icase: tuple[re.Pattern[str], ...]
    lane1_exact: tuple[re.Pattern[str], ...]
    subject_exempt_re: re.Pattern[str] | None
    split_re: re.Pattern[str]
    salt: str
    hashed_tokens: frozenset[str]
    hashed_exact_tokens: frozenset[str] = frozenset()


def _reject_symlink(path: Path, label: str) -> None:
    if path.is_symlink():
        raise ValueError(f"symlink disallowed for {label}: {path}")


def _require_str_list(
    tbl: dict[str, Any], key: str, *, allow_empty_list: bool = True
) -> list[str]:
    raw = tbl.get(key, [])
    if not isinstance(raw, list):
        raise ValueError(f"{key} must be a list of non-empty strings")
    if not allow_empty_list and not raw:
        raise ValueError(f"{key} must be non-empty")
    out: list[str] = []
    for idx, item in enumerate(raw):
        if not isinstance(item, str) or not item:
            raise ValueError(f"invalid sanitizer entry in {key} at index {idx}")
        out.append(item)
    return out


def _compile_or_regex(
    patterns: list[str], *, flags: int = 0
) -> tuple[re.Pattern[str], ...]:
    out: list[re.Pattern[str]] = []
    for idx, pat in enumerate(patterns):
        if not isinstance(pat, str) or not pat:
            raise ValueError(f"invalid sanitizer regex entry at index {idx}")
        try:
            out.append(re.compile(pat, flags))
        except re.error:
            raise ValueError(
                f"invalid sanitizer regex syntax at index {idx}"
            ) from None
    return tuple(out)


def _read_pattern_lines(path: Path, label: str) -> list[str]:
    _reject_symlink(path, label)
    if not path.is_file():
        raise ValueError(f"missing {label} file: {path}")
    out: list[str] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        stripped = line.strip()
        if stripped and not stripped.startswith("#"):
            out.append(stripped)
    return out


def load_policy(
    policy_path: Path,
    hashed_path: Path,
    *,
    extra_denylist_path: Path | None = None,
    extra_subject_exemptions_path: Path | None = None,
) -> SanitizerPolicy:
    """Load and compile Zone-2 sanitizer TOML configuration fail-closed."""
    _reject_symlink(policy_path, "policy")
    _reject_symlink(hashed_path, "hashed denylist")
    if not policy_path.is_file():
        raise ValueError(f"missing policy file: {policy_path}")
    if not hashed_path.is_file():
        raise ValueError(f"missing hashed denylist file: {hashed_path}")

    pol = tomllib.loads(policy_path.read_text(encoding="utf-8"))
    if pol.get("schema") != "anneal-zone2-denylist/v1":
        raise ValueError(f"unsupported policy schema: {pol.get('schema')!r}")
    required_zone = pol.get("required_zone")
    redaction_marker = pol.get("redaction_marker")
    if (
        required_zone != "z2-public"
        or not isinstance(redaction_marker, str)
        or not redaction_marker.strip()
    ):
        raise ValueError("invalid required_zone or redaction_marker in policy")

    l1 = pol.get("lane1", {})
    l2 = pol.get("lane2", {})
    tok_cfg = pol.get("tokenizer", {})
    if (
        not isinstance(l1, dict)
        or not isinstance(l2, dict)
        or not isinstance(tok_cfg, dict)
    ):
        raise ValueError("lane1, lane2, and tokenizer must be TOML tables")

    literals = [
        re.escape(s) for s in _require_str_list(l1, "literal_substrings")
    ]
    extra_exact: list[str] = []
    if extra_denylist_path is not None:
        extra_exact = _read_pattern_lines(extra_denylist_path, "extra denylist")

    icase_list = [
        *literals,
        *_require_str_list(l1, "word_patterns"),
        *_require_str_list(l1, "domain_patterns"),
    ]
    exact_list = [
        *_require_str_list(l1, "case_sensitive_word_patterns"),
        *_require_str_list(l1, "shortlink_patterns"),
        *extra_exact,
    ]
    exempt_pats = _require_str_list(l2, "subject_exemptions")
    if extra_subject_exemptions_path is not None:
        exempt_pats.extend(
            _read_pattern_lines(
                extra_subject_exemptions_path, "extra subject exemptions"
            )
        )
    for idx, pat in enumerate(exempt_pats):
        try:
            compiled = re.compile(pat)
        except re.error:
            raise ValueError(
                f"invalid subject_exemptions regex at index {idx}"
            ) from None
        if compiled.search("") is not None:
            raise ValueError(
                f"subject_exemptions regex at index {idx} must not match empty string"
            )
    split_pats = _require_str_list(
        tok_cfg, "split_patterns", allow_empty_list=False
    )
    for idx, pat in enumerate(split_pats):
        try:
            re.compile(pat)
        except re.error:
            raise ValueError(
                f"invalid split_patterns regex at index {idx}"
            ) from None

    ht = tomllib.loads(hashed_path.read_text(encoding="utf-8"))
    if ht.get("schema") != "anneal-zone2-hashed-tokens/v1":
        raise ValueError(
            f"unsupported hashed token schema: {ht.get('schema')!r}"
        )
    salt = ht.get("salt")
    raw_hashes = ht.get("sha256_tokens", [])
    raw_exact_hashes = ht.get("sha256_exact_tokens", [])
    if (
        not isinstance(salt, str)
        or not salt
        or not isinstance(raw_hashes, list)
        or not isinstance(raw_exact_hashes, list)
    ):
        raise ValueError("invalid hashed token registry fields")
    clean_hashes: set[str] = set()
    for idx, digest in enumerate(raw_hashes):
        if not isinstance(digest, str) or not SHA256_HEX_RE.match(digest):
            raise ValueError(f"invalid sha256 token entry at index {idx}")
        clean_hashes.add(digest)
    clean_exact_hashes: set[str] = set()
    for idx, digest in enumerate(raw_exact_hashes):
        if not isinstance(digest, str) or not SHA256_HEX_RE.match(digest):
            raise ValueError(
                f"invalid sha256 exact token entry at index {idx}"
            )
        clean_exact_hashes.add(digest)

    return SanitizerPolicy(
        required_zone=required_zone,
        redaction_marker=redaction_marker,
        lane1_icase=_compile_or_regex(icase_list, flags=re.IGNORECASE),
        lane1_exact=_compile_or_regex(exact_list, flags=0),
        subject_exempt_re=(
            re.compile("|".join(f"(?:{p})" for p in exempt_pats))
            if exempt_pats
            else None
        ),
        split_re=re.compile("|".join(split_pats)),
        salt=salt,
        hashed_tokens=frozenset(clean_hashes),
        hashed_exact_tokens=frozenset(clean_exact_hashes),
    )


def extract_tokens(
    text: str, split_re: re.Pattern[str]
) -> tuple[set[str], set[str]]:
    """Tokenize identifiers across punctuation, camelCase, and digit edges."""
    compounds = COMPOUND_TOKEN_RE.findall(text)
    lower_tokens = {c.lower() for c in compounds}
    exact_tokens: set[str] = set(compounds)
    for word in NON_ALNUM_RE.split(text):
        if not word:
            continue
        exact_tokens.add(word)
        lower_tokens.add(word.lower())
        for part in split_re.split(word):
            if part:
                exact_tokens.add(part)
                lower_tokens.add(part.lower())
    return lower_tokens, exact_tokens


def scan_lane1(
    text: str,
    policy: SanitizerPolicy,
    token_hash_cache: dict[str, str],
    *,
    unescape_json_slash: bool = False,
) -> list[str]:
    """Return all Lane-1 Zone-2 violation tags matching `text`."""
    candidates = [text]
    if unescape_json_slash and "\\/" in text:
        candidates.append(text.replace("\\/", "/"))

    hits: list[str] = []
    for cand in candidates:
        for idx, rx in enumerate(policy.lane1_icase):
            if rx.search(cand):
                hits.append(f"lane1_icase#{idx}")
        for idx, rx in enumerate(policy.lane1_exact):
            if rx.search(cand):
                hits.append(f"lane1_exact#{idx}")
        if policy.hashed_tokens or policy.hashed_exact_tokens:
            lower_toks, exact_toks = extract_tokens(cand, policy.split_re)
            if policy.hashed_tokens:
                for tok in lower_toks:
                    digest = token_hash_cache.get(tok)
                    if digest is None:
                        digest = hashlib.sha256(
                            f"{policy.salt}:{tok}".encode("utf-8")
                        ).hexdigest()
                        token_hash_cache[tok] = digest
                    if digest in policy.hashed_tokens:
                        hits.append("lane1_hashed_token")
            if policy.hashed_exact_tokens:
                for tok in exact_toks:
                    key = f"exact:{tok}"
                    digest = token_hash_cache.get(key)
                    if digest is None:
                        digest = hashlib.sha256(
                            f"{policy.salt}:{tok}".encode("utf-8")
                        ).hexdigest()
                        token_hash_cache[key] = digest
                    if digest in policy.hashed_exact_tokens:
                        hits.append("lane1_hashed_exact_token")
    return hits


def scan_lane2_subject(
    subject: str,
    policy: SanitizerPolicy,
    token_hash_cache: dict[str, str],
) -> list[str]:
    """Scan a `commit.subject` after scrubbing allowlisted false friends."""
    scrubbed = (
        policy.subject_exempt_re.sub(" ", subject)
        if policy.subject_exempt_re
        else subject
    )
    return scan_lane1(scrubbed, policy, token_hash_cache)


def _format_json_path(
    segments: tuple[str | int, ...], *, is_key: bool = False
) -> str:
    parts = ["$"]
    last_idx = len(segments) - 1
    for idx, seg in enumerate(segments):
        if isinstance(seg, int):
            parts.append(f"[{seg}]")
        elif not (is_key and idx == last_idx) and seg in _SAFE_DIAGNOSTIC_KEYS:
            parts.append(f".{seg}")
        else:
            parts.append("[<redacted-key>]")
    if is_key:
        parts.append("<key>")
    return "".join(parts)


def _is_subject_segments(
    segments: tuple[str | int, ...], *, is_commits_json: bool
) -> bool:
    if segments in (("commit", "subject"), ("latest_commit", "subject")):
        return True
    if (
        len(segments) == 3
        and segments[0] in ("commits", "feed", "items")
        and isinstance(segments[1], int)
        and segments[2] == "subject"
    ):
        return True
    if (
        is_commits_json
        and len(segments) == 2
        and segments[0] == "subject"
        and isinstance(segments[1], int)
    ):
        return True
    return False


def _serialize_inline_json(data: Any) -> str:
    raw = json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return (
        raw.replace("&", "\\u0026")
        .replace("<", "\\u003c")
        .replace(">", "\\u003e")
        .replace("\u2028", "\\u2028")
        .replace("\u2029", "\\u2029")
    )


def _redact_subjects_in_doc(
    doc: Any,
    policy: SanitizerPolicy,
    token_hash_cache: dict[str, str],
    *,
    is_commits_json: bool,
) -> int:
    """Redact matching subject strings in-place under explicit subject paths."""
    redacted = 0
    if not isinstance(doc, dict):
        return 0
    if (
        isinstance(doc.get("commit"), dict)
        and isinstance(doc["commit"].get("subject"), str)
        and scan_lane2_subject(
            doc["commit"]["subject"], policy, token_hash_cache
        )
    ):
        doc["commit"]["subject"] = policy.redaction_marker
        redacted += 1
    if (
        isinstance(doc.get("latest_commit"), dict)
        and isinstance(doc["latest_commit"].get("subject"), str)
        and scan_lane2_subject(
            doc["latest_commit"]["subject"], policy, token_hash_cache
        )
    ):
        doc["latest_commit"]["subject"] = policy.redaction_marker
        redacted += 1
    if is_commits_json and isinstance(doc.get("subject"), list):
        subjects = doc["subject"]
        for i, subj in enumerate(subjects):
            if isinstance(subj, str) and scan_lane2_subject(
                subj, policy, token_hash_cache
            ):
                subjects[i] = policy.redaction_marker
                redacted += 1
    for list_key in ("commits", "feed", "items"):
        entries = doc.get(list_key)
        if isinstance(entries, list):
            for entry in entries:
                if (
                    isinstance(entry, dict)
                    and isinstance(entry.get("subject"), str)
                    and scan_lane2_subject(
                        entry["subject"], policy, token_hash_cache
                    )
                ):
                    entry["subject"] = policy.redaction_marker
                    redacted += 1
    return redacted


def _walk_json(obj: Any, segments: tuple[str | int, ...] = ()):
    if isinstance(obj, str):
        yield segments, False, obj
    elif isinstance(obj, dict):
        for key, val in obj.items():
            k_str = str(key)
            k_segs = (*segments, k_str)
            yield k_segs, True, k_str
            yield from _walk_json(val, k_segs)
    elif isinstance(obj, list):
        for idx, val in enumerate(obj):
            yield from _walk_json(val, (*segments, idx))


def _walk_json_zones(obj: Any, segments: tuple[str | int, ...] = ()):
    if isinstance(obj, dict):
        for key, val in obj.items():
            k_segs = (*segments, str(key))
            if key == "zone":
                yield _format_json_path(k_segs), val
            yield from _walk_json_zones(val, k_segs)
    elif isinstance(obj, list):
        for idx, val in enumerate(obj):
            yield from _walk_json_zones(val, (*segments, idx))


def _check_doc_lane1(
    rel_name: str,
    doc: Any,
    policy: SanitizerPolicy,
    token_hash_cache: dict[str, str],
    *,
    is_commits_json: bool,
) -> list[tuple[str, str, str]]:
    hits: list[tuple[str, str, str]] = []
    if isinstance(doc, dict):
        schema = doc.get("schema")
        if isinstance(schema, str) and schema in _ZONE_REQUIRED_SCHEMAS:
            if "zone" not in doc:
                hits.append((rel_name, "$.zone", "missing_zone"))
    for zpath, zval in _walk_json_zones(doc):
        if zval != policy.required_zone:
            hits.append((rel_name, zpath, "invalid_zone"))
    for segments, is_key, val in _walk_json(doc):
        if not is_key and len(segments) >= 1 and segments[-1] == "zone":
            continue
        if not is_key and _is_subject_segments(
            segments, is_commits_json=is_commits_json
        ):
            continue
        path = _format_json_path(segments, is_key=is_key)
        for hit in scan_lane1(val, policy, token_hash_cache):
            hits.append((rel_name, path, hit))
    return hits


def _decompress_zst(raw: bytes, label: str) -> bytes:
    zstd_bin = shutil.which("zstd")
    if not zstd_bin:
        raise RuntimeError(f"zstd binary required to scan {label}")
    res = subprocess.run(
        [zstd_bin, "-q", "-d", "-c"],
        input=raw,
        capture_output=True,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(
            f"failed decompressing {label}: "
            f"{res.stderr.decode('utf-8', 'replace')}"
        )
    return res.stdout


def _compress_zst(raw: bytes, label: str) -> bytes:
    zstd_bin = shutil.which("zstd")
    if not zstd_bin:
        raise RuntimeError(f"zstd binary required to write {label}")
    res = subprocess.run(
        [zstd_bin, "-q", "-9", "-c"],
        input=raw,
        capture_output=True,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(
            f"failed compressing {label}: "
            f"{res.stderr.decode('utf-8', 'replace')}"
        )
    return res.stdout


def _reject_duplicate_json_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise _DuplicateJsonKeyError("duplicate_json_key")
        out[key] = val
    return out


def _loads_strict_json(text: str) -> Any:
    return json.loads(text, object_pairs_hook=_reject_duplicate_json_keys)


def _format_json_error_tag(exc: ValueError) -> str:
    if isinstance(exc, _DuplicateJsonKeyError):
        return "duplicate_json_key"
    if isinstance(exc, json.JSONDecodeError):
        return f"invalid_json:line_{exc.lineno}_col_{exc.colno}"
    return "invalid_json"


def sanitize_stage_dir(
    stage_dir: Path,
    policy: SanitizerPolicy,
    *,
    summary_file: Path | None = None,
) -> dict[str, Any]:
    """Scan staged files fail-closed; delete `stage_dir` on Lane-1 findings."""
    token_hash_cache: dict[str, str] = {}
    findings: list[tuple[str, str, str]] = []
    quarantined = 0
    rewritten_zst: dict[Path, dict[str, dict[str, int | str]]] = {}

    if stage_dir.is_symlink():
        raise ValueError(f"stage-dir cannot be a symlink: {stage_dir}")
    if not stage_dir.is_dir():
        raise ValueError(f"missing stage-dir: {stage_dir}")
    if summary_file is not None:
        _reject_symlink(summary_file, "summary file")

    all_entries = sorted(stage_dir.rglob("*"))
    for entry in all_entries:
        if entry.is_symlink():
            rel = str(entry.relative_to(stage_dir))
            findings.append((rel, "$", "symlink_disallowed_in_stage"))
        elif not entry.is_dir() and not entry.is_file():
            rel = str(entry.relative_to(stage_dir))
            findings.append(
                (rel, "$", "non_regular_entry_disallowed_in_stage")
            )

    for file_path in all_entries:
        if file_path.is_symlink() or not file_path.is_file():
            continue
        rel = str(file_path.relative_to(stage_dir))
        raw = file_path.read_bytes()
        name_lower = file_path.name.lower()
        is_zst = name_lower.endswith(".zst")
        if is_zst:
            raw = _decompress_zst(raw, rel)
        text = raw.decode("utf-8", "strict")

        inner_name = name_lower[:-4] if is_zst else name_lower
        inner_suffix = Path(inner_name).suffix
        is_jsonl = inner_suffix == ".jsonl"
        is_json = inner_suffix == ".json"
        if is_jsonl or is_json:
            try:
                if is_jsonl:
                    docs = [
                        _loads_strict_json(line)
                        for line in text.splitlines()
                        if line.strip()
                    ]
                else:
                    docs = [_loads_strict_json(text)]
            except ValueError as exc:
                findings.append((rel, "$", _format_json_error_tag(exc)))
                continue
            is_commits_json = inner_name == "commits.json"
            file_redacted = 0
            for doc in docs:
                file_redacted += _redact_subjects_in_doc(
                    doc,
                    policy,
                    token_hash_cache,
                    is_commits_json=is_commits_json,
                )
                findings.extend(
                    _check_doc_lane1(
                        rel,
                        doc,
                        policy,
                        token_hash_cache,
                        is_commits_json=is_commits_json,
                    )
                )
            quarantined += file_redacted
            if file_redacted > 0:
                if is_jsonl:
                    payload = (
                        "\n".join(
                            json.dumps(d, separators=(",", ":"), sort_keys=True)
                            for d in docs
                        )
                        + ("\n" if docs else "")
                    ).encode("utf-8")
                else:
                    payload = (
                        json.dumps(
                            docs[0], separators=(",", ":"), sort_keys=True
                        )
                    ).encode("utf-8")
                if is_zst:
                    body_sha = hashlib.sha256(payload).hexdigest()
                    payload = _compress_zst(payload, rel)
                    if is_jsonl:
                        bucket_key = file_path.name[: -len(".jsonl.zst")]
                        rewritten_zst.setdefault(file_path.parent, {})[
                            bucket_key
                        ] = {
                            "sha256": body_sha,
                            "zst_bytes": len(payload),
                            "rows": len(docs),
                        }
                file_path.write_bytes(payload)
        elif inner_suffix == ".html":
            m = INLINE_DATA_SCRIPT_RE.search(text)
            if m is not None:
                try:
                    inline_doc = _loads_strict_json(m.group(2))
                except ValueError as exc:
                    findings.append(
                        (f"{rel}#inline-json", "$", _format_json_error_tag(exc))
                    )
                    continue
                red_inline = _redact_subjects_in_doc(
                    inline_doc,
                    policy,
                    token_hash_cache,
                    is_commits_json=False,
                )
                findings.extend(
                    _check_doc_lane1(
                        f"{rel}#inline-json",
                        inline_doc,
                        policy,
                        token_hash_cache,
                        is_commits_json=False,
                    )
                )
                stripped_html = text[: m.start(2)] + text[m.end(2) :]
                if red_inline > 0:
                    quarantined += red_inline
                    reencoded = _serialize_inline_json(inline_doc)
                    text = text[: m.start(2)] + reencoded + text[m.end(2) :]
                    out_bytes = text.encode("utf-8")
                    if is_zst:
                        out_bytes = _compress_zst(out_bytes, rel)
                    file_path.write_bytes(out_bytes)
            else:
                stripped_html = text
            for hit in scan_lane1(
                stripped_html,
                policy,
                token_hash_cache,
                unescape_json_slash=True,
            ):
                findings.append((rel, "text", hit))
        elif inner_suffix == ".md":
            md_lines = text.splitlines(keepends=True)
            out_md: list[str] = []
            md_redacted = 0
            for ln in md_lines:
                eol = "\r\n" if ln.endswith("\r\n") else ("\n" if ln.endswith("\n") else "")
                core = ln[: len(ln) - len(eol)] if eol else ln
                if core.startswith("- **Commit:** ") and " — " in core:
                    prefix, subj = core.split(" — ", 1)
                    for hit in scan_lane1(
                        prefix, policy, token_hash_cache, unescape_json_slash=True
                    ):
                        findings.append((rel, "text", hit))
                    if scan_lane2_subject(subj, policy, token_hash_cache):
                        md_redacted += 1
                        core = f"{prefix} — {policy.redaction_marker}"
                    out_md.append(core + eol)
                else:
                    for hit in scan_lane1(
                        core, policy, token_hash_cache, unescape_json_slash=True
                    ):
                        findings.append((rel, "text", hit))
                    out_md.append(ln)
            if md_redacted > 0:
                quarantined += md_redacted
                out_bytes = "".join(out_md).encode("utf-8")
                if is_zst:
                    out_bytes = _compress_zst(out_bytes, rel)
                file_path.write_bytes(out_bytes)
        else:
            for hit in scan_lane1(
                text,
                policy,
                token_hash_cache,
                unescape_json_slash=True,
            ):
                findings.append((rel, "text", hit))

    for rec_dir, updates in rewritten_zst.items():
        index_path = rec_dir / "index.json"
        if not index_path.is_file() or index_path.is_symlink():
            continue
        idx_rel = str(index_path.relative_to(stage_dir))
        try:
            index_doc = _loads_strict_json(index_path.read_text(encoding="utf-8"))
        except ValueError as exc:
            findings.append((idx_rel, "$", _format_json_error_tag(exc)))
            continue
        if not isinstance(index_doc, dict):
            findings.append((idx_rel, "$", "invalid_json"))
            continue
        for group_key in ("weeks", "months"):
            buckets = index_doc.get(group_key)
            if not isinstance(buckets, dict):
                continue
            for bucket_name, meta_upd in updates.items():
                entry = buckets.get(bucket_name)
                if isinstance(entry, dict):
                    entry["sha256"] = meta_upd["sha256"]
                    entry["zst_bytes"] = meta_upd["zst_bytes"]
                    if "rows" in entry:
                        entry["rows"] = meta_upd["rows"]
                    if "records" in entry:
                        entry["records"] = meta_upd["rows"]
        findings.extend(
            _check_doc_lane1(
                idx_rel,
                index_doc,
                policy,
                token_hash_cache,
                is_commits_json=False,
            )
        )
        index_path.write_text(
            json.dumps(
                index_doc,
                separators=(",", ":"),
                sort_keys=True,
                ensure_ascii=True,
            ),
            encoding="utf-8",
        )

    if findings:
        shutil.rmtree(stage_dir)
        return {
            "rc": EXIT_SANITIZER_FAILED,
            "findings": findings,
            "quarantined": quarantined,
        }

    if quarantined > 0 and summary_file is not None:
        _reject_symlink(summary_file, "summary file")
        with summary_file.open("a", encoding="utf-8") as fh:
            fh.write(
                "\n> [!WARNING]\n"
                f"> Zone-2 Lane-2 sanitizer redacted {quarantined} commit "
                f"subject(s) to `{policy.redaction_marker}`.\n"
            )

    return {"rc": 0, "findings": [], "quarantined": quarantined}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage-dir", type=Path, required=True)
    parser.add_argument("--policy", type=Path, default=DEFAULT_POLICY_PATH)
    parser.add_argument(
        "--hashed-denylist", type=Path, default=None
    )
    parser.add_argument("--extra-denylist-file", type=Path, default=None)
    parser.add_argument(
        "--extra-subject-exemptions-file", type=Path, default=None
    )
    parser.add_argument("--summary-file", type=Path, default=None)
    args = parser.parse_args(argv)

    summary_path = args.summary_file
    if summary_path is None:
        env_sum = os.environ.get("GITHUB_STEP_SUMMARY", "").strip()
        if env_sum:
            summary_path = Path(env_sum)

    extra_path = args.extra_denylist_file
    if extra_path is None:
        env_extra = os.environ.get("ANNEAL_ZONE2_EXTRA_DENYLIST", "").strip()
        if env_extra:
            extra_path = Path(env_extra)
    exempt_path = args.extra_subject_exemptions_file
    if exempt_path is None:
        env_exempt = os.environ.get(
            "ANNEAL_ZONE2_EXTRA_SUBJECT_EXEMPTIONS", ""
        ).strip()
        if env_exempt:
            exempt_path = Path(env_exempt)
    hashed_path = args.hashed_denylist
    if hashed_path is None:
        env_hashed = os.environ.get("ANNEAL_ZONE2_HASHED_DENYLIST", "").strip()
        hashed_path = Path(env_hashed) if env_hashed else DEFAULT_HASHED_PATH

    try:
        policy = load_policy(
            args.policy,
            hashed_path,
            extra_denylist_path=extra_path,
            extra_subject_exemptions_path=exempt_path,
        )
        result = sanitize_stage_dir(
            args.stage_dir, policy, summary_file=summary_path
        )
    except Exception as exc:
        if args.stage_dir.is_dir() and not args.stage_dir.is_symlink():
            shutil.rmtree(args.stage_dir, ignore_errors=True)
        print(f"Zone-2 sanitizer error (fail-closed): {exc}", file=sys.stderr)
        return EXIT_SANITIZER_FAILED

    if result["rc"] != 0:
        for fname, loc, hit in result["findings"][:20]:
            print(
                f"ZONE-2 SANITIZER VIOLATION [{fname} @ {loc}]: {hit}",
                file=sys.stderr,
            )
        return EXIT_SANITIZER_FAILED
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
