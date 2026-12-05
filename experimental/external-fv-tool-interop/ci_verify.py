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
2. Validates the committed Rust-emitted golden artifacts under `fixtures/`
   (`tlc_evidence.golden.json` and `DstLayout.golden.tla`) using a Python
   validator mirroring `src/evidence.rs` and `src/trace_itf.rs` (safe label,
   digest, path, and component checks; normalized effective-trust `lean-kernel`
   rejection; `outcome == "pass"` gating; Lean receipt non-vacuity; exact
   `proposed_tier` projection including `clauses_unchecked`; composite property
   matching, single implementation digest, exact `refines` set equality, and
   non-sampled model check; and contiguous TLC 2217/2216 framing).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

SLUG_DIR = Path(__file__).resolve().parent
FIXTURES_DIR = SLUG_DIR / "fixtures"
COVERAGE_RANK = {"sampled": 0, "exhaustive_within": 1, "universal": 2}
FORBIDDEN_EXTERNAL_TIERS = frozenset({"ProvenConditional", "ProvenClosed"})
VALID_TARGETS = frozenset({"model_only", "implementation"})
VALID_OUTCOMES = frozenset({"pass", "violated", "incomplete"})
VALID_REPLAY_STATUS = frozenset({"reproduced", "unsupported"})
VALID_SAMPLED_KINDS = frozenset(
    {"fuzz_only", "runtime_checks", "runtime_checks_and_fuzz"}
)
VALID_STATE_PROJECTIONS = frozenset(
    {"in_crate_view", "model_view_trait", "shadow_wrapper"}
)
TLA_IDENT_RE = re.compile(r"\A[A-Za-z_][A-Za-z0-9_]*\Z")
ACTION_REC_NAME_RE = re.compile(r'\bname\s*\|->\s*"([^"]+)"')
ALLOWED_EXTERNAL_KEYS = frozenset(
    {
        "schema",
        "tool",
        "subject",
        "claim",
        "coverage",
        "trust",
        "spec_link",
        "non_vacuity",
        "outcome",
        "replay_status",
        "proposed_tier",
        "reproduce",
    }
)
LEAN_KERNEL_COMPONENT = "lean-kernel"
SAFE_PATH_SEG_RE = re.compile(r"\A[a-z0-9]+(?:[._-][a-z0-9]+)*\Z")
SAFE_ADAPTER_RE = re.compile(
    r"\A[a-z0-9]+(?:[._-][a-z0-9]+)*(?:@[a-z0-9]+(?:[._-][a-z0-9]+)*)?\Z"
)
SAFE_LABEL_RE = re.compile(r"\A[A-Za-z0-9_.:/-]+\Z")
SAFE_DIGEST_RE = re.compile(r"\Asha256:[0-9a-f]{64}\Z")


LOOKALIKE_TRANS = str.maketrans("013457", "oleast")


def is_reserved_kernel_identity(ident: str) -> bool:
    trimmed = ident.strip()
    for part in (trimmed, *trimmed.split("@")):
        low = part.lower()
        alpha_only = re.sub(r"[^a-z]", "", low)
        folded = re.sub(r"[^a-z]", "", low.translate(LOOKALIKE_TRANS))
        if ("lean" in alpha_only and "kernel" in alpha_only) or (
            "lean" in folded and "kernel" in folded
        ):
            return True
    return False


def validate_safe_path_segment(name: object, label: str) -> None:
    if not isinstance(name, str) or not name or not SAFE_PATH_SEG_RE.fullmatch(name):
        raise ValueError(f"invalid {label} {name!r}")


def validate_safe_adapter_name(name: object, label: str) -> None:
    if not isinstance(name, str) or not name or not SAFE_ADAPTER_RE.fullmatch(name):
        raise ValueError(f"invalid {label} {name!r}")


def validate_safe_label(val: object, label: str) -> None:
    if not isinstance(val, str) or not val or not SAFE_LABEL_RE.fullmatch(val):
        raise ValueError(f"invalid {label} {val!r}")


def validate_safe_digest(val: object, label: str) -> None:
    if not isinstance(val, str) or not val or not SAFE_DIGEST_RE.fullmatch(val):
        raise ValueError(f"invalid {label} {val!r}")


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


def parse_tlc_tool_trace(text: str) -> list[dict]:
    if "@!@!@STARTMSG 2122:" in text or "@!@!@STARTMSG 2218:" in text:
        raise ValueError("TLC liveness stuttering/lasso trace unsupported")
    blocks: list[tuple[str, str]] = []
    pos = 0
    prefix_re = re.compile(r"@!@!@STARTMSG (2217|2216):")
    while True:
        m = prefix_re.search(text, pos)
        if not m:
            break
        code = m.group(1)
        nl = text.find("\n", m.end())
        if nl == -1:
            raise ValueError(f"truncated TLC {code} header")
        end_marker = f"@!@!@ENDMSG {code} @!@!@"
        end_pos = text.find(end_marker, nl + 1)
        if end_pos == -1:
            raise ValueError(f"missing TLC {code} ENDMSG")
        blk = text[nl + 1 : end_pos]
        if "@!@!@STARTMSG " in blk:
            raise ValueError(f"missing TLC {code} ENDMSG before next STARTMSG")
        blocks.append((code, blk))
        pos = end_pos + len(end_marker)
    if not blocks:
        raise ValueError("no TLC 2217/2216 state blocks found")
    states = []
    expected_var_keys: set[str] | None = None
    for expected_num, (_, blk) in enumerate(blocks, start=1):
        lines = [ln.strip() for ln in blk.strip().splitlines() if ln.strip()]
        if not lines:
            raise ValueError(f"empty TLC state block {expected_num}")
        if ":" not in lines[0]:
            raise ValueError(f"missing ':' in TLC state header {lines[0]!r}")
        idx_raw, suffix_raw = lines[0].split(":", 1)
        state_num = int(idx_raw.strip())
        if state_num != expected_num:
            raise ValueError(
                f"non-contiguous TLC trace: expected state {expected_num}, got {state_num}"
            )
        idx = state_num - 1
        frame: dict[str, object] = {"#meta": {"index": idx}}
        seen_keys: set[str] = set()
        body_lines: list[str] = []
        suffix = suffix_raw.strip()
        if suffix and not (suffix.startswith("<") and suffix.endswith(">")):
            if " = " in suffix or suffix.endswith(" ="):
                body_lines.append(suffix)
            else:
                raise ValueError(f"unexpected TLC state header suffix {suffix!r}")
        body_lines.extend(lines[1:])
        if not body_lines:
            raise ValueError(f"TLC state {state_num} has no variable assignments")
        multi_var = body_lines[0].startswith("/\\ ")
        assignments: list[str] = []
        for raw_ln in body_lines:
            if multi_var:
                if raw_ln.startswith("/\\ "):
                    assignments.append(raw_ln[3:])
                else:
                    assignments[-1] = f"{assignments[-1]} {raw_ln}"
            elif not assignments:
                assignments.append(raw_ln)
            else:
                if raw_ln.startswith("/\\ "):
                    raise ValueError(
                        f"unexpected /\\ in single-variable state {state_num}"
                    )
                assignments[0] = f"{assignments[0]} {raw_ln}"
        for ln in assignments:
            k, v = ln.split(" = ", 1)
            key = k.strip()
            if not key or key == "#meta":
                raise ValueError(f"invalid TLC variable name {key!r} in state {state_num}")
            if key != "_action" and (
                not TLA_IDENT_RE.fullmatch(key) or not any(c.isalpha() for c in key)
            ):
                raise ValueError(f"invalid TLC variable identifier {key!r} in state {state_num}")
            if key in seen_keys:
                raise ValueError(f"duplicate variable {key!r} in state {state_num}")
            seen_keys.add(key)
            frame[key] = v.strip()
        act_raw = frame.get("_action")
        if idx == 0 and act_raw is not None and str(act_raw) != '"NONE"':
            raise ValueError("initial state 1 must not carry non-NONE _action")
        if idx > 0:
            act_s = str(act_raw) if act_raw is not None else ""
            if (
                not act_s.startswith("[")
                or not act_s.endswith("]")
                or not ACTION_REC_NAME_RE.search(act_s)
            ):
                raise ValueError(
                    f"missing or non-record _action on non-initial state {state_num}: {act_s!r}"
                )
        if expected_var_keys is None:
            expected_var_keys = seen_keys
        elif seen_keys != expected_var_keys:
            raise ValueError(
                f"state {state_num} variable set mismatches state 1"
            )
        states.append(frame)
    return states


def effective_trusted(rec: dict) -> set[str]:
    trusted: set[str] = set(rec.get("trust", {}).get("components", []))
    tool = rec.get("tool", {})
    tname = tool.get("name", "")
    tver = tool.get("version", "")
    if tname:
        trusted.add(f"{tname}@{tver}" if tver else tname)
    adapter = tool.get("adapter", "")
    if adapter:
        trusted.add(adapter)
    link = rec.get("spec_link", {})
    if link.get("kind") == "exported" and link.get("exporter"):
        trusted.add(link["exporter"])
    return trusted


def validate_spec_link(spec_digest: str, link: dict) -> None:
    validate_safe_digest(spec_digest, "spec_digest")
    kind = link.get("kind")
    if kind == "same_spec":
        validate_safe_digest(link.get("digest", ""), "same_spec.digest")
        if link.get("digest") != spec_digest:
            raise ValueError("same_spec digest mismatch")
    elif kind == "exported":
        validate_safe_digest(link.get("from", ""), "exported.from")
        validate_safe_digest(link.get("to", ""), "exported.to")
        if link.get("from") != spec_digest:
            raise ValueError("exported link digest mismatch")
        exp = link.get("exporter", "")
        validate_safe_adapter_name(exp, "exported.exporter")
        if is_reserved_kernel_identity(exp):
            raise ValueError("invalid exported.exporter")
    elif kind == "refines":
        src, dst = link.get("from", ""), link.get("to", "")
        validate_safe_digest(src, "refines.from")
        validate_safe_digest(dst, "refines.to")
        if src != spec_digest or src == dst:
            raise ValueError("invalid refines link")
        validate_safe_label(link.get("link_ref", ""), "refines.link_ref")
    else:
        raise ValueError(f"unknown spec_link kind {kind!r}")


def compute_projected_tier_unchecked(rec: dict) -> str | None:
    if rec.get("outcome") != "pass" or rec["subject"]["target"] != "implementation":
        return None
    if rec.get("spec_link", {}).get("kind") == "refines":
        return None
    if rec.get("claim", {}).get("clauses_unchecked"):
        return None
    cov = rec.get("coverage", {})
    kind = cov.get("kind")
    if kind == "sampled":
        sk = cov.get("sampled_kind")
        if sk == "fuzz_only":
            return None
        if sk == "runtime_checks":
            return "RuntimeChecked"
        if sk == "runtime_checks_and_fuzz":
            return "CheckedFuzz"
        raise ValueError(f"unknown sampled_kind {sk!r}")
    if kind in ("exhaustive_within", "universal"):
        return "ExternallyChecked"
    raise ValueError(f"unknown coverage.kind {kind!r}")


def _require_dict(val: object, label: str) -> dict:
    if not isinstance(val, dict):
        raise ValueError(f"{label} must be a JSON object")
    return val


def _require_str_list(val: object, label: str) -> list[str]:
    if not isinstance(val, list) or not all(isinstance(x, str) for x in val):
        raise ValueError(f"{label} must be a list of strings")
    return val


def _require_int_bounds(val: object, label: str) -> dict:
    bounds = _require_dict(val, label)
    for k, v in bounds.items():
        if not isinstance(k, str):
            raise ValueError(f"{label} key must be a string")
        validate_safe_label(k, f"{label} key")
        if isinstance(v, bool) or not isinstance(v, int):
            raise ValueError(f"{label}[{k!r}] must be an integer")
    return bounds


def validate_external_record(rec: dict, *, require_discrimination: bool) -> None:
    if not isinstance(rec, dict) or rec.get("schema") != "anneal-external-evidence/1":
        raise ValueError("invalid schema")
    extra_keys = set(rec.keys()) - ALLOWED_EXTERNAL_KEYS
    if extra_keys:
        raise ValueError(f"unexpected external record key(s): {sorted(extra_keys)}")
    subject = _require_dict(rec.get("subject"), "subject")
    validate_safe_label(subject.get("kind"), "subject.kind")
    _require_str_list(subject.get("cfg", []), "subject.cfg")
    target = subject.get("target")
    if target not in VALID_TARGETS:
        raise ValueError(f"invalid subject.target {target!r}")
    sp = subject.get("state_projection")
    if sp is not None and (not isinstance(sp, str) or sp not in VALID_STATE_PROJECTIONS):
        raise ValueError(f"invalid subject.state_projection {sp!r}")
    tool = _require_dict(rec.get("tool"), "tool")
    tname = tool.get("name", "")
    tver = tool.get("version", "")
    adapter = tool.get("adapter", "")
    if not isinstance(tname, str) or not isinstance(tver, str) or not isinstance(adapter, str):
        raise ValueError("tool fields must be strings")
    validate_safe_path_segment(tname, "tool.name")
    if tver:
        validate_safe_path_segment(tver, "tool.version")
    validate_safe_adapter_name(adapter, "tool.adapter")
    claim = _require_dict(rec.get("claim"), "claim")
    prop = claim.get("property", "")
    if not isinstance(prop, str):
        raise ValueError("claim.property must be a string")
    validate_safe_label(prop, "claim.property")
    for c in _require_str_list(claim.get("clauses_checked", []), "claim.clauses_checked"):
        validate_safe_label(c, "claim.clauses_checked entry")
    raw_uc = claim.get("clauses_unchecked", [])
    if not isinstance(raw_uc, list):
        raise ValueError("claim.clauses_unchecked must be a list")
    for uc in raw_uc:
        if (
            not isinstance(uc, dict)
            or not isinstance(uc.get("clause"), str)
            or not isinstance(uc.get("reason"), str)
        ):
            raise ValueError("claim.clauses_unchecked entries must be {clause: str, reason: str}")
        validate_safe_label(uc["clause"], "claim.clauses_unchecked entry")
    trust = _require_dict(rec.get("trust"), "trust")
    comps = _require_str_list(trust.get("components"), "trust.components")
    if not comps:
        raise ValueError("invalid external trust.components")
    for c in comps:
        validate_safe_adapter_name(c, "trust.components entry")
    spec_digest = subject.get("spec_digest", "")
    if not isinstance(spec_digest, str):
        raise ValueError("subject.spec_digest must be a string")
    spec_link = _require_dict(rec.get("spec_link"), "spec_link")
    validate_spec_link(spec_digest, spec_link)
    for comp in effective_trusted(rec):
        validate_safe_adapter_name(comp, "effective trusted component")
        if is_reserved_kernel_identity(comp):
            raise ValueError(f"external record cannot claim kernel identity {comp!r}")
    cov = _require_dict(rec.get("coverage"), "coverage")
    if cov.get("kind") not in COVERAGE_RANK:
        raise ValueError("unknown coverage.kind")
    if cov.get("kind") == "sampled":
        if cov.get("sampled_kind") not in VALID_SAMPLED_KINDS:
            raise ValueError(f"invalid coverage.sampled_kind {cov.get('sampled_kind')!r}")
        samples = cov.get("samples")
        if isinstance(samples, bool) or not isinstance(samples, int) or samples < 0:
            raise ValueError("coverage.samples must be a non-negative integer")
        gens = _require_str_list(cov.get("generators", []), "coverage.generators")
        if not gens:
            raise ValueError("sampled coverage requires non-empty generators")
        for g in gens:
            validate_safe_adapter_name(g, "coverage.generators entry")
            if is_reserved_kernel_identity(g):
                raise ValueError(f"generator cannot claim kernel identity {g!r}")
        _require_int_bounds(cov.get("bounds", {}), "coverage.bounds")
    elif cov.get("kind") == "exhaustive_within":
        _require_int_bounds(cov.get("bounds", {}), "coverage.bounds")
    sources = subject.get("sources", [])
    if not isinstance(sources, list):
        raise ValueError("subject.sources must be a list")
    seen_src_paths: set[str] = set()
    for entry in sources:
        if not isinstance(entry, dict):
            raise ValueError("subject.sources entry must be an object")
        src_path = entry.get("path", "")
        src_sha = entry.get("sha256", "")
        if not isinstance(src_path, str) or not isinstance(src_sha, str):
            raise ValueError("subject.sources path and sha256 must be strings")
        validate_safe_label(src_path, "subject.sources path")
        if src_path.startswith("/") or ".." in src_path:
            raise ValueError(f"subject.sources path {src_path!r} must be relative")
        if src_path in seen_src_paths:
            raise ValueError(f"duplicate subject.sources path {src_path!r}")
        seen_src_paths.add(src_path)
        validate_safe_digest(src_sha, "subject.sources sha256")

    if not isinstance(rec.get("reproduce"), str):
        raise ValueError("reproduce must be a string")
    nv = _require_dict(rec.get("non_vacuity"), "non_vacuity")
    hab = _require_dict(nv.get("habitation"), "non_vacuity.habitation")
    disc = _require_dict(nv.get("discrimination"), "non_vacuity.discrimination")
    if hab.get("status") not in ("shown", "not_shown"):
        raise ValueError("invalid non_vacuity.habitation.status")
    if disc.get("status") not in ("shown", "not_shown"):
        raise ValueError("invalid non_vacuity.discrimination.status")

    outcome = rec.get("outcome")
    if outcome not in VALID_OUTCOMES:
        raise ValueError(f"invalid outcome {outcome!r}")
    replay_status = rec.get("replay_status")
    if replay_status is not None and replay_status not in VALID_REPLAY_STATUS:
        raise ValueError(f"invalid replay_status {replay_status!r}")
    if outcome == "violated" and not replay_status:
        raise ValueError("violated outcome requires replay_status")
    if outcome != "violated" and replay_status is not None:
        raise ValueError(f"replay_status is only permitted for violated outcome, got {outcome!r}")
    if outcome == "pass":
        if cov.get("kind") == "sampled" and cov.get("samples", 0) <= 0:
            raise ValueError("passing sampled record requires samples > 0")
        if not sources:
            raise ValueError("passing record requires non-empty sources")
        if not claim.get("clauses_checked"):
            raise ValueError("passing record requires non-empty clauses_checked")
        if hab.get("status") != "shown":
            raise ValueError("habitation not_shown")
        if require_discrimination and disc.get("status") != "shown":
            raise ValueError("discrimination not_shown")

    tier = rec.get("proposed_tier")
    if tier is not None:
        if tier in FORBIDDEN_EXTERNAL_TIERS:
            raise ValueError("external evidence cannot map to a proof tier")
        expected = compute_projected_tier_unchecked(rec)
        if expected != tier:
            raise ValueError(
                f"proposed_tier {tier!r} does not match projected tier {expected!r}"
            )


def combine_composite(
    property_name: str, records: list[dict], *, require_discrimination: bool
) -> dict:
    if not records:
        raise ValueError("empty composite")
    validate_safe_label(property_name, "composite property")
    part_props = []
    all_lean = True
    any_exporter = False
    trusted: set[str] = set()
    for rec in records:
        rec = _require_dict(rec, "composite part")
        if rec.get("kind") == "lean_receipt":
            if "schema" in rec:
                raise ValueError("external record cannot masquerade as lean_receipt")
            subj = _require_dict(rec.get("subject"), "lean receipt subject")
            if subj.get("target") not in VALID_TARGETS:
                raise ValueError("invalid lean receipt subject.target")
            cov = _require_dict(rec.get("coverage"), "lean receipt coverage")
            if cov.get("kind") != "universal":
                raise ValueError("lean receipt must have universal coverage")
            prop = rec.get("property", "")
            validate_safe_label(prop, "lean receipt property")
            part_props.append(prop)
            link = _require_dict(rec.get("spec_link"), "lean receipt spec_link")
            validate_spec_link(subj.get("spec_digest", ""), link)
            nv = _require_dict(rec.get("non_vacuity"), "lean receipt non_vacuity")
            hab = _require_dict(nv.get("habitation"), "lean receipt habitation")
            disc = _require_dict(nv.get("discrimination"), "lean receipt discrimination")
            if hab.get("status") != "shown":
                raise ValueError("lean receipt habitation not_shown")
            if require_discrimination and disc.get("status") != "shown":
                raise ValueError("lean receipt discrimination not_shown")
            trusted.add(LEAN_KERNEL_COMPONENT)
            if link.get("kind") == "exported":
                any_exporter = True
                trusted.add(link["exporter"])
        else:
            if "kind" in rec:
                raise ValueError(f"unexpected kind {rec.get('kind')!r} on external record")
            all_lean = False
            if rec.get("outcome") != "pass":
                raise ValueError("cannot compose non-passing external record")
            validate_external_record(
                rec, require_discrimination=require_discrimination
            )
            part_props.append(rec["claim"]["property"])
            trusted.update(effective_trusted(rec))
            if rec.get("spec_link", {}).get("kind") == "exported":
                any_exporter = True
    if property_name not in part_props:
        raise ValueError(f"composite property {property_name!r} matches no part")

    models = [r for r in records if r["subject"]["target"] == "model_only"]
    impls = [r for r in records if r["subject"]["target"] == "implementation"]
    if not models:
        base = impls[0]["subject"]["spec_digest"]
        for r in impls:
            if r.get("spec_link", {}).get("kind") == "refines":
                raise ValueError("undischarged refines link without model_only")
            if r["subject"]["spec_digest"] != base:
                raise ValueError("disjoint implementation digests")
        target, subject_digest = "implementation", base
    elif not impls:
        base = models[0]["subject"]["spec_digest"]
        for r in models:
            if r.get("spec_link", {}).get("kind") == "refines":
                raise ValueError("model_only cannot carry undischarged refines")
            if r["subject"]["spec_digest"] != base:
                raise ValueError("disjoint model_only digests")
        target, subject_digest = "model_only", base
    else:
        model_digests: set[str] = set()
        for m in models:
            if m.get("spec_link", {}).get("kind") == "refines":
                raise ValueError("model_only in mixed composite must be discharged")
            if m.get("coverage", {}).get("kind") == "sampled":
                raise ValueError("sampled model_only cannot bridge via refines")
            model_digests.add(m["subject"]["spec_digest"])
        base_impl = impls[0]["subject"]["spec_digest"]
        refined_targets: set[str] = set()
        for r in impls:
            if r["subject"]["spec_digest"] != base_impl:
                raise ValueError("mixed composite impl parts must share one digest")
            link = r.get("spec_link", {})
            if link.get("kind") != "refines":
                raise ValueError("mixed composite requires explicit refines link")
            refined_targets.add(link["to"])
        if refined_targets != model_digests:
            raise ValueError("refines targets must equal discharged model_only digests")
        target, subject_digest = "implementation", base_impl

    min_rank = min(COVERAGE_RANK[r["coverage"]["kind"]] for r in records)
    cov_kind = next(k for k, v in COVERAGE_RANK.items() if v == min_rank)
    return {
        "schema": "anneal-composite-claim/1",
        "subject_digest": subject_digest,
        "coverage": cov_kind,
        "target": target,
        "trusted": sorted(trusted),
        "is_kernel_checked": (
            all_lean
            and not any_exporter
            and cov_kind == "universal"
            and trusted == {LEAN_KERNEL_COMPONENT}
            and target == "implementation"
        ),
    }


def extract_kani_concrete_vals(kani_stdout: str) -> list[bytes]:
    needle = "let concrete_vals: Vec<Vec<u8>> = vec!["
    start = kani_stdout.find(needle)
    if start == -1:
        raise ValueError("Kani concrete_vals block not found")
    after = kani_stdout[start + len(needle) :]
    end = after.find("];")
    if end == -1:
        raise ValueError("unterminated Kani concrete_vals block")
    body = after[:end]
    out: list[bytes] = []
    pos = 0
    while True:
        vpos = body.find("vec![", pos)
        if vpos == -1:
            break
        vbody_start = vpos + 5
        vend = body.find("]", vbody_start)
        if vend == -1:
            raise ValueError("unterminated inner vec! in concrete_vals")
        slice_str = body[vbody_start:vend]
        vals = [
            int(tok.strip().removesuffix("u8"))
            for tok in slice_str.split(",")
            if tok.strip()
        ]
        out.append(bytes(vals))
        pos = vend + 1
    if not out:
        raise ValueError("Kani concrete_vals contained zero byte vectors")
    return out


def assert_raises_value_error(fn, label: str) -> None:
    try:
        fn()
    except ValueError:
        return
    raise AssertionError(f"expected ValueError for: {label}")


def run_golden_and_conformance_checks() -> None:
    # 1. Validate committed golden fixtures under fixtures/.
    raw_evidence = (FIXTURES_DIR / "tlc_evidence.golden.json").read_text(
        encoding="utf-8"
    ).strip()
    tlc_rec = json.loads(raw_evidence)
    validate_external_record(tlc_rec, require_discrimination=True)
    assert tlc_rec["tool"]["name"] == "tlc"
    assert tlc_rec["subject"]["target"] == "model_only"

    golden_tla = (FIXTURES_DIR / "DstLayout.golden.tla").read_text(encoding="utf-8")
    assert "EXTENDS Integers, Sequences" in golden_tla
    assert "CONSTANTS MaxFields" in golden_tla
    assert "View == <<align, size, fields, finalized>>" in golden_tla
    assert "NextPadToAlignBugControl ==" in golden_tla
    assert "NextBugControl ==" not in golden_tla

    # 2. Verify TLC 2217 (BFS) + 2216 (DFID) decoding, 80-col wrapped values,
    #    and contiguity controls.
    for code in ("2217", "2216"):
        sample = (
            f"@!@!@STARTMSG {code}:4 @!@!@\n1:\n/\\ x = 0\n"
            f"/\\ meta = [a |-> 1,\n          b |-> <<2, 3>>]\n"
            f"/\\ _action = \"NONE\"\n"
            f"@!@!@ENDMSG {code} @!@!@\n"
            f"@!@!@STARTMSG {code}:4 @!@!@\n2:\n/\\ x = 1\n"
            f"/\\ meta = [a |-> 2,\n          b |-> <<4, 5>>]\n"
            f"/\\ _action = [name |-> \"Mark\",\n"
            f"             args |-> <<1>>]\n"
            f"@!@!@ENDMSG {code} @!@!@\n"
        )
        states = parse_tlc_tool_trace(sample)
        assert len(states) == 2 and "Mark" in str(states[1]["_action"])
        assert "b |-> <<4, 5>>" in str(states[1]["meta"])
        assert_raises_value_error(
            lambda s=sample + sample: parse_tlc_tool_trace(s),
            "concatenated TLC traces",
        )

    for bad_label, bad_tlc in (
        ("liveness 2122", "@!@!@STARTMSG 2122:0 @!@!@\nBack to state 1\n@!@!@ENDMSG 2122 @!@!@\n"),
        (
            "missing _action",
            "@!@!@STARTMSG 2217:4 @!@!@\n1:\nx = 0\n@!@!@ENDMSG 2217 @!@!@\n"
            "@!@!@STARTMSG 2217:4 @!@!@\n2:\nx = 1\n@!@!@ENDMSG 2217 @!@!@\n",
        ),
        (
            "state gap",
            "@!@!@STARTMSG 2217:4 @!@!@\n1:\n/\\ x = 0\n/\\ _action = \"NONE\"\n@!@!@ENDMSG 2217 @!@!@\n"
            "@!@!@STARTMSG 2217:4 @!@!@\n3:\n/\\ x = 2\n/\\ _action = [name |-> \"M\", args |-> <<>>]\n@!@!@ENDMSG 2217 @!@!@\n",
        ),
        (
            "truncated prefix",
            "@!@!@STARTMSG 2217:4 @!@!@\n2:\n/\\ x = 1\n/\\ _action = [name |-> \"M\", args |-> <<>>]\n@!@!@ENDMSG 2217 @!@!@\n",
        ),
        (
            "duplicate key",
            "@!@!@STARTMSG 2217:4 @!@!@\n1:\n/\\ x = 0\n/\\ x = 1\n/\\ _action = \"NONE\"\n@!@!@ENDMSG 2217 @!@!@\n",
        ),
        (
            "difftrace omitted var",
            "@!@!@STARTMSG 2217:4 @!@!@\n1:\n/\\ x = 0\n/\\ y = 1\n/\\ _action = \"NONE\"\n@!@!@ENDMSG 2217 @!@!@\n"
            "@!@!@STARTMSG 2217:4 @!@!@\n2:\n/\\ x = 1\n/\\ _action = [name |-> \"M\", args |-> <<>>]\n@!@!@ENDMSG 2217 @!@!@\n",
        ),
        (
            "truncated mid-trace frame missing ENDMSG",
            "@!@!@STARTMSG 2217:4 @!@!@\n1:\n/\\ x = 0\n/\\ _action = \"NONE\"\n"
            "@!@!@STARTMSG 2217:4 @!@!@\n2:\n/\\ x = 1\n/\\ _action = [name |-> \"M\", args |-> <<>>]\n@!@!@ENDMSG 2217 @!@!@\n",
        ),
        (
            "truncated final frame",
            "@!@!@STARTMSG 2217:4 @!@!@\n1:\n/\\ x = 0\n/\\ _action = \"NONE\"\n@!@!@ENDMSG 2217 @!@!@\n"
            "@!@!@STARTMSG 2217:4 @!@!@\n2:\n/\\ x = 1\n",
        ),
        (
            "reserved #meta key",
            "@!@!@STARTMSG 2217:4 @!@!@\n1:\n/\\ #meta = 0\n/\\ _action = \"NONE\"\n@!@!@ENDMSG 2217 @!@!@\n",
        ),
        (
            "non-record _action on state 2",
            "@!@!@STARTMSG 2217:4 @!@!@\n1:\n/\\ x = 0\n/\\ _action = \"NONE\"\n@!@!@ENDMSG 2217 @!@!@\n"
            "@!@!@STARTMSG 2217:4 @!@!@\n2:\n/\\ x = 1\n/\\ _action = \"BOGUS\"\n@!@!@ENDMSG 2217 @!@!@\n",
        ),
    ):
        assert_raises_value_error(
            lambda s=bad_tlc: parse_tlc_tool_trace(s), bad_label
        )

    # 3. Verify Kani concrete_vals extraction (and empty block rejection).
    kani_sample = (
        "let concrete_vals: Vec<Vec<u8>> = vec![\n"
        "  vec![0, 0, 0, 0, 0, 0, 0, 0],\n"
        "  vec![4, 0, 0, 0, 0, 0, 0, 0],\n"
        "];\n"
    )
    vals = extract_kani_concrete_vals(kani_sample)
    assert [int.from_bytes(v, "little") for v in vals] == [0, 4]
    assert_raises_value_error(
        lambda: extract_kani_concrete_vals("let concrete_vals: Vec<Vec<u8>> = vec![];"),
        "empty Kani concrete_vals",
    )
    assert_raises_value_error(
        lambda: extract_kani_concrete_vals(
            "let concrete_vals: Vec<Vec<u8>> = vec![vec![0], vec![1, 2];"
        ),
        "truncated second inner vec!",
    )

    # 4. Verify four-axis composition and mirrored negative controls.
    proto_sha = tlc_rec["subject"]["spec_digest"]
    rust1_sha = "sha256:" + hashlib.sha256(b"rust-impl-1").hexdigest()
    rust2_sha = "sha256:" + hashlib.sha256(b"rust-impl-2").hexdigest()
    never_sha = "sha256:" + hashlib.sha256(b"never-checked-proto").hexdigest()
    lean_rec = {
        "kind": "lean_receipt",
        "property": "HandlerRefinement",
        "subject": {"spec_digest": rust1_sha, "target": "implementation"},
        "coverage": {"kind": "universal"},
        "trust": {"components": [LEAN_KERNEL_COMPONENT]},
        "spec_link": {
            "kind": "refines",
            "from": rust1_sha,
            "to": proto_sha,
            "link_ref": "receipt:lease_refinement",
        },
        "non_vacuity": {
            "habitation": {"status": "shown"},
            "discrimination": {"status": "shown"},
        },
    }
    comp = combine_composite(
        "MutualExclusion", [tlc_rec, lean_rec], require_discrimination=True
    )
    assert comp["target"] == "implementation"
    assert comp["subject_digest"] == rust1_sha
    assert comp["coverage"] == "exhaustive_within"
    assert comp["is_kernel_checked"] is False

    # Negative controls mirroring src/evidence.rs.
    for bad_comp in (
        "cbmc, lean-kernel", "lean-kernel\u200b", "lean-kernel.", "lean_kernel",
        "lean--kernel", "leankernel", "lean-kernel-", "-lean-kernel",
        "x@lean-kernel", "lean-kernel-4.9.0", "lean-kernel4", "lean4-kernel",
        "lean-kernel-v4", "1ean-kernel", "lean-kerne1", "lean@kernel",
        "1ean4-kernel", "lean4-kerne1", "lean-v4-kernel",
    ):
        assert_raises_value_error(
            lambda c=bad_comp: validate_external_record(
                {**tlc_rec, "trust": {"components": [c]}},
                require_discrimination=False,
            ),
            f"near-miss kernel identity {bad_comp!r}",
        )
    for lbl, bad_rec in (
        ("adapter lean-kernel", {**tlc_rec, "tool": {**tlc_rec["tool"], "adapter": LEAN_KERNEL_COMPONENT}}),
        ("tool lean@kernel split", {**tlc_rec, "tool": {**tlc_rec["tool"], "name": "lean", "version": "kernel"}}),
        ("tool.name traversal", {**tlc_rec, "tool": {**tlc_rec["tool"], "name": "/".join(["..", "..", "etc"])}}),
        ("tool.name trailing newline", {**tlc_rec, "tool": {**tlc_rec["tool"], "name": "tlc\n"}}),
        ("adapter leading @", {**tlc_rec, "tool": {**tlc_rec["tool"], "adapter": "@bad"}}),
        ("tool.version comma spoof", {**tlc_rec, "tool": {**tlc_rec["tool"], "version": "2.15, lean-kernel"}}),
        ("exporter comma spoof", {**tlc_rec, "spec_link": {**tlc_rec["spec_link"], "exporter": "x, lean-kernel"}}),
        ("property spoof", {**tlc_rec, "claim": {**tlc_rec["claim"], "property": "P holds as checked by lean-kernel"}}),
        ("bounds key spoof", {**tlc_rec, "coverage": {"kind": "exhaustive_within", "bounds": {"N, lean-kernel": 1}}}),
        ("generator spoof", {**tlc_rec, "coverage": {"kind": "sampled", "samples": 10, "generators": ["proptest, lean-kernel"], "sampled_kind": "runtime_checks", "bounds": {}}}),
        ("unchecked clause spoof", {**tlc_rec, "claim": {**tlc_rec["claim"], "clauses_unchecked": [{"clause": "c, lean-kernel", "reason": "not_lowered"}]}}),
        ("non-64-hex spec_digest", {**tlc_rec, "subject": {**tlc_rec["subject"], "spec_digest": "sha256:proto1"}, "spec_link": {"kind": "same_spec", "digest": "sha256:proto1"}}),
        ("non-digest source hash", {**tlc_rec, "subject": {**tlc_rec["subject"], "sources": [{"path": "src/lease.rs", "sha256": "not-a-digest"}]}}),
        ("abs source path", {**tlc_rec, "subject": {**tlc_rec["subject"], "sources": [{"path": "/etc/passwd", "sha256": proto_sha}]}}),
        ("zero samples pass", {**tlc_rec, "coverage": {"kind": "sampled", "samples": 0, "generators": ["proptest"], "sampled_kind": "runtime_checks", "bounds": {}}}),
        ("model_only proposing tier", {**tlc_rec, "proposed_tier": "ExternallyChecked"}),
        ("extra kind spoof key", {**tlc_rec, "kind": "lean_receipt"}),
        ("invalid subject.target", {**tlc_rec, "subject": {**tlc_rec["subject"], "target": "model"}}),
        ("invalid outcome", {**tlc_rec, "outcome": "unknown"}),
        ("invalid replay_status", {**tlc_rec, "outcome": "violated", "replay_status": "maybe"}),
        ("invalid sampled_kind", {**tlc_rec, "coverage": {"kind": "sampled", "samples": 1, "generators": ["proptest"], "sampled_kind": "bogus", "bounds": {}}}),
        ("string-for-list trust.components", {**tlc_rec, "trust": {"components": "leankernel"}}),
        ("string-for-list generators", {**tlc_rec, "coverage": {"kind": "sampled", "samples": 1, "generators": "leankernel", "sampled_kind": "runtime_checks", "bounds": {}}}),
        ("bool samples", {**tlc_rec, "coverage": {"kind": "sampled", "samples": True, "generators": ["proptest"], "sampled_kind": "runtime_checks", "bounds": {}}}),
        ("invalid state_projection", {**tlc_rec, "subject": {**tlc_rec["subject"], "state_projection": "bogus"}}),
        ("malformed clauses_unchecked dict", {**tlc_rec, "claim": {**tlc_rec["claim"], "clauses_unchecked": [{"bad": 1}]}}),
        ("duplicate subject.sources path", {**tlc_rec, "subject": {**tlc_rec["subject"], "sources": [tlc_rec["subject"]["sources"][0], {"path": "src/lease.rs", "sha256": proto_sha}]}}),
        ("passing record with replay_status", {**tlc_rec, "replay_status": "reproduced"}),
        ("invalid subject.kind", {**tlc_rec, "subject": {**tlc_rec["subject"], "kind": "bad kind!"}}),
        ("non-string spec_link exporter", {**tlc_rec, "spec_link": {**tlc_rec["spec_link"], "exporter": 123}}),
    ):
        assert_raises_value_error(
            lambda r=bad_rec: validate_external_record(r, require_discrimination=False),
            lbl,
        )
    for lbl, prop, parts, req_disc in (
        ("unrelated composite property", "MemorySafetyOfWholeCrate", [tlc_rec, lean_rec], True),
        ("violated external record", "MutualExclusion", [{**tlc_rec, "outcome": "violated", "replay_status": "reproduced"}], False),
        ("external masquerading as lean_receipt", "MutualExclusion", [{**tlc_rec, "kind": "lean_receipt", "property": "MutualExclusion"}], False),
        ("vacuous lean receipt", "HandlerRefinement", [{**lean_rec, "spec_link": {"kind": "same_spec", "digest": rust1_sha}, "non_vacuity": {"habitation": {"status": "not_shown"}, "discrimination": {"status": "not_shown"}}}], True),
        ("mixed second impl & dangling refines", "MutualExclusion", [tlc_rec, lean_rec, {**lean_rec, "subject": {"spec_digest": rust2_sha, "target": "implementation"}, "spec_link": {"kind": "refines", "from": rust2_sha, "to": never_sha, "link_ref": "receipt:dangling"}}], True),
        ("bare undischarged refines", "HandlerRefinement", [lean_rec], True),
    ):
        assert_raises_value_error(
            lambda p=prop, ps=parts, rd=req_disc: combine_composite(p, ps, require_discrimination=rd),
            lbl,
        )


def main() -> int:
    rust_status = run_rustc_tests_if_available()
    run_golden_and_conformance_checks()
    print(f"external-fv-tool-interop CI OK (rust={rust_status}, goldens=passed)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
