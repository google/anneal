#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Fast deterministic check for CI manifests, workflows, and theory bundle paths.

Requires PyYAML (`workflow_yaml.load_workflow_yaml`), available in both the
repo's pinned CI Python environment and GitHub `ubuntu-latest` runners.
"""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
import json
from pathlib import Path
import re
import sys
import tomllib

CI_DIR = Path(__file__).resolve().parent
REPO_ROOT = CI_DIR.parent
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

try:
    from workflow_yaml import load_workflow_yaml  # noqa: E402
except ModuleNotFoundError as exc:  # pragma: no cover - defensive fallback
    load_workflow_yaml = None  # type: ignore[assignment]
    _YAML_IMPORT_ERR = str(exc)
else:
    _YAML_IMPORT_ERR = ""

SHA_PIN_RE = re.compile(r"@[0-9a-f]{40}$")
DOCKER_DIGEST_RE = re.compile(r"@sha256:[0-9a-f]{64}$")
CANDIDATE_LEAN_PATH_RE = re.compile(
    r"^trusted/lean/Trusted/(?!Vetted/|Vetted\.lean$)(?:[A-Za-z][A-Za-z0-9_]*/)*"
    r"[A-Za-z][A-Za-z0-9_]*\.lean$"
)
# All PR-, review-, comment-, merge-group-, and workflow_run-triggered events
# governed by the repository least-privilege workflow policy.
RESTRICTED_TRIGGER_EVENTS = frozenset({
    "pull_request",
    "pull_request_target",
    "pull_request_review",
    "pull_request_review_comment",
    "workflow_run",
    "merge_group",
    "issue_comment",
})
@dataclass(frozen=True)
class _JobPermPolicy:
    allowed_events: frozenset[str]
    main_only_events: frozenset[str]
    allowed_wr_workflows: frozenset[str]
    max_scopes: dict[str, str]


# Per-(workflow, job) trigger-bound maximum permission ceilings for restricted
# workflows. Elevated scopes apply ONLY when every trigger event in `on:` is in
# `allowed_events`, every event in `main_only_events` restricts `branches:
# [main]` (without `branches-ignore`, `tags`, or `tags-ignore`), and any
# `workflow_run` trigger specifies a non-empty `workflows` list that is a
# subset of `allowed_wr_workflows`. Adding an unapproved trigger, unapproved
# upstream `workflow_run` source, tag push, or non-`main` branch revokes
# elevated scopes and falls back to the default ceiling.
#
# Pre-existing baseline disclosure for `.github/workflows/docs.yml`:
# `AGENTS.md` Pass 2 enumerates `ci-core-pr`, `ci-core-trusted`,
# `ci-review-signal`, and `ci-review-rerun`, whereas the pre-existing
# `docs.yml` (`workflow_run` of `CI (Trusted)` / `Anneal Performance Tracking`
# on `branches: [main]`) is not yet listed there. Its existing scopes
# (`coordinate`: `actions: read`; `deploy`: `pages: write`, `id-token: write`)
# are pinned strictly to those trusted upstream workflows and `branches:
# [main]` here and explicitly disclosed in the commit body and Review Receipt
# rather than relaxing PR triggers or editing `AGENTS.md`.
WORKFLOW_JOB_PERM_POLICIES: dict[tuple[str, str], _JobPermPolicy] = {
    (".github/workflows/ci-pr.yml", "ci-pr"): _JobPermPolicy(
        allowed_events=frozenset({"pull_request"}),
        main_only_events=frozenset(),
        allowed_wr_workflows=frozenset(),
        max_scopes={
            "contents": "read",
            "packages": "read",
        },
    ),
    (".github/workflows/ci-trusted.yml", "ci-trusted"): _JobPermPolicy(
        allowed_events=frozenset({"merge_group", "push"}),
        main_only_events=frozenset({"push"}),
        allowed_wr_workflows=frozenset(),
        max_scopes={
            "contents": "read",
            "id-token": "write",
            "packages": "write",
        },
    ),
    # Lists a fork PR's reviews to require a code owner's approval.
    (".github/workflows/anneal-pr-hygiene.yml", "pr-hygiene"): _JobPermPolicy(
        allowed_events=frozenset({"pull_request", "merge_group"}),
        main_only_events=frozenset(),
        allowed_wr_workflows=frozenset(),
        max_scopes={
            "contents": "read",
            "pull-requests": "read",
        },
    ),
    (".github/workflows/ci-review-rerun.yml", "rerun"): _JobPermPolicy(
        allowed_events=frozenset({"workflow_run"}),
        main_only_events=frozenset(),
        allowed_wr_workflows=frozenset({"CI Review Signal"}),
        max_scopes={
            "actions": "write",
            "contents": "read",
            "pull-requests": "read",
        },
    ),
    (".github/workflows/ci-review-signal.yml", "signal"): _JobPermPolicy(
        allowed_events=frozenset({"pull_request_review"}),
        main_only_events=frozenset(),
        allowed_wr_workflows=frozenset(),
        max_scopes={},
    ),
    (".github/workflows/docs.yml", "coordinate"): _JobPermPolicy(
        allowed_events=frozenset({"workflow_run"}),
        main_only_events=frozenset({"workflow_run"}),
        allowed_wr_workflows=frozenset({"CI (Trusted)", "Anneal Performance Tracking"}),
        max_scopes={
            "actions": "read",
            "contents": "read",
        },
    ),
    (".github/workflows/docs.yml", "deploy"): _JobPermPolicy(
        allowed_events=frozenset({"workflow_run"}),
        main_only_events=frozenset({"workflow_run"}),
        allowed_wr_workflows=frozenset({"CI (Trusted)", "Anneal Performance Tracking"}),
        max_scopes={
            "contents": "read",
            "id-token": "write",
            "pages": "write",
        },
    ),
}
PERM_RANK = {"none": 0, "read": 1, "write": 2}


def _policy_triggers_match(doc: dict, events: set[str], policy: _JobPermPolicy) -> bool:
    if not events or not events.issubset(policy.allowed_events):
        return False
    on_val = doc.get("on")
    for ev in policy.main_only_events & events:
        if not isinstance(on_val, dict):
            return False
        ev_cfg = on_val.get(ev)
        if not isinstance(ev_cfg, dict):
            return False
        if any(k in ev_cfg for k in ("branches-ignore", "tags", "tags-ignore")):
            return False
        if ev_cfg.get("branches") != ["main"]:
            return False
    if "workflow_run" in events:
        if not policy.allowed_wr_workflows or not isinstance(on_val, dict):
            return False
        wr_cfg = on_val.get("workflow_run")
        if not isinstance(wr_cfg, dict):
            return False
        wr_wfs = wr_cfg.get("workflows")
        if (
            not isinstance(wr_wfs, list)
            or not wr_wfs
            or not all(isinstance(w, str) and w.strip() for w in wr_wfs)
        ):
            return False
        if not set(wr_wfs).issubset(policy.allowed_wr_workflows):
            return False
    return True


def _resolve_in_repo(repo_abs: Path, rel_str: str) -> tuple[Path | None, str | None]:
    """Validate `rel_str` is a relative path that resolves inside `repo_abs`."""
    p = Path(rel_str)
    if p.is_absolute() or ".." in p.parts:
        return None, f"path must be repo-relative without traversal: `{rel_str}`"
    cand = (repo_abs / p).resolve()
    try:
        cand.relative_to(repo_abs)
    except ValueError:
        return None, f"path escapes repository root: `{rel_str}`"
    return cand, None


def _workflow_events(doc: dict) -> set[str]:
    on_val = doc.get("on")
    if isinstance(on_val, str):
        return {on_val.strip()}
    if isinstance(on_val, list):
        return {str(e).strip() for e in on_val if isinstance(e, str)}
    if isinstance(on_val, dict):
        return {str(k).strip() for k in on_val.keys()}
    return set()


def _validate_action_uses(
    rel: str,
    loc: str,
    target: object,
    repo_abs: Path,
    errors: list[str],
    discovered_actions: deque[Path],
    discovered_workflows: deque[Path],
) -> None:
    if not isinstance(target, str) or not target.strip():
        errors.append(f"{rel} ({loc}): `uses` must be a non-empty string")
        return
    t = target.strip()
    if t.startswith("./"):
        act_abs, act_err = _resolve_in_repo(repo_abs, t)
        if act_err:
            errors.append(f"{rel} ({loc}): local action {act_err}")
            return
        if act_abs is None or not act_abs.exists():
            errors.append(f"{rel} ({loc}): local action path missing: `{t}`")
            return
        if act_abs.is_dir():
            manifest = None
            for fname in ("action.yml", "action.yaml"):
                cand = act_abs / fname
                if cand.is_file():
                    manifest = cand
                    break
            if manifest is None:
                errors.append(
                    f"{rel} ({loc}): local action directory `{t}` missing action.yml/action.yaml"
                )
            else:
                discovered_actions.append(manifest)
        elif act_abs.is_file():
            if act_abs.suffix in (".yml", ".yaml"):
                rel_local = act_abs.relative_to(repo_abs).as_posix()
                if rel_local.startswith(".github/workflows/"):
                    discovered_workflows.append(act_abs)
                else:
                    discovered_actions.append(act_abs)
        return
    if t.startswith("docker://"):
        if not DOCKER_DIGEST_RE.search(t):
            errors.append(
                f"{rel} ({loc}): unpinned docker action `{t}` "
                "(must pin `@sha256:<64-char digest>`)"
            )
        return
    if not SHA_PIN_RE.search(t):
        errors.append(
            f"{rel} ({loc}): unpinned workflow action `{t}` "
            "(must pin 40-char commit SHA)"
        )


def _check_workflow_file(
    wf: Path,
    repo_abs: Path,
    errors: list[str],
    discovered_actions: deque[Path],
    discovered_workflows: deque[Path],
) -> None:
    try:
        rel = wf.resolve().relative_to(repo_abs).as_posix()
    except ValueError:
        errors.append(f"{wf.name}: workflow symlink escapes repository root")
        return
    if load_workflow_yaml is None:
        errors.append(f"{rel}: PyYAML unavailable ({_YAML_IMPORT_ERR})")
        return
    try:
        doc = load_workflow_yaml(wf.read_text(encoding="utf-8"))
    except Exception as exc:
        errors.append(f"{rel}: YAML parse error: {exc}")
        return
    if not isinstance(doc, dict):
        errors.append(f"{rel}: workflow root must be a YAML mapping")
        return

    if "permissions" not in doc:
        errors.append(f"{rel}: missing top-level `permissions:` declaration")
        top_perms = None
    else:
        top_perms = doc["permissions"]
        if not isinstance(top_perms, dict):
            errors.append(
                f"{rel}: top-level `permissions` must be a mapping, got {top_perms!r}"
            )

    events = _workflow_events(doc)
    is_restricted = bool(events & RESTRICTED_TRIGGER_EVENTS)
    if is_restricted and isinstance(top_perms, dict) and top_perms:
        errors.append(
            f"{rel}: restricted-trigger workflow must declare top-level "
            f"`permissions: {{}}`, got {top_perms!r}"
        )

    jobs = doc.get("jobs")
    if jobs is not None and not isinstance(jobs, dict):
        errors.append(f"{rel}: `jobs` must be a YAML mapping")
        return
    for job_id, job_cfg in (jobs or {}).items():
        if not isinstance(job_cfg, dict):
            errors.append(f"{rel}: job `{job_id}` must be a YAML mapping")
            continue
        if "uses" in job_cfg:
            _validate_action_uses(
                rel,
                f"jobs.{job_id}.uses",
                job_cfg["uses"],
                repo_abs,
                errors,
                discovered_actions,
                discovered_workflows,
            )

        if "permissions" in job_cfg:
            jperms = job_cfg["permissions"]
            if not isinstance(jperms, dict):
                errors.append(
                    f"{rel}: job `{job_id}` `permissions` must be a mapping, got {jperms!r}"
                )
            elif is_restricted:
                policy = WORKFLOW_JOB_PERM_POLICIES.get((rel, str(job_id)))
                if policy is None:
                    ceilings: dict[str, str] = {"contents": "read"}
                elif _policy_triggers_match(doc, events, policy):
                    ceilings = policy.max_scopes
                else:
                    ceilings = {} if not policy.max_scopes else {"contents": "read"}
                for scope, level in jperms.items():
                    if not isinstance(level, str) or level not in PERM_RANK:
                        errors.append(
                            f"{rel}: job `{job_id}` invalid permission `{scope}: {level}`"
                        )
                        continue
                    if level == "none":
                        continue
                    max_level = ceilings.get(str(scope))
                    if max_level is None or PERM_RANK[level] > PERM_RANK[max_level]:
                        errors.append(
                            f"{rel}: restricted-trigger job `{job_id}` exceeds allowed "
                            f"least-privilege scope with `{scope}: {level}`"
                        )

        steps = job_cfg.get("steps")
        if steps is not None and not isinstance(steps, list):
            errors.append(f"{rel}: job `{job_id}` `steps` must be a YAML sequence")
            continue
        for idx, step in enumerate(steps or []):
            if not isinstance(step, dict):
                errors.append(f"{rel}: job `{job_id}` steps[{idx}] must be a YAML mapping")
                continue
            if "uses" in step:
                _validate_action_uses(
                    rel,
                    f"jobs.{job_id}.steps[{idx}].uses",
                    step["uses"],
                    repo_abs,
                    errors,
                    discovered_actions,
                    discovered_workflows,
                )


def _check_action_file(
    act: Path,
    repo_abs: Path,
    errors: list[str],
    discovered_actions: deque[Path],
    discovered_workflows: deque[Path],
) -> None:
    try:
        rel = act.resolve().relative_to(repo_abs).as_posix()
    except ValueError:
        errors.append(f"{act.name}: action symlink escapes repository root")
        return
    if load_workflow_yaml is None:
        errors.append(f"{rel}: PyYAML unavailable ({_YAML_IMPORT_ERR})")
        return
    try:
        doc = load_workflow_yaml(act.read_text(encoding="utf-8"))
    except Exception as exc:
        errors.append(f"{rel}: YAML parse error: {exc}")
        return
    if not isinstance(doc, dict):
        errors.append(f"{rel}: action root must be a YAML mapping")
        return
    runs = doc.get("runs")
    if not isinstance(runs, dict):
        return
    img = runs.get("image")
    if isinstance(img, str) and img.strip().startswith("docker://"):
        _validate_action_uses(
            rel, "runs.image", img, repo_abs, errors, discovered_actions, discovered_workflows
        )
    steps = runs.get("steps")
    if steps is not None and not isinstance(steps, list):
        errors.append(f"{rel}: `runs.steps` must be a YAML sequence")
        return
    for idx, step in enumerate(steps or []):
        if not isinstance(step, dict):
            errors.append(f"{rel}: runs.steps[{idx}] must be a YAML mapping")
            continue
        if "uses" in step:
            _validate_action_uses(
                rel,
                f"runs.steps[{idx}].uses",
                step["uses"],
                repo_abs,
                errors,
                discovered_actions,
                discovered_workflows,
            )


def _is_valid_command(cmd: object) -> bool:
    if isinstance(cmd, str):
        return bool(cmd.strip())
    if isinstance(cmd, list):
        return bool(cmd) and all(isinstance(part, str) and bool(part.strip()) for part in cmd)
    return False


def check_repo(repo_root: Path) -> list[str]:
    errors: list[str] = []
    repo_abs = repo_root.resolve()

    # 1. Validate ci/checks.toml structure, unique IDs, and referenced paths.
    checks_toml = repo_root / "ci" / "checks.toml"
    if not checks_toml.is_file():
        errors.append("missing ci/checks.toml")
    else:
        try:
            cfg = tomllib.loads(checks_toml.read_text(encoding="utf-8"))
        except Exception as exc:
            errors.append(f"ci/checks.toml parse error: {exc}")
            cfg = None
        if cfg is not None and not isinstance(cfg, dict):
            errors.append("ci/checks.toml root must be a table")
            cfg = None
        if isinstance(cfg, dict) and cfg.get("schema_version") == 2:
            raw_checks_v2 = cfg.get("checks")
            if not isinstance(raw_checks_v2, dict) or not raw_checks_v2:
                errors.append("ci/checks.toml (v2) must define a non-empty `checks` table")
                raw_checks_v2 = {}
            for cid, entry in raw_checks_v2.items():
                if not isinstance(entry, dict):
                    errors.append(f"ci/checks.toml check `{cid}` must be a table")
                    continue
                if not _is_valid_command(entry.get("command")):
                    errors.append(
                        f"ci/checks.toml check `{cid}` missing non-empty command"
                    )
            repo_tbl = cfg.get("repo")
            if isinstance(repo_tbl, dict):
                twf = repo_tbl.get("trusted_workflow_path")
                if not isinstance(twf, str) or not twf.strip():
                    errors.append("ci/checks.toml `repo.trusted_workflow_path` missing")
                else:
                    twf_abs, twf_err = _resolve_in_repo(repo_abs, twf.strip())
                    if twf_err:
                        errors.append(f"ci/checks.toml trusted_workflow_path {twf_err}")
                    elif twf_abs is not None and not twf_abs.is_file():
                        errors.append(f"ci/checks.toml trusted_workflow_path missing: {twf}")
            tcb_tbl = cfg.get("tcb")
            if not isinstance(tcb_tbl, dict) or not tcb_tbl.get("owner_user_ids"):
                errors.append("ci/checks.toml `tcb.owner_user_ids` must be non-empty")
            envs = cfg.get("envs")
            if not isinstance(envs, dict) or not envs:
                errors.append("ci/checks.toml `envs` must be a non-empty table")
            else:
                for env_name, env_cfg in envs.items():
                    if not isinstance(env_cfg, dict):
                        errors.append(f"ci/checks.toml env `{env_name}` must be a table")
                        continue
                    df = env_cfg.get("dockerfile")
                    if not isinstance(df, str) or not df.strip():
                        errors.append(
                            f"ci/checks.toml env `{env_name}` dockerfile "
                            "must be a non-empty string"
                        )
                        continue
                    df_abs, df_err = _resolve_in_repo(repo_abs, df.strip())
                    if df_err:
                        errors.append(f"ci/checks.toml env `{env_name}` dockerfile {df_err}")
                    elif df_abs is not None and not df_abs.is_file():
                        errors.append(f"ci/checks.toml env `{env_name}` dockerfile missing: {df}")
        elif isinstance(cfg, dict):
            raw_checks = cfg.get("checks")
            if not isinstance(raw_checks, list) or not raw_checks:
                errors.append("ci/checks.toml must define a non-empty `checks` array")
                raw_checks = []
            seen_ids: set[str] = set()
            for idx, entry in enumerate(raw_checks):
                if not isinstance(entry, dict):
                    errors.append(f"ci/checks.toml checks[{idx}] must be a table")
                    continue
                raw_id = entry.get("id")
                cid = raw_id.strip() if isinstance(raw_id, str) else ""
                if not cid:
                    errors.append(f"ci/checks.toml checks[{idx}] missing non-empty string id")
                    continue
                if cid in seen_ids:
                    errors.append(f"ci/checks.toml duplicate check id: {cid}")
                seen_ids.add(cid)
                if not _is_valid_command(entry.get("command")):
                    errors.append(
                        f"ci/checks.toml check `{cid}` missing non-empty command"
                    )

            tcb_tbl = cfg.get("tcb")
            if tcb_tbl is not None and not isinstance(tcb_tbl, dict):
                errors.append("ci/checks.toml `tcb` must be a table")
                tcb_tbl = {}
            tcb_caller = (tcb_tbl or {}).get("caller")
            if tcb_caller is not None and not isinstance(tcb_caller, dict):
                errors.append("ci/checks.toml `tcb.caller` must be a table")
                tcb_caller = {}
            raw_callers = (tcb_caller or {}).get("caller_workflows")
            if raw_callers is not None and (not isinstance(raw_callers, list) or not raw_callers):
                errors.append(
                    "ci/checks.toml `tcb.caller.caller_workflows` must be a non-empty array"
                )
                raw_callers = []
            for idx, wf_path in enumerate(raw_callers or []):
                if not isinstance(wf_path, str) or not wf_path.strip():
                    errors.append(
                        f"ci/checks.toml tcb.caller.caller_workflows[{idx}] "
                        "must be a non-empty string"
                    )
                    continue
                wf_abs, wf_err = _resolve_in_repo(repo_abs, wf_path.strip())
                if wf_err:
                    errors.append(f"ci/checks.toml caller_workflow {wf_err}")
                elif wf_abs is not None and not wf_abs.is_file():
                    errors.append(f"ci/checks.toml caller_workflow missing: {wf_path}")

            images = cfg.get("images")
            if images is not None and not isinstance(images, dict):
                errors.append("ci/checks.toml `images` must be a table")
            elif isinstance(images, dict):
                for img_name, img_cfg in images.items():
                    if not isinstance(img_cfg, dict):
                        errors.append(f"ci/checks.toml image `{img_name}` must be a table")
                        continue
                    df = img_cfg.get("dockerfile")
                    if not isinstance(df, str) or not df.strip():
                        errors.append(
                            f"ci/checks.toml image `{img_name}` dockerfile "
                            "must be a non-empty string"
                        )
                        continue
                    df_abs, df_err = _resolve_in_repo(repo_abs, df.strip())
                    if df_err:
                        errors.append(f"ci/checks.toml image `{img_name}` dockerfile {df_err}")
                    elif df_abs is not None and not df_abs.is_file():
                        errors.append(f"ci/checks.toml image `{img_name}` dockerfile missing: {df}")

            pins = cfg.get("pins")
            if pins is not None and not isinstance(pins, dict):
                errors.append("ci/checks.toml `pins` must be a table")
            elif isinstance(pins, dict):
                for pin_name, pin_cfg in pins.items():
                    if not isinstance(pin_cfg, dict):
                        errors.append(f"ci/checks.toml pin `{pin_name}` must be a table")
                        continue
                    pp = pin_cfg.get("path")
                    if not isinstance(pp, str) or not pp.strip():
                        errors.append(
                            f"ci/checks.toml pin `{pin_name}` path must be a non-empty string"
                        )
                        continue
                    pp_abs, pp_err = _resolve_in_repo(repo_abs, pp.strip())
                    if pp_err:
                        errors.append(f"ci/checks.toml pin `{pin_name}` {pp_err}")
                    elif pp_abs is not None and not pp_abs.exists():
                        errors.append(f"ci/checks.toml pin `{pin_name}` path missing: {pp}")

    # 2. Validate workflows and composite/local actions recursively via YAML.
    pending_workflows: deque[Path] = deque()
    pending_actions: deque[Path] = deque()
    seen_workflows: set[Path] = set()
    seen_actions: set[Path] = set()

    wf_dir = repo_root / ".github" / "workflows"
    if wf_dir.is_dir():
        for wf in sorted(list(wf_dir.glob("*.yml")) + list(wf_dir.glob("*.yaml"))):
            pending_workflows.append(wf)

    act_dir = repo_root / ".github" / "actions"
    if act_dir.is_dir():
        for act in sorted(
            list(act_dir.rglob("action.yml")) + list(act_dir.rglob("action.yaml"))
        ):
            pending_actions.append(act)

    while pending_workflows or pending_actions:
        while pending_workflows:
            wf = pending_workflows.popleft().resolve()
            if wf in seen_workflows:
                continue
            seen_workflows.add(wf)
            _check_workflow_file(wf, repo_abs, errors, pending_actions, pending_workflows)
        while pending_actions:
            act = pending_actions.popleft().resolve()
            if act in seen_actions:
                continue
            seen_actions.add(act)
            _check_action_file(act, repo_abs, errors, pending_actions, pending_workflows)

    # 3. Validate hashless v2 theory/bundle-manifest.json presence, schema,
    # ordering, duplicates, and regular source files.
    bm_path = repo_root / "theory" / "bundle-manifest.json"
    if bm_path.is_symlink() or not bm_path.is_file():
        errors.append("missing theory/bundle-manifest.json")
    else:
        try:
            bm = json.loads(bm_path.read_text(encoding="utf-8"))
        except Exception as exc:
            errors.append(f"theory/bundle-manifest.json parse error: {exc}")
            bm = None
        if bm is not None and not isinstance(bm, dict):
            errors.append("theory/bundle-manifest.json root must be a JSON object")
            bm = None
        if isinstance(bm, dict):
            extra_top = sorted(set(bm.keys()) - {"schema_version", "modules"})
            if extra_top:
                errors.append(
                    f"theory/bundle-manifest.json unexpected top-level keys: {', '.join(extra_top)}"
                )
            schema_ver = bm.get("schema_version")
            if type(schema_ver) is not int or schema_ver != 2:
                errors.append(
                    f"theory/bundle-manifest.json unsupported schema_version: {schema_ver!r} (expected 2)"
                )
            raw_mods = bm.get("modules")
            if not isinstance(raw_mods, list) or not raw_mods:
                errors.append("theory/bundle-manifest.json must define a non-empty `modules` array")
                raw_mods = []
            seen_mods: set[str] = set()
            prev_mp: str | None = None
            for idx, mod in enumerate(raw_mods):
                if not isinstance(mod, dict):
                    errors.append(f"theory/bundle-manifest.json modules[{idx}] must be a JSON object")
                    continue
                extra_keys = sorted(set(mod.keys()) - {"path"})
                if extra_keys:
                    errors.append(
                        f"theory/bundle-manifest.json modules[{idx}] unexpected keys "
                        f"(hashless v2 allows only `path`): {', '.join(extra_keys)}"
                    )
                raw_mp = mod.get("path")
                if not isinstance(raw_mp, str) or not raw_mp.strip():
                    errors.append(
                        f"theory/bundle-manifest.json modules[{idx}] missing non-empty string path"
                    )
                    continue
                mp = raw_mp.strip()
                mod_file, mod_err = _resolve_in_repo(repo_abs, mp)
                if mod_err:
                    errors.append(f"theory/bundle-manifest.json invalid module {mod_err}")
                    continue
                if mod_file is None:
                    continue
                norm_mp = mod_file.relative_to(repo_abs).as_posix()
                if norm_mp in seen_mods:
                    errors.append(f"theory/bundle-manifest.json duplicate module path: {norm_mp}")
                seen_mods.add(norm_mp)
                if prev_mp is not None and norm_mp < prev_mp:
                    errors.append(
                        f"theory/bundle-manifest.json unsorted module path: {norm_mp} precedes {prev_mp}"
                    )
                prev_mp = norm_mp
                raw_target = repo_abs / mp
                if raw_target.is_symlink() or not mod_file.is_file():
                    errors.append(f"theory/bundle-manifest.json missing module file: {mp}")
                    continue

    # 4. Validate trusted/lean/candidate-manifest.json presence, schema, and
    # path hygiene.
    cm_path = repo_root / "trusted" / "lean" / "candidate-manifest.json"
    if cm_path.is_symlink() or not cm_path.is_file():
        errors.append("missing or non-regular trusted/lean/candidate-manifest.json")
    else:
        try:
            cm = json.loads(cm_path.read_text(encoding="utf-8"))
        except Exception as exc:
            errors.append(f"trusted/lean/candidate-manifest.json parse error: {exc}")
            cm = None
        if cm is not None and not isinstance(cm, dict):
            errors.append("trusted/lean/candidate-manifest.json root must be a JSON object")
            cm = None
        if isinstance(cm, dict):
            extra_keys = sorted(set(cm.keys()) - {"schema_version", "modules"})
            if extra_keys:
                errors.append(
                    f"trusted/lean/candidate-manifest.json unexpected keys: {', '.join(extra_keys)}"
                )
            sv = cm.get("schema_version")
            if isinstance(sv, bool) or sv != 1:
                errors.append(
                    f"trusted/lean/candidate-manifest.json unsupported schema_version: {sv!r}"
                )
            raw_cmods = cm.get("modules")
            if not isinstance(raw_cmods, list):
                errors.append("trusted/lean/candidate-manifest.json must define a `modules` array")
                raw_cmods = []
            seen_cmods: set[str] = set()
            prev_cmod: str | None = None
            for idx, entry in enumerate(raw_cmods):
                if not isinstance(entry, str) or not entry:
                    errors.append(
                        f"trusted/lean/candidate-manifest.json modules[{idx}] must be a non-empty string"
                    )
                    continue
                if not CANDIDATE_LEAN_PATH_RE.fullmatch(entry):
                    errors.append(
                        f"trusted/lean/candidate-manifest.json invalid candidate path: `{entry}`"
                    )
                    continue
                if entry in seen_cmods:
                    errors.append(
                        f"trusted/lean/candidate-manifest.json duplicate module path: {entry}"
                    )
                seen_cmods.add(entry)
                if prev_cmod is not None and entry < prev_cmod:
                    errors.append(
                        f"trusted/lean/candidate-manifest.json unsorted module path: {entry} precedes {prev_cmod}"
                    )
                prev_cmod = entry
                cmod_file, cmod_err = _resolve_in_repo(repo_abs, entry)
                if cmod_err:
                    errors.append(f"trusted/lean/candidate-manifest.json invalid module {cmod_err}")
                    continue
                raw_target = repo_root / entry
                if raw_target.is_symlink() or cmod_file is None or not cmod_file.is_file():
                    errors.append(
                        f"trusted/lean/candidate-manifest.json missing or symlinked module file: {entry}"
                    )

    return errors


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Fast CI manifest and workflow hygiene checker")
    ap.add_argument("--repo-root", default=str(REPO_ROOT))
    args = ap.parse_args(argv)
    errs = check_repo(Path(args.repo_root).resolve())
    if errs:
        for e in errs:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1
    print("check_fast_manifest_hygiene: OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
