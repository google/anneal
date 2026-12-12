# GitHub Organization Required Workflow Check Runs Share `app_id = 15368` (`github-actions`) With Repo Workflows

## Summary

Live inspection of `google/zerocopy` commit `491825bcdbd10e1357c10658819c148da26a9cdd` (`merge_group` run `47713978111`, `"GitHub Actions Scan"`, `.github/workflows/github_actions_scan.yml`) shows that GitHub Organization Required Workflow jobs emit REST API check runs carrying **`app_id = 15368` and `app_slug = "github-actions"`** — the **exact same integration identity** used by ordinary repository-local `.github/workflows/*.yml` check runs.

Consequently, a GitHub ruleset `required_status_checks` entry pinning `(context, integration_id = 15368)` cannot distinguish an out-of-repo Organization Required Workflow check from a PR-modified repository workflow declaring the same job/step check name. Enforcement against PR workflow spoofing therefore depends strictly on the `workflows` ruleset rule itself executing out-of-repo, or on using an external GitHub App with a distinct `integration_id != 15368`.

## Applicability

- Observed on public repository `google/zerocopy` at commit `491825bcdbd10e1357c10658819c148da26a9cdd` via `https://api.github.com/repos/google/zerocopy/commits/{sha}/check-runs` (`2022-11-28` REST API).
- The inspected Organization Required Workflow run `47713978111` fired on `event = "merge_group"` (`head_branch = "gh-readonly-queue/main/pr-5224-36b64fb382e71373f6c3f72450d0efb4ff518928"`).
- Note that all 5 check runs inside `47713978111` had `conclusion = "skipped"` on this commit because path filtering skipped the scan jobs; the check-run emitter metadata (`app.id` and `app.slug`) is still populated on the check suite (`129005737865`).

## Findings

### 1. All Organization Required Workflow check runs and repo workflow check runs carry `app_id = 15368`

Basis: execution.

Matching job IDs from `GET /repos/google/zerocopy/actions/runs/47713978111/jobs` against `GET /repos/google/zerocopy/commits/491825bcdbd10e1357c10658819c148da26a9cdd/check-runs` yielded 36 total check runs partitioned cleanly into three groups:

| Category | Count | Check Run Names / IDs | `app_id` | `app_slug` | `check_suite_id` |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Org Required Workflow (`47713978111`, `.github/workflows/github_actions_scan.yml`) | 5 | `zizmor-config` (`146285914356`), `zizmor-output` (`146285865543`), `zizmor-upload` (`146285865425`), `check-changes` (`146285864816`), `zizmor-scan` (`146285864326`) | **`15368`** | **`"github-actions"`** | `129005737865` |
| Repository `.github/workflows/*.yml` jobs on same SHA | 30 | All 30 repo workflow check runs | **`15368`** | **`"github-actions"`** | various |
| Dedicated external GitHub App check run | 1 | `cla/google` (`146285854245`) | `42202` | `"google-cla"` | `129005734061` |

### 2. Implication for ruleset `required_status_checks` identity binding

Basis: derived (from `check-runs` execution output and GitHub ruleset status-check semantics).

Because `required_status_checks` identifies required checks by `(context, integration_id)` and both Organization Required Workflows and arbitrary repository-local `.github/workflows/*.yml` workflows report `integration_id = 15368`:
- If a check name `X` is enforced only via `required_status_checks(context="X", integration_id=15368)` without the organization `workflows` rule itself blocking merge when workflow `47713978111` fails (or without external checks), a PR modifying `.github/workflows/*.yml` can emit a passing check named `X` under `integration_id = 15368`.
- Unlike `cla/google` (`app_id = 42202`), an Organization Required Workflow does not expose an org-isolated check-run `integration_id` distinct from user-controlled `github-actions` workflows.

## Boundaries

- **not examined:** Whether Organization Required Workflow runs on `pull_request` or `pull_request_target` events, or on commits where all scan jobs finish with `conclusion = "success"` / `"failure"`, or check-suite details for non-public Enterprise Server (`GHES`) instances differ in any `app` sub-fields.
- **unknown:** How GitHub's server-side mergeability evaluator internally pairs a `workflows` rule failure with `check_suite_id` when an identically named repo job also emits `(context, 15368)` alongside an Organization Required Workflow; what is established is that the public REST `check-runs` `app.id` field does not disambiguate them.
- **known not to apply:** Does not limit dedicated third-party or first-party GitHub Apps (such as `google-cla` with `app_id = 42202`), whose check runs carry a unique `integration_id` unavailable to `.github/workflows/*.yml` `GITHUB_TOKEN` runs.

## Evidence

- Reproducible read-only probe script: [`support/probe_org_required_workflow_checkruns.py`](support/probe_org_required_workflow_checkruns.py)
- Live execution observed on `2026-12-12` via `gh api` against `google/zerocopy` commit `491825bcdbd10e1357c10658819c148da26a9cdd`:
  - `repos/google/zerocopy/actions/runs/47713978111`: `name = "GitHub Actions Scan"`, `path = ".github/workflows/github_actions_scan.yml"`, `event = "merge_group"`, `head_branch = "gh-readonly-queue/main/pr-5224-36b64fb382e71373f6c3f72450d0efb4ff518928"`.
  - `org_required_workflow_app_ids = [15368]`, `repo_actions_app_ids = [15368]`, `repo_actions_check_run_count = 30`, `other_check_runs = [{"id": 146285854245, "name": "cla/google", "app_id": 42202, "app_slug": "google-cla", "conclusion": "success"}]`.

## Revalidation

Run [`support/probe_org_required_workflow_checkruns.py`](support/probe_org_required_workflow_checkruns.py) against any repository and Organization Required Workflow `run_id`:

```console
python3 support/probe_org_required_workflow_checkruns.py --repo google/zerocopy --org-run-id 47713978111
```

If GitHub changes Organization Required Workflows to emit a dedicated App ID distinct from `15368`, `org_required_workflow_app_ids` will no longer equal `[15368]` or match `repo_actions_app_ids`.
