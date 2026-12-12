# GitHub Effective PR-Approver Population, RBAC Inheritance, and API Audit Boundaries

## Summary

Computing the exact set of actors who can approve a pull request, approve a deployment environment, bypass a branch/tag ruleset, or mutate repository governance on a GitHub organization repository cannot be done from `GET /repos/{owner}/{repo}/collaborators` alone and cannot be completed at all without organization-owner-level credentials:

1. **Seven Additive Authorization Channels Control Effective Approval & Bypass Power:** Effective permissions are the additive union of (a) direct collaborators (`write`/`maintain`/`admin` count toward `required_approving_review_count`; `read`/`triage`/`moderate` do not), (b) nested organization teams (where repository grants cascade strictly **parent-to-child** and any team maintainer can add arbitrary org members into the team), (c) Enterprise Teams (`PermissionGranter = EnterpriseTeam | Organization | Repository | Team`), (d) organization `default_repository_permission` (`write`/`admin` empowers every org member), (e) **custom repository roles** and **custom organization roles** (which can attach fine-grained privileges like `Bypass branch protections`, `Edit repository rules`, `Manage environments`, `Manage deploy keys`, or `Manage organization ref update rules and rulesets` on top of a `read` or `triage` base role so the holder never appears as legacy `admin`), (f) **GitHub Apps** (an App with `pull_requests: write` + `contents: write`—or `GITHUB_TOKEN` when `can_approve_pull_request_reviews` is enabled—can submit counting `APPROVED` reviews; Apps can bypass rulesets as `actor_type: "Integration"`, and participate in environments via Custom Deployment Protection Rules rather than `User | Team` required reviewers), and (g) writable **deploy keys** (`read_only: false`), which survive org member removal and can bypass rulesets whenever `actor_type: "DeployKey"` is configured.
2. **Repo-Admin Credentials Are Insufficient to Audit an Organization Repository:** Live read-only REST probes (`2026-12-12`) confirm that even a **Repository Admin** (without Org Owner / `admin:org`) receives `HTTP 404` on `GET /orgs/{org}/custom-repository-roles`, `GET /orgs/{org}/organization-roles`, `GET /orgs/{org}/installations`, and `GET /orgs/{org}/rulesets`, `HTTP 403` on `GET /orgs/{org}/audit-log`, and `HTTP 401` on `GET /repos/{owner}/{repo}/installation` (which requires a GitHub App JWT). Standard authenticated non-collaborators receive `HTTP 403` on `/collaborators` and `/actions/permissions/workflow`, `HTTP 404` on `/teams`, `/keys`, and `/rulesets/rule-suites`, and have `default_repository_permission` omitted from `GET /orgs/{org}` and `bypass_actors` omitted from `GET /repos/{owner}/{repo}/rulesets/{id}`. Any `--check-platform-drift` auditor must fail closed on missing visibility rather than treating `403`/`404` as empty sets.
3. **Hard API Diff Truncation, Stale-Approval Nuances, Cache Eviction, and the Historical Membership Gap:** `GET /repos/{o}/{r}/compare/{base}...{head}` caps `files[]` at **300 files** (shown on page 1 only) and defaults to 250 commits without pagination; `GET /repos/{o}/{r}/pulls/{n}/files` hard-caps at **3,000 files**; REST list endpoints require `per_page=100` + `Link: rel="next"` traversal and immutable numeric `id` keying (`login` is mutable). Stale-review dismissal tracks the PR diff and merge-base state (firing on new commits, `Update branch`, or base-branch / merge-base changes, while platform stack rebases and unchanged-diff updates behave distinctly from raw commit-SHA changes). GitHub Actions caches share a 10 GB per-repo LRU pool with 7-day unused eviction and cannot propagate PR caches into `merge_group`. Finally, GitHub exposes **current membership only**—there is no API to query effective approver or team membership at a past release timestamp $T$, and the org audit log retains web events for only **180 days** (GraphQL 90–120 days) and Git events for **7 days** unless streamed externally.

## Applicability

- **Specifications and documentation examined:**
  - `github/rest-api-description@0c949b6ae5e662b4f8bbb697f0a73bb543e400fc` (`descriptions/ghec/ghec.2026-03-10.json` and `descriptions/api.github.com/api.github.com.2026-03-10.json`, API version `2026-03-10`).
  - `github/docs@9fb65586695730468eb620cc391d312f00094793` (RBAC, teams, rulesets, protected branches, deployments, Actions cache, audit log docs, and `src/rest/data/ghec-2026-03-10/*.json` `progAccess` permission descriptors).
  - Live GitHub REST API v3 (`X-GitHub-Api-Version-Selected: 2022-11-28`) and GraphQL API v4 schema introspection observed on `2026-12-12` against public repositories (`google/anneal`, `rust-lang/rust`, `astral-sh/uv`, `octocat/Hello-World`), testing three distinct authorization tiers: Repo Admin (`google/anneal`), Repo Write collaborator (`rust-lang/rust`), and authenticated non-collaborator (`astral-sh/uv`, `octocat/Hello-World`).
- **Scope and companion reports:** Extends (without repeating) `github-rulesets-auditability-git-subtrees-and-crate-correspondence`, `github-ruleset-required-reviewers-environments-and-self-review`, `github-merge-group-workflow-origin-check-spoofing-and-review-deception`, and `github-actions-selection-tcb-cache-isolation-and-signed-remote-builders`. Custom repository roles, custom organization roles, Enterprise Teams, and `GET /orgs/{org}/audit-log` are gated to GitHub Enterprise Cloud (`ghec`) / GitHub Enterprise Server (`ghes`); plan availability differences between `fpt` and `ghec` are noted per surface.

## Findings

### 1. Exhaustive Effective PR-Approver, Deployment-Approver, and Ruleset-Bypass Channels

Basis: normative (`github/rest-api-description@0c949b6a`, GraphQL schema) + documentation (`github/docs@9fb65586`) + execution (live API probes `2026-12-12`).

GitHub computes effective repository access **additively** (`data/reusables/organizations/precedence-for-different-levels.md`): a user or integration holds the union of every grant across all seven paths below.

#### 1.1 Direct Collaborators and Role-to-Approval Mapping

- **Endpoint:** `GET /repos/{owner}/{repo}/collaborators?affiliation=all&per_page=100` (accepts `affiliation ∈ {outside, direct, all}`, default `all`; `permission ∈ {pull, triage, moderate, push, maintain, admin}`).
- **Who satisfies `required_approving_review_count`:** `data/tables/repository-roles.yml:36-40` distinguishes two separate actions:
  - *"Submit reviews on pull requests"*: `read, triage, moderate, write, maintain, admin` (any reader may submit an `APPROVED` review event in the UI/API).
  - *"Approve or request changes to a pull request with required reviews"*: strictly **`write, maintain, admin`** (`read`, `triage`, and `moderate` **cannot** satisfy required review counts).
- **`permissions` vs. `role_name` trap:** In `GET /repos/{owner}/{repo}/collaborators`, the `permissions` object (`{pull, triage, push, maintain, admin}`) reports **only legacy base-role booleans**; `role_name` reports the highest assigned role name—including custom repository role names. On `GET /repos/{owner}/{repo}/collaborators/{username}/permission`, legacy `permission` collapses `maintain → write` and `triage → read`. Checking only `permissions.admin` therefore misses non-admin custom roles holding `bypass_branch_protections` or `edit_repo_rules`.
- **GraphQL provenance enrichment:** GraphQL `RepositoryCollaboratorEdge` exposes `permission: RepositoryPermission!` (`ADMIN | MAINTAIN | WRITE | MODERATE | TRIAGE | READ`) **plus** `permissionSources: [PermissionSource]` where `PermissionSource.source: PermissionGranter!` is the union **`EnterpriseTeam | Organization | Repository | Team`**.

#### 1.2 Nested Organization Teams & Team-Maintainer Escalation

- **Endpoints:** `GET /repos/{owner}/{repo}/teams`, recursive `GET /orgs/{org}/teams/{team_slug}/teams` (child teams), and `GET /orgs/{org}/teams/{team_slug}/members?role=all`.
- **Inheritance direction (strictly parent → child):** `content/organizations/organizing-members-into-teams/about-teams.md:56-62` establishes that **child teams inherit their parent team's repository permissions** (never child-to-parent). If parent team $P$ has `write` access to repo $R$, every member of every transitive descendant team $C \prec P$ inherits `write` access to $R$ and can satisfy required PR approvals—even if $C$ itself is listed on $R$ with `read` or is not directly listed on `GET /repos/{owner}/{repo}/teams`.
- **`/members` response includes child-team members directly:** The `ghec.2026-03-10.json` specification for `GET /orgs/{org}/teams/{team_slug}/members` notes that the response includes members of child teams, with each item carrying `role ∈ {member, maintainer}` and `inherited: boolean` (`true` if inherited from a child team, `false` if direct). Still, explicit recursion via `/teams/{team_slug}/teams` is required to identify **child-team maintainers**.
- **Team-maintainer escalation (`assigning-the-team-maintainer-role-to-a-team-member.md:21-35`):** Any user with `role: "maintainer"` on team $T$ (or on any child team $C$ beneath a privileged parent team $P$) can **add any existing organization member** to that team, promote other members to team maintainer, and request child/parent nesting changes (except on IdP-synchronized teams, where team-maintainer assignment is disabled). Thus, every team maintainer of a write-capable team—or of any descendant of a write-capable team—effectively controls who in the entire organization can approve PRs on $R$.
- **Public-repo visibility caveat:** `GET /repos/{owner}/{repo}/teams` returns only teams that added the public repository explicitly and are visible to the caller (secret teams are omitted if the caller is not a member or org owner).

#### 1.3 Organization `default_repository_permission`

- **Endpoint:** `GET /orgs/{org}` (`organization-full` schema: `default_repository_permission ∈ {"none", "read", "write", "admin"}` or omitted/null).
- **Blast radius (`setting-base-permissions-for-an-organization.md:20-33`):** Applies to **all** current and future organization members across **all** organization repositories (does not apply to outside collaborators; internal repos have a minimum visibility floor of `read`). If set to `"write"` or `"admin"`, **every member of the organization** can approve required PR reviews on $R$ (and `"admin"` grants repository administration everywhere), overriding lower custom-role base roles because permissions are additive.

#### 1.4 Custom Repository Roles and Organization-Level Custom Roles

- **Endpoints (`ghec`):**
  - `GET /orgs/{org}/custom-repository-roles` (`githubCloudOnly: true`, up to 20 custom repo roles per org; `organization-custom-repository-role` schema: `base_role ∈ {read, triage, write, maintain}` + `permissions: string[]`).
  - `GET /orgs/{org}/organization-roles` + `GET /orgs/{org}/organization-roles/{role_id}/users` + `GET /orgs/{org}/organization-roles/{role_id}/teams` (`organization-role` schema: optional `base_role ∈ {read, triage, moderate, write, maintain, admin}` across **all current and future repositories in the org**, `source ∈ {Organization, Enterprise, Predefined}`, + `permissions: string[]`).
  - Enumerating valid permission slugs dynamically: `GET /orgs/{org}/repository-fine-grained-permissions` and `GET /orgs/{org}/organization-fine-grained-permissions`.
- **Stealth non-`admin` governance & bypass permissions (`data/reusables/organizations/additional-permissions.md`, `permissions-of-custom-organization-roles.md`):** Both custom repository roles and custom organization roles can attach critical repository privileges onto a low `base_role` (`read` or `triage`), making them invisible to naive `permissions.admin == true` checks:

| Role Scope | Fine-Grained Permission (Docs Title) | Governance / Bypass Capability Granted Without Legacy `admin` |
| :--- | :--- | :--- |
| Custom Repo Role / Custom Org Role | **Bypass branch protections** | Bypasses legacy branch protection rules unless *"Do not allow bypassing the above settings"* is enforced (`about-protected-branches.md:37, 162`). |
| Custom Repo Role / Custom Org Role | **Edit repository rules** | Creates, edits, or deletes repository rulesets and branch protection rules (`required-reviews-for-prs-summary.md`). |
| Custom Repo Role / Custom Org Role | **Manage environments (including environment secrets and variables)** | Modifies deployment environment `reviewers`, `can_admins_bypass`, `prevent_self_review`, and environment secrets (`ghec`). |
| Custom Repo Role / Custom Org Role | **Manage deploy keys** | Adds a writable (`read_only: false`) SSH deploy key to the repo. |
| Custom Repo Role / Custom Org Role | **Manage Actions general settings / secrets / runners** | Enables *"Allow GitHub Actions to create and approve pull requests"*, swaps runners, or mutates secrets (`ghec`). |
| Custom Repo Role / Custom Org Role | **Manage pull request merging settings / Push commits to protected branches / Create & Delete protected tags / Request a solo merge / Jump to the front of the queue** | Alters merge methods, pushes directly to protected branches (under legacy branch protection with `write` base role), or manipulates merge queue ordering. |
| Custom Org Role (org-wide) | **Manage organization ref update rules and rulesets** | Mutates organization-level rulesets across all repos (`permissions-of-custom-organization-roles.md:59`). |
| Custom Org Role (org-wide) | **Manage custom repository roles / Manage custom organization roles** | Escalates privileges of existing custom roles (though assigning org roles is separate). |

#### 1.5 GitHub Apps and `GITHUB_TOKEN` Across PR Reviews, Deployments, and Ruleset Bypass

| Surface | Can a GitHub App / `GITHUB_TOKEN` Act Here? | Exact Normative & Permission Conditions |
| :--- | :--- | :--- |
| **Submitting & counting PR `APPROVED` reviews** | **Yes, conditionally** | `POST /repos/{owner}/{repo}/pulls/{pull_number}/reviews` has `enabledForGitHubApps: true`, `serverToServer: true`, requiring `Pull requests: write`. Any App with `pull_requests: write` can post an `APPROVED` review; however, to **count toward `required_approving_review_count`**, GitHub ties counting approvals to repository **write** capability (`contents: write` in addition to `pull_requests: write`, subject to the standard rule that an App cannot approve its own PR or satisfy `require_last_push_approval` if it pushed last). Separately, `GITHUB_TOKEN` (App ID `15368`) can create/approve PRs only when `can_approve_pull_request_reviews: true` in `GET /repos/{owner}/{repo}/actions/permissions/workflow` (defaults to `false` on new personal repos; inherited from org settings on org repos). |
| **Approving Deployment Environment `required_reviewers`** | **No (for `User \| Team` required reviewers); Yes only for its own Custom Deployment Protection Rule** | OpenAPI `deployment-reviewer-type` enum is strictly `["User", "Team"]` and GraphQL `DeploymentReviewer` union is strictly `Team \| User`; a GitHub App cannot be added as a required reviewer. Furthermore, OpenAPI `ghec.2026-03-10.json` marks `POST /repos/{owner}/{repo}/actions/runs/{run_id}/pending_deployments` as **`enabledForGitHubApps: false`** *(source disagreement: `github/docs@9fb65586` `src/rest/data/ghec-2026-03-10/actions.json` marks `serverToServer: true`, `Deployments: write`; an App still cannot be a listed `User \| Team` reviewer)*. Apps gate deployments only through **Custom Deployment Protection Rules** (`POST /repos/{owner}/{repo}/actions/runs/{run_id}/deployment_protection_rule`, `enabledForGitHubApps: true`, `serverToServer: true`, `Deployments: write`), where each App can approve/reject strictly its own rule—though an App granted `Administration: write` or `Environments: write` can edit environment protection settings directly. |
| **Bypassing Rulesets (`bypass_actors`)** | **Yes** | `repository-ruleset-bypass-actor.actor_type` includes `"Integration"` (`actor_id` = numeric App ID; `bypass_mode ∈ {"always", "pull_request", "exempt"}`). Note `"exempt"` skips rule evaluation and suppresses bypass audit entries. |

- **Auditing installed Apps:** `GET /orgs/{org}/installations` enumerates org-level installations (`app_id`, `app_slug`, `repository_selection ∈ {"all", "selected"}`, `permissions`, `suspended_at`), requiring **Organization Owner** (`Administration: read` org permission). `GET /repos/{owner}/{repo}/installation` requires a **GitHub App JWT** (`userToServerRest: false`, `serverToServer: false`, `fineGrainedPat: false`) and returns `HTTP 401` to all user tokens—meaning there is **no single repo-scoped user REST endpoint** that lists all GitHub Apps installed on a repository without org-owner privileges!

#### 1.6 Deploy Keys

- **Endpoint:** `GET /repos/{owner}/{repo}/keys` (`deploy-key` schema: `id`, `key`, `title`, `verified`, `read_only`, `added_by`, `last_used`, `enabled`).
- **Residual persistence & bypass hazard:** `repository-roles-for-an-organization.md:45` explicitly warns that anyone holding the private key for a `read_only: false` deploy key retains write access to the repository **even after the user who added it is removed from the organization**. In rulesets, adding `actor_type: "DeployKey"` (`actor_id: null`; `bypass_mode ∈ {"always", "exempt"}`, `pull_request` disallowed) grants bypass privileges to **all** writable deploy keys on the repository indiscriminately (not a specific key ID!).

#### 1.7 Pagination, Identity Mutability, and Complete API Visibility Matrix

- **Pagination:** REST list endpoints default to `per_page=30` (max `per_page=100`) and emit RFC 8288 `Link: <...>; rel="next"` headers (GraphQL caps `first`/`last` at `100` nodes with `pageInfo { hasNextPage endCursor }`). Failing to follow `Link: rel="next"` silently drops actors beyond item 30 or 100.
- **Identity mutability:** GitHub `login` (users), `slug` (teams/apps), and repository `full_name` are **mutable and reusable** after rename/transfer; audit baselines MUST key on immutable numeric **`id`** (`databaseId` in GraphQL; note GraphQL `Actor` interface—possible types `Bot | EnterpriseUserAccount | Mannequin | Organization | User`—does not expose `databaseId` without inline fragments `... on User { databaseId }`).
- **Complete Visibility Matrix (normative `github/docs@9fb65586` `progAccess` + live `2026-12-12` execution):**

| Endpoint | `allowsPublicRead` (Normative `progAccess`) | Authenticated Non-Collaborator (Live: `astral-sh/uv`) | Repo Write Collaborator (Live: `rust-lang/rust`) | Repo Admin, Non-Org-Owner (Live: `google/anneal`) | Required Credential / Fine-Grained Permission for Full Fidelity |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `GET /repos/{o}/{r}/collaborators` | `false` | **`403 Forbidden`** | `200 OK` | `200 OK` | Push/write access (`Metadata: read` on fine-grained PAT/App with repo access) |
| `GET /repos/{o}/{r}/teams` | `false` | **`404 Not Found`** | **`404 Not Found`** | `200 OK` | Repo Admin (`Administration: read` repo perm); secret teams hidden unless member/org owner |
| `GET /orgs/{org}` | `true` | `200 OK` (**omits** `default_repository_permission` & `two_factor_requirement_enabled`) | `200 OK` (keys present; `default_repository_permission: null` for non-owner) | `200 OK` (keys present) | Org Owner / org member (`default_repository_permission` reliable only with org-level visibility) |
| `GET /orgs/{org}/custom-repository-roles` | `false` (`ghec`) | **`404 Not Found`** | **`404 Not Found`** | **`404 Not Found`** | Org Admin or Repo Admin **with `admin:org` / `Custom repository roles: read`** |
| `GET /orgs/{org}/organization-roles` (& `/{id}/{users,teams}`) | `false` | **`404 Not Found`** | **`404 Not Found`** | **`404 Not Found`** | Org Owner (or custom org role with `read_organization_custom_org_role`; `/users` & `/teams` require Org Admin + `admin:org` / `Members: read`) |
| `GET /orgs/{org}/installations` | `false` | **`404 Not Found`** | **`404 Not Found`** | **`404 Not Found`** | **Organization Owner** (`Administration: read` org perm) |
| `GET /repos/{o}/{r}/installation` | `false` | **`401 Unauthorized`** | **`401 Unauthorized`** | **`401 Unauthorized`** | **GitHub App JWT only** (`userToServerRest: false`) |
| `GET /repos/{o}/{r}/keys` | `false` | **`404 Not Found`** | **`404 Not Found`** | `200 OK` | Repo Admin (`Administration: read` repo perm) |
| `GET /repos/{o}/{r}/rulesets?includes_parents=true` & `/{id}` | `true` | `200 OK` (**omits `bypass_actors`**) | `200 OK` (**omits `bypass_actors`** if no write to ruleset) | `200 OK` (includes `bypass_actors`) | Ruleset write / Repo Admin to read `bypass_actors` |
| `GET /repos/{o}/{r}/rulesets/rule-suites` | `false` | **`404 Not Found`** | **`404 Not Found`** | `200 OK` | Repo Admin (`Administration: read` or `Rulesets: read`) |
| `GET /orgs/{org}/rulesets` | `false` (`ghec`) | **`404 Not Found`** | **`404 Not Found`** | **`404 Not Found`** | Org Admin (`Administration: write` org perm) |
| `GET /repos/{o}/{r}/environments` | `true` | `200 OK` | `200 OK` | `200 OK` | Public read (`Actions: read` on private repos) |
| `GET /repos/{o}/{r}/actions/permissions/workflow` | `false` | **`403 Forbidden`** | *(not probed)* | `200 OK` | Repo Admin (`Administration: read` repo perm) |
| `GET /repos/{o}/{r}/branches/{b}/protection` | `false` | **`404 Not Found`** | **`404 Not Found`** | `404` *(if ruleset-only)* / `200` | Repo Admin (`Administration: read` repo perm) |
| `GET /orgs/{org}/audit-log` | `false` (`ghec`) | **`404 Not Found`** | **`403 Forbidden`** | **`403 Forbidden`** | **Organization Owner** (`Administration: read` org perm / `read:audit_log`) |

*(Unauthenticated callers are restricted strictly to endpoints with `allowsPublicRead: true` above, and see redacted `GET /orgs/{org}` and redacted `bypass_actors` on `GET /repos/{o}/{r}/rulesets/{id}`.)*

---

### 2. Hard API Diff-Truncation, Stale-Approval, Actions Cache Scoping, and Historical Revocation Gaps

Basis: normative (`github/rest-api-description@0c949b6a`) + documentation (`github/docs@9fb65586`) + derived.

#### 2.1 Hard API Diff & Pagination Caps

| Endpoint | Documented Hard Cap (`ghec.2026-03-10.json`) | Failure Mode for Naive Auditors | Fail-Closed Mitigation |
| :--- | :--- | :--- | :--- |
| `GET /repos/{o}/{r}/compare/{base}...{head}` | Without paging: max **250 commits** (most recent). With `page`/`per_page`: `files[]` is returned **only on page 1** and truncated at **300 changed files** for the entire comparison. | A PR or release range touching `> 300` files silently hides modifications to sensitive paths (e.g., `.github/workflows/`, `Cargo.toml`, TCB crates) from API-only path filters. | Compute diffs locally via `git diff-tree -r -z` on fetched commits, or fail closed whenever `len(files) >= 300` (or `total_commits > 250`). |
| `GET /repos/{o}/{r}/pulls/{n}/files` | Default `30` files/page (max `100`/page); hard cap of **3,000 files** total across all pages. | PRs touching `> 3,000` files silently truncate file lists at entry 3,000. | Check `pull_request.changed_files`; fail closed if `changed_files > 3000` or use local Git diff against `base.sha..head.sha`. |
| `GET /repos/{o}/{r}/pulls/{n}/reviews` | Chronological order, paginated (`per_page=30` default, max `100`). | Fetching page 1 only misses later dismissals or approvals on long-lived PRs; reading `latestReviews` in GraphQL can be masked by subsequent `COMMENTED` reviews. | Paginate all pages via `Link: rel="next"` and replay full chronological review state transitions (`APPROVED`, `CHANGES_REQUESTED`, `DISMISSED`). |

#### 2.2 Stale-Review Dismissal Semantics & Merge-Queue Gap

- **Diff-state & merge-base dismissal (`available-rules-for-rulesets.md:124`, `about-protected-branches.md:81`, `security-changes-mergeability.md`):** With `dismiss_stale_reviews_on_push: true`, GitHub records the PR diff state at approval time and dismisses `APPROVED` reviews whenever:
  1. New reviewable commits are pushed to the PR branch that alter the diff;
  2. A collaborator clicks **"Update branch"** (merging the base branch into the PR branch) and the resulting diff or merge-base changes;
  3. The **merge-base** changes because changes land on the target branch or the PR's **base branch is retargeted** to a different branch (`security-changes-mergeability.md`).
- **Force-push with identical tree/diff & platform stack rebases:** Because dismissal tracks diff/merge-base changes rather than blindly invalidating on every commit-SHA rewrite, history rewrites that preserve the exact diff (such as GitHub's native *Rebase stack* on stacked PRs, or identical-tree force-pushes against an unchanged merge-base) can preserve prior approvals—which means a `review.commit_id` recorded on the `APPROVED` review may no longer equal `pr.head.sha` (or the squashed `main` commit SHA). Auditors binding approvals to Git state should verify **tree/patch correspondence**, not raw commit-SHA equality alone.
- **Overlapping-commit cross-PR lock (`data/reusables/repositories/review-policy-overlapping-commits.md`):** Even after a PR is fully approved, GitHub blocks merge if *another* open PR points to the same head commit with pending or `CHANGES_REQUESTED` reviews.
- **`require_last_push_approval` vs. `dismiss_stale_reviews_on_push` (`available-rules-for-rulesets.md:130-132`):** `require_last_push_approval: true` does **not** dismiss prior approvals; it only requires at least one approval covering the last push from someone other than the last pusher. GitHub docs explicitly warn that `dismiss_stale_reviews_on_push` is strictly stronger against PR hijacking.
- **`merge_group` re-evaluation gap:** Once a PR passes required reviews and enters a Merge Queue, `merge_group` builds a new combined commit on `refs/heads/gh-readonly-queue/{base}/pr-{n}-{base_sha}` merging queued PRs ahead of it. Under `grouping_strategy: HEADGREEN` (*Require all queue entries to pass required checks* disabled), a PR whose individual `merge_group` run failed can still merge if the combined batch head passes—and no fresh human PR review is collected on the post-queue combined diff unless the PR is ejected.

#### 2.3 GitHub Actions Cache Scoping & LRU Eviction

- **Storage & retention (`content/actions/reference/workflows-and-actions/dependency-caching.md`):** Default per-repository cap is **10 GB** across all branches/PRs, with **7-day** unused expiration and **Least Recently Used (LRU)** eviction when exceeded.
- **Cross-branch inheritance boundary:** A PR run (`refs/pull/<n>/merge`) can **read** caches from its own PR ref, its target base branch, and the default branch (`main`), while its **writes** remain isolated to `refs/pull/<n>/merge` (never visible to sibling PRs or `main`). Conversely, `merge_group` runs on ephemeral `refs/heads/gh-readonly-queue/...` cannot read PR caches and cannot write to `main`, yet default write-mode `actions/cache` calls still consume the shared 10 GB quota and can LRU-evict warm `main` caches unless restricted to `cache-mode: read` / `actions/cache/restore` (detailed with live measurements in companion report `github-actions-selection-tcb-cache-isolation-and-signed-remote-builders`).

#### 2.4 The Historical Maintainer-Revocation & Audit-Log Retention Gap

- **Point-in-time blindness:** Every RBAC endpoint in Section 1 (`/collaborators`, `/teams`, `/orgs/{org}/teams/{slug}/members`, `/custom-repository-roles`, `/organization-roles`, `/installations`, `/keys`, `/rulesets`) returns **current state only**—none accepts a `?at=<timestamp>` parameter. If a maintainer or team was compromised or temporarily granted `write`/`admin`/bypass authority at release timestamp $T_0$ and revoked at $T_1$, an auditor running at $T_2 > T_1$ sees a clean RBAC table.
- **Short retention windows (`data/reusables/audit_log/events-data-retention-organization.md`, `git-events-retention-period.md`, `reviewing-the-audit-log-for-your-organization.md:230-244`):**
  - Organization Audit Log (`GET /orgs/{org}/audit-log`, GHEC-only, Org Owner required): **180 days** for web/REST events (default query returns only the past 3 months unless filtered by `created:` timestamp); GraphQL `auditLog` retains **90–120 days**; **Git events are retained for only 7 days** (and Git events initiated via web UI, REST, or GraphQL are excluded from Git-event REST queries!).
  - **Consequence (derived):** Historical membership and privilege reconstruction beyond 7–180 days (or on non-GHEC orgs) is **impossible via GitHub APIs alone**. Verifiable governance requires either (1) enterprise audit-log streaming to an external append-only store, or (2) periodic signed snapshots of the effective-approver schema committed/anchored alongside release attestations at build/release time $T_0$.

---

### 3. Minimal JSON Schema & Total `--check-platform-drift` Audit Algorithm

Basis: derived + execution (`support/github_approver_audit_spec.py --self-test`).

`support/github_approver_audit_spec.py` defines the minimal `github-approver-audit/1` snapshot schema (`PLATFORM_SNAPSHOT_SCHEMA`) and reference evaluator (`compute_effective_populations`, `check_platform_drift`) enforcing five invariants:

1. **Per-endpoint visibility & truncation receipts (`api_collection_status`):** Records `(http_status, pages_fetched, truncated)` for all 11 required API surfaces (`repo_collaborators`, `repo_teams`, `org_metadata`, `org_custom_repository_roles`, `org_organization_roles`, `org_installations`, `repo_deploy_keys`, `repo_rulesets`, `org_rulesets`, `repo_environments`, `repo_actions_workflow_permissions`). Any non-200 status, `truncated: true`, redacted `default_repository_permission: null`, or `bypass_actors_visible: false` forces `verdict = "FAIL_CLOSED_INCOMPLETE_VISIBILITY"`.
2. **Immutable ID canonicalization:** Every user (`user:<id>`), app (`app:<app_id>`), deploy key (`deploy_key:<id>`), and ruleset (`ruleset:<id>`) is keyed by numeric ID; username renames produce zero false drift.
3. **Transitive parent → child team expansion + maintainer tracking:** `_expand_team_descendants` propagates every write/admin/custom-role grant downward through child teams and surfaces every maintainer in the subtree under `team_maintainer_escalators`.
4. **Custom repo & org role fine-grained elevation:** Evaluates `PRIVILEGED_REPO_FINE_GRAINED_PERMS` and `PRIVILEGED_ORG_FINE_GRAINED_PERMS` even when `base_role ∈ {"read", "triage"}`.
5. **Deterministic canonical digest (`policy_digest_sha256`):** Produces a sorted SHA-256 digest of the effective sets (`effective_pr_approvers`, `ruleset_bypass_actors`, `governance_mutators`, `team_maintainer_escalators`, `writable_deploy_keys`, `deployment_environment_approvers`) suitable for pinning in a release attestation or diff-gating in CI.

Running `python3 support/github_approver_audit_spec.py --self-test` verifies all 6 deterministic scenarios (`PASS`: baseline inheritance + triage/read-only-app exclusion, stealth custom org role with `base_role=read` + `bypass_branch_protections`, App `contents: write` + `GITHUB_TOKEN` approval toggle, `read_only=False` deploy key + `DeployKey` bypass, fail-closed `404`/truncation/redacted `bypass_actors`, and rename invariance).

## Boundaries

- **Live mutation of org-level custom roles, App PR approvals, and force-push identical-tree dismissal (`not examined`):** All live GitHub calls were strictly read-only against existing public repositories (`google/anneal`, `rust-lang/rust`, `astral-sh/uv`, `octocat/Hello-World`). Live PR approval counting for a GitHub App with `pull_requests: write` + `contents: read` vs. `contents: write`, and exact server-side force-push identical-tree edge cases outside stacked PRs, rely on upstream OpenAPI specs, GitHub documentation, and published GitHub behavior rather than mutating a live test organization.
- **Unauthenticated HTTP probes (`not examined directly via curl`):** Unauthenticated endpoint visibility (`allowsPublicRead: true` vs. `false`) was established from normative `github/docs@9fb65586` `src/rest/data/ghec-2026-03-10/*.json` metadata rather than raw unauthenticated HTTP requests; authenticated non-collaborator live probes (`astral-sh/uv`, `octocat/Hello-World`) empirically verified the `401`/`403`/`404` and field-redaction boundary.
- **Normative-vs-docs discrepancy on `pending_deployments` (`preserved disagreement`):** `github/rest-api-description@0c949b6a` (`ghec.2026-03-10.json`) specifies `x-github.enabledForGitHubApps: false` on `POST /repos/{owner}/{repo}/actions/runs/{run_id}/pending_deployments`, whereas `github/docs@9fb65586` (`src/rest/data/ghec-2026-03-10/actions.json`) lists `serverToServer: true` with `Deployments: write`. Regardless of token type, the environment `reviewers[].type` schema permits strictly `User | Team` (never an App), so Apps cannot be configured as environment required reviewers.
- **GitHub Enterprise Server (`ghes`) and Enterprise Managed Users (`EMU`) (`not examined`):** Findings target GitHub.com (`fpt`) and GitHub Enterprise Cloud (`ghec`); `ghes` version-specific feature availability (e.g., custom repo role cap of 5 vs. 20 prior to `ghes 3.19`) and enterprise-level role assignments (`/enterprises/{enterprise}/enterprise-roles`) require separate enterprise-owner credentials to audit.

## Evidence

- **Upstream OpenAPI Specifications (`normative`):**
  - `github/rest-api-description@0c949b6ae5e662b4f8bbb697f0a73bb543e400fc`:
    - `descriptions/ghec/ghec.2026-03-10.json` (Git blob `b95b8297a1bcb5f49c8551b879161e23eb9aa7a3`) and `descriptions/api.github.com/api.github.com.2026-03-10.json` (Git blob `d764ae2cd3a0f60ad1ab4633e4ac97290c79ed8e`): endpoint descriptions, `x-github` flags (`enabledForGitHubApps`, `githubCloudOnly`), pagination & truncation caps (`compare`: 250 commits / 300 files on page 1; `pulls/{n}/files`: 3,000 files), and component schemas (`repository-ruleset-bypass-actor`, `organization-custom-repository-role`, `organization-role`, `collaborator`, `deploy-key`, `environment`, `deployment-reviewer-type`, `repository-rule-pull-request`, `organization-full`, `installation`, `team-full`).
- **Upstream GitHub Documentation & `progAccess` Metadata (`documentation`, `normative`):**
  - `github/docs@9fb65586695730468eb620cc391d312f00094793`:
    - `src/rest/data/ghec-2026-03-10/{actions,apps,branches,collaborators,commits,deploy-keys,deployments,orgs,pulls,repos,teams}.json` (`progAccess` permissions & `allowsPublicRead`).
    - `data/tables/repository-roles.yml:L34-44, L206-217`.
    - `data/reusables/organizations/{additional-permissions,precedence-for-different-levels}.md`.
    - `data/reusables/pull_requests/{required-reviews-for-prs-summary,security-changes-mergeability}.md`, `data/reusables/repositories/review-policy-overlapping-commits.md`.
    - `data/reusables/audit_log/{events-data-retention-organization,audit-log-git-events-retention,git-events-retention-period}.md`.
    - `content/organizations/organizing-members-into-teams/{about-teams,assigning-the-team-maintainer-role-to-a-team-member}.md`.
    - `content/organizations/managing-peoples-access-to-your-organization-with-roles/{roles-in-an-organization,permissions-of-custom-organization-roles}.md`.
    - `content/organizations/managing-user-access-to-your-organizations-repositories/managing-repository-roles/{about-custom-repository-roles,repository-roles-for-an-organization,setting-base-permissions-for-an-organization}.md`.
    - `content/repositories/configuring-branches-and-merges-in-your-repository/managing-rulesets/available-rules-for-rulesets.md` and `.../managing-protected-branches/about-protected-branches.md`.
    - `content/actions/reference/workflows-and-actions/{deployments-and-environments,dependency-caching}.md` and `content/organizations/keeping-your-organization-secure/managing-security-settings-for-your-organization/reviewing-the-audit-log-for-your-organization.md`.
- **Live Read-Only API & GraphQL Execution (`execution`, `2026-12-12`):**
  - Probed `google/anneal`, `rust-lang/rust`, `astral-sh/uv`, and `octocat/Hello-World` via `gh api -i` (recording HTTP status codes and field presence only, zero private org membership lists) and GraphQL `__type` introspection (`Actor`, `DeploymentReviewer`, `BypassActor`, `PermissionGranter`, `RepositoryPermission`, `RepositoryCollaboratorEdge`, `RepositoryRulesetBypassActor`).
- **Preserved Package Material (`support/`):**
  - `support/github_approver_audit_spec.py`: Canonical JSON Schema (`github-approver-audit/1`), total `--check-platform-drift` algorithm, and 6-case deterministic self-test (`PASS`, `baseline_digest = bcb2e0382f5bdffb15ccb13c0fd9433d61a0c4c59e164c4a98f0a7a2c5f9138b`).
  - `support/probe_github_rbac_and_caps.py`: Read-only live HTTP-status and GraphQL-type revalidation script (executed `2026-12-12` against `astral-sh/uv`, exit `0`).

## Revalidation

1. **Re-run the deterministic schema & drift-auditor self-test (offline):**
   ```bash
   python3 -B support/github_approver_audit_spec.py --self-test
   ```
   Expected: exit `0` with `"self_test": "PASS"` and `"tests_passed": 6`.
2. **Re-verify live REST visibility boundaries and GraphQL RBAC unions (read-only, requires authenticated `gh` CLI):**
   ```bash
   python3 -B support/probe_github_rbac_and_caps.py --repo astral-sh/uv
   ```
   Expected: `403` on `/collaborators` and `/actions/permissions/workflow`, `404` on `/teams`, `/custom-repository-roles`, `/organization-roles`, `/installations`, `/keys`, `/rulesets/rule-suites`, `/orgs/.../rulesets`, and `/audit-log`, `401` on `/installation`, `200` on `/orgs/...`, `/rulesets`, and `/environments`, and GraphQL `DeploymentReviewer = [Team, User]`, `PermissionGranter = [EnterpriseTeam, Organization, Repository, Team]`, `RepositoryPermission = [ADMIN, MAINTAIN, WRITE, MODERATE, TRIAGE, READ]`.
3. **Check for upstream schema drift in `github/rest-api-description`:**
   Diff `descriptions/ghec/ghec.2026-03-10.json` past `0c949b6ae5e662b4f8bbb697f0a73bb543e400fc` for changes to `repository-ruleset-bypass-actor`, `deployment-reviewer-type`, `organization-role`, `/compare/{basehead}` 300-file truncation, or `POST /repos/{owner}/{repo}/actions/runs/{run_id}/pending_deployments` `enabledForGitHubApps`.
