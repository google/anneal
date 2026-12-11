# GitHub Release Triggers, Org Required Workflows, Sigstore v0.3 / Rekor v2, and `crates.io` Trusted Publishing

## Summary

- **`workflow_dispatch` vs. `push: tags: ['v*']` under tag rulesets:** A repository or organization tag ruleset with `creation` restricted and `bypass_actors: []` blocks `GITHUB_TOKEN` (even with `contents: write`) from creating `refs/tags/v*`, because `GITHUB_TOKEN` is an installation token for the GitHub Actions App and is not implicitly exempt; creating protected tags from CI requires either adding an authorized bypass actor (`Integration` / GitHub App, role, or team) or dropping `creation` protection. Conversely, `push: tags: ['v*']` enforces no commit-ancestry binding in GitHub tag rulesets (an actor allowed to create a tag can tag an unreviewed off-branch commit unless the workflow verifies `git merge-base --is-ancestor <tag> origin/main` inside a human-gated Deployment Environment), while `workflow_dispatch` permits dispatching against any existing branch or tag (including historical `main` tags or caller-supplied commit inputs), requiring explicit monotonicity or tip checks to prevent rollback re-dispatch.
- **GitHub Actions re-run, cache, and API pagination edges:** Partial re-runs (`Re-run failed jobs` / specific job, `run_attempt > 1`, up to 50 re-runs within 30 days) preserve the original triggering actor's privileges, `GITHUB_SHA`, and `GITHUB_REF`, skip already-succeeded upstream jobs, and reuse their job `outputs` and immutable `actions/upload-artifact@v4` artifacts across attempts (`workflowRunBackendId`); re-uploading the same artifact name inside a retried job fails unless `overwrite: true` or attempt-suffixed names are used. `actions/cache` isolates writes by branch/ref (`refs/pull/.../merge` for `pull_request`, temporary `refs/heads/gh-readonly-queue/<base>/pr-...` branches for `merge_group`), denies cross-tag and sibling-branch reads, and downgrades low-trust default-branch triggers (`pull_request_target`, `issue_comment`, `workflow_run`) to read-only cache access unless `cache-mode: write` overrides it. REST PR endpoints cap `/pulls/{n}/files` at 30/page default (`per_page<=100`) with a hard cap of **3,000 files**, `/pulls/{n}/commits` at **250 commits**, and `/pulls/{n}/reviews` at 30/page (`per_page<=100`); GraphQL caps connections at `first`/`last <= 100` and **500,000 total nodes** per query (`1,000` points/hr per repo for `GITHUB_TOKEN`).
- **Authoritative Fulcio OID table (`.1.1`–`.1.24`) and live Sigstore v0.3 / Rekor v2 wire format:** Direct inspection of `sigstore/fulcio@1f2ca207` (`pkg/certificate/extensions.go` and `docs/oid-info.md`) cross-checked against a live `astral-sh/uv 0.13.14` certificate (`2026-12-10`) pins all 23 certificate-extension OIDs (`1.3.6.1.4.1.57264.1.1`–`.1.6` as raw untagged ASCII bytes inside OCTET STRING; `.1.8`–`.1.24` as DER `UTF8String` tag `0x0c`, including `.1.10` `BuildSignerDigest`, `.1.13` `SourceRepositoryDigest`, `.1.14` `SourceRepositoryRef`, `.1.16` `SourceRepositoryOwnerURI`, `.1.19` `BuildConfigDigest`, `.1.23` `DeploymentEnvironment`, and `.1.24` `TokenSubject`). Live `gh attestation trusted-root` (`2026-12-11`) carries both Rekor v1 (`https://rekor.sigstore.dev`, `PKIX_ECDSA_P256_SHA_256`, `inclusionPromise` SET + `inclusionProof`) and Rekor v2 tiled log (`https://log2025-1.rekor.sigstore.dev`, `PKIX_ED25519`, `validFor.start: 2025-09-23`, mandatory `inclusionProof` + C2SP signed `checkpoint`, zero `inclusionPromise` SET, paired with Sigstore's RFC 3161 TSA `https://timestamp.sigstore.dev/api/v1/timestamp`, `validFor.start: 2025-07-04`). Multi-attestation GitHub bundles cleanly separate `initiator: "user"` Public Good Fulcio SLSA provenance (`O=sigstore.dev`, 10-min leaf, 23 Fulcio OIDs, Rekor tlog) from `initiator: "github"` Immutable Release attestations (`O=GitHub, Inc., CN=Fulcio Intermediate l1`, 1-year `CN=Attester` leaf, SAN `https://dotcom.releases.github.com`, 0 Fulcio OIDs, 0 tlogs, 1 GitHub RFC 3161 TSA).
- **`crates.io` Trusted Publishing (`workflow_dispatch` & reusable workflows):** Source inspection of `rust-lang/crates.io@cbbc11ac` confirms `event_name == "workflow_dispatch"` is accepted (used in `GitHubClaims::test_decode`), persists the exact same 3-field `TrustpubData::GitHub { repository, run_id, sha }` as `push` (omitting `event_name`, `ref`, `environment`, and `workflow_ref`), validates only the caller `workflow_ref` basename (never `job_workflow_ref`), prohibits initial crate registration via Trusted Publishing tokens, and enforces a 10 MiB compressed `.crate` upload cap.
- **GHEC Organization Required Workflows (`workflows` ruleset rule) and public auditability:** Org rulesets can point to `.github/workflows/<file>.yml` in either the same repository or a central governance repository (pinned by `ref` or immutable `sha`), execute strictly on `pull_request`, `pull_request_target`, and `merge_group` default activities (ignoring workflow `branches`/`paths`/`types` filters and skipping `GITHUB_TOKEN`-triggered events), withhold secrets on external fork `pull_request` runs, and cannot be queried via `GET /orgs/{org}/rulesets` by external auditors (HTTP 401 unauthenticated / HTTP 404 authenticated non-member; requires org `Administration: write`), though org-inherited rulesets remain visible on public target repos via `GET /repos/{owner}/{repo}/rulesets` (`HTTP 200`, `source_type: "Organization"`, `bypass_actors` stripped).

## Applicability

These findings apply to public and GitHub Enterprise Cloud (`ghec`) GitHub repositories using GitHub Actions release pipelines, Organization Required Workflows, Sigstore Bundle v0.3 / Rekor v1 & v2 verification, and `crates.io` Trusted Publishing.

Subject relationships and relation to prior corpus reports:
- Extends prior corpus reports `crates-io-trusted-publishing-github-environments-and-release-provenance-gates`, `github-cross-repo-reusable-workflows-fulcio-oid-policy-and-ruleset-split`, `github-ruleset-required-reviewers-environments-and-self-review`, and `lean4-v435-sysroot-export-nanoda-pitfalls-and-fulcio-approvals-schema` without duplicating their base governance tables.
- Corrects an OID numbering shift in earlier prose by pinning `sigstore/fulcio@1f2ca20735273e08fa82da1b88029cdc1733d88d` (`pkg/certificate/extensions.go` and `docs/oid-info.md`) against live decoded X.509 bytes from `astral-sh/uv@0.13.14` (`2026-12-10`), where all 23 extensions `.1.1`–`.1.6` and `.1.8`–`.1.24` appear simultaneously.
- Combines normative OpenAPI/protobuf specifications (`github/docs@6c6156e2`, `sigstore/protobuf-specs@835da66e`), upstream source code (`sigstore/fulcio@1f2ca207`, `sigstore/rekor-tiles@181c7ad3`, `sigstore/sigstore-go@93e81d79`, `actions/toolkit@0c3a9c33`, `rust-lang/crates.io@cbbc11ac`), and live observations on `2026-12-11`.

## Findings

### 1. `workflow_dispatch` vs. `push: tags: ['v*']`, Tag Rulesets, and CI Control-Plane Dark Corners

#### 1.1 Tag Ruleset `creation` vs. `GITHUB_TOKEN`, Commit-Ancestry Gaps, and Rollback Re-Dispatch

Basis: normative documentation (`github/docs@6c6156e2`: `available-rules-for-rulesets.md`, `creating-rulesets-for-a-repository.md`, `rulesets-bypass-step.md`, `github_token.md`, `events-that-trigger-workflows.md`, `manually-run-a-workflow.md`) + OpenAPI schema (`ghec-2026-03-10/repos.json`, `orgs.json`).

| Trigger / Control | Exact Platform Behavior | Security / Operational Implication |
|---|---|---|
| **Tag ruleset `creation` with `bypass_actors: []` + `GITHUB_TOKEN` (`contents: write`)** | `available-rules-for-rulesets.md:27` & OpenAPI `creation`: *"Only allow users with bypass permission to create matching refs."* `github_token.md:17` defines `GITHUB_TOKEN` as a GitHub App installation access token (`actor_type: Integration`). With `bypass_actors: []`, **`GITHUB_TOKEN` is blocked** from creating `refs/tags/vX.Y.Z` via `git push` or `POST /git/refs`. | A `workflow_dispatch` release job on `refs/heads/main` using only `GITHUB_TOKEN` cannot create a `creation`-protected `v*` tag unless (a) an authorized GitHub App (`Integration`) or role/team is added to `bypass_actors`, or (b) `creation` is omitted from the tag ruleset (retaining `update` + `deletion` restrictions plus GitHub Immutable Releases). Adding a GitHub App to `bypass_actors` requires minting a short-lived installation token inside an Environment-gated job; note that `bypass_mode: "pull_request"` is invalid for tag rulesets (`repos.json` OpenAPI: *"`pull_request` is only applicable to branch rulesets"*). |
| **`push: tags: ['v*']` lack of commit-ancestry binding** | Tag rulesets restrict *who* may create/update/delete refs matching a pattern (and, on GHEC, commit metadata regexes), **not** whether the tagged commit is reachable from `refs/heads/main`. | Any actor permitted to push `v*` tags (including a human maintainer with bypass or when `creation` is open) can push a tag pointing to an unreviewed side-branch commit. Release workflows triggered on `push: tags: ['v*']` must explicitly enforce `git merge-base --is-ancestor "$GITHUB_SHA" origin/main` inside an Environment-protected job before signing or publishing. |
| **`workflow_dispatch` rollback re-dispatch** | `events-that-trigger-workflows.md:1132,1137`: `workflow_dispatch` accepts any branch or tag `ref` (once the workflow exists on the default branch and has run at least once) and sets `GITHUB_SHA` to the latest commit on that `ref`; up to 25 custom `inputs` (`fpt`/`ghec`; 10 on `ghes`) can also pass an arbitrary commit or version. | Even if the Deployment Environment restricts `deployment_branch_policy` to `main` only (blocking dispatches from non-`main` branches or old tags), a workflow accepting a commit SHA input — or an unguarded Environment allowing `v*` tags — can re-dispatch against an older `main` commit (rollback/downgrade). Enforcing monotonic version checks against the live registry/latest tag and rejecting non-tip `main` commits closes rollback re-dispatch. |
| **Events created by `GITHUB_TOKEN` do not cascade** | `github_token.md:30` (`actions-do-not-trigger-workflows`): tags or pushes created with `GITHUB_TOKEN` do not trigger downstream `push: tags` workflows or Org Required Workflows (`troubleshooting-rules.md:117`). | A two-workflow split (Job 1 creates `v*` tag with `GITHUB_TOKEN`, expecting Workflow 2 to fire on `push: tags`) silently stalls; either keep tagging and publishing in one workflow or mint a GitHub App token. |

#### 1.2 `"Re-run failed jobs"` (`run_attempt > 1`) Artifact and Output Reuse Semantics

Basis: documentation (`github/docs@6c6156e2`: `re-run-workflows-and-jobs.md`) + source (`actions/toolkit@0c3a9c33`: `packages/artifact/src/internal/{find/list-artifacts.ts,upload/upload-artifact.ts}`; `actions/upload-artifact@cf430e03`: `README.md`; `actions/download-artifact@9000827c`: `README.md`).

- **Limits and execution identity (`re-run-workflows-and-jobs.md:4,17,19,21`):** Workflow runs can be re-run (full, failed jobs, or specific job) for up to **30 days** after the initial run, up to **50 times total** per workflow run. Re-runs inherit the **original triggering actor's privileges** (not the re-runner's) and the exact original `GITHUB_SHA` and `GITHUB_REF`. Live production example: `astral-sh/uv@0.13.14` Fulcio OID `.1.21` records `https://github.com/astral-sh/uv/actions/runs/48565260873/attempts/3`.
- **Upstream job output & artifact carry-over (`re-run-workflows-and-jobs.md:21`, `list-artifacts.ts:129-186`):** When re-running failed jobs (or a single job plus its `needs:` dependents), already-succeeded upstream jobs are **not** re-executed; their job `outputs` remain accessible, and their `actions/upload-artifact@v4` artifacts remain scoped to `workflowRunBackendId` (the workflow run as a whole, spanning attempts). `download-artifact@v4` queries `workflowRunBackendId` and retrieves artifacts uploaded in earlier attempts of the same run (with `filterLatest` selecting the highest numeric `artifact.id` per name when `latest = true`).
- **Immutability & collision hazard (`upload-artifact@v4` `README.md:255,299,404,429`):** Artifacts in `v4` are immutable; uploading an artifact with a name that already exists in the workflow run fails with a conflict unless `overwrite: true` (which deletes the prior artifact ID and creates a new ID) or names include `${{ github.run_attempt }}`. Security implication: if an upstream build job succeeded in `run_attempt == 1` and a downstream signing/publish job failed and is retried in `run_attempt == 2`, the downstream job consumes the exact `attempt == 1` artifact bytes unless verified by SHA-256 manifest or rebuilt cleanly.

#### 1.3 `actions/cache` v4 Cross-Branch, Merge-Queue, and Low-Trust Trigger Scoping

Basis: documentation (`github/docs@6c6156e2`: `dependency-caching.md:170-366`).

- **Read/write branch isolation (`dependency-caching.md:242-249`):**
  - A workflow run can **restore** caches from (1) its own branch/ref, (2) its PR base branch (including base branches of fork PRs), and (3) the repository's default branch (`main`), searched in that priority order (`key` exact -> `key` prefix -> `restore-keys` prefix on current branch, then repeating on default branch).
  - A run **cannot** restore caches from child branches, sibling branches, or different tags (e.g., tag `v1.0.0` cannot read a cache written by tag `v0.9.0`).
  - Caches written during a `pull_request` run are scoped to `refs/pull/<n>/merge` and are readable only by re-runs of that PR (never by `main` or other PRs).
  - **Merge queue scoping (`managing-a-merge-queue.md:49,84-96` + `dependency-caching.md:242-245`):** Merge queue (`merge_group`) builds execute on ephemeral branches named `refs/heads/gh-readonly-queue/<base>/pr-<n>-<sha>`. They can read caches from `<base>` / default branch, while writes remain isolated to that ephemeral branch name (not shared with sibling queue entries or `<base>`).
- **Low-trust trigger cache-poisoning defense (`dependency-caching.md:264-339`):**
  - Only **7 trusted triggers** (`push`, `workflow_dispatch`, `repository_dispatch`, `delete`, `registry_package`, `page_build`, `schedule`) default to `cache-mode: write` on the default branch's cache scope.
  - All other triggers resolving to the default branch (including `pull_request_target`, `issue_comment`, and `workflow_run`) default to **read-only** (`cache-mode: read`); attempted saves log a warning without failing the job. Explicit `cache-mode: read | write | write-only | none` (exposed via `ACTIONS_CACHE_MODE` to JS/container actions, not shell `run` steps) overrides defaults and propagates monotonically to called reusable workflows only if explicitly set by the caller.
- **Eviction & rate limits (`dependency-caching.md:359-366`):** Entries unused for **7 days** are evicted; repository storage caps trigger LRU eviction (default 10 GiB, configurable via Actions Settings); rate limits are **200 uploads/min** and **1,500 downloads/min** per repository. Caches are **unsigned and unverified** (`dependency-caching.md:345`) and must never be restored into release-signing or provenance-minting jobs.

#### 1.4 REST and GraphQL Pagination and Query Caps

Basis: normative OpenAPI (`github/docs@6c6156e2`: `fpt-2026-03-10/pulls.json`) + documentation (`rate-limits-and-query-limits-for-the-graphql-api.md`).

| API Surface / Endpoint | Default Page Size | Max Page / Connection Size | Hard Result / Node Cap & Failure Mode |
|---|---|---|---|
| `GET /repos/{owner}/{repo}/pulls/{n}/files` | **30** | `per_page <= 100` | **3,000 files hard cap** (`pulls.json` description). PRs touching >3,000 files are silently truncated at 3,000; auditors checking path allowlists must use `git diff --name-only` on the checked-out merge/base commits instead of relying on `/pulls/{n}/files`. |
| `GET /repos/{owner}/{repo}/pulls/{n}/commits` | **30** | `per_page <= 100` | **250 commits hard cap** (`pulls.json` description: *"Lists a maximum of 250 commits for a pull request"*). Larger PRs require `GET /repos/{owner}/{repo}/commits` or local Git traversal. |
| `GET /repos/{owner}/{repo}/pulls/{n}/reviews` | **30** | `per_page <= 100` | Paginated in chronological order (`page` / `Link` header); no documented 250/3,000 truncation cap in `pulls.json`, but callers omitting pagination silently miss reviews beyond the first 30. |
| **GraphQL API** (`POST /graphql`) | Required explicit `first` or `last` | **`first` / `last <= 100`** per connection | **500,000 total nodes** max per query; rate limits: **5,000 points/hr** per user/PAT, **1,000 points/hr per repo** for `GITHUB_TOKEN` (points = `round(sum(connection_requests) / 100)`, minimum 1). |

---

### 2. Authoritative Fulcio OID Table (`.1.1`–`.1.24`), Sigstore Bundle v0.3, and Rekor v1 vs. Rekor v2 / TSA

#### 2.1 Primary-Source-Verified Fulcio OID Table (`1.3.6.1.4.1.57264.1.1`–`.1.24`)

Basis: source + normative (`sigstore/fulcio@1f2ca207`: `pkg/certificate/extensions.go`, `docs/oid-info.md:70-192`) + execution (`support/fixtures/uv_0_13_14_attestations.json`, `astral-sh/uv` release `0.13.14` published `2026-12-10`, verified via `support/probe_github_sigstore_and_trustpub.py`).

All Fulcio extensions reside under PEN `1.3.6.1.4.1.57264.1.*`. **Crucial wire-encoding split:** legacy OIDs `.1.1`–`.1.6` write raw untagged ASCII bytes directly inside the X.509 Extension `extnValue` OCTET STRING, whereas `.1.8`–`.1.24` wrap every value via `asn1.MarshalWithParams(val, "utf8")` as a **DER `UTF8String` (`0x0c` tag + length + UTF-8 bytes)** inside the OCTET STRING.

| OID (`1.3.6.1.4.1.57264.`) | Name (`extensions.go` / `oid-info.md`) | ASN.1 Inner Tag | GitHub Actions OIDC Claim | Live Decoded Value (`astral-sh/uv@0.13.14`) |
|---|---|---|---|---|
| `.1.1` | `OIDIssuer` *(deprecated -> `.1.8`)* | Raw bytes (no `0x0c`) | `iss` | `https://token.actions.githubusercontent.com` |
| `.1.2` | `OIDGitHubWorkflowTrigger` *(deprecated -> `.1.20`)* | Raw bytes | `event_name` | `workflow_dispatch` |
| `.1.3` | `OIDGitHubWorkflowSHA` *(deprecated -> `.1.13`)* | Raw bytes | `sha` | `4cfccfead462cb297673f397d565449fd187d2e2` |
| `.1.4` | `OIDGitHubWorkflowName` *(deprecated)* | Raw bytes | `workflow` | `Release` |
| `.1.5` | `OIDGitHubWorkflowRepository` *(deprecated -> `.1.12`)* | Raw bytes | `repository` | `astral-sh/uv` |
| `.1.6` | `OIDGitHubWorkflowRef` *(deprecated -> `.1.14`)* | Raw bytes | `ref` | `refs/heads/main` |
| `.1.7` | `OIDOtherName` *(SAN OtherName only)* | `UTF8String` in SAN | Non-URI subject *(not an X.509 extension on GitHub URI SAN certs)* | *(absent as top-level extension)* |
| `.1.8` | `OIDIssuerV2` | **DER `UTF8String` (`0x0c`)** | `iss` | `https://token.actions.githubusercontent.com` |
| `.1.9` | `OIDBuildSignerURI` | **DER `UTF8String` (`0x0c`)** | `server_url + "/" + job_workflow_ref` (callee) | `https://github.com/astral-sh/uv/.github/workflows/release.yml@refs/heads/main` |
| `.1.10` | **`OIDBuildSignerDigest`** | **DER `UTF8String` (`0x0c`)** | **`job_workflow_sha`** (reusable workflow commit SHA) | `4cfccfead462cb297673f397d565449fd187d2e2` |
| `.1.11` | `OIDRunnerEnvironment` | **DER `UTF8String` (`0x0c`)** | `runner_environment` | `github-hosted` |
| `.1.12` | `OIDSourceRepositoryURI` | **DER `UTF8String` (`0x0c`)** | `server_url + "/" + repository` | `https://github.com/astral-sh/uv` |
| `.1.13` | **`OIDSourceRepositoryDigest`** | **DER `UTF8String` (`0x0c`)** | **`sha`** (source commit SHA) | `4cfccfead462cb297673f397d565449fd187d2e2` |
| `.1.14` | **`OIDSourceRepositoryRef`** | **DER `UTF8String` (`0x0c`)** | **`ref`** (source branch/tag ref) | `refs/heads/main` |
| `.1.15` | `OIDSourceRepositoryIdentifier` | **DER `UTF8String` (`0x0c`)** | `repository_id` (immutable numeric ID) | `699532645` |
| `.1.16` | **`OIDSourceRepositoryOwnerURI`** | **DER `UTF8String` (`0x0c`)** | `server_url + "/" + repository_owner` | `https://github.com/astral-sh` |
| `.1.17` | `OIDSourceRepositoryOwnerIdentifier` | **DER `UTF8String` (`0x0c`)** | `repository_owner_id` (immutable numeric ID) | `115962839` |
| `.1.18` | `OIDBuildConfigURI` | **DER `UTF8String` (`0x0c`)** | `server_url + "/" + workflow_ref` (caller) | `https://github.com/astral-sh/uv/.github/workflows/release.yml@refs/heads/main` |
| `.1.19` | **`OIDBuildConfigDigest`** | **DER `UTF8String` (`0x0c`)** | **`workflow_sha`** (caller workflow commit SHA) | `4cfccfead462cb297673f397d565449fd187d2e2` |
| `.1.20` | `OIDBuildTrigger` | **DER `UTF8String` (`0x0c`)** | `event_name` | `workflow_dispatch` |
| `.1.21` | `OIDRunInvocationURI` | **DER `UTF8String` (`0x0c`)** | Run attempt URL (`.../runs/<id>/attempts/<n>`) | `https://github.com/astral-sh/uv/actions/runs/48565260873/attempts/3` |
| `.1.22` | `OIDSourceRepositoryVisibilityAtSigning` | **DER `UTF8String` (`0x0c`)** | `repository_visibility` | `public` |
| `.1.23` | **`OIDDeploymentEnvironment`** | **DER `UTF8String` (`0x0c`)** | `environment` *(omitted when no Environment used)* | `release` |
| `.1.24` | **`OIDTokenSubject`** | **DER `UTF8String` (`0x0c`)** | Raw OIDC `sub` claim | `repo:astral-sh/uv:environment:release` |

Note on the three SHA OIDs: on non-reusable workflows `.1.10` (`BuildSignerDigest`), `.1.13` (`SourceRepositoryDigest`), and `.1.19` (`BuildConfigDigest`) are identical; under cross-repo `workflow_call`, `.1.10` pins the **called** reusable workflow commit while `.1.13` and `.1.19` pin the **caller** source/config commit.

#### 2.2 Live Sigstore Bundle v0.3, Rekor v1 SET vs. Rekor v2 Tiled Log + RFC 3161 TSA, and Key Lifetimes

Basis: normative (`sigstore/protobuf-specs@835da66e`: `sigstore_bundle.proto`, `sigstore_rekor.proto`) + source (`sigstore/rekor-tiles@181c7ad3`: `api/proto/rekor/v2/{dsse,hashedrekord,rekor_service}.proto`; `sigstore/sigstore-go@93e81d79`: `pkg/verify/tlog.go`; `actions/attest@badbb428`) + execution (`gh attestation trusted-root` saved in `support/fixtures/gh_trusted_root.jsonl`; live bundles from `astral-sh/uv@0.13.14` and `sigstore/cosign@v3.1.6`).

- **Bundle v0.3 (`application/vnd.dev.sigstore.bundle.v0.3+json`):** Top-level keys are `mediaType`, `verificationMaterial`, and either `dsseEnvelope` or `messageSignature`. Unlike Bundle v0.1/v0.2 (`x509CertificateChain`), v0.3 uses singular `verificationMaterial.certificate` (the single DER leaf certificate, omitting root/intermediate certs already pinned in `trusted_root.json`).
- **Rekor v1 vs. Rekor v2 tiled-log wire format (`sigstore_rekor.proto`, `rekor-tiles`, `sigstore-go/pkg/verify/tlog.go:100-224`):**

| Dimension | Rekor v1 (`https://rekor.sigstore.dev`) | Rekor v2 Tiled Log (`https://log2025-1.rekor.sigstore.dev`) | GitHub Internal CA (Immutable Releases / Private Repos) |
|---|---|---|---|
| **Log key type (`trusted_root.json`)** | `PKIX_ECDSA_P256_SHA_256` (`validFor.start: 2021-01-12T11:53:27Z`) | **`PKIX_ED25519`** (`validFor.start: 2025-09-23T00:00:00Z`) | None (`tlogs: []`, `ctlogs: []`) |
| **Entry kinds** | `dsse/0.0.1`, `hashedrekord/0.0.1`, `intoto/0.0.2` | `hashedrekord/0.0.2` (`dsse/0.0.2` already marked `deprecated = true` in `rekor-tiles/api/proto/rekor/v2/dsse.proto:28` in favor of `HashedRekordRequestV002` over DSSE PAE hash) | N/A |
| **`inclusionPromise` (SET)** | Present (`signedEntryTimestamp` over `canonicalizedBody` + `integratedTime`) | **Absent** (no SET in tiled logs) | Absent |
| **`inclusionProof` + `checkpoint`** | Present in v0.3 bundles (`rekor.sigstore.dev - 1193050959916656506`, Merkle audit path + C2SP signed checkpoint) | **Mandatory** (`tlog.go:103-104`: `rekor v2 entries must have an inclusion proof`; verified via C2SP signed note checkpoint + reconstructed v2 leaf hash) | Absent |
| **Signing-time proof (`validAtTime`)** | `integratedTime` inside signed SET (`inclusionPromise`), optionally supplemented by RFC 3161 TSA (observed in `sigstore/cosign@v3.1.6`) | **RFC 3161 TSA mandatory** (`timestampVerificationData.rfc3161Timestamps` from `https://timestamp.sigstore.dev/api/v1/timestamp`, `validFor.start: 2025-07-04T00:00:00Z`), because Rekor v2 checkpoints omit signed `integratedTime` | **RFC 3161 TSA mandatory** (`timestamp.githubapp.com`, 7 rotating chains matching GitHub's 7 internal Fulcio CA chains) |
| **Observed live adoption (`2026-12-10`)** | Still emitted by `astral-sh/uv@0.13.14` (`actions/attest-build-provenance`, `dsse/0.0.1`) and `sigstore/cosign@v3.1.6` (`hashedrekord/0.0.1` + 1 RFC 3161 TSA) | Live and trusted in `gh attestation trusted-root` (`log2025-1.rekor.sigstore.dev` + `timestamp.sigstore.dev`); verifiers targeting 2026+ bundles must accept **both** ECDSA P-256 (v1) and Ed25519 (v2) checkpoints plus RFC 3161 TSA | Emitted automatically on all GitHub Immutable Releases (`initiator: "github"`) |

- **CA / Log / TSA `validFor` key-rotation lifetimes (`support/fixtures/gh_trusted_root.jsonl`):**
  - **Sigstore Public Good:** Fulcio v1 (`2021-03-07` to `2022-12-31`, 1 cert), Fulcio v2 (`2022-04-13` open-ended, 2 certs); CT log `test` (`2021-03-14` to `2022-10-31`), CT log `2022` (`2022-10-20` open-ended); Rekor v1 (`2021-01-12` open-ended), Rekor v2 `log2025-1` (`2025-09-23` open-ended); Sigstore TSA (`2025-07-04` open-ended, 2 certs).
  - **GitHub Private/Internal Root:** 7 overlapping CA chains (`fulcio.githubapp.com`, `O=GitHub, Inc., CN=Internal Services Root`, 3 certs each) and 7 matching TSA chains (`timestamp.githubapp.com`, 3 certs each) rotating roughly every **6–7 months** with ~3–6 week overlap (`2023-10-27`..`2024-05-25`, `2024-05-13`..`2024-10-25`, `2024-10-07`..`2025-06-19`, `2025-05-27`..`2025-12-09`, `2025-11-13`..`2026-07-13`, `2026-06-12`..`2026-12-11`, `2026-11-20`..open). Any offline verifier trusting GitHub-internal attestations therefore requires semi-annual `trusted_root.json` refreshes, whereas Sigstore Public Good roots rotate on multi-year intervals.

#### 2.3 Distinguishing Public Good Fulcio vs. GitHub Internal CA in Multi-Attestation Bundles

Basis: execution (`support/fixtures/uv_0_13_14_attestations.json`, `astral-sh/uv@0.13.14` `dist-manifest.json`).

A single GitHub Release asset on an Immutable Release repo returns **multiple** attestations from `GET /repos/{owner}/{repo}/attestations/{digest}`:

| Field | Attestation #0 (`initiator: "github"`) | Attestation #1 (`initiator: "user"`) |
|---|---|---|
| **Predicate type** | `https://in-toto.io/attestation/release/v0.2` (release tag/asset lock) | `https://slsa.dev/provenance/v1` (`buildType: https://actions.github.io/buildtypes/workflow/v1`) |
| **Certificate Issuer** | `O=GitHub, Inc., CN=Fulcio Intermediate l1` | `O=sigstore.dev, CN=sigstore-intermediate` |
| **Certificate Subject** | `O=GitHub, Inc., CN=Attester` | *(empty)* |
| **Leaf Validity Window** | **1 year** (`2026-11-20` to `2027-11-20`) | **10 minutes** (`2026-12-10 15:16:08` to `15:26:08 GMT`) |
| **SAN URI** | `https://dotcom.releases.github.com` | `https://github.com/astral-sh/uv/.github/workflows/release.yml@refs/heads/main` *(critical)* |
| **Fulcio OIDs (`.57264.1.*`)** | **0** | **23** (`.1.1`–`.1.6`, `.1.8`–`.1.24`) |
| **Verification Material** | `certificate` + `timestampVerificationData` (1 GitHub RFC 3161 TSA), 0 `tlogEntries` | `certificate` + 1 `tlogEntries` (Rekor v1 SET + Merkle proof + checkpoint), 0 `rfc3161Timestamps` |

Verifiers selecting attestations from a multi-attestation response must filter by **both** certificate trust root (`O=sigstore.dev` vs `O=GitHub, Inc.`) and `predicateType` rather than assuming index `0` is SLSA build provenance (in `astral-sh/uv@0.13.14`, index `0` is `release/v0.2` and index `1` is `slsa/v1`).

---

### 3. `rust-lang/crates.io` Trusted Publishing: `workflow_dispatch`, `trustpub_data`, and Reusable Workflows

Basis: source (`rust-lang/crates.io@cbbc11ac14747909a2ca3a390e192f80190e0f4c`: `crates/crates_io_trustpub/src/github/{claims.rs,workflows.rs}`, `src/controllers/trustpub/tokens/exchange/mod.rs`, `crates/crates_io_database/src/models/trustpub/data.rs`, `src/controllers/krate/publish.rs`, `src/config/publish_limits.rs`).

Supplementing `crates-io-trusted-publishing-github-environments-and-release-provenance-gates` on four specific release-trigger design points:
1. **`workflow_dispatch` is explicitly accepted:** `exchange/mod.rs` rejects only `event_name` in `{"pull_request_target", "workflow_run"}`; `claims.rs:104` even uses `"event_name": "workflow_dispatch"` as its canonical unit-test fixture (`test_decode`).
2. **`trustpub_data` is identical for `workflow_dispatch` and `push: tags`:** `exchange/mod.rs:229-233` persists `TrustpubData::GitHub { repository, run_id, sha }` (`data.rs:10-20`, tagged with `provider: "github"`). Neither `event_name`, `ref`, `workflow_ref`, nor `environment` is persisted on `crates.io`; external verification of trigger type or Environment approval requires querying GitHub's `/actions/runs/{run_id}` and `/actions/runs/{run_id}/approvals`.
3. **Caller `workflow_ref` basename only — `job_workflow_ref` is completely ignored:** `GitHubClaims` (`claims.rs:16-31`) does not even deserialize `job_workflow_ref` or `job_workflow_sha`. It passes `workflow_ref` (the caller workflow) through `extract_workflow_filename` (`regex!(r"([^/]+\.(yml|yaml))(@.+)")`), matching only the bare filename. Reusable workflows called from another repo therefore cannot satisfy `crates.io` Trusted Publishing via `job_workflow_ref` alone — the *caller* repo's workflow filename and optional `environment` control authorization.
4. **First-publish bootstrap & 10 MiB `.crate` cap:** `publish.rs:207-258` rejects `cio_tp_` tokens when creating a new crate (`403 Forbidden`), requiring a one-time user API token (`publish-new` scope) before enabling `trustpub_only = true`. `publish_limits.rs` enforces a hard **10 MiB** (`10 * 1024 * 1024` B) compressed `.crate` upload cap (512 MiB decompressed, 30,000 entries, 1 MiB `Cargo.toml`/`.cargo_vcs_info.json`, 500 deps, 300 features).

---

### 4. GitHub Enterprise Cloud (`ghec`) Organization Required Workflows (`workflows` Ruleset Rule)

Basis: normative documentation (`github/docs@6c6156e2`: `available-rules-for-rulesets.md:281-316`, `troubleshooting-rules.md:84-174`, `ruleset-workflow-event-triggers.md`) + OpenAPI (`ghec-2026-03-10/orgs.json`, `repos.json`) + live REST probes (`2026-12-11`).

- **Workflow file location & pinning (`available-rules-for-rulesets.md:289-293`, `troubleshooting-rules.md:141-161`, `orgs.json`):**
  - The `workflows` rule (available only in **Organization/Enterprise GHEC or GHES** rulesets, never repo-level rulesets) references `(repository_id, path, ref, sha)` where `path` must live under `.github/workflows/`.
  - The source repository can be **either a separate central governance repository OR the same repository** — provided its visibility is at least as open as every targeted repository (public -> any; internal -> internal/private; private -> private) and cross-repo Actions access is enabled when targeting other repos. When targeting other repositories from a source repo that also receives PRs, GitHub documents adding `if: github.repository != 'org/source-repo'` or disabling the workflow in the source repo (`troubleshooting-rules.md:143-146`). Specifying `sha` pins immutable workflow code rather than a moving `ref`.
- **Event triggers (`ruleset-workflow-event-triggers.md`, `troubleshooting-rules.md:111-118,148-150`):**
  - Fires on **`pull_request`** (`opened`, `synchronize`, `reopened`), **`pull_request_target`** (`opened`, `synchronize`, `reopened`), and **`merge_group`** (`checks_requested`).
  - Silently ignores `branches`, `branches-ignore`, `paths`, and `types` filters inside the workflow YAML.
  - **Does not run** on events triggered by `GITHUB_TOKEN`, does not retroactively trigger on already-open PRs until a push/sync or close+reopen, forbids `cancel-in-progress` concurrency (`troubleshooting-rules.md:172`), forbids `github/codeql-action/{init,analyze}` (allowing only `upload-sarif`), and blocks direct pushes (and even new repository initialization unless `do_not_enforce_on_create: true` or bypass/Evaluate mode is used).
- **External fork PR behavior & check-run naming (`troubleshooting-rules.md:86-96`):**
  - On external fork PRs using `pull_request`, GitHub runs against the ephemeral merge ref (`github.sha` = merge commit), downgrades `GITHUB_TOKEN` to read-only, and **withholds all repository/organization secrets**; using `pull_request_target` runs against the base branch with secrets (creating severe "pwn request" exposure if untrusted PR code is checked out and executed).
  - Check-run names follow `<job name>` (or `<job name> / <reusable job name>` for `workflow_call`); status checks above repo level are not indexed in the UI and require exact string matching.
- **External auditor REST visibility (live verified `2026-12-11`):**

| Endpoint | OpenAPI `allowsPublicRead` | Unauthenticated Live Status | Authenticated Non-Member Live Status | Auditor Visibility |
|---|---|---|---|---|
| `GET /orgs/{org}/rulesets` | Absent (`false`; requires org `"Administration": write`) | **HTTP 401** | **HTTP 404** (`admin:org` scope required) | **Invisible** to external auditors. |
| `GET /orgs/{org}/rulesets/{id}` | Absent (`false`) | **HTTP 401** | **HTTP 404** | **Invisible** to external auditors. |
| `GET /repos/{owner}/{repo}/rulesets` | `true` | **HTTP 200** | **HTTP 200** | **Publicly readable** on public repos, including org-inherited rulesets (`source_type: "Organization"`), while stripping `bypass_actors`. |
| Check runs / attestations / `/rules/branches/{branch}` | `true` | **HTTP 200** | **HTTP 200** | Effective active branch rules, check-run results, and Fulcio certificates (`.1.9`/`.1.10` `BuildSignerURI`/`Digest`) are publicly auditable even though org-level ruleset configuration endpoints are closed. |

## Boundaries

- **Live Org Required Workflow execution on external fork PRs (`not examined` live):** GHEC Org Required Workflow rules (`workflows`) require an Enterprise Cloud organization admin to configure; fork-PR `job_workflow_ref` OIDC claim population inside a GHEC org-enforced workflow was not empirically minted in a live GHEC sandbox and is grounded in GitHub documentation and OpenAPI schemas.
- **Live Rekor v2 (`log2025-1.rekor.sigstore.dev`) production bundle specimen (`not examined` live):** Although `log2025-1.rekor.sigstore.dev` (`PKIX_ED25519`) and `timestamp.sigstore.dev` are active in live `gh attestation trusted-root` (`2026-12-11`), both inspected live releases from `2026-11-25` (`sigstore/cosign@v3.1.6`) and `2026-12-10` (`astral-sh/uv@0.13.14`) still emitted Rekor v1 (`rekor.sigstore.dev`) entries (`dsse/0.0.1` and `hashedrekord/0.0.1`). Rekor v2 wire rules are therefore grounded in `sigstore/rekor-tiles@181c7ad3`, `sigstore/protobuf-specs@835da66e`, and `sigstore/sigstore-go@93e81d79` (`pkg/verify/tlog.go`), not a live Rekor v2 JSON specimen.
- **Built-in `GitHub Actions` app (`GITHUB_TOKEN`) as an explicit ruleset `bypass_actors` entry (`unknown` for live API acceptance):** GitHub's OpenAPI schema accepts `actor_type: "Integration"` with an integer `actor_id`, and `rulesets-bypass-step.md` lists GitHub Apps, Dependabot, and Copilot Cloud Agent, without explicitly confirming whether the built-in Actions app ID is accepted in `bypass_actors` across all repo/org plans without creating a custom GitHub App; live mutation of a repository tag ruleset was not executed.
- **Private repositories and GHES (`known not to apply`):** Public-read REST visibility (`HTTP 200` on `/repos/{owner}/{repo}/rulesets` and `/attestations/{digest}`) applies only to public repositories on `github.com`.

## Evidence

All primary sources and live observations were acquired on `2026-12-11`:

1. **Preserved fixtures and runnable verifier:**
   - [`support/probe_github_sigstore_and_trustpub.py`](support/probe_github_sigstore_and_trustpub.py) (offline fixture checks + optional `--live` REST checks).
   - [`support/fixtures/uv_0_13_14_attestations.json`](support/fixtures/uv_0_13_14_attestations.json) (`26,224` B; sanitized public response from `GET /repos/astral-sh/uv/attestations/sha256:103e1da5c916203085dc3ae0291355e057021af81e5063e37a2fe64a7760cf44`, ephemeral `bundle_url` SAS strings removed).
   - [`support/fixtures/gh_trusted_root.jsonl`](support/fixtures/gh_trusted_root.jsonl) (`39,439` B; captured from `gh attestation trusted-root` using `gh 2.103.3`).
2. **Sigstore upstream specifications and implementations:**
   - `sigstore/fulcio@1f2ca20735273e08fa82da1b88029cdc1733d88d`: `pkg/certificate/extensions.go` (exact OID constants `.1.1`–`.1.24` and `asn1.MarshalWithParams(..., "utf8")` for `.1.8`–`.1.24`), `docs/oid-info.md` lines 64–192.
   - `sigstore/protobuf-specs@835da66e062cca0933341ff85f7cd622528b1786`: `protos/sigstore_bundle.proto`, `protos/sigstore_rekor.proto`.
   - `sigstore/rekor-tiles@181c7ad344db2919a358fcc29b2a9210a3d530b0`: `README.md`, `api/proto/rekor/v2/{dsse,hashedrekord,rekor_service}.proto`.
   - `sigstore/sigstore-go@93e81d7978560c07687893c941ed993c7c2206fb`: `pkg/verify/tlog.go` lines 49–325.
   - Live release bundle specimen: `sigstore/cosign@v3.1.6` (`cosign-3.1.6-1.aarch64.rpm.sigstore.json`, `application/vnd.dev.sigstore.bundle.v0.3+json`, Rekor v1 `hashedrekord/0.0.1` + 1 RFC 3161 timestamp).
3. **GitHub documentation, OpenAPI, Actions toolkit, and live REST checks:**
   - `github/docs@6c6156e23d1f3cd3a4425a4d1b0575c101895c78`: `content/repositories/configuring-branches-and-merges-in-your-repository/managing-rulesets/{available-rules-for-rulesets,about-rulesets,creating-rulesets-for-a-repository,managing-rulesets-for-a-repository,troubleshooting-rules}.md`, `content/actions/how-tos/manage-workflow-runs/{re-run-workflows-and-jobs,manually-run-a-workflow}.md`, `content/actions/reference/workflows-and-actions/{dependency-caching,events-that-trigger-workflows}.md`, `content/actions/concepts/security/github_token.md`, `content/repositories/configuring-branches-and-merges-in-your-repository/configuring-pull-request-merges/managing-a-merge-queue.md`, `content/graphql/overview/rate-limits-and-query-limits-for-the-graphql-api.md`, `data/reusables/repositories/{rulesets-bypass-step,rulesets-branch-tag-bypass-optional-step,ruleset-workflow-event-triggers}.md`, and OpenAPI `src/rest/data/{fpt,ghec}-2026-03-10/{pulls,orgs,repos}.json`.
   - `actions/toolkit@0c3a9c332b678ff1e776f93d728a4ad279803abe` (`packages/artifact/src/internal/{find/list-artifacts.ts,upload/upload-artifact.ts}`), `actions/upload-artifact@cf430e030ddbb5b0abf93d22962f4752f3646cd9`, `actions/download-artifact@9000827ccba6bdab643e8b6fd33ac0654aef8333`, `actions/attest@badbb428b0055a04f53d6ce00bda98cf1c04e56e`.
   - Live REST API checks (`2026-12-11`): `GET /orgs/google/rulesets` (`401` unauth / `404` auth non-member), `GET /repos/google/zerocopy/rulesets` (`200` both), `GET /repos/astral-sh/uv/attestations/sha256:103e1da5...` (`200`), `GET /repos/cli/cli/attestations/sha256:2c8e0db5...` (`200`).
4. **`rust-lang/crates.io@cbbc11ac14747909a2ca3a390e192f80190e0f4c`:** `crates/crates_io_trustpub/src/github/{claims.rs,workflows.rs}`, `src/controllers/trustpub/tokens/exchange/mod.rs`, `crates/crates_io_database/src/models/trustpub/data.rs`, `src/controllers/krate/publish.rs`, `src/config/publish_limits.rs`.

## Revalidation

Run the packaged probe offline to verify Fulcio OID `.1.1`–`.1.24` ASN.1 tags, multi-attestation separation, and Rekor v1/v2 + TSA trusted roots (append `--live` to re-check public GitHub REST visibility):

```bash
python3 -B reports/github-release-triggers-org-required-workflows-sigstore-v03-rekor-v2-and-crates-io-trustpub/support/probe_github_sigstore_and_trustpub.py
python3 -B reports/github-release-triggers-org-required-workflows-sigstore-v03-rekor-v2-and-crates-io-trustpub/support/probe_github_sigstore_and_trustpub.py --live
```

Expected: exits `0` with `[PASS]`, confirming all 23 Fulcio OID encodings, GitHub vs. Public Good certificate discrimination, and `log2025-1.rekor.sigstore.dev` (`PKIX_ED25519`) + `timestamp.sigstore.dev` presence. Re-inspect `gh attestation trusted-root` semi-annually for GitHub internal CA/TSA rotations and whenever `actions/attest` switches default signing from Rekor v1 to Rekor v2.
