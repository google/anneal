<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Releasing Anneal (Maintainers)

This document covers building the local omnibus toolchain archive from a source
checkout and cutting published `cargo-anneal` alpha releases. For day-to-day
contributor build and test workflows, see
[Scaffolding and testing](scaffolding.md). For end-user installation, see the
[Quickstart](../quickstart.md).

## Build and install a local omnibus archive

On `main`, `trusted/cargo-anneal/Cargo.toml` and `Cargo.lock` remain at
`0.0.0-dev` with an all-zero archive digest so remote `cargo anneal setup` is
disabled in source checkouts. To build and install the pinned tools from a
source checkout with Nix flakes enabled, keep the same installation cache for
setup and verification:

```sh
mkdir -p target
nix build .#omnibus-archive --max-jobs 1 --cores 2 --out-link target/omnibus-link
export XDG_CACHE_HOME="$(mktemp -d)"
cargo run --locked -p cargo-anneal -- setup --local-archive target/omnibus-link
cargo run --locked -p cargo-anneal -- verify \
  --request trusted/cargo-anneal/assets/scalar/request.json
```

See [Scaffolding and testing](scaffolding.md) for running workspace tests,
filtering `installed_smoke` cases, and verifying crate packaging.

## Cut the release

Before the first publication, create the GitHub environment `release` with
required reviewers and a deployment branch rule allowing only `main`. In the
crates.io settings for `cargo-anneal`, add a trusted publisher for
`google/anneal`, workflow `release.yml`, and environment `release`. These
environment bindings keep credentials scoped to the publication job. See
[crates.io Trusted Publishing](https://crates.io/docs/trusted-publishing).

1. Run **Release** (`workflow_dispatch`) on `main`. Enter the desired
   `0.2.0-alpha.<N>` version (such as `0.2.0-alpha.17`), keep `branch` set to
   `main`, and optionally pass a 40-character first-parent `main` `commit` SHA
   (leave blank to release current `main` `HEAD`). On `main`,
   `trusted/cargo-anneal/Cargo.toml` and `Cargo.lock` remain at `0.0.0-dev`
   with an all-zero archive digest; cutting a release opens no pull request and
   pushes no commits to `main`.
2. Wait for `anneal-build-archive`, `anneal-host-archive`, and
   `anneal-qualify-package` to finish on Ubuntu 24.04. Running release scripts
   and composite actions from the dispatched `main` workflow revision, the
   workflow resolves and pins the target commit SHA, builds the
   `x86_64-unknown-linux-gnu` omnibus archive from an isolated detached
   checkout of that commit, publishes it to a commit-and-digest-addressed
   GitHub prerelease (`anneal-toolchain-<commit12>-<sha256_16>`) after
   verifying GitHub's asset SHA-256, checks `release` environment protections,
   stamps the isolated target checkout in place, installs the packaged `.crate`,
   runs remote `cargo anneal setup` twice, and runs `ci/probe_alpha.py`.
3. Verify the resolved commit SHA, hosted toolchain digest, and qualification
   log, then approve the `release` deployment. Because `main` remains unpinned
   (`anneal-v<version>` tags commit `C`), `release` approvers act as the human
   review gate for the stamped release metadata before crates.io upload.
   `anneal-publish-crate` re-verifies SemVer ordering, live hosted archive
   integrity, and exact packaged source parity, publishes `cargo-anneal` from a
   freshly stamped clean checkout via OIDC, and verifies the uploaded `.crate`
   and crates.io checksum; `anneal-publish-github` tags `C` as
   `anneal-v<version>` and publishes path-scoped GitHub Release notes.

## Tag ordering, cutover floor, and recovery

Concurrent merges to `main` do not disturb an in-flight release, and failed
qualification or rejected deployment approvals leave the SemVer version
reusable on a subsequent commit.

`resolve-and-validate` checks `anneal-v*` Git tags on `origin/main`
first-parent history against un-yanked crates.io versions:

- It fails closed if the target `anneal-v<version>` tag already exists without
  a matching crates.io release.
- It fails closed if any un-yanked crates.io release strictly above both the
  pre-standalone cutover high-water mark (`0.2.0-alpha.14`, published before
  the split at
  [`anneal-v0.2.0-alpha.14`](https://github.com/google/zerocopy/tree/anneal-v0.2.0-alpha.14/))
  and the highest existing `anneal-v*` tag lacks a first-parent
  `anneal-v*` tag on `main`.
- It pins the standalone cutover floor commit (`PRE_STANDALONE_FLOOR_COMMIT` in
  `ci/alpha_release.py`, `c62e87e388ed278c355cb933b9ed95cefb696e50`) so every
  standalone release commit must strictly descend from the cutover commit on
  `origin/main` first-parent history even before the first `anneal-v*` tag
  exists in `google/anneal`.

Post-crate recovery re-dispatch applies to commit-bound releases
(`anneal-toolchain-<C12>-<D16>`): if a transient failure occurs during archive
hosting, qualification, or GitHub Release creation, rerun the failed jobs
within the 24-hour (`retention-days: 1`) `upload-file-artifact` window; once
that artifact expires (or after `cargo publish` succeeds), dispatch **Release**
again for the same commit and version to rebuild or complete
`anneal-v<version>` against the published crate's commit and toolchain digest.
If any un-yanked crates.io release strictly above both the pre-standalone
cutover high-water mark (`0.2.0-alpha.14`) and the highest `anneal-v*` tag
lacked its `anneal-v<version>` tag, push that tag onto its first-parent release
commit manually before dispatching a newer version.
