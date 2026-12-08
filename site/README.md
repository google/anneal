<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Anneal landing page

This directory holds the [Zola](https://www.getzola.org/) source for Anneal's
landing page, published at <https://anneal.rs/>.

## Preview locally

Install the Zola version pinned in
[`install-zola/action.yml`](../.github/actions/install-zola/action.yml), then
run the site staging wrapper from the repository root so root
[`ACKNOWLEDGMENTS.md`](../ACKNOWLEDGMENTS.md) is staged into
`/acknowledgments/`:

```sh
python3 -I -B ci/build_site.py serve
```

## Agent-discovery entrypoints

[`ci/build_site.py`](../ci/build_site.py) generates machine-readable agent and
crawler entrypoints at build time from canonical repository files (never check
generated copies into `site/static/`):

- `/llms.txt`: Concise `llmstxt.org` index linking user-facing skills and raw
  Markdown documentation.
- `/llms-full.txt`: Concise single-file Markdown user bundle (`README.md`, the
  `cargo-anneal` skill, and `docs/generated/mir_coverage.md`), bounded by a
  fail-closed 150 KiB cap.
- `/skills/<name>/SKILL.md`: The four user-facing skills (`cargo-anneal`,
  `spec-authoring`, `proof-scaling`, and `boundary-audit`); contributor-only
  skills are excluded.
- `/.well-known/agent-skills/index.json`: Agent Skills Discovery v0.2.0 index
  carrying SHA-256 digests computed from the exact served `SKILL.md` bytes.
- `/.well-known/security.txt`: RFC 9116 security disclosure metadata with
  `Canonical:` bound to `--base-url`. Renew `SECURITY_TXT_EXPIRES` in
  [`ci/build_site.py`](../ci/build_site.py) at least annually so `Expires:`
  stays within one year per RFC 9116.
- `/robots.txt`: Crawler rules (including `Sitemap:` when `generate_sitemap` is
  enabled in [`site/zola.toml`](zola.toml)).

During `build`, `ci/build_site.py` stages these files under `static/` for
`zola check`/`zola serve` and writes them directly into `--output-dir` after
`zola build` so `.well-known/` files are guaranteed present in the published
Pages artifact regardless of Zola's dotfile handling.

## Deployment

GitHub Pages serves one site per repository, and each deployment replaces the
whole site. The landing page shares `anneal.rs` with the benchmark dashboards
(at `/bench/`). [`docs.yml`](../.github/workflows/docs.yml) invokes
[`ci/build_site.py`](../ci/build_site.py) from the repository root to build
this site and `/acknowledgments/` into the root of that combined site, copies
the benchmark dashboards into `bench/`, and deploys everything together. Do not
deploy this site on its own; doing so would remove the benchmark dashboards.
