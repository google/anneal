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
[`install-zola/action.yml`](../.github/actions/install-zola/action.yml),
then run the following from this directory:

```sh
zola serve
```

## Deployment

[`docs.yml`](../.github/workflows/docs.yml) builds this site from `main` after
`CI (Trusted)` succeeds, copies the benchmark dashboard from `benchmark-data`
into `/bench/`, assembles the machine-readable agent documentation endpoints
(`/llms.txt`, `/llms-full.txt`, `/capabilities.json`, `/cli-schema.json`,
`/recent-changes.{json,md}`, and `/robots.txt`), and deploys everything
together to GitHub Pages. Do not deploy this site on its own; doing so would
remove `/bench/` and the generated agent documentation endpoints.
