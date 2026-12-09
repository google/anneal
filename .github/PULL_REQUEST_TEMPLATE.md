<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

<!-- Describe the motivation, behavioral change, and verification for this PR.
For single-commit PRs, match the commit message prose verbatim. -->

## Checklist

- [ ] If modifying `trusted/lean/Trusted/MirSemantics/` or
  `trusted/rustc-capture/`: added or updated a live-Miri UB regression probe
  under `tests/differential/` (and a guard-mutation entry under
  `ci/guard_mutation/` when introducing or modifying an admission/UB guard),
  or explained in the PR description why no new Miri UB probe applies.
- [ ] Verified changes locally and confirmed relevant CI checks pass.
