<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# `anneal-statement`

Out-of-TCB renderer and differ for one-page `anneal-verification-statement/1`
summaries (Markdown and JSON), located under `tools/anneal-statement/` outside
Anneal's trusted computing base (`trusted/`).

## Design & Provenance Labels

Every emitted receipt-derived and supplied-sidecar field across the statement
sections (`subject`, `claim`, `assumptions`, `semantics`, `trusted_base`,
`non_vacuity`, plus top-level `tainted` and `scrutiny`) carries an explicit
entry in `field_provenance` distinguishing receipt-verified facts from sidecars
(omitted optional sidecars carry no entry so `--diff` enforces sidecar parity;
container metadata `schema`, `statement_sha256`, `inspect_source`, `reproduce`,
and `field_provenance` describe the statement envelope itself):

| Label | Meaning |
| :--- | :--- |
| `receipt` | Read from live `cargo anneal inspect --format=json` output. |
| `receipt-raw` | Read from a field in the live-validated raw Receipt v3 JSON that `inspect` checks on input without echoing (for example, `audit.mirProfileVersion`). |
| `receipt-supplied` | Read from receipt fields when `--inspect-json` was supplied instead of running live `cargo-anneal` (cross-checked against the raw receipt for internal consistency, NOT live-verified). |
| `sidecar-bound` | Read from a source or sidecar file whose SHA-256 matches a digest committed by the validated receipt (`sources[]`, `spec_closure_sha256`, `capture_sha256`). |
| `sidecar-unbound` | Read from a local file not committed by a receipt digest (`trusted/root-manifest.sha256`, or an optional external semantics profile card). Never presented as receipt-verified. |

The renderer reads four read-only inputs:

1. **Receipt v3** validated by
   `cargo anneal inspect --format=json --passive --unknown-fields=deny` (must
   exit `0` with zero invariant violations, policy violations, or unrecognized
   fields; `--passive` allows valid tainted receipts to be rendered with their
   taint banners and scrutiny caps intact) plus raw `audit.mirProfileVersion`.
2. **Receipt-bound `sources[]` `.rs` files**, `spec-surface.golden.json`, and
   `Spec.lean` (extracting literal `#[cfg_attr(anneal, anneal::spec(...))]` and
   `#[anneal::spec(...)]` Rust contracts, flagging specifications longer than
   the Rust code they cover, and listing expanded contracts and Lean
   declaration names).
3. **`capture.json`** (`program.mir_profile_version`, verified against
   `capture_sha256` and cross-checked with `audit.mirProfileVersion`).
4. **`trusted/root-manifest.sha256`** (and an optional external semantics
   profile card), strictly labeled `sidecar-unbound`.

## Usage

Render a one-page Markdown verification statement (pass `--source-root` as the
package root containing `Cargo.toml`, since receipt `sources[].relative_path`
entries are package-root-relative):

```sh
cargo run --manifest-path tools/anneal-statement/Cargo.toml -- \
  --receipt path/to/receipt.json \
  --source-root path/to/crate \
  --spec-closure path/to/spec-surface.golden.json \
  --capture-json path/to/capture.json \
  --root-manifest trusted/root-manifest.sha256 \
  --format markdown
```

Compare base and head verification statements (`--diff`):

```sh
cargo run --manifest-path tools/anneal-statement/Cargo.toml -- \
  --diff \
  --base-receipt base/receipt.json \
  --head-receipt head/receipt.json \
  --format markdown
```

You can pass optional per-side sidecar flags (`--base-source-root` /
`--head-source-root`, `--base-spec-closure` / `--head-spec-closure`,
`--base-spec-lean` / `--head-spec-lean`, `--base-capture-json` /
`--head-capture-json`, `--base-artifacts-dir` / `--head-artifacts-dir`,
`--base-root-manifest` / `--head-root-manifest`, `--base-profile-card` /
`--head-profile-card`).

For convenience, `--diff` also accepts `--no-regressions` (requires live
`--base-receipt` / `--head-receipt` without `--*-inspect-json`; exits `1` when
`has_regressions` is `true`, mirroring `cargo anneal inspect --diff`
`--no-regressions`), pre-rendered `--base-statement` / `--head-statement` JSON
files validated by their unkeyed `statement_sha256` integrity checksum, and
`--inspect-json` / `--*-inspect-json` for pre-captured inspect output
(`inspect_source: supplied`, with receipt fields downgraded to
`receipt-supplied`). In live `--base-receipt` / `--head-receipt` mode,
`anneal-statement --diff` also invokes live `cargo anneal inspect --diff` and
merges its Tier-A assurance regressions into `has_regressions`. Because
`anneal-statement` is an out-of-TCB presentation tool, `cargo anneal inspect`
`--diff --no-regressions` remains the authoritative trusted CI gate.

## External Profile Card Format (`--profile-card`)

When `--profile-card` (or `--base-profile-card` / `--head-profile-card`) is
supplied, `anneal-statement` hashes the supplied file bytes directly into
`semantics.profile_card_sha256` (`sidecar-unbound`) and parses a self-declared
64-lowercase-hex content digest into `semantics.profile_card_declared_hash`
(`sidecar-unbound`) from either:

- a Markdown table row containing `Canonical Content Hash` and a
  backtick-quoted 64-hex SHA-256 digest (for example,
  `| **Canonical Content Hash** | \`<64-hex>\` |`), or
- a `Canonical-Content-SHA256: <64-hex>` header comment (on the same line or
  the immediately following line).
