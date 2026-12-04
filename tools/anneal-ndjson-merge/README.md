<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# `anneal-ndjson-merge`

Out-of-TCB streaming reachable-slice merger for Lean 4 `3.1.0` NDJSON proof
exports.

## Overview

In `module`-mode proof verification, pre-exported shared theory declarations
can be distributed as a chunked `prefix-seal.json` v2 NDJSON cache
(`<= 128 MiB` raw per chunk, compressed `.ndjson.zst` or uncompressed
`.ndjson`) instead of shipping `Anneal.*.olean.private` files to audit runners.
`anneal-ndjson-merge` combines:

1. **Streaming chunked prefix reader (`--seal` / `--cache`)**: reads each chunk
   through a SHA-256 hashing reader into a streaming zstd decoder (or directly
   for uncompressed `.ndjson`), verifying `zstd_bytes`, per-chunk `zstd_sha256`,
   `raw_sha256`, `raw_bytes <= chunk_max_raw_bytes` (`<= 128 MiB`),
   concatenated-archive `zstd_sha256` and `raw_sha256`, global `in`/`il`/`ie` ID
   contiguity, and `decl_count` before emitting output. Single-thread mode
   (`--threads 1` or single-chunk seals) verifies both per-chunk and archive
   digests in one sequential pass; multi-thread mode (`--threads > 1`, default
   `2`) parses chunks across at most `--threads` workers (streaming chunk 0
   directly into the archive hashers) and verifies ordered concatenated archive
   digests over the pinned file descriptors of remaining chunks `1..n`.
2. **Explicit `ImportArtifacts` and normative `rglob` suffix-module helpers**:
   - `import-artifacts` builds the `SpecPreflight` / `TrustedBoundary` JSON
     tuple-array artifact list (`[["Mod", [["...olean"], ["...ir"]]], ...]`)
     recording only existing on-disk `.olean`/`.olean.server`/`.olean.private`
     and `.ir.sig`/`.ir` parts.
   - `suffix-modules` discovers every module owned by a unit's output directory
     recursively (including nested shards such as `Captured.Shard_000` and
     `Proof.IdTree`).
3. **Stdlib-module-membership clean-sysroot supplement**: classifies unresolved
   external constants strictly by exact membership in a pinned toolchain
   `name -> module` inventory (never by namespace prefix), invokes
   clean-sysroot `leanexport` with `env_clear()`, overlaps supplement export
   with Batch-1 cache emission, re-walks the merged graph to verify zero
   remaining unresolved names, and fails closed on any non-sysroot or
   still-missing constant without leaving partial output on disk.
4. **Zero TCB**: every merged `proof_full.ndjson` stream is re-checked
   end-to-end by unmodified `con-ron --verified` and `ndjson_comparator`.

## Deterministic Exit Codes

| Exit Code | Meaning |
| :--- | :--- |
| `0` | Success |
| `2` | CLI usage error, seal policy violation, or malformed NDJSON/JSON |
| `3` | Unresolved constant, conflicting duplicate decl, or metadata mismatch |
| `4` | Seal/chunk digest, size, order, count, or ID-contiguity mismatch |
| `5` | Clean-sysroot `leanexport` subprocess failure or I/O error |
