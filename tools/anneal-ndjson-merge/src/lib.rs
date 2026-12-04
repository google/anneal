// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Out-of-TCB streaming reachable-slice Lean 4 NDJSON merger, chunked
//! `prefix-seal.json` v2 validator/packer, explicit `ImportArtifacts` map
//! builder, and normative `rglob` suffix-module ownership partitioner.
//!
//! Zero trust: every merged `proof_full.ndjson` output is independently
//! verified by unmodified `con-ron --verified` and `ndjson_comparator`.

pub mod artifacts;
pub mod error;
pub mod merge;
pub mod ndjson;
pub mod seal;

pub use artifacts::{ImportArtifactsEntry, build_import_artifacts_map, discover_suffix_modules};
pub use error::{MergeError, exit_code};
pub use merge::{
    MAX_UNIT_NDJSON_BYTES, MergeConfig, MergeStats, MergeTimingStats, PrefixInput,
    SysrootSupplementConfig, SysrootSupplementStats, merge_ndjson,
};
pub use seal::{
    MAX_CHUNK_RAW_BYTES, PackChunksConfig, PackChunksReport, PrefixChunkEntry, PrefixNdjsonCache,
    PrefixSealV2, SUPPORTED_EXPORT_FORMAT_VERSION, ValidatedSeal, load_and_validate_seal,
    pack_ndjson_chunks, sha256_regular_file, validate_seal_policy,
};
