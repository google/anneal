// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cargo invocation recording, configuration, caching, and passthrough.

pub mod cache;
pub mod config;
pub mod flags;
pub mod joiner;
pub mod json_diag;
pub mod recorder;
pub mod runner;

/// Normalize a Cargo package or target name to Rust's `--crate-name` spelling.
pub(crate) fn normalize_crate_name(name: &str) -> String {
    name.replace('-', "_")
}
