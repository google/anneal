// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Experimental real-crate multi-oracle differential driver, programmatic
//! `TbTrace.v1` / Lean `Anneal.MiriTreeBorrows` shadow oracle, orthogonal
//! classifier, and boundary-locked witness shrinker.

pub mod classify;
pub mod ingest;
pub mod json_mini;
pub mod shadow_tb;
pub mod shrink;
pub mod tb_recorder;
pub mod telemetry;
