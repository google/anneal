// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Undefined Behavior fault classification re-exported from
//! [`anneal_testkit::oracle_core`] alongside [`ExpectedUbSpec`] definitions.

pub use anneal_testkit::oracle_core::{
    UbFaultClass, classify_ub_fault_detail, is_rust_scheduled_return_decode_fault,
    ub_fault_causes_compatible,
};

use super::*;

/// Expected Undefined Behavior fault cause and authority diagnostic markers
/// required on [`crate::spec::ExpectedCaseClass::UndefinedBehavior`] cases so
/// negative UB tests cannot pass for an unrelated fault.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExpectedUbSpec {
    pub class: UbFaultClass,
    pub miri_marker: String,
    #[serde(default)]
    pub lean_marker: Option<String>,
    #[serde(default)]
    pub lean_refusal_marker: Option<String>,
    #[serde(default)]
    pub mir_eval_marker: Option<String>,
}

impl ExpectedUbSpec {
    pub fn new(
        class: UbFaultClass,
        miri_marker: impl Into<String>,
        lean_marker: Option<&str>,
    ) -> Self {
        Self {
            class,
            miri_marker: miri_marker.into(),
            lean_marker: lean_marker.map(str::to_owned),
            lean_refusal_marker: None,
            mir_eval_marker: None,
        }
    }

    /// Require conservative Lean `CaptureRefused` outcomes on this UB case (or
    /// in `StrictVerbatim` when the spec also requires strict-mode refusal) to
    /// contain `marker` instead of accepting unrelated refusals.
    pub fn with_lean_refusal_marker(mut self, marker: impl Into<String>) -> Self {
        self.lean_refusal_marker = Some(marker.into());
        self
    }

    /// Require `anneal-mir-eval` `FaultUb` diagnostics to match `marker`.
    pub fn with_mir_eval_marker(mut self, marker: impl Into<String>) -> Self {
        self.mir_eval_marker = Some(marker.into());
        self
    }
}
