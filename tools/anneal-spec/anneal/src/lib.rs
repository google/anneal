// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Zero-dependency `#![no_std]` facade for Anneal specifications and in-body
//! proof hints (target MSRV `1.56.0`).
//!
//! By default (`default = []`), this crate compiles zero procedural macros and
//! introduces zero transitive dependencies. Enabling `features = ["spec"]`
//! re-exports syntax-checking specification attributes from
//! `anneal-spec-macros`.
//!
//! Statement-position proof hints (`loop_invariant!`, `proof_assert!`,
//! `snapshot!`) expand to `{{}}` (`ConstLit.zeroSized`, zero runtime ops, zero
//! `clippy::unused_unit` warnings) and must terminate with `;`; tail-position
//! hints without `;` fail closed during lowering
//! (`E_ANNEAL_HINT_TAIL_POSITION`).
//!
//! Downstream crates using `#[cfg_attr(anneal, ...)]` under `-D warnings` on
//! `rustc >= 1.80` should declare `cfg(anneal)` in their own `build.rs` via
//! `println!("cargo:rustc-check-cfg=cfg(anneal)");` (or `[lints.rust]`
//! `unexpected_cfgs`).

#![no_std]

// Legacy Ring-0 HIR compatibility: kept live (unadvertised on stable crates,
// where CLI `--assume-stub` / `request.json` is canonical) so this facade
// satisfies `ci/contracts/assume_stub.toml` consumer lockstep.
#[cfg(feature = "spec")]
pub use anneal_spec_macros::assume_stub;
// Core item-level specification attributes (4 core: spec, pure, model,
// invariant).
#[cfg(feature = "spec")]
pub use anneal_spec_macros::{invariant, model, pure, spec};

// In-body proof-hint macros (3 verbs; invoke as `;`-terminated statements).
// All expand to `{{}}` -> `ConstLit.zeroSized`, zero runtime ops, zero
// `clippy::unused_unit` warnings, and token-general for spec operators (`v@`,
// `math(...)`).
#[macro_export]
macro_rules! loop_invariant {
    ($($tt:tt)*) => {{}};
}

#[macro_export]
macro_rules! proof_assert {
    ($($tt:tt)*) => {{}};
}

#[macro_export]
macro_rules! snapshot {
    ($($tt:tt)*) => {{}};
}
