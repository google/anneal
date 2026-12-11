// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! ISA-generic `ANLJIT02` stencil verification gate.
//!
//! Strictly `#![no_std]` and `#![forbid(unsafe_code)]`, with zero heap
//! allocation on the admission hot path: callers supply the output buffer.
//! Supports `x86`, `x86_64`, `AArch64`, `ARM32`, `Thumb-2`, `RV32`, and
//! `RV64` (default fixed-width `-c`, with validated opt-in `RVC`).

#![no_std]
#![forbid(unsafe_code)]

pub mod codecs;
pub mod gate;
pub mod profiles;
pub mod sidecar;

pub use codecs::{
    a64_decode_bitmask, a64_encode_bitmask, arm_decode_modimm, arm_encode_modimm,
    rv64_lui_addiw_value, rv_hi_lo_atomic, t2_decode_modimm, t2_encode_modimm,
};
pub use gate::{
    instantiate_stencil, validate_literal_pool_reach, zc_pow2_holes, GateCfg, LiteralLoadKind,
    VerifiedSidecar,
};
pub use profiles::{sign_dispatch_ptr, verify_cfi_preamble, CfiPreambleExpectation};
pub use sidecar::{
    parse_header, slot_at, template_bytes, Arch, Header, PatchSlotKind, Reject, Slot, UnwindFormat,
    CFI_BTI, CFI_CET_IBT, CFI_KCFI, CFI_PAC, CFI_SCS, HDR_LEN, MAGIC, MAX_SLOTS_PER_STENCIL,
    POL_RVC, SCHEMA_VERSION, SLOT_LEN,
};
