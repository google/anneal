// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Thin OS/architecture runtime shims for `experimental/isa-generic-live-jit/`.
//!
//! Isolates all platform `unsafe` code outside the `#![no_std]`
//! `#![forbid(unsafe_code)]` verification gate (`isa_generic_live_jit`):
//!
//! - [`slab`]: batched immutable `W^X` / `PR_SET_MDWE`-compatible split
//!   `[RX code][PF_R literal pool]` slab publication (`LinuxSealedMemfd` with
//!   fail-closed degradation).
//! - [`icache`]: per-ISA instruction-cache coherency and remote-core context
//!   synchronization (`membarrier`, `CTR_EL0` `DC CVAU`/`IC IVAU`/`ISB`,
//!   `__ARM_NR_cacheflush`, `__NR_riscv_flush_icache`).
//! - [`unwind`]: fail-closed unwind registration policies (`DwarfAbsptrRecord`
//!   including `DW_CFA_AARCH64_negate_ra_state` and `Arm32LeafOrAbortGate`).
//! - [`epoch`]: `128 B`-aligned Acquire/Release `D1A_epoch_tls` reader
//!   quiescence and atomic [`epoch::DispatchSlot`] publication.

pub mod epoch;
pub mod icache;
pub mod slab;
pub mod unwind;

use isa_generic_live_jit::{Arch, Reject};

/// Errors returned by the runtime slab publication, synchronization, unwind,
/// and epoch reclamation shims.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeError {
    /// Safe verification gate rejected the sidecar or hole assignment.
    Gate(Reject),
    /// Host page size or requested alignment is invalid.
    InvalidPageSize,
    /// Slab layout, entry offset, or buffer size is invalid or overflows.
    InvalidLayout,
    /// Per-ISA literal-pool reach check failed before mapping.
    LiteralReach(Reject),
    /// Platform memory policy denied executable mapping (caller degrades to
    /// unmodified AOT).
    ExecMemoryDenied(i32),
    /// Underlying OS syscall failed with `(operation, errno)`.
    SyscallFailed(&'static str, i32),
    /// Unwind registration policy rejected the requested format/arch pair.
    UnwindPolicy(Reject),
    /// Attempted to seal an empty stencil batch.
    BatchEmpty,
    /// Requested stencil entry offset is out of bounds or misaligned.
    EntryOutOfBounds,
    /// Fixed-capacity epoch thread registry is full.
    EpochRegistryFull,
    /// Operation is not implemented on the current host OS.
    UnsupportedPlatform,
}

impl From<Reject> for RuntimeError {
    fn from(r: Reject) -> Self {
        Self::Gate(r)
    }
}

/// Returns the native [`Arch`] of the current compilation target, if
/// supported.
pub const fn host_arch() -> Option<Arch> {
    #[cfg(target_arch = "x86_64")]
    {
        Some(Arch::X86_64)
    }
    #[cfg(target_arch = "x86")]
    {
        Some(Arch::X86_32)
    }
    #[cfg(target_arch = "aarch64")]
    {
        Some(Arch::AArch64)
    }
    #[cfg(all(target_arch = "arm", target_feature = "thumb-mode"))]
    {
        Some(Arch::Thumb2)
    }
    #[cfg(all(target_arch = "arm", not(target_feature = "thumb-mode")))]
    {
        Some(Arch::Arm32)
    }
    #[cfg(target_arch = "riscv64")]
    {
        Some(Arch::Rv64)
    }
    #[cfg(target_arch = "riscv32")]
    {
        Some(Arch::Rv32)
    }
    #[cfg(not(any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "riscv64",
        target_arch = "riscv32"
    )))]
    {
        None
    }
}

/// Returns `true` iff the current host CPU can natively execute machine code
/// for `arch` (`Arm32`/`Thumb2` interworking on `target_arch = "arm"`, exact
/// [`host_arch`] match on all other targets).
pub const fn host_supports_arch(arch: Arch) -> bool {
    match (host_arch(), arch) {
        (Some(Arch::Arm32 | Arch::Thumb2), Arch::Arm32 | Arch::Thumb2) => true,
        (Some(host), req) => host as u16 == req as u16,
        (None, _) => false,
    }
}
