// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Axis 2: batched immutable `W^X` / `PR_SET_MDWE`-compatible split
//! `[RX code][PF_R literal pool]` slab publication (`SlabPublisher`).

use std::ptr::NonNull;

use isa_generic_live_jit::{
    sign_dispatch_ptr, validate_literal_pool_reach, Arch, LiteralLoadKind, Reject, VerifiedSidecar,
    CFI_BTI, CFI_CET_IBT, CFI_KCFI, CFI_PAC, POL_RVC,
};

use crate::icache::IcacheSyncReceipt;
use crate::RuntimeError;

/// ISA-exact trapping instruction encoding used to fill unused executable
/// padding bytes inside an `RX` slab.
///
/// Uses RISC-V Spec 1.5 permanently reserved all-ones `[0xff, 0xff]` on
/// `RV32`/`RV64` so trailing padding can never combine with a stencil ending in
/// `[0x73, 0x00]` to synthesize `ecall` (`0x0000_0073`).
pub const fn trap_pad_unit(arch: Arch) -> &'static [u8] {
    match arch {
        Arch::X86_64 | Arch::X86_32 => &[0xcc],     // INT3
        Arch::AArch64 => &[0x00, 0x00, 0x00, 0x00], // UDF #0
        Arch::Rv64 | Arch::Rv32 => &[0xff, 0xff],   // Permanent all-ones illegal
        Arch::Arm32 => &[0xf0, 0x00, 0xf0, 0xe7],   // A1 UDF #0 (0xe7f000f0 LE)
        Arch::Thumb2 => &[0x00, 0xde],              // T1 UDF #0 (0xde00 LE)
    }
}

fn fill_trap_padding_slice(dst: &mut [u8], arch: Arch) -> Result<(), RuntimeError> {
    let unit = trap_pad_unit(arch);
    if dst.len() % unit.len() != 0 {
        return Err(RuntimeError::InvalidLayout);
    }
    if unit.len() == 1 {
        dst.fill(unit[0]);
    } else {
        for chunk in dst.chunks_exact_mut(unit.len()) {
            chunk.copy_from_slice(unit);
        }
    }
    Ok(())
}

/// Validate `(arch, pol, base_addr, byte_offset)` against `code_used` and
/// compute the dispatch-signed entry address (`base_addr + byte_offset`,
/// setting LSB `| 1` on Thumb-2).
pub const fn compute_signed_entry(
    arch: Arch,
    pol: u32,
    base_addr: usize,
    code_used: usize,
    byte_offset: usize,
) -> Result<usize, RuntimeError> {
    if pol & !POL_RVC != 0 || ((pol & POL_RVC != 0) && !arch.is_riscv()) {
        return Err(RuntimeError::Gate(Reject::BadPolicyFlags));
    }
    let align = arch.template_alignment(pol);
    if base_addr == 0 || base_addr % align != 0 {
        return Err(RuntimeError::InvalidLayout);
    }
    if byte_offset >= code_used {
        return Err(RuntimeError::EntryOutOfBounds);
    }
    if byte_offset % align != 0 {
        return Err(RuntimeError::EntryOutOfBounds);
    }
    let Some(raw) = base_addr.checked_add(byte_offset) else {
        return Err(RuntimeError::InvalidLayout);
    };
    Ok(sign_dispatch_ptr(arch, raw))
}

/// Default recommended stencil batch size amortizing `membarrier SYNC_CORE`.
pub const DEFAULT_BATCH_SIZE: usize = 64;

/// Policy governing slab publication and fail-closed fallback.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PublishPolicy {
    /// Require sealed `memfd_create` + `F_SEAL_WRITE|GROW|SHRINK|SEAL` split
    /// `RX + PF_R` mapping (`PR_SET_MDWE`-compatible; never calls `mprotect`
    /// `RW -> RX`).
    SealedMemfdOnly,
    /// Prefer sealed `memfd_create`, falling back to fresh anonymous
    /// `mmap(RW) -> mprotect(RX)` only when `memfd_create` is blocked by the
    /// environment (never maps `RWX`).
    SealedMemfdWithAnonFallback,
}

/// Active OS mechanism used to map a [`SealedSlab`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PublishMode {
    /// Immutable `F_SEAL_WRITE|GROW|SHRINK|SEAL` `memfd` split `RX + PF_R`.
    LinuxSealedMemfd,
    /// Fresh anonymous `RW -> RX` (`mprotect`, never `RWX`).
    LinuxAnonFreshMprotect,
}

/// Page-aligned contiguous split `[RX code][PF_R literal pool]` slab geometry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SlabLayout {
    pub page_size: usize,
    pub effective_align: usize,
    pub code_map_len: usize,
    pub pool_map_len: usize,
    pub total_len: usize,
}

impl SlabLayout {
    /// Compute page-aligned layout enforcing `page_size` (power of two
    /// `>= 4096`) and `ANLJIT02` `min_page_align_log2` (`12`, `14`, or `16`).
    pub const fn compute(
        page_size: usize,
        min_page_align_log2: u8,
        code_bytes: usize,
        pool_bytes: usize,
    ) -> Result<Self, RuntimeError> {
        if page_size < 4096 || (page_size & (page_size - 1)) != 0 {
            return Err(RuntimeError::InvalidPageSize);
        }
        if !(min_page_align_log2 == 12 || min_page_align_log2 == 14 || min_page_align_log2 == 16) {
            return Err(RuntimeError::InvalidPageSize);
        }
        if code_bytes == 0 {
            return Err(RuntimeError::InvalidLayout);
        }
        let min_align = 1usize << min_page_align_log2;
        let effective_align = if page_size >= min_align {
            page_size
        } else {
            min_align
        };
        let Some(code_map_len) = align_up(code_bytes, effective_align) else {
            return Err(RuntimeError::InvalidLayout);
        };
        let pool_map_len = if pool_bytes == 0 {
            0
        } else {
            match align_up(pool_bytes, effective_align) {
                Some(v) => v,
                None => return Err(RuntimeError::InvalidLayout),
            }
        };
        let Some(total_len) = code_map_len.checked_add(pool_map_len) else {
            return Err(RuntimeError::InvalidLayout);
        };
        if total_len > isize::MAX as usize {
            return Err(RuntimeError::InvalidLayout);
        }
        Ok(Self {
            page_size,
            effective_align,
            code_map_len,
            pool_map_len,
            total_len,
        })
    }
}

const fn align_up(val: usize, align: usize) -> Option<usize> {
    let rem = val % align;
    if rem == 0 {
        Some(val)
    } else {
        val.checked_add(align - rem)
    }
}

/// Query the host OS page size (`4 KiB`, `16 KiB`, or `64 KiB`).
pub fn host_page_size() -> Result<usize, RuntimeError> {
    #[cfg(target_os = "linux")]
    {
        const SC_PAGESIZE: i32 = 30;
        extern "C" {
            fn sysconf(name: i32) -> isize;
        }
        // SAFETY: `sysconf(_SC_PAGESIZE)` takes a scalar selector and has no
        // pointer arguments.
        let raw = unsafe { sysconf(SC_PAGESIZE) };
        if raw <= 0 {
            return Err(RuntimeError::InvalidPageSize);
        }
        let ps = raw as usize;
        if ps < 4096 || (ps & (ps - 1)) != 0 {
            return Err(RuntimeError::InvalidPageSize);
        }
        Ok(ps)
    }
    #[cfg(not(target_os = "linux"))]
    {
        Err(RuntimeError::UnsupportedPlatform)
    }
}

/// Immutable, sealed, icache-synchronized split `[RX code][PF_R literal pool]`
/// slab. Unmaps its contiguous virtual address span on [`Drop`].
pub struct SealedSlab {
    arch: Arch,
    base: NonNull<u8>,
    layout: SlabLayout,
    code_used: usize,
    pool_used: usize,
    mode: PublishMode,
    icache_receipt: IcacheSyncReceipt,
}

// SAFETY: `SealedSlab` owns an immutable read-execute code mapping and an
// immutable read-only literal-pool mapping; readers never mutate the slab and
// reclamation occurs only after `EpochDomain::reclaim_barrier` drains readers.
unsafe impl Send for SealedSlab {}
unsafe impl Sync for SealedSlab {}

impl SealedSlab {
    pub const fn arch(&self) -> Arch {
        self.arch
    }

    pub const fn layout(&self) -> SlabLayout {
        self.layout
    }

    pub const fn mode(&self) -> PublishMode {
        self.mode
    }

    pub const fn icache_receipt(&self) -> IcacheSyncReceipt {
        self.icache_receipt
    }

    pub const fn code_ptr(&self) -> *const u8 {
        self.base.as_ptr() as *const u8
    }

    pub const fn code_used(&self) -> usize {
        self.code_used
    }

    pub const fn pool_used(&self) -> usize {
        self.pool_used
    }

    /// Pointer to the adjacent read-only (`PF_R`) literal-pool region, or
    /// `None` when `pool_map_len == 0`.
    pub fn pool_ptr(&self) -> Option<*const u8> {
        if self.layout.pool_map_len == 0 {
            None
        } else {
            // SAFETY: `code_map_len < total_len` within the owned contiguous
            // mapping.
            Some(unsafe { self.base.as_ptr().add(self.layout.code_map_len) as *const u8 })
        }
    }

    /// Compute the dispatch-signed entry address for `byte_offset` inside the
    /// verified code region (enforcing `arch == self.arch`, valid `pol`, ISA
    /// alignment under `pol`, and setting LSB `| 1` on Thumb-2).
    pub fn entry_addr(
        &self,
        arch: Arch,
        pol: u32,
        byte_offset: usize,
    ) -> Result<usize, RuntimeError> {
        if arch != self.arch {
            return Err(RuntimeError::Gate(Reject::BadArch));
        }
        compute_signed_entry(
            arch,
            pol,
            self.base.as_ptr() as usize,
            self.code_used,
            byte_offset,
        )
    }

    /// Publish raw verified code and optional literal-pool bytes into a
    /// contiguous split `[RX code][PF_R literal pool]` slab and flush
    /// instruction caches before returning.
    ///
    /// Fails closed with `Err(RuntimeError::Gate(Reject::BadArch))` before
    /// mapping if `arch` is not executable on the current host CPU
    /// ([`crate::host_supports_arch`]).
    pub fn publish(
        arch: Arch,
        code: &[u8],
        pool: &[u8],
        min_page_align_log2: u8,
        policy: PublishPolicy,
    ) -> Result<Self, RuntimeError> {
        if !crate::host_supports_arch(arch) {
            return Err(RuntimeError::Gate(Reject::BadArch));
        }
        if code.len() % trap_pad_unit(arch).len() != 0 {
            return Err(RuntimeError::InvalidLayout);
        }
        let page_size = host_page_size()?;
        let layout = SlabLayout::compute(page_size, min_page_align_log2, code.len(), pool.len())?;
        #[cfg(all(
            target_os = "linux",
            any(
                target_arch = "x86_64",
                target_arch = "x86",
                target_arch = "aarch64",
                target_arch = "arm",
                target_arch = "riscv64",
                target_arch = "riscv32",
            )
        ))]
        {
            linux_impl::publish_linux(arch, code, pool, layout, policy)
        }
        #[cfg(not(all(
            target_os = "linux",
            any(
                target_arch = "x86_64",
                target_arch = "x86",
                target_arch = "aarch64",
                target_arch = "arm",
                target_arch = "riscv64",
                target_arch = "riscv32",
            )
        )))]
        {
            let _ = (arch, code, pool, layout, policy);
            Err(RuntimeError::UnsupportedPlatform)
        }
    }
}

impl Drop for SealedSlab {
    fn drop(&mut self) {
        #[cfg(all(
            target_os = "linux",
            any(
                target_arch = "x86_64",
                target_arch = "x86",
                target_arch = "aarch64",
                target_arch = "arm",
                target_arch = "riscv64",
                target_arch = "riscv32",
            )
        ))]
        {
            // SAFETY: `base` and `total_len` are the exact contiguous mapping
            // owned uniquely by `self`.
            unsafe {
                linux_impl::unmap_region(self.base.as_ptr(), self.layout.total_len);
            }
        }
    }
}

/// Metadata for one verified stencil placed inside a [`PublishedBatch`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PublishedStencil {
    /// Byte offset of stencil start inside the slab's RX code region.
    pub code_offset: usize,
    /// Byte length of the instantiated stencil.
    pub code_len: usize,
    /// Relative entry offset inside the stencil.
    pub entry_rel: usize,
    /// Dispatch-signed absolute entry address (`entry | 1` on Thumb-2).
    pub signed_entry: usize,
    /// Optional byte offset of this stencil's literal-pool slice inside the
    /// adjacent `PF_R` pool region (relative to `pool_ptr()`).
    pub pool_rel: Option<usize>,
}

/// Batch of verified stencils sealed into one immutable [`SealedSlab`].
pub struct PublishedBatch {
    slab: SealedSlab,
    stencils: Vec<PublishedStencil>,
}

impl PublishedBatch {
    pub const fn slab(&self) -> &SealedSlab {
        &self.slab
    }

    pub fn stencils(&self) -> &[PublishedStencil] {
        &self.stencils
    }
}

struct StagedEntry {
    code_offset: usize,
    code_len: usize,
    entry_rel: usize,
    isa_feature_policy: u32,
    literal_pc_rel: Option<usize>,
    pool_rel: Option<usize>,
}

/// Accumulates verified stencils through Axis 1 (`VerifiedSidecar`) and seals
/// them as one batched immutable `[RX code][PF_R pool]` slab with per-ISA
/// literal-pool reach checks.
pub struct SlabBatchBuilder {
    arch: Arch,
    min_page_align_log2: u8,
    load_kind: LiteralLoadKind,
    code_buf: Vec<u8>,
    pool_buf: Vec<u8>,
    staged: Vec<StagedEntry>,
}

impl SlabBatchBuilder {
    pub fn new(
        arch: Arch,
        min_page_align_log2: u8,
        load_kind: LiteralLoadKind,
    ) -> Result<Self, RuntimeError> {
        if !(min_page_align_log2 == 12 || min_page_align_log2 == 14 || min_page_align_log2 == 16) {
            return Err(RuntimeError::InvalidPageSize);
        }
        Ok(Self {
            arch,
            min_page_align_log2,
            load_kind,
            code_buf: Vec::new(),
            pool_buf: Vec::new(),
            staged: Vec::new(),
        })
    }

    /// Instantiate `verified` through the `#![forbid(unsafe_code)]` gate and
    /// stage the verified bytes (plus an optional `PF_R` literal-pool slice
    /// referenced by instruction offset `literal_pc_rel`) into this batch.
    ///
    /// Atomic on error: validates all preconditions (including CFI entry
    /// alignment/preamble agreement and non-empty `pool_entry`) before mutating
    /// internal code or literal-pool buffers.
    pub fn push_verified_stencil(
        &mut self,
        verified: &VerifiedSidecar<'_>,
        holes: &[i64],
        blind_key: Option<u64>,
        entry_rel: usize,
        literal_pc_rel: Option<usize>,
        pool_entry: Option<&[u8]>,
    ) -> Result<usize, RuntimeError> {
        let hdr = verified.header();
        if hdr.arch != self.arch {
            return Err(RuntimeError::Gate(isa_generic_live_jit::Reject::BadArch));
        }
        if hdr.min_page_align_log2 > self.min_page_align_log2 {
            return Err(RuntimeError::InvalidPageSize);
        }

        let tmpl_len = verified.template().len();
        if entry_rel >= tmpl_len {
            return Err(RuntimeError::EntryOutOfBounds);
        }
        let align = self.arch.template_alignment(hdr.isa_feature_policy);
        if entry_rel % align != 0 {
            return Err(RuntimeError::EntryOutOfBounds);
        }
        const PREAMBLE_CFI_MASK: u32 = CFI_CET_IBT | CFI_BTI | CFI_PAC | CFI_KCFI;
        if let Some(exp) = verified.cfi_expectation() {
            if entry_rel != exp.entry {
                return Err(RuntimeError::Gate(isa_generic_live_jit::Reject::CfiPreamble));
            }
        } else if (hdr.cfi_profile_flags & PREAMBLE_CFI_MASK) != 0 {
            return Err(RuntimeError::Gate(isa_generic_live_jit::Reject::CfiPreamble));
        }
        if let Some(pc_rel) = literal_pc_rel {
            if pc_rel >= tmpl_len || pc_rel % align != 0 {
                return Err(RuntimeError::InvalidLayout);
            }
        }
        if literal_pc_rel.is_some() != pool_entry.is_some() {
            return Err(RuntimeError::InvalidLayout);
        }
        if let Some(bytes) = pool_entry {
            if bytes.is_empty() {
                return Err(RuntimeError::InvalidLayout);
            }
        }

        let unit = trap_pad_unit(self.arch);
        if tmpl_len % unit.len() != 0 {
            return Err(RuntimeError::InvalidLayout);
        }
        // Always separate consecutive stencils by at least one `trap_pad_unit`
        // before 16-byte alignment so cross-stencil byte boundaries cannot
        // synthesize forbidden trap-scan instruction sequences.
        let min_offset = if self.code_buf.is_empty() {
            0
        } else {
            self.code_buf
                .len()
                .checked_add(unit.len())
                .ok_or(RuntimeError::InvalidLayout)?
        };
        let code_offset = align_up(min_offset, 16).ok_or(RuntimeError::InvalidLayout)?;
        let pad_len = code_offset - self.code_buf.len();
        if pad_len % unit.len() != 0 {
            return Err(RuntimeError::InvalidLayout);
        }

        let mut tmp = vec![0u8; tmpl_len];
        let written = verified.instantiate(holes, blind_key, &mut tmp)?;

        // All fallible checks have succeeded; commit padding + code + pool.
        if pad_len > 0 {
            let start = self.code_buf.len();
            self.code_buf.resize(code_offset, 0);
            fill_trap_padding_slice(&mut self.code_buf[start..code_offset], self.arch)?;
        }
        self.code_buf.extend_from_slice(&tmp[..written]);

        let pool_rel = if let Some(bytes) = pool_entry {
            while self.pool_buf.len() % 8 != 0 {
                self.pool_buf.push(0);
            }
            let off = self.pool_buf.len();
            self.pool_buf.extend_from_slice(bytes);
            Some(off)
        } else {
            None
        };

        let idx = self.staged.len();
        self.staged.push(StagedEntry {
            code_offset,
            code_len: written,
            entry_rel,
            isa_feature_policy: hdr.isa_feature_policy,
            literal_pc_rel,
            pool_rel,
        });
        Ok(idx)
    }

    /// Validate per-ISA literal-pool reach for every staged stencil against
    /// final page-aligned offsets, publish the immutable `[RX][PF_R]` slab,
    /// flush instruction caches, and return the sealed [`PublishedBatch`].
    pub fn seal(self, policy: PublishPolicy) -> Result<PublishedBatch, RuntimeError> {
        if self.staged.is_empty() {
            return Err(RuntimeError::BatchEmpty);
        }
        let page_size = host_page_size()?;
        let layout = SlabLayout::compute(
            page_size,
            self.min_page_align_log2,
            self.code_buf.len(),
            self.pool_buf.len(),
        )?;

        for entry in &self.staged {
            if let (Some(pc_rel), Some(pool_rel)) = (entry.literal_pc_rel, entry.pool_rel) {
                let pc_off = (entry.code_offset as u64)
                    .checked_add(pc_rel as u64)
                    .ok_or(RuntimeError::InvalidLayout)?;
                let pool_off = (layout.code_map_len as u64)
                    .checked_add(pool_rel as u64)
                    .ok_or(RuntimeError::InvalidLayout)?;
                validate_literal_pool_reach(self.arch, self.load_kind, pc_off, pool_off)
                    .map_err(RuntimeError::LiteralReach)?;
            }
        }

        let slab = SealedSlab::publish(
            self.arch,
            &self.code_buf,
            &self.pool_buf,
            self.min_page_align_log2,
            policy,
        )?;

        let mut stencils = Vec::with_capacity(self.staged.len());
        for entry in &self.staged {
            let entry_off = entry
                .code_offset
                .checked_add(entry.entry_rel)
                .ok_or(RuntimeError::InvalidLayout)?;
            let signed_entry = slab.entry_addr(self.arch, entry.isa_feature_policy, entry_off)?;
            stencils.push(PublishedStencil {
                code_offset: entry.code_offset,
                code_len: entry.code_len,
                entry_rel: entry.entry_rel,
                signed_entry,
                pool_rel: entry.pool_rel,
            });
        }

        Ok(PublishedBatch { slab, stencils })
    }
}

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "riscv64",
        target_arch = "riscv32",
    )
))]
mod linux_impl {
    use super::*;
    use crate::icache::sync_slab_icache;
    use std::ffi::c_void;
    use std::io;
    use std::ptr;

    const PROT_NONE: i32 = 0x0;
    const PROT_READ: i32 = 0x1;
    const PROT_WRITE: i32 = 0x2;
    const PROT_EXEC: i32 = 0x4;

    const MAP_SHARED: i32 = 0x01;
    const MAP_PRIVATE: i32 = 0x02;
    const MAP_FIXED: i32 = 0x10;
    const MAP_ANONYMOUS: i32 = 0x20;
    const MAP_FAILED: *mut c_void = (!0usize) as *mut c_void;

    const MFD_CLOEXEC: usize = 0x0001;
    const MFD_ALLOW_SEALING: usize = 0x0002;
    const MFD_EXEC: usize = 0x0010;

    const F_ADD_SEALS: i32 = 1033;
    const F_SEAL_SEAL: i32 = 0x0001;
    const F_SEAL_SHRINK: i32 = 0x0002;
    const F_SEAL_GROW: i32 = 0x0004;
    const F_SEAL_WRITE: i32 = 0x0008;

    const EPERM: i32 = 1;
    const EINTR: i32 = 4;
    const EACCES: i32 = 13;
    const EINVAL: i32 = 22;
    const ENOSYS: i32 = 38;

    #[cfg(target_arch = "x86_64")]
    const SYS_MEMFD_CREATE: isize = 319;
    #[cfg(target_arch = "x86")]
    const SYS_MEMFD_CREATE: isize = 356;
    #[cfg(any(target_arch = "aarch64", target_arch = "riscv64", target_arch = "riscv32"))]
    const SYS_MEMFD_CREATE: isize = 279;
    #[cfg(target_arch = "arm")]
    const SYS_MEMFD_CREATE: isize = 385;

    #[cfg(all(
        target_pointer_width = "32",
        target_env = "gnu",
        not(target_arch = "riscv32")
    ))]
    type OffT = i32;
    #[cfg(not(all(
        target_pointer_width = "32",
        target_env = "gnu",
        not(target_arch = "riscv32")
    )))]
    type OffT = i64;

    extern "C" {
        fn syscall(num: isize, ...) -> isize;
        fn close(fd: i32) -> i32;
        fn write(fd: i32, buf: *const c_void, count: usize) -> isize;
        fn fcntl(fd: i32, cmd: i32, ...) -> i32;
        fn mmap(
            addr: *mut c_void,
            length: usize,
            prot: i32,
            flags: i32,
            fd: i32,
            offset: OffT,
        ) -> *mut c_void;
        fn mprotect(addr: *mut c_void, length: usize, prot: i32) -> i32;
        fn munmap(addr: *mut c_void, length: usize) -> i32;
    }

    fn last_errno() -> i32 {
        io::Error::last_os_error().raw_os_error().unwrap_or(0)
    }

    struct OwnedFd(i32);

    impl Drop for OwnedFd {
        fn drop(&mut self) {
            if self.0 >= 0 {
                // SAFETY: `self.0` is a uniquely owned open file descriptor.
                unsafe {
                    let _ = close(self.0);
                }
            }
        }
    }

    struct MappedGuard {
        ptr: NonNull<u8>,
        len: usize,
    }

    impl MappedGuard {
        fn into_raw(self) -> NonNull<u8> {
            let p = self.ptr;
            core::mem::forget(self);
            p
        }
    }

    impl Drop for MappedGuard {
        fn drop(&mut self) {
            // SAFETY: `self.ptr` / `self.len` is a live `mmap` reservation
            // owned by this guard.
            unsafe {
                unmap_region(self.ptr.as_ptr(), self.len);
            }
        }
    }

    pub unsafe fn unmap_region(ptr: *mut u8, len: usize) {
        if !ptr.is_null() && len > 0 {
            let _ = munmap(ptr as *mut c_void, len);
        }
    }

    fn write_all_fd(fd: i32, mut data: &[u8]) -> Result<(), RuntimeError> {
        while !data.is_empty() {
            // SAFETY: `data` points to `data.len()` readable bytes.
            let n = unsafe { write(fd, data.as_ptr() as *const c_void, data.len()) };
            if n < 0 {
                let err = last_errno();
                if err == EINTR {
                    continue;
                }
                return Err(RuntimeError::SyscallFailed("write", err));
            }
            if n == 0 {
                return Err(RuntimeError::SyscallFailed("write_eof", 0));
            }
            data = &data[n as usize..];
        }
        Ok(())
    }

    fn write_zero_padding_fd(fd: i32, mut remaining: usize) -> Result<(), RuntimeError> {
        let chunk = [0u8; 4096];
        while remaining > 0 {
            let step = remaining.min(chunk.len());
            write_all_fd(fd, &chunk[..step])?;
            remaining -= step;
        }
        Ok(())
    }

    fn write_trap_padding_fd(
        fd: i32,
        mut remaining: usize,
        arch: Arch,
    ) -> Result<(), RuntimeError> {
        let mut chunk = [0u8; 4096];
        fill_trap_padding_slice(&mut chunk, arch)?;
        if remaining % trap_pad_unit(arch).len() != 0 {
            return Err(RuntimeError::InvalidLayout);
        }
        while remaining > 0 {
            let step = remaining.min(chunk.len());
            write_all_fd(fd, &chunk[..step])?;
            remaining -= step;
        }
        Ok(())
    }

    /// Reserve a contiguous `PROT_NONE` VA span of `layout.total_len` bytes
    /// aligned to `layout.effective_align`.
    fn reserve_aligned_span(layout: SlabLayout) -> Result<MappedGuard, RuntimeError> {
        if layout.effective_align <= layout.page_size {
            // SAFETY: Anonymous `PROT_NONE` reservation with validated length.
            let res = unsafe {
                mmap(
                    ptr::null_mut(),
                    layout.total_len,
                    PROT_NONE,
                    MAP_PRIVATE | MAP_ANONYMOUS,
                    -1,
                    0,
                )
            };
            if res == MAP_FAILED || res.is_null() {
                return Err(RuntimeError::SyscallFailed("mmap(reserve)", last_errno()));
            }
            return Ok(MappedGuard {
                ptr: NonNull::new(res as *mut u8).ok_or(RuntimeError::InvalidLayout)?,
                len: layout.total_len,
            });
        }

        let extra = layout.effective_align - layout.page_size;
        let pad_len = layout
            .total_len
            .checked_add(extra)
            .ok_or(RuntimeError::InvalidLayout)?;
        // SAFETY: Over-sized `PROT_NONE` reservation trimmed to exact
        // alignment.
        let res = unsafe {
            mmap(
                ptr::null_mut(),
                pad_len,
                PROT_NONE,
                MAP_PRIVATE | MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if res == MAP_FAILED || res.is_null() {
            return Err(RuntimeError::SyscallFailed("mmap(reserve)", last_errno()));
        }
        let raw_addr = res as usize;
        let aligned_addr =
            align_up(raw_addr, layout.effective_align).ok_or_else(|| {
                // SAFETY: Unmap over-sized reservation on overflow.
                unsafe { unmap_region(res as *mut u8, pad_len) };
                RuntimeError::InvalidLayout
            })?;
        let lead = aligned_addr - raw_addr;
        let trail = extra - lead;
        if lead > 0 {
            // SAFETY: Leading unused pages inside `res`.
            unsafe { unmap_region(res as *mut u8, lead) };
        }
        if trail > 0 {
            // SAFETY: Trailing unused pages inside `res`.
            unsafe {
                unmap_region((aligned_addr + layout.total_len) as *mut u8, trail);
            }
        }
        Ok(MappedGuard {
            ptr: NonNull::new(aligned_addr as *mut u8).ok_or(RuntimeError::InvalidLayout)?,
            len: layout.total_len,
        })
    }

    fn publish_via_sealed_memfd(
        arch: Arch,
        code: &[u8],
        pool: &[u8],
        layout: SlabLayout,
    ) -> Result<SealedSlab, RuntimeError> {
        static NAME: &[u8] = b"anljit02_slab\0";
        // Opt into `MFD_EXEC` on Linux 6.3+ (so `vm.memfd_noexec = 1` does not
        // force `MFD_NOEXEC_SEAL`); fall back cleanly on pre-6.3 kernels that
        // return `EINVAL` for `MFD_EXEC`.
        // SAFETY: `NAME` is a valid NUL-terminated string literal.
        let mut fd_raw = unsafe {
            syscall(
                SYS_MEMFD_CREATE,
                NAME.as_ptr(),
                (MFD_CLOEXEC | MFD_ALLOW_SEALING | MFD_EXEC) as usize,
            )
        };
        if fd_raw < 0 && last_errno() == EINVAL {
            // SAFETY: `NAME` is a valid NUL-terminated string literal.
            fd_raw = unsafe {
                syscall(
                    SYS_MEMFD_CREATE,
                    NAME.as_ptr(),
                    (MFD_CLOEXEC | MFD_ALLOW_SEALING) as usize,
                )
            };
        }
        if fd_raw < 0 {
            let err = last_errno();
            return Err(RuntimeError::SyscallFailed("memfd_create", err));
        }
        let fd = OwnedFd(fd_raw as i32);

        write_all_fd(fd.0, code)?;
        write_trap_padding_fd(fd.0, layout.code_map_len - code.len(), arch)?;
        if layout.pool_map_len > 0 {
            write_all_fd(fd.0, pool)?;
            write_zero_padding_fd(fd.0, layout.pool_map_len - pool.len())?;
        }

        let seals = F_SEAL_WRITE | F_SEAL_GROW | F_SEAL_SHRINK | F_SEAL_SEAL;
        // SAFETY: `fd.0` is an open memfd created with `MFD_ALLOW_SEALING`.
        if unsafe { fcntl(fd.0, F_ADD_SEALS, seals) } < 0 {
            return Err(RuntimeError::SyscallFailed("fcntl(F_ADD_SEALS)", last_errno()));
        }

        // Reserve a single contiguous aligned VA span so the `PF_R` pool sits
        // at exact offset `+layout.code_map_len` from the `RX` code base.
        let guard = reserve_aligned_span(layout)?;

        // Map the write-sealed code slice `PROT_READ | PROT_EXEC` with
        // `MAP_SHARED | MAP_FIXED` so `VM_MAYWRITE` is cleared and future
        // `mprotect(PROT_WRITE)` fails closed with `EACCES`.
        // SAFETY: `guard.ptr` owns `[0 .. layout.total_len)` and `fd.0` is
        // write-sealed at exact size `layout.total_len`.
        let code_map = unsafe {
            mmap(
                guard.ptr.as_ptr() as *mut c_void,
                layout.code_map_len,
                PROT_READ | PROT_EXEC,
                MAP_SHARED | MAP_FIXED,
                fd.0,
                0 as OffT,
            )
        };
        if code_map == MAP_FAILED || code_map != guard.ptr.as_ptr() as *mut c_void {
            let err = last_errno();
            return Err(if err == EACCES || err == EPERM {
                RuntimeError::ExecMemoryDenied(err)
            } else {
                RuntimeError::SyscallFailed("mmap(rx)", err)
            });
        }

        if layout.pool_map_len > 0 {
            let pool_off =
                OffT::try_from(layout.code_map_len).map_err(|_| RuntimeError::InvalidLayout)?;
            // SAFETY: `code_map_len + pool_map_len == total_len`, wholly
            // inside `guard`'s reservation.
            let pool_dst = unsafe { guard.ptr.as_ptr().add(layout.code_map_len) as *mut c_void };
            let pool_map = unsafe {
                mmap(
                    pool_dst,
                    layout.pool_map_len,
                    PROT_READ,
                    MAP_SHARED | MAP_FIXED,
                    fd.0,
                    pool_off,
                )
            };
            if pool_map == MAP_FAILED || pool_map != pool_dst {
                return Err(RuntimeError::SyscallFailed("mmap(ro_pool)", last_errno()));
            }
        }

        drop(fd);
        // SAFETY: `guard.ptr` is a live `PROT_READ | PROT_EXEC` mapping of
        // exact length `layout.code_map_len > 0` owned by `guard`.
        let receipt = unsafe { sync_slab_icache(guard.ptr.as_ptr() as *const u8, layout.code_map_len)? };
        Ok(SealedSlab {
            arch,
            base: guard.into_raw(),
            layout,
            code_used: code.len(),
            pool_used: pool.len(),
            mode: PublishMode::LinuxSealedMemfd,
            icache_receipt: receipt,
        })
    }

    fn publish_via_anon_mprotect(
        arch: Arch,
        code: &[u8],
        pool: &[u8],
        layout: SlabLayout,
    ) -> Result<SealedSlab, RuntimeError> {
        let guard = reserve_aligned_span(layout)?;
        // SAFETY: Promote owned `PROT_NONE` reservation to writable staging
        // (`RW`, never `RWX`).
        if unsafe {
            mprotect(
                guard.ptr.as_ptr() as *mut c_void,
                layout.total_len,
                PROT_READ | PROT_WRITE,
            )
        } < 0
        {
            return Err(RuntimeError::SyscallFailed("mprotect(anon_rw)", last_errno()));
        }

        // SAFETY: `guard` uniquely owns `layout.total_len` writable bytes.
        let (code_tail, pool_slice) = unsafe {
            ptr::copy_nonoverlapping(code.as_ptr(), guard.ptr.as_ptr(), code.len());
            let tail = core::slice::from_raw_parts_mut(
                guard.ptr.as_ptr().add(code.len()),
                layout.code_map_len - code.len(),
            );
            let pool_dst = if layout.pool_map_len > 0 {
                let p = guard.ptr.as_ptr().add(layout.code_map_len);
                ptr::copy_nonoverlapping(pool.as_ptr(), p, pool.len());
                Some(core::slice::from_raw_parts_mut(
                    p.add(pool.len()),
                    layout.pool_map_len - pool.len(),
                ))
            } else {
                None
            };
            (tail, pool_dst)
        };
        fill_trap_padding_slice(code_tail, arch)?;
        if let Some(pool_tail) = pool_slice {
            pool_tail.fill(0x00);
        }

        // Seal `RX` on code pages and `RO` on literal-pool pages.
        // SAFETY: Page-aligned slices inside `guard`'s owned reservation.
        if unsafe {
            mprotect(
                guard.ptr.as_ptr() as *mut c_void,
                layout.code_map_len,
                PROT_READ | PROT_EXEC,
            )
        } < 0
        {
            let err = last_errno();
            return Err(if err == EACCES || err == EPERM {
                RuntimeError::ExecMemoryDenied(err)
            } else {
                RuntimeError::SyscallFailed("mprotect(rx)", err)
            });
        }

        if layout.pool_map_len > 0 {
            // SAFETY: Page-aligned pool slice inside `guard`.
            let pool_dst = unsafe { guard.ptr.as_ptr().add(layout.code_map_len) as *mut c_void };
            if unsafe { mprotect(pool_dst, layout.pool_map_len, PROT_READ) } < 0 {
                return Err(RuntimeError::SyscallFailed("mprotect(ro_pool)", last_errno()));
            }
        }

        // SAFETY: `guard.ptr` is a live `PROT_READ | PROT_EXEC` mapping of
        // exact length `layout.code_map_len > 0` owned by `guard`.
        let receipt = unsafe { sync_slab_icache(guard.ptr.as_ptr() as *const u8, layout.code_map_len)? };
        Ok(SealedSlab {
            arch,
            base: guard.into_raw(),
            layout,
            code_used: code.len(),
            pool_used: pool.len(),
            mode: PublishMode::LinuxAnonFreshMprotect,
            icache_receipt: receipt,
        })
    }

    pub fn publish_linux(
        arch: Arch,
        code: &[u8],
        pool: &[u8],
        layout: SlabLayout,
        policy: PublishPolicy,
    ) -> Result<SealedSlab, RuntimeError> {
        match publish_via_sealed_memfd(arch, code, pool, layout) {
            Ok(slab) => Ok(slab),
            Err(RuntimeError::SyscallFailed("memfd_create", err))
                if policy == PublishPolicy::SealedMemfdWithAnonFallback
                    && (err == ENOSYS || err == EPERM || err == EINVAL || err == EACCES) =>
            {
                publish_via_anon_mprotect(arch, code, pool, layout)
            }
            Err(e) => Err(e),
        }
    }
}
