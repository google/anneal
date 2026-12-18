// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Axis 5: universal `128 B`-aligned Acquire/Release `D1A_epoch_tls` reader
//! quiescence and atomic dispatch-slot publication (`EpochReclaimer`).

use std::sync::atomic::{self, AtomicBool, AtomicUsize, Ordering};

use crate::icache::{expedited_barrier, has_expedited_membarrier};
use crate::RuntimeError;

/// Default maximum concurrently registered reader threads per [`EpochDomain`].
pub const DEFAULT_MAX_THREADS: usize = 128;

/// Cache-line-isolated (`128 B`) per-thread reader epoch slot preventing false
/// sharing on both `64 B` x86 and `128 B` ARM64/Neoverse cachelines.
///
/// Uses `AtomicUsize` (natively supported on all six target ISAs including
/// `riscv32` without `target_has_atomic = "64"`). Active epochs are strictly
/// odd so `0` is permanently reserved as the quiescent sentinel.
#[repr(align(128))]
pub struct ReaderSlot {
    active_seq: AtomicUsize,
    registered: AtomicBool,
}

const _: () = {
    assert!(core::mem::align_of::<ReaderSlot>() == 128);
    assert!(core::mem::size_of::<ReaderSlot>() >= 128);
};

impl ReaderSlot {
    const fn new() -> Self {
        Self {
            active_seq: AtomicUsize::new(0),
            registered: AtomicBool::new(false),
        }
    }
}

/// Cache-line-isolated (`128 B`) per-site atomic dispatch pointer holding a
/// signed/tagged target entry address (via `sign_dispatch_ptr`).
#[repr(align(128))]
pub struct DispatchSlot {
    entry: AtomicUsize,
}

const _: () = {
    assert!(core::mem::align_of::<DispatchSlot>() == 128);
};

impl DispatchSlot {
    pub const fn new(initial_entry: usize) -> Self {
        Self {
            entry: AtomicUsize::new(initial_entry),
        }
    }

    /// Reader hot-path Acquire load (`mov` on x86-64, `LDAR` on AArch64,
    /// `ld; fence r,rw` on RV64), guaranteeing visibility of both sealed code
    /// and adjacent `PF_R` literal-pool pages.
    #[inline]
    pub fn load_entry(&self) -> usize {
        self.entry.load(Ordering::Acquire)
    }

    /// Writer Release store publishing a sealed, icache-synchronized, and
    /// dispatch-signed entry address.
    #[inline]
    pub fn publish_entry(&self, signed_entry: usize) {
        self.entry.store(signed_entry, Ordering::Release);
    }
}

/// Asymmetric RCU-style epoch reclamation domain coordinating hot-path readers
/// with writers retiring superseded executable slabs.
pub struct EpochDomain<const MAX_THREADS: usize = DEFAULT_MAX_THREADS> {
    global_epoch: AtomicUsize,
    slots: [ReaderSlot; MAX_THREADS],
}

impl<const MAX_THREADS: usize> EpochDomain<MAX_THREADS> {
    pub const fn new() -> Self {
        Self {
            global_epoch: AtomicUsize::new(1),
            slots: [const { ReaderSlot::new() }; MAX_THREADS],
        }
    }

    /// Current monotonically increasing odd non-zero global epoch.
    pub fn current_epoch(&self) -> u64 {
        self.global_epoch.load(Ordering::Acquire) as u64
    }

    /// Register a reader thread and return an RAII handle owning its dedicated
    /// `128 B`-aligned [`ReaderSlot`].
    pub fn register_thread(&self) -> Result<ThreadHandle<'_, MAX_THREADS>, RuntimeError> {
        for (idx, slot) in self.slots.iter().enumerate() {
            if slot
                .registered
                .compare_exchange(false, true, Ordering::AcqRel, Ordering::Relaxed)
                .is_ok()
            {
                slot.active_seq.store(0, Ordering::Release);
                return Ok(ThreadHandle { domain: self, idx });
            }
        }
        Err(RuntimeError::EpochRegistryFull)
    }

    /// Advance the global epoch by `2` (keeping epochs strictly odd so `0` is
    /// never transiently observed), execute a process-wide memory barrier, and
    /// wait until every registered reader observes quiescent (`0`) or an epoch
    /// at or ahead of `new_epoch` (under signed wrapping comparison), making it
    /// safe to deregister unwind records and unmap retired slabs.
    ///
    /// Fails closed if Linux `MEMBARRIER_CMD_PRIVATE_EXPEDITED` is registered
    /// (so readers rely on `compiler_fence(SeqCst)`) and the kernel barrier
    /// fails at runtime; callers must NOT unmap retired slabs on `Err`.
    pub fn reclaim_barrier(&self) -> Result<u64, RuntimeError> {
        let prev = self.global_epoch.fetch_add(2, Ordering::AcqRel);
        let new_epoch = prev.wrapping_add(2);

        // Pairs with reader `compiler_fence(SeqCst)` (when Linux expedited
        // membarrier is registered) or reader `fence(SeqCst)` otherwise.
        let _ = expedited_barrier()?;

        let mut spins = 0u32;
        loop {
            let mut all_drained = true;
            for slot in &self.slots {
                let seq = slot.active_seq.load(Ordering::Acquire);
                if seq != 0 && (new_epoch.wrapping_sub(seq) as isize) > 0 {
                    all_drained = false;
                    break;
                }
            }
            if all_drained {
                return Ok(new_epoch as u64);
            }
            spins = spins.wrapping_add(1);
            if spins & 0x3f == 0 {
                std::thread::yield_now();
            } else {
                std::hint::spin_loop();
            }
        }
    }
}

impl<const MAX_THREADS: usize> Default for EpochDomain<MAX_THREADS> {
    fn default() -> Self {
        Self::new()
    }
}

/// Registered reader-thread slot handle. Releases its slot on [`Drop`].
pub struct ThreadHandle<'a, const MAX_THREADS: usize = DEFAULT_MAX_THREADS> {
    domain: &'a EpochDomain<MAX_THREADS>,
    idx: usize,
}

impl<'a, const MAX_THREADS: usize> ThreadHandle<'a, MAX_THREADS> {
    /// Enter an epoch-protected critical section before loading a
    /// [`DispatchSlot`] and calling specialized machine code. Takes `&mut self`
    /// so overlapping nested guards on the same thread slot are rejected at
    /// compile time.
    #[inline]
    pub fn enter(&mut self) -> ReaderGuard<'_, MAX_THREADS> {
        let slot = &self.domain.slots[self.idx];
        // `Acquire` synchronizes-with `reclaim_barrier` `fetch_add(1, AcqRel)`
        // so observing `new_epoch` guarantees `DispatchSlot::load_entry` cannot
        // be reordered before `global_epoch` on weakly ordered CPUs.
        let epoch = self.domain.global_epoch.load(Ordering::Acquire);
        // `Release` preserves happens-before with a prior `ReaderGuard::drop`
        // even if the writer polls `active_seq` after rapid re-entry.
        slot.active_seq.store(epoch, Ordering::Release);
        if has_expedited_membarrier() {
            atomic::compiler_fence(Ordering::SeqCst);
        } else {
            atomic::fence(Ordering::SeqCst);
        }
        ReaderGuard { slot }
    }
}

impl<const MAX_THREADS: usize> Drop for ThreadHandle<'_, MAX_THREADS> {
    fn drop(&mut self) {
        let slot = &self.domain.slots[self.idx];
        slot.active_seq.store(0, Ordering::Release);
        slot.registered.store(false, Ordering::Release);
    }
}

/// Active epoch read-side guard. Clears `active_seq` with `Release` ordering
/// on [`Drop`].
pub struct ReaderGuard<'a, const MAX_THREADS: usize = DEFAULT_MAX_THREADS> {
    slot: &'a ReaderSlot,
}

impl<const MAX_THREADS: usize> Drop for ReaderGuard<'_, MAX_THREADS> {
    fn drop(&mut self) {
        self.slot.active_seq.store(0, Ordering::Release);
    }
}
