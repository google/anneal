// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

use core::{
    hint::spin_loop,
    sync::atomic::{AtomicU64, Ordering, fence},
};

/// Race-free C++20/RC11 SeqLock for a two-word payload using `Relaxed` atomic
/// payload words paired with `fence(Release)` and `fence(Acquire)`.
///
/// Using atomic payload words avoids the C++20/RC11 non-atomic data-race UB
/// present when a reader speculatively loads torn words during a concurrent
/// write (`seqlock_mutant.rs`).
pub struct SeqLock {
    seq: AtomicU64,
    lo: AtomicU64,
    hi: AtomicU64,
}

impl SeqLock {
    pub const fn new(lo: u64, hi: u64) -> Self {
        Self { seq: AtomicU64::new(0), lo: AtomicU64::new(lo), hi: AtomicU64::new(hi) }
    }

    /// Single-writer update: bumps `seq` to odd, issues a release fence before
    /// writing payload words, then publishes the next even sequence number with
    /// `Ordering::Release`.
    pub fn write(&self, lo: u64, hi: u64) {
        let s = self.seq.load(Ordering::Relaxed);
        self.seq.store(s.wrapping_add(1), Ordering::Relaxed);
        fence(Ordering::Release);
        self.lo.store(lo, Ordering::Relaxed);
        self.hi.store(hi, Ordering::Relaxed);
        self.seq.store(s.wrapping_add(2), Ordering::Release);
    }

    /// Lock-free optimistic read: observes an even `s1`, reads both payload
    /// words atomically with `Relaxed`, issues `fence(Ordering::Acquire)`, and
    /// validates `s1 == s2`.
    pub fn read(&self) -> (u64, u64) {
        loop {
            let s1 = self.seq.load(Ordering::Acquire);
            if (s1 & 1) != 0 {
                spin_loop();
                continue;
            }
            let lo = self.lo.load(Ordering::Relaxed);
            let hi = self.hi.load(Ordering::Relaxed);
            fence(Ordering::Acquire);
            let s2 = self.seq.load(Ordering::Relaxed);
            if s1 == s2 {
                return (lo, hi);
            }
            spin_loop();
        }
    }
}
