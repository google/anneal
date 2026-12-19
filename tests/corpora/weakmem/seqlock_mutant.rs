// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

use core::{
    cell::UnsafeCell,
    hint::spin_loop,
    sync::atomic::{AtomicU64, Ordering, fence},
};

/// Negative mutant: naive SeqLock reading non-atomic `[u64; 2]` inside
/// `UnsafeCell` concurrently with a writer. Under C++20/RC11 and Miri, this is
/// data-race UB even though `fence(Acquire)` + `s1 == s2` discards torn reads.
pub struct SeqLockNaPayloadMutant {
    seq: AtomicU64,
    data: UnsafeCell<[u64; 2]>,
}

unsafe impl Sync for SeqLockNaPayloadMutant {}

impl SeqLockNaPayloadMutant {
    pub const fn new(lo: u64, hi: u64) -> Self {
        Self { seq: AtomicU64::new(0), data: UnsafeCell::new([lo, hi]) }
    }

    pub fn write(&self, lo: u64, hi: u64) {
        let s = self.seq.load(Ordering::Relaxed);
        self.seq.store(s.wrapping_add(1), Ordering::Relaxed);
        fence(Ordering::Release);
        unsafe {
            let ptr = self.data.get();
            (*ptr)[0] = lo;
            (*ptr)[1] = hi;
        }
        self.seq.store(s.wrapping_add(2), Ordering::Release);
    }

    pub fn read(&self) -> (u64, u64) {
        loop {
            let s1 = self.seq.load(Ordering::Acquire);
            if (s1 & 1) != 0 {
                spin_loop();
                continue;
            }
            let pair = unsafe { *self.data.get() };
            fence(Ordering::Acquire);
            let s2 = self.seq.load(Ordering::Relaxed);
            if s1 == s2 {
                return (pair[0], pair[1]);
            }
            spin_loop();
        }
    }
}
