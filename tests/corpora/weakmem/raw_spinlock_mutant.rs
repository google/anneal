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
    sync::atomic::{AtomicBool, Ordering},
};

/// Negative mutant: acquires the lock with `Ordering::Relaxed` instead of
/// `Acquire`, permitting a non-atomic data race on `data` under ORC11/C++20.
pub struct RawSpinLockRelaxed {
    flag: AtomicBool,
    data: UnsafeCell<u64>,
}

unsafe impl Sync for RawSpinLockRelaxed {}

impl RawSpinLockRelaxed {
    pub const fn new(val: u64) -> Self {
        Self { flag: AtomicBool::new(false), data: UnsafeCell::new(val) }
    }

    pub fn try_lock_relaxed(&self) -> bool {
        self.flag.compare_exchange(false, true, Ordering::Relaxed, Ordering::Relaxed).is_ok()
    }

    /// # Safety
    ///
    /// The caller must currently hold the lock.
    pub unsafe fn unlock(&self) {
        self.flag.store(false, Ordering::Release);
    }

    pub fn try_write_guarded(&self, val: u64) -> bool {
        if !self.try_lock_relaxed() {
            return false;
        }
        unsafe {
            *self.data.get() = val;
            self.unlock();
        }
        true
    }

    pub fn try_read_guarded(&self) -> Option<u64> {
        if !self.try_lock_relaxed() {
            return None;
        }
        let val = unsafe {
            let v = *self.data.get();
            self.unlock();
            v
        };
        Some(val)
    }
}
