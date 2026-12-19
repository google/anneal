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
    sync::atomic::{AtomicBool, Ordering},
};

/// Minimal test-and-test-and-set spinlock using `Acquire`/`Release` ordering on
/// `AtomicBool` to guard an `UnsafeCell<u64>` payload.
pub struct RawSpinLock {
    flag: AtomicBool,
    data: UnsafeCell<u64>,
}

unsafe impl Sync for RawSpinLock {}

impl RawSpinLock {
    pub const fn new(val: u64) -> Self {
        Self { flag: AtomicBool::new(false), data: UnsafeCell::new(val) }
    }

    pub fn try_lock(&self) -> bool {
        self.flag.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed).is_ok()
    }

    pub fn lock(&self) {
        while self
            .flag
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            while self.flag.load(Ordering::Relaxed) {
                spin_loop();
            }
        }
    }

    /// # Safety
    ///
    /// The caller must currently hold the lock.
    pub unsafe fn unlock(&self) {
        self.flag.store(false, Ordering::Release);
    }

    pub fn try_write_guarded(&self, val: u64) -> bool {
        if !self.try_lock() {
            return false;
        }
        unsafe {
            *self.data.get() = val;
            self.unlock();
        }
        true
    }

    pub fn try_read_guarded(&self) -> Option<u64> {
        if !self.try_lock() {
            return None;
        }
        let val = unsafe {
            let v = *self.data.get();
            self.unlock();
            v
        };
        Some(val)
    }

    pub fn lock_write_unlock(&self, val: u64) {
        self.lock();
        unsafe {
            *self.data.get() = val;
            self.unlock();
        }
    }

    pub fn lock_read_unlock(&self) -> u64 {
        self.lock();
        unsafe {
            let v = *self.data.get();
            self.unlock();
            v
        }
    }
}
