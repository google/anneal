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
    mem::MaybeUninit,
    sync::atomic::{AtomicU8, Ordering},
};

/// Negative mutant: publishes `state = 2` with `Ordering::Relaxed` (and reads
/// with `Ordering::Relaxed`), causing an unsynchronized data race between
/// initializing `val` and reading it via `MaybeUninit::assume_init`.
pub struct AtomicOnceU64Relaxed {
    state: AtomicU8,
    val: UnsafeCell<MaybeUninit<u64>>,
}

unsafe impl Sync for AtomicOnceU64Relaxed {}

impl AtomicOnceU64Relaxed {
    pub const fn new() -> Self {
        Self { state: AtomicU8::new(0), val: UnsafeCell::new(MaybeUninit::uninit()) }
    }

    pub fn try_get(&self) -> Option<u64> {
        if self.state.load(Ordering::Relaxed) == 2 {
            let mu = unsafe { *self.val.get() };
            Some(unsafe { mu.assume_init() })
        } else {
            None
        }
    }

    pub fn get_or_init(&self, init: u64) -> Option<u64> {
        if self.state.load(Ordering::Relaxed) == 2 {
            let mu = unsafe { *self.val.get() };
            return Some(unsafe { mu.assume_init() });
        }
        if self.state.compare_exchange(0, 1, Ordering::Acquire, Ordering::Relaxed).is_ok() {
            unsafe {
                *self.val.get() = MaybeUninit::new(init);
            }
            self.state.store(2, Ordering::Relaxed);
            Some(init)
        } else {
            None
        }
    }
}
