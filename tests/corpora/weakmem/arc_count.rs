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
    sync::atomic::{AtomicUsize, Ordering, fence},
};

/// Reference-count core mirroring `Arc::drop` synchronization: shared readers
/// release via `fetch_sub(1, Release)` and the final owner issues
/// `fence(Acquire)` before writing `data`.
pub struct ArcCountCore {
    count: AtomicUsize,
    data: UnsafeCell<u64>,
}

unsafe impl Sync for ArcCountCore {}

impl ArcCountCore {
    pub const fn new(val: u64) -> Self {
        Self { count: AtomicUsize::new(1), data: UnsafeCell::new(val) }
    }

    pub fn clone_inc(&self) -> usize {
        self.count.fetch_add(1, Ordering::Relaxed)
    }

    /// Reads `data` non-atomically under a live share, drops via
    /// `fetch_sub(Release)`, and on the last drop (`prev == 1`) performs
    /// `fence(Acquire)` before mutating `data`.
    pub fn read_and_drop(&self, final_val: u64) -> Option<u64> {
        let observed = unsafe { *self.data.get() };
        if self.count.fetch_sub(1, Ordering::Release) != 1 {
            return None;
        }
        fence(Ordering::Acquire);
        unsafe {
            *self.data.get() = final_val;
        }
        Some(observed)
    }
}
