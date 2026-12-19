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
    sync::atomic::{AtomicUsize, Ordering},
};

/// Negative mutant: drops `fence(Ordering::Acquire)` before the unique write on
/// the last reference drop, causing a data race with prior shared readers.
pub struct ArcCountCoreMissingFence {
    count: AtomicUsize,
    data: UnsafeCell<u64>,
}

unsafe impl Sync for ArcCountCoreMissingFence {}

impl ArcCountCoreMissingFence {
    pub const fn new(val: u64) -> Self {
        Self { count: AtomicUsize::new(1), data: UnsafeCell::new(val) }
    }

    pub fn clone_inc(&self) -> usize {
        self.count.fetch_add(1, Ordering::Relaxed)
    }

    pub fn read_and_drop(&self, final_val: u64) -> Option<u64> {
        let observed = unsafe { *self.data.get() };
        if self.count.fetch_sub(1, Ordering::Release) != 1 {
            return None;
        }
        unsafe {
            *self.data.get() = final_val;
        }
        Some(observed)
    }
}
