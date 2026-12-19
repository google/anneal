// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::sync::{
    OnceLock,
    atomic::{AtomicUsize, Ordering},
};

/// Lazily initialized value on `std::sync::OnceLock` that records how many
/// times an initializer actually ran. The cell moves from uninitialized to
/// initialized at most once and never back.
pub struct LazyValue {
    cell: OnceLock<u64>,
    init_calls: AtomicUsize,
}

impl LazyValue {
    pub const fn uninit() -> Self {
        Self { cell: OnceLock::new(), init_calls: AtomicUsize::new(0) }
    }

    /// Returns the stored value, initializing it to `candidate` if this caller
    /// wins the initialization race. Losing callers block until the winner
    /// finishes and then observe the winner's value.
    pub fn get_or_init(&self, candidate: u64) -> u64 {
        *self.cell.get_or_init(|| {
            self.init_calls.fetch_add(1, Ordering::Relaxed);
            candidate
        })
    }

    pub fn get(&self) -> Option<u64> {
        self.cell.get().copied()
    }

    /// Stores `candidate` if the cell is still uninitialized; otherwise hands
    /// `candidate` back in `Err` and leaves the stored value untouched.
    pub fn set(&self, candidate: u64) -> Result<(), u64> {
        self.cell.set(candidate)
    }

    pub fn init_calls(&self) -> usize {
        self.init_calls.load(Ordering::Relaxed)
    }
}
