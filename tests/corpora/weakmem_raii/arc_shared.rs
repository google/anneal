// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::sync::{
    Arc, Mutex, PoisonError,
    atomic::{AtomicUsize, Ordering},
};

/// Payload shared through `std::sync::Arc` whose destructor bumps an external
/// drop counter. The destructor must run exactly once, when the last strong
/// handle is dropped, on whichever thread drops it.
pub struct DropProbe {
    log: Mutex<Vec<u64>>,
    drops: Arc<AtomicUsize>,
}

impl DropProbe {
    pub fn shared(drops: Arc<AtomicUsize>) -> Arc<Self> {
        Arc::new(Self { log: Mutex::new(Vec::new()), drops })
    }

    /// Appends `val` to the shared log under the inner mutex.
    pub fn record(&self, val: u64) {
        self.log.lock().unwrap_or_else(PoisonError::into_inner).push(val);
    }

    /// Returns the log sorted, so the result does not depend on scheduling.
    pub fn recorded(&self) -> Vec<u64> {
        let mut log = self.log.lock().unwrap_or_else(PoisonError::into_inner).clone();
        log.sort_unstable();
        log
    }
}

impl Drop for DropProbe {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::Relaxed);
    }
}
