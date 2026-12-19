// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::sync::{Mutex, MutexGuard, PoisonError, TryLockError};

/// Counter guarded by `std::sync::Mutex`. Every critical section is delimited
/// by the lifetime of a `MutexGuard`: `lock` acquires, and dropping the guard
/// (at scope end or during unwinding) releases.
pub struct GuardedCounter {
    inner: Mutex<u64>,
}

impl GuardedCounter {
    pub const fn new(val: u64) -> Self {
        Self { inner: Mutex::new(val) }
    }

    /// Increments under the lock and returns the new value. The guard drops at
    /// the end of the function body.
    pub fn increment(&self) -> u64 {
        let mut guard = self.inner.lock().unwrap_or_else(PoisonError::into_inner);
        *guard += 1;
        *guard
    }

    pub fn get(&self) -> u64 {
        *self.inner.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Hands the guard to the caller. The lock stays held for as long as the
    /// returned guard is alive.
    pub fn guard(&self) -> MutexGuard<'_, u64> {
        self.inner.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Non-blocking probe: `true` iff some guard currently holds the lock.
    pub fn is_locked(&self) -> bool {
        matches!(self.inner.try_lock(), Err(TryLockError::WouldBlock))
    }

    /// Increments and then panics while the guard is still alive. Unwinding
    /// drops the guard, which releases the lock and marks it poisoned.
    pub fn increment_then_panic(&self) {
        let mut guard = self.inner.lock().unwrap_or_else(PoisonError::into_inner);
        *guard += 1;
        panic!("GuardedCounter: unwinding through a live MutexGuard");
    }

    pub fn is_poisoned(&self) -> bool {
        self.inner.is_poisoned()
    }

    /// Reads the value without tolerating poison: `Ok(value)` on a clean lock,
    /// `Err(value)` with the value recovered from the `PoisonError` otherwise.
    pub fn lock_strict(&self) -> Result<u64, u64> {
        match self.inner.lock() {
            Ok(guard) => Ok(*guard),
            Err(poisoned) => Err(*poisoned.into_inner()),
        }
    }

    pub fn clear_poison(&self) {
        self.inner.clear_poison();
    }
}
