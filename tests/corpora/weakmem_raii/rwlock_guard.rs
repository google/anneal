// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::sync::{PoisonError, RwLock, RwLockReadGuard, RwLockWriteGuard, TryLockError};

/// Pair `(lo, hi)` kept balanced (`lo + hi == total`) under a
/// `std::sync::RwLock`. Writers break the balance transiently inside their
/// exclusive critical section; readers share the lock and must never observe
/// an unbalanced pair.
pub struct BalancedPair {
    inner: RwLock<(u64, u64)>,
}

impl BalancedPair {
    pub const fn new(total: u64) -> Self {
        Self { inner: RwLock::new((total, 0)) }
    }

    /// Exclusive writer: moves up to `amount` from `lo` to `hi`. The write
    /// guard drops at the end of the function body.
    pub fn transfer(&self, amount: u64) {
        let mut guard = self.inner.write().unwrap_or_else(PoisonError::into_inner);
        let amount = amount.min(guard.0);
        guard.0 -= amount;
        guard.1 += amount;
    }

    /// Shared reader: returns a snapshot of the pair.
    pub fn snapshot(&self) -> (u64, u64) {
        *self.inner.read().unwrap_or_else(PoisonError::into_inner)
    }

    /// Hands a shared read guard to the caller.
    pub fn read_guard(&self) -> RwLockReadGuard<'_, (u64, u64)> {
        self.inner.read().unwrap_or_else(PoisonError::into_inner)
    }

    /// Hands the exclusive write guard to the caller.
    pub fn write_guard(&self) -> RwLockWriteGuard<'_, (u64, u64)> {
        self.inner.write().unwrap_or_else(PoisonError::into_inner)
    }

    /// Non-blocking probe: `true` iff a read guard could be acquired now.
    pub fn can_read(&self) -> bool {
        !matches!(self.inner.try_read(), Err(TryLockError::WouldBlock))
    }

    /// Non-blocking probe: `true` iff the write guard could be acquired now.
    pub fn can_write(&self) -> bool {
        !matches!(self.inner.try_write(), Err(TryLockError::WouldBlock))
    }

    /// Writer that panics halfway through its update, leaving the pair
    /// unbalanced. Unwinding drops the write guard, which releases the lock
    /// and marks it poisoned.
    pub fn transfer_then_panic(&self, amount: u64) {
        let mut guard = self.inner.write().unwrap_or_else(PoisonError::into_inner);
        guard.0 -= amount.min(guard.0);
        panic!("BalancedPair: unwinding through a live RwLockWriteGuard");
    }

    pub fn is_poisoned(&self) -> bool {
        self.inner.is_poisoned()
    }

    /// Reads the pair without tolerating poison: `Ok(pair)` on a clean lock,
    /// `Err(pair)` with the pair recovered from the `PoisonError` otherwise.
    pub fn snapshot_strict(&self) -> Result<(u64, u64), (u64, u64)> {
        match self.inner.read() {
            Ok(guard) => Ok(*guard),
            Err(poisoned) => Err(*poisoned.into_inner()),
        }
    }
}
