// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    mem,
    sync::{Arc, Mutex, PoisonError, TryLockError},
};

/// Negative canary: acquires `lock` and leaks the guard with `mem::forget`.
/// `Drop for MutexGuard` never runs, so nothing ever releases the mutex and it
/// stays locked for the rest of its life. This is safe Rust; it is a liveness
/// bug, not undefined behavior.
pub fn lock_and_forget(lock: &Mutex<u64>) {
    let guard = lock.lock().unwrap_or_else(PoisonError::into_inner);
    mem::forget(guard);
}

/// RAII control: acquires `lock`, reads the value, and lets the guard drop at
/// the end of the function body.
pub fn lock_and_drop(lock: &Mutex<u64>) -> u64 {
    let guard = lock.lock().unwrap_or_else(PoisonError::into_inner);
    *guard
}

/// Non-blocking probe: `true` iff `lock` is currently held.
pub fn is_held(lock: &Mutex<u64>) -> bool {
    matches!(lock.try_lock(), Err(TryLockError::WouldBlock))
}

/// Negative canary: clones `shared` and leaks the new strong handle with
/// `mem::forget`. The strong count never returns to zero, so the payload's
/// destructor never runs and its allocation is never freed.
pub fn clone_and_forget<T>(shared: &Arc<T>) {
    mem::forget(Arc::clone(shared));
}
