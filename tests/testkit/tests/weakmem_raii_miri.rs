// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Miri-screened integration harness for the `std::sync` RAII corpus in
//! `tests/corpora/weakmem_raii/`.
//!
//! Covers 4 positive RAII fixtures (`GuardedCounter` on `Mutex`, `BalancedPair`
//! on `RwLock`, `LazyValue` on `OnceLock`, and `DropProbe` behind `Arc`),
//! including unwind poisoning (`catch_unwind` -> `PoisonError`), plus the
//! `mem::forget(guard)` negative canary in `forget_guard.rs`:
//!
//! - `raii_forget_guard_leaves_mutex_held` runs in the default suite and shows,
//!   with non-blocking `try_lock` probes only, that a forgotten guard leaves
//!   the mutex held for good.
//! - 2 `#[ignore]`d canaries are screened explicitly under Miri, which reports
//!   the resulting deadlock and the leaked `Arc` allocation.
//!
//! The fixtures are included with `#[path]`, so the code under test is the
//! corpus source itself rather than a mirrored copy.
//!
//! Note (`rust-lang/miri#2301`): Miri's weak-memory emulation is a fast,
//! randomized bug-finder rather than an exhaustive ORC11/C++20 equivalence
//! oracle. Passing Miri is a necessary sanity screen for the positive tests,
//! while a Miri deadlock or leak report confirms a real witness for the
//! negative canaries.

use std::{
    panic::{self, AssertUnwindSafe},
    sync::{
        Arc, Barrier, Mutex,
        atomic::{AtomicUsize, Ordering},
        mpsc,
    },
    thread,
};

#[path = "../../corpora/weakmem_raii/arc_shared.rs"]
mod arc_shared;
#[path = "../../corpora/weakmem_raii/forget_guard.rs"]
mod forget_guard;
#[path = "../../corpora/weakmem_raii/mutex_guard.rs"]
mod mutex_guard;
#[path = "../../corpora/weakmem_raii/once_lock.rs"]
mod once_lock;
#[path = "../../corpora/weakmem_raii/rwlock_guard.rs"]
mod rwlock_guard;

// ---------------------------------------------------------------------------
// `std::sync::Mutex` / `MutexGuard`
// ---------------------------------------------------------------------------

#[test]
fn raii_mutex_guard_serializes_critical_sections() {
    const THREADS: u64 = 3;
    const ITERS: u64 = 8;

    let counter = Arc::new(mutex_guard::GuardedCounter::new(0));
    let handles: Vec<_> = (0..THREADS)
        .map(|_| {
            let counter = Arc::clone(&counter);
            thread::spawn(move || {
                for _ in 0..ITERS {
                    counter.increment();
                }
            })
        })
        .collect();
    for handle in handles {
        handle.join().unwrap();
    }

    assert_eq!(counter.get(), THREADS * ITERS);
    assert!(!counter.is_locked());
}

#[test]
fn raii_mutex_guard_scope_releases_lock() {
    let counter = mutex_guard::GuardedCounter::new(7);
    assert!(!counter.is_locked());

    {
        let mut guard = counter.guard();
        assert!(counter.is_locked());
        *guard += 1;
    }
    // Leaving the scope dropped the guard and released the lock.
    assert!(!counter.is_locked());
    assert_eq!(counter.get(), 8);

    let guard = counter.guard();
    assert!(counter.is_locked());
    drop(guard);
    assert!(!counter.is_locked());
}

#[test]
fn raii_mutex_unwind_poisons_and_recovers() {
    let counter = mutex_guard::GuardedCounter::new(0);

    let unwound = panic::catch_unwind(AssertUnwindSafe(|| counter.increment_then_panic()));
    assert!(unwound.is_err());

    // Unwinding dropped the guard: the lock is released, but poisoned, and the
    // `PoisonError` still gives access to the value written before the panic.
    assert!(!counter.is_locked());
    assert!(counter.is_poisoned());
    assert_eq!(counter.lock_strict(), Err(1));

    counter.clear_poison();
    assert!(!counter.is_poisoned());
    assert_eq!(counter.lock_strict(), Ok(1));
}

#[test]
fn raii_mutex_poison_crosses_threads() {
    let counter = Arc::new(mutex_guard::GuardedCounter::new(0));

    let worker = Arc::clone(&counter);
    let joined = thread::spawn(move || worker.increment_then_panic()).join();
    assert!(joined.is_err());

    assert!(!counter.is_locked());
    assert!(counter.is_poisoned());
    assert_eq!(counter.lock_strict(), Err(1));
    // Callers that recover the guard from the `PoisonError` keep working.
    assert_eq!(counter.increment(), 2);
}

// ---------------------------------------------------------------------------
// `std::sync::RwLock` / `RwLockReadGuard` / `RwLockWriteGuard`
// ---------------------------------------------------------------------------

#[test]
fn raii_rwlock_shared_readers_exclude_writer() {
    let pair = Arc::new(rwlock_guard::BalancedPair::new(100));

    let first_reader = pair.read_guard();
    // A live read guard admits further readers and excludes the writer.
    assert!(pair.can_read());
    assert!(!pair.can_write());

    let other = Arc::clone(&pair);
    let seen = thread::spawn(move || *other.read_guard()).join().unwrap();
    assert_eq!(seen, *first_reader);

    drop(first_reader);
    assert!(pair.can_write());

    let writer = pair.write_guard();
    // A live write guard excludes both readers and other writers.
    assert!(!pair.can_read());
    assert!(!pair.can_write());
    drop(writer);

    assert!(pair.can_read());
    assert!(pair.can_write());
}

#[test]
fn raii_rwlock_writers_preserve_balance_for_readers() {
    const TOTAL: u64 = 64;
    const WRITERS: u64 = 2;
    const READERS: u64 = 2;
    const ITERS: u64 = 8;

    let pair = Arc::new(rwlock_guard::BalancedPair::new(TOTAL));
    let mut handles = Vec::new();

    for _ in 0..WRITERS {
        let pair = Arc::clone(&pair);
        handles.push(thread::spawn(move || {
            for _ in 0..ITERS {
                pair.transfer(1);
            }
        }));
    }
    for _ in 0..READERS {
        let pair = Arc::clone(&pair);
        handles.push(thread::spawn(move || {
            for _ in 0..ITERS {
                let (lo, hi) = pair.snapshot();
                assert_eq!(lo + hi, TOTAL);
            }
        }));
    }
    for handle in handles {
        handle.join().unwrap();
    }

    assert_eq!(pair.snapshot(), (TOTAL - WRITERS * ITERS, WRITERS * ITERS));
}

#[test]
fn raii_rwlock_unwind_poisons_writer() {
    let pair = rwlock_guard::BalancedPair::new(10);
    assert_eq!(pair.snapshot_strict(), Ok((10, 0)));

    let unwound = panic::catch_unwind(AssertUnwindSafe(|| pair.transfer_then_panic(4)));
    assert!(unwound.is_err());

    // Unwinding dropped the write guard: the lock is free again, but poisoned,
    // and the `PoisonError` exposes the unbalanced pair the writer left behind.
    assert!(pair.can_write());
    assert!(pair.is_poisoned());
    assert_eq!(pair.snapshot_strict(), Err((6, 0)));
}

// ---------------------------------------------------------------------------
// `std::sync::OnceLock`
// ---------------------------------------------------------------------------

#[test]
fn raii_once_lock_initializes_exactly_once() {
    const CANDIDATES: [u64; 4] = [101, 102, 103, 104];

    let lazy = Arc::new(once_lock::LazyValue::uninit());
    assert_eq!(lazy.get(), None);

    let barrier = Arc::new(Barrier::new(CANDIDATES.len()));
    let handles: Vec<_> = CANDIDATES
        .into_iter()
        .map(|candidate| {
            let lazy = Arc::clone(&lazy);
            let barrier = Arc::clone(&barrier);
            thread::spawn(move || {
                barrier.wait();
                lazy.get_or_init(candidate)
            })
        })
        .collect();
    let seen: Vec<u64> = handles.into_iter().map(|handle| handle.join().unwrap()).collect();

    let winner = lazy.get().expect("some thread initialized the cell");
    assert!(CANDIDATES.contains(&winner));
    assert!(seen.iter().all(|&val| val == winner));
    assert_eq!(lazy.init_calls(), 1);

    // Initialization is sticky: later writers are rejected and readers keep
    // observing the winner's value.
    assert_eq!(lazy.set(999), Err(999));
    assert_eq!(lazy.get_or_init(999), winner);
    assert_eq!(lazy.get(), Some(winner));
    assert_eq!(lazy.init_calls(), 1);
}

// ---------------------------------------------------------------------------
// `std::sync::Arc`
// ---------------------------------------------------------------------------

#[test]
fn raii_arc_last_drop_runs_destructor_once() {
    const WORKERS: u64 = 3;

    let drops = Arc::new(AtomicUsize::new(0));
    let probe = arc_shared::DropProbe::shared(Arc::clone(&drops));

    let handles: Vec<_> = (0..WORKERS)
        .map(|idx| {
            let probe = Arc::clone(&probe);
            thread::spawn(move || probe.record(idx))
        })
        .collect();
    for handle in handles {
        handle.join().unwrap();
    }

    // Every worker dropped its handle; this thread still owns the last one.
    assert_eq!(Arc::strong_count(&probe), 1);
    assert_eq!(drops.load(Ordering::Relaxed), 0);
    assert_eq!(probe.recorded(), vec![0, 1, 2]);

    drop(probe);
    assert_eq!(drops.load(Ordering::Relaxed), 1);
}

#[test]
fn raii_arc_last_drop_on_any_thread() {
    const WORKERS: u64 = 3;

    let drops = Arc::new(AtomicUsize::new(0));
    let probe = arc_shared::DropProbe::shared(Arc::clone(&drops));

    let handles: Vec<_> = (0..WORKERS)
        .map(|idx| {
            let probe = Arc::clone(&probe);
            thread::spawn(move || probe.record(idx))
        })
        .collect();
    // Drop this thread's handle while the workers may still be running, so the
    // final decrement can happen on any of the 4 threads.
    drop(probe);
    for handle in handles {
        handle.join().unwrap();
    }

    assert_eq!(drops.load(Ordering::Relaxed), 1);
}

// ---------------------------------------------------------------------------
// `mem::forget(guard)` negative canary: default non-blocking assertion.
// ---------------------------------------------------------------------------

#[test]
fn raii_forget_guard_leaves_mutex_held() {
    let lock = Arc::new(Mutex::new(5));

    // RAII control: a guard that is dropped releases the lock.
    assert_eq!(forget_guard::lock_and_drop(&lock), 5);
    assert!(!forget_guard::is_held(&lock));

    forget_guard::lock_and_forget(&lock);

    // The forgotten guard never ran `Drop`, so the lock stays held: on this
    // thread, however often it is probed, and on every other thread.
    for _ in 0..3 {
        assert!(forget_guard::is_held(&lock));
    }
    let other = Arc::clone(&lock);
    assert!(thread::spawn(move || forget_guard::is_held(&other)).join().unwrap());

    // Forgetting is not unwinding: the lock is stuck, not poisoned.
    assert!(!lock.is_poisoned());
}

// ---------------------------------------------------------------------------
// Corpus compilation and hygiene gate (host-only: spawns `rustc`, so skipped
// under `#[cfg(miri)]`).
// ---------------------------------------------------------------------------

#[cfg(not(miri))]
#[test]
fn weakmem_raii_corpus_fixtures_compile_cleanly() {
    use std::{
        fs,
        path::{Path, PathBuf},
        process::Command,
    };

    const EXPECTED_FILES: &[&str] =
        &["arc_shared.rs", "forget_guard.rs", "mutex_guard.rs", "once_lock.rs", "rwlock_guard.rs"];

    let corpus_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../corpora/weakmem_raii");
    assert!(corpus_dir.is_dir(), "missing corpus dir: {}", corpus_dir.display());

    let mut actual_rs: Vec<String> = fs::read_dir(&corpus_dir)
        .unwrap()
        .filter_map(|e| {
            let name = e.unwrap().file_name().into_string().unwrap();
            name.ends_with(".rs").then_some(name)
        })
        .collect();
    actual_rs.sort();
    assert_eq!(actual_rs, EXPECTED_FILES, "unexpected `.rs` inventory in weakmem_raii corpus");

    let out_dir = tempfile::tempdir().unwrap();
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());

    for file in EXPECTED_FILES {
        let path = corpus_dir.join(file);
        let src = fs::read_to_string(&path).unwrap();

        assert!(
            src.starts_with("// Copyright 2026 The Fuchsia Authors\n"),
            "{file}: missing Fuchsia license header"
        );
        assert!(!src.contains("#![feature("), "{file}: unstable `#![feature(...)]` forbidden");
        assert!(
            !src.contains("rustc_diagnostic_item"),
            "{file}: `rustc_diagnostic_item` attribute forbidden"
        );
        for forbidden_path in ["/home/", "/Users/", "/google/", "/usr/local/"] {
            assert!(
                !src.contains(forbidden_path),
                "{file}: hardcoded local path `{forbidden_path}` forbidden"
            );
        }

        let crate_name = Path::new(file).file_stem().unwrap().to_str().unwrap();
        let output = Command::new(&rustc)
            .args([
                "--crate-type",
                "lib",
                "--edition",
                "2024",
                "-D",
                "warnings",
                "--crate-name",
                crate_name,
                "-o",
            ])
            .arg(out_dir.path().join(format!("lib{crate_name}.rlib")))
            .arg(&path)
            .output()
            .expect("failed to invoke rustc");

        assert!(
            output.status.success(),
            "{file}: `rustc --crate-type lib --edition 2024 -D warnings` failed:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

// ---------------------------------------------------------------------------
// `mem::forget` negative canaries (`#[ignore]`d — screened explicitly under
// Miri).
// ---------------------------------------------------------------------------

/// Tries to lock `lock` from a fresh thread and waits for it.
///
/// Under Miri, waits without a timeout so a stranded waiter triggers Miri's
/// native deadlock detector. Outside Miri, caps the wait so accidental
/// `--ignored` runs fail fast instead of hanging CI.
fn relock_from_other_thread(lock: Arc<Mutex<u64>>) {
    let (acquired_tx, acquired_rx) = mpsc::channel();
    let waiter = thread::spawn(move || {
        let _guard = lock.lock();
        let _ = acquired_tx.send(());
    });

    #[cfg(miri)]
    {
        let _ = acquired_rx.recv();
        waiter.join().unwrap();
    }
    #[cfg(not(miri))]
    {
        let acquired = acquired_rx.recv_timeout(std::time::Duration::from_secs(2));
        // The waiter is still blocked in `lock`; detach it instead of joining.
        drop(waiter);
        assert!(
            acquired.is_ok(),
            "relock after `mem::forget(guard)` timed out after 2s (leaked-guard deadlock)"
        );
    }
}

#[test]
#[ignore = "negative RAII canary — screened explicitly under Miri"]
fn miri_neg_forget_guard_relock_deadlock() {
    let lock = Arc::new(Mutex::new(0));
    forget_guard::lock_and_forget(&lock);
    // Nothing will ever release `lock`, so the waiter blocks forever.
    relock_from_other_thread(lock);
}

#[test]
#[ignore = "negative RAII canary — screened explicitly under Miri"]
fn miri_neg_forget_arc_handle_leak() {
    let drops = Arc::new(AtomicUsize::new(0));
    let probe = arc_shared::DropProbe::shared(Arc::clone(&drops));

    forget_guard::clone_and_forget(&probe);
    assert_eq!(Arc::strong_count(&probe), 2);
    drop(probe);

    // The forgotten handle pins the strong count at 1: the destructor never
    // ran and the allocation is stranded.
    let destructor_runs = drops.load(Ordering::Relaxed);

    // Under Miri, return normally so the leak checker reports the stranded
    // allocation when the test binary exits.
    #[cfg(miri)]
    assert_eq!(destructor_runs, 0);
    // Outside Miri there is no leak checker, so fail on the missing destructor
    // run instead of passing silently.
    #[cfg(not(miri))]
    assert_eq!(
        destructor_runs, 1,
        "`mem::forget(Arc::clone(..))` leaked the payload: its destructor never ran"
    );
}
