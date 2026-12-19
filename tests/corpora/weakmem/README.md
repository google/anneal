<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Weak-Memory Concurrency Fixture Corpus

This directory contains 5 positive `#![no_std]` concurrent Rust fixtures and 6
paired negative bug mutants used to ground weak-memory concurrency semantics
and Miri pre-screening. Every `.rs` file is standalone (`#![no_std]`, edition
2024, zero `#![feature(...)]` flags, zero `rustc_diagnostic_item` attributes,
zero external dependencies) and compiles cleanly with:

```sh
rustc --crate-type lib --edition 2024 -D warnings <fixture>.rs
```

The executable Miri-screened harness lives in
[`tests/testkit/tests/weakmem_miri.rs`](../../testkit/tests/weakmem_miri.rs)
inside the existing `anneal-testkit` crate and backs the three futex fixtures
with a portable `std::sync::{Mutex, Condvar}` futex simulator.

## Positive Fixtures (5)

| Fixture | Primitive | Synchronization Pattern |
| --- | --- | --- |
| `raw_spinlock.rs` | `RawSpinLock` | `AtomicBool` `Acquire`/`Release` lock guarding `UnsafeCell<u64>` |
| `atomic_once.rs` | `AtomicOnceU64` | 3-state `AtomicU8` (`Acquire`/`Release`) publishing `UnsafeCell<MaybeUninit<u64>>` |
| `arc_count.rs` | `ArcCountCore` | `AtomicUsize` `fetch_sub(1, Release)` + final `fence(Ordering::Acquire)` before unique write |
| `seqlock.rs` | `SeqLock` | `AtomicU64` sequence + `Relaxed` `AtomicU64` payload words + `fence(Release)`/`fence(Acquire)` |
| `futex_mutex.rs` | `GuardedFutexMutex` | 3-state `AtomicU32` futex mutex (`UNLOCKED`/`LOCKED`/`CONTENDED`) with `extern "Rust"` `futex_wait`/`futex_wake` |

## Negative Bug Mutants (6)

| Mutant | Injected Bug | Expected Miri Verdict |
| --- | --- | --- |
| `raw_spinlock_mutant.rs` | `Acquire -> Relaxed` on lock CAS | Data race UB on `UnsafeCell<u64>` |
| `atomic_once_mutant.rs` | `Release`/`Acquire -> Relaxed` on `state = 2` publication/read | Data race UB on `UnsafeCell<MaybeUninit<u64>>` |
| `arc_count_mutant.rs` | Drops `fence(Ordering::Acquire)` before unique write on final drop | Data race UB between prior shared read and final write |
| `seqlock_mutant.rs` | Non-atomic `*data.get()` under `UnsafeCell<[u64; 2]>` read concurrently with writer | Data race UB on payload `[u64; 2]` |
| `futex_mutant_relaxed.rs` | `swap(CONTENDED, Acquire)` weakened to `swap(CONTENDED, Relaxed)` | Data race UB on `UnsafeCell<u64>` |
| `futex_mutant_lost_wake.rs` | `compare_exchange(UNLOCKED, LOCKED, ...)` drops `CONTENDED` bit and waits on `LOCKED` | Lost-wakeup deadlock (`the evaluated program deadlocked`) |

## Miri Screening Commands

> **Oracle scope (`rust-lang/miri#2301`):** Miri's weak-memory emulation
> (`-Zmiri-track-weak-memory-loads` with randomized `-Zmiri-many-seeds`) is a
> fast bug-finder, **never** an exhaustive ORC11/C++20 equivalence oracle.
> Passing Miri is a sanity check on the positive fixtures; rejecting a mutant
> confirms a real data race or deadlock witness.

Host positive suite plus `#![no_std]` compilation check:

```sh
cargo test -p anneal-testkit --test weakmem_miri
```

Miri positive suite (5 tests, expected to PASS):

```sh
MIRIFLAGS="-Zmiri-many-seeds=0..8 -Zmiri-track-weak-memory-loads" \
  cargo +nightly miri test -p anneal-testkit --test weakmem_miri
```

Miri negative-mutant screening (6 `#[ignore]`d tests, each expected to FAIL
with Data Race UB or deadlock):

```sh
for t in \
  miri_neg_raw_spinlock_relaxed \
  miri_neg_atomic_once_relaxed \
  miri_neg_arc_count_missing_fence \
  miri_neg_seqlock_na_payload \
  miri_neg_futex_swap_relaxed \
  miri_neg_futex_lost_wake_deadlock
do
  MIRIFLAGS="-Zmiri-many-seeds=0..8 -Zmiri-track-weak-memory-loads" \
    cargo +nightly miri test -p anneal-testkit --test weakmem_miri \
      -- --ignored --exact "$t"
done
```
