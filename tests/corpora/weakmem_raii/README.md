<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Weak-Memory RAII Fixture Corpus (`std::sync`)

This directory contains 4 positive RAII fixtures built on
`std::sync::{Mutex, RwLock, OnceLock, Arc}` and 1 negative `mem::forget`
canary. They ground the RAII guard contracts in
`theory/Anneal/WeakMem/ConcurrentContract.lean` against the behavior of the
real standard-library primitives. Every `.rs` file is standalone (edition 2024,
zero `#![feature(...)]` flags, zero `rustc_diagnostic_item` attributes, zero
external dependencies) and compiles cleanly with:

```sh
rustc --crate-type lib --edition 2024 -D warnings <fixture>.rs
```

Unlike the `#![no_std]` fixtures in [`../weakmem/`](../weakmem/), these
fixtures use `std`, because the primitives under test live in `std::sync`.

The executable Miri-screened harness lives in
[`tests/testkit/tests/weakmem_raii_miri.rs`](../../testkit/tests/weakmem_raii_miri.rs)
inside the existing `anneal-testkit` crate. It includes each fixture with
`#[path]`, so the code under test is this corpus source itself.

## Positive Fixtures (4)

| Fixture | Primitive | RAII Pattern |
| --- | --- | --- |
| `mutex_guard.rs` | `GuardedCounter` | `Mutex<u64>`: `MutexGuard` scope delimits the critical section; unwinding through a live guard poisons the lock (`PoisonError`) |
| `rwlock_guard.rs` | `BalancedPair` | `RwLock<(u64, u64)>`: shared `RwLockReadGuard`s vs one exclusive `RwLockWriteGuard`; unwinding through a write guard poisons the lock |
| `once_lock.rs` | `LazyValue` | `OnceLock<u64>`: one initializer wins, and the initialized state is sticky |
| `arc_shared.rs` | `DropProbe` | `Arc<DropProbe>`: the destructor runs exactly once, on the thread that drops the last strong handle |

## Negative Canary (1)

| Fixture | Injected Bug | Observable Effect |
| --- | --- | --- |
| `forget_guard.rs` | `mem::forget(guard)` on a `MutexGuard`; `mem::forget(Arc::clone(..))` on a strong handle | The mutex stays locked for good (`try_lock` returns `WouldBlock`; a blocking `lock` deadlocks); the `Arc` payload is never dropped or freed |

`mem::forget` is safe Rust, so neither effect is undefined behavior. Both are
missed releases: the obligation that `Drop` would have discharged is still
outstanding. `mutexGuard_forget_not_clean` in `ConcurrentContract.lean` states
the same fact for the `MustRelease` obligation.

## Tests

The default suite (12 tests on the host, 11 under Miri) covers:

- `Mutex`: mutual exclusion across threads, release at scope end and on
  explicit `drop`, and unwind poisoning observed on the panicking thread
  (`catch_unwind`) and across threads (`JoinHandle::join`).
- `RwLock`: readers coexist while the writer is excluded, writers keep the
  pair balanced for concurrent readers, and unwind poisoning of a writer.
- `OnceLock`: 4 racing initializers, exactly 1 initializer run, sticky value.
- `Arc`: exactly 1 destructor run, whichever thread drops the last handle.
- `raii_forget_guard_leaves_mutex_held`: after `mem::forget(guard)`, repeated
  non-blocking `try_lock` probes from 2 threads all report the lock as held.
  This test never blocks, so it runs in the default suite.
- `weakmem_raii_corpus_fixtures_compile_cleanly` (host only): file inventory,
  license headers, and the `rustc` command above for every fixture.

2 `#[ignore]`d negative canaries are screened explicitly:

| Test | Expected Miri Verdict | Outside Miri |
| --- | --- | --- |
| `miri_neg_forget_guard_relock_deadlock` | Deadlock (`the evaluated program deadlocked`) | Fails after a 2s timeout |
| `miri_neg_forget_arc_handle_leak` | Memory leak reported when the test binary exits | Fails on the missing destructor run |

## Miri Screening Commands

> **Oracle scope (`rust-lang/miri#2301`):** Miri's weak-memory emulation
> (`-Zmiri-track-weak-memory-loads` with randomized `-Zmiri-many-seeds`) is a
> fast bug-finder, **never** an exhaustive ORC11/C++20 equivalence oracle.
> Passing Miri is a sanity check on the positive tests; a deadlock or leak
> report on a negative canary confirms a real witness.

Host suite plus corpus compilation check:

```sh
cargo test -p anneal-testkit --test weakmem_raii_miri
```

Miri positive suite (11 tests, expected to PASS):

```sh
MIRIFLAGS="-Zmiri-many-seeds=0..8 -Zmiri-track-weak-memory-loads" \
  cargo +nightly miri test -p anneal-testkit --test weakmem_raii_miri
```

Miri negative-canary screening (2 `#[ignore]`d tests, each expected to FAIL
with a deadlock or a memory-leak report):

```sh
for t in \
  miri_neg_forget_guard_relock_deadlock \
  miri_neg_forget_arc_handle_leak
do
  MIRIFLAGS="-Zmiri-many-seeds=0..8 -Zmiri-track-weak-memory-loads" \
    cargo +nightly miri test -p anneal-testkit --test weakmem_raii_miri \
      -- --ignored --exact "$t"
done
```
