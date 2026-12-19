// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Miri-screened integration harness for the weak-memory concurrency corpus in
//! `tests/corpora/weakmem/`.
//!
//! Covers 5 positive `#![no_std]` concurrency primitives (`RawSpinLock`,
//! `AtomicOnceU64`, `ArcCountCore`, `SeqLock`, and `GuardedFutexMutex`) plus 6
//! `#[ignore]`d negative bug mutants screened explicitly under Miri with
//! `-Zmiri-many-seeds` and `-Zmiri-track-weak-memory-loads`.
//!
//! Note (`rust-lang/miri#2301`): Miri's weak-memory emulation is a fast,
//! randomized bug-finder rather than an exhaustive ORC11/C++20 equivalence
//! oracle. Passing Miri is a necessary sanity screen for positive fixtures,
//! while failing Miri confirms real UB or deadlock in the negative mutants.

use std::{
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    thread,
};

/// Portable `std::sync::{Mutex, Condvar}` futex simulator backing the
/// `futex_wait` and `futex_wake` externs of the three futex fixtures.
mod futex_sim {
    #[cfg(not(miri))]
    use std::time::Duration;
    use std::{
        collections::HashMap,
        sync::{
            Arc, Condvar, Mutex, OnceLock,
            atomic::{AtomicU32, Ordering},
        },
    };

    struct WaiterEntry {
        condvar: Arc<Condvar>,
        waiters: usize,
        pending_wakes: usize,
    }

    struct FutexTable {
        entries: Mutex<HashMap<usize, WaiterEntry>>,
    }

    static TABLE: OnceLock<FutexTable> = OnceLock::new();

    fn table() -> &'static FutexTable {
        TABLE.get_or_init(|| FutexTable { entries: Mutex::new(HashMap::new()) })
    }

    /// Blocks until woken or until `*futex != expected`.
    ///
    /// Under Miri, waits indefinitely on `Condvar::wait` so lost-wakeup bugs
    /// trigger Miri's native deadlock detector. Outside Miri, caps the wait so
    /// accidental `--ignored` runs fail fast instead of hanging CI.
    pub fn futex_wait(futex: &AtomicU32, expected: u32, _timeout: Option<u64>) -> bool {
        let key = core::ptr::from_ref(futex).addr();
        let mut map = table().entries.lock().unwrap();
        if futex.load(Ordering::Relaxed) != expected {
            return false;
        }
        let condvar = {
            let entry = map.entry(key).or_insert_with(|| WaiterEntry {
                condvar: Arc::new(Condvar::new()),
                waiters: 0,
                pending_wakes: 0,
            });
            entry.waiters += 1;
            Arc::clone(&entry.condvar)
        };

        let mut woke = false;
        loop {
            if let Some(entry) = map.get_mut(&key)
                && entry.pending_wakes > 0
            {
                entry.pending_wakes -= 1;
                woke = true;
                break;
            }
            if futex.load(Ordering::Relaxed) != expected {
                break;
            }

            #[cfg(miri)]
            {
                map = condvar.wait(map).unwrap();
            }
            #[cfg(not(miri))]
            {
                let (guard, timeout_res) =
                    condvar.wait_timeout(map, Duration::from_secs(2)).unwrap();
                map = guard;
                if timeout_res.timed_out() {
                    if let Some(entry) = map.get_mut(&key) {
                        entry.waiters -= 1;
                        if entry.waiters == 0 {
                            map.remove(&key);
                        }
                    }
                    panic!("futex_wait timed out after 2s (lost-wakeup deadlock)");
                }
            }
        }

        if let Some(entry) = map.get_mut(&key) {
            entry.waiters -= 1;
            if entry.waiters == 0 {
                map.remove(&key);
            }
        }
        woke
    }

    /// Wakes at most one waiter currently parked on `futex`.
    pub fn futex_wake(futex: &AtomicU32) -> bool {
        let key = core::ptr::from_ref(futex).addr();
        let mut map = table().entries.lock().unwrap();
        if let Some(entry) = map.get_mut(&key)
            && entry.waiters > 0
        {
            entry.pending_wakes += 1;
            entry.condvar.notify_one();
            return true;
        }
        false
    }

    /// Returns whether any waiter is currently parked on a futex inside
    /// `[base, base + len)`.
    pub fn has_waiter_in_range(base: usize, len: usize) -> bool {
        let end = base.saturating_add(len);
        let map = table().entries.lock().unwrap();
        map.iter().any(|(&k, entry)| k >= base && k < end && entry.waiters > 0)
    }
}

// ---------------------------------------------------------------------------
// Mirrored positive fixtures (verbatim bodies checked against
// `tests/corpora/weakmem/*.rs` in `weakmem_corpus_no_std_compile_and_parity`).
// ---------------------------------------------------------------------------

mod raw_spinlock {
    use core::{
        cell::UnsafeCell,
        hint::spin_loop,
        sync::atomic::{AtomicBool, Ordering},
    };

    pub struct RawSpinLock {
        flag: AtomicBool,
        data: UnsafeCell<u64>,
    }

    unsafe impl Sync for RawSpinLock {}

    impl RawSpinLock {
        pub const fn new(val: u64) -> Self {
            Self { flag: AtomicBool::new(false), data: UnsafeCell::new(val) }
        }

        pub fn try_lock(&self) -> bool {
            self.flag.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed).is_ok()
        }

        pub fn lock(&self) {
            while self
                .flag
                .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
                .is_err()
            {
                while self.flag.load(Ordering::Relaxed) {
                    spin_loop();
                }
            }
        }

        pub unsafe fn unlock(&self) {
            self.flag.store(false, Ordering::Release);
        }

        pub fn try_write_guarded(&self, val: u64) -> bool {
            if !self.try_lock() {
                return false;
            }
            unsafe {
                *self.data.get() = val;
                self.unlock();
            }
            true
        }

        pub fn try_read_guarded(&self) -> Option<u64> {
            if !self.try_lock() {
                return None;
            }
            let val = unsafe {
                let v = *self.data.get();
                self.unlock();
                v
            };
            Some(val)
        }

        pub fn lock_write_unlock(&self, val: u64) {
            self.lock();
            unsafe {
                *self.data.get() = val;
                self.unlock();
            }
        }

        pub fn lock_read_unlock(&self) -> u64 {
            self.lock();
            unsafe {
                let v = *self.data.get();
                self.unlock();
                v
            }
        }
    }
}

mod atomic_once {
    use core::{
        cell::UnsafeCell,
        mem::MaybeUninit,
        sync::atomic::{AtomicU8, Ordering},
    };

    pub struct AtomicOnceU64 {
        state: AtomicU8,
        val: UnsafeCell<MaybeUninit<u64>>,
    }

    unsafe impl Sync for AtomicOnceU64 {}

    impl AtomicOnceU64 {
        pub const fn new() -> Self {
            Self { state: AtomicU8::new(0), val: UnsafeCell::new(MaybeUninit::uninit()) }
        }

        pub fn try_get(&self) -> Option<u64> {
            if self.state.load(Ordering::Acquire) == 2 {
                let mu = unsafe { *self.val.get() };
                Some(unsafe { mu.assume_init() })
            } else {
                None
            }
        }

        pub fn get_or_init(&self, init: u64) -> Option<u64> {
            if self.state.load(Ordering::Acquire) == 2 {
                let mu = unsafe { *self.val.get() };
                return Some(unsafe { mu.assume_init() });
            }
            if self.state.compare_exchange(0, 1, Ordering::Acquire, Ordering::Relaxed).is_ok() {
                unsafe {
                    *self.val.get() = MaybeUninit::new(init);
                }
                self.state.store(2, Ordering::Release);
                Some(init)
            } else {
                None
            }
        }
    }
}

mod arc_count {
    use core::{
        cell::UnsafeCell,
        sync::atomic::{AtomicUsize, Ordering, fence},
    };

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
}

mod seqlock {
    use core::{
        hint::spin_loop,
        sync::atomic::{AtomicU64, Ordering, fence},
    };

    pub struct SeqLock {
        seq: AtomicU64,
        lo: AtomicU64,
        hi: AtomicU64,
    }

    impl SeqLock {
        pub const fn new(lo: u64, hi: u64) -> Self {
            Self { seq: AtomicU64::new(0), lo: AtomicU64::new(lo), hi: AtomicU64::new(hi) }
        }

        pub fn write(&self, lo: u64, hi: u64) {
            let s = self.seq.load(Ordering::Relaxed);
            self.seq.store(s.wrapping_add(1), Ordering::Relaxed);
            fence(Ordering::Release);
            self.lo.store(lo, Ordering::Relaxed);
            self.hi.store(hi, Ordering::Relaxed);
            self.seq.store(s.wrapping_add(2), Ordering::Release);
        }

        pub fn read(&self) -> (u64, u64) {
            loop {
                let s1 = self.seq.load(Ordering::Acquire);
                if (s1 & 1) != 0 {
                    spin_loop();
                    continue;
                }
                let lo = self.lo.load(Ordering::Relaxed);
                let hi = self.hi.load(Ordering::Relaxed);
                fence(Ordering::Acquire);
                let s2 = self.seq.load(Ordering::Relaxed);
                if s1 == s2 {
                    return (lo, hi);
                }
                spin_loop();
            }
        }
    }
}

mod futex_mutex {
    use core::{
        cell, hint,
        sync::atomic::{
            AtomicU32,
            Ordering::{Acquire, Relaxed, Release},
        },
    };

    use super::futex_sim::{futex_wait, futex_wake};

    type Futex = AtomicU32;
    type State = u32;

    const UNLOCKED: State = 0;
    const LOCKED: State = 1;
    const CONTENDED: State = 2;

    pub struct Mutex {
        futex: Futex,
    }

    impl Mutex {
        #[inline]
        pub const fn new() -> Self {
            Self { futex: Futex::new(UNLOCKED) }
        }

        #[inline]
        pub fn try_lock(&self) -> bool {
            self.futex.compare_exchange(UNLOCKED, LOCKED, Acquire, Relaxed).is_ok()
        }

        #[inline]
        pub fn lock(&self) {
            if self.futex.compare_exchange(UNLOCKED, LOCKED, Acquire, Relaxed).is_err() {
                self.lock_contended();
            }
        }

        #[cold]
        fn lock_contended(&self) {
            let mut state = self.spin();

            if state == UNLOCKED {
                match self.futex.compare_exchange(UNLOCKED, LOCKED, Acquire, Relaxed) {
                    Ok(_) => return,
                    Err(s) => state = s,
                }
            }

            loop {
                if state != CONTENDED && self.futex.swap(CONTENDED, Acquire) == UNLOCKED {
                    return;
                }

                futex_wait(&self.futex, CONTENDED, None);
                state = self.spin();
            }
        }

        fn spin(&self) -> State {
            let mut spin = 100;
            loop {
                let state = self.futex.load(Relaxed);
                if state != LOCKED || spin == 0 {
                    return state;
                }
                hint::spin_loop();
                spin -= 1;
            }
        }

        #[inline]
        pub unsafe fn unlock(&self) {
            if self.futex.swap(UNLOCKED, Release) == CONTENDED {
                self.wake();
            }
        }

        #[cold]
        fn wake(&self) {
            futex_wake(&self.futex);
        }
    }

    pub struct GuardedFutexMutex {
        pub mtx: Mutex,
        pub data: cell::UnsafeCell<u64>,
    }

    unsafe impl Sync for GuardedFutexMutex {}

    impl GuardedFutexMutex {
        pub const fn new(val: u64) -> Self {
            Self { mtx: Mutex::new(), data: cell::UnsafeCell::new(val) }
        }

        pub fn try_write_guarded(&self, val: u64) -> bool {
            if !self.mtx.try_lock() {
                return false;
            }
            unsafe {
                *self.data.get() = val;
                self.mtx.unlock();
            }
            true
        }

        pub fn try_read_guarded(&self) -> Option<u64> {
            if !self.mtx.try_lock() {
                return None;
            }
            let v = unsafe {
                let r = *self.data.get();
                self.mtx.unlock();
                r
            };
            Some(v)
        }

        pub fn lock_write_unlock(&self, val: u64) {
            self.mtx.lock();
            unsafe {
                *self.data.get() = val;
                self.mtx.unlock();
            }
        }

        pub fn lock_read_unlock(&self) -> u64 {
            self.mtx.lock();
            unsafe {
                let r = *self.data.get();
                self.mtx.unlock();
                r
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Mirrored negative bug mutants (screened via `#[ignore]`d tests under Miri).
// ---------------------------------------------------------------------------

mod raw_spinlock_mutant {
    use core::{
        cell::UnsafeCell,
        sync::atomic::{AtomicBool, Ordering},
    };

    pub struct RawSpinLockRelaxed {
        flag: AtomicBool,
        data: UnsafeCell<u64>,
    }

    unsafe impl Sync for RawSpinLockRelaxed {}

    impl RawSpinLockRelaxed {
        pub const fn new(val: u64) -> Self {
            Self { flag: AtomicBool::new(false), data: UnsafeCell::new(val) }
        }

        pub fn try_lock_relaxed(&self) -> bool {
            self.flag.compare_exchange(false, true, Ordering::Relaxed, Ordering::Relaxed).is_ok()
        }

        pub unsafe fn unlock(&self) {
            self.flag.store(false, Ordering::Release);
        }

        pub fn try_write_guarded(&self, val: u64) -> bool {
            if !self.try_lock_relaxed() {
                return false;
            }
            unsafe {
                *self.data.get() = val;
                self.unlock();
            }
            true
        }

        pub fn try_read_guarded(&self) -> Option<u64> {
            if !self.try_lock_relaxed() {
                return None;
            }
            let val = unsafe {
                let v = *self.data.get();
                self.unlock();
                v
            };
            Some(val)
        }
    }
}

mod atomic_once_mutant {
    use core::{
        cell::UnsafeCell,
        mem::MaybeUninit,
        sync::atomic::{AtomicU8, Ordering},
    };

    pub struct AtomicOnceU64Relaxed {
        state: AtomicU8,
        val: UnsafeCell<MaybeUninit<u64>>,
    }

    unsafe impl Sync for AtomicOnceU64Relaxed {}

    impl AtomicOnceU64Relaxed {
        pub const fn new() -> Self {
            Self { state: AtomicU8::new(0), val: UnsafeCell::new(MaybeUninit::uninit()) }
        }

        pub fn try_get(&self) -> Option<u64> {
            if self.state.load(Ordering::Relaxed) == 2 {
                let mu = unsafe { *self.val.get() };
                Some(unsafe { mu.assume_init() })
            } else {
                None
            }
        }

        pub fn get_or_init(&self, init: u64) -> Option<u64> {
            if self.state.load(Ordering::Relaxed) == 2 {
                let mu = unsafe { *self.val.get() };
                return Some(unsafe { mu.assume_init() });
            }
            if self.state.compare_exchange(0, 1, Ordering::Acquire, Ordering::Relaxed).is_ok() {
                unsafe {
                    *self.val.get() = MaybeUninit::new(init);
                }
                self.state.store(2, Ordering::Relaxed);
                Some(init)
            } else {
                None
            }
        }
    }
}

mod arc_count_mutant {
    use core::{
        cell::UnsafeCell,
        sync::atomic::{AtomicUsize, Ordering},
    };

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
}

mod seqlock_mutant {
    use core::{
        cell::UnsafeCell,
        hint::spin_loop,
        sync::atomic::{AtomicU64, Ordering, fence},
    };

    pub struct SeqLockNaPayloadMutant {
        seq: AtomicU64,
        data: UnsafeCell<[u64; 2]>,
    }

    unsafe impl Sync for SeqLockNaPayloadMutant {}

    impl SeqLockNaPayloadMutant {
        pub const fn new(lo: u64, hi: u64) -> Self {
            Self { seq: AtomicU64::new(0), data: UnsafeCell::new([lo, hi]) }
        }

        pub fn write(&self, lo: u64, hi: u64) {
            let s = self.seq.load(Ordering::Relaxed);
            self.seq.store(s.wrapping_add(1), Ordering::Relaxed);
            fence(Ordering::Release);
            unsafe {
                let ptr = self.data.get();
                (*ptr)[0] = lo;
                (*ptr)[1] = hi;
            }
            self.seq.store(s.wrapping_add(2), Ordering::Release);
        }

        pub fn read(&self) -> (u64, u64) {
            loop {
                let s1 = self.seq.load(Ordering::Acquire);
                if (s1 & 1) != 0 {
                    spin_loop();
                    continue;
                }
                let pair = unsafe { *self.data.get() };
                fence(Ordering::Acquire);
                let s2 = self.seq.load(Ordering::Relaxed);
                if s1 == s2 {
                    return (pair[0], pair[1]);
                }
                spin_loop();
            }
        }
    }
}

mod futex_mutant_relaxed {
    use core::{
        cell, hint,
        sync::atomic::{
            AtomicU32,
            Ordering::{Acquire, Relaxed, Release},
        },
    };

    use super::futex_sim::{futex_wait, futex_wake};

    type Futex = AtomicU32;
    type State = u32;

    const UNLOCKED: State = 0;
    const LOCKED: State = 1;
    const CONTENDED: State = 2;

    pub struct Mutex {
        futex: Futex,
    }

    impl Mutex {
        #[inline]
        pub const fn new() -> Self {
            Self { futex: Futex::new(UNLOCKED) }
        }

        #[inline]
        pub fn try_lock(&self) -> bool {
            self.futex.compare_exchange(UNLOCKED, LOCKED, Acquire, Relaxed).is_ok()
        }

        #[inline]
        pub fn lock(&self) {
            if self.futex.compare_exchange(UNLOCKED, LOCKED, Acquire, Relaxed).is_err() {
                self.lock_contended();
            }
        }

        #[cold]
        fn lock_contended(&self) {
            let mut state = self.spin();

            if state == UNLOCKED {
                match self.futex.compare_exchange(UNLOCKED, LOCKED, Acquire, Relaxed) {
                    Ok(_) => return,
                    Err(s) => state = s,
                }
            }

            loop {
                if state != CONTENDED && self.futex.swap(CONTENDED, Relaxed) == UNLOCKED {
                    return;
                }

                futex_wait(&self.futex, CONTENDED, None);
                state = self.spin();
            }
        }

        fn spin(&self) -> State {
            let mut spin = 100;
            loop {
                let state = self.futex.load(Relaxed);
                if state != LOCKED || spin == 0 {
                    return state;
                }
                hint::spin_loop();
                spin -= 1;
            }
        }

        #[inline]
        pub unsafe fn unlock(&self) {
            if self.futex.swap(UNLOCKED, Release) == CONTENDED {
                self.wake();
            }
        }

        #[cold]
        fn wake(&self) {
            futex_wake(&self.futex);
        }
    }

    pub struct GuardedFutexMutex {
        pub mtx: Mutex,
        pub data: cell::UnsafeCell<u64>,
    }

    unsafe impl Sync for GuardedFutexMutex {}

    impl GuardedFutexMutex {
        pub const fn new(val: u64) -> Self {
            Self { mtx: Mutex::new(), data: cell::UnsafeCell::new(val) }
        }

        pub fn try_write_guarded(&self, val: u64) -> bool {
            if !self.mtx.try_lock() {
                return false;
            }
            unsafe {
                *self.data.get() = val;
                self.mtx.unlock();
            }
            true
        }

        #[allow(dead_code)]
        pub fn try_read_guarded(&self) -> Option<u64> {
            if !self.mtx.try_lock() {
                return None;
            }
            let v = unsafe {
                let r = *self.data.get();
                self.mtx.unlock();
                r
            };
            Some(v)
        }

        #[allow(dead_code)]
        pub fn lock_write_unlock(&self, val: u64) {
            self.mtx.lock();
            unsafe {
                *self.data.get() = val;
                self.mtx.unlock();
            }
        }

        pub fn lock_read_unlock(&self) -> u64 {
            self.mtx.lock();
            unsafe {
                let r = *self.data.get();
                self.mtx.unlock();
                r
            }
        }
    }
}

mod futex_mutant_lost_wake {
    use core::{
        cell, hint,
        sync::atomic::{
            AtomicU32,
            Ordering::{Acquire, Relaxed, Release},
        },
    };

    use super::futex_sim::{futex_wait, futex_wake};

    type Futex = AtomicU32;
    type State = u32;

    const UNLOCKED: State = 0;
    const LOCKED: State = 1;
    const CONTENDED: State = 2;

    pub struct Mutex {
        futex: Futex,
    }

    impl Mutex {
        #[inline]
        pub const fn new() -> Self {
            Self { futex: Futex::new(UNLOCKED) }
        }

        #[inline]
        #[allow(dead_code)]
        pub fn try_lock(&self) -> bool {
            self.futex.compare_exchange(UNLOCKED, LOCKED, Acquire, Relaxed).is_ok()
        }

        #[inline]
        pub fn lock(&self) {
            if self.futex.compare_exchange(UNLOCKED, LOCKED, Acquire, Relaxed).is_err() {
                self.lock_contended();
            }
        }

        #[cold]
        fn lock_contended(&self) {
            let mut state = self.spin();

            if state == UNLOCKED {
                match self.futex.compare_exchange(UNLOCKED, LOCKED, Acquire, Relaxed) {
                    Ok(_) => return,
                    Err(s) => state = s,
                }
            }

            loop {
                if state != CONTENDED
                    && self.futex.compare_exchange(UNLOCKED, LOCKED, Acquire, Relaxed).is_ok()
                {
                    return;
                }

                futex_wait(&self.futex, LOCKED, None);
                state = self.spin();
            }
        }

        fn spin(&self) -> State {
            let mut spin = 100;
            loop {
                let state = self.futex.load(Relaxed);
                if state != LOCKED || spin == 0 {
                    return state;
                }
                hint::spin_loop();
                spin -= 1;
            }
        }

        #[inline]
        pub unsafe fn unlock(&self) {
            if self.futex.swap(UNLOCKED, Release) == CONTENDED {
                self.wake();
            }
        }

        #[cold]
        fn wake(&self) {
            futex_wake(&self.futex);
        }
    }

    pub struct GuardedFutexMutex {
        pub mtx: Mutex,
        pub data: cell::UnsafeCell<u64>,
    }

    unsafe impl Sync for GuardedFutexMutex {}

    impl GuardedFutexMutex {
        pub const fn new(val: u64) -> Self {
            Self { mtx: Mutex::new(), data: cell::UnsafeCell::new(val) }
        }

        pub fn lock_read_unlock(&self) -> u64 {
            self.mtx.lock();
            unsafe {
                let r = *self.data.get();
                self.mtx.unlock();
                r
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Positive tests (must pass under regular `cargo test` and Miri).
// ---------------------------------------------------------------------------

#[test]
fn miri_pos_raw_spinlock() {
    let lock = Arc::new(raw_spinlock::RawSpinLock::new(0));

    let l1 = Arc::clone(&lock);
    let t1 = thread::spawn(move || {
        for i in 1..=4u64 {
            l1.lock_write_unlock(i);
            let _ = l1.try_write_guarded(i + 100);
        }
    });

    let l2 = Arc::clone(&lock);
    let t2 = thread::spawn(move || {
        for _ in 0..4 {
            let v = l2.lock_read_unlock();
            assert!(v == 0 || (1..=4).contains(&v) || (101..=104).contains(&v), "unexpected {v}");
            if let Some(tv) = l2.try_read_guarded() {
                assert!(
                    tv == 0 || (1..=4).contains(&tv) || (101..=104).contains(&tv),
                    "unexpected {tv}"
                );
            }
        }
    });

    t1.join().unwrap();
    t2.join().unwrap();
    let final_v = lock.lock_read_unlock();
    assert!(final_v == 4 || final_v == 104, "unexpected final value {final_v}");
}

#[test]
fn miri_pos_atomic_once() {
    let once = Arc::new(atomic_once::AtomicOnceU64::new());
    const VAL_A: u64 = 0x1234_5678_9abc_def0;
    const VAL_B: u64 = 0xdead_beef_cafe_babe;

    let o1 = Arc::clone(&once);
    let t1 = thread::spawn(move || {
        loop {
            if let Some(v) = o1.get_or_init(VAL_A) {
                return v;
            }
            thread::yield_now();
        }
    });

    let o2 = Arc::clone(&once);
    let t2 = thread::spawn(move || {
        loop {
            if let Some(v) = o2.get_or_init(VAL_B) {
                return v;
            }
            thread::yield_now();
        }
    });

    let o3 = Arc::clone(&once);
    let t3 = thread::spawn(move || {
        loop {
            if let Some(v) = o3.try_get() {
                return v;
            }
            thread::yield_now();
        }
    });

    let v1 = t1.join().unwrap();
    let v2 = t2.join().unwrap();
    let v3 = t3.join().unwrap();
    assert!(v1 == VAL_A || v1 == VAL_B);
    assert_eq!(v1, v2);
    assert_eq!(v2, v3);
}

#[test]
fn miri_pos_arc_count() {
    for round in 0..3u64 {
        let init_val = 0x42 + round;
        let final_val = 0x99 + round;
        let core = Arc::new(arc_count::ArcCountCore::new(init_val));
        core.clone_inc();
        core.clone_inc();

        let c1 = Arc::clone(&core);
        let t1 = thread::spawn(move || c1.read_and_drop(final_val));
        let c2 = Arc::clone(&core);
        let t2 = thread::spawn(move || c2.read_and_drop(final_val));

        let r0 = core.read_and_drop(final_val);
        let r1 = t1.join().unwrap();
        let r2 = t2.join().unwrap();

        let winners: Vec<u64> = [r0, r1, r2].into_iter().flatten().collect();
        assert_eq!(winners, vec![init_val]);
    }
}

#[test]
fn miri_pos_seqlock() {
    let lock = Arc::new(seqlock::SeqLock::new(0, 0));
    let done = Arc::new(AtomicBool::new(false));

    let lw = Arc::clone(&lock);
    let dw = Arc::clone(&done);
    let writer = thread::spawn(move || {
        for i in 1..=6u64 {
            lw.write(i, i.wrapping_mul(0x1000_0001));
            thread::yield_now();
        }
        dw.store(true, Ordering::Release);
    });

    let mut readers = Vec::new();
    for _ in 0..2 {
        let lr = Arc::clone(&lock);
        let dr = Arc::clone(&done);
        readers.push(thread::spawn(move || {
            loop {
                let (lo, hi) = lr.read();
                assert_eq!(hi, lo.wrapping_mul(0x1000_0001), "torn SeqLock read ({lo}, {hi})");
                if dr.load(Ordering::Acquire) {
                    break;
                }
                thread::yield_now();
            }
        }));
    }

    writer.join().unwrap();
    for r in readers {
        r.join().unwrap();
    }
    assert_eq!(lock.read(), (6, 6u64.wrapping_mul(0x1000_0001)));
}

#[test]
fn miri_pos_futex_mutex() {
    let guarded = Arc::new(futex_mutex::GuardedFutexMutex::new(0));
    let locked_ready = Arc::new(AtomicBool::new(false));

    // Exercise the contended slow path (`LOCKED -> CONTENDED`, `futex_wait`,
    // `futex_wake`) alongside fast-path lock/try_lock calls.
    let g1 = Arc::clone(&guarded);
    let r1 = Arc::clone(&locked_ready);
    let t1 = thread::spawn(move || {
        g1.mtx.lock();
        r1.store(true, Ordering::Release);
        let base = core::ptr::from_ref(&g1.mtx).addr();
        let len = core::mem::size_of::<futex_mutex::Mutex>();
        while !futex_sim::has_waiter_in_range(base, len) {
            thread::yield_now();
        }
        unsafe {
            *g1.data.get() = 11;
            g1.mtx.unlock();
        }
        for i in 12..=14u64 {
            g1.lock_write_unlock(i);
            let _ = g1.try_write_guarded(i + 100);
        }
    });

    let g2 = Arc::clone(&guarded);
    let r2 = Arc::clone(&locked_ready);
    let t2 = thread::spawn(move || {
        while !r2.load(Ordering::Acquire) {
            thread::yield_now();
        }
        let v = g2.lock_read_unlock();
        assert!(v >= 11, "expected post-unlock value >= 11, got {v}");
        if let Some(tv) = g2.try_read_guarded() {
            assert!(tv >= 11, "expected value >= 11, got {tv}");
        }
    });

    t1.join().unwrap();
    t2.join().unwrap();
    let final_v = guarded.lock_read_unlock();
    assert!(final_v == 14 || final_v == 114, "unexpected final value {final_v}");

    // Also exercise the 3-thread handoff where `futex_mutant_relaxed` races:
    // `t1` parks `t2` on `CONTENDED` and unlocks without touching `data`,
    // while `t3` writes `data` via `try_write_guarded` (`LOCKED -> UNLOCKED`,
    // no `futex_wake`); `t2`'s `swap(CONTENDED, Acquire)` must synchronize
    // with `t3`'s `Release` unlock.
    let handoff = Arc::new(futex_mutex::GuardedFutexMutex::new(0));
    let h_locked = Arc::new(AtomicBool::new(false));
    let h_unlocked = Arc::new(AtomicBool::new(false));

    let g1 = Arc::clone(&handoff);
    let l1 = Arc::clone(&h_locked);
    let u1 = Arc::clone(&h_unlocked);
    let t1 = thread::spawn(move || {
        g1.mtx.lock();
        l1.store(true, Ordering::Release);
        let base = core::ptr::from_ref(&g1.mtx).addr();
        let len = core::mem::size_of::<futex_mutex::Mutex>();
        while !futex_sim::has_waiter_in_range(base, len) {
            thread::yield_now();
        }
        unsafe {
            g1.mtx.unlock();
        }
        u1.store(true, Ordering::Relaxed);
    });

    let g2 = Arc::clone(&handoff);
    let l2 = Arc::clone(&h_locked);
    let t2 = thread::spawn(move || {
        while !l2.load(Ordering::Acquire) {
            thread::yield_now();
        }
        let v = g2.lock_read_unlock();
        assert!(v == 0 || v == 0xCAFE, "unexpected handoff value {v}");
    });

    let g3 = Arc::clone(&handoff);
    let u3 = Arc::clone(&h_unlocked);
    let t3 = thread::spawn(move || {
        while !u3.load(Ordering::Relaxed) {
            thread::yield_now();
        }
        while !g3.try_write_guarded(0xCAFE) {
            thread::yield_now();
        }
    });

    t1.join().unwrap();
    t2.join().unwrap();
    t3.join().unwrap();
}

// ---------------------------------------------------------------------------
// Corpus `#![no_std]` compilation, hygiene, and source-parity gate
// (host-only: spawns `rustc`, so skipped under `#[cfg(miri)]`).
// ---------------------------------------------------------------------------

#[cfg(not(miri))]
#[test]
fn weakmem_corpus_no_std_fixtures_compile_cleanly() {
    use std::{
        fs,
        path::{Path, PathBuf},
        process::Command,
    };

    const EXPECTED_FILES: &[&str] = &[
        "arc_count.rs",
        "arc_count_mutant.rs",
        "atomic_once.rs",
        "atomic_once_mutant.rs",
        "futex_mutant_lost_wake.rs",
        "futex_mutant_relaxed.rs",
        "futex_mutex.rs",
        "raw_spinlock.rs",
        "raw_spinlock_mutant.rs",
        "seqlock.rs",
        "seqlock_mutant.rs",
    ];

    let corpus_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../corpora/weakmem");
    assert!(corpus_dir.is_dir(), "missing corpus dir: {}", corpus_dir.display());

    let mut actual_rs: Vec<String> = fs::read_dir(&corpus_dir)
        .unwrap()
        .filter_map(|e| {
            let name = e.unwrap().file_name().into_string().unwrap();
            name.ends_with(".rs").then_some(name)
        })
        .collect();
    actual_rs.sort();
    assert_eq!(actual_rs, EXPECTED_FILES, "unexpected `.rs` inventory in weakmem corpus");

    let out_dir = tempfile::tempdir().unwrap();
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());

    for file in EXPECTED_FILES {
        let path = corpus_dir.join(file);
        let src = fs::read_to_string(&path).unwrap();

        assert!(
            src.starts_with("// Copyright 2026 The Fuchsia Authors\n"),
            "{file}: missing Fuchsia license header"
        );
        assert!(src.contains("#![no_std]"), "{file}: missing `#![no_std]`");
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
// Negative bug mutants (`#[ignore]`d — screened explicitly under Miri).
// ---------------------------------------------------------------------------

#[test]
#[ignore = "negative UB/deadlock mutant — screened explicitly under Miri"]
fn miri_neg_raw_spinlock_relaxed() {
    let lock = Arc::new(raw_spinlock_mutant::RawSpinLockRelaxed::new(0));

    let l1 = Arc::clone(&lock);
    let t1 = thread::spawn(move || {
        while !l1.try_write_guarded(42) {
            thread::yield_now();
        }
    });

    let l2 = Arc::clone(&lock);
    let t2 = thread::spawn(move || {
        loop {
            if l2.try_read_guarded() == Some(42) {
                break;
            }
            thread::yield_now();
        }
    });

    t1.join().unwrap();
    t2.join().unwrap();
}

#[test]
#[ignore = "negative UB/deadlock mutant — screened explicitly under Miri"]
fn miri_neg_atomic_once_relaxed() {
    let once = Arc::new(atomic_once_mutant::AtomicOnceU64Relaxed::new());

    let o1 = Arc::clone(&once);
    let t1 = thread::spawn(move || {
        assert_eq!(o1.get_or_init(0xCAFE), Some(0xCAFE));
    });

    let o2 = Arc::clone(&once);
    let t2 = thread::spawn(move || {
        loop {
            if let Some(v) = o2.try_get() {
                assert_eq!(v, 0xCAFE);
                break;
            }
            thread::yield_now();
        }
    });

    t1.join().unwrap();
    t2.join().unwrap();
}

#[test]
#[ignore = "negative UB/deadlock mutant — screened explicitly under Miri"]
fn miri_neg_arc_count_missing_fence() {
    let core = Arc::new(arc_count_mutant::ArcCountCoreMissingFence::new(0x42));
    core.clone_inc();

    let c1 = Arc::clone(&core);
    let t1 = thread::spawn(move || c1.read_and_drop(0x99));

    let c2 = Arc::clone(&core);
    let t2 = thread::spawn(move || c2.read_and_drop(0x99));

    let _ = t1.join().unwrap();
    let _ = t2.join().unwrap();
}

#[test]
#[ignore = "negative UB/deadlock mutant — screened explicitly under Miri"]
fn miri_neg_seqlock_na_payload() {
    let lock = Arc::new(seqlock_mutant::SeqLockNaPayloadMutant::new(0, 0));
    let done = Arc::new(AtomicBool::new(false));

    let lw = Arc::clone(&lock);
    let dw = Arc::clone(&done);
    let writer = thread::spawn(move || {
        for i in 1..=16u64 {
            lw.write(i, i);
            thread::yield_now();
        }
        dw.store(true, Ordering::Relaxed);
    });

    let mut readers = Vec::new();
    for _ in 0..2 {
        let lr = Arc::clone(&lock);
        let dr = Arc::clone(&done);
        readers.push(thread::spawn(move || {
            for _ in 0..16 {
                let _ = lr.read();
                if dr.load(Ordering::Relaxed) {
                    break;
                }
            }
        }));
    }

    writer.join().unwrap();
    for r in readers {
        r.join().unwrap();
    }
}

#[test]
#[ignore = "negative UB/deadlock mutant — screened explicitly under Miri"]
fn miri_neg_futex_swap_relaxed() {
    // Trigger `swap(CONTENDED, Relaxed) == UNLOCKED` without a `futex_wake`
    // edge from the writer to the reader:
    // - `t1` holds the lock (never touching `data`) until `t2` enters
    //   `futex_wait` on `CONTENDED`, then unlocks and wakes `t2`.
    // - `t3` sneaks in via `try_write_guarded` (`UNLOCKED -> LOCKED`, writes
    //   `data`, unlocks `LOCKED -> UNLOCKED` with NO `futex_wake`), so when
    //   `t2` resumes and acquires via `swap(CONTENDED, Relaxed) == UNLOCKED`,
    //   `t2` has zero happens-before with `t3`'s write to `data`.
    for round in 1..=8u64 {
        let guarded = Arc::new(futex_mutant_relaxed::GuardedFutexMutex::new(0));
        let t1_locked = Arc::new(AtomicBool::new(false));
        let t1_unlocked = Arc::new(AtomicBool::new(false));
        let t3_done = Arc::new(AtomicBool::new(false));

        let g1 = Arc::clone(&guarded);
        let l1 = Arc::clone(&t1_locked);
        let u1 = Arc::clone(&t1_unlocked);
        let t1 = thread::spawn(move || {
            g1.mtx.lock();
            l1.store(true, Ordering::Release);
            let base = core::ptr::from_ref(&g1.mtx).addr();
            let len = core::mem::size_of::<futex_mutant_relaxed::Mutex>();
            while !futex_sim::has_waiter_in_range(base, len) {
                thread::yield_now();
            }
            unsafe {
                g1.mtx.unlock();
            }
            u1.store(true, Ordering::Relaxed);
        });

        let g2 = Arc::clone(&guarded);
        let l2 = Arc::clone(&t1_locked);
        let t2 = thread::spawn(move || {
            while !l2.load(Ordering::Acquire) {
                thread::yield_now();
            }
            let _ = g2.lock_read_unlock();
        });

        let g3 = Arc::clone(&guarded);
        let u3 = Arc::clone(&t1_unlocked);
        let d3 = Arc::clone(&t3_done);
        let t3 = thread::spawn(move || {
            while !u3.load(Ordering::Relaxed) {
                thread::yield_now();
            }
            while !g3.try_write_guarded(0xCAFE + round) {
                thread::yield_now();
            }
            d3.store(true, Ordering::Relaxed);
        });

        t1.join().unwrap();
        t2.join().unwrap();
        t3.join().unwrap();
        let _ = t3_done.load(Ordering::Relaxed);
    }
}

#[test]
#[ignore = "negative UB/deadlock mutant — screened explicitly under Miri"]
fn miri_neg_futex_lost_wake_deadlock() {
    let guarded = Arc::new(futex_mutant_lost_wake::GuardedFutexMutex::new(0));
    let t1_locked = Arc::new(AtomicBool::new(false));

    let g1 = Arc::clone(&guarded);
    let l1 = Arc::clone(&t1_locked);
    let t1 = thread::spawn(move || {
        g1.mtx.lock();
        l1.store(true, Ordering::Release);
        let base = core::ptr::from_ref(&g1.mtx).addr();
        let len = core::mem::size_of::<futex_mutant_lost_wake::Mutex>();
        while !futex_sim::has_waiter_in_range(base, len) {
            thread::yield_now();
        }
        // `t2` is now parked in `futex_wait(&futex, LOCKED, None)`, while
        // `futex` stayed `LOCKED` (never promoted to `CONTENDED`), so `unlock`
        // skips `futex_wake` and strands `t2` forever.
        unsafe {
            *g1.data.get() = 7;
            g1.mtx.unlock();
        }
    });

    let g2 = Arc::clone(&guarded);
    let l2 = Arc::clone(&t1_locked);
    let t2 = thread::spawn(move || {
        while !l2.load(Ordering::Acquire) {
            thread::yield_now();
        }
        let _ = g2.lock_read_unlock();
    });

    t1.join().unwrap();
    t2.join().unwrap();
}
