// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

pub use core::{cell, hint, sync};

pub mod sys {
    pub mod futex {
        use core::sync::atomic::AtomicU32;

        pub type SmallFutex = AtomicU32;
        pub type SmallPrimitive = u32;

        unsafe extern "Rust" {
            pub safe fn futex_wait(futex: &SmallFutex, expected: u32, timeout: Option<u64>)
            -> bool;
            pub safe fn futex_wake(futex: &SmallFutex) -> bool;
        }
    }

    pub mod sync {
        pub mod mutex {
            pub mod futex {
                use crate::{
                    sync::atomic::Ordering::{Acquire, Relaxed, Release},
                    sys::futex::{self, futex_wait, futex_wake},
                };

                type Futex = futex::SmallFutex;
                type State = futex::SmallPrimitive;

                /// Negative mutant: replaces `swap(CONTENDED, Acquire)` with
                /// `compare_exchange(UNLOCKED, LOCKED, Acquire, Relaxed)` and
                /// sleeps on `LOCKED`, dropping the `CONTENDED` bit so `unlock`
                /// skips `futex_wake` and causes a lost-wakeup deadlock.
                pub struct Mutex {
                    futex: Futex,
                }

                const UNLOCKED: State = 0;
                // Locked, no other threads waiting.
                const LOCKED: State = 1;
                // Locked, and other threads waiting (contended).
                const CONTENDED: State = 2;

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
                        if self.futex.compare_exchange(UNLOCKED, LOCKED, Acquire, Relaxed).is_err()
                        {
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
                            // Bug: leaves the state at `LOCKED` instead of
                            // setting `CONTENDED`, so `unlock` never wakes the
                            // waiter parked below.
                            if state != CONTENDED
                                && self
                                    .futex
                                    .compare_exchange(UNLOCKED, LOCKED, Acquire, Relaxed)
                                    .is_ok()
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
                            crate::hint::spin_loop();
                            spin -= 1;
                        }
                    }

                    /// # Safety
                    ///
                    /// The caller must currently hold the lock.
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
            }
        }
    }
}

pub struct GuardedFutexMutex {
    pub mtx: sys::sync::mutex::futex::Mutex,
    pub data: cell::UnsafeCell<u64>,
}

unsafe impl Sync for GuardedFutexMutex {}

impl GuardedFutexMutex {
    pub const fn new(val: u64) -> Self {
        Self { mtx: sys::sync::mutex::futex::Mutex::new(), data: cell::UnsafeCell::new(val) }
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
