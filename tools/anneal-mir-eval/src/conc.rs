// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Concurrent interpreter core mirroring the current concurrent Profile v2
//! machine `Trusted.Concurrency.ConcStepV2`
//! (`trusted/lean/Trusted/Concurrency.lean`, sections 1-5 and 7-7a).
//!
//! The machine runs `N` threads over one shared `MemoryState`. Each thread
//! carries `ORC11` coherence views and happens-before vector clocks, each
//! allocation carries per-byte race clocks and per-word atomic message pools,
//! and futex words carry wake views and waiter queues. A schedule is a list
//! of [`ConcChoice`]s (thread id plus the message or timestamp choice of an
//! atomic access), and [`replay`] runs one deterministically.
//!
//! The mirror covers the current fail-closed behavior exactly:
//!
//! - The `SeqCst` gate ([`orc11::sc_gate`]) faults with `Unsupported` where
//!   Lean does once `SeqCst` accesses are mixed with weaker ones.
//! - A choice that is not enabled faults with `Unsupported` under
//!   [`eval_conc_step`] (`evalConcChoiceCore`).
//!
//! Lowering MIR statements, terminators, and calls onto this core is not part
//! of this module: frame-dependent steps go through [`ConcSemantics`]. The
//! [`litmus`] module instantiates the core on frame-less litmus programs and
//! replays the concrete witnesses of
//! `theory/Anneal/WeakMem/OpSc2Litmus.lean`.

pub mod clocks;
pub mod futex;
pub mod litmus;
pub mod orc11;
pub mod sched;
pub mod state;
pub mod time;

pub use orc11::AtomicOrdering;
pub use sched::{
    ConcSemantics, ConcStepResult, ReplayOutcome, ReplayReport, SeqStep, eval_conc_step,
    finish_atomic_step, finish_non_atomic_step, replay, trace_completes, trace_end, trace_fault,
    try_conc_step,
};
pub use state::{
    ConcChoice, ConcThreadAction, ConcThreadState, ConcThreadStatus, ConcurrentState, FutexSlot,
    StepResult,
};
pub use time::{DenseTime, PosDyadic};
