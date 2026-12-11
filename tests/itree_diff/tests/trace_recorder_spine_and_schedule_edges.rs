// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Verify `trace_observer` thread-local `TraceRecorder`, `traced_external_fn!`,
//! `EnvSchedule`, `ScheduleError` / `TraceRunDisposition` classification,
//! `ObservableSpine` projections/digests, and `render_embedded_trace_prelude`.

#![forbid(unsafe_code)]

use std::{cell::Cell, num::NonZeroU32};

use anneal_itree_diff::{
    trace_observer::{
        EnvAction, EnvSchedule, ObservableEvent, ObservableSpine, PRE_ABORT_JSON_PREFIX,
        PRE_ENTRY_JSON_PREFIX, ScheduleDecodeErrorPayload, ScheduleError, ScheduledAbortPayload,
        TraceRecorder, TraceRunDisposition, render_embedded_trace_prelude, run_with_trace_recorder,
        with_active_trace_recorder,
    },
    traced_external_fn,
};

thread_local! {
    static LIVE_CALLED: Cell<bool> = const { Cell::new(false) };
}

traced_external_fn! {
    fn traced_add(a: u32, b: u32) -> u32 {
        LIVE_CALLED.with(|flag| flag.set(true));
        a.wrapping_add(b)
    }
}

traced_external_fn! {
    fn traced_ret_bool(x: bool) -> bool {
        LIVE_CALLED.with(|flag| flag.set(true));
        !x
    }
}

traced_external_fn! {
    fn traced_ret_char(c: char) -> char {
        LIVE_CALLED.with(|flag| flag.set(true));
        c
    }
}

traced_external_fn! {
    fn traced_ret_nz(v: u32) -> NonZeroU32 {
        LIVE_CALLED.with(|flag| flag.set(true));
        NonZeroU32::new(v.max(1)).unwrap()
    }
}

traced_external_fn! {
    fn traced_panics(non_string: bool) -> u32 {
        if non_string {
            std::panic::panic_any(99u32);
        }
        panic!("callee panic message");
    }
}

#[test]
fn traced_fn_handles_live_return_live_unwind_and_scheduled_actions() {
    // Outside any recorder scope, `with_active_trace_recorder` is `None`.
    assert!(with_active_trace_recorder(|_| ()).is_none());

    // 1. Live execution records CallEnter and CallReturn.
    LIVE_CALLED.with(|flag| flag.set(false));
    let (disp, rec) = run_with_trace_recorder(EnvSchedule::default(), || traced_add(3, 4));
    assert_eq!(disp, TraceRunDisposition::Returned(7));
    assert!(LIVE_CALLED.with(Cell::get));
    assert!(rec.schedule_error.is_none());
    assert_eq!(rec.spine.erased_call_spine().len(), 2);
    assert!(matches!(
        &rec.spine.events[0],
        ObservableEvent::CallEnter { callee, arg_reprs, .. }
            if callee == "traced_add" && arg_reprs == &["3", "4"]
    ));
    assert!(matches!(
        &rec.spine.events[1],
        ObservableEvent::CallReturn { callee, ret_repr, .. }
            if callee == "traced_add" && ret_repr == "7"
    ));

    // 2. Live panics (both string and non-string payloads) record CallUnwind.
    for (non_str, expected_msg) in
        [(false, "callee panic message"), (true, "non-string panic payload")]
    {
        let (disp, rec) =
            run_with_trace_recorder(EnvSchedule::default(), || traced_panics(non_str));
        assert_eq!(disp, TraceRunDisposition::Unwound { message: expected_msg.to_owned() });
        assert!(matches!(
            &rec.spine.events[1],
            ObservableEvent::CallUnwind { callee, reason }
                if callee == "traced_panics" && reason == expected_msg
        ));
    }

    // 3. Scheduled `ReturnBytes` bypasses live body and decodes valid bytes.
    LIVE_CALLED.with(|flag| flag.set(false));
    let mut sched_ret = EnvSchedule::default();
    sched_ret.push_callee("traced_ret_bool", EnvAction::ReturnBytes(vec![1]));
    let (disp, rec) = run_with_trace_recorder(sched_ret, || traced_ret_bool(false));
    assert_eq!(disp, TraceRunDisposition::Returned(true));
    assert!(!LIVE_CALLED.with(Cell::get));
    assert!(rec.schedule_error.is_none());

    // 4. Scheduled `Unwind` yields `TraceRunDisposition::Unwound`.
    let mut sched_unwind = EnvSchedule::default();
    sched_unwind.push_callee("traced_add", EnvAction::Unwind { message: "sched-boom".into() });
    let (disp, rec) = run_with_trace_recorder(sched_unwind, || traced_add(1, 2));
    assert_eq!(disp, TraceRunDisposition::Unwound { message: "sched-boom".into() });
    assert!(matches!(
        &rec.spine.events[1],
        ObservableEvent::CallUnwind { callee, reason }
            if callee == "traced_add" && reason == "sched-boom"
    ));

    // 5. Scheduled `Abort` yields `ScheduledAbort` with prefixed CallUnwind.
    let mut sched_abort = EnvSchedule::default();
    sched_abort.push_callee("traced_add", EnvAction::Abort { reason: "halt-now".into() });
    let (disp, rec) = run_with_trace_recorder(sched_abort, || traced_add(1, 2));
    assert_eq!(
        disp,
        TraceRunDisposition::ScheduledAbort(ScheduledAbortPayload {
            callee: "traced_add".into(),
            reason: "halt-now".into(),
        })
    );
    assert!(matches!(
        &rec.spine.events[1],
        ObservableEvent::CallUnwind { callee, reason }
            if callee == "traced_add" && reason == "abort:halt-now"
    ));
}

#[test]
fn invalid_schedule_errors_distinguish_decode_failures_and_leftover_actions() {
    // 1. PayloadSizeMismatch for u32.
    let mut sched_sz = EnvSchedule::default();
    sched_sz.push_callee("traced_add", EnvAction::ReturnBytes(vec![1, 2]));
    let (disp, rec) = run_with_trace_recorder(sched_sz, || traced_add(0, 0));
    assert!(matches!(
        disp,
        TraceRunDisposition::InvalidSchedule(ScheduleDecodeErrorPayload {
            ref callee,
            error: ScheduleError::PayloadSizeMismatch { expected: 4, actual: 2, .. },
        }) if callee == "traced_add"
    ));
    assert!(matches!(
        rec.schedule_error,
        Some((ref callee, ScheduleError::PayloadSizeMismatch { expected: 4, actual: 2, .. }))
            if callee == "traced_add"
    ));

    // 2. InvalidBitPattern across bool, surrogate char, and zero NonZeroU32.
    let mut sched_bool = EnvSchedule::default();
    sched_bool.push_callee("traced_ret_bool", EnvAction::ReturnBytes(vec![2]));
    let (disp, rec) = run_with_trace_recorder(sched_bool, || traced_ret_bool(true));
    assert!(matches!(
        disp,
        TraceRunDisposition::InvalidSchedule(ScheduleDecodeErrorPayload {
            ref callee,
            error: ScheduleError::InvalidBitPattern { .. },
        }) if callee == "traced_ret_bool"
    ));
    assert!(matches!(rec.schedule_error, Some((_, ScheduleError::InvalidBitPattern { .. }))));

    let mut sched_char = EnvSchedule::default();
    sched_char
        .push_callee("traced_ret_char", EnvAction::ReturnBytes(0xD800u32.to_le_bytes().into()));
    let (disp, _) = run_with_trace_recorder(sched_char, || traced_ret_char('a'));
    assert!(matches!(
        disp,
        TraceRunDisposition::InvalidSchedule(ScheduleDecodeErrorPayload {
            error: ScheduleError::InvalidBitPattern { .. },
            ..
        })
    ));

    let mut sched_nz = EnvSchedule::default();
    sched_nz.push_callee("traced_ret_nz", EnvAction::ReturnBytes(0u32.to_le_bytes().into()));
    let (disp, _) = run_with_trace_recorder(sched_nz, || traced_ret_nz(5));
    assert!(matches!(
        disp,
        TraceRunDisposition::InvalidSchedule(ScheduleDecodeErrorPayload {
            error: ScheduleError::InvalidBitPattern { .. },
            ..
        })
    ));

    // 3. UnconsumedActions overrides normal return with InvalidSchedule.
    let mut sched_extra = EnvSchedule::default();
    sched_extra.push_callee("traced_add", EnvAction::ReturnBytes(10u32.to_le_bytes().into()));
    sched_extra.push_global(EnvAction::Unwind { message: "leftover".into() });
    let (disp, rec) = run_with_trace_recorder(sched_extra, || traced_add(1, 2));
    assert_eq!(
        disp,
        TraceRunDisposition::InvalidSchedule(ScheduleDecodeErrorPayload {
            callee: "<unconsumed>".into(),
            error: ScheduleError::UnconsumedActions { remaining: 1 },
        })
    );
    assert_eq!(
        rec.schedule_error,
        Some(("<unconsumed>".into(), ScheduleError::UnconsumedActions { remaining: 1 }))
    );
}

#[test]
fn nested_recorder_restores_outer_scope_and_schedule_fifo_roundtrips() {
    let mut sched = EnvSchedule::default();
    assert!(sched.is_empty());
    assert_eq!(sched.remaining_count(), 0);
    sched.push_callee("f", EnvAction::ReturnBytes(vec![1, 2, 3, 4]));
    sched.push_global(EnvAction::Unwind { message: "g1".into() });
    sched.push_global(EnvAction::Abort { reason: "g2".into() });
    assert_eq!(sched.remaining_count(), 3);
    assert!(!sched.is_empty());

    // Serde JSON round-trip preserves all queues and action variants.
    let json = serde_json::to_string(&sched).unwrap();
    let mut decoded: EnvSchedule = serde_json::from_str(&json).unwrap();
    assert_eq!(decoded, sched);

    // Per-callee queue is consumed before falling back to global FIFO.
    assert_eq!(decoded.pop_for("f"), Some(EnvAction::ReturnBytes(vec![1, 2, 3, 4])));
    assert_eq!(decoded.pop_for("f"), Some(EnvAction::Unwind { message: "g1".into() }));
    assert_eq!(decoded.pop_for("other"), Some(EnvAction::Abort { reason: "g2".into() }));
    assert_eq!(decoded.pop_for("other"), None);
    assert!(decoded.is_empty());

    // Nested `run_with_trace_recorder` restores the outer thread-local state.
    let mut outer_sched = EnvSchedule::default();
    outer_sched.push_callee("traced_add", EnvAction::ReturnBytes(99u32.to_le_bytes().into()));
    let (outer_disp, outer_rec) = run_with_trace_recorder(outer_sched, || {
        with_active_trace_recorder(|r| r.record_branch(0, "outer_b0", 1)).unwrap();
        let (inner_disp, inner_rec) = run_with_trace_recorder(EnvSchedule::default(), || {
            with_active_trace_recorder(|r| r.record_branch(5, "inner_b5", 6)).unwrap();
            traced_add(2, 3)
        });
        assert_eq!(inner_disp, TraceRunDisposition::Returned(5));
        assert_eq!(inner_rec.spine.branch_tags(), vec![(5, "inner_b5".into(), 6)]);
        with_active_trace_recorder(|r| r.record_branch(1, "outer_b1", 2)).unwrap();
        traced_add(10, 20)
    });
    assert_eq!(outer_disp, TraceRunDisposition::Returned(99));
    assert_eq!(
        outer_rec.spine.branch_tags(),
        vec![(0, "outer_b0".into(), 1), (1, "outer_b1".into(), 2)]
    );
    assert_eq!(outer_rec.spine.erased_call_spine().len(), 2);
}

#[test]
fn observable_spine_projections_digests_and_prelude_template() {
    let mut rec = TraceRecorder::new(EnvSchedule::default());
    rec.record_branch(0, "0", 1);
    let (disp, run_rec) = run_with_trace_recorder(EnvSchedule::default(), || {
        with_active_trace_recorder(|r| {
            r.record_branch(2, "42", 3);
            r.record_caller_frame_check("post_call", true, true);
        })
        .unwrap();
        let sum = traced_add(5, 6);
        with_active_trace_recorder(|r| {
            r.record_branch(4, "otherwise", 7);
            r.record_caller_frame_check("cleanup", true, false);
        })
        .unwrap();
        sum
    });
    assert_eq!(disp, TraceRunDisposition::Returned(11));

    let calls = run_rec.spine.erased_call_spine();
    assert_eq!(calls.len(), 2);
    assert!(matches!(calls[0], ObservableEvent::CallEnter { .. }));
    assert!(matches!(calls[1], ObservableEvent::CallReturn { .. }));

    let without_branches = run_rec.spine.erased_branch_spine();
    assert_eq!(without_branches.len(), 4);
    assert!(matches!(
        without_branches[0],
        ObservableEvent::CallerFrameCheck { preserved: true, .. }
    ));
    assert!(matches!(without_branches[1], ObservableEvent::CallEnter { .. }));
    assert!(matches!(without_branches[2], ObservableEvent::CallReturn { .. }));
    assert!(matches!(
        without_branches[3],
        ObservableEvent::CallerFrameCheck { preserved: false, .. }
    ));

    assert_eq!(run_rec.spine.branch_tags(), vec![(2, "42".into(), 3), (4, "otherwise".into(), 7)]);
    assert_eq!(
        run_rec.spine.caller_frame_checks(),
        vec![("post_call".into(), true, true, true), ("cleanup".into(), true, false, false)]
    );

    let d1 = run_rec.spine.digest_hex();
    let d2 = run_rec.spine.clone().digest_hex();
    assert_eq!(d1.len(), 64);
    assert!(d1.chars().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase()));
    assert_eq!(d1, d2);

    let mut mutated = ObservableSpine { events: run_rec.spine.events.clone() };
    mutated.events.pop();
    assert_ne!(d1, mutated.digest_hex());
    assert_eq!(rec.spine.branch_tags(), vec![(0, "0".into(), 1)]);

    let prelude = render_embedded_trace_prelude();
    for needle in [
        "mod anneal_rt",
        PRE_ENTRY_JSON_PREFIX,
        PRE_ABORT_JSON_PREFIX,
        "trait TraceCapture",
        "trait FromScheduleBytes",
        "enum RtEnvAction",
        "struct ScheduleDecodeFailed",
        "fn handle_scheduled_call",
        "fn emit_pre_entry_slots",
    ] {
        assert!(prelude.contains(needle), "prelude missing {needle:?}");
    }
}
