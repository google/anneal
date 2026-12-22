// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{collections::BTreeMap, slice::from_ref};

use anneal_itree_diff::{
    outcome::{
        CallerFrameLaw, CallerFrameSnapshot, IntKind, OrderingVal, TerminalOutcome, TraceVal,
        compute_boundary_mem_digest, validate_boundary_slots_for_outcome,
        validate_terminal_boundary_slots,
    },
    trace_observer::{
        EnvAction, EnvSchedule, MaskedByte, ObservableEvent, ObservableSpine,
        ScheduleDecodeErrorPayload, ScheduleError, ScheduledAbortPayload, TraceRecorder,
        TraceRunDisposition, panic_payload_message, record_call_enter, record_call_return,
        record_schedule_error, run_with_trace_recorder, with_active_trace_recorder,
    },
};

#[test]
fn int_kind_all_widths_formatting_and_ordering_edges() {
    use IntKind::{I8, I16, I32, I64, I128, Isize, U8, U16, U32, U64, U128, Usize};
    let cases = [
        (U8, "u8", ".i8", false, 8u32, 1usize, "i8", 0x1_FFu128, "255u8", "u8:255"),
        (U16, "u16", ".i16", false, 16, 2, "i16", 0x1_0007, "7u16", "u16:7"),
        (U32, "u32", ".i32", false, 32, 4, "i32", 9, "9u32", "u32:9"),
        (U64, "u64", ".i64", false, 64, 8, "i64", 10, "10u64", "u64:10"),
        (U128, "u128", ".i128", false, 128, 16, "i128", 42, "42u128", "u128:42"),
        (Usize, "usize", ".isize", false, 64, 8, "isize", 99, "99usize", "usize:99"),
        (I8, "i8", ".i8", true, 8, 1, "i8", 0x1_80, "(128u8 as i8)", "i8:-128"),
        (I16, "i16", ".i16", true, 16, 2, "i16", 0x8000, "(32768u16 as i16)", "i16:-32768"),
        (I32, "i32", ".i32", true, 32, 4, "i32", 7, "(7u32 as i32)", "i32:7"),
        (Isize, "isize", ".isize", true, 64, 8, "isize", 5, "(5usize as isize)", "isize:5"),
    ];
    for (k, rname, lwidth, signed, bits, bytes, ws, sample, rlit, marg) in cases {
        assert_eq!(IntKind::from_width_signed(ws, signed), Some(k));
        assert_eq!((k.rust_name(), k.lean_width(), k.is_signed()), (rname, lwidth, signed));
        assert_eq!((k.bit_width(), k.byte_width()), (bits, bytes));
        assert_eq!(
            k.mask_bits(u128::MAX),
            if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 }
        );
        assert_eq!(
            (k.format_rust_literal(sample), k.to_mir_eval_arg(sample)),
            (rlit.into(), marg.into())
        );
    }
    assert_eq!(IntKind::from_width_signed("i64", true), Some(I64));
    assert_eq!(IntKind::from_width_signed("i128", true), Some(I128));
    assert_eq!((I64.rust_name(), I64.lean_width(), I64.is_signed()), ("i64", ".i64", true));
    assert_eq!((I128.rust_name(), I128.lean_width(), I128.is_signed()), ("i128", ".i128", true));
    assert_eq!(
        (I64.bit_width(), I64.byte_width(), I128.bit_width(), I128.byte_width()),
        (64, 8, 128, 16)
    );
    assert_eq!(I64.mask_bits(u128::MAX), u64::MAX as u128);
    assert_eq!(I128.mask_bits(u128::MAX), u128::MAX);
    assert_eq!(I32.format_rust_literal(0x8000_0000), "(2147483648u32 as i32)");
    assert_eq!(I32.to_mir_eval_arg(0x8000_0000), "i32:-2147483648");
    assert_eq!(I64.format_rust_literal(u128::MAX), format!("({}u64 as i64)", u64::MAX));
    assert_eq!(I64.to_mir_eval_arg(1u128 << 63), "i64:-9223372036854775808");
    assert_eq!(I128.format_rust_literal(u128::MAX), format!("({}u128 as i128)", u128::MAX));
    assert_eq!(
        (I128.to_mir_eval_arg(u128::MAX), Isize.to_mir_eval_arg(u64::MAX as u128)),
        ("i128:-1".into(), "isize:-1".into())
    );
    for (bad_w, s) in [("u8", false), ("i256", false), ("", true), ("usize", true)] {
        assert_eq!(IntKind::from_width_signed(bad_w, s), None);
    }
    assert_eq!((I8.to_mir_eval_arg(0x7F), U16.mask_bits(0x1_ABCD)), ("i8:127".into(), 0xABCD));
    assert_eq!(U32.mask_bits(0xDEAD_BEEF_1234), 0xBEEF_1234);
    assert_eq!(I8.to_lean_scalar(0x1_80), "\u{27e8}.i8, true, BitVec.ofNat 128 128\u{27e9}");
    assert_eq!(U128.to_lean_scalar(42), "\u{27e8}.i128, false, BitVec.ofNat 128 42\u{27e9}");

    for (ord, s, lean_v, rust_e) in [
        (OrderingVal::Less, "less", ".ordering .less", "core::cmp::Ordering::Less"),
        (OrderingVal::Equal, "equal", ".ordering .equal", "core::cmp::Ordering::Equal"),
        (OrderingVal::Greater, "greater", ".ordering .greater", "core::cmp::Ordering::Greater"),
    ] {
        assert_eq!((ord.as_str(), ord.to_lean_val(), ord.to_rust_expr()), (s, lean_v, rust_e));
    }
}

#[test]
fn trace_val_boundary_bytes_and_semantic_equivalence_edges() {
    let mk_enum = |vi, disc, tb| TraceVal::Enum {
        type_name: "E".into(),
        variant_name: "A".into(),
        variant_index: vi,
        discriminant: disc,
        tag_bytes: tb,
    };
    assert_eq!(TraceVal::u16(0x1234).encode_boundary_bytes(), vec![Some(0x34), Some(0x12)]);
    assert_eq!(TraceVal::bool_val(false).encode_boundary_bytes(), vec![Some(0)]);
    assert_eq!(TraceVal::bool_val(true).encode_boundary_bytes(), vec![Some(1)]);
    assert_eq!(
        TraceVal::Char { scalar: 0x0001_F600 }.encode_boundary_bytes(),
        vec![Some(0x00), Some(0xF6), Some(0x01), Some(0x00)]
    );
    for (ord, b) in [(OrderingVal::Less, 255u8), (OrderingVal::Equal, 0), (OrderingVal::Greater, 1)]
    {
        assert_eq!(TraceVal::Ordering { value: ord }.encode_boundary_bytes(), vec![Some(b)]);
    }
    assert_eq!(TraceVal::Unit.encode_boundary_bytes(), Vec::<Option<u8>>::new());
    assert_eq!(mk_enum(0, 0x1234, None).encode_boundary_bytes(), vec![Some(0x34)]);

    let mut exp16 = vec![Some(0x01), Some(0x02)];
    exp16.resize(16, Some(0));
    assert_eq!(mk_enum(0, 0x0201, Some(32)).encode_boundary_bytes(), exp16);

    let pad = TraceVal::PaddedBytes { type_name: "S".into(), bytes: vec![Some(9), None] };
    let nested = TraceVal::Tuple {
        fields: vec![
            TraceVal::u16(0x1234),
            TraceVal::Unit,
            TraceVal::Tuple { fields: vec![TraceVal::bool_val(true), pad.clone()] },
        ],
    };
    assert_eq!(
        nested.encode_boundary_bytes(),
        vec![Some(0x34), Some(0x12), Some(1), Some(9), None]
    );
    assert!(nested.semantically_eq(&nested));

    let masked_zero = TraceVal::Scalar { kind: IntKind::U8, bits: 0x1_00 };
    assert!(masked_zero.semantically_eq(&TraceVal::u8(0)));
    assert!(!masked_zero.semantically_eq(&TraceVal::u16(0)));
    assert!(!TraceVal::bool_val(true).semantically_eq(&TraceVal::bool_val(false)));
    assert!(!TraceVal::Char { scalar: 97 }.semantically_eq(&TraceVal::Char { scalar: 98 }));
    let (o_lt, o_gt) = (
        TraceVal::Ordering { value: OrderingVal::Less },
        TraceVal::Ordering { value: OrderingVal::Greater },
    );
    assert!(!o_lt.semantically_eq(&o_gt));
    assert!(TraceVal::Unit.semantically_eq(&TraceVal::Unit));
    assert!(!TraceVal::Unit.semantically_eq(&TraceVal::Tuple { fields: vec![] }));

    let e_other = TraceVal::Enum {
        type_name: "O".into(),
        variant_name: "B".into(),
        variant_index: 1,
        discriminant: 7,
        tag_bytes: Some(2),
    };
    let e_base = mk_enum(1, 7, Some(4));
    assert!(e_other.semantically_eq(&e_base));
    assert!(!e_base.semantically_eq(&mk_enum(2, 7, Some(4))));
    assert!(!e_base.semantically_eq(&mk_enum(1, 8, Some(4))));

    let pad_q = TraceVal::PaddedBytes { type_name: "Q".into(), bytes: vec![Some(9), None] };
    let pad_leak = TraceVal::PaddedBytes { type_name: "S".into(), bytes: vec![Some(9), Some(0)] };
    let pad_short = TraceVal::PaddedBytes { type_name: "S".into(), bytes: vec![Some(9)] };
    assert!(pad.semantically_eq(&pad_q));
    assert!(!pad.semantically_eq(&pad_leak));
    assert!(!pad.semantically_eq(&pad_short));
    assert!(
        !TraceVal::Tuple { fields: vec![pad] }.semantically_eq(&TraceVal::Tuple { fields: vec![] })
    );
}

#[test]
fn terminal_outcome_and_boundary_slot_validation_edges() {
    let entry_slot = vec![Some(1), Some(2)];
    let ret_val = TraceVal::u16(0xBEEF);
    let ret_post = vec![Some(0x10), Some(0xEF), Some(0xBE)];
    let (u_slot, a_slot) = (vec![Some(0x20)], vec![Some(0x30)]);
    let ret_out = TerminalOutcome::Returned {
        ret: ret_val.clone(),
        mem_digest: compute_boundary_mem_digest(&[entry_slot.clone(), ret_post.clone()]),
    };
    let unw_out = TerminalOutcome::Unwound {
        mem_digest: compute_boundary_mem_digest(&[entry_slot.clone(), u_slot.clone()]),
    };
    let abt_out = TerminalOutcome::Aborted {
        mem_digest: compute_boundary_mem_digest(&[entry_slot, a_slot.clone()]),
    };
    let div_out = TerminalOutcome::Diverged { fuel: 500 };
    let ub_out = TerminalOutcome::FaultUb { detail: "oob".into() };
    let ref_out = TerminalOutcome::CaptureRefused { reason: "unsupported".into() };

    for (out, acc, term, tag, expected_slot) in [
        (&ret_out, true, true, "returned", Some(ret_post.clone())),
        (&unw_out, true, true, "unwound", Some(u_slot.clone())),
        (&abt_out, true, true, "aborted", Some(a_slot.clone())),
        (&div_out, true, false, "diverged", None),
        (&ub_out, false, false, "fault_ub", None),
        (&ref_out, false, false, "capture_refused", None),
    ] {
        assert_eq!(
            (out.is_accepting(), out.is_terminating_accepting(), out.kind_tag()),
            (acc, term, tag)
        );
        assert_eq!(out.post_state_slot(), expected_slot);
    }

    let post_only = compute_boundary_mem_digest(from_ref(&ret_post));
    let (unw_d, abt_d) = (
        compute_boundary_mem_digest(from_ref(&u_slot)),
        compute_boundary_mem_digest(from_ref(&a_slot)),
    );
    assert!(ret_out.semantically_eq_post_only(&TerminalOutcome::Returned {
        ret: ret_val.clone(),
        mem_digest: post_only
    }));
    assert!(!ret_out.semantically_eq_post_only(&TerminalOutcome::Returned {
        ret: ret_val.clone(),
        mem_digest: "deadbeef".into()
    }));
    assert!(unw_out.semantically_eq_post_only(&TerminalOutcome::Unwound { mem_digest: unw_d }));
    assert!(
        !unw_out.semantically_eq_post_only(&TerminalOutcome::Unwound { mem_digest: abt_d.clone() })
    );
    assert!(abt_out.semantically_eq_post_only(&TerminalOutcome::Aborted { mem_digest: abt_d }));
    assert!(div_out.semantically_eq_post_only(&TerminalOutcome::Diverged { fuel: 500 }));
    assert!(!div_out.semantically_eq_post_only(&TerminalOutcome::Diverged { fuel: 501 }));
    assert!(
        ref_out.semantically_eq_post_only(&TerminalOutcome::CaptureRefused { reason: "x".into() })
    );
    assert!(!div_out.semantically_eq_post_only(&unw_out));

    let e0 = vec![Some(9)];
    let chk = validate_boundary_slots_for_outcome;
    assert!(validate_terminal_boundary_slots("miri", "returned", from_ref(&ret_post)).is_ok());
    assert!(
        chk("lean", "returned", Some(&ret_val), Some(1), &[e0.clone(), ret_post.clone()]).is_ok()
    );
    assert!(chk("lean", "returned", None, None, &[vec![Some(0x10)]]).is_ok());
    assert!(validate_terminal_boundary_slots("rustc", "unwound", &[u_slot]).is_ok());
    assert!(validate_terminal_boundary_slots("rustc", "aborted", &[a_slot]).is_ok());
    assert!(chk("lean", "pre_entry", None, Some(1), from_ref(&e0)).is_ok());
    assert!(chk("lean", "diverged", None, Some(1), from_ref(&e0)).is_ok());
    assert!(validate_terminal_boundary_slots("lean", "other", &[]).is_ok());

    let bad_ret = vec![e0.clone(), vec![Some(0x10), Some(0x00), Some(0xBE)]];
    for (kind, parsed, exp_n, slots, needle) in [
        ("returned", Some(&ret_val), Some(1), bad_ret, "post-return boundary slot mismatch"),
        (
            "returned",
            None,
            None,
            vec![vec![Some(0x20)]],
            "missing post-return boundary slot tag 0x10",
        ),
        ("returned", Some(&ret_val), Some(1), vec![ret_post], "boundary_slots count mismatch"),
        ("unwound", None, Some(1), vec![e0.clone()], "boundary_slots count mismatch"),
        ("unwound", None, None, vec![vec![Some(0x30)]], "missing post-unwind boundary slot [0x20]"),
        ("aborted", None, Some(1), vec![e0.clone()], "boundary_slots count mismatch"),
        ("aborted", None, None, vec![vec![Some(0x20)]], "missing post-abort boundary slot [0x30]"),
        ("pre_entry", None, Some(2), vec![e0.clone()], "boundary_slots count mismatch"),
        ("diverged", None, Some(2), vec![e0], "boundary_slots count mismatch"),
    ] {
        let err = chk("auth", kind, parsed, exp_n, &slots).unwrap_err();
        assert!(err.contains(needle), "missing `{needle}` in `{err}`");
    }
}

#[test]
fn caller_frame_snapshot_law_and_merge_edges() {
    let snap =
        |loc: &[(&str, Vec<Option<u8>>)], alloc: &[(u64, Vec<Option<u8>>)]| CallerFrameSnapshot {
            locals: loc.iter().map(|(k, v)| ((*k).into(), v.clone())).collect::<BTreeMap<_, _>>(),
            allocs: alloc.iter().map(|(k, v)| (*k, v.clone())).collect::<BTreeMap<_, _>>(),
        };
    let s_pad = snap(&[("x", vec![None])], &[(1, vec![Some(0)])]);
    let s_loc = snap(&[("x", vec![Some(0)])], &[(1, vec![Some(0)])]);
    let s_alloc = snap(&[("x", vec![None])], &[(1, vec![None])]);
    assert_eq!(s_pad.locals_digest().len(), 64);
    assert_ne!(s_pad.locals_digest(), s_loc.locals_digest());
    assert_eq!(s_pad.locals_digest(), s_alloc.locals_digest());
    assert_eq!(s_pad.mem_digest(), s_loc.mem_digest());
    assert_ne!(s_pad.mem_digest(), s_alloc.mem_digest());

    let before = snap(
        &[("k", vec![Some(1), None]), ("m", vec![Some(2)])],
        &[(10, vec![Some(3), None]), (20, vec![Some(4)])],
    );
    let clean_after = snap(
        &[("k", vec![Some(1), None]), ("m", vec![Some(9)])],
        &[(10, vec![Some(3), None]), (20, vec![Some(99)])],
    );
    let ok = CallerFrameLaw::verify(&before, &clean_after, &["m"], &[20]);
    assert!(ok.is_satisfied() && ok.violations.is_empty());

    let a_ok = [(10, vec![Some(3), None])];
    let l_ok = [("k", vec![Some(1), None])];
    let cases = [
        (snap(&[], &a_ok), false, true, true, "disappeared after call"),
        (snap(&[("k", vec![Some(1)])], &a_ok), false, true, true, "size changed"),
        (snap(&[("k", vec![Some(9), None])], &a_ok), false, true, true, "mutated"),
        (snap(&[("k", vec![Some(1), Some(7)])], &a_ok), true, true, false, "leaked/initialized"),
        (snap(&[("k", vec![None, None])], &a_ok), false, true, false, "cleared to padding/uninit"),
        (snap(&l_ok, &[]), true, false, true, "disappeared"),
        (snap(&l_ok, &[(10, vec![Some(3)])]), true, false, true, "length changed"),
        (snap(&l_ok, &[(10, vec![Some(8), None])]), true, false, true, "mutated"),
        (snap(&l_ok, &[(10, vec![Some(3), Some(5)])]), true, true, false, "leaked value"),
        (snap(&l_ok, &[(10, vec![None, None])]), true, false, false, "cleared"),
    ];
    let flags = |l: &CallerFrameLaw| {
        (l.caller_locals_preserved, l.untouched_alloc_bytes_preserved, l.padding_mask_respected)
    };
    for (after, loc_ok, alloc_ok, pad_ok, needle) in &cases {
        let law = CallerFrameLaw::verify(&before, after, &["m"], &[20]);
        assert!(!law.is_satisfied());
        assert_eq!(flags(&law), (*loc_ok, *alloc_ok, *pad_ok));
        assert!(law.violations.iter().any(|v| v.contains(needle)), "{:?}", law.violations);
    }

    let mut merged = CallerFrameLaw::all_satisfied();
    merged.merge(&CallerFrameLaw::verify(&before, &cases[3].0, &["m"], &[20]));
    merged.merge(&CallerFrameLaw::verify(&before, &cases[7].0, &["m"], &[20]));
    assert!(
        !merged.is_satisfied()
            && flags(&merged) == (true, false, false)
            && merged.violations.len() == 2
    );
}

#[test]
fn trace_observer_masked_bytes_schedule_spine_and_recorder_edges() {
    assert_eq!(MaskedByte::from_opt(Some(0)), MaskedByte::Init(0));
    assert_eq!(MaskedByte::from_opt(None), MaskedByte::Pad);
    assert_eq!((MaskedByte::Init(0).to_opt(), MaskedByte::Pad.to_opt()), (Some(0), None));
    assert_ne!(MaskedByte::Init(0), MaskedByte::Pad);

    let mut sched = EnvSchedule::default();
    sched.push_callee("foo", EnvAction::ReturnBytes(vec![1]));
    sched.push_callee("foo", EnvAction::Unwind { message: "boom".into() });
    sched.push_global(EnvAction::Abort { reason: "glob".into() });
    assert_eq!(sched.remaining_count(), 3);
    assert_eq!(sched.pop_for("foo"), Some(EnvAction::ReturnBytes(vec![1])));
    assert_eq!(sched.pop_for("foo"), Some(EnvAction::Unwind { message: "boom".into() }));
    assert_eq!(sched.pop_for("foo"), Some(EnvAction::Abort { reason: "glob".into() }));
    assert_eq!(sched.pop_for("bar"), None);
    assert!(sched.is_empty());

    let (disp, outer) = run_with_trace_recorder(EnvSchedule::default(), || {
        with_active_trace_recorder(|r| r.record_branch(0, "true", 1));
        record_call_enter("ext", vec![vec![Some(7)]], vec!["7u8".into()]);
        with_active_trace_recorder(|r| r.record_caller_frame_check("post_ext", true, false));
        record_call_return("ext", vec![Some(8)], "8u8".into());

        let mut inner_sched = EnvSchedule::default();
        inner_sched.push_global(EnvAction::ReturnBytes(vec![1]));
        let (inner_disp, inner_rec) = run_with_trace_recorder(inner_sched, || 42u8);
        let exp = ScheduleDecodeErrorPayload {
            callee: "<unconsumed>".into(),
            error: ScheduleError::UnconsumedActions { remaining: 1 },
        };
        assert_eq!(inner_disp, TraceRunDisposition::InvalidSchedule(exp));
        assert_eq!(
            inner_rec.schedule_error.as_ref().map(|(c, _)| c.as_str()),
            Some("<unconsumed>")
        );
        with_active_trace_recorder(|r| r.record_branch(1, "after_inner", 2));
        "outer_ok"
    });
    assert_eq!(disp, TraceRunDisposition::Returned("outer_ok"));
    assert!(outer.schedule_error.is_none());
    assert_eq!(
        outer.spine.branch_tags(),
        vec![(0, "true".to_string(), 1), (1, "after_inner".to_string(), 2)]
    );
    let (err_disp, err_rec) = run_with_trace_recorder(EnvSchedule::default(), || -> () {
        let err = ScheduleError::InvalidBitPattern { context: "bool".into(), reason: "2".into() };
        record_schedule_error("ext", err.clone());
        std::panic::panic_any(ScheduleDecodeErrorPayload { callee: "ext".into(), error: err });
    });
    assert!(matches!(err_disp, TraceRunDisposition::InvalidSchedule(_)));
    assert_eq!(err_rec.schedule_error.as_ref().map(|(c, _)| c.as_str()), Some("ext"));
    assert_eq!(
        outer.spine.caller_frame_checks(),
        vec![("post_ext".to_string(), true, false, false)]
    );
    let erased = outer.spine.erased_branch_spine();
    assert_eq!((erased.len(), outer.spine.erased_call_spine().len()), (3, 2));
    assert!(matches!(erased[1], ObservableEvent::CallerFrameCheck { preserved: false, .. }));

    let no_branch = ObservableSpine { events: erased };
    assert_eq!(outer.spine.digest_hex().len(), 64);
    assert_ne!(outer.spine.digest_hex(), no_branch.digest_hex());
    assert_eq!(
        TraceRecorder::default().spine.digest_hex(),
        ObservableSpine::default().digest_hex()
    );

    let abort = ScheduledAbortPayload { callee: "c".into(), reason: "halt".into() };
    assert_eq!(panic_payload_message(&abort), "abort:c:halt");
    let (abt_disp, _) =
        run_with_trace_recorder(EnvSchedule::default(), || std::panic::panic_any(abort));
    assert!(matches!(abt_disp, TraceRunDisposition::ScheduledAbort(_)));
    let (unw_disp, _) = run_with_trace_recorder(EnvSchedule::default(), || panic!("boom"));
    assert_eq!(unw_disp, TraceRunDisposition::Unwound { message: "boom".into() });
}
