// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for coupled `(u32, u32)` pair shrinking, `u64`/`u128`/`i32`
//! stride candidate generators, and `EnvSchedule` shrinking.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};

use anneal_itree_diff::{
    shrink::{
        shrink_coupled_pair_with_difference_proxy, shrink_env_schedule,
        shrink_u128_stride_non_monotonic, smaller_i32_candidates, smaller_u64_stride_candidates,
        smaller_u128_stride_candidates,
    },
    trace_observer::{EnvAction, EnvSchedule},
};

#[test]
fn coupled_pair_shrinker_phases_and_coordinate_ordering() {
    // Phase A holds `delta = 20` fixed while shrinking `small` (a > b).
    assert_eq!(
        shrink_coupled_pair_with_difference_proxy(30, 10, None, |a, b| a >= 20 && a - b == 20),
        (20, 0)
    );
    // Symmetric orientation (`b > a`) and positive floor on `small`.
    assert_eq!(
        shrink_coupled_pair_with_difference_proxy(10, 30, None, |a, b| b >= 20 && b - a == 20),
        (0, 20)
    );
    assert_eq!(
        shrink_coupled_pair_with_difference_proxy(30, 10, None, |a, b| {
            a.saturating_sub(b) == 20 && b >= 2
        }),
        (22, 2)
    );

    // Phase B bridges a non-monotonic `cur_delta` jump holding `small = 10`
    // where `13` is absent from single-coordinate stride candidates of `100`.
    assert_eq!(
        shrink_coupled_pair_with_difference_proxy(100, 10, None, |a, b| {
            (a == 100 && b == 10) || (a == 13 && b == 10)
        }),
        (13, 10)
    );
    assert_eq!(
        shrink_coupled_pair_with_difference_proxy(10, 100, None, |a, b| {
            (a == 10 && b == 100) || (a == 10 && b == 13)
        }),
        (10, 13)
    );

    // Multi-round fixpoint: Phase C reduces `b` before Phase A round 2.
    assert_eq!(
        shrink_coupled_pair_with_difference_proxy(40, 20, None, |a, b| {
            (a == 40 && b == 20) || (a == 40 && b == 5) || (a == 37 && b == 2)
        }),
        (37, 2)
    );

    // Zero smaller coordinate skips Phase A and reduces via Phase B/C.
    assert_eq!(
        shrink_coupled_pair_with_difference_proxy(20, 0, None, |a, b| a >= 10 && b == 0),
        (10, 0)
    );
}

#[test]
fn u64_and_u128_stride_candidate_and_shrink_edges() {
    assert!(smaller_u64_stride_candidates(0, None).is_empty());
    let u64_100 = smaller_u64_stride_candidates(100, None);
    for small in [3, 5, 6, 9, 10, 11] {
        assert!(u64_100.contains(&small), "missing small {small} in {u64_100:?}");
    }
    // `48` comes solely from the default `strides` loop (`a = 4`, `half = 48`).
    assert!(u64_100.contains(&48), "missing default-stride 48 in {u64_100:?}");
    assert!(u64_100.iter().all(|&c| c < 100));

    let u64_200 = smaller_u64_stride_candidates(200, None);
    assert!(u64_200.contains(&32), "missing power 32 in {u64_200:?}");
    assert!(u64_200.contains(&31), "missing mask 31 in {u64_200:?}");
    let u64_32 = smaller_u64_stride_candidates(32, None);
    assert!(!u64_32.contains(&32));

    // For `135 = 5 * 27`, `27`, `54`, and `108` come solely from `align = 27`.
    let u64_135 = smaller_u64_stride_candidates(135, Some(27));
    for aligned in [27, 54, 108] {
        assert!(u64_135.contains(&aligned), "missing aligned {aligned} in {u64_135:?}");
    }
    let u64_132 = smaller_u64_stride_candidates(132, Some(33));
    assert!(u64_132.contains(&99) && u64_132.contains(&33), "missing 33/99 in {u64_132:?}");
    assert_eq!(smaller_u64_stride_candidates(20, Some(0)), smaller_u64_stride_candidates(20, None));
    assert!(!smaller_u64_stride_candidates(20, Some(33)).contains(&33));

    assert!(smaller_u128_stride_candidates(0, None).is_empty());
    // For `v = 132`, `one_step = 99` and `a = 33` come solely from `align`.
    let u128_132 = smaller_u128_stride_candidates(132, Some(33));
    assert!(u128_132.contains(&99), "missing one_step 99 in {u128_132:?}");
    assert!(u128_132.contains(&33), "missing stride 33 in {u128_132:?}");
    assert!(u128_132.iter().all(|&c| c < 132));
    assert!(!smaller_u128_stride_candidates(33, Some(33)).contains(&33));

    assert_eq!(shrink_u128_stride_non_monotonic(0, None, |_| true), 0);
    assert_eq!(shrink_u128_stride_non_monotonic(42, None, |v| v >= 7), 7);
    assert_eq!(shrink_u128_stride_non_monotonic(42, None, |v| v == 42 || v == 7), 7);
    assert_eq!(shrink_u128_stride_non_monotonic(42, None, |v| v == 42), 42);
}

#[test]
fn smaller_i32_candidates_order_overflow_and_bounds() {
    assert!(smaller_i32_candidates(0).is_empty());
    assert_eq!(smaller_i32_candidates(-1), vec![0, 1]);

    let neg10 = smaller_i32_candidates(-10);
    assert!(neg10.contains(&10), "(-10) must include +10: {neg10:?}");
    assert!(!neg10.contains(&-10));
    let pos_1 = neg10.iter().position(|&c| c == 1).unwrap();
    let pos_neg1 = neg10.iter().position(|&c| c == -1).unwrap();
    let pos_9 = neg10.iter().position(|&c| c == 9).unwrap();
    let pos_neg9 = neg10.iter().position(|&c| c == -9).unwrap();
    assert!(pos_1 < pos_neg1, "expected +1 before -1 in {neg10:?}");
    assert!(pos_9 < pos_neg9, "expected +9 before -9 in {neg10:?}");

    let pos10 = smaller_i32_candidates(10);
    assert!(!pos10.contains(&10));
    assert!(!pos10.contains(&-10));

    // Extreme bounds exercise `v - 1` / `v + 1` without signed overflow.
    let max_cands = smaller_i32_candidates(i32::MAX);
    assert!(max_cands.contains(&(i32::MAX - 1)));
    assert!(!max_cands.contains(&i32::MAX));
    let min_cands = smaller_i32_candidates(i32::MIN);
    assert!(min_cands.contains(&(i32::MIN + 1)));
    assert!(!min_cands.contains(&i32::MIN));
}

#[test]
fn env_schedule_shrink_ddmin_and_payload_simplification() {
    // Failing initial predicate leaves non-empty schedule unchanged.
    let two_globals = EnvSchedule {
        global: VecDeque::from([EnvAction::ReturnBytes(vec![1]), EnvAction::ReturnBytes(vec![2])]),
        per_callee: BTreeMap::new(),
    };
    assert_eq!(shrink_env_schedule(&two_globals, |s| s.global.len() == 1), two_globals);
    assert_eq!(shrink_env_schedule(&two_globals, |s| s.is_empty()), two_globals);
    assert_eq!(shrink_env_schedule(&EnvSchedule::default(), |_| true), EnvSchedule::default());

    // Global-only reduction retains the sole witness action.
    let with_abort = EnvSchedule {
        global: VecDeque::from([
            EnvAction::ReturnBytes(vec![4, 5]),
            EnvAction::Abort { reason: "abort_long".to_string() },
        ]),
        per_callee: BTreeMap::new(),
    };
    let shrunk_abort = shrink_env_schedule(&with_abort, |s| {
        s.global.iter().any(|a| matches!(a, EnvAction::Abort { .. }))
    });
    assert_eq!(shrunk_abort.global, VecDeque::from([EnvAction::Abort { reason: "a".to_string() }]));

    // Exact abort reason keeps the tag unshortened as negative control.
    let kept_abort = shrink_env_schedule(&with_abort, |s| {
        s.global.iter().any(|a| matches!(a, EnvAction::Abort { reason } if reason == "abort_long"))
    });
    assert_eq!(
        kept_abort.global,
        VecDeque::from([EnvAction::Abort { reason: "abort_long".to_string() }])
    );

    // Per-callee-only schedule drops redundant keys and simplifies actions.
    let per_callee_only = EnvSchedule {
        global: VecDeque::new(),
        per_callee: BTreeMap::from([
            ("drop_me".to_string(), VecDeque::from([EnvAction::ReturnBytes(vec![9])])),
            (
                "keep_me".to_string(),
                VecDeque::from([
                    EnvAction::ReturnBytes(vec![1]),
                    EnvAction::Unwind { message: "panic_long".to_string() },
                ]),
            ),
        ]),
    };
    let shrunk_callee = shrink_env_schedule(&per_callee_only, |s| {
        s.per_callee
            .get("keep_me")
            .is_some_and(|q| q.iter().any(|a| matches!(a, EnvAction::Unwind { .. })))
    });
    assert_eq!(shrunk_callee.per_callee.len(), 1);
    assert_eq!(
        shrunk_callee.per_callee.get("keep_me"),
        Some(&VecDeque::from([EnvAction::Unwind { message: "u".to_string() }]))
    );

    // Coupled key pair `(a, b)` requires key-level ddmin to drop together.
    let coupled_keys = EnvSchedule {
        global: VecDeque::new(),
        per_callee: BTreeMap::from([
            ("a".to_string(), VecDeque::from([EnvAction::ReturnBytes(vec![1])])),
            ("b".to_string(), VecDeque::from([EnvAction::ReturnBytes(vec![2])])),
            ("keep".to_string(), VecDeque::from([EnvAction::ReturnBytes(vec![0])])),
        ]),
    };
    let shrunk_coupled_keys = shrink_env_schedule(&coupled_keys, |s| {
        s.per_callee.contains_key("keep")
            && (s.per_callee.contains_key("a") == s.per_callee.contains_key("b"))
    });
    assert_eq!(shrunk_coupled_keys.per_callee.len(), 1);
    assert!(shrunk_coupled_keys.per_callee.contains_key("keep"));

    // Non-monotonic gap `[20, 20] -> [0, 0]` isolates the all-zero fast path.
    let non_zero_bytes = EnvSchedule {
        global: VecDeque::from([EnvAction::ReturnBytes(vec![20, 20])]),
        per_callee: BTreeMap::new(),
    };
    let zeroed = shrink_env_schedule(&non_zero_bytes, |s| {
        matches!(
            s.global.front(),
            Some(EnvAction::ReturnBytes(b))
                if b.as_slice() == [20, 20] || b.as_slice() == [0, 0]
        )
    });
    assert_eq!(zeroed.global, VecDeque::from([EnvAction::ReturnBytes(vec![0, 0])]));

    // When all-zero fails, non-zero byte shrinking reduces `9` to `3`.
    let partial_zero = EnvSchedule {
        global: VecDeque::from([EnvAction::ReturnBytes(vec![0, 9])]),
        per_callee: BTreeMap::new(),
    };
    let shrunk_bytes = shrink_env_schedule(&partial_zero, |s| {
        matches!(
            s.global.front(),
            Some(EnvAction::ReturnBytes(b)) if b.len() == 2 && b[1] >= 3
        )
    });
    assert_eq!(shrunk_bytes.global, VecDeque::from([EnvAction::ReturnBytes(vec![0, 3])]));
}
