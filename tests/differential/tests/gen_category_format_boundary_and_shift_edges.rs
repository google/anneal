// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Targeted edge tests for `anneal_differential_tests::gen`: `is_int_like`,
//! `choose_category` thresholds, signed `MIN` pattern formatting, enum value
//! rendering and type inference, boundary bit patterns, `is_unsafe`, and
//! boundary shift matrices.

use anneal_differential_tests::{
    r#gen::{
        GenCategory, GenConfig, GenEnumKind, GenExpr, GenStmt, GenType, SIGNED_INT_KINDS,
        SplitMix64, boundary_bits_for_int, generate_case,
    },
    verdict::{IntKind, MirValue},
};

const SCALE: u64 = 1_000_000_000;

fn case_roll(seed: u64, case_index: usize) -> u64 {
    SplitMix64::for_case(seed, case_index).next_u64() % SCALE
}

#[test]
fn gen_type_is_int_like_and_choose_category_thresholds() {
    assert!(GenType::Int(IntKind::U8).is_int_like());
    assert!(GenType::Int(IntKind::I32).is_int_like());
    assert!(GenType::Int(IntKind::I128).is_int_like());
    assert!(GenType::Bool.is_int_like());
    assert!(GenType::Char.is_int_like());
    assert!(!GenType::Ordering.is_int_like());
    assert!(!GenType::Unit.is_int_like());
    assert!(!GenType::Enum(GenEnumKind::SignedTag).is_int_like());
    assert!(!GenType::Enum(GenEnumKind::ZstUnit).is_int_like());

    let zero_cfg =
        GenConfig { master_seed: 20_261_124, max_stmts: 6, ub_ratio: 0.0, default_fuel: 1_500 };
    assert_eq!(generate_case(&zero_cfg, 0).category, GenCategory::SafeAdmitted);
    assert_eq!(generate_case(&zero_cfg, 1).category, GenCategory::BoundaryEdgeCase);
    assert_eq!(generate_case(&zero_cfg, 3).category, GenCategory::ScopeControl);
    let pos_cfg =
        GenConfig { master_seed: 20_261_124, max_stmts: 6, ub_ratio: 0.2, default_fuel: 1_500 };
    assert_eq!(generate_case(&pos_cfg, 2).category, GenCategory::TargetedUbProbe);
    for idx in 0..100 {
        let prog = generate_case(&zero_cfg, idx);
        assert_ne!(prog.category, GenCategory::TargetedUbProbe);
    }

    // Exercise `<` vs `<=` / `==` threshold boundaries in choose_category.
    let seed = 777;
    let ub_idx = (4..500).find(|&i| (1..=850_000_000).contains(&case_roll(seed, i))).unwrap();
    let ub_roll = case_roll(seed, ub_idx);
    let ub_cfg = GenConfig {
        master_seed: seed,
        max_stmts: 6,
        ub_ratio: (ub_roll as f64) / (SCALE as f64),
        default_fuel: 1_500,
    };
    assert_eq!(generate_case(&ub_cfg, ub_idx).category, GenCategory::ScopeControl);

    let sc_idx =
        (4..500).find(|&i| (50_000_001..=850_000_000).contains(&case_roll(seed, i))).unwrap();
    let sc_roll = case_roll(seed, sc_idx);
    let sc_eq_cfg = GenConfig {
        master_seed: seed,
        max_stmts: 6,
        ub_ratio: ((sc_roll - 50_000_000) as f64) / (SCALE as f64),
        default_fuel: 1_500,
    };
    assert_eq!(generate_case(&sc_eq_cfg, sc_idx).category, GenCategory::BoundaryEdgeCase);

    let sc_in_cfg = GenConfig {
        master_seed: seed,
        max_stmts: 6,
        ub_ratio: ((sc_roll - 10_000_000) as f64) / (SCALE as f64),
        default_fuel: 1_500,
    };
    assert_eq!(generate_case(&sc_in_cfg, sc_idx).category, GenCategory::ScopeControl);

    let bd_idx =
        (4..500).find(|&i| (350_000_001..=980_000_000).contains(&case_roll(seed, i))).unwrap();
    let bd_roll = case_roll(seed, bd_idx);
    let bd_cfg = GenConfig {
        master_seed: seed,
        max_stmts: 6,
        ub_ratio: ((bd_roll - 350_000_000) as f64) / (SCALE as f64),
        default_fuel: 1_500,
    };
    assert_eq!(generate_case(&bd_cfg, bd_idx).category, GenCategory::SafeAdmitted);
}

#[test]
fn signed_min_match_patterns_enum_rendering_and_boundary_bits() {
    for kind in SIGNED_INT_KINDS {
        let min_bits = 1u128 << (kind.bits() - 1);
        let expr = GenExpr::MatchInt {
            scrutinee: Box::new(GenExpr::Lit(MirValue::Int { int_kind: kind, bits: 0 })),
            scrutinee_ty: kind,
            ty: GenType::Int(IntKind::U8),
            arms: vec![
                (min_bits, GenExpr::Lit(MirValue::Int { int_kind: IntKind::U8, bits: 0 })),
                (5, GenExpr::Lit(MirValue::Int { int_kind: IntKind::U8, bits: 1 })),
            ],
            otherwise: Box::new(GenExpr::Lit(MirValue::Int { int_kind: IntKind::U8, bits: 2 })),
        };
        let rendered = expr.render();
        let expected_arms =
            format!("{}::MIN => 0u8, 5{} => 1u8,", kind.rust_name(), kind.rust_name());
        assert!(rendered.contains(&expected_arms), "got {rendered}");
    }

    let solo_lit = GenExpr::Lit(GenEnumKind::SoloRepr.mir_value(0));
    let zst_lit = GenExpr::Lit(GenEnumKind::ZstUnit.mir_value(0));
    let uns_lit = GenExpr::Lit(GenEnumKind::UnsignedTag.mir_value(1));
    let sig_lit = GenExpr::Lit(GenEnumKind::SignedTag.mir_value(0));
    assert_eq!(solo_lit.render(), "GEN_SOLO_ONLY");
    assert_eq!(zst_lit.render(), "GEN_ZST_ONLY");
    let signed_consts =
        ["GEN_SIGNED_NEG_FIVE", "GEN_SIGNED_ZERO", "GEN_SIGNED_FOUR", "GEN_SIGNED_THREE_HUNDRED"];
    for (idx, want) in signed_consts.iter().enumerate() {
        assert_eq!(GenExpr::Lit(GenEnumKind::SignedTag.mir_value(idx)).render(), *want);
    }
    for (idx, want) in
        ["GEN_UNSIGNED_ALPHA", "GEN_UNSIGNED_BETA", "GEN_UNSIGNED_GAMMA"].iter().enumerate()
    {
        assert_eq!(GenExpr::Lit(GenEnumKind::UnsignedTag.mir_value(idx)).render(), *want);
    }
    assert_eq!(uns_lit.ty(&[], &[]), GenType::Enum(GenEnumKind::UnsignedTag));
    assert_eq!(solo_lit.ty(&[], &[]), GenType::Enum(GenEnumKind::SoloRepr));
    assert_eq!(sig_lit.ty(&[], &[]), GenType::Enum(GenEnumKind::SignedTag));
    assert_eq!(zst_lit.ty(&[], &[]), GenType::Enum(GenEnumKind::ZstUnit));

    let i32_bits = boundary_bits_for_int(IntKind::I32);
    assert_eq!(
        i32_bits,
        vec![
            0,
            1,
            2,
            0xFFFF_FFFF,
            0xFFFF_FFFE,
            0x8000_0000,
            0x8000_0001,
            0x7FFF_FFFF,
            0x7FFF_FFFE,
            (-32i32 as u32) as u128,
            31,
            32,
            35,
        ]
    );
    let i8_bits = boundary_bits_for_int(IntKind::I8);
    assert_eq!(
        i8_bits,
        vec![0, 1, 2, 0xFF, 0xFE, 0x80, 0x81, 0x7F, 0x7E, (-8i8 as u8) as u128, 7, 8, 11]
    );
}

#[test]
fn safe_program_is_unsafe_and_boundary_shift_matrix_edges() {
    let cfg =
        GenConfig { master_seed: 20_261_124, max_stmts: 6, ub_ratio: 0.0, default_fuel: 1_500 };

    let mut saw_body_only_unsafe = false;
    let mut saw_ret_only_unsafe = false;
    for idx in 0..400 {
        let prog = generate_case(&cfg, idx);
        if !matches!(prog.category, GenCategory::SafeAdmitted | GenCategory::BoundaryEdgeCase) {
            continue;
        }
        assert_eq!(prog.is_unsafe, prog.has_syntactic_unsafe());
        let loc_u = prog.locals.iter().any(|l| l.init.uses_unsafe());
        let body_u = prog.body.iter().any(GenStmt::uses_unsafe);
        let ret_u = prog.ret_expr.uses_unsafe();
        if !loc_u && body_u && !ret_u {
            saw_body_only_unsafe = true;
            assert!(prog.is_unsafe);
        }
        if !loc_u && !body_u && ret_u {
            saw_ret_only_unsafe = true;
            assert!(prog.is_unsafe);
        }
    }
    assert!(saw_body_only_unsafe, "expected body-only unsafe case");
    assert!(saw_ret_only_unsafe, "expected ret-only unsafe case");

    let mut saw_zero = false;
    let mut saw_one = false;
    let mut saw_neg_one = false;
    let mut saw_neg_w = false;
    let mut saw_min = false;

    for idx in (7..7000).step_by(7) {
        let prog = generate_case(&cfg, idx);
        if prog.category != GenCategory::BoundaryEdgeCase {
            continue;
        }
        let (lhs_ty, rhs_ty) = match &prog.body[0] {
            GenStmt::Assign { expr: GenExpr::Shift { lhs_ty, rhs_ty, .. }, .. } => {
                (*lhs_ty, *rhs_ty)
            }
            _ => continue,
        };
        let MirValue::Int { int_kind, bits } = prog.params[1].value else {
            panic!("expected integer shift rhs");
        };
        assert_eq!(int_kind, rhs_ty);
        let mask = rhs_ty.mask();
        assert!(bits <= mask);

        let w = lhs_ty.bits();
        let mut expected = vec![
            0u128,
            1 & mask,
            u128::from(w - 1) & mask,
            u128::from(w) & mask,
            u128::from(w + 5) & mask,
        ];
        let neg_one = mask;
        let neg_w = (-(w as i128) as u128) & mask;
        let min_bits = 1u128 << (rhs_ty.bits() - 1);
        if rhs_ty.is_signed() {
            expected.extend_from_slice(&[neg_one, neg_w, min_bits]);
        } else {
            expected.push(mask);
        }
        assert!(
            expected.contains(&bits),
            "unexpected shift rhs {bits} for ({lhs_ty:?}, {rhs_ty:?})"
        );

        if bits == 0 {
            saw_zero = true;
        }
        if bits == 1 {
            saw_one = true;
        }
        if rhs_ty.is_signed() && bits == neg_one && neg_one > u128::from(w + 5) {
            saw_neg_one = true;
        }
        if rhs_ty.is_signed()
            && bits == neg_w
            && neg_w != neg_one
            && neg_w != min_bits
            && neg_w > u128::from(w + 5)
        {
            saw_neg_w = true;
        }
        if rhs_ty.is_signed()
            && bits == min_bits
            && min_bits != u128::from(w - 1)
            && min_bits != u128::from(w)
            && min_bits != u128::from(w + 5)
        {
            saw_min = true;
        }
    }

    assert!(saw_zero && saw_one && saw_neg_one && saw_neg_w && saw_min);
}
