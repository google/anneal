// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Exhaustive edge-case tests for `anneal_mir_eval::ir` type predicates,
//! body/operand/statement projections, `UnwindAction` serde, and IR decoding.

#![forbid(unsafe_code)]

use anneal_mir_eval::ir::{
    BinOp, Block, Body, CaptureInput, ConstLit, EnumTagRepr, EnumTy, IntTy, IntWidth, Manifest,
    Mutability, Operand, PanicStrategy, Place, ProjectionElem, Rvalue, Statement, Terminator, Ty,
    UnwindAction,
};

const fn ity(width: IntWidth, signed: bool) -> IntTy {
    IntTy { width, signed }
}

const U8_TY: Ty = Ty::Int(ity(IntWidth::I8, false));
const USIZE_TY: Ty = Ty::Int(ity(IntWidth::Isize, false));

fn enum_sample() -> Ty {
    Ty::Enum(EnumTy {
        id: 7,
        discr_width: IntWidth::I16,
        discr_signed: true,
        tag_repr: EnumTagRepr::Scalar(ity(IntWidth::I16, true)),
        discriminants: vec![0, u128::MAX],
    })
}

fn all_ty_variants() -> Vec<Ty> {
    vec![
        Ty::Bool,
        Ty::Char,
        Ty::Ordering,
        Ty::Unit,
        Ty::Never,
        U8_TY,
        enum_sample(),
        Ty::OverflowPair(ity(IntWidth::I32, true)),
        Ty::Tuple { fields: vec![Ty::Bool, U8_TY] },
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(U8_TY) },
        Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(U8_TY) },
        Ty::Slice { elem: Box::new(U8_TY) },
        Ty::Str,
        Ty::RangeTo { elem: Box::new(USIZE_TY) },
        Ty::RangeFrom { elem: Box::new(USIZE_TY) },
        Ty::Range { elem: Box::new(USIZE_TY) },
        Ty::Option { elem: Box::new(U8_TY) },
        Ty::Array { elem: Box::new(U8_TY), len: 3 },
        Ty::Unsupported,
    ]
}

#[test]
fn ty_predicates_and_structural_eq_cover_all_variants() {
    let i32_t = ity(IntWidth::I32, true);
    let pair = Ty::OverflowPair(i32_t);
    let tup_pair = Ty::Tuple { fields: vec![Ty::Int(i32_t), Ty::Bool] };
    assert_eq!(pair.as_overflow_pair(), Some(i32_t));
    assert_eq!(tup_pair.as_overflow_pair(), Some(i32_t));
    for non_pair in [
        Ty::Tuple { fields: vec![Ty::Int(i32_t)] },
        Ty::Tuple { fields: vec![Ty::Int(i32_t), Ty::Bool, Ty::Bool] },
        Ty::Tuple { fields: vec![Ty::Int(i32_t), Ty::Unit] },
        Ty::Tuple { fields: vec![Ty::Bool, Ty::Bool] },
        U8_TY,
        Ty::Unsupported,
    ] {
        assert_eq!(non_pair.as_overflow_pair(), None, "{non_pair:?}");
    }

    assert!(USIZE_TY.is_usize());
    for not_usize in [
        Ty::Int(ity(IntWidth::Isize, true)),
        Ty::Int(ity(IntWidth::I64, false)),
        Ty::OverflowPair(ity(IntWidth::Isize, false)),
        Ty::Unit,
    ] {
        assert!(!not_usize.is_usize(), "{not_usize:?}");
    }

    // Check `is_unsized`, `is_sized`, `is_retag_noop`, `has_ref_v2`,
    // `has_raw_ptr_v2`, and `is_const_raw_ptr` across all 19 variants.
    for ty in all_ty_variants() {
        let is_dst = matches!(ty, Ty::Slice { .. } | Ty::Str);
        let is_sized = !is_dst && !matches!(ty, Ty::Unsupported);
        let retag_noop = !matches!(ty, Ty::Ref { .. } | Ty::Unsupported);
        assert_eq!(ty.is_unsized(), is_dst, "is_unsized {ty:?}");
        assert_eq!(ty.is_sized(), is_sized, "is_sized {ty:?}");
        assert_eq!(ty.is_retag_noop(), retag_noop, "is_retag_noop {ty:?}");
        assert_eq!(ty.has_ref_v2(), matches!(ty, Ty::Ref { .. }), "has_ref {ty:?}");
        assert_eq!(ty.has_raw_ptr_v2(), matches!(ty, Ty::RawPtr { .. }), "has_raw {ty:?}");
        assert!(!ty.is_const_raw_ptr(), "const_raw {ty:?}");
    }

    let r_u8 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let p_const = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(Ty::Str) };
    let p_mut = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(Ty::Str) };
    let sl_u8 = Ty::Slice { elem: Box::new(U8_TY) };
    assert!(p_const.is_const_raw_ptr() && !p_mut.is_const_raw_ptr() && !r_u8.is_const_raw_ptr());

    let wrap = |inner: Ty| {
        [
            inner.clone(),
            Ty::Tuple { fields: vec![U8_TY, inner.clone()] },
            Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(inner.clone()) },
            Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(inner.clone()) },
            Ty::Slice { elem: Box::new(inner.clone()) },
            Ty::RangeTo { elem: Box::new(inner.clone()) },
            Ty::RangeFrom { elem: Box::new(inner.clone()) },
            Ty::Range { elem: Box::new(inner.clone()) },
            Ty::Option { elem: Box::new(inner.clone()) },
            Ty::Array { elem: Box::new(inner), len: 4 },
        ]
    };

    // Recursive `Tuple`, `Array`, `Option`, `Ref`, `RawPtr`, `Slice`, `Range*`.
    assert_eq!(
        wrap(sl_u8).map(|t| t.is_sized()),
        [false, false, true, true, false, true, true, true, true, false]
    );
    assert_eq!(
        wrap(r_u8.clone()).map(|t| t.is_retag_noop()),
        [false, false, false, true, true, true, true, true, false, false]
    );
    assert_eq!(
        wrap(r_u8).map(|t| t.has_ref_v2()),
        [true, true, true, false, false, false, false, false, true, true]
    );
    assert_eq!(
        wrap(p_const).map(|t| t.has_raw_ptr_v2()),
        [true, true, false, true, false, false, false, false, true, true]
    );

    // Recursive `structural_eq` normalization across wrappers and mismatches.
    for (a, b) in wrap(pair.clone()).into_iter().zip(wrap(tup_pair.clone())) {
        assert!(a.structural_eq(&b) && b.structural_eq(&a), "{a:?} vs {b:?}");
    }
    let mismatches = [
        (pair.clone(), Ty::OverflowPair(ity(IntWidth::I64, true))),
        (Ty::Tuple { fields: vec![pair.clone()] }, Ty::Tuple { fields: vec![pair.clone(), U8_TY] }),
        (
            Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair.clone()) },
            Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(tup_pair.clone()) },
        ),
        (Ty::RangeTo { elem: Box::new(pair.clone()) }, Ty::RangeFrom { elem: Box::new(tup_pair) }),
        (
            Ty::Array { elem: Box::new(pair.clone()), len: 4 },
            Ty::Array { elem: Box::new(pair), len: 5 },
        ),
    ];
    for (a, b) in &mismatches {
        assert!(!a.structural_eq(b) && !b.structural_eq(a), "{a:?} vs {b:?}");
    }
}

#[test]
fn int_width_enum_ty_bin_op_body_operand_and_statement_edges() {
    let widths = [
        (IntWidth::I8, 1, 8, 0xffu128, "i8", "u8"),
        (IntWidth::I16, 2, 16, 0xffff, "i16", "u16"),
        (IntWidth::I32, 4, 32, 0xffff_ffff, "i32", "u32"),
        (IntWidth::I64, 8, 64, u128::from(u64::MAX), "i64", "u64"),
        (IntWidth::I128, 16, 128, u128::MAX, "i128", "u128"),
        (IntWidth::Isize, 8, 64, u128::from(u64::MAX), "isize", "usize"),
    ];
    for (w, bytes, bits, mask, s_name, u_name) in widths {
        assert_eq!((w.byte_size(), w.bits(), w.mask()), (bytes, bits, mask));
        assert_eq!((w.rust_name(true), w.rust_name(false)), (s_name, u_name));
    }

    let Ty::Enum(et) = enum_sample() else { unreachable!() };
    assert_eq!(et.discr(), ity(IntWidth::I16, true));
    let mut zst_et = et.clone();
    zst_et.tag_repr = EnumTagRepr::ZeroSized;
    assert_ne!(et, zst_et);

    use BinOp as B;
    for op in [
        B::BitAnd,
        B::BitOr,
        B::BitXor,
        B::Shl,
        B::ShlUnchecked,
        B::Shr,
        B::ShrUnchecked,
        B::Add,
        B::AddUnchecked,
        B::AddWithOverflow,
        B::Sub,
        B::SubUnchecked,
        B::SubWithOverflow,
        B::Mul,
        B::MulUnchecked,
        B::MulWithOverflow,
        B::Div,
        B::Rem,
        B::Eq,
        B::Ne,
        B::Lt,
        B::Le,
        B::Gt,
        B::Ge,
        B::Cmp,
        B::Offset,
    ] {
        let sh = matches!(op, B::Shl | B::ShlUnchecked | B::Shr | B::ShrUnchecked);
        let uc = matches!(
            op,
            B::AddUnchecked | B::SubUnchecked | B::MulUnchecked | B::ShlUnchecked | B::ShrUnchecked
        );
        let ov = matches!(op, B::AddWithOverflow | B::SubWithOverflow | B::MulWithOverflow);
        assert_eq!((op.is_shift(), op.is_unchecked(), op.is_overflowing()), (sh, uc, ov), "{op:?}");
    }

    let mk_body = |arg_count, local_tys| Body {
        arg_count,
        is_unsafe: false,
        local_tys,
        blocks: vec![Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false }],
        identity: "b".into(),
    };
    let empty_b = mk_body(0, Vec::new());
    assert_eq!((empty_b.return_ty(), empty_b.param_tys()), (None, None));
    assert_eq!(mk_body(usize::MAX, vec![Ty::Unit]).param_tys(), None);
    assert_eq!(mk_body(2, vec![Ty::Unit, Ty::Bool]).param_tys(), None);
    let ok_b = mk_body(2, vec![Ty::Unit, Ty::Bool, U8_TY, USIZE_TY]);
    assert_eq!(ok_b.return_ty(), Some(&Ty::Unit));
    assert_eq!(ok_b.param_tys(), Some(&[Ty::Bool, U8_TY][..]));
    assert_eq!(mk_body(0, vec![Ty::Unit]).param_tys(), Some(&[][..]));

    let f0 = [ProjectionElem::Field { field_idx: 0, ty: U8_TY }];
    let p2 = Place { local: 2, projection: f0.to_vec() };
    assert_eq!(Place::local(4), Place { local: 4, projection: Vec::new() });
    assert_eq!(
        Operand::Copy { local: 1, projection: f0.to_vec() }.as_place(),
        Some((1, &f0[..], false))
    );
    assert_eq!(
        Operand::Move { local: 1, projection: Vec::new() }.as_place(),
        Some((1, &[][..], true))
    );
    assert_eq!(Operand::CopyPlace { place: p2.clone() }.as_place(), Some((2, &f0[..], false)));
    assert_eq!(Operand::MovePlace { place: p2.clone() }.as_place(), Some((2, &f0[..], true)));
    assert_eq!(Operand::Constant { ty: Ty::Unit, lit: ConstLit::ZeroSized }.as_place(), None);

    let st_assign =
        Statement::Assign { local: 1, projection: f0.to_vec(), value: Rvalue::Unsupported };
    let st_place = Statement::AssignPlace { place: p2, value: Rvalue::Unsupported };
    assert_eq!(st_assign.as_assign(), Some((1, &f0[..], &Rvalue::Unsupported)));
    assert_eq!(st_place.as_assign(), Some((2, &f0[..], &Rvalue::Unsupported)));
    for non_assign in [
        Statement::StorageLive { local: 0 },
        Statement::StorageDead { local: 0 },
        Statement::PlaceMention { local: 0, projection: Vec::new() },
        Statement::Nop,
        Statement::Unsupported,
    ] {
        assert_eq!(non_assign.as_assign(), None);
    }
}

#[test]
fn unwind_action_and_u128_decimal_serde_edges() {
    for (ua, expected_json) in [
        (UnwindAction::Continue, "\"continue\""),
        (UnwindAction::Unreachable, "\"unreachable\""),
        (UnwindAction::Terminate, "\"terminate\""),
        (UnwindAction::Cleanup { block: 4 }, "{\"kind\":\"cleanup\",\"block\":4}"),
    ] {
        let s = serde_json::to_string(&ua).unwrap();
        assert_eq!(s, expected_json);
        assert_eq!(serde_json::from_str::<UnwindAction>(&s).unwrap(), ua);
    }
    for (raw, expected) in [
        ("{\"kind\":\"continue\"}", UnwindAction::Continue),
        ("{\"kind\":\"unreachable\"}", UnwindAction::Unreachable),
        ("{\"kind\":\"terminate\"}", UnwindAction::Terminate),
    ] {
        assert_eq!(serde_json::from_str::<UnwindAction>(raw).unwrap(), expected);
    }

    for bad in [
        "\"unknown\"",
        "123",
        "{}",
        "{\"block\":1}",
        "{\"kind\":\"cleanup\"}",
        "{\"kind\":\"continue\",\"block\":1}",
        "{\"kind\":\"unreachable\",\"block\":1}",
        "{\"kind\":\"terminate\",\"block\":1}",
        "{\"kind\":\"cleanup\",\"kind\":\"cleanup\",\"block\":1}",
        "{\"kind\":\"cleanup\",\"block\":1,\"block\":2}",
        "{\"kind\":\"cleanup\",\"block\":1,\"extra\":0}",
        "{\"kind\":\"other\"}",
    ] {
        assert!(serde_json::from_str::<UnwindAction>(bad).is_err(), "{bad}");
    }

    // Integer and decimal-string `u128` decoding via `EnumTy`, `ConstLit`,
    // and `SwitchInt` targets.
    let raw_enum = serde_json::json!({
        "id": 1, "discr_width": "i128", "discr_signed": false,
        "tag_repr": {"kind": "scalar", "width": "i128", "signed": false},
        "discriminants": [42, "340282366920938463463374607431768211455"]
    })
    .to_string();
    let parsed_enum: EnumTy = serde_json::from_str(&raw_enum).unwrap();
    assert_eq!(parsed_enum.discriminants, [42, u128::MAX]);
    assert!(serde_json::from_str::<ConstLit>(r#"{"kind":"scalar","bits":"nope"}"#).is_err());

    let sw = Terminator::SwitchInt {
        operand: Operand::Copy { local: 1, projection: Vec::new() },
        targets: vec![(u128::MAX, 2)],
        otherwise: 1,
    };
    let sw_json = serde_json::to_string(&sw).unwrap();
    assert!(sw_json.contains("340282366920938463463374607431768211455"));
    assert_eq!(serde_json::from_str::<Terminator>(&sw_json).unwrap(), sw);
}

#[test]
fn manifest_and_capture_input_validation_edges() {
    use serde_json::json;
    let mut val = json!({
        "schema_version": 5,
        "compiler": {
            "commit": "abc", "version": "1.0", "sysroot": "/sys", "rustc_sha256": "00",
            "driver": {"linkage": "dynamic_dso", "driver_sha256": "11", "dso_digests": {}}
        },
        "configuration": {
            "crate_root": ".", "crate_name": "demo", "crate_type": "lib", "panic": "abort",
            "edition": "2024", "target": "x86_64-unknown-linux-gnu", "cfg": [], "env": {},
            "opt_level": 0, "debug_assertions": false, "overflow_checks": true,
            "mir_preserve_ub": true, "pointer_bits": 64, "endian": "little",
            "declared_source_files": []
        },
        "source_files": [], "census": [], "selected": [], "unsupported": [],
        "program": {
            "scope": {"kind": "crate"}, "bodies": [], "entry_def_id": 0,
            "pointer_width_bits": 32, "overflow_checks": false, "panic": "unwind",
            "has_local_panic_handler": false, "mir_profile_version": 2
        }
    });
    let manifest: Manifest = serde_json::from_value(val.clone()).unwrap();
    let cloned_prog = manifest.to_program();
    assert_eq!(
        (cloned_prog.pointer_width_bits, cloned_prog.overflow_checks, cloned_prog.panic),
        (64, true, PanicStrategy::Abort)
    );
    assert_eq!(manifest.into_program(), cloned_prog);

    val["program"]["pointer_width_bits"] = json!(64);
    val["program"]["overflow_checks"] = json!(true);
    val["program"]["panic"] = json!("abort");
    let decoded = CaptureInput::from_json_str(&val.to_string()).unwrap();
    assert!(decoded.manifest().is_some());
    assert_eq!(decoded.into_program().panic, PanicStrategy::Abort);

    let mut bad_ver = val.clone();
    bad_ver["schema_version"] = json!(4);
    assert!(CaptureInput::from_json_str(&bad_ver.to_string()).unwrap_err().contains("unsupported"));
    for (pk, pv, needle) in [
        ("pointer_width_bits", json!(32), "manifest pointer width mismatch"),
        ("overflow_checks", json!(false), "manifest overflow_checks mismatch"),
        ("panic", json!("unwind"), "manifest panic strategy mismatch"),
        ("panic", json!("bogus"), "invalid capture manifest"),
    ] {
        let mut bad = val.clone();
        bad["program"][pk] = pv;
        assert!(
            CaptureInput::from_json_str(&bad.to_string()).unwrap_err().contains(needle),
            "{pk}"
        );
    }
    for (raw, needle) in [
        ("[]", "top-level JSON object"),
        ("{\"schema_version\":\"5\"}", "unsigned integer"),
        ("{}", "standalone MIR program JSON"),
    ] {
        assert!(CaptureInput::from_json_str(raw).unwrap_err().contains(needle), "{raw}");
    }
}
