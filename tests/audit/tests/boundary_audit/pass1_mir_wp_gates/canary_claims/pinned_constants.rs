// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Canary claims that drop or duplicate a pinned constant.

use super::*;

pub(super) fn rejects_canary_claims_missing_pinned_constants() {
    // Memory-lifecycle canary claim that drops `forceAllocation` (so the
    // `.indirect`-local path is no longer exercised).
    let mut weak_memory_canary = MirWpFixtureSpec::valid();
    weak_memory_canary.canary_claim_overrides.insert(
        "CanaryMemoryLifecycleAnnealClaim".to_string(),
        Some(
            "def CanaryMemoryLifecycleAnnealClaim : Prop := \
             And PositiveCanaryClaim (And initState (And evalStep (And readBytes readBytes)))"
                .to_string(),
        ),
    );
    expect_mir_wp_audit_policy_err(
        &weak_memory_canary,
        "claim Trusted.MirSemantics.CanaryMemoryLifecycleAnnealClaim body must reference \
         Trusted.MirSemantics.forceAllocation",
    );

    // Crate/unit/body-verified, `char`, `BinOp.cmp`, overflow-pair, and
    // `IntToInt` cast canary claims that each replace one pinned constant with
    // a duplicate of another (so the operation, fixture, contract symbol, or UB
    // path is no longer exercised while the synthetic proof still type-checks).
    // Each weakened body keeps every other required constant, so the
    // rejection names exactly the dropped one.
    for (claim, weakened_body, dropped) in [
        (
            "CanaryCrateAndBodyVerifiedAnnealClaim",
            "And UnitTheorem (And UnitTheorem BodyVerified)",
            "Trusted.MirSemantics.CrateTheorem",
        ),
        (
            "CanaryCrateAndBodyVerifiedAnnealClaim",
            "And CrateTheorem (And CrateTheorem BodyVerified)",
            "Trusted.MirSemantics.UnitTheorem",
        ),
        (
            "CanaryCrateAndBodyVerifiedAnnealClaim",
            "And CrateTheorem (And UnitTheorem CrateTheorem)",
            "Trusted.MirSemantics.BodyVerified",
        ),
        (
            "CanaryPositiveCharAndCmpAnnealClaim",
            "And PositiveCanaryClaim (And mkBinOpProg (And mkBinOpProg \
             (And Trusted.MirAst.MirTy.char (And charVal \
             (And mkCmpDiscriminantProg progCharSwitch)))))",
            "Trusted.MirAst.BinOp.cmp",
        ),
        (
            "CanaryNegativeCharAndCmpAnnealClaim",
            "And NegativeCanaryClaim (And progInvalidCharConstUb \
             (And progInvalidCharConstUb (And mkBinOpProg \
             (And Trusted.MirAst.BinOp.cmp mkUnOpProg))))",
            "Trusted.MirSemantics.progInvalidCharSwitchCaseUb",
        ),
        (
            "CanaryPositiveOverflowOpsAnnealClaim",
            "And PositiveCanaryClaim (And mkBinOpProg (And overflowPairTy \
             (And Trusted.MirAst.BinOp.addWithOverflow \
             (And Trusted.MirAst.BinOp.subWithOverflow \
             Trusted.MirAst.BinOp.subWithOverflow))))",
            "Trusted.MirAst.BinOp.mulWithOverflow",
        ),
        (
            "CanaryPositiveIntToIntCastAnnealClaim",
            "And PositiveCanaryClaim (And charVal (And Trusted.MirAst.MirTy.char charVal))",
            "Trusted.MirSemantics.mkIntToIntCastProg",
        ),
        (
            "CanaryNegativeIntToIntCastAnnealClaim",
            "And NegativeCanaryClaim (And mkIntToIntCastProg \
             (And Trusted.MirAst.MirTy.char mkIntToIntCastProg))",
            "Trusted.MirSemantics.progCastUninitSourceUb",
        ),
    ] {
        let mut weak_canary = MirWpFixtureSpec::valid();
        weak_canary.canary_claim_overrides.insert(
            claim.to_string(),
            Some(format!("def {claim} : Prop := {weakened_body}")),
        );
        expect_mir_wp_audit_policy_err(
            &weak_canary,
            &format!("claim Trusted.MirSemantics.{claim} body must reference {dropped}"),
        );
    }
}

fn assert_weak_canary_drops(claim: &str, valid_body: &str, drops: &[(&str, &str)]) {
    for &(from, to) in drops {
        assert_eq!(valid_body.matches(from).count(), 1, "{claim}: {from}");
        let weakened = valid_body.replacen(from, to, 1);
        let mut spec = MirWpFixtureSpec::valid();
        spec.canary_claim_overrides
            .insert(claim.to_string(), Some(format!("def {claim} : Prop := {weakened}")));
        let expected = if from.contains('.') {
            from.to_string()
        } else {
            format!("Trusted.MirSemantics.{from}")
        };
        expect_mir_wp_audit_policy_err(
            &spec,
            &format!("claim Trusted.MirSemantics.{claim} body must reference {expected}"),
        );
    }
}

// Verify remaining pins on `CanaryMemoryLifecycleAnnealClaim` and
// `CanaryPositiveOverflowOpsAnnealClaim`.
#[test]
fn rejects_memory_and_overflow_canary_missing_pins() {
    assert_weak_canary_drops(
        "CanaryMemoryLifecycleAnnealClaim",
        "And PositiveCanaryClaim (And initState (And evalStep (And forceAllocation readBytes)))",
        &[
            ("PositiveCanaryClaim", "initState"),
            ("initState", "PositiveCanaryClaim"),
            ("evalStep", "PositiveCanaryClaim"),
            ("readBytes", "PositiveCanaryClaim"),
        ],
    );
    assert_weak_canary_drops(
        "CanaryPositiveOverflowOpsAnnealClaim",
        "And PositiveCanaryClaim (And mkBinOpProg (And overflowPairTy \
         (And Trusted.MirAst.BinOp.addWithOverflow \
         (And Trusted.MirAst.BinOp.subWithOverflow Trusted.MirAst.BinOp.mulWithOverflow))))",
        &[
            ("PositiveCanaryClaim", "mkBinOpProg"),
            ("mkBinOpProg", "PositiveCanaryClaim"),
            ("overflowPairTy", "PositiveCanaryClaim"),
            ("Trusted.MirAst.BinOp.addWithOverflow", "PositiveCanaryClaim"),
            ("Trusted.MirAst.BinOp.subWithOverflow", "PositiveCanaryClaim"),
        ],
    );
}

// Verify remaining required constants on `CanaryPositiveCharAndCmpAnnealClaim`.
#[test]
fn rejects_positive_char_cmp_canary_missing_pins() {
    assert_weak_canary_drops(
        "CanaryPositiveCharAndCmpAnnealClaim",
        "And PositiveCanaryClaim (And mkBinOpProg (And Trusted.MirAst.BinOp.cmp \
         (And Trusted.MirAst.MirTy.char (And charVal \
         (And mkCmpDiscriminantProg progCharSwitch)))))",
        &[
            ("PositiveCanaryClaim", "mkBinOpProg"),
            ("mkBinOpProg", "PositiveCanaryClaim"),
            ("Trusted.MirAst.MirTy.char", "PositiveCanaryClaim"),
            ("charVal", "PositiveCanaryClaim"),
            ("mkCmpDiscriminantProg", "PositiveCanaryClaim"),
            ("progCharSwitch", "PositiveCanaryClaim"),
        ],
    );
}

// Verify remaining required constants on `CanaryNegativeCharAndCmpAnnealClaim`.
#[test]
fn rejects_negative_char_cmp_canary_missing_pins() {
    assert_weak_canary_drops(
        "CanaryNegativeCharAndCmpAnnealClaim",
        "And NegativeCanaryClaim (And progInvalidCharConstUb \
         (And progInvalidCharSwitchCaseUb (And mkBinOpProg \
         (And Trusted.MirAst.BinOp.cmp mkUnOpProg))))",
        &[
            ("NegativeCanaryClaim", "mkUnOpProg"),
            ("progInvalidCharConstUb", "NegativeCanaryClaim"),
            ("mkBinOpProg", "NegativeCanaryClaim"),
            ("Trusted.MirAst.BinOp.cmp", "NegativeCanaryClaim"),
            ("mkUnOpProg", "NegativeCanaryClaim"),
        ],
    );
}

// Verify remaining pins on `CanaryPositiveIntToIntCastAnnealClaim`,
// `CanaryNegativeIntToIntCastAnnealClaim`,
// `CanaryNegativeUbAddUncheckedOverflowU32Claim`, and
// `CanaryPositiveAllIntWidthsAnnealClaim`.
#[test]
fn rejects_int_cast_and_width_canary_missing_pins() {
    assert_weak_canary_drops(
        "CanaryPositiveIntToIntCastAnnealClaim",
        "And PositiveCanaryClaim (And mkIntToIntCastProg (And Trusted.MirAst.MirTy.char charVal))",
        &[
            ("PositiveCanaryClaim", "charVal"),
            ("Trusted.MirAst.MirTy.char", "PositiveCanaryClaim"),
            ("charVal", "PositiveCanaryClaim"),
        ],
    );
    assert_weak_canary_drops(
        "CanaryNegativeIntToIntCastAnnealClaim",
        "And NegativeCanaryClaim (And mkIntToIntCastProg \
         (And Trusted.MirAst.MirTy.char progCastUninitSourceUb))",
        &[
            ("NegativeCanaryClaim", "mkIntToIntCastProg"),
            ("mkIntToIntCastProg", "NegativeCanaryClaim"),
            ("Trusted.MirAst.MirTy.char", "NegativeCanaryClaim"),
        ],
    );
    assert_weak_canary_drops(
        "CanaryNegativeUbAddUncheckedOverflowU32Claim",
        "And NegativeCanaryClaim PositiveCanaryClaim",
        &[
            ("NegativeCanaryClaim", "PositiveCanaryClaim"),
            ("PositiveCanaryClaim", "NegativeCanaryClaim"),
        ],
    );
    assert_weak_canary_drops(
        "CanaryPositiveAllIntWidthsAnnealClaim",
        "IntWidthBoundaryCanary",
        &[("IntWidthBoundaryCanary", "True")],
    );
}
