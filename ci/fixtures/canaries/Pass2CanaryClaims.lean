-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Init.Data.BitVec.BasicAux
import Init.Control.Except
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics
import Trusted.Correspondence
import Pass2CanaryFixtures

namespace Anneal.Pass2Canaries

open Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence

/-!
# Pass 2 Correspondence Canary Claims (`Pass2CanaryClaims`)

States the 15 Pass 2 non-vacuity and differential correspondence canary claims
(`D6`–`D17`) proved in `Pass2CanaryProofs` and verified in CI by
`ci/check_pass2_canaries.py`.
-/

/-- Canary claim for `Anneal.Pass2Canaries.canary_D6_use_after_move_ub`. -/
def CanaryD6UseAfterMoveUbClaim : Prop :=
  ReachesResult progUseAfterMoveD6 queryU32_42 (.fault .undefined) ∧
  ¬ ReachesResult progUseAfterMoveD6 queryU32_42 (.fault .unsupported) ∧
  ¬ WellFormed progUseAfterMoveD6 queryU32_42 ∧
  (∃ maxSteps, RefReachesOutcome (encodeProg progUseAfterMoveD6)
    queryU32_42 maxSteps .ub)

/-- Canary claim for
`Anneal.Pass2Canaries.canary_D7a_binop_copy_then_move_ok`. -/
def CanaryD7aBinopCopyThenMoveOkClaim : Prop :=
  WellFormed progBinOpCopyThenMoveD7a queryU32_42 ∧
  Behavior progBinOpCopyThenMoveD7a queryU32_42
    (.returned ⟨u32Val 84, ⟨[]⟩⟩) ∧
  RefWellFormed (encodeProg progBinOpCopyThenMoveD7a) queryU32_42 ∧
  RefBehavior (encodeProg progBinOpCopyThenMoveD7a) queryU32_42
    (.returned ⟨u32Val 84, ⟨[]⟩⟩)

/-- Canary claim for
`Anneal.Pass2Canaries.canary_D7b_binop_move_then_copy_ub`. -/
def CanaryD7bBinopMoveThenCopyUbClaim : Prop :=
  ReachesResult progBinOpMoveThenCopyD7b queryU32_42 (.fault .undefined) ∧
  ¬ ReachesResult progBinOpMoveThenCopyD7b queryU32_42
    (.fault .unsupported) ∧
  ¬ WellFormed progBinOpMoveThenCopyD7b queryU32_42 ∧
  (∃ maxSteps, RefReachesOutcome (encodeProg progBinOpMoveThenCopyD7b)
    queryU32_42 maxSteps .ub)

/-- Canary claim for
`Anneal.Pass2Canaries.canary_D7c_binop_move_then_move_ub`. -/
def CanaryD7cBinopMoveThenMoveUbClaim : Prop :=
  ReachesResult progBinOpMoveThenMoveD7c queryU32_42 (.fault .undefined) ∧
  ¬ ReachesResult progBinOpMoveThenMoveD7c queryU32_42
    (.fault .unsupported) ∧
  ¬ WellFormed progBinOpMoveThenMoveD7c queryU32_42 ∧
  (∃ maxSteps, RefReachesOutcome (encodeProg progBinOpMoveThenMoveD7c)
    queryU32_42 maxSteps .ub)

/-- Canary claim for `Anneal.Pass2Canaries.canary_D8_self_move_ok`. -/
def CanaryD8SelfMoveOkClaim : Prop :=
  WellFormed progSelfMoveD8 queryU32_42 ∧
  Behavior progSelfMoveD8 queryU32_42 (.returned ⟨u32Val 42, ⟨[]⟩⟩) ∧
  RefWellFormed (encodeProg progSelfMoveD8) queryU32_42 ∧
  RefBehavior (encodeProg progSelfMoveD8) queryU32_42
    (.returned ⟨u32Val 42, ⟨[]⟩⟩)

/-- Canary claim for `Anneal.Pass2Canaries.canary_D9_move_unit_zst_ok`. -/
def CanaryD9MoveUnitZstOkClaim : Prop :=
  WellFormed progMoveUnitZstD9 queryEmpty ∧
  Behavior progMoveUnitZstD9 queryEmpty (.returned ⟨.unit, ⟨[]⟩⟩) ∧
  RefWellFormed (encodeProg progMoveUnitZstD9) queryEmpty ∧
  RefBehavior (encodeProg progMoveUnitZstD9) queryEmpty
    (.returned ⟨.unit, ⟨[]⟩⟩)

/-- Canary claim for
`Anneal.Pass2Canaries.canary_D10_add_unchecked_overflow_ub`. -/
def CanaryD10AddUncheckedOverflowUbClaim : Prop :=
  ReachesResult progAddUncheckedU32 queryU32MaxPlusOne
    (.fault .undefined) ∧
  ¬ WellFormed progAddUncheckedU32 queryU32MaxPlusOne ∧
  (∃ maxSteps, RefReachesOutcome (encodeProg progAddUncheckedU32)
    queryU32MaxPlusOne maxSteps .ub) ∧
  Behavior progAddU32 queryU32MaxPlusOne (.returned ⟨u32Val 0, ⟨[]⟩⟩) ∧
  RefBehavior (encodeProg progAddU32) queryU32MaxPlusOne
    (.returned ⟨u32Val 0, ⟨[]⟩⟩)

/-- Canary claim for
`Anneal.Pass2Canaries.canary_D11_enum_discriminant_and_const_ok`:
exercises explicit-repr `#[repr(u8)]` non-index enum constant tag decoding +
`u8` `Rvalue.discriminant` and signed `i8` -> `isize` tag sign-extension in
both $M_{\text{anneal}}$ and $M_{\text{ref}}$ (`Miri.Interpreter.Discriminant`).
-/
def CanaryD11EnumDiscriminantAndConstOkClaim : Prop :=
  WellFormed progEnumExplicitReprU8 queryEmpty ∧
  Behavior progEnumExplicitReprU8 queryEmpty
    (.returned ⟨u8Val 20, ⟨[]⟩⟩) ∧
  RefWellFormed (encodeProg progEnumExplicitReprU8) queryEmpty ∧
  RefBehavior (encodeProg progEnumExplicitReprU8) queryEmpty
    (.returned ⟨u8Val 20, ⟨[]⟩⟩) ∧
  WellFormed progEnumSignedTagIsize queryEmpty ∧
  Behavior progEnumSignedTagIsize queryEmpty
    (.returned ⟨scalarNatVal .isize true (Nat.pow 2 64 - 1), ⟨[]⟩⟩) ∧
  RefWellFormed (encodeProg progEnumSignedTagIsize) queryEmpty ∧
  RefBehavior (encodeProg progEnumSignedTagIsize) queryEmpty
    (.returned ⟨scalarNatVal .isize true (Nat.pow 2 64 - 1), ⟨[]⟩⟩)

/-- Canary claim for
`Anneal.Pass2Canaries.canary_D12_zst_enum_move_and_discr_ok`:
exercises 1-variant inhabited ZST enum implicit return, non-deinitializing
`Operand.move`, `ConstLit.zeroSized`, and `Variants.Single 0`
`Rvalue.discriminant` in both $M_{\text{anneal}}$ and $M_{\text{ref}}$. -/
def CanaryD12ZstEnumMoveAndDiscrOkClaim : Prop :=
  WellFormed progZstSingleEnumImplicitRet queryEmpty ∧
  Behavior progZstSingleEnumImplicitRet queryEmpty
    (.returned ⟨.enumVal canarySingleZstEnumTy 0, ⟨[]⟩⟩) ∧
  RefWellFormed (encodeProg progZstSingleEnumImplicitRet) queryEmpty ∧
  RefBehavior (encodeProg progZstSingleEnumImplicitRet) queryEmpty
    (.returned ⟨.enumVal canarySingleZstEnumTy 0, ⟨[]⟩⟩) ∧
  WellFormed progZstSingleEnumMoveAndDiscr queryEmpty ∧
  Behavior progZstSingleEnumMoveAndDiscr queryEmpty
    (.returned ⟨scalarNatVal .isize true 42, ⟨[]⟩⟩) ∧
  RefWellFormed (encodeProg progZstSingleEnumMoveAndDiscr) queryEmpty ∧
  RefBehavior (encodeProg progZstSingleEnumMoveAndDiscr) queryEmpty
    (.returned ⟨scalarNatVal .isize true 42, ⟨[]⟩⟩)

/-- Canary claim for
`Anneal.Pass2Canaries.canary_D13_enum_invalid_tag_and_uninit_ub`:
exercises invalid constant scalar tag `1` on `ReprU8 { A = 10, B = 20 }` and
reading `Rvalue.discriminant` from an uninitialized scalar-tagged enum local,
both faulting with `.undefined` / `.ub` in $M_{\text{anneal}}$ and
$M_{\text{ref}}$. -/
def CanaryD13EnumInvalidTagAndUninitUbClaim : Prop :=
  ReachesResult progEnumInvalidTagConstUb queryEmpty (.fault .undefined) ∧
  ¬ ReachesResult progEnumInvalidTagConstUb queryEmpty (.fault .unsupported) ∧
  ¬ WellFormed progEnumInvalidTagConstUb queryEmpty ∧
  (∃ maxSteps, RefReachesOutcome (encodeProg progEnumInvalidTagConstUb)
    queryEmpty maxSteps .ub) ∧
  ReachesResult progEnumUninitDiscrUb queryEmpty (.fault .undefined) ∧
  ¬ ReachesResult progEnumUninitDiscrUb queryEmpty (.fault .unsupported) ∧
  ¬ WellFormed progEnumUninitDiscrUb queryEmpty ∧
  (∃ maxSteps, RefReachesOutcome (encodeProg progEnumUninitDiscrUb)
    queryEmpty maxSteps .ub)

/-- Canary claim for
`Anneal.Pass2Canaries.canary_D14_char_cmp_and_switch_ok`: in both
$M_{\text{anneal}}$ and $M_{\text{ref}}$,
1. `'b'.cmp('a')` (`BinOp.cmp` on `char`,
   `Miri.Interpreter.IntegerOps.binaryChar`) returns
   `core::cmp::Ordering::Greater` through the return place;
2. `Rvalue.discriminant` of `(-1i8).cmp(1i8)` (`Ordering::Less`) returns
   `-1i8` (raw bits `255`); and
3. `switchInt` on the `char` `'a'` takes its matching case and returns
   `1u32`. -/
def CanaryD14CharCmpAndSwitchOkClaim : Prop :=
  WellFormed (mkBinOpProg .cmp .ordering .char .char)
    { args := [charVal 98, charVal 97] } ∧
  Behavior (mkBinOpProg .cmp .ordering .char .char)
    { args := [charVal 98, charVal 97] }
    (.returned ⟨.ordering .greater, ⟨[]⟩⟩) ∧
  RefWellFormed (encodeProg (mkBinOpProg .cmp .ordering .char .char))
    { args := [charVal 98, charVal 97] } ∧
  RefBehavior (encodeProg (mkBinOpProg .cmp .ordering .char .char))
    { args := [charVal 98, charVal 97] }
    (.returned ⟨.ordering .greater, ⟨[]⟩⟩) ∧
  WellFormed (mkCmpDiscriminantProg i8Ty) { args := [i8Val 255, i8Val 1] } ∧
  Behavior (mkCmpDiscriminantProg i8Ty) { args := [i8Val 255, i8Val 1] }
    (.returned ⟨i8Val 255, ⟨[]⟩⟩) ∧
  RefWellFormed (encodeProg (mkCmpDiscriminantProg i8Ty))
    { args := [i8Val 255, i8Val 1] } ∧
  RefBehavior (encodeProg (mkCmpDiscriminantProg i8Ty))
    { args := [i8Val 255, i8Val 1] } (.returned ⟨i8Val 255, ⟨[]⟩⟩) ∧
  WellFormed progCharSwitch { args := [charVal 97] } ∧
  Behavior progCharSwitch { args := [charVal 97] }
    (.returned ⟨u32Val 1, ⟨[]⟩⟩) ∧
  RefWellFormed (encodeProg progCharSwitch) { args := [charVal 97] } ∧
  RefBehavior (encodeProg progCharSwitch) { args := [charVal 97] }
    (.returned ⟨u32Val 1, ⟨[]⟩⟩)

/-- Canary claim for
`Anneal.Pass2Canaries.canary_D15_int_to_int_cast`: in both
$M_{\text{anneal}}$ and $M_{\text{ref}}$ (`Miri.Interpreter.Cast.cast` and
`Miri.Interpreter.IntegerCast.cast`),
1. `-1i8 as u32` sign-extends and returns `0xFFFF_FFFF`;
2. `200u8 as char` returns `'\u{c8}'`; and
3. `300u32 as char` faults with `.unsupported` (`.blocked` in
   $M_{\text{ref}}$), because only `u8` values convert to `char`. -/
def CanaryD15IntToIntCastClaim : Prop :=
  WellFormed (mkIntToIntCastProg i8Ty u32Ty) { args := [i8Val 255] } ∧
  Behavior (mkIntToIntCastProg i8Ty u32Ty) { args := [i8Val 255] }
    (.returned ⟨u32Val 4294967295, ⟨[]⟩⟩) ∧
  RefWellFormed (encodeProg (mkIntToIntCastProg i8Ty u32Ty))
    { args := [i8Val 255] } ∧
  RefBehavior (encodeProg (mkIntToIntCastProg i8Ty u32Ty))
    { args := [i8Val 255] } (.returned ⟨u32Val 4294967295, ⟨[]⟩⟩) ∧
  WellFormed (mkIntToIntCastProg u8Ty .char) { args := [u8Val 200] } ∧
  Behavior (mkIntToIntCastProg u8Ty .char) { args := [u8Val 200] }
    (.returned ⟨charVal 200, ⟨[]⟩⟩) ∧
  RefWellFormed (encodeProg (mkIntToIntCastProg u8Ty .char))
    { args := [u8Val 200] } ∧
  RefBehavior (encodeProg (mkIntToIntCastProg u8Ty .char))
    { args := [u8Val 200] } (.returned ⟨charVal 200, ⟨[]⟩⟩) ∧
  ReachesResult (mkIntToIntCastProg u32Ty .char) { args := [u32Val 300] }
    (.fault .unsupported) ∧
  ¬ ReachesResult (mkIntToIntCastProg u32Ty .char) { args := [u32Val 300] }
    (.fault .undefined) ∧
  ¬ WellFormed (mkIntToIntCastProg u32Ty .char) { args := [u32Val 300] } ∧
  (∃ maxSteps, RefReachesOutcome (encodeProg (mkIntToIntCastProg u32Ty .char))
    { args := [u32Val 300] } maxSteps .blocked)

/-- Canary claim for
`Anneal.Pass2Canaries.canary_D16_with_overflow_ok`: in both
$M_{\text{anneal}}$ and $M_{\text{ref}}$
(`Miri.Interpreter.IntegerOps.binary` and `ScalarOps.finish`'s
`BackendRepr.ScalarPair` result), `BinOp.addWithOverflow` on
`(255u8, 1u8)` returns `(0, true)` and `BinOp.subWithOverflow` on
`(-128i8, 1i8)` returns `(127, true)` through the return place. -/
def CanaryD16WithOverflowOkClaim : Prop :=
  WellFormed (mkBinOpProg .addWithOverflow (overflowPairTy u8Ty) u8Ty u8Ty)
    { args := [u8Val 255, u8Val 1] } ∧
  Behavior (mkBinOpProg .addWithOverflow (overflowPairTy u8Ty) u8Ty u8Ty)
    { args := [u8Val 255, u8Val 1] }
    (.returned ⟨.tuple [u8Val 0, .bool true], ⟨[]⟩⟩) ∧
  RefWellFormed
    (encodeProg (mkBinOpProg .addWithOverflow (overflowPairTy u8Ty) u8Ty u8Ty))
    { args := [u8Val 255, u8Val 1] } ∧
  RefBehavior
    (encodeProg (mkBinOpProg .addWithOverflow (overflowPairTy u8Ty) u8Ty u8Ty))
    { args := [u8Val 255, u8Val 1] }
    (.returned ⟨.tuple [u8Val 0, .bool true], ⟨[]⟩⟩) ∧
  WellFormed (mkBinOpProg .subWithOverflow (overflowPairTy i8Ty) i8Ty i8Ty)
    { args := [i8Val 128, i8Val 1] } ∧
  Behavior (mkBinOpProg .subWithOverflow (overflowPairTy i8Ty) i8Ty i8Ty)
    { args := [i8Val 128, i8Val 1] }
    (.returned ⟨.tuple [i8Val 127, .bool true], ⟨[]⟩⟩) ∧
  RefWellFormed
    (encodeProg (mkBinOpProg .subWithOverflow (overflowPairTy i8Ty) i8Ty i8Ty))
    { args := [i8Val 128, i8Val 1] } ∧
  RefBehavior
    (encodeProg (mkBinOpProg .subWithOverflow (overflowPairTy i8Ty) i8Ty i8Ty))
    { args := [i8Val 128, i8Val 1] }
    (.returned ⟨.tuple [i8Val 127, .bool true], ⟨[]⟩⟩)

/-- Canary claim for
`Anneal.Pass2Canaries.canary_D17_call_and_sysroot_call`: in both
$M_{\text{anneal}}$ and $M_{\text{ref}}$,
1. an intra-crate multi-frame `.call` returns `42u16`;
2. an in-bounds `u16::unchecked_add` `.sysrootCall` returns `42u16`; and
3. an overflowing `u16::unchecked_add` `.sysrootCall` faults with
   `.undefined` / `.ub`. -/
def CanaryD17CallAndSysrootCallClaim : Prop :=
  WellFormed progDirectCallD17 queryU16_19 ∧
  Behavior progDirectCallD17 queryU16_19
    (.returned ⟨scalarNatVal .i16 false 42, ⟨[]⟩⟩) ∧
  RefWellFormed (encodeProg progDirectCallD17) queryU16_19 ∧
  RefBehavior (encodeProg progDirectCallD17) queryU16_19
    (.returned ⟨scalarNatVal .i16 false 42, ⟨[]⟩⟩) ∧
  WellFormed progSysrootUncheckedAddOkD17 queryEmpty ∧
  Behavior progSysrootUncheckedAddOkD17 queryEmpty
    (.returned ⟨scalarNatVal .i16 false 42, ⟨[]⟩⟩) ∧
  RefWellFormed (encodeProg progSysrootUncheckedAddOkD17) queryEmpty ∧
  RefBehavior (encodeProg progSysrootUncheckedAddOkD17) queryEmpty
    (.returned ⟨scalarNatVal .i16 false 42, ⟨[]⟩⟩) ∧
  ReachesResult progSysrootUncheckedAddUbD17 queryEmpty (.fault .undefined) ∧
  ¬ WellFormed progSysrootUncheckedAddUbD17 queryEmpty ∧
  (∃ maxSteps, RefReachesOutcome (encodeProg progSysrootUncheckedAddUbD17)
    queryEmpty maxSteps .ub)

/-- Canary claim for
`Anneal.Pass2Canaries.canary_D17_assert_panic_abort`: in both
$M_{\text{anneal}}$ and $M_{\text{ref}}$, `.assert` terminators agree across:
1. passing condition (`true`), returning `42u32`;
2. failing safe panic (`.divByZero`) with `.abort` and `.continue_`,
   failing closed as `.unsupported` / `.blocked` (never `.aborted` and never
   `.undefined` / `.ub` while panic lang-item shims are unmodeled);
3. failing safe panic with `.unwind` and `.continue_`, faulting `.unsupported` /
   `.blocked`;
4. failing safe panic (`.boundsCheck`) with `.abort` and `.cleanup 0`, faulting
   `.unsupported` / `.blocked`;
5. failing pointer-dereference check assertions (`.misalignedPtrDeref` and
   `.nullPtrDeref`) with `.abort` and `.continue_`, failing closed as
   `.unsupported` / `.blocked` and NEVER faulting `.undefined` / `.ub`
   (defined nounwind panics cannot certify `existsWitness` UB). -/
def CanaryD17AssertPanicAbortClaim : Prop :=
  WellFormed (mkAssertProg .abort .continue_ .divByZero)
    { args := [.bool true] } ∧
  Behavior (mkAssertProg .abort .continue_ .divByZero)
    { args := [.bool true] }
    (.returned ⟨u32Val 42, ⟨[]⟩⟩) ∧
  RefWellFormed (encodeProg (mkAssertProg .abort .continue_ .divByZero))
    { args := [.bool true] } ∧
  RefBehavior (encodeProg (mkAssertProg .abort .continue_ .divByZero))
    { args := [.bool true] }
    (.returned ⟨u32Val 42, ⟨[]⟩⟩) ∧
  ¬ WellFormed (mkAssertProg .abort .continue_ .divByZero)
    { args := [.bool false] } ∧
  ReachesResult (mkAssertProg .abort .continue_ .divByZero)
    { args := [.bool false] } (.fault .unsupported) ∧
  ¬ Behavior (mkAssertProg .abort .continue_ .divByZero)
    { args := [.bool false] } (.aborted ⟨[]⟩) ∧
  ¬ RefBehavior (encodeProg (mkAssertProg .abort .continue_ .divByZero))
    { args := [.bool false] } (.aborted ⟨[]⟩) ∧
  (∃ maxSteps, RefReachesOutcome
    (encodeProg (mkAssertProg .abort .continue_ .divByZero))
    { args := [.bool false] } maxSteps .blocked) ∧
  ¬ WellFormed (mkAssertProg .unwind .continue_ .divByZero)
    { args := [.bool false] } ∧
  ReachesResult (mkAssertProg .unwind .continue_ .divByZero)
    { args := [.bool false] } (.fault .unsupported) ∧
  (∃ maxSteps, RefReachesOutcome
    (encodeProg (mkAssertProg .unwind .continue_ .divByZero))
    { args := [.bool false] } maxSteps .blocked) ∧
  ¬ WellFormed (mkAssertProg .abort (.cleanup 0) .boundsCheck)
    { args := [.bool false] } ∧
  ReachesResult (mkAssertProg .abort (.cleanup 0) .boundsCheck)
    { args := [.bool false] } (.fault .unsupported) ∧
  (∃ maxSteps, RefReachesOutcome
    (encodeProg (mkAssertProg .abort (.cleanup 0) .boundsCheck))
    { args := [.bool false] } maxSteps .blocked) ∧
  ¬ WellFormed (mkAssertProg .abort .continue_ .misalignedPtrDeref)
    { args := [.bool false] } ∧
  ReachesResult (mkAssertProg .abort .continue_ .misalignedPtrDeref)
    { args := [.bool false] } (.fault .unsupported) ∧
  ¬ ReachesResult (mkAssertProg .abort .continue_ .misalignedPtrDeref)
    { args := [.bool false] } (.fault .undefined) ∧
  (∃ maxSteps, RefReachesOutcome
    (encodeProg (mkAssertProg .abort .continue_ .misalignedPtrDeref))
    { args := [.bool false] } maxSteps .blocked) ∧
  (∀ maxSteps, ¬ RefReachesOutcome
    (encodeProg (mkAssertProg .abort .continue_ .misalignedPtrDeref))
    { args := [.bool false] } maxSteps .ub) ∧
  ¬ WellFormed (mkAssertProg .abort .continue_ .nullPtrDeref)
    { args := [.bool false] } ∧
  ReachesResult (mkAssertProg .abort .continue_ .nullPtrDeref)
    { args := [.bool false] } (.fault .unsupported) ∧
  ¬ ReachesResult (mkAssertProg .abort .continue_ .nullPtrDeref)
    { args := [.bool false] } (.fault .undefined) ∧
  (∃ maxSteps, RefReachesOutcome
    (encodeProg (mkAssertProg .abort .continue_ .nullPtrDeref))
    { args := [.bool false] } maxSteps .blocked) ∧
  (∀ maxSteps, ¬ RefReachesOutcome
    (encodeProg (mkAssertProg .abort .continue_ .nullPtrDeref))
    { args := [.bool false] } maxSteps .ub)

end Anneal.Pass2Canaries
