-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Stdlib.Common

public section

namespace Anneal.Stdlib.Result

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::result::Result` MIR Models (`Anneal.Stdlib.Result`)

Hand-written by-value Profile v2 MIR models and kernel-checked operational
contracts for:
- `Result::is_ok`
- `Result::is_err`
- `Result::unwrap_or`

Models `Result<uN, uN>` using a synthetic direct-tagged `MirTy.adtEnum`
satisfying `adtResultShapeV2` (variant `0` = `Ok(v)`, variant `1` = `Err(e)`)
with `isize` discriminant locals matching
`trusted/rustc-capture/src/extract/types.rs` and executes strictly via existing
MIR primitives (`Rvalue.discriminant`, `TerminatorKind.switchInt`,
`ProjectionElem.downcast`, `ProjectionElem.field`, `Rvalue.use`, `return_`).

Gap: these bodies use non-core `anneal::stdlib_model::result::*` identities and
by-value signatures rather than captured `&self` sysroot `core` MIR; bridging
them to captured `core` bodies is not yet implemented.
-/

/-! ## Pure Specifications & Algebraic Laws -/

/-- Pure specification of `Result::is_ok` over variant index (`0 = Ok`,
`1 = Err`). -/
@[expose] def specResultIsOk (variant : Nat) : Bool :=
  Nat.beq variant 0

/-- Pure specification of `Result::is_err` over variant index (`0 = Ok`,
`1 = Err`). -/
@[expose] def specResultIsErr (variant : Nat) : Bool :=
  !Nat.beq variant 0

/-- Pure specification of `Result::unwrap_or` over a `Result` variant index,
payload value, and fallback `default`. -/
@[expose] def specResultUnwrapOr (variant : Nat) (payload default : Val) :
    Val :=
  if Nat.beq variant 0 then payload else default

/-- `is_err` is the exact boolean negation of `is_ok`. -/
theorem specResultIsErr_eq_not_isOk (variant : Nat) :
    specResultIsErr variant = !specResultIsOk variant := rfl

/-- `is_ok` is the exact boolean negation of `is_err`. -/
theorem specResultIsOk_eq_not_isErr (variant : Nat) :
    specResultIsOk variant = !specResultIsErr variant := by
  unfold specResultIsOk specResultIsErr
  rw [bool_not_not]

/-- `unwrap_or` on `Ok(v)` (`variant = 0`) returns `v`. -/
theorem specResultUnwrapOr_ok (v d : Val) :
    specResultUnwrapOr 0 v d = v := rfl

/-- `unwrap_or` on `Err(e)` (`variant = 1`) returns `d`. -/
theorem specResultUnwrapOr_err (e d : Val) :
    specResultUnwrapOr 1 e d = d := rfl

/-! ## Canonical `Result<uN, uN>` Layout & Pure-MIR Bodies -/

/-- Alignment log2 for integer widths (`u8`..`u128`/`usize`). -/
@[expose] def uintAlignLog2 : IntWidth → Nat
  | .i8 => 0
  | .i16 => 1
  | .i32 => 2
  | .i64 => 3
  | .i128 => 4
  | .isize => 3

/-- Synthetic direct-tagged `AdtEnumLayout` model for `Result<uN, uN>`:
uses `discrWidth := .isize, discrSigned := true` matching `extract/types.rs` and
`Option.lean`, with a direct `u8` tag field at offset `0` and payload at offset
`w.byteSize` (note: concrete `rustc` layouts may widen the tag to match payload
alignment or apply niche optimization). -/
@[expose] noncomputable def resultUintLayout (w : IntWidth) : AdtEnumLayout :=
  { id := 7001
    size := w.byteSize + w.byteSize
    alignLog2 := uintAlignLog2 w
    discrWidth := .isize
    discrSigned := true
    discriminants := [0, 1]
    tagOffset := 0
    tagWidth := .i8
    tagSigned := false
    tagValidStart := 0
    tagValidEnd := 1
    encoding := .direct }

/-- Variant payloads (`[Ok(uN), Err(uN)]`) for `resultUintTy w`. -/
@[expose] noncomputable def resultUintVariants (w : IntWidth) : List MirTy :=
  let sz := w.byteSize + w.byteSize
  let al := uintAlignLog2 w
  let okStruct := MirTy.struct_
    { id := 7002, size := sz, alignLog2 := al, fieldOffsets := [w.byteSize] }
    [.int w false]
  let errStruct := MirTy.struct_
    { id := 7003, size := sz, alignLog2 := al, fieldOffsets := [w.byteSize] }
    [.int w false]
  [okStruct, errStruct]

/-- Canonical `MirTy` for `Result<uN, uN>` satisfying `adtResultShapeV2`. -/
@[expose] noncomputable def resultUintTy (w : IntWidth) : MirTy :=
  .adtEnum (resultUintLayout w) (resultUintVariants w)

/-- `resultUintTy w` has the exact `adtResultShapeV2` shape for all widths. -/
theorem resultUintTy_shape (w : IntWidth) :
    adtResultShapeV2 (.int w false) (.int w false)
      (resultUintVariants w) = true := by
  cases w <;> rfl

/-- Hand-written MIR model `Body` for `Result::<uN, uN>::is_ok` (by-value
monomorphic model taking `Result<uN, uN>` by value rather than `&self`).
Locals: `_0 : bool`, `_1 : Result<uN, uN>`, `_2 : isize`. -/
@[expose] noncomputable def resultIsOkBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::result::is_ok"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, resultUintTy w, .int .isize true]
    basicBlocks := [
      -- bb0: _2 = discriminant(_1); switchInt(_2) [0: bb1, otherwise: bb2]
      { statements := [
          .assign ⟨2, []⟩ (.discriminant ⟨1, []⟩)
        ]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(0, 1)], otherwise := 2 } },
      -- bb1 (Ok): _0 = const true; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 1⟩))
        ]
        terminator := .return_ },
      -- bb2 (Err): _0 = const false; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 0⟩))
        ]
        terminator := .return_ }
    ] }

/-- Hand-written MIR model `Body` for `Result::<uN, uN>::is_err` (by-value
monomorphic model taking `Result<uN, uN>` by value rather than `&self`).
Locals: `_0 : bool`, `_1 : Result<uN, uN>`, `_2 : isize`. -/
@[expose] noncomputable def resultIsErrBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::result::is_err"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, resultUintTy w, .int .isize true]
    basicBlocks := [
      -- bb0: _2 = discriminant(_1); switchInt(_2) [0: bb1, otherwise: bb2]
      { statements := [
          .assign ⟨2, []⟩ (.discriminant ⟨1, []⟩)
        ]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(0, 1)], otherwise := 2 } },
      -- bb1 (Ok): _0 = const false; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 0⟩))
        ]
        terminator := .return_ },
      -- bb2 (Err): _0 = const true; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 1⟩))
        ]
        terminator := .return_ }
    ] }

/-- Hand-written MIR model `Body` for `Result::<uN, uN>::unwrap_or`.
Locals: `_0 : uN`, `_1 : Result<uN, uN>`, `_2 : uN`, `_3 : isize`. -/
@[expose] noncomputable def resultUnwrapOrBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::result::unwrap_or"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, resultUintTy w, .int w false, .int .isize true]
    basicBlocks := [
      -- bb0: _3 = discriminant(_1); switchInt(_3) [0: bb1, otherwise: bb2]
      { statements := [
          .assign ⟨3, []⟩ (.discriminant ⟨1, []⟩)
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(0, 1)], otherwise := 2 } },
      -- bb1 (Ok): _0 = copy ((_1 as Ok).0); return
      { statements := [
          .assign ⟨0, []⟩
            (.use (.copy ⟨1, [.downcast 0, .field 0 (.int w false)]⟩))
        ]
        terminator := .return_ },
      -- bb2 (Err): _0 = copy _2; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-! ## Operational Execution Proofs (Profile v2) -/

private theorem truncateBits_isize_one :
    truncateBits .isize (BitVec.ofNat 128 1) = BitVec.ofNat 128 1 :=
  stdlib_truncateBits_ofNat_of_lt (by
    change 1 < Nat.pow 2 64
    exact Nat.le_of_ble_eq_true rfl)

private theorem evalRvalueV2_discriminant_result_err (w : IntWidth)
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (sv : ScalarVal)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 1 = some (resultUintTy w))
    (hSlot : Trusted.MirSemantics.getElem? l 1 =
      some (.immediate (some (.adtVal 1 (.tuple [.scalar sv]))))) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm) (.int .isize true)
        (.discriminant ⟨1, []⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩, l,
        entryMemoryWithCaller cm) := by
  unfold evalRvalueV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only [resultUintTy, evalAdtDiscriminantOfVal, resultUintLayout,
    Trusted.MirSemantics.getElem?, MirTy.beq, IntWidth.beq]
  exact congrArg (fun b => Except.ok (Val.scalar ⟨.isize, true, b⟩, l,
    entryMemoryWithCaller cm)) truncateBits_isize_one

private theorem init_resultIsOk (w : IntWidth) (cm : CallerMemory)
    (vi : Nat) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hVi : vi = 0 ∨ vi = 1)
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    initStateV2 (stdlibProg (resultIsOkBody w))
      { args := [.adtVal vi (.tuple [.scalar sv])], callerMem := cm } =
    .ok (stdlibState cm 0 0
      [.immediate none,
       .immediate (some (.adtVal vi (.tuple [.scalar sv]))),
       .immediate none]) := by
  cases hVi with
  | inl h0 =>
    subst h0
    have hChkArgs : checkArgsMatchV2 [.adtVal 0 (.tuple [.scalar sv])]
        [resultUintTy w] = true := by
      cases w <;> (
        change (checkVal (.scalar sv) (.int _ false) && true) && true = true
        rw [hChk]; rfl)
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  | inr h1 =>
    subst h1
    have hChkArgs : checkArgsMatchV2 [.adtVal 1 (.tuple [.scalar sv])]
        [resultUintTy w] = true := by
      cases w <;> (
        change (checkVal (.scalar sv) (.int _ false) && true) && true = true
        rw [hChk]; rfl)
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)

/-- `Result::<uN, uN>::is_ok` executes cleanly in Profile v2, preserves caller
memory, and returns `specResultIsOk vi`. -/
theorem resultIsOk_exec (w : IntWidth) (cm : CallerMemory)
    (vi : Nat) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hVi : vi = 0 ∨ vi = 1)
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    PureStdlibResultV2 (resultIsOkBody w)
      { args := [.adtVal vi (.tuple [.scalar sv])], callerMem := cm }
      (.bool (specResultIsOk vi)) := by
  have hInit := init_resultIsOk w cm vi sv hCM hVi hChk
  apply pureStdlibResultV2_of_runs hInit
  cases hVi with
  | inl h0 =>
    subst h0
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none,
       .immediate (some (.adtVal 0 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none,
       .immediate (some (.adtVal 0 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.bool true)),
       .immediate (some (.adtVal 0 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.bool true, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | inr h1 =>
    subst h1
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none,
       .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalueV2_discriminant_result_err w _ _ cm sv rfl rfl)
        (stdlib_writePlaceDestV2_local_imm checkValV2_isize_one rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none,
       .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl
        (evalSwitchBranches_isize_one_ne_zero 1 2)
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.bool false)),
       .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.bool false, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl

private theorem init_resultIsErr (w : IntWidth) (cm : CallerMemory)
    (vi : Nat) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hVi : vi = 0 ∨ vi = 1)
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    initStateV2 (stdlibProg (resultIsErrBody w))
      { args := [.adtVal vi (.tuple [.scalar sv])], callerMem := cm } =
    .ok (stdlibState cm 0 0
      [.immediate none,
       .immediate (some (.adtVal vi (.tuple [.scalar sv]))),
       .immediate none]) := by
  cases hVi with
  | inl h0 =>
    subst h0
    have hChkArgs : checkArgsMatchV2 [.adtVal 0 (.tuple [.scalar sv])]
        [resultUintTy w] = true := by
      cases w <;> (
        change (checkVal (.scalar sv) (.int _ false) && true) && true = true
        rw [hChk]; rfl)
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  | inr h1 =>
    subst h1
    have hChkArgs : checkArgsMatchV2 [.adtVal 1 (.tuple [.scalar sv])]
        [resultUintTy w] = true := by
      cases w <;> (
        change (checkVal (.scalar sv) (.int _ false) && true) && true = true
        rw [hChk]; rfl)
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)

/-- `Result::<uN, uN>::is_err` executes cleanly in Profile v2, preserves caller
memory, and returns `specResultIsErr vi`. -/
theorem resultIsErr_exec (w : IntWidth) (cm : CallerMemory)
    (vi : Nat) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hVi : vi = 0 ∨ vi = 1)
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    PureStdlibResultV2 (resultIsErrBody w)
      { args := [.adtVal vi (.tuple [.scalar sv])], callerMem := cm }
      (.bool (specResultIsErr vi)) := by
  have hInit := init_resultIsErr w cm vi sv hCM hVi hChk
  apply pureStdlibResultV2_of_runs hInit
  cases hVi with
  | inl h0 =>
    subst h0
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none,
       .immediate (some (.adtVal 0 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none,
       .immediate (some (.adtVal 0 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.bool false)),
       .immediate (some (.adtVal 0 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.bool false, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | inr h1 =>
    subst h1
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none,
       .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalueV2_discriminant_result_err w _ _ cm sv rfl rfl)
        (stdlib_writePlaceDestV2_local_imm checkValV2_isize_one rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none,
       .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl
        (evalSwitchBranches_isize_one_ne_zero 1 2)
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.bool true)),
       .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.bool true, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl

private theorem init_resultUnwrapOr (w : IntWidth) (cm : CallerMemory)
    (vi : Nat) (sv defSv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hVi : vi = 0 ∨ vi = 1)
    (hChk : checkVal (.scalar sv) (.int w false) = true)
    (hChkDef : checkVal (.scalar defSv) (.int w false) = true) :
    initStateV2 (stdlibProg (resultUnwrapOrBody w))
      { args := [.adtVal vi (.tuple [.scalar sv]), .scalar defSv],
        callerMem := cm } =
    .ok (stdlibState cm 0 0
      [.immediate none,
       .immediate (some (.adtVal vi (.tuple [.scalar sv]))),
       .immediate (some (.scalar defSv)),
       .immediate none]) := by
  cases hVi with
  | inl h0 =>
    subst h0
    have hChkArgs : checkArgsMatchV2
        [.adtVal 0 (.tuple [.scalar sv]), .scalar defSv]
        [resultUintTy w, .int w false] = true := by
      cases w <;> (
        change (checkVal (.scalar sv) (.int _ false) && true) &&
          (checkVal (.scalar defSv) (.int _ false) && true) = true
        rw [hChk, hChkDef]; rfl)
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  | inr h1 =>
    subst h1
    have hChkArgs : checkArgsMatchV2
        [.adtVal 1 (.tuple [.scalar sv]), .scalar defSv]
        [resultUintTy w, .int w false] = true := by
      cases w <;> (
        change (checkVal (.scalar sv) (.int _ false) && true) &&
          (checkVal (.scalar defSv) (.int _ false) && true) = true
        rw [hChk, hChkDef]; rfl)
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)

/-- `Result::<uN, uN>::unwrap_or` executes cleanly in Profile v2, preserves
caller memory, and returns `specResultUnwrapOr vi (.scalar sv) (.scalar defSv)`.
-/
theorem resultUnwrapOr_exec (w : IntWidth) (cm : CallerMemory)
    (vi : Nat) (sv defSv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hVi : vi = 0 ∨ vi = 1)
    (hChk : checkVal (.scalar sv) (.int w false) = true)
    (hChkDef : checkVal (.scalar defSv) (.int w false) = true) :
    PureStdlibResultV2 (resultUnwrapOrBody w)
      { args := [.adtVal vi (.tuple [.scalar sv]), .scalar defSv],
        callerMem := cm }
      (specResultUnwrapOr vi (.scalar sv) (.scalar defSv)) := by
  have hInit := init_resultUnwrapOr w cm vi sv defSv hCM hVi hChk hChkDef
  apply pureStdlibResultV2_of_runs hInit
  cases hVi with
  | inl h0 =>
    subst h0
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none,
       .immediate (some (.adtVal 0 (.tuple [.scalar sv]))),
       .immediate (some (.scalar defSv)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none,
       .immediate (some (.adtVal 0 (.tuple [.scalar sv]))),
       .immediate (some (.scalar defSv)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar sv)),
       .immediate (some (.adtVal 0 (.tuple [.scalar sv]))),
       .immediate (some (.scalar defSv)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · refine stdlib_assign_local_ok rfl rfl rfl (by cases w <;> rfl) ?_ rfl
      unfold writePlaceDestV2
      dsimp only
      change (if !checkVal (.scalar sv) (.int w false) = true then _ else _) = _
      rw [hChk]
      rfl
    apply runsV2_done (out := .returned ⟨.scalar sv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | inr h1 =>
    subst h1
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none,
       .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
       .immediate (some (.scalar defSv)),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalueV2_discriminant_result_err w _ _ cm sv rfl rfl)
        (stdlib_writePlaceDestV2_local_imm checkValV2_isize_one rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none,
       .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
       .immediate (some (.scalar defSv)),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl
        (evalSwitchBranches_isize_one_ne_zero 1 2)
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar defSv)),
       .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
       .immediate (some (.scalar defSv)),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · refine stdlib_assign_local_ok rfl rfl rfl (by cases w <;> rfl) ?_ rfl
      unfold writePlaceDestV2
      dsimp only
      change (if !checkVal (.scalar defSv) (.int w false) = true then _ else _) = _
      rw [hChkDef]
      rfl
    apply runsV2_done (out := .returned ⟨.scalar defSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

end Anneal.Stdlib.Result

end
