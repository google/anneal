-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.Nat.Basic
public import Init.Data.Int.Basic
public import Init.Data.UInt.BasicAux
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Trusted.Framework
public import Anneal.Framework.AssuranceConservation
public import Anneal.Ffi.UnwindCatch
public import Anneal.Ffi.HandleLifecycle
public import Anneal.Ffi.Pinning
public import Anneal.Ffi.Mutf8

public section

/-!
# Foreign-Boundary Formal Library Canaries (`Anneal.Ffi.Canaries`)

Zero-hypothesis constructive positive and negative canaries exercising all
four `Anneal.Ffi.*` formal libraries:

1. `Anneal.Ffi.UnwindCatch`: normal return pass-through, `.unwound` conversion
   into `.returned` error values, and `.abort` / `.immediateAbort` panic
   strategies bypassing `withUnwindCatch`.
2. `Anneal.Ffi.HandleLifecycle`: linear mint -> borrowMut -> endBorrowMut ->
   free, fail-closed double-free / UAF / null-Rust-free / wrong-typeTag /
   aliased-borrowMut / zero-mint, C++ null-delete no-op, wrapper finalizer
   concurrency gap disclosure and discharge, and failure-atomic vs torn /
   non-atomic `RegHandleState` transitions.
3. `Anneal.Ffi.Pinning`: demonic `isCopy ∈ {false, true}` `copyBackAndFree`
   safety, `commitKeep` leak detection, `abortNoCopyBack` non-rollback on
   in-place pins, spec-legal nested critical sections, and fail-closed
   non-critical calls / returns inside critical sections.
4. `Anneal.Ffi.Mutf8`: valid ASCII, `U+0000` (`[0xC0, 0x80]`), lone high/low
   surrogates (`U+D800`, `U+DFFF`), CESU-8 supplementary surrogate pairs
   (`U+1F600`), NUL-terminated C-string validation, and rejection of all 8
   adversarial invalid inputs (raw 4-byte UTF-8, overlong encodings, interior
   NUL, stray continuation, truncated multi-byte, and invalid lead bytes).
-/

namespace Anneal.Ffi.Canaries

open Trusted.Framework
open Anneal.Framework.AssuranceConservation
open Anneal.Ffi.UnwindCatch
open Anneal.Ffi.HandleLifecycle
open Anneal.Ffi.Pinning
open Anneal.Ffi.Mutf8

/-! ## 1. `Anneal.Ffi.UnwindCatch` Canaries -/

/-- Positive and negative unwind-catch behavior across `.unwind`, `.abort`, and
`.immediateAbort` panic strategies. -/
theorem canary_unwindCatch_strategies :
    withUnwindCatch (fun _ : Nat => (99 : Nat)) (fun m => m + 1)
      (.returned 7 10) = .returned 7 10 ∧
    withUnwindCatch (fun _ : Nat => (99 : Nat)) (fun m => m + 1)
      (panicOutcome (Ret := Nat) .unwind 10) = .returned 99 11 ∧
    withUnwindCatch (fun _ : Nat => (99 : Nat)) (fun m => m + 1)
      (panicOutcome (Ret := Nat) .abort 10) = .aborted 10 ∧
    withUnwindCatch (fun _ : Nat => (99 : Nat)) (fun m => m + 1)
      (panicOutcome (Ret := Nat) .immediateAbort 10) = .aborted 10 :=
  ⟨rfl, rfl, rfl, rfl⟩

@[expose] def canaryBridgedBaseSim :
    SimConv Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { convId    := "bridged_base_abi"
    grade     := .forwardSim "pass2_abi_cert"
    abiCompat := fun _ _ => true
    relQuery  := fun _ _ _ => True
    relReturn := fun _ _ _ _ _ => True
    relUnwind := fun _ _ _ => True
    relAbort  := fun _ _ _ => True }

/-- Wrapping a bridged (`.forwardSim`) base convention in
`simConvWithUnwindCatch` unconditionally downgrades its grade to `.unbridged`
(preventing an uncertified adapter from posing as a bridged certificate) while
embedding `base.convId` into the composite ID, and wrapping an unbridged base
convention embeds its unbridged ID directly into `SimConv.disclosedGaps`.
Because `OracleGrade.licenses (.unbridged _) .termination = true` while
`(.forwardSim _).licenses .termination = false`, callers linking a
`.forwardSim` base must use `CrossLangLinkedWithUnwindCatch` or
`DagEdgeDischargedWithUnwindCatch` (tested in `LinkDagCanaries.lean`) to
preserve base-grade licensing. -/
theorem canary_unwindCatch_no_grade_laundering :
    canaryBridgedBaseSim.disclosedGaps = [] ∧
    (simConvWithUnwindCatch canaryBridgedBaseSim "unwind_catch_v1"
      (fun _ _ _ _ => True)).disclosedGaps =
      [.unbridgedSemantics
        (pairTagStr
          (pairTagStr (oracleGradeTag (.forwardSim "pass2_abi_cert"))
            "bridged_base_abi")
          "unwind_catch_v1")] ∧
    (simConvWithUnwindCatch
      { canaryBridgedBaseSim with
        convId := "base_jni_abi",
        grade  := .unbridged "base_jni_abi" }
      "unwind_catch_v1" (fun _ _ _ _ => True)).disclosedGaps =
      [.unbridgedSemantics
        (pairTagStr
          (pairTagStr (oracleGradeTag (.unbridged "base_jni_abi"))
            "base_jni_abi")
          "unwind_catch_v1")] ∧
    unwindCatchConvId
      { canaryBridgedBaseSim with convId := "Y", grade := .unbridged "X" }
      "unwind_catch_v1" ≠
    unwindCatchConvId
      { canaryBridgedBaseSim with convId := "X", grade := .forwardSim "Y" }
      "unwind_catch_v1" := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro hEq
  have hG := (unwindCatchConvId_inj hEq).1
  cases hG

/-! ## 2. `Anneal.Ffi.HandleLifecycle` Canaries -/

@[expose] def bindOpt {α β : Type} (o : Option α) (f : α → Option β) :
    Option β :=
  match o with
  | none => none
  | some a => f a

/-- Valid linear handle lifecycle (`mint -> borrowMut -> endBorrowMut -> free`)
succeeds cleanly and marks the handle dead. -/
theorem canary_handle_linear_lifecycle_ok :
    (bindOpt (stepHandleOp [] (.mint 42 1 "Widget" (some 7) false)) fun t1 =>
     bindOpt (stepHandleOp t1 (.borrowMut 42 "Widget")) fun t2 =>
     bindOpt (stepHandleOp t2 (.endBorrowMut 42)) fun t3 =>
     bindOpt (stepHandleOp t3 (.free 42 "Widget" false)) fun t4 =>
     match lookupHandle t4 42 with
     | none => none
     | some e => some e.alive) = some false :=
  rfl

/-- Fail-closed handle-lifecycle rejections (zero mint, zero/duplicate
`allocId` aliasing, null endBorrowMut, null Rust free, double-free, UAF,
aliased borrowMut, free while borrowed, wrong typeTag) and C++ null-delete
no-op. -/
theorem canary_handle_lifecycle_negative_controls :
    stepHandleOp [] (.mint 0 1 "Widget" none false) = none ∧
    stepHandleOp [] (.mint 42 0 "Widget" none false) = none ∧
    (bindOpt (stepHandleOp [] (.mint 42 1 "Widget" none false)) fun t1 =>
      stepHandleOp t1 (.mint 43 1 "OtherType" none false)) = none ∧
    stepHandleOp [(0, ⟨1, "Widget", true, true, none, false⟩)]
      (.endBorrowMut 0) = none ∧
    stepHandleOp [] (.free 0 "Widget" false) = none ∧
    stepHandleOp [] (.free 0 "Widget" true) = some [] ∧
    (bindOpt (stepHandleOp [] (.mint 42 1 "Widget" none false)) fun t1 =>
     bindOpt (stepHandleOp t1 (.free 42 "Widget" false)) fun t2 =>
     stepHandleOp t2 (.free 42 "Widget" false)) = none ∧
    (bindOpt (stepHandleOp [] (.mint 42 1 "Widget" none false)) fun t1 =>
     bindOpt (stepHandleOp t1 (.free 42 "Widget" false)) fun t2 =>
     stepHandleOp t2 (.borrowMut 42 "Widget")) = none ∧
    (bindOpt (stepHandleOp [] (.mint 42 1 "Widget" none false)) fun t1 =>
     bindOpt (stepHandleOp t1 (.borrowMut 42 "Widget")) fun t2 =>
     stepHandleOp t2 (.borrowMut 42 "Widget")) = none ∧
    (bindOpt (stepHandleOp [] (.mint 42 1 "Widget" none false)) fun t1 =>
     bindOpt (stepHandleOp t1 (.borrowMut 42 "Widget")) fun t2 =>
     stepHandleOp t2 (.free 42 "Widget" false)) = none ∧
    (bindOpt (stepHandleOp [] (.mint 42 1 "Widget" none false)) fun t1 =>
     stepHandleOp t1 (.borrowMut 42 "OtherType")) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Wrapper finalizer concurrency gap: emitted in sequential mode (even with a
reachability fence), discharged by a finalizer thread guard or by a concurrent
DRF model with reachability fences. -/
theorem canary_wrapper_finalizer_gaps :
    finalizerConcurrencyGaps ⟨true, false, false, false⟩ =
      [.unverifiedDownstream "unmodeled_finalizer_concurrency"] ∧
    finalizerConcurrencyGaps ⟨true, true, false, false⟩ =
      [.unverifiedDownstream "unmodeled_finalizer_concurrency"] ∧
    finalizerConcurrencyGaps ⟨true, false, true, false⟩ = [] ∧
    finalizerConcurrencyGaps ⟨true, true, false, true⟩ = [] ∧
    finalizerConcurrencyGaps ⟨false, false, false, false⟩ = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

@[expose] def canaryExcMeta : MethodIdMeta :=
  { declaringClassRefId := 10
    declaringClass      := "example/AppException"
    methodName          := "<init>"
    descriptor          := "(Ljava/lang/String;)V"
    isStatic            := false }

@[expose] def canaryMethodTbl : MethodIdTable :=
  [(101, canaryExcMeta)]

@[expose] def canaryRegUnwitnessed : RegHandleState :=
  { epoch         := 1
    classRefId    := 10
    runtimeClass  := "example/AppException"
    methodId      := some 101
    methodMeta    := canaryExcMeta
    failureAtomic := false
    hasOnceGuard  := false
    onceFired     := false }

@[expose] def canaryRegFailAtomic : RegHandleState :=
  { epoch         := 1
    classRefId    := 10
    runtimeClass  := "example/AppException"
    methodId      := some 101
    methodMeta    := canaryExcMeta
    failureAtomic := true
    hasOnceGuard  := false
    onceFired     := false }

@[expose] def canaryRegOnceUninit : RegHandleState :=
  { epoch         := 0
    classRefId    := 0
    runtimeClass  := ""
    methodId      := none
    methodMeta    := canaryExcMeta
    failureAtomic := false
    hasOnceGuard  := true
    onceFired     := false }

@[expose] def canaryRegLockedOnce : RegHandleState :=
  stepRegVariant canaryMethodTbl .lockedOnceGuard canaryRegOnceUninit
    10 "example/AppException" (some 101) canaryExcMeta

/-- `RegHandleState` fail-closed defaults, uninitialized `epoch = 0` and
`classRefId = 0` rejections, non-atomic torn-pair (including same-name
class-reloading `classRefId` tear) & plain atomic-pair failed-re-registration
counterexamples, reachable `lockedOnceGuard` uninitialized -> initialized &
locked -> ignored re-registration lifecycle, and failure-atomic positive
preservation (never forging external witnesses). -/
theorem canary_regHandle_variants :
    regHandleAdmitted canaryMethodTbl canaryRegUnwitnessed = false ∧
    regHandleAdmitted canaryMethodTbl canaryRegOnceUninit = false ∧
    regHandleAdmitted canaryMethodTbl { canaryRegFailAtomic with epoch := 0 } =
      false ∧
    regHandleAdmitted canaryMethodTbl
      { canaryRegFailAtomic with classRefId := 0 } = false ∧
    regHandleAdmitted canaryMethodTbl canaryRegFailAtomic = true ∧
    canaryRegLockedOnce.onceFired = true ∧
    regHandleAdmitted canaryMethodTbl canaryRegLockedOnce = true ∧
    regHandlePairValid canaryMethodTbl
      (stepRegVariant canaryMethodTbl .nonAtomicClassOnly
        canaryRegFailAtomic 11 "java/lang/RuntimeException" none
        canaryExcMeta) = false ∧
    regHandlePairValid canaryMethodTbl
      (stepRegVariant canaryMethodTbl .nonAtomicClassOnly
        canaryRegFailAtomic 11 "example/AppException" none
        canaryExcMeta) = false ∧
    regHandlePairValid canaryMethodTbl
      (stepRegVariant canaryMethodTbl .atomicPairOnly
        canaryRegFailAtomic 11 "java/lang/RuntimeException" none
        canaryExcMeta) = false ∧
    regHandleAdmitted canaryMethodTbl
      (stepRegVariant canaryMethodTbl .failureAtomicPair
        canaryRegFailAtomic 11 "java/lang/RuntimeException" none
        canaryExcMeta) = true ∧
    stepRegVariant canaryMethodTbl .lockedOnceGuard
      canaryRegLockedOnce 11 "java/lang/RuntimeException" none
      canaryExcMeta = canaryRegLockedOnce ∧
    regHandleAdmitted canaryMethodTbl
      (stepRegVariant canaryMethodTbl .lockedOnceGuard
        canaryRegLockedOnce 11 "java/lang/RuntimeException" none
        canaryExcMeta) = true ∧
    regHandleAdmitted canaryMethodTbl
      (stepRegVariant canaryMethodTbl .failureAtomicPair
        canaryRegUnwitnessed 10 "example/AppException" (some 101)
        canaryExcMeta) = false ∧
    regHandleAdmitted canaryMethodTbl
      (stepRegVariant canaryMethodTbl .lockedOnceGuard
        canaryRegUnwitnessed 10 "example/AppException" (some 101)
        canaryExcMeta) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. `Anneal.Ffi.Pinning` Canaries -/

@[expose] def initPinWorld : PinWorld :=
  { hostHeap := fun _ => [UInt8.ofNat 1, UInt8.ofNat 2]
    pins     := [] }

/-- Demonic `isCopy ∈ {false, true}` canary proving `.copyBackAndFree` updates
the host buffer and releases all pins under both runtime choices. -/
theorem canary_demonic_copyBackAndFree :
    DemonicPinSafe
      (fun isCopy =>
        bindOpt (acquirePin initPinWorld 0 100 isCopy) fun w1 =>
        bindOpt (writePin w1 100 [UInt8.ofNat 9, UInt8.ofNat 8]) fun w2 =>
        releasePin w2 100 .copyBackAndFree)
      (fun w3 =>
        w3.hostHeap 0 = [UInt8.ofNat 9, UInt8.ofNat 8] ∧
        allPinsReleased w3.pins = true) :=
  copyBackAndFree_commits_and_releases_both_modes initPinWorld rfl 0 100
    [UInt8.ofNat 9, UInt8.ofNat 8] rfl rfl rfl

/-- Positive canary proving repeated in-place (`isCopy = false`) and copy
(`isCopy = true`) acquire -> write -> release -> re-acquire cycles at the same
`nativePtr` succeed cleanly with updated host buffer and all pins released. -/
theorem canary_pinning_reacquire_after_release :
    DemonicPinSafe
      (fun isCopy =>
        bindOpt (acquirePin initPinWorld 0 100 isCopy) fun w1 =>
        bindOpt (writePin w1 100 [UInt8.ofNat 3, UInt8.ofNat 4]) fun w2 =>
        bindOpt (releasePin w2 100 .copyBackAndFree) fun w3 =>
        bindOpt (acquirePin w3 0 100 isCopy) fun w4 =>
        bindOpt (writePin w4 100 [UInt8.ofNat 5, UInt8.ofNat 6]) fun w5 =>
        releasePin w5 100 .copyBackAndFree)
      (fun w6 =>
        w6.hostHeap 0 = [UInt8.ofNat 5, UInt8.ofNat 6] ∧
        allPinsReleased w6.pins = true) := by
  intro isCopy
  cases isCopy with
  | false => exact ⟨_, rfl, rfl, rfl⟩
  | true  => exact ⟨_, rfl, rfl, rfl⟩

/-- Adversarial `PinWorld` containing a synthetic `nativePtr := 0` entry. -/
@[expose] def adversarialNullPinWorld : PinWorld :=
  { hostHeap := fun _ => [UInt8.ofNat 1, UInt8.ofNat 2]
    pins     := [{
      bufId     := 0
      nativePtr := 0
      isCopy    := false
      released  := false
      buffer    := [UInt8.ofNat 1, UInt8.ofNat 2]
    }] }

/-- Negative controls: null-pointer and colliding-pointer `acquirePin` fail
closed, null-pointer `writePin` and `releasePin` fail closed even on an
adversarial `nativePtr := 0` `PinWorld`, undersized and oversized `writePin`
calls fail closed against a fixed-length pinned buffer, `.commitKeep` leaks
(`allPinsReleased = false`), `.abortNoCopyBack` leaves in-place writes mutated
under `isCopy = false`, and double release returns `none`. -/
theorem canary_pinning_negative_controls :
    acquirePin initPinWorld 0 0 false = none ∧
    writePin adversarialNullPinWorld 0 [UInt8.ofNat 9, UInt8.ofNat 8] = none ∧
    releasePin adversarialNullPinWorld 0 .copyBackAndFree = none ∧
    releasePin adversarialNullPinWorld 0 .commitKeep = none ∧
    releasePin adversarialNullPinWorld 0 .abortNoCopyBack = none ∧
    (bindOpt (acquirePin initPinWorld 0 100 true) fun w1 =>
      acquirePin w1 0 100 true) = none ∧
    (bindOpt (acquirePin initPinWorld 0 100 false) fun w1 =>
      writePin w1 100 [UInt8.ofNat 9]) = none ∧
    (bindOpt (acquirePin initPinWorld 0 100 false) fun w1 =>
      writePin w1 100 [UInt8.ofNat 9, UInt8.ofNat 8, UInt8.ofNat 7]) = none ∧
    (bindOpt (acquirePin initPinWorld 0 100 true) fun w1 =>
     bindOpt (writePin w1 100 [UInt8.ofNat 9, UInt8.ofNat 8]) fun w2 =>
     bindOpt (releasePin w2 100 .commitKeep) fun w3 =>
     some (allPinsReleased w3.pins)) = some false ∧
    (bindOpt (acquirePin initPinWorld 0 100 false) fun w1 =>
     bindOpt (writePin w1 100 [UInt8.ofNat 9, UInt8.ofNat 8]) fun w2 =>
     bindOpt (releasePin w2 100 .abortNoCopyBack) fun w3 =>
     some (w3.hostHeap 0)) = some [UInt8.ofNat 9, UInt8.ofNat 8] ∧
    (bindOpt (acquirePin initPinWorld 0 100 true) fun w1 =>
     bindOpt (releasePin w1 100 .copyBackAndFree) fun w2 =>
     releasePin w2 100 .copyBackAndFree) = none ∧
    (bindOpt (acquirePin initPinWorld 0 100 true) fun w1 =>
     bindOpt (releasePin w1 100 .abortNoCopyBack) fun w2 =>
     releasePin w2 100 .copyBackAndFree) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Nested critical sections succeed (removing strictly the topmost match on
duplicate frames), while null pointers (`0`), non-critical host calls, native
returns, and empty or mismatched exits fail closed inside a critical section. -/
theorem canary_critical_section_confinement :
    (bindOpt (stepCritOp [] (.enterCritical 1 100)) fun s1 =>
     bindOpt (stepCritOp s1 (.enterCritical 2 200)) fun s2 =>
     bindOpt (stepCritOp s2 (.exitCritical 2 200)) fun s3 =>
     bindOpt (stepCritOp s3 (.exitCritical 1 100)) fun s4 =>
     stepCritOp s4 .returnToHost) = some [] ∧
    removeCritPin 1 100 [(1, 100), (2, 200), (1, 100)] =
      some [(2, 200), (1, 100)] ∧
    stepCritOp [] (.enterCritical 1 0) = none ∧
    stepCritOp [(1, 0)] (.exitCritical 1 0) = none ∧
    stepCritOp [(1, 100)] .otherHostCall = none ∧
    stepCritOp [(1, 100)] .returnToHost = none ∧
    stepCritOp [] (.exitCritical 1 100) = none ∧
    stepCritOp [(1, 100)] (.exitCritical 2 200) = none ∧
    stepCritOp [(1, 100)] (.exitCritical 1 200) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. `Anneal.Ffi.Mutf8` Canaries -/

/-- Positive MUTF-8 canaries: ASCII, `U+0000` (`[0xC0, 0x80]`), lone high
surrogate `U+D800` (`[0xED, 0xA0, 0x80]`), lone low surrogate `U+DFFF`
(`[0xED, 0xBF, 0xBF]`), CESU-8 supplementary pair `U+1F600`
(`[0xED, 0xA0, 0xBD, 0xED, 0xB8, 0x80]`), and NUL-terminated
`mutf8ValidCStr`. -/
theorem canary_mutf8_valid_and_roundtrip :
    decodeMutf8Body [UInt8.ofNat 0x41, UInt8.ofNat 0x7A] =
      some [UInt16.ofNat 0x0041, UInt16.ofNat 0x007A] ∧
    decodeMutf8Body [UInt8.ofNat 0xC0, UInt8.ofNat 0x80] =
      some [UInt16.ofNat 0x0000] ∧
    decodeMutf8Body
      [UInt8.ofNat 0xED, UInt8.ofNat 0xA0, UInt8.ofNat 0x80] =
      some [UInt16.ofNat 0xD800] ∧
    decodeMutf8Body
      [UInt8.ofNat 0xED, UInt8.ofNat 0xBF, UInt8.ofNat 0xBF] =
      some [UInt16.ofNat 0xDFFF] ∧
    decodeMutf8Body
      [ UInt8.ofNat 0xED, UInt8.ofNat 0xA0, UInt8.ofNat 0xBD,
        UInt8.ofNat 0xED, UInt8.ofNat 0xB8, UInt8.ofNat 0x80 ] =
      some [UInt16.ofNat 0xD83D, UInt16.ofNat 0xDE00] ∧
    mutf8ValidCStr
      [ UInt8.ofNat 0xC0, UInt8.ofNat 0x80,
        UInt8.ofNat 0xED, UInt8.ofNat 0xA0, UInt8.ofNat 0x80,
        UInt8.ofNat 0x00 ] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative MUTF-8 canaries rejecting all 8 adversarial byte patterns (raw
4-byte UTF-8 `U+1F600`, overlong 3-byte NUL `E0 80 80`, overlong 2-byte
`C1 81`, overlong 3-byte `U+07FF` `E0 9F BF`, interior NUL `61 00 62`, stray
continuation `80`, truncated 3-byte `E0 A0`, invalid lead `F8 88 80 80`) plus
missing-NUL and interior-NUL C-string rejections. -/
theorem canary_mutf8_adversarial_rejected :
    mutf8ValidBody
      [UInt8.ofNat 0xF0, UInt8.ofNat 0x9F, UInt8.ofNat 0x98, UInt8.ofNat 0x80] =
      false ∧
    mutf8ValidBody [UInt8.ofNat 0xE0, UInt8.ofNat 0x80, UInt8.ofNat 0x80] =
      false ∧
    mutf8ValidBody [UInt8.ofNat 0xC1, UInt8.ofNat 0x81] = false ∧
    mutf8ValidBody [UInt8.ofNat 0xE0, UInt8.ofNat 0x9F, UInt8.ofNat 0xBF] =
      false ∧
    mutf8ValidBody [UInt8.ofNat 0x61, UInt8.ofNat 0x00, UInt8.ofNat 0x62] =
      false ∧
    mutf8ValidBody [UInt8.ofNat 0x80] = false ∧
    mutf8ValidBody [UInt8.ofNat 0xE0, UInt8.ofNat 0xA0] = false ∧
    mutf8ValidBody
      [UInt8.ofNat 0xF8, UInt8.ofNat 0x88, UInt8.ofNat 0x80, UInt8.ofNat 0x80] =
      false ∧
    mutf8ValidCStr [UInt8.ofNat 0x61] = false ∧
    mutf8ValidCStr [UInt8.ofNat 0x00, UInt8.ofNat 0x61] = false ∧
    mutf8ValidCStr [UInt8.ofNat 0x61, UInt8.ofNat 0x00, UInt8.ofNat 0x00] =
      false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Ffi.Canaries

end
