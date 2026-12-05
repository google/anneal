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
public import Init.Data.UInt.BasicAux
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas

public section

/-!
# Demonic `isCopy` Foreign Buffer Pinning and Nested Critical-Section
Confinement (`Anneal.Ffi.Pinning`)

Zero-TCB Pass-1 proof library formalizing two foreign buffer-access protocols
shared across managed-to-native and C/Rust FFI boundaries:

1. **Demonic `isCopy` array/buffer pinning (`ReleaseMode`, `ElemPin`,
   `PinWorld`, `acquirePin`, `writePin`, `releasePin`, `DemonicPinSafe`):**
   Models runtimes (such as JNI `Get<Prim>ArrayElements` /
   `Release<Prim>ArrayElements`) that nondeterministically return either a
   native copy (`isCopy = true`) or a direct in-place pin (`isCopy = false`).
   Proves:
   - `commitKeep` (`JNI_COMMIT`) copies back without releasing the pin
     (`commitKeep_never_releases`), catching native copy leaks;
   - `abortNoCopyBack` (`JNI_ABORT`) releases without reverting writes that
     already mutated the host buffer in place when `isCopy = false`
     (`abortNoCopyBack_does_not_revert_pinned`);
   - writes to a copy (`isCopy = true`) are invisible in the host buffer prior
     to commit/copy-back (`copy_write_not_visible_before_commit`);
   - `copyBackAndFree` (mode `0`) commits writes and releases the pin under
     both `isCopy = false` and `isCopy = true`
     (`copyBackAndFree_commits_and_releases_both_modes`);
   - double-release fails closed (`double_release_fails_closed`).
2. **Spec-legal nested critical-section confinement (`CritOp`, `CritStack`,
   `stepCritOp`):** Permits nested `enterCritical` / `exitCritical` pairs
   (`critDepth > 0`) while failing closed (`none`) on any non-critical host
   call (`otherHostCall_blocked_in_critical`), returning to host while
   `critDepth > 0` (`returnToHost_blocked_in_critical`), or empty/unmatched
   exits (`exitCritical_empty_fails_closed`,
   `exitCritical_unmatched_fails_closed`).

Every recursive helper uses `List.foldr` (`0` `._unsafe_rec`), exhaustive
constructor matching (`0` `_sparseCasesOn`), and `axioms ⊆ [propext]`.
-/

namespace Anneal.Ffi.Pinning

open Anneal.InitLemmas

/-! ## 1. Demonic `isCopy` Buffer Pinning and Release-Mode Discipline -/

/-- Release mode for a foreign pinned-or-copied buffer:
- `copyBackAndFree` (JNI `0`): copy back buffer if copied, and free/unpin.
- `commitKeep` (JNI `JNI_COMMIT`): copy back buffer if copied, WITHOUT freeing.
- `abortNoCopyBack` (JNI `JNI_ABORT`): free/unpin WITHOUT copying back (does
  NOT revert in-place mutations when `isCopy = false`). -/
inductive ReleaseMode where
  | copyBackAndFree
  | commitKeep
  | abortNoCopyBack

/-- Active or released buffer-pin record. -/
structure ElemPin where
  bufId     : Nat
  nativePtr : Nat
  isCopy    : Bool
  released  : Bool
  buffer    : List UInt8

/-- Host heap paired with the active/historical pin ledger. -/
structure PinWorld where
  hostHeap : Nat → List UInt8
  pins     : List ElemPin

/-- Update `hostHeap` at `bufId` with `bytes`. -/
@[expose] def updateHostHeap (heap : Nat → List UInt8) (bufId : Nat)
    (bytes : List UInt8) : Nat → List UInt8 :=
  fun id =>
    match Nat.beq id bufId with
    | true => bytes
    | false => heap id

/-- Look up the most recent pin entry for `nativePtr` (`List.foldr`, `0`
`._unsafe_rec`). -/
@[expose] def lookupPin (pins : List ElemPin) (nativePtr : Nat) :
    Option ElemPin :=
  List.foldr
    (fun p acc =>
      match Nat.beq p.nativePtr nativePtr with
      | true => some p
      | false => acc)
    none pins

@[expose] def updatePinAux (pins : List ElemPin) (nativePtr : Nat)
    (newPin : ElemPin) : List ElemPin × List ElemPin :=
  List.foldr
    (fun (p : ElemPin) (acc : List ElemPin × List ElemPin) =>
      let updated :=
        match Nat.beq p.nativePtr nativePtr with
        | true => newPin :: acc.1
        | false => p :: acc.2
      (p :: acc.1, updated))
    ([], []) pins

private theorem updatePinAux_fst (nativePtr : Nat) (newPin : ElemPin) :
    ∀ (pins : List ElemPin), (updatePinAux pins nativePtr newPin).1 = pins
  | [] => rfl
  | p :: ps => congrArg (List.cons p) (updatePinAux_fst nativePtr newPin ps)

/-- Replace the first entry matching `nativePtr` with `newPin`
(`List.foldr` paramorphism, `0` `._unsafe_rec`). -/
@[expose] def updatePin (pins : List ElemPin) (nativePtr : Nat)
    (newPin : ElemPin) : List ElemPin :=
  (updatePinAux pins nativePtr newPin).2

/-- Return `true` iff every pin in `pins` has `released = true` (`List.foldr`,
`0` `._unsafe_rec`). -/
@[expose] def allPinsReleased (pins : List ElemPin) : Bool :=
  List.foldr (fun p acc => p.released && acc) true pins

/-- Acquire a pin or copy of `bufId` at `nativePtr` under runtime choice
`isCopy`. Fails closed (`none`) on a null pointer (`nativePtr = 0`) or a
colliding active (`released = false`) pin at `nativePtr`; permits re-acquiring
a `nativePtr` whose latest entry is already released (`released = true`),
supporting repeated in-place pinning of the same buffer across loops. -/
@[expose] def acquirePin (w : PinWorld) (bufId nativePtr : Nat)
    (isCopy : Bool) : Option PinWorld :=
  match Nat.beq nativePtr 0 with
  | true => none
  | false =>
    let newPin : ElemPin := {
      bufId     := bufId
      nativePtr := nativePtr
      isCopy    := isCopy
      released  := false
      buffer    := w.hostHeap bufId
    }
    match lookupPin w.pins nativePtr with
    | some p =>
      match p.released with
      | false => none
      | true => some { hostHeap := w.hostHeap, pins := newPin :: w.pins }
    | none =>
      some { hostHeap := w.hostHeap, pins := newPin :: w.pins }

/-- Acquiring a pin at null pointer `0` always fails closed (`none`). -/
theorem acquirePin_zero_fails_closed (w : PinWorld) (bufId : Nat)
    (isCopy : Bool) :
    acquirePin w bufId 0 isCopy = none :=
  rfl

/-- Acquiring a pin at a `nativePtr` already tracked as active
(`released = false`) in `w.pins` fails closed (`none`), preventing pointer
collisions from overwriting live pins. -/
theorem acquirePin_collision_fails_closed (w : PinWorld) (bufId ptr : Nat)
    (isCopy : Bool) (existing : ElemPin)
    (hExist : lookupPin w.pins ptr = some existing)
    (hActive : existing.released = false) :
    acquirePin w bufId ptr isCopy = none := by
  dsimp only [acquirePin]
  cases Nat.beq ptr 0 with
  | true => rfl
  | false =>
    dsimp only
    rw [hExist]
    dsimp only
    rw [hActive]

/-- Re-acquiring a non-null `nativePtr` whose latest entry is already released
(`released = true`) succeeds cleanly, modeling repeated in-place pins of the
same fixed host array across sequential iterations. -/
theorem acquirePin_reacquire_after_release_ok (w : PinWorld) (bufId ptr : Nat)
    (isCopy : Bool) (prev : ElemPin)
    (hNonZero : Nat.beq ptr 0 = false)
    (hExist : lookupPin w.pins ptr = some prev)
    (hRel : prev.released = true) :
    ∃ w', acquirePin w bufId ptr isCopy = some w' := by
  dsimp only [acquirePin]
  rw [hNonZero]
  dsimp only
  rw [hExist]
  dsimp only
  rw [hRel]
  exact ⟨_, rfl⟩

/-- Write `newBytes` through an active (`released = false`) `nativePtr`.
When `isCopy = false`, the host heap is mutated in place immediately; when
`isCopy = true`, only the native copy buffer is mutated. Fails closed (`none`)
on a null pointer (`nativePtr = 0`), if `nativePtr` is unknown or already
released, or if `newBytes.length ≠ p.buffer.length` (rejecting out-of-bounds or
truncated writes to a fixed-length pinned buffer). -/
@[expose] def writePin (w : PinWorld) (nativePtr : Nat)
    (newBytes : List UInt8) : Option PinWorld :=
  match Nat.beq nativePtr 0 with
  | true => none
  | false =>
    match lookupPin w.pins nativePtr with
    | none => none
    | some p =>
      match p.released with
      | true => none
      | false =>
        match Nat.beq newBytes.length p.buffer.length with
        | false => none
        | true =>
          let p' : ElemPin := {
            bufId     := p.bufId
            nativePtr := p.nativePtr
            isCopy    := p.isCopy
            released  := false
            buffer    := newBytes
          }
          let heap' :=
            match p.isCopy with
            | true => w.hostHeap
            | false => updateHostHeap w.hostHeap p.bufId newBytes
          some {
            hostHeap := heap'
            pins     := updatePin w.pins nativePtr p'
          }

/-- Writing through null pointer `0` always fails closed (`none`), even on an
arbitrary `PinWorld` containing a synthetic `nativePtr := 0` entry. -/
theorem writePin_zero_fails_closed (w : PinWorld) (newBytes : List UInt8) :
    writePin w 0 newBytes = none :=
  rfl

/-- Writing `newBytes` whose length differs from the pinned buffer's fixed
length (`Nat.beq newBytes.length p.buffer.length = false`) always fails closed
(`none`), rejecting out-of-bounds or truncated native writes. -/
theorem writePin_length_mismatch_fails_closed (w : PinWorld) (ptr : Nat)
    (p : ElemPin) (newBytes : List UInt8)
    (hLook : lookupPin w.pins ptr = some p)
    (hLenMismatch : Nat.beq newBytes.length p.buffer.length = false) :
    writePin w ptr newBytes = none := by
  dsimp only [writePin]
  cases Nat.beq ptr 0 with
  | true => rfl
  | false =>
    dsimp only
    rw [hLook]
    dsimp only
    cases p.released with
    | true => rfl
    | false =>
      dsimp only
      rw [hLenMismatch]

/-- Release or commit an active (`released = false`) `nativePtr` under `mode`.
Fails closed (`none`) on a null pointer (`nativePtr = 0`), or if `nativePtr`
is unknown or already released. -/
@[expose] def releasePin (w : PinWorld) (nativePtr : Nat)
    (mode : ReleaseMode) : Option PinWorld :=
  match Nat.beq nativePtr 0 with
  | true => none
  | false =>
    match lookupPin w.pins nativePtr with
    | none => none
    | some p =>
      match p.released with
      | true => none
      | false =>
        match mode with
        | .copyBackAndFree =>
          let heap' :=
            match p.isCopy with
            | true => updateHostHeap w.hostHeap p.bufId p.buffer
            | false => w.hostHeap
          let p' : ElemPin := {
            bufId     := p.bufId
            nativePtr := p.nativePtr
            isCopy    := p.isCopy
            released  := true
            buffer    := p.buffer
          }
          some { hostHeap := heap', pins := updatePin w.pins nativePtr p' }
        | .commitKeep =>
          let heap' :=
            match p.isCopy with
            | true => updateHostHeap w.hostHeap p.bufId p.buffer
            | false => w.hostHeap
          some { hostHeap := heap', pins := w.pins }
        | .abortNoCopyBack =>
          let p' : ElemPin := {
            bufId     := p.bufId
            nativePtr := p.nativePtr
            isCopy    := p.isCopy
            released  := true
            buffer    := p.buffer
          }
          some { hostHeap := w.hostHeap, pins := updatePin w.pins nativePtr p' }

/-- Releasing null pointer `0` always fails closed (`none`), even on an
arbitrary `PinWorld` containing a synthetic `nativePtr := 0` entry. -/
theorem releasePin_zero_fails_closed (w : PinWorld) (mode : ReleaseMode) :
    releasePin w 0 mode = none :=
  rfl

/-- Demonic `isCopy` safety obligation: a native protocol `run` parameterized
over the runtime's `isCopy : Bool` choice must satisfy `P` for BOTH
`isCopy = false` (in-place pin) and `isCopy = true` (copy buffer). -/
@[expose] def DemonicPinSafe (run : Bool → Option PinWorld)
    (P : PinWorld → Prop) : Prop :=
  ∀ isCopy : Bool, ∃ w', run isCopy = some w' ∧ P w'

private theorem allPinsReleased_false_of_unreleased_lookup {ptr : Nat}
    {p : ElemPin} (hUnrel : p.released = false) :
    ∀ {pins : List ElemPin},
      lookupPin pins ptr = some p →
      allPinsReleased pins = false
  | [], hLook => by cases hLook
  | hd :: tl, hLook => by
    change (match Nat.beq hd.nativePtr ptr with
      | true => some hd
      | false => lookupPin tl ptr) = some p at hLook
    change (hd.released && allPinsReleased tl) = false
    cases hEq : Nat.beq hd.nativePtr ptr with
    | true =>
      rw [hEq] at hLook
      dsimp only at hLook
      injection hLook with hP
      rw [hP, hUnrel]
      rfl
    | false =>
      rw [hEq] at hLook
      dsimp only at hLook
      rw [allPinsReleased_false_of_unreleased_lookup hUnrel hLook]
      cases hd.released <;> rfl

theorem lookupPin_updatePin_self {ptr : Nat} {newPin : ElemPin}
    (hSame : newPin.nativePtr = ptr) :
    ∀ {pins : List ElemPin} {old : ElemPin},
      lookupPin pins ptr = some old →
      lookupPin (updatePin pins ptr newPin) ptr = some newPin
  | [], _, hLook => by cases hLook
  | hd :: tl, old, hLook => by
    change (match Nat.beq hd.nativePtr ptr with
      | true => some hd
      | false => lookupPin tl ptr) = some old at hLook
    change lookupPin
      (match Nat.beq hd.nativePtr ptr with
       | true => newPin :: (updatePinAux tl ptr newPin).1
       | false => hd :: updatePin tl ptr newPin) ptr = some newPin
    cases hEq : Nat.beq hd.nativePtr ptr with
    | true =>
      dsimp only
      rw [updatePinAux_fst]
      change (match Nat.beq newPin.nativePtr ptr with
        | true => some newPin
        | false => lookupPin tl ptr) = some newPin
      rw [hSame, nat_beq_refl]
    | false =>
      rw [hEq] at hLook
      dsimp only at hLook
      dsimp only
      change (match Nat.beq hd.nativePtr ptr with
        | true => some hd
        | false => lookupPin (updatePin tl ptr newPin) ptr) = some newPin
      rw [hEq]
      exact lookupPin_updatePin_self hSame hLook

private theorem lookupPin_ptr_eq {ptr : Nat} :
    ∀ {pins : List ElemPin} {p : ElemPin},
      lookupPin pins ptr = some p → p.nativePtr = ptr
  | [], _, hLook => by cases hLook
  | hd :: tl, p, hLook => by
    change (match Nat.beq hd.nativePtr ptr with
      | true => some hd
      | false => lookupPin tl ptr) = some p at hLook
    cases hEq : Nat.beq hd.nativePtr ptr with
    | true =>
      rw [hEq] at hLook
      dsimp only at hLook
      injection hLook with hP
      rw [← hP]
      exact (nat_beq_iff hd.nativePtr ptr).1 hEq
    | false =>
      rw [hEq] at hLook
      dsimp only at hLook
      exact lookupPin_ptr_eq hLook

/-- `releasePin ... .commitKeep` NEVER releases the pin: `allPinsReleased`
remains `false`, catching native memory leaks when callers stop after
`JNI_COMMIT`. -/
theorem commitKeep_never_releases {w w' : PinWorld} {ptr : Nat}
    (hRel : releasePin w ptr .commitKeep = some w') :
    allPinsReleased w'.pins = false := by
  dsimp only [releasePin] at hRel
  cases hZ : Nat.beq ptr 0 with
  | true =>
    rw [hZ] at hRel
    cases hRel
  | false =>
    rw [hZ] at hRel
    dsimp only at hRel
    cases hLook : lookupPin w.pins ptr with
    | none =>
      rw [hLook] at hRel
      cases hRel
    | some p =>
      rw [hLook] at hRel
      dsimp only at hRel
      cases hR : p.released with
      | true =>
        rw [hR] at hRel
        cases hRel
      | false =>
        rw [hR] at hRel
        dsimp only at hRel
        injection hRel with hEq
        rw [← hEq]
        exact allPinsReleased_false_of_unreleased_lookup hR hLook

private theorem lookupPin_cons_self (p : ElemPin) (ps : List ElemPin) :
    lookupPin (p :: ps) p.nativePtr = some p := by
  change (match Nat.beq p.nativePtr p.nativePtr with
    | true => some p
    | false => lookupPin ps p.nativePtr) = some p
  rw [nat_beq_refl]

private theorem updatePin_cons_self (p q : ElemPin) (ps : List ElemPin) :
    updatePin (p :: ps) p.nativePtr q = q :: ps := by
  change (match Nat.beq p.nativePtr p.nativePtr with
    | true => q :: (updatePinAux ps p.nativePtr q).1
    | false => p :: updatePin ps p.nativePtr q) = q :: ps
  rw [nat_beq_refl, updatePinAux_fst]

/-- When `isCopy = false` (in-place pin), writing `newBytes` and releasing with
`.abortNoCopyBack` (`JNI_ABORT`) does NOT revert `hostHeap bufId` — the written
bytes remain visible in `hostHeap`. -/
theorem abortNoCopyBack_does_not_revert_pinned (w0 : PinWorld)
    (bufId ptr : Nat) (newBytes : List UInt8)
    (hNonZero : Nat.beq ptr 0 = false)
    (hFresh : lookupPin w0.pins ptr = none)
    (hLen : Nat.beq newBytes.length (w0.hostHeap bufId).length = true) :
    ∃ w1 w2 w3,
      acquirePin w0 bufId ptr false = some w1 ∧
      writePin w1 ptr newBytes = some w2 ∧
      releasePin w2 ptr .abortNoCopyBack = some w3 ∧
      w3.hostHeap bufId = newBytes := by
  let p0 : ElemPin := {
    bufId := bufId, nativePtr := ptr, isCopy := false,
    released := false, buffer := w0.hostHeap bufId
  }
  let p1 : ElemPin := {
    bufId := bufId, nativePtr := ptr, isCopy := false,
    released := false, buffer := newBytes
  }
  let p2 : ElemPin := {
    bufId := bufId, nativePtr := ptr, isCopy := false,
    released := true, buffer := newBytes
  }
  let heap1 := updateHostHeap w0.hostHeap bufId newBytes
  let w1 : PinWorld := { hostHeap := w0.hostHeap, pins := p0 :: w0.pins }
  let w2 : PinWorld := { hostHeap := heap1, pins := p1 :: w0.pins }
  let w3 : PinWorld := { hostHeap := heap1, pins := p2 :: w0.pins }
  refine ⟨w1, w2, w3, ?_, ?_, ?_, ?_⟩
  · dsimp only [acquirePin, w1, p0]
    rw [hNonZero]
    dsimp only
    rw [hFresh]
  · dsimp only [writePin, w1, w2]
    rw [hNonZero]
    dsimp only
    rw [lookupPin_cons_self p0 w0.pins]
    dsimp only [p0]
    rw [hLen]
    dsimp only
    rw [updatePin_cons_self p0 p1 w0.pins]
  · dsimp only [releasePin, w2, w3]
    rw [hNonZero]
    dsimp only
    rw [lookupPin_cons_self p1 w0.pins]
    dsimp only [p1]
    rw [updatePin_cons_self p1 p2 w0.pins]
  · dsimp only [w3, heap1, updateHostHeap]
    rw [nat_beq_refl bufId]

/-- When `isCopy = true`, writing `newBytes` mutates only the native copy and
leaves `hostHeap bufId` equal to the pre-write host buffer until committed. -/
theorem copy_write_not_visible_before_commit (w0 : PinWorld)
    (bufId ptr : Nat) (newBytes : List UInt8)
    (hNonZero : Nat.beq ptr 0 = false)
    (hFresh : lookupPin w0.pins ptr = none)
    (hLen : Nat.beq newBytes.length (w0.hostHeap bufId).length = true) :
    ∃ w1 w2,
      acquirePin w0 bufId ptr true = some w1 ∧
      writePin w1 ptr newBytes = some w2 ∧
      w2.hostHeap bufId = w0.hostHeap bufId := by
  let p0 : ElemPin := {
    bufId := bufId, nativePtr := ptr, isCopy := true,
    released := false, buffer := w0.hostHeap bufId
  }
  let p1 : ElemPin := {
    bufId := bufId, nativePtr := ptr, isCopy := true,
    released := false, buffer := newBytes
  }
  let w1 : PinWorld := { hostHeap := w0.hostHeap, pins := p0 :: w0.pins }
  let w2 : PinWorld := { hostHeap := w0.hostHeap, pins := p1 :: w0.pins }
  refine ⟨w1, w2, ?_, ?_, rfl⟩
  · dsimp only [acquirePin, w1, p0]
    rw [hNonZero]
    dsimp only
    rw [hFresh]
  · dsimp only [writePin, w1, w2]
    rw [hNonZero]
    dsimp only
    rw [lookupPin_cons_self p0 w0.pins]
    dsimp only [p0]
    rw [hLen]
    dsimp only
    rw [updatePin_cons_self p0 p1 w0.pins]

/-- `copyBackAndFree` (mode `0`) satisfies `DemonicPinSafe`: for BOTH
`isCopy = false` and `isCopy = true`, acquiring a fresh non-null pin, writing
`newBytes` of the exact pinned buffer length, and releasing with
`.copyBackAndFree` updates `hostHeap bufId = newBytes` and releases all pins
(provided `w0.pins` had no leaked pins). -/
theorem copyBackAndFree_commits_and_releases_both_modes (w0 : PinWorld)
    (hClean : allPinsReleased w0.pins = true)
    (bufId ptr : Nat) (newBytes : List UInt8)
    (hNonZero : Nat.beq ptr 0 = false)
    (hFresh : lookupPin w0.pins ptr = none)
    (hLen : Nat.beq newBytes.length (w0.hostHeap bufId).length = true) :
    DemonicPinSafe
      (fun isCopy =>
        match acquirePin w0 bufId ptr isCopy with
        | none => none
        | some w1 =>
          match writePin w1 ptr newBytes with
          | none => none
          | some w2 => releasePin w2 ptr .copyBackAndFree)
      (fun w3 =>
        w3.hostHeap bufId = newBytes ∧ allPinsReleased w3.pins = true) := by
  intro isCopy
  let p0 : ElemPin := {
    bufId := bufId, nativePtr := ptr, isCopy := isCopy,
    released := false, buffer := w0.hostHeap bufId
  }
  let p1 : ElemPin := {
    bufId := bufId, nativePtr := ptr, isCopy := isCopy,
    released := false, buffer := newBytes
  }
  let p2 : ElemPin := {
    bufId := bufId, nativePtr := ptr, isCopy := isCopy,
    released := true, buffer := newBytes
  }
  let heap1 := updateHostHeap w0.hostHeap bufId newBytes
  let w3 : PinWorld := { hostHeap := heap1, pins := p2 :: w0.pins }
  refine ⟨w3, ?_, ?_, ?_⟩
  · cases isCopy with
    | false =>
      dsimp only [acquirePin]
      rw [hNonZero]
      dsimp only
      rw [hFresh]
      dsimp only [writePin]
      rw [hNonZero]
      dsimp only
      rw [lookupPin_cons_self p0 w0.pins]
      dsimp only [p0]
      rw [hLen]
      dsimp only
      rw [updatePin_cons_self p0 p1 w0.pins]
      dsimp only [releasePin]
      rw [hNonZero]
      dsimp only
      rw [lookupPin_cons_self p1 w0.pins]
      dsimp only [p1]
      rw [updatePin_cons_self p1 p2 w0.pins]
    | true =>
      dsimp only [acquirePin]
      rw [hNonZero]
      dsimp only
      rw [hFresh]
      dsimp only [writePin]
      rw [hNonZero]
      dsimp only
      rw [lookupPin_cons_self p0 w0.pins]
      dsimp only [p0]
      rw [hLen]
      dsimp only
      rw [updatePin_cons_self p0 p1 w0.pins]
      dsimp only [releasePin]
      rw [hNonZero]
      dsimp only
      rw [lookupPin_cons_self p1 w0.pins]
      dsimp only [p1]
      rw [updatePin_cons_self p1 p2 w0.pins]
  · dsimp only [w3, heap1, updateHostHeap]
    rw [nat_beq_refl bufId]
  · change (true && allPinsReleased w0.pins) = true
    exact hClean

/-- Releasing an already-released pin under any releasing first mode
(`mode1 ≠ .commitKeep`, covering both `.copyBackAndFree` and `.abortNoCopyBack`)
always fails closed (`none`) on any subsequent `releasePin`. -/
theorem double_release_fails_closed {w w' : PinWorld} {ptr : Nat}
    {mode1 mode2 : ReleaseMode}
    (hReleases : mode1 ≠ .commitKeep)
    (hRel1 : releasePin w ptr mode1 = some w') :
    releasePin w' ptr mode2 = none := by
  dsimp only [releasePin] at hRel1
  cases hZ : Nat.beq ptr 0 with
  | true =>
    rw [hZ] at hRel1
    cases hRel1
  | false =>
    rw [hZ] at hRel1
    dsimp only at hRel1
    cases hLook : lookupPin w.pins ptr with
    | none =>
      rw [hLook] at hRel1
      cases hRel1
    | some p =>
      rw [hLook] at hRel1
      dsimp only at hRel1
      cases hR : p.released with
      | true =>
        rw [hR] at hRel1
        cases hRel1
      | false =>
        rw [hR] at hRel1
        dsimp only at hRel1
        have hPtr : p.nativePtr = ptr := lookupPin_ptr_eq hLook
        have hSame :
            ({ bufId := p.bufId, nativePtr := p.nativePtr, isCopy := p.isCopy,
               released := true, buffer := p.buffer } : ElemPin).nativePtr = ptr :=
          hPtr
        cases mode1 with
        | copyBackAndFree =>
          injection hRel1 with hEq
          rw [← hEq]
          dsimp only [releasePin]
          rw [hZ]
          dsimp only
          rw [lookupPin_updatePin_self hSame hLook]
        | commitKeep =>
          exact False.elim (hReleases rfl)
        | abortNoCopyBack =>
          injection hRel1 with hEq
          rw [← hEq]
          dsimp only [releasePin]
          rw [hZ]
          dsimp only
          rw [lookupPin_updatePin_self hSame hLook]

/-! ## 2. Spec-Legal Nested Critical-Section Confinement -/

/-- Critical-section operations (`Get*Critical`/`Release*Critical`, arbitrary
non-critical host calls, and returning across the native boundary). -/
inductive CritOp where
  | enterCritical (objId nativePtr : Nat)
  | exitCritical  (objId nativePtr : Nat)
  | otherHostCall
  | returnToHost

/-- Active stack of nested `(objId, nativePtr)` critical pins. -/
abbrev CritStack := List (Nat × Nat)

@[expose] def removeCritPinAux (objId nativePtr : Nat) (stack : CritStack) :
    CritStack × Option CritStack :=
  List.foldr
    (fun (entry : Nat × Nat) (acc : CritStack × Option CritStack) =>
      let removed :=
        match Nat.beq entry.1 objId && Nat.beq entry.2 nativePtr with
        | true => some acc.1
        | false =>
          match acc.2 with
          | some rest => some (entry :: rest)
          | none => none
      (entry :: acc.1, removed))
    ([], none) stack

/-- Remove the first (topmost) matching `(objId, nativePtr)` entry from `stack`
(`List.foldr` paramorphism, `0` `._unsafe_rec`), returning `none` if absent. -/
@[expose] def removeCritPin (objId nativePtr : Nat) (stack : CritStack) :
    Option CritStack :=
  (removeCritPinAux objId nativePtr stack).2

/-- Step the critical-section confinement discipline. Nested
`enterCritical`/`exitCritical` pairs with non-null `nativePtr ≠ 0` are
permitted when `critDepth > 0`; null pointers (`nativePtr = 0`), every
non-critical host call, and returning to the host while `critDepth > 0` fail
closed (`none`). -/
@[expose] def stepCritOp (stack : CritStack) (op : CritOp) :
    Option CritStack :=
  match op with
  | .enterCritical objId ptr =>
    match Nat.beq ptr 0 with
    | true => none
    | false => some ((objId, ptr) :: stack)
  | .exitCritical objId ptr =>
    match Nat.beq ptr 0 with
    | true => none
    | false => removeCritPin objId ptr stack
  | .otherHostCall =>
    match stack with
    | [] => some []
    | _ :: _ => none
  | .returnToHost =>
    match stack with
    | [] => some []
    | _ :: _ => none

/-- Entering a critical section with a null pointer (`nativePtr = 0`) fails
closed (`none`). -/
theorem enterCritical_zero_fails_closed (stack : CritStack) (objId : Nat) :
    stepCritOp stack (.enterCritical objId 0) = none :=
  rfl

/-- Exiting a critical section with a null pointer (`nativePtr = 0`) fails
closed (`none`). -/
theorem exitCritical_zero_fails_closed (stack : CritStack) (objId : Nat) :
    stepCritOp stack (.exitCritical objId 0) = none :=
  rfl

/-- Any non-critical host call fails closed (`none`) whenever `critDepth > 0`.
-/
theorem otherHostCall_blocked_in_critical (entry : Nat × Nat)
    (rest : CritStack) :
    stepCritOp (entry :: rest) .otherHostCall = none :=
  rfl

/-- Returning to the host fails closed (`none`) whenever `critDepth > 0`. -/
theorem returnToHost_blocked_in_critical (entry : Nat × Nat)
    (rest : CritStack) :
    stepCritOp (entry :: rest) .returnToHost = none :=
  rfl

/-- Exiting a critical section on an empty stack fails closed (`none`). -/
theorem exitCritical_empty_fails_closed (objId ptr : Nat) :
    stepCritOp [] (.exitCritical objId ptr) = none := by
  dsimp only [stepCritOp]
  cases Nat.beq ptr 0 <;> rfl

private theorem removeCritPin_none_of_not_mem (objId nativePtr : Nat) :
    ∀ (stack : CritStack),
      (∀ p, p ∈ stack → ¬ (p.1 = objId ∧ p.2 = nativePtr)) →
      removeCritPin objId nativePtr stack = none
  | [], _ => rfl
  | entry :: rest, hNo => by
    have hRest : removeCritPin objId nativePtr rest = none :=
      removeCritPin_none_of_not_mem objId nativePtr rest
        (fun p hMem => hNo p (List.Mem.tail _ hMem))
    have hHead :
        (Nat.beq entry.1 objId && Nat.beq entry.2 nativePtr) = false := by
      cases h1 : Nat.beq entry.1 objId with
      | false => rfl
      | true =>
        cases h2 : Nat.beq entry.2 nativePtr with
        | false => rfl
        | true =>
          exact False.elim
            (hNo entry (List.Mem.head _)
              ⟨(nat_beq_iff entry.1 objId).mp h1,
               (nat_beq_iff entry.2 nativePtr).mp h2⟩)
    change (match Nat.beq entry.1 objId && Nat.beq entry.2 nativePtr with
      | true => some (removeCritPinAux objId nativePtr rest).1
      | false =>
        match (removeCritPinAux objId nativePtr rest).2 with
        | some r => some (entry :: r)
        | none => none) = none
    rw [hHead]
    dsimp only
    change (match removeCritPin objId nativePtr rest with
      | some r => some (entry :: r)
      | none => none) = none
    rw [hRest]

/-- Exiting a critical section on any stack (empty or non-empty) lacking a
matching `(objId, ptr)` entry fails closed (`none`). -/
theorem exitCritical_unmatched_fails_closed (stack : CritStack)
    (objId ptr : Nat)
    (hNo : ∀ p, p ∈ stack → ¬ (p.1 = objId ∧ p.2 = ptr)) :
    stepCritOp stack (.exitCritical objId ptr) = none := by
  dsimp only [stepCritOp]
  cases Nat.beq ptr 0 with
  | true => rfl
  | false => exact removeCritPin_none_of_not_mem objId ptr stack hNo

/-- `removeCritPin` removes strictly the topmost matching entry, preserving any
deeper duplicate `(objId, nativePtr)` entry and intermediate frames. -/
theorem removeCritPin_removes_topmost (o1 p1 o2 p2 : Nat) :
    removeCritPin o1 p1 [(o1, p1), (o2, p2), (o1, p1)] =
      some [(o2, p2), (o1, p1)] := by
  dsimp only [removeCritPin, removeCritPinAux, List.foldr]
  rw [nat_beq_refl o1, nat_beq_refl p1]
  rfl

/-- Spec-legal nested critical sections
(`depth 0 -> 1 -> 2 -> 1 -> 0 -> return`) with non-null pointers succeed
cleanly. -/
theorem nested_critical_pair_permitted (o1 p1 o2 p2 : Nat)
    (hP1 : Nat.beq p1 0 = false) (hP2 : Nat.beq p2 0 = false) :
    ∃ s1 s2 s3 s4 s5,
      stepCritOp [] (.enterCritical o1 p1) = some s1 ∧
      stepCritOp s1 (.enterCritical o2 p2) = some s2 ∧
      stepCritOp s2 (.exitCritical o2 p2) = some s3 ∧
      stepCritOp s3 (.exitCritical o1 p1) = some s4 ∧
      stepCritOp s4 .returnToHost = some s5 ∧
      s5 = [] := by
  refine ⟨[(o1, p1)], [(o2, p2), (o1, p1)], [(o1, p1)], [], [], ?_, ?_,
    ?_, ?_, rfl, rfl⟩
  · dsimp only [stepCritOp]
    rw [hP1]
  · dsimp only [stepCritOp]
    rw [hP2]
  · dsimp only [stepCritOp]
    rw [hP2]
    dsimp only [removeCritPin, removeCritPinAux, List.foldr]
    rw [nat_beq_refl o2, nat_beq_refl p2]
    rfl
  · dsimp only [stepCritOp]
    rw [hP1]
    dsimp only [removeCritPin, removeCritPinAux, List.foldr]
    rw [nat_beq_refl o1, nat_beq_refl p1]
    rfl

end Anneal.Ffi.Pinning

end
