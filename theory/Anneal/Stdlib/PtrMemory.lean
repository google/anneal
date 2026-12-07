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
public import Anneal.Stdlib.Mem
public import Anneal.MirWp.LeBytesBridge

public section

namespace Anneal.Stdlib.PtrMemory

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.LeBytesBridge
open Anneal.Stdlib Anneal.Stdlib.Mem

/-!
# Zero-TCB Verified Raw-Pointer Memory Ops (`Anneal.Stdlib.PtrMemory`)

Pure specifications, byte-slice read-after-write laws, direct trusted
`CoreCallOp` bridges, and Profile v2 operational contracts for raw-pointer
alignment, unaligned reads/writes, and non-overlapping copies:

- `CoreCallOp.ptrIsAligned` (`<*const/*mut T>::is_aligned`)
- `CoreCallOp.ptrReadUnaligned` (`core::ptr::read_unaligned` /
  `<*const/*mut T>::read_unaligned`)
- `CoreCallOp.ptrWriteUnaligned` (`core::ptr::write_unaligned` /
  `<*mut T>::write_unaligned`)
- `CoreCallOp.ptrCopyNonoverlapping` (`core::ptr::copy_nonoverlapping` /
  `<*const/*mut T>::copy_to_nonoverlapping`)
- `CoreCallOp.ptrCopyFromNonoverlapping`
  (`<*mut T>::copy_from_nonoverlapping`, destination-first argument order)

Gap: operational MIR bodies use `anneal::stdlib_model::ptr_mem::*` identities
and monomorphic by-value wrappers backed directly by trusted `CoreCallOp`
contracts; `read_unaligned` and `copy_nonoverlapping` fail closed with
`.unsupported` whenever source bytes carry pointer provenance (`CTFE`
`OFFSET_IS_ADDR = false`).
-/

/-! ## Pure Specifications & Byte-Slice Algebraic Laws -/

/-- Pure byte-offset alignment check (`off % 2^alignLog2 == 0`). -/
@[expose] noncomputable def specAlignedTo (off alignLog2 : Nat) : Bool :=
  Nat.beq (Nat.mod off (Nat.pow 2 alignLog2)) 0

/-- Pure half-open range disjointness for `[sOff, sOff + totalBytes)` and
`[dOff, dOff + totalBytes)`. -/
@[expose] def specRangesDisjoint (sOff dOff totalBytes : Nat) : Bool :=
  Nat.ble (sOff + totalBytes) dOff || Nat.ble (dOff + totalBytes) sOff

/-- Byte-level slice overwrite `orig[off .. off + wrote.length] := wrote`. -/
@[expose] def specWriteSlice (orig wrote : List AllocByte) (off : Nat) :
    List AllocByte :=
  orig.take off ++ wrote ++ orig.drop (off + wrote.length)

/-- Allocation-record byte update via `specWriteSlice`. -/
@[expose] def specReplaceBytesAlloc (a : Allocation) (off : Nat)
    (wrote : List AllocByte) : Allocation :=
  { a with bytes := specWriteSlice a.bytes wrote off }

/-- Operational result contract for memory-updating raw-pointer helpers
returning `(retVal, cmOut)` caller memory cleanly. -/
@[expose] def PtrMemResultV2 (b : Body) (q : Query) (retVal : Val)
    (cmOut : CallerMemory) : Prop :=
  WellFormedV2 (stdlibProg b) q ∧
    BehaviorV2 (stdlibProg b) q (.returned ⟨retVal, cmOut⟩) ∧
    ¬ DivergesV2 (stdlibProg b) q

theorem specAlignedTo_zero_align (off : Nat) : specAlignedTo off 0 = true := by
  unfold specAlignedTo
  rw [show Nat.pow 2 0 = 1 from rfl,
    show Nat.mod off 1 = 0 from Nat.mod_one off]
  rfl

theorem specAlignedTo_zero_off (alignLog2 : Nat) :
    specAlignedTo 0 alignLog2 = true := by
  unfold specAlignedTo
  rw [show Nat.mod 0 (Nat.pow 2 alignLog2) = 0 from Nat.zero_mod _]
  rfl

theorem specRangesDisjoint_symm (sOff dOff totalBytes : Nat) :
    specRangesDisjoint sOff dOff totalBytes =
      specRangesDisjoint dOff sOff totalBytes := by
  unfold specRangesDisjoint
  cases Nat.ble (sOff + totalBytes) dOff <;>
    cases Nat.ble (dOff + totalBytes) sOff <;> rfl

theorem specRangesDisjoint_self_false {off totalBytes : Nat}
    (hPos : 0 < totalBytes) :
    specRangesDisjoint off off totalBytes = false := by
  unfold specRangesDisjoint
  have hFalse : Nat.ble (off + totalBytes) off = false := by
    cases hB : Nat.ble (off + totalBytes) off with
    | false => rfl
    | true =>
      have hLe : off + totalBytes ≤ off := Nat.le_of_ble_eq_true hB
      have hLt : off < off + totalBytes :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hPos off) (Nat.le_refl _)
      exact False.elim (Nat.not_le_of_gt hLt hLe)
  rw [hFalse]
  rfl

private theorem list_drop_take_prefix {α : Type} :
    ∀ (off : Nat) (xs tail : List α),
      off ≤ xs.length → (xs.take off ++ tail).drop off = tail
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => by cases h
  | n + 1, _ :: rest, tail, h =>
    list_drop_take_prefix n rest tail (Nat.le_of_succ_le_succ h)

private theorem list_take_append_exact {α : Type} :
    ∀ (xs tail : List α), (xs ++ tail).take xs.length = xs
  | [], _ => rfl
  | x :: rest, tail => congrArg (List.cons x) (list_take_append_exact rest tail)

private theorem list_take_len_of_le {α : Type} :
    ∀ (n : Nat) (xs : List α), n ≤ xs.length → (xs.take n).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => by cases h
  | n + 1, _ :: rest, h =>
    congrArg Nat.succ (list_take_len_of_le n rest (Nat.le_of_succ_le_succ h))

private theorem list_drop_len {α : Type} :
    ∀ (n : Nat) (xs : List α), (xs.drop n).length = xs.length - n
  | 0, xs => (Nat.sub_zero xs.length).symm
  | n + 1, [] => (Nat.zero_sub (n + 1)).symm
  | n + 1, _ :: rest => by
    change (rest.drop n).length = (rest.length + 1) - (n + 1)
    rw [list_drop_len n rest, Nat.succ_sub_succ_eq_sub]

/-- Reading back `wrote.length` bytes at `off` after `specWriteSlice` yields
`wrote` identically whenever `off + wrote.length ≤ orig.length`. -/
theorem specWriteSlice_readBack (orig wrote : List AllocByte) (off : Nat)
    (hBound : off + wrote.length ≤ orig.length) :
    ((specWriteSlice orig wrote off).drop off).take wrote.length = wrote := by
  have hOff : off ≤ orig.length :=
    Nat.le_trans (Nat.le_add_right off wrote.length) hBound
  unfold specWriteSlice
  rw [List.append_assoc, list_drop_take_prefix off orig _ hOff,
    list_take_append_exact]

/-- `specWriteSlice` preserves buffer length when in bounds. -/
theorem specWriteSlice_length (orig wrote : List AllocByte) (off : Nat)
    (hBound : off + wrote.length ≤ orig.length) :
    (specWriteSlice orig wrote off).length = orig.length := by
  have hOff : off ≤ orig.length :=
    Nat.le_trans (Nat.le_add_right off wrote.length) hBound
  unfold specWriteSlice
  rw [List.length_append, List.length_append,
    list_take_len_of_le off orig hOff, list_drop_len]
  exact Nat.add_sub_of_le hBound

/-! ## Private Proof Infrastructure -/

private theorem mutability_beq_refl :
    ∀ m : Mutability, Mutability.beq m m = true
  | .shared => rfl
  | .«mut» => rfl

private theorem isAligned_zero_align (a : Allocation) (off : Nat) :
    isAligned a off 0 = true := by
  unfold isAligned
  rw [show Nat.ble 0 a.alignLog2 = true from rfl,
    show Nat.pow 2 0 = 1 from rfl,
    show Nat.mod off 1 = 0 from Nat.mod_one off]
  rfl

private theorem anyByteHasProv_map_init_none :
    ∀ raw : List UInt8,
      anyByteHasProv (raw.map (fun b => AllocByte.init b none)) = false
  | [] => rfl
  | _ :: rest => anyByteHasProv_map_init_none rest

private theorem findAllocation_replace_same {a' : Allocation} {aid : AllocId} :
    ∀ {allocs : List Allocation} {a : Allocation},
      findAllocation aid allocs = some a →
      a'.allocId = aid →
      findAllocation aid (replaceAllocation a' allocs) = some a'
  | [], _, h, _ => by cases h
  | x :: rest, a, h, hId => by
    unfold findAllocation at h
    unfold replaceAllocation
    cases hEq : Nat.beq x.allocId aid with
    | true =>
      have hMatch : Nat.beq x.allocId a'.allocId = true := by
        rw [hId]; exact hEq
      rw [hMatch, ite_true_of rfl]
      unfold findAllocation
      rw [show Nat.beq a'.allocId aid = true from by rw [hId]; exact Nat.beq_refl _,
        ite_true_of rfl]
    | false =>
      have hNe : Nat.beq x.allocId a'.allocId = false := by
        rw [hId]; exact hEq
      rw [hEq, ite_false_of (fun hc => by cases hc)] at h
      rw [hNe, ite_false_of (fun hc => by cases hc)]
      unfold findAllocation
      rw [hEq, ite_false_of (fun hc => by cases hc)]
      exact findAllocation_replace_same h hId

private theorem findAllocation_replace_ne {a' : Allocation} {id : AllocId} :
    ∀ {allocs : List Allocation},
      a'.allocId ≠ id →
      findAllocation id (replaceAllocation a' allocs) =
        findAllocation id allocs
  | [], _ => rfl
  | x :: rest, hNe => by
    unfold replaceAllocation
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      rw [ite_true_of rfl]
      have hX : x.allocId = a'.allocId := Nat.eq_of_beq_eq_true hEq
      have hNeId : Nat.beq a'.allocId id = false := by
        cases hb : Nat.beq a'.allocId id with
        | false => rfl
        | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hb))
      have hNeX : Nat.beq x.allocId id = false := by rw [hX]; exact hNeId
      unfold findAllocation
      rw [hNeId, ite_false_of (fun hc => by cases hc),
        hNeX, ite_false_of (fun hc => by cases hc)]
    | false =>
      rw [ite_false_of (fun hc => by cases hc)]
      unfold findAllocation
      exact congrArg (if Nat.beq x.allocId id = true then some x else ·)
        (findAllocation_replace_ne hNe)

private theorem isSupportedV2PointeeTy_int (w : IntWidth) (s : Bool) :
    isSupportedV2PointeeTy (.int w s) = true := by
  cases w <;> cases s <;> rfl

private theorem isSupportedV2LocalTy_rawPtr_int (m : Mutability)
    (w : IntWidth) (s : Bool) :
    isSupportedV2LocalTy (.rawPtr m (.int w s)) = true := by
  cases w <;> cases s <;> rfl

private theorem layoutOfTyV2_int (w : IntWidth) (s : Bool) :
    layoutOfTyV2 (.int w s) = some (intLayout w) := by
  unfold layoutOfTyV2 layoutOfTy
  rfl

private theorem list_map_len {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (list_map_len f rest)

private theorem list_take_drop_length_eq {α : Type} (xs : List α)
    (off n : Nat) (hBound : off + n ≤ xs.length) :
    ((xs.drop off).take n).length = n := by
  exact list_take_len_of_le n (xs.drop off)
    (by rw [list_drop_len]; exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hBound))

private theorem allocIdsValid_elem_not_seen :
    ∀ {s : List AllocId} {l : List Allocation},
      allocIdsValid s l = true →
      ∀ y, y ∈ l → natNotElem y.allocId s = true
  | _, [], _, _, h => by cases h
  | s, z :: zs, hV, y, hy => by
    unfold allocIdsValid at hV
    have hHead := bool_and_left hV
    have hTailV := bool_and_right hV
    have hRest2 := bool_and_left hHead
    have hRest1 := bool_and_left hRest2
    have hNotZ : natNotElem z.allocId s = true := bool_and_right hRest1
    cases hy with
    | head _ => exact hNotZ
    | tail _ hIn =>
      have hSub := allocIdsValid_elem_not_seen hTailV y hIn
      exact (natNotElem_cons_ne hSub).2

private theorem allocIdsValid_tail_ne {s : List AllocId} {x : Allocation}
    {rest : List Allocation} (hV : allocIdsValid s (x :: rest) = true)
    {y : Allocation} (hy : y ∈ rest) :
    y.allocId ≠ x.allocId := by
  unfold allocIdsValid at hV
  have hTailV := bool_and_right hV
  have hSub := allocIdsValid_elem_not_seen hTailV y hy
  exact (natNotElem_cons_ne hSub).1

private theorem ptrMem_allocIdsValid_findSelf {cm : CallerMemory}
    (hCM : validCallerMemory cm = true) :
    ∀ a, a ∈ cm.allocations →
      findAllocation a.allocId cm.allocations = some a :=
  findAllocation_in_allocIdsValid [] cm.allocations []
    (fun _ h => by cases h) (fun _ h => by cases h) hCM

private theorem extractCallerAllocations_replace_suff {a' : Allocation}
    {aid : AllocId} {nid : Nat} {cm : CallerMemory}
    (hId : a'.allocId = aid)
    (hFind : ∃ a, findAllocation aid cm.allocations = some a)
    (hSelf : ∀ y, y ∈ cm.allocations →
      findAllocation y.allocId cm.allocations = some y) :
    ∀ {seen : List AllocId} {suff : List Allocation},
      allocIdsValid seen suff = true →
      (∀ y, y ∈ suff → y ∈ cm.allocations) →
      extractCallerAllocations
          { nextAllocId := nid
            allocations := replaceAllocation a' cm.allocations } suff =
        replaceAllocation a' suff
  | _, [], _, _ => rfl
  | seen, x :: rest, hV, hSub => by
    let ⟨a0, hA0⟩ := hFind
    unfold allocIdsValid at hV
    have hTailV := bool_and_right hV
    have hSubRest : ∀ y, y ∈ rest → y ∈ cm.allocations :=
      fun y hy => hSub y (.tail _ hy)
    have hTailEq : extractCallerAllocations
        { nextAllocId := nid
          allocations := replaceAllocation a' cm.allocations } rest =
        replaceAllocation a' rest :=
      extractCallerAllocations_replace_suff hId ⟨a0, hA0⟩ hSelf hTailV hSubRest
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      have hXAid : x.allocId = aid := (Nat.eq_of_beq_eq_true hEq).trans hId
      have hFindX :
          findAllocation x.allocId (replaceAllocation a' cm.allocations) =
            some a' :=
        hXAid ▸ findAllocation_replace_same hA0 hId
      have hTailUnchanged : extractCallerAllocations
          { nextAllocId := nid
            allocations := replaceAllocation a' cm.allocations } rest = rest := by
        apply extractCallerAllocations_of_found
        intro y hy
        have hYNeX : y.allocId ≠ x.allocId :=
          allocIdsValid_tail_ne (s := seen)
            (by unfold allocIdsValid; exact hV) hy
        have hNeA' : a'.allocId ≠ y.allocId :=
          fun h => hYNeX (by rw [← h, hId, ← hXAid])
        rw [findAllocation_replace_ne hNeA']
        exact hSelf y (hSubRest y hy)
      unfold extractCallerAllocations
      dsimp only
      rw [hFindX, replaceAllocation_cons_eq hEq, hTailUnchanged]
      rfl
    | false =>
      have hNeA' : a'.allocId ≠ x.allocId :=
        fun h => by rw [h, Nat.beq_refl] at hEq; cases hEq
      have hFindX :
          findAllocation x.allocId (replaceAllocation a' cm.allocations) =
            some x := by
        rw [findAllocation_replace_ne hNeA']
        exact hSelf x (hSub x (.head _))
      unfold extractCallerAllocations
      dsimp only
      rw [hFindX, replaceAllocation_cons_ne hEq, hTailEq]
      rfl

private theorem extractReturnMemoryV2_replaceAllocation {a' : Allocation}
    {aid : AllocId} {nid : Nat} {cm : CallerMemory} {locals : List LocalSlot}
    (hId : a'.allocId = aid)
    (hFind : ∃ a, findAllocation aid cm.allocations = some a)
    (hCM : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm
        { nextAllocId := nid, allocations := replaceAllocation a' cm.allocations }
        locals =
      ⟨replaceAllocation a' cm.allocations⟩ := by
  have hSubIds : ∀ x, x ∈ replaceAllocation a' cm.allocations →
      x.allocId ∈ allocIdsOf cm.allocations :=
    mem_replaceAllocation_ids (fun _ hx => mem_allocIdsOf hx)
  rw [extractReturnMemoryV2_of_sub locals hSubIds]
  unfold extractCallerMemory
  exact congrArg CallerMemory.mk
    (extractCallerAllocations_replace_suff hId hFind
      (ptrMem_allocIdsValid_findSelf hCM) hCM (fun _ h => h))

/-! ## Direct Trusted `CoreCallOp` Bridges -/

/-- `CoreCallOp.ptrIsAligned` succeeds unconditionally with `true` for any
type with 1-byte alignment (`lay.alignLog2 = 0`, such as `u8`, `i8`, `bool`,
and `()`), including provenance-bearing pointers in unaligned buffers. -/
theorem coreCall_ptrIsAligned_alignZero_ok {m : MemoryState}
    {reqMut : Mutability} {pointee : MirTy} {p : PtrVal} {lay : LayoutData}
    (hSized : isUnsizedTy pointee = false)
    (hPt : isSupportedV2PointeeTy pointee = true)
    (hWidth : IntWidth.beq p.width .isize = true)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hAlign0 : lay.alignLog2 = 0) :
    execCoreCallOp m (.ptrIsAligned reqMut pointee)
        [(.rawPtr reqMut pointee, .ptr p)] .bool =
      .ok (.bool true) := by
  unfold execCoreCallOp
  dsimp only
  have hGuard : (!Mutability.beq reqMut reqMut || !MirTy.beq pointee pointee ||
      !MirTy.beq .bool .bool || isUnsizedTy pointee ||
      !isSupportedV2PointeeTy pointee || !IntWidth.beq p.width .isize) =
      false := by
    rw [mutability_beq_refl reqMut, mirTy_beq_refl pointee, hSized, hPt, hWidth]
    rfl
  rw [hGuard, ite_false_of (fun hc => by cases hc), hLay]
  dsimp only
  rw [hAlign0]
  rfl

/-- `CoreCallOp.ptrIsAligned` for a provenance-bearing pointer into an
allocation with sufficient alignment (`lay.alignLog2 ≤ a.alignLog2`) returns
`specAlignedTo p.offsetBytes.toNat lay.alignLog2`. -/
theorem coreCall_ptrIsAligned_prov_ok {m : MemoryState} {reqMut : Mutability}
    {pointee : MirTy} {p : PtrVal} {aid : AllocId} {a : Allocation}
    {lay : LayoutData}
    (hSized : isUnsizedTy pointee = false)
    (hPt : isSupportedV2PointeeTy pointee = true)
    (hWidth : IntWidth.beq p.width .isize = true)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hAl : lay.alignLog2 ≤ a.alignLog2) :
    execCoreCallOp m (.ptrIsAligned reqMut pointee)
        [(.rawPtr reqMut pointee, .ptr p)] .bool =
      .ok (.bool (specAlignedTo p.offsetBytes.toNat lay.alignLog2)) := by
  unfold execCoreCallOp
  dsimp only
  have hGuard : (!Mutability.beq reqMut reqMut || !MirTy.beq pointee pointee ||
      !MirTy.beq .bool .bool || isUnsizedTy pointee ||
      !isSupportedV2PointeeTy pointee || !IntWidth.beq p.width .isize) =
      false := by
    rw [mutability_beq_refl reqMut, mirTy_beq_refl pointee, hSized, hPt, hWidth]
    rfl
  rw [hGuard, ite_false_of (fun hc => by cases hc), hLay]
  dsimp only
  cases hZero : Nat.beq lay.alignLog2 0 with
  | true =>
    rw [Nat.eq_of_beq_eq_true hZero, specAlignedTo_zero_align]
    rfl
  | false =>
    rw [hAid]
    dsimp only
    rw [hFind]
    dsimp only
    have hBle : Nat.ble lay.alignLog2 a.alignLog2 = true :=
      Nat.ble_eq_true_of_le hAl
    have hNotBle : (!Nat.ble lay.alignLog2 a.alignLog2) = false := by
      rw [hBle]; rfl
    rw [hNotBle]
    rfl

/-- `CoreCallOp.ptrIsAligned` fails closed with `.error .unsupported` when
checking alignment > 1 on a provenance pointer into an allocation with smaller
alignment bound `a.alignLog2 < lay.alignLog2`. -/
theorem coreCall_ptrIsAligned_insufficientAlign_err {m : MemoryState}
    {reqMut : Mutability} {pointee : MirTy} {p : PtrVal} {aid : AllocId}
    {a : Allocation} {lay : LayoutData}
    (hSized : isUnsizedTy pointee = false)
    (hPt : isSupportedV2PointeeTy pointee = true)
    (hWidth : IntWidth.beq p.width .isize = true)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hAlPos : 0 < lay.alignLog2)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hInsuff : a.alignLog2 < lay.alignLog2) :
    execCoreCallOp m (.ptrIsAligned reqMut pointee)
        [(.rawPtr reqMut pointee, .ptr p)] .bool =
      .error .unsupported := by
  unfold execCoreCallOp
  dsimp only
  have hGuard : (!Mutability.beq reqMut reqMut || !MirTy.beq pointee pointee ||
      !MirTy.beq .bool .bool || isUnsizedTy pointee ||
      !isSupportedV2PointeeTy pointee || !IntWidth.beq p.width .isize) =
      false := by
    rw [mutability_beq_refl reqMut, mirTy_beq_refl pointee, hSized, hPt, hWidth]
    rfl
  have hNz : Nat.beq lay.alignLog2 0 = false := by
    cases hB : Nat.beq lay.alignLog2 0 with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true hB] at hAlPos; cases hAlPos
  have hBleF : Nat.ble lay.alignLog2 a.alignLog2 = false := by
    cases hB : Nat.ble lay.alignLog2 a.alignLog2 with
    | false => rfl
    | true =>
      exact False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hB) hInsuff)
  have hNotBle : (!Nat.ble lay.alignLog2 a.alignLog2) = true := by
    rw [hBleF]; rfl
  rw [hGuard, ite_false_of (fun hc => by cases hc), hLay]
  dsimp only
  rw [hNz, hAid]
  dsimp only
  rw [hFind]
  dsimp only
  rw [hNotBle]
  rfl

/-- `CoreCallOp.ptrReadUnaligned` reads any initialized, provenance-free integer
value from arbitrary byte offset `p.offsetBytes.toNat` of a live allocation `a`,
requiring no alignment (`alignLog2 = 0`). -/
theorem coreCall_ptrReadUnaligned_int_ok {m : MemoryState} {reqMut : Mutability}
    {w : IntWidth} {s : Bool} {p : PtrVal} {aid : AllocId} {a : Allocation}
    {raw : List UInt8}
    (hWidth : IntWidth.beq p.width .isize = true)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hBound : p.offsetBytes.toNat + w.byteSize ≤ a.bytes.length)
    (hInit : initBytes? ((a.bytes.drop p.offsetBytes.toNat).take w.byteSize) =
      some raw)
    (hNoProv : anyByteHasProv
      ((a.bytes.drop p.offsetBytes.toNat).take w.byteSize) = false) :
    execCoreCallOp m (.ptrReadUnaligned reqMut (.int w s))
        [(.rawPtr reqMut (.int w s), .ptr p)] (.int w s) =
      .ok (.scalar ⟨w, s, BitVec.ofNat 128
        (decodeUInt profileV2TargetEndian raw)⟩) := by
  have hTyEq := mirTy_int_beq_refl w s
  have hPt := isSupportedV2PointeeTy_int w s
  have hGuard : (!Mutability.beq reqMut reqMut ||
      !MirTy.beq (.int w s) (.int w s) || !MirTy.beq (.int w s) (.int w s) ||
      isUnsizedTy (.int w s) || !isSupportedV2PointeeTy (.int w s) ||
      !IntWidth.beq p.width .isize) = false := by
    rw [mutability_beq_refl reqMut, hTyEq, hPt, hWidth]
    rfl
  have hLay : layoutOfTyV2 (.int w s) = some (intLayout w) := layoutOfTyV2_int w s
  have hSzNz : Nat.beq (intLayout w).size 0 = false := by cases w <;> rfl
  have hSzEq : (intLayout w).size = w.byteSize := by cases w <;> rfl
  have hInB : isInBounds a p.offsetBytes.toNat w.byteSize = true :=
    Nat.ble_eq_true_of_le hBound
  have hRead : readBytes m ⟨aid, p.offsetBytes.toNat⟩ w.byteSize 0 =
      .ok ((a.bytes.drop p.offsetBytes.toNat).take w.byteSize) := by
    unfold readBytes
    rw [hFind]
    dsimp only
    have hNz : Nat.beq w.byteSize 0 = false := by cases w <;> rfl
    have hBad : (!a.live || !isInBounds a p.offsetBytes.toNat w.byteSize ||
        !isAligned a p.offsetBytes.toNat 0) = false := by
      rw [hLive, hInB, isAligned_zero_align]
      rfl
    rw [hNz, ite_false_of (fun hc => by cases hc), hBad]
    rfl
  have hSliceLen :
      ((a.bytes.drop p.offsetBytes.toNat).take w.byteSize).length = w.byteSize :=
    list_take_drop_length_eq a.bytes p.offsetBytes.toNat w.byteSize hBound
  have hDecV2 : decodeValV2 profileV2TargetEndian (.int w s)
      ((a.bytes.drop p.offsetBytes.toNat).take w.byteSize) =
      .ok (some (.scalar ⟨w, s, BitVec.ofNat 128
        (decodeUInt profileV2TargetEndian raw)⟩)) := by
    change decodeVal profileV2TargetEndian (.int w s)
      ((a.bytes.drop p.offsetBytes.toNat).take w.byteSize) = _
    exact (decodeVal_int_of_initBytes? profileV2TargetEndian w s hSliceLen hInit).1
  unfold execCoreCallOp
  dsimp only
  rw [hGuard, ite_false_of (fun hc => by cases hc), hLay]
  dsimp only
  rw [hAid]
  dsimp only
  rw [hSzNz, ite_false_of (fun hc => by cases hc), hSzEq, hRead]
  dsimp only
  rw [hNoProv, ite_false_of (fun hc => by cases hc), hDecV2]

/-- `CoreCallOp.ptrReadUnaligned` faults with `.error .undefined` on a null
pointer for any sized supported type. -/
theorem coreCall_ptrReadUnaligned_null_err {m : MemoryState}
    {reqMut : Mutability} {ty : MirTy} {lay : LayoutData}
    (hSized : isUnsizedTy ty = false)
    (hPt : isSupportedV2PointeeTy ty = true)
    (hLay : layoutOfTyV2 ty = some lay) :
    execCoreCallOp m (.ptrReadUnaligned reqMut ty)
        [(.rawPtr reqMut ty, .ptr ⟨none, 0, .isize⟩)] ty =
      .error .undefined := by
  unfold execCoreCallOp
  dsimp only
  have hGuard : (!Mutability.beq reqMut reqMut || !MirTy.beq ty ty ||
      !MirTy.beq ty ty || isUnsizedTy ty || !isSupportedV2PointeeTy ty ||
      !IntWidth.beq .isize .isize) = false := by
    rw [mutability_beq_refl reqMut, mirTy_beq_refl ty, hSized, hPt]
    rfl
  rw [hGuard, ite_false_of (fun hc => by cases hc), hLay]
  dsimp only
  cases Nat.beq lay.size 0 <;> rfl

/-- `CoreCallOp.ptrReadUnaligned` fails closed with `.error .unsupported`
whenever any read byte carries pointer provenance (`CTFE`
`OFFSET_IS_ADDR = false`). -/
theorem coreCall_ptrReadUnaligned_prov_err {m : MemoryState}
    {reqMut : Mutability} {w : IntWidth} {s : Bool} {p : PtrVal} {aid : AllocId}
    {a : Allocation}
    (hWidth : IntWidth.beq p.width .isize = true)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hBound : p.offsetBytes.toNat + w.byteSize ≤ a.bytes.length)
    (hProv : anyByteHasProv
      ((a.bytes.drop p.offsetBytes.toNat).take w.byteSize) = true) :
    execCoreCallOp m (.ptrReadUnaligned reqMut (.int w s))
        [(.rawPtr reqMut (.int w s), .ptr p)] (.int w s) =
      .error .unsupported := by
  have hTyEq := mirTy_int_beq_refl w s
  have hPt := isSupportedV2PointeeTy_int w s
  have hGuard : (!Mutability.beq reqMut reqMut ||
      !MirTy.beq (.int w s) (.int w s) || !MirTy.beq (.int w s) (.int w s) ||
      isUnsizedTy (.int w s) || !isSupportedV2PointeeTy (.int w s) ||
      !IntWidth.beq p.width .isize) = false := by
    rw [mutability_beq_refl reqMut, hTyEq, hPt, hWidth]
    rfl
  have hLay : layoutOfTyV2 (.int w s) = some (intLayout w) := layoutOfTyV2_int w s
  have hSzNz : Nat.beq (intLayout w).size 0 = false := by cases w <;> rfl
  have hSzEq : (intLayout w).size = w.byteSize := by cases w <;> rfl
  have hInB : isInBounds a p.offsetBytes.toNat w.byteSize = true :=
    Nat.ble_eq_true_of_le hBound
  have hRead : readBytes m ⟨aid, p.offsetBytes.toNat⟩ w.byteSize 0 =
      .ok ((a.bytes.drop p.offsetBytes.toNat).take w.byteSize) := by
    unfold readBytes
    rw [hFind]
    dsimp only
    have hNz : Nat.beq w.byteSize 0 = false := by cases w <;> rfl
    have hBad : (!a.live || !isInBounds a p.offsetBytes.toNat w.byteSize ||
        !isAligned a p.offsetBytes.toNat 0) = false := by
      rw [hLive, hInB, isAligned_zero_align]
      rfl
    rw [hNz, ite_false_of (fun hc => by cases hc), hBad]
    rfl
  unfold execCoreCallOp
  dsimp only
  rw [hGuard, ite_false_of (fun hc => by cases hc), hLay]
  dsimp only
  rw [hAid]
  dsimp only
  rw [hSzNz, ite_false_of (fun hc => by cases hc), hSzEq, hRead]
  dsimp only
  rw [hProv]
  rfl

private theorem encodeValV2_int_raw {w : IntWidth} {s : Bool} {sv : ScalarVal}
    (hChk : checkValV2 (.scalar sv) (.int w s) = true) :
    encodeValV2 profileV2TargetEndian (.int w s) (.scalar sv) =
      .ok ((encodeUInt profileV2TargetEndian w.byteSize sv.bits.toNat).map
        (fun b => AllocByte.init b none)) := by
  change (if !checkValV2 (.scalar sv) (.int w s) then
      Except.error FaultKind.unsupported
    else encodeVal profileV2TargetEndian (.int w s) (.scalar sv)) = _
  rw [hChk, show (!true) = false from rfl, ite_false_of (fun hc => by cases hc)]
  change (if !checkVal (.scalar sv) (.int w s) then
      Except.error FaultKind.unsupported
    else Except.ok ((encodeUInt profileV2TargetEndian w.byteSize
      sv.bits.toNat).map (fun b => AllocByte.init b none))) = _
  rw [show checkVal (.scalar sv) (.int w s) = true from hChk,
    show (!true) = false from rfl, ite_false_of (fun hc => by cases hc)]

/-- `CoreCallOp.ptrWriteUnaligned` encodes `sv` in target byte order and writes
it to arbitrary byte offset `p.offsetBytes.toNat` of a live mutable allocation
`aid`, updating `a` via `specReplaceBytesAlloc` and preserving `nextAllocId`.
-/
theorem coreCall_ptrWriteUnaligned_int_ok {m : MemoryState} {w : IntWidth}
    {s : Bool} {p : PtrVal} {aid : AllocId} {a : Allocation} {sv : ScalarVal}
    (hWidth : IntWidth.beq p.width .isize = true)
    (hChk : checkValV2 (.scalar sv) (.int w s) = true)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hMut : a.mutability = .mut)
    (hBound : p.offsetBytes.toNat + w.byteSize ≤ a.bytes.length) :
    let bs := (encodeUInt profileV2TargetEndian w.byteSize sv.bits.toNat).map
      (fun b => AllocByte.init b none)
    let a' := specReplaceBytesAlloc a p.offsetBytes.toNat bs
    execCoreContractOpInfallible m (.ptrWriteUnaligned (.int w s))
        [(.rawPtr .mut (.int w s), .ptr p), (.int w s, .scalar sv)] .unit =
      .ok (.unit, { m with allocations := replaceAllocation a' m.allocations }) := by
  dsimp only
  let bs := (encodeUInt profileV2TargetEndian w.byteSize sv.bits.toNat).map
    (fun b => AllocByte.init b none)
  let a' := specReplaceBytesAlloc a p.offsetBytes.toNat bs
  have hTyEq := mirTy_int_beq_refl w s
  have hPt := isSupportedV2PointeeTy_int w s
  have hGuard : (!Mutability.beq .mut .mut ||
      !MirTy.beq (.int w s) (.int w s) || !MirTy.beq (.int w s) (.int w s) ||
      !MirTy.beq .unit .unit || isUnsizedTy (.int w s) ||
      !isSupportedV2PointeeTy (.int w s) ||
      !IntWidth.beq p.width .isize || !checkValV2 (.scalar sv) (.int w s)) =
      false := by
    rw [hTyEq, hPt, hWidth, hChk]
    rfl
  have hLay : layoutOfTyV2 (.int w s) = some (intLayout w) := layoutOfTyV2_int w s
  have hEnc := encodeValV2_int_raw hChk
  have hBsLen : bs.length = w.byteSize := by
    dsimp only [bs]
    rw [list_map_len, encodeUInt_length]
  have hSzNz : Nat.beq (intLayout w).size 0 = false := by cases w <;> rfl
  have hBsNz : Nat.beq bs.length 0 = false := by
    rw [hBsLen]; cases w <;> rfl
  have hInB : isInBounds a p.offsetBytes.toNat bs.length = true := by
    rw [hBsLen]; exact Nat.ble_eq_true_of_le hBound
  have hWr : writeBytes m ⟨aid, p.offsetBytes.toNat⟩ 0 bs =
      .ok { m with allocations := replaceAllocation a' m.allocations } := by
    unfold writeBytes
    rw [hFind]
    dsimp only
    have hBad : (!a.live || !isInBounds a p.offsetBytes.toNat bs.length ||
        !isAligned a p.offsetBytes.toNat 0) = false := by
      rw [hLive, hInB, isAligned_zero_align]
      rfl
    rw [hBsNz, ite_false_of (fun hc => by cases hc),
      hBad, ite_false_of (fun hc => by cases hc)]
    dsimp only [a', specReplaceBytesAlloc, specWriteSlice]
    rw [hMut]
  unfold execCoreContractOpInfallible
  dsimp only
  rw [hGuard, ite_false_of (fun hc => by cases hc), hLay]
  dsimp only
  rw [hEnc]
  dsimp only
  rw [hAid]
  dsimp only
  rw [hSzNz, ite_false_of (fun hc => by cases hc), hWr]

/-- Composition / read-after-write law: writing any valid integer `sv` via
`ptrWriteUnaligned` at arbitrary byte offset `p.offsetBytes.toNat` and
immediately calling `ptrReadUnaligned` at `p` yields `.scalar sv` identically.
-/
theorem coreCall_ptrWriteThenReadUnaligned_int_ok {m : MemoryState}
    {reqMut : Mutability} {w : IntWidth} {s : Bool} {p : PtrVal}
    {aid : AllocId} {a : Allocation} {sv : ScalarVal}
    (hWidth : IntWidth.beq p.width .isize = true)
    (hChk : checkValV2 (.scalar sv) (.int w s) = true)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hMut : a.mutability = .mut)
    (hBound : p.offsetBytes.toNat + w.byteSize ≤ a.bytes.length) :
    match execCoreContractOpInfallible m (.ptrWriteUnaligned (.int w s))
        [(.rawPtr .mut (.int w s), .ptr p), (.int w s, .scalar sv)] .unit with
    | .ok (.unit, m') =>
      execCoreCallOp m' (.ptrReadUnaligned reqMut (.int w s))
        [(.rawPtr reqMut (.int w s), .ptr p)] (.int w s) = .ok (.scalar sv)
    | _ => False := by
  let raw := encodeUInt profileV2TargetEndian w.byteSize sv.bits.toNat
  let bs := raw.map (fun b => AllocByte.init b none)
  let a' := specReplaceBytesAlloc a p.offsetBytes.toNat bs
  let m' : MemoryState :=
    { m with allocations := replaceAllocation a' m.allocations }
  have hWr := coreCall_ptrWriteUnaligned_int_ok hWidth hChk hAid hFind hLive
    hMut hBound
  change match execCoreContractOpInfallible m (.ptrWriteUnaligned (.int w s))
      [(.rawPtr .mut (.int w s), .ptr p), (.int w s, .scalar sv)] .unit with
    | .ok (.unit, m') => _
    | _ => False
  rw [hWr]
  dsimp only
  have hFind' : findAllocation aid m'.allocations = some a' := by
    dsimp only [m']
    exact findAllocation_replace_same hFind
      (by dsimp only [a', specReplaceBytesAlloc]; exact findAllocation_allocId_eq hFind)
  have hSliceLen : bs.length = w.byteSize := by
    dsimp only [bs, raw]
    rw [list_map_len, encodeUInt_length]
  have hBound' : p.offsetBytes.toNat + w.byteSize ≤ a'.bytes.length := by
    dsimp only [a', specReplaceBytesAlloc]
    rw [specWriteSlice_length a.bytes bs p.offsetBytes.toNat
      (by rw [hSliceLen]; exact hBound)]
    exact hBound
  have hSliceEq : (a'.bytes.drop p.offsetBytes.toNat).take w.byteSize = bs := by
    dsimp only [a', specReplaceBytesAlloc]
    rw [← hSliceLen]
    exact specWriteSlice_readBack a.bytes bs p.offsetBytes.toNat
      (by rw [hSliceLen]; exact hBound)
  have hInit' : initBytes? ((a'.bytes.drop p.offsetBytes.toNat).take w.byteSize) =
      some raw := by
    rw [hSliceEq]
    exact initBytes?_map_init raw
  have hNoProv' : anyByteHasProv
      ((a'.bytes.drop p.offsetBytes.toNat).take w.byteSize) = false := by
    rw [hSliceEq]
    exact anyByteHasProv_map_init_none raw
  have hRd := coreCall_ptrReadUnaligned_int_ok (reqMut := reqMut) (s := s)
    hWidth hAid hFind' hLive hBound' hInit' hNoProv'
  rw [hRd]
  let ⟨bits, hEq, hWf⟩ := checkVal_int_iff.mp hChk
  cases hEq
  have hMod : decodeUInt profileV2TargetEndian raw = bits.toNat := by
    dsimp only [raw]
    rw [decodeUInt_encodeUInt]
    have hLt : bits.toNat < Nat.pow 2 (8 * w.byteSize) := by
      rw [two_pow_eight_mul_byteSize w, ← hWf, toNat_truncateBits]
      exact Nat.mod_lt _ (intWidth_modulus_pos w)
    exact Nat.mod_eq_of_lt hLt
  rw [hMod]
  have hBv : BitVec.ofNat 128 bits.toNat = bits := by
    cases bits with
    | ofFin fb =>
      have hLt128 : fb.val < Nat.pow 2 128 := fb.isLt
      exact congrArg BitVec.ofFin (Fin.eq_of_val_eq (Nat.mod_eq_of_lt hLt128))
  rw [hBv]

/-- `CoreCallOp.ptrWriteUnaligned` faults with `.error .undefined` on a null
pointer for any integer type. -/
theorem coreCall_ptrWriteUnaligned_null_err {m : MemoryState} {w : IntWidth}
    {s : Bool} {sv : ScalarVal}
    (hChk : checkValV2 (.scalar sv) (.int w s) = true) :
    execCoreContractOpInfallible m (.ptrWriteUnaligned (.int w s))
        [(.rawPtr .mut (.int w s), .ptr ⟨none, 0, .isize⟩),
         (.int w s, .scalar sv)] .unit =
      .error .undefined := by
  have hTyEq := mirTy_int_beq_refl w s
  have hPt := isSupportedV2PointeeTy_int w s
  have hGuard : (!Mutability.beq .mut .mut ||
      !MirTy.beq (.int w s) (.int w s) || !MirTy.beq (.int w s) (.int w s) ||
      !MirTy.beq .unit .unit || isUnsizedTy (.int w s) ||
      !isSupportedV2PointeeTy (.int w s) ||
      !IntWidth.beq .isize .isize || !checkValV2 (.scalar sv) (.int w s)) =
      false := by
    rw [hTyEq, hPt, hChk]
    rfl
  have hLay : layoutOfTyV2 (.int w s) = some (intLayout w) := layoutOfTyV2_int w s
  have hSzNz : Nat.beq (intLayout w).size 0 = false := by cases w <;> rfl
  unfold execCoreContractOpInfallible
  dsimp only
  rw [hGuard, ite_false_of (fun hc => by cases hc), hLay]
  dsimp only
  rw [encodeValV2_int_raw hChk]
  dsimp only
  rw [hSzNz]
  rfl

/-- `CoreCallOp.ptrWriteUnaligned` faults with `.error .undefined` when writing
a nonzero-sized integer through a pointer into a `.shared` allocation. -/
theorem coreCall_ptrWriteUnaligned_readonly_err {m : MemoryState} {w : IntWidth}
    {s : Bool} {p : PtrVal} {aid : AllocId} {a : Allocation} {sv : ScalarVal}
    (hWidth : IntWidth.beq p.width .isize = true)
    (hChk : checkValV2 (.scalar sv) (.int w s) = true)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hShared : a.mutability = .shared)
    (hBound : p.offsetBytes.toNat + w.byteSize ≤ a.bytes.length) :
    execCoreContractOpInfallible m (.ptrWriteUnaligned (.int w s))
        [(.rawPtr .mut (.int w s), .ptr p), (.int w s, .scalar sv)] .unit =
      .error .undefined := by
  let bs := (encodeUInt profileV2TargetEndian w.byteSize sv.bits.toNat).map
    (fun b => AllocByte.init b none)
  have hTyEq := mirTy_int_beq_refl w s
  have hPt := isSupportedV2PointeeTy_int w s
  have hGuard : (!Mutability.beq .mut .mut ||
      !MirTy.beq (.int w s) (.int w s) || !MirTy.beq (.int w s) (.int w s) ||
      !MirTy.beq .unit .unit || isUnsizedTy (.int w s) ||
      !isSupportedV2PointeeTy (.int w s) ||
      !IntWidth.beq p.width .isize || !checkValV2 (.scalar sv) (.int w s)) =
      false := by
    rw [hTyEq, hPt, hWidth, hChk]
    rfl
  have hBsLen : bs.length = w.byteSize := by
    dsimp only [bs]; rw [list_map_len, encodeUInt_length]
  have hSzNz : Nat.beq (intLayout w).size 0 = false := by cases w <;> rfl
  have hBsNz : Nat.beq bs.length 0 = false := by
    rw [hBsLen]; cases w <;> rfl
  have hInB : isInBounds a p.offsetBytes.toNat bs.length = true := by
    rw [hBsLen]; exact Nat.ble_eq_true_of_le hBound
  have hWr : writeBytes m ⟨aid, p.offsetBytes.toNat⟩ 0 bs =
      .error .undefined := by
    unfold writeBytes
    rw [hFind]
    dsimp only
    have hBad : (!a.live || !isInBounds a p.offsetBytes.toNat bs.length ||
        !isAligned a p.offsetBytes.toNat 0) = false := by
      rw [hLive, hInB, isAligned_zero_align]
      rfl
    rw [hBsNz, ite_false_of (fun hc => by cases hc),
      hBad, ite_false_of (fun hc => by cases hc), hShared]
  unfold execCoreContractOpInfallible
  dsimp only
  rw [hGuard, ite_false_of (fun hc => by cases hc), layoutOfTyV2_int w s]
  dsimp only
  rw [encodeValV2_int_raw hChk]
  dsimp only
  rw [hAid]
  dsimp only
  rw [hSzNz, ite_false_of (fun hc => by cases hc), hWr]

private theorem execPtrCopyNonoverlapping_ok {m : MemoryState} {elem : MirTy}
    {lay : LayoutData} {srcPtr dstPtr : PtrVal} {sAid dAid : AllocId}
    {srcAlloc dstAlloc : Allocation} {count : Nat}
    (hSized : isUnsizedTy elem = false)
    (hPt : isSupportedV2PointeeTy elem = true)
    (hSW : IntWidth.beq srcPtr.width .isize = true)
    (hDW : IntWidth.beq dstPtr.width .isize = true)
    (hLay : layoutOfTyV2 elem = some lay)
    (hBoundTot : count * lay.size < isizeMaxBytes)
    (hTotPos : 0 < count * lay.size)
    (hSAid : srcPtr.allocId = some sAid)
    (hDAid : dstPtr.allocId = some dAid)
    (hDisj : sAid ≠ dAid ∨
      specRangesDisjoint srcPtr.offsetBytes.toNat dstPtr.offsetBytes.toNat
        (count * lay.size) = true)
    (hSFind : findAllocation sAid m.allocations = some srcAlloc)
    (hSLive : srcAlloc.live = true)
    (hSBound : srcPtr.offsetBytes.toNat + count * lay.size ≤
      srcAlloc.bytes.length)
    (hSAl : isAligned srcAlloc srcPtr.offsetBytes.toNat lay.alignLog2 = true)
    (hNoProv : anyByteHasProv ((srcAlloc.bytes.drop
      srcPtr.offsetBytes.toNat).take (count * lay.size)) = false)
    (hDFind : findAllocation dAid m.allocations = some dstAlloc)
    (hDLive : dstAlloc.live = true)
    (hDMut : dstAlloc.mutability = .mut)
    (hDBound : dstPtr.offsetBytes.toNat + count * lay.size ≤
      dstAlloc.bytes.length)
    (hDAl : isAligned dstAlloc dstPtr.offsetBytes.toNat lay.alignLog2 = true) :
    let slice := (srcAlloc.bytes.drop srcPtr.offsetBytes.toNat).take
      (count * lay.size)
    let dst' := specReplaceBytesAlloc dstAlloc dstPtr.offsetBytes.toNat slice
    execPtrCopyNonoverlapping m elem srcPtr dstPtr count =
      .ok (.unit,
        { m with allocations := replaceAllocation dst' m.allocations }) := by
  dsimp only
  let total := count * lay.size
  let slice := (srcAlloc.bytes.drop srcPtr.offsetBytes.toNat).take total
  let dst' := specReplaceBytesAlloc dstAlloc dstPtr.offsetBytes.toNat slice
  have hHead : (isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
      !IntWidth.beq srcPtr.width .isize || !IntWidth.beq dstPtr.width .isize) =
      false := by
    rw [hSized, hPt, hSW, hDW]
    rfl
  have hNotLt : (!Nat.blt total isizeMaxBytes) = false := by
    rw [show Nat.blt total isizeMaxBytes = true from Nat.ble_eq_true_of_le hBoundTot]
    rfl
  have hTotNz : Nat.beq total 0 = false := by
    cases hB : Nat.beq total 0 with
    | false => rfl
    | true =>
      rw [show count * lay.size = total from rfl] at hTotPos
      rw [Nat.eq_of_beq_eq_true hB] at hTotPos
      cases hTotPos
  have hOverlap : (Nat.beq sAid dAid &&
      !(Nat.ble (srcPtr.offsetBytes.toNat + total) dstPtr.offsetBytes.toNat ||
        Nat.ble (dstPtr.offsetBytes.toNat + total) srcPtr.offsetBytes.toNat)) =
      false := by
    cases hDisj with
    | inl hNe =>
      have hBeq : Nat.beq sAid dAid = false := by
        cases hB : Nat.beq sAid dAid with
        | false => rfl
        | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hB))
      rw [hBeq]
      rfl
    | inr hSp =>
      have hOr : (Nat.ble (srcPtr.offsetBytes.toNat + total)
          dstPtr.offsetBytes.toNat ||
          Nat.ble (dstPtr.offsetBytes.toNat + total)
          srcPtr.offsetBytes.toNat) = true := hSp
      rw [hOr]
      cases Nat.beq sAid dAid <;> rfl
  have hRead : readBytes m ⟨sAid, srcPtr.offsetBytes.toNat⟩ total
      lay.alignLog2 = .ok slice := by
    unfold readBytes
    rw [hSFind]
    dsimp only
    have hInB : isInBounds srcAlloc srcPtr.offsetBytes.toNat total = true :=
      Nat.ble_eq_true_of_le hSBound
    have hBad : (!srcAlloc.live ||
        !isInBounds srcAlloc srcPtr.offsetBytes.toNat total ||
        !isAligned srcAlloc srcPtr.offsetBytes.toNat lay.alignLog2) = false := by
      rw [hSLive, hInB, hSAl]; rfl
    rw [hTotNz, ite_false_of (fun hc => by cases hc), hBad]
    rfl
  have hSliceLen : slice.length = total :=
    list_take_drop_length_eq srcAlloc.bytes srcPtr.offsetBytes.toNat total hSBound
  have hWr : writeBytes m ⟨dAid, dstPtr.offsetBytes.toNat⟩ lay.alignLog2 slice =
      .ok { m with allocations := replaceAllocation dst' m.allocations } := by
    unfold writeBytes
    rw [hDFind]
    dsimp only
    have hSliceNz : Nat.beq slice.length 0 = false := by
      rw [hSliceLen]; exact hTotNz
    have hDInB : isInBounds dstAlloc dstPtr.offsetBytes.toNat slice.length =
        true := by
      rw [hSliceLen]; exact Nat.ble_eq_true_of_le hDBound
    have hBad : (!dstAlloc.live ||
        !isInBounds dstAlloc dstPtr.offsetBytes.toNat slice.length ||
        !isAligned dstAlloc dstPtr.offsetBytes.toNat lay.alignLog2) = false := by
      rw [hDLive, hDInB, hDAl]; rfl
    rw [hSliceNz, ite_false_of (fun hc => by cases hc),
      hBad, ite_false_of (fun hc => by cases hc)]
    dsimp only [dst', specReplaceBytesAlloc, specWriteSlice]
    rw [hDMut]
  unfold execPtrCopyNonoverlapping
  rw [hHead, ite_false_of (fun hc => by cases hc), hLay]
  dsimp only
  rw [hNotLt, ite_false_of (fun hc => by cases hc), hTotNz,
    ite_false_of (fun hc => by cases hc), hSAid, hDAid]
  dsimp only
  rw [hOverlap, ite_false_of (fun hc => by cases hc), hRead]
  dsimp only
  rw [hNoProv, ite_false_of (fun hc => by cases hc), hWr]

/-- `CoreCallOp.ptrCopyNonoverlapping` copies `count * lay.size` initialized
or uninitialized provenance-free bytes between disjoint ranges, preserving
`src`'s bytes and framing every allocation other than `dAid`. -/
theorem coreCall_ptrCopyNonoverlapping_ok {m : MemoryState}
    {srcMut : Mutability} {elem : MirTy} {lay : LayoutData}
    {srcPtr dstPtr : PtrVal} {sAid dAid : AllocId}
    {srcAlloc dstAlloc : Allocation} {countSv : ScalarVal} {count : Nat}
    (hSized : isUnsizedTy elem = false)
    (hPt : isSupportedV2PointeeTy elem = true)
    (hSW : IntWidth.beq srcPtr.width .isize = true)
    (hDW : IntWidth.beq dstPtr.width .isize = true)
    (hChkCnt : checkValV2 (.scalar countSv) (.int .isize false) = true)
    (hCount : count = (truncateBits .isize countSv.bits).toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hBoundTot : count * lay.size < isizeMaxBytes)
    (hTotPos : 0 < count * lay.size)
    (hSAid : srcPtr.allocId = some sAid)
    (hDAid : dstPtr.allocId = some dAid)
    (hDisj : sAid ≠ dAid ∨
      specRangesDisjoint srcPtr.offsetBytes.toNat dstPtr.offsetBytes.toNat
        (count * lay.size) = true)
    (hSFind : findAllocation sAid m.allocations = some srcAlloc)
    (hSLive : srcAlloc.live = true)
    (hSBound : srcPtr.offsetBytes.toNat + count * lay.size ≤
      srcAlloc.bytes.length)
    (hSAl : isAligned srcAlloc srcPtr.offsetBytes.toNat lay.alignLog2 = true)
    (hNoProv : anyByteHasProv ((srcAlloc.bytes.drop
      srcPtr.offsetBytes.toNat).take (count * lay.size)) = false)
    (hDFind : findAllocation dAid m.allocations = some dstAlloc)
    (hDLive : dstAlloc.live = true)
    (hDMut : dstAlloc.mutability = .mut)
    (hDBound : dstPtr.offsetBytes.toNat + count * lay.size ≤
      dstAlloc.bytes.length)
    (hDAl : isAligned dstAlloc dstPtr.offsetBytes.toNat lay.alignLog2 = true) :
    let slice := (srcAlloc.bytes.drop srcPtr.offsetBytes.toNat).take
      (count * lay.size)
    let dst' := specReplaceBytesAlloc dstAlloc dstPtr.offsetBytes.toNat slice
    execCoreContractOpInfallible m (.ptrCopyNonoverlapping srcMut elem)
        [(.rawPtr srcMut elem, .ptr srcPtr),
         (.rawPtr .mut elem, .ptr dstPtr),
         (.int .isize false, .scalar countSv)] .unit =
      .ok (.unit,
        { m with allocations := replaceAllocation dst' m.allocations }) := by
  have ⟨hCW, hCS, hCWf⟩ := checkVal_uint_elim hChkCnt
  have hCond : (!Mutability.beq srcMut srcMut || !Mutability.beq .mut .mut ||
      !MirTy.beq elem elem || !MirTy.beq elem elem || !MirTy.beq .unit .unit ||
      countSv.signed || !countSv.wf || !IntWidth.beq countSv.width .isize) =
      false := by
    rw [mutability_beq_refl srcMut, mirTy_beq_refl elem, hCS, hCWf, hCW]
    rfl
  unfold execCoreContractOpInfallible
  dsimp only
  rw [hCond, ite_false_of (fun hc => by cases hc), ← hCount]
  exact execPtrCopyNonoverlapping_ok hSized hPt hSW hDW hLay hBoundTot hTotPos
    hSAid hDAid hDisj hSFind hSLive hSBound hSAl hNoProv hDFind hDLive hDMut
    hDBound hDAl

/-- `<*mut T>::copy_from_nonoverlapping` takes destination first
`(dst, src, count)` and executes the exact same `execPtrCopyNonoverlapping`
contract as `copy_nonoverlapping(src, dst, count)`. -/
theorem coreCall_ptrCopyFromNonoverlapping_ok {m : MemoryState}
    {elem : MirTy} {lay : LayoutData} {srcPtr dstPtr : PtrVal}
    {sAid dAid : AllocId} {srcAlloc dstAlloc : Allocation}
    {countSv : ScalarVal} {count : Nat}
    (hSized : isUnsizedTy elem = false)
    (hPt : isSupportedV2PointeeTy elem = true)
    (hSW : IntWidth.beq srcPtr.width .isize = true)
    (hDW : IntWidth.beq dstPtr.width .isize = true)
    (hChkCnt : checkValV2 (.scalar countSv) (.int .isize false) = true)
    (hCount : count = (truncateBits .isize countSv.bits).toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hBoundTot : count * lay.size < isizeMaxBytes)
    (hTotPos : 0 < count * lay.size)
    (hSAid : srcPtr.allocId = some sAid)
    (hDAid : dstPtr.allocId = some dAid)
    (hDisj : sAid ≠ dAid ∨
      specRangesDisjoint srcPtr.offsetBytes.toNat dstPtr.offsetBytes.toNat
        (count * lay.size) = true)
    (hSFind : findAllocation sAid m.allocations = some srcAlloc)
    (hSLive : srcAlloc.live = true)
    (hSBound : srcPtr.offsetBytes.toNat + count * lay.size ≤
      srcAlloc.bytes.length)
    (hSAl : isAligned srcAlloc srcPtr.offsetBytes.toNat lay.alignLog2 = true)
    (hNoProv : anyByteHasProv ((srcAlloc.bytes.drop
      srcPtr.offsetBytes.toNat).take (count * lay.size)) = false)
    (hDFind : findAllocation dAid m.allocations = some dstAlloc)
    (hDLive : dstAlloc.live = true)
    (hDMut : dstAlloc.mutability = .mut)
    (hDBound : dstPtr.offsetBytes.toNat + count * lay.size ≤
      dstAlloc.bytes.length)
    (hDAl : isAligned dstAlloc dstPtr.offsetBytes.toNat lay.alignLog2 = true) :
    let slice := (srcAlloc.bytes.drop srcPtr.offsetBytes.toNat).take
      (count * lay.size)
    let dst' := specReplaceBytesAlloc dstAlloc dstPtr.offsetBytes.toNat slice
    execCoreContractOpInfallible m (.ptrCopyFromNonoverlapping elem)
        [(.rawPtr .mut elem, .ptr dstPtr),
         (.rawPtr .shared elem, .ptr srcPtr),
         (.int .isize false, .scalar countSv)] .unit =
      .ok (.unit,
        { m with allocations := replaceAllocation dst' m.allocations }) := by
  have ⟨hCW, hCS, hCWf⟩ := checkVal_uint_elim hChkCnt
  have hCond : (!Mutability.beq .mut .mut || !Mutability.beq .shared .shared ||
      !MirTy.beq elem elem || !MirTy.beq elem elem || !MirTy.beq .unit .unit ||
      countSv.signed || !countSv.wf || !IntWidth.beq countSv.width .isize) =
      false := by
    rw [mirTy_beq_refl elem, hCS, hCWf, hCW]
    rfl
  unfold execCoreContractOpInfallible
  dsimp only
  rw [hCond, ite_false_of (fun hc => by cases hc), ← hCount]
  exact execPtrCopyNonoverlapping_ok hSized hPt hSW hDW hLay hBoundTot hTotPos
    hSAid hDAid hDisj hSFind hSLive hSBound hSAl hNoProv hDFind hDLive hDMut
    hDBound hDAl

/-- Zero-count `ptrCopyNonoverlapping` permits aligned provenance-free null
pointers (matching upstream Rust `ub_checks::maybe_is_aligned_and_not_null`).
-/
theorem coreCall_ptrCopyNonoverlapping_zero_null_ok {m : MemoryState}
    {srcMut : Mutability} {elem : MirTy} {lay : LayoutData}
    (hSized : isUnsizedTy elem = false)
    (hPt : isSupportedV2PointeeTy elem = true)
    (hLay : layoutOfTyV2 elem = some lay) :
    execCoreContractOpInfallible m (.ptrCopyNonoverlapping srcMut elem)
        [(.rawPtr srcMut elem, .ptr ⟨none, 0, .isize⟩),
         (.rawPtr .mut elem, .ptr ⟨none, 0, .isize⟩),
         (.int .isize false, .scalar (mkUint .isize 0))] .unit =
      .ok (.unit, m) := by
  have hCond : (!Mutability.beq srcMut srcMut || !Mutability.beq .mut .mut ||
      !MirTy.beq elem elem || !MirTy.beq elem elem || !MirTy.beq .unit .unit ||
      (mkUint .isize 0).signed || !(mkUint .isize 0).wf ||
      !IntWidth.beq (mkUint .isize 0).width .isize) = false := by
    rw [mutability_beq_refl srcMut, mirTy_beq_refl elem]
    rfl
  unfold execCoreContractOpInfallible execPtrCopyNonoverlapping
  dsimp only
  rw [hCond, ite_false_of (fun hc => by cases hc)]
  have hHead : (isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
      !IntWidth.beq .isize .isize || !IntWidth.beq .isize .isize) = false := by
    rw [hSized, hPt]; rfl
  rw [hHead, ite_false_of (fun hc => by cases hc), hLay]
  dsimp only
  have hMod : (truncateBits .isize (mkUint .isize 0).bits).toNat = 0 := by
    change uintVal (mkUint .isize 0) = 0
    rw [uintVal_mkUint]
    rfl
  rw [hMod, Nat.zero_mul]
  rw [show (!Nat.blt 0 isizeMaxBytes) = false from by
    rw [show Nat.blt 0 isizeMaxBytes = true from
      Nat.ble_eq_true_of_le (nat_two_pow_pos 63)]; rfl]
  rw [ite_false_of (fun hc => by cases hc)]
  unfold checkZeroByteCopyPtr
  dsimp only
  rw [show Nat.mod (UInt64.toNat 0) (Nat.pow 2 lay.alignLog2) = 0 from
    Nat.zero_mod _]
  rfl

/-- Same-allocation overlapping non-zero `ptrCopyNonoverlapping` faults with
`.error .undefined`. -/
theorem coreCall_ptrCopyNonoverlapping_overlap_err {m : MemoryState}
    {srcMut : Mutability} {elem : MirTy} {lay : LayoutData}
    {aid : AllocId} {sOff dOff : UInt64} {countSv : ScalarVal} {count : Nat}
    (hSized : isUnsizedTy elem = false)
    (hPt : isSupportedV2PointeeTy elem = true)
    (hChkCnt : checkValV2 (.scalar countSv) (.int .isize false) = true)
    (hCount : count = (truncateBits .isize countSv.bits).toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hBoundTot : count * lay.size < isizeMaxBytes)
    (hTotPos : 0 < count * lay.size)
    (hOverlap : specRangesDisjoint sOff.toNat dOff.toNat (count * lay.size) =
      false) :
    execCoreContractOpInfallible m (.ptrCopyNonoverlapping srcMut elem)
        [(.rawPtr srcMut elem, .ptr ⟨some aid, sOff, .isize⟩),
         (.rawPtr .mut elem, .ptr ⟨some aid, dOff, .isize⟩),
         (.int .isize false, .scalar countSv)] .unit =
      .error .undefined := by
  have ⟨hCW, hCS, hCWf⟩ := checkVal_uint_elim hChkCnt
  have hCond : (!Mutability.beq srcMut srcMut || !Mutability.beq .mut .mut ||
      !MirTy.beq elem elem || !MirTy.beq elem elem || !MirTy.beq .unit .unit ||
      countSv.signed || !countSv.wf || !IntWidth.beq countSv.width .isize) =
      false := by
    rw [mutability_beq_refl srcMut, mirTy_beq_refl elem, hCS, hCWf, hCW]
    rfl
  have hHead : (isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
      !IntWidth.beq .isize .isize || !IntWidth.beq .isize .isize) = false := by
    rw [hSized, hPt]; rfl
  have hNotLt : (!Nat.blt (count * lay.size) isizeMaxBytes) = false := by
    rw [show Nat.blt (count * lay.size) isizeMaxBytes = true from
      Nat.ble_eq_true_of_le hBoundTot]
    rfl
  have hTotNz : Nat.beq (count * lay.size) 0 = false := by
    cases hB : Nat.beq (count * lay.size) 0 with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true hB] at hTotPos; cases hTotPos
  unfold execCoreContractOpInfallible execPtrCopyNonoverlapping
  dsimp only
  rw [hCond, ite_false_of (fun hc => by cases hc), ← hCount, hHead,
    ite_false_of (fun hc => by cases hc), hLay]
  dsimp only
  rw [hNotLt, ite_false_of (fun hc => by cases hc), hTotNz,
    ite_false_of (fun hc => by cases hc)]
  have hTrue : (Nat.beq aid aid &&
      !(Nat.ble (sOff.toNat + count * lay.size) dOff.toNat ||
        Nat.ble (dOff.toNat + count * lay.size) sOff.toNat)) = true := by
    have hDisj : (Nat.ble (sOff.toNat + count * lay.size) dOff.toNat ||
        Nat.ble (dOff.toNat + count * lay.size) sOff.toNat) = false :=
      hOverlap
    rw [Nat.beq_refl, hDisj]
    rfl
  rw [hTrue]
  rfl

/-- `CoreCallOp.ptrCopyNonoverlapping` fails closed with `.error .unsupported`
if any copied source byte carries pointer provenance (`anyByteHasProv = true`).
-/
theorem coreCall_ptrCopyNonoverlapping_prov_err {m : MemoryState}
    {srcMut : Mutability} {elem : MirTy} {lay : LayoutData}
    {srcPtr dstPtr : PtrVal} {sAid dAid : AllocId}
    {srcAlloc : Allocation} {countSv : ScalarVal} {count : Nat}
    (hSized : isUnsizedTy elem = false)
    (hPt : isSupportedV2PointeeTy elem = true)
    (hSW : IntWidth.beq srcPtr.width .isize = true)
    (hDW : IntWidth.beq dstPtr.width .isize = true)
    (hChkCnt : checkValV2 (.scalar countSv) (.int .isize false) = true)
    (hCount : count = (truncateBits .isize countSv.bits).toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hBoundTot : count * lay.size < isizeMaxBytes)
    (hTotPos : 0 < count * lay.size)
    (hSAid : srcPtr.allocId = some sAid)
    (hDAid : dstPtr.allocId = some dAid)
    (hDisj : sAid ≠ dAid ∨
      specRangesDisjoint srcPtr.offsetBytes.toNat dstPtr.offsetBytes.toNat
        (count * lay.size) = true)
    (hSFind : findAllocation sAid m.allocations = some srcAlloc)
    (hSLive : srcAlloc.live = true)
    (hSBound : srcPtr.offsetBytes.toNat + count * lay.size ≤
      srcAlloc.bytes.length)
    (hSAl : isAligned srcAlloc srcPtr.offsetBytes.toNat lay.alignLog2 = true)
    (hProv : anyByteHasProv ((srcAlloc.bytes.drop
      srcPtr.offsetBytes.toNat).take (count * lay.size)) = true) :
    execCoreContractOpInfallible m (.ptrCopyNonoverlapping srcMut elem)
        [(.rawPtr srcMut elem, .ptr srcPtr),
         (.rawPtr .mut elem, .ptr dstPtr),
         (.int .isize false, .scalar countSv)] .unit =
      .error .unsupported := by
  have ⟨hCW, hCS, hCWf⟩ := checkVal_uint_elim hChkCnt
  have hCond : (!Mutability.beq srcMut srcMut || !Mutability.beq .mut .mut ||
      !MirTy.beq elem elem || !MirTy.beq elem elem || !MirTy.beq .unit .unit ||
      countSv.signed || !countSv.wf || !IntWidth.beq countSv.width .isize) =
      false := by
    rw [mutability_beq_refl srcMut, mirTy_beq_refl elem, hCS, hCWf, hCW]
    rfl
  have hHead : (isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
      !IntWidth.beq srcPtr.width .isize || !IntWidth.beq dstPtr.width .isize) =
      false := by
    rw [hSized, hPt, hSW, hDW]; rfl
  have hNotLt : (!Nat.blt (count * lay.size) isizeMaxBytes) = false := by
    rw [show Nat.blt (count * lay.size) isizeMaxBytes = true from
      Nat.ble_eq_true_of_le hBoundTot]
    rfl
  have hTotNz : Nat.beq (count * lay.size) 0 = false := by
    cases hB : Nat.beq (count * lay.size) 0 with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true hB] at hTotPos; cases hTotPos
  have hOverlap : (Nat.beq sAid dAid &&
      !(Nat.ble (srcPtr.offsetBytes.toNat + count * lay.size)
          dstPtr.offsetBytes.toNat ||
        Nat.ble (dstPtr.offsetBytes.toNat + count * lay.size)
          srcPtr.offsetBytes.toNat)) = false := by
    cases hDisj with
    | inl hNe =>
      have hBeq : Nat.beq sAid dAid = false := by
        cases hB : Nat.beq sAid dAid with
        | false => rfl
        | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hB))
      rw [hBeq]; rfl
    | inr hSp =>
      have hOr : (Nat.ble (srcPtr.offsetBytes.toNat + count * lay.size)
          dstPtr.offsetBytes.toNat ||
          Nat.ble (dstPtr.offsetBytes.toNat + count * lay.size)
          srcPtr.offsetBytes.toNat) = true := hSp
      rw [hOr]
      cases Nat.beq sAid dAid <;> rfl
  have hRead : readBytes m ⟨sAid, srcPtr.offsetBytes.toNat⟩ (count * lay.size)
      lay.alignLog2 = .ok ((srcAlloc.bytes.drop srcPtr.offsetBytes.toNat).take
        (count * lay.size)) := by
    unfold readBytes
    rw [hSFind]
    dsimp only
    have hInB : isInBounds srcAlloc srcPtr.offsetBytes.toNat (count * lay.size) =
        true := Nat.ble_eq_true_of_le hSBound
    have hBad : (!srcAlloc.live ||
        !isInBounds srcAlloc srcPtr.offsetBytes.toNat (count * lay.size) ||
        !isAligned srcAlloc srcPtr.offsetBytes.toNat lay.alignLog2) = false := by
      rw [hSLive, hInB, hSAl]; rfl
    rw [hTotNz, ite_false_of (fun hc => by cases hc), hBad]
    rfl
  unfold execCoreContractOpInfallible execPtrCopyNonoverlapping
  dsimp only
  rw [hCond, ite_false_of (fun hc => by cases hc), ← hCount, hHead,
    ite_false_of (fun hc => by cases hc), hLay]
  dsimp only
  rw [hNotLt, ite_false_of (fun hc => by cases hc), hTotNz,
    ite_false_of (fun hc => by cases hc), hSAid, hDAid]
  dsimp only
  rw [hOverlap, ite_false_of (fun hc => by cases hc), hRead]
  dsimp only
  rw [hProv]
  rfl

/-! ## Profile v2 Raw-Pointer MIR Models -/

/-- Profile v2 `Body` invoking `CoreCallOp.ptrIsAligned reqMut pointee`.
Locals: `_0 : bool`, `_1 : *<reqMut> pointee`. -/
@[expose] noncomputable def ptrIsAlignedBody (reqMut : Mutability)
    (pointee : MirTy) : Body :=
  { identity := "anneal::stdlib_model::ptr_mem::is_aligned"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .rawPtr reqMut pointee]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.ptrIsAligned reqMut pointee)
          [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Profile v2 `Body` invoking `CoreCallOp.ptrReadUnaligned reqMut ty`.
Locals: `_0 : ty`, `_1 : *<reqMut> ty`. -/
@[expose] noncomputable def ptrReadUnalignedBody (reqMut : Mutability)
    (ty : MirTy) : Body :=
  { identity := "anneal::stdlib_model::ptr_mem::read_unaligned"
    argumentCount := 1
    isUnsafe := true
    isExternal := false
    abi := .rust
    locals := [ty, .rawPtr reqMut ty]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.ptrReadUnaligned reqMut ty)
          [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Profile v2 `Body` invoking `CoreCallOp.ptrWriteUnaligned ty`.
Locals: `_0 : ()`, `_1 : *mut ty`, `_2 : ty`. -/
@[expose] noncomputable def ptrWriteUnalignedBody (ty : MirTy) : Body :=
  { identity := "anneal::stdlib_model::ptr_mem::write_unaligned"
    argumentCount := 2
    isUnsafe := true
    isExternal := false
    abi := .rust
    locals := [.unit, .rawPtr .mut ty, ty]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.ptrWriteUnaligned ty)
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Profile v2 `Body` invoking `CoreCallOp.ptrCopyNonoverlapping srcMut elem`.
Locals: `_0 : ()`, `_1 : *<srcMut> elem`, `_2 : *mut elem`, `_3 : usize`. -/
@[expose] noncomputable def ptrCopyNonoverlappingBody (srcMut : Mutability)
    (elem : MirTy) : Body :=
  { identity := "anneal::stdlib_model::ptr_mem::copy_nonoverlapping"
    argumentCount := 3
    isUnsafe := true
    isExternal := false
    abi := .rust
    locals := [.unit, .rawPtr srcMut elem, .rawPtr .mut elem,
      .int .isize false]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.ptrCopyNonoverlapping srcMut elem)
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩, .copy ⟨3, []⟩]
          ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Profile v2 `Body` invoking `CoreCallOp.ptrCopyFromNonoverlapping elem`.
Locals: `_0 : ()`, `_1 : *mut elem`, `_2 : *const elem`, `_3 : usize`. -/
@[expose] noncomputable def ptrCopyFromNonoverlappingBody (elem : MirTy) :
    Body :=
  { identity := "anneal::stdlib_model::ptr_mem::copy_from_nonoverlapping"
    argumentCount := 3
    isUnsafe := true
    isExternal := false
    abi := .rust
    locals := [.unit, .rawPtr .mut elem, .rawPtr .shared elem,
      .int .isize false]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.ptrCopyFromNonoverlapping elem)
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩, .copy ⟨3, []⟩]
          ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- `zerocopy`-style two-step Profile v2 round-trip `Body`: writes integer `ty`
unaligned via `ptrWriteUnaligned` to `_1 : *mut ty`, then reads it back via
`ptrReadUnaligned` into `_0 : ty`.
Locals: `_0 : ty`, `_1 : *mut ty`, `_2 : ty`, `_3 : ()`. -/
@[expose] noncomputable def unalignedWriteReadBody (ty : MirTy) : Body :=
  { identity := "anneal::stdlib_model::ptr_mem::unaligned_write_read"
    argumentCount := 2
    isUnsafe := true
    isExternal := false
    abi := .rust
    locals := [ty, .rawPtr .mut ty, ty, .unit]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.ptrWriteUnaligned ty)
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨3, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .coreCall (.ptrReadUnaligned .mut ty)
          [.copy ⟨1, []⟩] ⟨0, []⟩ (some 2) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

theorem ptrIsAlignedBody_admitted (reqMut : Mutability) (w : IntWidth)
    (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (ptrIsAlignedBody reqMut (.int w s)))
      (ptrIsAlignedBody reqMut (.int w s)) = true := by
  cases reqMut <;> cases w <;> cases s <;> rfl

theorem ptrReadUnalignedBody_admitted (reqMut : Mutability) (w : IntWidth)
    (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (ptrReadUnalignedBody reqMut (.int w s)))
      (ptrReadUnalignedBody reqMut (.int w s)) = true := by
  cases reqMut <;> cases w <;> cases s <;> rfl

theorem ptrWriteUnalignedBody_admitted (w : IntWidth) (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (ptrWriteUnalignedBody (.int w s)))
      (ptrWriteUnalignedBody (.int w s)) = true := by
  cases w <;> cases s <;> rfl

theorem ptrCopyNonoverlappingBody_admitted (srcMut : Mutability) (w : IntWidth)
    (s : Bool) :
    BodyStaticAdmittedV2
      (stdlibProg (ptrCopyNonoverlappingBody srcMut (.int w s)))
      (ptrCopyNonoverlappingBody srcMut (.int w s)) = true := by
  cases srcMut <;> cases w <;> cases s <;> rfl

theorem ptrCopyFromNonoverlappingBody_admitted (w : IntWidth) (s : Bool) :
    BodyStaticAdmittedV2
      (stdlibProg (ptrCopyFromNonoverlappingBody (.int w s)))
      (ptrCopyFromNonoverlappingBody (.int w s)) = true := by
  cases w <;> cases s <;> rfl

theorem unalignedWriteReadBody_admitted (w : IntWidth) (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (unalignedWriteReadBody (.int w s)))
      (unalignedWriteReadBody (.int w s)) = true := by
  cases w <;> cases s <;> rfl

/-! ## Operational Execution & UB Proofs (Profile v2) -/

private noncomputable def pmEntryMem (cm : CallerMemory) (body : Body)
    (args : List Val) : MemoryState :=
  entryMemoryForArgsV2 cm ((body.locals.drop 1).take body.argumentCount) args

private noncomputable def pmState (cm : CallerMemory) (_body : Body)
    (m : MemoryState) (blk stmt : Nat) (locs : List LocalSlot) : State :=
  stateV2 (frameV2 0 blk stmt locs) cm m

private theorem pmEntryMem_allocations_eq (cm : CallerMemory) (body : Body)
    (args : List Val) :
    (pmEntryMem cm body args).allocations = cm.allocations :=
  entryMemoryForArgsV2_allocations_eq cm
    ((body.locals.drop 1).take body.argumentCount) args

private theorem mem_of_in_allocIdsOf :
    ∀ {aid : AllocId} {xs : List Allocation},
      aid ∈ allocIdsOf xs → ∃ c, c ∈ xs ∧ c.allocId = aid
  | _, [], h => by cases h
  | _, x :: rest, h => by
    unfold allocIdsOf at h
    cases h with
    | head _ => exact ⟨x, .head _, rfl⟩
    | tail _ hIn =>
      let ⟨c, hcMem, hcId⟩ := mem_of_in_allocIdsOf hIn
      exact ⟨c, .tail _ hcMem, hcId⟩

private theorem pm_isRodata_false {cm : CallerMemory} {mem : MemoryState}
    (hCM : validCallerMemory cm = true)
    (hSub : ∀ a, a ∈ mem.allocations → a.allocId ∈ allocIdsOf cm.allocations) :
    ∀ ids : List AllocId, anyRodataAllocId cm mem ids = false
  | [] => rfl
  | aid :: rest => by
    have hHead : isRodataAllocId cm mem aid = false := by
      unfold isRodataAllocId
      cases hFindC : findAllocation aid cm.allocations with
      | some _ => rfl
      | none =>
        cases hFindM : findAllocation aid mem.allocations with
        | none => rfl
        | some a =>
          have hMem := findAllocation_mem hFindM
          have hId := findAllocation_allocId_eq hFindM
          let ⟨c, hcMem, hcId⟩ := mem_of_in_allocIdsOf (hId ▸ hSub a hMem)
          have hFindSelf := hcId ▸ ptrMem_allocIdsValid_findSelf hCM c hcMem
          rw [hFindSelf] at hFindC
          cases hFindC
    unfold anyRodataAllocId
    rw [hHead, pm_isRodata_false hCM hSub rest]
    rfl

private theorem pm_init_ok {body : Body} {args : List Val}
    {cm : CallerMemory} {locs : List LocalSlot}
    (hCM : validCallerMemory cm = true)
    (hNonEmpty : body.basicBlocks.isEmpty = false)
    (hArgLt : Nat.blt body.argumentCount body.locals.length = true)
    (hSto : storageAnnotationsInBounds body = true)
    (hDiscr : discriminantTypesValidV2 body = true)
    (hCast : castTypesValid body = true)
    (hAct : assertConditionTypesValid body = true)
    (hLocs : body.locals.all isSupportedV2LocalTy = true)
    (hArgs : checkArgsMatchV2 args
      ((body.locals.drop 1).take body.argumentCount) = true)
    (hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      ((body.locals.drop 1).take body.argumentCount) args = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm)
      ((body.locals.drop 1).take body.argumentCount) args) = true)
    (hNotExt : body.isExternal = false)
    (hInitLocs : initLocalsLoop body args 0 body.locals = locs) :
    initStateV2 (stdlibProg body) { args := args, callerMem := cm } =
      .ok (pmState cm body (pmEntryMem cm body args) 0 0 locs) := by
  have h := initStateV2_ok_of (p := stdlibProg body)
    (q := { args := args, callerMem := cm }) (body := body)
    rfl rfl hCM rfl hNonEmpty hArgLt hSto hDiscr hCast hAct hLocs
    hArgs hRefs hDisj hNotExt
  rw [hInitLocs] at h
  exact h

private theorem pm_return_unchanged_ok {body : Body} {bb : BasicBlock}
    {b i : Nat} {l : List LocalSlot} {cm : CallerMemory} {m : MemoryState}
    {retTy : MirTy} {retVal : Val}
    (hCM : validCallerMemory cm = true)
    (hEq : m.allocations = cm.allocations)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? l 0 =
      some (.immediate (some retVal)))
    (hStay : refsStayInCallerMem cm retTy retVal = true)
    (hValid : refsValidInMem m retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m retTy retVal) = true) :
    evalStepV2 (stdlibProg body) (pmState cm body m b i l) =
      .done (.returned ⟨retVal, cm⟩) := by
  have hSub : ∀ a, a ∈ m.allocations → a.allocId ∈ allocIdsOf cm.allocations :=
    fun _ ha => mem_allocIdsOf (hEq ▸ ha)
  have hNoRodata : hasEscapingRodataPtr cm m retTy retVal = false :=
    pm_isRodata_false hCM hSub (ptrOrRefAllocIds retTy retVal)
  have hRet := evalStepV2_return_ok_of_noRodata (p := stdlibProg body)
    (body := body) (defId := 0) (b := b) (i := i) (m := m)
    rfl hBB hStmt hEnd hTerm hCleanup hRetTy hRetSlot hNoRodata hStay hValid hDisj
  have hExt : extractReturnMemoryV2 cm m l = cm := by
    rw [extractReturnMemoryV2_of_sub l hSub]
    cases m with
    | mk nid allocs =>
      dsimp only at hEq
      subst hEq
      have hApp := extractCallerMemory_append (cm := cm) (n := nid) [] hCM
      rw [List.append_nil] at hApp
      exact hApp
  rw [hExt] at hRet
  exact hRet

private theorem pm_return_replaced_ok {body : Body} {bb : BasicBlock}
    {b i : Nat} {l : List LocalSlot} {cm : CallerMemory} {a' : Allocation}
    {aid : AllocId} {nid : Nat} {retTy : MirTy} {retVal : Val}
    (hCM : validCallerMemory cm = true)
    (hId : a'.allocId = aid)
    (hFind : ∃ a, findAllocation aid cm.allocations = some a)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? l 0 =
      some (.immediate (some retVal)))
    (hStay : refsStayInCallerMem cm retTy retVal = true)
    (hValid : refsValidInMem
      { nextAllocId := nid, allocations := replaceAllocation a' cm.allocations }
      retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans
      { nextAllocId := nid, allocations := replaceAllocation a' cm.allocations }
      retTy retVal) = true) :
    evalStepV2 (stdlibProg body)
        (pmState cm body
          { nextAllocId := nid
            allocations := replaceAllocation a' cm.allocations } b i l) =
      .done (.returned ⟨retVal, ⟨replaceAllocation a' cm.allocations⟩⟩) := by
  let m : MemoryState :=
    { nextAllocId := nid, allocations := replaceAllocation a' cm.allocations }
  have hSub : ∀ a, a ∈ m.allocations → a.allocId ∈ allocIdsOf cm.allocations :=
    mem_replaceAllocation_ids (fun _ hx => mem_allocIdsOf hx)
  have hNoRodata : hasEscapingRodataPtr cm m retTy retVal = false :=
    pm_isRodata_false hCM hSub (ptrOrRefAllocIds retTy retVal)
  have hRet := evalStepV2_return_ok_of_noRodata (p := stdlibProg body)
    (body := body) (defId := 0) (b := b) (i := i) (m := m)
    rfl hBB hStmt hEnd hTerm hCleanup hRetTy hRetSlot hNoRodata hStay hValid hDisj
  rw [extractReturnMemoryV2_replaceAllocation hId hFind hCM] at hRet
  exact hRet

private theorem pm_result_of_runs {b : Body} {q : Query} {ret : Val}
    {cmOut : CallerMemory} {s₀ : State}
    (hInit : initStateV2 (stdlibProg b) q = .ok s₀)
    (hRuns : RunsV2 (stdlibProg b) (fun o => o = .returned ⟨ret, cmOut⟩) s₀) :
    PtrMemResultV2 b q ret cmOut :=
  let ⟨fuel, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨post, term, _out, beh, eq⟩ :=
    wellFormed_and_spec_of_execV2 (stdlibProg b) q fuel
      (fun o => o = .returned ⟨ret, cmOut⟩) hExec
  ⟨post.1, eq ▸ beh, term⟩

private theorem pm_evalOperandToSlot_copy_local {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : Nat} {ty : MirTy}
    {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hSupp : isSupportedV2LocalTy ty = true) :
    evalOperandToSlotV2 bodyLocals locals mem (.copy ⟨lid, []⟩) =
      .ok (ty, some v, locals, mem) := by
  unfold evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  have hNot : (!isSupportedV2LocalTy ty) = false := by rw [hSupp]; rfl
  rw [hNot]
  rfl

private theorem pm_evalArg1_copy {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid1 : Nat} {ty1 : MirTy}
    {v1 : Val}
    (hTy1 : Trusted.MirSemantics.getElem? bodyLocals lid1 = some ty1)
    (hSlot1 : Trusted.MirSemantics.getElem? locals lid1 =
      some (.immediate (some v1)))
    (hSupp1 : isSupportedV2LocalTy ty1 = true) :
    evalArgOperandsV2 bodyLocals locals mem [.copy ⟨lid1, []⟩] =
      .ok ([(ty1, v1)], locals, mem) := by
  unfold evalArgOperandsV2
  rw [pm_evalOperandToSlot_copy_local hTy1 hSlot1 hSupp1]
  rfl

private theorem pm_evalArg2_copy {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid1 lid2 : Nat}
    {ty1 ty2 : MirTy} {v1 v2 : Val}
    (hTy1 : Trusted.MirSemantics.getElem? bodyLocals lid1 = some ty1)
    (hSlot1 : Trusted.MirSemantics.getElem? locals lid1 =
      some (.immediate (some v1)))
    (hSupp1 : isSupportedV2LocalTy ty1 = true)
    (hTy2 : Trusted.MirSemantics.getElem? bodyLocals lid2 = some ty2)
    (hSlot2 : Trusted.MirSemantics.getElem? locals lid2 =
      some (.immediate (some v2)))
    (hSupp2 : isSupportedV2LocalTy ty2 = true) :
    evalArgOperandsV2 bodyLocals locals mem [.copy ⟨lid1, []⟩, .copy ⟨lid2, []⟩] =
      .ok ([(ty1, v1), (ty2, v2)], locals, mem) := by
  unfold evalArgOperandsV2
  rw [pm_evalOperandToSlot_copy_local hTy1 hSlot1 hSupp1]
  dsimp only
  unfold evalArgOperandsV2
  rw [pm_evalOperandToSlot_copy_local hTy2 hSlot2 hSupp2]
  rfl

private theorem pm_evalArg3_copy {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid1 lid2 lid3 : Nat}
    {ty1 ty2 ty3 : MirTy} {v1 v2 v3 : Val}
    (hTy1 : Trusted.MirSemantics.getElem? bodyLocals lid1 = some ty1)
    (hSlot1 : Trusted.MirSemantics.getElem? locals lid1 =
      some (.immediate (some v1)))
    (hSupp1 : isSupportedV2LocalTy ty1 = true)
    (hTy2 : Trusted.MirSemantics.getElem? bodyLocals lid2 = some ty2)
    (hSlot2 : Trusted.MirSemantics.getElem? locals lid2 =
      some (.immediate (some v2)))
    (hSupp2 : isSupportedV2LocalTy ty2 = true)
    (hTy3 : Trusted.MirSemantics.getElem? bodyLocals lid3 = some ty3)
    (hSlot3 : Trusted.MirSemantics.getElem? locals lid3 =
      some (.immediate (some v3)))
    (hSupp3 : isSupportedV2LocalTy ty3 = true) :
    evalArgOperandsV2 bodyLocals locals mem
        [.copy ⟨lid1, []⟩, .copy ⟨lid2, []⟩, .copy ⟨lid3, []⟩] =
      .ok ([(ty1, v1), (ty2, v2), (ty3, v3)], locals, mem) := by
  unfold evalArgOperandsV2
  rw [pm_evalOperandToSlot_copy_local hTy1 hSlot1 hSupp1]
  dsimp only
  unfold evalArgOperandsV2
  rw [pm_evalOperandToSlot_copy_local hTy2 hSlot2 hSupp2]
  dsimp only
  unfold evalArgOperandsV2
  rw [pm_evalOperandToSlot_copy_local hTy3 hSlot3 hSupp3]
  rfl

private theorem pm_coreCall_fault {body : Body} {bb : BasicBlock}
    {b i : Nat} {l l1 : List LocalSlot} {cm : CallerMemory} {m : MemoryState}
    {op : CoreCallOp} {args : List Operand} {dst : Place}
    {target : BasicBlockId} {uw : UnwindAction} {dstTy : MirTy}
    {typedArgs : List (MirTy × Val)} {slot : LocalSlot} {k : FaultKind}
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hLen : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall op args dst (some target) uw)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some dstTy)
    (hArgs : evalArgOperandsV2 body.locals l m args =
      .ok (typedArgs, l1, m))
    (hLive : Trusted.MirSemantics.getElem? l1 dst.localId = some slot)
    (hNeDead : slot ≠ .dead)
    (hFault : execCoreCallOpWithMemOutcome m op typedArgs dstTy = .fault k)
    (hAdm : coreCallOperandsAdmittedV2 l op args dst = true := by rfl) :
    evalStepV2 (stdlibProg body) (pmState cm body m b i l) = .fault k := by
  have hBody : activeFrameBody (stdlibProg body) (frameV2 0 b i l) =
      some body := rfl
  unfold evalStepV2
  dsimp only [pmState]
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen]
  unfold evalTerminatorV2
  rw [hTerm]; dsimp only
  rw [ite_bool_false (by rw [hEmp, hAdm]; rfl), hDstTy]
  dsimp only
  rw [hArgs]
  dsimp only
  rw [hLive]
  cases slot with
  | dead => exact False.elim (hNeDead rfl)
  | immediate _ | indirect _ | partialTuple _ | movedEnumDiscr _ =>
    dsimp only
    rw [hFault]
    rfl

/-- Executing `ptrIsAlignedBody reqMut pointee` in Profile v2 on a provenance
pointer into a sufficiently aligned allocation returns
`specAlignedTo p.offsetBytes.toNat lay.alignLog2` with unchanged `cm`. -/
theorem ptrIsAligned_prov_exec (cm : CallerMemory) (reqMut : Mutability)
    (pointee : MirTy) (p : PtrVal) (aid : AllocId) (a : Allocation)
    (lay : LayoutData)
    (hCM : validCallerMemory cm = true)
    (hSized : isUnsizedTy pointee = false)
    (hPt : isSupportedV2PointeeTy pointee = true)
    (hSupp : isSupportedV2LocalTy (.rawPtr reqMut pointee) = true)
    (hWidth : IntWidth.beq p.width .isize = true)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid cm.allocations = some a)
    (hAl : lay.alignLog2 ≤ a.alignLog2) :
    PureStdlibResultV2 (ptrIsAlignedBody reqMut pointee)
      { args := [.ptr p], callerMem := cm }
      (.bool (specAlignedTo p.offsetBytes.toNat lay.alignLog2)) := by
  let b := ptrIsAlignedBody reqMut pointee
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy .bool &&
      (isSupportedV2LocalTy (.rawPtr reqMut pointee) && true) = true
    rw [hSupp]; rfl
  have hChkPtr : checkValV2 (.ptr p) (.rawPtr reqMut pointee) = true := by
    unfold checkValV2
    rw [hSized, hWidth]; rfl
  have hArgs : checkArgsMatchV2 [.ptr p]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change checkValV2 (.ptr p) (.rawPtr reqMut pointee) && true = true
    rw [hChkPtr]; rfl
  have hInit := pm_init_ok (body := b) hCM rfl rfl rfl rfl rfl rfl hLocs hArgs
    rfl rfl rfl rfl
  let m0 := pmEntryMem cm b [.ptr p]
  have hEq0 : m0.allocations = cm.allocations :=
    pmEntryMem_allocations_eq cm b [.ptr p]
  have hFindM0 : findAllocation aid m0.allocations = some a := by
    rw [hEq0]; exact hFind
  have hCall : execCoreCallOpWithMemOutcome m0 (.ptrIsAligned reqMut pointee)
      [(.rawPtr reqMut pointee, .ptr p)] .bool =
      .ok (.bool (specAlignedTo p.offsetBytes.toNat lay.alignLog2)) m0 := by
    change (match execCoreCallOp m0 (.ptrIsAligned reqMut pointee)
        [(.rawPtr reqMut pointee, .ptr p)] .bool with
      | .ok v => CoreCallOutcome.ok v m0
      | .error k => .fault k) = _
    rw [coreCall_ptrIsAligned_prov_ok hSized hPt hWidth hLay hAid hFindM0 hAl]
  have hArgOp := pm_evalArg1_copy (bodyLocals := b.locals) (mem := m0) (lid1 := 1)
    (locals := [.immediate none, .immediate (some (.ptr p))]) rfl rfl hSupp
  have hWr : writePlaceV2 b.locals [.immediate none, .immediate (some (.ptr p))]
      m0 ⟨0, []⟩ .bool (.bool (specAlignedTo p.offsetBytes.toNat lay.alignLog2)) =
      .ok ([.immediate (some (.bool
        (specAlignedTo p.offsetBytes.toNat lay.alignLog2))),
        .immediate (some (.ptr p))], m0) :=
    writePlaceV2_immediate_ok rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := pmState cm b m0 1 0
    [.immediate (some (.bool (specAlignedTo p.offsetBytes.toNat lay.alignLog2))),
     .immediate (some (.ptr p))])
  · exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl hArgOp hCall hWr rfl
  apply runsV2_done (out := .returned
    ⟨.bool (specAlignedTo p.offsetBytes.toNat lay.alignLog2), cm⟩)
  · exact pm_return_unchanged_ok hCM hEq0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Executing `ptrReadUnalignedBody reqMut (.int w s)` at arbitrary byte
offset `p.offsetBytes.toNat` of a live caller allocation returns the decoded
scalar with unchanged caller memory. -/
theorem ptrReadUnaligned_int_exec (cm : CallerMemory) (reqMut : Mutability)
    (w : IntWidth) (s : Bool) (p : PtrVal) (aid : AllocId) (a : Allocation)
    (raw : List UInt8)
    (hCM : validCallerMemory cm = true)
    (hWidth : IntWidth.beq p.width .isize = true)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid cm.allocations = some a)
    (hLive : a.live = true)
    (hBound : p.offsetBytes.toNat + w.byteSize ≤ a.bytes.length)
    (hInitSlice : initBytes?
      ((a.bytes.drop p.offsetBytes.toNat).take w.byteSize) = some raw)
    (hNoProv : anyByteHasProv
      ((a.bytes.drop p.offsetBytes.toNat).take w.byteSize) = false) :
    PureStdlibResultV2 (ptrReadUnalignedBody reqMut (.int w s))
      { args := [.ptr p], callerMem := cm }
      (.scalar ⟨w, s, BitVec.ofNat 128
        (decodeUInt profileV2TargetEndian raw)⟩) := by
  let b := ptrReadUnalignedBody reqMut (.int w s)
  let ty := MirTy.int w s
  have hSuppTy : isSupportedV2LocalTy ty = true := by
    cases w <;> cases s <;> rfl
  have hSuppPtr := isSupportedV2LocalTy_rawPtr_int reqMut w s
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy ty && (isSupportedV2LocalTy (.rawPtr reqMut ty) && true) = true
    rw [hSuppTy, hSuppPtr]; rfl
  have hChkPtr : checkValV2 (.ptr p) (.rawPtr reqMut ty) = true := by
    unfold checkValV2; rw [show isUnsizedTy ty = false from rfl, hWidth]; rfl
  have hArgs : checkArgsMatchV2 [.ptr p]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change checkValV2 (.ptr p) (.rawPtr reqMut ty) && true = true
    rw [hChkPtr]; rfl
  have hInit := pm_init_ok (body := b) hCM rfl rfl rfl rfl rfl rfl hLocs hArgs
    rfl rfl rfl rfl
  let m0 := pmEntryMem cm b [.ptr p]
  have hEq0 : m0.allocations = cm.allocations :=
    pmEntryMem_allocations_eq cm b [.ptr p]
  have hFindM0 : findAllocation aid m0.allocations = some a := by
    rw [hEq0]; exact hFind
  have hSliceLen :
      ((a.bytes.drop p.offsetBytes.toNat).take w.byteSize).length = w.byteSize :=
    list_take_drop_length_eq a.bytes p.offsetBytes.toNat w.byteSize hBound
  have hChkOut := (decodeVal_int_of_initBytes? profileV2TargetEndian w s
    hSliceLen hInitSlice).2
  let resVal : Val := .scalar ⟨w, s, BitVec.ofNat 128
    (decodeUInt profileV2TargetEndian raw)⟩
  have hCall : execCoreCallOpWithMemOutcome m0 (.ptrReadUnaligned reqMut ty)
      [(.rawPtr reqMut ty, .ptr p)] ty = .ok resVal m0 := by
    change (match execCoreCallOp m0 (.ptrReadUnaligned reqMut ty)
        [(.rawPtr reqMut ty, .ptr p)] ty with
      | .ok v => CoreCallOutcome.ok v m0
      | .error k => .fault k) = _
    rw [coreCall_ptrReadUnaligned_int_ok hWidth hAid hFindM0 hLive hBound
      hInitSlice hNoProv]
  have hArgOp := pm_evalArg1_copy (bodyLocals := b.locals) (mem := m0) (lid1 := 1)
    (locals := [.immediate none, .immediate (some (.ptr p))]) rfl rfl hSuppPtr
  have hWr : writePlaceV2 b.locals [.immediate none, .immediate (some (.ptr p))]
      m0 ⟨0, []⟩ ty resVal =
      .ok ([.immediate (some resVal), .immediate (some (.ptr p))], m0) :=
    writePlaceV2_immediate_ok hChkOut rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := pmState cm b m0 1 0
    [.immediate (some resVal), .immediate (some (.ptr p))])
  · exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl hArgOp hCall hWr rfl
  apply runsV2_done (out := .returned ⟨resVal, cm⟩)
  · exact pm_return_unchanged_ok hCM hEq0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Negative soundness / UB witness: `ptrReadUnalignedBody` on a null pointer
faults with `.fault .undefined` (`¬ WellFormedV2`). -/
theorem ptrReadUnaligned_null_ub (cm : CallerMemory) (reqMut : Mutability)
    (w : IntWidth) (s : Bool) (hCM : validCallerMemory cm = true) :
    ReachesResultV2 (stdlibProg (ptrReadUnalignedBody reqMut (.int w s)))
      { args := [.ptr ⟨none, 0, .isize⟩], callerMem := cm }
      (.fault .undefined) ∧
    ¬ WellFormedV2 (stdlibProg (ptrReadUnalignedBody reqMut (.int w s)))
      { args := [.ptr ⟨none, 0, .isize⟩], callerMem := cm } := by
  let b := ptrReadUnalignedBody reqMut (.int w s)
  let ty := MirTy.int w s
  let nullPtr : PtrVal := ⟨none, 0, .isize⟩
  have hSuppTy : isSupportedV2LocalTy ty = true := by
    cases w <;> cases s <;> rfl
  have hSuppPtr := isSupportedV2LocalTy_rawPtr_int reqMut w s
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy ty &&
      (isSupportedV2LocalTy (.rawPtr reqMut ty) && true) = true
    rw [hSuppTy, hSuppPtr]; rfl
  have hArgs : checkArgsMatchV2 [.ptr nullPtr]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change checkValV2 (.ptr nullPtr) (.rawPtr reqMut ty) && true = true
    unfold checkValV2
    rw [show isUnsizedTy ty = false from rfl]
    rfl
  have hInit := pm_init_ok (body := b)
    (locs := [.immediate none, .immediate (some (.ptr nullPtr))])
    hCM rfl rfl rfl rfl rfl rfl hLocs hArgs rfl rfl rfl rfl
  let m0 := pmEntryMem cm b [.ptr nullPtr]
  have hFault : execCoreCallOpWithMemOutcome m0 (.ptrReadUnaligned reqMut ty)
      [(.rawPtr reqMut ty, .ptr nullPtr)] ty = .fault .undefined := by
    change (match execCoreCallOp m0 (.ptrReadUnaligned reqMut ty)
        [(.rawPtr reqMut ty, .ptr nullPtr)] ty with
      | .ok v => CoreCallOutcome.ok v m0
      | .error k => .fault k) = _
    rw [coreCall_ptrReadUnaligned_null_err rfl (isSupportedV2PointeeTy_int w s)
      (layoutOfTyV2_int w s)]
  have hArgOp := pm_evalArg1_copy (bodyLocals := b.locals) (mem := m0) (lid1 := 1)
    (locals := [.immediate none, .immediate (some (.ptr nullPtr))]) rfl rfl hSuppPtr
  have hStep : evalStepV2 (stdlibProg b)
      (pmState cm b m0 0 0 [.immediate none, .immediate (some (.ptr nullPtr))]) =
      .fault .undefined :=
    pm_coreCall_fault (body := b) (cm := cm) (m := m0)
      (l := [.immediate none, .immediate (some (.ptr nullPtr))])
      (slot := .immediate none)
      rfl rfl rfl rfl rfl rfl hArgOp rfl (fun h => by cases h) hFault
  have hReach : ReachesResultV2 (stdlibProg b)
      { args := [.ptr nullPtr], callerMem := cm } (.fault .undefined) := by
    unfold ReachesResultV2
    rw [hInit]
    exact ⟨pmState cm b m0 0 0 [.immediate none, .immediate (some (.ptr nullPtr))],
      ReachesV2.refl _, ⟨0, rfl, hStep⟩⟩
  exact ⟨hReach, fun hWf => hWf.2 .undefined hReach⟩

/-- Executing `ptrWriteUnalignedBody (.int w s)` at arbitrary byte offset
`p.offsetBytes.toNat` of a live mutable allocation `aid` updates `a` with
`specReplaceBytesAlloc` and exposes the updated buffer in `CallerMemory`. -/
theorem ptrWriteUnaligned_int_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (p : PtrVal) (aid : AllocId) (a : Allocation) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hWidth : IntWidth.beq p.width .isize = true)
    (hChk : checkValV2 (.scalar sv) (.int w s) = true)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid cm.allocations = some a)
    (hLive : a.live = true)
    (hMut : a.mutability = .mut)
    (hBound : p.offsetBytes.toNat + w.byteSize ≤ a.bytes.length) :
    let bs := (encodeUInt profileV2TargetEndian w.byteSize sv.bits.toNat).map
      (fun b => AllocByte.init b none)
    let a' := specReplaceBytesAlloc a p.offsetBytes.toNat bs
    PtrMemResultV2 (ptrWriteUnalignedBody (.int w s))
      { args := [.ptr p, .scalar sv], callerMem := cm }
      .unit ⟨replaceAllocation a' cm.allocations⟩ := by
  let b := ptrWriteUnalignedBody (.int w s)
  let ty := MirTy.int w s
  let bs := (encodeUInt profileV2TargetEndian w.byteSize sv.bits.toNat).map
    (fun byte => AllocByte.init byte none)
  let a' := specReplaceBytesAlloc a p.offsetBytes.toNat bs
  have hSuppTy : isSupportedV2LocalTy ty = true := by
    cases w <;> cases s <;> rfl
  have hSuppPtr := isSupportedV2LocalTy_rawPtr_int .mut w s
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy .unit &&
      (isSupportedV2LocalTy (.rawPtr .mut ty) &&
        (isSupportedV2LocalTy ty && true)) = true
    rw [hSuppPtr, hSuppTy]; rfl
  have hChkPtr : checkValV2 (.ptr p) (.rawPtr .mut ty) = true := by
    unfold checkValV2; rw [show isUnsizedTy ty = false from rfl, hWidth]; rfl
  have hArgs : checkArgsMatchV2 [.ptr p, .scalar sv]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change checkValV2 (.ptr p) (.rawPtr .mut ty) &&
      (checkValV2 (.scalar sv) ty && true) = true
    rw [hChkPtr, hChk]; rfl
  have hInit := pm_init_ok (body := b)
    (locs := [.immediate (some .unit), .immediate (some (.ptr p)),
      .immediate (some (.scalar sv))])
    hCM rfl rfl rfl rfl rfl rfl hLocs hArgs rfl rfl rfl rfl
  let m0 := pmEntryMem cm b [.ptr p, .scalar sv]
  have hEq0 : m0.allocations = cm.allocations :=
    pmEntryMem_allocations_eq cm b [.ptr p, .scalar sv]
  have hFindM0 : findAllocation aid m0.allocations = some a := by
    rw [hEq0]; exact hFind
  let m1 : MemoryState :=
    { nextAllocId := m0.nextAllocId
      allocations := replaceAllocation a' cm.allocations }
  have hCall : execCoreCallOpWithMemOutcome m0 (.ptrWriteUnaligned ty)
      [(.rawPtr .mut ty, .ptr p), (ty, .scalar sv)] .unit = .ok .unit m1 := by
    have hDisp : execCoreCallOpWithMemOutcome m0 (.ptrWriteUnaligned ty)
        [(.rawPtr .mut ty, .ptr p), (ty, .scalar sv)] .unit =
        CoreCallOutcome.ofExcept (execCoreContractOpInfallible m0
          (.ptrWriteUnaligned ty)
          [(.rawPtr .mut ty, .ptr p), (ty, .scalar sv)] .unit) := rfl
    rw [hDisp, coreCall_ptrWriteUnaligned_int_ok hWidth hChk hAid hFindM0 hLive
      hMut hBound, hEq0]
    rfl
  have hArgOp0 := pm_evalArg2_copy (bodyLocals := b.locals) (mem := m0)
    (lid1 := 1) (lid2 := 2)
    (locals := [.immediate (some .unit), .immediate (some (.ptr p)),
      .immediate (some (.scalar sv))]) rfl rfl hSuppPtr rfl rfl hSuppTy
  have hWr : writePlaceV2 b.locals
      [.immediate (some .unit), .immediate (some (.ptr p)),
       .immediate (some (.scalar sv))] m1 ⟨0, []⟩ .unit .unit =
      .ok ([.immediate (some .unit), .immediate (some (.ptr p)),
        .immediate (some (.scalar sv))], m1) :=
    writePlaceV2_immediate_ok rfl rfl rfl
  apply pm_result_of_runs hInit
  apply runsV2_step (s' := pmState cm b m1 1 0
    [.immediate (some .unit), .immediate (some (.ptr p)),
     .immediate (some (.scalar sv))])
  · exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl hArgOp0 hCall hWr rfl
  apply runsV2_done (out := .returned
    ⟨.unit, ⟨replaceAllocation a' cm.allocations⟩⟩)
  · exact pm_return_replaced_ok hCM
      (by have hId := findAllocation_allocId_eq hFind; exact hId) ⟨a, hFind⟩
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Negative soundness / UB witness: `ptrWriteUnalignedBody` into a `.shared`
allocation faults with `.fault .undefined` (`¬ WellFormedV2`). -/
theorem ptrWriteUnaligned_readonly_ub (cm : CallerMemory) (w : IntWidth)
    (s : Bool) (p : PtrVal) (aid : AllocId) (a : Allocation) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hWidth : IntWidth.beq p.width .isize = true)
    (hChk : checkValV2 (.scalar sv) (.int w s) = true)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid cm.allocations = some a)
    (hLive : a.live = true)
    (hShared : a.mutability = .shared)
    (hBound : p.offsetBytes.toNat + w.byteSize ≤ a.bytes.length) :
    ReachesResultV2 (stdlibProg (ptrWriteUnalignedBody (.int w s)))
      { args := [.ptr p, .scalar sv], callerMem := cm } (.fault .undefined) ∧
    ¬ WellFormedV2 (stdlibProg (ptrWriteUnalignedBody (.int w s)))
      { args := [.ptr p, .scalar sv], callerMem := cm } := by
  let b := ptrWriteUnalignedBody (.int w s)
  let ty := MirTy.int w s
  have hSuppTy : isSupportedV2LocalTy ty = true := by
    cases w <;> cases s <;> rfl
  have hSuppPtr := isSupportedV2LocalTy_rawPtr_int .mut w s
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy .unit &&
      (isSupportedV2LocalTy (.rawPtr .mut ty) &&
        (isSupportedV2LocalTy ty && true)) = true
    rw [hSuppPtr, hSuppTy]; rfl
  have hChkPtr : checkValV2 (.ptr p) (.rawPtr .mut ty) = true := by
    unfold checkValV2; rw [show isUnsizedTy ty = false from rfl, hWidth]; rfl
  have hArgs : checkArgsMatchV2 [.ptr p, .scalar sv]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change checkValV2 (.ptr p) (.rawPtr .mut ty) &&
      (checkValV2 (.scalar sv) ty && true) = true
    rw [hChkPtr, hChk]; rfl
  have hInit := pm_init_ok (body := b)
    (locs := [.immediate (some .unit), .immediate (some (.ptr p)),
      .immediate (some (.scalar sv))])
    hCM rfl rfl rfl rfl rfl rfl hLocs hArgs rfl rfl rfl rfl
  let m0 := pmEntryMem cm b [.ptr p, .scalar sv]
  have hEq0 : m0.allocations = cm.allocations :=
    pmEntryMem_allocations_eq cm b [.ptr p, .scalar sv]
  have hFindM0 : findAllocation aid m0.allocations = some a := by
    rw [hEq0]; exact hFind
  have hFault : execCoreCallOpWithMemOutcome m0 (.ptrWriteUnaligned ty)
      [(.rawPtr .mut ty, .ptr p), (ty, .scalar sv)] .unit =
      .fault .undefined := by
    have hDisp : execCoreCallOpWithMemOutcome m0 (.ptrWriteUnaligned ty)
        [(.rawPtr .mut ty, .ptr p), (ty, .scalar sv)] .unit =
        CoreCallOutcome.ofExcept (execCoreContractOpInfallible m0
          (.ptrWriteUnaligned ty)
          [(.rawPtr .mut ty, .ptr p), (ty, .scalar sv)] .unit) := rfl
    rw [hDisp, coreCall_ptrWriteUnaligned_readonly_err hWidth hChk hAid hFindM0
      hLive hShared hBound]
    rfl
  have hArgOp := pm_evalArg2_copy (bodyLocals := b.locals) (mem := m0)
    (lid1 := 1) (lid2 := 2)
    (locals := [.immediate (some .unit), .immediate (some (.ptr p)),
      .immediate (some (.scalar sv))]) rfl rfl hSuppPtr rfl rfl hSuppTy
  have hStep : evalStepV2 (stdlibProg b)
      (pmState cm b m0 0 0
        [.immediate (some .unit), .immediate (some (.ptr p)),
         .immediate (some (.scalar sv))]) = .fault .undefined :=
    pm_coreCall_fault (body := b) (cm := cm) (m := m0)
      (l := [.immediate (some .unit), .immediate (some (.ptr p)),
        .immediate (some (.scalar sv))])
      (slot := .immediate (some .unit))
      rfl rfl rfl rfl rfl rfl hArgOp rfl (fun h => by cases h) hFault
  have hReach : ReachesResultV2 (stdlibProg b)
      { args := [.ptr p, .scalar sv], callerMem := cm } (.fault .undefined) := by
    unfold ReachesResultV2
    rw [hInit]
    exact ⟨pmState cm b m0 0 0
      [.immediate (some .unit), .immediate (some (.ptr p)),
       .immediate (some (.scalar sv))], ReachesV2.refl _, ⟨0, rfl, hStep⟩⟩
  exact ⟨hReach, fun hWf => hWf.2 .undefined hReach⟩

/-- Executing `ptrCopyNonoverlappingBody srcMut elem` on non-overlapping,
aligned, provenance-free ranges updates destination allocation `dAid` in
`CallerMemory` cleanly via `PtrMemResultV2`. -/
theorem ptrCopyNonoverlapping_exec (cm : CallerMemory) (srcMut : Mutability)
    (elem : MirTy) (lay : LayoutData) (srcPtr dstPtr : PtrVal)
    (sAid dAid : AllocId) (srcAlloc dstAlloc : Allocation)
    (countSv : ScalarVal) (count : Nat)
    (hCM : validCallerMemory cm = true)
    (hSized : isUnsizedTy elem = false)
    (hPt : isSupportedV2PointeeTy elem = true)
    (hSuppS : isSupportedV2LocalTy (.rawPtr srcMut elem) = true)
    (hSuppD : isSupportedV2LocalTy (.rawPtr .mut elem) = true)
    (hSW : IntWidth.beq srcPtr.width .isize = true)
    (hDW : IntWidth.beq dstPtr.width .isize = true)
    (hChkCnt : checkValV2 (.scalar countSv) (.int .isize false) = true)
    (hCount : count = (truncateBits .isize countSv.bits).toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hBoundTot : count * lay.size < isizeMaxBytes)
    (hTotPos : 0 < count * lay.size)
    (hSAid : srcPtr.allocId = some sAid)
    (hDAid : dstPtr.allocId = some dAid)
    (hDisj : sAid ≠ dAid ∨
      specRangesDisjoint srcPtr.offsetBytes.toNat dstPtr.offsetBytes.toNat
        (count * lay.size) = true)
    (hSFind : findAllocation sAid cm.allocations = some srcAlloc)
    (hSLive : srcAlloc.live = true)
    (hSBound : srcPtr.offsetBytes.toNat + count * lay.size ≤
      srcAlloc.bytes.length)
    (hSAl : isAligned srcAlloc srcPtr.offsetBytes.toNat lay.alignLog2 = true)
    (hNoProv : anyByteHasProv ((srcAlloc.bytes.drop
      srcPtr.offsetBytes.toNat).take (count * lay.size)) = false)
    (hDFind : findAllocation dAid cm.allocations = some dstAlloc)
    (hDLive : dstAlloc.live = true)
    (hDMut : dstAlloc.mutability = .mut)
    (hDBound : dstPtr.offsetBytes.toNat + count * lay.size ≤
      dstAlloc.bytes.length)
    (hDAl : isAligned dstAlloc dstPtr.offsetBytes.toNat lay.alignLog2 = true) :
    let slice := (srcAlloc.bytes.drop srcPtr.offsetBytes.toNat).take
      (count * lay.size)
    let dst' := specReplaceBytesAlloc dstAlloc dstPtr.offsetBytes.toNat slice
    PtrMemResultV2 (ptrCopyNonoverlappingBody srcMut elem)
      { args := [.ptr srcPtr, .ptr dstPtr, .scalar countSv], callerMem := cm }
      .unit ⟨replaceAllocation dst' cm.allocations⟩ := by
  let b := ptrCopyNonoverlappingBody srcMut elem
  let slice := (srcAlloc.bytes.drop srcPtr.offsetBytes.toNat).take
    (count * lay.size)
  let dst' := specReplaceBytesAlloc dstAlloc dstPtr.offsetBytes.toNat slice
  have hSuppIsize : isSupportedV2LocalTy (.int .isize false) = true := rfl
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy .unit &&
      (isSupportedV2LocalTy (.rawPtr srcMut elem) &&
        (isSupportedV2LocalTy (.rawPtr .mut elem) &&
          (isSupportedV2LocalTy (.int .isize false) && true))) = true
    rw [hSuppS, hSuppD]; rfl
  have hChkS : checkValV2 (.ptr srcPtr) (.rawPtr srcMut elem) = true := by
    unfold checkValV2; rw [hSized, hSW]; rfl
  have hChkD : checkValV2 (.ptr dstPtr) (.rawPtr .mut elem) = true := by
    unfold checkValV2; rw [hSized, hDW]; rfl
  have hArgs : checkArgsMatchV2 [.ptr srcPtr, .ptr dstPtr, .scalar countSv]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change checkValV2 (.ptr srcPtr) (.rawPtr srcMut elem) &&
      (checkValV2 (.ptr dstPtr) (.rawPtr .mut elem) &&
        (checkValV2 (.scalar countSv) (.int .isize false) && true)) = true
    rw [hChkS, hChkD, hChkCnt]; rfl
  have hInit := pm_init_ok (body := b)
    (locs := [.immediate (some .unit), .immediate (some (.ptr srcPtr)),
      .immediate (some (.ptr dstPtr)), .immediate (some (.scalar countSv))])
    hCM rfl rfl rfl rfl rfl rfl hLocs hArgs rfl rfl rfl rfl
  let m0 := pmEntryMem cm b [.ptr srcPtr, .ptr dstPtr, .scalar countSv]
  have hEq0 : m0.allocations = cm.allocations :=
    pmEntryMem_allocations_eq cm b [.ptr srcPtr, .ptr dstPtr, .scalar countSv]
  have hSFindM0 : findAllocation sAid m0.allocations = some srcAlloc := by
    rw [hEq0]; exact hSFind
  have hDFindM0 : findAllocation dAid m0.allocations = some dstAlloc := by
    rw [hEq0]; exact hDFind
  let m1 : MemoryState :=
    { nextAllocId := m0.nextAllocId
      allocations := replaceAllocation dst' cm.allocations }
  have hCall : execCoreCallOpWithMemOutcome m0
      (.ptrCopyNonoverlapping srcMut elem)
      [(.rawPtr srcMut elem, .ptr srcPtr),
       (.rawPtr .mut elem, .ptr dstPtr),
       (.int .isize false, .scalar countSv)] .unit = .ok .unit m1 := by
    have hDisp : execCoreCallOpWithMemOutcome m0
        (.ptrCopyNonoverlapping srcMut elem)
        [(.rawPtr srcMut elem, .ptr srcPtr),
         (.rawPtr .mut elem, .ptr dstPtr),
         (.int .isize false, .scalar countSv)] .unit =
        CoreCallOutcome.ofExcept (execCoreContractOpInfallible m0
          (.ptrCopyNonoverlapping srcMut elem)
          [(.rawPtr srcMut elem, .ptr srcPtr),
           (.rawPtr .mut elem, .ptr dstPtr),
           (.int .isize false, .scalar countSv)] .unit) := rfl
    rw [hDisp, coreCall_ptrCopyNonoverlapping_ok hSized hPt hSW hDW hChkCnt
      hCount hLay hBoundTot hTotPos hSAid hDAid hDisj hSFindM0 hSLive hSBound
      hSAl hNoProv hDFindM0 hDLive hDMut hDBound hDAl, hEq0]
    rfl
  have hArgOp := pm_evalArg3_copy (bodyLocals := b.locals) (mem := m0)
    (lid1 := 1) (lid2 := 2) (lid3 := 3)
    (locals := [.immediate (some .unit), .immediate (some (.ptr srcPtr)),
      .immediate (some (.ptr dstPtr)), .immediate (some (.scalar countSv))])
    rfl rfl hSuppS rfl rfl hSuppD rfl rfl hSuppIsize
  have hWr : writePlaceV2 b.locals
      [.immediate (some .unit), .immediate (some (.ptr srcPtr)),
       .immediate (some (.ptr dstPtr)), .immediate (some (.scalar countSv))]
      m1 ⟨0, []⟩ .unit .unit =
      .ok ([.immediate (some .unit), .immediate (some (.ptr srcPtr)),
        .immediate (some (.ptr dstPtr)), .immediate (some (.scalar countSv))],
        m1) :=
    writePlaceV2_immediate_ok rfl rfl rfl
  apply pm_result_of_runs hInit
  apply runsV2_step (s' := pmState cm b m1 1 0
    [.immediate (some .unit), .immediate (some (.ptr srcPtr)),
     .immediate (some (.ptr dstPtr)), .immediate (some (.scalar countSv))])
  · exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl hArgOp hCall hWr rfl
  apply runsV2_done (out := .returned
    ⟨.unit, ⟨replaceAllocation dst' cm.allocations⟩⟩)
  · exact pm_return_replaced_ok hCM
      (by have hId := findAllocation_allocId_eq hDFind; exact hId)
      ⟨dstAlloc, hDFind⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Executing `ptrCopyFromNonoverlappingBody elem` with destination-first
argument order `(dst, src, count)` updates destination allocation `dAid` in
`CallerMemory` cleanly via `PtrMemResultV2`. -/
theorem ptrCopyFromNonoverlapping_exec (cm : CallerMemory) (elem : MirTy)
    (lay : LayoutData) (srcPtr dstPtr : PtrVal) (sAid dAid : AllocId)
    (srcAlloc dstAlloc : Allocation) (countSv : ScalarVal) (count : Nat)
    (hCM : validCallerMemory cm = true)
    (hSized : isUnsizedTy elem = false)
    (hPt : isSupportedV2PointeeTy elem = true)
    (hSuppD : isSupportedV2LocalTy (.rawPtr .mut elem) = true)
    (hSuppS : isSupportedV2LocalTy (.rawPtr .shared elem) = true)
    (hSW : IntWidth.beq srcPtr.width .isize = true)
    (hDW : IntWidth.beq dstPtr.width .isize = true)
    (hChkCnt : checkValV2 (.scalar countSv) (.int .isize false) = true)
    (hCount : count = (truncateBits .isize countSv.bits).toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hBoundTot : count * lay.size < isizeMaxBytes)
    (hTotPos : 0 < count * lay.size)
    (hSAid : srcPtr.allocId = some sAid)
    (hDAid : dstPtr.allocId = some dAid)
    (hDisj : sAid ≠ dAid ∨
      specRangesDisjoint srcPtr.offsetBytes.toNat dstPtr.offsetBytes.toNat
        (count * lay.size) = true)
    (hSFind : findAllocation sAid cm.allocations = some srcAlloc)
    (hSLive : srcAlloc.live = true)
    (hSBound : srcPtr.offsetBytes.toNat + count * lay.size ≤
      srcAlloc.bytes.length)
    (hSAl : isAligned srcAlloc srcPtr.offsetBytes.toNat lay.alignLog2 = true)
    (hNoProv : anyByteHasProv ((srcAlloc.bytes.drop
      srcPtr.offsetBytes.toNat).take (count * lay.size)) = false)
    (hDFind : findAllocation dAid cm.allocations = some dstAlloc)
    (hDLive : dstAlloc.live = true)
    (hDMut : dstAlloc.mutability = .mut)
    (hDBound : dstPtr.offsetBytes.toNat + count * lay.size ≤
      dstAlloc.bytes.length)
    (hDAl : isAligned dstAlloc dstPtr.offsetBytes.toNat lay.alignLog2 = true) :
    let slice := (srcAlloc.bytes.drop srcPtr.offsetBytes.toNat).take
      (count * lay.size)
    let dst' := specReplaceBytesAlloc dstAlloc dstPtr.offsetBytes.toNat slice
    PtrMemResultV2 (ptrCopyFromNonoverlappingBody elem)
      { args := [.ptr dstPtr, .ptr srcPtr, .scalar countSv], callerMem := cm }
      .unit ⟨replaceAllocation dst' cm.allocations⟩ := by
  let b := ptrCopyFromNonoverlappingBody elem
  let slice := (srcAlloc.bytes.drop srcPtr.offsetBytes.toNat).take
    (count * lay.size)
  let dst' := specReplaceBytesAlloc dstAlloc dstPtr.offsetBytes.toNat slice
  have hSuppIsize : isSupportedV2LocalTy (.int .isize false) = true := rfl
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy .unit &&
      (isSupportedV2LocalTy (.rawPtr .mut elem) &&
        (isSupportedV2LocalTy (.rawPtr .shared elem) &&
          (isSupportedV2LocalTy (.int .isize false) && true))) = true
    rw [hSuppD, hSuppS]; rfl
  have hChkD : checkValV2 (.ptr dstPtr) (.rawPtr .mut elem) = true := by
    unfold checkValV2; rw [hSized, hDW]; rfl
  have hChkS : checkValV2 (.ptr srcPtr) (.rawPtr .shared elem) = true := by
    unfold checkValV2; rw [hSized, hSW]; rfl
  have hArgs : checkArgsMatchV2 [.ptr dstPtr, .ptr srcPtr, .scalar countSv]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change checkValV2 (.ptr dstPtr) (.rawPtr .mut elem) &&
      (checkValV2 (.ptr srcPtr) (.rawPtr .shared elem) &&
        (checkValV2 (.scalar countSv) (.int .isize false) && true)) = true
    rw [hChkD, hChkS, hChkCnt]; rfl
  have hInit := pm_init_ok (body := b)
    (locs := [.immediate (some .unit), .immediate (some (.ptr dstPtr)),
      .immediate (some (.ptr srcPtr)), .immediate (some (.scalar countSv))])
    hCM rfl rfl rfl rfl rfl rfl hLocs hArgs rfl rfl rfl rfl
  let m0 := pmEntryMem cm b [.ptr dstPtr, .ptr srcPtr, .scalar countSv]
  have hEq0 : m0.allocations = cm.allocations :=
    pmEntryMem_allocations_eq cm b [.ptr dstPtr, .ptr srcPtr, .scalar countSv]
  have hSFindM0 : findAllocation sAid m0.allocations = some srcAlloc := by
    rw [hEq0]; exact hSFind
  have hDFindM0 : findAllocation dAid m0.allocations = some dstAlloc := by
    rw [hEq0]; exact hDFind
  let m1 : MemoryState :=
    { nextAllocId := m0.nextAllocId
      allocations := replaceAllocation dst' cm.allocations }
  have hCall : execCoreCallOpWithMemOutcome m0
      (.ptrCopyFromNonoverlapping elem)
      [(.rawPtr .mut elem, .ptr dstPtr),
       (.rawPtr .shared elem, .ptr srcPtr),
       (.int .isize false, .scalar countSv)] .unit = .ok .unit m1 := by
    have hDisp : execCoreCallOpWithMemOutcome m0
        (.ptrCopyFromNonoverlapping elem)
        [(.rawPtr .mut elem, .ptr dstPtr),
         (.rawPtr .shared elem, .ptr srcPtr),
         (.int .isize false, .scalar countSv)] .unit =
        CoreCallOutcome.ofExcept (execCoreContractOpInfallible m0
          (.ptrCopyFromNonoverlapping elem)
          [(.rawPtr .mut elem, .ptr dstPtr),
           (.rawPtr .shared elem, .ptr srcPtr),
           (.int .isize false, .scalar countSv)] .unit) := rfl
    rw [hDisp, coreCall_ptrCopyFromNonoverlapping_ok hSized hPt hSW hDW hChkCnt
      hCount hLay hBoundTot hTotPos hSAid hDAid hDisj hSFindM0 hSLive hSBound
      hSAl hNoProv hDFindM0 hDLive hDMut hDBound hDAl, hEq0]
    rfl
  have hArgOp := pm_evalArg3_copy (bodyLocals := b.locals) (mem := m0)
    (lid1 := 1) (lid2 := 2) (lid3 := 3)
    (locals := [.immediate (some .unit), .immediate (some (.ptr dstPtr)),
      .immediate (some (.ptr srcPtr)), .immediate (some (.scalar countSv))])
    rfl rfl hSuppD rfl rfl hSuppS rfl rfl hSuppIsize
  have hWr : writePlaceV2 b.locals
      [.immediate (some .unit), .immediate (some (.ptr dstPtr)),
       .immediate (some (.ptr srcPtr)), .immediate (some (.scalar countSv))]
      m1 ⟨0, []⟩ .unit .unit =
      .ok ([.immediate (some .unit), .immediate (some (.ptr dstPtr)),
        .immediate (some (.ptr srcPtr)), .immediate (some (.scalar countSv))],
        m1) :=
    writePlaceV2_immediate_ok rfl rfl rfl
  apply pm_result_of_runs hInit
  apply runsV2_step (s' := pmState cm b m1 1 0
    [.immediate (some .unit), .immediate (some (.ptr dstPtr)),
     .immediate (some (.ptr srcPtr)), .immediate (some (.scalar countSv))])
  · exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl hArgOp hCall hWr rfl
  apply runsV2_done (out := .returned
    ⟨.unit, ⟨replaceAllocation dst' cm.allocations⟩⟩)
  · exact pm_return_replaced_ok hCM
      (by have hId := findAllocation_allocId_eq hDFind; exact hId)
      ⟨dstAlloc, hDFind⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Negative soundness / UB witness: same-allocation overlapping
`ptrCopyNonoverlappingBody` faults with `.fault .undefined` (`¬ WellFormedV2`).
-/
theorem ptrCopyNonoverlapping_overlap_ub (cm : CallerMemory)
    (srcMut : Mutability) (elem : MirTy) (lay : LayoutData) (aid : AllocId)
    (sOff dOff : UInt64) (countSv : ScalarVal) (count : Nat)
    (hCM : validCallerMemory cm = true)
    (hSized : isUnsizedTy elem = false)
    (hPt : isSupportedV2PointeeTy elem = true)
    (hSuppS : isSupportedV2LocalTy (.rawPtr srcMut elem) = true)
    (hSuppD : isSupportedV2LocalTy (.rawPtr .mut elem) = true)
    (hChkCnt : checkValV2 (.scalar countSv) (.int .isize false) = true)
    (hCount : count = (truncateBits .isize countSv.bits).toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hBoundTot : count * lay.size < isizeMaxBytes)
    (hTotPos : 0 < count * lay.size)
    (hOverlap : specRangesDisjoint sOff.toNat dOff.toNat (count * lay.size) =
      false) :
    ReachesResultV2 (stdlibProg (ptrCopyNonoverlappingBody srcMut elem))
      { args := [.ptr ⟨some aid, sOff, .isize⟩,
          .ptr ⟨some aid, dOff, .isize⟩, .scalar countSv],
        callerMem := cm } (.fault .undefined) ∧
    ¬ WellFormedV2 (stdlibProg (ptrCopyNonoverlappingBody srcMut elem))
      { args := [.ptr ⟨some aid, sOff, .isize⟩,
          .ptr ⟨some aid, dOff, .isize⟩, .scalar countSv],
        callerMem := cm } := by
  let b := ptrCopyNonoverlappingBody srcMut elem
  let pS : PtrVal := ⟨some aid, sOff, .isize⟩
  let pD : PtrVal := ⟨some aid, dOff, .isize⟩
  have hSuppIsize : isSupportedV2LocalTy (.int .isize false) = true := rfl
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy .unit &&
      (isSupportedV2LocalTy (.rawPtr srcMut elem) &&
        (isSupportedV2LocalTy (.rawPtr .mut elem) &&
          (isSupportedV2LocalTy (.int .isize false) && true))) = true
    rw [hSuppS, hSuppD]; rfl
  have hChkS : checkValV2 (.ptr pS) (.rawPtr srcMut elem) = true := by
    unfold checkValV2; rw [hSized]; rfl
  have hChkD : checkValV2 (.ptr pD) (.rawPtr .mut elem) = true := by
    unfold checkValV2; rw [hSized]; rfl
  have hArgs : checkArgsMatchV2 [.ptr pS, .ptr pD, .scalar countSv]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change checkValV2 (.ptr pS) (.rawPtr srcMut elem) &&
      (checkValV2 (.ptr pD) (.rawPtr .mut elem) &&
        (checkValV2 (.scalar countSv) (.int .isize false) && true)) = true
    rw [hChkS, hChkD, hChkCnt]; rfl
  have hInit := pm_init_ok (body := b)
    (locs := [.immediate (some .unit), .immediate (some (.ptr pS)),
      .immediate (some (.ptr pD)), .immediate (some (.scalar countSv))])
    hCM rfl rfl rfl rfl rfl rfl hLocs hArgs rfl rfl rfl rfl
  let m0 := pmEntryMem cm b [.ptr pS, .ptr pD, .scalar countSv]
  have hFault : execCoreCallOpWithMemOutcome m0
      (.ptrCopyNonoverlapping srcMut elem)
      [(.rawPtr srcMut elem, .ptr pS), (.rawPtr .mut elem, .ptr pD),
       (.int .isize false, .scalar countSv)] .unit = .fault .undefined := by
    have hDisp : execCoreCallOpWithMemOutcome m0
        (.ptrCopyNonoverlapping srcMut elem)
        [(.rawPtr srcMut elem, .ptr pS), (.rawPtr .mut elem, .ptr pD),
         (.int .isize false, .scalar countSv)] .unit =
        CoreCallOutcome.ofExcept (execCoreContractOpInfallible m0
          (.ptrCopyNonoverlapping srcMut elem)
          [(.rawPtr srcMut elem, .ptr pS), (.rawPtr .mut elem, .ptr pD),
           (.int .isize false, .scalar countSv)] .unit) := rfl
    rw [hDisp, coreCall_ptrCopyNonoverlapping_overlap_err hSized hPt hChkCnt
      hCount hLay hBoundTot hTotPos hOverlap]
    rfl
  have hArgOp := pm_evalArg3_copy (bodyLocals := b.locals) (mem := m0)
    (lid1 := 1) (lid2 := 2) (lid3 := 3)
    (locals := [.immediate (some .unit), .immediate (some (.ptr pS)),
      .immediate (some (.ptr pD)), .immediate (some (.scalar countSv))])
    rfl rfl hSuppS rfl rfl hSuppD rfl rfl hSuppIsize
  have hStep : evalStepV2 (stdlibProg b)
      (pmState cm b m0 0 0
        [.immediate (some .unit), .immediate (some (.ptr pS)),
         .immediate (some (.ptr pD)), .immediate (some (.scalar countSv))]) =
      .fault .undefined :=
    pm_coreCall_fault (body := b) (cm := cm) (m := m0)
      (l := [.immediate (some .unit), .immediate (some (.ptr pS)),
        .immediate (some (.ptr pD)), .immediate (some (.scalar countSv))])
      (slot := .immediate (some .unit))
      rfl rfl rfl rfl rfl rfl hArgOp rfl (fun h => by cases h) hFault
  have hReach : ReachesResultV2 (stdlibProg b)
      { args := [.ptr pS, .ptr pD, .scalar countSv], callerMem := cm }
      (.fault .undefined) := by
    unfold ReachesResultV2
    rw [hInit]
    exact ⟨pmState cm b m0 0 0
      [.immediate (some .unit), .immediate (some (.ptr pS)),
       .immediate (some (.ptr pD)), .immediate (some (.scalar countSv))],
      ReachesV2.refl _, ⟨0, rfl, hStep⟩⟩
  exact ⟨hReach, fun hWf => hWf.2 .undefined hReach⟩

/-- Operational round-trip theorem for `unalignedWriteReadBody (.int w s)`:
writing `sv` to an unaligned `*mut T` pointer and immediately reading it back
via `ptrReadUnaligned` returns `.scalar sv` and exposes the updated buffer in
`CallerMemory`. -/
theorem unalignedWriteRead_int_exec (cm : CallerMemory) (w : IntWidth)
    (s : Bool) (p : PtrVal) (aid : AllocId) (a : Allocation) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hWidth : IntWidth.beq p.width .isize = true)
    (hChk : checkValV2 (.scalar sv) (.int w s) = true)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid cm.allocations = some a)
    (hLive : a.live = true)
    (hMut : a.mutability = .mut)
    (hBound : p.offsetBytes.toNat + w.byteSize ≤ a.bytes.length) :
    let bs := (encodeUInt profileV2TargetEndian w.byteSize sv.bits.toNat).map
      (fun b => AllocByte.init b none)
    let a' := specReplaceBytesAlloc a p.offsetBytes.toNat bs
    PtrMemResultV2 (unalignedWriteReadBody (.int w s))
      { args := [.ptr p, .scalar sv], callerMem := cm }
      (.scalar sv) ⟨replaceAllocation a' cm.allocations⟩ := by
  let b := unalignedWriteReadBody (.int w s)
  let ty := MirTy.int w s
  let raw := encodeUInt profileV2TargetEndian w.byteSize sv.bits.toNat
  let bs := raw.map (fun byte => AllocByte.init byte none)
  let a' := specReplaceBytesAlloc a p.offsetBytes.toNat bs
  have hSuppTy : isSupportedV2LocalTy ty = true := by
    cases w <;> cases s <;> rfl
  have hSuppPtr := isSupportedV2LocalTy_rawPtr_int .mut w s
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy ty &&
      (isSupportedV2LocalTy (.rawPtr .mut ty) &&
        (isSupportedV2LocalTy ty && (isSupportedV2LocalTy .unit && true))) = true
    rw [hSuppTy, hSuppPtr]; rfl
  have hChkPtr : checkValV2 (.ptr p) (.rawPtr .mut ty) = true := by
    unfold checkValV2; rw [show isUnsizedTy ty = false from rfl, hWidth]; rfl
  have hArgs : checkArgsMatchV2 [.ptr p, .scalar sv]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change checkValV2 (.ptr p) (.rawPtr .mut ty) &&
      (checkValV2 (.scalar sv) ty && true) = true
    rw [hChkPtr, hChk]; rfl
  have hInit := pm_init_ok (body := b)
    (locs := [.immediate none, .immediate (some (.ptr p)),
      .immediate (some (.scalar sv)), .immediate (some .unit)])
    hCM rfl rfl rfl rfl rfl rfl hLocs hArgs rfl rfl rfl rfl
  let m0 := pmEntryMem cm b [.ptr p, .scalar sv]
  have hEq0 : m0.allocations = cm.allocations :=
    pmEntryMem_allocations_eq cm b [.ptr p, .scalar sv]
  have hFindM0 : findAllocation aid m0.allocations = some a := by
    rw [hEq0]; exact hFind
  let m1 : MemoryState :=
    { nextAllocId := m0.nextAllocId
      allocations := replaceAllocation a' cm.allocations }
  have hCall0 : execCoreCallOpWithMemOutcome m0 (.ptrWriteUnaligned ty)
      [(.rawPtr .mut ty, .ptr p), (ty, .scalar sv)] .unit = .ok .unit m1 := by
    have hDisp : execCoreCallOpWithMemOutcome m0 (.ptrWriteUnaligned ty)
        [(.rawPtr .mut ty, .ptr p), (ty, .scalar sv)] .unit =
        CoreCallOutcome.ofExcept (execCoreContractOpInfallible m0
          (.ptrWriteUnaligned ty)
          [(.rawPtr .mut ty, .ptr p), (ty, .scalar sv)] .unit) := rfl
    rw [hDisp, coreCall_ptrWriteUnaligned_int_ok hWidth hChk hAid hFindM0 hLive
      hMut hBound, hEq0]
    rfl
  have hArgOp0 := pm_evalArg2_copy (bodyLocals := b.locals) (mem := m0)
    (lid1 := 1) (lid2 := 2)
    (locals := [.immediate none, .immediate (some (.ptr p)),
      .immediate (some (.scalar sv)), .immediate (some .unit)]) rfl rfl hSuppPtr
    rfl rfl hSuppTy
  have hWr0 : writePlaceV2 b.locals
      [.immediate none, .immediate (some (.ptr p)),
       .immediate (some (.scalar sv)), .immediate (some .unit)]
      m1 ⟨3, []⟩ .unit .unit =
      .ok ([.immediate none, .immediate (some (.ptr p)),
        .immediate (some (.scalar sv)), .immediate (some .unit)], m1) :=
    writePlaceV2_immediate_ok rfl rfl rfl
  have hReadBack := coreCall_ptrWriteThenReadUnaligned_int_ok (m := m0)
    (reqMut := .mut) hWidth hChk hAid hFindM0 hLive hMut hBound
  have hCall1 : execCoreCallOpWithMemOutcome m1 (.ptrReadUnaligned .mut ty)
      [(.rawPtr .mut ty, .ptr p)] ty = .ok (.scalar sv) m1 := by
    have hWrM := coreCall_ptrWriteUnaligned_int_ok (m := m0) hWidth hChk hAid
      hFindM0 hLive hMut hBound
    dsimp only at hWrM hReadBack
    rw [hWrM] at hReadBack
    dsimp only at hReadBack
    change (match execCoreCallOp
        { nextAllocId := m0.nextAllocId
          allocations := replaceAllocation a' m0.allocations }
        (.ptrReadUnaligned .mut (.int w s))
        [(.rawPtr .mut (.int w s), .ptr p)] (.int w s) with
      | .ok v => CoreCallOutcome.ok v
          { nextAllocId := m0.nextAllocId
            allocations := replaceAllocation a' m0.allocations }
      | .error k => .fault k) = .ok (.scalar sv) m1
    rw [hReadBack, hEq0]
  have hArgOp1 := pm_evalArg1_copy (bodyLocals := b.locals) (mem := m1) (lid1 := 1)
    (locals := [.immediate none, .immediate (some (.ptr p)),
      .immediate (some (.scalar sv)), .immediate (some .unit)]) rfl rfl hSuppPtr
  have hWr1 : writePlaceV2 b.locals
      [.immediate none, .immediate (some (.ptr p)),
       .immediate (some (.scalar sv)), .immediate (some .unit)]
      m1 ⟨0, []⟩ ty (.scalar sv) =
      .ok ([.immediate (some (.scalar sv)), .immediate (some (.ptr p)),
        .immediate (some (.scalar sv)), .immediate (some .unit)], m1) :=
    writePlaceV2_immediate_ok hChk rfl rfl
  apply pm_result_of_runs hInit
  apply runsV2_step (s' := pmState cm b m1 1 0
    [.immediate none, .immediate (some (.ptr p)),
     .immediate (some (.scalar sv)), .immediate (some .unit)])
  · exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl hArgOp0 hCall0 hWr0 rfl
  apply runsV2_step (s' := pmState cm b m1 2 0
    [.immediate (some (.scalar sv)), .immediate (some (.ptr p)),
     .immediate (some (.scalar sv)), .immediate (some .unit)])
  · exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl hArgOp1 hCall1 hWr1 rfl
  apply runsV2_done (out := .returned
    ⟨.scalar sv, ⟨replaceAllocation a' cm.allocations⟩⟩)
  · exact pm_return_replaced_ok hCM
      (by have hId := findAllocation_allocId_eq hFind; exact hId) ⟨a, hFind⟩
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

end Anneal.Stdlib.PtrMemory

end
