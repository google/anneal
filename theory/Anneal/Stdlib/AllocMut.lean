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
public import Anneal.Stdlib.Alloc
public import Anneal.Stdlib.Mem

public section

namespace Anneal.Stdlib.AllocMut

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.Mem Anneal.Stdlib.Alloc

/-!
# Zero-TCB Verified Mutable `Vec` & `Box` Contracts and `Box::clone`
  (`Anneal.Stdlib.AllocMut`)

Pure specifications, direct `AllocContracts` / `CoreCallOp` bridges,
frame/disjointness laws, panic/overflow safety proofs, and operational
Profile v2 models completing the remaining five `AllocContracts` operations
beyond `Anneal.Stdlib.Alloc`:

- `CoreCallOp.vecDerefMut`: `<Vec<T> as DerefMut>::deref_mut` (`&mut [T]`)
- `CoreCallOp.vecIndexMut`: `<Vec<T> as IndexMut<usize>>::index_mut`
  (in-bounds `&mut T` pointer advancement and OOB `.panicked` bounds check)
- `CoreCallOp.vecReserve`: `Vec<T>::reserve(&mut self, additional)` (in-capacity
  and ZST fast paths preserving the buffer, `vecGrowCap` reallocation when
  growing from an empty, unallocated buffer (`len = 0, cap = 0`), and
  `CapacityOverflow` panics)
- `CoreCallOp.boxDerefMut`: `<Box<P> as DerefMut>::deref_mut` for sized
  `Box<T>` and unsized `Box<[T]>`
- `CoreCallOp.boxClone`: `<Box<P> as Clone>::clone` (ZST no-alloc fast path,
  fresh heap allocation + byte copy with distinct allocation `srcAid ≠ newAid`
  for sized `Box<T>` and `Box<[T]>`, and fail-closed rejection for owned
  non-data types such as `Box<[Vec<T>; 0]>`)

Model scope & first-customer note: matches `Trusted.MirSemantics.AllocContracts`
unbounded-heap assumption (`allocHeapBuffer` never models OOM
`handle_alloc_error` aborts); operational wrappers use synthetic
`anneal::stdlib_model::alloc_mut::*` single-call bodies rather than captured
`alloc` or `zerocopy` MIR. Zero TCB files are modified.
-/

/-! ## Local Type-Reflexivity, Bounds, and Allocation-Frame Helpers -/

private theorem am_mirTy_ref_beq_refl (m : Mutability) (pt : MirTy) :
    MirTy.beq (.ref m pt) (.ref m pt) = true := by
  unfold MirTy.beq
  have hm : Mutability.beq m m = true := by cases m <;> rfl
  rw [hm, mirTy_beq_refl pt]
  rfl

private theorem am_mirTy_box_beq_refl (pt : MirTy) :
    MirTy.beq (.box pt) (.box pt) = true := by
  unfold MirTy.beq
  exact mirTy_beq_refl pt

private theorem am_mirTy_slice_beq_refl (elem : MirTy) :
    MirTy.beq (.slice elem) (.slice elem) = true := by
  unfold MirTy.beq
  exact mirTy_beq_refl elem

private theorem am_findAllocation_append_singleton_ne {id : AllocId}
    {a' : Allocation} (hNe : a'.allocId ≠ id) :
    ∀ xs : List Allocation,
      findAllocation id (xs ++ [a']) = findAllocation id xs
  | [] => by
    have hBeqFalse : Nat.beq a'.allocId id = false := by
      cases h : Nat.beq a'.allocId id with
      | false => rfl
      | true =>
        exact False.elim (hNe (nat_eq_of_beq h))
    rw [List.nil_append]
    unfold findAllocation
    rw [ite_bool_false hBeqFalse]
    rfl
  | x :: rest => by
    rw [List.cons_append]
    unfold findAllocation
    cases hEq : Nat.beq x.allocId id with
    | true =>
      rw [ite_bool_true rfl, ite_bool_true rfl]
    | false =>
      rw [ite_bool_false rfl, ite_bool_false rfl]
      change findAllocation id (rest ++ [a']) = findAllocation id rest
      exact am_findAllocation_append_singleton_ne hNe rest

private theorem am_allocHeapBuffer_nextAllocId (m : MemoryState)
    (sz al : Nat) :
    (allocHeapBuffer m sz al).1.nextAllocId = m.nextAllocId + 1 := rfl

private theorem am_allocHeapBuffer_ptr (m : MemoryState) (sz al : Nat) :
    (allocHeapBuffer m sz al).2 = ⟨some m.nextAllocId, 0, .isize⟩ := rfl

private theorem am_allocHeapBuffer_findAllocation_ne {m : MemoryState}
    {sz al : Nat} {id : AllocId} (hNe : m.nextAllocId ≠ id) :
    findAllocation id (allocHeapBuffer m sz al).1.allocations =
      findAllocation id m.allocations :=
  am_findAllocation_append_singleton_ne hNe m.allocations

private theorem am_readVecFromRef_elem {m : MemoryState} {reqMut : Bool}
    {elem : MirTy} {selfPtr : PtrVal} {v : VecModel}
    (hRead : readVecFromRef m reqMut elem selfPtr = .ok v) :
    v.elem = elem := by
  unfold readVecFromRef at hRead
  cases hOwn : isOwnedDataTyV2 elem with
  | false => rw [hOwn] at hRead; cases hRead
  | true =>
    rw [hOwn] at hRead
    dsimp only at hRead
    cases hRef : refValidInMem m
        (if reqMut then Mutability.mut else Mutability.shared)
        (.vec elem) (.ptr selfPtr) with
    | error _ => rw [hRef] at hRead; cases hRead
    | ok u =>
      cases u; rw [hRef] at hRead
      cases hAid : selfPtr.allocId with
      | none => rw [hAid] at hRead; cases hRead
      | some aid =>
        rw [hAid] at hRead
        dsimp only at hRead
        cases hLd : loadIndirectV2 m (.vec elem)
            ⟨aid, selfPtr.offsetBytes.toNat⟩ with
        | error _ => rw [hLd] at hRead; cases hRead
        | ok opt =>
          rw [hLd] at hRead
          cases opt with
          | none => cases hRead
          | some val =>
            cases val with
            | vec bufPtr cap len =>
              dsimp only at hRead
              cases hV : vecValidInMem m reqMut ⟨elem, bufPtr, cap, len⟩ with
              | error _ => rw [hV] at hRead; cases hRead
              | ok u2 =>
                cases u2; rw [hV] at hRead
                injection hRead with hEq
                rw [← hEq]
            | scalar _ | ptr _ | slicePtr _ _ | boxPtr _ _ | rangeTo _
            | rangeFrom _ | range _ _ | optionVal _ | bool _ | char _
            | ordering _ | unit | enumVal _ _ | adtVal _ _ | tuple _
            | array _ | bytes _ => cases hRead

private theorem am_nat_beq_false_of_pos {n : Nat} (h : 0 < n) :
    Nat.beq n 0 = false := by
  cases hb : Nat.beq n 0 with
  | false => rfl
  | true =>
    have h0 := nat_eq_of_beq hb
    rw [h0] at h
    cases h

private theorem am_tyHasHeapHandle_false_of_sizedNoRef :
    ∀ (ty : MirTy), isSizedNoRefV2Ty ty = true → tyHasHeapHandleV2 ty = false
  | .bool => fun _ => rfl
  | .int _ _ => fun _ => rfl
  | .nonZero _ _ => fun _ => rfl
  | .char => fun _ => rfl
  | .ordering => fun _ => rfl
  | .unit => fun _ => rfl
  | .never => fun _ => rfl
  | .enum _ => fun _ => rfl
  | .option inner => fun h => by
    unfold isSizedNoRefV2Ty at h
    cases hi : isSizedNoRefV2Ty inner with
    | false => rw [hi] at h; cases h
    | true => exact am_tyHasHeapHandle_false_of_sizedNoRef inner hi
  | .tuple _ | .array _ _ | .vec _ | .box _ | .ref _ _
  | .rawPtr _ _ | .slice _ | .unsupported | .str
  | .rangeTo _ | .rangeFrom _ | .range _ | .struct_ _ _
  | .recAdt _ _ | .recSelf _ | .adtEnum _ _ => fun h => by cases h

/-! ## Pure Specifications -/

/-- Whether `len + additional` preserves the existing capacity without growth
(`len + additional ≤ cap`). -/
@[expose] def specVecReserveInCap (len cap add : Nat) : Bool :=
  Nat.ble (len + add) cap

/-! ## Direct `AllocContracts` Bridges (`CoreCallOp`) -/

/-- Characterization of trusted `CoreCallOp.vecDerefMut` (`Vec::as_mut_slice`):
returns mutable slice pointer `.slicePtr v.ptr v.len` with memory unchanged. -/
theorem allocCall_vecDerefMut_eq_asMutSlice {m : MemoryState} {elem : MirTy}
    {selfPtr : PtrVal} {v : VecModel}
    (hRead : readVecFromRef m true elem selfPtr = .ok v)
    (hSlice : refValidInMem m .mut (.slice elem)
      (.slicePtr v.ptr v.len) = .ok ()) :
    execAllocCoreCallInfallible m .vecDerefMut
        [(.ref .mut (.vec elem), .ptr selfPtr)] (.ref .mut (.slice elem)) =
      some (.ok (.slicePtr v.ptr v.len, m)) := by
  unfold execAllocCoreCallInfallible evalVecDeref
  dsimp only
  have hNotDst : (!MirTy.beq (.ref .mut (.slice elem))
      (.ref .mut (.slice elem))) = false := by
    rw [am_mirTy_ref_beq_refl .mut (.slice elem)]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc)]
  have hMutT : Mutability.beq .mut .mut = true := rfl
  rw [hMutT, hRead]
  dsimp only
  rw [hSlice]

/-- Fail-closed destination-type check for `CoreCallOp.vecDerefMut` (e.g.,
returning a shared slice `&[elem]` rejects with `.error .unsupported`). -/
theorem allocCall_vecDerefMut_badDst_unsupported (m : MemoryState)
    (elem : MirTy) (selfPtr : PtrVal) (dstTy : MirTy)
    (hBad : MirTy.beq dstTy (.ref .mut (.slice elem)) = false) :
    execAllocCoreCallInfallible m .vecDerefMut
        [(.ref .mut (.vec elem), .ptr selfPtr)] dstTy =
      some (.error .unsupported) := by
  unfold execAllocCoreCallInfallible
  dsimp only
  rw [ite_bool_true (by rw [hBad]; rfl)]

/-- In-bounds characterization of `CoreCallOp.vecIndexMut`: when `idx < v.len`,
returns mutable element pointer `.ptr elemPtr` with unchanged memory. -/
theorem allocCall_vecIndexMut_ok {m : MemoryState} {elem : MirTy}
    {lay : LayoutData} {selfPtr elemPtr : PtrVal} {idxSv : ScalarVal}
    {v : VecModel}
    (hRead : readVecFromRef m true elem selfPtr = .ok v)
    (hLay : layoutOfTyV2 elem = some lay)
    (hLt : (UInt64.ofNat idxSv.bits.toNat).toNat < v.len.toNat)
    (hAdv : ptrAdvanceElem m lay.size v.ptr
      (UInt64.ofNat idxSv.bits.toNat).toNat = .ok elemPtr)
    (hElemRef : refValidInMem m .mut elem (.ptr elemPtr) = .ok ()) :
    execAllocCoreCallOutcome m .vecIndexMut
        [(.ref .mut (.vec elem), .ptr selfPtr),
         (.int .isize false, .scalar idxSv)] (.ref .mut elem) =
      some (.ok (.ptr elemPtr) m) := by
  unfold execAllocCoreCallOutcome evalVecIndexOutcome
  dsimp only
  have hNotDst : (!MirTy.beq (.ref .mut elem) (.ref .mut elem)) = false := by
    rw [am_mirTy_ref_beq_refl .mut elem]; rfl
  have hNotBlt :
      (!Nat.blt (UInt64.ofNat idxSv.bits.toNat).toNat v.len.toNat) = false := by
    rw [(nat_blt_iff _ _).mpr hLt]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc)]
  have hMutT : Mutability.beq .mut .mut = true := rfl
  rw [hMutT, hRead, hLay]
  dsimp only
  rw [hNotBlt, ite_false_of (fun hc => by cases hc), hAdv]
  dsimp only
  rw [hElemRef]

/-- Bounds-check panic law for `CoreCallOp.vecIndexMut`: out-of-bounds index
`v.len.toNat ≤ idx.toNat` panics cleanly (`some .panicked`). -/
theorem allocCall_vecIndexMut_panics_of_ge {m : MemoryState} {elem : MirTy}
    {lay : LayoutData} {selfPtr : PtrVal} {idxSv : ScalarVal} {v : VecModel}
    (hRead : readVecFromRef m true elem selfPtr = .ok v)
    (hLay : layoutOfTyV2 elem = some lay)
    (hGe : v.len.toNat ≤ (UInt64.ofNat idxSv.bits.toNat).toNat) :
    execAllocCoreCallOutcome m .vecIndexMut
        [(.ref .mut (.vec elem), .ptr selfPtr),
         (.int .isize false, .scalar idxSv)] (.ref .mut elem) =
      some .panicked := by
  unfold execAllocCoreCallOutcome evalVecIndexOutcome
  dsimp only
  have hNotDst : (!MirTy.beq (.ref .mut elem) (.ref .mut elem)) = false := by
    rw [am_mirTy_ref_beq_refl .mut elem]; rfl
  have hNotBlt :
      (!Nat.blt (UInt64.ofNat idxSv.bits.toNat).toNat v.len.toNat) = true := by
    rw [(nat_blt_false_iff _ _).mpr hGe]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc)]
  have hMutT : Mutability.beq .mut .mut = true := rfl
  rw [hMutT, hRead, hLay]
  dsimp only
  rw [hNotBlt]
  rfl

/-- Fast-path law for `CoreCallOp.vecReserve`: when `v.len + add ≤ v.cap`
and `v.len + add < 2^64` (with `0 < lay.size`), `evalVecReserveOutcome` does not
reallocate (`v.ptr`, `v.cap`, and `v.len` unchanged), writes `v` back through
`selfPtr`, and frames all allocations distinct from `selfAid`. -/
theorem allocCall_vecReserve_inCap_ok {m m1 : MemoryState} {elem : MirTy}
    {lay : LayoutData} {selfPtr : PtrVal} {selfAid id : AllocId}
    {addSv : ScalarVal} {v : VecModel}
    (hRead : readVecFromRef m true elem selfPtr = .ok v)
    (hLay : layoutOfTyV2 elem = some lay)
    (hNoOv : v.len.toNat + (UInt64.ofNat addSv.bits.toNat).toNat <
      Nat.pow 2 64)
    (hInCap : specVecReserveInCap v.len.toNat v.cap.toNat
      (UInt64.ofNat addSv.bits.toNat).toNat = true)
    (hPosSz : 0 < lay.size)
    (hSelfAid : selfPtr.allocId = some selfAid)
    (hWrSelf : storeIndirectV2 m (.vec elem)
      ⟨selfAid, selfPtr.offsetBytes.toNat⟩ v.toVal = .ok m1)
    (hNeSelf : selfAid ≠ id) :
    execAllocCoreCallOutcome m .vecReserve
        [(.ref .mut (.vec elem), .ptr selfPtr),
         (.int .isize false, .scalar addSv)] .unit =
      some (.ok .unit m1) ∧
    m1.nextAllocId = m.nextAllocId ∧
    findAllocation id m1.allocations = findAllocation id m.allocations := by
  let add := UInt64.ofNat addSv.bits.toNat
  have hLeLen : Nat.ble v.len.toNat (v.len.toNat + add.toNat) = true :=
    Nat.ble_eq_true_of_le (Nat.le_add_right _ _)
  have hNotBleLen : (!Nat.ble v.len.toNat (v.len.toNat + add.toNat)) = false := by
    rw [hLeLen]; rfl
  have hNotSz0 : Nat.beq lay.size 0 = false := am_nat_beq_false_of_pos hPosSz
  have hEns : ensureVecCapacityOutcome m lay v (v.len.toNat + add.toNat) =
      some (.ok (m, v)) := by
    unfold ensureVecCapacityOutcome
    unfold specVecReserveInCap at hInCap
    rw [hNotBleLen, ite_false_of (fun hc => by cases hc), hNotSz0,
      ite_false_of (fun hc => by cases hc), hInCap]
    rfl
  have hNotOv : (!Nat.blt (v.len.toNat + add.toNat) (Nat.pow 2 64)) = false := by
    rw [(nat_blt_iff _ _).mpr hNoOv]; rfl
  have hExec : execAllocCoreCallOutcome m .vecReserve
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar addSv)] .unit =
      some (.ok .unit m1) := by
    unfold execAllocCoreCallOutcome evalVecReserveOutcome
    dsimp only
    rw [hRead, hLay]
    dsimp only
    rw [hNotOv, ite_false_of (fun hc => by cases hc), hEns]
    dsimp only
    unfold unitOutcomeOfExcept writeVecToRef
    rw [hSelfAid]
    dsimp only
    have hVElem := am_readVecFromRef_elem hRead
    rw [hVElem]
    rw [hWrSelf]
    rfl
  have ⟨hNext, hFind⟩ := storeIndirectV2_frame hWrSelf hNeSelf
  exact ⟨hExec, hNext, hFind⟩

/-- ZST fast-path law for `CoreCallOp.vecReserve`: when `lay.size = 0` and
`v.len + add < 2^64`, `evalVecReserveOutcome` neither reallocates nor mutates
`cap`, writing `v` back through `selfPtr` with full framing. -/
theorem allocCall_vecReserve_zst_ok {m m1 : MemoryState} {elem : MirTy}
    {lay : LayoutData} {selfPtr : PtrVal} {selfAid id : AllocId}
    {addSv : ScalarVal} {v : VecModel}
    (hRead : readVecFromRef m true elem selfPtr = .ok v)
    (hLay : layoutOfTyV2 elem = some lay)
    (hZeroSz : lay.size = 0)
    (hNoOv : v.len.toNat + (UInt64.ofNat addSv.bits.toNat).toNat <
      Nat.pow 2 64)
    (hSelfAid : selfPtr.allocId = some selfAid)
    (hWrSelf : storeIndirectV2 m (.vec elem)
      ⟨selfAid, selfPtr.offsetBytes.toNat⟩ v.toVal = .ok m1)
    (hNeSelf : selfAid ≠ id) :
    execAllocCoreCallOutcome m .vecReserve
        [(.ref .mut (.vec elem), .ptr selfPtr),
         (.int .isize false, .scalar addSv)] .unit =
      some (.ok .unit m1) ∧
    m1.nextAllocId = m.nextAllocId ∧
    findAllocation id m1.allocations = findAllocation id m.allocations := by
  let add := UInt64.ofNat addSv.bits.toNat
  have hLeLen : Nat.ble v.len.toNat (v.len.toNat + add.toNat) = true :=
    Nat.ble_eq_true_of_le (Nat.le_add_right _ _)
  have hNotBleLen : (!Nat.ble v.len.toNat (v.len.toNat + add.toNat)) = false := by
    rw [hLeLen]; rfl
  have hSz0 : Nat.beq lay.size 0 = true := by rw [hZeroSz]; rfl
  have hNotOv : (!Nat.blt (v.len.toNat + add.toNat) (Nat.pow 2 64)) = false := by
    rw [(nat_blt_iff _ _).mpr hNoOv]; rfl
  have hEns : ensureVecCapacityOutcome m lay v (v.len.toNat + add.toNat) =
      some (.ok (m, v)) := by
    unfold ensureVecCapacityOutcome
    rw [hNotBleLen, ite_false_of (fun hc => by cases hc), hSz0]
    dsimp only
    rw [hNotOv]
    rfl
  have hExec : execAllocCoreCallOutcome m .vecReserve
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar addSv)] .unit =
      some (.ok .unit m1) := by
    unfold execAllocCoreCallOutcome evalVecReserveOutcome
    dsimp only
    rw [hRead, hLay]
    dsimp only
    rw [hNotOv, ite_false_of (fun hc => by cases hc), hEns]
    dsimp only
    unfold unitOutcomeOfExcept writeVecToRef
    rw [hSelfAid]
    dsimp only
    have hVElem := am_readVecFromRef_elem hRead
    rw [hVElem]
    rw [hWrSelf]
    rfl
  have ⟨hNext, hFind⟩ := storeIndirectV2_frame hWrSelf hNeSelf
  exact ⟨hExec, hNext, hFind⟩

/-- Allocation-preserving reallocation law for `CoreCallOp.vecReserve` from an
empty, unallocated `Vec` (`len = 0` and `cap = 0`): when `0 < add` and
`vecGrowCap` succeeds with `newCap`, allocates `newCap * lay.size` bytes at
`newAid = m.nextAllocId`, stores the new `(newPtr, UInt64.ofNat newCap, 0)`
into `selfPtr`, advances `nextAllocId` by 1, and preserves all allocations
`id ∉ {selfAid, m.nextAllocId}`. -/
theorem allocCall_vecReserve_grow_from_zeroLen_ok {m m2 m3 : MemoryState}
    {elem : MirTy} {lay : LayoutData} {selfPtr : PtrVal}
    {selfAid id : AllocId} {newAid newCap : Nat}
    {addSv : ScalarVal} {v : VecModel}
    (hRead : readVecFromRef m true elem selfPtr = .ok v)
    (hLay : layoutOfTyV2 elem = some lay)
    (hNoOv : v.len.toNat + (UInt64.ofNat addSv.bits.toNat).toNat <
      Nat.pow 2 64)
    (hPosSz : 0 < lay.size)
    (hLen0 : v.len.toNat = 0)
    (hCap0 : v.cap.toNat = 0)
    (hNeed : v.cap.toNat < v.len.toNat + (UInt64.ofNat addSv.bits.toNat).toNat)
    (hGrow : vecGrowCap lay.size v.cap.toNat
      (v.len.toNat + (UInt64.ofNat addSv.bits.toNat).toNat) = some newCap)
    (hAlloc : allocHeapBuffer m (newCap * lay.size) lay.alignLog2 =
      (m2, ⟨some newAid, 0, .isize⟩))
    (hSelfAid : selfPtr.allocId = some selfAid)
    (hWrSelf : storeIndirectV2 m2 (.vec elem)
      ⟨selfAid, selfPtr.offsetBytes.toNat⟩
      (VecModel.toVal
        ⟨v.elem, ⟨some newAid, 0, .isize⟩, UInt64.ofNat newCap, v.len⟩) =
      .ok m3)
    (hNeSelf : selfAid ≠ id)
    (hNeNew : m.nextAllocId ≠ id) :
    execAllocCoreCallOutcome m .vecReserve
        [(.ref .mut (.vec elem), .ptr selfPtr),
         (.int .isize false, .scalar addSv)] .unit =
      some (.ok .unit m3) ∧
    m3.nextAllocId = m.nextAllocId + 1 ∧
    findAllocation id m3.allocations = findAllocation id m.allocations := by
  let add := UInt64.ofNat addSv.bits.toNat
  have hNotOv : (!Nat.blt (v.len.toNat + add.toNat) (Nat.pow 2 64)) = false := by
    rw [(nat_blt_iff _ _).mpr hNoOv]; rfl
  have hLeLen : Nat.ble v.len.toNat (v.len.toNat + add.toNat) = true :=
    Nat.ble_eq_true_of_le (Nat.le_add_right _ _)
  have hNotBleLen : (!Nat.ble v.len.toNat (v.len.toNat + add.toNat)) = false := by
    rw [hLeLen]; rfl
  have hNotSz0 : Nat.beq lay.size 0 = false := am_nat_beq_false_of_pos hPosSz
  have hBleFalse : Nat.ble (v.len.toNat + add.toNat) v.cap.toNat = false := by
    cases hb : Nat.ble (v.len.toNat + add.toNat) v.cap.toNat with
    | false => rfl
    | true =>
      exact False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hb) hNeed)
  have hMul0 : v.len.toNat * lay.size = 0 := by rw [hLen0, Nat.zero_mul]
  have hBeqMul0 : Nat.beq (v.len.toNat * lay.size) 0 = true := by rw [hMul0]; rfl
  have hBeqCap0 : Nat.beq v.cap.toNat 0 = true := by rw [hCap0]; rfl
  have hEns : ensureVecCapacityOutcome m lay v (v.len.toNat + add.toNat) =
      some (.ok (m2, ⟨v.elem, ⟨some newAid, 0, .isize⟩,
        UInt64.ofNat newCap, v.len⟩)) := by
    unfold ensureVecCapacityOutcome
    rw [hNotBleLen, ite_false_of (fun hc => by cases hc), hNotSz0,
      ite_false_of (fun hc => by cases hc), hBleFalse,
      ite_false_of (fun hc => by cases hc), hGrow]
    dsimp only
    rw [hBeqMul0, ite_true_of rfl]
    dsimp only
    rw [hBeqCap0, ite_true_of rfl]
    dsimp only
    rw [hAlloc]
    dsimp only
    rw [ite_true_of rfl]
  have hExec : execAllocCoreCallOutcome m .vecReserve
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar addSv)] .unit =
      some (.ok .unit m3) := by
    unfold execAllocCoreCallOutcome evalVecReserveOutcome
    dsimp only
    rw [hRead, hLay]
    dsimp only
    rw [hNotOv, ite_false_of (fun hc => by cases hc), hEns]
    dsimp only
    unfold unitOutcomeOfExcept writeVecToRef
    rw [hSelfAid]
    dsimp only
    have hVElem := am_readVecFromRef_elem hRead
    rw [hVElem] at hWrSelf
    rw [hVElem, hWrSelf]
    rfl
  have hm2 : m2 = (allocHeapBuffer m (newCap * lay.size) lay.alignLog2).1 := by
    rw [hAlloc]
  have hm2Next : m2.nextAllocId = m.nextAllocId + 1 := by
    rw [hm2, am_allocHeapBuffer_nextAllocId]
  have hm2Find : findAllocation id m2.allocations =
      findAllocation id m.allocations := by
    rw [hm2]
    exact am_allocHeapBuffer_findAllocation_ne hNeNew
  have ⟨hNext, hFind⟩ := storeIndirectV2_frame hWrSelf hNeSelf
  exact ⟨hExec, hNext.trans hm2Next, hFind.trans hm2Find⟩

/-- Sum-overflow panic law for `CoreCallOp.vecReserve`: whenever
`2^64 ≤ v.len.toNat + add.toNat`, `evalVecReserveOutcome` returns
`some .panicked`. -/
theorem allocCall_vecReserve_sumOverflow_panics {m : MemoryState} {elem : MirTy}
    {lay : LayoutData} {selfPtr : PtrVal} {addSv : ScalarVal} {v : VecModel}
    (hRead : readVecFromRef m true elem selfPtr = .ok v)
    (hLay : layoutOfTyV2 elem = some lay)
    (hOv : Nat.pow 2 64 ≤
      v.len.toNat + (UInt64.ofNat addSv.bits.toNat).toNat) :
    execAllocCoreCallOutcome m .vecReserve
        [(.ref .mut (.vec elem), .ptr selfPtr),
         (.int .isize false, .scalar addSv)] .unit =
      some .panicked := by
  unfold execAllocCoreCallOutcome evalVecReserveOutcome
  dsimp only
  have hNotOv :
      (!Nat.blt (v.len.toNat + (UInt64.ofNat addSv.bits.toNat).toNat)
        (Nat.pow 2 64)) = true := by
    rw [(nat_blt_false_iff _ _).mpr hOv]; rfl
  rw [hRead, hLay]
  dsimp only
  rw [hNotOv]
  rfl

/-- Growth-overflow panic law for `CoreCallOp.vecReserve`: whenever
`ensureVecCapacityOutcome` returns `none`, `evalVecReserveOutcome` returns
`some .panicked`. -/
theorem allocCall_vecReserve_growOverflow_panics {m : MemoryState}
    {elem : MirTy} {lay : LayoutData} {selfPtr : PtrVal} {addSv : ScalarVal}
    {v : VecModel}
    (hRead : readVecFromRef m true elem selfPtr = .ok v)
    (hLay : layoutOfTyV2 elem = some lay)
    (hNoOv : v.len.toNat + (UInt64.ofNat addSv.bits.toNat).toNat <
      Nat.pow 2 64)
    (hNone : ensureVecCapacityOutcome m lay v
      (v.len.toNat + (UInt64.ofNat addSv.bits.toNat).toNat) = none) :
    execAllocCoreCallOutcome m .vecReserve
        [(.ref .mut (.vec elem), .ptr selfPtr),
         (.int .isize false, .scalar addSv)] .unit =
      some .panicked := by
  unfold execAllocCoreCallOutcome evalVecReserveOutcome
  dsimp only
  have hNotOv :
      (!Nat.blt (v.len.toNat + (UInt64.ofNat addSv.bits.toNat).toNat)
        (Nat.pow 2 64)) = false := by
    rw [(nat_blt_iff _ _).mpr hNoOv]; rfl
  rw [hRead, hLay]
  dsimp only
  rw [hNotOv, ite_false_of (fun hc => by cases hc), hNone]
  rfl

/-- Characterization of trusted `CoreCallOp.boxDerefMut` on a sized `Box<pt>`:
returns mutable `.ptr b.ptr` with memory unchanged. -/
theorem allocCall_boxDerefMut_sized_ok {m : MemoryState} {pointee : MirTy}
    {selfPtr : PtrVal} {b : BoxModel}
    (hRead : readBoxFromRef m true pointee selfPtr = .ok b)
    (hBpt : b.pointee = pointee) (hBLen : b.len = none)
    (hSized : isUnsizedTy pointee = false)
    (hRef : refValidInMem m .mut pointee (.ptr b.ptr) = .ok ()) :
    execAllocCoreCallInfallible m .boxDerefMut
        [(.ref .mut (.box pointee), .ptr selfPtr)] (.ref .mut pointee) =
      some (.ok (.ptr b.ptr, m)) := by
  unfold execAllocCoreCallInfallible evalBoxDeref
  dsimp only
  have hNotDst : (!MirTy.beq (.ref .mut pointee) (.ref .mut pointee)) =
      false := by
    rw [am_mirTy_ref_beq_refl .mut pointee]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc)]
  have hMutT : Mutability.beq .mut .mut = true := rfl
  rw [hMutT, hRead]
  dsimp only
  rw [hBpt, hBLen]
  cases hMatch : pointee with
  | slice _ | str => rw [hMatch] at hSized; cases hSized
  | bool | int _ _ | nonZero _ _ | unit | never | char | ordering | enum _
  | array _ _ | rawPtr _ _ | ref _ _ | box _ | vec _ | option _
  | rangeTo _ | rangeFrom _ | range _ | tuple _ | struct_ _ _
  | adtEnum _ _ | recAdt _ _ | recSelf _ | unsupported =>
    dsimp only
    rw [← hMatch, hSized, ite_false_of (fun hc => by cases hc)]
    rw [hRef]

/-- Characterization of trusted `CoreCallOp.boxDerefMut` on `Box<[elem]>`:
returns mutable `.slicePtr b.ptr len` with memory unchanged. -/
theorem allocCall_boxDerefMut_slice_ok {m : MemoryState} {elem : MirTy}
    {selfPtr : PtrVal} {b : BoxModel} {len : UInt64}
    (hRead : readBoxFromRef m true (.slice elem) selfPtr = .ok b)
    (hBpt : b.pointee = .slice elem) (hBLen : b.len = some len)
    (hRef : refValidInMem m .mut (.slice elem) (.slicePtr b.ptr len) = .ok ()) :
    execAllocCoreCallInfallible m .boxDerefMut
        [(.ref .mut (.box (.slice elem)), .ptr selfPtr)]
        (.ref .mut (.slice elem)) =
      some (.ok (.slicePtr b.ptr len, m)) := by
  unfold execAllocCoreCallInfallible evalBoxDeref
  dsimp only
  have hNotDst : (!MirTy.beq (.ref .mut (.slice elem))
      (.ref .mut (.slice elem))) = false := by
    rw [am_mirTy_ref_beq_refl .mut (.slice elem)]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc)]
  have hMutT : Mutability.beq .mut .mut = true := rfl
  rw [hMutT, hRead]
  dsimp only
  rw [hBpt, hBLen]
  dsimp only
  rw [hRef]

/-- Characterization of `CoreCallOp.boxClone` for sized zero-byte `Box<pt>`
(`isUnsizedTy pointee = false`, `b.len = none`, `lay.size = 0`): returns a
dangling aligned `Box` pointer with memory unchanged. -/
theorem allocCall_boxClone_zeroBytes_sized_ok {m : MemoryState}
    {reqMut : Mutability} {pointee : MirTy} {lay : LayoutData}
    {selfPtr : PtrVal} {b : BoxModel}
    (hRead : readBoxFromRef m false pointee selfPtr = .ok b)
    (hBpt : b.pointee = pointee) (hBLen : b.len = none)
    (hUns : isUnsizedTy pointee = false)
    (hData : isSupportedV2DataTy pointee = true)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hZeroSz : lay.size = 0) :
    execAllocCoreCallInfallible m .boxClone
        [(.ref reqMut (.box pointee), .ptr selfPtr)] (.box pointee) =
      some (.ok (.boxPtr (danglingAligned lay.alignLog2) none, m)) := by
  unfold execAllocCoreCallInfallible evalBoxClone
  dsimp only
  have hNotDst : (!MirTy.beq (.box pointee) (.box pointee)) = false := by
    rw [am_mirTy_box_beq_refl pointee]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc), hRead]
  dsimp only
  rw [hBpt, hBLen]
  cases hMatch : pointee with
  | slice _ | str => rw [hMatch] at hUns; cases hUns
  | bool | int _ _ | nonZero _ _ | unit | never | char | ordering | enum _
  | array _ _ | rawPtr _ _ | ref _ _ | box _ | vec _ | option _
  | rangeTo _ | rangeFrom _ | range _ | tuple _ | struct_ _ _
  | adtEnum _ _ | recAdt _ _ | recSelf _ | unsupported =>
    dsimp only
    rw [← hMatch, hUns, hData, ite_false_of (fun hc => by cases hc), hLay]
    dsimp only
    have hBeq0 : Nat.beq (1 * lay.size) 0 = true := by
      rw [hZeroSz, Nat.mul_zero]; rfl
    rw [hBeq0]
    rfl

private theorem am_le_max_left (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  cases Nat.lt_or_ge b a with
  | inl hLt => rw [ite_prop_false (Nat.not_le_of_gt hLt)]; exact Nat.le_refl a
  | inr hLe => rw [ite_prop_true hLe]; exact hLe

private theorem am_le_max_right (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  cases Nat.lt_or_ge b a with
  | inl hLt => rw [ite_prop_false (Nat.not_le_of_gt hLt)]; exact Nat.le_of_lt hLt
  | inr hLe => rw [ite_prop_true hLe]; exact Nat.le_refl b

private theorem am_id_le_maxAllocId_of_find {id : AllocId} {a : Allocation} :
    ∀ xs : List Allocation, findAllocation id xs = some a → id ≤ maxAllocId xs
  | [] => fun h => by unfold findAllocation at h; cases h
  | x :: rest => fun h => by
    unfold findAllocation at h
    cases hb : Nat.beq x.allocId id with
    | true =>
      have hId : x.allocId = id := nat_eq_of_beq hb
      change id ≤ Nat.max x.allocId (maxAllocId rest)
      rw [← hId]
      exact am_le_max_left x.allocId (maxAllocId rest)
    | false =>
      rw [ite_bool_false hb] at h
      exact Nat.le_trans (am_id_le_maxAllocId_of_find rest h)
        (am_le_max_right x.allocId (maxAllocId rest))

/-- Characterization of `CoreCallOp.boxClone` for non-ZST sized `Box<pt>`:
reads `lay.size` bytes from `b.ptr` (`srcAid` present in `m.allocations` below
`m.nextAllocId`), allocates a fresh heap allocation at `newAid = m.nextAllocId`
(`newPtr = ⟨some newAid, 0, .isize⟩`, proving `srcAid ≠ m.nextAllocId`), writes
`copiedBytes`, and preserves all pre-existing allocations. -/
theorem allocCall_boxClone_sized_alloc_ok {m m2 : MemoryState}
    {reqMut : Mutability} {pointee : MirTy} {lay : LayoutData}
    {selfPtr : PtrVal} {b : BoxModel} {srcAid id : AllocId}
    {srcAlloc : Allocation} {copiedBytes : List AllocByte}
    (hRead : readBoxFromRef m false pointee selfPtr = .ok b)
    (hBpt : b.pointee = pointee) (hBLen : b.len = none)
    (hUns : isUnsizedTy pointee = false)
    (hData : isSupportedV2DataTy pointee = true)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hPosSz : 0 < lay.size)
    (hSrcAid : b.ptr.allocId = some srcAid)
    (hSrcFound : findAllocation srcAid m.allocations = some srcAlloc)
    (hMax : maxAllocId m.allocations < m.nextAllocId)
    (hRd : readBytes m ⟨srcAid, b.ptr.offsetBytes.toNat⟩ (1 * lay.size)
      lay.alignLog2 = .ok copiedBytes)
    (hWr : writeBytes (allocHeapBuffer m (1 * lay.size) lay.alignLog2).1
      ⟨m.nextAllocId, 0⟩ lay.alignLog2 copiedBytes = .ok m2)
    (hNe : m.nextAllocId ≠ id) :
    execAllocCoreCallInfallible m .boxClone
        [(.ref reqMut (.box pointee), .ptr selfPtr)] (.box pointee) =
      some (.ok (.boxPtr ⟨some m.nextAllocId, 0, .isize⟩ none, m2)) ∧
    srcAid ≠ m.nextAllocId ∧
    m2.nextAllocId = m.nextAllocId + 1 ∧
    findAllocation id m2.allocations = findAllocation id m.allocations := by
  have hNotDst : (!MirTy.beq (.box pointee) (.box pointee)) = false := by
    rw [am_mirTy_box_beq_refl pointee]; rfl
  have hBeqFalse : Nat.beq (1 * lay.size) 0 = false := by
    rw [Nat.one_mul]; exact am_nat_beq_false_of_pos hPosSz
  have hExec : execAllocCoreCallInfallible m .boxClone
      [(.ref reqMut (.box pointee), .ptr selfPtr)] (.box pointee) =
      some (.ok (.boxPtr ⟨some m.nextAllocId, 0, .isize⟩ none, m2)) := by
    unfold execAllocCoreCallInfallible evalBoxClone
    dsimp only
    rw [hNotDst, ite_false_of (fun hc => by cases hc), hRead]
    dsimp only
    rw [hBpt, hBLen]
    cases hMatch : pointee with
    | slice _ | str => rw [hMatch] at hUns; cases hUns
    | bool | int _ _ | nonZero _ _ | unit | never | char | ordering | enum _
    | array _ _ | rawPtr _ _ | ref _ _ | box _ | vec _ | option _
    | rangeTo _ | rangeFrom _ | range _ | tuple _ | struct_ _ _
    | adtEnum _ _ | recAdt _ _ | recSelf _ | unsupported =>
      dsimp only
      rw [← hMatch, hUns, hData, ite_false_of (fun hc => by cases hc), hLay]
      dsimp only
      rw [hBeqFalse, ite_false_of (fun hc => by cases hc), hSrcAid]
      dsimp only
      rw [hRd]
      dsimp only
      rw [am_allocHeapBuffer_ptr m (1 * lay.size) lay.alignLog2]
      dsimp only
      rw [hWr]
  have ⟨hNext2, hFind2⟩ := writeBytes_frame hWr hNe
  have hNext1 := am_allocHeapBuffer_nextAllocId m (1 * lay.size) lay.alignLog2
  have hFind1 := am_allocHeapBuffer_findAllocation_ne (m := m)
    (sz := 1 * lay.size) (al := lay.alignLog2) hNe
  have hSrcNe : srcAid ≠ m.nextAllocId :=
    Nat.ne_of_lt (Nat.lt_of_le_of_lt (am_id_le_maxAllocId_of_find m.allocations hSrcFound) hMax)
  exact ⟨hExec, hSrcNe, by rw [hNext2, hNext1], by rw [hFind2, hFind1]⟩

/-- Characterization of `CoreCallOp.boxClone` for `Box<[elem]>` slices
(`totalBytes = len.toNat * lay.size > 0`): reads from `b.ptr` (`srcAid` present
in `m.allocations` below `m.nextAllocId`), allocates fresh mutable heap
allocation `newAid = m.nextAllocId` (proving `srcAid ≠ m.nextAllocId`), copies
`copiedBytes`, and preserves all pre-existing allocations. -/
theorem allocCall_boxClone_slice_alloc_ok {m m2 : MemoryState}
    {reqMut : Mutability} {elem : MirTy} {lay : LayoutData}
    {selfPtr : PtrVal} {b : BoxModel} {len : UInt64} {srcAid id : AllocId}
    {srcAlloc : Allocation} {copiedBytes : List AllocByte}
    (hRead : readBoxFromRef m false (.slice elem) selfPtr = .ok b)
    (hBpt : b.pointee = .slice elem) (hBLen : b.len = some len)
    (hData : isSupportedV2DataTy elem = true)
    (hLay : layoutOfTyV2 elem = some lay)
    (hPosTotal : 0 < len.toNat * lay.size)
    (hSrcAid : b.ptr.allocId = some srcAid)
    (hSrcFound : findAllocation srcAid m.allocations = some srcAlloc)
    (hMax : maxAllocId m.allocations < m.nextAllocId)
    (hRd : readBytes m ⟨srcAid, b.ptr.offsetBytes.toNat⟩
      (len.toNat * lay.size) lay.alignLog2 = .ok copiedBytes)
    (hWr : writeBytes
      (allocHeapBuffer m (len.toNat * lay.size) lay.alignLog2).1
      ⟨m.nextAllocId, 0⟩ lay.alignLog2 copiedBytes = .ok m2)
    (hNe : m.nextAllocId ≠ id) :
    execAllocCoreCallInfallible m .boxClone
        [(.ref reqMut (.box (.slice elem)), .ptr selfPtr)]
        (.box (.slice elem)) =
      some (.ok (.boxPtr ⟨some m.nextAllocId, 0, .isize⟩ (some len), m2)) ∧
    srcAid ≠ m.nextAllocId ∧
    m2.nextAllocId = m.nextAllocId + 1 ∧
    findAllocation id m2.allocations = findAllocation id m.allocations := by
  have hNotDst : (!MirTy.beq (.box (.slice elem)) (.box (.slice elem))) =
      false := by
    rw [am_mirTy_box_beq_refl (.slice elem)]; rfl
  have hNotData : (!isSupportedV2DataTy elem) = false := by rw [hData]; rfl
  have hBeqFalse : Nat.beq (len.toNat * lay.size) 0 = false :=
    am_nat_beq_false_of_pos hPosTotal
  have hExec : execAllocCoreCallInfallible m .boxClone
      [(.ref reqMut (.box (.slice elem)), .ptr selfPtr)]
      (.box (.slice elem)) =
      some (.ok (.boxPtr ⟨some m.nextAllocId, 0, .isize⟩ (some len), m2)) := by
    unfold execAllocCoreCallInfallible evalBoxClone
    dsimp only
    rw [hNotDst, ite_false_of (fun hc => by cases hc), hRead]
    dsimp only
    rw [hBpt, hBLen]
    dsimp only
    rw [hNotData, ite_false_of (fun hc => by cases hc), hLay]
    dsimp only
    rw [hBeqFalse, ite_false_of (fun hc => by cases hc), hSrcAid]
    dsimp only
    rw [hRd]
    dsimp only
    rw [am_allocHeapBuffer_ptr m (len.toNat * lay.size) lay.alignLog2]
    dsimp only
    rw [hWr]
  have ⟨hNext2, hFind2⟩ := writeBytes_frame hWr hNe
  have hNext1 := am_allocHeapBuffer_nextAllocId m (len.toNat * lay.size)
    lay.alignLog2
  have hFind1 := am_allocHeapBuffer_findAllocation_ne (m := m)
    (sz := len.toNat * lay.size) (al := lay.alignLog2) hNe
  have hSrcNe : srcAid ≠ m.nextAllocId :=
    Nat.ne_of_lt (Nat.lt_of_le_of_lt (am_id_le_maxAllocId_of_find m.allocations hSrcFound) hMax)
  exact ⟨hExec, hSrcNe, by rw [hNext2, hNext1], by rw [hFind2, hFind1]⟩

/-- Fail-closed witness for `CoreCallOp.boxClone`: sized owned pointees
outside `isSupportedV2DataTy` (e.g., `Box<Vec<T>>`, `Box<[Vec<T>; 0]>`) are
rejected with `.error .unsupported`. -/
theorem allocCall_boxClone_nonData_unsupported {m : MemoryState}
    {reqMut : Mutability} {pointee : MirTy} {selfPtr : PtrVal} {b : BoxModel}
    (hRead : readBoxFromRef m false pointee selfPtr = .ok b)
    (hBpt : b.pointee = pointee) (hBLen : b.len = none)
    (hUns : isUnsizedTy pointee = false)
    (hNonData : isSupportedV2DataTy pointee = false) :
    execAllocCoreCallInfallible m .boxClone
        [(.ref reqMut (.box pointee), .ptr selfPtr)] (.box pointee) =
      some (.error .unsupported) := by
  unfold execAllocCoreCallInfallible evalBoxClone
  dsimp only
  have hNotDst : (!MirTy.beq (.box pointee) (.box pointee)) = false := by
    rw [am_mirTy_box_beq_refl pointee]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc), hRead]
  dsimp only
  rw [hBpt, hBLen]
  cases hMatch : pointee with
  | slice _ | str => rw [hMatch] at hUns; cases hUns
  | bool | int _ _ | nonZero _ _ | unit | never | char | ordering | enum _
  | array _ _ | rawPtr _ _ | ref _ _ | box _ | vec _ | option _
  | rangeTo _ | rangeFrom _ | range _ | tuple _ | struct_ _ _
  | adtEnum _ _ | recAdt _ _ | recSelf _ | unsupported =>
    dsimp only
    rw [← hMatch, hUns, hNonData]
    rfl

/-! ## Operational Profile v2 Wrappers & Panic/ZST Execution -/

/-- Synthetic Profile v2 `Body` invoking `CoreCallOp.vecDerefMut`.
Locals: `_0 : &mut [elem]`, `_1 : &mut Vec<elem>`. -/
@[expose] noncomputable def vecDerefMutCallBody (elem : MirTy) : Body :=
  { identity := "anneal::stdlib_model::alloc_mut::vec_deref_mut"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.ref .mut (.slice elem), .ref .mut (.vec elem)]
    basicBlocks := [
      { statements := []
        terminator := .coreCall .vecDerefMut [.copy ⟨1, []⟩] ⟨0, []⟩
          (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Synthetic Profile v2 `Body` invoking `CoreCallOp.vecIndexMut`.
Locals: `_0 : &mut elem`, `_1 : &mut Vec<elem>`, `_2 : usize`. -/
@[expose] noncomputable def vecIndexMutCallBody (elem : MirTy) : Body :=
  { identity := "anneal::stdlib_model::alloc_mut::vec_index_mut"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.ref .mut elem, .ref .mut (.vec elem), .int .isize false]
    basicBlocks := [
      { statements := []
        terminator := .coreCall .vecIndexMut [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
          ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Synthetic Profile v2 `Body` invoking `CoreCallOp.vecReserve`.
Locals: `_0 : ()`, `_1 : &mut Vec<elem>`, `_2 : usize`. -/
@[expose] noncomputable def vecReserveCallBody (elem : MirTy) : Body :=
  { identity := "anneal::stdlib_model::alloc_mut::vec_reserve"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.unit, .ref .mut (.vec elem), .int .isize false]
    basicBlocks := [
      { statements := []
        terminator := .coreCall .vecReserve [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
          ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Synthetic Profile v2 `Body` invoking `CoreCallOp.boxClone`.
Locals: `_0 : Box<pointee>`, `_1 : &Box<pointee>`. -/
@[expose] noncomputable def boxCloneCallBody (pointee : MirTy) : Body :=
  { identity := "anneal::stdlib_model::alloc_mut::box_clone"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.box pointee, .ref .shared (.box pointee)]
    basicBlocks := [
      { statements := []
        terminator := .coreCall .boxClone [.copy ⟨1, []⟩] ⟨0, []⟩
          (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

private theorem am_evalOperandToSlotV2_copy_local {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : Nat}
    {ty : MirTy} {v : Val}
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
  rw [ite_bool_false (by rw [hSupp]; rfl)]
  rfl

private theorem am_writePlaceV2_local_imm {bodyLocals : List MirTy}
    {locals locals1 : List LocalSlot} {mem : MemoryState} {lid : Nat}
    {dstTy : MirTy} {val : Val} {old : Option Val}
    (_hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some dstTy)
    (hChk : checkValV2 val dstTy = true)
    (hGet : Trusted.MirSemantics.getElem? locals lid = some (.immediate old))
    (hSet : setElem? locals lid (.immediate (some val)) = some locals1) :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ dstTy val =
      .ok (locals1, mem) := by
  unfold writePlaceV2 resolvePlaceDestV2
  exact stdlib_writePlaceDestV2_local_imm hChk hGet hSet

/-- Operational execution of `vecDerefMutCallBody elem`: returns mutable
`.slicePtr v.ptr v.len` cleanly with unchanged caller memory. -/
theorem vecDerefMutCall_exec (cm : CallerMemory) (elem : MirTy)
    (selfPtr : PtrVal) (v : VecModel)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hOwned : isOwnedDataTyV2 elem = true)
    (hSelfW : selfPtr.width = .isize)
    (hSelfValid : refsValidInMem (entryMemoryWithCaller cm)
      (.ref .mut (.vec elem)) (.ptr selfPtr) = true)
    (hDisjArgs : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [.ref .mut (.vec elem)] [.ptr selfPtr]) =
      true)
    (hRead : readVecFromRef (entryMemoryWithCaller cm) true elem selfPtr =
      .ok v)
    (hSliceValid : refValidInMem (entryMemoryWithCaller cm) .mut (.slice elem)
      (.slicePtr v.ptr v.len) = .ok ())
    (hStay : refsStayInCallerMem cm (.ref .mut (.slice elem))
      (.slicePtr v.ptr v.len) = true)
    (hVPW : v.ptr.width = .isize) :
    PureStdlibResultV2 (vecDerefMutCallBody elem)
      { args := [.ptr selfPtr], callerMem := cm }
      (.slicePtr v.ptr v.len) := by
  let b := vecDerefMutCallBody elem
  have hSuppSlice : isSupportedV2LocalTy (.ref .mut (.slice elem)) = true := by
    change (isSizedNoRefV2Ty elem || isOwnedDataTyV2 elem) = true
    rw [hElem]; rfl
  have hSuppVecRef : isSupportedV2LocalTy (.ref .mut (.vec elem)) = true := by
    change isOwnedDataTyV2 elem = true
    exact hOwned
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy (.ref .mut (.slice elem)) &&
      (isSupportedV2LocalTy (.ref .mut (.vec elem)) && true) = true
    rw [hSuppSlice, hSuppVecRef]; rfl
  have hChkSelf : checkValV2 (.ptr selfPtr) (.ref .mut (.vec elem)) = true := by
    change IntWidth.beq selfPtr.width .isize = true
    rw [hSelfW]; rfl
  have hChkArgs : checkArgsMatchV2 [.ptr selfPtr] [.ref .mut (.vec elem)] =
      true := by
    change checkValV2 (.ptr selfPtr) (.ref .mut (.vec elem)) && true = true
    rw [hChkSelf]; rfl
  have hRefsArgs : refsValidInMemList (entryMemoryWithCaller cm)
      [.ref .mut (.vec elem)] [.ptr selfPtr] = true := by
    unfold refsValidInMemList; rw [hSelfValid]; rfl
  have hNoRawList : tyListHasRawPtrV2 [.ref .mut (.vec elem)] = false := rfl
  have hInit : initStateV2 (stdlibProg b)
      { args := [.ptr selfPtr], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none, .immediate (some (.ptr selfPtr))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs hChkArgs hRefsArgs
      hDisjArgs hNoRawList rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hEvalArgs : evalArgOperandsV2 b.locals
      [.immediate none, .immediate (some (.ptr selfPtr))]
      (entryMemoryWithCaller cm) [.copy ⟨1, []⟩] =
      .ok ([(.ref .mut (.vec elem), .ptr selfPtr)],
        [.immediate none, .immediate (some (.ptr selfPtr))],
        entryMemoryWithCaller cm) := by
    unfold evalArgOperandsV2
    rw [am_evalOperandToSlotV2_copy_local rfl rfl hSuppVecRef]
    rfl
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      .vecDerefMut [(.ref .mut (.vec elem), .ptr selfPtr)]
      (.ref .mut (.slice elem)) =
      .ok (.slicePtr v.ptr v.len) (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    dsimp only
    rw [allocCall_vecDerefMut_eq_asMutSlice hRead hSliceValid]
    rfl
  have hChkRet : checkValV2 (.slicePtr v.ptr v.len)
      (.ref .mut (.slice elem)) = true := by
    change IntWidth.beq v.ptr.width .isize = true
    rw [hVPW]; rfl
  have hWr := am_writePlaceV2_local_imm (bodyLocals := b.locals)
    (locals := [.immediate none, .immediate (some (.ptr selfPtr))])
    (mem := entryMemoryWithCaller cm) (lid := 0)
    (dstTy := .ref .mut (.slice elem)) (val := .slicePtr v.ptr v.len)
    rfl hChkRet rfl rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some (.slicePtr v.ptr v.len)), .immediate (some (.ptr selfPtr))])
  · exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b)
      (callers := []) rfl rfl rfl rfl rfl rfl rfl hEvalArgs hCall hWr rfl
  have hRetValid : refsValidInMem (entryMemoryWithCaller cm)
      (.ref .mut (.slice elem)) (.slicePtr v.ptr v.len) = true := by
    unfold refsValidInMem; rw [hSliceValid]
  have hRetDisj : spansPairwiseDisjoint (valueAccessSpans
      (entryMemoryWithCaller cm) (.ref .mut (.slice elem))
      (.slicePtr v.ptr v.len)) = true := by
    have hNoH : tyHasNestedHeapHandleV2 (.ref .mut (.slice elem)) = false := by
      unfold tyHasNestedHeapHandleV2
      exact am_tyHasHeapHandle_false_of_sizedNoRef elem hElem
    unfold valueAccessSpans
    rw [ite_bool_true (by rw [hNoH]; rfl)]
    unfold refAccessSpans
    cases layoutOfTyV2 elem <;> cases v.ptr.allocId <;> rfl
  apply runsV2_done (out := .returned ⟨.slicePtr v.ptr v.len, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl hStay hRetValid
      hRetDisj rfl
  · rfl

/-- Operational bounds-check abort witness for `vecIndexMutCallBody elem`: under
`stdlibAbortProg`, when `v.len.toNat ≤ idx.toNat`, `CoreCallOp.vecIndexMut`
aborts cleanly with unchanged caller memory (`PureStdlibAbortV2`). -/
theorem vecIndexMutCall_oob_aborts (cm : CallerMemory) (elem : MirTy)
    (lay : LayoutData) (selfPtr : PtrVal) (idxSv : ScalarVal) (v : VecModel)
    (hCM : validCallerMemory cm = true)
    (hOwned : isOwnedDataTyV2 elem = true)
    (hElemRef : isSupportedV2LocalTy (.ref .mut elem) = true)
    (hSelfW : selfPtr.width = .isize)
    (hIdx : checkVal (.scalar idxSv) (.int .isize false) = true)
    (hSelfValid : refsValidInMem (entryMemoryWithCaller cm)
      (.ref .mut (.vec elem)) (.ptr selfPtr) = true)
    (hDisjArgs : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [.ref .mut (.vec elem), .int .isize false]
      [.ptr selfPtr, .scalar idxSv]) = true)
    (hRead : readVecFromRef (entryMemoryWithCaller cm) true elem selfPtr =
      .ok v)
    (hLay : layoutOfTyV2 elem = some lay)
    (hGe : v.len.toNat ≤ (UInt64.ofNat idxSv.bits.toNat).toNat) :
    PureStdlibAbortV2 (vecIndexMutCallBody elem)
      { args := [.ptr selfPtr, .scalar idxSv], callerMem := cm } := by
  let b := vecIndexMutCallBody elem
  have hSuppElemRef : isSupportedV2LocalTy (.ref .mut elem) = true := hElemRef
  have hSuppVecRef : isSupportedV2LocalTy (.ref .mut (.vec elem)) = true := by
    change isOwnedDataTyV2 elem = true
    exact hOwned
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy (.ref .mut elem) &&
      (isSupportedV2LocalTy (.ref .mut (.vec elem)) && true) = true
    rw [hSuppElemRef, hSuppVecRef]; rfl
  have hChkSelf : checkValV2 (.ptr selfPtr) (.ref .mut (.vec elem)) = true := by
    change IntWidth.beq selfPtr.width .isize = true
    rw [hSelfW]; rfl
  have hChkArgs : checkArgsMatchV2 [.ptr selfPtr, .scalar idxSv]
      [.ref .mut (.vec elem), .int .isize false] = true := by
    change checkValV2 (.ptr selfPtr) (.ref .mut (.vec elem)) &&
      (checkVal (.scalar idxSv) (.int .isize false) && true) = true
    rw [hChkSelf, hIdx]; rfl
  have hRefsArgs : refsValidInMemList (entryMemoryWithCaller cm)
      [.ref .mut (.vec elem), .int .isize false]
      [.ptr selfPtr, .scalar idxSv] = true := by
    unfold refsValidInMemList; rw [hSelfValid]; rfl
  have hNoRawList :
      tyListHasRawPtrV2 [.ref .mut (.vec elem), .int .isize false] = false :=
    rfl
  have hInit : initStateV2 (stdlibAbortProg b)
      { args := [.ptr selfPtr, .scalar idxSv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.ptr selfPtr)),
         .immediate (some (.scalar idxSv))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs hChkArgs hRefsArgs
      hDisjArgs hNoRawList rfl rfl
  apply pureStdlibAbortV2_of_runs hInit
  let locs0 : List LocalSlot :=
    [.immediate none, .immediate (some (.ptr selfPtr)),
     .immediate (some (.scalar idxSv))]
  have hEvalArgs : evalArgOperandsV2 b.locals locs0
      (entryMemoryWithCaller cm) [.copy ⟨1, []⟩, .copy ⟨2, []⟩] =
      .ok ([(.ref .mut (.vec elem), .ptr selfPtr),
            (.int .isize false, .scalar idxSv)],
        locs0, entryMemoryWithCaller cm) := by
    unfold evalArgOperandsV2
    rw [am_evalOperandToSlotV2_copy_local rfl rfl hSuppVecRef]
    dsimp only [evalArgOperandsV2]
    rw [am_evalOperandToSlotV2_copy_local rfl rfl rfl]
  have hPan : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      .vecIndexMut
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar idxSv)]
      (.ref .mut elem) = .panicked := by
    unfold execCoreCallOpWithMemOutcome
    rw [allocCall_vecIndexMut_panics_of_ge hRead hLay hGe]
  have hStep := evalStepV2_coreCall_panicked (p := stdlibAbortProg b)
    (body := b)
    (f := { defId := 0, blockIdx := 0, stmtIdx := 0, locals := locs0 })
    (callers := []) (cm := cm) (m := entryMemoryWithCaller cm)
    (slot := .immediate none)
    rfl rfl rfl rfl rfl rfl rfl hEvalArgs rfl (fun h => by cases h)
    hPan rfl rfl rfl rfl
  rw [extractCallerMemory_entry cm hCM] at hStep
  exact runsV2_done hStep rfl

/-- Operational overflow-panic abort witness for `vecReserveCallBody elem`:
when `2^64 ≤ v.len.toNat + add.toNat`, `--panic abort` (`stdlibAbortProg`)
aborts cleanly with unchanged caller memory (`PureStdlibAbortV2`). -/
theorem vecReserveCall_sumOverflow_aborts (cm : CallerMemory) (elem : MirTy)
    (lay : LayoutData) (selfPtr : PtrVal) (addSv : ScalarVal) (v : VecModel)
    (hCM : validCallerMemory cm = true)
    (hOwned : isOwnedDataTyV2 elem = true)
    (hSelfW : selfPtr.width = .isize)
    (hAdd : checkVal (.scalar addSv) (.int .isize false) = true)
    (hSelfValid : refsValidInMem (entryMemoryWithCaller cm)
      (.ref .mut (.vec elem)) (.ptr selfPtr) = true)
    (hDisjArgs : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [.ref .mut (.vec elem), .int .isize false]
      [.ptr selfPtr, .scalar addSv]) = true)
    (hRead : readVecFromRef (entryMemoryWithCaller cm) true elem selfPtr =
      .ok v)
    (hLay : layoutOfTyV2 elem = some lay)
    (hOv : Nat.pow 2 64 ≤
      v.len.toNat + (UInt64.ofNat addSv.bits.toNat).toNat) :
    PureStdlibAbortV2 (vecReserveCallBody elem)
      { args := [.ptr selfPtr, .scalar addSv], callerMem := cm } := by
  let b := vecReserveCallBody elem
  have hSuppVecRef : isSupportedV2LocalTy (.ref .mut (.vec elem)) = true := by
    change isOwnedDataTyV2 elem = true
    exact hOwned
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change true && (isSupportedV2LocalTy (.ref .mut (.vec elem)) && true) = true
    rw [hSuppVecRef]; rfl
  have hChkSelf : checkValV2 (.ptr selfPtr) (.ref .mut (.vec elem)) = true := by
    change IntWidth.beq selfPtr.width .isize = true
    rw [hSelfW]; rfl
  have hChkArgs : checkArgsMatchV2 [.ptr selfPtr, .scalar addSv]
      [.ref .mut (.vec elem), .int .isize false] = true := by
    change checkValV2 (.ptr selfPtr) (.ref .mut (.vec elem)) &&
      (checkVal (.scalar addSv) (.int .isize false) && true) = true
    rw [hChkSelf, hAdd]; rfl
  have hRefsArgs : refsValidInMemList (entryMemoryWithCaller cm)
      [.ref .mut (.vec elem), .int .isize false]
      [.ptr selfPtr, .scalar addSv] = true := by
    unfold refsValidInMemList; rw [hSelfValid]; rfl
  have hNoRawList :
      tyListHasRawPtrV2 [.ref .mut (.vec elem), .int .isize false] = false :=
    rfl
  have hInit : initStateV2 (stdlibAbortProg b)
      { args := [.ptr selfPtr, .scalar addSv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate (some .unit), .immediate (some (.ptr selfPtr)),
         .immediate (some (.scalar addSv))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs hChkArgs hRefsArgs
      hDisjArgs hNoRawList rfl rfl
  apply pureStdlibAbortV2_of_runs hInit
  let locs0 : List LocalSlot :=
    [.immediate (some .unit), .immediate (some (.ptr selfPtr)),
     .immediate (some (.scalar addSv))]
  have hEvalArgs : evalArgOperandsV2 b.locals locs0
      (entryMemoryWithCaller cm) [.copy ⟨1, []⟩, .copy ⟨2, []⟩] =
      .ok ([(.ref .mut (.vec elem), .ptr selfPtr),
            (.int .isize false, .scalar addSv)],
        locs0, entryMemoryWithCaller cm) := by
    unfold evalArgOperandsV2
    rw [am_evalOperandToSlotV2_copy_local rfl rfl hSuppVecRef]
    dsimp only [evalArgOperandsV2]
    rw [am_evalOperandToSlotV2_copy_local rfl rfl rfl]
  have hPan : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      .vecReserve
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar addSv)] .unit = .panicked := by
    unfold execCoreCallOpWithMemOutcome
    rw [allocCall_vecReserve_sumOverflow_panics hRead hLay hOv]
  have hStep := evalStepV2_coreCall_panicked (p := stdlibAbortProg b)
    (body := b)
    (f := { defId := 0, blockIdx := 0, stmtIdx := 0, locals := locs0 })
    (callers := []) (cm := cm) (m := entryMemoryWithCaller cm)
    (slot := .immediate (some .unit))
    rfl rfl rfl rfl rfl rfl rfl hEvalArgs rfl (fun h => by cases h)
    hPan rfl rfl rfl rfl
  rw [extractCallerMemory_entry cm hCM] at hStep
  exact runsV2_done hStep rfl

/-- Operational execution of `boxCloneCallBody .unit`: clones `Box<()>` into
`Box::dangling()` cleanly (`PureStdlibResultV2`) with caller memory
unchanged. -/
theorem boxCloneCall_unit_exec (cm : CallerMemory) (selfPtr : PtrVal)
    (bModel : BoxModel)
    (hCM : validCallerMemory cm = true)
    (hSelfW : selfPtr.width = .isize)
    (hSelfValid : refsValidInMem (entryMemoryWithCaller cm)
      (.ref .shared (.box .unit)) (.ptr selfPtr) = true)
    (hDisjArgs : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [.ref .shared (.box .unit)] [.ptr selfPtr]) =
      true)
    (hRead : readBoxFromRef (entryMemoryWithCaller cm) false .unit selfPtr =
      .ok bModel)
    (hBpt : bModel.pointee = .unit) (hBLen : bModel.len = none) :
    PureStdlibResultV2 (boxCloneCallBody .unit)
      { args := [.ptr selfPtr], callerMem := cm }
      (.boxPtr (danglingAligned 0) none) := by
  let b := boxCloneCallBody .unit
  have hChkSelf : checkValV2 (.ptr selfPtr) (.ref .shared (.box .unit)) =
      true := by
    change IntWidth.beq selfPtr.width .isize = true
    rw [hSelfW]; rfl
  have hChkArgs : checkArgsMatchV2 [.ptr selfPtr] [.ref .shared (.box .unit)] =
      true := by
    change checkValV2 (.ptr selfPtr) (.ref .shared (.box .unit)) && true = true
    rw [hChkSelf]; rfl
  have hRefsArgs : refsValidInMemList (entryMemoryWithCaller cm)
      [.ref .shared (.box .unit)] [.ptr selfPtr] = true := by
    unfold refsValidInMemList; rw [hSelfValid]; rfl
  have hInit : initStateV2 (stdlibProg b)
      { args := [.ptr selfPtr], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none, .immediate (some (.ptr selfPtr))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs hRefsArgs
      hDisjArgs rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hEvalArgs : evalArgOperandsV2 b.locals
      [.immediate none, .immediate (some (.ptr selfPtr))]
      (entryMemoryWithCaller cm) [.copy ⟨1, []⟩] =
      .ok ([(.ref .shared (.box .unit), .ptr selfPtr)],
        [.immediate none, .immediate (some (.ptr selfPtr))],
        entryMemoryWithCaller cm) := rfl
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      .boxClone [(.ref .shared (.box .unit), .ptr selfPtr)] (.box .unit) =
      .ok (.boxPtr (danglingAligned 0) none) (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    dsimp only
    rw [allocCall_boxClone_zeroBytes_sized_ok (lay := ⟨0, 0⟩) hRead hBpt hBLen
      rfl rfl rfl rfl]
    rfl
  have hWr := am_writePlaceV2_local_imm (bodyLocals := b.locals)
    (locals := [.immediate none, .immediate (some (.ptr selfPtr))])
    (mem := entryMemoryWithCaller cm) (lid := 0) (dstTy := .box .unit)
    (val := .boxPtr (danglingAligned 0) none) rfl rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some (.boxPtr (danglingAligned 0) none)),
     .immediate (some (.ptr selfPtr))])
  · exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b)
      (callers := []) rfl rfl rfl rfl rfl rfl rfl hEvalArgs hCall hWr rfl
  have hClosed : recTyWfV2 none .unit = true := rfl
  have hRetValid : refsValidInMem (entryMemoryWithCaller cm) (.box .unit)
      (.boxPtr (danglingAligned 0) none) = true := by
    unfold refsValidInMem ownedValidInMem recOwnedValidV2
      recOwnedValidAtV2 recOwnedWalkV2 recResolveV2
    dsimp only
    rw [hClosed, ite_true_of rfl]
    dsimp only
    unfold recEnterBufV2 ownedHeapBufValidInMem heapBufValidInMem
    have hDAlloc : (danglingAligned 0).allocId = none := rfl
    have hDWidth : (danglingAligned 0).width = .isize := rfl
    rw [hDAlloc, hDWidth]
    rfl
  have hRetDisj : spansPairwiseDisjoint (valueAccessSpans
      (entryMemoryWithCaller cm) (.box .unit)
      (.boxPtr (danglingAligned 0) none)) = true := by
    unfold valueAccessSpans nestedOwnedAccessSpans tyHasNestedHeapHandleV2
      tyHasHeapHandleV2
    change spansPairwiseDisjoint (refAccessSpans (.box .unit)
      (.boxPtr (danglingAligned 0) none)) = true
    unfold refAccessSpans ownedHandleAccessSpans ownedBufAccessSpans
      ownedBufAccessSpansWithMut
    rfl
  apply runsV2_done (out := .returned ⟨.boxPtr (danglingAligned 0) none, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl hRetValid
      hRetDisj rfl
  · rfl

end Anneal.Stdlib.AllocMut

end
