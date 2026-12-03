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
public import Init.Control.Except
public import Init.Data.Nat.Basic
public import Init.Data.Int.Basic
public import Init.Data.UInt.BasicAux
public import Init.Data.List.Basic
public import Anneal.InitLemmas
public import Anneal.Backend.Stacking

public section

/-!
# Positive and Negative Controls for `Anneal.Backend.Stacking`
# (`Anneal.Backend.StackingCanaries`)

Pass-1-pure (`prelude`, zero `sorryAx`, zero `._unsafe_rec`, total definitions,
zero `_sparseCasesOn`, axioms `⊆ {propext}`) concrete canaries exercising both
safety guarantees and negative failure controls for `Anneal.Backend.Stacking`:

1. **Partitioned Frame Isolation & `PNVI-ae-udi` Guard Controls:**
   - Positive: in-bounds store to address-taken local `0` preserves local `1`,
     private spill slots, saved callee-saved registers, the return address, and
     memory outside `[sp, sp + frameSize)`.
   - Negative: unchecked out-of-bounds offset `badOffset = 24` escapes
     `publicBytes = 17` into `ofsSpills = 24` and corrupts spill byte `0`
     (`0xAA → 0xFF`).
   - Negative vs. positive `PNVI-ae-udi`: zero-padded adjacent exposed
     allocations `[100, 116)` and `[116, 132)` share one-past-the-end address
     `116`, whereas a 1-byte guard slot makes resolution unique (both on
     `guardedExposedLayout` and on `samplePartitionedLayout` projected via
     `toExposedAllocLayout` at `1008`) and keeps one-past-the-end offsets
     strictly below `sp + ofsSpills`.
2. **`-mno-red-zone` ISR Corruption vs. Safe Frame Controls:**
   - Negative: a live red-zone slot at `sp - 16` (`984 < 1000`) is overwritten
     by `asyncInterruptClobberBelowSP 1000`.
   - Positive: `-mno-red-zone` word-level `FrameLayout` and byte-level
     `PartitionedFrameLayout` frames rooted at `sp = 1000` survive
     asynchronous interrupts clobbering `[0, 1000)`, `writeMachLoc` leaves all
     red-zone addresses `< 1000` unchanged, and `readMachLoc` observes written
     values and is invariant under interrupts.
3. **Guard-Page Probing (`__rust_probestack`) Controls:**
   - Negative vs. positive: an unprobed 8192-byte frame allocation from
     `sp = 10000` silently bypasses the 4096-byte guard page `[4096, 8192)` to
     `sp' = 1808 < 4096`, whereas `probeStack` deterministically traps inside
     the guard page at `5904 ∈ [4096, 8192)`.
   - Positive: a safe multi-page frame (`sp = 16384`, `frameSize = 6144`)
     probes across two strides without false traps and succeeds at `10240`.
4. **Quantitative Stack Bounds & Indirect-Call Controls:**
   - Negative vs. positive direct call chains: budget exceeded (`128 > 100`)
     traps with `.failed .stackOverflow`; within budget (`128 ≤ 160`) succeeds.
   - Negative vs. positive indirect calls: both static vtable/fn-pointer
     contracts and dynamic prologue checks reject oversized targets (`128`) and
     accept compliant targets (`48`).
-/

namespace Anneal.Backend.StackingCanaries

open Anneal.InitLemmas Anneal.Backend.Stacking

/-! ## 1. Partitioned Frame Isolation & `PNVI-ae-udi` Guard Controls -/

private theorem nat_lt_two_elim {k : Nat} (h : k < 2) : k = 0 ∨ k = 1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k' =>
    cases k' with
    | zero => exact Or.inr rfl
    | succ k'' =>
      have h1 : k'' + 1 < 1 := Nat.lt_of_succ_lt_succ h
      have h2 : k'' < 0 := Nat.lt_of_succ_lt_succ h1
      nomatch h2

/-- Concrete `PartitionedFrameLayout` with:
- 2 address-taken locals of 8 bytes each at `[0, 8)` and `[9, 17)`, separated
  by 1 unexposed guard byte at `[8, 9)` (`publicBytes = 17`),
- 7 unexposed guard bytes at `[17, 24)` (`guardBytes = 7`),
- 2 private 8-byte spill slots at `[24, 40)`
  (`ofsSpills = 24, spillBytes = 16`),
- 2 saved callee-saved registers at `[40, 56)`
  (`ofsSaved = 40, savedBytes = 16`),
- 1 saved return address at `[56, 64)` (`ofsRetAddr = 56, frameSize = 64`). -/
@[expose] def samplePartitionedLayout : PartitionedFrameLayout where
  numPublicLocals := 2
  localRelOffset := fun k => match k with | 0 => 0 | _ + 1 => 9
  localSize := fun _ => 8
  ofsPublic := 0
  publicBytes := 17
  guardBytes := 7
  ofsSpills := 24
  spillBytes := 16
  ofsSaved := 40
  savedBytes := 16
  ofsRetAddr := 56
  frameSize := 64
  localsWithinPublic := by
    intro k hk
    cases nat_lt_two_elim hk with
    | inl h0 => subst h0; decide
    | inr h1 => subst h1; decide
  localsGuardSeparated := by
    intro k1 k2 hk1 hk2 hNe
    cases nat_lt_two_elim hk1 with
    | inl h10 =>
      subst h10
      cases nat_lt_two_elim hk2 with
      | inl h20 => exact False.elim (hNe h20.symm)
      | inr h21 => subst h21; exact Or.inl (by decide)
    | inr h11 =>
      subst h11
      cases nat_lt_two_elim hk2 with
      | inl h20 => subst h20; exact Or.inr (by decide)
      | inr h21 => exact False.elim (hNe h21.symm)
  guardPositive := by decide
  publicToSpills := by decide
  spillsToSaved := by decide
  savedToRetAddr := by decide
  retAddrToEnd := by decide

/-- Initial flat byte RAM for `samplePartitionedLayout` rooted at `sp = 1000`,
populating spills (`[1024, 1040)`) with `0xAA`, saved regs (`[1040, 1056)`)
with `0xBB`, and return address (`[1056, 1064)`) with `0xCC`. -/
@[expose] def samplePartitionedRam (addr : Nat) : UInt8 :=
  match Nat.ble 1024 addr && Nat.blt addr 1040 with
  | true => 0xAA
  | false =>
      match Nat.ble 1040 addr && Nat.blt addr 1056 with
      | true => 0xBB
      | false =>
          match Nat.ble 1056 addr && Nat.blt addr 1064 with
          | true => 0xCC
          | false => 0x00

theorem samplePartitionedRam_invariant :
    PrivateSpillAndSavedInvariant samplePartitionedLayout 1000
      (fun _ => 0xAA) (fun _ => 0xBB) (fun _ => 0xCC) samplePartitionedRam := by
  refine ⟨?_, ?_, ?_⟩
  · intro sOfs hsOfs
    dsimp only [samplePartitionedLayout] at hsOfs
    have hGe : 1024 ≤ 1000 + 24 + sOfs := Nat.le_add_right 1024 sOfs
    have hLt : 1000 + 24 + sOfs < 1040 := Nat.add_lt_add_left hsOfs 1024
    dsimp only [samplePartitionedRam, samplePartitionedLayout]
    rw [(nat_ble_iff _ _).2 hGe, (nat_blt_iff _ _).2 hLt]
    rfl
  · intro cOfs hcOfs
    dsimp only [samplePartitionedLayout] at hcOfs
    have hNot1 : Nat.blt (1000 + 40 + cOfs) 1040 = false :=
      (nat_blt_false_iff _ _).2 (Nat.le_add_right 1040 cOfs)
    have hGe2 : 1040 ≤ 1000 + 40 + cOfs := Nat.le_add_right 1040 cOfs
    have hLt2 : 1000 + 40 + cOfs < 1056 := Nat.add_lt_add_left hcOfs 1040
    dsimp only [samplePartitionedRam, samplePartitionedLayout]
    rw [hNot1]
    have hAnd1 : (Nat.ble 1024 (1000 + 40 + cOfs) && false) = false := by
      cases Nat.ble 1024 (1000 + 40 + cOfs) <;> rfl
    rw [hAnd1]
    dsimp only
    rw [(nat_ble_iff _ _).2 hGe2, (nat_blt_iff _ _).2 hLt2]
    rfl
  · intro rOfs hrOfs
    have hNot1 : Nat.blt (1000 + 56 + rOfs) 1040 = false :=
      (nat_blt_false_iff _ _).2
        (Nat.le_trans (by decide : 1040 ≤ 1056) (Nat.le_add_right 1056 rOfs))
    have hNot2 : Nat.blt (1000 + 56 + rOfs) 1056 = false :=
      (nat_blt_false_iff _ _).2 (Nat.le_add_right 1056 rOfs)
    have hGe3 : 1056 ≤ 1000 + 56 + rOfs := Nat.le_add_right 1056 rOfs
    have hLt3 : 1000 + 56 + rOfs < 1064 := Nat.add_lt_add_left hrOfs 1056
    dsimp only [samplePartitionedRam, samplePartitionedLayout]
    rw [hNot1]
    have hAnd1 : (Nat.ble 1024 (1000 + 56 + rOfs) && false) = false := by
      cases Nat.ble 1024 (1000 + 56 + rOfs) <;> rfl
    rw [hAnd1]
    dsimp only
    rw [hNot2]
    have hAnd2 : (Nat.ble 1040 (1000 + 56 + rOfs) && false) = false := by
      cases Nat.ble 1040 (1000 + 56 + rOfs) <;> rfl
    rw [hAnd2]
    dsimp only
    rw [(nat_ble_iff _ _).2 hGe3, (nat_blt_iff _ _).2 hLt3]
    rfl

/-- Positive control: an in-bounds byte store through a provenance-valid pointer
to public local `0` (`offset = 3 < 8`) targets `.public_` memory, preserves
`PrivateSpillAndSavedInvariant`, leaves external memory untouched, and leaves
sibling local `1` unchanged. -/
theorem canary_public_store_preserves_private_slots :
    let fl := samplePartitionedLayout
    let p : UserPtr := { prov := .stackLocal 7 0, offset := 3 }
    let addr := localByteFlatAddr fl 1000 0 p.offset
    let ram' := writeFlatByte samplePartitionedRam addr 0x42
    fl.framePerm (addr - 1000) = .public_ ∧
    PrivateSpillAndSavedInvariant fl 1000
      (fun _ => 0xAA) (fun _ => 0xBB) (fun _ => 0xCC) ram' ∧
    (∀ extAddr, (extAddr < 1000 ∨ 1000 + fl.frameSize ≤ extAddr) →
      ram' extAddr = samplePartitionedRam extAddr) ∧
    (∀ ofs', ofs' < fl.localSize 1 →
      ram' (localByteFlatAddr fl 1000 1 ofs') =
        samplePartitionedRam (localByteFlatAddr fl 1000 1 ofs')) := by
  have hIn :
      inBoundsStackLocal samplePartitionedLayout 7
        { prov := .stackLocal 7 0, offset := 3 } :=
    ⟨0, by decide, rfl, by decide⟩
  have hMain :=
    public_store_preserves_private_spills_and_saved_regs
      samplePartitionedLayout 7 1000
      (fun _ => 0xAA) (fun _ => 0xBB) (fun _ => 0xCC)
      samplePartitionedRam { prov := .stackLocal 7 0, offset := 3 } 0x42
      hIn samplePartitionedRam_invariant
  cases hMain with
  | intro k hkRest =>
    have hProv :
        ({ prov := .stackLocal 7 0, offset := 3 } : UserPtr).prov =
          .stackLocal 7 k := hkRest.2.1
    dsimp only at hProv
    injection hProv with _ hKEq
    subst hKEq
    have hBody := hkRest.2.2
    refine ⟨hBody.1, hBody.2.1, hBody.2.2.1, ?_⟩
    intro ofs' hOfs'
    exact hBody.2.2.2 1 ofs' (by decide) (by decide) hOfs'

/-- Negative control: if a pointer targeting local `0` escapes its bound
(`localSize 0 = 8`) with unchecked `badOffset = 24`, the resulting flat store
lands at `sp + ofsSpills + 0 = 1024` and overwrites private spill byte `0`
(`0xAA → 0xFF`), refuting `PrivateSpillAndSavedInvariant`. -/
theorem canary_unbounded_ptr_offset_corrupts_spill :
    let fl := samplePartitionedLayout
    let badAddr := localByteFlatAddr fl 1000 0 24
    let ramAfterBadWrite := writeFlatByte samplePartitionedRam badAddr 0xFF
    PrivateSpillAndSavedInvariant fl 1000
      (fun _ => 0xAA) (fun _ => 0xBB) (fun _ => 0xCC) samplePartitionedRam ∧
    ¬ PrivateSpillAndSavedInvariant fl 1000
        (fun _ => 0xAA) (fun _ => 0xBB) (fun _ => 0xCC) ramAfterBadWrite := by
  refine ⟨samplePartitionedRam_invariant, ?_⟩
  intro hPrivAfter
  have hSpill0 := hPrivAfter.1 0 (by decide)
  have hEq :
      writeFlatByte samplePartitionedRam
        (localByteFlatAddr samplePartitionedLayout 1000 0 24) 0xFF
        (1000 + samplePartitionedLayout.ofsSpills + 0) = 0xFF := rfl
  rw [hEq] at hSpill0
  nomatch hSpill0

/-- Adjacent zero-padded exposed allocations `[100, 116)` and `[116, 132)`. -/
@[expose] def adjacentExposedLayout : ExposedAllocLayout where
  base := fun a => match a with | 0 => 100 | _ + 1 => 116
  size := fun _ => 16
  exposed := fun a => Nat.beq a 0 || Nat.beq a 1

/-- Negative control (`PNVI-ae-udi` boundary ambiguity): without a guard byte,
one-past-the-end address `116` lies in the closed footprint of both exposed
allocations `0` and `1` simultaneously. -/
theorem canary_adjacent_exposed_allocs_ambiguous_at_one_past_end :
    inExposedFootprint adjacentExposedLayout 0 116 ∧
    inExposedFootprint adjacentExposedLayout 1 116 :=
  ⟨⟨rfl, by decide, by decide⟩, ⟨rfl, by decide, by decide⟩⟩

/-- Guard-separated exposed allocations `[100, 116)` and `[117, 133)` separated
by a 1-byte unexposed guard slot at address `116` (one-past-the-end of `0`). -/
@[expose] def guardedExposedLayout : ExposedAllocLayout where
  base := fun a => match a with | 0 => 100 | _ + 1 => 117
  size := fun _ => 16
  exposed := fun a => Nat.beq a 0 || Nat.beq a 1

private theorem nat_beq_zero_or_one_elim {a : Nat}
    (h : (Nat.beq a 0 || Nat.beq a 1) = true) : a = 0 ∨ a = 1 := by
  cases (bool_or_eq_true_iff _ _).1 h with
  | inl h0 => exact Or.inl (nat_eq_of_beq h0)
  | inr h1 => exact Or.inr (nat_eq_of_beq h1)

theorem guardedExposedLayout_separated : GuardSeparated guardedExposedLayout := by
  intro a1 a2 hExp1 hExp2 hNe
  cases nat_beq_zero_or_one_elim hExp1 with
  | inl h10 =>
    subst h10
    cases nat_beq_zero_or_one_elim hExp2 with
    | inl h20 => exact False.elim (hNe h20.symm)
    | inr h21 => subst h21; exact Or.inl (by decide)
  | inr h11 =>
    subst h11
    cases nat_beq_zero_or_one_elim hExp2 with
    | inl h20 => subst h20; exact Or.inr (by decide)
    | inr h21 => exact False.elim (hNe h21.symm)

/-- Positive control: with 1-byte guard separation, address `116` resolves
uniquely to allocation `0` in `guardedExposedLayout`, one-past-the-end address
`1008` of local `0` in `samplePartitionedLayout` resolves uniquely to local
`0` (not local `1` at `[1009, 1017)`), and one-past-the-end of local `1`
(`ofs = 8`) stays strictly below `sp + ofsSpills`. -/
theorem canary_guard_byte_separates_pnvi_boundary :
    (∀ a, inExposedFootprint guardedExposedLayout a 116 → a = 0) ∧
    (∀ k,
      inExposedFootprint (samplePartitionedLayout.toExposedAllocLayout 1000)
        k 1008 → k = 0) ∧
    samplePartitionedLayout.framePerm 8 = .private_ ∧
    localByteFlatAddr samplePartitionedLayout 1000 1 8 <
      1000 + samplePartitionedLayout.ofsSpills := by
  have hGen :=
    guard_separated_footprints_unique
      guardedExposedLayout guardedExposedLayout_separated
  have hFrame :=
    guard_byte_eliminates_pnvi_boundary_ambiguity samplePartitionedLayout 1000
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro a hInA
    have hIn0 : inExposedFootprint guardedExposedLayout 0 116 :=
      ⟨rfl, by decide, by decide⟩
    exact hGen 116 a 0 hInA hIn0
  · intro k hInK
    have hIn0 :
        inExposedFootprint (samplePartitionedLayout.toExposedAllocLayout 1000)
          0 1008 :=
      ⟨by decide, by decide, by decide⟩
    exact hFrame.1 1008 k 0 hInK hIn0
  · exact hFrame.2 1 8 (by decide) (by decide)

/-! ## 2. `-mno-red-zone` ISR Corruption vs. Safe Frame Controls -/

/-- Sample word-indexed frame layout (`2` locals, `2` spills, `2` saved). -/
@[expose] def sampleWordLayout : FrameLayout where
  numLocals := 2
  numSpills := 2
  numSavedRegs := 2

/-- Negative control (red-zone ISR corruption): a function storing a live value
`0x1234` (`4660`) in the red zone below `sp = 1000` at `redZoneAddr = 984` has
that slot clobbered to `0xDEAD` (`57005`) when an asynchronous interrupt pushes
its trap frame into `[0, 1000)`. -/
theorem canary_red_zone_isr_corrupts_slot :
    let sp := 1000
    let redZoneAddr := sp - 16
    let memBefore : Nat → Int := updateMem (fun _ => 0) redZoneAddr 0x1234
    let intrFrame : Nat → Int := fun _ => 0xDEAD
    let memAfter := asyncInterruptClobberBelowSP sp intrFrame memBefore
    memBefore redZoneAddr = 0x1234 ∧
    memAfter redZoneAddr = 0xDEAD ∧
    memAfter redZoneAddr ≠ memBefore redZoneAddr :=
  ⟨rfl, rfl, by decide⟩

/-- Initial flat word memory matching `sampleWordLayout` rooted at `sp = 1000`
(`locals 0 = 11`, `locals 1 = 22`, `spills 0 = 33`, `spills 1 = 44`). -/
@[expose] def sampleWordLocals (slot : LocalSlot) : Int :=
  match slot with | 0 => 11 | _ + 1 => 22

@[expose] def sampleWordSpills (s : SpillSlot) : Int :=
  match s with | 0 => 33 | _ + 1 => 44

@[expose] def sampleWordMem : Nat → Int :=
  updateMem
    (updateMem
      (updateMem
        (updateMem (fun _ => 0) 1000 11)
        1001 22)
      1002 33)
    1003 44

theorem sampleWordMem_compat :
    StackFrameCompat sampleWordLayout 1000
      sampleWordLocals sampleWordSpills sampleWordMem := by
  refine ⟨?_, ?_⟩
  · intro slot hSlot
    cases nat_lt_two_elim hSlot with
    | inl h0 => subst h0; rfl
    | inr h1 => subst h1; rfl
  · intro s hs
    cases nat_lt_two_elim hs with
    | inl h0 => subst h0; rfl
    | inr h1 => subst h1; rfl

/-- Positive control (`-mno-red-zone` safe frame):
1. All active locals, spills, and caller words at `addr ≥ 1000` survive
   `asyncInterruptClobberBelowSP 1000`,
2. Writing local slot `0` via `writeMachLoc` preserves every address `< 1000`
   (never touches the red zone), round-trips via `readMachLoc`, and remains
   invariant under `asyncInterruptClobberBelowSP 1000`, and
3. Byte-level `samplePartitionedLayout` preserves both public local bytes and
   `PrivateSpillAndSavedInvariant` across
   `asyncInterruptClobberBytesBelowSP`. -/
theorem canary_no_red_zone_frame_survives_isr :
    let intrWord : Nat → Int := fun _ => 0xDEAD
    let intrByte : Nat → UInt8 := fun _ => 0xEE
    let memAfterW := updateMem sampleWordMem (1000 + 0) 99
    StackFrameCompat sampleWordLayout 1000 sampleWordLocals sampleWordSpills
      (asyncInterruptClobberBelowSP 1000 intrWord sampleWordMem) ∧
    (∀ addr, 1000 ≤ addr →
      asyncInterruptClobberBelowSP 1000 intrWord sampleWordMem addr =
        sampleWordMem addr) ∧
    (∀ addr, addr < 1000 → memAfterW addr = sampleWordMem addr) ∧
    readMachLoc (fun _ => 0) 1000
      (asyncInterruptClobberBelowSP 1000 intrWord memAfterW)
      500 2000 (.stackOffset 0) = .ok 99 ∧
    PrivateSpillAndSavedInvariant samplePartitionedLayout 1000
      (fun _ => 0xAA) (fun _ => 0xBB) (fun _ => 0xCC)
      (asyncInterruptClobberBytesBelowSP 1000 intrByte samplePartitionedRam) := by
  have hWord :=
    interrupt_preserves_active_frames sampleWordLayout 1000
      sampleWordLocals sampleWordSpills sampleWordMem (fun _ => 0xDEAD)
      sampleWordMem_compat
  have hWrite :
      writeMachLoc (fun _ => 0) 1000 sampleWordMem 500 2000 (.stackOffset 0) 99 =
        .ok (fun _ => 0, updateMem sampleWordMem (1000 + 0) 99) := rfl
  have hNoRz := no_red_zone_writeMachLoc hWrite
  have hReadSame := readMachLoc_writeMachLoc_same hWrite
  have hReadIntr :=
    interrupt_preserves_readMachLoc (fun _ => 0) 1000
      (updateMem sampleWordMem (1000 + 0) 99) (fun _ => 0xDEAD)
      500 2000 (.stackOffset 0)
  have hReadAfter :
      readMachLoc (fun _ => 0) 1000
        (asyncInterruptClobberBelowSP 1000 (fun _ => 0xDEAD)
          (updateMem sampleWordMem (1000 + 0) 99))
        500 2000 (.stackOffset 0) = .ok 99 := by
    rw [hReadIntr]
    exact hReadSame
  have hPart :=
    interrupt_preserves_partitioned_frame samplePartitionedLayout 1000
      (fun _ => 0xAA) (fun _ => 0xBB) (fun _ => 0xCC)
      samplePartitionedRam (fun _ => 0xEE) samplePartitionedRam_invariant
  exact ⟨hWord.1, hWord.2, hNoRz, hReadAfter, hPart.1⟩

/-! ## 3. Guard-Page Probing (`__rust_probestack`) Controls -/

/-- Negative vs. positive guard-page control (Stack Clash):
with a 4096-byte guard page at `[4096, 8192)` and `sp = 10000`, allocating an
8192-byte frame:
1. Under `unprobedAlloc`, jumps directly from `10000` to `1808 < 4096`,
   silently bypassing the guard page (`.ok 1808`),
2. Under `probeStack`, probes `10000 - 4096 = 5904 ∈ [4096, 8192)` and
   deterministically traps with `.guardPageTrap 5904`, and
3. Can never return `.ok sp'` for any `sp'` (unprobed bypass rejected). -/
theorem canary_unprobed_guard_bypass_vs_probestack_trap :
    unprobedAlloc 10000 8192 4096 4096 = .ok 1808 ∧
    1808 < 4096 ∧
    probeStack 10000 8192 4096 4096 = .guardPageTrap 5904 ∧
    inGuardPage 4096 4096 5904 ∧
    (∀ sp', probeStack 10000 8192 4096 4096 ≠ .ok sp') := by
  have hSound :=
    probestack_prevents_guard_bypass 10000 8192 4096 4096
      (by decide) (by decide)
  refine ⟨rfl, by decide, rfl, ⟨by decide, by decide⟩, ?_⟩
  intro sp' hOk
  have hGe := (hSound.1 sp' hOk).1
  have hEq := (hSound.1 sp' hOk).2
  rw [hEq] at hGe
  exact Nat.not_lt_of_ge hGe (by decide)

/-- Positive guard-page control: a safe multi-page allocation (`sp = 16384`,
`frameSize = 6144 > 4096`, target `10240 ≥ 8192`) steps by at most `4096` per
probe and succeeds cleanly with `.ok 10240` without false traps. -/
theorem canary_probestack_safe_frame_succeeds :
    16384 - (probeStep 16384 6144 4096).1 ≤ 4096 ∧
    probeStack 16384 6144 4096 4096 = .ok 10240 := by
  have hSound :=
    probestack_prevents_guard_bypass 16384 6144 4096 4096
      (by decide) (by decide)
  exact ⟨probe_step_bounded 16384 6144 4096, hSound.2.2 (by decide)⟩

/-! ## 4. Quantitative Stack Bounds & Indirect-Call Controls -/

/-- Sample static frame-size certificate assigning 64 words per function. -/
@[expose] def sampleCallCert (_f : FnId) : Nat := 64

/-- Negative vs. positive direct call-chain stack bound control:
1. Calling `[0, 1]` (total 128 words) with only 100 words of budget
   (`sp = 200, stackLimit = 100`) deterministically returns
   `.failed .stackOverflow`, and
2. Calling `[0, 1]` with 160 words of budget (`sp = 260, stackLimit = 100`)
   succeeds cleanly at `sp' = 132 ≥ 100` via `callChain_no_stackOverflow`. -/
theorem canary_call_chain_budget_exceeded_vs_within_budget :
    allocCallChain sampleCallCert 100 [0, 1] 200 = .failed .stackOverflow ∧
    allocCallChain sampleCallCert 100 [0, 1] 260 = .continue_ 132 ∧
    100 ≤ 132 := by
  have hOk :=
    callChain_no_stackOverflow sampleCallCert 100 [0, 1] 260 (by decide)
  exact ⟨rfl, hOk.1, hOk.2⟩

/-- Sample indirect-call peak stack map: compliant target `1` uses 48 bytes
(within `wcetStack = 64`), whereas oversized target `99` uses 128 bytes. -/
@[expose] def sampleIndirectPeak (f : FnId) : Nat :=
  match Nat.beq f 99 with
  | true => 128
  | false => 48

/-- Negative vs. positive indirect-call controls (static contract + dynamic
prologue check):
1. Target `99` (`128 > 64`) overflows under `evalIndirectCallStatic` and
   `execDynamicIndirectChain` (stack overflow budget exceeded rejected),
2. Target `1` (`48 ≤ 64`) succeeds under `evalIndirectCallStatic` and
   `execDynamicIndirectChain`, preserving `stackLimit = 800 ≤ 816`. -/
theorem canary_indirect_call_controls :
    evalIndirectCallStatic sampleIndirectPeak 1000 200 100 36 99 =
      .stackOverflow ∧
    evalIndirectCallStatic sampleIndirectPeak 100 200 100 36 1 =
      .stackOverflow ∧
    execDynamicIndirectChain 800 [36, 128] 900 = .stackOverflow ∧
    evalIndirectCallStatic sampleIndirectPeak 1000 200 100 36 1 = .ok 816 ∧
    816 + (100 + 36 + sampleIndirectPeak 1) = 1000 ∧
    execDynamicIndirectChain 800 [36, 48] 900 = .ok 816 ∧
    800 ≤ 816 := by
  have hStaticOk :=
    indirect_call_static_contract_no_overflow
      sampleIndirectPeak { wcetStack := 64 } 1000 200 100 36 1
      (by decide) (by decide) (by dsimp only [ValidTargetForContract]; decide)
  have hDynOk :=
    dynamic_stack_check_ok_of_budget 800 [36, 48] 900 (by decide)
  cases hStaticOk with
  | intro spLowest hS =>
    have hSpEq : spLowest = 816 := by
      have hEval :
          evalIndirectCallStatic sampleIndirectPeak 1000 200 100 36 1 =
            .ok 816 := rfl
      rw [hEval] at hS
      injection hS.1 with hEq
      exact hEq.symm
    subst hSpEq
    exact ⟨rfl, rfl, rfl, hS.1, hS.2.2, hDynOk.1, hDynOk.2⟩

/-! ## 5. Combined End-to-End Umbrella Canary -/

/-- Umbrella canary conjoining all positive and negative controls across
partitioned frame isolation, `PNVI-ae-udi` guard separation, `-mno-red-zone`
ISR preservation, `__rust_probestack` guard-page probing, and static/dynamic
direct and indirect stack bounds. -/
theorem canary_stacking_all_controls :
    (¬ PrivateSpillAndSavedInvariant samplePartitionedLayout 1000
        (fun _ => 0xAA) (fun _ => 0xBB) (fun _ => 0xCC)
        (writeFlatByte samplePartitionedRam
          (localByteFlatAddr samplePartitionedLayout 1000 0 24) 0xFF)) ∧
    (inExposedFootprint adjacentExposedLayout 0 116 ∧
      inExposedFootprint adjacentExposedLayout 1 116) ∧
    (∀ a, inExposedFootprint guardedExposedLayout a 116 → a = 0) ∧
    (∀ k,
      inExposedFootprint (samplePartitionedLayout.toExposedAllocLayout 1000)
        k 1008 → k = 0) ∧
    (asyncInterruptClobberBelowSP 1000 (fun _ => 0xDEAD)
        (updateMem (fun _ => 0) (1000 - 16) 0x1234) (1000 - 16) = 0xDEAD) ∧
    StackFrameCompat sampleWordLayout 1000 sampleWordLocals sampleWordSpills
      (asyncInterruptClobberBelowSP 1000 (fun _ => 0xDEAD) sampleWordMem) ∧
    (unprobedAlloc 10000 8192 4096 4096 = .ok 1808) ∧
    (probeStack 10000 8192 4096 4096 = .guardPageTrap 5904) ∧
    (probeStack 16384 6144 4096 4096 = .ok 10240) ∧
    (allocCallChain sampleCallCert 100 [0, 1] 200 = .failed .stackOverflow) ∧
    (allocCallChain sampleCallCert 100 [0, 1] 260 = .continue_ 132) ∧
    (evalIndirectCallStatic sampleIndirectPeak 1000 200 100 36 99 =
      .stackOverflow) ∧
    (execDynamicIndirectChain 800 [36, 128] 900 = .stackOverflow) ∧
    (execDynamicIndirectChain 800 [36, 48] 900 = .ok 816) :=
  ⟨canary_unbounded_ptr_offset_corrupts_spill.2,
   canary_adjacent_exposed_allocs_ambiguous_at_one_past_end,
   canary_guard_byte_separates_pnvi_boundary.1,
   canary_guard_byte_separates_pnvi_boundary.2.1,
   canary_red_zone_isr_corrupts_slot.2.1,
   canary_no_red_zone_frame_survives_isr.1,
   canary_unprobed_guard_bypass_vs_probestack_trap.1,
   canary_unprobed_guard_bypass_vs_probestack_trap.2.2.1,
   canary_probestack_safe_frame_succeeds.2,
   canary_call_chain_budget_exceeded_vs_within_budget.1,
   canary_call_chain_budget_exceeded_vs_within_budget.2.1,
   canary_indirect_call_controls.1,
   canary_indirect_call_controls.2.2.1,
   canary_indirect_call_controls.2.2.2.2.2.1⟩

end Anneal.Backend.StackingCanaries

end
