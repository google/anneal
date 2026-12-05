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
public import Init.Data.Nat.Div.Basic
public import Init.Data.Int.Basic
public import Init.Data.UInt.BasicAux
public import Init.Data.List.Basic
public import Anneal.InitLemmas

public section

/-!
# Verified Stack Frame Lowering and Bounds (`Anneal.Backend.Stacking`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, total `@Nat.rec`/`List.foldr`, zero `_sparseCasesOn`,
axioms `⊆ {propext}`) formalization of activation-frame lowering and hardware
stack safety invariants:

1. **Partitioned Frame Layout & `PNVI-ae-udi` Isolation
   (`PartitionedFrameLayout`):** Separates public address-taken stack locals
   (`fe_stack_data`) from compiler-private spill slots, saved callee-saved
   registers, and the return address by at least one unexposed guard byte
   (`guardBytes ≥ 1`). Proves
   `public_store_preserves_private_spills_and_saved_regs` and
   `guard_byte_eliminates_pnvi_boundary_ambiguity`.
2. **No-Red-Zone Frame Discipline (`-mno-red-zone`):** Models flat-stack
   frame accesses over `[sp, sp + frameSize)` and proves
   `no_red_zone_writeMachLoc`, `interrupt_preserves_active_frames`, and
   `interrupt_preserves_partitioned_frame`: asynchronous interrupts that push
   trap frames into `[0, sp)` leave every active frame slot intact.
3. **Guard-Page Probing (`__rust_probestack`):** Models stride-bounded
   iterative stack probing (`probeStep`, `execProbeStack`, `probeStack`) and
   proves `probe_step_bounded` and `probestack_prevents_guard_bypass`: probing
   at stride `guardPageSize > 0` never bypasses an unmapped guard page
   `[guardLo, guardLo + guardPageSize)`, deterministically traps inside the
   guard page on any allocation reaching or crossing it, and succeeds cleanly
   on safe allocations.
4. **Quantitative Stack Bounds (Static & Dynamic Overflow Freedom):** Proves
   static call-chain overflow freedom (`callChain_no_stackOverflow`), static
   indirect-call soundness (`indirect_call_static_contract_no_overflow`), and
   dynamic prologue stack-limit preservation across arbitrary indirect or
   recursive call chains (`dynamic_stack_check_preserves_limit`).
-/

namespace Anneal.Backend.Stacking

open Anneal.InitLemmas

/-! ## 0. Constructive `Nat` Arithmetic Helpers -/

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) :
    Nat.beq a b = false := by
  cases hEq : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (nat_eq_of_beq hEq))

private theorem nat_ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) :
    a ≠ b := by
  intro hEq
  rw [hEq, nat_beq_refl] at h
  nomatch h

private theorem nat_sub_sub_le (a b : Nat) : a - (a - b) ≤ b := by
  cases Nat.lt_or_ge a b with
  | inl hLt =>
    have hZero : a - b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hLt)
    rw [hZero, Nat.sub_zero]
    exact Nat.le_of_lt hLt
  | inr hGe =>
    rw [nat_sub_sub_self hGe]
    exact Nat.le_refl b

private theorem nat_sub_sub_same_cancel {a b g : Nat}
    (ha : g ≤ a) (hb : g ≤ b) :
    (a - g) - (b - g) = a - b := by
  have ha' : (a - g) + g = a := Nat.sub_add_cancel ha
  have hb' : (b - g) + g = b := Nat.sub_add_cancel hb
  rw [← ha', ← hb', Nat.add_sub_add_right]
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]

private theorem nat_le_of_le_mul_div_add_one {a g : Nat} (hg : 0 < g) :
    a ≤ (Nat.div a g + 1) * g := by
  have hModLt : Nat.mod a g < g := nat_mod_lt a hg
  have hDivMod : g * Nat.div a g + Nat.mod a g = a := nat_div_add_mod a g
  have hStep : g * Nat.div a g + Nat.mod a g ≤ g * Nat.div a g + g :=
    Nat.add_le_add_left (Nat.le_of_lt hModLt) (g * Nat.div a g)
  rw [hDivMod] at hStep
  have hRhs : (Nat.div a g + 1) * g = g * Nat.div a g + g := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (Nat.div a g) g]
  rw [hRhs]
  exact hStep

private theorem nat_sub_le_of_le_add {a b c : Nat} (h : a ≤ b + c) :
    a - c ≤ b := by
  cases Nat.lt_or_ge a c with
  | inl hLt =>
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hLt)]
    exact Nat.zero_le b
  | inr hGe =>
    have hSum : (a - c) + c ≤ b + c := by
      rw [Nat.sub_add_cancel hGe]
      exact h
    exact Nat.le_of_add_le_add_right hSum

private theorem nat_le_sub_of_add_le_left {a b c : Nat} (h : a + b ≤ c) :
    a ≤ c - b :=
  Nat.le_sub_of_add_le h

private theorem nat_sub_le_sub_left_of_le {a b : Nat} (k : Nat) (h : a ≤ b) :
    k - b ≤ k - a := by
  cases Nat.lt_or_ge k b with
  | inl hLt =>
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hLt)]
    exact Nat.zero_le (k - a)
  | inr hGe =>
    have hLeK : a ≤ k := Nat.le_trans h hGe
    have hAdd : (k - b) + a ≤ (k - b) + b := Nat.add_le_add_left h (k - b)
    rw [Nat.sub_add_cancel hGe] at hAdd
    have hAdd' : (k - b) + a ≤ (k - a) + a := by
      rw [Nat.sub_add_cancel hLeK]
      exact hAdd
    exact Nat.le_of_add_le_add_right hAdd'

private theorem nat_add_left_cancel_ne {c a b : Nat} (h : a ≠ b) :
    c + a ≠ c + b := by
  intro hEq
  exact h (Nat.add_left_cancel hEq)

/-! ## 1. Partitioned Activation Frame Layout and `PNVI-ae-udi` Isolation -/

/-- Stack-frame byte permission classification:
- `public_`: bytes in `[ofsPublic, ofsPublic + publicBytes)` (`fe_stack_data`)
  that may be addressed by provenance-bearing user pointers.
- `private_`: compiler-managed guard padding, register-spill slots, saved
  callee-saved registers, and the saved return address. -/
inductive StackPerm where
  | public_
  | private_

/-- Allocation provenance identifier separating frame-local address-taken
allocations from heap and static segments. -/
inductive FrameAllocId where
  | stackLocal (frameId : Nat) (localIdx : Nat)
  | heap (id : Nat)
  | staticSeg (id : Nat)

/-- User-level pointer carrying allocation provenance `prov` and byte offset
`offset` relative to that allocation's base. -/
structure UserPtr where
  prov : FrameAllocId
  offset : Nat

/-- Partitioned activation frame layout separating public address-taken stack
locals from compiler-private frame slots by at least one unexposed guard byte:
- `[ofsPublic, ofsPublic + publicBytes)`: public address-taken locals, where
  local `k < numPublicLocals` occupies
  `[ofsPublic + localRelOffset k, ofsPublic + localRelOffset k + localSize k)`.
- `[ofsPublic + publicBytes, ofsSpills)`: unexposed guard bytes
  (`guardBytes ≥ 1`) preventing `PNVI-ae-udi` one-past-the-end boundary
  ambiguity into private slots.
- `[ofsSpills, ofsSpills + spillBytes)`: private spill slots.
- `[ofsSaved, ofsSaved + savedBytes)`: private saved callee-saved registers.
- `[ofsRetAddr, ofsRetAddr + 8)`: private saved return address. -/
structure PartitionedFrameLayout where
  numPublicLocals : Nat
  localRelOffset : Nat → Nat
  localSize : Nat → Nat
  ofsPublic : Nat
  publicBytes : Nat
  guardBytes : Nat
  ofsSpills : Nat
  spillBytes : Nat
  ofsSaved : Nat
  savedBytes : Nat
  ofsRetAddr : Nat
  frameSize : Nat
  /-- Every address-taken local `k < numPublicLocals` fits inside the public
  sub-block `[0, publicBytes)`. -/
  localsWithinPublic :
    ∀ k, k < numPublicLocals → localRelOffset k + localSize k ≤ publicBytes
  /-- Distinct address-taken locals within the public sub-block are separated
  by at least one unexposed guard byte, preventing `PNVI-ae-udi`
  one-past-the-end boundary ambiguity between sibling locals. -/
  localsGuardSeparated :
    ∀ k1 k2,
      k1 < numPublicLocals →
      k2 < numPublicLocals →
      k1 ≠ k2 →
      localRelOffset k1 + localSize k1 + 1 ≤ localRelOffset k2 ∨
      localRelOffset k2 + localSize k2 + 1 ≤ localRelOffset k1
  /-- At least one unexposed guard byte separates the public sub-block from
  the private spill region. -/
  guardPositive : 1 ≤ guardBytes
  /-- Ordered non-overlapping region layout inside `[0, frameSize)`. -/
  publicToSpills : ofsPublic + publicBytes + guardBytes ≤ ofsSpills
  spillsToSaved : ofsSpills + spillBytes ≤ ofsSaved
  savedToRetAddr : ofsSaved + savedBytes ≤ ofsRetAddr
  retAddrToEnd : ofsRetAddr + 8 ≤ frameSize

/-- Checks whether frame offset `ofs` lies inside address-taken local `k`'s
byte range starting at `ofsPublic + localRelOffset k` of length `localSize k`.
-/
@[expose] def PartitionedFrameLayout.inPublicLocalRange
    (fl : PartitionedFrameLayout) (k ofs : Nat) : Bool :=
  Nat.ble (fl.ofsPublic + fl.localRelOffset k) ofs &&
  Nat.blt ofs (fl.ofsPublic + fl.localRelOffset k + fl.localSize k)

/-- Total `@Nat.rec` scan checking whether `ofs` belongs to any address-taken
local `k < n` (`0` `._unsafe_rec`). -/
@[expose] def PartitionedFrameLayout.inAnyPublicLocalAux
    (fl : PartitionedFrameLayout) (ofs : Nat) (n : Nat) : Bool :=
  @Nat.rec (fun _ => Bool)
    false
    (fun k ih => fl.inPublicLocalRange k ofs || ih)
    n

private theorem inAnyPublicLocalAux_true_of_lt (fl : PartitionedFrameLayout)
    (ofs : Nat) :
    ∀ {n k : Nat},
      k < n →
      fl.inPublicLocalRange k ofs = true →
      fl.inAnyPublicLocalAux ofs n = true
  | 0, _, hk, _ => nomatch hk
  | n + 1, k, hk, hHit => by
    change (fl.inPublicLocalRange n ofs || fl.inAnyPublicLocalAux ofs n) = true
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl hLt =>
      rw [inAnyPublicLocalAux_true_of_lt fl ofs hLt hHit]
      cases fl.inPublicLocalRange n ofs <;> rfl
    | inr hEq =>
      subst hEq
      rw [hHit]
      rfl

/-- Permission classification of frame offset `ofs` relative to `sp`: returns
`.public_` iff `ofs` falls inside some declared address-taken local
`k < fl.numPublicLocals`, and `.private_` on inter-local guard padding,
trailing guard bytes, spill slots, saved registers, and return address. -/
@[expose] def PartitionedFrameLayout.framePerm (fl : PartitionedFrameLayout)
    (ofs : Nat) : StackPerm :=
  match fl.inAnyPublicLocalAux ofs fl.numPublicLocals with
  | true => .public_
  | false => .private_

/-- Provenance-and-bounds validity for dereferencing user pointer `p` against
an address-taken stack local in `activeFrameId`. -/
@[expose] def inBoundsStackLocal (fl : PartitionedFrameLayout)
    (activeFrameId : Nat) (p : UserPtr) : Prop :=
  ∃ k,
    k < fl.numPublicLocals ∧
    p.prov = .stackLocal activeFrameId k ∧
    p.offset < fl.localSize k

/-- Concrete flat-RAM byte address for byte offset `ofs` inside address-taken
local `k` of a frame rooted at hardware stack pointer `sp`. -/
@[expose] def localByteFlatAddr (fl : PartitionedFrameLayout)
    (sp k ofs : Nat) : Nat :=
  sp + fl.ofsPublic + fl.localRelOffset k + ofs

/-- Functional byte update in flat hardware RAM. -/
@[expose] def writeFlatByte (ram : Nat → UInt8) (addr : Nat) (val : UInt8) :
    Nat → UInt8 :=
  fun a =>
    match Nat.beq a addr with
    | true => val
    | false => ram a

theorem writeFlatByte_same (ram : Nat → UInt8) (addr : Nat) (val : UInt8) :
    writeFlatByte ram addr val addr = val := by
  dsimp only [writeFlatByte]
  rw [nat_beq_refl]

theorem writeFlatByte_other (ram : Nat → UInt8) {a addr : Nat}
    (hNe : a ≠ addr) (val : UInt8) :
    writeFlatByte ram addr val a = ram a := by
  dsimp only [writeFlatByte]
  rw [nat_beq_false_of_ne hNe]

/-- Agreement between compiler-private frame contents (spill bytes, saved
callee-saved register bytes, and return-address bytes) and flat hardware RAM
rooted at stack pointer `sp`. -/
@[expose] def PrivateSpillAndSavedInvariant (fl : PartitionedFrameLayout)
    (sp : Nat) (spillSlotBytes : Nat → UInt8) (savedRegBytes : Nat → UInt8)
    (retAddrBytes : Nat → UInt8) (ram : Nat → UInt8) : Prop :=
  (∀ sOfs, sOfs < fl.spillBytes →
    ram (sp + fl.ofsSpills + sOfs) = spillSlotBytes sOfs) ∧
  (∀ cOfs, cOfs < fl.savedBytes →
    ram (sp + fl.ofsSaved + cOfs) = savedRegBytes cOfs) ∧
  (∀ rOfs, rOfs < 8 →
    ram (sp + fl.ofsRetAddr + rOfs) = retAddrBytes rOfs)

/-- Any in-bounds byte offset `ofs < fl.localSize k` of address-taken local
`k < fl.numPublicLocals` maps strictly inside
`[sp + fl.ofsPublic, sp + fl.ofsPublic + fl.publicBytes)` and carries
`.public_` frame permission. -/
theorem inBounds_local_maps_to_public_region (fl : PartitionedFrameLayout)
    (sp k ofs : Nat) (hk : k < fl.numPublicLocals)
    (hOfs : ofs < fl.localSize k) :
    let addr := localByteFlatAddr fl sp k ofs
    sp + fl.ofsPublic ≤ addr ∧
    addr < sp + fl.ofsPublic + fl.publicBytes ∧
    fl.framePerm (addr - sp) = .public_ := by
  have hSub : fl.localRelOffset k + fl.localSize k ≤ fl.publicBytes :=
    fl.localsWithinPublic k hk
  have hRelLt : fl.localRelOffset k + ofs < fl.publicBytes :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hOfs (fl.localRelOffset k)) hSub
  have hAssoc :
      localByteFlatAddr fl sp k ofs =
        (sp + fl.ofsPublic) + (fl.localRelOffset k + ofs) := by
    dsimp only [localByteFlatAddr]
    rw [Nat.add_assoc (sp + fl.ofsPublic) (fl.localRelOffset k) ofs]
  have hGe : sp + fl.ofsPublic ≤ localByteFlatAddr fl sp k ofs := by
    rw [hAssoc]
    exact Nat.le_add_right (sp + fl.ofsPublic) (fl.localRelOffset k + ofs)
  have hLt : localByteFlatAddr fl sp k ofs < sp + fl.ofsPublic + fl.publicBytes := by
    rw [hAssoc]
    exact Nat.add_lt_add_left hRelLt (sp + fl.ofsPublic)
  have hSubSp :
      localByteFlatAddr fl sp k ofs - sp =
        fl.ofsPublic + (fl.localRelOffset k + ofs) := by
    rw [hAssoc, Nat.add_assoc sp fl.ofsPublic (fl.localRelOffset k + ofs),
        nat_add_sub_cancel_left]
  have hBleTrue :
      Nat.ble (fl.ofsPublic + fl.localRelOffset k)
        (localByteFlatAddr fl sp k ofs - sp) = true := by
    rw [hSubSp, ← Nat.add_assoc fl.ofsPublic (fl.localRelOffset k) ofs]
    exact (nat_ble_iff _ _).2
      (Nat.le_add_right (fl.ofsPublic + fl.localRelOffset k) ofs)
  have hBltTrue :
      Nat.blt (localByteFlatAddr fl sp k ofs - sp)
        (fl.ofsPublic + fl.localRelOffset k + fl.localSize k) = true := by
    rw [hSubSp, ← Nat.add_assoc fl.ofsPublic (fl.localRelOffset k) ofs]
    exact (nat_blt_iff _ _).2
      (Nat.add_lt_add_left hOfs (fl.ofsPublic + fl.localRelOffset k))
  have hRangeTrue :
      fl.inPublicLocalRange k (localByteFlatAddr fl sp k ofs - sp) = true := by
    dsimp only [PartitionedFrameLayout.inPublicLocalRange]
    rw [hBleTrue, hBltTrue]
    rfl
  have hAnyTrue :
      fl.inAnyPublicLocalAux (localByteFlatAddr fl sp k ofs - sp)
        fl.numPublicLocals = true :=
    inAnyPublicLocalAux_true_of_lt fl (localByteFlatAddr fl sp k ofs - sp)
      hk hRangeTrue
  dsimp only
  refine ⟨hGe, hLt, ?_⟩
  dsimp only [PartitionedFrameLayout.framePerm]
  rw [hAnyTrue]

/-- Distinct address-taken locals within the public sub-block are pairwise
disjoint at the byte level (immediate consequence of `localsGuardSeparated`). -/
theorem PartitionedFrameLayout.localsDisjoint (fl : PartitionedFrameLayout)
    (k1 k2 o1 o2 : Nat)
    (hk1 : k1 < fl.numPublicLocals) (hk2 : k2 < fl.numPublicLocals)
    (hNe : k1 ≠ k2) (ho1 : o1 < fl.localSize k1) (ho2 : o2 < fl.localSize k2) :
    fl.localRelOffset k1 + o1 ≠ fl.localRelOffset k2 + o2 := by
  cases fl.localsGuardSeparated k1 k2 hk1 hk2 hNe with
  | inl hSep =>
    have hLt1 : fl.localRelOffset k1 + o1 < fl.localRelOffset k1 + fl.localSize k1 :=
      Nat.add_lt_add_left ho1 (fl.localRelOffset k1)
    have hLe2 : fl.localRelOffset k1 + fl.localSize k1 ≤ fl.localRelOffset k2 :=
      Nat.le_trans (Nat.le_succ _) hSep
    exact Nat.ne_of_lt
      (Nat.lt_of_lt_of_le hLt1
        (Nat.le_trans hLe2 (Nat.le_add_right (fl.localRelOffset k2) o2)))
  | inr hSep =>
    have hLt2 : fl.localRelOffset k2 + o2 < fl.localRelOffset k2 + fl.localSize k2 :=
      Nat.add_lt_add_left ho2 (fl.localRelOffset k2)
    have hLe1 : fl.localRelOffset k2 + fl.localSize k2 ≤ fl.localRelOffset k1 :=
      Nat.le_trans (Nat.le_succ _) hSep
    exact Nat.ne_of_gt
      (Nat.lt_of_lt_of_le hLt2
        (Nat.le_trans hLe1 (Nat.le_add_right (fl.localRelOffset k1) o1)))

/-- Any byte store through a provenance-valid, in-bounds user pointer
(`inBoundsStackLocal fl activeFrameId p`):
1. Resolves to its owning address-taken local `k < fl.numPublicLocals`
   (`p.prov = .stackLocal activeFrameId k`),
2. Targets a `.public_` offset inside
   `[sp + ofsPublic, sp + ofsPublic + publicBytes)`,
3. Preserves `PrivateSpillAndSavedInvariant` (spills, callee-saved registers,
   and return address remain pointwise untouched),
4. Leaves all memory outside `[sp, sp + fl.frameSize)` unchanged, and
5. Leaves all distinct address-taken locals `k' ≠ k` in the same frame
   unchanged. -/
theorem public_store_preserves_private_spills_and_saved_regs
    (fl : PartitionedFrameLayout) (activeFrameId sp : Nat)
    (spillSlotBytes savedRegBytes retAddrBytes : Nat → UInt8)
    (ram : Nat → UInt8) (p : UserPtr) (val : UInt8)
    (hIn : inBoundsStackLocal fl activeFrameId p)
    (hPriv : PrivateSpillAndSavedInvariant fl sp
               spillSlotBytes savedRegBytes retAddrBytes ram) :
    ∃ k,
      k < fl.numPublicLocals ∧
      p.prov = .stackLocal activeFrameId k ∧
      let addr := localByteFlatAddr fl sp k p.offset
      let ram' := writeFlatByte ram addr val
      fl.framePerm (addr - sp) = .public_ ∧
      PrivateSpillAndSavedInvariant fl sp
        spillSlotBytes savedRegBytes retAddrBytes ram' ∧
      (∀ extAddr, (extAddr < sp ∨ sp + fl.frameSize ≤ extAddr) →
        ram' extAddr = ram extAddr) ∧
      (∀ k' ofs', k' < fl.numPublicLocals → k' ≠ k → ofs' < fl.localSize k' →
        ram' (localByteFlatAddr fl sp k' ofs') =
          ram (localByteFlatAddr fl sp k' ofs')) := by
  cases hIn with
  | intro k hkRest =>
    have hk : k < fl.numPublicLocals := hkRest.1
    have hProv : p.prov = .stackLocal activeFrameId k := hkRest.2.1
    have hOfs : p.offset < fl.localSize k := hkRest.2.2
    have hPubRegion := inBounds_local_maps_to_public_region fl sp k p.offset hk hOfs
    have hAddrGePub : sp + fl.ofsPublic ≤ localByteFlatAddr fl sp k p.offset :=
      hPubRegion.1
    have hAddrLtPub :
        localByteFlatAddr fl sp k p.offset < sp + fl.ofsPublic + fl.publicBytes :=
      hPubRegion.2.1
    have hPubLeSpills : fl.ofsPublic + fl.publicBytes ≤ fl.ofsSpills :=
      Nat.le_trans
        (Nat.le_add_right (fl.ofsPublic + fl.publicBytes) fl.guardBytes)
        fl.publicToSpills
    have hSpillsLeSaved : fl.ofsSpills ≤ fl.ofsSaved :=
      Nat.le_trans (Nat.le_add_right fl.ofsSpills fl.spillBytes) fl.spillsToSaved
    have hSavedLeRet : fl.ofsSaved ≤ fl.ofsRetAddr :=
      Nat.le_trans (Nat.le_add_right fl.ofsSaved fl.savedBytes) fl.savedToRetAddr
    have hRetLeFrame : fl.ofsRetAddr ≤ fl.frameSize :=
      Nat.le_trans (Nat.le_add_right fl.ofsRetAddr 8) fl.retAddrToEnd
    have hAddrLtSpills : localByteFlatAddr fl sp k p.offset < sp + fl.ofsSpills := by
      have hLe : sp + fl.ofsPublic + fl.publicBytes ≤ sp + fl.ofsSpills := by
        rw [Nat.add_assoc sp fl.ofsPublic fl.publicBytes]
        exact Nat.add_le_add_left hPubLeSpills sp
      exact Nat.lt_of_lt_of_le hAddrLtPub hLe
    have hAddrLtSaved : localByteFlatAddr fl sp k p.offset < sp + fl.ofsSaved :=
      Nat.lt_of_lt_of_le hAddrLtSpills (Nat.add_le_add_left hSpillsLeSaved sp)
    have hAddrLtRet : localByteFlatAddr fl sp k p.offset < sp + fl.ofsRetAddr :=
      Nat.lt_of_lt_of_le hAddrLtSaved (Nat.add_le_add_left hSavedLeRet sp)
    have hAddrLtFrame : localByteFlatAddr fl sp k p.offset < sp + fl.frameSize :=
      Nat.lt_of_lt_of_le hAddrLtRet (Nat.add_le_add_left hRetLeFrame sp)
    have hSpLeAddr : sp ≤ localByteFlatAddr fl sp k p.offset :=
      Nat.le_trans (Nat.le_add_right sp fl.ofsPublic) hAddrGePub
    refine ⟨k, hk, hProv, ?_⟩
    dsimp only
    refine ⟨hPubRegion.2.2, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro sOfs hsOfs
        have hLt : localByteFlatAddr fl sp k p.offset < sp + fl.ofsSpills + sOfs :=
          Nat.lt_of_lt_of_le hAddrLtSpills (Nat.le_add_right (sp + fl.ofsSpills) sOfs)
        rw [writeFlatByte_other ram (Nat.ne_of_gt hLt) val]
        exact hPriv.1 sOfs hsOfs
      · intro cOfs hcOfs
        have hLt : localByteFlatAddr fl sp k p.offset < sp + fl.ofsSaved + cOfs :=
          Nat.lt_of_lt_of_le hAddrLtSaved (Nat.le_add_right (sp + fl.ofsSaved) cOfs)
        rw [writeFlatByte_other ram (Nat.ne_of_gt hLt) val]
        exact hPriv.2.1 cOfs hcOfs
      · intro rOfs hrOfs
        have hLt : localByteFlatAddr fl sp k p.offset < sp + fl.ofsRetAddr + rOfs :=
          Nat.lt_of_lt_of_le hAddrLtRet (Nat.le_add_right (sp + fl.ofsRetAddr) rOfs)
        rw [writeFlatByte_other ram (Nat.ne_of_gt hLt) val]
        exact hPriv.2.2 rOfs hrOfs
    · intro extAddr hOut
      cases hOut with
      | inl hBelow =>
        have hLt : extAddr < localByteFlatAddr fl sp k p.offset :=
          Nat.lt_of_lt_of_le hBelow hSpLeAddr
        exact writeFlatByte_other ram (Nat.ne_of_lt hLt) val
      | inr hAbove =>
        have hLt : localByteFlatAddr fl sp k p.offset < extAddr :=
          Nat.lt_of_lt_of_le hAddrLtFrame hAbove
        exact writeFlatByte_other ram (Nat.ne_of_gt hLt) val
    · intro k' ofs' hk' hNeK hOfs'
      have hRelNe :
          fl.localRelOffset k' + ofs' ≠ fl.localRelOffset k + p.offset :=
        fl.localsDisjoint k' k ofs' p.offset hk' hk hNeK hOfs' hOfs
      have hAddrNe :
          localByteFlatAddr fl sp k' ofs' ≠ localByteFlatAddr fl sp k p.offset := by
        dsimp only [localByteFlatAddr]
        rw [Nat.add_assoc (sp + fl.ofsPublic) (fl.localRelOffset k') ofs',
            Nat.add_assoc (sp + fl.ofsPublic) (fl.localRelOffset k) p.offset]
        exact nat_add_left_cancel_ne hRelNe
      exact writeFlatByte_other ram hAddrNe val

/-- Layout of exposed allocations under `PNVI-ae-udi`
(`ptr::with_exposed_provenance`), where each exposed allocation `a` owns the
closed integer-address footprint `[base a, base a + size a]` including its
one-past-the-end address. -/
structure ExposedAllocLayout where
  base : Nat → Nat
  size : Nat → Nat
  exposed : Nat → Bool

/-- `addr` belongs to the `PNVI-ae-udi` closed footprint
`[base a, base a + size a]` of an exposed allocation `a`. -/
@[expose] def inExposedFootprint (L : ExposedAllocLayout)
    (a addr : Nat) : Prop :=
  L.exposed a = true ∧ L.base a ≤ addr ∧ addr ≤ L.base a + L.size a

/-- Guard-separated exposed allocation layout: every pair of distinct exposed
allocations is separated by at least one unexposed guard byte. -/
@[expose] def GuardSeparated (L : ExposedAllocLayout) : Prop :=
  ∀ a1 a2,
    L.exposed a1 = true →
    L.exposed a2 = true →
    a1 ≠ a2 →
    L.base a1 + L.size a1 + 1 ≤ L.base a2 ∨
    L.base a2 + L.size a2 + 1 ≤ L.base a1

/-- Projects the public address-taken locals of a `PartitionedFrameLayout`
rooted at `sp` into an `ExposedAllocLayout` where local `k` is exposed iff
`k < fl.numPublicLocals`, at base `sp + fl.ofsPublic + fl.localRelOffset k`
with size `fl.localSize k`. -/
@[expose] def PartitionedFrameLayout.toExposedAllocLayout
    (fl : PartitionedFrameLayout) (sp : Nat) : ExposedAllocLayout where
  base := fun k => sp + fl.ofsPublic + fl.localRelOffset k
  size := fl.localSize
  exposed := fun k => Nat.blt k fl.numPublicLocals

/-- Any `GuardSeparated` exposed allocation layout makes `PNVI-ae-udi`
integer-to-provenance resolution deterministic: any integer address belongs to
the closed `[base a, base a + size a]` footprint of at most one exposed
allocation (`a1 = a2`). -/
theorem guard_separated_footprints_unique
    (L : ExposedAllocLayout) (hGuard : GuardSeparated L) :
    ∀ addr a1 a2,
      inExposedFootprint L a1 addr →
      inExposedFootprint L a2 addr →
      a1 = a2 := by
  intro addr a1 a2 hIn1 hIn2
  cases hEqB : Nat.beq a1 a2 with
  | true => exact nat_eq_of_beq hEqB
  | false =>
    have hNe : a1 ≠ a2 := nat_ne_of_beq_false hEqB
    cases hGuard a1 a2 hIn1.1 hIn2.1 hNe with
    | inl hSep =>
      have hBad : L.base a1 + L.size a1 + 1 ≤ L.base a1 + L.size a1 :=
        Nat.le_trans hSep (Nat.le_trans hIn2.2.1 hIn1.2.2)
      exact False.elim (Nat.not_lt_of_ge hBad (Nat.lt_succ_self _))
    | inr hSep =>
      have hBad : L.base a2 + L.size a2 + 1 ≤ L.base a2 + L.size a2 :=
        Nat.le_trans hSep (Nat.le_trans hIn1.2.1 hIn2.2.2)
      exact False.elim (Nat.not_lt_of_ge hBad (Nat.lt_succ_self _))

/-- Every `PartitionedFrameLayout` rooted at `sp` projects to a
`GuardSeparated` `ExposedAllocLayout` over its public address-taken locals. -/
theorem partitionedFrame_guardSeparated (fl : PartitionedFrameLayout)
    (sp : Nat) : GuardSeparated (fl.toExposedAllocLayout sp) := by
  intro k1 k2 hExp1 hExp2 hNe
  have hk1 : k1 < fl.numPublicLocals := (nat_blt_iff k1 fl.numPublicLocals).1 hExp1
  have hk2 : k2 < fl.numPublicLocals := (nat_blt_iff k2 fl.numPublicLocals).1 hExp2
  dsimp only [PartitionedFrameLayout.toExposedAllocLayout]
  cases fl.localsGuardSeparated k1 k2 hk1 hk2 hNe with
  | inl hSep =>
    left
    rw [Nat.add_assoc (sp + fl.ofsPublic) (fl.localRelOffset k1) (fl.localSize k1),
        Nat.add_assoc (sp + fl.ofsPublic) (fl.localRelOffset k1 + fl.localSize k1) 1]
    exact Nat.add_le_add_left hSep (sp + fl.ofsPublic)
  | inr hSep =>
    right
    rw [Nat.add_assoc (sp + fl.ofsPublic) (fl.localRelOffset k2) (fl.localSize k2),
        Nat.add_assoc (sp + fl.ofsPublic) (fl.localRelOffset k2 + fl.localSize k2) 1]
    exact Nat.add_le_add_left hSep (sp + fl.ofsPublic)

/-- In any `PartitionedFrameLayout` rooted at `sp`, placing at least one
unexposed guard byte between sibling public locals and between `publicBytes`
and `ofsSpills`:
1. Makes `PNVI-ae-udi` integer-to-provenance resolution deterministic across
   all public locals of the frame (`k1 = k2`), and
2. Keeps even a one-past-the-end address (`ofs ≤ fl.localSize k`) of any public
   local strictly below `sp + fl.ofsSpills`. -/
theorem guard_byte_eliminates_pnvi_boundary_ambiguity
    (fl : PartitionedFrameLayout) (sp : Nat) :
    (∀ addr k1 k2,
      inExposedFootprint (fl.toExposedAllocLayout sp) k1 addr →
      inExposedFootprint (fl.toExposedAllocLayout sp) k2 addr →
      k1 = k2) ∧
    (∀ k ofs,
      k < fl.numPublicLocals →
      ofs ≤ fl.localSize k →
      localByteFlatAddr fl sp k ofs < sp + fl.ofsSpills) := by
  constructor
  · exact guard_separated_footprints_unique
      (fl.toExposedAllocLayout sp) (partitionedFrame_guardSeparated fl sp)
  · intro k ofs hk hOfsLe
    have hRelLe : fl.localRelOffset k + ofs ≤ fl.publicBytes :=
      Nat.le_trans (Nat.add_le_add_left hOfsLe (fl.localRelOffset k))
        (fl.localsWithinPublic k hk)
    have hStep1 :
        fl.ofsPublic + (fl.localRelOffset k + ofs) + 1 ≤
          fl.ofsPublic + fl.publicBytes + fl.guardBytes :=
      Nat.add_le_add (Nat.add_le_add_left hRelLe fl.ofsPublic) fl.guardPositive
    have hStep2 : fl.ofsPublic + (fl.localRelOffset k + ofs) + 1 ≤ fl.ofsSpills :=
      Nat.le_trans hStep1 fl.publicToSpills
    have hStep3 :
        sp + (fl.ofsPublic + (fl.localRelOffset k + ofs) + 1) ≤
          sp + fl.ofsSpills :=
      Nat.add_le_add_left hStep2 sp
    have hRewrite :
        sp + (fl.ofsPublic + (fl.localRelOffset k + ofs) + 1) =
          localByteFlatAddr fl sp k ofs + 1 := by
      dsimp only [localByteFlatAddr]
      rw [Nat.add_assoc (sp + fl.ofsPublic) (fl.localRelOffset k) ofs,
          Nat.add_assoc sp fl.ofsPublic (fl.localRelOffset k + ofs),
          Nat.add_assoc sp (fl.ofsPublic + (fl.localRelOffset k + ofs)) 1]
    rw [hRewrite] at hStep3
    exact hStep3

/-! ## 2. Flat-Stack Frame Model and `-mno-red-zone` Discipline -/

/-- Abstract function-local stack slot identifier. -/
abbrev LocalSlot := Nat

/-- Private spill-slot identifier. -/
abbrev SpillSlot := Nat

/-- Function identifier in a call graph. -/
abbrev FnId := Nat

/-- Physical machine register identifier. -/
structure PReg where
  idx : Nat

/-- Machine-level stack failure conditions. -/
inductive FailureKind where
  | stackOverflow
  | outOfBoundsStackAccess
  | invalidControlFlow

/-- Outcome of a single small-step machine transition. -/
inductive StepResult (State : Type) (Obs : Type) where
  | continue_ (next : State)
  | terminal (obs : Obs)
  | failed (err : FailureKind)
  | stuck

/-- Word-indexed activation frame layout computed by stack lowering:
- `[0, numLocals)`: local slots,
- `[numLocals, numLocals + numSpills)`: private spill slots,
- `[numLocals + numSpills, frameSize)`: saved callee-saved registers. -/
structure FrameLayout where
  numLocals : Nat
  numSpills : Nat
  numSavedRegs : Nat

/-- Total static frame size `S(f)` in word slots. -/
@[expose] def FrameLayout.frameSize (fl : FrameLayout) : Nat :=
  fl.numLocals + fl.numSpills + fl.numSavedRegs

/-- Offset of a local slot from `sp`. -/
@[expose] def FrameLayout.localOffset (_fl : FrameLayout)
    (slot : LocalSlot) : Nat :=
  slot

/-- Offset of a spill slot from `sp`. -/
@[expose] def FrameLayout.spillOffset (fl : FrameLayout)
    (s : SpillSlot) : Nat :=
  fl.numLocals + s

/-- Offset of a saved register slot from `sp`. -/
@[expose] def FrameLayout.savedRegOffset (fl : FrameLayout)
    (idx : Nat) : Nat :=
  fl.numLocals + fl.numSpills + idx

theorem localOffset_lt_frameSize (fl : FrameLayout) {slot : Nat}
    (h : slot < fl.numLocals) : fl.localOffset slot < fl.frameSize := by
  dsimp only [FrameLayout.localOffset, FrameLayout.frameSize]
  exact Nat.lt_of_lt_of_le h
    (Nat.le_trans (Nat.le_add_right fl.numLocals fl.numSpills)
      (Nat.le_add_right (fl.numLocals + fl.numSpills) fl.numSavedRegs))

theorem spillOffset_lt_frameSize (fl : FrameLayout) {s : Nat}
    (h : s < fl.numSpills) : fl.spillOffset s < fl.frameSize := by
  dsimp only [FrameLayout.spillOffset, FrameLayout.frameSize]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h fl.numLocals)
    (Nat.le_add_right (fl.numLocals + fl.numSpills) fl.numSavedRegs)

theorem savedRegOffset_lt_frameSize (fl : FrameLayout) {idx : Nat}
    (h : idx < fl.numSavedRegs) : fl.savedRegOffset idx < fl.frameSize := by
  dsimp only [FrameLayout.savedRegOffset, FrameLayout.frameSize]
  exact Nat.add_lt_add_left h (fl.numLocals + fl.numSpills)

theorem local_spill_disjoint (fl : FrameLayout) {slot s : Nat}
    (h : slot < fl.numLocals) :
    fl.localOffset slot ≠ fl.spillOffset s := by
  dsimp only [FrameLayout.localOffset, FrameLayout.spillOffset]
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right fl.numLocals s))

theorem local_saved_disjoint (fl : FrameLayout) {slot idx : Nat}
    (h : slot < fl.numLocals) :
    fl.localOffset slot ≠ fl.savedRegOffset idx := by
  dsimp only [FrameLayout.localOffset, FrameLayout.savedRegOffset]
  exact Nat.ne_of_lt
    (Nat.lt_of_lt_of_le h
      (Nat.le_trans (Nat.le_add_right fl.numLocals fl.numSpills)
        (Nat.le_add_right (fl.numLocals + fl.numSpills) idx)))

theorem spill_saved_disjoint (fl : FrameLayout) {s idx : Nat}
    (h : s < fl.numSpills) :
    fl.spillOffset s ≠ fl.savedRegOffset idx := by
  dsimp only [FrameLayout.spillOffset, FrameLayout.savedRegOffset]
  exact Nat.ne_of_lt
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h fl.numLocals)
      (Nat.le_add_right (fl.numLocals + fl.numSpills) idx))

/-- Physical machine location after stack lowering folds locals and spills into
non-negative `sp`-relative offsets `[sp + off]`. -/
inductive MachLoc where
  | preg (r : PReg)
  | stackOffset (off : Nat)

/-- Functional update of a physical register map. -/
@[expose] def updatePReg (pregs : PReg → Int) (r : PReg) (val : Int) :
    PReg → Int :=
  fun r' =>
    match Nat.beq r'.idx r.idx with
    | true => val
    | false => pregs r'

/-- Functional update of flat word-addressed stack memory. -/
@[expose] def updateMem (mem : Nat → Int) (addr : Nat) (val : Int) :
    Nat → Int :=
  fun a =>
    match Nat.beq a addr with
    | true => val
    | false => mem a

theorem updateMem_same (mem : Nat → Int) (addr : Nat) (val : Int) :
    updateMem mem addr val addr = val := by
  dsimp only [updateMem]
  rw [nat_beq_refl]

theorem updateMem_other (mem : Nat → Int) {a addr : Nat}
    (hNe : a ≠ addr) (val : Int) :
    updateMem mem addr val a = mem a := by
  dsimp only [updateMem]
  rw [nat_beq_false_of_ne hNe]

/-- Reads a `MachLoc`, checking hardware stack bounds `[stackLimit, stackBase)`
on `.stackOffset off`. -/
@[expose] def readMachLoc (pregs : PReg → Int) (sp : Nat) (mem : Nat → Int)
    (stackLimit stackBase : Nat) (loc : MachLoc) :
    Except FailureKind Int :=
  match loc with
  | .preg r => .ok (pregs r)
  | .stackOffset off =>
      match Nat.blt sp stackLimit with
      | true => .error .stackOverflow
      | false =>
          match Nat.ble stackBase (sp + off) with
          | true => .error .outOfBoundsStackAccess
          | false => .ok (mem (sp + off))

/-- Writes `val` to a `MachLoc`, checking hardware stack bounds on
`.stackOffset off`. Because `off : Nat`, `sp + off ≥ sp` structurally enforces
`-mno-red-zone`. -/
@[expose] def writeMachLoc (pregs : PReg → Int) (sp : Nat) (mem : Nat → Int)
    (stackLimit stackBase : Nat) (loc : MachLoc) (val : Int) :
    Except FailureKind ((PReg → Int) × (Nat → Int)) :=
  match loc with
  | .preg r => .ok (updatePReg pregs r val, mem)
  | .stackOffset off =>
      match Nat.blt sp stackLimit with
      | true => .error .stackOverflow
      | false =>
          match Nat.ble stackBase (sp + off) with
          | true => .error .outOfBoundsStackAccess
          | false => .ok (pregs, updateMem mem (sp + off) val)

/-- Agreement between abstract `(locals, spills)` and flat stack memory inside
`[sp, sp + fl.frameSize)`. -/
@[expose] def StackFrameCompat (fl : FrameLayout) (sp : Nat)
    (locals : LocalSlot → Int) (spills : SpillSlot → Int)
    (mem : Nat → Int) : Prop :=
  (∀ slot, slot < fl.numLocals → mem (sp + fl.localOffset slot) = locals slot) ∧
  (∀ s, s < fl.numSpills → mem (sp + fl.spillOffset s) = spills s)

/-- Read-after-write round-trip for `readMachLoc` and `writeMachLoc`: any
successful write to `loc` is observed immediately by `readMachLoc` at `loc`. -/
theorem readMachLoc_writeMachLoc_same {pregs pregs' : PReg → Int}
    {sp stackLimit stackBase : Nat} {mem mem' : Nat → Int}
    {loc : MachLoc} {val : Int}
    (hW : writeMachLoc pregs sp mem stackLimit stackBase loc val =
          .ok (pregs', mem')) :
    readMachLoc pregs' sp mem' stackLimit stackBase loc = .ok val := by
  cases loc with
  | preg r =>
    dsimp only [writeMachLoc] at hW
    injection hW with hPair
    injection hPair with hPregs _
    subst hPregs
    dsimp only [readMachLoc, updatePReg]
    rw [nat_beq_refl]
  | stackOffset off =>
    dsimp only [writeMachLoc] at hW
    cases hLim : Nat.blt sp stackLimit with
    | true =>
      rw [hLim] at hW
      nomatch hW
    | false =>
      rw [hLim] at hW
      cases hBase : Nat.ble stackBase (sp + off) with
      | true =>
        rw [hBase] at hW
        nomatch hW
      | false =>
        rw [hBase] at hW
        injection hW with hPair
        injection hPair with _ hMem
        subst hMem
        dsimp only [readMachLoc]
        rw [hLim, hBase, updateMem_same]

/-- Every successful memory write through `writeMachLoc` targets
`sp + off ≥ sp`, so no instruction writes to the red zone `[0, sp)`. -/
theorem no_red_zone_writeMachLoc {pregs pregs' : PReg → Int}
    {sp stackLimit stackBase : Nat} {mem mem' : Nat → Int}
    {loc : MachLoc} {val : Int}
    (hW : writeMachLoc pregs sp mem stackLimit stackBase loc val =
          .ok (pregs', mem')) :
    ∀ addr, addr < sp → mem' addr = mem addr := by
  intro addr hLt
  cases loc with
  | preg r =>
    dsimp only [writeMachLoc] at hW
    injection hW with hPair
    injection hPair with _ hMem
    subst hMem
    rfl
  | stackOffset off =>
    dsimp only [writeMachLoc] at hW
    cases hLim : Nat.blt sp stackLimit with
    | true =>
      rw [hLim] at hW
      nomatch hW
    | false =>
      rw [hLim] at hW
      cases hBase : Nat.ble stackBase (sp + off) with
      | true =>
        rw [hBase] at hW
        nomatch hW
      | false =>
        rw [hBase] at hW
        injection hW with hPair
        injection hPair with _ hMem
        subst hMem
        have hLtOff : addr < sp + off :=
          Nat.lt_of_lt_of_le hLt (Nat.le_add_right sp off)
        exact updateMem_other mem (Nat.ne_of_lt hLtOff) val

/-- Models an asynchronous interrupt or exception handler that pushes its trap
frame into `[0, sp)`, clobbering all word addresses strictly below `sp`. -/
@[expose] def asyncInterruptClobberBelowSP (sp : Nat)
    (intrFrame : Nat → Int) (mem : Nat → Int) : Nat → Int :=
  fun addr =>
    match Nat.blt addr sp with
    | true => intrFrame addr
    | false => mem addr

/-- Byte-level counterpart of `asyncInterruptClobberBelowSP` clobbering all
flat-RAM bytes strictly below `sp`. -/
@[expose] def asyncInterruptClobberBytesBelowSP (sp : Nat)
    (intrBytes : Nat → UInt8) (ram : Nat → UInt8) : Nat → UInt8 :=
  fun addr =>
    match Nat.blt addr sp with
    | true => intrBytes addr
    | false => ram addr

/-- Under `-mno-red-zone`, every `readMachLoc` result (register or active stack
offset `sp + off ≥ sp`) is invariant under an asynchronous interrupt clobbering
`[0, sp)`. -/
theorem interrupt_preserves_readMachLoc (pregs : PReg → Int) (sp : Nat)
    (mem intrFrame : Nat → Int) (stackLimit stackBase : Nat) (loc : MachLoc) :
    readMachLoc pregs sp (asyncInterruptClobberBelowSP sp intrFrame mem)
      stackLimit stackBase loc =
      readMachLoc pregs sp mem stackLimit stackBase loc := by
  cases loc with
  | preg r => rfl
  | stackOffset off =>
    dsimp only [readMachLoc]
    cases Nat.blt sp stackLimit with
    | true => rfl
    | false =>
      cases Nat.ble stackBase (sp + off) with
      | true => rfl
      | false =>
        dsimp only [asyncInterruptClobberBelowSP]
        rw [(nat_blt_false_iff (sp + off) sp).2 (Nat.le_add_right sp off)]

/-- Under `-mno-red-zone`, all active local slots, spill slots, and caller
frames lie at addresses `≥ sp`, so an asynchronous interrupt clobbering
`[0, sp)` preserves `StackFrameCompat` and every word at `addr ≥ sp`. -/
theorem interrupt_preserves_active_frames (fl : FrameLayout) (sp : Nat)
    (locals : LocalSlot → Int) (spills : SpillSlot → Int)
    (mem intrFrame : Nat → Int)
    (hFrame : StackFrameCompat fl sp locals spills mem) :
    StackFrameCompat fl sp locals spills
      (asyncInterruptClobberBelowSP sp intrFrame mem) ∧
    (∀ addr, sp ≤ addr →
      asyncInterruptClobberBelowSP sp intrFrame mem addr = mem addr) := by
  have hPreserveGe :
      ∀ addr, sp ≤ addr →
        asyncInterruptClobberBelowSP sp intrFrame mem addr = mem addr := by
    intro addr hGe
    dsimp only [asyncInterruptClobberBelowSP]
    rw [(nat_blt_false_iff addr sp).2 hGe]
  refine ⟨⟨?_, ?_⟩, hPreserveGe⟩
  · intro slot hSlot
    rw [hPreserveGe (sp + fl.localOffset slot) (Nat.le_add_right sp _)]
    exact hFrame.1 slot hSlot
  · intro s hs
    rw [hPreserveGe (sp + fl.spillOffset s) (Nat.le_add_right sp _)]
    exact hFrame.2 s hs

/-- Byte-level interrupt preservation for `PartitionedFrameLayout`: an
asynchronous interrupt clobbering `[0, sp)` preserves both all address-taken
public local bytes and `PrivateSpillAndSavedInvariant` for every frame rooted
at `sp`. -/
theorem interrupt_preserves_partitioned_frame (fl : PartitionedFrameLayout)
    (sp : Nat) (spillSlotBytes savedRegBytes retAddrBytes : Nat → UInt8)
    (ram intrBytes : Nat → UInt8)
    (hPriv : PrivateSpillAndSavedInvariant fl sp
               spillSlotBytes savedRegBytes retAddrBytes ram) :
    let ram' := asyncInterruptClobberBytesBelowSP sp intrBytes ram
    PrivateSpillAndSavedInvariant fl sp
      spillSlotBytes savedRegBytes retAddrBytes ram' ∧
    (∀ k ofs, ram' (localByteFlatAddr fl sp k ofs) =
      ram (localByteFlatAddr fl sp k ofs)) ∧
    (∀ addr, sp ≤ addr → ram' addr = ram addr) := by
  have hPreserveGe :
      ∀ addr, sp ≤ addr →
        asyncInterruptClobberBytesBelowSP sp intrBytes ram addr = ram addr := by
    intro addr hGe
    dsimp only [asyncInterruptClobberBytesBelowSP]
    rw [(nat_blt_false_iff addr sp).2 hGe]
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hPreserveGe⟩
  · intro sOfs hsOfs
    have hGe : sp ≤ sp + fl.ofsSpills + sOfs :=
      Nat.le_trans (Nat.le_add_right sp fl.ofsSpills)
        (Nat.le_add_right (sp + fl.ofsSpills) sOfs)
    rw [hPreserveGe _ hGe]
    exact hPriv.1 sOfs hsOfs
  · intro cOfs hcOfs
    have hGe : sp ≤ sp + fl.ofsSaved + cOfs :=
      Nat.le_trans (Nat.le_add_right sp fl.ofsSaved)
        (Nat.le_add_right (sp + fl.ofsSaved) cOfs)
    rw [hPreserveGe _ hGe]
    exact hPriv.2.1 cOfs hcOfs
  · intro rOfs hrOfs
    have hGe : sp ≤ sp + fl.ofsRetAddr + rOfs :=
      Nat.le_trans (Nat.le_add_right sp fl.ofsRetAddr)
        (Nat.le_add_right (sp + fl.ofsRetAddr) rOfs)
    rw [hPreserveGe _ hGe]
    exact hPriv.2.2 rOfs hrOfs
  · intro k ofs
    have hGe : sp ≤ localByteFlatAddr fl sp k ofs := by
      dsimp only [localByteFlatAddr]
      exact Nat.le_trans (Nat.le_add_right sp fl.ofsPublic)
        (Nat.le_trans (Nat.le_add_right (sp + fl.ofsPublic) (fl.localRelOffset k))
          (Nat.le_add_right _ ofs))
    exact hPreserveGe _ hGe

/-! ## 3. Guard-Page Probing (`__rust_probestack`) -/

/-- Address `addr` falls inside the unmapped OS guard page
`[guardLo, guardLo + guardPageSize)`. -/
@[expose] def inGuardPage (guardLo guardPageSize addr : Nat) : Prop :=
  guardLo ≤ addr ∧ addr < guardLo + guardPageSize

/-- Computable Boolean test for `inGuardPage`. -/
@[expose] def inGuardPageBool (guardLo guardPageSize addr : Nat) : Bool :=
  Nat.ble guardLo addr && Nat.blt addr (guardLo + guardPageSize)

theorem inGuardPageBool_iff (guardLo guardPageSize addr : Nat) :
    inGuardPageBool guardLo guardPageSize addr = true ↔
      inGuardPage guardLo guardPageSize addr := by
  dsimp only [inGuardPageBool, inGuardPage]
  constructor
  · intro h
    exact ⟨(nat_ble_iff _ _).1 (bool_and_left h),
           (nat_blt_iff _ _).1 (bool_and_right h)⟩
  · intro h
    rw [(nat_ble_iff _ _).2 h.1, (nat_blt_iff _ _).2 h.2]
    rfl

/-- Outcome of a stack-probing or direct stack-allocation check against a guard
page `[guardLo, guardLo + guardPageSize)`. -/
inductive ProbeResult where
  | ok (sp : Nat)
  | guardPageTrap (addr : Nat)
  | fuelExhausted

/-- One step of periodic guard-page probing (`__rust_probestack`): lowers `sp`
by `min remaining guardPageSize` so no single step can jump across a guard page
of size `guardPageSize`. -/
@[expose] def probeStep (sp remaining guardPageSize : Nat) : Nat × Nat :=
  let step :=
    match Nat.ble remaining guardPageSize with
    | true => remaining
    | false => guardPageSize
  (sp - step, remaining - step)

/-- A single guard-page probe step never lowers `sp` by more than
`guardPageSize`. -/
theorem probe_step_bounded (sp remaining guardPageSize : Nat) :
    sp - (probeStep sp remaining guardPageSize).1 ≤ guardPageSize := by
  dsimp only [probeStep]
  cases hLe : Nat.ble remaining guardPageSize with
  | true =>
    exact Nat.le_trans (nat_sub_sub_le sp remaining)
      ((nat_ble_iff remaining guardPageSize).1 hLe)
  | false =>
    exact nat_sub_sub_le sp guardPageSize

/-- Fuel-bounded iterative guard-page probing loop (`__rust_probestack`),
defined via total `@Nat.rec` on `fuel` (zero `._unsafe_rec`). Each non-zero
step advances `sp` by at most `guardPageSize` and touches the new `sp`;
touching any address inside `[guardLo, guardLo + guardPageSize)` traps
immediately with `.guardPageTrap`. -/
@[expose] def execProbeStack (guardLo guardPageSize : Nat)
    (fuel0 sp0 remaining0 : Nat) : ProbeResult :=
  @Nat.rec (fun _ => Nat → Nat → ProbeResult)
    (fun sp remaining =>
      match remaining with
      | 0 => .ok sp
      | _ + 1 => .fuelExhausted)
    (fun _ ih sp remaining =>
      match remaining with
      | 0 => .ok sp
      | _ + 1 =>
          let next := probeStep sp remaining guardPageSize
          match inGuardPageBool guardLo guardPageSize next.1 with
          | true => .guardPageTrap next.1
          | false => ih next.1 next.2)
    fuel0 sp0 remaining0

/-- Top-level `__rust_probestack` driver instantiating `execProbeStack` with
exact stride fuel `Nat.div frameSize guardPageSize + 1`. -/
@[expose] def probeStack (sp frameSize guardLo guardPageSize : Nat) :
    ProbeResult :=
  execProbeStack guardLo guardPageSize
    (Nat.div frameSize guardPageSize + 1) sp frameSize

theorem execProbeStack_zero (guardLo guardPageSize sp remaining : Nat) :
    execProbeStack guardLo guardPageSize 0 sp remaining =
      match remaining with
      | 0 => .ok sp
      | _ + 1 => .fuelExhausted := rfl

theorem execProbeStack_succ (guardLo guardPageSize fuel sp remaining : Nat) :
    execProbeStack guardLo guardPageSize (fuel + 1) sp remaining =
      match remaining with
      | 0 => .ok sp
      | _ + 1 =>
          let next := probeStep sp remaining guardPageSize
          match inGuardPageBool guardLo guardPageSize next.1 with
          | true => .guardPageTrap next.1
          | false => execProbeStack guardLo guardPageSize fuel next.1 next.2 := rfl

/-- Unprobed stack allocation model: subtracts `frameSize` from `sp` in one
step and only traps if the final address `sp - frameSize` itself lands in the
guard page `[guardLo, guardLo + guardPageSize)`. When
`frameSize > guardPageSize`, an unprobed allocation can jump over the guard
page into `< guardLo`. -/
@[expose] def unprobedAlloc (sp frameSize guardLo guardPageSize : Nat) :
    ProbeResult :=
  let sp' := sp - frameSize
  match inGuardPageBool guardLo guardPageSize sp' with
  | true => .guardPageTrap sp'
  | false => .ok sp'

private theorem probeStep_guard_lower_bound {guardLo guardPageSize sp remaining : Nat}
    (hAbove : guardLo + guardPageSize ≤ sp) :
    guardLo ≤ (probeStep sp remaining guardPageSize).1 := by
  dsimp only [probeStep]
  cases hLe : Nat.ble remaining guardPageSize with
  | true =>
    have hRemLe : remaining ≤ guardPageSize := (nat_ble_iff _ _).1 hLe
    have h1 : guardLo + remaining ≤ guardLo + guardPageSize :=
      Nat.add_le_add_left hRemLe guardLo
    exact nat_le_sub_of_add_le_left (Nat.le_trans h1 hAbove)
  | false =>
    exact nat_le_sub_of_add_le_left hAbove

private theorem execProbeStack_zero_remaining (guardLo guardPageSize fuel sp : Nat) :
    execProbeStack guardLo guardPageSize fuel sp 0 = .ok sp := by
  cases fuel with
  | zero => rfl
  | succ _ => rfl

/-- Invariant of `execProbeStack` for arbitrary fuel: starting at
`guardLo + guardPageSize ≤ sp`, `.ok sp'` is reachable only when
`guardLo + guardPageSize ≤ sp'` and `sp' = sp - remaining`, and every
`.guardPageTrap addr` lies inside `[guardLo, guardLo + guardPageSize)`. -/
theorem execProbeStack_safe (guardLo guardPageSize : Nat) :
    ∀ (fuel sp remaining : Nat),
      guardLo + guardPageSize ≤ sp →
      (∀ sp',
        execProbeStack guardLo guardPageSize fuel sp remaining = .ok sp' →
        guardLo + guardPageSize ≤ sp' ∧ sp' = sp - remaining) ∧
      (∀ addr,
        execProbeStack guardLo guardPageSize fuel sp remaining = .guardPageTrap addr →
        inGuardPage guardLo guardPageSize addr)
  | 0, sp, remaining, hAbove => by
    cases remaining with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro sp' hOk
        dsimp only [execProbeStack] at hOk
        injection hOk with hEq
        subst hEq
        exact ⟨hAbove, (Nat.sub_zero sp).symm⟩
      · intro addr hTrap
        dsimp only [execProbeStack] at hTrap
        nomatch hTrap
    | succ r =>
      refine ⟨?_, ?_⟩
      · intro sp' hOk
        dsimp only [execProbeStack] at hOk
        nomatch hOk
      · intro addr hTrap
        dsimp only [execProbeStack] at hTrap
        nomatch hTrap
  | fuel + 1, sp, remaining, hAbove => by
    cases remaining with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro sp' hOk
        dsimp only [execProbeStack] at hOk
        injection hOk with hEq
        subst hEq
        exact ⟨hAbove, (Nat.sub_zero sp).symm⟩
      · intro addr hTrap
        dsimp only [execProbeStack] at hTrap
        nomatch hTrap
    | succ r =>
      have hStepGe : guardLo ≤ (probeStep sp (r + 1) guardPageSize).1 :=
        probeStep_guard_lower_bound hAbove
      cases hHit : inGuardPageBool guardLo guardPageSize
          (probeStep sp (r + 1) guardPageSize).1 with
      | true =>
        refine ⟨?_, ?_⟩
        · intro sp' hOk
          dsimp only [execProbeStack] at hOk
          rw [hHit] at hOk
          nomatch hOk
        · intro addr hTrap
          dsimp only [execProbeStack] at hTrap
          rw [hHit] at hTrap
          injection hTrap with hEq
          subst hEq
          exact (inGuardPageBool_iff guardLo guardPageSize _).1 hHit
      | false =>
        have hBle : Nat.ble guardLo (probeStep sp (r + 1) guardPageSize).1 = true :=
          (nat_ble_iff _ _).2 hStepGe
        have hBltFalse :
            Nat.blt (probeStep sp (r + 1) guardPageSize).1
              (guardLo + guardPageSize) = false := by
          dsimp only [inGuardPageBool] at hHit
          rw [hBle] at hHit
          exact hHit
        have hNextAbove :
            guardLo + guardPageSize ≤ (probeStep sp (r + 1) guardPageSize).1 :=
          (nat_blt_false_iff _ _).1 hBltFalse
        have hIh :=
          execProbeStack_safe guardLo guardPageSize fuel
            (probeStep sp (r + 1) guardPageSize).1
            (probeStep sp (r + 1) guardPageSize).2
            hNextAbove
        have hSubEq :
            (probeStep sp (r + 1) guardPageSize).1 -
              (probeStep sp (r + 1) guardPageSize).2 =
              sp - (r + 1) := by
          dsimp only [probeStep]
          cases hLe : Nat.ble (r + 1) guardPageSize with
          | true =>
            rw [Nat.sub_self, Nat.sub_zero]
          | false =>
            have hGt : guardPageSize < r + 1 := (nat_ble_false_iff _ _).1 hLe
            have hGLeSp : guardPageSize ≤ sp :=
              Nat.le_trans (Nat.le_add_left guardPageSize guardLo) hAbove
            exact nat_sub_sub_same_cancel hGLeSp (Nat.le_of_lt hGt)
        refine ⟨?_, ?_⟩
        · intro sp' hOk
          dsimp only [execProbeStack] at hOk
          rw [hHit] at hOk
          have hRes := hIh.1 sp' hOk
          rw [hSubEq] at hRes
          exact hRes
        · intro addr hTrap
          dsimp only [execProbeStack] at hTrap
          rw [hHit] at hTrap
          exact hIh.2 addr hTrap

/-- Completeness of guard-page trapping: with sufficient fuel
`remaining ≤ fuel * guardPageSize`, any allocation starting above the guard
page (`guardLo + guardPageSize ≤ sp`) whose target `sp - remaining` enters or
crosses the guard page (`sp - remaining < guardLo + guardPageSize`)
deterministically traps inside `[guardLo, guardLo + guardPageSize)`. -/
theorem execProbeStack_traps_on_crossing (guardLo guardPageSize : Nat) :
    ∀ (fuel sp remaining : Nat),
      guardLo + guardPageSize ≤ sp →
      sp - remaining < guardLo + guardPageSize →
      remaining ≤ fuel * guardPageSize →
      ∃ addr,
        execProbeStack guardLo guardPageSize fuel sp remaining =
          .guardPageTrap addr ∧
        inGuardPage guardLo guardPageSize addr
  | 0, sp, remaining, hAbove, hCross, hFuel => by
    rw [Nat.zero_mul] at hFuel
    have hRemZero : remaining = 0 := Nat.le_antisymm hFuel (Nat.zero_le remaining)
    rw [hRemZero, Nat.sub_zero] at hCross
    exact False.elim (Nat.not_lt_of_ge hAbove hCross)
  | fuel + 1, sp, remaining, hAbove, hCross, hFuel => by
    cases remaining with
    | zero =>
      rw [Nat.sub_zero] at hCross
      exact False.elim (Nat.not_lt_of_ge hAbove hCross)
    | succ r =>
      have hStepGe : guardLo ≤ (probeStep sp (r + 1) guardPageSize).1 :=
        probeStep_guard_lower_bound hAbove
      cases hHit : inGuardPageBool guardLo guardPageSize
          (probeStep sp (r + 1) guardPageSize).1 with
      | true =>
        refine ⟨(probeStep sp (r + 1) guardPageSize).1, ?_, ?_⟩
        · dsimp only [execProbeStack]
          rw [hHit]
        · exact (inGuardPageBool_iff guardLo guardPageSize _).1 hHit
      | false =>
        have hBle : Nat.ble guardLo (probeStep sp (r + 1) guardPageSize).1 = true :=
          (nat_ble_iff _ _).2 hStepGe
        have hBltFalse :
            Nat.blt (probeStep sp (r + 1) guardPageSize).1
              (guardLo + guardPageSize) = false := by
          dsimp only [inGuardPageBool] at hHit
          rw [hBle] at hHit
          exact hHit
        have hNextAbove :
            guardLo + guardPageSize ≤ (probeStep sp (r + 1) guardPageSize).1 :=
          (nat_blt_false_iff _ _).1 hBltFalse
        cases hLe : Nat.ble (r + 1) guardPageSize with
        | true =>
          have hEq : (probeStep sp (r + 1) guardPageSize).1 = sp - (r + 1) := by
            dsimp only [probeStep]
            rw [hLe]
          rw [hEq] at hNextAbove
          exact False.elim (Nat.not_lt_of_ge hNextAbove hCross)
        | false =>
          have hGt : guardPageSize < r + 1 := (nat_ble_false_iff _ _).1 hLe
          have hGLeSp : guardPageSize ≤ sp :=
            Nat.le_trans (Nat.le_add_left guardPageSize guardLo) hAbove
          have hNextEq1 :
              (probeStep sp (r + 1) guardPageSize).1 = sp - guardPageSize := by
            dsimp only [probeStep]
            rw [hLe]
          have hNextEq2 :
              (probeStep sp (r + 1) guardPageSize).2 =
                (r + 1) - guardPageSize := by
            dsimp only [probeStep]
            rw [hLe]
          have hNextCross :
              (probeStep sp (r + 1) guardPageSize).1 -
                (probeStep sp (r + 1) guardPageSize).2 <
                guardLo + guardPageSize := by
            rw [hNextEq1, hNextEq2,
                nat_sub_sub_same_cancel hGLeSp (Nat.le_of_lt hGt)]
            exact hCross
          have hNextFuel :
              (probeStep sp (r + 1) guardPageSize).2 ≤ fuel * guardPageSize := by
            rw [hNextEq2]
            rw [Nat.add_mul, Nat.one_mul] at hFuel
            exact nat_sub_le_of_le_add hFuel
          have hRec :=
            execProbeStack_traps_on_crossing guardLo guardPageSize fuel
              (probeStep sp (r + 1) guardPageSize).1
              (probeStep sp (r + 1) guardPageSize).2
              hNextAbove hNextCross hNextFuel
          cases hRec with
          | intro addr hRecBody =>
            refine ⟨addr, ?_, hRecBody.2⟩
            dsimp only [execProbeStack]
            rw [hHit]
            exact hRecBody.1

/-- No false traps: with sufficient fuel `remaining ≤ fuel * guardPageSize`,
any allocation that stays strictly above the guard page
(`guardLo + guardPageSize ≤ sp - remaining`) succeeds cleanly with
`.ok (sp - remaining)`. -/
theorem execProbeStack_ok_above_guard (guardLo guardPageSize : Nat) :
    ∀ (fuel sp remaining : Nat),
      guardLo + guardPageSize ≤ sp - remaining →
      remaining ≤ fuel * guardPageSize →
      execProbeStack guardLo guardPageSize fuel sp remaining =
        .ok (sp - remaining)
  | 0, sp, remaining, _, hFuel => by
    rw [Nat.zero_mul] at hFuel
    have hRemZero : remaining = 0 := Nat.le_antisymm hFuel (Nat.zero_le remaining)
    rw [hRemZero, Nat.sub_zero]
    rfl
  | fuel + 1, sp, remaining, hTargetAbove, hFuel => by
    cases remaining with
    | zero =>
      rw [Nat.sub_zero]
      rfl
    | succ r =>
      have hStepLeRem :
          (match Nat.ble (r + 1) guardPageSize with
           | true => r + 1
           | false => guardPageSize) ≤ r + 1 := by
        cases hLe : Nat.ble (r + 1) guardPageSize with
        | true => exact Nat.le_refl (r + 1)
        | false => exact Nat.le_of_lt ((nat_ble_false_iff _ _).1 hLe)
      have hNextGeTarget :
          sp - (r + 1) ≤ (probeStep sp (r + 1) guardPageSize).1 :=
        nat_sub_le_sub_left_of_le sp hStepLeRem
      have hNextAbove :
          guardLo + guardPageSize ≤ (probeStep sp (r + 1) guardPageSize).1 :=
        Nat.le_trans hTargetAbove hNextGeTarget
      have hHitFalse :
          inGuardPageBool guardLo guardPageSize
            (probeStep sp (r + 1) guardPageSize).1 = false := by
        dsimp only [inGuardPageBool]
        rw [(nat_blt_false_iff _ _).2 hNextAbove]
        cases Nat.ble guardLo (probeStep sp (r + 1) guardPageSize).1 <;> rfl
      rw [execProbeStack_succ]
      dsimp only
      rw [hHitFalse]
      dsimp only
      cases hLe : Nat.ble (r + 1) guardPageSize with
      | true =>
        have hEq1 : (probeStep sp (r + 1) guardPageSize).1 = sp - (r + 1) := by
          dsimp only [probeStep]
          rw [hLe]
        have hEq2 : (probeStep sp (r + 1) guardPageSize).2 = 0 := by
          dsimp only [probeStep]
          rw [hLe, Nat.sub_self]
        rw [hEq1, hEq2, execProbeStack_zero_remaining]
      | false =>
        have hGt : guardPageSize < r + 1 := (nat_ble_false_iff _ _).1 hLe
        have hSpGe : guardLo + guardPageSize ≤ sp :=
          Nat.le_trans hTargetAbove (Nat.sub_le sp (r + 1))
        have hGLeSp : guardPageSize ≤ sp :=
          Nat.le_trans (Nat.le_add_left guardPageSize guardLo) hSpGe
        have hEq1 :
            (probeStep sp (r + 1) guardPageSize).1 = sp - guardPageSize := by
          dsimp only [probeStep]
          rw [hLe]
        have hEq2 :
            (probeStep sp (r + 1) guardPageSize).2 =
              (r + 1) - guardPageSize := by
          dsimp only [probeStep]
          rw [hLe]
        have hSubEq :
            (probeStep sp (r + 1) guardPageSize).1 -
              (probeStep sp (r + 1) guardPageSize).2 =
              sp - (r + 1) := by
          rw [hEq1, hEq2]
          exact nat_sub_sub_same_cancel hGLeSp (Nat.le_of_lt hGt)
        have hNextTargetAbove :
            guardLo + guardPageSize ≤
              (probeStep sp (r + 1) guardPageSize).1 -
                (probeStep sp (r + 1) guardPageSize).2 := by
          rw [hSubEq]
          exact hTargetAbove
        have hNextFuel :
            (probeStep sp (r + 1) guardPageSize).2 ≤ fuel * guardPageSize := by
          rw [hEq2]
          rw [Nat.add_mul, Nat.one_mul] at hFuel
          exact nat_sub_le_of_le_add hFuel
        rw [execProbeStack_ok_above_guard guardLo guardPageSize fuel
              (probeStep sp (r + 1) guardPageSize).1
              (probeStep sp (r + 1) guardPageSize).2
              hNextTargetAbove hNextFuel,
            hSubEq]

/-- End-to-end guard-page probing soundness (`__rust_probestack`):
for any positive `guardPageSize > 0` and initial stack pointer
`guardLo + guardPageSize ≤ sp`:
1. `probeStack` never bypasses the guard page: if it returns `.ok sp'`, then
   `guardLo + guardPageSize ≤ sp'` and `sp' = sp - frameSize`,
2. Any frame allocation reaching or crossing the guard page
   (`sp - frameSize < guardLo + guardPageSize`) deterministically returns
   `.guardPageTrap addr` with `inGuardPage guardLo guardPageSize addr`, and
3. Any frame allocation staying above the guard page
   (`guardLo + guardPageSize ≤ sp - frameSize`) succeeds cleanly with
   `.ok (sp - frameSize)`. -/
theorem probestack_prevents_guard_bypass
    (sp frameSize guardLo guardPageSize : Nat)
    (hPagePos : 0 < guardPageSize)
    (hAbove : guardLo + guardPageSize ≤ sp) :
    (∀ sp',
      probeStack sp frameSize guardLo guardPageSize = .ok sp' →
      guardLo + guardPageSize ≤ sp' ∧ sp' = sp - frameSize) ∧
    (sp - frameSize < guardLo + guardPageSize →
      ∃ addr,
        probeStack sp frameSize guardLo guardPageSize = .guardPageTrap addr ∧
        inGuardPage guardLo guardPageSize addr) ∧
    (guardLo + guardPageSize ≤ sp - frameSize →
      probeStack sp frameSize guardLo guardPageSize = .ok (sp - frameSize)) := by
  have hFuel : frameSize ≤ (Nat.div frameSize guardPageSize + 1) * guardPageSize :=
    nat_le_of_le_mul_div_add_one hPagePos
  refine ⟨?_, ?_, ?_⟩
  · exact (execProbeStack_safe guardLo guardPageSize
      (Nat.div frameSize guardPageSize + 1) sp frameSize hAbove).1
  · intro hCross
    exact execProbeStack_traps_on_crossing guardLo guardPageSize
      (Nat.div frameSize guardPageSize + 1) sp frameSize hAbove hCross hFuel
  · intro hSafe
    exact execProbeStack_ok_above_guard guardLo guardPageSize
      (Nat.div frameSize guardPageSize + 1) sp frameSize hSafe hFuel

/-! ## 4. Quantitative Stack Bounds and Indirect Calls -/

/-- Allocates a stack frame of size `frameSize` by lowering `sp`. If the
remaining budget `sp - stackLimit` is strictly less than `frameSize`, fails
deterministically with `.failed .stackOverflow`. -/
@[expose] def allocFrame (sp frameSize stackLimit : Nat) :
    StepResult Nat Unit :=
  match Nat.blt sp (stackLimit + frameSize) with
  | true => .failed .stackOverflow
  | false => .continue_ (sp - frameSize)

/-- Sum of static frame-size certificates along a call chain (`List.foldr`,
zero `._unsafe_rec`). -/
@[expose] noncomputable def totalFrameSize (cert : FnId → Nat) (calls : List FnId) : Nat :=
  List.foldr (fun f acc => cert f + acc) 0 calls

theorem totalFrameSize_nil (cert : FnId → Nat) :
    totalFrameSize cert [] = 0 := rfl

theorem totalFrameSize_cons (cert : FnId → Nat) (f : FnId) (fs : List FnId) :
    totalFrameSize cert (f :: fs) = cert f + totalFrameSize cert fs := rfl

/-- Allocates stack frames sequentially along a call chain using static
frame-size certificate `cert` (`List.foldr`, zero `._unsafe_rec`). -/
@[expose] noncomputable def allocCallChain (cert : FnId → Nat) (stackLimit : Nat)
    (calls : List FnId) (sp0 : Nat) : StepResult Nat Unit :=
  List.foldr
    (fun (f : FnId) (ih : Nat → StepResult Nat Unit) (sp : Nat) =>
      match allocFrame sp (cert f) stackLimit with
      | .continue_ sp' => ih sp'
      | .failed err => .failed err
      | .terminal obs => .terminal obs
      | .stuck => .stuck)
    (fun sp => .continue_ sp)
    calls sp0

theorem allocCallChain_nil (cert : FnId → Nat) (stackLimit sp : Nat) :
    allocCallChain cert stackLimit [] sp = .continue_ sp := rfl

theorem allocCallChain_cons (cert : FnId → Nat) (stackLimit : Nat)
    (f : FnId) (fs : List FnId) (sp : Nat) :
    allocCallChain cert stackLimit (f :: fs) sp =
      match allocFrame sp (cert f) stackLimit with
      | .continue_ sp' => allocCallChain cert stackLimit fs sp'
      | .failed err => .failed err
      | .terminal obs => .terminal obs
      | .stuck => .stuck := rfl

/-- Static stack-overflow freedom for direct call chains: whenever the sum of
static frame-size certificates fits within `sp - stackLimit`, `allocCallChain`
succeeds without `.failed .stackOverflow` and keeps `sp ≥ stackLimit`. -/
theorem callChain_no_stackOverflow (cert : FnId → Nat) (stackLimit : Nat)
    (calls : List FnId) (sp : Nat)
    (hBudget : stackLimit + totalFrameSize cert calls ≤ sp) :
    allocCallChain cert stackLimit calls sp =
      .continue_ (sp - totalFrameSize cert calls) ∧
    stackLimit ≤ sp - totalFrameSize cert calls := by
  induction calls generalizing sp with
  | nil =>
    rw [totalFrameSize_nil, Nat.add_zero] at hBudget
    rw [allocCallChain_nil, totalFrameSize_nil, Nat.sub_zero]
    exact ⟨rfl, hBudget⟩
  | cons f fs ih =>
    rw [totalFrameSize_cons] at hBudget
    have hFirstLe : stackLimit + cert f ≤ sp :=
      Nat.le_trans
        (Nat.add_le_add_left (Nat.le_add_right (cert f) (totalFrameSize cert fs))
          stackLimit)
        hBudget
    have hNotOv : Nat.blt sp (stackLimit + cert f) = false :=
      (nat_blt_false_iff _ _).2 hFirstLe
    have hRearr :
        (stackLimit + totalFrameSize cert fs) + cert f ≤ sp := by
      rw [Nat.add_assoc stackLimit (totalFrameSize cert fs) (cert f),
          Nat.add_comm (totalFrameSize cert fs) (cert f)]
      exact hBudget
    have hSubBudget : stackLimit + totalFrameSize cert fs ≤ sp - cert f :=
      nat_le_sub_of_add_le_left hRearr
    have hRec := ih (sp - cert f) hSubBudget
    have hSubEq :
        sp - cert f - totalFrameSize cert fs =
          sp - (cert f + totalFrameSize cert fs) :=
      Nat.sub_sub sp (cert f) (totalFrameSize cert fs)
    rw [allocCallChain_cons, totalFrameSize_cons]
    dsimp only [allocFrame]
    rw [hNotOv]
    dsimp only
    rw [hRec.1, hSubEq]
    have hLim := hRec.2
    rw [hSubEq] at hLim
    exact ⟨rfl, hLim⟩

/-- Outcome of an indirect-call or dynamic prologue stack-budget step. -/
inductive StackStepResult (State : Type) where
  | ok (next : State)
  | stackOverflow

/-- Static worst-case stack consumption contract (`wcetStack`) attached to an
indirect call signature (vtable method or function-pointer type). -/
structure IndirectCallContract where
  wcetStack : Nat

/-- Target function `target` inhabits `contract` iff its verified peak stack
consumption is at most `contract.wcetStack`. -/
@[expose] def ValidTargetForContract (peakStack : FnId → Nat)
    (contract : IndirectCallContract) (target : FnId) : Prop :=
  peakStack target ≤ contract.wcetStack

/-- Evaluates an indirect call to `target` from a caller whose own frame uses
`callerFrameSize` bytes on top of `usedStack` bytes within `stackBudget` and
`stackTop`. Fails closed with `.stackOverflow` if `totalPeak` exceeds either
`stackBudget` or `stackTop` (preventing `Nat` subtraction underflow). -/
@[expose] def evalIndirectCallStatic (peakStack : FnId → Nat)
    (stackTop stackBudget usedStack callerFrameSize : Nat)
    (target : FnId) : StackStepResult Nat :=
  let totalPeak := usedStack + callerFrameSize + peakStack target
  match Nat.blt stackBudget totalPeak || Nat.blt stackTop totalPeak with
  | true => .stackOverflow
  | false => .ok (stackTop - totalPeak)

/-- Static indirect-call contract soundness: if `stackBudget ≤ stackTop` and a
call site fits `usedStack + callerFrameSize + contract.wcetStack ≤ stackBudget`,
then dispatching to any target satisfying `ValidTargetForContract` never
overflows, never underflows `stackTop` (`spLowest + totalPeak = stackTop`), and
keeps the lowest reachable `sp` at or above `stackTop - stackBudget`. -/
theorem indirect_call_static_contract_no_overflow
    (peakStack : FnId → Nat) (contract : IndirectCallContract)
    (stackTop stackBudget usedStack callerFrameSize : Nat) (target : FnId)
    (hBudgetLeTop : stackBudget ≤ stackTop)
    (hCallerFit :
      usedStack + callerFrameSize + contract.wcetStack ≤ stackBudget)
    (hTargetValid : ValidTargetForContract peakStack contract target) :
    ∃ spLowest,
      evalIndirectCallStatic peakStack stackTop stackBudget
        usedStack callerFrameSize target = .ok spLowest ∧
      stackTop - stackBudget ≤ spLowest ∧
      spLowest + (usedStack + callerFrameSize + peakStack target) = stackTop := by
  have hPeakLeBudget :
      usedStack + callerFrameSize + peakStack target ≤ stackBudget :=
    Nat.le_trans
      (Nat.add_le_add_left hTargetValid (usedStack + callerFrameSize))
      hCallerFit
  have hPeakLeTop :
      usedStack + callerFrameSize + peakStack target ≤ stackTop :=
    Nat.le_trans hPeakLeBudget hBudgetLeTop
  have hNotOv :
      Nat.blt stackBudget (usedStack + callerFrameSize + peakStack target) =
        false :=
    (nat_blt_false_iff _ _).2 hPeakLeBudget
  have hNotUnder :
      Nat.blt stackTop (usedStack + callerFrameSize + peakStack target) =
        false :=
    (nat_blt_false_iff _ _).2 hPeakLeTop
  refine ⟨stackTop - (usedStack + callerFrameSize + peakStack target),
    ?_, ?_, ?_⟩
  · dsimp only [evalIndirectCallStatic]
    rw [hNotOv, hNotUnder]
    rfl
  · exact nat_sub_le_sub_left_of_le stackTop hPeakLeBudget
  · exact Nat.sub_add_cancel hPeakLeTop

/-- Dynamic prologue check comparing `sp < stackLimit + frameSize` before
decrementing `sp`, used for open indirect call graphs or recursion without a
closed static bound. -/
@[expose] def execDynamicPrologueCheck (sp frameSize stackLimit : Nat) :
    StackStepResult Nat :=
  match Nat.blt sp (stackLimit + frameSize) with
  | true => .stackOverflow
  | false => .ok (sp - frameSize)

/-- Executes an arbitrary sequence of dynamic prologue stack checks along an
indirect or recursive call chain (`List.foldr`, zero `._unsafe_rec`). -/
@[expose] noncomputable def execDynamicIndirectChain (stackLimit : Nat)
    (frameSizes : List Nat) (sp0 : Nat) : StackStepResult Nat :=
  List.foldr
    (fun (fSize : Nat) (ih : Nat → StackStepResult Nat) (sp : Nat) =>
      match execDynamicPrologueCheck sp fSize stackLimit with
      | .stackOverflow => .stackOverflow
      | .ok sp' => ih sp')
    (fun sp => .ok sp)
    frameSizes sp0

theorem execDynamicIndirectChain_nil (stackLimit sp : Nat) :
    execDynamicIndirectChain stackLimit [] sp = .ok sp := rfl

theorem execDynamicIndirectChain_cons (stackLimit fSize : Nat)
    (rest : List Nat) (sp : Nat) :
    execDynamicIndirectChain stackLimit (fSize :: rest) sp =
      match execDynamicPrologueCheck sp fSize stackLimit with
      | .stackOverflow => .stackOverflow
      | .ok sp' => execDynamicIndirectChain stackLimit rest sp' := rfl

/-- Sum of raw frame sizes for a dynamic prologue check sequence (`List.foldr`,
zero `._unsafe_rec`). -/
@[expose] noncomputable def sumFrameSizes (frameSizes : List Nat) : Nat :=
  List.foldr (fun fSize acc => fSize + acc) 0 frameSizes

theorem sumFrameSizes_nil : sumFrameSizes [] = 0 := rfl

theorem sumFrameSizes_cons (fSize : Nat) (rest : List Nat) :
    sumFrameSizes (fSize :: rest) = fSize + sumFrameSizes rest := rfl

/-- Across any arbitrary sequence of indirect or recursive calls with dynamic
prologue checks, starting from `stackLimit ≤ sp`, `execDynamicIndirectChain`
either traps deterministically with `.stackOverflow` before crossing
`stackLimit` or succeeds with `stackLimit ≤ sp'`. -/
theorem dynamic_stack_check_preserves_limit (stackLimit : Nat)
    (frameSizes : List Nat) (sp : Nat) (hInit : stackLimit ≤ sp) :
    match execDynamicIndirectChain stackLimit frameSizes sp with
    | .stackOverflow => True
    | .ok sp' => stackLimit ≤ sp' := by
  induction frameSizes generalizing sp with
  | nil =>
    rw [execDynamicIndirectChain_nil]
    exact hInit
  | cons fSize rest ih =>
    rw [execDynamicIndirectChain_cons]
    dsimp only [execDynamicPrologueCheck]
    cases hLt : Nat.blt sp (stackLimit + fSize) with
    | true =>
      exact True.intro
    | false =>
      dsimp only
      have hGe : stackLimit + fSize ≤ sp := (nat_blt_false_iff _ _).1 hLt
      have hNext : stackLimit ≤ sp - fSize := nat_le_sub_of_add_le_left hGe
      exact ih (sp - fSize) hNext

/-- Companion liveness lemma for dynamic prologue checks: whenever the total
frame budget fits within `sp - stackLimit`, `execDynamicIndirectChain` succeeds
without trapping and reaches `sp - sumFrameSizes frameSizes ≥ stackLimit`. -/
theorem dynamic_stack_check_ok_of_budget (stackLimit : Nat)
    (frameSizes : List Nat) (sp : Nat)
    (hBudget : stackLimit + sumFrameSizes frameSizes ≤ sp) :
    execDynamicIndirectChain stackLimit frameSizes sp =
      .ok (sp - sumFrameSizes frameSizes) ∧
    stackLimit ≤ sp - sumFrameSizes frameSizes := by
  induction frameSizes generalizing sp with
  | nil =>
    rw [sumFrameSizes_nil, Nat.add_zero] at hBudget
    rw [execDynamicIndirectChain_nil, sumFrameSizes_nil, Nat.sub_zero]
    exact ⟨rfl, hBudget⟩
  | cons fSize rest ih =>
    rw [sumFrameSizes_cons] at hBudget
    have hFirstLe : stackLimit + fSize ≤ sp :=
      Nat.le_trans
        (Nat.add_le_add_left (Nat.le_add_right fSize (sumFrameSizes rest))
          stackLimit)
        hBudget
    have hNotOv : Nat.blt sp (stackLimit + fSize) = false :=
      (nat_blt_false_iff _ _).2 hFirstLe
    have hRearr : (stackLimit + sumFrameSizes rest) + fSize ≤ sp := by
      rw [Nat.add_assoc stackLimit (sumFrameSizes rest) fSize,
          Nat.add_comm (sumFrameSizes rest) fSize]
      exact hBudget
    have hRec := ih (sp - fSize) (nat_le_sub_of_add_le_left hRearr)
    have hSubEq :
        sp - fSize - sumFrameSizes rest =
          sp - (fSize + sumFrameSizes rest) :=
      Nat.sub_sub sp fSize (sumFrameSizes rest)
    rw [execDynamicIndirectChain_cons, sumFrameSizes_cons]
    dsimp only [execDynamicPrologueCheck]
    rw [hNotOv]
    dsimp only
    rw [hRec.1, hSubEq]
    have hLim := hRec.2
    rw [hSubEq] at hLim
    exact ⟨rfl, hLim⟩

end Anneal.Backend.Stacking

end
