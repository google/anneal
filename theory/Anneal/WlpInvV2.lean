-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.WlpStepV2

public section

namespace Anneal.WlpInvV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.WlpStepV2

/-!
# Inversion Lemmas for Profile v2 Evaluation (`Anneal.WlpInvV2`)

The partial-correctness step rules of `Anneal.WlpStepV2` hand their
continuations hypotheses of the form `evalRvalueV2 … = .ok (v, l1, m1)` and
`writePlaceDestV2 … = .ok (l2, m2)`. Most lemmas below invert one such
hypothesis: given that an evaluation succeeded, they state the resulting
locals and memory, and the value where the inputs determine it. None of them
proves that an evaluation succeeds; a failing evaluation is a fault, which
partial correctness accepts. The file also provides `WlpV2` step rules for
the `storageLive`, `storageDead` and `placeMention` statements and the
`drop` terminator.
-/

/-! ## List Updates -/

/-- An update at index `k` keeps every slot that satisfies `P` satisfying
`P`, provided the new element does. -/
theorem getElem?_setElem?_pres {α : Type} {P : α → Prop} {a b : α}
    (hb : P b) :
    ∀ {l l1 : List α} {j k : Nat},
      Trusted.MirSemantics.getElem? l j = some a → P a →
      Trusted.MirSemantics.setElem? l k b = some l1 →
      ∃ c, Trusted.MirSemantics.getElem? l1 j = some c ∧ P c
  | [], _, _, _, hG, _, _ => by cases hG
  | _ :: _, _, 0, 0, hG, ha, hS => by
    cases hS
    exact ⟨b, rfl, hb⟩
  | _ :: xs, _, j + 1, 0, hG, ha, hS => by
    cases hS
    exact ⟨a, hG, ha⟩
  | x :: xs, l1, j, k + 1, hG, ha, hS => by
    unfold Trusted.MirSemantics.setElem? at hS
    cases hR : Trusted.MirSemantics.setElem? xs k b with
    | none =>
      rw [hR] at hS
      cases hS
    | some xs' =>
      rw [hR] at hS
      cases hS
      cases j with
      | zero =>
        cases hG
        exact ⟨a, rfl, ha⟩
      | succ j =>
        exact getElem?_setElem?_pres hb (l := xs) (l1 := xs') (j := j)
          (k := k) hG ha hR

/-- An update at index `k` leaves every other index unchanged. -/
theorem getElem?_setElem?_ne {α : Type} {a b : α} :
    ∀ {l l1 : List α} {k j : Nat}, Nat.beq k j = false →
      Trusted.MirSemantics.setElem? l k b = some l1 →
      Trusted.MirSemantics.getElem? l j = some a →
      Trusted.MirSemantics.getElem? l1 j = some a
  | [], _, _, _, _, hS, _ => by cases hS
  | _ :: _, _, 0, 0, hNe, _, _ => by cases hNe
  | _ :: xs, _, 0, j + 1, _, hS, hG => by
    cases hS
    exact hG
  | x :: xs, l1, k + 1, j, hNe, hS, hG => by
    unfold Trusted.MirSemantics.setElem? at hS
    cases hR : Trusted.MirSemantics.setElem? xs k b with
    | none =>
      rw [hR] at hS
      cases hS
    | some xs' =>
      rw [hR] at hS
      cases hS
      cases j with
      | zero => exact hG
      | succ j =>
        exact getElem?_setElem?_ne (l := xs) (l1 := xs') (k := k) (j := j)
          hNe hR hG

/-! ## Operands -/

/-- A copy of an unprojected immediate local reads the slot's value and
changes nothing. -/
theorem evalOperandToSlotV2_copy_imm {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {x : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate x))
    (h : evalOperandToSlotV2 bl l m (.copy ⟨k, []⟩) = .ok (t, o, l1, m1)) :
    Trusted.MirSemantics.getElem? bl k = some t ∧ o = x ∧ l1 = l ∧
      m1 = m := by
  unfold evalOperandToSlotV2 readPlaceV2 at h
  dsimp only at h
  rw [hSlot] at h
  cases hTy : Trusted.MirSemantics.getElem? bl k with
  | none =>
    rw [hTy] at h
    cases h
  | some tyk =>
    rw [hTy] at h
    dsimp only at h
    cases hS : isSupportedV2LocalTy tyk with
    | false =>
      rw [hS] at h
      cases h
    | true =>
      rw [hS] at h
      cases h
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- A move out of an unprojected immediate local reads the slot's value and
resets the slot to `liveUninitSlot`. -/
theorem evalOperandToSlotV2_move_imm {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {x : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate x))
    (h : evalOperandToSlotV2 bl l m (.move ⟨k, []⟩) = .ok (t, o, l1, m1)) :
    Trusted.MirSemantics.getElem? bl k = some t ∧ o = x ∧
      Trusted.MirSemantics.setElem? l k (liveUninitSlot t) = some l1 ∧
      m1 = m := by
  unfold evalOperandToSlotV2 readPlaceV2 at h
  dsimp only at h
  rw [hSlot] at h
  cases hTy : Trusted.MirSemantics.getElem? bl k with
  | none =>
    rw [hTy] at h
    cases h
  | some tyk =>
    rw [hTy] at h
    dsimp only at h
    cases hS : isSupportedV2LocalTy tyk with
    | false =>
      rw [hS] at h
      cases h
    | true =>
      rw [hS] at h
      cases hSet : Trusted.MirSemantics.setElem? l k (liveUninitSlot tyk)
        with
      | none =>
        rw [hSet] at h
        cases h
      | some l' =>
        rw [hSet] at h
        cases h
        exact ⟨rfl, rfl, hSet, rfl⟩

/-- A scalar constant evaluates with `evalConstLit` and changes nothing. -/
theorem evalOperandToSlotV2_const_scalar {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {c : ConstOperand}
    {bits : BitVec 128} {t : MirTy} {o : Option Val} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (hLit : c.lit = .scalar bits)
    (h : evalOperandToSlotV2 bl l m (.constant c) = .ok (t, o, l1, m1)) :
    ∃ v, evalConstLit c.ty c.lit = .ok v ∧ t = c.ty ∧ o = some v ∧
      l1 = l ∧ m1 = m := by
  unfold evalOperandToSlotV2 at h
  dsimp only at h
  rw [hLit] at h
  dsimp only at h
  rw [← hLit] at h
  cases hC : evalConstLit c.ty c.lit with
  | error e =>
    rw [hC] at h
    cases h
  | ok v =>
    rw [hC] at h
    cases h
    exact ⟨v, rfl, rfl, rfl, rfl, rfl⟩

/-- The unit constant `()` evaluates to `.unit` and changes nothing. -/
theorem evalOperandToSlotV2_const_unit {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {c : ConstOperand} {t : MirTy}
    {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : c.ty = .unit) (hLit : c.lit = .zeroSized)
    (h : evalOperandToSlotV2 bl l m (.constant c) = .ok (t, o, l1, m1)) :
    t = .unit ∧ o = some .unit ∧ l1 = l ∧ m1 = m := by
  unfold evalOperandToSlotV2 at h
  dsimp only at h
  rw [hLit, hTy] at h
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A successful primitive operand evaluation is a successful slot read of an
initialized value. -/
theorem evalPrimitiveOperandV2_inv {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {op : Operand} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (h : evalPrimitiveOperandV2 bl l m op = .ok (v, l1, m1)) :
    ∃ t, evalOperandToSlotV2 bl l m op = .ok (t, some v, l1, m1) := by
  unfold evalPrimitiveOperandV2 at h
  cases hO : evalOperandToSlotV2 bl l m op with
  | error e =>
    rw [hO] at h
    cases h
  | ok r =>
    rw [hO] at h
    cases r with
    | mk t r2 =>
      cases r2 with
      | mk o r3 =>
        cases r3 with
        | mk la ma =>
          dsimp only at h
          cases hP : isPrimitiveReadableTy t with
          | false =>
            rw [hP] at h
            cases h
          | true =>
            rw [hP] at h
            cases o with
            | none => cases h
            | some w =>
              cases h
              exact ⟨t, rfl⟩

/-- A primitive copy of an unprojected immediate local. -/
theorem evalPrimitiveOperandV2_copy_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {x : Val}
    {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalPrimitiveOperandV2 bl l m (.copy ⟨k, []⟩) = .ok (v, l1, m1)) :
    v = x ∧ l1 = l ∧ m1 = m := by
  let ⟨_, hO⟩ := evalPrimitiveOperandV2_inv h
  let ⟨_, hv, hl, hm⟩ := evalOperandToSlotV2_copy_imm hSlot hO
  injection hv with hv
  exact ⟨hv, hl, hm⟩

/-- A primitive move out of an unprojected immediate local. -/
theorem evalPrimitiveOperandV2_move_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {tyk : MirTy}
    {x : Val} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some tyk)
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalPrimitiveOperandV2 bl l m (.move ⟨k, []⟩) = .ok (v, l1, m1)) :
    v = x ∧
      Trusted.MirSemantics.setElem? l k (liveUninitSlot tyk) = some l1 ∧
      m1 = m := by
  let ⟨_, hO⟩ := evalPrimitiveOperandV2_inv h
  let ⟨hT, hv, hl, hm⟩ := evalOperandToSlotV2_move_imm hSlot hO
  rw [hTy] at hT
  injection hT with hT
  subst hT
  injection hv with hv
  exact ⟨hv, hl, hm⟩

/-- A primitive scalar constant. -/
theorem evalPrimitiveOperandV2_const_scalar {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {c : ConstOperand}
    {bits : BitVec 128} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hLit : c.lit = .scalar bits)
    (h : evalPrimitiveOperandV2 bl l m (.constant c) = .ok (v, l1, m1)) :
    evalConstLit c.ty c.lit = .ok v ∧ l1 = l ∧ m1 = m := by
  let ⟨_, hO⟩ := evalPrimitiveOperandV2_inv h
  let ⟨w, hC, _, hv, hl, hm⟩ := evalOperandToSlotV2_const_scalar hLit hO
  injection hv with hv
  subst hv
  exact ⟨hC, hl, hm⟩

/-! ## `use` -/

/-- A successful `use` is a successful slot read of an initialized value. -/
theorem evalRvalueV2_use_inv {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {op : Operand} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalRvalueV2 bl l m ty (.use op) = .ok (v, l1, m1)) :
    ∃ t, evalOperandToSlotV2 bl l m op = .ok (t, some v, l1, m1) := by
  unfold evalRvalueV2 at h
  dsimp only at h
  cases hO : evalOperandToSlotV2 bl l m op with
  | error e =>
    rw [hO] at h
    cases h
  | ok r =>
    rw [hO] at h
    cases r with
    | mk t r2 =>
      cases r2 with
      | mk o r3 =>
        cases r3 with
        | mk la ma =>
          dsimp only at h
          cases hB : MirTy.beq t ty with
          | false =>
            rw [hB] at h
            cases h
          | true =>
            rw [hB] at h
            cases o with
            | none => cases h
            | some w =>
              cases h
              exact ⟨t, rfl⟩

/-- `use (copy _k)` of an immediate local: the slot's value, nothing
changed. -/
theorem evalRvalueV2_use_copy_imm {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {k : LocalId} {x : Val} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalRvalueV2 bl l m ty (.use (.copy ⟨k, []⟩)) = .ok (v, l1, m1)) :
    v = x ∧ l1 = l ∧ m1 = m := by
  let ⟨_, hO⟩ := evalRvalueV2_use_inv h
  let ⟨_, hv, hl, hm⟩ := evalOperandToSlotV2_copy_imm hSlot hO
  injection hv with hv
  exact ⟨hv, hl, hm⟩

/-- `use (move _k)` of an immediate local: the slot's value, and the slot
reset to `liveUninitSlot`. -/
theorem evalRvalueV2_use_move_imm {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {k : LocalId} {tyk : MirTy} {x : Val}
    {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some tyk)
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalRvalueV2 bl l m ty (.use (.move ⟨k, []⟩)) = .ok (v, l1, m1)) :
    v = x ∧
      Trusted.MirSemantics.setElem? l k (liveUninitSlot tyk) = some l1 ∧
      m1 = m := by
  let ⟨_, hO⟩ := evalRvalueV2_use_inv h
  let ⟨hT, hv, hl, hm⟩ := evalOperandToSlotV2_move_imm hSlot hO
  rw [hTy] at hT
  injection hT with hT
  subst hT
  injection hv with hv
  exact ⟨hv, hl, hm⟩

/-- `use` of a scalar constant. -/
theorem evalRvalueV2_use_const_scalar {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {c : ConstOperand}
    {bits : BitVec 128} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hLit : c.lit = .scalar bits)
    (h : evalRvalueV2 bl l m ty (.use (.constant c)) = .ok (v, l1, m1)) :
    evalConstLit c.ty c.lit = .ok v ∧ l1 = l ∧ m1 = m := by
  let ⟨_, hO⟩ := evalRvalueV2_use_inv h
  let ⟨w, hC, _, hv, hl, hm⟩ := evalOperandToSlotV2_const_scalar hLit hO
  injection hv with hv
  subst hv
  exact ⟨hC, hl, hm⟩

/-- `use` of the unit constant `()`. -/
theorem evalRvalueV2_use_const_unit {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {c : ConstOperand}
    {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : c.ty = .unit) (hLit : c.lit = .zeroSized)
    (h : evalRvalueV2 bl l m ty (.use (.constant c)) = .ok (v, l1, m1)) :
    v = .unit ∧ l1 = l ∧ m1 = m := by
  let ⟨_, hO⟩ := evalRvalueV2_use_inv h
  let ⟨_, hv, hl, hm⟩ := evalOperandToSlotV2_const_unit hTy hLit hO
  injection hv with hv
  exact ⟨hv, hl, hm⟩

/-! ## Destination Writes -/

/-- A write to an unprojected immediate local replaces the slot. -/
theorem writePlaceDestV2_local_imm {l : List LocalSlot} {m : MemoryState}
    {k : LocalId} {ty : MirTy} {v : Val} {x : Option Val}
    {l2 : List LocalSlot} {m2 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate x))
    (h : writePlaceDestV2 l m (.local k) ty v = .ok (l2, m2)) :
    m2 = m ∧
      Trusted.MirSemantics.setElem? l k (.immediate (some v)) = some l2 ∧
      checkValV2 v ty = true := by
  unfold writePlaceDestV2 at h
  cases hC : checkValV2 v ty with
  | false =>
    rw [hC] at h
    cases h
  | true =>
    rw [hC] at h
    dsimp only at h
    rw [hSlot] at h
    dsimp only at h
    cases hSet : Trusted.MirSemantics.setElem? l k (.immediate (some v)) with
    | none =>
      rw [hSet] at h
      cases h
    | some l' =>
      rw [hSet] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩

/-- A write to an unprojected partially moved tuple local replaces the
slot. -/
theorem writePlaceDestV2_local_partial {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {ty : MirTy} {v : Val}
    {fs : List (Option Val)} {l2 : List LocalSlot} {m2 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : writePlaceDestV2 l m (.local k) ty v = .ok (l2, m2)) :
    m2 = m ∧
      Trusted.MirSemantics.setElem? l k (.immediate (some v)) = some l2 ∧
      checkValV2 v ty = true := by
  unfold writePlaceDestV2 at h
  cases hC : checkValV2 v ty with
  | false =>
    rw [hC] at h
    cases h
  | true =>
    rw [hC] at h
    dsimp only at h
    rw [hSlot] at h
    dsimp only at h
    cases hSet : Trusted.MirSemantics.setElem? l k (.immediate (some v)) with
    | none =>
      rw [hSet] at h
      cases h
    | some l' =>
      rw [hSet] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩

/-- A write to an unprojected in-memory local stores to its place. -/
theorem writePlaceDestV2_local_indirect {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {ty : MirTy} {v : Val} {mp : MemPlace}
    {l2 : List LocalSlot} {m2 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : writePlaceDestV2 l m (.local k) ty v = .ok (l2, m2)) :
    l2 = l ∧ storeIndirectV2 m ty mp v = .ok m2 := by
  unfold writePlaceDestV2 at h
  cases hC : checkValV2 v ty with
  | false =>
    rw [hC] at h
    cases h
  | true =>
    rw [hC] at h
    dsimp only at h
    rw [hSlot] at h
    dsimp only at h
    cases hSt : storeIndirectV2 m ty mp v with
    | error e =>
      rw [hSt] at h
      cases h
    | ok m' =>
      rw [hSt] at h
      cases h
      exact ⟨rfl, rfl⟩

/-! ## Binary Operations -/

/-- A successful non-`offset` binary operation evaluates both operands as
primitives, left to right, and applies `evalBinOp`. -/
theorem evalRvalueV2_binaryOp_inv {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {op : BinOp} {a b : Operand} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState} (hop : op ≠ .offset)
    (h : evalRvalueV2 bl l m ty (.binaryOp op a b) = .ok (v, l1, m1)) :
    ∃ va la ma vb,
      evalPrimitiveOperandV2 bl l m a = .ok (va, la, ma) ∧
      evalPrimitiveOperandV2 bl la ma b = .ok (vb, l1, m1) ∧
      evalBinOp op va vb = .ok v := by
  have hEq : evalRvalueV2 bl l m ty (.binaryOp op a b) =
      (match evalPrimitiveOperandV2 bl l m a with
       | .error k => .error k
       | .ok (lVal, locals1, mem1) =>
         match evalPrimitiveOperandV2 bl locals1 mem1 b with
         | .error k => .error k
         | .ok (rVal, locals2, mem2) =>
           match evalBinOp op lVal rVal with
           | .error k => .error k
           | .ok res => .ok (res, locals2, mem2)) := by
    cases op <;> first
      | exact absurd rfl hop
      | rfl
  rw [hEq] at h
  cases hA : evalPrimitiveOperandV2 bl l m a with
  | error e =>
    rw [hA] at h
    cases h
  | ok ra =>
    rw [hA] at h
    cases ra with
    | mk va r2 =>
      cases r2 with
      | mk la ma =>
        dsimp only at h
        cases hB : evalPrimitiveOperandV2 bl la ma b with
        | error e =>
          rw [hB] at h
          cases h
        | ok rb =>
          rw [hB] at h
          cases rb with
          | mk vb r3 =>
            cases r3 with
            | mk lb mb =>
              dsimp only at h
              cases hC : evalBinOp op va vb with
              | error e =>
                rw [hC] at h
                cases h
              | ok r =>
                rw [hC] at h
                cases h
                exact ⟨va, la, ma, vb, rfl, hB, hC⟩

/-- `binaryOp op (move _a) (move _b)` on immediate locals `_a ≠ _b`. -/
theorem evalRvalueV2_binaryOp_move_move {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {op : BinOp}
    {ka kb : LocalId} {tya tyb : MirTy} {xa xb : Val} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState} (hop : op ≠ .offset)
    (hTyA : Trusted.MirSemantics.getElem? bl ka = some tya)
    (hTyB : Trusted.MirSemantics.getElem? bl kb = some tyb)
    (hA : Trusted.MirSemantics.getElem? l ka = some (.immediate (some xa)))
    (hB : Trusted.MirSemantics.getElem? l kb = some (.immediate (some xb)))
    (hNe : Nat.beq ka kb = false)
    (h : evalRvalueV2 bl l m ty (.binaryOp op (.move ⟨ka, []⟩)
      (.move ⟨kb, []⟩)) = .ok (v, l1, m1)) :
    evalBinOp op xa xb = .ok v ∧ m1 = m ∧
      ∃ la, Trusted.MirSemantics.setElem? l ka (liveUninitSlot tya) =
          some la ∧
        Trusted.MirSemantics.setElem? la kb (liveUninitSlot tyb) =
          some l1 := by
  let ⟨va, la, ma, vb, hEA, hEB, hC⟩ := evalRvalueV2_binaryOp_inv hop h
  let ⟨hva, hla, hma⟩ := evalPrimitiveOperandV2_move_imm hTyA hA hEA
  subst hva hma
  have hB' : Trusted.MirSemantics.getElem? la kb =
      some (.immediate (some xb)) :=
    getElem?_setElem?_ne hNe hla hB
  let ⟨hvb, hlb, hmb⟩ := evalPrimitiveOperandV2_move_imm hTyB hB' hEB
  subst hvb hmb
  exact ⟨hC, rfl, la, hla, hlb⟩

/-- `binaryOp op (copy _a) (const c)` on an immediate local and a scalar
constant. -/
theorem evalRvalueV2_binaryOp_copy_const {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {op : BinOp}
    {ka : LocalId} {xa : Val} {c : ConstOperand} {bits : BitVec 128}
    {v : Val} {l1 : List LocalSlot} {m1 : MemoryState} (hop : op ≠ .offset)
    (hA : Trusted.MirSemantics.getElem? l ka = some (.immediate (some xa)))
    (hLit : c.lit = .scalar bits)
    (h : evalRvalueV2 bl l m ty (.binaryOp op (.copy ⟨ka, []⟩)
      (.constant c)) = .ok (v, l1, m1)) :
    ∃ vb, evalConstLit c.ty c.lit = .ok vb ∧ evalBinOp op xa vb = .ok v ∧
      l1 = l ∧ m1 = m := by
  let ⟨va, la, ma, vb, hEA, hEB, hC⟩ := evalRvalueV2_binaryOp_inv hop h
  let ⟨hva, hla, hma⟩ := evalPrimitiveOperandV2_copy_imm hA hEA
  subst hva hla hma
  let ⟨hK, hlb, hmb⟩ := evalPrimitiveOperandV2_const_scalar hLit hEB
  exact ⟨vb, hK, hC, hlb, hmb⟩

/-- `binaryOp op (move _a) (const c)` on an immediate local and a scalar
constant. -/
theorem evalRvalueV2_binaryOp_move_const {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {op : BinOp}
    {ka : LocalId} {tya : MirTy} {xa : Val} {c : ConstOperand}
    {bits : BitVec 128} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hop : op ≠ .offset)
    (hTyA : Trusted.MirSemantics.getElem? bl ka = some tya)
    (hA : Trusted.MirSemantics.getElem? l ka = some (.immediate (some xa)))
    (hLit : c.lit = .scalar bits)
    (h : evalRvalueV2 bl l m ty (.binaryOp op (.move ⟨ka, []⟩)
      (.constant c)) = .ok (v, l1, m1)) :
    ∃ vb, evalConstLit c.ty c.lit = .ok vb ∧ evalBinOp op xa vb = .ok v ∧
      Trusted.MirSemantics.setElem? l ka (liveUninitSlot tya) = some l1 ∧
      m1 = m := by
  let ⟨va, la, ma, vb, hEA, hEB, hC⟩ := evalRvalueV2_binaryOp_inv hop h
  let ⟨hva, hla, hma⟩ := evalPrimitiveOperandV2_move_imm hTyA hA hEA
  subst hva hma
  let ⟨hK, hlb, hmb⟩ := evalPrimitiveOperandV2_const_scalar hLit hEB
  subst hlb hmb
  exact ⟨vb, hK, hC, hla, rfl⟩

/-- `binaryOp op (copy _a) (move _b)` on immediate locals. -/
theorem evalRvalueV2_binaryOp_copy_move {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {op : BinOp}
    {ka kb : LocalId} {tyb : MirTy} {xa xb : Val} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState} (hop : op ≠ .offset)
    (hTyB : Trusted.MirSemantics.getElem? bl kb = some tyb)
    (hA : Trusted.MirSemantics.getElem? l ka = some (.immediate (some xa)))
    (hB : Trusted.MirSemantics.getElem? l kb = some (.immediate (some xb)))
    (h : evalRvalueV2 bl l m ty (.binaryOp op (.copy ⟨ka, []⟩)
      (.move ⟨kb, []⟩)) = .ok (v, l1, m1)) :
    evalBinOp op xa xb = .ok v ∧
      Trusted.MirSemantics.setElem? l kb (liveUninitSlot tyb) = some l1 ∧
      m1 = m := by
  let ⟨va, la, ma, vb, hEA, hEB, hC⟩ := evalRvalueV2_binaryOp_inv hop h
  let ⟨hva, hla, hma⟩ := evalPrimitiveOperandV2_copy_imm hA hEA
  subst hva hla hma
  let ⟨hvb, hlb, hmb⟩ := evalPrimitiveOperandV2_move_imm hTyB hB hEB
  subst hvb hmb
  exact ⟨hC, hlb, rfl⟩

/-! ## Argument Lists -/

/-- Every slot `liveUninitSlot` produces is immediate. -/
theorem liveUninitSlot_imm (t : MirTy) :
    ∃ x, liveUninitSlot t = .immediate x := by
  unfold liveUninitSlot
  cases t with
  | enum ety =>
    dsimp only
    cases isZstEnumTy ety with
    | true => exact ⟨_, rfl⟩
    | false => exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

/-- Every operand of `ops` is a copy or move of an unprojected local whose
slot in `l` is immediate. -/
@[expose] noncomputable def ImmArgsV2 (l : List LocalSlot) : List Operand → Prop
  | [] => True
  | op :: ops =>
    (∃ k x, (op = .copy ⟨k, []⟩ ∨ op = .move ⟨k, []⟩) ∧
      Trusted.MirSemantics.getElem? l k = some (.immediate x)) ∧
    ImmArgsV2 l ops

/-- Replacing a slot with an immediate one keeps `ImmArgsV2`. -/
theorem ImmArgsV2.setElem? {l l1 : List LocalSlot} {k : LocalId}
    {z : Option Val}
    (hS : Trusted.MirSemantics.setElem? l k (.immediate z) = some l1) :
    ∀ {ops : List Operand}, ImmArgsV2 l ops → ImmArgsV2 l1 ops
  | [], _ => True.intro
  | _ :: ops, hI => by
    unfold ImmArgsV2 at hI
    let ⟨⟨j, x, hop, hG⟩, hI'⟩ := hI
    let ⟨c, hc, y, hy⟩ := getElem?_setElem?_pres
      (P := fun s => ∃ y, s = LocalSlot.immediate y) ⟨z, rfl⟩ hG ⟨x, rfl⟩ hS
    subst hy
    unfold ImmArgsV2
    exact ⟨⟨j, y, hop, hc⟩, ImmArgsV2.setElem? hS (ops := ops) hI'⟩

/-- The typed arguments `ta` and the final locals `l1` that reading the
operands `ops` left to right from `l` produces, when each operand is a copy
or move of an unprojected immediate local. -/
@[expose] noncomputable def ArgsReadV2 (bl : List MirTy) :
    List LocalSlot → List Operand → List (MirTy × Val) → List LocalSlot →
      Prop
  | l, [], ta, l1 => ta = [] ∧ l1 = l
  | l, .copy ⟨k, []⟩ :: ops, ta, l2 =>
    ∃ tyk x ta', Trusted.MirSemantics.getElem? bl k = some tyk ∧
      Trusted.MirSemantics.getElem? l k = some (.immediate (some x)) ∧
      ta = (tyk, x) :: ta' ∧ ArgsReadV2 bl l ops ta' l2
  | l, .move ⟨k, []⟩ :: ops, ta, l2 =>
    ∃ tyk x ta' l1, Trusted.MirSemantics.getElem? bl k = some tyk ∧
      Trusted.MirSemantics.getElem? l k = some (.immediate (some x)) ∧
      Trusted.MirSemantics.setElem? l k (liveUninitSlot tyk) = some l1 ∧
      ta = (tyk, x) :: ta' ∧ ArgsReadV2 bl l1 ops ta' l2
  | _, _, _, _ => False

/-- Reading copies and moves of unprojected immediate locals leaves memory
unchanged and produces the arguments and locals of `ArgsReadV2`. -/
theorem evalArgOperandsV2_imm {bl : List MirTy} :
    ∀ {ops : List Operand} {l : List LocalSlot} {m : MemoryState}
      {ta : List (MirTy × Val)} {l1 : List LocalSlot} {m1 : MemoryState},
      ImmArgsV2 l ops →
      evalArgOperandsV2 bl l m ops = .ok (ta, l1, m1) →
      m1 = m ∧ ArgsReadV2 bl l ops ta l1
  | [], l, m, ta, l1, m1, _, h => by
    unfold evalArgOperandsV2 at h
    cases h
    refine ⟨rfl, ?_⟩
    unfold ArgsReadV2
    exact ⟨rfl, rfl⟩
  | op :: ops, l, m, ta, l2, m2, hI, h => by
    unfold ImmArgsV2 at hI
    let ⟨⟨k, x, hop, hG⟩, hI'⟩ := hI
    unfold evalArgOperandsV2 at h
    cases hO : evalOperandToSlotV2 bl l m op with
    | error e =>
      rw [hO] at h
      cases h
    | ok r =>
      rw [hO] at h
      cases r with
      | mk t r2 =>
        cases r2 with
        | mk o r3 =>
          cases r3 with
          | mk la ma =>
            cases o with
            | none => cases h
            | some xv =>
              dsimp only at h
              cases hR : evalArgOperandsV2 bl la ma ops with
              | error e =>
                rw [hR] at h
                cases h
              | ok rr =>
                rw [hR] at h
                cases rr with
                | mk ta' r4 =>
                  cases r4 with
                  | mk lb mb =>
                    cases h
                    cases hop with
                    | inl hc =>
                      subst hc
                      let ⟨hT, ho, hl, hm⟩ :=
                        evalOperandToSlotV2_copy_imm hG hO
                      subst hl hm ho
                      let ⟨hmb, hArgs⟩ := evalArgOperandsV2_imm hI' hR
                      refine ⟨hmb, ?_⟩
                      unfold ArgsReadV2
                      exact ⟨t, xv, ta', hT, hG, rfl, hArgs⟩
                    | inr hc =>
                      subst hc
                      let ⟨hT, ho, hl, hm⟩ :=
                        evalOperandToSlotV2_move_imm hG hO
                      subst hm ho
                      let ⟨y, hy⟩ := liveUninitSlot_imm t
                      have hl' := hl
                      rw [hy] at hl'
                      let ⟨hmb, hArgs⟩ :=
                        evalArgOperandsV2_imm (ImmArgsV2.setElem? hl' hI') hR
                      refine ⟨hmb, ?_⟩
                      unfold ArgsReadV2
                      exact ⟨t, xv, ta', la, hT, hG, hl, rfl, hArgs⟩

/-- A single moved argument. -/
theorem evalArgOperandsV2_move1 {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {tyk : MirTy} {x : Val}
    {ta : List (MirTy × Val)} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some tyk)
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalArgOperandsV2 bl l m [.move ⟨k, []⟩] = .ok (ta, l1, m1)) :
    ta = [(tyk, x)] ∧
      Trusted.MirSemantics.setElem? l k (liveUninitSlot tyk) = some l1 ∧
      m1 = m := by
  have hI : ImmArgsV2 l [.move ⟨k, []⟩] := by
    unfold ImmArgsV2
    exact ⟨⟨k, some x, Or.inr rfl, hSlot⟩, True.intro⟩
  let ⟨hm, hA⟩ := evalArgOperandsV2_imm hI h
  unfold ArgsReadV2 at hA
  let ⟨tyk', x', ta', l', hT, hG, hS, hta, hRest⟩ := hA
  unfold ArgsReadV2 at hRest
  let ⟨hta', hl'⟩ := hRest
  rw [hTy] at hT
  injection hT with hT
  rw [hSlot] at hG
  injection hG with hG
  injection hG with hG
  injection hG with hG
  subst hT hG hta' hl' hta
  exact ⟨rfl, hS, hm⟩

/-! ## Storage Statements -/

/-- `deallocateLocal` of a slot that is not in memory changes nothing. -/
theorem deallocateLocal_ok_of_not_indirect {m m1 : MemoryState}
    {old : LocalSlot} (hNI : ∀ mp, old ≠ .indirect mp)
    (h : deallocateLocal m old = .ok m1) : m1 = m := by
  revert h hNI
  cases old with
  | indirect mp => intro hNI; exact absurd rfl (hNI mp)
  | _ =>
    intro _ h
    unfold deallocateLocal at h
    cases h
    rfl

/-- `deallocateLocal` of a slot in memory is `deallocateStack`. -/
theorem deallocateLocal_ok_indirect {m m1 : MemoryState} {mp : MemPlace}
    (h : deallocateLocal m (.indirect mp) = .ok m1) :
    deallocateStack m mp = .ok m1 := h

/-- `StorageLive`: for every reset of the slot and every successful
release of its old storage, the continuation at the next statement. -/
theorem WlpV2.storageLive {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {k : LocalId} {ty : MirTy} {stop : State → Prop}
    {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.storageLive k))
    (hTy : Trusted.MirSemantics.getElem? body.locals k = some ty)
    (hK : ∀ old l1 m1,
      Trusted.MirSemantics.getElem? frame.locals k = some old →
      Trusted.MirSemantics.setElem? frame.locals k (liveUninitSlot ty) =
        some l1 →
      deallocateLocal m old = .ok m1 →
      WlpV2 p stop post (mkStateV2 (nextStmtV2 frame l1 :: callers) cm m1)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_stmt_frame hBody hBB hStmt]
  unfold evalStatementV2
  dsimp only
  rw [hTy]
  cases hOld : Trusted.MirSemantics.getElem? frame.locals k with
  | none =>
    dsimp only
    rw [attachCallers_fault]
    exact True.intro
  | some old =>
    dsimp only
    cases hSet : Trusted.MirSemantics.setElem? frame.locals k
        (liveUninitSlot ty) with
    | none =>
      dsimp only
      rw [attachCallers_fault]
      exact True.intro
    | some l1 =>
      dsimp only
      cases hD : deallocateLocal m old with
      | error e =>
        dsimp only
        rw [attachCallers_fault]
        exact True.intro
      | ok m1 =>
        dsimp only
        rw [attachCallers_step]
        exact hK old l1 m1 hOld hSet hD

/-- `StorageDead` of a local other than `_0`: for every kill of the slot and
every successful release of its old storage, the continuation at the next
statement. -/
theorem WlpV2.storageDead {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {k : LocalId} {stop : State → Prop}
    {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.storageDead k))
    (hNz : Nat.beq k 0 = false)
    (hK : ∀ old l1 m1,
      Trusted.MirSemantics.getElem? frame.locals k = some old →
      Trusted.MirSemantics.setElem? frame.locals k .dead = some l1 →
      deallocateLocal m old = .ok m1 →
      WlpV2 p stop post (mkStateV2 (nextStmtV2 frame l1 :: callers) cm m1)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_stmt_frame hBody hBB hStmt]
  unfold evalStatementV2
  dsimp only
  rw [ite_bool_false hNz]
  cases hOld : Trusted.MirSemantics.getElem? frame.locals k with
  | none =>
    dsimp only
    rw [attachCallers_fault]
    exact True.intro
  | some old =>
    dsimp only
    cases hSet : Trusted.MirSemantics.setElem? frame.locals k .dead with
    | none =>
      dsimp only
      rw [attachCallers_fault]
      exact True.intro
    | some l1 =>
      dsimp only
      cases hD : deallocateLocal m old with
      | error e =>
        dsimp only
        rw [attachCallers_fault]
        exact True.intro
      | ok m1 =>
        dsimp only
        rw [attachCallers_step]
        exact hK old l1 m1 hOld hSet hD

/-- `StorageLive` of a local whose old slot is not in memory: memory is
unchanged. -/
theorem WlpV2.storageLive_local {p : Program} {body : Body}
    {bb : BasicBlock} {frame : FrameState} {callers : List FrameState}
    {cm : CallerMemory} {m : MemoryState} {k : LocalId} {ty : MirTy}
    {old : LocalSlot} {stop : State → Prop} {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.storageLive k))
    (hTy : Trusted.MirSemantics.getElem? body.locals k = some ty)
    (hOld : Trusted.MirSemantics.getElem? frame.locals k = some old)
    (hNI : ∀ mp, old ≠ .indirect mp)
    (hK : ∀ l1,
      Trusted.MirSemantics.setElem? frame.locals k (liveUninitSlot ty) =
        some l1 →
      WlpV2 p stop post (mkStateV2 (nextStmtV2 frame l1 :: callers) cm m)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) :=
  WlpV2.storageLive hBody hBB hStmt hTy (fun old' l1 m1 hO hS hD => by
    rw [hOld] at hO
    injection hO with hO
    subst hO
    have hm := deallocateLocal_ok_of_not_indirect hNI hD
    subst hm
    exact hK l1 hS)

/-- `StorageDead` of a local other than `_0` whose old slot is not in
memory: memory is unchanged. -/
theorem WlpV2.storageDead_local {p : Program} {body : Body}
    {bb : BasicBlock} {frame : FrameState} {callers : List FrameState}
    {cm : CallerMemory} {m : MemoryState} {k : LocalId} {old : LocalSlot}
    {stop : State → Prop} {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.storageDead k))
    (hNz : Nat.beq k 0 = false)
    (hOld : Trusted.MirSemantics.getElem? frame.locals k = some old)
    (hNI : ∀ mp, old ≠ .indirect mp)
    (hK : ∀ l1,
      Trusted.MirSemantics.setElem? frame.locals k .dead = some l1 →
      WlpV2 p stop post (mkStateV2 (nextStmtV2 frame l1 :: callers) cm m)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) :=
  WlpV2.storageDead hBody hBB hStmt hNz (fun old' l1 m1 hO hS hD => by
    rw [hOld] at hO
    injection hO with hO
    subst hO
    have hm := deallocateLocal_ok_of_not_indirect hNI hD
    subst hm
    exact hK l1 hS)

/-- `StorageDead` of an in-memory local other than `_0`: its allocation is
released with `deallocateStack`. -/
theorem WlpV2.storageDead_indirect {p : Program} {body : Body}
    {bb : BasicBlock} {frame : FrameState} {callers : List FrameState}
    {cm : CallerMemory} {m : MemoryState} {k : LocalId} {mp : MemPlace}
    {stop : State → Prop} {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.storageDead k))
    (hNz : Nat.beq k 0 = false)
    (hOld : Trusted.MirSemantics.getElem? frame.locals k =
      some (.indirect mp))
    (hK : ∀ l1 m1,
      Trusted.MirSemantics.setElem? frame.locals k .dead = some l1 →
      deallocateStack m mp = .ok m1 →
      WlpV2 p stop post (mkStateV2 (nextStmtV2 frame l1 :: callers) cm m1)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) :=
  WlpV2.storageDead hBody hBB hStmt hNz (fun old' l1 m1 hO hS hD => by
    rw [hOld] at hO
    injection hO with hO
    subst hO
    exact hK l1 m1 hS hD)

/-! ## Borrows -/

/-- One of the two branches of a boolean `if` produced the result. -/
theorem ite_ok_cases {α : Type} {b : Bool} {x y r : α}
    (h : (if b = true then x else y) = r) : x = r ∨ y = r := by
  revert h
  cases b with
  | false => exact Or.inr
  | true => exact Or.inl

/-- An `if` whose `then` branch faults succeeded through its `else`
branch. -/
theorem ite_err_ok {α : Type} {b : Bool} {e : FaultKind}
    {x : Except FaultKind α} {r : α}
    (h : (if b = true then Except.error e else x) = .ok r) : x = .ok r := by
  revert h
  cases b with
  | false => exact id
  | true => intro h; cases h

/-- A `Bool` branch whose `false` arm guards `x` with an `if ... then .error`
succeeded through `x`. -/
private theorem bool_match_ite_err_ok {α : Type} {isRef b : Bool}
    {e : FaultKind} {x : Except FaultKind α} {r : α}
    (h : (match isRef with
      | true => x
      | false => if b = true then Except.error e else x) = .ok r) :
    x = .ok r := by
  revert h
  cases isRef with
  | true => exact id
  | false => exact ite_err_ok

/-- Promoting a local already in memory changes nothing. -/
theorem promoteLocalToMemory_indirect {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {mp : MemPlace}
    {t : MirTy} {mp1 : MemPlace} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : promoteLocalToMemory bl l m k = .ok (t, mp1, l1, m1)) :
    Trusted.MirSemantics.getElem? bl k = some t ∧ mp1 = mp ∧ l1 = l ∧
      m1 = m := by
  revert h
  unfold promoteLocalToMemory
  rw [hSlot]
  cases hTy : Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some tyk =>
    dsimp only
    cases isUnsizedTy tyk with
    | true => intro h; cases h
    | false => intro h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Promoting an uninitialized immediate local allocates fresh stack memory
for it. -/
theorem promoteLocalToMemory_imm_none {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {t : MirTy}
    {mp1 : MemPlace} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate none))
    (h : promoteLocalToMemory bl l m k = .ok (t, mp1, l1, m1)) :
    Trusted.MirSemantics.getElem? bl k = some t ∧
      ∃ lay, layoutOfTyV2 t = some lay ∧ allocateStack m lay = (m1, mp1) ∧
        Trusted.MirSemantics.setElem? l k (.indirect mp1) = some l1 := by
  revert h
  unfold promoteLocalToMemory
  rw [hSlot]
  cases hTy : Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some tyk =>
    dsimp only
    cases hL : layoutOfTyV2 tyk with
    | none => intro h; cases h
    | some lay =>
      dsimp only
      cases hA : allocateStack m lay with
      | mk ma mpa =>
        dsimp only
        cases hS : Trusted.MirSemantics.setElem? l k (.indirect mpa) with
        | none => intro h; cases h
        | some l' =>
          intro h
          cases h
          exact ⟨rfl, lay, hL, hA, hS⟩

/-- Promoting an initialized immediate local allocates fresh stack memory
for it and stores its value there. -/
theorem promoteLocalToMemory_imm_some {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {x : Val}
    {t : MirTy} {mp1 : MemPlace} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : promoteLocalToMemory bl l m k = .ok (t, mp1, l1, m1)) :
    Trusted.MirSemantics.getElem? bl k = some t ∧
      ∃ lay ma, layoutOfTyV2 t = some lay ∧ allocateStack m lay = (ma, mp1) ∧
        storeIndirectV2 ma t mp1 x = .ok m1 ∧
        Trusted.MirSemantics.setElem? l k (.indirect mp1) = some l1 := by
  revert h
  unfold promoteLocalToMemory
  rw [hSlot]
  cases hTy : Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some tyk =>
    dsimp only
    cases hL : layoutOfTyV2 tyk with
    | none => intro h; cases h
    | some lay =>
      dsimp only
      cases hA : allocateStack m lay with
      | mk ma mpa =>
        dsimp only
        cases hSt : storeIndirectV2 ma tyk mpa x with
        | error e => intro h; cases h
        | ok mb =>
          dsimp only
          cases hS : Trusted.MirSemantics.setElem? l k (.indirect mpa) with
          | none => intro h; cases h
          | some l' =>
            intro h
            cases h
            exact ⟨rfl, lay, ma, hL, hA, hSt, hS⟩

/-- `ref rm _k` of an unprojected local: the local is promoted to memory and
the result points at its place. -/
theorem evalRvalueV2_ref_local {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {rm : Mutability} {k : LocalId} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalRvalueV2 bl l m ty (.ref rm ⟨k, []⟩) = .ok (v, l1, m1)) :
    ∃ tyk mp, promoteLocalToMemory bl l m k = .ok (tyk, mp, l1, m1) ∧
      v = .ptr ⟨some mp.allocId, UInt64.ofNat mp.offset, .isize⟩ := by
  revert h
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only
  cases hP : promoteLocalToMemory bl l m k with
  | error e => intro h; cases h
  | ok r =>
    cases r with
    | mk tyk r2 =>
      cases r2 with
      | mk mp r3 =>
        cases r3 with
        | mk la ma =>
          dsimp only
          intro h
          have h2 := ite_err_ok h
          revert h2
          cases refValidInMem ma rm tyk
              (.ptr ⟨some mp.allocId, UInt64.ofNat mp.offset, .isize⟩) with
          | error e => intro h2; cases h2
          | ok u => intro h2; cases h2; exact ⟨tyk, mp, rfl, rfl⟩

/-- `ref rm (*_k)` of an initialized immediate local: the pointer it holds,
nothing changed. -/
theorem evalRvalueV2_ref_deref_imm {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {rm : Mutability} {k : LocalId} {x : Val}
    {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalRvalueV2 bl l m ty (.ref rm ⟨k, [.deref]⟩) = .ok (v, l1, m1)) :
    v = x ∧ l1 = l ∧ m1 = m := by
  revert h
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only
  rw [hSlot]
  cases hTy : Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some bt =>
    dsimp only
    cases bt with
    | ref srcMut pt =>
      dsimp only
      intro h
      have h2 := ite_err_ok (ite_err_ok h)
      revert h2
      cases refValidInMem m rm pt x with
      | error e => intro h2; cases h2
      | ok u => intro h2; cases h2; exact ⟨rfl, rfl, rfl⟩
    | _ => intro h; cases h

/-- The address of a place through a dereference never promotes a local:
every successful `placeAddrV2` of a `.deref`-headed projection returns the
locals and memory it was given. -/
theorem placeAddrV2_deref_frame {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {vr : Bool} {k : LocalId}
    {rest : List ProjectionElem} {t : MirTy} {mu : Mutability}
    {q : PtrVal} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : placeAddrV2 bl l m vr k (.deref :: rest) =
      .ok (t, mu, q, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold placeAddrV2
  dsimp only
  cases Trusted.MirSemantics.getElem? bl k with
  | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
  | some bt =>
    cases Trusted.MirSemantics.getElem? l k with
    | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
    | some slot =>
      cases slot with
      | dead => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
      | partialTuple fs =>
        dsimp only
        cases vr <;> cases bt <;> (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
      | immediate o =>
        dsimp only
        cases vr with
        | true =>
          cases bt with
          | ref mu pt =>
            dsimp only
            cases o with
            | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
            | some w =>
              cases w with
              | slicePtr p len =>
                dsimp only
                cases pt with
                | slice elem =>
                  dsimp only
                  cases sliceElemAddrV2 m elem p len.toNat rest with
                  | error e => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                  | ok r =>
                    dsimp only
                    cases r with
                    | mk lt r2 =>
                      dsimp only
                      cases r2 with
                      | mk aid off => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                | _ => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
              | ptr p =>
                dsimp only
                cases isUnsizedTy pt with
                | true => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                | false =>
                  cases layoutOfTyV2 pt with
                  | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                  | some ptLay =>
                    cases projectMemoryLayoutV2 pt rest with
                    | error e =>
                      dsimp only
                      cases p.allocId with
                      | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                      | some aid =>
                        dsimp only
                        cases projectMemoryPlaceV2 m aid p.offsetBytes.toNat
                            pt [] rest with
                        | error e' => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                        | ok r =>
                          dsimp only
                          cases r with
                          | mk lt off =>
                            dsimp only
                            cases findAllocation aid m.allocations with
                            | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                            | some a =>
                              dsimp only
                              intro h
                              have h2 := ite_err_ok (ite_err_ok h)
                              cases h2
                              exact ⟨rfl, rfl⟩
                    | ok r =>
                      dsimp only
                      cases r with
                      | mk lt off =>
                        dsimp only
                        cases p.allocId with
                        | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                        | some aid =>
                          dsimp only
                          cases findAllocation aid m.allocations with
                          | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                          | some a =>
                            dsimp only
                            intro h
                            have h2 := ite_err_ok (ite_err_ok h)
                            cases h2
                            exact ⟨rfl, rfl⟩
              | _ => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
          | _ => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
        | false =>
          cases bt with
          | rawPtr mu pt =>
            dsimp only
            cases o with
            | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
            | some w =>
              cases w with
              | slicePtr p len =>
                dsimp only
                cases pt with
                | slice elem =>
                  dsimp only
                  cases sliceElemAddrV2 m elem p len.toNat rest with
                  | error e => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                  | ok r =>
                    dsimp only
                    cases r with
                    | mk lt r2 =>
                      dsimp only
                      cases r2 with
                      | mk aid off => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                | _ => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
              | ptr p =>
                dsimp only
                cases isUnsizedTy pt with
                | true => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                | false =>
                  cases layoutOfTyV2 pt with
                  | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                  | some ptLay =>
                    cases projectMemoryLayoutV2 pt rest with
                    | error e =>
                      dsimp only
                      cases p.allocId with
                      | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                      | some aid =>
                        dsimp only
                        cases projectMemoryPlaceV2 m aid p.offsetBytes.toNat
                            pt [] rest with
                        | error e' => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                        | ok r =>
                          dsimp only
                          cases r with
                          | mk lt off =>
                            dsimp only
                            cases findAllocation aid m.allocations with
                            | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                            | some a =>
                              dsimp only
                              intro h
                              have h2 := ite_err_ok (ite_err_ok h)
                              cases h2
                              exact ⟨rfl, rfl⟩
                    | ok r =>
                      dsimp only
                      cases r with
                      | mk lt off =>
                        dsimp only
                        cases p.allocId with
                        | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                        | some aid =>
                          dsimp only
                          cases findAllocation aid m.allocations with
                          | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                          | some a =>
                            dsimp only
                            intro h
                            have h2 := ite_err_ok (ite_err_ok h)
                            cases h2
                            exact ⟨rfl, rfl⟩
              | _ => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
          | _ => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
      | indirect mp =>
        dsimp only
        cases vr with
        | true =>
          cases bt with
          | ref mu pt =>
            dsimp only
            cases loadIndirectV2 m (MirTy.ref mu pt) mp with
            | error e => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
            | ok o =>
              cases o with
              | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
              | some w =>
                cases w with
                | slicePtr p len =>
                  dsimp only
                  cases pt with
                  | slice elem =>
                    dsimp only
                    cases sliceElemAddrV2 m elem p len.toNat rest with
                    | error e => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                    | ok r =>
                      dsimp only
                      cases r with
                      | mk lt r2 =>
                        dsimp only
                        cases r2 with
                        | mk aid off =>
                          intro h; (cases h) <;> exact ⟨rfl, rfl⟩
                  | _ => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                | ptr p =>
                  dsimp only
                  cases isUnsizedTy pt with
                  | true => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                  | false =>
                    cases layoutOfTyV2 pt with
                    | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                    | some ptLay =>
                      cases projectMemoryLayoutV2 pt rest with
                      | error e =>
                        dsimp only
                        cases p.allocId with
                        | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                        | some aid =>
                          dsimp only
                          cases projectMemoryPlaceV2 m aid p.offsetBytes.toNat
                              pt [] rest with
                          | error e' =>
                            intro h; (cases h) <;> exact ⟨rfl, rfl⟩
                          | ok r =>
                            dsimp only
                            cases r with
                            | mk lt off =>
                              dsimp only
                              cases findAllocation aid m.allocations with
                              | none =>
                                intro h; (cases h) <;> exact ⟨rfl, rfl⟩
                              | some a =>
                                dsimp only
                                intro h
                                have h2 := ite_err_ok (ite_err_ok h)
                                cases h2
                                exact ⟨rfl, rfl⟩
                      | ok r =>
                        dsimp only
                        cases r with
                        | mk lt off =>
                          dsimp only
                          cases p.allocId with
                          | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                          | some aid =>
                            dsimp only
                            cases findAllocation aid m.allocations with
                            | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                            | some a =>
                              dsimp only
                              intro h
                              have h2 := ite_err_ok (ite_err_ok h)
                              cases h2
                              exact ⟨rfl, rfl⟩
                | _ => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
          | _ => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
        | false =>
          cases bt with
          | rawPtr mu pt =>
            dsimp only
            cases loadIndirectV2 m (MirTy.rawPtr mu pt) mp with
            | error e => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
            | ok o =>
              cases o with
              | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
              | some w =>
                cases w with
                | slicePtr p len =>
                  dsimp only
                  cases pt with
                  | slice elem =>
                    dsimp only
                    cases sliceElemAddrV2 m elem p len.toNat rest with
                    | error e => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                    | ok r =>
                      dsimp only
                      cases r with
                      | mk lt r2 =>
                        dsimp only
                        cases r2 with
                        | mk aid off =>
                          intro h; (cases h) <;> exact ⟨rfl, rfl⟩
                  | _ => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                | ptr p =>
                  dsimp only
                  cases isUnsizedTy pt with
                  | true => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                  | false =>
                    cases layoutOfTyV2 pt with
                    | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                    | some ptLay =>
                      cases projectMemoryLayoutV2 pt rest with
                      | error e =>
                        dsimp only
                        cases p.allocId with
                        | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                        | some aid =>
                          dsimp only
                          cases projectMemoryPlaceV2 m aid p.offsetBytes.toNat
                              pt [] rest with
                          | error e' =>
                            intro h; (cases h) <;> exact ⟨rfl, rfl⟩
                          | ok r =>
                            dsimp only
                            cases r with
                            | mk lt off =>
                              dsimp only
                              cases findAllocation aid m.allocations with
                              | none =>
                                intro h; (cases h) <;> exact ⟨rfl, rfl⟩
                              | some a =>
                                dsimp only
                                intro h
                                have h2 := ite_err_ok (ite_err_ok h)
                                cases h2
                                exact ⟨rfl, rfl⟩
                      | ok r =>
                        dsimp only
                        cases r with
                        | mk lt off =>
                          dsimp only
                          cases p.allocId with
                          | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                          | some aid =>
                            dsimp only
                            cases findAllocation aid m.allocations with
                            | none => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
                            | some a =>
                              dsimp only
                              intro h
                              have h2 := ite_err_ok (ite_err_ok h)
                              cases h2
                              exact ⟨rfl, rfl⟩
                | _ => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
          | _ => (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)


/-- Resolving the index projections of a `.deref`-headed projection keeps the
leading `.deref`. -/
theorem resolveIndexProjsV2_deref {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {rest ps : List ProjectionElem}
    (h : resolveIndexProjsV2 bl l m (.deref :: rest) = .ok ps) :
    ∃ ps', ps = .deref :: ps' := by
  revert h
  unfold resolveIndexProjsV2
  cases resolveIndexProjsV2 bl l m rest with
  | error e => intro h; cases h
  | ok ps' => intro h; cases h; exact ⟨ps', rfl⟩

/-- `ref rm (*_k).p.rest`, a borrow through a dereference followed by at
least one more projection: a pointer, with the locals and memory unchanged
(no promotion; see `placeAddrV2_deref_frame`). -/
theorem evalRvalueV2_ref_deref_proj {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {rm : Mutability} {k : LocalId}
    {p : ProjectionElem} {rest : List ProjectionElem} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalRvalueV2 bl l m ty (.ref rm ⟨k, .deref :: p :: rest⟩) =
      .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m ∧ ∃ q, v = .ptr q := by
  revert h
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only
  cases hR : resolveIndexProjsV2 bl l m (.deref :: p :: rest) with
  | error e => intro h; cases h
  | ok ps =>
    let ⟨ps', hps⟩ := resolveIndexProjsV2_deref hR
    subst hps
    dsimp only
    intro h
    have h2 := ite_err_ok h
    revert h2
    cases hA : placeAddrV2 bl l m true k (.deref :: ps') with
    | error e => intro h2; cases h2
    | ok r =>
      cases r with
      | mk lt r2 =>
        cases r2 with
        | mk sm r3 =>
          cases r3 with
          | mk q r4 =>
            cases r4 with
            | mk la ma =>
              let ⟨hla, hma⟩ := placeAddrV2_deref_frame hA
              dsimp only
              intro h2
              have h3 := ite_err_ok (ite_err_ok h2)
              revert h3
              cases refValidInMem ma rm lt (.ptr q) with
              | error e => intro h3; cases h3
              | ok u => intro h3; cases h3; exact ⟨hla, hma, q, rfl⟩

/-- The address of `(*_k).rest` for an immediate pointer local `_k : &pt`
whose projections `rest` have a static layout: the pointer's allocation at
its offset plus the layout offset of `rest`, with the locals and memory
unchanged. -/
theorem placeAddrV2_deref_imm_ptr {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {mu : Mutability} {pt : MirTy}
    {x : PtrVal} {rest : List ProjectionElem} {lt : MirTy} {off : Nat}
    {t : MirTy} {mu1 : Mutability} {q : PtrVal} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.ref mu pt))
    (hSlot : Trusted.MirSemantics.getElem? l k =
      some (.immediate (some (.ptr x))))
    (hLay : projectMemoryLayoutV2 pt rest = .ok (lt, off))
    (h : placeAddrV2 bl l m true k (.deref :: rest) =
      .ok (t, mu1, q, l1, m1)) :
    ∃ aid, x.allocId = some aid ∧
      q = ⟨some aid, UInt64.ofNat (x.offsetBytes.toNat + off), .isize⟩ ∧
      l1 = l ∧ m1 = m := by
  revert h
  unfold placeAddrV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  cases isUnsizedTy pt with
  | true => intro h; cases h
  | false =>
    rw [hLay]
    cases layoutOfTyV2 pt with
    | none => intro h; cases h
    | some ptLay =>
      dsimp only
      cases hA : x.allocId with
      | none => intro h; cases h
      | some aid =>
        dsimp only
        cases findAllocation aid m.allocations with
        | none => intro h; cases h
        | some a =>
          dsimp only
          intro h
          have h2 := ite_err_ok (ite_err_ok h)
          cases h2
          exact ⟨aid, rfl, rfl, rfl, rfl⟩

/-- `ref rm (*_k).p.rest` for an immediate pointer local `_k : &pt` whose
resolved projections `rs` have a static layout: the exact pointer the
semantics computes, with the locals and memory unchanged. -/
theorem evalRvalueV2_ref_deref_layout {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {rm : Mutability}
    {k : LocalId} {mu : Mutability} {pt : MirTy} {x : PtrVal}
    {p : ProjectionElem} {rest rs : List ProjectionElem} {lt : MirTy}
    {off : Nat} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.ref mu pt))
    (hSlot : Trusted.MirSemantics.getElem? l k =
      some (.immediate (some (.ptr x))))
    (hRes : resolveIndexProjsV2 bl l m (.deref :: p :: rest) =
      .ok (.deref :: rs))
    (hLay : projectMemoryLayoutV2 pt rs = .ok (lt, off))
    (h : evalRvalueV2 bl l m ty (.ref rm ⟨k, .deref :: p :: rest⟩) =
      .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m ∧ ∃ aid, x.allocId = some aid ∧
      v = .ptr ⟨some aid, UInt64.ofNat (x.offsetBytes.toNat + off),
        .isize⟩ := by
  revert h
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only
  rw [hRes]
  dsimp only
  intro h
  have h2 := ite_err_ok h
  revert h2
  cases hA : placeAddrV2 bl l m true k (.deref :: rs) with
  | error e => intro h2; cases h2
  | ok r =>
    cases r with
    | mk lt' r2 =>
      cases r2 with
      | mk sm r3 =>
        cases r3 with
        | mk q r4 =>
          cases r4 with
          | mk la ma =>
            let ⟨aid, hAid, hq, hla, hma⟩ :=
              placeAddrV2_deref_imm_ptr hTy hSlot hLay hA
            dsimp only
            intro h2
            have h3 := ite_err_ok (ite_err_ok h2)
            revert h3
            cases refValidInMem ma rm lt' (.ptr q) with
            | error e => intro h3; cases h3
            | ok u =>
              intro h3
              cases h3
              rw [hq]
              exact ⟨hla, hma, aid, hAid, rfl⟩

/-- `ref rm &(*_k).f_i` for an immediate pointer local `_k : &pt`, where
`projectMemoryLayoutV2` places field `i` at offset `off`. -/
theorem evalRvalueV2_ref_deref_field {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {rm : Mutability}
    {k : LocalId} {mu : Mutability} {pt : MirTy} {x : PtrVal} {i : Nat}
    {fTy lt : MirTy} {off : Nat} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.ref mu pt))
    (hSlot : Trusted.MirSemantics.getElem? l k =
      some (.immediate (some (.ptr x))))
    (hLay : projectMemoryLayoutV2 pt [.field i fTy] = .ok (lt, off))
    (h : evalRvalueV2 bl l m ty (.ref rm ⟨k, [.deref, .field i fTy]⟩) =
      .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m ∧ ∃ aid, x.allocId = some aid ∧
      v = .ptr ⟨some aid, UInt64.ofNat (x.offsetBytes.toNat + off),
        .isize⟩ :=
  evalRvalueV2_ref_deref_layout hTy hSlot rfl hLay h

/-- `ref rm &(*_k).f_i` at offset `0`: the same allocation and offset as the
pointer in `_k`. -/
theorem evalRvalueV2_ref_deref_field0 {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {rm : Mutability}
    {k : LocalId} {mu : Mutability} {pt : MirTy} {x : PtrVal} {i : Nat}
    {fTy lt : MirTy} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.ref mu pt))
    (hSlot : Trusted.MirSemantics.getElem? l k =
      some (.immediate (some (.ptr x))))
    (hLay : projectMemoryLayoutV2 pt [.field i fTy] = .ok (lt, 0))
    (h : evalRvalueV2 bl l m ty (.ref rm ⟨k, [.deref, .field i fTy]⟩) =
      .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m ∧ ∃ q, v = .ptr q ∧ q.allocId = x.allocId ∧
      q.offsetBytes = x.offsetBytes := by
  let ⟨hl, hm, aid, hAid, hv⟩ := evalRvalueV2_ref_deref_field hTy hSlot hLay h
  refine ⟨hl, hm, _, hv, hAid.symm, ?_⟩
  exact uint64_ofNat_toNat x.offsetBytes

/-! ## Place Reads -/

/-- A literal `if true` took its `then` branch. -/
theorem iteT_ok {α : Type} {x y r : α}
    (h : (if true = true then x else y) = r) : x = r := h

/-- A literal `if false` took its `else` branch. -/
theorem iteF_ok {α : Type} {x y r : α}
    (h : (if false = true then x else y) = r) : y = r := h

/-- A successful slice-element read through a pointer leaves the locals and
memory unchanged. -/
theorem readDerefSliceV2_frame {l : List LocalSlot} {m : MemoryState}
    {pt : MirTy} {slot : LocalSlot} {rest : List ProjectionElem}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readDerefSliceV2 l m pt slot rest = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readDerefSliceV2
  cases pt with
  | slice elem =>
    dsimp only
    cases slot with
    | dead =>
      intro h
      repeat (have h := ite_err_ok h)
      (cases h) <;> exact ⟨rfl, rfl⟩
    | partialTuple fs =>
      intro h
      repeat (have h := ite_err_ok h)
      (cases h) <;> exact ⟨rfl, rfl⟩
    | immediate o' =>
      dsimp only
      cases o' with
      | none =>
        intro h
        repeat (have h := ite_err_ok h)
        (cases h) <;> exact ⟨rfl, rfl⟩
      | some w =>
        cases w with
        | slicePtr p len =>
          dsimp only
          cases sliceElemAddrV2 m elem p len.toNat rest with
          | error e =>
            intro h
            repeat (have h := ite_err_ok h)
            (cases h) <;> exact ⟨rfl, rfl⟩
          | ok r =>
            cases r with
            | mk lt r2 =>
              cases r2 with
              | mk aid off =>
                dsimp only
                cases loadIndirectV2 m lt ⟨aid, off⟩ with
                | error e =>
                  intro h
                  repeat (have h := ite_err_ok h)
                  (cases h) <;> exact ⟨rfl, rfl⟩
                | ok o2 =>
                  intro h
                  repeat (have h := ite_err_ok h)
                  (cases h) <;> exact ⟨rfl, rfl⟩
        | _ =>
          intro h
          repeat (have h := ite_err_ok h)
          (cases h) <;> exact ⟨rfl, rfl⟩
    | indirect mp =>
      dsimp only
      cases loadIndirectV2 m (.rawPtr .shared (.slice elem)) mp with
      | error e =>
        intro h
        repeat (have h := ite_err_ok h)
        (cases h) <;> exact ⟨rfl, rfl⟩
      | ok o' =>
        cases o' with
        | none =>
          intro h
          repeat (have h := ite_err_ok h)
          (cases h) <;> exact ⟨rfl, rfl⟩
        | some w =>
          cases w with
          | slicePtr p len =>
            dsimp only
            cases sliceElemAddrV2 m elem p len.toNat rest with
            | error e =>
              intro h
              repeat (have h := ite_err_ok h)
              (cases h) <;> exact ⟨rfl, rfl⟩
            | ok r =>
              cases r with
              | mk lt r2 =>
                cases r2 with
                | mk aid off =>
                  dsimp only
                  cases loadIndirectV2 m lt ⟨aid, off⟩ with
                  | error e =>
                    intro h
                    repeat (have h := ite_err_ok h)
                    (cases h) <;> exact ⟨rfl, rfl⟩
                  | ok o2 =>
                    intro h
                    repeat (have h := ite_err_ok h)
                    (cases h) <;> exact ⟨rfl, rfl⟩
          | _ =>
            intro h
            repeat (have h := ite_err_ok h)
            (cases h) <;> exact ⟨rfl, rfl⟩
  | _ =>
    intro h
    repeat (have h := ite_err_ok h)
    (cases h) <;> exact ⟨rfl, rfl⟩

/-- A successful read through a dereferenced projected place leaves the
locals and memory unchanged. -/
theorem readDerefProjectedV2_frame {l : List LocalSlot} {m : MemoryState}
    {isRef : Bool} {pt : MirTy} {slot : LocalSlot}
    {rest : List ProjectionElem} {t : MirTy} {o : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readDerefProjectedV2 l m isRef pt slot rest = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readDerefProjectedV2
  cases isUnsizedTy pt with
  | true => intro h; exact readDerefSliceV2_frame h
  | false =>
    cases layoutOfTyV2 pt with
    | none =>
      intro h
      repeat (have h := ite_err_ok h)
      (cases h) <;> exact ⟨rfl, rfl⟩
    | some ptLay =>
      dsimp only
      cases slot with
      | dead =>
        intro h
        repeat (have h := ite_err_ok h)
        (cases h) <;> exact ⟨rfl, rfl⟩
      | partialTuple fs =>
        intro h
        repeat (have h := ite_err_ok h)
        (cases h) <;> exact ⟨rfl, rfl⟩
      | immediate o' =>
        dsimp only
        cases o' with
        | none =>
          intro h
          repeat (have h := ite_err_ok h)
          (cases h) <;> exact ⟨rfl, rfl⟩
        | some w =>
          cases w with
          | ptr pv =>
            dsimp only
            cases projectMemoryLayoutV2 pt rest with
            | error e =>
              dsimp only
              cases pv.allocId with
              | none =>
                intro h
                repeat (have h := ite_err_ok h)
                (cases h) <;> exact ⟨rfl, rfl⟩
              | some aid =>
                dsimp only
                cases projectMemoryPlaceV2 m aid pv.offsetBytes.toNat pt []
                    rest with
                | error e' =>
                  intro h
                  repeat (have h := ite_err_ok h)
                  (cases h) <;> exact ⟨rfl, rfl⟩
                | ok r =>
                  cases r with
                  | mk lt off =>
                    dsimp only
                    cases layoutOfTyV2 lt with
                    | none =>
                      intro h
                      repeat (have h := ite_err_ok h)
                      (cases h) <;> exact ⟨rfl, rfl⟩
                    | some leafLay =>
                      cases findAllocation aid m.allocations with
                      | none =>
                        intro h
                        repeat (have h := ite_err_ok h)
                        (cases h) <;> exact ⟨rfl, rfl⟩
                      | some a =>
                        dsimp only
                        cases loadIndirectV2 m lt ⟨aid, off⟩ with
                        | error e2 =>
                          intro h
                          repeat (have h := ite_err_ok h)
                          have h := bool_match_ite_err_ok h
                          (cases h) <;> exact ⟨rfl, rfl⟩
                        | ok o2 =>
                          intro h
                          repeat (have h := ite_err_ok h)
                          have h := bool_match_ite_err_ok h
                          (cases h) <;> exact ⟨rfl, rfl⟩
            | ok r =>
              cases r with
              | mk lt subOff =>
                dsimp only
                cases layoutOfTyV2 lt with
                | none =>
                  intro h
                  repeat (have h := ite_err_ok h)
                  (cases h) <;> exact ⟨rfl, rfl⟩
                | some leafLay =>
                  dsimp only
                  cases pv.allocId with
                  | none =>
                    dsimp only
                    cases decodeValV2 profileV2TargetEndian lt [] with
                    | error e2 =>
                      intro h
                      repeat (have h := ite_err_ok h)
                      (cases h) <;> exact ⟨rfl, rfl⟩
                    | ok o2 =>
                      intro h
                      repeat (have h := ite_err_ok h)
                      (cases h) <;> exact ⟨rfl, rfl⟩
                  | some aid =>
                    dsimp only
                    cases findAllocation aid m.allocations with
                    | none =>
                      intro h
                      repeat (have h := ite_err_ok h)
                      (cases h) <;> exact ⟨rfl, rfl⟩
                    | some a =>
                      dsimp only
                      cases loadIndirectV2 m lt
                          ⟨aid, pv.offsetBytes.toNat + subOff⟩ with
                      | error e2 =>
                        intro h
                        repeat (have h := ite_err_ok h)
                        have h := bool_match_ite_err_ok h
                        (cases h) <;> exact ⟨rfl, rfl⟩
                      | ok o2 =>
                        intro h
                        repeat (have h := ite_err_ok h)
                        have h := bool_match_ite_err_ok h
                        (cases h) <;> exact ⟨rfl, rfl⟩
          | _ =>
            intro h
            repeat (have h := ite_err_ok h)
            (cases h) <;> exact ⟨rfl, rfl⟩
      | indirect mp =>
        dsimp only
        cases loadIndirectV2 m (.rawPtr .shared pt) mp with
        | error e =>
          intro h
          repeat (have h := ite_err_ok h)
          (cases h) <;> exact ⟨rfl, rfl⟩
        | ok o' =>
          cases o' with
          | none =>
            intro h
            repeat (have h := ite_err_ok h)
            (cases h) <;> exact ⟨rfl, rfl⟩
          | some w =>
            cases w with
            | ptr pv =>
              dsimp only
              cases projectMemoryLayoutV2 pt rest with
              | error e =>
                dsimp only
                cases pv.allocId with
                | none =>
                  intro h
                  repeat (have h := ite_err_ok h)
                  (cases h) <;> exact ⟨rfl, rfl⟩
                | some aid =>
                  dsimp only
                  cases projectMemoryPlaceV2 m aid pv.offsetBytes.toNat pt []
                      rest with
                  | error e' =>
                    intro h
                    repeat (have h := ite_err_ok h)
                    (cases h) <;> exact ⟨rfl, rfl⟩
                  | ok r =>
                    cases r with
                    | mk lt off =>
                      dsimp only
                      cases layoutOfTyV2 lt with
                      | none =>
                        intro h
                        repeat (have h := ite_err_ok h)
                        (cases h) <;> exact ⟨rfl, rfl⟩
                      | some leafLay =>
                        cases findAllocation aid m.allocations with
                        | none =>
                          intro h
                          repeat (have h := ite_err_ok h)
                          (cases h) <;> exact ⟨rfl, rfl⟩
                        | some a =>
                          dsimp only
                          cases loadIndirectV2 m lt ⟨aid, off⟩ with
                          | error e2 =>
                            intro h
                            repeat (have h := ite_err_ok h)
                            have h := bool_match_ite_err_ok h
                            (cases h) <;> exact ⟨rfl, rfl⟩
                          | ok o2 =>
                            intro h
                            repeat (have h := ite_err_ok h)
                            have h := bool_match_ite_err_ok h
                            (cases h) <;> exact ⟨rfl, rfl⟩
              | ok r =>
                cases r with
                | mk lt subOff =>
                  dsimp only
                  cases layoutOfTyV2 lt with
                  | none =>
                    intro h
                    repeat (have h := ite_err_ok h)
                    (cases h) <;> exact ⟨rfl, rfl⟩
                  | some leafLay =>
                    dsimp only
                    cases pv.allocId with
                    | none =>
                      dsimp only
                      cases decodeValV2 profileV2TargetEndian lt [] with
                      | error e2 =>
                        intro h
                        repeat (have h := ite_err_ok h)
                        (cases h) <;> exact ⟨rfl, rfl⟩
                      | ok o2 =>
                        intro h
                        repeat (have h := ite_err_ok h)
                        (cases h) <;> exact ⟨rfl, rfl⟩
                    | some aid =>
                      dsimp only
                      cases findAllocation aid m.allocations with
                      | none =>
                        intro h
                        repeat (have h := ite_err_ok h)
                        (cases h) <;> exact ⟨rfl, rfl⟩
                      | some a =>
                        dsimp only
                        cases loadIndirectV2 m lt
                            ⟨aid, pv.offsetBytes.toNat + subOff⟩ with
                        | error e2 =>
                          intro h
                          repeat (have h := ite_err_ok h)
                          have h := bool_match_ite_err_ok h
                          (cases h) <;> exact ⟨rfl, rfl⟩
                        | ok o2 =>
                          intro h
                          repeat (have h := ite_err_ok h)
                          have h := bool_match_ite_err_ok h
                          (cases h) <;> exact ⟨rfl, rfl⟩
            | _ =>
              intro h
              repeat (have h := ite_err_ok h)
              (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `[]` of an
`immediate` slot. -/
theorem readPlaceV2_copy_frame_nil_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {o' : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, []⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    cases isSupportedV2LocalTy bt with
    | false =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | true =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `[]` of an
`indirect` slot. -/
theorem readPlaceV2_copy_frame_nil_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, []⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    cases isSupportedV2LocalTy bt with
    | false =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | true =>
      repeat dsimp only
      cases loadIndirectV2 m bt mp with
      | error e =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | ok o2 =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `[]` of a
`partialTuple` slot. -/
theorem readPlaceV2_copy_frame_nil_pt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {fs : List (Option Val)}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : readPlaceV2 bl l m false ⟨k, []⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    cases isSupportedV2LocalTy bt with
    | false =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | true =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `[.deref]` of an
`immediate` slot. -/
theorem readPlaceV2_copy_frame_deref1_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {o' : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, [.deref]⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    cases bt with
    | ref mu pt =>
      repeat dsimp only
      cases isUnsizedTy pt with
      | true =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | false =>
        repeat dsimp only
        cases layoutOfTyV2 pt with
        | none =>
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩
        | some lay =>
          repeat dsimp only
          repeat dsimp only
          cases o' with
          | none =>
            intro h
            repeat
              first
                | have h := iteT_ok h
                | have h := iteF_ok h
                | have h := ite_err_ok h
            (cases h) <;> exact ⟨rfl, rfl⟩
          | some w =>
            repeat dsimp only
            cases w with
            | ptr pv =>
              repeat dsimp only
              repeat dsimp only
              cases pv.allocId with
              | none =>
                repeat dsimp only
                repeat dsimp only
                cases decodeValV2 profileV2TargetEndian pt [] with
                | error e =>
                  intro h
                  repeat
                    first
                      | have h := iteT_ok h
                      | have h := iteF_ok h
                      | have h := ite_err_ok h
                  (cases h) <;> exact ⟨rfl, rfl⟩
                | ok o3 =>
                  intro h
                  repeat
                    first
                      | have h := iteT_ok h
                      | have h := iteF_ok h
                      | have h := ite_err_ok h
                  (cases h) <;> exact ⟨rfl, rfl⟩
              | some aid =>
                repeat dsimp only
                repeat dsimp only
                cases loadIndirectV2 m pt ⟨aid, pv.offsetBytes.toNat⟩ with
                | error e =>
                  intro h
                  repeat
                    first
                      | have h := iteT_ok h
                      | have h := iteF_ok h
                      | have h := ite_err_ok h
                  (cases h) <;> exact ⟨rfl, rfl⟩
                | ok o3 =>
                  repeat dsimp only
                  cases o3 with
                  | none =>
                    repeat dsimp only
                    cases pt with
                    | ref mu2 pt2 =>
                      repeat dsimp only
                      cases mu2 <;> (intro h; (cases h) <;>
                        exact ⟨rfl, rfl⟩)
                    | _ =>
                      intro h
                      repeat
                        first
                          | have h := iteT_ok h
                          | have h := iteF_ok h
                          | have h := ite_err_ok h
                      (cases h) <;> exact ⟨rfl, rfl⟩
                  | some v3 =>
                    repeat dsimp only
                    cases pt with
                    | ref mu2 pt2 =>
                      repeat dsimp only
                      cases mu2 <;> (intro h
                                     repeat
                                       first
                                         | have h := iteT_ok h
                                         | have h := iteF_ok h
                                         | have h := ite_err_ok h
                                     (cases h) <;> exact ⟨rfl, rfl⟩)
                    | _ =>
                      intro h
                      repeat
                        first
                          | have h := iteT_ok h
                          | have h := iteF_ok h
                          | have h := ite_err_ok h
                      (cases h) <;> exact ⟨rfl, rfl⟩
            | _ =>
              intro h
              repeat
                first
                  | have h := iteT_ok h
                  | have h := iteF_ok h
                  | have h := ite_err_ok h
              (cases h) <;> exact ⟨rfl, rfl⟩
    | rawPtr mu pt =>
      repeat dsimp only
      cases isUnsizedTy pt with
      | true =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | false =>
        repeat dsimp only
        cases layoutOfTyV2 pt with
        | none =>
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩
        | some lay =>
          repeat dsimp only
          repeat dsimp only
          cases o' with
          | none =>
            intro h
            repeat
              first
                | have h := iteT_ok h
                | have h := iteF_ok h
                | have h := ite_err_ok h
            (cases h) <;> exact ⟨rfl, rfl⟩
          | some w =>
            repeat dsimp only
            cases w with
            | ptr pv =>
              repeat dsimp only
              repeat dsimp only
              cases pv.allocId with
              | none =>
                repeat dsimp only
                repeat dsimp only
                cases decodeValV2 profileV2TargetEndian pt [] with
                | error e =>
                  intro h
                  repeat
                    first
                      | have h := iteT_ok h
                      | have h := iteF_ok h
                      | have h := ite_err_ok h
                  (cases h) <;> exact ⟨rfl, rfl⟩
                | ok o3 =>
                  intro h
                  repeat
                    first
                      | have h := iteT_ok h
                      | have h := iteF_ok h
                      | have h := ite_err_ok h
                  (cases h) <;> exact ⟨rfl, rfl⟩
              | some aid =>
                repeat dsimp only
                repeat dsimp only
                cases loadIndirectV2 m pt ⟨aid, pv.offsetBytes.toNat⟩ with
                | error e =>
                  intro h
                  repeat
                    first
                      | have h := iteT_ok h
                      | have h := iteF_ok h
                      | have h := ite_err_ok h
                  (cases h) <;> exact ⟨rfl, rfl⟩
                | ok o3 =>
                  repeat dsimp only
                  cases o3 with
                  | none =>
                    repeat dsimp only
                    cases pt with
                    | ref mu2 pt2 =>
                      repeat dsimp only
                      cases mu2 <;> (intro h; (cases h) <;>
                        exact ⟨rfl, rfl⟩)
                    | _ =>
                      intro h
                      repeat
                        first
                          | have h := iteT_ok h
                          | have h := iteF_ok h
                          | have h := ite_err_ok h
                      (cases h) <;> exact ⟨rfl, rfl⟩
                  | some v3 =>
                    repeat dsimp only
                    cases pt with
                    | ref mu2 pt2 =>
                      repeat dsimp only
                      cases mu2 <;> (intro h
                                     repeat
                                       first
                                         | have h := iteT_ok h
                                         | have h := iteF_ok h
                                         | have h := ite_err_ok h
                                     (cases h) <;> exact ⟨rfl, rfl⟩)
                    | _ =>
                      intro h
                      repeat
                        first
                          | have h := iteT_ok h
                          | have h := iteF_ok h
                          | have h := ite_err_ok h
                      (cases h) <;> exact ⟨rfl, rfl⟩
            | _ =>
              intro h
              repeat
                first
                  | have h := iteT_ok h
                  | have h := iteF_ok h
                  | have h := ite_err_ok h
              (cases h) <;> exact ⟨rfl, rfl⟩
    | _ =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `[.deref]` of an
`indirect` slot. -/
theorem readPlaceV2_copy_frame_deref1_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, [.deref]⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    cases bt with
    | ref mu pt =>
      repeat dsimp only
      cases isUnsizedTy pt with
      | true =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | false =>
        repeat dsimp only
        cases layoutOfTyV2 pt with
        | none =>
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩
        | some lay =>
          repeat dsimp only
          repeat dsimp only
          cases loadIndirectV2 m (MirTy.ref mu pt) mp with
          | error e =>
            intro h
            repeat
              first
                | have h := iteT_ok h
                | have h := iteF_ok h
                | have h := ite_err_ok h
            (cases h) <;> exact ⟨rfl, rfl⟩
          | ok o2 =>
            repeat dsimp only
            cases o2 with
            | none =>
              intro h
              repeat
                first
                  | have h := iteT_ok h
                  | have h := iteF_ok h
                  | have h := ite_err_ok h
              (cases h) <;> exact ⟨rfl, rfl⟩
            | some w =>
              repeat dsimp only
              cases w with
              | ptr pv =>
                repeat dsimp only
                repeat dsimp only
                cases pv.allocId with
                | none =>
                  repeat dsimp only
                  repeat dsimp only
                  cases decodeValV2 profileV2TargetEndian pt [] with
                  | error e =>
                    intro h
                    repeat
                      first
                        | have h := iteT_ok h
                        | have h := iteF_ok h
                        | have h := ite_err_ok h
                    (cases h) <;> exact ⟨rfl, rfl⟩
                  | ok o3 =>
                    intro h
                    repeat
                      first
                        | have h := iteT_ok h
                        | have h := iteF_ok h
                        | have h := ite_err_ok h
                    (cases h) <;> exact ⟨rfl, rfl⟩
                | some aid =>
                  repeat dsimp only
                  repeat dsimp only
                  cases loadIndirectV2 m pt ⟨aid, pv.offsetBytes.toNat⟩ with
                  | error e =>
                    intro h
                    repeat
                      first
                        | have h := iteT_ok h
                        | have h := iteF_ok h
                        | have h := ite_err_ok h
                    (cases h) <;> exact ⟨rfl, rfl⟩
                  | ok o3 =>
                    repeat dsimp only
                    cases o3 with
                    | none =>
                      repeat dsimp only
                      cases pt with
                      | ref mu2 pt2 =>
                        repeat dsimp only
                        cases mu2 <;> (intro h; (cases h) <;>
                          exact ⟨rfl, rfl⟩)
                      | _ =>
                        intro h
                        repeat
                          first
                            | have h := iteT_ok h
                            | have h := iteF_ok h
                            | have h := ite_err_ok h
                        (cases h) <;> exact ⟨rfl, rfl⟩
                    | some v3 =>
                      repeat dsimp only
                      cases pt with
                      | ref mu2 pt2 =>
                        repeat dsimp only
                        cases mu2 <;> (intro h
                                       repeat
                                         first
                                           | have h := iteT_ok h
                                           | have h := iteF_ok h
                                           | have h := ite_err_ok h
                                       (cases h) <;> exact ⟨rfl, rfl⟩)
                      | _ =>
                        intro h
                        repeat
                          first
                            | have h := iteT_ok h
                            | have h := iteF_ok h
                            | have h := ite_err_ok h
                        (cases h) <;> exact ⟨rfl, rfl⟩
              | _ =>
                intro h
                repeat
                  first
                    | have h := iteT_ok h
                    | have h := iteF_ok h
                    | have h := ite_err_ok h
                (cases h) <;> exact ⟨rfl, rfl⟩
    | rawPtr mu pt =>
      repeat dsimp only
      cases isUnsizedTy pt with
      | true =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | false =>
        repeat dsimp only
        cases layoutOfTyV2 pt with
        | none =>
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩
        | some lay =>
          repeat dsimp only
          repeat dsimp only
          cases loadIndirectV2 m (MirTy.rawPtr mu pt) mp with
          | error e =>
            intro h
            repeat
              first
                | have h := iteT_ok h
                | have h := iteF_ok h
                | have h := ite_err_ok h
            (cases h) <;> exact ⟨rfl, rfl⟩
          | ok o2 =>
            repeat dsimp only
            cases o2 with
            | none =>
              intro h
              repeat
                first
                  | have h := iteT_ok h
                  | have h := iteF_ok h
                  | have h := ite_err_ok h
              (cases h) <;> exact ⟨rfl, rfl⟩
            | some w =>
              repeat dsimp only
              cases w with
              | ptr pv =>
                repeat dsimp only
                repeat dsimp only
                cases pv.allocId with
                | none =>
                  repeat dsimp only
                  repeat dsimp only
                  cases decodeValV2 profileV2TargetEndian pt [] with
                  | error e =>
                    intro h
                    repeat
                      first
                        | have h := iteT_ok h
                        | have h := iteF_ok h
                        | have h := ite_err_ok h
                    (cases h) <;> exact ⟨rfl, rfl⟩
                  | ok o3 =>
                    intro h
                    repeat
                      first
                        | have h := iteT_ok h
                        | have h := iteF_ok h
                        | have h := ite_err_ok h
                    (cases h) <;> exact ⟨rfl, rfl⟩
                | some aid =>
                  repeat dsimp only
                  repeat dsimp only
                  cases loadIndirectV2 m pt ⟨aid, pv.offsetBytes.toNat⟩ with
                  | error e =>
                    intro h
                    repeat
                      first
                        | have h := iteT_ok h
                        | have h := iteF_ok h
                        | have h := ite_err_ok h
                    (cases h) <;> exact ⟨rfl, rfl⟩
                  | ok o3 =>
                    repeat dsimp only
                    cases o3 with
                    | none =>
                      repeat dsimp only
                      cases pt with
                      | ref mu2 pt2 =>
                        repeat dsimp only
                        cases mu2 <;> (intro h; (cases h) <;>
                          exact ⟨rfl, rfl⟩)
                      | _ =>
                        intro h
                        repeat
                          first
                            | have h := iteT_ok h
                            | have h := iteF_ok h
                            | have h := ite_err_ok h
                        (cases h) <;> exact ⟨rfl, rfl⟩
                    | some v3 =>
                      repeat dsimp only
                      cases pt with
                      | ref mu2 pt2 =>
                        repeat dsimp only
                        cases mu2 <;> (intro h
                                       repeat
                                         first
                                           | have h := iteT_ok h
                                           | have h := iteF_ok h
                                           | have h := ite_err_ok h
                                       (cases h) <;> exact ⟨rfl, rfl⟩)
                      | _ =>
                        intro h
                        repeat
                          first
                            | have h := iteT_ok h
                            | have h := iteF_ok h
                            | have h := ite_err_ok h
                        (cases h) <;> exact ⟨rfl, rfl⟩
              | _ =>
                intro h
                repeat
                  first
                    | have h := iteT_ok h
                    | have h := iteF_ok h
                    | have h := ite_err_ok h
                (cases h) <;> exact ⟨rfl, rfl⟩
    | _ =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `[.deref]` of a
`partialTuple` slot. -/
theorem readPlaceV2_copy_frame_deref1_pt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {fs : List (Option Val)}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : readPlaceV2 bl l m false ⟨k, [.deref]⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    cases bt with
    | ref mu pt =>
      repeat dsimp only
      cases isUnsizedTy pt with
      | true =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | false =>
        repeat dsimp only
        cases layoutOfTyV2 pt with
        | none =>
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩
        | some lay =>
          repeat dsimp only
          repeat dsimp only
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩
    | rawPtr mu pt =>
      repeat dsimp only
      cases isUnsizedTy pt with
      | true =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | false =>
        repeat dsimp only
        cases layoutOfTyV2 pt with
        | none =>
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩
        | some lay =>
          repeat dsimp only
          repeat dsimp only
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩
    | _ =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `.deref :: p2 :: rest2` of an
`immediate` slot. -/
theorem readPlaceV2_copy_frame_derefN_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {p2 : ProjectionElem} {rest2 : List ProjectionElem} {o' : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, .deref :: p2 :: rest2⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    cases resolveIndexProjsV2 bl l m (p2 :: rest2) with
    | error e =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | ok rs =>
      repeat dsimp only
      cases bt with
      | ref mu pt =>
        repeat dsimp only
        intro h
        exact readDerefProjectedV2_frame (iteT_ok (iteF_ok h))
      | rawPtr mu pt =>
        repeat dsimp only
        intro h
        exact readDerefProjectedV2_frame (iteT_ok (iteF_ok h))
      | _ =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `.deref :: p2 :: rest2` of an
`indirect` slot. -/
theorem readPlaceV2_copy_frame_derefN_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {p2 : ProjectionElem} {rest2 : List ProjectionElem} {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, .deref :: p2 :: rest2⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    cases resolveIndexProjsV2 bl l m (p2 :: rest2) with
    | error e =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | ok rs =>
      repeat dsimp only
      cases bt with
      | ref mu pt =>
        repeat dsimp only
        intro h
        exact readDerefProjectedV2_frame (iteT_ok (iteF_ok h))
      | rawPtr mu pt =>
        repeat dsimp only
        intro h
        exact readDerefProjectedV2_frame (iteT_ok (iteF_ok h))
      | _ =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `.deref :: p2 :: rest2` of a
`partialTuple` slot. -/
theorem readPlaceV2_copy_frame_derefN_pt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {p2 : ProjectionElem} {rest2 : List ProjectionElem} {fs : List (Option Val)}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : readPlaceV2 bl l m false ⟨k, .deref :: p2 :: rest2⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    cases resolveIndexProjsV2 bl l m (p2 :: rest2) with
    | error e =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | ok rs =>
      repeat dsimp only
      cases bt with
      | ref mu pt =>
        repeat dsimp only
        intro h
        exact readDerefProjectedV2_frame (iteT_ok (iteF_ok h))
      | rawPtr mu pt =>
        repeat dsimp only
        intro h
        exact readDerefProjectedV2_frame (iteT_ok (iteF_ok h))
      | _ =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `.field idx fTy :: rest` of an
`immediate` slot. -/
theorem readPlaceV2_copy_frame_field_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {idx : Nat} {fTy : MirTy} {rest : List ProjectionElem} {o' : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, .field idx fTy :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    repeat dsimp only
    cases resolveIndexProjsV2 bl l m (.field idx fTy :: rest) with
    | error e =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | ok ps =>
      repeat dsimp only
      repeat dsimp only
      cases o' with
      | none =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | some v0 =>
        repeat dsimp only
        repeat dsimp only
        cases projectValFieldV2 bt v0 ps with
        | error e =>
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩
        | ok r =>
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `.field idx fTy :: rest` of an
`indirect` slot. -/
theorem readPlaceV2_copy_frame_field_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {idx : Nat} {fTy : MirTy} {rest : List ProjectionElem} {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, .field idx fTy :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    repeat dsimp only
    cases resolveIndexProjsV2 bl l m (.field idx fTy :: rest) with
    | error e =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | ok ps =>
      repeat dsimp only
      repeat dsimp only
      cases projectMemoryPlaceV2 m mp.allocId mp.offset bt [] ps with
      | error e =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | ok r =>
        repeat dsimp only
        cases r with
        | mk lt so =>
          repeat dsimp only
          repeat dsimp only
          cases loadIndirectV2 m lt ⟨mp.allocId, so⟩ with
          | error e =>
            intro h
            repeat
              first
                | have h := iteT_ok h
                | have h := iteF_ok h
                | have h := ite_err_ok h
            (cases h) <;> exact ⟨rfl, rfl⟩
          | ok o2 =>
            intro h
            repeat
              first
                | have h := iteT_ok h
                | have h := iteF_ok h
                | have h := ite_err_ok h
            (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `.field idx fTy :: rest` of a
`partialTuple` slot. -/
theorem readPlaceV2_copy_frame_field_pt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {idx : Nat} {fTy : MirTy} {rest : List ProjectionElem}
    {fs : List (Option Val)}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : readPlaceV2 bl l m false ⟨k, .field idx fTy :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    repeat dsimp only
    cases resolveIndexProjsV2 bl l m (.field idx fTy :: rest) with
    | error e =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | ok ps =>
      repeat dsimp only
      repeat dsimp only
      cases rest with
      | cons a b =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | nil =>
        repeat dsimp only
        repeat dsimp only
        cases bt with
        | tuple ts =>
          repeat dsimp only
          repeat dsimp only
          cases Trusted.MirSemantics.getElem? ts idx with
          | none =>
            intro h
            repeat
              first
                | have h := iteT_ok h
                | have h := iteF_ok h
                | have h := ite_err_ok h
            (cases h) <;> exact ⟨rfl, rfl⟩
          | some et =>
            repeat dsimp only
            cases Trusted.MirSemantics.getElem? fs idx with
            | none =>
              intro h
              repeat
                first
                  | have h := iteT_ok h
                  | have h := iteF_ok h
                  | have h := ite_err_ok h
              (cases h) <;> exact ⟨rfl, rfl⟩
            | some oe =>
              repeat dsimp only
              cases oe with
              | none =>
                intro h
                repeat
                  first
                    | have h := iteT_ok h
                    | have h := iteF_ok h
                    | have h := ite_err_ok h
                (cases h) <;> exact ⟨rfl, rfl⟩
              | some ev =>
                intro h
                repeat
                  first
                    | have h := iteT_ok h
                    | have h := iteF_ok h
                    | have h := ite_err_ok h
                (cases h) <;> exact ⟨rfl, rfl⟩
        | _ =>
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection
`.constantIndex a b c :: rest` of an
`immediate` slot. -/
theorem readPlaceV2_copy_frame_constantIndex_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {a b : Nat} {c : Bool} {rest : List ProjectionElem} {o' : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, .constantIndex a b c :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    repeat dsimp only
    cases resolveIndexProjsV2 bl l m ((.constantIndex a b c) :: rest) with
    | error e =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | ok ps =>
      repeat dsimp only
      repeat dsimp only
      cases o' with
      | none =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | some v0 =>
        repeat dsimp only
        repeat dsimp only
        cases projectValFieldV2 bt v0 ps with
        | error e =>
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩
        | ok r =>
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection
`.constantIndex a b c :: rest` of an
`indirect` slot. -/
theorem readPlaceV2_copy_frame_constantIndex_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {a b : Nat} {c : Bool} {rest : List ProjectionElem} {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, .constantIndex a b c :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    repeat dsimp only
    cases resolveIndexProjsV2 bl l m ((.constantIndex a b c) :: rest) with
    | error e =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | ok ps =>
      repeat dsimp only
      repeat dsimp only
      cases projectMemoryPlaceV2 m mp.allocId mp.offset bt [] ps with
      | error e =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | ok r =>
        repeat dsimp only
        cases r with
        | mk lt so =>
          repeat dsimp only
          repeat dsimp only
          cases loadIndirectV2 m lt ⟨mp.allocId, so⟩ with
          | error e =>
            intro h
            repeat
              first
                | have h := iteT_ok h
                | have h := iteF_ok h
                | have h := ite_err_ok h
            (cases h) <;> exact ⟨rfl, rfl⟩
          | ok o2 =>
            intro h
            repeat
              first
                | have h := iteT_ok h
                | have h := iteF_ok h
                | have h := ite_err_ok h
            (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection
`.constantIndex a b c :: rest` of a
`partialTuple` slot. -/
theorem readPlaceV2_copy_frame_constantIndex_pt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {a b : Nat} {c : Bool} {rest : List ProjectionElem} {fs : List (Option Val)}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : readPlaceV2 bl l m false ⟨k, .constantIndex a b c :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    repeat dsimp only
    cases resolveIndexProjsV2 bl l m ((.constantIndex a b c) :: rest) with
    | error e =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | ok ps =>
      repeat dsimp only
      repeat dsimp only
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `.downcast d :: rest` of an
`immediate` slot. -/
theorem readPlaceV2_copy_frame_downcast_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {d : Nat} {rest : List ProjectionElem} {o' : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, .downcast d :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    repeat dsimp only
    cases resolveIndexProjsV2 bl l m ((.downcast d) :: rest) with
    | error e =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | ok ps =>
      repeat dsimp only
      repeat dsimp only
      cases o' with
      | none =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | some v0 =>
        repeat dsimp only
        repeat dsimp only
        cases projectValFieldV2 bt v0 ps with
        | error e =>
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩
        | ok r =>
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `.downcast d :: rest` of an
`indirect` slot. -/
theorem readPlaceV2_copy_frame_downcast_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {d : Nat} {rest : List ProjectionElem} {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, .downcast d :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    repeat dsimp only
    cases resolveIndexProjsV2 bl l m ((.downcast d) :: rest) with
    | error e =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | ok ps =>
      repeat dsimp only
      repeat dsimp only
      cases projectMemoryPlaceV2 m mp.allocId mp.offset bt [] ps with
      | error e =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | ok r =>
        repeat dsimp only
        cases r with
        | mk lt so =>
          repeat dsimp only
          repeat dsimp only
          cases loadIndirectV2 m lt ⟨mp.allocId, so⟩ with
          | error e =>
            intro h
            repeat
              first
                | have h := iteT_ok h
                | have h := iteF_ok h
                | have h := ite_err_ok h
            (cases h) <;> exact ⟨rfl, rfl⟩
          | ok o2 =>
            intro h
            repeat
              first
                | have h := iteT_ok h
                | have h := iteF_ok h
                | have h := ite_err_ok h
            (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `.downcast d :: rest` of a
`partialTuple` slot. -/
theorem readPlaceV2_copy_frame_downcast_pt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {d : Nat} {rest : List ProjectionElem} {fs : List (Option Val)}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : readPlaceV2 bl l m false ⟨k, .downcast d :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    repeat dsimp only
    cases resolveIndexProjsV2 bl l m ((.downcast d) :: rest) with
    | error e =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | ok ps =>
      repeat dsimp only
      repeat dsimp only
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `.index d :: rest` of an
`immediate` slot. -/
theorem readPlaceV2_copy_frame_index_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {d : LocalId} {rest : List ProjectionElem} {o' : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, .index d :: rest⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    repeat dsimp only
    cases resolveIndexProjsV2 bl l m ((.index d) :: rest) with
    | error e =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | ok ps =>
      repeat dsimp only
      repeat dsimp only
      cases o' with
      | none =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | some v0 =>
        repeat dsimp only
        repeat dsimp only
        cases projectValFieldV2 bt v0 ps with
        | error e =>
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩
        | ok r =>
          intro h
          repeat
            first
              | have h := iteT_ok h
              | have h := iteF_ok h
              | have h := ite_err_ok h
          (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `.index d :: rest` of an
`indirect` slot. -/
theorem readPlaceV2_copy_frame_index_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {d : LocalId} {rest : List ProjectionElem} {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, .index d :: rest⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    repeat dsimp only
    cases resolveIndexProjsV2 bl l m ((.index d) :: rest) with
    | error e =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | ok ps =>
      repeat dsimp only
      repeat dsimp only
      cases projectMemoryPlaceV2 m mp.allocId mp.offset bt [] ps with
      | error e =>
        intro h
        repeat
          first
            | have h := iteT_ok h
            | have h := iteF_ok h
            | have h := ite_err_ok h
        (cases h) <;> exact ⟨rfl, rfl⟩
      | ok r =>
        repeat dsimp only
        cases r with
        | mk lt so =>
          repeat dsimp only
          repeat dsimp only
          cases loadIndirectV2 m lt ⟨mp.allocId, so⟩ with
          | error e =>
            intro h
            repeat
              first
                | have h := iteT_ok h
                | have h := iteF_ok h
                | have h := ite_err_ok h
            (cases h) <;> exact ⟨rfl, rfl⟩
          | ok o2 =>
            intro h
            repeat
              first
                | have h := iteT_ok h
                | have h := iteF_ok h
                | have h := ite_err_ok h
            (cases h) <;> exact ⟨rfl, rfl⟩

/-- `readPlaceV2_copy_frame` for the projection `.index d :: rest` of a
`partialTuple` slot. -/
theorem readPlaceV2_copy_frame_index_pt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {d : LocalId} {rest : List ProjectionElem} {fs : List (Option Val)}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : readPlaceV2 bl l m false ⟨k, .index d :: rest⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    intro h
    repeat
      first
        | have h := iteT_ok h
        | have h := iteF_ok h
        | have h := ite_err_ok h
    (cases h) <;> exact ⟨rfl, rfl⟩
  | some bt =>
    repeat dsimp only
    repeat dsimp only
    cases resolveIndexProjsV2 bl l m ((.index d) :: rest) with
    | error e =>
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩
    | ok ps =>
      repeat dsimp only
      repeat dsimp only
      intro h
      repeat
        first
          | have h := iteT_ok h
          | have h := iteF_ok h
          | have h := ite_err_ok h
      (cases h) <;> exact ⟨rfl, rfl⟩

/-- A successful non-moving read of any place leaves the locals and memory
unchanged. -/
theorem readPlaceV2_copy_frame {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {place : Place} {t : MirTy} {o : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readPlaceV2 bl l m false place = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  cases place with
  | mk k projs =>
    cases hS : Trusted.MirSemantics.getElem? l k with
    | none =>
      revert h
      unfold readPlaceV2
      repeat dsimp only
      rw [hS]
      cases Trusted.MirSemantics.getElem? bl k <;> (intro h; cases h)
    | some slot =>
      cases slot with
      | dead =>
        revert h
        unfold readPlaceV2
        repeat dsimp only
        rw [hS]
        cases Trusted.MirSemantics.getElem? bl k <;> (intro h; cases h)
      | immediate o' =>
        cases projs with
        | nil =>
          exact readPlaceV2_copy_frame_nil_imm hS h
        | cons p rest =>
          cases p with
          | deref =>
            cases rest with
            | nil =>
              exact readPlaceV2_copy_frame_deref1_imm hS h
            | cons p2 rest2 =>
              exact readPlaceV2_copy_frame_derefN_imm hS h
          | field idx fTy =>
            exact readPlaceV2_copy_frame_field_imm hS h
          | constantIndex a b c =>
            exact readPlaceV2_copy_frame_constantIndex_imm hS h
          | downcast d =>
            exact readPlaceV2_copy_frame_downcast_imm hS h
          | index d =>
            exact readPlaceV2_copy_frame_index_imm hS h
          | unsupported =>
            revert h
            unfold readPlaceV2
            repeat dsimp only
            rw [hS]
            cases Trusted.MirSemantics.getElem? bl k <;> (intro h; cases h)
      | indirect mp =>
        cases projs with
        | nil =>
          exact readPlaceV2_copy_frame_nil_ind hS h
        | cons p rest =>
          cases p with
          | deref =>
            cases rest with
            | nil =>
              exact readPlaceV2_copy_frame_deref1_ind hS h
            | cons p2 rest2 =>
              exact readPlaceV2_copy_frame_derefN_ind hS h
          | field idx fTy =>
            exact readPlaceV2_copy_frame_field_ind hS h
          | constantIndex a b c =>
            exact readPlaceV2_copy_frame_constantIndex_ind hS h
          | downcast d =>
            exact readPlaceV2_copy_frame_downcast_ind hS h
          | index d =>
            exact readPlaceV2_copy_frame_index_ind hS h
          | unsupported =>
            revert h
            unfold readPlaceV2
            repeat dsimp only
            rw [hS]
            cases Trusted.MirSemantics.getElem? bl k <;> (intro h; cases h)
      | partialTuple fs =>
        cases projs with
        | nil =>
          exact readPlaceV2_copy_frame_nil_pt hS h
        | cons p rest =>
          cases p with
          | deref =>
            cases rest with
            | nil =>
              exact readPlaceV2_copy_frame_deref1_pt hS h
            | cons p2 rest2 =>
              exact readPlaceV2_copy_frame_derefN_pt hS h
          | field idx fTy =>
            exact readPlaceV2_copy_frame_field_pt hS h
          | constantIndex a b c =>
            exact readPlaceV2_copy_frame_constantIndex_pt hS h
          | downcast d =>
            exact readPlaceV2_copy_frame_downcast_pt hS h
          | index d =>
            exact readPlaceV2_copy_frame_index_pt hS h
          | unsupported =>
            revert h
            unfold readPlaceV2
            repeat dsimp only
            rw [hS]
            cases Trusted.MirSemantics.getElem? bl k <;> (intro h; cases h)

/-! ## Discriminants -/


/-- The discriminant of a fieldless enum value leaves the locals and memory
unchanged. -/
theorem evalDiscriminantOfVal_frame {ety : EnumTy} {o : Option Val}
    {l : List LocalSlot} {m : MemoryState} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (h : evalDiscriminantOfVal ety o l m = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold evalDiscriminantOfVal
  cases ety.tagRepr with
  | zeroSized =>
    cases o with
    | none =>
      cases Trusted.MirSemantics.getElem? ety.discriminants 0 with
      | none =>
        intro h
        repeat (have h := ite_err_ok h)
        cases h
      | some d =>
        intro h
        repeat (have h := ite_err_ok h)
        cases h
        exact ⟨rfl, rfl⟩
    | some w =>
      cases w with
      | enumVal e' n =>
        cases Trusted.MirSemantics.getElem? ety.discriminants 0 with
        | none =>
          intro h
          have h := ite_err_ok h
          cases ite_ok_cases h with
          | inl h => cases h
          | inr h => cases h
        | some d =>
          intro h
          have h := ite_err_ok h
          cases ite_ok_cases h with
          | inl h => cases h; exact ⟨rfl, rfl⟩
          | inr h => cases h
      | _ =>
        intro h
        repeat (have h := ite_err_ok h)
        cases h
  | scalar a b =>
    cases o with
    | none =>
      intro h
      repeat (have h := ite_err_ok h)
      cases h
    | some w =>
      cases w with
      | enumVal e' n =>
        dsimp only
        cases Trusted.MirSemantics.getElem? ety.discriminants n with
        | none =>
          intro h
          have h := ite_err_ok h
          cases ite_ok_cases h with
          | inl h => cases h
          | inr h => cases h
        | some d =>
          intro h
          have h := ite_err_ok h
          cases ite_ok_cases h with
          | inl h => cases h; exact ⟨rfl, rfl⟩
          | inr h => cases h
      | _ =>
        intro h
        repeat (have h := ite_err_ok h)
        cases h

/-- The discriminant of an `Ordering` value leaves the locals and memory
unchanged. -/
theorem evalOrderingDiscriminantOfVal_frame {o : Option Val}
    {l : List LocalSlot} {m : MemoryState} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (h : evalOrderingDiscriminantOfVal o l m = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold evalOrderingDiscriminantOfVal
  cases o with
  | none => intro h; cases h
  | some w =>
    cases w with
    | ordering ord => intro h; cases h; exact ⟨rfl, rfl⟩
    | _ => intro h; cases h

/-- The discriminant of a payload enum value: the declared discriminant of
the held variant, with the locals and memory unchanged. -/
theorem evalAdtDiscriminantOfVal_inv {lay : AdtEnumLayout} {ty : MirTy}
    {o : Option Val} {l : List LocalSlot} {m : MemoryState} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalAdtDiscriminantOfVal lay ty o l m = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m ∧ ∃ i p d, o = some (.adtVal i p) ∧
      Trusted.MirSemantics.getElem? lay.discriminants i = some d ∧
      v = .scalar ⟨lay.discrWidth, lay.discrSigned,
        truncateBits lay.discrWidth (BitVec.ofNat 128 d)⟩ := by
  revert h
  unfold evalAdtDiscriminantOfVal
  intro h
  have h := ite_err_ok h
  revert h
  cases o with
  | none => intro h; cases h
  | some w =>
    cases w with
    | adtVal i p =>
      dsimp only
      cases hD : Trusted.MirSemantics.getElem? lay.discriminants i with
      | none => intro h; cases h
      | some d => intro h; cases h; exact ⟨rfl, rfl, i, p, d, rfl, hD, rfl⟩
    | _ => intro h; cases h

/-- The discriminant of a payload enum value leaves the locals and memory
unchanged. -/
theorem evalAdtDiscriminantOfVal_frame {lay : AdtEnumLayout} {ty : MirTy}
    {o : Option Val} {l : List LocalSlot} {m : MemoryState} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalAdtDiscriminantOfVal lay ty o l m = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m :=
  let ⟨hl, hm, _⟩ := evalAdtDiscriminantOfVal_inv h
  ⟨hl, hm⟩

/-- The discriminant of an `Option<T>` value leaves the locals and memory
unchanged. -/
theorem evalOptionDiscriminantOfVal_frame {o : Option Val}
    {l : List LocalSlot} {m : MemoryState} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalOptionDiscriminantOfVal o l m = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold evalOptionDiscriminantOfVal
  cases o with
  | none => intro h; cases h
  | some w =>
    cases w with
    | optionVal ov => cases ov <;> (intro h; cases h; exact ⟨rfl, rfl⟩)
    | _ => intro h; cases h

/-- `discriminant _k` of an unprojected immediate local leaves the locals
and memory unchanged. -/
theorem evalRvalueV2_discriminant_imm {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {k : LocalId} {o : Option Val} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o))
    (h : evalRvalueV2 bl l m ty (.discriminant ⟨k, []⟩) = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold evalRvalueV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some st =>
    cases st with
    | enum ety =>
      intro h
      exact evalDiscriminantOfVal_frame (ite_err_ok (iteF_ok h))
    | ordering =>
      intro h
      exact evalOrderingDiscriminantOfVal_frame (ite_err_ok (iteF_ok h))
    | option inner =>
      intro h
      exact evalOptionDiscriminantOfVal_frame (ite_err_ok (iteF_ok h))
    | adtEnum lay vs =>
      intro h
      exact evalAdtDiscriminantOfVal_frame (iteF_ok h)
    | recAdt id d =>
      cases d with
      | adtEnum lay vs =>
        intro h
        exact evalAdtDiscriminantOfVal_frame (iteF_ok h)
      | _ => intro h; cases h
    | _ => intro h; cases h

/-- `discriminant _k` of an immediate payload enum local holding variant `i`:
the declared discriminant of variant `i`, with the locals and memory
unchanged. -/
theorem evalRvalueV2_discriminant_imm_adt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {k : LocalId}
    {lay : AdtEnumLayout} {vs : List MirTy} {i : Nat} {p : Val} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.adtEnum lay vs))
    (hSlot : Trusted.MirSemantics.getElem? l k =
      some (.immediate (some (.adtVal i p))))
    (h : evalRvalueV2 bl l m ty (.discriminant ⟨k, []⟩) = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m ∧ ∃ d,
      Trusted.MirSemantics.getElem? lay.discriminants i = some d ∧
      v = .scalar ⟨lay.discrWidth, lay.discrSigned,
        truncateBits lay.discrWidth (BitVec.ofNat 128 d)⟩ := by
  revert h
  unfold evalRvalueV2
  dsimp only
  rw [hSlot, hTy]
  intro h
  let ⟨hl, hm, i', p', d, ho, hd, hv⟩ :=
      evalAdtDiscriminantOfVal_inv (iteF_ok h)
  injection ho with ho
  injection ho with hi _
  subst hi
  exact ⟨hl, hm, d, hd, hv⟩

/-- `discriminant _k` of an unprojected in-memory local leaves the locals
and memory unchanged. -/
theorem evalRvalueV2_discriminant_indirect {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {k : LocalId}
    {mp : MemPlace} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : evalRvalueV2 bl l m ty (.discriminant ⟨k, []⟩) = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold evalRvalueV2
  dsimp only
  rw [hSlot]
  cases Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some st =>
    dsimp only
    cases loadIndirectV2 m st mp with
    | error e =>
      cases st with
      | recAdt id d =>
        cases d <;> (intro h; have h := iteF_ok h
                     (repeat (have h := ite_err_ok h))
                     cases h)
      | _ =>
        intro h
        have h := iteF_ok h
        repeat (have h := ite_err_ok h)
        cases h
    | ok o =>
      cases st with
      | enum ety =>
        intro h
        exact evalDiscriminantOfVal_frame (ite_err_ok (iteF_ok h))
      | ordering =>
        intro h
        exact evalOrderingDiscriminantOfVal_frame (ite_err_ok (iteF_ok h))
      | option inner =>
        intro h
        exact evalOptionDiscriminantOfVal_frame (ite_err_ok (iteF_ok h))
      | adtEnum lay vs =>
        intro h
        exact evalAdtDiscriminantOfVal_frame (iteF_ok h)
      | recAdt id d =>
        cases d with
        | adtEnum lay vs =>
          intro h
          exact evalAdtDiscriminantOfVal_frame (iteF_ok h)
        | _ => intro h; cases h
      | _ => intro h; cases h

/-- `discriminant place` of a projected place, such as `(*_2).f3`, leaves
the locals and memory unchanged. -/
theorem evalRvalueV2_discriminant_proj {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {place : Place}
    {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hNe : place.projection.isEmpty = false)
    (h : evalRvalueV2 bl l m ty (.discriminant place) = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold evalRvalueV2
  dsimp only
  rw [hNe]
  cases hR : readPlaceV2 bl l m false place with
  | error e => intro h; have h := iteT_ok h; cases h
  | ok r =>
    cases r with
    | mk st r2 =>
      cases r2 with
      | mk o r3 =>
        cases r3 with
        | mk la ma =>
          let ⟨hla, hma⟩ := readPlaceV2_copy_frame hR
          subst hla hma
          cases st with
          | enum ety =>
            intro h
            exact evalDiscriminantOfVal_frame (ite_err_ok (iteT_ok h))
          | ordering =>
            intro h
            exact evalOrderingDiscriminantOfVal_frame
              (ite_err_ok (iteT_ok h))
          | option inner =>
            intro h
            exact evalOptionDiscriminantOfVal_frame (ite_err_ok (iteT_ok h))
          | adtEnum lay vs =>
            intro h
            exact evalAdtDiscriminantOfVal_frame (iteT_ok h)
          | recAdt id d =>
            cases d with
            | adtEnum lay vs =>
              intro h
              exact evalAdtDiscriminantOfVal_frame (iteT_ok h)
            | _ => intro h; cases h
          | _ => intro h; cases h

/-! ## Projected Copies -/

/-- `use (copy place)` of any place, such as `*_k`, `(*_k).f3.as1.f0`, or
`(_k as 1).f0`: nothing changed. -/
theorem evalRvalueV2_use_copy_frame {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {place : Place} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalRvalueV2 bl l m ty (.use (.copy place)) = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m :=
  let ⟨_, hO⟩ := evalRvalueV2_use_inv h
  readPlaceV2_copy_frame hO

/-! ## Enum Aggregates -/

/-- A payload enum aggregate evaluates its fields as arguments and holds
their values as the `.tuple` of variant `vi`. -/
theorem evalRvalueV2_aggregateAdtEnum_inv {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty enumTy : MirTy}
    {vi : Nat} {fields : List Operand} {vs : List MirTy}
    {lay : LayoutData} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hV : adtVariantsV2 enumTy = some vs)
    (hL : layoutOfTyV2 enumTy = some lay)
    (h : evalRvalueV2 bl l m ty (.aggregateAdtEnum enumTy vi fields) =
      .ok (v, l1, m1)) :
    ∃ ta, evalArgOperandsV2 bl l m fields = .ok (ta, l1, m1) ∧
      v = .adtVal vi (.tuple (argValues ta)) := by
  revert h
  unfold evalRvalueV2
  dsimp only
  rw [hV, hL]
  dsimp only
  cases Trusted.MirSemantics.getElem? vs vi with
  | none => intro h; cases h
  | some vt =>
    cases vt with
    | struct_ sl fieldTys =>
      dsimp only
      intro h
      have h2 := ite_err_ok h
      revert h2
      cases hA : evalArgOperandsV2 bl l m fields with
      | error e => intro h2; cases h2
      | ok r =>
        cases r with
        | mk ta r2 =>
          cases r2 with
          | mk la ma =>
            dsimp only
            intro h2
            have h3 := ite_err_ok h2
            cases h3
            exact ⟨ta, rfl, rfl⟩
    | _ => intro h; cases h

/-- A payload enum aggregate whose fields are copies and moves of
unprojected immediate locals. -/
theorem evalRvalueV2_aggregateAdtEnum_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty enumTy : MirTy}
    {vi : Nat} {fields : List Operand} {vs : List MirTy}
    {lay : LayoutData} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hV : adtVariantsV2 enumTy = some vs)
    (hL : layoutOfTyV2 enumTy = some lay) (hI : ImmArgsV2 l fields)
    (h : evalRvalueV2 bl l m ty (.aggregateAdtEnum enumTy vi fields) =
      .ok (v, l1, m1)) :
    ∃ ta, m1 = m ∧ ArgsReadV2 bl l fields ta l1 ∧
      v = .adtVal vi (.tuple (argValues ta)) :=
  let ⟨ta, hA, hv⟩ := evalRvalueV2_aggregateAdtEnum_inv hV hL h
  let ⟨hm, hR⟩ := evalArgOperandsV2_imm hI hA
  ⟨ta, hm, hR, hv⟩

/-- A payload enum aggregate of one moved immediate local, such as
`Ok(move _99)`. -/
theorem evalRvalueV2_aggregateAdtEnum_move1 {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty enumTy : MirTy}
    {vi : Nat} {vs : List MirTy} {lay : LayoutData} {k : LocalId}
    {tyk : MirTy} {x : Val} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (hV : adtVariantsV2 enumTy = some vs)
    (hL : layoutOfTyV2 enumTy = some lay)
    (hTy : Trusted.MirSemantics.getElem? bl k = some tyk)
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalRvalueV2 bl l m ty
      (.aggregateAdtEnum enumTy vi [.move ⟨k, []⟩]) = .ok (v, l1, m1)) :
    v = .adtVal vi (.tuple [x]) ∧
      Trusted.MirSemantics.setElem? l k (liveUninitSlot tyk) = some l1 ∧
      m1 = m := by
  let ⟨ta, hA, hv⟩ := evalRvalueV2_aggregateAdtEnum_inv hV hL h
  let ⟨hta, hl, hm⟩ := evalArgOperandsV2_move1 hTy hSlot hA
  subst hta
  exact ⟨hv, hl, hm⟩

/-- A payload enum aggregate of one copied immediate local. -/
theorem evalRvalueV2_aggregateAdtEnum_copy1 {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty enumTy : MirTy}
    {vi : Nat} {vs : List MirTy} {lay : LayoutData} {k : LocalId}
    {x : Val} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hV : adtVariantsV2 enumTy = some vs)
    (hL : layoutOfTyV2 enumTy = some lay)
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalRvalueV2 bl l m ty
      (.aggregateAdtEnum enumTy vi [.copy ⟨k, []⟩]) = .ok (v, l1, m1)) :
    v = .adtVal vi (.tuple [x]) ∧ l1 = l ∧ m1 = m := by
  have hI : ImmArgsV2 l [.copy ⟨k, []⟩] := by
    unfold ImmArgsV2
    exact ⟨⟨k, some x, Or.inl rfl, hSlot⟩, True.intro⟩
  let ⟨ta, hm, hR, hv⟩ := evalRvalueV2_aggregateAdtEnum_imm hV hL hI h
  unfold ArgsReadV2 at hR
  let ⟨tyk, x', ta', _, hG, hta, hRest⟩ := hR
  unfold ArgsReadV2 at hRest
  let ⟨hta', hl⟩ := hRest
  rw [hSlot] at hG
  injection hG with hG
  injection hG with hG
  injection hG with hG
  subst hG hta' hta
  exact ⟨hv, hl, hm⟩

/-- A payload enum aggregate with no fields. -/
theorem evalRvalueV2_aggregateAdtEnum_nil {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty enumTy : MirTy}
    {vi : Nat} {vs : List MirTy} {lay : LayoutData} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (hV : adtVariantsV2 enumTy = some vs)
    (hL : layoutOfTyV2 enumTy = some lay)
    (h : evalRvalueV2 bl l m ty (.aggregateAdtEnum enumTy vi []) =
      .ok (v, l1, m1)) :
    v = .adtVal vi (.tuple []) ∧ l1 = l ∧ m1 = m := by
  let ⟨ta, hA, hv⟩ := evalRvalueV2_aggregateAdtEnum_inv hV hL h
  unfold evalArgOperandsV2 at hA
  cases hA
  exact ⟨hv, rfl, rfl⟩

/-! ## Core Calls -/

/-- `Vec::len` returns a `usize`. -/
theorem evalVecLen_inv {m : MemoryState} {elem : MirTy} {p : PtrVal}
    {v : Val} (h : evalVecLen m elem p = .ok v) :
    ∃ n, v = usizeScalarVal n := by
  revert h
  unfold evalVecLen
  cases readVecFromRef m false elem p with
  | error e => intro h; cases h
  | ok w => intro h; cases h; exact ⟨_, rfl⟩

/-- Unwrap `CoreCallOutcome.ofExcept` from a `.ok` outcome. -/
theorem ofExcept_ok {e : Except FaultKind (Val × MemoryState)} {v : Val}
    {m : MemoryState} (h : CoreCallOutcome.ofExcept e = .ok v m) :
    e = .ok (v, m) := by
  cases e with
  | error _ => cases h
  | ok p =>
    cases p with
    | mk v' m' => cases h; rfl

/-- `Vec::index` returns a thin pointer, memory unchanged. -/
theorem evalVecIndex_inv {m m' : MemoryState} {rm : Mutability} {elem : MirTy}
    {p : PtrVal} {i : UInt64} {v : Val}
    (h : evalVecIndexOutcome m rm elem p i = .ok v m') :
    m' = m ∧ ∃ q, v = .ptr q := by
  revert h
  unfold evalVecIndexOutcome
  dsimp only
  cases readVecFromRef m (Mutability.beq rm .mut) elem p with
  | error e => intro h; cases h
  | ok w =>
    cases layoutOfTyV2 elem with
    | none => intro h; cases h
    | some lay =>
      dsimp only
      cases !Nat.blt i.toNat w.len.toNat with
      | true => intro h; cases h
      | false =>
        cases ptrAdvanceElem m lay.size w.ptr i.toNat with
        | error e => intro h; cases h
        | ok q =>
          dsimp only
          cases refValidInMem m rm elem (.ptr q) with
          | error e => intro h; cases h
          | ok u => intro h; cases h; exact ⟨rfl, q, rfl⟩

/-- `Vec::deref` returns a slice pointer. -/
theorem evalVecDeref_inv {m : MemoryState} {rm : Mutability} {elem : MirTy}
    {p : PtrVal} {v : Val} (h : evalVecDeref m rm elem p = .ok v) :
    ∃ q n, v = .slicePtr q n := by
  revert h
  unfold evalVecDeref
  dsimp only
  cases readVecFromRef m (Mutability.beq rm .mut) elem p with
  | error e => intro h; cases h
  | ok w =>
    dsimp only
    cases refValidInMem m rm (.slice elem) (.slicePtr w.ptr w.len) with
    | error e => intro h; cases h
    | ok u => intro h; cases h; exact ⟨_, _, rfl⟩

/-- `vecLen` leaves memory unchanged and returns a `usize`. -/
theorem execCoreCallOpWithMem_vecLen {m : MemoryState}
    {ta : List (MirTy × Val)} {ty : MirTy} {v : Val} {m' : MemoryState}
    (h : execCoreCallOpWithMemOutcome m .vecLen ta ty = .ok v m') :
    m' = m ∧ ∃ n, v = usizeScalarVal n := by
  revert h
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    execAllocCoreCallInfallible
  cases ta with
  | nil => intro h; cases h
  | cons a rest =>
    cases a with
    | mk aty av =>
      cases aty with
      | ref mu pt =>
        cases pt with
        | vec elem =>
          cases av with
          | ptr p =>
            cases rest with
            | cons b rest2 => intro h; cases h
            | nil =>
              dsimp only
              cases MirTy.beq ty (.int .isize false) with
              | false => intro h; cases h
              | true =>
                cases hV : evalVecLen m elem p with
                | error e => intro h; cases h
                | ok w => intro h; cases h; exact ⟨rfl, evalVecLen_inv hV⟩
          | _ =>
            first
              | intro h; cases h
              | cases rest <;> (intro h; cases h)
        | _ =>
          first
            | intro h; cases h
            | cases rest <;> (intro h; cases h)
      | _ => (first | (intro h; cases h) | (cases rest <;> (intro h; cases h)))

/-- `vecDeref` leaves memory unchanged and returns a slice pointer. -/
theorem execCoreCallOpWithMem_vecDeref {m : MemoryState}
    {ta : List (MirTy × Val)} {ty : MirTy} {v : Val} {m' : MemoryState}
    (h : execCoreCallOpWithMemOutcome m .vecDeref ta ty = .ok v m') :
    m' = m ∧ ∃ q n, v = .slicePtr q n := by
  revert h
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    execAllocCoreCallInfallible
  cases ta with
  | nil => intro h; cases h
  | cons a rest =>
    cases a with
    | mk aty av =>
      cases aty with
      | ref mu pt =>
        cases pt with
        | vec elem =>
          cases av with
          | ptr p =>
            cases rest with
            | cons b rest2 => intro h; cases h
            | nil =>
              dsimp only
              cases MirTy.beq ty (.ref .shared (.slice elem)) with
              | false => intro h; cases h
              | true =>
                cases hV : evalVecDeref m .shared elem p with
                | error e => intro h; cases h
                | ok w => intro h; cases h; exact ⟨rfl, evalVecDeref_inv hV⟩
          | _ =>
            first
              | intro h; cases h
              | cases rest <;> (intro h; cases h)
        | _ =>
          first
            | intro h; cases h
            | cases rest <;> (intro h; cases h)
      | _ => (first | (intro h; cases h) | (cases rest <;> (intro h; cases h)))

/-- `vecIndex` leaves memory unchanged and returns a thin pointer. -/
theorem execCoreCallOpWithMem_vecIndex {m : MemoryState}
    {ta : List (MirTy × Val)} {ty : MirTy} {v : Val} {m' : MemoryState}
    (h : execCoreCallOpWithMemOutcome m .vecIndex ta ty = .ok v m') :
    m' = m ∧ ∃ q, v = .ptr q := by
  revert h
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
  cases ta with
  | nil => intro h; cases h
  | cons a rest =>
    cases a with
    | mk aty av =>
      cases rest with
      | nil =>
        cases aty with
        | ref mu pt =>
          cases pt with
          | vec elem => cases av <;> (intro h; cases h)
          | _ => intro h; cases h
        | _ => intro h; cases h
      | cons b rest2 =>
        cases b with
        | mk bty bv =>
          cases aty with
          | ref mu pt =>
            cases pt with
            | vec elem =>
              cases av with
              | ptr p =>
                cases bty with
                | int w s =>
                  cases w with
                  | isize =>
                    cases s with
                    | true =>
                      first
                        | intro h; cases h
                        | cases rest2 <;> (intro h; cases h)
                    | false =>
                      cases bv with
                      | scalar sv =>
                        cases rest2 with
                        | cons c rest3 => intro h; cases h
                        | nil =>
                          dsimp only
                          cases MirTy.beq ty (.ref .shared elem) with
                          | false => intro h; cases h
                          | true =>
                            intro h
                            exact evalVecIndex_inv h
                      | _ =>
                        first
                          | intro h; cases h
                          | cases rest2 <;> (intro h; cases h)
                  | _ =>
                    first
                      | intro h; cases h
                      | cases rest2 <;> (intro h; cases h)
                | _ =>
                  first
                    | intro h; cases h
                    | cases rest2 <;> (intro h; cases h)
              | _ =>
                first
                  | intro h; cases h
                  | cases rest2 <;> (intro h; cases h)
            | _ =>
              first
                | intro h; cases h
                | cases rest2 <;> (intro h; cases h)
          | _ =>
            first
              | intro h; cases h
              | cases rest2 <;> (intro h; cases h)

/-- `optionIsNone` leaves memory unchanged and returns a `bool`. -/
theorem execCoreCallOpWithMem_optionIsNone {m : MemoryState}
    {inner : MirTy} {ta : List (MirTy × Val)} {ty : MirTy} {v : Val}
    {m' : MemoryState}
    (h : execCoreCallOpWithMemOutcome m (.optionIsNone inner) ta ty = .ok v m') :
    m' = m ∧ ∃ b, v = .bool b := by
  revert h
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    execAllocCoreCallInfallible execCoreCallWithMemOutcome
    execCoreContractOpOutcome
  dsimp only
  intro h
  have h := ofExcept_ok h
  revert h
  unfold execCoreContractOpInfallible
  cases ta with
  | nil => intro h; cases h
  | cons a rest =>
    cases a with
    | mk aty av =>
      cases aty with
      | ref mu pt =>
        cases pt with
        | option ii =>
          cases av with
          | ptr p =>
            cases rest with
            | cons b rest2 => intro h; cases h
            | nil =>
              dsimp only
              intro h
              have h := ite_err_ok h
              revert h
              cases loadOptionRefV2 m mu inner p with
              | error e => intro h; cases h
              | ok ov => intro h; cases h; exact ⟨rfl, _, rfl⟩
          | _ =>
            first
              | intro h; cases h
              | cases rest <;> (intro h; cases h)
        | adtEnum lay vs =>
          cases av with
          | ptr p =>
            cases rest with
            | cons b rest2 => intro h; cases h
            | nil =>
              dsimp only
              intro h
              have h := ite_err_ok h
              revert h
              cases loadAdtRefVariantV2 m mu (.adtEnum lay vs) p with
              | error e => intro h; cases h
              | ok i => intro h; cases h; exact ⟨rfl, _, rfl⟩
          | _ =>
            first
              | intro h; cases h
              | cases rest <;> (intro h; cases h)
        | _ =>
          first
            | intro h; cases h
            | cases rest <;> (intro h; cases h)
      | _ => (first | (intro h; cases h) | (cases rest <;> (intro h; cases h)))

/-! ## Drops and Place Mentions -/

/-- The drop glue of an immediate local of type `ty` holding `o` released
memory `m` as `m1`. -/
@[expose] def DropGlueImmV2 (m : MemoryState) (ty : MirTy) (o : Option Val)
    (m1 : MemoryState) : Prop :=
  (tyNeedsDropV2 ty = false ∧ m1 = m) ∨
    (tyNeedsDropV2 ty = true ∧ ∃ x, o = some x ∧ dropGlueV2 m ty x = .ok m1)

/-- The drop glue of an in-memory local of type `ty` at `mp` released memory
`m` as `m1`. -/
@[expose] def DropGlueIndV2 (m : MemoryState) (ty : MirTy) (mp : MemPlace)
    (m1 : MemoryState) : Prop :=
  (tyNeedsDropV2 ty = false ∧ m1 = m) ∨
    (tyNeedsDropV2 ty = true ∧ ∃ x, loadIndirectV2 m ty mp = .ok (some x) ∧
      dropGlueV2 m ty x = .ok m1)

/-- `drop _k` of an unprojected immediate local: for every successful drop
glue and reset of the slot, the continuation at the target block. -/
theorem WlpV2.drop_imm {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {k : LocalId} {t : BasicBlockId}
    {unwind : UnwindAction} {ty : MirTy} {o : Option Val}
    {stop : State → Prop} {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hEnd : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .drop ⟨k, []⟩ t unwind)
    (hTy : Trusted.MirSemantics.getElem? body.locals k = some ty)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals k =
      some (.immediate o))
    (hK : ∀ m1 l1, DropGlueImmV2 m ty o m1 →
      Trusted.MirSemantics.setElem? frame.locals k (liveUninitSlot ty) =
        some l1 →
      WlpV2 p stop post
        (mkStateV2 (frameAtHeadV2 frame t l1 :: callers) cm m1)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_term_frame hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  cases isSupportedV2LocalTy ty with
  | false =>
    rw [ite_bool_true (b := !false) rfl, attachCallers_fault]
    exact True.intro
  | true =>
    rw [ite_bool_false (b := !true) rfl]
    cases hN : tyNeedsDropV2 ty with
    | false =>
      rw [ite_bool_true (b := !false) rfl]
      dsimp only
      cases hS : Trusted.MirSemantics.setElem? frame.locals k
          (liveUninitSlot ty) with
      | none =>
        dsimp only
        rw [attachCallers_fault]
        exact True.intro
      | some l1 =>
        dsimp only
        rw [attachCallers_jump]
        exact hK m l1 (Or.inl ⟨hN, rfl⟩) hS
    | true =>
      rw [ite_bool_false (b := !true) rfl]
      cases o with
      | none =>
        dsimp only
        rw [attachCallers_fault]
        exact True.intro
      | some x =>
        dsimp only
        cases hD : dropGlueV2 m ty x with
        | error e =>
          dsimp only
          rw [attachCallers_fault]
          exact True.intro
        | ok m1 =>
          dsimp only
          cases hS : Trusted.MirSemantics.setElem? frame.locals k
              (liveUninitSlot ty) with
          | none =>
            dsimp only
            rw [attachCallers_fault]
            exact True.intro
          | some l1 =>
            dsimp only
            rw [attachCallers_jump]
            exact hK m1 l1 (Or.inr ⟨hN, x, rfl, hD⟩) hS

/-- `drop _k` of an unprojected in-memory local: for every successful drop
glue and deinitialization of the local's place, the continuation at the
target block. The locals are unchanged. -/
theorem WlpV2.drop_indirect {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {k : LocalId} {t : BasicBlockId}
    {unwind : UnwindAction} {ty : MirTy} {mp : MemPlace}
    {stop : State → Prop} {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hEnd : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .drop ⟨k, []⟩ t unwind)
    (hTy : Trusted.MirSemantics.getElem? body.locals k = some ty)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals k =
      some (.indirect mp))
    (hK : ∀ m1 m2, DropGlueIndV2 m ty mp m1 →
      deinitIndirectV2 m1 ty mp = .ok m2 →
      WlpV2 p stop post
        (mkStateV2 (frameAtHeadV2 frame t frame.locals :: callers) cm m2)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_term_frame hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  cases isSupportedV2LocalTy ty with
  | false =>
    rw [ite_bool_true (b := !false) rfl, attachCallers_fault]
    exact True.intro
  | true =>
    rw [ite_bool_false (b := !true) rfl]
    cases hN : tyNeedsDropV2 ty with
    | false =>
      rw [ite_bool_true (b := !false) rfl]
      dsimp only
      cases hI : deinitIndirectV2 m ty mp with
      | error e =>
        dsimp only
        rw [attachCallers_fault]
        exact True.intro
      | ok m2 =>
        dsimp only
        rw [attachCallers_jump]
        exact hK m m2 (Or.inl ⟨hN, rfl⟩) hI
    | true =>
      rw [ite_bool_false (b := !true) rfl]
      cases hL : loadIndirectV2 m ty mp with
      | error e =>
        dsimp only
        rw [attachCallers_fault]
        exact True.intro
      | ok o =>
        cases o with
        | none =>
          dsimp only
          rw [attachCallers_fault]
          exact True.intro
        | some x =>
          dsimp only
          cases hD : dropGlueV2 m ty x with
          | error e =>
            dsimp only
            rw [attachCallers_fault]
            exact True.intro
          | ok m1 =>
            dsimp only
            cases hI : deinitIndirectV2 m1 ty mp with
            | error e =>
              dsimp only
              rw [attachCallers_fault]
              exact True.intro
            | ok m2 =>
              dsimp only
              rw [attachCallers_jump]
              exact hK m1 m2 (Or.inr ⟨hN, x, hL, hD⟩) hI

/-- `PlaceMention`: whenever the place reads successfully, the continuation
at the next statement, with the locals and memory unchanged. -/
theorem WlpV2.placeMention {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {place : Place} {stop : State → Prop}
    {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.placeMention place))
    (hK : WlpV2 p stop post
      (mkStateV2 (nextStmtV2 frame frame.locals :: callers) cm m)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_stmt_frame hBody hBB hStmt]
  unfold evalStatementV2
  dsimp only
  cases readPlaceV2 body.locals frame.locals m false place with
  | error e =>
    dsimp only
    rw [attachCallers_fault]
    exact True.intro
  | ok r =>
    dsimp only
    cases placeMentionZstDerefV2 place r.1 with
    | true =>
      rw [ite_bool_true (b := true) rfl, attachCallers_fault]
      exact True.intro
    | false =>
      rw [ite_bool_false (b := false) rfl, attachCallers_step]
      exact hK

end Anneal.WlpInvV2

end
