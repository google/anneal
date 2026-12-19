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
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Trusted.Concurrency
public import Anneal.WeakMem.MustRelease

public section

namespace Anneal.WeakMem.RaiiStdSyncProofs

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency

/-!
# Wave 3 RAII `std::sync`, `Arc`, and Open-World Client Proofs

Standalone zero-TCB (`0` `trusted/` edits) Layer-2 proof suite instantiating
`T3a`-`T3d`'s Ring-0 `Trusted.Concurrency` vocabulary (`VisCone`,
`ConcurrentFnContract`, `OpenWorldModularSound`, `RelyClosed`,
`ContractWellFormed`, `ConcurrentStepSafeUnderContract`, `ThreadUnwindState`,
`evalEnterPanicUnwind`, `threadIsPanicking`, `evalPoisonOnDropV2`,
`evalThreadSpawnV2`, `evalScopeExitV2`, `evalConcStepV3Tb`) together with
`Anneal.WeakMem.MustRelease`:

1. `std::sync::Mutex<T>` (RAII + `-Cpanic=unwind` poisoning & `mem::forget`
   mutant rejection).
2. `std::sync::nonpoison::Mutex<T>` (RAII without poisoning & unreleased
   unwind mutant rejection).
3. `std::sync::OnceLock<T>` (monotonic 3-state latch `0 -> 1 -> 2` with
   Acquire/Release publication & double-write mutant rejection).
4. `std::sync::RwLock<T>` (shared readers / exclusive writer mutual
   rely/guarantee & concurrent reader/writer mutant rejection).
5. `alloc::sync::Arc<T>` (refcount safety + `fence(Acquire)` drop
   synchronization & missing-Acquire-fence mutant rejection).
6. Open-world modular client composition across disjoint encapsulated
   primitives, `T3b` scoped thread-join clock transfer, `T3a` concurrent Tree
   Borrows step witness, and incompatible unframed-client mutant rejection.
-/

/-! ## 0. Shared Byte-Level Framing, Clocks, and Open-World Machinery -/

/-- Read initialized byte at live allocation `(aid, off)`. -/
@[expose] noncomputable def readLiveByte (s : ConcurrentState)
    (aid : AllocId) (off : Nat) : Option UInt8 :=
  match findAllocation aid s.mem.allocations with
  | some alloc =>
    if alloc.live then
      match listGet? alloc.bytes off with
      | some (.init b _) => some b
      | _ => none
    else none
  | none => none

/-- Allocation `aid` exists and is live in `s.mem`. -/
@[expose] def allocIsLive (s : ConcurrentState) (aid : AllocId) : Prop :=
  ∃ alloc, findAllocation aid s.mem.allocations = some alloc ∧
    alloc.live = true

/-- Thread `tid` exists and has `.active` status in `s`. -/
@[expose] def threadIsActive (s : ConcurrentState) (tid : ThreadId) : Prop :=
  ∃ th, listGet? s.threads tid = some th ∧ th.status = .active

/-- Allocation `aid` has identical record in `s` and `s'`. -/
@[expose] def allocSnapshotEq (s s' : ConcurrentState)
    (aid : AllocId) : Prop :=
  findAllocation aid s'.mem.allocations =
    findAllocation aid s.mem.allocations

/-- Allocation `aid` and its `AllocConcExtra` match in `s` and `s'`. -/
@[expose] def allocAndExtraEq (s s' : ConcurrentState)
    (aid : AllocId) : Prop :=
  allocSnapshotEq s s' aid ∧
  getExtra s'.concExtras aid = getExtra s.concExtras aid

/-- Every allocation `a != aid` (and its extra) is unchanged from `s` to `s'`.
-/
@[expose] def otherAllocsAndExtrasUnchanged (s s' : ConcurrentState)
    (aid : AllocId) : Prop :=
  ∀ a, a ≠ aid → allocAndExtraEq s s' a

/-- Monotonicity of thread happens-before clocks from `s` to `s'`. -/
@[expose] def ThreadClocksMono (s s' : ConcurrentState) : Prop :=
  ∀ tid th, listGet? s.threads tid = some th →
    ∃ th', listGet? s'.threads tid = some th' ∧
      hbLe th.hbClocks.hbCur th'.hbClocks.hbCur = true ∧
      hbLe th.hbClocks.hbFenceAcq th'.hbClocks.hbFenceAcq = true

/-- Update single byte at `(aid, off)` in `s.mem`. -/
@[expose] noncomputable def writeLiveByteState (s : ConcurrentState)
    (aid : AllocId) (off : Nat) (b : UInt8) : ConcurrentState :=
  { s with mem := updateAllocBytes s.mem aid off [.init b none] }

/-- Mark allocation `aid` as deallocated (`live := false`) in `s.mem`. -/
@[expose] noncomputable def deallocState (s : ConcurrentState)
    (aid : AllocId) : ConcurrentState :=
  { s with
    mem :=
      { s.mem with
        allocations := s.mem.allocations.map (fun a =>
          if Nat.beq a.allocId aid then { a with live := false } else a) } }

/-- Update `tid`'s thread status to `.finished out` in `s`. -/
@[expose] noncomputable def finishThreadState (s : ConcurrentState)
    (tid : ThreadId) (out : TerminalOut) : ConcurrentState :=
  match listGet? s.threads tid with
  | none => s
  | some th =>
    { s with
      threads := listSet s.threads tid
        { th with frames := [], status := .finished out } }

private theorem nat_beq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

private theorem nat_eq_of_beq :
    ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq h)
  | 0, _ + 1, h | _ + 1, 0, h => by nomatch h

private theorem nat_beq_false_of_ne {a b : Nat} (hne : a ≠ b) :
    Nat.beq a b = false := by
  cases h : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (hne (nat_eq_of_beq h))

private theorem nat_ble_refl : ∀ n : Nat, Nat.ble n n = true
  | 0 => rfl
  | n + 1 => nat_ble_refl n

private theorem nat_ble_trans :
    ∀ {a b c : Nat},
      Nat.ble a b = true → Nat.ble b c = true → Nat.ble a c = true
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, h1, _ => by nomatch h1
  | _ + 1, _ + 1, 0, _, h2 => by nomatch h2
  | a + 1, b + 1, c + 1, h1, h2 =>
    nat_ble_trans (a := a) (b := b) (c := c) h1 h2

private theorem nat_ble_of_le :
    ∀ {a b : Nat}, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | Nat.succ _, 0, h => by nomatch h
  | Nat.succ a, Nat.succ b, h =>
    nat_ble_of_le (a := a) (b := b) (Nat.le_of_succ_le_succ h)

private theorem nat_le_of_ble :
    ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, b, _ => Nat.zero_le b
  | Nat.succ _, 0, h => by nomatch h
  | Nat.succ a, Nat.succ b, h =>
    Nat.succ_le_succ (nat_le_of_ble (a := a) (b := b) h)

private theorem nat_le_max_left (a b : Nat) : a ≤ Nat.max a b := by
  dsimp only [Nat.max, max]
  cases Nat.decLe a b with
  | isTrue hle => exact hle
  | isFalse _ => exact Nat.le_refl a

private theorem nat_le_max_right (a b : Nat) : b ≤ Nat.max a b := by
  dsimp only [Nat.max, max]
  cases Nat.decLe a b with
  | isTrue _ => exact Nat.le_refl b
  | isFalse hgt =>
    cases Nat.lt_or_ge b a with
    | inl hlt => exact Nat.le_of_lt hlt
    | inr hge => exact False.elim (hgt hge)

private theorem nat_max_le_elim {a b c : Nat}
    (ha : a ≤ c) (hb : b ≤ c) : Nat.max a b ≤ c := by
  dsimp only [Nat.max, max]
  cases Nat.decLe a b with
  | isTrue _ => exact hb
  | isFalse _ => exact ha

private theorem nat_ble_max_left (a b : Nat) :
    Nat.ble a (Nat.max a b) = true :=
  nat_ble_of_le (nat_le_max_left a b)

private theorem nat_ble_max_right (a b : Nat) :
    Nat.ble b (Nat.max a b) = true :=
  nat_ble_of_le (nat_le_max_right a b)

private theorem hbLeAux_nil_right :
    ∀ {c : HbClock}, hbLeAux c [] = true → ∀ c', hbLeAux c c' = true
  | [], _, _ => rfl
  | _ :: _, h, [] => h
  | x :: xs, h, _ :: ys => by
    dsimp only [hbLeAux] at h
    cases hx : Nat.beq x 0 with
    | false =>
      rw [hx] at h
      nomatch h
    | true =>
      rw [hx] at h
      have hx0 : x = 0 := nat_eq_of_beq hx
      subst hx0
      dsimp only [hbLeAux]
      exact hbLeAux_nil_right h ys

private theorem hbLeAux_refl : ∀ c : HbClock, hbLeAux c c = true
  | [] => rfl
  | x :: xs => by
    dsimp only [hbLeAux]
    rw [nat_ble_refl x]
    exact hbLeAux_refl xs

private theorem hbLeAux_trans :
    ∀ {c1 c2 c3 : HbClock},
      hbLeAux c1 c2 = true → hbLeAux c2 c3 = true → hbLeAux c1 c3 = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], c3, h12, _ => hbLeAux_nil_right h12 c3
  | x :: xs, y :: ys, [], h12, h23 => by
    dsimp only [hbLeAux] at h12
    dsimp only [hbLeAux] at h23
    cases hy0 : Nat.beq y 0 with
    | false =>
      rw [hy0] at h23
      nomatch h23
    | true =>
      rw [hy0] at h23
      have hyEq : y = 0 := nat_eq_of_beq hy0
      subst hyEq
      cases hxy : Nat.ble x 0 with
      | false =>
        rw [hxy] at h12
        nomatch h12
      | true =>
        rw [hxy] at h12
        cases x with
        | zero =>
          dsimp only [hbLeAux]
          exact hbLeAux_trans h12 h23
        | succ _ => nomatch hxy
  | x :: xs, y :: ys, z :: zs, h12, h23 => by
    dsimp only [hbLeAux] at h12
    dsimp only [hbLeAux] at h23
    cases hxy : Nat.ble x y with
    | false =>
      rw [hxy] at h12
      nomatch h12
    | true =>
      rw [hxy] at h12
      cases hyz : Nat.ble y z with
      | false =>
        rw [hyz] at h23
        nomatch h23
      | true =>
        rw [hyz] at h23
        dsimp only [hbLeAux]
        rw [nat_ble_trans hxy hyz]
        exact hbLeAux_trans h12 h23

private theorem hbLeAux_join_left :
    ∀ a b : HbClock, hbLeAux a (hbJoin a b) = true
  | [], _ => rfl
  | x :: xs, [] => by
    dsimp only [hbJoin, hbLeAux]
    rw [nat_ble_refl x]
    exact hbLeAux_refl xs
  | x :: xs, y :: ys => by
    dsimp only [hbJoin, hbLeAux]
    rw [nat_ble_max_left x y]
    exact hbLeAux_join_left xs ys

private theorem hbLeAux_join_right :
    ∀ a b : HbClock, hbLeAux b (hbJoin a b) = true
  | [], b => hbLeAux_refl b
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    dsimp only [hbJoin, hbLeAux]
    rw [nat_ble_max_right x y]
    exact hbLeAux_join_right xs ys

private theorem hbLeAux_join_lub :
    ∀ {a b c : HbClock},
      hbLeAux a c = true → hbLeAux b c = true →
      hbLeAux (hbJoin a b) c = true
  | [], b, _, _, hb => hb
  | x :: xs, [], _, ha, _ => ha
  | x :: xs, y :: ys, [], ha, hb => by
    dsimp only [hbLeAux] at ha
    dsimp only [hbLeAux] at hb
    cases hx : Nat.beq x 0 with
    | false => rw [hx] at ha; nomatch ha
    | true =>
      rw [hx] at ha
      cases hy : Nat.beq y 0 with
      | false => rw [hy] at hb; nomatch hb
      | true =>
        rw [hy] at hb
        have hx0 : x = 0 := nat_eq_of_beq hx
        have hy0 : y = 0 := nat_eq_of_beq hy
        subst hx0
        subst hy0
        dsimp only [hbJoin, hbLeAux]
        exact hbLeAux_join_lub ha hb
  | x :: xs, y :: ys, z :: zs, ha, hb => by
    dsimp only [hbLeAux] at ha
    dsimp only [hbLeAux] at hb
    cases hxz : Nat.ble x z with
    | false => rw [hxz] at ha; nomatch ha
    | true =>
      rw [hxz] at ha
      cases hyz : Nat.ble y z with
      | false => rw [hyz] at hb; nomatch hb
      | true =>
        rw [hyz] at hb
        dsimp only [hbJoin, hbLeAux]
        have hm : Nat.ble (Nat.max x y) z = true :=
          nat_ble_of_le (nat_max_le_elim
            (nat_le_of_ble hxz) (nat_le_of_ble hyz))
        rw [hm]
        exact hbLeAux_join_lub ha hb

private theorem hbLeAux_join_mono {a b a' b' : HbClock}
    (ha : hbLeAux a a' = true) (hb : hbLeAux b b' = true) :
    hbLeAux (hbJoin a b) (hbJoin a' b') = true :=
  hbLeAux_join_lub
    (hbLeAux_trans ha (hbLeAux_join_left a' b'))
    (hbLeAux_trans hb (hbLeAux_join_right a' b'))

private theorem hbGet_mono_of_hbLeAux :
    ∀ {c1 c2 : HbClock} (tid : ThreadId),
      hbLeAux c1 c2 = true → Nat.ble (hbGet c1 tid) (hbGet c2 tid) = true
  | [], _, tid, _ => by
    have h0 : hbGet [] tid = 0 := by cases tid <;> rfl
    rw [h0]
    rfl
  | x :: _, [], 0, h => by
    dsimp only [hbLeAux] at h
    cases hx : Nat.beq x 0 with
    | false => rw [hx] at h; nomatch h
    | true =>
      have hx0 : x = 0 := nat_eq_of_beq hx
      subst hx0
      rfl
  | x :: xs, [], n + 1, h => by
    dsimp only [hbLeAux] at h
    cases hx : Nat.beq x 0 with
    | false => rw [hx] at h; nomatch h
    | true =>
      rw [hx] at h
      exact hbGet_mono_of_hbLeAux (c1 := xs) (c2 := []) n h
  | x :: _, y :: _, 0, h => by
    dsimp only [hbLeAux] at h
    cases hxy : Nat.ble x y with
    | false => rw [hxy] at h; nomatch h
    | true => exact hxy
  | x :: xs, y :: ys, n + 1, h => by
    dsimp only [hbLeAux] at h
    cases hxy : Nat.ble x y with
    | false => rw [hxy] at h; nomatch h
    | true =>
      rw [hxy] at h
      exact hbGet_mono_of_hbLeAux (c1 := xs) (c2 := ys) n h

private theorem hbPairLe_mono {p : ThreadId × Nat} {c1 c2 : HbClock}
    (hp : hbPairLe p c1 = true) (hle : hbLe c1 c2 = true) :
    hbPairLe p c2 = true :=
  nat_ble_trans hp (hbGet_mono_of_hbLeAux p.1 hle)

theorem threadClocksMono_refl (s : ConcurrentState) :
    ThreadClocksMono s s := by
  intro tid th h
  exact ⟨th, h, hbLeAux_refl _, hbLeAux_refl _⟩

theorem threadClocksMono_trans {s₁ s₂ s₃ : ConcurrentState}
    (h12 : ThreadClocksMono s₁ s₂) (h23 : ThreadClocksMono s₂ s₃) :
    ThreadClocksMono s₁ s₃ := by
  intro tid th1 h1
  let ⟨th2, h2, hc12, hf12⟩ := h12 tid th1 h1
  let ⟨th3, h3, hc23, hf23⟩ := h23 tid th2 h2
  exact ⟨th3, h3, hbLeAux_trans hc12 hc23, hbLeAux_trans hf12 hf23⟩

theorem allocSnapshotEq_refl (s : ConcurrentState) (aid : AllocId) :
    allocSnapshotEq s s aid := rfl

theorem allocSnapshotEq_trans {s₁ s₂ s₃ : ConcurrentState} {aid : AllocId}
    (h12 : allocSnapshotEq s₁ s₂ aid)
    (h23 : allocSnapshotEq s₂ s₃ aid) :
    allocSnapshotEq s₁ s₃ aid :=
  Eq.trans h23 h12

theorem allocAndExtraEq_refl (s : ConcurrentState) (aid : AllocId) :
    allocAndExtraEq s s aid := ⟨rfl, rfl⟩

theorem allocAndExtraEq_trans {s₁ s₂ s₃ : ConcurrentState} {aid : AllocId}
    (h12 : allocAndExtraEq s₁ s₂ aid)
    (h23 : allocAndExtraEq s₂ s₃ aid) :
    allocAndExtraEq s₁ s₃ aid :=
  ⟨Eq.trans h23.1 h12.1, Eq.trans h23.2 h12.2⟩

theorem readLiveByte_of_allocSnapshotEq {s s' : ConcurrentState}
    {aid : AllocId} {off : Nat} (hEq : allocSnapshotEq s s' aid) :
    readLiveByte s' aid off = readLiveByte s aid off := by
  dsimp only [readLiveByte]
  rw [hEq]

theorem allocIsLive_of_allocSnapshotEq {s s' : ConcurrentState}
    {aid : AllocId} (hEq : allocSnapshotEq s s' aid)
    (hLive : allocIsLive s aid) : allocIsLive s' aid := by
  let ⟨alloc, hFind, hL⟩ := hLive
  exact ⟨alloc, Eq.trans hEq hFind, hL⟩

private theorem listGet_append_left {α : Type} :
    ∀ (xs ys : List α) (n : Nat),
      n < xs.length → listGet? (xs ++ ys) n = listGet? xs n
  | [], _, _, h => by nomatch h
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, n + 1, h =>
    listGet_append_left xs ys n (Nat.lt_of_succ_lt_succ h)

private theorem listGet_append_right {α : Type} :
    ∀ (xs ys : List α) (n : Nat),
      listGet? (xs ++ ys) (xs.length + n) = listGet? ys n
  | [], ys, n => by
    dsimp only [List.length, List.nil_append]
    rw [Nat.zero_add]
  | _ :: xs, ys, n => by
    have h : (xs.length + 1) + n = (xs.length + n) + 1 :=
      Nat.add_right_comm xs.length 1 n
    dsimp only [List.length, List.cons_append]
    rw [h]
    exact listGet_append_right xs ys n

private theorem listGet_append_right_eq {α : Type} (xs ys : List α)
    {m n : Nat} (hm : m = xs.length + n) :
    listGet? (xs ++ ys) m = listGet? ys n := by
  rw [hm]
  exact listGet_append_right xs ys n

private theorem length_take_of_le {α : Type} :
    ∀ (xs : List α) (n : Nat), n ≤ xs.length → (xs.take n).length = n
  | _, 0, _ => rfl
  | [], _ + 1, h => by nomatch h
  | _ :: xs, n + 1, h =>
    congrArg Nat.succ (length_take_of_le xs n (Nat.le_of_succ_le_succ h))

private theorem listGet_take_of_lt {α : Type} :
    ∀ (xs : List α) (n k : Nat),
      k < n → listGet? (xs.take n) k = listGet? xs k
  | _, 0, _, h => by nomatch h
  | [], _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: xs, n + 1, k + 1, h =>
    listGet_take_of_lt xs n k (Nat.lt_of_succ_lt_succ h)

private theorem listGet_drop {α : Type} :
    ∀ (xs : List α) (n k : Nat),
      listGet? (xs.drop n) k = listGet? xs (n + k)
  | _, 0, _ => by
    rw [Nat.zero_add]
    rfl
  | [], _ + 1, _ => rfl
  | _ :: xs, n + 1, k => by
    have h : (n + 1) + k = (n + k) + 1 := Nat.add_right_comm n 1 k
    rw [h]
    exact listGet_drop xs n k

private theorem listGet_splice_single_same :
    ∀ (orig : List AllocByte) (off : Nat) (x : AllocByte),
      off < orig.length →
      listGet? (spliceBytes orig off [x]) off = some x := by
  intro orig off x hlt
  dsimp only [spliceBytes, List.length]
  have hle : off ≤ orig.length := Nat.le_of_lt hlt
  have hlen : (orig.take off).length = off := length_take_of_le orig off hle
  rw [List.append_assoc]
  have hoff : off = (orig.take off).length + 0 := by
    rw [hlen, Nat.add_zero]
  rw [listGet_append_right_eq (orig.take off) ([x] ++ orig.drop (off + 1)) hoff]
  rfl

private theorem listGet_splice_single_other :
    ∀ (orig : List AllocByte) (off k : Nat) (x : AllocByte),
      off < orig.length → k ≠ off →
      listGet? (spliceBytes orig off [x]) k = listGet? orig k := by
  intro orig off k x hlt hne
  dsimp only [spliceBytes, List.length]
  have hle : off ≤ orig.length := Nat.le_of_lt hlt
  have hlen : (orig.take off).length = off := length_take_of_le orig off hle
  rw [List.append_assoc]
  cases hcmp : Nat.ble (k + 1) off with
  | true =>
    have hk : k < off := nat_le_of_ble hcmp
    have hklen : k < (orig.take off).length := by
      rw [hlen]
      exact hk
    rw [listGet_append_left (orig.take off) ([x] ++ orig.drop (off + 1))
      k hklen]
    exact listGet_take_of_lt orig off k hk
  | false =>
    have hge : off ≤ k := by
      cases hle2 : Nat.ble off k with
      | true => exact nat_le_of_ble hle2
      | false =>
        have hnot : ¬ (off ≤ k) := fun hc => by
          have hb : Nat.ble off k = true := nat_ble_of_le hc
          rw [hb] at hle2
          nomatch hle2
        have hlt2 : k < off := Nat.lt_of_not_le hnot
        have hb2 : Nat.ble (k + 1) off = true := nat_ble_of_le hlt2
        rw [hb2] at hcmp
        nomatch hcmp
    have hgt : off < k := Nat.lt_of_le_of_ne hge (fun he => hne he.symm)
    let d := k - off - 1
    have hkEq : k = off + (d + 1) := by
      have h1 : off + (k - off) = k := Nat.add_sub_of_le hge
      have hpos : 1 ≤ k - off := Nat.sub_pos_of_lt hgt
      have h2 : (k - off - 1) + 1 = k - off := Nat.sub_add_cancel hpos
      dsimp only [d]
      rw [h2, h1]
    have hkEq' : k = (orig.take off).length + (d + 1) := by
      rw [hlen]
      exact hkEq
    rw [listGet_append_right_eq (orig.take off) ([x] ++ orig.drop (off + 1))
      hkEq']
    dsimp only [List.cons_append, List.nil_append, listGet?]
    rw [listGet_drop orig (off + 1) d]
    have hidx : (off + 1) + d = k := by
      rw [Nat.add_assoc, Nat.add_comm 1 d]
      exact hkEq.symm
    rw [hidx]

private theorem listGet_lt_length {α : Type} :
    ∀ {xs : List α} {n : Nat} {x : α},
      listGet? xs n = some x → n < xs.length
  | [], _, _, h => by nomatch h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, n + 1, _, h =>
    Nat.succ_lt_succ (listGet_lt_length (xs := xs) (n := n) h)

private theorem ite_true_eq_true {α : Type} (x y : α) :
    (if true = true then x else y) = x := rfl

private theorem ite_false_eq_true {α : Type} (x y : α) :
    (if false = true then x else y) = y := rfl

private theorem findAllocation_map_update_same (aid : AllocId)
    (f : Allocation → Allocation)
    (hf : ∀ a, (f a).allocId = a.allocId) :
    ∀ allocs : List Allocation,
      findAllocation aid
        (allocs.map (fun a => if Nat.beq a.allocId aid then f a else a)) =
      match findAllocation aid allocs with
      | none => none
      | some a => some (f a)
  | [] => rfl
  | a :: rest => by
    dsimp only [List.map, findAllocation]
    cases hb : Nat.beq a.allocId aid with
    | true =>
      rw [ite_true_eq_true, ite_true_eq_true, hf a, hb]
      rfl
    | false =>
      rw [ite_false_eq_true, ite_false_eq_true, hb]
      rw [ite_false_eq_true]
      exact findAllocation_map_update_same aid f hf rest

private theorem findAllocation_map_update_other_id {a1 a2 : AllocId}
    (hne : a1 ≠ a2) (f : Allocation → Allocation)
    (hf : ∀ a, (f a).allocId = a.allocId) :
    ∀ allocs : List Allocation,
      findAllocation a1
        (allocs.map (fun a => if Nat.beq a.allocId a2 then f a else a)) =
      findAllocation a1 allocs
  | [] => rfl
  | a :: rest => by
    dsimp only [List.map, findAllocation]
    cases hb2 : Nat.beq a.allocId a2 with
    | true =>
      have haEq : a.allocId = a2 := nat_eq_of_beq hb2
      have hne1 : a.allocId ≠ a1 := fun h => hne (Eq.trans h.symm haEq)
      have hb1 : Nat.beq a.allocId a1 = false := nat_beq_false_of_ne hne1
      rw [ite_true_eq_true, hf a, hb1]
      rw [ite_false_eq_true, ite_false_eq_true]
      exact findAllocation_map_update_other_id hne f hf rest
    | false =>
      rw [ite_false_eq_true]
      cases hb1 : Nat.beq a.allocId a1 with
      | true => rfl
      | false =>
        rw [ite_false_eq_true]
        exact findAllocation_map_update_other_id hne f hf rest

theorem otherAllocsAndExtrasUnchanged_writeLiveByte (s : ConcurrentState)
    (aid : AllocId) (off : Nat) (b : UInt8) :
    otherAllocsAndExtrasUnchanged s (writeLiveByteState s aid off b) aid := by
  intro a hne
  refine ⟨?_, rfl⟩
  dsimp only [allocSnapshotEq, writeLiveByteState, updateAllocBytes]
  exact findAllocation_map_update_other_id hne
    (fun al => { al with bytes := spliceBytes al.bytes off [.init b none] })
    (fun _ => rfl) s.mem.allocations

theorem otherAllocsAndExtrasUnchanged_dealloc (s : ConcurrentState)
    (aid : AllocId) :
    otherAllocsAndExtrasUnchanged s (deallocState s aid) aid := by
  intro a hne
  refine ⟨?_, rfl⟩
  dsimp only [allocSnapshotEq, deallocState]
  exact findAllocation_map_update_other_id hne
    (fun al => { al with live := false }) (fun _ => rfl) s.mem.allocations

theorem allocIsLive_writeLiveByte {s : ConcurrentState} {aid : AllocId}
    {off : Nat} {b : UInt8} (hLive : allocIsLive s aid) :
    allocIsLive (writeLiveByteState s aid off b) aid := by
  let ⟨alloc, hFind, hL⟩ := hLive
  dsimp only [allocIsLive, writeLiveByteState, updateAllocBytes]
  rw [findAllocation_map_update_same aid
    (fun al => { al with bytes := spliceBytes al.bytes off [.init b none] })
    (fun _ => rfl) s.mem.allocations]
  rw [hFind]
  exact ⟨{ alloc with bytes := spliceBytes alloc.bytes off [.init b none] },
    rfl, hL⟩

theorem readLiveByte_writeLiveByte_same {s : ConcurrentState}
    {aid : AllocId} {off : Nat} {oldB : UInt8} (b : UInt8)
    (hOld : readLiveByte s aid off = some oldB) :
    readLiveByte (writeLiveByteState s aid off b) aid off = some b := by
  dsimp only [readLiveByte] at hOld
  dsimp only [readLiveByte, writeLiveByteState, updateAllocBytes]
  rw [findAllocation_map_update_same aid
    (fun al => { al with bytes := spliceBytes al.bytes off [.init b none] })
    (fun _ => rfl) s.mem.allocations]
  cases hFind : findAllocation aid s.mem.allocations with
  | none =>
    rw [hFind] at hOld
    nomatch hOld
  | some alloc =>
    rw [hFind] at hOld
    dsimp only [] at hOld
    cases hLive : alloc.live with
    | false =>
      rw [hLive] at hOld
      nomatch hOld
    | true =>
      rw [hLive] at hOld
      cases hGet : listGet? alloc.bytes off with
      | none =>
        rw [hGet] at hOld
        nomatch hOld
      | some _ =>
        have hlt : off < alloc.bytes.length := listGet_lt_length hGet
        dsimp only []
        rw [hLive]
        rw [listGet_splice_single_same alloc.bytes off (.init b none) hlt]
        rfl

theorem readLiveByte_writeLiveByte_other_off {s : ConcurrentState}
    {aid : AllocId} {off k : Nat} {oldB : UInt8} (b : UInt8)
    (hOld : readLiveByte s aid off = some oldB) (hne : k ≠ off) :
    readLiveByte (writeLiveByteState s aid off b) aid k =
      readLiveByte s aid k := by
  dsimp only [readLiveByte] at hOld
  dsimp only [readLiveByte, writeLiveByteState, updateAllocBytes]
  rw [findAllocation_map_update_same aid
    (fun al => { al with bytes := spliceBytes al.bytes off [.init b none] })
    (fun _ => rfl) s.mem.allocations]
  cases hFind : findAllocation aid s.mem.allocations with
  | none =>
    rfl
  | some alloc =>
    rw [hFind] at hOld
    dsimp only [] at hOld
    cases hLive : alloc.live with
    | false =>
      rw [hLive] at hOld
      nomatch hOld
    | true =>
      rw [hLive] at hOld
      cases hGet : listGet? alloc.bytes off with
      | none =>
        rw [hGet] at hOld
        nomatch hOld
      | some _ =>
        have hlt : off < alloc.bytes.length := listGet_lt_length hGet
        dsimp only []
        rw [hLive]
        rw [listGet_splice_single_other alloc.bytes off k (.init b none)
          hlt hne]

private theorem listGet_listSet_case {α : Type} :
    ∀ (xs : List α) (i j : Nat) (v x : α),
      listGet? xs j = some x →
      listGet? (listSet xs i v) j =
        if Nat.beq i j then some v else some x
  | [], _, _, _, _, h => by nomatch h
  | _ :: _, 0, 0, _, _, _ => rfl
  | _ :: _, 0, _ + 1, _, _, h => h
  | _ :: _, _ + 1, 0, _, _, h => h
  | _ :: xs, i + 1, j + 1, v, x, h => listGet_listSet_case xs i j v x h

private theorem listGet_listSet_same {α : Type} :
    ∀ (xs : List α) (i : Nat) (v x : α),
      listGet? xs i = some x → listGet? (listSet xs i v) i = some v
  | [], _, _, _, h => by nomatch h
  | _ :: _, 0, _, _, _ => rfl
  | _ :: xs, i + 1, v, x, h => listGet_listSet_same xs i v x h

private theorem threadClocksMono_finishThreadState (s : ConcurrentState)
    (tid : ThreadId) (out : TerminalOut) :
    ThreadClocksMono s (finishThreadState s tid out) := by
  dsimp only [finishThreadState]
  cases hGet : listGet? s.threads tid with
  | none => exact threadClocksMono_refl s
  | some th0 =>
    intro t th ht
    have hLook := listGet_listSet_case s.threads tid t
      { th0 with frames := [], status := .finished out } th ht
    cases hb : Nat.beq tid t with
    | true =>
      have heq : tid = t := nat_eq_of_beq hb
      subst heq
      rw [hGet] at ht
      injection ht with hthEq
      subst hthEq
      dsimp only []
      rw [hLook, hb]
      exact ⟨{ th0 with frames := [], status := .finished out }, rfl,
        hbLeAux_refl _, hbLeAux_refl _⟩
    | false =>
      dsimp only []
      rw [hLook, hb]
      exact ⟨th, rfl, hbLeAux_refl _, hbLeAux_refl _⟩

private theorem listGet_finishThreadState_same (s : ConcurrentState)
    (tid : ThreadId) (out : TerminalOut) (th0 : ConcThreadState)
    (hGet : listGet? s.threads tid = some th0) :
    listGet? (finishThreadState s tid out).threads tid =
      some { th0 with frames := [], status := .finished out } := by
  dsimp only [finishThreadState]
  rw [hGet]
  exact listGet_listSet_same s.threads tid
    { th0 with frames := [], status := .finished out } th0 hGet

theorem applyFenceOrc11_acquire_syncs_hbCur (sGlobalSc : MoView)
    (th : ConcThreadState) (c : HbClock) (p : ThreadId × Nat)
    (hc : hbLe c (hbJoin th.hbClocks.hbCur th.hbClocks.hbFenceAcq) = true)
    (hp : hbPairLe p (hbJoin th.hbClocks.hbCur th.hbClocks.hbFenceAcq) = true) :
    ∃ th' sg',
      applyFenceOrc11 .acquire sGlobalSc th = .ok (th', sg') ∧
      hbLe c th'.hbClocks.hbCur = true ∧
      hbPairLe p th'.hbClocks.hbCur = true ∧
      hbLe th.hbClocks.hbCur th'.hbClocks.hbCur = true ∧
      hbLe th.hbClocks.hbFenceAcq th'.hbClocks.hbFenceAcq = true := by
  refine ⟨_, sGlobalSc, rfl, hc, hp,
    hbLeAux_join_left th.hbClocks.hbCur th.hbClocks.hbFenceAcq,
    hbLeAux_refl th.hbClocks.hbFenceAcq⟩

theorem applyNaWriteRange_one_ok_of_synced (tid : ThreadId) (hb : HbClock)
    (off : Nat) (ex : AllocConcExtra)
    (hw : hbPairLe (getCellClock ex off).naWrite hb = true)
    (hr : hbLe (getCellClock ex off).naRead hb = true)
    (hao : (getCellClock ex off).atomicOps = none) :
    ∃ ex', applyNaWriteRange tid hb off 1 ex = .ok ex' := by
  dsimp only [applyNaWriteRange, natLoop]
  rw [hw, hr, hao]
  exact ⟨_, rfl⟩

theorem applyNaReadRange_one_ok_of_synced (tid : ThreadId) (hb : HbClock)
    (off : Nat) (ex : AllocConcExtra)
    (hw : hbPairLe (getCellClock ex off).naWrite hb = true)
    (hao : (getCellClock ex off).atomicOps = none) :
    ∃ ex', applyNaReadRange tid hb off 1 ex = .ok ex' := by
  dsimp only [applyNaReadRange, natLoop]
  rw [hw, hao]
  exact ⟨_, rfl⟩

/-! ### `T3c` Unwind & Poisoning Helper Lemmas -/

private theorem lookupThreadUnwind_setThreadUnwind_same (tid : ThreadId)
    (u : ThreadUnwindState) :
    ∀ xs : List (ThreadId × ThreadUnwindState),
      lookupThreadUnwind tid (setThreadUnwind tid u xs) = u
  | [] => by
    dsimp only [setThreadUnwind, lookupThreadUnwind]
    rw [nat_beq_refl tid]
    rfl
  | (t, _) :: rest => by
    dsimp only [setThreadUnwind]
    cases hb : Nat.beq t tid with
    | true =>
      rw [ite_true_eq_true]
      dsimp only [lookupThreadUnwind]
      rw [nat_beq_refl tid]
      rfl
    | false =>
      rw [ite_false_eq_true]
      dsimp only [lookupThreadUnwind]
      rw [hb, ite_false_eq_true]
      exact lookupThreadUnwind_setThreadUnwind_same tid u rest

/-- `evalEnterPanicUnwind` from `panicDepth = 0` sets `threadIsPanicking` to
`true`. -/
theorem evalEnterPanicUnwind_sets_panicking (tls : TlsRuntimeState)
    (tid : ThreadId)
    (hDepth : (lookupThreadUnwind tid tls.unwind).panicDepth = 0) :
    ∃ tls',
      evalEnterPanicUnwind tls tid = .ok tls' ∧
      threadIsPanicking tls' tid = true := by
  dsimp only [evalEnterPanicUnwind]
  rw [hDepth]
  refine ⟨_, rfl, ?_⟩
  dsimp only [threadIsPanicking]
  rw [lookupThreadUnwind_setThreadUnwind_same]
  rfl

/-- When `threadIsPanicking tls tid = false`, `evalPoisonOnDropV2` is a no-op
for an active thread `tid`. -/
theorem evalPoisonOnDropV2_normal_noop (s : ConcurrentState)
    (tls : TlsRuntimeState) (tid : ThreadId) (aid : AllocId) (off : Nat)
    (fromTs toTs : DenseTime) (th : ConcThreadState)
    (hTh : listGet? s.threads tid = some th) (hAct : th.status = .active)
    (hNotPanic : threadIsPanicking tls tid = false) :
    evalPoisonOnDropV2 s tls tid aid off fromTs toTs =
      some (.step (s, tls, false)) := by
  dsimp only [evalPoisonOnDropV2]
  rw [hTh]
  dsimp only []
  rw [hAct]
  dsimp only []
  rw [hNotPanic]
  rfl

/-! ### `T3d` Open-World Modular Multi-Step Composition Machinery -/

theorem allVisConesHold_singleton (cone : VisCone) (s : ConcurrentState) :
    AllVisConesHold [cone] s ↔ cone.inv s := by
  constructor
  · intro h
    exact h cone (List.Mem.head [])
  · intro h c hc
    cases hc with
    | head => exact h
    | tail _ ht => nomatch ht

theorem allVisConesHold_pair (c1 c2 : VisCone) (s : ConcurrentState) :
    AllVisConesHold [c1, c2] s ↔ c1.inv s ∧ c2.inv s := by
  constructor
  · intro h
    exact ⟨h c1 (List.Mem.head _), h c2 (List.Mem.tail _ (List.Mem.head _))⟩
  · intro h c hc
    cases hc with
    | head => exact h.1
    | tail _ ht =>
      cases ht with
      | head => exact h.2
      | tail _ ht2 => nomatch ht2

private theorem list_mem_append_elim {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], _, h => Or.inr h
  | _ :: xs, ys, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head xs)
    | tail _ ht =>
      cases list_mem_append_elim (xs := xs) (ys := ys) ht with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem allVisConesHold_append {cs1 cs2 : List VisCone}
    {s : ConcurrentState} :
    AllVisConesHold (cs1 ++ cs2) s ↔
      AllVisConesHold cs1 s ∧ AllVisConesHold cs2 s := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left cs2 hc),
           fun c hc => h c (List.mem_append_right cs1 hc)⟩
  · intro h c hc
    cases list_mem_append_elim hc with
    | inl h1 => exact h.1 c h1
    | inr h2 => exact h.2 c h2

/-- Interleaved single-step relation choosing either `tid1` or `tid2`. -/
@[expose] def interleavedStep2
    (step1 step2 : ThreadId → ConcurrentState →
      StepResult ConcurrentState TerminalOut → Prop)
    (tid1 tid2 : ThreadId) (s : ConcurrentState)
    (res : StepResult ConcurrentState TerminalOut) : Prop :=
  step1 tid1 s res ∨ step2 tid2 s res

/-- Open-world modular multi-step soundness: if `c1` (on `tid1`) and `c2` (on
`tid2`) are well-formed, satisfy `OpenWorldModularSound c1 c2 tid1 tid2`, and
each thread's steps satisfy `ConcurrentStepSafeUnderContract` (preserving its
own `pre`), then EVERY finite interleaving `ConcReachesCore` preserves both
contracts' preconditions and all combined `VisCone` invariants. -/
theorem openWorld_modular_multi_step_sound
    (c1 c2 : ConcurrentFnContract) (tid1 tid2 : ThreadId)
    (step1 step2 : ThreadId → ConcurrentState →
      StepResult ConcurrentState TerminalOut → Prop)
    (hWf1 : ContractWellFormed c1 tid1)
    (hWf2 : ContractWellFormed c2 tid2)
    (hMod : OpenWorldModularSound c1 c2 tid1 tid2)
    (hSafe1 : ∀ s, c1.pre s tid1 → AllVisConesHold c1.cones s →
      ConcurrentStepSafeUnderContract step1 c1 tid1 s ∧
      ∀ s', step1 tid1 s (.step s') → c1.pre s' tid1)
    (hSafe2 : ∀ s, c2.pre s tid2 → AllVisConesHold c2.cones s →
      ConcurrentStepSafeUnderContract step2 c2 tid2 s ∧
      ∀ s', step2 tid2 s (.step s') → c2.pre s' tid2)
    {s₀ s : ConcurrentState}
    (hInit1 : c1.pre s₀ tid1 ∧ AllVisConesHold c1.cones s₀)
    (hInit2 : c2.pre s₀ tid2 ∧ AllVisConesHold c2.cones s₀)
    (hReach : ConcReachesCore (interleavedStep2 step1 step2 tid1 tid2) s₀ s) :
    c1.pre s tid1 ∧ c2.pre s tid2 ∧
      AllVisConesHold (c1.cones ++ c2.cones) s := by
  induction hReach with
  | refl =>
    exact ⟨hInit1.1, hInit2.1,
      allVisConesHold_append.mpr ⟨hInit1.2, hInit2.2⟩⟩
  | tail _ hStep ih =>
    let ⟨hPre1, hPre2, hCones⟩ := ih
    let ⟨hC1, hC2⟩ := allVisConesHold_append.mp hCones
    cases hStep with
    | inl hS1 =>
      let ⟨hSafeStep1, hPres1⟩ := hSafe1 _ hPre1 hC1
      let ⟨hGuar1, hC1', _⟩ := hSafeStep1 (.step _) hS1
      have hPre1' : c1.pre _ tid1 := hPres1 _ hS1
      have hRely2 : c2.rely tid2 _ _ := hMod.1 _ _ hGuar1
      have hPre2' : c2.pre _ tid2 := hWf2.2.2.1 _ _ hPre2 hRely2
      have hC2' : AllVisConesHold c2.cones _ := fun cone hc =>
        hWf2.2.2.2.2.2 cone hc _ _ (hC2 cone hc) hRely2
      exact ⟨hPre1', hPre2', allVisConesHold_append.mpr ⟨hC1', hC2'⟩⟩
    | inr hS2 =>
      let ⟨hSafeStep2, hPres2⟩ := hSafe2 _ hPre2 hC2
      let ⟨hGuar2, hC2', _⟩ := hSafeStep2 (.step _) hS2
      have hPre2' : c2.pre _ tid2 := hPres2 _ hS2
      have hRely1 : c1.rely tid1 _ _ := hMod.2 _ _ hGuar2
      have hPre1' : c1.pre _ tid1 := hWf1.2.2.1 _ _ hPre1 hRely1
      have hC1' : AllVisConesHold c1.cones _ := fun cone hc =>
        hWf1.2.2.2.2.2 cone hc _ _ (hC1 cone hc) hRely1
      exact ⟨hPre1', hPre2', allVisConesHold_append.mpr ⟨hC1', hC2'⟩⟩

/-! ## 1. `std::sync::Mutex<T>` (RAII + `-Cpanic=unwind` Poisoning) -/

/-- Encapsulated lock-word field `[0, 1)` of `std::sync::Mutex<T>`. -/
@[expose] noncomputable def stdMutexLockRange (ownerMod : VisModuleId)
    (aid : AllocId) : VisFieldRange :=
  { allocId := aid, offset := 0, size := 1, ownerModule := ownerMod }

/-- Encapsulated poison-flag field `[1, 2)` of `std::sync::Mutex<T>`. -/
@[expose] noncomputable def stdMutexPoisonRange (ownerMod : VisModuleId)
    (aid : AllocId) : VisFieldRange :=
  { allocId := aid, offset := 1, size := 1, ownerModule := ownerMod }

/-- Encapsulated invariant of `std::sync::Mutex<T>` at allocation `aid`:
live allocation with `lock` in `{0, 1}`, `poison` in `{0, 1}`, and whenever
unlocked (`lock = 0`) and unpoisoned (`poison = 0`), payload byte at offset `2`
satisfies `dataInv`. -/
@[expose] def stdMutexInv (aid : AllocId) (dataInv : UInt8 → Prop)
    (s : ConcurrentState) : Prop :=
  allocIsLive s aid ∧
  ∃ lockB poisonB dataB : UInt8,
    readLiveByte s aid 0 = some lockB ∧
    readLiveByte s aid 1 = some poisonB ∧
    readLiveByte s aid 2 = some dataB ∧
    (lockB = 0 ∨ lockB = 1) ∧
    (poisonB = 0 ∨ poisonB = 1) ∧
    (lockB = 0 → poisonB = 0 → dataInv dataB)

/-- Privacy cone of `std::sync::Mutex<T>` encapsulating lock and poison bytes.
-/
@[expose] noncomputable def stdMutexVisCone (ownerMod : VisModuleId)
    (aid : AllocId) (dataInv : UInt8 → Prop) : VisCone :=
  { ownerModule := ownerMod
    encapsulated := [stdMutexLockRange ownerMod aid,
                     stdMutexPoisonRange ownerMod aid]
    inv := stdMutexInv aid dataInv }

theorem stdMutexInv_of_allocSnapshotEq {aid : AllocId}
    {dataInv : UInt8 → Prop} {s s' : ConcurrentState}
    (hEq : allocSnapshotEq s s' aid) (h : stdMutexInv aid dataInv s) :
    stdMutexInv aid dataInv s' := by
  let ⟨hLive, lB, pB, dB, h0, h1, h2, hL, hP, hD⟩ := h
  refine ⟨allocIsLive_of_allocSnapshotEq hEq hLive, lB, pB, dB, ?_, ?_, ?_,
    hL, hP, hD⟩
  · rw [readLiveByte_of_allocSnapshotEq hEq]; exact h0
  · rw [readLiveByte_of_allocSnapshotEq hEq]; exact h1
  · rw [readLiveByte_of_allocSnapshotEq hEq]; exact h2

/-- Open-world `ConcurrentFnContract` for `std::sync::Mutex<T>`:
- `postNormal`: unlocked (`0`), unpoisoned (`0`), `dataInv` holds.
- `postUnwind`: unlocked (`0`), poisoned (`1`), `stdMutexInv` holds. -/
@[expose] noncomputable def stdMutexContract (ownerMod : VisModuleId)
    (aid : AllocId) (dataInv : UInt8 → Prop) : ConcurrentFnContract :=
  { ownerModule := ownerMod
    cones := [stdMutexVisCone ownerMod aid dataInv]
    pre := fun s _ => stdMutexInv aid dataInv s
    rely := fun _ s s' => allocAndExtraEq s s' aid ∧ ThreadClocksMono s s'
    guar := fun _ s s' =>
      stdMutexInv aid dataInv s' ∧
      otherAllocsAndExtrasUnchanged s s' aid ∧
      ThreadClocksMono s s'
    postNormal := fun s _ =>
      stdMutexInv aid dataInv s ∧
      readLiveByte s aid 0 = some 0 ∧
      readLiveByte s aid 1 = some 0 ∧
      ∃ d, readLiveByte s aid 2 = some d ∧ dataInv d
    postUnwind := fun s _ =>
      stdMutexInv aid dataInv s ∧
      readLiveByte s aid 0 = some 0 ∧
      readLiveByte s aid 1 = some 1 }

theorem stdMutexContract_wellFormed (ownerMod : VisModuleId) (aid : AllocId)
    (dataInv : UInt8 → Prop) (tid : ThreadId) :
    ContractWellFormed (stdMutexContract ownerMod aid dataInv) tid := by
  refine ⟨fun s => ⟨allocAndExtraEq_refl s aid, threadClocksMono_refl s⟩,
    fun _ _ _ h12 h23 =>
      ⟨allocAndExtraEq_trans h12.1 h23.1,
       threadClocksMono_trans h12.2 h23.2⟩,
    ?_, ?_, ?_, ?_⟩
  · intro s s' hPre hRely
    exact stdMutexInv_of_allocSnapshotEq hRely.1.1 hPre
  · intro s s' hPost hRely
    let ⟨hInv, h0, h1, d, h2, hD⟩ := hPost
    refine ⟨stdMutexInv_of_allocSnapshotEq hRely.1.1 hInv,
      ?_, ?_, d, ?_, hD⟩
    · rw [readLiveByte_of_allocSnapshotEq hRely.1.1]; exact h0
    · rw [readLiveByte_of_allocSnapshotEq hRely.1.1]; exact h1
    · rw [readLiveByte_of_allocSnapshotEq hRely.1.1]; exact h2
  · intro s s' hPost hRely
    let ⟨hInv, h0, h1⟩ := hPost
    refine ⟨stdMutexInv_of_allocSnapshotEq hRely.1.1 hInv, ?_, ?_⟩
    · rw [readLiveByte_of_allocSnapshotEq hRely.1.1]; exact h0
    · rw [readLiveByte_of_allocSnapshotEq hRely.1.1]; exact h1
  · intro cone hc s s' hInv hRely
    cases hc with
    | head => exact stdMutexInv_of_allocSnapshotEq hRely.1.1 hInv
    | tail _ ht => nomatch ht

/-- Negative mutant: external caller (`callerMod != ownerMod`) touching either
the lock word (`offset 0`) or the poison flag (`offset 1`) fails
`accessRespectsVisCone` and `accessesRespectVisCone`. -/
theorem stdMutex_visCone_blocks_external_lock_tamper
    (ownerMod callerMod : VisModuleId) (aid : AllocId)
    (dataInv : UInt8 → Prop) (k : MemAccessKind)
    (hne : callerMod ≠ ownerMod) :
    accessRespectsVisCone callerMod (stdMutexVisCone ownerMod aid dataInv)
        { kind := k, allocId := aid, offset := 0, size := 1 } = false ∧
    accessRespectsVisCone callerMod (stdMutexVisCone ownerMod aid dataInv)
        { kind := k, allocId := aid, offset := 1, size := 1 } = false ∧
    accessesRespectVisCone callerMod (stdMutexVisCone ownerMod aid dataInv)
        [{ kind := k, allocId := aid, offset := 0, size := 1 }] = false := by
  have hNeB : Nat.beq callerMod ownerMod = false := nat_beq_false_of_ne hne
  have hAid : Nat.beq aid aid = true := nat_beq_refl aid
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [accessRespectsVisCone, stdMutexVisCone, stdMutexLockRange,
      stdMutexPoisonRange, List.any, rangeOverlaps]
    rw [hNeB, hAid]
    rfl
  · dsimp only [accessRespectsVisCone, stdMutexVisCone, stdMutexLockRange,
      stdMutexPoisonRange, List.any, rangeOverlaps]
    rw [hNeB, hAid]
    rfl
  · dsimp only [accessesRespectVisCone, List.all, accessRespectsVisCone,
      stdMutexVisCone, stdMutexLockRange, stdMutexPoisonRange, List.any,
      rangeOverlaps]
    rw [hNeB, hAid]
    rfl

/-- Operational step relation for `std::sync::MutexGuard::drop` covering BOTH
normal return (`threadIsPanicking = false`: restore `dataInv`, keep `poison=0`,
unlock `lock=0`) and `-Cpanic=unwind` poisoning (`threadIsPanicking = true`:
commit `poison=1` and unlock `lock=0`, linked to `evalEnterPanicUnwind`). -/
@[expose] def stdMutexGuardDropStep (aid : AllocId) (dataInv : UInt8 → Prop)
    (tls : TlsRuntimeState) (tid : ThreadId) (s : ConcurrentState)
    (res : StepResult ConcurrentState TerminalOut) : Prop :=
  (threadIsPanicking tls tid = false ∧
    readLiveByte s aid 0 = some 1 ∧
    readLiveByte s aid 1 = some 0 ∧
    ∃ d, readLiveByte s aid 2 = some d ∧ dataInv d ∧
      res = .step (finishThreadState (writeLiveByteState s aid 0 0) tid
        (.returned { ret := .unit }))) ∨
  (threadIsPanicking tls tid = true ∧
    readLiveByte s aid 0 = some 1 ∧
    (∃ pB, readLiveByte s aid 1 = some pB) ∧
    (∃ dB, readLiveByte s aid 2 = some dB) ∧
    res = .step (finishThreadState
      (writeLiveByteState (writeLiveByteState s aid 1 1) aid 0 0) tid
      (.unwound ⟨[]⟩)))

/-- Concrete non-vacuous `T3c` unwind state witnessing `evalEnterPanicUnwind`
and `evalPoisonOnDropV2` writing `poison = 1` with `Ordering::Release`. -/
@[expose] noncomputable def stdMutexDemoState : ConcurrentState :=
  let alloc : Allocation :=
    { allocId := 1, alignLog2 := 0, mutability := .mut
      bytes := [.init 1 none, .init 0 none, .init 9 none], live := true }
  let mem0 : MemoryState := { nextAllocId := 2, allocations := [alloc] }
  { mem := mem0
    callerMem := ⟨[]⟩
    concExtras := syncExtrasWithMem mem0 []
    threads := [initConcThreadState 0 []]
    sGlobalSc := []
    futexTable := [] }

/-- Positive soundness theorem for `std::sync::Mutex<T>`:
1. `ContractWellFormed` holds.
2. Both normal drop (`threadIsPanicking = false`) and `-Cpanic=unwind` drop
   (`evalEnterPanicUnwind` -> `threadIsPanicking = true`) satisfy
   `ConcurrentStepSafeUnderContract`, preserving `stdMutexVisCone.inv` and
   establishing `postNormal` / `postUnwind`.
3. Concrete `T3c` witness: `evalEnterPanicUnwind` flips `threadIsPanicking` to
   `true` and `evalPoisonOnDropV2` commits `poison = 1` into memory. -/
theorem stdMutex_normal_and_unwind_contract_sound (ownerMod : VisModuleId)
    (aid : AllocId) (dataInv : UInt8 → Prop) (tls : TlsRuntimeState)
    (tid : ThreadId) :
    ContractWellFormed (stdMutexContract ownerMod aid dataInv) tid ∧
    (∀ s, stdMutexInv aid dataInv s →
      ConcurrentStepSafeUnderContract
        (stdMutexGuardDropStep aid dataInv tls)
        (stdMutexContract ownerMod aid dataInv) tid s) ∧
    (∃ tls1 sPoisoned,
      evalEnterPanicUnwind emptyTlsRuntimeState 0 = .ok tls1 ∧
      threadIsPanicking tls1 0 = true ∧
      evalPoisonOnDropV2 stdMutexDemoState tls1 0 1 1
        (.pos (.right .mid)) (.pos (.right (.right .mid))) =
          some (.step (sPoisoned, tls1, true)) ∧
      readLiveByte sPoisoned 1 1 = some 1) := by
  refine ⟨stdMutexContract_wellFormed ownerMod aid dataInv tid, ?_, ?_⟩
  · intro s hInv res hStep
    cases hStep with
    | inl hNorm =>
      let ⟨_, h0, h1, d, h2, hD, hRes⟩ := hNorm
      subst hRes
      have hMemEq : ∀ (st : ConcurrentState) (o : TerminalOut),
          (finishThreadState st tid o).mem = st.mem := by
        intro st o
        dsimp only [finishThreadState]
        cases listGet? st.threads tid with
        | none => rfl
        | some _ => rfl
      have hExEq : ∀ (st : ConcurrentState) (o : TerminalOut),
          (finishThreadState st tid o).concExtras = st.concExtras := by
        intro st o
        dsimp only [finishThreadState]
        cases listGet? st.threads tid with
        | none => rfl
        | some _ => rfl
      have hSnap : allocSnapshotEq (writeLiveByteState s aid 0 0)
          (finishThreadState (writeLiveByteState s aid 0 0) tid
            (.returned { ret := .unit })) aid := by
        dsimp only [allocSnapshotEq]
        rw [hMemEq]
      have h0' : readLiveByte (writeLiveByteState s aid 0 0) aid 0 = some 0 :=
        readLiveByte_writeLiveByte_same 0 h0
      have h1' : readLiveByte (writeLiveByteState s aid 0 0) aid 1 =
          some 0 := by
        rw [readLiveByte_writeLiveByte_other_off 0 h0 (fun h => by nomatch h)]
        exact h1
      have h2' : readLiveByte (writeLiveByteState s aid 0 0) aid 2 =
          some d := by
        rw [readLiveByte_writeLiveByte_other_off 0 h0 (fun h => by nomatch h)]
        exact h2
      have hInvW : stdMutexInv aid dataInv (writeLiveByteState s aid 0 0) :=
        ⟨allocIsLive_writeLiveByte hInv.1, 0, 0, d, h0', h1', h2',
          Or.inl rfl, Or.inl rfl, fun _ _ => hD⟩
      have hInvF : stdMutexInv aid dataInv
          (finishThreadState (writeLiveByteState s aid 0 0) tid
            (.returned { ret := .unit })) :=
        stdMutexInv_of_allocSnapshotEq hSnap hInvW
      have hOther : otherAllocsAndExtrasUnchanged s
          (finishThreadState (writeLiveByteState s aid 0 0) tid
            (.returned { ret := .unit })) aid := by
        intro a hne
        have hW := otherAllocsAndExtrasUnchanged_writeLiveByte s aid 0 0 a hne
        refine ⟨?_, ?_⟩
        · dsimp only [allocSnapshotEq]
          rw [hMemEq]
          exact hW.1
        · rw [hExEq]
          exact hW.2
      have hMono : ThreadClocksMono s
          (finishThreadState (writeLiveByteState s aid 0 0) tid
            (.returned { ret := .unit })) :=
        threadClocksMono_finishThreadState (writeLiveByteState s aid 0 0) tid _
      refine ⟨⟨hInvF, hOther, hMono⟩,
        (allVisConesHold_singleton _ _).mpr hInvF, ?_⟩
      dsimp only [ConcurrentThreadOutcomeMatches]
      cases hTh : listGet? s.threads tid with
      | none =>
        have hTh' : listGet?
            (finishThreadState (writeLiveByteState s aid 0 0) tid
              (.returned { ret := .unit })).threads tid = none := by
          dsimp only [finishThreadState, writeLiveByteState]
          rw [hTh]
          exact hTh
        rw [hTh']
        exact True.intro
      | some th0 =>
        have hThW : listGet? (writeLiveByteState s aid 0 0).threads tid =
            some th0 := hTh
        rw [listGet_finishThreadState_same _ tid _ th0 hThW]
        refine ⟨hInvF, ?_, ?_, d, ?_, hD⟩
        · rw [readLiveByte_of_allocSnapshotEq hSnap]; exact h0'
        · rw [readLiveByte_of_allocSnapshotEq hSnap]; exact h1'
        · rw [readLiveByte_of_allocSnapshotEq hSnap]; exact h2'
    | inr hUnw =>
      let ⟨_, h0, ⟨_, h1⟩, ⟨dB, h2⟩, hRes⟩ := hUnw
      subst hRes
      let s1 := writeLiveByteState s aid 1 1
      let s2 := writeLiveByteState s1 aid 0 0
      let s3 := finishThreadState s2 tid (.unwound ⟨[]⟩)
      have hMemEq : s3.mem = s2.mem := by
        dsimp only [s3, finishThreadState]
        cases listGet? s2.threads tid with
        | none => rfl
        | some _ => rfl
      have hExEq : s3.concExtras = s2.concExtras := by
        dsimp only [s3, finishThreadState]
        cases listGet? s2.threads tid with
        | none => rfl
        | some _ => rfl
      have hSnap : allocSnapshotEq s2 s3 aid := by
        dsimp only [allocSnapshotEq]
        rw [hMemEq]
      have h1_s1 : readLiveByte s1 aid 1 = some 1 :=
        readLiveByte_writeLiveByte_same 1 h1
      have h0_s1 : readLiveByte s1 aid 0 = some 1 := by
        rw [readLiveByte_writeLiveByte_other_off 1 h1 (fun h => by nomatch h)]
        exact h0
      have h2_s1 : readLiveByte s1 aid 2 = some dB := by
        rw [readLiveByte_writeLiveByte_other_off 1 h1 (fun h => by nomatch h)]
        exact h2
      have h0_s2 : readLiveByte s2 aid 0 = some 0 :=
        readLiveByte_writeLiveByte_same 0 h0_s1
      have h1_s2 : readLiveByte s2 aid 1 = some 1 := by
        rw [readLiveByte_writeLiveByte_other_off 0 h0_s1
          (fun h => by nomatch h)]
        exact h1_s1
      have h2_s2 : readLiveByte s2 aid 2 = some dB := by
        rw [readLiveByte_writeLiveByte_other_off 0 h0_s1
          (fun h => by nomatch h)]
        exact h2_s1
      have hInv2 : stdMutexInv aid dataInv s2 :=
        ⟨allocIsLive_writeLiveByte (allocIsLive_writeLiveByte hInv.1),
         0, 1, dB, h0_s2, h1_s2, h2_s2, Or.inl rfl, Or.inr rfl,
         fun _ hp0 => by nomatch hp0⟩
      have hInv3 : stdMutexInv aid dataInv s3 :=
        stdMutexInv_of_allocSnapshotEq hSnap hInv2
      have hOther : otherAllocsAndExtrasUnchanged s s3 aid := by
        intro a hne
        have hW1 := otherAllocsAndExtrasUnchanged_writeLiveByte s aid 1 1 a hne
        have hW2 := otherAllocsAndExtrasUnchanged_writeLiveByte s1 aid 0 0 a hne
        have hW12 := allocAndExtraEq_trans hW1 hW2
        refine ⟨?_, ?_⟩
        · dsimp only [allocSnapshotEq]
          rw [hMemEq]
          exact hW12.1
        · rw [hExEq]
          exact hW12.2
      have hMono : ThreadClocksMono s s3 :=
        threadClocksMono_finishThreadState s2 tid (.unwound ⟨[]⟩)
      refine ⟨⟨hInv3, hOther, hMono⟩,
        (allVisConesHold_singleton _ _).mpr hInv3, ?_⟩
      dsimp only [ConcurrentThreadOutcomeMatches]
      cases hTh : listGet? s.threads tid with
      | none =>
        have hTh' : listGet? s3.threads tid = none := by
          dsimp only [s3, finishThreadState, s2, s1, writeLiveByteState]
          rw [hTh]
          exact hTh
        rw [hTh']
        exact True.intro
      | some th0 =>
        have hTh2 : listGet? s2.threads tid = some th0 := hTh
        rw [listGet_finishThreadState_same s2 tid (.unwound ⟨[]⟩) th0 hTh2]
        refine ⟨hInv3, ?_, ?_⟩
        · rw [readLiveByte_of_allocSnapshotEq hSnap]; exact h0_s2
        · rw [readLiveByte_of_allocSnapshotEq hSnap]; exact h1_s2
  · refine ⟨{ slots := []
              unwind := [(0, { panicDepth := 1, caughtCount := 0 })] },
      _, rfl, rfl, rfl, rfl⟩

/-- Unchecked `get_mut` mutant transition that clears `lock := 0` without
verifying `lock = 0` or poisoning, ignoring a `mem::forget(guard)` leak. -/
@[expose] def stdMutexUncheckedGetMutStep (aid : AllocId)
    (s s' : ConcurrentState) : Prop :=
  s' = writeLiveByteState s aid 0 0

/-- Negative mutant: leaking `MutexGuard` via `mem::forget(guard)` leaves
`lock = 1` (with `poison = 0` and mid-mutation data violating `dataInv`), which
still satisfies `stdMutexVisCone.inv` while refuting `GuardCleanAt`, so an
unchecked `get_mut` transition resetting `lock := 0` falsifies
`VisConePreservedByStep`. -/
theorem stdMutex_forget_guard_get_mut_mutant_rejected (ownerMod : VisModuleId)
    (aid : AllocId) :
    ¬ VisConePreservedByStep (stdMutexUncheckedGetMutStep aid)
        (stdMutexVisCone ownerMod aid (fun d => d = 42)) ∧
    ∀ (V : Type) (vm : Anneal.WeakMem.ClockViewModel V)
      (id level : Nat) (v : V)
      (m : Anneal.PTree.PTree Anneal.WeakMem.GuardSlot),
      (Anneal.WeakMem.mustRelease vm id level).holds v m →
      ¬ Anneal.WeakMem.GuardCleanAt m id := by
  refine ⟨?_, fun _ _ _ _ _ _ h =>
    Anneal.WeakMem.mustRelease_refutes_clean_exit h⟩
  intro hPres
  let allocLeaked : Allocation :=
    { allocId := aid, alignLog2 := 0, mutability := .mut
      bytes := [.init 1 none, .init 0 none, .init 99 none], live := true }
  let sLeaked : ConcurrentState :=
    { mem := { nextAllocId := aid + 1, allocations := [allocLeaked] }
      callerMem := ⟨[]⟩
      concExtras := []
      threads := [initConcThreadState 0 []]
      sGlobalSc := []
      futexTable := [] }
  have hFind : findAllocation aid sLeaked.mem.allocations =
      some allocLeaked := by
    dsimp only [sLeaked, findAllocation, allocLeaked]
    rw [nat_beq_refl aid]
    rfl
  have h0 : readLiveByte sLeaked aid 0 = some 1 := by
    dsimp only [readLiveByte]; rw [hFind]; rfl
  have h1 : readLiveByte sLeaked aid 1 = some 0 := by
    dsimp only [readLiveByte]; rw [hFind]; rfl
  have h2 : readLiveByte sLeaked aid 2 = some 99 := by
    dsimp only [readLiveByte]; rw [hFind]; rfl
  have hInvLeaked : (stdMutexVisCone ownerMod aid (fun d => d = 42)).inv
      sLeaked :=
    ⟨⟨allocLeaked, hFind, rfl⟩, 1, 0, 99, h0, h1, h2,
     Or.inr rfl, Or.inl rfl, fun h10 _ => by nomatch h10⟩
  have hInvAfter :=
    hPres sLeaked (writeLiveByteState sLeaked aid 0 0) hInvLeaked rfl
  let ⟨_, lB, pB, dB, ha0, ha1, ha2, _, _, hData⟩ := hInvAfter
  have h0' : readLiveByte (writeLiveByteState sLeaked aid 0 0) aid 0 = some 0 :=
    readLiveByte_writeLiveByte_same 0 h0
  have h1' : readLiveByte (writeLiveByteState sLeaked aid 0 0) aid 1 =
      some 0 := by
    rw [readLiveByte_writeLiveByte_other_off 0 h0 (fun h => by nomatch h)]
    exact h1
  have h2' : readLiveByte (writeLiveByteState sLeaked aid 0 0) aid 2 =
      some 99 := by
    rw [readLiveByte_writeLiveByte_other_off 0 h0 (fun h => by nomatch h)]
    exact h2
  rw [h0'] at ha0
  rw [h1'] at ha1
  rw [h2'] at ha2
  injection ha0 with hl
  injection ha1 with hp
  injection ha2 with hd
  have h99 : (99 : UInt8) = 42 := by
    rw [hd]
    exact hData hl.symm hp.symm
  nomatch h99

/-! ## 2. `std::sync::nonpoison::Mutex<T>` (RAII Without Poisoning) -/

/-- Encapsulated lock-word field `[0, 1)` of `std::sync::nonpoison::Mutex<T>`.
-/
@[expose] noncomputable def nonpoisonMutexLockRange (ownerMod : VisModuleId)
    (aid : AllocId) : VisFieldRange :=
  { allocId := aid, offset := 0, size := 1, ownerModule := ownerMod }

/-- Encapsulated invariant of `std::sync::nonpoison::Mutex<T>`: live allocation
with `lock ∈ {0, 1}` at offset `0` and payload at offset `1` (no poison bit),
where `lock = 0 → dataInv data`. -/
@[expose] def nonpoisonMutexInv (aid : AllocId) (dataInv : UInt8 → Prop)
    (s : ConcurrentState) : Prop :=
  allocIsLive s aid ∧
  ∃ lockB dataB : UInt8,
    readLiveByte s aid 0 = some lockB ∧
    readLiveByte s aid 1 = some dataB ∧
    (lockB = 0 ∨ lockB = 1) ∧
    (lockB = 0 → dataInv dataB)

/-- Privacy cone of `std::sync::nonpoison::Mutex<T>`. -/
@[expose] noncomputable def nonpoisonMutexVisCone (ownerMod : VisModuleId)
    (aid : AllocId) (dataInv : UInt8 → Prop) : VisCone :=
  { ownerModule := ownerMod
    encapsulated := [nonpoisonMutexLockRange ownerMod aid]
    inv := nonpoisonMutexInv aid dataInv }

theorem nonpoisonMutexInv_of_allocSnapshotEq {aid : AllocId}
    {dataInv : UInt8 → Prop} {s s' : ConcurrentState}
    (hEq : allocSnapshotEq s s' aid) (h : nonpoisonMutexInv aid dataInv s) :
    nonpoisonMutexInv aid dataInv s' := by
  let ⟨hLive, lB, dB, h0, h1, hL, hD⟩ := h
  refine ⟨allocIsLive_of_allocSnapshotEq hEq hLive, lB, dB, ?_, ?_, hL, hD⟩
  · rw [readLiveByte_of_allocSnapshotEq hEq]; exact h0
  · rw [readLiveByte_of_allocSnapshotEq hEq]; exact h1

/-- Open-world `ConcurrentFnContract` for `std::sync::nonpoison::Mutex<T>`:
BOTH `postNormal` and `postUnwind` restore unlocked state (`lock = 0`) and
preserve `dataInv` without setting any poison bit. -/
@[expose] noncomputable def nonpoisonMutexContract (ownerMod : VisModuleId)
    (aid : AllocId) (dataInv : UInt8 → Prop) : ConcurrentFnContract :=
  { ownerModule := ownerMod
    cones := [nonpoisonMutexVisCone ownerMod aid dataInv]
    pre := fun s _ => nonpoisonMutexInv aid dataInv s
    rely := fun _ s s' => allocAndExtraEq s s' aid ∧ ThreadClocksMono s s'
    guar := fun _ s s' =>
      nonpoisonMutexInv aid dataInv s' ∧
      otherAllocsAndExtrasUnchanged s s' aid ∧
      ThreadClocksMono s s'
    postNormal := fun s _ =>
      nonpoisonMutexInv aid dataInv s ∧
      readLiveByte s aid 0 = some 0 ∧
      ∃ d, readLiveByte s aid 1 = some d ∧ dataInv d
    postUnwind := fun s _ =>
      nonpoisonMutexInv aid dataInv s ∧
      readLiveByte s aid 0 = some 0 ∧
      ∃ d, readLiveByte s aid 1 = some d ∧ dataInv d }

theorem nonpoisonMutexContract_wellFormed (ownerMod : VisModuleId)
    (aid : AllocId) (dataInv : UInt8 → Prop) (tid : ThreadId) :
    ContractWellFormed (nonpoisonMutexContract ownerMod aid dataInv) tid := by
  refine ⟨fun s => ⟨allocAndExtraEq_refl s aid, threadClocksMono_refl s⟩,
    fun _ _ _ h12 h23 =>
      ⟨allocAndExtraEq_trans h12.1 h23.1,
       threadClocksMono_trans h12.2 h23.2⟩,
    ?_, ?_, ?_, ?_⟩
  · intro s s' hPre hRely
    exact nonpoisonMutexInv_of_allocSnapshotEq hRely.1.1 hPre
  · intro s s' hPost hRely
    let ⟨hInv, h0, d, h1, hD⟩ := hPost
    refine ⟨nonpoisonMutexInv_of_allocSnapshotEq hRely.1.1 hInv,
      ?_, d, ?_, hD⟩
    · rw [readLiveByte_of_allocSnapshotEq hRely.1.1]; exact h0
    · rw [readLiveByte_of_allocSnapshotEq hRely.1.1]; exact h1
  · intro s s' hPost hRely
    let ⟨hInv, h0, d, h1, hD⟩ := hPost
    refine ⟨nonpoisonMutexInv_of_allocSnapshotEq hRely.1.1 hInv,
      ?_, d, ?_, hD⟩
    · rw [readLiveByte_of_allocSnapshotEq hRely.1.1]; exact h0
    · rw [readLiveByte_of_allocSnapshotEq hRely.1.1]; exact h1
  · intro cone hc s s' hInv hRely
    cases hc with
    | head => exact nonpoisonMutexInv_of_allocSnapshotEq hRely.1.1 hInv
    | tail _ ht => nomatch ht

/-- Operational guard-drop transition for `std::sync::nonpoison::Mutex<T>`:
both normal exit and unwind unlock (`lock := 0`) with `dataInv` restored. -/
@[expose] def nonpoisonMutexDropStep (aid : AllocId) (dataInv : UInt8 → Prop)
    (tls : TlsRuntimeState) (tid : ThreadId) (s : ConcurrentState)
    (res : StepResult ConcurrentState TerminalOut) : Prop :=
  readLiveByte s aid 0 = some 1 ∧
  ∃ d, readLiveByte s aid 1 = some d ∧ dataInv d ∧
    ((threadIsPanicking tls tid = false ∧
      res = .step (finishThreadState (writeLiveByteState s aid 0 0) tid
        (.returned { ret := .unit }))) ∨
     (threadIsPanicking tls tid = true ∧
      res = .step (finishThreadState (writeLiveByteState s aid 0 0) tid
        (.unwound ⟨[]⟩))))

/-- Positive theorem for `std::sync::nonpoison::Mutex<T>`:
1. `ContractWellFormed` holds.
2. Both normal drop and panic-unwind drop satisfy
   `ConcurrentStepSafeUnderContract` (restoring `lock = 0` and `dataInv`).
3. From ANY `postUnwind` state, the mutex is immediately usable and
   re-acquirable (`lock := 1` preserves `nonpoisonMutexVisCone.inv`). -/
theorem nonpoisonMutex_unwind_restores_usable_lock (ownerMod : VisModuleId)
    (aid : AllocId) (dataInv : UInt8 → Prop) (tls : TlsRuntimeState)
    (tid : ThreadId) :
    ContractWellFormed (nonpoisonMutexContract ownerMod aid dataInv) tid ∧
    (∀ s, nonpoisonMutexInv aid dataInv s →
      ConcurrentStepSafeUnderContract
        (nonpoisonMutexDropStep aid dataInv tls)
        (nonpoisonMutexContract ownerMod aid dataInv) tid s) ∧
    (∀ s, (nonpoisonMutexContract ownerMod aid dataInv).postUnwind s tid →
      (nonpoisonMutexVisCone ownerMod aid dataInv).inv
        (writeLiveByteState s aid 0 1) ∧
      readLiveByte (writeLiveByteState s aid 0 1) aid 0 = some 1) := by
  refine ⟨nonpoisonMutexContract_wellFormed ownerMod aid dataInv tid,
    ?_, ?_⟩
  · intro s hInv res hStep
    let ⟨h0, d, h1, hD, hBranch⟩ := hStep
    have h0' : readLiveByte (writeLiveByteState s aid 0 0) aid 0 = some 0 :=
      readLiveByte_writeLiveByte_same 0 h0
    have h1' : readLiveByte (writeLiveByteState s aid 0 0) aid 1 = some d := by
      rw [readLiveByte_writeLiveByte_other_off 0 h0 (fun h => by nomatch h)]
      exact h1
    have hInvW : nonpoisonMutexInv aid dataInv (writeLiveByteState s aid 0 0) :=
      ⟨allocIsLive_writeLiveByte hInv.1, 0, d, h0', h1', Or.inl rfl,
       fun _ => hD⟩
    have hMemEq : ∀ (st : ConcurrentState) (o : TerminalOut),
        (finishThreadState st tid o).mem = st.mem := by
      intro st o
      dsimp only [finishThreadState]
      cases listGet? st.threads tid with
      | none => rfl
      | some _ => rfl
    have hExEq : ∀ (st : ConcurrentState) (o : TerminalOut),
        (finishThreadState st tid o).concExtras = st.concExtras := by
      intro st o
      dsimp only [finishThreadState]
      cases listGet? st.threads tid with
      | none => rfl
      | some _ => rfl
    cases hBranch with
    | inl hNorm =>
      let ⟨_, hRes⟩ := hNorm
      subst hRes
      let sF := finishThreadState (writeLiveByteState s aid 0 0) tid
        (.returned { ret := .unit })
      have hSnap : allocSnapshotEq (writeLiveByteState s aid 0 0) sF aid := by
        dsimp only [allocSnapshotEq, sF]
        rw [hMemEq]
      have hInvF : nonpoisonMutexInv aid dataInv sF :=
        nonpoisonMutexInv_of_allocSnapshotEq hSnap hInvW
      have hOther : otherAllocsAndExtrasUnchanged s sF aid := by
        intro a hne
        have hW := otherAllocsAndExtrasUnchanged_writeLiveByte s aid 0 0 a hne
        refine ⟨?_, ?_⟩
        · dsimp only [allocSnapshotEq, sF]; rw [hMemEq]; exact hW.1
        · dsimp only [sF]; rw [hExEq]; exact hW.2
      refine ⟨⟨hInvF, hOther,
          threadClocksMono_finishThreadState (writeLiveByteState s aid 0 0) tid
            (.returned { ret := .unit })⟩,
        (allVisConesHold_singleton _ _).mpr hInvF, ?_⟩
      dsimp only [ConcurrentThreadOutcomeMatches]
      cases hTh : listGet? s.threads tid with
      | none =>
        have hTh' : listGet? sF.threads tid = none := by
          dsimp only [sF, finishThreadState, writeLiveByteState]
          rw [hTh]
          exact hTh
        rw [hTh']
        exact True.intro
      | some th0 =>
        have hThW : listGet? (writeLiveByteState s aid 0 0).threads tid =
            some th0 := hTh
        rw [listGet_finishThreadState_same (writeLiveByteState s aid 0 0) tid
          (.returned { ret := .unit }) th0 hThW]
        refine ⟨hInvF, ?_, d, ?_, hD⟩
        · rw [readLiveByte_of_allocSnapshotEq hSnap]; exact h0'
        · rw [readLiveByte_of_allocSnapshotEq hSnap]; exact h1'
    | inr hUnw =>
      let ⟨_, hRes⟩ := hUnw
      subst hRes
      let sF := finishThreadState (writeLiveByteState s aid 0 0) tid
        (.unwound ⟨[]⟩)
      have hSnap : allocSnapshotEq (writeLiveByteState s aid 0 0) sF aid := by
        dsimp only [allocSnapshotEq, sF]
        rw [hMemEq]
      have hInvF : nonpoisonMutexInv aid dataInv sF :=
        nonpoisonMutexInv_of_allocSnapshotEq hSnap hInvW
      have hOther : otherAllocsAndExtrasUnchanged s sF aid := by
        intro a hne
        have hW := otherAllocsAndExtrasUnchanged_writeLiveByte s aid 0 0 a hne
        refine ⟨?_, ?_⟩
        · dsimp only [allocSnapshotEq, sF]; rw [hMemEq]; exact hW.1
        · dsimp only [sF]; rw [hExEq]; exact hW.2
      refine ⟨⟨hInvF, hOther,
          threadClocksMono_finishThreadState (writeLiveByteState s aid 0 0) tid
            (.unwound ⟨[]⟩)⟩,
        (allVisConesHold_singleton _ _).mpr hInvF, ?_⟩
      dsimp only [ConcurrentThreadOutcomeMatches]
      cases hTh : listGet? s.threads tid with
      | none =>
        have hTh' : listGet? sF.threads tid = none := by
          dsimp only [sF, finishThreadState, writeLiveByteState]
          rw [hTh]
          exact hTh
        rw [hTh']
        exact True.intro
      | some th0 =>
        have hThW : listGet? (writeLiveByteState s aid 0 0).threads tid =
            some th0 := hTh
        rw [listGet_finishThreadState_same (writeLiveByteState s aid 0 0) tid
          (.unwound ⟨[]⟩) th0 hThW]
        refine ⟨hInvF, ?_, d, ?_, hD⟩
        · rw [readLiveByte_of_allocSnapshotEq hSnap]; exact h0'
        · rw [readLiveByte_of_allocSnapshotEq hSnap]; exact h1'
  · intro s hPostU
    let ⟨hInv, h0, d, h1, _⟩ := hPostU
    have h0' : readLiveByte (writeLiveByteState s aid 0 1) aid 0 = some 1 :=
      readLiveByte_writeLiveByte_same 1 h0
    have h1' : readLiveByte (writeLiveByteState s aid 0 1) aid 1 = some d := by
      rw [readLiveByte_writeLiveByte_other_off 1 h0 (fun h => by nomatch h)]
      exact h1
    exact ⟨⟨allocIsLive_writeLiveByte hInv.1, 1, d, h0', h1', Or.inr rfl,
      fun h10 => by nomatch h10⟩, h0'⟩

/-- Buggy unwind step failing to unlock (`lock` remains `1` on `.unwound`). -/
@[expose] def nonpoisonUnreleasedUnwindStep (tid : ThreadId)
    (s : ConcurrentState)
    (res : StepResult ConcurrentState TerminalOut) : Prop :=
  res = .step (finishThreadState s tid (.unwound ⟨[]⟩))

/-- Buggy unwind step unlocking (`lock := 0`) without restoring `dataInv`. -/
@[expose] def nonpoisonCorruptUnwindStep (aid : AllocId)
    (s s' : ConcurrentState) : Prop :=
  s' = writeLiveByteState s aid 0 0

/-- Negative mutant for `std::sync::nonpoison::Mutex<T>`:
1. Failing to unlock during unwind (`lock = 1` on `.unwound`) violates
   `postUnwind` under `ConcurrentStepSafeUnderContract`.
2. Unlocking during unwind with broken payload falsifies
   `VisConePreservedByStep`. -/
theorem nonpoisonMutex_unreleased_on_unwind_mutant_rejected
    (ownerMod : VisModuleId) (aid : AllocId) :
    (∃ s, nonpoisonMutexInv aid (fun d => d = 7) s ∧
      ¬ ConcurrentStepSafeUnderContract nonpoisonUnreleasedUnwindStep
          (nonpoisonMutexContract ownerMod aid (fun d => d = 7)) 0 s) ∧
    ¬ VisConePreservedByStep (nonpoisonCorruptUnwindStep aid)
        (nonpoisonMutexVisCone ownerMod aid (fun d => d = 7)) := by
  let allocLocked : Allocation :=
    { allocId := aid, alignLog2 := 0, mutability := .mut
      bytes := [.init 1 none, .init 99 none], live := true }
  let sLocked : ConcurrentState :=
    { mem := { nextAllocId := aid + 1, allocations := [allocLocked] }
      callerMem := ⟨[]⟩
      concExtras := []
      threads := [initConcThreadState 0 []]
      sGlobalSc := []
      futexTable := [] }
  have hFind : findAllocation aid sLocked.mem.allocations =
      some allocLocked := by
    dsimp only [sLocked, findAllocation, allocLocked]
    rw [nat_beq_refl aid]
    rfl
  have h0 : readLiveByte sLocked aid 0 = some 1 := by
    dsimp only [readLiveByte]; rw [hFind]; rfl
  have h1 : readLiveByte sLocked aid 1 = some 99 := by
    dsimp only [readLiveByte]; rw [hFind]; rfl
  have hInvLocked : nonpoisonMutexInv aid (fun d => d = 7) sLocked :=
    ⟨⟨allocLocked, hFind, rfl⟩, 1, 99, h0, h1, Or.inr rfl,
     fun h10 => by nomatch h10⟩
  refine ⟨⟨sLocked, hInvLocked, ?_⟩, ?_⟩
  · intro hSafe
    let ⟨_, _, hOut⟩ := hSafe _ rfl
    dsimp only [ConcurrentThreadOutcomeMatches] at hOut
    rw [listGet_finishThreadState_same sLocked 0 (.unwound ⟨[]⟩)
      (initConcThreadState 0 []) rfl] at hOut
    have hLock0 : readLiveByte (finishThreadState sLocked 0 (.unwound ⟨[]⟩))
        aid 0 = some 0 := hOut.2.1
    have hLock1 : readLiveByte (finishThreadState sLocked 0 (.unwound ⟨[]⟩))
        aid 0 = some 1 := h0
    rw [hLock1] at hLock0
    injection hLock0 with hEq
    nomatch hEq
  · intro hPres
    have hAfter := hPres sLocked (writeLiveByteState sLocked aid 0 0)
      hInvLocked rfl
    let ⟨_, lB, dB, ha0, ha1, _, hData⟩ := hAfter
    have h0' : readLiveByte (writeLiveByteState sLocked aid 0 0) aid 0 =
        some 0 :=
      readLiveByte_writeLiveByte_same 0 h0
    have h1' : readLiveByte (writeLiveByteState sLocked aid 0 0) aid 1 =
        some 99 := by
      rw [readLiveByte_writeLiveByte_other_off 0 h0 (fun h => by nomatch h)]
      exact h1
    rw [h0'] at ha0
    rw [h1'] at ha1
    injection ha0 with hl
    injection ha1 with hd
    have h99 : (99 : UInt8) = 7 := by
      rw [hd]
      exact hData hl.symm
    nomatch h99

/-! ## 3. `std::sync::OnceLock<T>` (Monotonic 3-State Latch `0 -> 1 -> 2`) -/

/-- Encapsulated latch state byte `[0, 1)` of `OnceLock<T>`. -/
@[expose] noncomputable def onceLockStateRange (ownerMod : VisModuleId)
    (aid : AllocId) : VisFieldRange :=
  { allocId := aid, offset := 0, size := 1, ownerModule := ownerMod }

/-- Encapsulated payload byte `[1, 2)` of `OnceLock<T>`. -/
@[expose] noncomputable def onceLockPayloadRange (ownerMod : VisModuleId)
    (aid : AllocId) : VisFieldRange :=
  { allocId := aid, offset := 1, size := 1, ownerModule := ownerMod }

/-- Encapsulated invariant of `std::sync::OnceLock<T>`: live allocation with
`state` in `{0 (UNINIT), 1 (INITING), 2 (COMPLETE)}` and
`state = 2 -> payload_init`. -/
@[expose] def onceLockInv (aid : AllocId) (s : ConcurrentState) : Prop :=
  allocIsLive s aid ∧
  ∃ st : UInt8,
    readLiveByte s aid 0 = some st ∧
    (st = 0 ∨ st = 1 ∨ st = 2) ∧
    (st = 2 → ∃ v : UInt8, readLiveByte s aid 1 = some v)

/-- Privacy cone of `std::sync::OnceLock<T>`. -/
@[expose] noncomputable def onceLockVisCone (ownerMod : VisModuleId)
    (aid : AllocId) : VisCone :=
  { ownerModule := ownerMod
    encapsulated := [onceLockStateRange ownerMod aid,
                     onceLockPayloadRange ownerMod aid]
    inv := onceLockInv aid }

/-- Monotonic 3-state transition relation (`0 -> 1 -> 2`, sticky immutable
payload once `COMPLETE (2)`). -/
@[expose] def onceLockMonotonicRel (aid : AllocId)
    (s s' : ConcurrentState) : Prop :=
  (onceLockInv aid s → onceLockInv aid s') ∧
  (readLiveByte s aid 0 = some 1 →
    readLiveByte s' aid 0 = some 1 ∨ readLiveByte s' aid 0 = some 2) ∧
  (readLiveByte s aid 0 = some 2 →
    readLiveByte s' aid 0 = some 2 ∧
    readLiveByte s' aid 1 = readLiveByte s aid 1)

theorem onceLockInv_of_allocSnapshotEq {aid : AllocId}
    {s s' : ConcurrentState} (hEq : allocSnapshotEq s s' aid)
    (h : onceLockInv aid s) : onceLockInv aid s' := by
  let ⟨hLive, st, h0, hDom, hComp⟩ := h
  refine ⟨allocIsLive_of_allocSnapshotEq hEq hLive, st, ?_, hDom, ?_⟩
  · rw [readLiveByte_of_allocSnapshotEq hEq]; exact h0
  · intro hst
    let ⟨v, hv⟩ := hComp hst
    exact ⟨v, by rw [readLiveByte_of_allocSnapshotEq hEq]; exact hv⟩

theorem onceLockMonotonicRel_refl (aid : AllocId) (s : ConcurrentState) :
    onceLockMonotonicRel aid s s :=
  ⟨fun h => h, fun h => Or.inl h, fun h => ⟨h, rfl⟩⟩

theorem onceLockMonotonicRel_trans {aid : AllocId}
    {s₁ s₂ s₃ : ConcurrentState}
    (h12 : onceLockMonotonicRel aid s₁ s₂)
    (h23 : onceLockMonotonicRel aid s₂ s₃) :
    onceLockMonotonicRel aid s₁ s₃ := by
  refine ⟨fun h => h23.1 (h12.1 h), ?_, ?_⟩
  · intro h1
    cases h12.2.1 h1 with
    | inl h1' => exact h23.2.1 h1'
    | inr h2' => exact Or.inr (h23.2.2 h2').1
  · intro h2
    let ⟨h2Mid, hPayMid⟩ := h12.2.2 h2
    let ⟨h2End, hPayEnd⟩ := h23.2.2 h2Mid
    exact ⟨h2End, Eq.trans hPayEnd hPayMid⟩

theorem onceLockMonotonicRel_of_allocSnapshotEq {aid : AllocId}
    {s s' : ConcurrentState} (hEq : allocSnapshotEq s s' aid) :
    onceLockMonotonicRel aid s s' := by
  refine ⟨onceLockInv_of_allocSnapshotEq hEq, ?_, ?_⟩
  · intro h1
    left
    rw [readLiveByte_of_allocSnapshotEq hEq]
    exact h1
  · intro h2
    refine ⟨?_, ?_⟩
    · rw [readLiveByte_of_allocSnapshotEq hEq]; exact h2
    · rw [readLiveByte_of_allocSnapshotEq hEq]

/-- Open-world `ConcurrentFnContract` for `std::sync::OnceLock<T>`. -/
@[expose] noncomputable def onceLockContract (ownerMod : VisModuleId)
    (aid : AllocId) : ConcurrentFnContract :=
  { ownerModule := ownerMod
    cones := [onceLockVisCone ownerMod aid]
    pre := fun s _ => onceLockInv aid s
    rely := fun _ s s' =>
      onceLockMonotonicRel aid s s' ∧ ThreadClocksMono s s'
    guar := fun _ s s' =>
      onceLockMonotonicRel aid s s' ∧
      otherAllocsAndExtrasUnchanged s s' aid ∧
      ThreadClocksMono s s'
    postNormal := fun s _ =>
      onceLockInv aid s ∧
      readLiveByte s aid 0 = some 2 ∧
      ∃ v : UInt8, readLiveByte s aid 1 = some v
    postUnwind := fun s _ => onceLockInv aid s }

theorem onceLockContract_wellFormed (ownerMod : VisModuleId) (aid : AllocId)
    (tid : ThreadId) :
    ContractWellFormed (onceLockContract ownerMod aid) tid := by
  refine ⟨fun s =>
      ⟨onceLockMonotonicRel_refl aid s, threadClocksMono_refl s⟩,
    fun _ _ _ h12 h23 =>
      ⟨onceLockMonotonicRel_trans h12.1 h23.1,
       threadClocksMono_trans h12.2 h23.2⟩,
    fun _ _ hPre hR => hR.1.1 hPre,
    ?_,
    fun _ _ hPost hR => hR.1.1 hPost,
    ?_⟩
  · intro s s' hPost hRely
    let ⟨hInv, h2, v, hv⟩ := hPost
    let ⟨h2', hPay⟩ := hRely.1.2.2 h2
    refine ⟨hRely.1.1 hInv, h2', v, ?_⟩
    rw [hPay]
    exact hv
  · intro cone hc s s' hInv hRely
    cases hc with
    | head => exact hRely.1.1 hInv
    | tail _ ht => nomatch ht

/-- Positive soundness theorem for `std::sync::OnceLock<T>`:
1. `ContractWellFormed` holds.
2. Multi-step `ConcReachesCore` closure: once `COMPLETE (2)` with payload `v`,
   every reachable state preserves `onceLockVisCone.inv`, `state = 2`, and
   immutable payload `v`.
3. Acquire/Release publication guarantee: any acquiring reader observing a
   published `COMPLETE` message acquires `msg.relHbClock` into `hbCur` so
   `applyNaReadRange` on payload byte `1` succeeds without a data race. -/
theorem onceLock_monotonic_publication_sound (ownerMod : VisModuleId)
    (aid : AllocId) (tid : ThreadId) :
    ContractWellFormed (onceLockContract ownerMod aid) tid ∧
    (∀ (step : ConcurrentState →
        StepResult ConcurrentState TerminalOut → Prop)
      (s₀ s : ConcurrentState) (v : UInt8),
      (∀ s₁ s₂, step s₁ (.step s₂) →
        (onceLockContract ownerMod aid).guar tid s₁ s₂) →
      onceLockInv aid s₀ →
      readLiveByte s₀ aid 0 = some 2 →
      readLiveByte s₀ aid 1 = some v →
      ConcReachesCore step s₀ s →
      (onceLockVisCone ownerMod aid).inv s ∧
      readLiveByte s aid 0 = some 2 ∧
      readLiveByte s aid 1 = some v) ∧
    (∀ (s : ConcurrentState) (th : ConcThreadState) (msg : AtomicMsgInterval),
      hbPairLe (getCellClock (getExtra s.concExtras aid) 1).naWrite
        msg.relHbClock = true →
      (getCellClock (getExtra s.concExtras aid) 1).atomicOps = none →
      let (th', _) := applyLoadViewUpdate .acquire (aid, 0) msg s.sGlobalSc th
      ∃ ex', applyNaReadRange tid th'.hbClocks.hbCur 1 1
        (getExtra s.concExtras aid) = .ok ex') := by
  refine ⟨onceLockContract_wellFormed ownerMod aid tid, ?_, ?_⟩
  · intro step s₀ s v hGuar hInv0 hSt0 hPay0 hReach
    induction hReach with
    | refl => exact ⟨hInv0, hSt0, hPay0⟩
    | tail _ hStep ih =>
      let ⟨hInv1, hSt1, hPay1⟩ := ih
      have hG := hGuar _ _ hStep
      let ⟨hSt2, hPayEq⟩ := hG.1.2.2 hSt1
      exact ⟨hG.1.1 hInv1, hSt2, Eq.trans hPayEq hPay1⟩
  · intro s th msg hPub hAo
    dsimp only [applyLoadViewUpdate]
    have hJoin : hbPairLe (getCellClock (getExtra s.concExtras aid) 1).naWrite
        (hbJoin th.hbClocks.hbCur msg.relHbClock) = true :=
      hbPairLe_mono hPub (hbLeAux_join_right th.hbClocks.hbCur msg.relHbClock)
    exact applyNaReadRange_one_ok_of_synced tid
      (hbJoin th.hbClocks.hbCur msg.relHbClock) 1
      (getExtra s.concExtras aid) hJoin hAo

/-- Pinned-value `VisCone` enforcing payload immutability once `COMPLETE (2)`.
-/
@[expose] noncomputable def onceLockPinnedVisCone (ownerMod : VisModuleId)
    (aid : AllocId) (v : UInt8) : VisCone :=
  { ownerModule := ownerMod
    encapsulated := [onceLockStateRange ownerMod aid,
                     onceLockPayloadRange ownerMod aid]
    inv := fun s =>
      onceLockInv aid s ∧
      (readLiveByte s aid 0 = some 2 → readLiveByte s aid 1 = some v) }

/-- Buggy double-write mutant mutating payload to `v2` after `COMPLETE`. -/
@[expose] def onceLockDoubleWriteStep (aid : AllocId) (v2 : UInt8)
    (s s' : ConcurrentState) : Prop :=
  s' = writeLiveByteState s aid 1 v2

/-- Negative mutant for `std::sync::OnceLock<T>`: mutating payload after
`COMPLETE (2)` violates BOTH `onceLockContract.guar` AND
`VisConePreservedByStep` for `onceLockPinnedVisCone`. -/
theorem onceLock_double_write_mutant_rejected (ownerMod : VisModuleId)
    (aid : AllocId) (tid : ThreadId) :
    (∃ s s', onceLockInv aid s ∧
      onceLockDoubleWriteStep aid 20 s s' ∧
      ¬ (onceLockContract ownerMod aid).guar tid s s') ∧
    ¬ VisConePreservedByStep (onceLockDoubleWriteStep aid 20)
        (onceLockPinnedVisCone ownerMod aid 10) := by
  let allocComp : Allocation :=
    { allocId := aid, alignLog2 := 0, mutability := .mut
      bytes := [.init 2 none, .init 10 none], live := true }
  let sComp : ConcurrentState :=
    { mem := { nextAllocId := aid + 1, allocations := [allocComp] }
      callerMem := ⟨[]⟩
      concExtras := []
      threads := [initConcThreadState 0 []]
      sGlobalSc := []
      futexTable := [] }
  have hFind : findAllocation aid sComp.mem.allocations = some allocComp := by
    dsimp only [sComp, findAllocation, allocComp]
    rw [nat_beq_refl aid]
    rfl
  have h0 : readLiveByte sComp aid 0 = some 2 := by
    dsimp only [readLiveByte]; rw [hFind]; rfl
  have h1 : readLiveByte sComp aid 1 = some 10 := by
    dsimp only [readLiveByte]; rw [hFind]; rfl
  have hInv : onceLockInv aid sComp :=
    ⟨⟨allocComp, hFind, rfl⟩, 2, h0, Or.inr (Or.inr rfl),
     fun _ => ⟨10, h1⟩⟩
  let sMut := writeLiveByteState sComp aid 1 20
  have h1' : readLiveByte sMut aid 1 = some 20 :=
    readLiveByte_writeLiveByte_same 20 h1
  have h0' : readLiveByte sMut aid 0 = some 2 := by
    rw [readLiveByte_writeLiveByte_other_off 20 h1 (fun h => by nomatch h)]
    exact h0
  refine ⟨⟨sComp, sMut, hInv, rfl, ?_⟩, ?_⟩
  · intro hGuar
    have hPayEq : readLiveByte sMut aid 1 = readLiveByte sComp aid 1 :=
      (hGuar.1.2.2 h0).2
    rw [h1', h1] at hPayEq
    injection hPayEq with h20
    nomatch h20
  · intro hPres
    have hAfter := hPres sComp sMut ⟨hInv, fun _ => h1⟩ rfl
    have h10 : readLiveByte sMut aid 1 = some 10 := hAfter.2 h0'
    rw [h1'] at h10
    injection h10 with hEq
    nomatch hEq

/-! ## 4. `std::sync::RwLock<T>` (Shared Readers / Exclusive Writer) -/

/-- Encapsulated reader-count field `[0, 1)` of `std::sync::RwLock<T>`. -/
@[expose] noncomputable def rwLockReadersRange (ownerMod : VisModuleId)
    (aid : AllocId) : VisFieldRange :=
  { allocId := aid, offset := 0, size := 1, ownerModule := ownerMod }

/-- Encapsulated writer-count field `[1, 2)` of `std::sync::RwLock<T>`. -/
@[expose] noncomputable def rwLockWritersRange (ownerMod : VisModuleId)
    (aid : AllocId) : VisFieldRange :=
  { allocId := aid, offset := 1, size := 1, ownerModule := ownerMod }

/-- Encapsulated invariant of `std::sync::RwLock<T>`:
`!(writers > 0 && readers > 0) && writers <= 1`, and
`writers = 0 -> dataInv data`. -/
@[expose] def rwLockInv (aid : AllocId) (dataInv : UInt8 → Prop)
    (s : ConcurrentState) : Prop :=
  allocIsLive s aid ∧
  ∃ rB wB dB : UInt8,
    readLiveByte s aid 0 = some rB ∧
    readLiveByte s aid 1 = some wB ∧
    readLiveByte s aid 2 = some dB ∧
    ¬ (wB.toNat > 0 ∧ rB.toNat > 0) ∧
    wB.toNat ≤ 1 ∧
    (wB.toNat = 0 → dataInv dB)

/-- Privacy cone of `std::sync::RwLock<T>`. -/
@[expose] noncomputable def rwLockVisCone (ownerMod : VisModuleId)
    (aid : AllocId) (dataInv : UInt8 → Prop) : VisCone :=
  { ownerModule := ownerMod
    encapsulated := [rwLockReadersRange ownerMod aid,
                     rwLockWritersRange ownerMod aid]
    inv := rwLockInv aid dataInv }

/-- Open-world `ConcurrentFnContract` for `RwLock` shared reader protocol. -/
@[expose] noncomputable def rwLockReaderContract (ownerMod : VisModuleId)
    (aid : AllocId) (dataInv : UInt8 → Prop) : ConcurrentFnContract :=
  { ownerModule := ownerMod
    cones := [rwLockVisCone ownerMod aid dataInv]
    pre := fun s _ => rwLockInv aid dataInv s
    rely := fun _ s s' =>
      (rwLockInv aid dataInv s → rwLockInv aid dataInv s') ∧
      ThreadClocksMono s s'
    guar := fun _ s s' =>
      (rwLockInv aid dataInv s → rwLockInv aid dataInv s') ∧
      (readLiveByte s aid 1 = some 0 →
        readLiveByte s' aid 1 = some 0 ∧
        readLiveByte s' aid 2 = readLiveByte s aid 2) ∧
      otherAllocsAndExtrasUnchanged s s' aid ∧
      ThreadClocksMono s s'
    postNormal := fun s _ => rwLockInv aid dataInv s
    postUnwind := fun s _ => rwLockInv aid dataInv s }

/-- Open-world `ConcurrentFnContract` for active concurrent `RwLock` readers
holding shared guards (mutually relying on `writers = 0` and immutable data). -/
@[expose] noncomputable def rwLockActiveReaderContract (ownerMod : VisModuleId)
    (aid : AllocId) (dataInv : UInt8 → Prop) (snapData : UInt8) :
    ConcurrentFnContract :=
  { ownerModule := ownerMod
    cones := [rwLockVisCone ownerMod aid dataInv]
    pre := fun s _ =>
      rwLockInv aid dataInv s ∧
      readLiveByte s aid 1 = some 0 ∧
      readLiveByte s aid 2 = some snapData
    rely := fun _ s s' =>
      (rwLockInv aid dataInv s → rwLockInv aid dataInv s') ∧
      (readLiveByte s aid 1 = some 0 →
        readLiveByte s' aid 1 = some 0 ∧
        readLiveByte s' aid 2 = readLiveByte s aid 2) ∧
      ThreadClocksMono s s'
    guar := fun _ s s' =>
      (rwLockInv aid dataInv s → rwLockInv aid dataInv s') ∧
      (readLiveByte s aid 1 = some 0 →
        readLiveByte s' aid 1 = some 0 ∧
        readLiveByte s' aid 2 = readLiveByte s aid 2) ∧
      otherAllocsAndExtrasUnchanged s s' aid ∧
      ThreadClocksMono s s'
    postNormal := fun s _ =>
      rwLockInv aid dataInv s ∧
      readLiveByte s aid 1 = some 0 ∧
      readLiveByte s aid 2 = some snapData
    postUnwind := fun s _ =>
      rwLockInv aid dataInv s ∧
      readLiveByte s aid 1 = some 0 ∧
      readLiveByte s aid 2 = some snapData }

/-- Open-world `ConcurrentFnContract` for `RwLock` exclusive writer protocol. -/
@[expose] noncomputable def rwLockWriterContract (ownerMod : VisModuleId)
    (aid : AllocId) (dataInv : UInt8 → Prop) : ConcurrentFnContract :=
  { ownerModule := ownerMod
    cones := [rwLockVisCone ownerMod aid dataInv]
    pre := fun s _ => rwLockInv aid dataInv s
    rely := fun _ s s' =>
      (rwLockInv aid dataInv s → rwLockInv aid dataInv s') ∧
      ThreadClocksMono s s'
    guar := fun _ s s' =>
      (rwLockInv aid dataInv s → rwLockInv aid dataInv s') ∧
      otherAllocsAndExtrasUnchanged s s' aid ∧
      ThreadClocksMono s s'
    postNormal := fun s _ => rwLockInv aid dataInv s
    postUnwind := fun s _ => rwLockInv aid dataInv s }

theorem rwLockReaderContract_wellFormed (ownerMod : VisModuleId)
    (aid : AllocId) (dataInv : UInt8 → Prop) (tid : ThreadId) :
    ContractWellFormed (rwLockReaderContract ownerMod aid dataInv) tid := by
  refine ⟨fun s => ⟨fun h => h, threadClocksMono_refl s⟩,
    fun _ _ _ h12 h23 =>
      ⟨fun h => h23.1 (h12.1 h), threadClocksMono_trans h12.2 h23.2⟩,
    fun _ _ h hR => hR.1 h,
    fun _ _ h hR => hR.1 h,
    fun _ _ h hR => hR.1 h,
    ?_⟩
  intro cone hc _ _ h hR
  cases hc with
  | head => exact hR.1 h
  | tail _ ht => nomatch ht

theorem rwLockActiveReaderContract_wellFormed (ownerMod : VisModuleId)
    (aid : AllocId) (dataInv : UInt8 → Prop) (snapData : UInt8)
    (tid : ThreadId) :
    ContractWellFormed
      (rwLockActiveReaderContract ownerMod aid dataInv snapData) tid := by
  refine ⟨fun s =>
      ⟨fun h => h, fun h => ⟨h, rfl⟩, threadClocksMono_refl s⟩,
    fun _ _ _ h12 h23 =>
      ⟨fun h => h23.1 (h12.1 h),
       fun hw =>
         let ⟨hw2, hd2⟩ := h12.2.1 hw
         let ⟨hw3, hd3⟩ := h23.2.1 hw2
         ⟨hw3, Eq.trans hd3 hd2⟩,
       threadClocksMono_trans h12.2.2 h23.2.2⟩,
    ?_, ?_, ?_, ?_⟩
  · intro _ _ h hR
    let ⟨hw', hd'⟩ := hR.2.1 h.2.1
    exact ⟨hR.1 h.1, hw', Eq.trans hd' h.2.2⟩
  · intro _ _ h hR
    let ⟨hw', hd'⟩ := hR.2.1 h.2.1
    exact ⟨hR.1 h.1, hw', Eq.trans hd' h.2.2⟩
  · intro _ _ h hR
    let ⟨hw', hd'⟩ := hR.2.1 h.2.1
    exact ⟨hR.1 h.1, hw', Eq.trans hd' h.2.2⟩
  · intro cone hc _ _ h hR
    cases hc with
    | head => exact hR.1 h
    | tail _ ht => nomatch ht

theorem rwLockWriterContract_wellFormed (ownerMod : VisModuleId)
    (aid : AllocId) (dataInv : UInt8 → Prop) (tid : ThreadId) :
    ContractWellFormed (rwLockWriterContract ownerMod aid dataInv) tid := by
  refine ⟨fun s => ⟨fun h => h, threadClocksMono_refl s⟩,
    fun _ _ _ h12 h23 =>
      ⟨fun h => h23.1 (h12.1 h), threadClocksMono_trans h12.2 h23.2⟩,
    fun _ _ h hR => hR.1 h,
    fun _ _ h hR => hR.1 h,
    fun _ _ h hR => hR.1 h,
    ?_⟩
  intro cone hc _ _ h hR
  cases hc with
  | head => exact hR.1 h
  | tail _ ht => nomatch ht

/-- Operational `RwLock` reader step on active thread `tid`: acquire
(`readers + 1` while `writers = 0`) or release (`readers - 1`). -/
@[expose] def rwLockReaderStep (aid : AllocId) (tid : ThreadId)
    (s : ConcurrentState)
    (res : StepResult ConcurrentState TerminalOut) : Prop :=
  threadIsActive s tid ∧
  ((∃ rB rB' : UInt8,
      readLiveByte s aid 0 = some rB ∧
      readLiveByte s aid 1 = some 0 ∧
      rB'.toNat = rB.toNat + 1 ∧
      res = .step (writeLiveByteState s aid 0 rB')) ∨
   (∃ rB rB' : UInt8,
      readLiveByte s aid 0 = some rB ∧
      rB.toNat = rB'.toNat + 1 ∧
      res = .step (writeLiveByteState s aid 0 rB')))

/-- Operational `RwLock` writer step on active thread `tid`: acquire
(`writers := 1` when `readers = 0` and `writers = 0`), mutate data, or release
(`writers := 0` after restoring `dataInv`). -/
@[expose] def rwLockWriterStep (aid : AllocId) (dataInv : UInt8 → Prop)
    (tid : ThreadId) (s : ConcurrentState)
    (res : StepResult ConcurrentState TerminalOut) : Prop :=
  threadIsActive s tid ∧
  ((readLiveByte s aid 0 = some 0 ∧
      readLiveByte s aid 1 = some 0 ∧
      res = .step (writeLiveByteState s aid 1 1)) ∨
   (readLiveByte s aid 1 = some 1 ∧
      ∃ dNew : UInt8, res = .step (writeLiveByteState s aid 2 dNew)) ∨
   (readLiveByte s aid 1 = some 1 ∧
      ∃ d : UInt8, readLiveByte s aid 2 = some d ∧ dataInv d ∧
        res = .step (writeLiveByteState s aid 1 0)))

private theorem outcomeMatches_of_active (c : ConcurrentFnContract)
    {tid : ThreadId} {s : ConcurrentState} (hAct : threadIsActive s tid) :
    ConcurrentThreadOutcomeMatches c tid s := by
  let ⟨th, hGet, hSt⟩ := hAct
  dsimp only [ConcurrentThreadOutcomeMatches]
  rw [hGet]
  dsimp only []
  rw [hSt]
  exact True.intro

private theorem rwLockReaderStep_preserves {aid : AllocId}
    {dataInv : UInt8 → Prop} {tid : ThreadId} {s s' : ConcurrentState}
    (hInv : rwLockInv aid dataInv s)
    (hStep : rwLockReaderStep aid tid s (.step s')) :
    rwLockInv aid dataInv s' ∧
    threadIsActive s' tid ∧
    (readLiveByte s aid 1 = some 0 →
      readLiveByte s' aid 1 = some 0 ∧
      readLiveByte s' aid 2 = readLiveByte s aid 2) ∧
    otherAllocsAndExtrasUnchanged s s' aid ∧
    ThreadClocksMono s s' := by
  let ⟨hLive, r0, w0, d0, hr0, hw0, hd0, hExcl, hWle, hD0⟩ := hInv
  let ⟨hAct, hBody⟩ := hStep
  cases hBody with
  | inl hAcq =>
    let ⟨rB, rB', hrB, hwZero, _, hEq⟩ := hAcq
    injection hEq with hs'
    subst hs'
    have h0' : readLiveByte (writeLiveByteState s aid 0 rB') aid 0 =
        some rB' :=
      readLiveByte_writeLiveByte_same rB' hrB
    have h1' : readLiveByte (writeLiveByteState s aid 0 rB') aid 1 =
        some 0 := by
      rw [readLiveByte_writeLiveByte_other_off rB' hrB (fun h => by nomatch h)]
      exact hwZero
    have h2' : readLiveByte (writeLiveByteState s aid 0 rB') aid 2 =
        some d0 := by
      rw [readLiveByte_writeLiveByte_other_off rB' hrB (fun h => by nomatch h)]
      exact hd0
    have hwEq : w0 = 0 := by
      rw [hw0] at hwZero
      injection hwZero
    subst hwEq
    refine ⟨⟨allocIsLive_writeLiveByte hLive, rB', 0, d0, h0', h1', h2',
      (fun hc => by nomatch hc.1), Nat.zero_le 1, fun _ => hD0 rfl⟩,
      hAct,
      fun _ => ⟨h1', by rw [h2', hd0]⟩,
      otherAllocsAndExtrasUnchanged_writeLiveByte s aid 0 rB',
      threadClocksMono_refl s⟩
  | inr hRel =>
    let ⟨rB, rB', hrB, hDec, hEq⟩ := hRel
    injection hEq with hs'
    subst hs'
    have h0' : readLiveByte (writeLiveByteState s aid 0 rB') aid 0 =
        some rB' :=
      readLiveByte_writeLiveByte_same rB' hrB
    have h1' : readLiveByte (writeLiveByteState s aid 0 rB') aid 1 =
        some w0 := by
      rw [readLiveByte_writeLiveByte_other_off rB' hrB (fun h => by nomatch h)]
      exact hw0
    have h2' : readLiveByte (writeLiveByteState s aid 0 rB') aid 2 =
        some d0 := by
      rw [readLiveByte_writeLiveByte_other_off rB' hrB (fun h => by nomatch h)]
      exact hd0
    have hrEq : r0 = rB := by
      rw [hr0] at hrB
      injection hrB
    subst hrEq
    have hRpos : r0.toNat > 0 := by
      rw [hDec]
      exact Nat.zero_lt_succ _
    refine ⟨⟨allocIsLive_writeLiveByte hLive, rB', w0, d0, h0', h1', h2',
      fun hc => hExcl ⟨hc.1, hRpos⟩, hWle, hD0⟩,
      hAct,
      fun hwZ => ⟨by rw [h1', ← hw0]; exact hwZ, by rw [h2', hd0]⟩,
      otherAllocsAndExtrasUnchanged_writeLiveByte s aid 0 rB',
      threadClocksMono_refl s⟩

private theorem rwLockWriterStep_preserves {aid : AllocId}
    {dataInv : UInt8 → Prop} {tid : ThreadId} {s s' : ConcurrentState}
    (hInv : rwLockInv aid dataInv s)
    (hStep : rwLockWriterStep aid dataInv tid s (.step s')) :
    rwLockInv aid dataInv s' ∧
    threadIsActive s' tid ∧
    otherAllocsAndExtrasUnchanged s s' aid ∧
    ThreadClocksMono s s' := by
  let ⟨hLive, r0, w0, d0, hr0, hw0, hd0, hExcl, _, _⟩ := hInv
  let ⟨hAct, hBody⟩ := hStep
  cases hBody with
  | inl hAcq =>
    let ⟨hrZ, hwZ, hEq⟩ := hAcq
    injection hEq with hs'
    subst hs'
    have h1' : readLiveByte (writeLiveByteState s aid 1 1) aid 1 = some 1 :=
      readLiveByte_writeLiveByte_same 1 hwZ
    have h0' : readLiveByte (writeLiveByteState s aid 1 1) aid 0 = some 0 := by
      rw [readLiveByte_writeLiveByte_other_off 1 hwZ (fun h => by nomatch h)]
      exact hrZ
    have h2' : readLiveByte (writeLiveByteState s aid 1 1) aid 2 = some d0 := by
      rw [readLiveByte_writeLiveByte_other_off 1 hwZ (fun h => by nomatch h)]
      exact hd0
    refine ⟨⟨allocIsLive_writeLiveByte hLive, 0, 1, d0, h0', h1', h2',
      (fun hc => by nomatch hc.2), Nat.le_refl 1,
      (fun h10 => by nomatch h10)⟩,
      hAct,
      otherAllocsAndExtrasUnchanged_writeLiveByte s aid 1 1,
      threadClocksMono_refl s⟩
  | inr hRest =>
    cases hRest with
    | inl hMut =>
      let ⟨hw1, dNew, hEq⟩ := hMut
      injection hEq with hs'
      subst hs'
      have h2' : readLiveByte (writeLiveByteState s aid 2 dNew) aid 2 =
          some dNew :=
        readLiveByte_writeLiveByte_same dNew hd0
      have h0' : readLiveByte (writeLiveByteState s aid 2 dNew) aid 0 =
          some r0 := by
        rw [readLiveByte_writeLiveByte_other_off dNew hd0
          (fun h => by nomatch h)]
        exact hr0
      have h1' : readLiveByte (writeLiveByteState s aid 2 dNew) aid 1 =
          some 1 := by
        rw [readLiveByte_writeLiveByte_other_off dNew hd0
          (fun h => by nomatch h)]
        exact hw1
      have hwEq : w0 = 1 := by
        rw [hw0] at hw1
        injection hw1
      subst hwEq
      refine ⟨⟨allocIsLive_writeLiveByte hLive, r0, 1, dNew, h0', h1', h2',
        hExcl, Nat.le_refl 1, fun h10 => by nomatch h10⟩,
        hAct,
        otherAllocsAndExtrasUnchanged_writeLiveByte s aid 2 dNew,
        threadClocksMono_refl s⟩
    | inr hRel =>
      let ⟨hw1, d, hd, hD, hEq⟩ := hRel
      injection hEq with hs'
      subst hs'
      have h1' : readLiveByte (writeLiveByteState s aid 1 0) aid 1 = some 0 :=
        readLiveByte_writeLiveByte_same 0 hw1
      have h0' : readLiveByte (writeLiveByteState s aid 1 0) aid 0 =
          some r0 := by
        rw [readLiveByte_writeLiveByte_other_off 0 hw1 (fun h => by nomatch h)]
        exact hr0
      have h2' : readLiveByte (writeLiveByteState s aid 1 0) aid 2 =
          some d := by
        rw [readLiveByte_writeLiveByte_other_off 0 hw1 (fun h => by nomatch h)]
        exact hd
      refine ⟨⟨allocIsLive_writeLiveByte hLive, r0, 0, d, h0', h1', h2',
        (fun hc => by nomatch hc.1), Nat.zero_le 1, fun _ => hD⟩,
        hAct,
        otherAllocsAndExtrasUnchanged_writeLiveByte s aid 1 0,
        threadClocksMono_refl s⟩

/-- Positive soundness theorem for `std::sync::RwLock<T>`:
1. `OpenWorldModularSound` between two concurrent active readers (preserving
   `writers = 0` and payload immutability).
2. `OpenWorldModularSound` between `rwLockReaderContract` and
   `rwLockWriterContract` on the SAME `RwLock`.
3. Arbitrary finite interleavings (`ConcReachesCore`) of `rwLockReaderStep` and
   `rwLockWriterStep` preserve `rwLockVisCone.inv`. -/
theorem rwLock_readers_writers_mutual_rely_guar (ownerMod : VisModuleId)
    (aid : AllocId) (dataInv : UInt8 → Prop) (snapData : UInt8)
    (tid1 tid2 : ThreadId) :
    OpenWorldModularSound
      (rwLockActiveReaderContract ownerMod aid dataInv snapData)
      (rwLockActiveReaderContract ownerMod aid dataInv snapData) tid1 tid2 ∧
    OpenWorldModularSound
      (rwLockReaderContract ownerMod aid dataInv)
      (rwLockWriterContract ownerMod aid dataInv) tid1 tid2 ∧
    (∀ s₀ s, rwLockInv aid dataInv s₀ →
      ConcReachesCore
        (interleavedStep2 (rwLockReaderStep aid)
          (rwLockWriterStep aid dataInv) tid1 tid2) s₀ s →
      (rwLockVisCone ownerMod aid dataInv).inv s) := by
  have hModRR : OpenWorldModularSound
      (rwLockActiveReaderContract ownerMod aid dataInv snapData)
      (rwLockActiveReaderContract ownerMod aid dataInv snapData) tid1 tid2 :=
    ⟨fun _ _ h => ⟨h.1, h.2.1, h.2.2.2⟩,
     fun _ _ h => ⟨h.1, h.2.1, h.2.2.2⟩⟩
  have hModRW : OpenWorldModularSound
      (rwLockReaderContract ownerMod aid dataInv)
      (rwLockWriterContract ownerMod aid dataInv) tid1 tid2 :=
    ⟨fun _ _ h => ⟨h.1, h.2.2.2⟩, fun _ _ h => ⟨h.1, h.2.2⟩⟩
  refine ⟨hModRR, hModRW, ?_⟩
  intro s₀ s hInit hReach
  have hRes := openWorld_modular_multi_step_sound
    (rwLockReaderContract ownerMod aid dataInv)
    (rwLockWriterContract ownerMod aid dataInv) tid1 tid2
    (rwLockReaderStep aid) (rwLockWriterStep aid dataInv)
    (rwLockReaderContract_wellFormed ownerMod aid dataInv tid1)
    (rwLockWriterContract_wellFormed ownerMod aid dataInv tid2)
    hModRW
    (fun st hPre _ => by
      refine ⟨?_, fun s' hS => (rwLockReaderStep_preserves hPre hS).1⟩
      intro res hS
      cases res with
      | step s' =>
        let ⟨hInv', hAct', hW0, hOth, hMono⟩ :=
          rwLockReaderStep_preserves hPre hS
        exact ⟨⟨fun _ => hInv', hW0, hOth, hMono⟩,
          (allVisConesHold_singleton _ _).mpr hInv',
          outcomeMatches_of_active _ hAct'⟩
      | done _ =>
        cases hS.2 with
        | inl h => let ⟨_, _, _, _, _, hEq⟩ := h; nomatch hEq
        | inr h => let ⟨_, _, _, _, hEq⟩ := h; nomatch hEq
      | fault _ =>
        cases hS.2 with
        | inl h => let ⟨_, _, _, _, _, hEq⟩ := h; nomatch hEq
        | inr h => let ⟨_, _, _, _, hEq⟩ := h; nomatch hEq)
    (fun st hPre _ => by
      refine ⟨?_, fun s' hS => (rwLockWriterStep_preserves hPre hS).1⟩
      intro res hS
      cases res with
      | step s' =>
        let ⟨hInv', hAct', hOth, hMono⟩ :=
          rwLockWriterStep_preserves hPre hS
        exact ⟨⟨fun _ => hInv', hOth, hMono⟩,
          (allVisConesHold_singleton _ _).mpr hInv',
          outcomeMatches_of_active _ hAct'⟩
      | done _ =>
        cases hS.2 with
        | inl h => nomatch h.2.2
        | inr hR =>
          cases hR with
          | inl h => let ⟨_, _, hEq⟩ := h; nomatch hEq
          | inr h => let ⟨_, _, _, _, hEq⟩ := h; nomatch hEq
      | fault _ =>
        cases hS.2 with
        | inl h => nomatch h.2.2
        | inr hR =>
          cases hR with
          | inl h => let ⟨_, _, hEq⟩ := h; nomatch hEq
          | inr h => let ⟨_, _, _, _, hEq⟩ := h; nomatch hEq)
    ⟨hInit, (allVisConesHold_singleton _ _).mpr hInit⟩
    ⟨hInit, (allVisConesHold_singleton _ _).mpr hInit⟩
    hReach
  exact hRes.1

/-- Buggy writer-acquire mutant setting `writers := 1` without checking
`readers = 0`. -/
@[expose] def rwLockUncheckedWriterAcquireStep (aid : AllocId)
    (s s' : ConcurrentState) : Prop :=
  s' = writeLiveByteState s aid 1 1

/-- Negative mutant for `std::sync::RwLock<T>`: acquiring writer lock while
`readers > 0` violates `rwLockVisCone.inv` and falsifies
`VisConePreservedByStep`. -/
theorem rwLock_concurrent_reader_writer_mutant_rejected
    (ownerMod : VisModuleId) (aid : AllocId) :
    ¬ VisConePreservedByStep (rwLockUncheckedWriterAcquireStep aid)
        (rwLockVisCone ownerMod aid (fun d => d = 5)) := by
  intro hPres
  let allocRead : Allocation :=
    { allocId := aid, alignLog2 := 0, mutability := .mut
      bytes := [.init 1 none, .init 0 none, .init 5 none], live := true }
  let sRead : ConcurrentState :=
    { mem := { nextAllocId := aid + 1, allocations := [allocRead] }
      callerMem := ⟨[]⟩
      concExtras := []
      threads := [initConcThreadState 0 []]
      sGlobalSc := []
      futexTable := [] }
  have hFind : findAllocation aid sRead.mem.allocations = some allocRead := by
    dsimp only [sRead, findAllocation, allocRead]
    rw [nat_beq_refl aid]
    rfl
  have h0 : readLiveByte sRead aid 0 = some 1 := by
    dsimp only [readLiveByte]; rw [hFind]; rfl
  have h1 : readLiveByte sRead aid 1 = some 0 := by
    dsimp only [readLiveByte]; rw [hFind]; rfl
  have h2 : readLiveByte sRead aid 2 = some 5 := by
    dsimp only [readLiveByte]; rw [hFind]; rfl
  have hInvRead : (rwLockVisCone ownerMod aid (fun d => d = 5)).inv sRead :=
    ⟨⟨allocRead, hFind, rfl⟩, 1, 0, 5, h0, h1, h2,
     (fun hc => by nomatch hc.1), Nat.zero_le 1, fun _ => rfl⟩
  let sBad := writeLiveByteState sRead aid 1 1
  have hInvBad := hPres sRead sBad hInvRead rfl
  let ⟨_, rB, wB, _, ha0, ha1, _, hExcl, _, _⟩ := hInvBad
  have h1' : readLiveByte sBad aid 1 = some 1 :=
    readLiveByte_writeLiveByte_same 1 h1
  have h0' : readLiveByte sBad aid 0 = some 1 := by
    rw [readLiveByte_writeLiveByte_other_off 1 h1 (fun h => by nomatch h)]
    exact h0
  rw [h0'] at ha0
  rw [h1'] at ha1
  injection ha0 with hr
  injection ha1 with hw
  rw [← hr, ← hw] at hExcl
  exact hExcl ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩

/-! ## 5. `alloc::sync::Arc<T>` (Refcount Safety + Release/Acquire Fence) -/

/-- Encapsulated strong-refcount field `[0, 1)` of `alloc::sync::Arc<T>`. -/
@[expose] noncomputable def arcStrongRange (ownerMod : VisModuleId)
    (aid : AllocId) : VisFieldRange :=
  { allocId := aid, offset := 0, size := 1, ownerModule := ownerMod }

/-- Thread `tid`'s `hbCur` synchronizes with all prior non-atomic accesses on
`Arc` payload byte `(aid, 1)`, guaranteeing race-free deallocation. -/
@[expose] def ArcDeallocSynced (aid : AllocId) (tid : ThreadId)
    (s : ConcurrentState) : Prop :=
  ∃ th, listGet? s.threads tid = some th ∧
    let cell := getCellClock (getExtra s.concExtras aid) 1
    hbPairLe cell.naWrite th.hbClocks.hbCur = true ∧
    hbLe cell.naRead th.hbClocks.hbCur = true ∧
    cell.atomicOps = none

/-- Thread `tid` observed the `Release`-chain clocks into `hbFenceAcq` and will
achieve `ArcDeallocSynced` upon executing `fence(Ordering::Acquire)`. -/
@[expose] def ArcAcquireFencePending (aid : AllocId) (tid : ThreadId)
    (s : ConcurrentState) : Prop :=
  ∃ th, listGet? s.threads tid = some th ∧
    let cell := getCellClock (getExtra s.concExtras aid) 1
    let postFence := hbJoin th.hbClocks.hbCur th.hbClocks.hbFenceAcq
    hbPairLe cell.naWrite postFence = true ∧
    hbLe cell.naRead postFence = true ∧
    cell.atomicOps = none

/-- Encapsulated invariant of `alloc::sync::Arc<T>`:
- While `alloc.live = true`: `strong ≥ 1` whenever handles exist; once
  `strong = 0`, some thread holds either pending Acquire-fence clocks or
  synced `hbCur`.
- Deallocation (`alloc.live = false`) is permitted ONLY when `strong = 0` AND
  some thread has synchronized `hbCur` (`ArcDeallocSynced`). -/
@[expose] def arcInv (aid : AllocId) (s : ConcurrentState) : Prop :=
  ∃ alloc, findAllocation aid s.mem.allocations = some alloc ∧
    if alloc.live then
      ∃ strongB payloadB : UInt8,
        listGet? alloc.bytes 0 = some (.init strongB none) ∧
        listGet? alloc.bytes 1 = some (.init payloadB none) ∧
        (strongB.toNat = 0 →
          ∃ tid, ArcDeallocSynced aid tid s ∨
            ArcAcquireFencePending aid tid s)
    else
      listGet? alloc.bytes 0 = some (.init 0 none) ∧
      ∃ tid, ArcDeallocSynced aid tid s

/-- Privacy cone of `alloc::sync::Arc<T>`. -/
@[expose] noncomputable def arcVisCone (ownerMod : VisModuleId)
    (aid : AllocId) : VisCone :=
  { ownerModule := ownerMod
    encapsulated := [arcStrongRange ownerMod aid]
    inv := arcInv aid }

private theorem arcDeallocSynced_mono {aid : AllocId} {tid : ThreadId}
    {s s' : ConcurrentState}
    (hEx : getExtra s'.concExtras aid = getExtra s.concExtras aid)
    (hMono : ThreadClocksMono s s') (h : ArcDeallocSynced aid tid s) :
    ArcDeallocSynced aid tid s' := by
  let ⟨th, hTh, hw, hr, hao⟩ := h
  let ⟨th', hTh', hCur, _⟩ := hMono tid th hTh
  refine ⟨th', hTh', ?_, ?_, ?_⟩
  · rw [hEx]; exact hbPairLe_mono hw hCur
  · rw [hEx]; exact hbLeAux_trans hr hCur
  · rw [hEx]; exact hao

private theorem arcAcquireFencePending_mono {aid : AllocId} {tid : ThreadId}
    {s s' : ConcurrentState}
    (hEx : getExtra s'.concExtras aid = getExtra s.concExtras aid)
    (hMono : ThreadClocksMono s s') (h : ArcAcquireFencePending aid tid s) :
    ArcAcquireFencePending aid tid s' := by
  let ⟨th, hTh, hw, hr, hao⟩ := h
  let ⟨th', hTh', hCur, hAcq⟩ := hMono tid th hTh
  have hJoinMono := hbLeAux_join_mono hCur hAcq
  refine ⟨th', hTh', ?_, ?_, ?_⟩
  · rw [hEx]; exact hbPairLe_mono hw hJoinMono
  · rw [hEx]; exact hbLeAux_trans hr hJoinMono
  · rw [hEx]; exact hao

theorem arcInv_of_allocAndExtra_mono {aid : AllocId}
    {s s' : ConcurrentState} (hEq : allocAndExtraEq s s' aid)
    (hMono : ThreadClocksMono s s') (h : arcInv aid s) : arcInv aid s' := by
  let ⟨alloc, hFind, hBody⟩ := h
  refine ⟨alloc, Eq.trans hEq.1 hFind, ?_⟩
  cases hLive : alloc.live with
  | true =>
    rw [hLive] at hBody
    let ⟨sB, pB, h0, h1, hZ⟩ := hBody
    refine ⟨sB, pB, h0, h1, fun hs0 => ?_⟩
    let ⟨t, ht⟩ := hZ hs0
    cases ht with
    | inl hSync =>
      exact ⟨t, Or.inl (arcDeallocSynced_mono hEq.2 hMono hSync)⟩
    | inr hPend =>
      exact ⟨t, Or.inr (arcAcquireFencePending_mono hEq.2 hMono hPend)⟩
  | false =>
    rw [hLive] at hBody
    let ⟨h0, t, hSync⟩ := hBody
    exact ⟨h0, t, arcDeallocSynced_mono hEq.2 hMono hSync⟩

/-- Open-world `ConcurrentFnContract` for `alloc::sync::Arc<T>`. -/
@[expose] noncomputable def arcContract (ownerMod : VisModuleId)
    (aid : AllocId) : ConcurrentFnContract :=
  { ownerModule := ownerMod
    cones := [arcVisCone ownerMod aid]
    pre := fun s _ => arcInv aid s
    rely := fun _ s s' => allocAndExtraEq s s' aid ∧ ThreadClocksMono s s'
    guar := fun _ s s' =>
      arcInv aid s' ∧
      otherAllocsAndExtrasUnchanged s s' aid ∧
      ThreadClocksMono s s'
    postNormal := fun s _ => arcInv aid s
    postUnwind := fun s _ => arcInv aid s }

theorem arcContract_wellFormed (ownerMod : VisModuleId) (aid : AllocId)
    (tid : ThreadId) :
    ContractWellFormed (arcContract ownerMod aid) tid := by
  refine ⟨fun s => ⟨allocAndExtraEq_refl s aid, threadClocksMono_refl s⟩,
    fun _ _ _ h12 h23 =>
      ⟨allocAndExtraEq_trans h12.1 h23.1,
       threadClocksMono_trans h12.2 h23.2⟩,
    fun _ _ h hR => arcInv_of_allocAndExtra_mono hR.1 hR.2 h,
    fun _ _ h hR => arcInv_of_allocAndExtra_mono hR.1 hR.2 h,
    fun _ _ h hR => arcInv_of_allocAndExtra_mono hR.1 hR.2 h,
    ?_⟩
  intro cone hc _ _ h hR
  cases hc with
  | head => exact arcInv_of_allocAndExtra_mono hR.1 hR.2 h
  | tail _ ht => nomatch ht

/-- Operational `Arc<T>` transitions for active thread `tid`:
1. Clone (`strong >= 1 -> strong + 1`)
2. Non-final drop (`strong = s' + 1 -> s' >= 1`)
3. Final drop (`strong = 1 -> 0` with `Release`-chain clocks in `hbFenceAcq`)
4. `fence(Ordering::Acquire)` via `applyFenceOrc11 .acquire`
5. Final dealloc (`strong = 0` + `ArcDeallocSynced` -> `deallocState`). -/
@[expose] def arcStep (aid : AllocId) (tid : ThreadId) (s : ConcurrentState)
    (res : StepResult ConcurrentState TerminalOut) : Prop :=
  threadIsActive s tid ∧
  ((∃ sB sB' : UInt8,
      readLiveByte s aid 0 = some sB ∧
      sB.toNat ≥ 1 ∧ sB'.toNat = sB.toNat + 1 ∧
      res = .step (writeLiveByteState s aid 0 sB')) ∨
   (∃ sB sB' : UInt8,
      readLiveByte s aid 0 = some sB ∧
      sB.toNat = sB'.toNat + 1 ∧ sB'.toNat ≥ 1 ∧
      res = .step (writeLiveByteState s aid 0 sB')) ∨
   (readLiveByte s aid 0 = some 1 ∧
      ArcAcquireFencePending aid tid s ∧
      res = .step (writeLiveByteState s aid 0 0)) ∨
   (∃ th th' sg',
      listGet? s.threads tid = some th ∧
      applyFenceOrc11 .acquire s.sGlobalSc th = .ok (th', sg') ∧
      res = .step { s with
        threads := listSet s.threads tid th'
        sGlobalSc := sg' }) ∨
   (readLiveByte s aid 0 = some 0 ∧
      ArcDeallocSynced aid tid s ∧
      res = .step (deallocState s aid)))

private theorem arcStep_writeStrong_pres {aid : AllocId} {s : ConcurrentState}
    {oldB newB : UInt8} (hInv : arcInv aid s)
    (hOld : readLiveByte s aid 0 = some oldB)
    (hZero : newB.toNat = 0 →
      ∃ tid, ArcDeallocSynced aid tid s ∨
        ArcAcquireFencePending aid tid s) :
    arcInv aid (writeLiveByteState s aid 0 newB) := by
  let ⟨alloc, hFind, hBody⟩ := hInv
  dsimp only [arcInv, writeLiveByteState, updateAllocBytes]
  rw [findAllocation_map_update_same aid
    (fun al => { al with bytes := spliceBytes al.bytes 0 [.init newB none] })
    (fun _ => rfl) s.mem.allocations]
  rw [hFind]
  dsimp only [readLiveByte] at hOld
  rw [hFind] at hOld
  dsimp only [] at hOld
  cases hLive : alloc.live with
  | false =>
    rw [hLive] at hOld
    nomatch hOld
  | true =>
    rw [hLive] at hBody
    let ⟨sB, pB, h0, h1, _⟩ := hBody
    have hlt0 : 0 < alloc.bytes.length := listGet_lt_length h0
    refine ⟨_, rfl, ?_⟩
    dsimp only []
    rw [hLive]
    refine ⟨newB, pB,
      listGet_splice_single_same alloc.bytes 0 (.init newB none) hlt0,
      ?_, ?_⟩
    · rw [listGet_splice_single_other alloc.bytes 0 1 (.init newB none)
        hlt0 (fun h => by nomatch h)]
      exact h1
    · intro hNew0
      exact hZero hNew0

private theorem arcStep_preserves {aid : AllocId} {tid : ThreadId}
    {s s' : ConcurrentState} (hInv : arcInv aid s)
    (hStep : arcStep aid tid s (.step s')) :
    arcInv aid s' ∧
    threadIsActive s' tid ∧
    otherAllocsAndExtrasUnchanged s s' aid ∧
    ThreadClocksMono s s' := by
  let ⟨hAct, hBody⟩ := hStep
  cases hBody with
  | inl hClone =>
    let ⟨sB, sB', h0, _, hInc, hEq⟩ := hClone
    injection hEq with hs'
    subst hs'
    refine ⟨arcStep_writeStrong_pres hInv h0 (fun hz => by
      rw [hInc] at hz; nomatch hz),
      hAct,
      otherAllocsAndExtrasUnchanged_writeLiveByte s aid 0 sB',
      threadClocksMono_refl s⟩
  | inr hR1 =>
    cases hR1 with
    | inl hDropNonFinal =>
      let ⟨sB, sB', h0, _, hGe1, hEq⟩ := hDropNonFinal
      injection hEq with hs'
      subst hs'
      refine ⟨arcStep_writeStrong_pres hInv h0 (fun hz => by
        rw [hz] at hGe1; nomatch hGe1),
        hAct,
        otherAllocsAndExtrasUnchanged_writeLiveByte s aid 0 sB',
        threadClocksMono_refl s⟩
    | inr hR2 =>
      cases hR2 with
      | inl hDropFinal =>
        let ⟨h0, hPend, hEq⟩ := hDropFinal
        injection hEq with hs'
        subst hs'
        refine ⟨arcStep_writeStrong_pres hInv h0
            (fun _ => ⟨tid, Or.inr hPend⟩),
          hAct,
          otherAllocsAndExtrasUnchanged_writeLiveByte s aid 0 0,
          threadClocksMono_refl s⟩
      | inr hR3 =>
        cases hR3 with
        | inl hFence =>
          let ⟨th, th', sg', hTh, hF, hEq⟩ := hFence
          injection hEq with hs'
          subst hs'
          dsimp only [applyFenceOrc11] at hF
          injection hF with hPair
          injection hPair with hTh' hSg'
          subst hTh'
          subst hSg'
          have hMono : ThreadClocksMono s
              { s with
                threads := listSet s.threads tid
                  { th with
                    moCur := moViewJoin th.moCur th.moAcq
                    sHbCur := moViewJoin th.sHbCur th.sHbAcq
                    hbClocks :=
                      { th.hbClocks with
                        hbCur := hbJoin th.hbClocks.hbCur
                          th.hbClocks.hbFenceAcq } }
                sGlobalSc := s.sGlobalSc } := by
            intro t thT hT
            have hLook := listGet_listSet_case s.threads tid t
              { th with
                moCur := moViewJoin th.moCur th.moAcq
                sHbCur := moViewJoin th.sHbCur th.sHbAcq
                hbClocks :=
                  { th.hbClocks with
                    hbCur := hbJoin th.hbClocks.hbCur
                      th.hbClocks.hbFenceAcq } } thT hT
            cases hb : Nat.beq tid t with
            | true =>
              have heq : tid = t := nat_eq_of_beq hb
              subst heq
              rw [hTh] at hT
              injection hT with hEqTh
              subst hEqTh
              dsimp only []
              rw [hLook, hb]
              exact ⟨_, rfl,
                hbLeAux_join_left th.hbClocks.hbCur th.hbClocks.hbFenceAcq,
                hbLeAux_refl _⟩
            | false =>
              dsimp only []
              rw [hLook, hb]
              exact ⟨thT, rfl, hbLeAux_refl _, hbLeAux_refl _⟩
          have hEqF : allocAndExtraEq s
              { s with
                threads := listSet s.threads tid
                  { th with
                    moCur := moViewJoin th.moCur th.moAcq
                    sHbCur := moViewJoin th.sHbCur th.sHbAcq
                    hbClocks :=
                      { th.hbClocks with
                        hbCur := hbJoin th.hbClocks.hbCur
                          th.hbClocks.hbFenceAcq } }
                sGlobalSc := s.sGlobalSc } aid := ⟨rfl, rfl⟩
          have hInv' := arcInv_of_allocAndExtra_mono hEqF hMono hInv
          have hAct' : threadIsActive
              { s with
                threads := listSet s.threads tid
                  { th with
                    moCur := moViewJoin th.moCur th.moAcq
                    sHbCur := moViewJoin th.sHbCur th.sHbAcq
                    hbClocks :=
                      { th.hbClocks with
                        hbCur := hbJoin th.hbClocks.hbCur
                          th.hbClocks.hbFenceAcq } }
                sGlobalSc := s.sGlobalSc } tid := by
            let ⟨thA, hGetA, hStA⟩ := hAct
            rw [hTh] at hGetA
            injection hGetA with hEqA
            subst hEqA
            exact ⟨_, listGet_listSet_same s.threads tid _ th hTh, hStA⟩
          exact ⟨hInv', hAct', fun a _ => allocAndExtraEq_refl s a, hMono⟩
        | inr hDealloc =>
          let ⟨h0, hSync, hEq⟩ := hDealloc
          injection hEq with hs'
          subst hs'
          let ⟨alloc, hFind, hInvBody⟩ := hInv
          dsimp only [readLiveByte] at h0
          rw [hFind] at h0
          dsimp only [] at h0
          cases hLive : alloc.live with
          | false =>
            rw [hLive] at h0
            nomatch h0
          | true =>
            rw [hLive] at hInvBody
            let ⟨sB, _, hsB, _, _⟩ := hInvBody
            rw [hLive] at h0
            rw [hsB] at h0
            injection h0 with hSb0
            subst hSb0
            have hInvD : arcInv aid (deallocState s aid) := by
              dsimp only [arcInv, deallocState]
              rw [findAllocation_map_update_same aid
                (fun al => { al with live := false }) (fun _ => rfl)
                s.mem.allocations]
              rw [hFind]
              exact ⟨{ alloc with live := false }, rfl,
                ⟨hsB, tid, hSync⟩⟩
            exact ⟨hInvD, hAct, otherAllocsAndExtrasUnchanged_dealloc s aid,
              threadClocksMono_refl s⟩

/-- Positive soundness theorem for `alloc::sync::Arc<T>`:
1. `ContractWellFormed` holds.
2. Clone, drop, `fence(Acquire)`, and final dealloc all satisfy
   `ConcurrentStepSafeUnderContract` and preserve `arcVisCone.inv` across
   multi-step `ConcReachesCore`.
3. Applying `applyFenceOrc11 .acquire` to any `ArcAcquireFencePending` thread
   yields `hbCur'` under which Ring-0 `applyNaWriteRange` on payload byte `1`
   succeeds without a data race. -/
theorem arc_clone_drop_refcount_sound (ownerMod : VisModuleId) (aid : AllocId)
    (tid : ThreadId) :
    ContractWellFormed (arcContract ownerMod aid) tid ∧
    (∀ s, arcInv aid s →
      ConcurrentStepSafeUnderContract (arcStep aid)
        (arcContract ownerMod aid) tid s) ∧
    (∀ s₀ s, arcInv aid s₀ →
      ConcReachesCore (arcStep aid tid) s₀ s →
      (arcVisCone ownerMod aid).inv s) ∧
    (∀ s th, listGet? s.threads tid = some th →
      ArcAcquireFencePending aid tid s →
      ∃ th' sg' ex',
        applyFenceOrc11 .acquire s.sGlobalSc th = .ok (th', sg') ∧
        applyNaWriteRange tid th'.hbClocks.hbCur 1 1
          (getExtra s.concExtras aid) = .ok ex') := by
  refine ⟨arcContract_wellFormed ownerMod aid tid, ?_, ?_, ?_⟩
  · intro s hInv res hS
    cases res with
    | step s' =>
      let ⟨hInv', hAct', hOth, hMono⟩ := arcStep_preserves hInv hS
      exact ⟨⟨hInv', hOth, hMono⟩,
        (allVisConesHold_singleton _ _).mpr hInv',
        outcomeMatches_of_active _ hAct'⟩
    | done _ =>
      cases hS.2 with
      | inl h => let ⟨_, _, _, _, _, hEq⟩ := h; nomatch hEq
      | inr h1 =>
        cases h1 with
        | inl h => let ⟨_, _, _, _, _, hEq⟩ := h; nomatch hEq
        | inr h2 =>
          cases h2 with
          | inl h => nomatch h.2.2
          | inr h3 =>
            cases h3 with
            | inl h => let ⟨_, _, _, _, _, hEq⟩ := h; nomatch hEq
            | inr h => nomatch h.2.2
    | fault _ =>
      cases hS.2 with
      | inl h => let ⟨_, _, _, _, _, hEq⟩ := h; nomatch hEq
      | inr h1 =>
        cases h1 with
        | inl h => let ⟨_, _, _, _, _, hEq⟩ := h; nomatch hEq
        | inr h2 =>
          cases h2 with
          | inl h => nomatch h.2.2
          | inr h3 =>
            cases h3 with
            | inl h => let ⟨_, _, _, _, _, hEq⟩ := h; nomatch hEq
            | inr h => nomatch h.2.2
  · intro s₀ s hInit hReach
    induction hReach with
    | refl => exact hInit
    | tail _ hS ih => exact (arcStep_preserves ih hS).1
  · intro s th hTh hPend
    let ⟨thP, hThP, hw, hr, hao⟩ := hPend
    rw [hTh] at hThP
    injection hThP with hEq
    subst hEq
    let ⟨th', sg', hF, hr', hw', _, _⟩ :=
      applyFenceOrc11_acquire_syncs_hbCur s.sGlobalSc th
        (getCellClock (getExtra s.concExtras aid) 1).naRead
        (getCellClock (getExtra s.concExtras aid) 1).naWrite hr hw
    let ⟨ex', hOk⟩ := applyNaWriteRange_one_ok_of_synced tid
      th'.hbClocks.hbCur 1 (getExtra s.concExtras aid) hw' hr' hao
    exact ⟨th', sg', ex', hF, hOk⟩

/-- Unchecked `Relaxed`-drop deallocation mutant skipping `fence(Acquire)`. -/
@[expose] def arcUnfencedDeallocStep (aid : AllocId)
    (s s' : ConcurrentState) : Prop :=
  s' = deallocState s aid

/-- Concrete two-thread `Arc` state right after `tid 1` decremented
`strong = 1 -> 0` without executing `fence(Acquire)`: both threads read payload
byte `1` (`naRead = [1, 1]`), `tid 0` has `hbCur = [1, 0]`, and `tid 1` has
`hbCur = [0, 1]` with `tid 0`'s clock still stranded in `hbFenceAcq = [1, 0]`.
-/
@[expose] noncomputable def arcMissingFenceState (aid : AllocId) :
    ConcurrentState :=
  let alloc : Allocation :=
    { allocId := aid, alignLog2 := 0, mutability := .mut
      bytes := [.init 0 none, .init 55 none], live := true }
  let payCell : MemoryCellClocks :=
    { naWrite := (0, 0), naRead := [1, 1], atomicOps := none }
  let extra : AllocConcExtra :=
    { allocId := aid, initCell := MemoryCellClocks.empty
      cellClocks := [(1, payCell)], atomicPools := [], moHighWater := [] }
  let th0 : ConcThreadState :=
    { initConcThreadState 0 [] with
      hbClocks := { hbCur := [1, 0], hbFenceAcq := [], hbFenceRel := [] } }
  let th1 : ConcThreadState :=
    { initConcThreadState 1 [] with
      hbClocks := { hbCur := [0, 1], hbFenceAcq := [1, 0], hbFenceRel := [] } }
  { mem := { nextAllocId := aid + 1, allocations := [alloc] }
    callerMem := ⟨[]⟩
    concExtras := [extra]
    threads := [th0, th1]
    sGlobalSc := []
    futexTable := [] }

/-- Negative mutant for `alloc::sync::Arc<T>`: deallocating on `Relaxed`
without `fence(Acquire)` triggers a real Ring-0 data race
(`applyNaWriteRange = .error .undefined`), violates `arcContract.guar`, and
falsifies `VisConePreservedByStep`. -/
theorem arc_missing_acquire_fence_mutant_rejected (ownerMod : VisModuleId)
    (aid : AllocId) :
    applyNaWriteRange 1 [0, 1] 1 1
      (getExtra (arcMissingFenceState aid).concExtras aid) =
        .error .undefined ∧
    ¬ (arcContract ownerMod aid).guar 1 (arcMissingFenceState aid)
        (deallocState (arcMissingFenceState aid) aid) ∧
    ¬ VisConePreservedByStep (arcUnfencedDeallocStep aid)
        (arcVisCone ownerMod aid) := by
  have hFind : findAllocation aid (arcMissingFenceState aid).mem.allocations =
      some { allocId := aid, alignLog2 := 0, mutability := .mut
             bytes := [.init 0 none, .init 55 none], live := true } := by
    dsimp only [arcMissingFenceState, findAllocation]
    rw [nat_beq_refl aid]
    rfl
  have hExtra : getExtra (arcMissingFenceState aid).concExtras aid =
      { allocId := aid, initCell := MemoryCellClocks.empty
        cellClocks := [(1, { naWrite := (0, 0), naRead := [1, 1]
                             atomicOps := none })]
        atomicPools := [], moHighWater := [] } := by
    dsimp only [arcMissingFenceState, getExtra, List.find?]
    rw [nat_beq_refl aid]
  have hInvPre : arcInv aid (arcMissingFenceState aid) := by
    refine ⟨_, hFind, 0, 55, rfl, rfl, fun _ => ⟨1, Or.inr ?_⟩⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [hExtra]; rfl
    · rw [hExtra]; rfl
    · rw [hExtra]; rfl
  have hRace : applyNaWriteRange 1 [0, 1] 1 1
      (getExtra (arcMissingFenceState aid).concExtras aid) =
        .error .undefined := by
    rw [hExtra]
    rfl
  have hNotInvPost :
      ¬ arcInv aid (deallocState (arcMissingFenceState aid) aid) := by
    intro hPost
    let ⟨alloc, hFindD, hBody⟩ := hPost
    dsimp only [deallocState] at hFindD
    rw [findAllocation_map_update_same aid (fun al => { al with live := false })
      (fun _ => rfl) (arcMissingFenceState aid).mem.allocations] at hFindD
    rw [hFind] at hFindD
    injection hFindD with hAl
    subst hAl
    let ⟨_, tid, th, hGet, _, hRd, _⟩ := hBody
    dsimp only [deallocState] at hGet
    dsimp only [deallocState] at hRd
    rw [hExtra] at hRd
    cases tid with
    | zero =>
      dsimp only [arcMissingFenceState, listGet?] at hGet
      injection hGet with hTh0
      subst hTh0
      nomatch hRd
    | succ t1 =>
      cases t1 with
      | zero =>
        dsimp only [arcMissingFenceState, listGet?] at hGet
        injection hGet with hTh1
        subst hTh1
        nomatch hRd
      | succ t2 =>
        dsimp only [arcMissingFenceState, listGet?] at hGet
        nomatch hGet
  refine ⟨hRace, fun hG => hNotInvPost hG.1, fun hPres =>
    hNotInvPost (hPres (arcMissingFenceState aid)
      (deallocState (arcMissingFenceState aid) aid) hInvPre rfl)⟩

/-! ## 6. Open-World Modular Client Composition (End-to-End Wave 3) -/

/-- End-to-end Wave 3 open-world modular composition (`std::sync::Mutex<T>` on
`tid1` / `aid1` composed with `std::sync::OnceLock<T>` on `tid2` / `aid2` for
any disjoint `aid1 ≠ aid2`):
1. Both contracts are `ContractWellFormed`.
2. `OpenWorldModularSound` holds mutually between `stdMutexContract` and
   `onceLockContract`.
3. Every finite interleaving (`ConcReachesCore`) preserves the combined
   encapsulated `VisCone` invariants `[stdMutexVisCone, onceLockVisCone]`. -/
theorem openWorld_stdlib_client_multi_step_sound
    (mod1 mod2 : VisModuleId) (aid1 aid2 : AllocId) (hDisj : aid1 ≠ aid2)
    (dataInv : UInt8 → Prop) (tid1 tid2 : ThreadId)
    (step1 step2 : ThreadId → ConcurrentState →
      StepResult ConcurrentState TerminalOut → Prop)
    (hSafe1 : ∀ s, (stdMutexContract mod1 aid1 dataInv).pre s tid1 →
      AllVisConesHold (stdMutexContract mod1 aid1 dataInv).cones s →
      ConcurrentStepSafeUnderContract step1
        (stdMutexContract mod1 aid1 dataInv) tid1 s ∧
      ∀ s', step1 tid1 s (.step s') →
        (stdMutexContract mod1 aid1 dataInv).pre s' tid1)
    (hSafe2 : ∀ s, (onceLockContract mod2 aid2).pre s tid2 →
      AllVisConesHold (onceLockContract mod2 aid2).cones s →
      ConcurrentStepSafeUnderContract step2
        (onceLockContract mod2 aid2) tid2 s ∧
      ∀ s', step2 tid2 s (.step s') →
        (onceLockContract mod2 aid2).pre s' tid2) :
    ContractWellFormed (stdMutexContract mod1 aid1 dataInv) tid1 ∧
    ContractWellFormed (onceLockContract mod2 aid2) tid2 ∧
    OpenWorldModularSound
      (stdMutexContract mod1 aid1 dataInv)
      (onceLockContract mod2 aid2) tid1 tid2 ∧
    ∀ s₀ s,
      (stdMutexVisCone mod1 aid1 dataInv).inv s₀ →
      (onceLockVisCone mod2 aid2).inv s₀ →
      ConcReachesCore (interleavedStep2 step1 step2 tid1 tid2) s₀ s →
      AllVisConesHold
        [stdMutexVisCone mod1 aid1 dataInv, onceLockVisCone mod2 aid2] s := by
  have hWf1 := stdMutexContract_wellFormed mod1 aid1 dataInv tid1
  have hWf2 := onceLockContract_wellFormed mod2 aid2 tid2
  have hMod : OpenWorldModularSound
      (stdMutexContract mod1 aid1 dataInv)
      (onceLockContract mod2 aid2) tid1 tid2 := by
    constructor
    · intro s s' hG1
      have hEq2 : allocAndExtraEq s s' aid2 :=
        hG1.2.1 aid2 (fun h => hDisj h.symm)
      exact ⟨onceLockMonotonicRel_of_allocSnapshotEq hEq2.1, hG1.2.2⟩
    · intro s s' hG2
      exact ⟨hG2.2.1 aid1 hDisj, hG2.2.2⟩
  refine ⟨hWf1, hWf2, hMod, ?_⟩
  intro s₀ s hInv1 hInv2 hReach
  have hMulti := openWorld_modular_multi_step_sound
    (stdMutexContract mod1 aid1 dataInv)
    (onceLockContract mod2 aid2) tid1 tid2 step1 step2
    hWf1 hWf2 hMod hSafe1 hSafe2
    ⟨hInv1, (allVisConesHold_singleton _ _).mpr hInv1⟩
    ⟨hInv2, (allVisConesHold_singleton _ _).mpr hInv2⟩
    hReach
  exact hMulti.2.2

/-- Open-world modular composition of `std::sync::Mutex<T>` on `aid1` with
`alloc::sync::Arc<T>` on `aid2` (`aid1 ≠ aid2`), preserving both encapsulated
`VisCone` invariants across arbitrary finite interleavings. -/
theorem openWorld_mutex_arc_client_multi_step_sound
    (mod1 mod2 : VisModuleId) (aid1 aid2 : AllocId) (hDisj : aid1 ≠ aid2)
    (dataInv : UInt8 → Prop) (tid1 tid2 : ThreadId)
    (step1 step2 : ThreadId → ConcurrentState →
      StepResult ConcurrentState TerminalOut → Prop)
    (hSafe1 : ∀ s, (stdMutexContract mod1 aid1 dataInv).pre s tid1 →
      AllVisConesHold (stdMutexContract mod1 aid1 dataInv).cones s →
      ConcurrentStepSafeUnderContract step1
        (stdMutexContract mod1 aid1 dataInv) tid1 s ∧
      ∀ s', step1 tid1 s (.step s') →
        (stdMutexContract mod1 aid1 dataInv).pre s' tid1)
    (hSafe2 : ∀ s, (arcContract mod2 aid2).pre s tid2 →
      AllVisConesHold (arcContract mod2 aid2).cones s →
      ConcurrentStepSafeUnderContract step2
        (arcContract mod2 aid2) tid2 s ∧
      ∀ s', step2 tid2 s (.step s') →
        (arcContract mod2 aid2).pre s' tid2) :
    OpenWorldModularSound
      (stdMutexContract mod1 aid1 dataInv)
      (arcContract mod2 aid2) tid1 tid2 ∧
    ∀ s₀ s,
      (stdMutexVisCone mod1 aid1 dataInv).inv s₀ →
      (arcVisCone mod2 aid2).inv s₀ →
      ConcReachesCore (interleavedStep2 step1 step2 tid1 tid2) s₀ s →
      AllVisConesHold
        [stdMutexVisCone mod1 aid1 dataInv, arcVisCone mod2 aid2] s := by
  have hWf1 := stdMutexContract_wellFormed mod1 aid1 dataInv tid1
  have hWf2 := arcContract_wellFormed mod2 aid2 tid2
  have hMod : OpenWorldModularSound
      (stdMutexContract mod1 aid1 dataInv)
      (arcContract mod2 aid2) tid1 tid2 :=
    ⟨fun _ _ hG1 => ⟨hG1.2.1 aid2 (fun h => hDisj h.symm), hG1.2.2⟩,
     fun _ _ hG2 => ⟨hG2.2.1 aid1 hDisj, hG2.2.2⟩⟩
  refine ⟨hMod, ?_⟩
  intro s₀ s hInv1 hInv2 hReach
  exact (openWorld_modular_multi_step_sound
    (stdMutexContract mod1 aid1 dataInv)
    (arcContract mod2 aid2) tid1 tid2 step1 step2
    hWf1 hWf2 hMod hSafe1 hSafe2
    ⟨hInv1, (allVisConesHold_singleton _ _).mpr hInv1⟩
    ⟨hInv2, (allVisConesHold_singleton _ _).mpr hInv2⟩
    hReach).2.2

/-- Concrete `T3b` scoped-thread client initial state with parent thread `0`
and shared live payload allocation `aid = 1`. -/
@[expose] noncomputable def scopedClientInitState : ConcurrentState :=
  let alloc : Allocation :=
    { allocId := 1, alignLog2 := 0, mutability := .mut
      bytes := [.init 0 none], live := true }
  let mem0 : MemoryState := { nextAllocId := 2, allocations := [alloc] }
  { mem := mem0
    callerMem := ⟨[]⟩
    concExtras := syncExtrasWithMem mem0 []
    threads := [initConcThreadState 0 []]
    sGlobalSc := []
    futexTable := [] }

/-- `T3b` scoped thread-join clock-transfer witness exercising
`evalScopeEnterV2`, `evalScopeSpawnV2` (`evalThreadSpawnV2`), child non-atomic
write + `evalFinishThreadWithTlsV2`, blocking of `evalScopeExitV2` while child
is active, and succeeding `evalScopeExitV2` transferring child's `hbCur` into
parent so parent's post-join `applyNaReadRange` succeeds whereas pre-join
`applyNaReadRange` faults `.error .undefined`. -/
theorem scoped_stdlib_client_join_clock_witness :
    ∃ s1 lm1 sid s2 lm2 childTid s3 s4 tls4 s5 lm5,
      evalScopeEnterV2 scopedClientInitState emptyThreadLifecycleMeta 0 =
        some (.step (s1, lm1, sid)) ∧
      evalScopeSpawnV2 s1 lm1 0 sid [] =
        some (.step (s2, lm2, childTid)) ∧
      childTid = 1 ∧
      evalScopeExitV2 s2 lm2 0 sid = none ∧
      (∃ exChild,
        applyNaWriteRange childTid [2, 1] 0 1 (getExtra s2.concExtras 1) =
          .ok exChild ∧
        s3 = { s2 with concExtras := setExtra s2.concExtras exChild }) ∧
      evalFinishThreadWithTlsV2 s3 emptyTlsRuntimeState childTid
        (.returned { ret := .unit }) = some (.step (s4, tls4)) ∧
      applyNaReadRange 0 [3] 0 1 (getExtra s4.concExtras 1) =
        .error .undefined ∧
      evalScopeExitV2 s4 lm2 0 sid = some (.step (s5, lm5)) ∧
      lm5.joinedTids = [1] ∧
      ∃ pTh exRead,
        listGet? s5.threads 0 = some pTh ∧
        applyNaReadRange 0 pTh.hbClocks.hbCur 0 1 (getExtra s5.concExtras 1) =
          .ok exRead := by
  let s1 : ConcurrentState :=
    { scopedClientInitState with
      threads := listSet scopedClientInitState.threads 0
        (tickThreadHb (initConcThreadState 0 [])) }
  let lm1 : ThreadLifecycleMeta :=
    { joinedTids := []
      nextScopeId := 1
      scopes := [{ scopeId := 0, ownerTid := 0, parentFrameDepth := 0
                   childTids := [], closed := false }] }
  let parent1 := tickThreadHb (initConcThreadState 0 [])
  let child1 := threadSpawnChildThread parent1 1 []
  let s2 : ConcurrentState :=
    { s1 with
      threads := listSet s1.threads 0 (tickThreadHb parent1) ++ [child1] }
  let lm2 : ThreadLifecycleMeta :=
    { joinedTids := []
      nextScopeId := 1
      scopes := [{ scopeId := 0, ownerTid := 0, parentFrameDepth := 0
                   childTids := [1], closed := false }] }
  let exChild : AllocConcExtra :=
    removeOverlappingPools
      (setCellClock (getExtra s2.concExtras 1) 0
        { naWrite := (1, 1), naRead := [], atomicOps := none }) 0 1
  let s3 : ConcurrentState :=
    { s2 with concExtras := setExtra s2.concExtras exChild }
  let childDone := tickThreadHb
    { child1 with frames := [], status := .finished (.returned { ret := .unit })
                  waitEpisodeDepth := none }
  let s4 : ConcurrentState :=
    { s3 with threads := listSet s3.threads 1 childDone }
  let parentJoined := threadJoinParentThread (tickThreadHb parent1) childDone
  let s5 : ConcurrentState :=
    { s4 with threads := listSet s4.threads 0 parentJoined }
  let lm5 : ThreadLifecycleMeta :=
    { joinedTids := [1]
      nextScopeId := 1
      scopes := [{ scopeId := 0, ownerTid := 0, parentFrameDepth := 0
                   childTids := [1], closed := true }] }
  refine ⟨s1, lm1, 0, s2, lm2, 1, s3, s4, emptyTlsRuntimeState, s5, lm5,
    rfl, rfl, rfl, rfl, ⟨exChild, rfl, rfl⟩, rfl, rfl, rfl, rfl,
    parentJoined, _, rfl, rfl⟩

/-- Direct `T3b` `evalThreadSpawnV2` clock-isolation witness: spawning child `1`
from parent `0` transfers parent's pre-spawn clock (`[1] <= [1, 1]`) and ticks
parent (`[2]`) so post-spawn parent accesses do NOT falsely happen-before the
child (`hbLe [2] [1, 1] = false`). -/
theorem threadSpawnV2_clock_isolation_witness :
    ∃ sSpawn lmSpawn cid pTh cTh,
      evalThreadSpawnV2 scopedClientInitState emptyThreadLifecycleMeta 0 [] =
        some (.step (sSpawn, lmSpawn, cid)) ∧
      cid = 1 ∧
      listGet? sSpawn.threads 0 = some pTh ∧
      listGet? sSpawn.threads 1 = some cTh ∧
      hbLe [1] cTh.hbClocks.hbCur = true ∧
      hbLe pTh.hbClocks.hbCur cTh.hbClocks.hbCur = false := by
  let p0 := initConcThreadState 0 []
  let c1 := threadSpawnChildThread p0 1 []
  let p1 := tickThreadHb p0
  let sSpawn : ConcurrentState :=
    { scopedClientInitState with threads := [p1, c1] }
  exact ⟨sSpawn, emptyThreadLifecycleMeta, 1, p1, c1,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Minimal 1-block Profile v3 MIR program (`nop; return`) for `T3a`
`evalConcStepV3Tb` + `T3b` `evalScopeExitV3Tb` integration witness. -/
@[expose] noncomputable def tbClientProgram : Program :=
  let body0 : Body :=
    { argumentCount := 0
      locals := [.unit]
      basicBlocks := [{ statements := [.nop], terminator := .return_ }] }
  { bodies := [body0]
    entryDefId := 0
    pointerWidthBits := 64
    mirProfileVersion := 3
    scope := .unit }

/-- Concrete `T3a` + `T3b` Tree Borrows concurrent step and scoped join witness:
spawns a Tree Borrows scoped child (`evalScopeEnterV3Tb`, `evalScopeSpawnV3Tb`),
steps the child through `.nop` and `.return_` under `evalConcStepV3Tb`
(releasing its protector frame on return), and joins it in lockstep via
`evalScopeExitV3Tb`. -/
theorem tb_stdlib_client_step_and_scope_witness :
    let initFrame : FrameTb :=
      { frameId := 0
        frame := { defId := 0, blockIdx := 0, stmtIdx := 0
                   locals := [.immediate (some .unit)] }
        localTags := [.none] }
    let childFrame : FrameTb :=
      { frameId := 1
        frame := { defId := 0, blockIdx := 0, stmtIdx := 0
                   locals := [.immediate (some .unit)] }
        localTags := [.none] }
    let sTb0 : ConcurrentStateTb :=
      { mem := MemoryState.empty
        callerMem := ⟨[]⟩
        tbState :=
          { frames := [{ frameId := 0, protectedTags := [] }]
            allocTrees := [] }
        nextFrameId := 1
        nextTag := 1
        memTags := []
        allocRootTags := []
        exposedTags := []
        concExtras := []
        threads := [initConcThreadStateTb 0 [initFrame]]
        sGlobalSc := []
        futexTable := [] }
    let progMeta : TbProgramMeta := { bodyMeta := [] }
    ∃ s1 lm1 sid s2 lm2 cid s3 s4 s5 lm5,
      evalScopeEnterV3Tb sTb0 emptyThreadLifecycleMeta 0 =
        some (.step (s1, lm1, sid)) ∧
      evalScopeSpawnV3Tb s1 lm1 0 sid [childFrame] =
        some (.step (s2, lm2, cid)) ∧
      cid = 1 ∧
      evalConcStepV3Tb tbClientProgram progMeta ⟨1, .stepNormal⟩ s2 =
        .step s3 ∧
      evalConcStepV3Tb tbClientProgram progMeta ⟨1, .stepNormal⟩ s3 =
        .step s4 ∧
      evalScopeExitV3Tb s4 lm2 0 sid = some (.step (s5, lm5)) ∧
      lm5.joinedTids = [1] := by
  intro initFrame childFrame sTb0 progMeta
  let p1 := tickThreadHbTb (initConcThreadStateTb 0 [initFrame])
  let s1 : ConcurrentStateTb := { sTb0 with threads := [p1] }
  let lm1 : ThreadLifecycleMeta :=
    { joinedTids := [], nextScopeId := 1
      scopes := [{ scopeId := 0, ownerTid := 0, parentFrameDepth := 1
                   childTids := [], closed := false }] }
  let c1 := threadSpawnChildThreadTb p1 1 [childFrame]
  let p2 := tickThreadHbTb p1
  let s2 : ConcurrentStateTb :=
    { s1 with
      tbState := tbEnsureSpawnFrames s1.tbState [childFrame]
      nextFrameId := tbBumpNextFrameId s1.nextFrameId [childFrame]
      threads := [p2, c1] }
  let lm2 : ThreadLifecycleMeta :=
    { joinedTids := [], nextScopeId := 1
      scopes := [{ scopeId := 0, ownerTid := 0, parentFrameDepth := 1
                   childTids := [1], closed := false }] }
  let s3 : ConcurrentStateTb :=
    match evalConcStepV3Tb tbClientProgram progMeta ⟨1, .stepNormal⟩ s2 with
    | .step x => x
    | _ => s2
  let s4 : ConcurrentStateTb :=
    match evalConcStepV3Tb tbClientProgram progMeta ⟨1, .stepNormal⟩ s3 with
    | .step x => x
    | _ => s3
  let s5 : ConcurrentStateTb :=
    match evalScopeExitV3Tb s4 lm2 0 0 with
    | some (.step (x, _)) => x
    | _ => s4
  let lm5 : ThreadLifecycleMeta :=
    { joinedTids := [1], nextScopeId := 1
      scopes := [{ scopeId := 0, ownerTid := 0, parentFrameDepth := 1
                   childTids := [1], closed := true }] }
  refine ⟨s1, lm1, 0, s2, lm2, 1, s3, s4, s5, lm5,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Incompatible external client contract whose guarantee permits clobbering
`stdMutex`'s encapsulated lock byte at `aid1` directly. -/
@[expose] noncomputable def unframedRogueClientContract
    (rogueMod : VisModuleId) (targetAid : AllocId) : ConcurrentFnContract :=
  { ownerModule := rogueMod
    cones := []
    pre := fun _ _ => True
    rely := fun _ _ _ => True
    guar := fun _ s s' => s' = writeLiveByteState s targetAid 0 1
    postNormal := fun _ _ => True
    postUnwind := fun _ _ => True }

/-- Negative mutant: an unframed external client contract that clobbers
`stdMutex`'s lock word fails BOTH `OpenWorldModularSound` against
`stdMutexContract` AND `accessRespectsVisCone` when `rogueMod ≠ ownerMod`. -/
theorem openWorld_unframed_client_mutant_rejected
    (ownerMod rogueMod : VisModuleId) (aid : AllocId) (dataInv : UInt8 → Prop)
    (tid1 tid2 : ThreadId) (hne : rogueMod ≠ ownerMod) :
    ¬ OpenWorldModularSound
        (stdMutexContract ownerMod aid dataInv)
        (unframedRogueClientContract rogueMod aid) tid1 tid2 ∧
    accessRespectsVisCone rogueMod (stdMutexVisCone ownerMod aid dataInv)
        { kind := .write, allocId := aid, offset := 0, size := 1 } = false := by
  refine ⟨?_, (stdMutex_visCone_blocks_external_lock_tamper
    ownerMod rogueMod aid dataInv .write hne).1⟩
  intro hMod
  let alloc0 : Allocation :=
    { allocId := aid, alignLog2 := 0, mutability := .mut
      bytes := [.init 0 none, .init 0 none, .init 0 none], live := true }
  let s0 : ConcurrentState :=
    { mem := { nextAllocId := aid + 1, allocations := [alloc0] }
      callerMem := ⟨[]⟩
      concExtras := []
      threads := [initConcThreadState 0 []]
      sGlobalSc := []
      futexTable := [] }
  have hFind : findAllocation aid s0.mem.allocations = some alloc0 := by
    dsimp only [s0, findAllocation, alloc0]
    rw [nat_beq_refl aid]
    rfl
  have h0 : readLiveByte s0 aid 0 = some 0 := by
    dsimp only [readLiveByte]; rw [hFind]; rfl
  let s1 := writeLiveByteState s0 aid 0 1
  have hRely1 := hMod.2 s0 s1 rfl
  have hByteEq : readLiveByte s1 aid 0 = readLiveByte s0 aid 0 :=
    readLiveByte_of_allocSnapshotEq hRely1.1.1
  have h1 : readLiveByte s1 aid 0 = some 1 :=
    readLiveByte_writeLiveByte_same 1 h0
  rw [h1, h0] at hByteEq
  injection hByteEq with h10
  nomatch h10

end Anneal.WeakMem.RaiiStdSyncProofs

end
