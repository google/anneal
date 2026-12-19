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
public import Anneal.Core.ResPCM

public section

namespace Anneal.WeakMem

open Anneal.Core

/-!
# Model-Parametric Clock View Interface (`Anneal.WeakMem.ViewModel`)

Zero-TCB Pass-1-portable (`0` `Trusted.*` imports, `0` `sorry`, `0` banned
tactics, `0` `._unsafe_rec`) join-semilattice view interface `ClockViewModel V`.

Parameterizing `WeakMem.{VProp, Protocols, FenceModalities, MustRelease}` over
an arbitrary `ClockViewModel V` decouples the weak-memory separation logic from
any concrete operational clock representation:
- `vclockViewModel : ClockViewModel Anneal.Core.VClock` connects directly to
  `Anneal.Core.ResPCM.VClock`.
- `prodViewModel` composes independent view families (such as
  `(MoView, HbClock)` in `ProtoDenseModel` and the Ring-0 `Trusted.Concurrency`
  bridge) in lockstep.
-/

/-- Abstract join-semilattice interface for monotonic thread/message clock
views (`V : Type`). Unlike concrete `VClock`, `ClockViewModel` permits
per-location coherence views (`MoView`), vector clocks (`HbClock`), and
lockstep product views without altering `WeakMem` logic theorems. -/
structure ClockViewModel (V : Type) where
  le : V → V → Prop
  bot : V
  join : V → V → V
  le_refl : ∀ v : V, le v v
  le_trans : ∀ {a b c : V}, le a b → le b c → le a c
  bot_le : ∀ v : V, le bot v
  le_join_left : ∀ a b : V, le a (join a b)
  le_join_right : ∀ a b : V, le b (join a b)
  join_lub : ∀ {a b c : V}, le a c → le b c → le (join a b) c

namespace ClockViewModel

/-- Left monotonicity of `join`. -/
theorem join_mono_left {V : Type} (vm : ClockViewModel V)
    {a₁ a₂ : V} (h : vm.le a₁ a₂) (b : V) :
    vm.le (vm.join a₁ b) (vm.join a₂ b) :=
  vm.join_lub (vm.le_trans h (vm.le_join_left a₂ b)) (vm.le_join_right a₂ b)

/-- Right monotonicity of `join`. -/
theorem join_mono_right {V : Type} (vm : ClockViewModel V)
    (a : V) {b₁ b₂ : V} (h : vm.le b₁ b₂) :
    vm.le (vm.join a b₁) (vm.join a b₂) :=
  vm.join_lub (vm.le_join_left a b₂) (vm.le_trans h (vm.le_join_right a b₂))

/-- Simultaneous monotonicity of `join` in both arguments. -/
theorem join_mono {V : Type} (vm : ClockViewModel V)
    {a₁ a₂ b₁ b₂ : V} (ha : vm.le a₁ a₂) (hb : vm.le b₁ b₂) :
    vm.le (vm.join a₁ b₁) (vm.join a₂ b₂) :=
  vm.le_trans (vm.join_mono_left ha b₁) (vm.join_mono_right a₂ hb)

/-- Commutativity up to `le` (`a ⊔ b ≤ b ⊔ a`). -/
theorem join_comm_le {V : Type} (vm : ClockViewModel V) (a b : V) :
    vm.le (vm.join a b) (vm.join b a) :=
  vm.join_lub (vm.le_join_right b a) (vm.le_join_left b a)

/-- Idempotence up to `le` (`a ⊔ a ≤ a`). -/
theorem join_idem_le {V : Type} (vm : ClockViewModel V) (a : V) :
    vm.le (vm.join a a) a :=
  vm.join_lub (vm.le_refl a) (vm.le_refl a)

/-- Forward associativity up to `le` (`(a ⊔ b) ⊔ c ≤ a ⊔ (b ⊔ c)`). -/
theorem join_assoc_left_le {V : Type} (vm : ClockViewModel V) (a b c : V) :
    vm.le (vm.join (vm.join a b) c) (vm.join a (vm.join b c)) :=
  vm.join_lub
    (vm.join_lub
      (vm.le_join_left a (vm.join b c))
      (vm.le_trans (vm.le_join_left b c) (vm.le_join_right a (vm.join b c))))
    (vm.le_trans (vm.le_join_right b c) (vm.le_join_right a (vm.join b c)))

/-- Backward associativity up to `le` (`a ⊔ (b ⊔ c) ≤ (a ⊔ b) ⊔ c`). -/
theorem join_assoc_right_le {V : Type} (vm : ClockViewModel V) (a b c : V) :
    vm.le (vm.join a (vm.join b c)) (vm.join (vm.join a b) c) :=
  vm.join_lub
    (vm.le_trans (vm.le_join_left a b) (vm.le_join_left (vm.join a b) c))
    (vm.join_lub
      (vm.le_trans (vm.le_join_right a b) (vm.le_join_left (vm.join a b) c))
      (vm.le_join_right (vm.join a b) c))

/-- Left unit law up to `le` (`bot ⊔ v ≤ v`). -/
theorem join_bot_left_le {V : Type} (vm : ClockViewModel V) (v : V) :
    vm.le (vm.join vm.bot v) v :=
  vm.join_lub (vm.bot_le v) (vm.le_refl v)

/-- Right unit law up to `le` (`v ⊔ bot ≤ v`). -/
theorem join_bot_right_le {V : Type} (vm : ClockViewModel V) (v : V) :
    vm.le (vm.join v vm.bot) v :=
  vm.join_lub (vm.le_refl v) (vm.bot_le v)

end ClockViewModel

/-- Concrete `ClockViewModel` instance for `Anneal.Core.VClock`. -/
@[expose] def vclockViewModel : ClockViewModel VClock where
  le := VClockLe
  bot := vclockEmpty
  join := vclockJoin
  le_refl := vclockLe_refl
  le_trans := fun hab hbc => vclockLe_trans hab hbc
  bot_le := fun _ _ => Nat.zero_le _
  le_join_left := vclockLe_join_left
  le_join_right := vclockLe_join_right
  join_lub := fun h1 h2 => vclockLe_join_lub h1 h2

/-- Pointwise product of two `ClockViewModel`s for lockstep multi-clock
semantics (e.g. `(MoView × HbClock)`). -/
@[expose] def prodViewModel {V₁ V₂ : Type}
    (vm₁ : ClockViewModel V₁) (vm₂ : ClockViewModel V₂) :
    ClockViewModel (V₁ × V₂) where
  le a b := vm₁.le a.1 b.1 ∧ vm₂.le a.2 b.2
  bot := (vm₁.bot, vm₂.bot)
  join a b := (vm₁.join a.1 b.1, vm₂.join a.2 b.2)
  le_refl v := ⟨vm₁.le_refl v.1, vm₂.le_refl v.2⟩
  le_trans hab hbc := ⟨vm₁.le_trans hab.1 hbc.1, vm₂.le_trans hab.2 hbc.2⟩
  bot_le v := ⟨vm₁.bot_le v.1, vm₂.bot_le v.2⟩
  le_join_left a b := ⟨vm₁.le_join_left a.1 b.1, vm₂.le_join_left a.2 b.2⟩
  le_join_right a b := ⟨vm₁.le_join_right a.1 b.1, vm₂.le_join_right a.2 b.2⟩
  join_lub h1 h2 := ⟨vm₁.join_lub h1.1 h2.1, vm₂.join_lub h1.2 h2.2⟩

end Anneal.WeakMem

end
