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

namespace Anneal.Stdlib.Convert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::convert`, `Ordering`, and `core::mem` Models

Module `Anneal.Stdlib.Convert`.

Pure specifications, algebraic laws, and zero-`CoreCallOp` Profile v2 MIR
models targeting `call_core_convert_clone_cmp` and `call_core_mem_slice_hint`
(`zerocopy` first-customer):
- `core::cmp::Ordering::{reverse, then, is_eq, is_ne, is_lt, is_gt}`
- `core::convert::identity`
- `From` / `TryFrom` lossless widening and checked narrowing integer conversions
- `core::mem::take` and `core::mem::swap` pure value-level specifications and
  Profile v2 MIR models, plus `core::mem::replace` pure spec and decomposition
  law (`specMemReplace`, `specMemSwap_via_replace`)

Every MIR body executes directly through Anneal's Profile v2 interpreter using
only `Rvalue.discriminant`, `TerminatorKind.switchInt`,
`Rvalue.aggregateOrdering`, `Rvalue.cast .intToInt`, `Rvalue.binaryOp`,
`Rvalue.aggregateOption`, `Rvalue.aggregateTuple`, `Rvalue.use`, and
`TerminatorKind.return_` — zero trusted `CoreCallOp` axioms.

Gap: these bodies use `anneal::stdlib_model::*` identities and pure value-level
signatures (`(uN, uN)` for `swap`/`take`); automated bridging from captured
sysroot `core` MIR (`&mut T` ABIs and generic trait dispatch) is not yet
implemented.
-/

/-! ## Pure Specifications & Algebraic Laws -/

/-- Pure specification of `core::cmp::Ordering::reverse`. -/
@[expose] def specOrderingReverse : OrderingVal → OrderingVal
  | .less => .greater
  | .equal => .equal
  | .greater => .less

/-- Pure specification of `core::cmp::Ordering::then`. -/
@[expose] def specOrderingThen : OrderingVal → OrderingVal → OrderingVal
  | .equal, other => other
  | .less, _ => .less
  | .greater, _ => .greater

/-- Pure specification of `core::cmp::Ordering::is_eq`. -/
@[expose] def specOrderingIsEq : OrderingVal → Bool
  | .equal => true
  | _ => false

/-- Pure specification of `core::cmp::Ordering::is_ne`. -/
@[expose] def specOrderingIsNe : OrderingVal → Bool
  | .equal => false
  | _ => true

/-- Pure specification of `core::cmp::Ordering::is_lt`. -/
@[expose] def specOrderingIsLt : OrderingVal → Bool
  | .less => true
  | _ => false

/-- Pure specification of `core::cmp::Ordering::is_gt`. -/
@[expose] def specOrderingIsGt : OrderingVal → Bool
  | .greater => true
  | _ => false

/-- `Ordering::reverse` is an involution. -/
theorem specOrderingReverse_involutive (o : OrderingVal) :
    specOrderingReverse (specOrderingReverse o) = o := by
  cases o <;> rfl

/-- `Ordering::then` is associative. -/
theorem specOrderingThen_assoc (a b c : OrderingVal) :
    specOrderingThen (specOrderingThen a b) c =
      specOrderingThen a (specOrderingThen b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `Ordering::Equal` is a left identity for `Ordering::then`. -/
theorem specOrderingThen_equal_left (o : OrderingVal) :
    specOrderingThen .equal o = o := rfl

/-- `Ordering::Equal` is a right identity for `Ordering::then`. -/
theorem specOrderingThen_equal_right (o : OrderingVal) :
    specOrderingThen o .equal = o := by
  cases o <;> rfl

/-- `Ordering::reverse` distributes over `Ordering::then`. -/
theorem specOrderingReverse_then (a b : OrderingVal) :
    specOrderingReverse (specOrderingThen a b) =
      specOrderingThen (specOrderingReverse a) (specOrderingReverse b) := by
  cases a <;> cases b <;> rfl

/-- `is_ne` is the exact boolean negation of `is_eq`. -/
theorem specOrderingIsNe_eq_not_isEq (o : OrderingVal) :
    specOrderingIsNe o = !specOrderingIsEq o := by
  cases o <;> rfl

/-- `reverse` swaps `is_lt` and `is_gt` while preserving `is_eq`. -/
theorem specOrdering_reverse_predicates (o : OrderingVal) :
    specOrderingIsLt (specOrderingReverse o) = specOrderingIsGt o ∧
    specOrderingIsGt (specOrderingReverse o) = specOrderingIsLt o ∧
    specOrderingIsEq (specOrderingReverse o) = specOrderingIsEq o := by
  cases o <;> exact ⟨rfl, rfl, rfl⟩

/-- Trichotomy: every `OrderingVal` satisfies exactly one of `is_lt`, `is_eq`,
or `is_gt`. -/
theorem specOrdering_trichotomy (o : OrderingVal) :
    (specOrderingIsLt o = true ∧ specOrderingIsEq o = false ∧
      specOrderingIsGt o = false) ∨
    (specOrderingIsLt o = false ∧ specOrderingIsEq o = true ∧
      specOrderingIsGt o = false) ∨
    (specOrderingIsLt o = false ∧ specOrderingIsEq o = false ∧
      specOrderingIsGt o = true) := by
  cases o with
  | less => exact Or.inl ⟨rfl, rfl, rfl⟩
  | equal => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | greater => exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

/-- Pure specification of `core::convert::identity`. -/
@[expose] def specIdentity {α : Type} (x : α) : α := x

/-- `specIdentity` is idempotent. -/
theorem specIdentity_idem {α : Type} (x : α) :
    specIdentity (specIdentity x) = x := rfl

/-- Pure specification of lossless unsigned `From` widening (`n ↦ n`). -/
@[expose] def specUintFrom (n : Nat) : Nat := n

/-- Pure specification of checked unsigned `TryFrom` narrowing into width
`dstW`: returns `some n` iff `n < uintMod dstW`. -/
@[expose] noncomputable def specUintTryFrom (dstW : IntWidth) (n : Nat) :
    Option Nat :=
  if Nat.blt n (uintMod dstW) then some n else none

/-- Map `Option Nat` to `Val.optionVal` of `mkUint w`. -/
@[expose] noncomputable def optUintVal (w : IntWidth) : Option Nat → Val
  | none => .optionVal none
  | some n => .optionVal (some (.scalar (mkUint w n)))

/-- Monotonicity of `uintMod` with respect to `IntWidth.bitWidth`. -/
theorem uintMod_le_of_bitWidth_le {w1 w2 : IntWidth}
    (h : w1.bitWidth ≤ w2.bitWidth) :
    uintMod w1 ≤ uintMod w2 := by
  cases w1 <;> cases w2 <;> first
    | exact Nat.le_of_ble_eq_true rfl
    | exact False.elim (Nat.not_le_of_gt (by decide) h)

/-- Lossless widening preserves the unsigned range invariant. -/
theorem specUintFrom_lt_dst {w1 w2 : IntWidth} {n : Nat}
    (hW : w1.bitWidth ≤ w2.bitWidth) (hN : n < uintMod w1) :
    specUintFrom n < uintMod w2 :=
  Nat.lt_of_lt_of_le hN (uintMod_le_of_bitWidth_le hW)

/-- `specUintTryFrom dstW n = some n ↔ n < uintMod dstW`. -/
theorem specUintTryFrom_some_iff (dstW : IntWidth) (n : Nat) :
    specUintTryFrom dstW n = some n ↔ n < uintMod dstW := by
  unfold specUintTryFrom
  cases h : Nat.blt n (uintMod dstW) with
  | true => exact ⟨fun _ => (nat_blt_iff _ _).mp h, fun _ => rfl⟩
  | false =>
    constructor
    · intro heq; cases heq
    · intro hlt
      have ht := (nat_blt_iff _ _).mpr hlt
      rw [h] at ht; cases ht

/-- `specUintTryFrom dstW n = none ↔ uintMod dstW ≤ n`. -/
theorem specUintTryFrom_none_iff (dstW : IntWidth) (n : Nat) :
    specUintTryFrom dstW n = none ↔ uintMod dstW ≤ n := by
  unfold specUintTryFrom
  cases h : Nat.blt n (uintMod dstW) with
  | false => exact ⟨fun _ => (nat_blt_false_iff _ _).mp h, fun _ => rfl⟩
  | true =>
    constructor
    · intro heq; cases heq
    · intro hle
      exact False.elim (Nat.not_le_of_gt ((nat_blt_iff _ _).mp h) hle)

/-- Round-trip law: `TryFrom` on any value widened from `srcW` to `dstW`
succeeds with `some n`. -/
theorem specUintTryFrom_from_roundtrip {srcW dstW : IntWidth} {n : Nat}
    (hW : srcW.bitWidth ≤ dstW.bitWidth) (hN : n < uintMod srcW) :
    specUintTryFrom srcW (specUintFrom n) = some n ∧
    specUintTryFrom dstW (specUintFrom n) = some n :=
  ⟨(specUintTryFrom_some_iff srcW n).mpr hN,
   (specUintTryFrom_some_iff dstW n).mpr (specUintFrom_lt_dst hW hN)⟩

/-- Pure value-level specification of `core::mem::swap(a, b)`, returning the
new state `(b, a)`. -/
@[expose] def specMemSwap {α : Type} (a b : α) : α × α := (b, a)

/-- Pure value-level specification of `core::mem::replace(dest, src)`,
returning `(returned_old, new_dest)`. -/
@[expose] def specMemReplace {α : Type} (old src : α) : α × α := (old, src)

/-- Pure value-level specification of `core::mem::take(dest)` with default
value `default`, matching `replace(dest, T::default())`. -/
@[expose] def specMemTake {α : Type} (default old : α) : α × α :=
  specMemReplace old default

/-- `specMemSwap` is an involution. -/
theorem specMemSwap_involutive {α : Type} (a b : α) :
    let p := specMemSwap a b
    specMemSwap p.1 p.2 = (a, b) := rfl

/-- `specMemTake` followed by a second `specMemTake` yields
`(default, default)`. -/
theorem specMemTake_idem {α : Type} (default old : α) :
    specMemTake default (specMemTake default old).2 = (default, default) := rfl

/-- `specMemSwap` decomposes into two `specMemReplace` steps. -/
theorem specMemSwap_via_replace {α : Type} (a b : α) :
    let (oldA, newA) := specMemReplace a b
    let (oldB, newB) := specMemReplace b oldA
    (newA, newB) = specMemSwap a b ∧ oldB = b :=
  ⟨rfl, rfl⟩

/-! ## Pure-MIR Bodies (Zero `CoreCallOp`) -/

/-- Pure-MIR `Body` for `core::cmp::Ordering::reverse(self) -> Ordering`.
Locals: `_0 : Ordering`, `_1 : Ordering`, `_2 : i8`. -/
@[expose] noncomputable def orderingReverseBody : Body :=
  { identity := "anneal::stdlib_model::ordering::reverse"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.ordering, .ordering, .int .i8 true]
    basicBlocks := [
      -- bb0: _2 = discriminant(_1); switchInt(_2) [255: bb1, 0: bb2, _: bb3]
      { statements := [.assign ⟨2, []⟩ (.discriminant ⟨1, []⟩)]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(255, 1), (0, 2)], otherwise := 3 } },
      -- bb1 (Less -> Greater)
      { statements := [.assign ⟨0, []⟩ (.aggregateOrdering 1)]
        terminator := .return_ },
      -- bb2 (Equal -> Equal)
      { statements := [.assign ⟨0, []⟩ (.aggregateOrdering 0)]
        terminator := .return_ },
      -- bb3 (Greater -> Less)
      { statements := [.assign ⟨0, []⟩ (.aggregateOrdering 255)]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `core::cmp::Ordering::then(self, other) -> Ordering`.
Locals: `_0 : Ordering`, `_1 : Ordering`, `_2 : Ordering`, `_3 : i8`. -/
@[expose] noncomputable def orderingThenBody : Body :=
  { identity := "anneal::stdlib_model::ordering::then"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.ordering, .ordering, .ordering, .int .i8 true]
    basicBlocks := [
      { statements := [.assign ⟨3, []⟩ (.discriminant ⟨1, []⟩)]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(0, 1)], otherwise := 2 } },
      -- bb1 (Equal): return other
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))]
        terminator := .return_ },
      -- bb2 (Less/Greater): return self
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
        terminator := .return_ }
    ] }

/-- Helper builder for `Ordering::{is_eq, is_ne, is_lt, is_gt}` pure-MIR
bodies matching tag `tagBits` (`0` = Equal, `255` = Less, `1` = Greater) with
boolean polarity `(onMatch, onOther)`. -/
@[expose] noncomputable def orderingPredBody (ident : String) (tagBits : Nat)
    (onMatch onOther : Bool) : Body :=
  { identity := ident
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .ordering, .int .i8 true]
    basicBlocks := [
      { statements := [.assign ⟨2, []⟩ (.discriminant ⟨1, []⟩)]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(BitVec.ofNat 128 tagBits, 1)], otherwise := 2 } },
      { statements := [
          .assign ⟨0, []⟩
            (.use (.constant ⟨.bool, .scalar (if onMatch then 1 else 0)⟩))
        ]
        terminator := .return_ },
      { statements := [
          .assign ⟨0, []⟩
            (.use (.constant ⟨.bool, .scalar (if onOther then 1 else 0)⟩))
        ]
        terminator := .return_ }
    ] }

@[expose] noncomputable def orderingIsEqBody : Body :=
  orderingPredBody "anneal::stdlib_model::ordering::is_eq" 0 true false

@[expose] noncomputable def orderingIsNeBody : Body :=
  orderingPredBody "anneal::stdlib_model::ordering::is_ne" 0 false true

@[expose] noncomputable def orderingIsLtBody : Body :=
  orderingPredBody "anneal::stdlib_model::ordering::is_lt" 255 true false

@[expose] noncomputable def orderingIsGtBody : Body :=
  orderingPredBody "anneal::stdlib_model::ordering::is_gt" 1 true false

/-- Pure-MIR `Body` for `core::convert::identity<ty>(x: ty) -> ty`.
Locals: `_0 : ty`, `_1 : ty`. -/
@[expose] noncomputable def convertIdentityBody (ty : MirTy) : Body :=
  { identity := "anneal::stdlib_model::convert::identity"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [ty, ty]
    basicBlocks := [
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for lossless unsigned `From<srcW> for dstW` using
`Rvalue.cast .intToInt`.
Locals: `_0 : dstW`, `_1 : srcW`. -/
@[expose] noncomputable def uintFromBody (srcW dstW : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::convert::uint_from"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int dstW false, .int srcW false]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) (.int dstW false))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for checked unsigned `TryFrom<srcW> for dstW`
(returning `Option<dstW>` when `dstW.bitWidth ≤ srcW.bitWidth`).
Locals: `_0 : Option<dstW>`, `_1 : srcW`, `_2 : bool`, `_3 : dstW`. -/
@[expose] noncomputable def uintTryFromBody (srcW dstW : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::convert::uint_try_from"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int dstW false), .int srcW false, .bool,
      .int dstW false]
    basicBlocks := [
      -- bb0: _2 = le(_1, const dstW::MAX); switchInt(_2) [1: bb1, _: bb2]
      { statements := [
          .assign ⟨2, []⟩
            (.binaryOp .le (.copy ⟨1, []⟩)
              (.constant ⟨.int srcW false,
                .scalar (truncateBits srcW (BitVec.ofNat 128 (uintMax dstW)))⟩))
        ]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      -- bb1 (in range): _3 = _1 as dstW; _0 = Some(_3); return
      { statements := [
          .assign ⟨3, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) (.int dstW false)),
          .assign ⟨0, []⟩
            (.aggregateOption 1 (.int dstW false) (some (.copy ⟨3, []⟩)))
        ]
        terminator := .return_ },
      -- bb2 (overflow): _0 = None; return
      { statements := [
          .assign ⟨0, []⟩ (.aggregateOption 0 (.int dstW false) none)
        ]
        terminator := .return_ }
    ] }

/-- Pure value-level MIR `Body` for `core::mem::swap` on `uN`:
`(a, b) ↦ (b, a)`.
Locals: `_0 : (uN, uN)`, `_1 : uN`, `_2 : uN`. -/
@[expose] noncomputable def memSwapPairBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::mem::swap_pair"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.tuple [.int w false, .int w false], .int w false, .int w false]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.aggregateTuple [.copy ⟨2, []⟩, .copy ⟨1, []⟩])
        ]
        terminator := .return_ }
    ] }

/-- Pure value-level MIR `Body` for `core::mem::take` on `uN`:
`old ↦ (old, 0uN)` (returning `(returned_old, new_default)`).
Locals: `_0 : (uN, uN)`, `_1 : uN`. -/
@[expose] noncomputable def memTakeUintBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::mem::take_uint"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.tuple [.int w false, .int w false], .int w false]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩
            (.aggregateTuple [.copy ⟨1, []⟩,
              .constant ⟨.int w false, .scalar 0⟩])
        ]
        terminator := .return_ }
    ] }

/-! ## Operational Execution Proofs (Profile v2) -/

/-- `Ordering::reverse` executes cleanly in Profile v2, preserving caller memory
and returning `specOrderingReverse o`. -/
theorem orderingReverse_exec (cm : CallerMemory) (o : OrderingVal)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 orderingReverseBody
      { args := [.ordering o], callerMem := cm }
      (.ordering (specOrderingReverse o)) := by
  have hInit : initStateV2 (stdlibProg orderingReverseBody)
      { args := [.ordering o], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.ordering o)), .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  cases o with
  | less =>
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.ordering .less)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 255⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.ordering .less)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 255⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.ordering .greater)),
       .immediate (some (.ordering .less)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 255⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.ordering .greater, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | equal =>
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.ordering .equal)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 0⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.ordering .equal)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 0⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.ordering .equal)),
       .immediate (some (.ordering .equal)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 0⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.ordering .equal, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | greater =>
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.ordering .greater)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 3 0
      [.immediate none, .immediate (some (.ordering .greater)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 3 1
      [.immediate (some (.ordering .less)),
       .immediate (some (.ordering .greater)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.ordering .less, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl

/-- `Ordering::then` executes cleanly in Profile v2, preserving caller memory
and returning `specOrderingThen a b`. -/
theorem orderingThen_exec (cm : CallerMemory) (a b : OrderingVal)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 orderingThenBody
      { args := [.ordering a, .ordering b], callerMem := cm }
      (.ordering (specOrderingThen a b)) := by
  have hInit : initStateV2 (stdlibProg orderingThenBody)
      { args := [.ordering a, .ordering b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.ordering a)),
         .immediate (some (.ordering b)), .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  cases a with
  | equal =>
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.ordering .equal)),
       .immediate (some (.ordering b)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 0⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.ordering .equal)),
       .immediate (some (.ordering b)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 0⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.ordering b)), .immediate (some (.ordering .equal)),
       .immediate (some (.ordering b)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 0⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.ordering b, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | less =>
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.ordering .less)),
       .immediate (some (.ordering b)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 255⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.ordering .less)),
       .immediate (some (.ordering b)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 255⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.ordering .less)), .immediate (some (.ordering .less)),
       .immediate (some (.ordering b)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 255⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.ordering .less, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | greater =>
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.ordering .greater)),
       .immediate (some (.ordering b)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.ordering .greater)),
       .immediate (some (.ordering b)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.ordering .greater)),
       .immediate (some (.ordering .greater)),
       .immediate (some (.ordering b)),
       .immediate (some (.scalar ⟨.i8, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.ordering .greater, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl

private theorem orderingPred_exec (ident : String) (tagBits : Nat)
    (onMatch onOther : Bool) (cm : CallerMemory) (o : OrderingVal)
    (hCM : validCallerMemory cm = true)
    (hTag : tagBits = 0 ∨ tagBits = 1 ∨ tagBits = 255) :
    PureStdlibResultV2 (orderingPredBody ident tagBits onMatch onOther)
      { args := [.ordering o], callerMem := cm }
      (.bool (if Nat.beq (orderingTagBits o) tagBits then onMatch
        else onOther)) := by
  have hInit : initStateV2
      (stdlibProg (orderingPredBody ident tagBits onMatch onOther))
      { args := [.ordering o], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.ordering o)), .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hRun : ∀ (tb : Nat) (om oo : Bool) (ov : OrderingVal),
      (tb = 0 ∨ tb = 1 ∨ tb = 255) →
      RunsV2 (stdlibProg (orderingPredBody ident tb om oo))
        (fun o_1 =>
          o_1 = .returned ⟨.bool (if Nat.beq (orderingTagBits ov) tb then om
            else oo), cm⟩)
        (stdlibState cm 0 0
          [.immediate none, .immediate (some (.ordering ov)),
           .immediate none]) := by
    intro tb om oo ov ht
    have hGo : ∀ (tb' : Nat),
        (tb' = 0 ∨ tb' = 1 ∨ tb' = 255) →
        RunsV2 (stdlibProg (orderingPredBody ident tb' om oo))
          (fun o_1 =>
            o_1 = .returned ⟨.bool (if Nat.beq (orderingTagBits ov) tb' then om
              else oo), cm⟩)
          (stdlibState cm 0 0
            [.immediate none, .immediate (some (.ordering ov)),
             .immediate none]) := by
      intro tb' ht'
      cases ht' with
      | inl h0 =>
        subst h0
        cases om <;> cases oo <;> cases ov <;>
        first
        | (apply runsV2_step (s' := stdlibState cm 0 1 _);
           · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl;
           apply runsV2_step (s' := stdlibState cm 1 0 _);
           · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl;
           apply runsV2_step (s' := stdlibState cm 1 1 _);
           · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl;
           apply runsV2_done (out := .returned ⟨.bool _, cm⟩);
           · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl;
           · rfl)
        | (apply runsV2_step (s' := stdlibState cm 0 1 _);
           · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl;
           apply runsV2_step (s' := stdlibState cm 2 0 _);
           · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl;
           apply runsV2_step (s' := stdlibState cm 2 1 _);
           · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl;
           apply runsV2_done (out := .returned ⟨.bool _, cm⟩);
           · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl;
           · rfl)
      | inr ht2 =>
        cases ht2 with
        | inl h1 =>
          subst h1
          cases om <;> cases oo <;> cases ov <;>
          first
          | (apply runsV2_step (s' := stdlibState cm 0 1 _);
             · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl;
             apply runsV2_step (s' := stdlibState cm 1 0 _);
             · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl;
             apply runsV2_step (s' := stdlibState cm 1 1 _);
             · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl;
             apply runsV2_done (out := .returned ⟨.bool _, cm⟩);
             · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl;
             · rfl)
          | (apply runsV2_step (s' := stdlibState cm 0 1 _);
             · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl;
             apply runsV2_step (s' := stdlibState cm 2 0 _);
             · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl;
             apply runsV2_step (s' := stdlibState cm 2 1 _);
             · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl;
             apply runsV2_done (out := .returned ⟨.bool _, cm⟩);
             · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl;
             · rfl)
        | inr h255 =>
          subst h255
          cases om <;> cases oo <;> cases ov <;>
          first
          | (apply runsV2_step (s' := stdlibState cm 0 1 _);
             · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl;
             apply runsV2_step (s' := stdlibState cm 1 0 _);
             · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl;
             apply runsV2_step (s' := stdlibState cm 1 1 _);
             · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl;
             apply runsV2_done (out := .returned ⟨.bool _, cm⟩);
             · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl;
             · rfl)
          | (apply runsV2_step (s' := stdlibState cm 0 1 _);
             · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl;
             apply runsV2_step (s' := stdlibState cm 2 0 _);
             · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl;
             apply runsV2_step (s' := stdlibState cm 2 1 _);
             · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl;
             apply runsV2_done (out := .returned ⟨.bool _, cm⟩);
             · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl;
             · rfl)
    exact hGo tb ht
  exact hRun tagBits onMatch onOther o hTag

/-- `Ordering::is_eq` executes cleanly in Profile v2. -/
theorem orderingIsEq_exec (cm : CallerMemory) (o : OrderingVal)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 orderingIsEqBody
      { args := [.ordering o], callerMem := cm }
      (.bool (specOrderingIsEq o)) := by
  have h := orderingPred_exec "anneal::stdlib_model::ordering::is_eq" 0 true
    false cm o hCM (Or.inl rfl)
  cases o <;> exact h

/-- `Ordering::is_ne` executes cleanly in Profile v2. -/
theorem orderingIsNe_exec (cm : CallerMemory) (o : OrderingVal)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 orderingIsNeBody
      { args := [.ordering o], callerMem := cm }
      (.bool (specOrderingIsNe o)) := by
  have h := orderingPred_exec "anneal::stdlib_model::ordering::is_ne" 0 false
    true cm o hCM (Or.inl rfl)
  cases o <;> exact h

/-- `Ordering::is_lt` executes cleanly in Profile v2. -/
theorem orderingIsLt_exec (cm : CallerMemory) (o : OrderingVal)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 orderingIsLtBody
      { args := [.ordering o], callerMem := cm }
      (.bool (specOrderingIsLt o)) := by
  have h := orderingPred_exec "anneal::stdlib_model::ordering::is_lt" 255 true
    false cm o hCM (Or.inr (Or.inr rfl))
  cases o <;> exact h

/-- `Ordering::is_gt` executes cleanly in Profile v2. -/
theorem orderingIsGt_exec (cm : CallerMemory) (o : OrderingVal)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 orderingIsGtBody
      { args := [.ordering o], callerMem := cm }
      (.bool (specOrderingIsGt o)) := by
  have h := orderingPred_exec "anneal::stdlib_model::ordering::is_gt" 1 true
    false cm o hCM (Or.inr (Or.inl rfl))
  cases o <;> exact h

/-- `core::convert::identity` on any unsigned integer `uN` executes cleanly in
Profile v2, preserving caller memory and returning `specIdentity (.scalar sv)`.
-/
theorem convertIdentity_exec_uint (w : IntWidth) (cm : CallerMemory)
    (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hSv : checkVal (.scalar sv) (.int w false) = true) :
    PureStdlibResultV2 (convertIdentityBody (.int w false))
      { args := [.scalar sv], callerMem := cm }
      (specIdentity (.scalar sv)) := by
  have hChkArgs : checkArgsMatchV2 [.scalar sv] [.int w false] = true := by
    unfold checkArgsMatchV2; change checkVal (.scalar sv) (.int w false) && true = true
    rw [hSv]; rfl
  have hInit : initStateV2 (stdlibProg (convertIdentityBody (.int w false)))
      { args := [.scalar sv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar sv))]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.scalar sv)), .immediate (some (.scalar sv))])
  · refine stdlib_assign_local_ok rfl rfl rfl (by cases w <;> rfl) ?_ rfl
    exact stdlib_writePlaceDestV2_local_imm hSv rfl rfl
  apply runsV2_done (out := .returned ⟨.scalar sv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl)
  · rfl

private theorem evalOperandToSlotV2_copy_local_uint {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {lid : Nat} {w : IntWidth} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some (.int w false))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v))) :
    evalOperandToSlotV2 bodyLocals locals mem (.copy ⟨lid, []⟩) =
      .ok (.int w false, some v, locals, mem) := by
  unfold evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  have hSupp : (!isSupportedV2LocalTy (.int w false)) = false := by
    cases w <;> rfl
  rw [hSupp, ite_false_of (fun hc => by cases hc),
    ite_false_of (fun hc => by cases hc)]

private theorem evalRvalueV2_cast_uint {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {srcW dstW : IntWidth} {sv : ScalarVal}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 1 = some (.int srcW false))
    (hSlot : Trusted.MirSemantics.getElem? locals 1 =
      some (.immediate (some (.scalar sv))))
    (hS : sv.signed = false) :
    evalRvalueV2 bodyLocals locals mem (.int dstW false)
        (.cast .intToInt (.copy ⟨1, []⟩) (.int dstW false)) =
      .ok (.scalar (mkUint dstW (uintVal sv)), locals, mem) := by
  unfold evalRvalueV2
  dsimp only
  rw [evalOperandToSlotV2_copy_local_uint hTy hSlot]
  dsimp only
  have hBad : (!isIntLikeTy (.int srcW false) ||
      !MirTy.beq (.int dstW false) (.int dstW false)) = false := by
    rw [mirTy_int_beq_refl dstW false]
    cases srcW <;> rfl
  rw [hBad, ite_false_of (fun hc => by cases hc)]
  dsimp only [evalIntToIntCast, intLikeBits, mkUint, uintVal]
  rw [hS]
  rfl

/-- Lossless unsigned `From<srcW> for dstW` executes cleanly in Profile v2,
returning `mkUint dstW (specUintFrom (uintVal sv))` whose decoded value equals
`uintVal sv` whenever `srcW.bitWidth ≤ dstW.bitWidth`. -/
theorem uintFrom_exec (srcW dstW : IntWidth) (cm : CallerMemory)
    (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hW : srcW.bitWidth ≤ dstW.bitWidth)
    (hSv : checkVal (.scalar sv) (.int srcW false) = true) :
    PureStdlibResultV2 (uintFromBody srcW dstW)
      { args := [.scalar sv], callerMem := cm }
      (.scalar (mkUint dstW (specUintFrom (uintVal sv)))) ∧
    uintVal (mkUint dstW (specUintFrom (uintVal sv))) = uintVal sv := by
  let ⟨hSw, hSs, _⟩ := checkVal_uint_elim hSv
  have hChkArgs : checkArgsMatchV2 [.scalar sv] [.int srcW false] = true := by
    unfold checkArgsMatchV2
    change checkVal (.scalar sv) (.int srcW false) && true = true
    rw [hSv]; rfl
  have hCastValid : castTypesValid (uintFromBody srcW dstW) = true := by
    unfold castTypesValid uintFromBody
    dsimp only [List.all]
    change MirTy.beq (.int dstW false) (.int dstW false) && true && true = true
    rw [mirTy_int_beq_refl dstW false]; rfl
  have hInit : initStateV2 (stdlibProg (uintFromBody srcW dstW))
      { args := [.scalar sv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar sv))]) :=
    stdlib_init_ok hCM
      rfl rfl rfl rfl hCastValid rfl
      (by cases srcW <;> cases dstW <;> rfl) hChkArgs
      (by cases srcW <;> rfl) (by cases srcW <;> rfl)
      (by cases srcW <;> rfl) rfl rfl
  have hExec : PureStdlibResultV2 (uintFromBody srcW dstW)
      { args := [.scalar sv], callerMem := cm }
      (.scalar (mkUint dstW (specUintFrom (uintVal sv)))) := by
    apply pureStdlibResultV2_of_runs hInit
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate (some (.scalar (mkUint dstW (uintVal sv)))),
       .immediate (some (.scalar sv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalueV2_cast_uint rfl rfl hSs)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint dstW (uintVal sv))
          rfl rfl)
        rfl
    apply runsV2_done
        (out := .returned ⟨.scalar (mkUint dstW (uintVal sv)), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases dstW <;> rfl)
    · rfl
  have hValLt : uintVal sv < uintMod dstW := by
    have h1 : uintVal sv < uintMod srcW := by
      rw [← hSw]; exact uintVal_lt_uintMod sv
    exact specUintFrom_lt_dst hW h1
  have hPres : uintVal (mkUint dstW (specUintFrom (uintVal sv))) = uintVal sv := by
    rw [uintVal_mkUint]
    exact nat_mod_eq_of_lt hValLt
  exact ⟨hExec, hPres⟩

private theorem evalBinOp_le_uint_max (srcW dstW : IntWidth) (sv : ScalarVal)
    (hW : dstW.bitWidth ≤ srcW.bitWidth)
    (hSw : sv.width = srcW) (hSs : sv.signed = false) :
    evalBinOp .le (.scalar sv)
      (.scalar ⟨srcW, false,
        truncateBits srcW (BitVec.ofNat 128 (uintMax dstW))⟩) =
      .ok (.bool (Nat.blt (uintVal sv) (uintMod dstW))) := by
  have hMaxLtDst : uintMax dstW < uintMod dstW := by
    unfold uintMax
    exact Nat.sub_lt (uintMod_pos dstW) (Nat.zero_lt_succ 0)
  have hMaxLtSrc : uintMax dstW < uintMod srcW :=
    Nat.lt_of_lt_of_le hMaxLtDst (uintMod_le_of_bitWidth_le hW)
  cases sv with
  | mk sw ss sb =>
    dsimp only at hSw hSs
    subst hSw; subst hSs
    unfold evalBinOp decodeScalar uintVal
    dsimp only
    rw [stdlib_intWidth_beq_refl sw]
    rw [truncateBits_idem, truncateBits_ofNat_toNat, nat_mod_eq_of_lt hMaxLtSrc]
    change Except.ok (Val.bool
      (decide (Int.ofNat (truncateBits sw sb).toNat ≤
        Int.ofNat (uintMax dstW)))) =
      Except.ok (Val.bool
        (Nat.blt (truncateBits sw sb).toNat (uintMod dstW)))
    cases h : Nat.blt (truncateBits sw sb).toNat (uintMod dstW) with
    | true =>
      have hLt : (truncateBits sw sb).toNat < uintMod dstW :=
        (nat_blt_iff _ _).mp h
      have hLe : (truncateBits sw sb).toNat ≤ uintMax dstW :=
        Nat.le_sub_one_of_lt hLt
      rw [decide_eq_true ((int_ofNat_le_iff _ _).mpr hLe)]
    | false =>
      have hGe : uintMod dstW ≤ (truncateBits sw sb).toNat :=
        (nat_blt_false_iff _ _).mp h
      have hNle : ¬ (Int.ofNat (truncateBits sw sb).toNat ≤
          Int.ofNat (uintMax dstW)) := fun hi => by
        have hLe := (int_ofNat_le_iff _ _).mp hi
        exact Nat.not_lt_of_ge hGe (Nat.lt_of_le_of_lt hLe hMaxLtDst)
      rw [decide_eq_false hNle]

/-- Checked unsigned `TryFrom<srcW> for dstW` (`dstW.bitWidth ≤ srcW.bitWidth`)
executes cleanly in Profile v2, preserving caller memory and returning
`optUintVal dstW (specUintTryFrom dstW (uintVal sv))`. -/
theorem uintTryFrom_exec (srcW dstW : IntWidth) (cm : CallerMemory)
    (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hW : dstW.bitWidth ≤ srcW.bitWidth)
    (hSv : checkVal (.scalar sv) (.int srcW false) = true) :
    PureStdlibResultV2 (uintTryFromBody srcW dstW)
      { args := [.scalar sv], callerMem := cm }
      (optUintVal dstW (specUintTryFrom dstW (uintVal sv))) := by
  let ⟨hSw, hSs, _⟩ := checkVal_uint_elim hSv
  have hChkArgs : checkArgsMatchV2 [.scalar sv] [.int srcW false] = true := by
    unfold checkArgsMatchV2
    change checkVal (.scalar sv) (.int srcW false) && true = true
    rw [hSv]; rfl
  have hCastValid : castTypesValid (uintTryFromBody srcW dstW) = true := by
    unfold castTypesValid uintTryFromBody
    dsimp only [List.all]
    change (MirTy.beq (.int dstW false) (.int dstW false) && true) && true = true
    rw [mirTy_int_beq_refl dstW false]; rfl
  have hInit : initStateV2 (stdlibProg (uintTryFromBody srcW dstW))
      { args := [.scalar sv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar sv)),
         .immediate none, .immediate none]) :=
    stdlib_init_ok hCM
      rfl rfl rfl rfl hCastValid rfl
      (by cases srcW <;> cases dstW <;> rfl) hChkArgs
      (by cases srcW <;> rfl) (by cases srcW <;> rfl)
      (by cases srcW <;> rfl) rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hLe := evalBinOp_le_uint_max srcW dstW sv hW hSw hSs
  have hMaxIdem : truncateBits srcW
      (truncateBits srcW (BitVec.ofNat 128 (uintMax dstW))) =
      truncateBits srcW (BitVec.ofNat 128 (uintMax dstW)) :=
    truncateBits_idem srcW _
  have hMaxBne : (truncateBits srcW
      (truncateBits srcW (BitVec.ofNat 128 (uintMax dstW))) !=
      truncateBits srcW (BitVec.ofNat 128 (uintMax dstW))) = false := by
    rw [hMaxIdem]; unfold bne; rw [beq_self_eq_true]; rfl
  have hConstOp : evalPrimitiveOperandV2 (uintTryFromBody srcW dstW).locals
      [.immediate none, .immediate (some (.scalar sv)),
       .immediate none, .immediate none]
      (entryMemoryWithCaller cm)
      (.constant ⟨.int srcW false,
        .scalar (truncateBits srcW (BitVec.ofNat 128 (uintMax dstW)))⟩) =
      .ok (.scalar ⟨srcW, false,
        truncateBits srcW (BitVec.ofNat 128 (uintMax dstW))⟩,
        [.immediate none, .immediate (some (.scalar sv)),
         .immediate none, .immediate none],
        entryMemoryWithCaller cm) := by
    unfold evalPrimitiveOperandV2 evalOperandToSlotV2 evalConstLit
    dsimp only
    rw [hMaxBne, hMaxIdem]
    cases srcW <;> rfl
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar sv)),
     .immediate (some (.bool (Nat.blt (uintVal sv) (uintMod dstW)))),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
          (by cases srcW <;> rfl) (by cases srcW <;> rfl))
        hConstOp hLe)
      rfl rfl
  unfold specUintTryFrom
  cases hB : Nat.blt (uintVal sv) (uintMod dstW) with
  | true =>
    dsimp only [optUintVal]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar sv)),
       .immediate (some (.bool true)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none, .immediate (some (.scalar sv)),
       .immediate (some (.bool true)),
       .immediate (some (.scalar (mkUint dstW (uintVal sv))))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalueV2_cast_uint rfl rfl hSs)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint dstW (uintVal sv))
          rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 1 2
      [.immediate (some (.optionVal (some (.scalar (mkUint dstW (uintVal sv)))))),
       .immediate (some (.scalar sv)),
       .immediate (some (.bool true)),
       .immediate (some (.scalar (mkUint dstW (uintVal sv))))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_some_ok
          (by unfold MirTy.beq; exact mirTy_int_beq_refl dstW false)
          (evalOperandToSlotV2_copy_local_uint rfl rfl)
          (mirTy_int_beq_refl dstW false)
          (checkValV2_mkUint dstW (uintVal sv)))
        (stdlib_writePlaceDestV2_local_imm
          (checkValV2_option_some (checkValV2_mkUint dstW (uintVal sv))) rfl rfl)
        rfl
    apply runsV2_done
        (out := .returned
          ⟨.optionVal (some (.scalar (mkUint dstW (uintVal sv)))), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases dstW <;> rfl) (by cases dstW <;> rfl) (by cases dstW <;> rfl)
    · rfl
  | false =>
    dsimp only [optUintVal]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar sv)),
       .immediate (some (.bool false)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.optionVal none)), .immediate (some (.scalar sv)),
       .immediate (some (.bool false)), .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_none_ok
          (by unfold MirTy.beq; exact mirTy_int_beq_refl dstW false))
        rfl rfl
    apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases dstW <;> rfl) (by cases dstW <;> rfl) (by cases dstW <;> rfl)
    · rfl

/-- Pure value-level `core::mem::swap` on `uN` executes cleanly in Profile v2,
returning `.tuple [.scalar b, .scalar a]` matching `specMemSwap`. -/
theorem memSwapPair_exec (w : IntWidth) (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (memSwapPairBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.tuple [(specMemSwap (.scalar a) (.scalar b)).1,
               (specMemSwap (.scalar a) (.scalar b)).2]) := by
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w false, .int w false] = true := by
    unfold checkArgsMatchV2
    change checkVal (.scalar a) (.int w false) &&
      (checkVal (.scalar b) (.int w false) && true) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (memSwapPairBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b))]) :=
    stdlib_init_ok hCM
      rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hAgg : evalRvalueV2 (memSwapPairBody w).locals
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b))]
      (entryMemoryWithCaller cm) (.tuple [.int w false, .int w false])
      (.aggregateTuple [.copy ⟨2, []⟩, .copy ⟨1, []⟩]) =
      .ok (.tuple [.scalar b, .scalar a],
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b))],
        entryMemoryWithCaller cm) := by
    cases w <;> (
      change (if (!((checkVal (.scalar b) (.int _ false) &&
          (checkVal (.scalar a) (.int _ false) && true)))) = true then
        Except.error FaultKind.unsupported
        else Except.ok (Val.tuple [.scalar b, .scalar a], _, _)) = _
      rw [hA, hB]; rfl)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.tuple [.scalar b, .scalar a])),
     .immediate (some (.scalar a)), .immediate (some (.scalar b))])
  · exact stdlib_assign_local_ok rfl rfl rfl hAgg
      (stdlib_writePlaceDestV2_local_imm (checkValV2_tuple2 hB hA) rfl rfl)
      (by cases w <;> rfl)
  apply runsV2_done (out := .returned ⟨.tuple [.scalar b, .scalar a], cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  · rfl

/-- Pure value-level `core::mem::take` on `uN` executes cleanly in Profile v2,
returning `.tuple [.scalar old, .scalar (mkUint w 0)]` matching `specMemTake`.
-/
theorem memTakeUint_exec (w : IntWidth) (cm : CallerMemory) (old : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hOld : checkVal (.scalar old) (.int w false) = true) :
    PureStdlibResultV2 (memTakeUintBody w)
      { args := [.scalar old], callerMem := cm }
      (.tuple [(specMemTake (.scalar (mkUint w 0)) (.scalar old)).1,
               (specMemTake (.scalar (mkUint w 0)) (.scalar old)).2]) := by
  have hZeroEq : mkUint w 0 = ⟨w, false, BitVec.ofNat 128 0⟩ := by
    unfold mkUint
    exact congrArg (ScalarVal.mk w false)
      (stdlib_truncateBits_ofNat_of_lt (uintMod_pos w))
  have hChkZero : checkVal (.scalar (mkUint w 0)) (.int w false) = true :=
    checkValV2_mkUint w 0
  have hChkArgs : checkArgsMatchV2 [.scalar old] [.int w false] = true := by
    unfold checkArgsMatchV2
    change checkVal (.scalar old) (.int w false) && true = true
    rw [hOld]; rfl
  have hInit : initStateV2 (stdlibProg (memTakeUintBody w))
      { args := [.scalar old], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar old))]) :=
    stdlib_init_ok hCM
      rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hAgg : evalRvalueV2 (memTakeUintBody w).locals
      [.immediate none, .immediate (some (.scalar old))]
      (entryMemoryWithCaller cm) (.tuple [.int w false, .int w false])
      (.aggregateTuple [.copy ⟨1, []⟩, .constant ⟨.int w false, .scalar 0⟩]) =
      .ok (.tuple [.scalar old, .scalar (mkUint w 0)],
        [.immediate none, .immediate (some (.scalar old))],
        entryMemoryWithCaller cm) := by
    rw [hZeroEq]
    have hChkZeroRaw :
        checkVal (.scalar ⟨w, false, BitVec.ofNat 128 0⟩) (.int w false) =
          true := by
      rw [← hZeroEq]; exact hChkZero
    cases w <;> (
      change (if (!((checkVal (.scalar old) (.int _ false) &&
          (checkVal (.scalar ⟨_, false, BitVec.ofNat 128 0⟩) (.int _ false) &&
            true)))) = true then
        Except.error FaultKind.unsupported
        else Except.ok (Val.tuple [.scalar old,
          .scalar ⟨_, false, BitVec.ofNat 128 0⟩], _, _)) = _
      rw [hOld, hChkZeroRaw]; rfl)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.tuple [.scalar old, .scalar (mkUint w 0)])),
     .immediate (some (.scalar old))])
  · exact stdlib_assign_local_ok rfl rfl rfl hAgg
      (stdlib_writePlaceDestV2_local_imm (checkValV2_tuple2 hOld hChkZero)
        rfl rfl)
      (by cases w <;> rfl)
  apply runsV2_done
      (out := .returned ⟨.tuple [.scalar old, .scalar (mkUint w 0)], cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  · rfl

end Anneal.Stdlib.Convert

end
