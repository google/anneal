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
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Trusted
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Anneal.MirWp
public import Anneal.Generics.SymTy

@[expose] public section

namespace Anneal.Generics

open Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp

/-!
# Unsafe-Trait Contracts, Selection Consistency, and Derive Lemmas
(`Anneal.Generics.Contracts`)

Zero-TCB (`theory/`) specification surface for `unsafe trait` safety contracts:

1. **Contract predicates over Ring-0 queries (`ContractFromZeros`,
   `ContractFromBytes`, `ContractUnaligned`, `ContractImmutable`,
   `ContractKnownLayout`, `ContractZeroValidAtomic`):** Stated directly over
   `layoutOfTyV2`, `decodeValV2`, and `dstLayoutOf` so errors cost coverage,
   never soundness.
2. **Trait-selection check (`selectionSelfMatches`):** Verifies recorded
   instantiated impl `Self` types against call-site `Self` types via
   `MirTy.beq` with propositional reflection (`selectionSelfMatches_iff`).
3. **Hierarchy, derive-shape lemmas, and negative canaries:** Proves
   `FromBytes → FromZeros`, `FromBytes` for integers, `Unaligned` derive shape,
   and refutes `FromBytes for bool`, `FromZeros`/`FromBytes` for `&u8`,
   `Box<u8>`, `Vec<u8>`, ref-bearing `.recAdt`/`.adtEnum`,
   `Unaligned for u32`, and mismatched impl selections.
-/

/-! ## 1. Byte Initialization Helpers -/

/-- Return `true` iff every byte in `bs` is initialized (`.init _ _`). -/
noncomputable def allBytesInit : List AllocByte → Bool
  | [] => true
  | .uninit :: _ => false
  | .init _ _ :: rest => allBytesInit rest

/-- A replicated initialized byte list has `allBytesInit = true`. -/
theorem allBytesInit_replicate (n : Nat) (b : UInt8) (p : Option AllocId) :
    allBytesInit (List.replicate n (.init b p)) = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change allBytesInit (.init b p :: List.replicate k (.init b p)) = true
    exact ih

/-- `allBytesInit` guarantees `initBytes?` returns `some raw` of the same
length. -/
theorem initBytes?_of_allBytesInit :
    ∀ bs : List AllocByte, allBytesInit bs = true →
      ∃ raw : List UInt8, initBytes? bs = some raw ∧ raw.length = bs.length
  | [], _ => ⟨[], rfl, rfl⟩
  | .uninit :: _, h => by cases h
  | .init b _ :: rest, h => by
    have hRest : allBytesInit rest = true := h
    cases hRec : initBytes?_of_allBytesInit rest hRest with
    | intro raw hRaw =>
      refine ⟨b :: raw, ?_, ?_⟩
      · change (match initBytes? rest with
          | some bs' => some (b :: bs')
          | none => none) = some (b :: raw)
        rw [hRaw.1]
      · dsimp [List.length]
        rw [hRaw.2]

/-- Strict upper bound `natOfLeBytes bs < 256 ^ bs.length`. -/
private theorem natOfLeBytes_lt_pow :
    ∀ (bs : List UInt8), natOfLeBytes bs < Nat.pow 256 bs.length
  | [] => by unfold natOfLeBytes; decide
  | b :: rest => by
    unfold natOfLeBytes
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have hr : natOfLeBytes rest + 1 ≤ Nat.pow 256 rest.length :=
      natOfLeBytes_lt_pow rest
    have hStep :
        b.toNat + 256 * natOfLeBytes rest < 256 + 256 * natOfLeBytes rest :=
      Nat.add_lt_add_right hb (256 * natOfLeBytes rest)
    have hMul :
        256 + 256 * natOfLeBytes rest = 256 * (natOfLeBytes rest + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have hBound :
        256 * (natOfLeBytes rest + 1) ≤ 256 * Nat.pow 256 rest.length :=
      Nat.mul_le_mul_left 256 hr
    have hPow :
        256 * Nat.pow 256 rest.length = Nat.pow 256 (rest.length + 1) :=
      Nat.mul_comm 256 (Nat.pow 256 rest.length)
    rw [hMul] at hStep
    dsimp [List.length]
    rw [← hPow]
    exact Nat.lt_of_lt_of_le hStep hBound

/-- `intWidthModulus w` equals `256 ^ (intLayout w).size` for all six
widths. -/
private theorem intWidthModulus_eq_pow256 (w : IntWidth) :
    Nat.pow 256 (intLayout w).size = intWidthModulus w := by
  cases w <;> rfl

/-- Length of `List.replicate n x` is `n`. -/
theorem length_replicate_allocByte (n : Nat) (x : AllocByte) :
    (List.replicate n x).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (x :: List.replicate k x).length = k + 1
    dsimp [List.length]
    rw [ih]

/-! ## 2. Unsafe-Trait Safety Contracts -/

/-- Safety contract for `zerocopy::FromZeros`: `τ` is an admitted Profile v2
local type (`isSupportedV2LocalTy τ = true`, which excludes `.ref` leaves in
`.recAdt` and `.ref .mut` leaves in `.adtEnum`), has a Profile v2 layout, and
all-zero initialized bytes of length `lay.size` decode to a valid, well-formed,
reference/handle-valid value (`checkValV2` and `refsValidInMem` against every
`MemoryState`, rejecting invalid `.ref .shared` values in `isRefEnumTyV2`
`.adtEnum` types as well as top-level references and heap handles). -/
def ContractFromZeros (τ : MirTy) : Prop :=
  isSupportedV2LocalTy τ = true ∧
  ∃ lay : LayoutData,
    layoutOfTyV2 τ = some lay ∧
    ∃ v : Val,
      decodeValV2 profileV2TargetEndian τ
        (List.replicate lay.size (.init 0 none)) = .ok (some v) ∧
      checkValV2 v τ = true ∧
      ∀ m : MemoryState, refsValidInMem m τ v = true

/-- Safety contract for `zerocopy::FromBytes`: `τ` is an admitted Profile v2
local type, has a Profile v2 layout, and every initialized byte sequence of
length `lay.size` decodes to a valid, well-formed, reference/handle-valid value
of type `τ`. -/
def ContractFromBytes (τ : MirTy) : Prop :=
  isSupportedV2LocalTy τ = true ∧
  ∃ lay : LayoutData,
    layoutOfTyV2 τ = some lay ∧
    ∀ bs : List AllocByte,
      bs.length = lay.size →
      allBytesInit bs = true →
      ∃ v : Val,
        decodeValV2 profileV2TargetEndian τ bs = .ok (some v) ∧
        checkValV2 v τ = true ∧
        ∀ m : MemoryState, refsValidInMem m τ v = true

/-- Safety contract for `zerocopy::Unaligned`: `τ` has alignment `1`
(`alignLog2 = 0`). -/
def ContractUnaligned (τ : MirTy) : Prop :=
  ∃ lay : LayoutData,
    layoutOfTyV2 τ = some lay ∧ lay.alignLog2 = 0

/-- Safety contract for `zerocopy::Immutable` parameterized over an
`UnsafeCell`-reachability predicate (kept distinct from `Freeze`). -/
def ContractImmutable (hasUnsafeCell : MirTy → Bool) (τ : MirTy) : Prop :=
  hasUnsafeCell τ = false

/-- Safety contract for `zerocopy::KnownLayout::LAYOUT`: `dstLayoutOf τ`
matches the `(size, alignBytes)` descriptor. -/
def ContractKnownLayout (τ : MirTy) (size alignBytes : Nat) : Prop :=
  dstLayoutOf τ = some (size, alignBytes)

/-- Safety contract for `ZeroValidAtomic`: all-zero bytes are valid. -/
def ContractZeroValidAtomic (τ : MirTy) : Prop :=
  ContractFromZeros τ

/-! ## 3. Trait-Selection Consistency Check -/

/-- Cheap capture/theory check that a recorded trait impl's instantiated `Self`
type equals the call site's `Self` type (`MirTy.beq`). -/
noncomputable def selectionSelfMatches
    (declaredSelf actualSelf : MirTy) : Bool :=
  MirTy.beq declaredSelf actualSelf

/-- Propositional reflection for `selectionSelfMatches`. -/
theorem selectionSelfMatches_iff {declaredSelf actualSelf : MirTy} :
    selectionSelfMatches declaredSelf actualSelf = true ↔
      declaredSelf = actualSelf :=
  MirTy.beq_iff

/-! ## 4. Contract Hierarchy and Derive-Shape Lemmas -/

/-- Every `FromBytes` type satisfies `FromZeros`. -/
theorem contractFromZeros_of_contractFromBytes {τ : MirTy}
    (h : ContractFromBytes τ) : ContractFromZeros τ := by
  refine ⟨h.1, ?_⟩
  cases h.2 with
  | intro lay hLay =>
    refine ⟨lay, hLay.1, ?_⟩
    exact hLay.2 (List.replicate lay.size (.init 0 none))
      (length_replicate_allocByte lay.size (.init 0 none))
      (allBytesInit_replicate lay.size 0 none)

/-- Every fixed-width or pointer-sized integer type satisfies
`ContractFromBytes`. -/
theorem contractFromBytes_int (w : IntWidth) (s : Bool) :
    ContractFromBytes (.int w s) := by
  refine ⟨?_, intLayout w, layoutOfTyV2_int w s, ?_⟩
  · unfold isSupportedV2LocalTy
    rfl
  intro bs hLen hInit
  cases hRaw : initBytes?_of_allBytesInit bs hInit with
  | intro raw hPair =>
    have hInitEq : initBytes? bs = some raw := hPair.1
    have hRawLen : raw.length = (intLayout w).size :=
      Eq.trans hPair.2 hLen
    have hBeq : Nat.beq bs.length (intLayout w).size = true := by
      rw [hLen]
      exact Nat.beq_refl (intLayout w).size
    have hNatLt :
        decodeUInt profileV2TargetEndian raw < intWidthModulus w := by
      change natOfLeBytes raw < intWidthModulus w
      have hLt := natOfLeBytes_lt_pow raw
      rw [hRawLen, intWidthModulus_eq_pow256 w] at hLt
      exact hLt
    let bits : BitVec 128 :=
      BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)
    have hBitsLt : bits.toNat < intWidthModulus w := by
      have hMod : bits.toNat ≤ decodeUInt profileV2TargetEndian raw :=
        Nat.mod_le (decodeUInt profileV2TargetEndian raw) (Nat.pow 2 128)
      exact Nat.lt_of_le_of_lt hMod hNatLt
    have hTr : truncateBits w bits = bits :=
      truncateBits_of_toNat_lt hBitsLt
    have hBne : (truncateBits w bits != bits) = false := by
      rw [hTr]
      unfold bne
      rw [beq_self_eq_true bits]
      rfl
    refine ⟨.scalar ⟨w, s, truncateBits w bits⟩, ?_, ?_, ?_⟩
    · change decodeVal profileV2TargetEndian (.int w s) bs = .ok (some _)
      dsimp [decodeVal, layoutOfTy]
      rw [hBeq]
      have hNonZero : Nat.beq (intLayout w).size 0 = false := by
        cases w <;> rfl
      rw [hNonZero]
      dsimp
      rw [hInitEq]
      dsimp [evalConstLit]
      rw [hBne]
      rfl
    · exact checkVal_scalar_truncateBits w s bits
    · intro m
      exact (refsValidInMem_of_noRef_noHandle m _).1 w s

/-- Every integer type satisfies `ContractFromZeros`. -/
theorem contractFromZeros_int (w : IntWidth) (s : Bool) :
    ContractFromZeros (.int w s) :=
  contractFromZeros_of_contractFromBytes (contractFromBytes_int w s)

/-- `u8` and `i8` satisfy `ContractUnaligned`. -/
theorem contractUnaligned_i8 (s : Bool) :
    ContractUnaligned (.int .i8 s) :=
  ⟨⟨1, 0⟩, rfl, rfl⟩

/-- `bool` satisfies `ContractUnaligned`. -/
theorem contractUnaligned_bool : ContractUnaligned .bool :=
  ⟨⟨1, 0⟩, rfl, rfl⟩

/-- `()` satisfies `ContractUnaligned`. -/
theorem contractUnaligned_unit : ContractUnaligned .unit :=
  ⟨⟨0, 0⟩, rfl, rfl⟩

/-- Derive-shape lemma for `#[derive(Unaligned)]` on a naturally 1-aligned
struct (`alignLog2 = 0`, where current `structFieldSpansV2` requires every field
to have `alignLog2 ≤ 0`; packed `Unalign<T>` over `align(T) > 1` awaits the
Ring-0 packed-field rule). -/
theorem derive_unaligned_struct (l : StructLayout) (fs : List MirTy)
    (hLayout : layoutOfTyV2 (.struct_ l fs) = some ⟨l.size, 0⟩) :
    ContractUnaligned (.struct_ l fs) :=
  ⟨⟨l.size, 0⟩, hLayout, rfl⟩

/-- Derive-shape lemma for `#[derive(Unaligned)]` on fixed arrays `[T; n]` when
the element's array layout has `alignLog2 = 0`. -/
theorem derive_unaligned_array (elem : MirTy) (len : Nat) (sz : Nat)
    (hElem : layoutOfArrayV2 elem = some ⟨sz, 0⟩) :
    ContractUnaligned (.array elem len) := by
  refine ⟨⟨len * sz, 0⟩, ?_, rfl⟩
  rw [layoutOfTyV2_array, hElem]

/-! ## 5. Kernel-Checked Negative Canaries -/

/-- Negative canary: `unsafe impl FromBytes for bool` is false because byte
`2` is initialized yet invalid for `bool`. -/
theorem canary_fromBytes_bool_false : ¬ ContractFromBytes .bool := by
  intro h
  cases h.2 with
  | intro lay hLay =>
    have hLayEq : lay = ⟨1, 0⟩ := by
      have h0 := hLay.1
      change some ⟨1, 0⟩ = some lay at h0
      injection h0 with hEq
      exact hEq.symm
    subst hLayEq
    have hDec := hLay.2 [.init 2 none] rfl rfl
    cases hDec with
    | intro v hv =>
      have hvDec := hv.1
      change Except.error FaultKind.undefined = Except.ok (some v) at hvDec
      nomatch hvDec

/-- Negative canary: `&u8` fails `ContractFromZeros` because all-zero bytes
decode to a null pointer rejected by `refsValidInMem`. -/
theorem canary_fromZeros_ref_u8_false :
    ¬ ContractFromZeros (.ref .shared (.int .i8 false)) := by
  intro h
  cases h.2 with
  | intro lay hLay =>
    have hLayEq : lay = ⟨8, 3⟩ := by
      have h0 := hLay.1
      change some ⟨8, 3⟩ = some lay at h0
      injection h0 with hEq
      exact hEq.symm
    subst hLayEq
    cases hLay.2 with
    | intro v hv =>
      have hvDec := hv.1
      change Except.ok (some (.ptr ⟨none, UInt64.ofNat 0, .isize⟩)) =
        Except.ok (some v) at hvDec
      injection hvDec with hOpt
      injection hOpt with hvEq
      subst hvEq
      have hRef := hv.2.2 MemoryState.empty
      change false = true at hRef
      nomatch hRef

/-- Negative canary: `&u8` fails `ContractFromBytes` (via `FromZeros`). -/
theorem canary_fromBytes_ref_u8_false :
    ¬ ContractFromBytes (.ref .shared (.int .i8 false)) :=
  fun h =>
    canary_fromZeros_ref_u8_false (contractFromZeros_of_contractFromBytes h)

/-- Negative canary: `Box<u8>` fails `ContractFromZeros` because all-zero bytes
decode to a null `boxPtr` rejected by `refsValidInMem`. -/
theorem canary_fromZeros_box_u8_false :
    ¬ ContractFromZeros (.box (.int .i8 false)) := by
  intro h
  cases h.2 with
  | intro lay hLay =>
    have hLayEq : lay = ⟨8, 3⟩ := by
      have h0 := hLay.1
      change some ⟨8, 3⟩ = some lay at h0
      injection h0 with hEq
      exact hEq.symm
    subst hLayEq
    cases hLay.2 with
    | intro v hv =>
      have hvDec := hv.1
      change Except.ok (some (.boxPtr ⟨none, UInt64.ofNat 0, .isize⟩ none)) =
        Except.ok (some v) at hvDec
      injection hvDec with hOpt
      injection hOpt with hvEq
      subst hvEq
      have hRef := hv.2.2 MemoryState.empty
      change false = true at hRef
      nomatch hRef

/-- Negative canary: `Box<u8>` fails `ContractFromBytes` (via `FromZeros`). -/
theorem canary_fromBytes_box_u8_false :
    ¬ ContractFromBytes (.box (.int .i8 false)) :=
  fun h =>
    canary_fromZeros_box_u8_false (contractFromZeros_of_contractFromBytes h)

/-- Negative canary: `Vec<u8>` fails `ContractFromZeros` because all-zero bytes
decode to a null `vec` buffer pointer rejected by `refsValidInMem`. -/
theorem canary_fromZeros_vec_u8_false :
    ¬ ContractFromZeros (.vec (.int .i8 false)) := by
  intro h
  cases h.2 with
  | intro lay hLay =>
    have hLayEq : lay = ⟨24, 3⟩ := by
      have h0 := hLay.1
      change some ⟨24, 3⟩ = some lay at h0
      injection h0 with hEq
      exact hEq.symm
    subst hLayEq
    cases hLay.2 with
    | intro v hv =>
      have hvDec := hv.1
      change Except.ok (some (.vec ⟨none, UInt64.ofNat 0, .isize⟩
        (UInt64.ofNat 0) (UInt64.ofNat 0))) = Except.ok (some v) at hvDec
      injection hvDec with hOpt
      injection hOpt with hvEq
      subst hvEq
      have hRef := hv.2.2 MemoryState.empty
      change false = true at hRef
      nomatch hRef

/-- Negative canary: `Vec<u8>` fails `ContractFromBytes` (via `FromZeros`). -/
theorem canary_fromBytes_vec_u8_false :
    ¬ ContractFromBytes (.vec (.int .i8 false)) :=
  fun h =>
    canary_fromZeros_vec_u8_false (contractFromZeros_of_contractFromBytes h)

/-- Negative canary: a `.recAdt` wrapping `&u8` fails `ContractFromZeros` (and
`ContractFromBytes`) via `isSupportedV2LocalTy`. -/
theorem canary_fromZeros_recAdt_ref_false :
    ¬ ContractFromZeros
      (.recAdt 0 (.struct_ {
        id := 1, size := 8, alignLog2 := 3, fieldOffsets := [0]
      } [.ref .shared (.int .i8 false)])) := by
  intro h
  have hSup := h.1
  change false = true at hSup
  nomatch hSup

/-- Negative canary: `recAdt` wrapping `&u8` fails `ContractFromBytes`. -/
theorem canary_fromBytes_recAdt_ref_false :
    ¬ ContractFromBytes
      (.recAdt 0 (.struct_ {
        id := 1, size := 8, alignLog2 := 3, fieldOffsets := [0]
      } [.ref .shared (.int .i8 false)])) :=
  fun h =>
    canary_fromZeros_recAdt_ref_false (contractFromZeros_of_contractFromBytes h)

/-- Negative canary: an `.adtEnum` wrapping `&mut u8` fails
`ContractFromZeros` (and `ContractFromBytes`) via `isSupportedV2LocalTy`. -/
theorem canary_fromZeros_adtEnum_mutRef_false :
    ¬ ContractFromZeros
      (.adtEnum {
        id := 2, size := 8, alignLog2 := 3, discrWidth := .i8,
        discrSigned := false, discriminants := [0], tagOffset := 0,
        tagWidth := .i8, tagSigned := false, tagValidStart := 0,
        tagValidEnd := 0, encoding := .single
      } [.struct_ {
        id := 3, size := 8, alignLog2 := 3, fieldOffsets := [0]
      } [.ref .mut (.int .i8 false)]]) := by
  intro h
  have hSup := h.1
  change false = true at hSup
  nomatch hSup

/-- Negative canary: `adtEnum` wrapping `&mut u8` fails `ContractFromBytes`. -/
theorem canary_fromBytes_adtEnum_mutRef_false :
    ¬ ContractFromBytes
      (.adtEnum {
        id := 2, size := 8, alignLog2 := 3, discrWidth := .i8,
        discrSigned := false, discriminants := [0], tagOffset := 0,
        tagWidth := .i8, tagSigned := false, tagValidStart := 0,
        tagValidEnd := 0, encoding := .single
      } [.struct_ {
        id := 3, size := 8, alignLog2 := 3, fieldOffsets := [0]
      } [.ref .mut (.int .i8 false)]]) :=
  fun h =>
    canary_fromZeros_adtEnum_mutRef_false
      (contractFromZeros_of_contractFromBytes h)

/-- Negative canary: a `.single` `.adtEnum` wrapping `&u8` is admitted by
`isSupportedV2LocalTy` (via `isRefEnumTyV2`) yet fails `ContractFromZeros`
because all-zero bytes decode to a null shared reference rejected by
`refsValidInMem`. -/
theorem canary_fromZeros_adtEnum_sharedRef_false :
    let ty : MirTy :=
      .adtEnum {
        id := 4, size := 8, alignLog2 := 3, discrWidth := .i8,
        discrSigned := false, discriminants := [0], tagOffset := 0,
        tagWidth := .i8, tagSigned := false, tagValidStart := 0,
        tagValidEnd := 0, encoding := .single
      } [.struct_ {
        id := 5, size := 8, alignLog2 := 3, fieldOffsets := [0]
      } [.ref .shared (.int .i8 false)]]
    isSupportedV2LocalTy ty = true ∧ ¬ ContractFromZeros ty := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h.2 with
  | intro lay hLay =>
    have hLayEq : lay = ⟨8, 3⟩ := by
      have h0 := hLay.1
      change some ⟨8, 3⟩ = some lay at h0
      injection h0 with hEq
      exact hEq.symm
    subst hLayEq
    cases hLay.2 with
    | intro v hv =>
      have hvDec := hv.1
      change Except.ok (some (.adtVal 0
          (.tuple [.ptr ⟨none, UInt64.ofNat 0, .isize⟩]))) =
        Except.ok (some v) at hvDec
      injection hvDec with hOpt
      injection hOpt with hvEq
      subst hvEq
      have hRef := hv.2.2 MemoryState.empty
      change false = true at hRef
      nomatch hRef

/-- Negative canary: a `.single` `.adtEnum` wrapping `&u8` fails
`ContractFromBytes` (via `ContractFromZeros`). -/
theorem canary_fromBytes_adtEnum_sharedRef_false :
    ¬ ContractFromBytes
      (.adtEnum {
        id := 4, size := 8, alignLog2 := 3, discrWidth := .i8,
        discrSigned := false, discriminants := [0], tagOffset := 0,
        tagWidth := .i8, tagSigned := false, tagValidStart := 0,
        tagValidEnd := 0, encoding := .single
      } [.struct_ {
        id := 5, size := 8, alignLog2 := 3, fieldOffsets := [0]
      } [.ref .shared (.int .i8 false)]]) :=
  fun h =>
    canary_fromZeros_adtEnum_sharedRef_false.2
      (contractFromZeros_of_contractFromBytes h)

/-- Negative canary: `u32` is 4-aligned (`alignLog2 = 2`), so
`ContractUnaligned` fails. -/
theorem canary_unaligned_u32_false :
    ¬ ContractUnaligned (.int .i32 false) := by
  intro h
  cases h with
  | intro lay hLay =>
    have h0 := hLay.1
    change some ⟨4, 2⟩ = some lay at h0
    injection h0 with hEq
    have hAl := hLay.2
    rw [← hEq] at hAl
    nomatch hAl

/-- Negative canary: mismatched impl `Self` type fails `selectionSelfMatches`.
-/
theorem canary_selection_mismatch :
    selectionSelfMatches (.int .i32 false) (.int .i64 false) = false :=
  rfl

end Anneal.Generics

end
