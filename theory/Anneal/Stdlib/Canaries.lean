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
public import Anneal.Stdlib.Option
public import Anneal.Stdlib.Result
public import Anneal.Stdlib.Ord
public import Anneal.Stdlib.Num
public import Anneal.Stdlib.Range
public import Anneal.Stdlib.Slice
public import Anneal.Stdlib.Convert
public import Anneal.Stdlib.Char

public section

namespace Anneal.Stdlib.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.Option Anneal.Stdlib.Result
open Anneal.Stdlib.Ord Anneal.Stdlib.Num Anneal.Stdlib.Range
open Anneal.Stdlib.Slice Anneal.Stdlib.Convert Anneal.Stdlib.Char

/-!
# Concrete Operational Canaries (`Anneal.Stdlib.Canaries`)

Positive, boundary, and negative soundness witnesses exercising every Tier-1
hand-written stdlib MIR model directly through `execProgV2` (`Option`,
`Result`, `Ord`, `u32`/`u64`/`usize` arithmetic, `Range::contains`, `Slice`,
`Convert` / `Ordering` / `mem`, and `Char`).
-/

@[expose] noncomputable def emptyCm : CallerMemory := ⟨[]⟩

private theorem emptyCm_valid : validCallerMemory emptyCm = true := rfl

/-- Canary 1: `Option::{is_some, is_none, unwrap_or}` on `Some(42u64)` and
`None`. -/
theorem canary_option_helpers :
    PureStdlibResultV2 (optionIsSomeBody (.int .i64 false))
      { args := [.optionVal (some (.scalar (mkUint .i64 42)))],
        callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 (optionIsNoneBody (.int .i64 false))
      { args := [.optionVal none], callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 (optionUnwrapOrBody (.int .i64 false))
      { args := [.optionVal none, .scalar (mkUint .i64 7)],
        callerMem := emptyCm }
      (.scalar (mkUint .i64 7)) ∧
    PureStdlibResultV2 (optionUnwrapOrBody (.int .i64 false))
      { args := [.optionVal (some (.scalar (mkUint .i64 42))),
                 .scalar (mkUint .i64 7)],
        callerMem := emptyCm }
      (.scalar (mkUint .i64 42)) :=
  ⟨optionIsSome_exec_uint .i64 emptyCm (some (.scalar (mkUint .i64 42)))
     emptyCm_valid (checkValV2_mkUint .i64 42),
   optionIsNone_exec_uint .i64 emptyCm none emptyCm_valid rfl,
   optionUnwrapOr_exec_uint .i64 emptyCm none (mkUint .i64 7)
     emptyCm_valid rfl (checkValV2_mkUint .i64 7),
   optionUnwrapOr_exec_uint .i64 emptyCm (some (.scalar (mkUint .i64 42)))
     (mkUint .i64 7) emptyCm_valid
     (checkValV2_mkUint .i64 42) (checkValV2_mkUint .i64 7)⟩

/-- Canary 2: `Result::{is_ok, is_err, unwrap_or}` on `Ok(11u32)` and
`Err(99u32)`. -/
theorem canary_result_helpers :
    PureStdlibResultV2 (resultIsOkBody .i32)
      { args := [.adtVal 0 (.tuple [.scalar (mkUint .i32 11)])],
        callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 (resultIsErrBody .i32)
      { args := [.adtVal 1 (.tuple [.scalar (mkUint .i32 99)])],
        callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 (resultUnwrapOrBody .i32)
      { args := [.adtVal 0 (.tuple [.scalar (mkUint .i32 11)]),
                 .scalar (mkUint .i32 5)],
        callerMem := emptyCm }
      (.scalar (mkUint .i32 11)) ∧
    PureStdlibResultV2 (resultUnwrapOrBody .i32)
      { args := [.adtVal 1 (.tuple [.scalar (mkUint .i32 99)]),
                 .scalar (mkUint .i32 5)],
        callerMem := emptyCm }
      (.scalar (mkUint .i32 5)) :=
  ⟨resultIsOk_exec .i32 emptyCm 0 (mkUint .i32 11)
     emptyCm_valid (Or.inl rfl) (checkValV2_mkUint .i32 11),
   resultIsErr_exec .i32 emptyCm 1 (mkUint .i32 99)
     emptyCm_valid (Or.inr rfl) (checkValV2_mkUint .i32 99),
   resultUnwrapOr_exec .i32 emptyCm 0 (mkUint .i32 11) (mkUint .i32 5)
     emptyCm_valid (Or.inl rfl)
     (checkValV2_mkUint .i32 11) (checkValV2_mkUint .i32 5),
   resultUnwrapOr_exec .i32 emptyCm 1 (mkUint .i32 99) (mkUint .i32 5)
     emptyCm_valid (Or.inr rfl)
     (checkValV2_mkUint .i32 99) (checkValV2_mkUint .i32 5)⟩

private theorem u64_5_le_10 :
    uintVal (mkUint .i64 5) ≤ uintVal (mkUint .i64 10) := by
  rw [uintVal_mkUint, uintVal_mkUint]
  rw [Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
    Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  decide

private theorem u64_3_lt_10 :
    uintVal (mkUint .i64 3) < uintVal (mkUint .i64 10) := by
  rw [uintVal_mkUint, uintVal_mkUint]
  rw [Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
    Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  decide

/-- Canary 3: `Ord::{min, max, clamp}` across below/in-range/above cases. -/
theorem canary_ord_helpers :
    PureStdlibResultV2 (ordMinBody .i64)
      { args := [.scalar (mkUint .i64 10), .scalar (mkUint .i64 3)],
        callerMem := emptyCm }
      (.scalar (mkUint .i64 3)) ∧
    PureStdlibResultV2 (ordMaxBody .i64)
      { args := [.scalar (mkUint .i64 10), .scalar (mkUint .i64 3)],
        callerMem := emptyCm }
      (.scalar (mkUint .i64 10)) ∧
    PureStdlibResultV2 (ordClampBody .i64)
      { args := [.scalar (mkUint .i64 1), .scalar (mkUint .i64 5),
                 .scalar (mkUint .i64 10)],
        callerMem := emptyCm }
      (.scalar (mkUint .i64 5)) ∧
    PureStdlibResultV2 (ordClampBody .i64)
      { args := [.scalar (mkUint .i64 20), .scalar (mkUint .i64 5),
                 .scalar (mkUint .i64 10)],
        callerMem := emptyCm }
      (.scalar (mkUint .i64 10)) ∧
    PureStdlibResultV2 (ordClampBody .i64)
      { args := [.scalar (mkUint .i64 7), .scalar (mkUint .i64 5),
                 .scalar (mkUint .i64 10)],
        callerMem := emptyCm }
      (.scalar (mkUint .i64 7)) :=
  ⟨ordMin_exec .i64 emptyCm (mkUint .i64 10) (mkUint .i64 3)
     emptyCm_valid (checkValV2_mkUint .i64 10) (checkValV2_mkUint .i64 3),
   ordMax_exec .i64 emptyCm (mkUint .i64 10) (mkUint .i64 3)
     emptyCm_valid (checkValV2_mkUint .i64 10) (checkValV2_mkUint .i64 3),
   ordClamp_exec .i64 emptyCm (mkUint .i64 1) (mkUint .i64 5) (mkUint .i64 10)
     emptyCm_valid (checkValV2_mkUint .i64 1)
     (checkValV2_mkUint .i64 5) (checkValV2_mkUint .i64 10) u64_5_le_10,
   ordClamp_exec .i64 emptyCm (mkUint .i64 20) (mkUint .i64 5) (mkUint .i64 10)
     emptyCm_valid (checkValV2_mkUint .i64 20)
     (checkValV2_mkUint .i64 5) (checkValV2_mkUint .i64 10) u64_5_le_10,
   ordClamp_exec .i64 emptyCm (mkUint .i64 7) (mkUint .i64 5) (mkUint .i64 10)
     emptyCm_valid (checkValV2_mkUint .i64 7)
     (checkValV2_mkUint .i64 5) (checkValV2_mkUint .i64 10) u64_5_le_10⟩

/-- Canary 3b: `Ord::clamp` under `--panic abort` (`stdlibAbortProg`)
returning cleanly when `min ≤ max` (`clamp(7, 5, 10) = 7`) and aborting
cleanly when `min > max` (`clamp(5, 10, 3)`). -/
theorem canary_ord_clamp_abort :
    PureStdlibAbortResultV2 (ordClampBody .i64)
      { args := [.scalar (mkUint .i64 7), .scalar (mkUint .i64 5),
                 .scalar (mkUint .i64 10)],
        callerMem := emptyCm }
      (.scalar (mkUint .i64 7)) ∧
    PureStdlibAbortV2 (ordClampBody .i64)
      { args := [.scalar (mkUint .i64 5), .scalar (mkUint .i64 10),
                 .scalar (mkUint .i64 3)],
        callerMem := emptyCm } :=
  ⟨ordClamp_exec_abort .i64 emptyCm (mkUint .i64 7) (mkUint .i64 5)
     (mkUint .i64 10) emptyCm_valid (checkValV2_mkUint .i64 7)
     (checkValV2_mkUint .i64 5) (checkValV2_mkUint .i64 10) u64_5_le_10,
   ordClamp_aborts_of_gt .i64 emptyCm (mkUint .i64 5) (mkUint .i64 10)
     (mkUint .i64 3) emptyCm_valid (checkValV2_mkUint .i64 5)
     (checkValV2_mkUint .i64 10) (checkValV2_mkUint .i64 3) u64_3_lt_10⟩

/-- Canary 4: `u32`/`u64`/`usize` arithmetic helpers (`checked_add`,
`checked_sub`, `saturating_add`, `saturating_sub`, `wrapping_add`) at
overflow/underflow boundaries. -/
theorem canary_num_helpers :
    PureStdlibResultV2 (uintCheckedAddBody .i32)
      { args := [.scalar (mkUint .i32 (uintMax .i32)),
                 .scalar (mkUint .i32 1)],
        callerMem := emptyCm }
      (.optionVal none) ∧
    PureStdlibResultV2 (uintCheckedSubBody .i64)
      { args := [.scalar (mkUint .i64 3), .scalar (mkUint .i64 5)],
        callerMem := emptyCm }
      (.optionVal none) ∧
    PureStdlibResultV2 (uintSaturatingAddBody .isize)
      { args := [.scalar (mkUint .isize (uintMax .isize)),
                 .scalar (mkUint .isize 9)],
        callerMem := emptyCm }
      (.scalar (mkUint .isize (uintMax .isize))) ∧
    PureStdlibResultV2 (uintSaturatingSubBody .i32)
      { args := [.scalar (mkUint .i32 2), .scalar (mkUint .i32 9)],
        callerMem := emptyCm }
      (.scalar (mkUint .i32 0)) ∧
    PureStdlibResultV2 (uintWrappingAddBody .i32)
      { args := [.scalar (mkUint .i32 (uintMax .i32)),
                 .scalar (mkUint .i32 1)],
        callerMem := emptyCm }
      (.scalar (mkUint .i32 0)) :=
  ⟨u32_checkedAdd_exec emptyCm (mkUint .i32 (uintMax .i32)) (mkUint .i32 1)
     emptyCm_valid
     (checkValV2_mkUint .i32 (uintMax .i32)) (checkValV2_mkUint .i32 1),
   u64_checkedSub_exec emptyCm (mkUint .i64 3) (mkUint .i64 5)
     emptyCm_valid (checkValV2_mkUint .i64 3) (checkValV2_mkUint .i64 5),
   usize_saturatingAdd_exec emptyCm (mkUint .isize (uintMax .isize))
     (mkUint .isize 9) emptyCm_valid
     (checkValV2_mkUint .isize (uintMax .isize)) (checkValV2_mkUint .isize 9),
   u32_saturatingSub_exec emptyCm (mkUint .i32 2) (mkUint .i32 9)
     emptyCm_valid (checkValV2_mkUint .i32 2) (checkValV2_mkUint .i32 9),
   u32_wrappingAdd_exec emptyCm (mkUint .i32 (uintMax .i32)) (mkUint .i32 1)
     emptyCm_valid
     (checkValV2_mkUint .i32 (uintMax .i32)) (checkValV2_mkUint .i32 1)⟩

/-- Canary 5: `Range::<usize>::contains` on start, interior, exclusive end,
and empty range. -/
theorem canary_range_helpers :
    PureStdlibResultV2 rangeContainsBody
      { args := [.range 2 5, .scalar (mkUint .isize 2)],
        callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 rangeContainsBody
      { args := [.range 2 5, .scalar (mkUint .isize 3)],
        callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 rangeContainsBody
      { args := [.range 2 5, .scalar (mkUint .isize 5)],
        callerMem := emptyCm }
      (.bool false) ∧
    PureStdlibResultV2 rangeContainsBody
      { args := [.range 5 2, .scalar (mkUint .isize 3)],
        callerMem := emptyCm }
      (.bool false) :=
  ⟨rangeContains_exec emptyCm 2 5 (mkUint .isize 2) emptyCm_valid
     (checkValV2_mkUint .isize 2),
   rangeContains_exec emptyCm 2 5 (mkUint .isize 3) emptyCm_valid
     (checkValV2_mkUint .isize 3),
   rangeContains_exec emptyCm 2 5 (mkUint .isize 5) emptyCm_valid
     (checkValV2_mkUint .isize 5),
   rangeContains_exec emptyCm 5 2 (mkUint .isize 3) emptyCm_valid
     (checkValV2_mkUint .isize 3)⟩

/-- Three-byte initialized caller allocation `[10, 20, 30]` at `allocId = 1`.
-/
@[expose] noncomputable def slice3Alloc : Allocation :=
  { allocId := 1
    bytes := [.init 10, .init 20, .init 30]
    alignLog2 := 0
    mutability := .shared
    live := true }

@[expose] noncomputable def slice3Cm : CallerMemory := ⟨[slice3Alloc]⟩

private theorem slice3Cm_valid : validCallerMemory slice3Cm = true := rfl

private theorem slice3_ref_valid :
    refValidInMem (entryMemoryWithCaller slice3Cm) .shared
      (.slice (.int .i8 false)) (.slicePtr ⟨some 1, 0, .isize⟩ 3) = .ok () :=
  rfl

private theorem slice0_ref_valid :
    refValidInMem (entryMemoryWithCaller slice3Cm) .shared
      (.slice (.int .i8 false)) (.slicePtr ⟨some 1, 0, .isize⟩ 0) = .ok () :=
  rfl

/-- Canary 6: `Slice` helpers (`is_empty`, `get`, `first`, `last`) across empty
and non-empty `[10, 20, 30]` byte slices. -/
theorem canary_slice_helpers :
    PureStdlibResultV2 (sliceIsEmptyBody (.int .i8 false))
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 0], callerMem := slice3Cm }
      (.bool true) ∧
    PureStdlibResultV2 (sliceIsEmptyBody (.int .i8 false))
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3], callerMem := slice3Cm }
      (.bool false) ∧
    PureStdlibResultV2 sliceGetCopiedU8Body
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .scalar (mkUint .isize 1)],
        callerMem := slice3Cm }
      (.optionVal (some (.scalar (mkUint .i8 20)))) ∧
    PureStdlibResultV2 sliceGetCopiedU8Body
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .scalar (mkUint .isize 3)],
        callerMem := slice3Cm }
      (.optionVal none) ∧
    PureStdlibResultV2 sliceFirstCopiedU8Body
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3], callerMem := slice3Cm }
      (.optionVal (some (.scalar (mkUint .i8 10)))) ∧
    PureStdlibResultV2 sliceLastCopiedU8Body
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3], callerMem := slice3Cm }
      (.optionVal (some (.scalar (mkUint .i8 30)))) ∧
    PureStdlibResultV2 sliceFirstCopiedU8Body
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 0], callerMem := slice3Cm }
      (.optionVal none) ∧
    PureStdlibResultV2 sliceLastCopiedU8Body
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 0], callerMem := slice3Cm }
      (.optionVal none) := by
  have h1Lt3 : uintVal (mkUint .isize 1) < (3 : UInt64).toNat := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
    decide
  have h3Le3 : (3 : UInt64).toNat ≤ uintVal (mkUint .isize 3) := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
    decide
  have h1Eq : uintVal (mkUint .isize 1) = 1 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  exact ⟨sliceIsEmpty_exec (.int .i8 false) slice3Cm ⟨some 1, 0, .isize⟩ 0
      rfl slice3Cm_valid rfl slice0_ref_valid rfl,
    sliceIsEmpty_exec (.int .i8 false) slice3Cm ⟨some 1, 0, .isize⟩ 3
      rfl slice3Cm_valid rfl slice3_ref_valid rfl,
    sliceGetCopiedU8_exec_some slice3Cm ⟨some 1, 0, .isize⟩ 3
      (mkUint .isize 1) 1 slice3Alloc 20
      slice3Cm_valid rfl (checkValV2_mkUint .isize 1) slice3_ref_valid rfl
      h1Lt3 rfl rfl rfl (by rw [h1Eq]; rfl) (by rw [h1Eq]; rfl),
    sliceGetCopiedU8_exec_none slice3Cm ⟨some 1, 0, .isize⟩ 3
      (mkUint .isize 3) slice3Cm_valid rfl (checkValV2_mkUint .isize 3)
      slice3_ref_valid rfl h3Le3,
    sliceFirstCopiedU8_exec_some slice3Cm ⟨some 1, 0, .isize⟩ 3
      1 slice3Alloc 10 slice3Cm_valid rfl slice3_ref_valid rfl
      (by decide) rfl rfl rfl rfl rfl,
    sliceLastCopiedU8_exec_some slice3Cm ⟨some 1, 0, .isize⟩ 3
      1 slice3Alloc 30 slice3Cm_valid rfl slice3_ref_valid rfl
      (by decide) rfl rfl rfl rfl rfl,
    sliceFirstCopiedU8_exec_none slice3Cm ⟨some 1, 0, .isize⟩ 0
      slice3Cm_valid rfl slice0_ref_valid rfl rfl,
    sliceLastCopiedU8_exec_none slice3Cm ⟨some 1, 0, .isize⟩ 0
      slice3Cm_valid rfl slice0_ref_valid rfl rfl⟩

/-- Canary 7: `Convert` / `Ordering` / `mem` positive & boundary witnesses. -/
theorem canary_convert_helpers :
    PureStdlibResultV2 orderingReverseBody
      { args := [.ordering .less], callerMem := emptyCm }
      (.ordering .greater) ∧
    PureStdlibResultV2 orderingThenBody
      { args := [.ordering .equal, .ordering .less], callerMem := emptyCm }
      (.ordering .less) ∧
    PureStdlibResultV2 orderingIsEqBody
      { args := [.ordering .equal], callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 orderingIsNeBody
      { args := [.ordering .less], callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 orderingIsLtBody
      { args := [.ordering .less], callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 orderingIsGtBody
      { args := [.ordering .greater], callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 (convertIdentityBody (.int .i64 false))
      { args := [.scalar (mkUint .i64 42)], callerMem := emptyCm }
      (.scalar (mkUint .i64 42)) ∧
    PureStdlibResultV2 (uintFromBody .i32 .i64)
      { args := [.scalar (mkUint .i32 42)], callerMem := emptyCm }
      (.scalar (mkUint .i64 42)) ∧
    PureStdlibResultV2 (uintTryFromBody .i64 .i32)
      { args := [.scalar (mkUint .i64 42)], callerMem := emptyCm }
      (.optionVal (some (.scalar (mkUint .i32 42)))) ∧
    PureStdlibResultV2 (uintTryFromBody .i64 .i32)
      { args := [.scalar (mkUint .i64 (uintMod .i32))], callerMem := emptyCm }
      (.optionVal none) ∧
    PureStdlibResultV2 (memSwapPairBody .i64)
      { args := [.scalar (mkUint .i64 1), .scalar (mkUint .i64 2)],
        callerMem := emptyCm }
      (.tuple [.scalar (mkUint .i64 2), .scalar (mkUint .i64 1)]) ∧
    PureStdlibResultV2 (memTakeUintBody .i64)
      { args := [.scalar (mkUint .i64 99)], callerMem := emptyCm }
      (.tuple [.scalar (mkUint .i64 99), .scalar (mkUint .i64 0)]) := by
  have hFrom := uintFrom_exec .i32 .i64 emptyCm (mkUint .i32 42)
    emptyCm_valid (by decide) (checkValV2_mkUint .i32 42)
  have hTryOk := uintTryFrom_exec .i64 .i32 emptyCm (mkUint .i64 42)
    emptyCm_valid (by decide) (checkValV2_mkUint .i64 42)
  have hTryOv := uintTryFrom_exec .i64 .i32 emptyCm (mkUint .i64 (uintMod .i32))
    emptyCm_valid (by decide) (checkValV2_mkUint .i64 (uintMod .i32))
  have h42_32 : uintVal (mkUint .i32 42) = 42 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have h42_64 : uintVal (mkUint .i64 42) = 42 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hMod32 : uintVal (mkUint .i64 (uintMod .i32)) = uintMod .i32 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  rw [h42_32] at hFrom
  rw [h42_64] at hTryOk
  have hTryOkEq : Convert.optUintVal .i32 (specUintTryFrom .i32 42) =
      .optionVal (some (.scalar (mkUint .i32 42))) := by
    unfold specUintTryFrom Convert.optUintVal
    have hLt : Nat.blt 42 (uintMod .i32) = true := by decide
    rw [hLt]; rfl
  rw [hTryOkEq] at hTryOk
  rw [hMod32] at hTryOv
  have hTryOvEq : Convert.optUintVal .i32 (specUintTryFrom .i32 (uintMod .i32)) =
      .optionVal none := by
    unfold specUintTryFrom Convert.optUintVal
    have hNlt : Nat.blt (uintMod .i32) (uintMod .i32) = false :=
      (Anneal.InitLemmas.nat_blt_false_iff _ _).mpr (Nat.le_refl _)
    rw [hNlt]; rfl
  rw [hTryOvEq] at hTryOv
  exact ⟨orderingReverse_exec emptyCm .less emptyCm_valid,
    orderingThen_exec emptyCm .equal .less emptyCm_valid,
    orderingIsEq_exec emptyCm .equal emptyCm_valid,
    orderingIsNe_exec emptyCm .less emptyCm_valid,
    orderingIsLt_exec emptyCm .less emptyCm_valid,
    orderingIsGt_exec emptyCm .greater emptyCm_valid,
    convertIdentity_exec_uint .i64 emptyCm (mkUint .i64 42)
      emptyCm_valid (checkValV2_mkUint .i64 42),
    hFrom.1, hTryOk, hTryOv,
    memSwapPair_exec .i64 emptyCm (mkUint .i64 1) (mkUint .i64 2)
      emptyCm_valid (checkValV2_mkUint .i64 1) (checkValV2_mkUint .i64 2),
    memTakeUint_exec .i64 emptyCm (mkUint .i64 99)
      emptyCm_valid (checkValV2_mkUint .i64 99)⟩

/-! ## Negative Soundness Canaries (Determinism / Non-Vacuity) -/

private inductive ReachesV2Head (p : Program) : State → State → Prop where
  | refl (s : State) : ReachesV2Head p s s
  | head {s₁ s₂ s₃ : State} :
      StepV2 p s₁ (.step s₂) → ReachesV2Head p s₂ s₃ → ReachesV2Head p s₁ s₃

private theorem reachesV2Head_trans {p : Program} {a b c : State}
    (h1 : ReachesV2Head p a b) (h2 : ReachesV2Head p b c) :
    ReachesV2Head p a c := by
  induction h1 with
  | refl _ => exact h2
  | head hSt _ ih => exact .head hSt (ih h2)

private theorem reachesV2_to_head {p : Program} {a b : State}
    (h : ReachesV2 p a b) : ReachesV2Head p a b := by
  induction h with
  | refl => exact .refl _
  | tail _ hSt ih => exact reachesV2Head_trans ih (.head hSt (.refl _))

private theorem stepV2_det {p : Program} {s : State}
    {r1 r2 : StepResult State TerminalOut}
    (h1 : StepV2 p s r1) (h2 : StepV2 p s r2) : r1 = r2 := by
  let ⟨c1, hV1, hE1⟩ := h1
  let ⟨c2, hV2, hE2⟩ := h2
  have hC : c1 = c2 := by rw [hV1, hV2]
  subst hC
  rw [← hE1, hE2]

private theorem reachesV2Head_det_done {p : Program} {s0 s1 : State}
    {o1 o2 : TerminalOut}
    (hR1 : ReachesV2Head p s0 s1) :
    ∀ {s2 : State},
      StepV2 p s1 (.done o1) →
      ReachesV2Head p s0 s2 →
      StepV2 p s2 (.done o2) →
      o1 = o2 := by
  induction hR1 with
  | refl s =>
    intro s2 hD1 hR2 hD2
    cases hR2 with
    | refl =>
      have hEq := stepV2_det hD1 hD2
      injection hEq
    | head hSt _ =>
      have hEq := stepV2_det hD1 hSt
      cases hEq
  | head hSt1 _ ih =>
    intro s2 hD1 hR2 hD2
    cases hR2 with
    | refl =>
      have hEq := stepV2_det hSt1 hD2
      cases hEq
    | head hSt2 hRest2 =>
      have hEq := stepV2_det hSt1 hSt2
      injection hEq with hMid
      subst hMid
      exact ih hD1 hRest2 hD2

private theorem pureStdlibResultV2_ret_unique {b : Body} {q : Query}
    {v1 v2 : Val}
    (h1 : PureStdlibResultV2 b q v1) (h2 : PureStdlibResultV2 b q v2) :
    v1 = v2 := by
  let ⟨hWf1, hBeh1, _⟩ := h1
  let ⟨_, hBeh2, _⟩ := h2
  let ⟨⟨s0, hInit, _⟩, _⟩ := hWf1
  unfold BehaviorV2 ReachesResultV2 at hBeh1 hBeh2
  rw [hInit] at hBeh1 hBeh2
  let ⟨s1, hR1, hD1⟩ := hBeh1
  let ⟨s2, hR2, hD2⟩ := hBeh2
  have hOut : TerminalOut.returned ⟨v1, q.callerMem⟩ =
      TerminalOut.returned ⟨v2, q.callerMem⟩ :=
    reachesV2Head_det_done (reachesV2_to_head hR1) hD1
      (reachesV2_to_head hR2) hD2
  injection hOut with hRet
  injection hRet

/-- Canary 8 (Negative soundness): falsified postconditions for `Slice` and
`Convert` (`Ordering::reverse`, overflowing `TryFrom`, non-empty `is_empty`,
and `mem::swap` on distinct values) are provably refutable. -/
theorem canary_negative_soundness :
    (¬ PureStdlibResultV2 orderingReverseBody
        { args := [.ordering .less], callerMem := emptyCm }
        (.ordering .less)) ∧
    (¬ PureStdlibResultV2 (uintTryFromBody .i64 .i32)
        { args := [.scalar (mkUint .i64 (uintMod .i32))], callerMem := emptyCm }
        (.optionVal (some (.scalar (mkUint .i32 0))))) ∧
    (¬ PureStdlibResultV2 (sliceIsEmptyBody (.int .i8 false))
        { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3], callerMem := slice3Cm }
        (.bool true)) ∧
    (¬ PureStdlibResultV2 (memSwapPairBody .i64)
        { args := [.scalar (mkUint .i64 1), .scalar (mkUint .i64 2)],
          callerMem := emptyCm }
        (.tuple [.scalar (mkUint .i64 1), .scalar (mkUint .i64 2)])) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_convert_helpers.1 hBad
    cases hEq
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      canary_convert_helpers.2.2.2.2.2.2.2.2.2.1 hBad
    cases hEq
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_slice_helpers.2.1 hBad
    cases hEq
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      canary_convert_helpers.2.2.2.2.2.2.2.2.2.2.1 hBad
    injection hEq with hList
    injection hList with hHead _
    injection hHead with hSv
    have hVal : uintVal (mkUint .i64 2) = uintVal (mkUint .i64 1) :=
      congrArg uintVal hSv
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)] at hVal
    cases hVal

/-- Canary 9: all 12 `Char` MIR models (`to_u32`, `from_u8`, `eq`, `ne`,
`cmp`, `is_ascii`, `is_ascii_digit`, `is_ascii_uppercase`,
`is_ascii_lowercase`, `to_ascii_lowercase` on uppercase and non-uppercase,
`len_utf8` across 1/2/3/4-byte code points, `len_utf16` across 1/2-unit code
points) plus negative soundness witness (`¬ is_ascii('é')`). -/
theorem canary_char_helpers :
    PureStdlibResultV2 charToU32Body
      { args := [.char 'A'], callerMem := emptyCm }
      (.scalar (mkUint .i32 65)) ∧
    PureStdlibResultV2 charFromU8Body
      { args := [.scalar (mkUint .i8 97)], callerMem := emptyCm }
      (.char 'a') ∧
    PureStdlibResultV2 charEqBody
      { args := [.char 'x', .char 'x'], callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 charNeBody
      { args := [.char 'a', .char 'b'], callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 charCmpBody
      { args := [.char 'a', .char 'z'], callerMem := emptyCm }
      (.ordering .less) ∧
    PureStdlibResultV2 charIsAsciiBody
      { args := [.char 'Z'], callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 charIsAsciiDigitBody
      { args := [.char '7'], callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 charIsAsciiUppercaseBody
      { args := [.char 'Z'], callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 charIsAsciiLowercaseBody
      { args := [.char 'z'], callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 charToAsciiLowercaseBody
      { args := [.char 'A'], callerMem := emptyCm } (.char 'a') ∧
    PureStdlibResultV2 charToAsciiLowercaseBody
      { args := [.char 'a'], callerMem := emptyCm } (.char 'a') ∧
    PureStdlibResultV2 charLenUtf8Body
      { args := [.char 'A'], callerMem := emptyCm }
      (.scalar (mkUint .isize 1)) ∧
    PureStdlibResultV2 charLenUtf8Body
      { args := [.char 'é'], callerMem := emptyCm }
      (.scalar (mkUint .isize 2)) ∧
    PureStdlibResultV2 charLenUtf8Body
      { args := [.char '€'], callerMem := emptyCm }
      (.scalar (mkUint .isize 3)) ∧
    PureStdlibResultV2 charLenUtf8Body
      { args := [.char '🦀'], callerMem := emptyCm }
      (.scalar (mkUint .isize 4)) ∧
    PureStdlibResultV2 charLenUtf16Body
      { args := [.char 'A'], callerMem := emptyCm }
      (.scalar (mkUint .isize 1)) ∧
    PureStdlibResultV2 charLenUtf16Body
      { args := [.char '🦀'], callerMem := emptyCm }
      (.scalar (mkUint .isize 2)) ∧
    (¬ PureStdlibResultV2 charIsAsciiBody
        { args := [.char 'é'], callerMem := emptyCm } (.bool true)) := by
  have hFrom := charFromU8_exec emptyCm (mkUint .i8 97) emptyCm_valid
    (checkValV2_mkUint .i8 97)
  have hMod : uintVal (mkUint .i8 97) = 97 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  rw [hMod] at hFrom
  have hBadAscii : ¬ PureStdlibResultV2 charIsAsciiBody
      { args := [.char 'é'], callerMem := emptyCm } (.bool true) := by
    intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      (charIsAscii_exec emptyCm 'é' emptyCm_valid) hBad
    cases hEq
  exact ⟨charToU32_exec emptyCm 'A' emptyCm_valid,
    hFrom,
    charEq_exec emptyCm 'x' 'x' emptyCm_valid,
    charNe_exec emptyCm 'a' 'b' emptyCm_valid,
    charCmp_exec emptyCm 'a' 'z' emptyCm_valid,
    charIsAscii_exec emptyCm 'Z' emptyCm_valid,
    charIsAsciiDigit_exec emptyCm '7' emptyCm_valid,
    charIsAsciiUppercase_exec emptyCm 'Z' emptyCm_valid,
    charIsAsciiLowercase_exec emptyCm 'z' emptyCm_valid,
    charToAsciiLowercase_exec emptyCm 'A' emptyCm_valid,
    charToAsciiLowercase_exec emptyCm 'a' emptyCm_valid,
    charLenUtf8_exec emptyCm 'A' emptyCm_valid,
    charLenUtf8_exec emptyCm 'é' emptyCm_valid,
    charLenUtf8_exec emptyCm '€' emptyCm_valid,
    charLenUtf8_exec emptyCm '🦀' emptyCm_valid,
    charLenUtf16_exec emptyCm 'A' emptyCm_valid,
    charLenUtf16_exec emptyCm '🦀' emptyCm_valid,
    hBadAscii⟩

end Anneal.Stdlib.Canaries

end
