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
public import Anneal.Stdlib.Cmp
public import Anneal.Stdlib.Mem
public import Anneal.Stdlib.Alloc
public import Anneal.Stdlib.Try
public import Anneal.Stdlib.Default
public import Anneal.Stdlib.Str
public import Anneal.Stdlib.Clone
public import Anneal.Stdlib.Array
public import Anneal.Stdlib.Ptr
public import Anneal.Stdlib.NonZero
public import Anneal.Stdlib.NumAlign
public import Anneal.Stdlib.SliceExt
public import Anneal.Stdlib.SysrootNum
public import Anneal.Stdlib.PtrMemory

public section

namespace Anneal.Stdlib.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.Option Anneal.Stdlib.Result
open Anneal.Stdlib.Ord Anneal.Stdlib.Num Anneal.Stdlib.Range
open Anneal.Stdlib.Slice Anneal.Stdlib.Convert Anneal.Stdlib.Char
open Anneal.Stdlib.Cmp Anneal.Stdlib.Mem Anneal.Stdlib.Alloc
open Anneal.Stdlib.Try
open Anneal.Stdlib.Default
open Anneal.Stdlib.Str
open Anneal.Stdlib.Clone
open Anneal.Stdlib.Array
open Anneal.Stdlib.Ptr
open Anneal.Stdlib.NonZero
open Anneal.Stdlib.NumAlign
open Anneal.Stdlib.SliceExt
open Anneal.Stdlib.SysrootNum
open Anneal.Stdlib.PtrMemory

/-!
# Concrete Operational Canaries (`Anneal.Stdlib.Canaries`)

Positive, boundary, and negative soundness witnesses exercising hand-written
and `CoreCallOp`-backed stdlib MIR models directly through `execProgV2`
(`Option`, `Result`, `Ord`, `u32`/`u64`/`usize` arithmetic, `Range::contains`,
`Slice`, `Convert` / `Ordering`, `Char`, `Cmp`, `Mem`, `Alloc`, `Try`,
`Default`, `Str`, `Clone`, `Array`, `Ptr`, `NonZero`, `NumAlign`,
`SliceExt`, `SysrootNum`, and `PtrMemory`).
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

private theorem pureStdlibAbortV2_not_returned {b : Body} {q : Query}
    {v : Val}
    (hAbort : PureStdlibAbortV2 b q)
    (hRet : PureStdlibAbortResultV2 b q v) : False := by
  let ⟨hWf1, hBeh1, _⟩ := hAbort
  let ⟨_, hBeh2, _⟩ := hRet
  let ⟨⟨s0, hInit, _⟩, _⟩ := hWf1
  unfold BehaviorV2 ReachesResultV2 at hBeh1 hBeh2
  rw [hInit] at hBeh1 hBeh2
  let ⟨s1, hR1, hD1⟩ := hBeh1
  let ⟨s2, hR2, hD2⟩ := hBeh2
  have hOut : TerminalOut.aborted q.callerMem =
      TerminalOut.returned ⟨v, q.callerMem⟩ :=
    reachesV2Head_det_done (reachesV2_to_head hR1) hD1
      (reachesV2_to_head hR2) hD2
  cases hOut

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

/-- Canary 10: `core::cmp` helpers across `()` (`eq`, `ne`), `bool` (`eq`,
`ne`, `lt`, `le`, `gt`, `ge`, `cmp`), and signed/unsigned integers (`intEq`,
`intNe`, `intLt`, `intLe`, `intGt`, `intGe`, `intCmp`, `intMin`, `intMax`,
`intClamp`, `intClamp_abort_exec`), plus negative soundness witness. -/
theorem canary_cmp_helpers :
    PureStdlibResultV2 unitEqBody
      { args := [.unit, .unit], callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 unitNeBody
      { args := [.unit, .unit], callerMem := emptyCm } (.bool false) ∧
    PureStdlibResultV2 boolEqBody
      { args := [.bool true, .bool false], callerMem := emptyCm }
      (.bool false) ∧
    PureStdlibResultV2 boolNeBody
      { args := [.bool true, .bool false], callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 boolLtBody
      { args := [.bool false, .bool true], callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 boolLeBody
      { args := [.bool true, .bool true], callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 boolGtBody
      { args := [.bool true, .bool false], callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 boolGeBody
      { args := [.bool false, .bool true], callerMem := emptyCm }
      (.bool false) ∧
    PureStdlibResultV2 boolCmpBody
      { args := [.bool false, .bool true], callerMem := emptyCm }
      (.ordering .less) ∧
    PureStdlibResultV2 (intEqBody .i32 true)
      { args := [.scalar (mkSint .i32 7), .scalar (mkSint .i32 7)],
        callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 (intNeBody .i32 true)
      { args := [.scalar (mkSint .i32 7), .scalar (mkSint .i32 9)],
        callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 (intLtBody .i8 true)
      { args := [.scalar (mkSint .i8 251), .scalar (mkSint .i8 3)],
        callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 (intLeBody .i8 true)
      { args := [.scalar (mkSint .i8 251), .scalar (mkSint .i8 251)],
        callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 (intGtBody .i8 true)
      { args := [.scalar (mkSint .i8 3), .scalar (mkSint .i8 251)],
        callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 (intGeBody .i32 false)
      { args := [.scalar (mkUint .i32 5), .scalar (mkUint .i32 5)],
        callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 (intCmpBody .i8 true)
      { args := [.scalar (mkSint .i8 251), .scalar (mkSint .i8 3)],
        callerMem := emptyCm } (.ordering .less) ∧
    PureStdlibResultV2 (intMinBody .i8 true)
      { args := [.scalar (mkSint .i8 251), .scalar (mkSint .i8 3)],
        callerMem := emptyCm } (.scalar (mkSint .i8 251)) ∧
    PureStdlibResultV2 (intMaxBody .i8 true)
      { args := [.scalar (mkSint .i8 251), .scalar (mkSint .i8 3)],
        callerMem := emptyCm } (.scalar (mkSint .i8 3)) ∧
    PureStdlibResultV2 (intClampBody .i8 true)
      { args := [.scalar (mkSint .i8 246), .scalar (mkSint .i8 251),
                 .scalar (mkSint .i8 5)], callerMem := emptyCm }
      (.scalar (mkSint .i8 251)) ∧
    PureStdlibResultV2 (intClampBody .i8 true)
      { args := [.scalar (mkSint .i8 0), .scalar (mkSint .i8 251),
                 .scalar (mkSint .i8 5)], callerMem := emptyCm }
      (.scalar (mkSint .i8 0)) ∧
    PureStdlibResultV2 (intClampBody .i8 true)
      { args := [.scalar (mkSint .i8 10), .scalar (mkSint .i8 251),
                 .scalar (mkSint .i8 5)], callerMem := emptyCm }
      (.scalar (mkSint .i8 5)) ∧
    PureStdlibAbortResultV2 (intClampBody .i8 true)
      { args := [.scalar (mkSint .i8 0), .scalar (mkSint .i8 251),
                 .scalar (mkSint .i8 5)], callerMem := emptyCm }
      (.scalar (mkSint .i8 0)) ∧
    (∃ r : ScalarVal,
      PureStdlibResultV2 (intMinBody .i8 true)
        { args := [.scalar (mkSint .i8 251), .scalar (mkSint .i8 3)],
          callerMem := emptyCm } (.scalar r) ∧
      decodeScalar r =
        specIntMin (decodeScalar (mkSint .i8 251))
          (decodeScalar (mkSint .i8 3))) ∧
    PureStdlibAbortV2 (intClampBody .i8 true)
      { args := [.scalar (mkSint .i8 0), .scalar (mkSint .i8 10),
                 .scalar (mkSint .i8 2)], callerMem := emptyCm } ∧
    (¬ PureStdlibResultV2 unitEqBody
        { args := [.unit, .unit], callerMem := emptyCm } (.bool false)) ∧
    (¬ PureStdlibResultV2 (intLtBody .i8 true)
        { args := [.scalar (mkSint .i8 251), .scalar (mkSint .i8 3)],
          callerMem := emptyCm } (.bool false)) := by
  have hBadUnit : ¬ PureStdlibResultV2 unitEqBody
      { args := [.unit, .unit], callerMem := emptyCm } (.bool false) := by
    intro hBad
    have hEq := pureStdlibResultV2_ret_unique (unitEq_exec emptyCm emptyCm_valid) hBad
    cases hEq
  have hLtPos : PureStdlibResultV2 (intLtBody .i8 true)
      { args := [.scalar (mkSint .i8 251), .scalar (mkSint .i8 3)],
        callerMem := emptyCm } (.bool true) := by
    have h := intLt_exec emptyCm .i8 true (mkSint .i8 251) (mkSint .i8 3)
      emptyCm_valid (checkValV2_mkSint .i8 251) (checkValV2_mkSint .i8 3)
    rw [decodeScalar_mkSint_of_ge_half (by decide) (by decide),
      decodeScalar_mkSint_of_lt_half (by decide)] at h
    rw [decide_eq_true (Anneal.InitLemmas.int_negSucc_lt_ofNat _ 3)] at h
    exact h
  have hBadSignedLt : ¬ PureStdlibResultV2 (intLtBody .i8 true)
      { args := [.scalar (mkSint .i8 251), .scalar (mkSint .i8 3)],
        callerMem := emptyCm } (.bool false) := by
    intro hBad
    have hEq := pureStdlibResultV2_ret_unique hLtPos hBad
    cases hEq
  refine ⟨unitEq_exec emptyCm emptyCm_valid,
    unitNe_exec emptyCm emptyCm_valid,
    boolEq_exec emptyCm true false emptyCm_valid,
    boolNe_exec emptyCm true false emptyCm_valid,
    boolLt_exec emptyCm false true emptyCm_valid,
    boolLe_exec emptyCm true true emptyCm_valid,
    boolGt_exec emptyCm true false emptyCm_valid,
    boolGe_exec emptyCm false true emptyCm_valid,
    boolCmp_exec emptyCm false true emptyCm_valid,
    ?_, ?_, hLtPos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hBadUnit, hBadSignedLt⟩
  · exact intEq_exec emptyCm .i32 true (mkSint .i32 7) (mkSint .i32 7)
      emptyCm_valid (checkValV2_mkSint .i32 7) (checkValV2_mkSint .i32 7)
  · have h := intNe_exec emptyCm .i32 true (mkSint .i32 7) (mkSint .i32 9)
      emptyCm_valid (checkValV2_mkSint .i32 7) (checkValV2_mkSint .i32 9)
    rw [decodeScalar_mkSint_of_lt_half (by decide),
      decodeScalar_mkSint_of_lt_half (by decide)] at h
    have hDec : decide (Int.ofNat 7 = Int.ofNat 9) = false := by decide
    rw [hDec] at h; exact h
  · exact intLe_exec emptyCm .i8 true (mkSint .i8 251) (mkSint .i8 251)
      emptyCm_valid (checkValV2_mkSint .i8 251) (checkValV2_mkSint .i8 251)
  · have h := intGt_exec emptyCm .i8 true (mkSint .i8 3) (mkSint .i8 251)
      emptyCm_valid (checkValV2_mkSint .i8 3) (checkValV2_mkSint .i8 251)
    rw [decodeScalar_mkSint_of_lt_half (by decide),
      decodeScalar_mkSint_of_ge_half (by decide) (by decide)] at h
    rw [decide_eq_true (Anneal.InitLemmas.int_negSucc_lt_ofNat _ 3)] at h
    exact h
  · exact intGe_exec emptyCm .i32 false (mkUint .i32 5) (mkUint .i32 5)
      emptyCm_valid (checkValV2_mkUint .i32 5) (checkValV2_mkUint .i32 5)
  · have h := intCmp_exec emptyCm .i8 true (mkSint .i8 251) (mkSint .i8 3)
      emptyCm_valid (checkValV2_mkSint .i8 251) (checkValV2_mkSint .i8 3)
    rw [decodeScalar_mkSint_of_ge_half (by decide) (by decide),
      decodeScalar_mkSint_of_lt_half (by decide)] at h
    have h256 : uintMod .i8 = 256 := rfl
    rw [h256] at h
    have hCmp : specIntCmp (Int.negSucc (256 - 251 - 1))
        (Int.ofNat 3) = .less := by
      unfold specIntCmp cmpOrderingOfInt
      change (if decide (Int.negSucc 4 < Int.ofNat 3) = true then
        OrderingVal.less else _) = _
      rw [decide_eq_true (Anneal.InitLemmas.int_negSucc_lt_ofNat 4 3)]
      rfl
    rw [hCmp] at h; exact h
  · have h := intMin_exec emptyCm .i8 true (mkSint .i8 251) (mkSint .i8 3)
      emptyCm_valid (checkValV2_mkSint .i8 251) (checkValV2_mkSint .i8 3)
    rw [decodeScalar_mkSint_of_ge_half (by decide) (by decide),
      decodeScalar_mkSint_of_lt_half (by decide)] at h
    have hDec : decide (Int.negSucc (uintMod .i8 - 251 - 1) ≤
        Int.ofNat 3) = true :=
      decide_eq_true (Anneal.InitLemmas.int_negSucc_le_ofNat _ 3)
    rw [hDec] at h; exact h
  · have h := intMax_exec emptyCm .i8 true (mkSint .i8 251) (mkSint .i8 3)
      emptyCm_valid (checkValV2_mkSint .i8 251) (checkValV2_mkSint .i8 3)
    rw [decodeScalar_mkSint_of_lt_half (by decide),
      decodeScalar_mkSint_of_ge_half (by decide) (by decide)] at h
    have hDec : decide (Int.ofNat 3 <
        Int.negSucc (uintMod .i8 - 251 - 1)) = false :=
      decide_eq_false (Anneal.InitLemmas.int_not_ofNat_lt_negSucc 3 _)
    rw [hDec] at h; exact h
  · have hBounds : decodeScalar (mkSint .i8 251) ≤
        decodeScalar (mkSint .i8 5) := by
      rw [decodeScalar_mkSint_of_ge_half (by decide) (by decide),
        decodeScalar_mkSint_of_lt_half (by decide)]
      exact Anneal.InitLemmas.int_negSucc_le_ofNat _ 5
    have hNeg10LtNeg5 : Int.negSucc (uintMod .i8 - 246 - 1) <
        Int.negSucc (uintMod .i8 - 251 - 1) :=
      (Anneal.InitLemmas.int_negSucc_lt_negSucc_iff _ _).mpr (by decide)
    have h := intClamp_exec emptyCm .i8 true (mkSint .i8 246)
      (mkSint .i8 251) (mkSint .i8 5) emptyCm_valid
      (checkValV2_mkSint .i8 246) (checkValV2_mkSint .i8 251)
      (checkValV2_mkSint .i8 5) hBounds
    rw [decodeScalar_mkSint_of_ge_half (by decide) (by decide),
      decodeScalar_mkSint_of_ge_half (by decide) (by decide)] at h
    rw [decide_eq_true hNeg10LtNeg5] at h; exact h
  · have hBounds : decodeScalar (mkSint .i8 251) ≤
        decodeScalar (mkSint .i8 5) := by
      rw [decodeScalar_mkSint_of_ge_half (by decide) (by decide),
        decodeScalar_mkSint_of_lt_half (by decide)]
      exact Anneal.InitLemmas.int_negSucc_le_ofNat _ 5
    have h := intClamp_exec emptyCm .i8 true (mkSint .i8 0)
      (mkSint .i8 251) (mkSint .i8 5) emptyCm_valid
      (checkValV2_mkSint .i8 0) (checkValV2_mkSint .i8 251)
      (checkValV2_mkSint .i8 5) hBounds
    rw [decodeScalar_mkSint_of_lt_half (by decide),
      decodeScalar_mkSint_of_ge_half (by decide) (by decide),
      decodeScalar_mkSint_of_lt_half (by decide)] at h
    have hNotLtLo : decide (Int.ofNat 0 <
        Int.negSucc (uintMod .i8 - 251 - 1)) = false :=
      decide_eq_false (Anneal.InitLemmas.int_not_ofNat_lt_negSucc 0 _)
    have hNotGtHi : decide (Int.ofNat 5 < Int.ofNat 0) = false := by decide
    rw [hNotLtLo, Anneal.InitLemmas.ite_false_of (fun hc => by cases hc),
      hNotGtHi] at h
    exact h
  · have hBounds : decodeScalar (mkSint .i8 251) ≤
        decodeScalar (mkSint .i8 5) := by
      rw [decodeScalar_mkSint_of_ge_half (by decide) (by decide),
        decodeScalar_mkSint_of_lt_half (by decide)]
      exact Anneal.InitLemmas.int_negSucc_le_ofNat _ 5
    have h := intClamp_exec emptyCm .i8 true (mkSint .i8 10)
      (mkSint .i8 251) (mkSint .i8 5) emptyCm_valid
      (checkValV2_mkSint .i8 10) (checkValV2_mkSint .i8 251)
      (checkValV2_mkSint .i8 5) hBounds
    rw [decodeScalar_mkSint_of_lt_half (by decide),
      decodeScalar_mkSint_of_ge_half (by decide) (by decide),
      decodeScalar_mkSint_of_lt_half (by decide)] at h
    have hNotLtLo : decide (Int.ofNat 10 <
        Int.negSucc (uintMod .i8 - 251 - 1)) = false :=
      decide_eq_false (Anneal.InitLemmas.int_not_ofNat_lt_negSucc 10 _)
    have hGtHi : decide (Int.ofNat 5 < Int.ofNat 10) = true := by decide
    rw [hNotLtLo, Anneal.InitLemmas.ite_false_of (fun hc => by cases hc),
      hGtHi] at h
    exact h
  · have hBounds : decodeScalar (mkSint .i8 251) ≤
        decodeScalar (mkSint .i8 5) := by
      rw [decodeScalar_mkSint_of_ge_half (by decide) (by decide),
        decodeScalar_mkSint_of_lt_half (by decide)]
      exact Anneal.InitLemmas.int_negSucc_le_ofNat _ 5
    have h := intClamp_exec_abort emptyCm .i8 true (mkSint .i8 0)
      (mkSint .i8 251) (mkSint .i8 5) emptyCm_valid
      (checkValV2_mkSint .i8 0) (checkValV2_mkSint .i8 251)
      (checkValV2_mkSint .i8 5) hBounds
    rw [decodeScalar_mkSint_of_lt_half (by decide),
      decodeScalar_mkSint_of_ge_half (by decide) (by decide),
      decodeScalar_mkSint_of_lt_half (by decide)] at h
    have hNotLtLo : decide (Int.ofNat 0 <
        Int.negSucc (uintMod .i8 - 251 - 1)) = false :=
      decide_eq_false (Anneal.InitLemmas.int_not_ofNat_lt_negSucc 0 _)
    have hNotGtHi : decide (Int.ofNat 5 < Int.ofNat 0) = false := by decide
    rw [hNotLtLo, Anneal.InitLemmas.ite_false_of (fun hc => by cases hc),
      hNotGtHi] at h
    exact h
  · exact intMin_exec_spec emptyCm .i8 true (mkSint .i8 251) (mkSint .i8 3)
      emptyCm_valid (checkValV2_mkSint .i8 251) (checkValV2_mkSint .i8 3)
  · have hPanic : decodeScalar (mkSint .i8 2) <
        decodeScalar (mkSint .i8 10) := by
      rw [decodeScalar_mkSint_of_lt_half (by decide),
        decodeScalar_mkSint_of_lt_half (by decide)]
      exact (Anneal.InitLemmas.int_ofNat_lt_iff 2 10).mpr (by decide)
    exact intClamp_abort_exec emptyCm .i8 true (mkSint .i8 0)
      (mkSint .i8 10) (mkSint .i8 2) emptyCm_valid
      (checkValV2_mkSint .i8 0) (checkValV2_mkSint .i8 10)
      (checkValV2_mkSint .i8 2) hPanic

/-- One-byte mutable caller allocation `[42]` at `allocId = 1` modeling a
boxed `u8` (`Box<u8>`). -/
@[expose] noncomputable def boxU8Alloc : Allocation :=
  { allocId := 1
    bytes := [.init 42]
    alignLog2 := 0
    mutability := .mut
    live := true }

@[expose] noncomputable def boxU8Cm : CallerMemory := ⟨[boxU8Alloc]⟩

private theorem boxU8Cm_valid : validCallerMemory boxU8Cm = true := rfl

private theorem boxU8_refs_valid :
    refsValidInMem (entryMemoryWithCaller boxU8Cm) (.box (.int .i8 false))
      (.boxPtr ⟨some 1, 0, .isize⟩ none) = true :=
  rfl

private theorem boxU8_ref_valid :
    refValidInMem (entryMemoryWithCaller boxU8Cm) .shared (.int .i8 false)
      (.ptr ⟨some 1, 0, .isize⟩) = .ok () :=
  rfl

/-- Canary 11: `Mem` positive & boundary witnesses (`mem::drop`,
`hint::black_box`, `mem::replace`, `mem::size_of`, and `MaybeUninit`
initialized-prefix state machine). -/
theorem canary_mem_helpers :
    PureStdlibResultV2 (memDropBody (.int .i64 false))
      { args := [.scalar (mkUint .i64 55)], callerMem := emptyCm } .unit ∧
    PureStdlibResultV2 (hintBlackBoxBody (.int .i64 false))
      { args := [.scalar (mkUint .i64 77)], callerMem := emptyCm }
      (.scalar (mkUint .i64 77)) ∧
    PureStdlibResultV2 (memReplacePairBody .i64)
      { args := [.scalar (mkUint .i64 10), .scalar (mkUint .i64 99)],
        callerMem := emptyCm }
      (.tuple [.scalar (mkUint .i64 10), .scalar (mkUint .i64 99)]) ∧
    PureStdlibResultV2 (memSizeOfCallBody (.int .i64 false))
      { args := [], callerMem := emptyCm } (.scalar (mkUint .isize 8)) ∧
    PureStdlibResultV2
      (memSizeOfCallBody (.ref .shared (.slice (.int .i8 false))))
      { args := [], callerMem := emptyCm } (.scalar (mkUint .isize 16)) ∧
    specMaybeUninitAssumeInit
      (specMaybeUninitWrite (@specMaybeUninitUninit Nat) 42) = some 42 ∧
    isPrefixInit 2 [.init 1, .init 2, .uninit] = true ∧
    isPrefixInit 4 [.init 1, .init 2, .uninit] = false :=
  ⟨memDrop_exec_uint .i64 emptyCm (mkUint .i64 55) emptyCm_valid
     (checkValV2_mkUint .i64 55),
   hintBlackBox_exec_uint .i64 emptyCm (mkUint .i64 77) emptyCm_valid
     (checkValV2_mkUint .i64 77),
   memReplacePair_exec .i64 emptyCm (mkUint .i64 10) (mkUint .i64 99)
     emptyCm_valid (checkValV2_mkUint .i64 10) (checkValV2_mkUint .i64 99),
   memSizeOfCall_exec emptyCm (.int .i64 false) (intLayout .i64)
     emptyCm_valid rfl rfl (by unfold layoutOfTyV2 layoutOfTy; rfl)
     (by decide),
   memSizeOfCall_exec emptyCm (.ref .shared (.slice (.int .i8 false))) ⟨16, 3⟩
     emptyCm_valid rfl rfl rfl (by decide),
   rfl, rfl, rfl⟩

/-- Canary 12: `Alloc` positive & boundary witnesses (`Vec::new`, no-drop
`CastKind.boxAsRef`, and no-drop `Box<u8>` byte read). -/
theorem canary_alloc_helpers :
    PureStdlibResultV2 (vecNewCallBody (.int .i8 false))
      { args := [], callerMem := emptyCm }
      (.vec (danglingAligned 0) 0 0) ∧
    PureStdlibResultV2 (boxAsRefNoDropBody (.int .i8 false))
      { args := [.boxPtr ⟨some 1, 0, .isize⟩ none], callerMem := boxU8Cm }
      (.ptr ⟨some 1, 0, .isize⟩) ∧
    PureStdlibResultV2 boxReadU8NoDropBody
      { args := [.boxPtr ⟨some 1, 0, .isize⟩ none], callerMem := boxU8Cm }
      (.scalar (mkUint .i8 42)) :=
  ⟨vecNewCall_exec emptyCm (.int .i8 false) (intLayout .i8)
     emptyCm_valid rfl rfl rfl rfl (by unfold layoutOfTyV2 layoutOfTy; rfl)
     (by decide),
   boxAsRefNoDrop_exec_sized boxU8Cm (.int .i8 false) ⟨some 1, 0, .isize⟩
     boxU8Cm_valid rfl rfl rfl rfl rfl boxU8_refs_valid rfl boxU8_ref_valid
     rfl rfl rfl,
   boxReadU8NoDrop_exec boxU8Cm ⟨some 1, 0, .isize⟩ 1 boxU8Alloc 42
     boxU8Cm_valid rfl boxU8_refs_valid rfl boxU8_ref_valid
     rfl rfl rfl rfl rfl⟩

/-- Canary 13 (Negative soundness): falsified postconditions for `Mem` and
`Alloc` (`hint::black_box`, `mem::size_of`, `Vec::new`, no-drop `Box<u8>` read)
are provably refutable. -/
theorem canary_mem_alloc_negative_soundness :
    (¬ PureStdlibResultV2 (hintBlackBoxBody (.int .i64 false))
        { args := [.scalar (mkUint .i64 77)], callerMem := emptyCm }
        (.scalar (mkUint .i64 78))) ∧
    (¬ PureStdlibResultV2 (memSizeOfCallBody (.int .i64 false))
        { args := [], callerMem := emptyCm } (.scalar (mkUint .isize 4))) ∧
    (¬ PureStdlibResultV2 (vecNewCallBody (.int .i8 false))
        { args := [], callerMem := emptyCm } (.vec (danglingAligned 0) 0 1)) ∧
    (¬ PureStdlibResultV2 boxReadU8NoDropBody
        { args := [.boxPtr ⟨some 1, 0, .isize⟩ none], callerMem := boxU8Cm }
        (.scalar (mkUint .i8 43))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_mem_helpers.2.1 hBad
    injection hEq with hSv
    have hVal : uintVal (mkUint .i64 77) = uintVal (mkUint .i64 78) :=
      congrArg uintVal hSv
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)] at hVal
    cases hVal
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_mem_helpers.2.2.2.1 hBad
    injection hEq with hSv
    have hVal : uintVal (mkUint .isize 8) = uintVal (mkUint .isize 4) :=
      congrArg uintVal hSv
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)] at hVal
    cases hVal
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_alloc_helpers.1 hBad
    cases hEq
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_alloc_helpers.2.2 hBad
    injection hEq with hSv
    have hVal : uintVal (mkUint .i8 42) = uintVal (mkUint .i8 43) :=
      congrArg uintVal hSv
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)] at hVal
    cases hVal

/-- Canary 14: `Try`, `FromResidual`, `Option::unwrap`, and `Option::take`
positive, boundary, and abort witnesses across `Option<u64>` and
`Result<u32, u32>`. -/
theorem canary_try_helpers :
    PureStdlibResultV2 (tryBranchOptionBody .i64)
      { args := [.optionVal (some (.scalar (mkUint .i64 42)))],
        callerMem := emptyCm }
      (.adtVal 0 (.tuple [.scalar (mkUint .i64 42)])) ∧
    PureStdlibResultV2 (tryBranchOptionBody .i64)
      { args := [.optionVal none], callerMem := emptyCm }
      (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])])) ∧
    PureStdlibResultV2 (fromResidualOptionBody .i64)
      { args := [.adtVal 0 (.tuple [])], callerMem := emptyCm }
      (.optionVal none) ∧
    PureStdlibResultV2 (tryBranchResultBody .i32)
      { args := [.adtVal 0 (.tuple [.scalar (mkUint .i32 7)])],
        callerMem := emptyCm }
      (.adtVal 0 (.tuple [.scalar (mkUint .i32 7)])) ∧
    PureStdlibResultV2 (tryBranchResultBody .i32)
      { args := [.adtVal 1 (.tuple [.scalar (mkUint .i32 99)])],
        callerMem := emptyCm }
      (.adtVal 1 (.tuple [.adtVal 1 (.tuple [.scalar (mkUint .i32 99)])])) ∧
    PureStdlibResultV2 (fromResidualResultBody .i32)
      { args := [.adtVal 1 (.tuple [.scalar (mkUint .i32 99)])],
        callerMem := emptyCm }
      (.adtVal 1 (.tuple [.scalar (mkUint .i32 99)])) ∧
    PureStdlibResultV2 (optionUnwrapBody .i64)
      { args := [.optionVal (some (.scalar (mkUint .i64 42)))],
        callerMem := emptyCm }
      (.scalar (mkUint .i64 42)) ∧
    PureStdlibAbortV2 (optionUnwrapBody .i64)
      { args := [.optionVal none], callerMem := emptyCm } ∧
    PureStdlibResultV2 (optionTakeBody .i64)
      { args := [.optionVal (some (.scalar (mkUint .i64 55)))],
        callerMem := emptyCm }
      (.tuple [.optionVal (some (.scalar (mkUint .i64 55))),
        .optionVal none]) :=
  ⟨tryBranchOption_exec .i64 emptyCm (some (.scalar (mkUint .i64 42)))
     emptyCm_valid (checkValV2_mkUint .i64 42),
   tryBranchOption_exec .i64 emptyCm none emptyCm_valid rfl,
   fromResidualOption_exec .i64 emptyCm emptyCm_valid,
   tryBranchResult_exec .i32 emptyCm 0 (mkUint .i32 7)
     emptyCm_valid (Or.inl rfl) (checkValV2_mkUint .i32 7),
   tryBranchResult_exec .i32 emptyCm 1 (mkUint .i32 99)
     emptyCm_valid (Or.inr rfl) (checkValV2_mkUint .i32 99),
   fromResidualResult_exec .i32 emptyCm (mkUint .i32 99)
     emptyCm_valid (checkValV2_mkUint .i32 99),
   optionUnwrap_exec_some .i64 emptyCm (mkUint .i64 42)
     emptyCm_valid (checkValV2_mkUint .i64 42),
   optionUnwrap_aborts_on_none .i64 emptyCm emptyCm_valid,
   optionTake_exec .i64 emptyCm (some (.scalar (mkUint .i64 55)))
     emptyCm_valid (checkValV2_mkUint .i64 55)⟩

/-- Canary 15: `zerocopy`-style `?`-desugared fallible header-byte parser
(`tryParseHeaderU8Body`) across short slice, mismatched magic, and valid
`[10, 20, 30]` header paths. -/
theorem canary_try_parse_header_u8 :
    PureStdlibResultV2 tryParseHeaderU8Body
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 1, .scalar (mkUint .i8 10)],
        callerMem := slice3Cm }
      (.optionVal none) ∧
    PureStdlibResultV2 tryParseHeaderU8Body
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .scalar (mkUint .i8 99)],
        callerMem := slice3Cm }
      (.optionVal none) ∧
    PureStdlibResultV2 tryParseHeaderU8Body
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .scalar (mkUint .i8 10)],
        callerMem := slice3Cm }
      (.optionVal (some (.scalar (mkUint .i8 20)))) :=
  ⟨tryParseHeaderU8_exec_short slice3Cm ⟨some 1, 0, .isize⟩ 1 10
     slice3Cm_valid rfl rfl rfl (by decide),
   tryParseHeaderU8_exec_bad_magic slice3Cm ⟨some 1, 0, .isize⟩ 3 99 10
     1 slice3Alloc slice3Cm_valid rfl slice3_ref_valid rfl
     (by decide) rfl rfl rfl rfl rfl rfl,
   tryParseHeaderU8_exec_ok slice3Cm ⟨some 1, 0, .isize⟩ 3 10 20
     1 slice3Alloc slice3Cm_valid rfl slice3_ref_valid rfl
     (by decide) rfl rfl rfl rfl rfl rfl rfl⟩

/-- Canary 16 (Negative soundness): falsified postconditions for `Try`
(`tryBranchOption` on `None`, `tryBranchResult` on `Err`, `fromResidualOption`,
and `tryParseHeaderU8` on mismatched magic) are provably refutable. -/
theorem canary_try_negative_soundness :
    (¬ PureStdlibResultV2 (tryBranchOptionBody .i64)
        { args := [.optionVal none], callerMem := emptyCm }
        (.adtVal 0 (.tuple [.scalar (mkUint .i64 0)]))) ∧
    (¬ PureStdlibResultV2 (tryBranchResultBody .i32)
        { args := [.adtVal 1 (.tuple [.scalar (mkUint .i32 99)])],
          callerMem := emptyCm }
        (.adtVal 0 (.tuple [.scalar (mkUint .i32 99)]))) ∧
    (¬ PureStdlibResultV2 (fromResidualOptionBody .i64)
        { args := [.adtVal 0 (.tuple [])], callerMem := emptyCm }
        (.optionVal (some (.scalar (mkUint .i64 0))))) ∧
    (¬ PureStdlibResultV2 tryParseHeaderU8Body
        { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .scalar (mkUint .i8 99)],
          callerMem := slice3Cm }
        (.optionVal (some (.scalar (mkUint .i8 20))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_try_helpers.2.1 hBad
    cases hEq
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      canary_try_helpers.2.2.2.2.1 hBad
    cases hEq
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_try_helpers.2.2.1 hBad
    cases hEq
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_try_parse_header_u8.2.1 hBad
    cases hEq

/-- Canary 17: extended `Num` MIR models (`wrapping_sub` for `u32`/`u64`/
`usize`, `to_ne_bytes`/`from_ne_bytes` round-trip for `u16`/`u32`/`u64`/
`usize`, `u64`/`usize` identity distinctness, and `leading_zeros` at `0`, `1`,
mid-range, and `MAX`) plus negative soundness witnesses. -/
theorem canary_num_ext_helpers :
    PureStdlibResultV2 (uintWrappingSubBody .i32)
      { args := [.scalar (mkUint .i32 0), .scalar (mkUint .i32 1)],
        callerMem := emptyCm }
      (.scalar (mkUint .i32 (uintMax .i32))) ∧
    PureStdlibResultV2 (uintWrappingSubBody .i64)
      { args := [.scalar (mkUint .i64 10), .scalar (mkUint .i64 3)],
        callerMem := emptyCm }
      (.scalar (mkUint .i64 7)) ∧
    PureStdlibResultV2 (uintWrappingSubBody .isize)
      { args := [.scalar (mkUint .isize 0), .scalar (mkUint .isize 1)],
        callerMem := emptyCm }
      (.scalar (mkUint .isize (uintMax .isize))) ∧
    PureStdlibResultV2 u16ToNeBytesBody
      { args := [.scalar (mkUint .i16 0x1234)], callerMem := emptyCm }
      (byteArrayVal [0x34, 0x12]) ∧
    PureStdlibResultV2 u16FromNeBytesBody
      { args := [byteArrayVal [0x34, 0x12]], callerMem := emptyCm }
      (.scalar (mkUint .i16 0x1234)) ∧
    PureStdlibResultV2 u32ToNeBytesBody
      { args := [.scalar (mkUint .i32 0x12345678)], callerMem := emptyCm }
      (byteArrayVal [0x78, 0x56, 0x34, 0x12]) ∧
    PureStdlibResultV2 u32FromNeBytesBody
      { args := [byteArrayVal [0x78, 0x56, 0x34, 0x12]],
        callerMem := emptyCm }
      (.scalar (mkUint .i32 0x12345678)) ∧
    PureStdlibResultV2 u64ToNeBytesBody
      { args := [.scalar (mkUint .i64 0x0102030405060708)],
        callerMem := emptyCm }
      (byteArrayVal [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01]) ∧
    PureStdlibResultV2 u64FromNeBytesBody
      { args := [byteArrayVal [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01]],
        callerMem := emptyCm }
      (.scalar (mkUint .i64 0x0102030405060708)) ∧
    PureStdlibResultV2 usizeToNeBytesBody
      { args := [.scalar (mkUint .isize 0x0102030405060708)],
        callerMem := emptyCm }
      (byteArrayVal [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01]) ∧
    PureStdlibResultV2 usizeFromNeBytesBody
      { args := [byteArrayVal [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01]],
        callerMem := emptyCm }
      (.scalar (mkUint .isize 0x0102030405060708)) ∧
    u64ToNeBytesBody.identity ≠ usizeToNeBytesBody.identity ∧
    u64FromNeBytesBody.identity ≠ usizeFromNeBytesBody.identity ∧
    PureStdlibResultV2 (uintLeadingZerosBody .i32)
      { args := [.scalar (mkUint .i32 0)], callerMem := emptyCm }
      (.scalar (mkUint .i32 32)) ∧
    PureStdlibResultV2 (uintLeadingZerosBody .i32)
      { args := [.scalar (mkUint .i32 0x00800000)], callerMem := emptyCm }
      (.scalar (mkUint .i32 8)) ∧
    PureStdlibResultV2 (uintLeadingZerosBody .i64)
      { args := [.scalar (mkUint .i64 1)], callerMem := emptyCm }
      (.scalar (mkUint .i32 63)) ∧
    PureStdlibResultV2 (uintLeadingZerosBody .isize)
      { args := [.scalar (mkUint .isize (uintMax .isize))],
        callerMem := emptyCm }
      (.scalar (mkUint .i32 0)) ∧
    (¬ PureStdlibResultV2 (uintWrappingSubBody .i32)
        { args := [.scalar (mkUint .i32 0), .scalar (mkUint .i32 1)],
          callerMem := emptyCm }
        (.scalar (mkUint .i32 0))) ∧
    (¬ PureStdlibResultV2 u16ToNeBytesBody
        { args := [.scalar (mkUint .i16 0x1234)], callerMem := emptyCm }
        (byteArrayVal [0x12, 0x34])) ∧
    (¬ PureStdlibResultV2 (uintLeadingZerosBody .i32)
        { args := [.scalar (mkUint .i32 0)], callerMem := emptyCm }
        (.scalar (mkUint .i32 0))) := by
  have hSub32 := u32_wrappingSub_exec emptyCm (mkUint .i32 0) (mkUint .i32 1)
    emptyCm_valid (checkValV2_mkUint .i32 0) (checkValV2_mkUint .i32 1)
  have hSub32Spec : specUintWrappingSub .i32
      (uintVal (mkUint .i32 0)) (uintVal (mkUint .i32 1)) = uintMax .i32 := by
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
    exact specUintWrappingSub_zero_left .i32 (by decide) (by decide)
  rw [hSub32Spec] at hSub32
  have hSub64 := u64_wrappingSub_exec emptyCm (mkUint .i64 10) (mkUint .i64 3)
    emptyCm_valid (checkValV2_mkUint .i64 10) (checkValV2_mkUint .i64 3)
  have hSub64Spec : specUintWrappingSub .i64
      (uintVal (mkUint .i64 10)) (uintVal (mkUint .i64 3)) = 7 := by
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      specUintWrappingSub_of_le .i64 (by decide) (by decide)]
  rw [hSub64Spec] at hSub64
  have hSubSz := usize_wrappingSub_exec emptyCm (mkUint .isize 0)
    (mkUint .isize 1) emptyCm_valid
    (checkValV2_mkUint .isize 0) (checkValV2_mkUint .isize 1)
  have hSubSzSpec : specUintWrappingSub .isize
      (uintVal (mkUint .isize 0)) (uintVal (mkUint .isize 1)) =
      uintMax .isize := by
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
    exact specUintWrappingSub_zero_left .isize (by decide) (by decide)
  rw [hSubSzSpec] at hSubSz
  have hTo16 := u16_toNeBytes_exec emptyCm (mkUint .i16 0x1234)
    emptyCm_valid (checkValV2_mkUint .i16 0x1234)
  have hTo16Spec : specUintToNeBytes .i16 (uintVal (mkUint .i16 0x1234)) =
      [0x34, 0x12] := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]; rfl
  rw [hTo16Spec] at hTo16
  have hFrom16 := u16_fromNeBytes_exec emptyCm [0x34, 0x12] emptyCm_valid rfl
  have hTo32 := u32_toNeBytes_exec emptyCm (mkUint .i32 0x12345678)
    emptyCm_valid (checkValV2_mkUint .i32 0x12345678)
  have hTo32Spec : specUintToNeBytes .i32 (uintVal (mkUint .i32 0x12345678)) =
      [0x78, 0x56, 0x34, 0x12] := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]; rfl
  rw [hTo32Spec] at hTo32
  have hFrom32 := u32_fromNeBytes_exec emptyCm [0x78, 0x56, 0x34, 0x12]
    emptyCm_valid rfl
  have hTo64 := u64_toNeBytes_exec emptyCm (mkUint .i64 0x0102030405060708)
    emptyCm_valid (checkValV2_mkUint .i64 0x0102030405060708)
  have hTo64Spec : specUintToNeBytes .i64
      (uintVal (mkUint .i64 0x0102030405060708)) =
      [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01] := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]; rfl
  rw [hTo64Spec] at hTo64
  have hFrom64 := u64_fromNeBytes_exec emptyCm
    [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01] emptyCm_valid rfl
  have hRtSzPair := uint_fromNeBytes_toNeBytes_exec .isize rfl emptyCm
    (mkUint .isize 0x0102030405060708) emptyCm_valid
    (checkValV2_mkUint .isize 0x0102030405060708)
  have hSzToSpec : specUintToNeBytes .isize
      (uintVal (mkUint .isize 0x0102030405060708)) =
      [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01] := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]; rfl
  have hToSz := hRtSzPair.1
  rw [hSzToSpec] at hToSz
  have hFromSz := hRtSzPair.2
  rw [hSzToSpec] at hFromSz
  have hIdToNe : u64ToNeBytesBody.identity ≠ usizeToNeBytesBody.identity := by
    change ("anneal::stdlib_model::num::u64_to_ne_bytes" : String) ≠
      "anneal::stdlib_model::num::usize_to_ne_bytes"
    decide
  have hIdFromNe :
      u64FromNeBytesBody.identity ≠ usizeFromNeBytesBody.identity := by
    change ("anneal::stdlib_model::num::u64_from_ne_bytes" : String) ≠
      "anneal::stdlib_model::num::usize_from_ne_bytes"
    decide
  have hLz32Zero := u32_leadingZeros_exec emptyCm (mkUint .i32 0)
    emptyCm_valid (checkValV2_mkUint .i32 0)
  have hLz32ZeroSpec : specUintLeadingZeros .i32 (uintVal (mkUint .i32 0)) =
      32 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
    exact specUintLeadingZeros_zero .i32
  rw [hLz32ZeroSpec] at hLz32Zero
  have hLz32Mid := u32_leadingZeros_exec emptyCm (mkUint .i32 0x00800000)
    emptyCm_valid (checkValV2_mkUint .i32 0x00800000)
  have hLz32MidSpec : specUintLeadingZeros .i32
      (uintVal (mkUint .i32 0x00800000)) = 8 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
    decide
  rw [hLz32MidSpec] at hLz32Mid
  have hLz64One := u64_leadingZeros_exec emptyCm (mkUint .i64 1)
    emptyCm_valid (checkValV2_mkUint .i64 1)
  have hLz64OneSpec : specUintLeadingZeros .i64 (uintVal (mkUint .i64 1)) =
      63 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
    exact specUintLeadingZeros_one .i64
  rw [hLz64OneSpec] at hLz64One
  have hLzSzMax := usize_leadingZeros_exec emptyCm
    (mkUint .isize (uintMax .isize)) emptyCm_valid
    (checkValV2_mkUint .isize (uintMax .isize))
  have hLzSzMaxSpec : specUintLeadingZeros .isize
      (uintVal (mkUint .isize (uintMax .isize))) = 0 := by
    have hMaxLt : uintMax .isize < uintMod .isize := by
      unfold uintMax; exact Nat.sub_lt (uintMod_pos .isize) Nat.zero_lt_one
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt hMaxLt]
    exact specUintLeadingZeros_max .isize
  rw [hLzSzMaxSpec] at hLzSzMax
  have hBadSub : ¬ PureStdlibResultV2 (uintWrappingSubBody .i32)
      { args := [.scalar (mkUint .i32 0), .scalar (mkUint .i32 1)],
        callerMem := emptyCm } (.scalar (mkUint .i32 0)) := by
    intro hBad
    have hEq := pureStdlibResultV2_ret_unique hSub32 hBad
    injection hEq with hSv
    have hVal : uintVal (mkUint .i32 (uintMax .i32)) =
        uintVal (mkUint .i32 0) := congrArg uintVal hSv
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)] at hVal
    cases hVal
  have hBadEnd : ¬ PureStdlibResultV2 u16ToNeBytesBody
      { args := [.scalar (mkUint .i16 0x1234)], callerMem := emptyCm }
      (byteArrayVal [0x12, 0x34]) := by
    intro hBad
    have hEq := pureStdlibResultV2_ret_unique hTo16 hBad
    injection hEq with hList
    injection hList with hHead _
    injection hHead with hSv
    have hVal : uintVal ⟨.i8, false, BitVec.ofNat 128 (0x34 : UInt8).toNat⟩ =
        uintVal ⟨.i8, false, BitVec.ofNat 128 (0x12 : UInt8).toNat⟩ :=
      congrArg uintVal hSv
    have hL : uintVal ⟨.i8, false, BitVec.ofNat 128 (0x34 : UInt8).toNat⟩ = 0x34 := by
      unfold uintVal; rw [truncateBits_ofNat_toNat]; decide
    have hR : uintVal ⟨.i8, false, BitVec.ofNat 128 (0x12 : UInt8).toNat⟩ = 0x12 := by
      unfold uintVal; rw [truncateBits_ofNat_toNat]; decide
    rw [hL, hR] at hVal
    cases hVal
  have hBadLz : ¬ PureStdlibResultV2 (uintLeadingZerosBody .i32)
      { args := [.scalar (mkUint .i32 0)], callerMem := emptyCm }
      (.scalar (mkUint .i32 0)) := by
    intro hBad
    have hEq := pureStdlibResultV2_ret_unique hLz32Zero hBad
    injection hEq with hSv
    have hVal : uintVal (mkUint .i32 32) = uintVal (mkUint .i32 0) :=
      congrArg uintVal hSv
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)] at hVal
    cases hVal
  exact ⟨hSub32, hSub64, hSubSz, hTo16, hFrom16, hTo32, hFrom32,
    hTo64, hFrom64, hToSz, hFromSz, hIdToNe, hIdFromNe,
    hLz32Zero, hLz32Mid, hLz64One, hLzSzMax, hBadSub, hBadEnd, hBadLz⟩

/-- Operational canaries for `Anneal.Stdlib.Default`: `bool::default()`,
`i32::default()`, `Option<u64>::default()`, and `(bool, u32)::default()`. -/
theorem canary_default_helpers :
    (PureStdlibResultV2 defaultBoolBody { args := [], callerMem := emptyCm }
      (.bool specDefaultBool)) ∧
    (PureStdlibResultV2 (defaultIntBody .i32 true)
      { args := [], callerMem := emptyCm }
      (.scalar (specDefaultInt .i32 true))) ∧
    (PureStdlibResultV2 (defaultOptionBody (.int .i64 false))
      { args := [], callerMem := emptyCm }
      (.optionVal none)) ∧
    (PureStdlibResultV2 defaultPairBoolU32Body
      { args := [], callerMem := emptyCm }
      (.tuple [.bool false, .scalar (specDefaultInt .i32 false)])) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact defaultBool_exec emptyCm emptyCm_valid
  · exact defaultInt_exec emptyCm .i32 true emptyCm_valid
  · exact defaultOption_exec emptyCm (.int .i64 false) emptyCm_valid rfl rfl
  · exact defaultPairBoolU32_exec emptyCm emptyCm_valid

/-- Negative soundness canary for `Anneal.Stdlib.Default`: `bool::default()`
cannot return `true`, and `Option<u64>::default()` cannot return `Some(0)`. -/
theorem canary_default_negative :
    (¬ PureStdlibResultV2 defaultBoolBody { args := [], callerMem := emptyCm }
      (.bool true)) ∧
    (¬ PureStdlibResultV2 (defaultOptionBody (.int .i64 false))
      { args := [], callerMem := emptyCm }
      (.optionVal (some (.scalar (specDefaultInt .i64 false))))) := by
  refine ⟨?_, ?_⟩
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_default_helpers.1 hBad
    cases hEq
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_default_helpers.2.2.1 hBad
    cases hEq

@[expose] noncomputable def asciiStrCm : CallerMemory := ⟨[{
  allocId := 1
  alignLog2 := 0
  mutability := .shared
  bytes := [.init 97 none, .init 98 none, .init 99 none]
  live := true
}]⟩

private theorem asciiStrCm_valid : validCallerMemory asciiStrCm = true := rfl

private theorem asciiStrRef_valid :
    refValidInMem (entryMemoryWithCaller asciiStrCm) .shared .str
      (.slicePtr ⟨some 1, 0, .isize⟩ 3) = .ok () :=
  rfl

private theorem emptyStrRef_valid :
    refValidInMem (entryMemoryWithCaller asciiStrCm) .shared .str
      (.slicePtr ⟨some 1, 0, .isize⟩ 0) = .ok () :=
  rfl

private theorem asciiStrDisj :
    spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller asciiStrCm)
        [.ref .shared .str] [.slicePtr ⟨some 1, 0, .isize⟩ 3]) = true :=
  rfl

private theorem emptyStrDisj :
    spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller asciiStrCm)
        [.ref .shared .str] [.slicePtr ⟨some 1, 0, .isize⟩ 0]) = true :=
  rfl

/-- Canary 10: `str::{len, is_empty}` on empty and 3-byte ASCII `&str`, plus
`u8::{is_ascii, is_utf8_cont_byte}` (both continuation bounds), `strAsBytes` /
`memSizeOfVal` `CoreDispatchV2` bridges, and `validUtf8Bytes` over `"abc"`. -/
theorem canary_str_helpers :
    PureStdlibResultV2 strLenBody
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3], callerMem := asciiStrCm }
      (.scalar (mkUint .isize 3)) ∧
    PureStdlibResultV2 strLenBody
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 0], callerMem := asciiStrCm }
      (.scalar (mkUint .isize 0)) ∧
    PureStdlibResultV2 strIsEmptyBody
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3], callerMem := asciiStrCm }
      (.bool false) ∧
    PureStdlibResultV2 strIsEmptyBody
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 0], callerMem := asciiStrCm }
      (.bool true) ∧
    PureStdlibResultV2 isAsciiByteBody
      { args := [.scalar (mkUint .i8 0x61)], callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 isUtf8ContByteBody
      { args := [.scalar (mkUint .i8 0x80)], callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 isUtf8ContByteBody
      { args := [.scalar (mkUint .i8 0x7F)], callerMem := emptyCm }
      (.bool false) ∧
    PureStdlibResultV2 isUtf8ContByteBody
      { args := [.scalar (mkUint .i8 0xC0)], callerMem := emptyCm }
      (.bool false) ∧
    execCoreCallOp (entryMemoryWithCaller asciiStrCm) .strAsBytes
      [(.ref .shared .str, .slicePtr ⟨some 1, 0, .isize⟩ 3)]
      (.ref .shared (.slice (.int .i8 false))) =
      .ok (.slicePtr ⟨some 1, 0, .isize⟩ 3) ∧
    execCoreCallOp (entryMemoryWithCaller asciiStrCm) (.memSizeOfVal .str)
      [(.ref .shared .str, .slicePtr ⟨some 1, 0, .isize⟩ 3)]
      (.int .isize false) =
      .ok (.scalar (mkUint .isize 3)) ∧
    execCoreCallOp (entryMemoryWithCaller asciiStrCm) (.memSizeOfVal .str)
      [(.ref .shared .str, .slicePtr ⟨some 1, 0, .isize⟩
        (UInt64.ofNat isizeMaxBytes))]
      (.int .isize false) =
      .error .undefined ∧
    validUtf8Bytes [97, 98, 99] = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact strLen_exec asciiStrCm ⟨some 1, 0, .isize⟩ 3 asciiStrCm_valid
      rfl asciiStrRef_valid asciiStrDisj
  · exact strLen_exec asciiStrCm ⟨some 1, 0, .isize⟩ 0 asciiStrCm_valid
      rfl emptyStrRef_valid emptyStrDisj
  · exact strIsEmpty_exec asciiStrCm ⟨some 1, 0, .isize⟩ 3 asciiStrCm_valid
      rfl asciiStrRef_valid asciiStrDisj
  · exact strIsEmpty_exec asciiStrCm ⟨some 1, 0, .isize⟩ 0 asciiStrCm_valid
      rfl emptyStrRef_valid emptyStrDisj
  · exact isAsciiByte_exec emptyCm 0x61 emptyCm_valid
  · exact isUtf8ContByte_exec emptyCm 0x80 emptyCm_valid
  · exact isUtf8ContByte_exec emptyCm 0x7F emptyCm_valid
  · exact isUtf8ContByte_exec emptyCm 0xC0 emptyCm_valid
  · exact coreCall_strAsBytes_ok rfl asciiStrRef_valid
  · exact coreCall_memSizeOfVal_str_ok asciiStrRef_valid
  · exact coreCall_memSizeOfVal_str_overflow (by decide)
  · exact validUtf8Bytes_of_all_ascii [97, 98, 99] rfl

/-- Canary 10b (Negative soundness): falsified `str` postconditions
(`str::is_empty` on `"abc"`, lone UTF-8 continuation byte `0x80`, overlong
`[0xC0, 0x80]`, UTF-16 surrogate `[0xED, 0xA0, 0x80]`, and
`0x80.is_ascii() = true`) are provably refutable. -/
theorem canary_str_negative :
    (¬ PureStdlibResultV2 strIsEmptyBody
        { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3], callerMem := asciiStrCm }
        (.bool true)) ∧
    (¬ PureStdlibResultV2 isAsciiByteBody
        { args := [.scalar (mkUint .i8 0x80)], callerMem := emptyCm }
        (.bool true)) ∧
    validUtf8Bytes [0x80] = false ∧
    validUtf8Bytes [0xC0, 0x80] = false ∧
    validUtf8Bytes [0xED, 0xA0, 0x80] = false := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_str_helpers.2.2.1 hBad
    cases hEq
  · intro hBad
    have hRes := isAsciiByte_exec emptyCm 0x80 emptyCm_valid
    have hEq := pureStdlibResultV2_ret_unique hRes hBad
    cases hEq

/-- Initialized caller allocation holding `true : bool` at `allocId = 1`. -/
@[expose] noncomputable def cloneBoolAlloc : Allocation :=
  { allocId := 1
    bytes := [.init 1]
    alignLog2 := 0
    mutability := .shared
    live := true }

@[expose] noncomputable def cloneBoolCm : CallerMemory := ⟨[cloneBoolAlloc]⟩

private theorem cloneBoolCm_valid : validCallerMemory cloneBoolCm = true := rfl

private theorem cloneBool_ref_valid :
    refsValidInMem (entryMemoryWithCaller cloneBoolCm) (.ref .shared .bool)
      (.ptr ⟨some 1, 0, .isize⟩) = true := rfl

private theorem cloneBool_load :
    loadIndirectV2 (entryMemoryWithCaller cloneBoolCm) .bool ⟨1, 0⟩ =
      .ok (some (.bool true)) := rfl

/-- Canary 10: `Clone::clone` across shared-reference scalar `&bool` (matching
`CoreCallOp.scalarClone`), `Option<u64>`, and `(u32, u64)` pair. -/
theorem canary_clone_helpers :
    PureStdlibResultV2 (cloneScalarRefBody .bool)
      { args := [.ptr ⟨some 1, 0, .isize⟩], callerMem := cloneBoolCm }
      (.bool true) ∧
    execCoreContractOpInfallible (entryMemoryWithCaller cloneBoolCm)
      (.scalarClone .bool)
      [(.ref .shared .bool, .ptr ⟨some 1, 0, .isize⟩)] .bool =
      .ok (.bool true, entryMemoryWithCaller cloneBoolCm) ∧
    PureStdlibResultV2 (cloneOptionBody (.int .i64 false))
      { args := [.optionVal (some (.scalar (mkUint .i64 42)))],
        callerMem := emptyCm }
      (.optionVal (some (.scalar (mkUint .i64 42)))) ∧
    PureStdlibResultV2 (cloneOptionBody (.int .i64 false))
      { args := [.optionVal none], callerMem := emptyCm }
      (.optionVal none) ∧
    PureStdlibResultV2 (clonePairBody (.int .i32 false) (.int .i64 false))
      { args := [.tuple [.scalar (mkUint .i32 7), .scalar (mkUint .i64 9)]],
        callerMem := emptyCm }
      (.tuple [.scalar (mkUint .i32 7), .scalar (mkUint .i64 9)]) := by
  have ⟨hRefExec, hCoreExec⟩ :=
    cloneScalarRef_exec cloneBoolCm ⟨some 1, 0, .isize⟩ rfl cloneBoolCm_valid rfl
      cloneBool_ref_valid rfl cloneBool_load rfl
  exact ⟨hRefExec, hCoreExec,
    cloneOption_exec_uint .i64 emptyCm (some (.scalar (mkUint .i64 42)))
      emptyCm_valid (checkValV2_mkUint .i64 42),
    cloneOption_exec_uint .i64 emptyCm none emptyCm_valid rfl,
    clonePair_exec_uint .i32 .i64 emptyCm (mkUint .i32 7) (mkUint .i64 9)
      emptyCm_valid (checkValV2_mkUint .i32 7) (checkValV2_mkUint .i64 9)⟩

/-- Canary 10b (Negative soundness): falsified postconditions for `Clone`
(`bool` clone flipping `true` to `false`, and `(u32, u64)` clone returning
first component `9` instead of `7`) are provably refutable. -/
theorem canary_clone_negative :
    (¬ PureStdlibResultV2 (cloneScalarRefBody .bool)
        { args := [.ptr ⟨some 1, 0, .isize⟩], callerMem := cloneBoolCm }
        (.bool false)) ∧
    (¬ PureStdlibResultV2 (clonePairBody (.int .i32 false) (.int .i64 false))
        { args := [.tuple [.scalar (mkUint .i32 7), .scalar (mkUint .i64 9)]],
          callerMem := emptyCm }
        (.tuple [.scalar (mkUint .i32 9), .scalar (mkUint .i64 9)])) := by
  refine ⟨?_, ?_⟩
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_clone_helpers.1 hBad
    cases hEq
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_clone_helpers.2.2.2.2 hBad
    injection hEq with hList
    injection hList with hHead _
    injection hHead with hSv
    have hVal : uintVal (mkUint .i32 7) = uintVal (mkUint .i32 9) :=
      congrArg uintVal hSv
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)] at hVal
    cases hVal

/-- Operational canaries for `Anneal.Stdlib.Array`: repeat `[7u8; 3]`,
pair constructor `[7u8, 9]`, fixed constant index `1` of `[7u8, 9]`, and
structural equality / inequality on `[u8; 2]`. -/
theorem canary_array_helpers :
    (PureStdlibResultV2 (arrayRepeatU8Body 3 7) { args := [], callerMem := emptyCm }
      (.array [.scalar (mkUint .i8 7), .scalar (mkUint .i8 7),
        .scalar (mkUint .i8 7)])) ∧
    (PureStdlibResultV2 arrayFromPairU8Body
      { args := [.scalar (mkUint .i8 7), .scalar (mkUint .i8 9)],
        callerMem := emptyCm }
      (.array [.scalar (mkUint .i8 7), .scalar (mkUint .i8 9)])) ∧
    (PureStdlibResultV2 (arrayConstIndexU8Body 2 1)
      { args := [.array [.scalar (mkUint .i8 7), .scalar (mkUint .i8 9)]],
        callerMem := emptyCm }
      (.scalar (mkUint .i8 9))) ∧
    (PureStdlibResultV2 arrayEqPairU8Body
      { args := [
          .array [.scalar (mkUint .i8 7), .scalar (mkUint .i8 9)],
          .array [.scalar (mkUint .i8 7), .scalar (mkUint .i8 9)]
        ],
        callerMem := emptyCm }
      (.bool true)) ∧
    (PureStdlibResultV2 arrayEqPairU8Body
      { args := [
          .array [.scalar (mkUint .i8 7), .scalar (mkUint .i8 9)],
          .array [.scalar (mkUint .i8 7), .scalar (mkUint .i8 8)]
        ],
        callerMem := emptyCm }
      (.bool false)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact arrayRepeatU8_exec emptyCm 3 7 emptyCm_valid
  · exact arrayFromPairU8_exec emptyCm (mkUint .i8 7) (mkUint .i8 9)
      emptyCm_valid (checkValV2_mkUint .i8 7) (checkValV2_mkUint .i8 9)
  · have hUnif : checkValUniformV2 (fun v => checkValV2 v (.int .i8 false))
        [.scalar (mkUint .i8 7), .scalar (mkUint .i8 9)] = true := by
      have h7 := checkValV2_mkUint .i8 7
      have h9 := checkValV2_mkUint .i8 9
      simp only [checkValUniformV2, h7, h9, Bool.true_and]
    exact arrayConstIndexU8_exec emptyCm 2 1
      [.scalar (mkUint .i8 7), .scalar (mkUint .i8 9)]
      (.scalar (mkUint .i8 9)) emptyCm_valid rfl hUnif (by decide) rfl
  · exact arrayEqPairU8_exec emptyCm 7 9 7 9 emptyCm_valid
  · exact arrayEqPairU8_exec emptyCm 7 9 7 8 emptyCm_valid

/-- Negative soundness canary for `Anneal.Stdlib.Array`: unequal `[u8; 2]`
inputs cannot return `true`, and `arrayRepeatU8Body` cannot return `[7, 8, 7]`.
-/
theorem canary_array_negative :
    (¬ PureStdlibResultV2 arrayEqPairU8Body
      { args := [
          .array [.scalar (mkUint .i8 7), .scalar (mkUint .i8 9)],
          .array [.scalar (mkUint .i8 7), .scalar (mkUint .i8 8)]
        ],
        callerMem := emptyCm }
      (.bool true)) ∧
    (¬ PureStdlibResultV2 (arrayRepeatU8Body 3 7) { args := [], callerMem := emptyCm }
      (.array [.scalar (mkUint .i8 7), .scalar (mkUint .i8 8),
        .scalar (mkUint .i8 7)])) := by
  refine ⟨?_, ?_⟩
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_array_helpers.2.2.2.2 hBad
    cases hEq
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_array_helpers.1 hBad
    injection hEq with hList
    injection hList with _ hTail
    injection hTail with hSecond _
    injection hSecond with hSv
    have hVal : uintVal (mkUint .i8 7) = uintVal (mkUint .i8 8) :=
      congrArg uintVal hSv
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)] at hVal
    cases hVal

@[expose] noncomputable def ptr4Cm : CallerMemory :=
  ⟨[{ allocId := 1
      alignLog2 := 2
      mutability := .mut
      bytes := List.replicate 4 (.init 0 none) }]⟩

theorem ptr4Cm_valid : validCallerMemory ptr4Cm = true := by
  unfold ptr4Cm validCallerMemory allocIdsValid isizeMaxBytes
  decide

/-- Canary 18: `Ptr` specs & MIR models (`cast_thin`, `slice_as_ptr`,
`slice_len`, `without_provenance`, `null`, provenance `is_null`, and in-bounds
provenance `offset`) plus negative soundness witnesses (`*const -> *mut`
escalation and provenance-free nonzero `offset`). -/
theorem canary_ptr_helpers :
    PureStdlibResultV2
      (ptrCastThinBody .mut .shared (.int .i32 false) (.int .i8 false))
      { args := [.ptr ⟨some 1, 0, .isize⟩], callerMem := emptyCm }
      (.ptr ⟨some 1, 0, .isize⟩) ∧
    PureStdlibResultV2
      (ptrSliceAsPtrBody .shared .shared (.int .i8 false) (.int .i8 false))
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3], callerMem := emptyCm }
      (.ptr ⟨some 1, 0, .isize⟩) ∧
    PureStdlibResultV2
      (ptrSliceLenBody .shared (.int .i8 false))
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3], callerMem := emptyCm }
      (.scalar (mkUint .isize 3)) ∧
    PureStdlibResultV2
      (ptrWithoutProvenanceBody .shared (.int .i32 false))
      { args := [.scalar (mkUint .isize 4096)], callerMem := emptyCm }
      (.ptr (specPtrWithoutProvenance 4096)) ∧
    PureStdlibResultV2
      (ptrNullBody .shared (.int .i8 false))
      { args := [], callerMem := emptyCm }
      (.ptr (specPtrWithoutProvenance 0)) ∧
    PureStdlibResultV2
      (ptrOffsetBody .mut (.int .i32 false))
      { args := [.ptr ⟨some 1, 0, .isize⟩,
          .scalar ⟨.isize, true, BitVec.ofNat 128 1⟩],
        callerMem := ptr4Cm }
      (.ptr (specPtrAdd 4 ⟨some 1, 0, .isize⟩ 1)) ∧
    specPtrIsNull ⟨some 1, 0, .isize⟩ = false ∧
    execCoreCallOp (entryMemoryWithCaller ptr4Cm)
        (.ptrIsNull .mut (.int .i32 false))
        [(.rawPtr .mut (.int .i32 false), .ptr ⟨some 1, 0, .isize⟩)] .bool =
      .ok (.bool (specPtrIsNull ⟨some 1, 0, .isize⟩)) ∧
    (¬ PureStdlibResultV2
        (ptrCastThinBody .shared .mut (.int .i8 false) (.int .i8 false))
        { args := [.ptr ⟨none, 0, .isize⟩], callerMem := emptyCm }
        (.ptr ⟨none, 0, .isize⟩)) ∧
    (¬ PureStdlibResultV2
        (ptrOffsetBody .shared (.int .i32 false))
        { args := [.ptr ⟨none, 0, .isize⟩,
            .scalar ⟨.isize, true, BitVec.ofNat 128 1⟩],
          callerMem := emptyCm }
        (.ptr ⟨none, 4, .isize⟩)) := by
  have hWp := ptrWithoutProvenance_exec emptyCm .shared (.int .i32 false)
    (mkUint .isize 4096) emptyCm_valid rfl rfl (checkValV2_mkUint .isize 4096)
  have hMod4096 : uintVal (mkUint .isize 4096) = 4096 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by
      change 4096 < Nat.pow 2 64; exact Nat.le_of_ble_eq_true rfl)]
  rw [hMod4096] at hWp
  have hChk1 : checkValV2
      (.scalar (⟨.isize, true, BitVec.ofNat 128 1⟩ : ScalarVal))
      (.int .isize true) = true := checkValV2_isize_one
  have hDec1 : decodeScalar ⟨.isize, true, BitVec.ofNat 128 1⟩ = .ofNat 1 := by
    unfold decodeScalar signExtendBits bvSignExtend bvToInt bvOfInt bvExtractLsb
      bvExtractLsb'
    dsimp only
    have hMod1 : (truncateBits .isize (BitVec.ofNat 128 1)).toNat = 1 := by
      rw [truncateBits_ofNat_toNat, Anneal.InitLemmas.nat_mod_eq_of_lt (by
        change 1 < Nat.pow 2 64; exact Nat.le_of_ble_eq_true rfl)]
    rw [hMod1]
    decide
  have hAdd4 : ptrAddInMem (entryMemoryWithCaller ptr4Cm) 4
      ⟨some 1, 0, .isize⟩ 1 = .ok (specPtrAdd 4 ⟨some 1, 0, .isize⟩ 1) := by
    refine ptrAddInMem_inBounds_ok (entryMemoryWithCaller ptr4Cm) 0 .isize
      (by change 1 * 4 < Nat.pow 2 63; exact Nat.le_of_ble_eq_true rfl) rfl rfl
      (by decide)
  have hNullProv : execCoreCallOp (entryMemoryWithCaller ptr4Cm)
        (.ptrIsNull .mut (.int .i32 false))
        [(.rawPtr .mut (.int .i32 false), .ptr ⟨some 1, 0, .isize⟩)] .bool =
      .ok (.bool (specPtrIsNull ⟨some 1, 0, .isize⟩)) :=
    coreCall_ptrIsNull_inBounds (entryMemoryWithCaller ptr4Cm) .mut .mut
      (.int .i32 false) (.int .i32 false) 1 0 .isize
      { allocId := 1, live := true, alignLog2 := 2, mutability := .mut,
        bytes := List.replicate 4 (.init 0 none) }
      rfl rfl rfl rfl rfl rfl (by decide)
  exact ⟨ptrCastThin_exec emptyCm .mut .shared (.int .i32 false)
      (.int .i8 false) ⟨some 1, 0, .isize⟩ emptyCm_valid rfl rfl rfl rfl rfl rfl,
    ptrSliceAsPtr_exec emptyCm .shared .shared (.int .i8 false)
      (.int .i8 false) ⟨some 1, 0, .isize⟩ 3 emptyCm_valid rfl rfl rfl rfl rfl,
    ptrSliceLen_exec emptyCm .shared (.int .i8 false) ⟨some 1, 0, .isize⟩ 3
      emptyCm_valid rfl rfl,
    hWp,
    ptrNull_exec emptyCm .shared (.int .i8 false) emptyCm_valid rfl rfl,
    ptrOffset_nonneg_exec ptr4Cm .mut (.int .i32 false) ⟨some 1, 0, .isize⟩
      (specPtrAdd 4 ⟨some 1, 0, .isize⟩ 1)
      ⟨.isize, true, BitVec.ofNat 128 1⟩ ⟨4, 2⟩ 1 ptr4Cm_valid rfl rfl rfl
      rfl hChk1 hDec1 hAdd4,
    rfl,
    hNullProv,
    ptrCastThin_constToMut_no_ret emptyCm (.int .i8 false) (.int .i8 false)
      ⟨none, 0, .isize⟩ (.ptr ⟨none, 0, .isize⟩) emptyCm_valid rfl rfl rfl,
    ptrOffset_nonzero_noProv_no_ret emptyCm .shared (.int .i32 false) 0 .isize
      ⟨.isize, true, BitVec.ofNat 128 1⟩ ⟨4, 2⟩ 1 (.ptr ⟨none, 4, .isize⟩)
      emptyCm_valid rfl rfl rfl (by decide) (by decide) rfl hChk1 hDec1⟩

/-- Canary 18: `NonZero` positive and boundary witnesses covering unsigned
`u32`/`usize` and signed `i8` (`new`, `new_unchecked`, `get`, round-trip,
`Option<NonZero>::unwrap` on `Some` and abort on `None`, `MIN`/`MAX`
constants, `is_power_of_two`, and `zerocopy`-style `NonZero<usize>` alignment
divisor safety). -/
theorem canary_nonzero_helpers :
    PureStdlibResultV2 (nonZeroNewCallBody .i32 false)
      { args := [.scalar (mkUint .i32 0)], callerMem := emptyCm }
      (.adtVal 0 (.tuple [])) ∧
    PureStdlibResultV2 (nonZeroNewCallBody .i32 false)
      { args := [.scalar (mkUint .i32 7)], callerMem := emptyCm }
      (.adtVal 1 (.tuple [.scalar (mkUint .i32 7)])) ∧
    PureStdlibResultV2 (nonZeroNewCallBody .i8 true)
      { args := [.scalar (mkSint .i8 0)], callerMem := emptyCm }
      (.adtVal 0 (.tuple [])) ∧
    PureStdlibResultV2 (nonZeroNewCallBody .i8 true)
      { args := [.scalar (mkSint .i8 251)], callerMem := emptyCm }
      (.adtVal 1 (.tuple [.scalar (mkSint .i8 251)])) ∧
    PureStdlibResultV2 (nonZeroNewUncheckedCallBody .i32 false)
      { args := [.scalar (mkUint .i32 7)], callerMem := emptyCm }
      (.scalar (mkUint .i32 7)) ∧
    PureStdlibResultV2 (nonZeroGetCallBody .i32 false)
      { args := [.scalar (mkUint .i32 7)], callerMem := emptyCm }
      (.scalar (mkUint .i32 7)) ∧
    PureStdlibResultV2 (nonZeroRoundtripCallBody .i32 false)
      { args := [.scalar (mkUint .i32 7)], callerMem := emptyCm }
      (.scalar (mkUint .i32 7)) ∧
    PureStdlibResultV2 (nonZeroRoundtripCallBody .i8 true)
      { args := [.scalar (mkSint .i8 255)], callerMem := emptyCm }
      (.scalar (mkSint .i8 255)) ∧
    PureStdlibResultV2 (optionNonZeroUnwrapCallBody .i32 false)
      { args := [.adtVal 1 (.tuple [.scalar (mkUint .i32 7)])],
        callerMem := emptyCm }
      (.scalar (mkUint .i32 7)) ∧
    PureStdlibAbortV2 (optionNonZeroUnwrapCallBody .i32 false)
      { args := [.adtVal 0 (.tuple [])], callerMem := emptyCm } ∧
    PureStdlibResultV2 (nonZeroUintMinBody .i32)
      { args := [], callerMem := emptyCm }
      (.scalar (nonZeroUintMinScalar .i32)) ∧
    PureStdlibResultV2 (nonZeroUintMaxBody .i32)
      { args := [], callerMem := emptyCm }
      (.scalar (nonZeroUintMaxScalar .i32)) ∧
    PureStdlibResultV2 (nonZeroIsPowerOfTwoCallBody .i32)
      { args := [.scalar (mkUint .i32 1)], callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 (nonZeroIsPowerOfTwoCallBody .i32)
      { args := [.scalar (mkUint .i32 8)], callerMem := emptyCm }
      (.bool true) ∧
    PureStdlibResultV2 (nonZeroIsPowerOfTwoCallBody .i32)
      { args := [.scalar (mkUint .i32 6)], callerMem := emptyCm }
      (.bool false) ∧
    PureStdlibResultV2 divRemByNonZeroUsizeBody
      { args := [.scalar (mkUint .isize 100), .scalar (mkUint .isize 8)],
        callerMem := emptyCm }
      (.tuple [.scalar (mkUint .isize 12), .scalar (mkUint .isize 4)]) ∧
    PureStdlibResultV2 checkedDivUsizeViaNonZeroBody
      { args := [.scalar (mkUint .isize 100), .scalar (mkUint .isize 8)],
        callerMem := emptyCm }
      (.optionVal (some (.scalar (mkUint .isize 12)))) ∧
    PureStdlibResultV2 checkedDivUsizeViaNonZeroBody
      { args := [.scalar (mkUint .isize 100), .scalar (mkUint .isize 0)],
        callerMem := emptyCm }
      (.optionVal none) := by
  have h0_32 : (mkUint .i32 0).bits.toNat = 0 := by
    unfold mkUint; dsimp only
    rw [truncateBits_ofNat_toNat .i32 0, Anneal.InitLemmas.nat_zero_mod]
  have h0_i8 : (mkSint .i8 0).bits.toNat = 0 := by
    unfold mkSint; dsimp only
    rw [truncateBits_ofNat_toNat .i8 0, Anneal.InitLemmas.nat_zero_mod]
  have h0_sz : (mkUint .isize 0).bits.toNat = 0 := by
    unfold mkUint; dsimp only
    rw [truncateBits_ofNat_toNat .isize 0, Anneal.InitLemmas.nat_zero_mod]
  have hNz7 : checkValV2 (.scalar (mkUint .i32 7)) (.nonZero .i32 false) =
      true :=
    checkValV2_mkUint_nonZero (by decide) (by decide)
  have hNzNeg5 : checkValV2 (.scalar (mkSint .i8 251)) (.nonZero .i8 true) =
      true :=
    checkValV2_mkSint_nonZero (by decide) (by decide)
  have hNzNeg1 : checkValV2 (.scalar (mkSint .i8 255)) (.nonZero .i8 true) =
      true :=
    checkValV2_mkSint_nonZero (by decide) (by decide)
  have hNz6 : checkValV2 (.scalar (mkUint .i32 6)) (.nonZero .i32 false) =
      true :=
    checkValV2_mkUint_nonZero (by decide) (by decide)
  have hNz8 : checkValV2 (.scalar (mkUint .isize 8)) (.nonZero .isize false) =
      true :=
    checkValV2_mkUint_nonZero (by decide) (by decide)
  have hPow6 := nonZeroIsPowerOfTwoCall_exec .i32 emptyCm (mkUint .i32 6)
    emptyCm_valid hNz6
  have hSpec6 : specNonZeroIsPowerOfTwo .i32 (uintVal (mkUint .i32 6)) =
      false := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
    unfold specNonZeroIsPowerOfTwo
    rw [Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
    change Nat.beq (countOnesFrom 6 (31 + 1)) 1 = false
    rw [countOnesFrom_succ_eq]
    change Nat.beq (0 + countOnesFrom 3 (30 + 1)) 1 = false
    rw [countOnesFrom_succ_eq]
    change Nat.beq (0 + (1 + countOnesFrom 1 (29 + 1))) 1 = false
    rw [countOnesFrom_one 29]
    rfl
  rw [hSpec6] at hPow6
  have h100 : uintVal (mkUint .isize 100) = 100 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have h8 : uintVal (mkUint .isize 8) = 8 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hDivRem := (divRemByNonZeroUsize_exec emptyCm (mkUint .isize 100)
    (mkUint .isize 8) emptyCm_valid (checkValV2_mkUint .isize 100) hNz8).1
  rw [h100, h8] at hDivRem
  have hChkDivOk := checkedDivUsizeViaNonZero_exec_nonzero emptyCm
    (mkUint .isize 100) (mkUint .isize 8) emptyCm_valid
    (checkValV2_mkUint .isize 100) (checkValV2_mkUint .isize 8)
    (checkValV2_nonZero_iff.mp hNz8).2
  rw [h100, h8] at hChkDivOk
  exact ⟨nonZeroNewCall_exec_zero .i32 false emptyCm (mkUint .i32 0)
      emptyCm_valid (checkValV2_mkUint .i32 0) h0_32,
    nonZeroNewCall_exec_nonzero .i32 false emptyCm (mkUint .i32 7)
      emptyCm_valid (checkValV2_mkUint .i32 7)
      (checkValV2_nonZero_iff.mp hNz7).2,
    nonZeroNewCall_exec_zero .i8 true emptyCm (mkSint .i8 0)
      emptyCm_valid (checkValV2_mkSint .i8 0) h0_i8,
    nonZeroNewCall_exec_nonzero .i8 true emptyCm (mkSint .i8 251)
      emptyCm_valid (checkValV2_mkSint .i8 251)
      (checkValV2_nonZero_iff.mp hNzNeg5).2,
    nonZeroNewUncheckedCall_exec .i32 false emptyCm (mkUint .i32 7)
      emptyCm_valid (checkValV2_mkUint .i32 7)
      (checkValV2_nonZero_iff.mp hNz7).2,
    nonZeroGetCall_exec .i32 false emptyCm (mkUint .i32 7) emptyCm_valid hNz7,
    nonZeroRoundtripCall_exec .i32 false emptyCm (mkUint .i32 7)
      emptyCm_valid (checkValV2_mkUint .i32 7)
      (checkValV2_nonZero_iff.mp hNz7).2,
    nonZeroRoundtripCall_exec .i8 true emptyCm (mkSint .i8 255)
      emptyCm_valid (checkValV2_mkSint .i8 255)
      (checkValV2_nonZero_iff.mp hNzNeg1).2,
    optionNonZeroUnwrapCall_exec_some .i32 false emptyCm (mkUint .i32 7)
      emptyCm_valid hNz7,
    optionNonZeroUnwrapCall_aborts_none .i32 false emptyCm emptyCm_valid,
    nonZeroUintMin_exec .i32 emptyCm emptyCm_valid,
    nonZeroUintMax_exec .i32 emptyCm emptyCm_valid,
    nonZeroIsPowerOfTwoCall_exec_two_pow .i32 emptyCm (j := 0)
      emptyCm_valid (by decide),
    nonZeroIsPowerOfTwoCall_exec_two_pow .i32 emptyCm (j := 3)
      emptyCm_valid (by decide),
    hPow6,
    hDivRem,
    hChkDivOk,
    checkedDivUsizeViaNonZero_exec_zero emptyCm (mkUint .isize 100)
      (mkUint .isize 0) emptyCm_valid (checkValV2_mkUint .isize 100)
      (checkValV2_mkUint .isize 0) h0_sz⟩

/-- Canary 19 (Negative soundness): falsified `NonZero` postconditions (`new(0)`
yielding `Some`, `new(7)` yielding `None`, `is_power_of_two(6)` yielding `true`,
`checked_div(100, 0)` yielding `Some`) plus operational UB witnesses for
`new_unchecked(0)`, out-of-range `u8` scalar in `NonZero::new`, and zero in
`NonZero::get`. -/
theorem canary_nonzero_negative :
    (¬ PureStdlibResultV2 (nonZeroNewCallBody .i32 false)
        { args := [.scalar (mkUint .i32 0)], callerMem := emptyCm }
        (.adtVal 1 (.tuple [.scalar (mkUint .i32 0)]))) ∧
    (¬ PureStdlibResultV2 (nonZeroNewCallBody .i32 false)
        { args := [.scalar (mkUint .i32 7)], callerMem := emptyCm }
        (.adtVal 0 (.tuple []))) ∧
    ReachesResultV2 (stdlibProg (nonZeroNewUncheckedCallBody .i32 false))
      { args := [.scalar (mkUint .i32 0)], callerMem := emptyCm }
      (.fault .undefined) ∧
    (¬ WellFormedV2 (stdlibProg (nonZeroNewUncheckedCallBody .i32 false))
        { args := [.scalar (mkUint .i32 0)], callerMem := emptyCm }) ∧
    (¬ WellFormedV2 (stdlibProg (nonZeroNewUncheckedCallBody .i8 true))
        { args := [.scalar (mkSint .i8 0)], callerMem := emptyCm }) ∧
    execCoreContractOpInfallible (entryMemoryWithCaller emptyCm)
      (.nonZeroNew .i8 false)
      [(.int .i8 false, .scalar ⟨.i8, false, BitVec.ofNat 128 256⟩)]
      (optionNonZeroTy .i8 false) = .error .undefined ∧
    execCoreContractOpInfallible (entryMemoryWithCaller emptyCm)
      (.nonZeroGet .i32 false)
      [(.nonZero .i32 false, .scalar ⟨.i32, false, BitVec.ofNat 128 0⟩)]
      (.int .i32 false) = .error .undefined ∧
    (¬ PureStdlibResultV2 (nonZeroIsPowerOfTwoCallBody .i32)
        { args := [.scalar (mkUint .i32 6)], callerMem := emptyCm }
        (.bool true)) ∧
    (¬ PureStdlibResultV2 checkedDivUsizeViaNonZeroBody
        { args := [.scalar (mkUint .isize 100), .scalar (mkUint .isize 0)],
          callerMem := emptyCm }
        (.optionVal (some (.scalar (mkUint .isize 0))))) := by
  have h0_32 : (mkUint .i32 0).bits.toNat = 0 := by
    unfold mkUint; dsimp only
    rw [truncateBits_ofNat_toNat .i32 0, Anneal.InitLemmas.nat_zero_mod]
  have h0_i8 : (mkSint .i8 0).bits.toNat = 0 := by
    unfold mkSint; dsimp only
    rw [truncateBits_ofNat_toNat .i8 0, Anneal.InitLemmas.nat_zero_mod]
  have hUbU32 := nonZeroNewUncheckedCall_zero_ub .i32 false emptyCm
    (mkUint .i32 0) emptyCm_valid (checkValV2_mkUint .i32 0) h0_32
  have hUbI8 := nonZeroNewUncheckedCall_zero_ub .i8 true emptyCm
    (mkSint .i8 0) emptyCm_valid (checkValV2_mkSint .i8 0) h0_i8
  have hOorBad : checkVal (.scalar ⟨.i8, false, BitVec.ofNat 128 256⟩)
      (.int .i8 false) = false := by
    cases h : checkVal (.scalar ⟨.i8, false, BitVec.ofNat 128 256⟩)
        (.int .i8 false) with
    | false => rfl
    | true =>
      let ⟨_, _, hWf⟩ := checkVal_uint_elim h
      unfold ScalarVal.wf at hWf
      have hTr : truncateBits .i8 (BitVec.ofNat 128 256) =
          BitVec.ofNat 128 256 := eq_of_beq hWf
      have hNat := congrArg BitVec.toNat hTr
      rw [truncateBits_ofNat_toNat .i8 256,
        Anneal.InitLemmas.bv_toNat_ofNat_of_lt (by decide)] at hNat
      change Nat.mod 256 256 = 256 at hNat
      rw [Anneal.InitLemmas.nat_mod_self 256] at hNat
      cases hNat
  refine ⟨?_, ?_, hUbU32.1, hUbU32.2, hUbI8.2,
    coreCall_nonZeroNew_ub_of_invalid_scalar (l := optionNonZeroLayout .i8 false)
      (optionNonZeroTy_shape .i8 false) rfl hOorBad,
    coreCall_nonZeroGet_invalid_ub (checkValV2_nonZero_zero_false .i32 false),
    ?_, ?_⟩
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_nonzero_helpers.1 hBad
    cases hEq
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_nonzero_helpers.2.1 hBad
    cases hEq
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      canary_nonzero_helpers.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hBad
    cases hEq
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      canary_nonzero_helpers.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hBad
    cases hEq

/-- Canary 18: positive, boundary, `CoreContracts` trap, and static-admission
witnesses for `Anneal.Stdlib.NumAlign` (`is_multiple_of`, `div_ceil`,
`next_multiple_of`, `overflowing_{add, sub, mul}`, and the `zerocopy`-style
`alignPaddingInfoBody` model). -/
theorem canary_num_align_helpers :
    PureStdlibResultV2 (uintIsMultipleOfBody .isize)
      { args := [.scalar (mkUint .isize 0), .scalar (mkUint .isize 0)],
        callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 (uintIsMultipleOfBody .isize)
      { args := [.scalar (mkUint .isize 5), .scalar (mkUint .isize 0)],
        callerMem := emptyCm } (.bool false) ∧
    PureStdlibResultV2 (uintIsMultipleOfBody .isize)
      { args := [.scalar (mkUint .isize 24), .scalar (mkUint .isize 8)],
        callerMem := emptyCm } (.bool true) ∧
    PureStdlibResultV2 (uintIsMultipleOfBody .isize)
      { args := [.scalar (mkUint .isize 23), .scalar (mkUint .isize 8)],
        callerMem := emptyCm } (.bool false) ∧
    PureStdlibResultV2 (uintDivCeilBody .isize)
      { args := [.scalar (mkUint .isize 0), .scalar (mkUint .isize 8)],
        callerMem := emptyCm } (.scalar (mkUint .isize 0)) ∧
    PureStdlibResultV2 (uintDivCeilBody .isize)
      { args := [.scalar (mkUint .isize 13), .scalar (mkUint .isize 4)],
        callerMem := emptyCm } (.scalar (mkUint .isize 4)) ∧
    PureStdlibResultV2 (uintDivCeilBody .isize)
      { args := [.scalar (mkUint .isize 16), .scalar (mkUint .isize 4)],
        callerMem := emptyCm } (.scalar (mkUint .isize 4)) ∧
    PureStdlibResultV2 (uintNextMultipleOfBody .isize)
      { args := [.scalar (mkUint .isize 0), .scalar (mkUint .isize 8)],
        callerMem := emptyCm } (.scalar (mkUint .isize 0)) ∧
    PureStdlibResultV2 (uintNextMultipleOfBody .isize)
      { args := [.scalar (mkUint .isize 23), .scalar (mkUint .isize 8)],
        callerMem := emptyCm } (.scalar (mkUint .isize 24)) ∧
    PureStdlibResultV2 (uintNextMultipleOfBody .isize)
      { args := [.scalar (mkUint .isize 24), .scalar (mkUint .isize 8)],
        callerMem := emptyCm } (.scalar (mkUint .isize 24)) ∧
    PureStdlibResultV2 (uintOverflowingAddBody .i32)
      { args := [.scalar (mkUint .i32 (uintMax .i32)),
                 .scalar (mkUint .i32 1)],
        callerMem := emptyCm } (overflowingPairVal .i32 (0, true)) ∧
    PureStdlibResultV2 (uintOverflowingAddBody .i64)
      { args := [.scalar (mkUint .i64 10), .scalar (mkUint .i64 5)],
        callerMem := emptyCm } (overflowingPairVal .i64 (15, false)) ∧
    PureStdlibResultV2 (uintOverflowingSubBody .i32)
      { args := [.scalar (mkUint .i32 0), .scalar (mkUint .i32 1)],
        callerMem := emptyCm }
      (overflowingPairVal .i32 (uintMax .i32, true)) ∧
    PureStdlibResultV2 (uintOverflowingSubBody .isize)
      { args := [.scalar (mkUint .isize 24), .scalar (mkUint .isize 23)],
        callerMem := emptyCm } (overflowingPairVal .isize (1, false)) ∧
    PureStdlibResultV2 (uintOverflowingMulBody .i128)
      { args := [.scalar (mkUint .i128 (Nat.pow 2 64)),
                 .scalar (mkUint .i128 (Nat.pow 2 64))],
        callerMem := emptyCm } (overflowingPairVal .i128 (0, true)) ∧
    PureStdlibResultV2 (uintOverflowingMulBody .i64)
      { args := [.scalar (mkUint .i64 6), .scalar (mkUint .i64 7)],
        callerMem := emptyCm } (overflowingPairVal .i64 (42, false)) ∧
    PureStdlibResultV2 alignPaddingInfoBody
      { args := [.scalar (mkUint .isize 23), .scalar (mkUint .isize 8)],
        callerMem := emptyCm }
      (.tuple [.scalar (mkUint .isize 24), .scalar (mkUint .isize 1),
               .scalar (mkUint .isize 3), .bool false]) ∧
    PureStdlibResultV2 alignPaddingInfoBody
      { args := [.scalar (mkUint .isize 24), .scalar (mkUint .isize 8)],
        callerMem := emptyCm }
      (.tuple [.scalar (mkUint .isize 24), .scalar (mkUint .isize 0),
               .scalar (mkUint .isize 3), .bool true]) ∧
    execCoreContractOpOutcome (entryMemoryWithCaller emptyCm)
      (.numNextMultipleOf .i8 false)
      [(.int .i8 false, .scalar (mkUint .i8 23)),
       (.int .i8 false, .scalar (mkUint .i8 8))] (.int .i8 false) =
      .ok (.scalar (mkUint .i8 24)) (entryMemoryWithCaller emptyCm) ∧
    execCoreContractOpOutcome (entryMemoryWithCaller emptyCm)
      (.numOverflowingAdd .i8 false)
      [(.int .i8 false, .scalar (mkUint .i8 255)),
       (.int .i8 false, .scalar (mkUint .i8 1))]
      (.tuple [.int .i8 false, .bool]) =
      .ok (overflowingPairVal .i8 (0, true)) (entryMemoryWithCaller emptyCm) ∧
    execCoreContractOpOutcome (entryMemoryWithCaller emptyCm)
      (.numDivCeil .i8 false)
      [(.int .i8 false, .scalar (mkUint .i8 5)),
       (.int .i8 false, .scalar (mkUint .i8 0))] (.int .i8 false) =
      .fault corePanicTrap ∧
    execCoreContractOpOutcome (entryMemoryWithCaller emptyCm)
      (.numNextMultipleOf .i8 false)
      [(.int .i8 false, .scalar (mkUint .i8 0)),
       (.int .i8 false, .scalar (mkUint .i8 0))] (.int .i8 false) =
      .fault corePanicTrap ∧
    execCoreContractOpOutcome (entryMemoryWithCaller emptyCm)
      (.numNextMultipleOf .i8 false)
      [(.int .i8 false, .scalar (mkUint .i8 255)),
       (.int .i8 false, .scalar (mkUint .i8 2))] (.int .i8 false) =
      .fault corePanicTrap ∧
    execCoreContractOpInfallible (entryMemoryWithCaller emptyCm)
      (.numDivCeil .i32 true)
      [(.int .i32 true, .scalar (mkUint .i32 5)),
       (.int .i32 true, .scalar (mkUint .i32 2))] (.int .i32 true) =
      .error .unsupported ∧
    BodyStaticAdmittedV2 (stdlibProg (uintIsMultipleOfBody .isize))
      (uintIsMultipleOfBody .isize) = true ∧
    BodyStaticAdmittedV2 (stdlibProg (uintDivCeilBody .isize))
      (uintDivCeilBody .isize) = true ∧
    BodyStaticAdmittedV2 (stdlibProg (uintNextMultipleOfBody .isize))
      (uintNextMultipleOfBody .isize) = true ∧
    BodyStaticAdmittedV2 (stdlibProg (uintOverflowingAddBody .i32))
      (uintOverflowingAddBody .i32) = true ∧
    BodyStaticAdmittedV2 (stdlibProg (uintOverflowingSubBody .isize))
      (uintOverflowingSubBody .isize) = true ∧
    BodyStaticAdmittedV2 (stdlibProg (uintOverflowingMulBody .i128))
      (uintOverflowingMulBody .i128) = true ∧
    BodyStaticAdmittedV2 (stdlibProg alignPaddingInfoBody)
      alignPaddingInfoBody = true := by
  have hU0 : uintVal (mkUint .isize 0) = 0 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_zero_mod]
  have hU4 : uintVal (mkUint .isize 4) = 4 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU5 : uintVal (mkUint .isize 5) = 5 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU8 : uintVal (mkUint .isize 8) = 8 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU13 : uintVal (mkUint .isize 13) = 13 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU16 : uintVal (mkUint .isize 16) = 16 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU23 : uintVal (mkUint .isize 23) = 23 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU24 : uintVal (mkUint .isize 24) = 24 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hPos4 : 0 < uintVal (mkUint .isize 4) := by rw [hU4]; decide
  have hPos8 : 0 < uintVal (mkUint .isize 8) := by rw [hU8]; decide
  have hIm00 := usize_isMultipleOf_exec emptyCm (mkUint .isize 0)
    (mkUint .isize 0) emptyCm_valid
    (checkValV2_mkUint .isize 0) (checkValV2_mkUint .isize 0)
  rw [hU0] at hIm00
  have hIm50 := usize_isMultipleOf_exec emptyCm (mkUint .isize 5)
    (mkUint .isize 0) emptyCm_valid
    (checkValV2_mkUint .isize 5) (checkValV2_mkUint .isize 0)
  rw [hU5, hU0] at hIm50
  have hIm24_8 := usize_isMultipleOf_exec emptyCm (mkUint .isize 24)
    (mkUint .isize 8) emptyCm_valid
    (checkValV2_mkUint .isize 24) (checkValV2_mkUint .isize 8)
  rw [hU24, hU8] at hIm24_8
  have hIm23_8 := usize_isMultipleOf_exec emptyCm (mkUint .isize 23)
    (mkUint .isize 8) emptyCm_valid
    (checkValV2_mkUint .isize 23) (checkValV2_mkUint .isize 8)
  rw [hU23, hU8] at hIm23_8
  have hDiv0_8 := usize_divCeil_exec emptyCm (mkUint .isize 0)
    (mkUint .isize 8) emptyCm_valid
    (checkValV2_mkUint .isize 0) (checkValV2_mkUint .isize 8) hPos8
  rw [hU0, hU8] at hDiv0_8
  have hDiv13_4 := usize_divCeil_exec emptyCm (mkUint .isize 13)
    (mkUint .isize 4) emptyCm_valid
    (checkValV2_mkUint .isize 13) (checkValV2_mkUint .isize 4) hPos4
  rw [hU13, hU4] at hDiv13_4
  have hDiv16_4 := usize_divCeil_exec emptyCm (mkUint .isize 16)
    (mkUint .isize 4) emptyCm_valid
    (checkValV2_mkUint .isize 16) (checkValV2_mkUint .isize 4) hPos4
  rw [hU16, hU4] at hDiv16_4
  have hFit0_8 : specNextMultipleOf (uintVal (mkUint .isize 0))
      (uintVal (mkUint .isize 8)) < uintMod .isize := by
    rw [hU0, hU8]; decide
  have hNm0_8 := usize_nextMultipleOf_exec emptyCm (mkUint .isize 0)
    (mkUint .isize 8) emptyCm_valid
    (checkValV2_mkUint .isize 0) (checkValV2_mkUint .isize 8) hPos8 hFit0_8
  rw [hU0, hU8] at hNm0_8
  have hFit23_8 : specNextMultipleOf (uintVal (mkUint .isize 23))
      (uintVal (mkUint .isize 8)) < uintMod .isize := by
    rw [hU23, hU8]; decide
  have hNm23_8 := usize_nextMultipleOf_exec emptyCm (mkUint .isize 23)
    (mkUint .isize 8) emptyCm_valid
    (checkValV2_mkUint .isize 23) (checkValV2_mkUint .isize 8) hPos8 hFit23_8
  rw [hU23, hU8] at hNm23_8
  have hFit24_8 : specNextMultipleOf (uintVal (mkUint .isize 24))
      (uintVal (mkUint .isize 8)) < uintMod .isize := by
    rw [hU24, hU8]; decide
  have hNm24_8 := usize_nextMultipleOf_exec emptyCm (mkUint .isize 24)
    (mkUint .isize 8) emptyCm_valid
    (checkValV2_mkUint .isize 24) (checkValV2_mkUint .isize 8) hPos8 hFit24_8
  rw [hU24, hU8] at hNm24_8
  have hMax32Lt : uintMax .i32 < uintMod .i32 := by
    unfold uintMax; exact Nat.sub_lt (uintMod_pos .i32) Nat.zero_lt_one
  have hUMax32 : uintVal (mkUint .i32 (uintMax .i32)) = uintMax .i32 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt hMax32Lt]
  have hU32_0 : uintVal (mkUint .i32 0) = 0 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_zero_mod]
  have hU32_1 : uintVal (mkUint .i32 1) = 1 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hOvfAdd32 := u32_overflowingAdd_exec emptyCm
    (mkUint .i32 (uintMax .i32)) (mkUint .i32 1) emptyCm_valid
    (checkValV2_mkUint .i32 (uintMax .i32)) (checkValV2_mkUint .i32 1)
  have hOvfAdd32Spec :
      specOverflowingAdd .i32 (uintVal (mkUint .i32 (uintMax .i32)))
        (uintVal (mkUint .i32 1)) = (0, true) := by
    rw [hUMax32, hU32_1]
    unfold specOverflowingAdd uintMax
    rw [Nat.sub_add_cancel (uintMod_pos .i32), Anneal.InitLemmas.nat_mod_self,
      Anneal.InitLemmas.nat_ble_true (Nat.le_refl _)]
  rw [hOvfAdd32Spec] at hOvfAdd32
  have hU64_10 : uintVal (mkUint .i64 10) = 10 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU64_5 : uintVal (mkUint .i64 5) = 5 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hOvfAdd64 := u64_overflowingAdd_exec emptyCm
    (mkUint .i64 10) (mkUint .i64 5) emptyCm_valid
    (checkValV2_mkUint .i64 10) (checkValV2_mkUint .i64 5)
  have hOvfAdd64Spec :
      specOverflowingAdd .i64 (uintVal (mkUint .i64 10))
        (uintVal (mkUint .i64 5)) = (15, false) := by
    rw [hU64_10, hU64_5, specOverflowingAdd_no_overflow .i64 (by decide)]
  rw [hOvfAdd64Spec] at hOvfAdd64
  have hOvfSub32 := u32_overflowingSub_exec emptyCm
    (mkUint .i32 0) (mkUint .i32 1) emptyCm_valid
    (checkValV2_mkUint .i32 0) (checkValV2_mkUint .i32 1)
  have hOvfSub32Spec :
      specOverflowingSub .i32 (uintVal (mkUint .i32 0))
        (uintVal (mkUint .i32 1)) = (uintMax .i32, true) := by
    rw [hU32_0, hU32_1,
      specOverflowingSub_overflow .i32 (by decide) (by decide)]
    rfl
  rw [hOvfSub32Spec] at hOvfSub32
  have hOvfSubSz := usize_overflowingSub_exec emptyCm
    (mkUint .isize 24) (mkUint .isize 23) emptyCm_valid
    (checkValV2_mkUint .isize 24) (checkValV2_mkUint .isize 23)
  have hOvfSubSzSpec :
      specOverflowingSub .isize (uintVal (mkUint .isize 24))
        (uintVal (mkUint .isize 23)) = (1, false) := by
    rw [hU24, hU23,
      specOverflowingSub_no_overflow .isize (by decide) (by decide)]
  rw [hOvfSubSzSpec] at hOvfSubSz
  have hPow64Lt128 : Nat.pow 2 64 < uintMod .i128 :=
    Anneal.InitLemmas.nat_two_pow_lt_of_lt (by decide : 64 < 128)
  have hU128Pow64 : uintVal (mkUint .i128 (Nat.pow 2 64)) = Nat.pow 2 64 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt hPow64Lt128]
  have hOvfMul128 := u128_overflowingMul_exec emptyCm
    (mkUint .i128 (Nat.pow 2 64)) (mkUint .i128 (Nat.pow 2 64)) emptyCm_valid
    (checkValV2_mkUint .i128 (Nat.pow 2 64))
    (checkValV2_mkUint .i128 (Nat.pow 2 64))
  have hOvfMul128Spec :
      specOverflowingMul .i128 (uintVal (mkUint .i128 (Nat.pow 2 64)))
        (uintVal (mkUint .i128 (Nat.pow 2 64))) = (0, true) := by
    rw [hU128Pow64]
    unfold specOverflowingMul
    have hSq : Nat.pow 2 64 * Nat.pow 2 64 = uintMod .i128 :=
      (Anneal.InitLemmas.nat_pow_add 2 64 64).symm
    rw [hSq, Anneal.InitLemmas.nat_mod_self,
      Anneal.InitLemmas.nat_ble_true (Nat.le_refl _)]
  rw [hOvfMul128Spec] at hOvfMul128
  have hU64_6 : uintVal (mkUint .i64 6) = 6 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU64_7 : uintVal (mkUint .i64 7) = 7 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hOvfMul64 := u64_overflowingMul_exec emptyCm
    (mkUint .i64 6) (mkUint .i64 7) emptyCm_valid
    (checkValV2_mkUint .i64 6) (checkValV2_mkUint .i64 7)
  have hOvfMul64Spec :
      specOverflowingMul .i64 (uintVal (mkUint .i64 6))
        (uintVal (mkUint .i64 7)) = (42, false) := by
    rw [hU64_6, hU64_7, specOverflowingMul_no_overflow .i64 (by decide)]
  rw [hOvfMul64Spec] at hOvfMul64
  have hAlignUn := alignPaddingInfo_exec emptyCm
    (mkUint .isize 23) (mkUint .isize 8) emptyCm_valid
    (checkValV2_mkUint .isize 23) (checkValV2_mkUint .isize 8) hPos8 hFit23_8
  rw [hU23, hU8] at hAlignUn
  have hAlignAl := alignPaddingInfo_exec emptyCm
    (mkUint .isize 24) (mkUint .isize 8) emptyCm_valid
    (checkValV2_mkUint .isize 24) (checkValV2_mkUint .isize 8) hPos8 hFit24_8
  rw [hU24, hU8] at hAlignAl
  have hU8_0 : uintVal (mkUint .i8 0) = 0 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_zero_mod]
  have hU8_1 : uintVal (mkUint .i8 1) = 1 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU8_2 : uintVal (mkUint .i8 2) = 2 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU8_8 : uintVal (mkUint .i8 8) = 8 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU8_23 : uintVal (mkUint .i8 23) = 23 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU8_255 : uintVal (mkUint .i8 255) = 255 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hCoreNm := coreCall_numNextMultipleOf_outcome_eq_spec
    (m := entryMemoryWithCaller emptyCm)
    (checkValV2_mkUint .i8 23) (checkValV2_mkUint .i8 8)
    (by rw [hU8_8]; decide) (by rw [hU8_23, hU8_8]; decide)
  rw [hU8_23, hU8_8] at hCoreNm
  have hCoreOvfAdd := coreCall_numOverflowingAdd_outcome_eq_spec
    (m := entryMemoryWithCaller emptyCm)
    (checkValV2_mkUint .i8 255) (checkValV2_mkUint .i8 1)
  rw [hU8_255, hU8_1] at hCoreOvfAdd
  have hTrapDiv0 := coreCall_numDivCeil_zero_outcome_trap
    (m := entryMemoryWithCaller emptyCm)
    (checkValV2_mkUint .i8 5) (checkValV2_mkUint .i8 0) hU8_0
  have hTrapNm0 := coreCall_numNextMultipleOf_zero_outcome_trap
    (m := entryMemoryWithCaller emptyCm)
    (checkValV2_mkUint .i8 0) (checkValV2_mkUint .i8 0) hU8_0
  have hTrapNmOvf := coreCall_numNextMultipleOf_overflow_outcome_trap
    (m := entryMemoryWithCaller emptyCm)
    (checkValV2_mkUint .i8 255) (checkValV2_mkUint .i8 2)
    (by rw [hU8_2]; decide) (by rw [hU8_255, hU8_2]; decide)
  exact ⟨hIm00, hIm50, hIm24_8, hIm23_8, hDiv0_8, hDiv13_4, hDiv16_4,
    hNm0_8, hNm23_8, hNm24_8, hOvfAdd32, hOvfAdd64, hOvfSub32, hOvfSubSz,
    hOvfMul128, hOvfMul64, hAlignUn, hAlignAl, hCoreNm, hCoreOvfAdd,
    hTrapDiv0, hTrapNm0, hTrapNmOvf, coreCall_numDivCeil_signed_unsupported,
    uintIsMultipleOfBody_admitted .isize, uintDivCeilBody_admitted .isize,
    uintNextMultipleOfBody_admitted .isize,
    uintOverflowingAddBody_admitted .i32,
    uintOverflowingSubBody_admitted .isize,
    uintOverflowingMulBody_admitted .i128, alignPaddingInfoBody_admitted⟩

/-- Canary 19: negative soundness witnesses for `Anneal.Stdlib.NumAlign` —
determinism-backed refutations of falsified postconditions via
`pureStdlibResultV2_ret_unique` plus operational UB witnesses
(`ReachesResultV2 ... (.fault .undefined) ∧ ¬ WellFormedV2 ...`) for zero
divisors and alignment overflow. -/
theorem canary_num_align_negative_soundness :
    ¬ PureStdlibResultV2 (uintIsMultipleOfBody .isize)
      { args := [.scalar (mkUint .isize 23), .scalar (mkUint .isize 8)],
        callerMem := emptyCm } (.bool true) ∧
    ¬ PureStdlibResultV2 (uintDivCeilBody .isize)
      { args := [.scalar (mkUint .isize 13), .scalar (mkUint .isize 4)],
        callerMem := emptyCm } (.scalar (mkUint .isize 3)) ∧
    ¬ PureStdlibResultV2 (uintNextMultipleOfBody .isize)
      { args := [.scalar (mkUint .isize 23), .scalar (mkUint .isize 8)],
        callerMem := emptyCm } (.scalar (mkUint .isize 23)) ∧
    ¬ PureStdlibResultV2 (uintOverflowingAddBody .i32)
      { args := [.scalar (mkUint .i32 (uintMax .i32)),
                 .scalar (mkUint .i32 1)],
        callerMem := emptyCm } (overflowingPairVal .i32 (0, false)) ∧
    ¬ PureStdlibResultV2 (uintOverflowingSubBody .i32)
      { args := [.scalar (mkUint .i32 0), .scalar (mkUint .i32 1)],
        callerMem := emptyCm } (overflowingPairVal .i32 (0, false)) ∧
    ¬ PureStdlibResultV2 (uintOverflowingMulBody .i128)
      { args := [.scalar (mkUint .i128 (Nat.pow 2 64)),
                 .scalar (mkUint .i128 (Nat.pow 2 64))],
        callerMem := emptyCm } (overflowingPairVal .i128 (0, false)) ∧
    ¬ PureStdlibResultV2 alignPaddingInfoBody
      { args := [.scalar (mkUint .isize 23), .scalar (mkUint .isize 8)],
        callerMem := emptyCm }
      (.tuple [.scalar (mkUint .isize 24), .scalar (mkUint .isize 0),
               .scalar (mkUint .isize 3), .bool false]) ∧
    (ReachesResultV2 (stdlibProg (uintDivCeilBody .i8))
      { args := [.scalar (mkUint .i8 5), .scalar (mkUint .i8 0)],
        callerMem := emptyCm } (.fault .undefined) ∧
     ¬ WellFormedV2 (stdlibProg (uintDivCeilBody .i8))
      { args := [.scalar (mkUint .i8 5), .scalar (mkUint .i8 0)],
        callerMem := emptyCm }) ∧
    (ReachesResultV2 (stdlibProg (uintNextMultipleOfBody .i8))
      { args := [.scalar (mkUint .i8 0), .scalar (mkUint .i8 0)],
        callerMem := emptyCm } (.fault .undefined) ∧
     ¬ WellFormedV2 (stdlibProg (uintNextMultipleOfBody .i8))
      { args := [.scalar (mkUint .i8 0), .scalar (mkUint .i8 0)],
        callerMem := emptyCm }) ∧
    (ReachesResultV2 (stdlibProg (uintNextMultipleOfBody .i8))
      { args := [.scalar (mkUint .i8 255), .scalar (mkUint .i8 2)],
        callerMem := emptyCm } (.fault .undefined) ∧
     ¬ WellFormedV2 (stdlibProg (uintNextMultipleOfBody .i8))
      { args := [.scalar (mkUint .i8 255), .scalar (mkUint .i8 2)],
        callerMem := emptyCm }) ∧
    (ReachesResultV2 (stdlibProg alignPaddingInfoBody)
      { args := [.scalar (mkUint .isize 23), .scalar (mkUint .isize 0)],
        callerMem := emptyCm } (.fault .undefined) ∧
     ¬ WellFormedV2 (stdlibProg alignPaddingInfoBody)
      { args := [.scalar (mkUint .isize 23), .scalar (mkUint .isize 0)],
        callerMem := emptyCm }) ∧
    (ReachesResultV2 (stdlibProg alignPaddingInfoBody)
      { args := [.scalar (mkUint .isize (uintMax .isize)),
                 .scalar (mkUint .isize 2)],
        callerMem := emptyCm } (.fault .undefined) ∧
     ¬ WellFormedV2 (stdlibProg alignPaddingInfoBody)
      { args := [.scalar (mkUint .isize (uintMax .isize)),
                 .scalar (mkUint .isize 2)],
        callerMem := emptyCm }) := by
  have hPos := canary_num_align_helpers
  have hBadIm : ¬ PureStdlibResultV2 (uintIsMultipleOfBody .isize)
      { args := [.scalar (mkUint .isize 23), .scalar (mkUint .isize 8)],
        callerMem := emptyCm } (.bool true) := by
    intro hBad
    have hEq := pureStdlibResultV2_ret_unique hPos.2.2.2.1 hBad
    cases hEq
  have hBadDiv : ¬ PureStdlibResultV2 (uintDivCeilBody .isize)
      { args := [.scalar (mkUint .isize 13), .scalar (mkUint .isize 4)],
        callerMem := emptyCm } (.scalar (mkUint .isize 3)) := by
    intro hBad
    have hEq := pureStdlibResultV2_ret_unique hPos.2.2.2.2.2.1 hBad
    injection hEq with hSv
    have hVal : uintVal (mkUint .isize 4) = uintVal (mkUint .isize 3) :=
      congrArg uintVal hSv
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)] at hVal
    cases hVal
  have hBadNm : ¬ PureStdlibResultV2 (uintNextMultipleOfBody .isize)
      { args := [.scalar (mkUint .isize 23), .scalar (mkUint .isize 8)],
        callerMem := emptyCm } (.scalar (mkUint .isize 23)) := by
    intro hBad
    have hEq := pureStdlibResultV2_ret_unique hPos.2.2.2.2.2.2.2.2.1 hBad
    injection hEq with hSv
    have hVal : uintVal (mkUint .isize 24) = uintVal (mkUint .isize 23) :=
      congrArg uintVal hSv
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)] at hVal
    cases hVal
  have hBadOvfAdd : ¬ PureStdlibResultV2 (uintOverflowingAddBody .i32)
      { args := [.scalar (mkUint .i32 (uintMax .i32)),
                 .scalar (mkUint .i32 1)],
        callerMem := emptyCm } (overflowingPairVal .i32 (0, false)) := by
    intro hBad
    have hEq := pureStdlibResultV2_ret_unique hPos.2.2.2.2.2.2.2.2.2.2.1 hBad
    unfold overflowingPairVal at hEq
    injection hEq with hList
    injection hList with _ hTail
    injection hTail with hBool _
    cases hBool
  have hBadOvfSub : ¬ PureStdlibResultV2 (uintOverflowingSubBody .i32)
      { args := [.scalar (mkUint .i32 0), .scalar (mkUint .i32 1)],
        callerMem := emptyCm } (overflowingPairVal .i32 (0, false)) := by
    intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      hPos.2.2.2.2.2.2.2.2.2.2.2.2.1 hBad
    unfold overflowingPairVal at hEq
    injection hEq with hList
    injection hList with _ hTail
    injection hTail with hBool _
    cases hBool
  have hBadOvfMul : ¬ PureStdlibResultV2 (uintOverflowingMulBody .i128)
      { args := [.scalar (mkUint .i128 (Nat.pow 2 64)),
                 .scalar (mkUint .i128 (Nat.pow 2 64))],
        callerMem := emptyCm } (overflowingPairVal .i128 (0, false)) := by
    intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      hPos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hBad
    unfold overflowingPairVal at hEq
    injection hEq with hList
    injection hList with _ hTail
    injection hTail with hBool _
    cases hBool
  have hBadAlign : ¬ PureStdlibResultV2 alignPaddingInfoBody
      { args := [.scalar (mkUint .isize 23), .scalar (mkUint .isize 8)],
        callerMem := emptyCm }
      (.tuple [.scalar (mkUint .isize 24), .scalar (mkUint .isize 0),
               .scalar (mkUint .isize 3), .bool false]) := by
    intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      hPos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hBad
    injection hEq with hList
    injection hList with _ hTail
    injection hTail with hPad _
    injection hPad with hSv
    have hVal : uintVal (mkUint .isize 1) = uintVal (mkUint .isize 0) :=
      congrArg uintVal hSv
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_zero_mod] at hVal
    cases hVal
  have hU8_0 : uintVal (mkUint .i8 0) = 0 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_zero_mod]
  have hU8_2 : uintVal (mkUint .i8 2) = 2 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU8_255 : uintVal (mkUint .i8 255) = 255 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hUbDiv0 := uintDivCeil_zero_ub .i8 emptyCm
    (mkUint .i8 5) (mkUint .i8 0) emptyCm_valid
    (checkValV2_mkUint .i8 5) (checkValV2_mkUint .i8 0) hU8_0
  have hUbNm0 := uintNextMultipleOf_zero_ub .i8 emptyCm
    (mkUint .i8 0) (mkUint .i8 0) emptyCm_valid
    (checkValV2_mkUint .i8 0) (checkValV2_mkUint .i8 0) hU8_0
  have hUbNmOvf := uintNextMultipleOf_overflow_ub .i8 emptyCm
    (mkUint .i8 255) (mkUint .i8 2) emptyCm_valid
    (checkValV2_mkUint .i8 255) (checkValV2_mkUint .i8 2)
    (by rw [hU8_2]; decide) (by rw [hU8_255, hU8_2]; decide)
  have hUSz0 : uintVal (mkUint .isize 0) = 0 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_zero_mod]
  have hUbAlign0 := alignPaddingInfo_zero_ub emptyCm
    (mkUint .isize 23) (mkUint .isize 0) emptyCm_valid
    (checkValV2_mkUint .isize 23) (checkValV2_mkUint .isize 0) hUSz0
  have hMaxSzLt : uintMax .isize < uintMod .isize := by
    unfold uintMax; exact Nat.sub_lt (uintMod_pos .isize) Nat.zero_lt_one
  have hUMaxSz : uintVal (mkUint .isize (uintMax .isize)) = uintMax .isize := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt hMaxSzLt]
  have hUSz2 : uintVal (mkUint .isize 2) = 2 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hAlignOvfBound :
      uintMod .isize ≤
        specNextMultipleOf (uintVal (mkUint .isize (uintMax .isize)))
          (uintVal (mkUint .isize 2)) := by
    rw [hUMaxSz, hUSz2]
    have hHalfPos : 0 < intWidthHalfModulus .isize :=
      intWidthHalfModulus_pos .isize
    have hMod2 : uintMod .isize = 2 * intWidthHalfModulus .isize :=
      intWidthModulus_eq_two_mul_half .isize
    have hMaxEq :
        uintMax .isize = 2 * (intWidthHalfModulus .isize - 1) + 1 := by
      have h1 : 2 * (intWidthHalfModulus .isize - 1) + 1 + 1 =
          2 * intWidthHalfModulus .isize := by
        rw [Nat.add_assoc, show (1 : Nat) + 1 = 2 * 1 from rfl,
          ← Nat.mul_add, Nat.sub_add_cancel hHalfPos]
      unfold uintMax
      rw [hMod2, ← h1, Nat.add_sub_cancel]
    have hModMax2 : Nat.mod (uintMax .isize) 2 = 1 := by
      rw [hMaxEq, Anneal.InitLemmas.nat_mul_add_mod_self_left]
    unfold specNextMultipleOf
    dsimp only
    rw [hModMax2]
    change uintMod .isize ≤ uintMax .isize + 1
    unfold uintMax
    rw [Nat.sub_add_cancel (uintMod_pos .isize)]
    exact Nat.le_refl _
  have hUbAlignOvf := alignPaddingInfo_overflow_ub emptyCm
    (mkUint .isize (uintMax .isize)) (mkUint .isize 2) emptyCm_valid
    (checkValV2_mkUint .isize (uintMax .isize)) (checkValV2_mkUint .isize 2)
    (by rw [hUSz2]; decide) hAlignOvfBound
  exact ⟨hBadIm, hBadDiv, hBadNm, hBadOvfAdd, hBadOvfSub, hBadOvfMul,
    hBadAlign, hUbDiv0, hUbNm0, hUbNmOvf, hUbAlign0, hUbAlignOvf⟩

/-- Six-byte mutable, 2-byte-aligned caller allocation holding three `u16`
elements `[10, 20, 30]` at `allocId = 2`. -/
@[expose] noncomputable def sliceU16MutAlloc : Allocation :=
  { allocId := 2
    bytes := [.init 10, .init 0, .init 20, .init 0, .init 30, .init 0]
    alignLog2 := 1
    mutability := .mut
    live := true }

@[expose] noncomputable def sliceU16MutCm : CallerMemory := ⟨[sliceU16MutAlloc]⟩

private theorem sliceU16MutCm_valid : validCallerMemory sliceU16MutCm = true :=
  rfl

/-- Positive and boundary operational canaries for `Anneal.Stdlib.SliceExt`
`get_unchecked*` wrappers (`RangeTo`, `RangeFrom`, `Range`, and single-element
index), covering shared `[u8]` subslices, empty boundaries (`..0`, `3..`,
`3..3`), and multi-byte `&mut [u16]` element strides. -/
theorem canary_sliceExt_get_unchecked :
    PureStdlibResultV2 (sliceGetUncheckedRangeToBody .shared .i8 false)
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .rangeTo 2],
        callerMem := slice3Cm }
      (.slicePtr ⟨some 1, 0, .isize⟩ 2) ∧
    PureStdlibResultV2 (sliceGetUncheckedRangeToBody .shared .i8 false)
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .rangeTo 0],
        callerMem := slice3Cm }
      (.slicePtr ⟨some 1, 0, .isize⟩ 0) ∧
    PureStdlibResultV2 (sliceGetUncheckedRangeFromBody .shared .i8 false)
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .rangeFrom 1],
        callerMem := slice3Cm }
      (.slicePtr ⟨some 1, 1, .isize⟩ 2) ∧
    PureStdlibResultV2 (sliceGetUncheckedRangeFromBody .shared .i8 false)
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .rangeFrom 3],
        callerMem := slice3Cm }
      (.slicePtr ⟨some 1, 3, .isize⟩ 0) ∧
    PureStdlibResultV2 (sliceGetUncheckedRangeBody .shared .i8 false)
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .range 1 3],
        callerMem := slice3Cm }
      (.slicePtr ⟨some 1, 1, .isize⟩ 2) ∧
    PureStdlibResultV2 (sliceGetUncheckedRangeBody .mut .i16 false)
      { args := [.slicePtr ⟨some 2, 0, .isize⟩ 3, .range 1 3],
        callerMem := sliceU16MutCm }
      (.slicePtr ⟨some 2, 2, .isize⟩ 2) ∧
    PureStdlibResultV2 (sliceGetUncheckedRangeBody .mut .i16 false)
      { args := [.slicePtr ⟨some 2, 0, .isize⟩ 3, .range 3 3],
        callerMem := sliceU16MutCm }
      (.slicePtr ⟨some 2, 6, .isize⟩ 0) ∧
    PureStdlibResultV2 (sliceGetUncheckedIndexBody .shared (.int .i8 false))
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .scalar (mkUint .isize 1)],
        callerMem := slice3Cm }
      (.ptr ⟨some 1, 1, .isize⟩) ∧
    PureStdlibResultV2 (sliceGetUncheckedIndexBody .mut (.int .i16 false))
      { args := [.slicePtr ⟨some 2, 0, .isize⟩ 3, .scalar (mkUint .isize 2)],
        callerMem := sliceU16MutCm }
      (.ptr ⟨some 2, 4, .isize⟩) := by
  have hIdx1 : (truncateBits .isize (mkUint .isize 1).bits).toNat = 1 := by
    change uintVal (mkUint .isize 1) = 1
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hIdx2 : (truncateBits .isize (mkUint .isize 2).bits).toNat = 2 := by
    change uintVal (mkUint .isize 2) = 2
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  exact ⟨sliceGetUncheckedRangeTo_u8_exec_ok .shared slice3Cm
      ⟨some 1, 0, .isize⟩ 3 2 slice3Cm_valid rfl slice3_ref_valid (by decide),
    sliceGetUncheckedRangeTo_u8_exec_ok .shared slice3Cm
      ⟨some 1, 0, .isize⟩ 3 0 slice3Cm_valid rfl slice3_ref_valid (by decide),
    sliceGetUncheckedRangeFrom_u8_exec_ok .shared slice3Cm
      ⟨some 1, 0, .isize⟩ 3 1 slice3Cm_valid rfl slice3_ref_valid (by decide),
    sliceGetUncheckedRangeFrom_u8_exec_ok .shared slice3Cm
      ⟨some 1, 0, .isize⟩ 3 3 slice3Cm_valid rfl slice3_ref_valid (by decide),
    sliceGetUncheckedRange_u8_exec_ok .shared slice3Cm
      ⟨some 1, 0, .isize⟩ 3 1 3 slice3Cm_valid rfl slice3_ref_valid
      (by decide) (by decide),
    sliceGetUncheckedRange_exec_ok .mut .i16 false sliceU16MutCm
      ⟨some 2, 0, .isize⟩ ⟨some 2, 2, .isize⟩ 3 1 3
      sliceU16MutCm_valid rfl rfl (by decide) (by decide) rfl rfl,
    sliceGetUncheckedRange_exec_ok .mut .i16 false sliceU16MutCm
      ⟨some 2, 0, .isize⟩ ⟨some 2, 6, .isize⟩ 3 3 3
      sliceU16MutCm_valid rfl rfl (by decide) (by decide) rfl rfl,
    sliceGetUncheckedIndex_exec_ok .shared (.int .i8 false) ⟨1, 0⟩ slice3Cm
      ⟨some 1, 0, .isize⟩ ⟨some 1, 1, .isize⟩ 3 (mkUint .isize 1)
      slice3Cm_valid rfl rfl (checkValV2_mkUint .isize 1) slice3_ref_valid
      (by rw [hIdx1]; decide) rfl (by rw [hIdx1]; rfl) rfl,
    sliceGetUncheckedIndex_exec_ok .mut (.int .i16 false) ⟨2, 1⟩ sliceU16MutCm
      ⟨some 2, 0, .isize⟩ ⟨some 2, 4, .isize⟩ 3 (mkUint .isize 2)
      sliceU16MutCm_valid rfl rfl (checkValV2_mkUint .isize 2) rfl
      (by rw [hIdx2]; decide) rfl (by rw [hIdx2]; rfl) rfl⟩

/-- Positive, boundary, and `--panic abort` operational canaries for
`CoreCallOp.sliceIndexRange` and `CoreCallOp.sliceIndexRangeFrom` on both slice
(`&[u8]`) and array (`&mut [u16; 3]`, ZST `&[(); 5]`) receivers. -/
theorem canary_sliceExt_index_range :
    PureStdlibResultV2 (sliceIndexRangeBody .shared (.int .i8 false))
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .range 1 3],
        callerMem := slice3Cm }
      (.slicePtr ⟨some 1, 1, .isize⟩ 2) ∧
    PureStdlibAbortResultV2 (sliceIndexRangeBody .shared (.int .i8 false))
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .range 0 3],
        callerMem := slice3Cm }
      (.slicePtr ⟨some 1, 0, .isize⟩ 3) ∧
    PureStdlibAbortV2 (sliceIndexRangeBody .shared (.int .i8 false))
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .range 2 1],
        callerMem := slice3Cm } ∧
    PureStdlibAbortV2 (sliceIndexRangeBody .shared (.int .i8 false))
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .range 0 4],
        callerMem := slice3Cm } ∧
    PureStdlibAbortResultV2 (arrayIndexRangeBody .mut (.int .i16 false) 3)
      { args := [.ptr ⟨some 2, 0, .isize⟩, .range 1 3],
        callerMem := sliceU16MutCm }
      (.slicePtr ⟨some 2, 2, .isize⟩ 2) ∧
    PureStdlibResultV2 (arrayIndexRangeBody .shared .unit 5)
      { args := [.ptr ⟨none, 1, .isize⟩, .range 1 4],
        callerMem := emptyCm }
      (.slicePtr ⟨none, 1, .isize⟩ 3) ∧
    PureStdlibAbortV2 (arrayIndexRangeBody .mut (.int .i16 false) 3)
      { args := [.ptr ⟨some 2, 0, .isize⟩, .range 1 4],
        callerMem := sliceU16MutCm } ∧
    PureStdlibAbortResultV2 (sliceIndexRangeFromBody .shared (.int .i8 false))
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .rangeFrom 1],
        callerMem := slice3Cm }
      (.slicePtr ⟨some 1, 1, .isize⟩ 2) ∧
    PureStdlibResultV2 (sliceIndexRangeFromBody .shared (.int .i8 false))
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .rangeFrom 3],
        callerMem := slice3Cm }
      (.slicePtr ⟨some 1, 3, .isize⟩ 0) ∧
    PureStdlibAbortV2 (sliceIndexRangeFromBody .shared (.int .i8 false))
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .rangeFrom 4],
        callerMem := slice3Cm } ∧
    PureStdlibAbortResultV2 (arrayIndexRangeFromBody .mut (.int .i16 false) 3)
      { args := [.ptr ⟨some 2, 0, .isize⟩, .rangeFrom 2],
        callerMem := sliceU16MutCm }
      (.slicePtr ⟨some 2, 4, .isize⟩ 1) ∧
    PureStdlibAbortV2 (arrayIndexRangeFromBody .mut (.int .i16 false) 3)
      { args := [.ptr ⟨some 2, 0, .isize⟩, .rangeFrom 4],
        callerMem := sliceU16MutCm } :=
  ⟨sliceIndexRange_u8_exec_with_ok .shared .unwind true slice3Cm
      ⟨some 1, 0, .isize⟩ 3 1 3 slice3Cm_valid rfl slice3_ref_valid
      (by decide) (by decide),
    sliceIndexRange_u8_exec_with_ok .shared .abort false slice3Cm
      ⟨some 1, 0, .isize⟩ 3 0 3 slice3Cm_valid rfl slice3_ref_valid
      (by decide) (by decide),
    sliceIndexRange_aborts_of_oob .shared (.int .i8 false) slice3Cm
      ⟨some 1, 0, .isize⟩ 3 2 1 slice3Cm_valid rfl rfl slice3_ref_valid
      (Or.inl (by decide)),
    sliceIndexRange_aborts_of_oob .shared (.int .i8 false) slice3Cm
      ⟨some 1, 0, .isize⟩ 3 0 4 slice3Cm_valid rfl rfl slice3_ref_valid
      (Or.inr (by decide)),
    arrayIndexRange_exec_abort_ok .mut (.int .i16 false) 3 ⟨2, 1⟩ sliceU16MutCm
      ⟨some 2, 0, .isize⟩ ⟨some 2, 2, .isize⟩ 1 3
      sliceU16MutCm_valid (by decide) rfl rfl rfl rfl rfl
      (by decide) (by decide) rfl rfl rfl,
    arrayIndexRange_exec_ok .shared .unit 5 ⟨0, 0⟩ emptyCm
      ⟨none, 1, .isize⟩ ⟨none, 1, .isize⟩ 1 4
      emptyCm_valid (by decide) rfl rfl rfl rfl rfl
      (by decide) (by decide) rfl rfl rfl,
    arrayIndexRange_aborts_of_oob .mut (.int .i16 false) 3 sliceU16MutCm
      ⟨some 2, 0, .isize⟩ 1 4 sliceU16MutCm_valid (by decide) rfl rfl rfl rfl rfl
      (Or.inr (by decide)),
    sliceIndexRangeFrom_u8_exec_with_ok .shared .abort false slice3Cm
      ⟨some 1, 0, .isize⟩ 3 1 slice3Cm_valid rfl slice3_ref_valid (by decide),
    sliceIndexRangeFrom_u8_exec_with_ok .shared .unwind true slice3Cm
      ⟨some 1, 0, .isize⟩ 3 3 slice3Cm_valid rfl slice3_ref_valid (by decide),
    sliceIndexRangeFrom_aborts_of_gt .shared (.int .i8 false) slice3Cm
      ⟨some 1, 0, .isize⟩ 3 4 slice3Cm_valid rfl rfl slice3_ref_valid
      (by decide),
    arrayIndexRangeFrom_exec_abort_ok .mut (.int .i16 false) 3 ⟨2, 1⟩
      sliceU16MutCm ⟨some 2, 0, .isize⟩ ⟨some 2, 4, .isize⟩ 2
      sliceU16MutCm_valid (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl rfl,
    arrayIndexRangeFrom_aborts_of_gt .mut (.int .i16 false) 3 sliceU16MutCm
      ⟨some 2, 0, .isize⟩ 4 sliceU16MutCm_valid (by decide) rfl rfl rfl rfl rfl
      (by decide)⟩

/-- Pure spec laws and direct `CoreDispatchV2` / `CoreContracts` UB and
fail-closed witnesses for `Anneal.Stdlib.SliceExt`: subslice composition,
`split_at` agreement, out-of-bounds `get_unchecked*` `.error .undefined`,
forbidden `&T` -> `&mut T` mutability upgrades, and array lengths `≥ 2^64`
failing closed with `.fault .unsupported`. -/
theorem canary_sliceExt_spec_and_bridges :
    specSliceSubslice ([10, 20, 30, 40] : List Nat) (1 + 1) (1 + 3) =
      some [30, 40] ∧
    (specSliceRangeTo ([10, 20, 30] : List Nat) 2 = some [10, 20] ∧
      specSliceRangeFrom ([10, 20, 30] : List Nat) 2 = some [30] ∧
      ([10, 20] : List Nat) ++ [30] = [10, 20, 30]) ∧
    execCoreCallOp (entryMemoryWithCaller slice3Cm) .sliceGetUncheckedRangeTo
      [(.ref .shared (.slice (.int .i8 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 3),
       (.rangeTo (.int .isize false), .rangeTo 4)]
      (.ref .shared (.slice (.int .i8 false))) = .error .undefined ∧
    execCoreCallOp (entryMemoryWithCaller slice3Cm) .sliceGetUncheckedRangeFrom
      [(.ref .shared (.slice (.int .i8 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 3),
       (.rangeFrom (.int .isize false), .rangeFrom 4)]
      (.ref .shared (.slice (.int .i8 false))) = .error .undefined ∧
    execCoreCallOp (entryMemoryWithCaller slice3Cm) .sliceGetUncheckedRange
      [(.ref .shared (.slice (.int .i8 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 3),
       (.range (.int .isize false), .range 2 1)]
      (.ref .shared (.slice (.int .i8 false))) = .error .undefined ∧
    execCoreCallOp (entryMemoryWithCaller slice3Cm) .sliceGetUncheckedIndex
      [(.ref .shared (.slice (.int .i8 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 3),
       (.int .isize false, .scalar (mkUint .isize 3))]
      (.ref .shared (.int .i8 false)) = .error .undefined ∧
    execCoreCallOp (entryMemoryWithCaller slice3Cm) .sliceGetUncheckedRangeTo
      [(.ref .shared (.slice (.int .i8 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 3),
       (.rangeTo (.int .isize false), .rangeTo 2)]
      (.ref .mut (.slice (.int .i8 false))) = .error .undefined ∧
    execCoreCallOp (entryMemoryWithCaller slice3Cm) .sliceGetUncheckedIndex
      [(.ref .shared (.slice (.int .i8 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 3),
       (.int .isize false, .scalar (mkUint .isize 0))]
      (.ref .mut (.int .i8 false)) = .error .undefined ∧
    execCoreContractOpOutcome (entryMemoryWithCaller sliceU16MutCm)
      (.sliceIndexRange .mut (.int .i16 false))
      [(.ref .shared (.array (.int .i16 false) 3), .ptr ⟨some 2, 0, .isize⟩),
       (.range (.int .isize false), .range 0 2)]
      (.ref .mut (.slice (.int .i16 false))) = .fault .undefined ∧
    execCoreContractOpOutcome (entryMemoryWithCaller emptyCm)
      (.sliceIndexRange .shared .unit)
      [(.ref .shared (.array .unit (Nat.pow 2 64)), .ptr ⟨none, 1, .isize⟩),
       (.range (.int .isize false), .range 0 0)]
      (.ref .shared (.slice .unit)) = .fault .unsupported := by
  have hIdx3 : (truncateBits .isize (mkUint .isize 3).bits).toNat = 3 := by
    change uintVal (mkUint .isize 3) = 3
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  refine ⟨specSliceSubslice_compose (xs := ([10, 20, 30, 40] : List Nat))
      (mid := [20, 30, 40]) (out := [30, 40]) (s1 := 1) (e1 := 4) (s2 := 1)
      (e2 := 3) rfl rfl,
    specSliceRangeTo_rangeFrom_of_splitAt
      (xs := ([10, 20, 30] : List Nat)) (mid := 2) rfl,
    coreCall_sliceGetUncheckedRangeTo_ub_of_gt rfl slice3_ref_valid (by decide),
    coreCall_sliceGetUncheckedRangeFrom_ub_of_gt rfl slice3_ref_valid (by decide),
    coreCall_sliceGetUncheckedRange_ub_of_oob rfl slice3_ref_valid
      (Or.inl (by decide)),
    coreCall_sliceGetUncheckedIndex_ub_of_ge rfl rfl slice3_ref_valid
      (by rw [hIdx3]; decide),
    coreCall_sliceGetUncheckedRangeTo_ub_mut_upgrade,
    coreCall_sliceGetUncheckedIndex_ub_mut_upgrade rfl, ?_, ?_⟩
  · rw [execCoreContractOpOutcome_sliceIndexRange_array]
    exact execArraySubsliceOutcome_ub_mut_upgrade (by decide) rfl
  · rw [execCoreContractOpOutcome_sliceIndexRange_array]
    exact execArraySubsliceOutcome_unsupported_of_ge_pow64 (Nat.le_refl _)

/-- Negative soundness canaries for `Anneal.Stdlib.SliceExt`: wrong return
lengths or byte strides are refutable via `pureStdlibResultV2_ret_unique`,
out-of-bounds `sliceIndexRange` / `sliceIndexRangeFrom` calls (slice and array)
cannot return cleanly, and in-bounds calls cannot abort. -/
theorem canary_sliceExt_negative :
    (¬ PureStdlibResultV2 (sliceGetUncheckedRangeToBody .shared .i8 false)
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .rangeTo 2],
        callerMem := slice3Cm }
      (.slicePtr ⟨some 1, 0, .isize⟩ 3)) ∧
    (¬ PureStdlibResultV2 (sliceGetUncheckedRangeFromBody .shared .i8 false)
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .rangeFrom 1],
        callerMem := slice3Cm }
      (.slicePtr ⟨some 1, 0, .isize⟩ 2)) ∧
    (¬ PureStdlibResultV2 (sliceGetUncheckedRangeBody .mut .i16 false)
      { args := [.slicePtr ⟨some 2, 0, .isize⟩ 3, .range 1 3],
        callerMem := sliceU16MutCm }
      (.slicePtr ⟨some 2, 1, .isize⟩ 2)) ∧
    (¬ PureStdlibResultV2 (sliceGetUncheckedIndexBody .mut (.int .i16 false))
      { args := [.slicePtr ⟨some 2, 0, .isize⟩ 3, .scalar (mkUint .isize 2)],
        callerMem := sliceU16MutCm }
      (.ptr ⟨some 2, 2, .isize⟩)) ∧
    (¬ PureStdlibAbortResultV2 (sliceIndexRangeBody .shared (.int .i8 false))
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .range 2 1],
        callerMem := slice3Cm }
      (.slicePtr ⟨some 1, 2, .isize⟩ 0)) ∧
    (¬ PureStdlibAbortResultV2 (arrayIndexRangeBody .mut (.int .i16 false) 3)
      { args := [.ptr ⟨some 2, 0, .isize⟩, .range 1 4],
        callerMem := sliceU16MutCm }
      (.slicePtr ⟨some 2, 2, .isize⟩ 3)) ∧
    (¬ PureStdlibAbortResultV2 (sliceIndexRangeFromBody .shared (.int .i8 false))
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .rangeFrom 4],
        callerMem := slice3Cm }
      (.slicePtr ⟨some 1, 4, .isize⟩ 0)) ∧
    (¬ PureStdlibAbortResultV2 (arrayIndexRangeFromBody .mut (.int .i16 false) 3)
      { args := [.ptr ⟨some 2, 0, .isize⟩, .rangeFrom 4],
        callerMem := sliceU16MutCm }
      (.slicePtr ⟨some 2, 8, .isize⟩ 0)) ∧
    (¬ PureStdlibAbortV2 (sliceIndexRangeBody .shared (.int .i8 false))
      { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .range 0 3],
        callerMem := slice3Cm }) ∧
    (¬ PureStdlibAbortV2 (arrayIndexRangeBody .mut (.int .i16 false) 3)
      { args := [.ptr ⟨some 2, 0, .isize⟩, .range 1 3],
        callerMem := sliceU16MutCm }) ∧
    (¬ PureStdlibAbortV2 (arrayIndexRangeFromBody .mut (.int .i16 false) 3)
      { args := [.ptr ⟨some 2, 0, .isize⟩, .rangeFrom 2],
        callerMem := sliceU16MutCm }) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique canary_sliceExt_get_unchecked.1 hBad
    injection hEq with _ hLen
    exact (by decide : (2 : UInt64).toNat ≠ (3 : UInt64).toNat)
      (congrArg UInt64.toNat hLen)
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      canary_sliceExt_get_unchecked.2.2.1 hBad
    injection hEq with hPtr _
    injection hPtr with _ hOff _
    exact (by decide : (1 : UInt64).toNat ≠ (0 : UInt64).toNat)
      (congrArg UInt64.toNat hOff)
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      canary_sliceExt_get_unchecked.2.2.2.2.2.1 hBad
    injection hEq with hPtr _
    injection hPtr with _ hOff _
    exact (by decide : (2 : UInt64).toNat ≠ (1 : UInt64).toNat)
      (congrArg UInt64.toNat hOff)
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      canary_sliceExt_get_unchecked.2.2.2.2.2.2.2.2 hBad
    injection hEq with hPtr
    injection hPtr with _ hOff _
    exact (by decide : (4 : UInt64).toNat ≠ (2 : UInt64).toNat)
      (congrArg UInt64.toNat hOff)
  · intro hBad
    exact pureStdlibAbortV2_not_returned
      canary_sliceExt_index_range.2.2.1 hBad
  · intro hBad
    exact pureStdlibAbortV2_not_returned
      canary_sliceExt_index_range.2.2.2.2.2.2.1 hBad
  · intro hBad
    exact pureStdlibAbortV2_not_returned
      canary_sliceExt_index_range.2.2.2.2.2.2.2.2.2.1 hBad
  · intro hBad
    exact pureStdlibAbortV2_not_returned
      canary_sliceExt_index_range.2.2.2.2.2.2.2.2.2.2.2 hBad
  · intro hBad
    exact pureStdlibAbortV2_not_returned hBad
      canary_sliceExt_index_range.2.1
  · intro hBad
    exact pureStdlibAbortV2_not_returned hBad
      canary_sliceExt_index_range.2.2.2.2.1
  · intro hBad
    exact pureStdlibAbortV2_not_returned hBad
      canary_sliceExt_index_range.2.2.2.2.2.2.2.2.2.2.1

/-- Canary 18: operational, wraparound-boundary, static-admission, agreement,
and compound `uncheckedStrideOffsetBody` witnesses for
`Anneal.Stdlib.SysrootNum` (`TerminatorKind.sysrootCall`). -/
theorem canary_sysrootNum_operational :
    BodyStaticAdmittedV2 (stdlibProg (uncheckedAddBody .i32 false))
      (uncheckedAddBody .i32 false) = true ∧
    BodyStaticAdmittedV2 (stdlibProg (wrappingMulBody .i8 true))
      (wrappingMulBody .i8 true) = true ∧
    BodyStaticAdmittedV2 (stdlibProg (uncheckedStrideOffsetBody .isize))
      (uncheckedStrideOffsetBody .isize) = true ∧
    PureStdlibResultV2 (wrappingAddBody .i32 false)
      { args := [.scalar (encodeScalar .i32 false (scalarMaxInt .i32 false)),
                 .scalar (encodeScalar .i32 false 1)],
        callerMem := emptyCm }
      (.scalar (encodeScalar .i32 false 0)) ∧
    PureStdlibResultV2 (wrappingSubBody .i32 false)
      { args := [.scalar (encodeScalar .i32 false 0),
                 .scalar (encodeScalar .i32 false 1)],
        callerMem := emptyCm }
      (.scalar (encodeScalar .i32 false (scalarMaxInt .i32 false))) ∧
    PureStdlibResultV2 (wrappingMulBody .i8 false)
      { args := [.scalar (mkUint .i8 200), .scalar (mkUint .i8 3)],
        callerMem := emptyCm }
      (.scalar (mkUint .i8 88)) ∧
    PureStdlibResultV2 (wrappingAddBody .i8 true)
      { args := [.scalar (encodeScalar .i8 true (scalarMaxInt .i8 true)),
                 .scalar (encodeScalar .i8 true 1)],
        callerMem := emptyCm }
      (.scalar (encodeScalar .i8 true (scalarMinInt .i8 true))) ∧
    PureStdlibResultV2 (wrappingSubBody .i8 true)
      { args := [.scalar (encodeScalar .i8 true (scalarMinInt .i8 true)),
                 .scalar (encodeScalar .i8 true 1)],
        callerMem := emptyCm }
      (.scalar (encodeScalar .i8 true (scalarMaxInt .i8 true))) ∧
    PureStdlibResultV2 (wrappingMulBody .i8 true)
      { args := [.scalar (encodeScalar .i8 true (scalarMinInt .i8 true)),
                 .scalar (encodeScalar .i8 true (Neg.neg 1))],
        callerMem := emptyCm }
      (.scalar (encodeScalar .i8 true (scalarMinInt .i8 true))) ∧
    PureStdlibResultV2 (uncheckedAddBody .i32 false)
      { args := [.scalar (mkUint .i32 100), .scalar (mkUint .i32 23)],
        callerMem := emptyCm }
      (.scalar (mkUint .i32 123)) ∧
    PureStdlibResultV2 (uncheckedSubBody .i32 false)
      { args := [.scalar (mkUint .i32 100), .scalar (mkUint .i32 23)],
        callerMem := emptyCm }
      (.scalar (mkUint .i32 77)) ∧
    PureStdlibResultV2 (uncheckedMulBody .i32 false)
      { args := [.scalar (mkUint .i32 12), .scalar (mkUint .i32 9)],
        callerMem := emptyCm }
      (.scalar (mkUint .i32 108)) ∧
    PureStdlibResultV2 (uncheckedAddBody .i8 true)
      { args := [.scalar (encodeScalar .i8 true (Neg.neg 5)),
                 .scalar (encodeScalar .i8 true 3)],
        callerMem := emptyCm }
      (.scalar (encodeScalar .i8 true (Neg.neg 2))) ∧
    PureStdlibResultV2 (uncheckedMulBody .i8 true)
      { args := [.scalar (encodeScalar .i8 true (Neg.neg 5)),
                 .scalar (encodeScalar .i8 true (Neg.neg 6))],
        callerMem := emptyCm }
      (.scalar (encodeScalar .i8 true 30)) ∧
    (PureStdlibResultV2 (wrappingAddBody .i64 false)
        { args := [.scalar (encodeScalar .i64 false 40),
                   .scalar (encodeScalar .i64 false 2)],
          callerMem := emptyCm }
        (.scalar (encodeScalar .i64 false 42)) ∧
      PureStdlibResultV2 (uncheckedAddBody .i64 false)
        { args := [.scalar (encodeScalar .i64 false 40),
                   .scalar (encodeScalar .i64 false 2)],
          callerMem := emptyCm }
        (.scalar (encodeScalar .i64 false 42))) ∧
    PureStdlibResultV2 (uncheckedStrideOffsetBody .isize)
      { args := [.scalar (mkUint .isize 64),
                 .scalar (mkUint .isize 8),
                 .scalar (mkUint .isize 16)],
        callerMem := emptyCm }
      (.scalar (mkUint .isize 192)) := by
  have hU8_200 : uintVal (mkUint .i8 200) = 200 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU8_3 : uintVal (mkUint .i8 3) = 3 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU32_100 : uintVal (mkUint .i32 100) = 100 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU32_23 : uintVal (mkUint .i32 23) = 23 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU32_12 : uintVal (mkUint .i32 12) = 12 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU32_9 : uintVal (mkUint .i32 9) = 9 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hUsz_64 : uintVal (mkUint .isize 64) = 64 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hUsz_8 : uintVal (mkUint .isize 8) = 8 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hUsz_16 : uintVal (mkUint .isize 16) = 16 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  refine ⟨uncheckedAddBody_admitted .i32 false,
    wrappingMulBody_admitted .i8 true,
    uncheckedStrideOffsetBody_admitted .isize,
    wrappingAdd_uintMax_one_exec emptyCm .i32 emptyCm_valid,
    wrappingSub_zero_one_unsigned_exec emptyCm .i32 emptyCm_valid,
    ?_,
    wrappingAdd_signedMax_one_exec emptyCm .i8 emptyCm_valid,
    wrappingSub_signedMin_one_exec emptyCm .i8 emptyCm_valid,
    wrappingMul_signedMin_negOne_exec emptyCm .i8 emptyCm_valid,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := wrappingMul_unsigned_exec emptyCm .i8
      (mkUint .i8 200) (mkUint .i8 3) emptyCm_valid
      (checkValV2_mkUint .i8 200) (checkValV2_mkUint .i8 3)
    rw [hU8_200, hU8_3] at h
    have hSpec : specSysrootUintWrappingMul .i8 200 3 = 88 := by decide
    rw [hSpec] at h
    exact h
  · have h := uncheckedAdd_unsigned_exec emptyCm .i32
      (mkUint .i32 100) (mkUint .i32 23) emptyCm_valid
      (checkValV2_mkUint .i32 100) (checkValV2_mkUint .i32 23)
      (by rw [hU32_100, hU32_23]; decide)
    rw [hU32_100, hU32_23] at h
    exact h
  · have h := uncheckedSub_unsigned_exec emptyCm .i32
      (mkUint .i32 100) (mkUint .i32 23) emptyCm_valid
      (checkValV2_mkUint .i32 100) (checkValV2_mkUint .i32 23)
      (by rw [hU32_100, hU32_23]; decide)
    rw [hU32_100, hU32_23] at h
    exact h
  · have h := uncheckedMul_unsigned_exec emptyCm .i32
      (mkUint .i32 12) (mkUint .i32 9) emptyCm_valid
      (checkValV2_mkUint .i32 12) (checkValV2_mkUint .i32 9)
      (by rw [hU32_12, hU32_9]; decide)
    rw [hU32_12, hU32_9] at h
    exact h
  · have hDecA : decodeScalar (encodeScalar .i8 true (Neg.neg 5)) =
        Neg.neg 5 := by
      rw [decodeScalar_encodeScalar]
      exact specWrapInt_eq_self_of_inBounds ⟨by decide, by decide⟩
    have hDecB : decodeScalar (encodeScalar .i8 true 3) = 3 := by
      rw [decodeScalar_encodeScalar]
      exact specWrapInt_eq_self_of_inBounds ⟨by decide, by decide⟩
    have hIn : scalarInBounds .i8 true
        (decodeScalar (encodeScalar .i8 true (Neg.neg 5)) +
          decodeScalar (encodeScalar .i8 true 3)) := by
      rw [hDecA, hDecB]
      exact ⟨by decide, by decide⟩
    have h := uncheckedAdd_exec emptyCm .i8 true
      (encodeScalar .i8 true (Neg.neg 5)) (encodeScalar .i8 true 3)
      emptyCm_valid (checkValV2_encodeScalar .i8 true _)
      (checkValV2_encodeScalar .i8 true _) hIn
    rw [hDecA, hDecB] at h
    exact h
  · have hDecA : decodeScalar (encodeScalar .i8 true (Neg.neg 5)) =
        Neg.neg 5 := by
      rw [decodeScalar_encodeScalar]
      exact specWrapInt_eq_self_of_inBounds ⟨by decide, by decide⟩
    have hDecB : decodeScalar (encodeScalar .i8 true (Neg.neg 6)) =
        Neg.neg 6 := by
      rw [decodeScalar_encodeScalar]
      exact specWrapInt_eq_self_of_inBounds ⟨by decide, by decide⟩
    have hIn : scalarInBounds .i8 true
        (decodeScalar (encodeScalar .i8 true (Neg.neg 5)) *
          decodeScalar (encodeScalar .i8 true (Neg.neg 6))) := by
      rw [hDecA, hDecB]
      exact ⟨by decide, by decide⟩
    have h := uncheckedMul_exec emptyCm .i8 true
      (encodeScalar .i8 true (Neg.neg 5)) (encodeScalar .i8 true (Neg.neg 6))
      emptyCm_valid (checkValV2_encodeScalar .i8 true _)
      (checkValV2_encodeScalar .i8 true _) hIn
    rw [hDecA, hDecB] at h
    exact h
  · have hDec40 : decodeScalar (encodeScalar .i64 false 40) = 40 := by
      rw [decodeScalar_encodeScalar]
      exact specWrapInt_eq_self_of_inBounds ⟨by decide, by decide⟩
    have hDec2 : decodeScalar (encodeScalar .i64 false 2) = 2 := by
      rw [decodeScalar_encodeScalar]
      exact specWrapInt_eq_self_of_inBounds ⟨by decide, by decide⟩
    have hIn : scalarInBounds .i64 false
        (specSysrootMath .uncheckedAdd
          (decodeScalar (encodeScalar .i64 false 40))
          (decodeScalar (encodeScalar .i64 false 2))) := by
      dsimp only [specSysrootMath]
      rw [hDec40, hDec2]
      exact ⟨by decide, by decide⟩
    have hAg := wrapping_agrees_unchecked_of_inBounds emptyCm .i64 false
      .uncheckedAdd (encodeScalar .i64 false 40) (encodeScalar .i64 false 2)
      rfl emptyCm_valid (checkValV2_encodeScalar .i64 false _)
      (checkValV2_encodeScalar .i64 false _) hIn
    dsimp only [sysrootWrappingCounterpart, specSysrootMath] at hAg
    rw [hDec40, hDec2] at hAg
    exact ⟨hAg.1, hAg.2.1⟩
  · have h := uncheckedStrideOffset_exec emptyCm .isize
      (mkUint .isize 64) (mkUint .isize 8) (mkUint .isize 16) emptyCm_valid
      (checkValV2_mkUint .isize 64) (checkValV2_mkUint .isize 8)
      (checkValV2_mkUint .isize 16)
      (by rw [hUsz_64, hUsz_8, hUsz_16]; decide)
    rw [hUsz_64, hUsz_8, hUsz_16] at h
    exact h

/-- Canary 18b (Overflow/underflow UB): unsigned and signed
`unchecked_{add,sub,mul}` overflow/underflow plus both stages of
`uncheckedStrideOffsetBody` fault `.undefined` and refute `WellFormedV2`
(`SysrootNumUbV2`). -/
theorem canary_sysrootNum_overflow_ub :
    SysrootNumUbV2 (uncheckedAddBody .i8 false)
      { args := [.scalar (mkUint .i8 255), .scalar (mkUint .i8 1)],
        callerMem := emptyCm } ∧
    SysrootNumUbV2 (uncheckedSubBody .i8 false)
      { args := [.scalar (mkUint .i8 0), .scalar (mkUint .i8 1)],
        callerMem := emptyCm } ∧
    SysrootNumUbV2 (uncheckedMulBody .i8 false)
      { args := [.scalar (mkUint .i8 200), .scalar (mkUint .i8 2)],
        callerMem := emptyCm } ∧
    SysrootNumUbV2 (uncheckedAddBody .i8 true)
      { args := [.scalar (encodeScalar .i8 true (scalarMaxInt .i8 true)),
                 .scalar (encodeScalar .i8 true 1)],
        callerMem := emptyCm } ∧
    SysrootNumUbV2 (uncheckedSubBody .i8 true)
      { args := [.scalar (encodeScalar .i8 true (scalarMinInt .i8 true)),
                 .scalar (encodeScalar .i8 true 1)],
        callerMem := emptyCm } ∧
    SysrootNumUbV2 (uncheckedMulBody .i8 true)
      { args := [.scalar (encodeScalar .i8 true (scalarMinInt .i8 true)),
                 .scalar (encodeScalar .i8 true (Neg.neg 1))],
        callerMem := emptyCm } ∧
    SysrootNumUbV2 (uncheckedStrideOffsetBody .i8)
      { args := [.scalar (mkUint .i8 0),
                 .scalar (mkUint .i8 20),
                 .scalar (mkUint .i8 16)],
        callerMem := emptyCm } ∧
    SysrootNumUbV2 (uncheckedStrideOffsetBody .i8)
      { args := [.scalar (mkUint .i8 200),
                 .scalar (mkUint .i8 8),
                 .scalar (mkUint .i8 8)],
        callerMem := emptyCm } := by
  have hU8_255 : uintVal (mkUint .i8 255) = 255 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU8_200 : uintVal (mkUint .i8 200) = 200 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU8_20 : uintVal (mkUint .i8 20) = 20 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU8_16 : uintVal (mkUint .i8 16) = 16 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU8_8 : uintVal (mkUint .i8 8) = 8 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU8_2 : uintVal (mkUint .i8 2) = 2 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU8_1 : uintVal (mkUint .i8 1) = 1 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hU8_0 : uintVal (mkUint .i8 0) = 0 := by
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)]
  have hI8_1 : decodeScalar (encodeScalar .i8 true 1) = 1 := by
    rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds ⟨by decide, by decide⟩
  have hI8_Neg1 : decodeScalar (encodeScalar .i8 true (Neg.neg 1)) =
      Neg.neg 1 := by
    rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds ⟨by decide, by decide⟩
  have hI8_Max : decodeScalar (encodeScalar .i8 true (scalarMaxInt .i8 true)) =
      scalarMaxInt .i8 true := by
    rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (scalarInBounds_max .i8 true)
  have hI8_Min : decodeScalar (encodeScalar .i8 true (scalarMinInt .i8 true)) =
      scalarMinInt .i8 true := by
    rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (scalarInBounds_min .i8 true)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact uncheckedAdd_unsigned_ub emptyCm .i8 (mkUint .i8 255) (mkUint .i8 1)
      emptyCm_valid (checkValV2_mkUint .i8 255) (checkValV2_mkUint .i8 1)
      (by rw [hU8_255, hU8_1]; decide)
  · exact uncheckedSub_unsigned_ub emptyCm .i8 (mkUint .i8 0) (mkUint .i8 1)
      emptyCm_valid (checkValV2_mkUint .i8 0) (checkValV2_mkUint .i8 1)
      (by rw [hU8_0, hU8_1]; decide)
  · exact uncheckedMul_unsigned_ub emptyCm .i8 (mkUint .i8 200) (mkUint .i8 2)
      emptyCm_valid (checkValV2_mkUint .i8 200) (checkValV2_mkUint .i8 2)
      (by rw [hU8_200, hU8_2]; decide)
  · have hOvf : ¬ scalarInBounds .i8 true
        (specSysrootMath .uncheckedAdd
          (decodeScalar (encodeScalar .i8 true (scalarMaxInt .i8 true)))
          (decodeScalar (encodeScalar .i8 true 1))) := by
      dsimp only [specSysrootMath]
      rw [hI8_Max, hI8_1]
      intro hIn
      exact (by decide : ¬ (scalarMaxInt .i8 true + 1 <
        scalarUpperBoundInt .i8 true)) hIn.2
    exact (wrapping_diverges_unchecked_of_overflow emptyCm .i8 true
      .uncheckedAdd (encodeScalar .i8 true (scalarMaxInt .i8 true))
      (encodeScalar .i8 true 1) rfl emptyCm_valid
      (checkValV2_encodeScalar .i8 true _)
      (checkValV2_encodeScalar .i8 true _) hOvf).2.2.1
  · apply uncheckedSub_ub emptyCm .i8 true
      (encodeScalar .i8 true (scalarMinInt .i8 true))
      (encodeScalar .i8 true 1) emptyCm_valid
      (checkValV2_encodeScalar .i8 true _) (checkValV2_encodeScalar .i8 true _)
    rw [hI8_Min, hI8_1]
    intro hIn
    exact (by decide : ¬ (scalarMinInt .i8 true ≤
      scalarMinInt .i8 true - 1)) hIn.1
  · apply uncheckedMul_ub emptyCm .i8 true
      (encodeScalar .i8 true (scalarMinInt .i8 true))
      (encodeScalar .i8 true (Neg.neg 1)) emptyCm_valid
      (checkValV2_encodeScalar .i8 true _) (checkValV2_encodeScalar .i8 true _)
    rw [hI8_Min, hI8_Neg1]
    intro hIn
    exact (by decide : ¬ (scalarMinInt .i8 true * Neg.neg 1 <
      scalarUpperBoundInt .i8 true)) hIn.2
  · exact uncheckedStrideOffset_mul_ub emptyCm .i8
      (mkUint .i8 0) (mkUint .i8 20) (mkUint .i8 16) emptyCm_valid
      (checkValV2_mkUint .i8 0) (checkValV2_mkUint .i8 20)
      (checkValV2_mkUint .i8 16) (by rw [hU8_20, hU8_16]; decide)
  · exact uncheckedStrideOffset_add_ub emptyCm .i8
      (mkUint .i8 200) (mkUint .i8 8) (mkUint .i8 8) emptyCm_valid
      (checkValV2_mkUint .i8 200) (checkValV2_mkUint .i8 8)
      (checkValV2_mkUint .i8 8)
      (by rw [hU8_8]; decide)
      (by rw [hU8_200, hU8_8]; decide)

/-- Canary 18c (Negative soundness): wrong return values on `wrapping_*`,
in-bounds `unchecked_*`, and `uncheckedStrideOffsetBody` are refutable via
`pureStdlibResultV2_ret_unique`, and overflowing `unchecked_*` / stride-offset
calls satisfy no `PureStdlibResultV2`. -/
theorem canary_sysrootNum_negative_soundness :
    (¬ PureStdlibResultV2 (wrappingAddBody .i32 false)
        { args := [.scalar (encodeScalar .i32 false (scalarMaxInt .i32 false)),
                   .scalar (encodeScalar .i32 false 1)],
          callerMem := emptyCm }
        (.scalar (encodeScalar .i32 false 1))) ∧
    (¬ PureStdlibResultV2 (wrappingAddBody .i8 true)
        { args := [.scalar (encodeScalar .i8 true (scalarMaxInt .i8 true)),
                   .scalar (encodeScalar .i8 true 1)],
          callerMem := emptyCm }
        (.scalar (encodeScalar .i8 true 0))) ∧
    (¬ PureStdlibResultV2 (uncheckedAddBody .i32 false)
        { args := [.scalar (mkUint .i32 100), .scalar (mkUint .i32 23)],
          callerMem := emptyCm }
        (.scalar (mkUint .i32 124))) ∧
    (¬ PureStdlibResultV2 (uncheckedStrideOffsetBody .isize)
        { args := [.scalar (mkUint .isize 64),
                   .scalar (mkUint .isize 8),
                   .scalar (mkUint .isize 16)],
          callerMem := emptyCm }
        (.scalar (mkUint .isize 193))) ∧
    (¬ PureStdlibResultV2 (uncheckedAddBody .i8 false)
        { args := [.scalar (mkUint .i8 255), .scalar (mkUint .i8 1)],
          callerMem := emptyCm }
        (.scalar (mkUint .i8 0))) ∧
    (¬ PureStdlibResultV2 (uncheckedMulBody .i8 true)
        { args := [.scalar (encodeScalar .i8 true (scalarMinInt .i8 true)),
                   .scalar (encodeScalar .i8 true (Neg.neg 1))],
          callerMem := emptyCm }
        (.scalar (encodeScalar .i8 true (scalarMinInt .i8 true)))) ∧
    (¬ PureStdlibResultV2 (uncheckedStrideOffsetBody .i8)
        { args := [.scalar (mkUint .i8 200),
                   .scalar (mkUint .i8 8),
                   .scalar (mkUint .i8 8)],
          callerMem := emptyCm }
        (.scalar (mkUint .i8 8))) := by
  refine ⟨?_, ?_, ?_, ?_,
    not_pureStdlibResultV2_of_ub canary_sysrootNum_overflow_ub.1 _,
    not_pureStdlibResultV2_of_ub canary_sysrootNum_overflow_ub.2.2.2.2.2.1 _,
    not_pureStdlibResultV2_of_ub
      canary_sysrootNum_overflow_ub.2.2.2.2.2.2.2 _⟩
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      canary_sysrootNum_operational.2.2.2.1 hBad
    injection hEq with hSv
    have hDec := congrArg decodeScalar hSv
    rw [decodeScalar_encodeScalar, decodeScalar_encodeScalar,
      specWrapInt_eq_self_of_inBounds (scalarInBounds_zero .i32 false),
      specWrapInt_eq_self_of_inBounds ⟨by decide, by decide⟩] at hDec
    cases hDec
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      canary_sysrootNum_operational.2.2.2.2.2.2.1 hBad
    injection hEq with hSv
    have hDec := congrArg decodeScalar hSv
    rw [decodeScalar_encodeScalar, decodeScalar_encodeScalar,
      specWrapInt_eq_self_of_inBounds (scalarInBounds_min .i8 true),
      specWrapInt_eq_self_of_inBounds (scalarInBounds_zero .i8 true)] at hDec
    exact (by decide : scalarMinInt .i8 true ≠ 0) hDec
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      canary_sysrootNum_operational.2.2.2.2.2.2.2.2.2.1 hBad
    injection hEq with hSv
    have hVal : uintVal (mkUint .i32 123) = uintVal (mkUint .i32 124) :=
      congrArg uintVal hSv
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)] at hVal
    cases hVal
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      canary_sysrootNum_operational.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hBad
    injection hEq with hSv
    have hVal : uintVal (mkUint .isize 192) = uintVal (mkUint .isize 193) :=
      congrArg uintVal hSv
    rw [uintVal_mkUint, uintVal_mkUint,
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide),
      Anneal.InitLemmas.nat_mod_eq_of_lt (by decide)] at hVal
    cases hVal

private theorem ptrMemResultV2_mem_unique {b : Body} {q : Query}
    {v1 v2 : Val} {cm1 cm2 : CallerMemory}
    (h1 : PtrMemResultV2 b q v1 cm1) (h2 : PtrMemResultV2 b q v2 cm2) :
    cm1 = cm2 := by
  let ⟨hWf1, hBeh1, _⟩ := h1
  let ⟨_, hBeh2, _⟩ := h2
  let ⟨⟨s0, hInit, _⟩, _⟩ := hWf1
  unfold BehaviorV2 ReachesResultV2 at hBeh1 hBeh2
  rw [hInit] at hBeh1 hBeh2
  let ⟨s1, hR1, hD1⟩ := hBeh1
  let ⟨s2, hR2, hD2⟩ := hBeh2
  have hOut : TerminalOut.returned ⟨v1, cm1⟩ =
      TerminalOut.returned ⟨v2, cm2⟩ :=
    reachesV2Head_det_done (reachesV2_to_head hR1) hD1
      (reachesV2_to_head hR2) hD2
  injection hOut with hRet
  injection hRet

/-- Unaligned mutable 8-byte caller allocation `[1..8]` at `allocId = 1`. -/
@[expose] def pmBufA : Allocation :=
  { allocId := 1
    bytes := [.init 1 none, .init 2 none, .init 3 none, .init 4 none,
      .init 5 none, .init 6 none, .init 7 none, .init 8 none]
    alignLog2 := 0
    mutability := .mut
    live := true }

/-- Four-byte-aligned mutable zeroed 8-byte allocation at `allocId = 2`. -/
@[expose] def pmBufB : Allocation :=
  { allocId := 2
    bytes := List.replicate 8 (.init 0 none)
    alignLog2 := 2
    mutability := .mut
    live := true }

@[expose] def pmCm : CallerMemory := ⟨[pmBufA, pmBufB]⟩

theorem pmCm_valid : validCallerMemory pmCm = true := by
  unfold pmCm validCallerMemory allocIdsValid isizeMaxBytes
  decide

/-- Read-only 4-byte caller allocation at `allocId = 1` for write-UB tests. -/
@[expose] def pmSharedCm : CallerMemory :=
  ⟨[{ allocId := 1
      bytes := [.init 10 none, .init 20 none, .init 30 none, .init 40 none]
      alignLog2 := 0
      mutability := .shared
      live := true }]⟩

theorem pmSharedCm_valid : validCallerMemory pmSharedCm = true := by
  unfold pmSharedCm validCallerMemory allocIdsValid isizeMaxBytes
  decide

/-- Positive and boundary operational canaries for `Anneal.Stdlib.PtrMemory`
(`is_aligned`, unaligned `u32` `read_unaligned`, `write_unaligned`,
two-step `unalignedWriteRead`, `copy_nonoverlapping`,
`copy_from_nonoverlapping`, and zero-byte null copy). -/
theorem canary_ptrMemory_helpers :
    PureStdlibResultV2 (ptrIsAlignedBody .shared (.int .i32 false))
      { args := [.ptr ⟨some 2, 4, .isize⟩], callerMem := pmCm }
      (.bool true) ∧
    PureStdlibResultV2 (ptrIsAlignedBody .shared (.int .i32 false))
      { args := [.ptr ⟨some 2, 1, .isize⟩], callerMem := pmCm }
      (.bool false) ∧
    PureStdlibResultV2 (ptrReadUnalignedBody .shared (.int .i32 false))
      { args := [.ptr ⟨some 1, 1, .isize⟩], callerMem := pmCm }
      (.scalar (mkUint .i32 84148994)) ∧
    PtrMemResultV2 (ptrWriteUnalignedBody (.int .i32 false))
      { args := [.ptr ⟨some 1, 1, .isize⟩, .scalar (mkUint .i32 0x12345678)],
        callerMem := pmCm }
      .unit
      ⟨replaceAllocation
        (specReplaceBytesAlloc pmBufA 1
          ((encodeUInt profileV2TargetEndian 4
            (mkUint .i32 0x12345678).bits.toNat).map
            (fun b => AllocByte.init b none)))
        pmCm.allocations⟩ ∧
    PtrMemResultV2 (unalignedWriteReadBody (.int .i32 false))
      { args := [.ptr ⟨some 1, 3, .isize⟩, .scalar (mkUint .i32 0x01020304)],
        callerMem := pmCm }
      (.scalar (mkUint .i32 0x01020304))
      ⟨replaceAllocation
        (specReplaceBytesAlloc pmBufA 3
          ((encodeUInt profileV2TargetEndian 4
            (mkUint .i32 0x01020304).bits.toNat).map
            (fun b => AllocByte.init b none)))
        pmCm.allocations⟩ ∧
    PtrMemResultV2 (ptrCopyNonoverlappingBody .shared (.int .i8 false))
      { args := [.ptr ⟨some 1, 2, .isize⟩, .ptr ⟨some 2, 1, .isize⟩,
          .scalar (mkUint .isize 3)],
        callerMem := pmCm }
      .unit
      ⟨replaceAllocation
        (specReplaceBytesAlloc pmBufB 1 ((pmBufA.bytes.drop 2).take 3))
        pmCm.allocations⟩ ∧
    PtrMemResultV2 (ptrCopyFromNonoverlappingBody (.int .i8 false))
      { args := [.ptr ⟨some 2, 4, .isize⟩, .ptr ⟨some 1, 0, .isize⟩,
          .scalar (mkUint .isize 3)],
        callerMem := pmCm }
      .unit
      ⟨replaceAllocation
        (specReplaceBytesAlloc pmBufB 4 ((pmBufA.bytes.drop 0).take 3))
        pmCm.allocations⟩ ∧
    execCoreContractOpInfallible (entryMemoryWithCaller pmCm)
        (.ptrCopyNonoverlapping .shared (.int .i32 false))
        [(.rawPtr .shared (.int .i32 false), .ptr ⟨none, 0, .isize⟩),
         (.rawPtr .mut (.int .i32 false), .ptr ⟨none, 0, .isize⟩),
         (.int .isize false, .scalar (mkUint .isize 0))] .unit =
      .ok (.unit, entryMemoryWithCaller pmCm) := by
  have hAlTrue : specAlignedTo (4 : UInt64).toNat 2 = true := rfl
  have hAlFalse : specAlignedTo (1 : UInt64).toNat 2 = false := rfl
  have hRdVal :
      decodeUInt profileV2TargetEndian [2, 3, 4, 5] = 84148994 := rfl
  have hRdDec :
      (⟨.i32, false, BitVec.ofNat 128
          (decodeUInt profileV2TargetEndian [2, 3, 4, 5])⟩ : ScalarVal) =
        mkUint .i32 84148994 := by
    rw [hRdVal]; rfl
  have hMod3 : (truncateBits .isize (mkUint .isize 3).bits).toNat = 3 := by
    change uintVal (mkUint .isize 3) = 3
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by
      change 3 < Nat.pow 2 64; exact Nat.le_of_ble_eq_true rfl)]
  have hAlExecT := ptrIsAligned_prov_exec pmCm .shared (.int .i32 false)
    ⟨some 2, 4, .isize⟩ 2 pmBufB ⟨4, 2⟩ pmCm_valid rfl rfl rfl rfl rfl rfl
    rfl (by decide)
  rw [hAlTrue] at hAlExecT
  have hAlExecF := ptrIsAligned_prov_exec pmCm .shared (.int .i32 false)
    ⟨some 2, 1, .isize⟩ 2 pmBufB ⟨4, 2⟩ pmCm_valid rfl rfl rfl rfl rfl rfl
    rfl (by decide)
  rw [hAlFalse] at hAlExecF
  have hRdExec := ptrReadUnaligned_int_exec pmCm .shared .i32 false
    ⟨some 1, 1, .isize⟩ 1 pmBufA [2, 3, 4, 5] pmCm_valid rfl rfl rfl rfl
    (by decide) rfl rfl
  rw [hRdDec] at hRdExec
  exact ⟨hAlExecT, hAlExecF, hRdExec,
    ptrWriteUnaligned_int_exec pmCm .i32 false ⟨some 1, 1, .isize⟩ 1 pmBufA
      (mkUint .i32 0x12345678) pmCm_valid rfl (checkValV2_mkUint .i32 _)
      rfl rfl rfl rfl (by decide),
    unalignedWriteRead_int_exec pmCm .i32 false ⟨some 1, 3, .isize⟩ 1 pmBufA
      (mkUint .i32 0x01020304) pmCm_valid rfl (checkValV2_mkUint .i32 _)
      rfl rfl rfl rfl (by decide),
    ptrCopyNonoverlapping_exec pmCm .shared (.int .i8 false) ⟨1, 0⟩
      ⟨some 1, 2, .isize⟩ ⟨some 2, 1, .isize⟩ 1 2 pmBufA pmBufB
      (mkUint .isize 3) 3 pmCm_valid rfl rfl rfl rfl rfl rfl
      (checkValV2_mkUint .isize 3) hMod3.symm rfl
      (by change 3 * 1 < Nat.pow 2 63; exact Nat.le_of_ble_eq_true rfl)
      (by decide)
      rfl rfl (Or.inl (by decide)) rfl rfl (by decide) rfl rfl rfl rfl rfl
      (by decide) rfl,
    ptrCopyFromNonoverlapping_exec pmCm (.int .i8 false) ⟨1, 0⟩
      ⟨some 1, 0, .isize⟩ ⟨some 2, 4, .isize⟩ 1 2 pmBufA pmBufB
      (mkUint .isize 3) 3 pmCm_valid rfl rfl rfl rfl rfl rfl
      (checkValV2_mkUint .isize 3) hMod3.symm rfl
      (by change 3 * 1 < Nat.pow 2 63; exact Nat.le_of_ble_eq_true rfl)
      (by decide)
      rfl rfl (Or.inl (by decide)) rfl rfl (by decide) rfl rfl rfl rfl rfl
      (by decide) rfl,
    coreCall_ptrCopyNonoverlapping_zero_null_ok (m := entryMemoryWithCaller pmCm)
      rfl rfl rfl⟩

private theorem pm_list_map_len {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (pm_list_map_len f rest)

/-- Negative soundness, UB, and fail-closed witnesses for
`Anneal.Stdlib.PtrMemory`: wrong unaligned read/write outcomes are refutable,
insufficient allocation alignment and byte provenance fail closed with
`.error .unsupported`, and null reads, readonly writes, and overlapping copies
fault with `.fault .undefined` (`¬ WellFormedV2`). -/
theorem canary_ptrMemory_negative :
    (¬ PureStdlibResultV2 (ptrReadUnalignedBody .shared (.int .i32 false))
      { args := [.ptr ⟨some 1, 1, .isize⟩], callerMem := pmCm }
      (.scalar (mkUint .i32 0))) ∧
    (¬ PtrMemResultV2 (ptrWriteUnalignedBody (.int .i32 false))
      { args := [.ptr ⟨some 1, 1, .isize⟩, .scalar (mkUint .i32 0x12345678)],
        callerMem := pmCm }
      .unit pmCm) ∧
    (execCoreCallOp (entryMemoryWithCaller pmCm)
        (.ptrIsAligned .shared (.int .i32 false))
        [(.rawPtr .shared (.int .i32 false), .ptr ⟨some 1, 0, .isize⟩)]
        .bool = .error .unsupported) ∧
    (¬ WellFormedV2 (stdlibProg (ptrReadUnalignedBody .shared (.int .i32 false)))
      { args := [.ptr ⟨none, 0, .isize⟩], callerMem := pmCm }) ∧
    (¬ WellFormedV2 (stdlibProg (ptrWriteUnalignedBody (.int .i32 false)))
      { args := [.ptr ⟨some 1, 0, .isize⟩, .scalar (mkUint .i32 42)],
        callerMem := pmSharedCm }) ∧
    (¬ WellFormedV2
      (stdlibProg (ptrCopyNonoverlappingBody .mut (.int .i8 false)))
      { args := [.ptr ⟨some 1, 0, .isize⟩, .ptr ⟨some 1, 2, .isize⟩,
          .scalar (mkUint .isize 4)],
        callerMem := pmCm }) ∧
    (execCoreCallOp
        { nextAllocId := 2
          allocations :=
            [{ allocId := 1
               bytes := [.init 1 (some 1), .init 2 none, .init 3 none, .init 4 none]
               alignLog2 := 0, mutability := .mut, live := true }] }
        (.ptrReadUnaligned .shared (.int .i32 false))
        [(.rawPtr .shared (.int .i32 false), .ptr ⟨some 1, 0, .isize⟩)]
        (.int .i32 false) = .error .unsupported) ∧
    (execCoreContractOpInfallible
        { nextAllocId := 3
          allocations :=
            [{ allocId := 1
               bytes := [.init 1 (some 1), .init 2 none, .init 3 none, .init 4 none]
               alignLog2 := 0, mutability := .mut, live := true }, pmBufB] }
        (.ptrCopyNonoverlapping .shared (.int .i8 false))
        [(.rawPtr .shared (.int .i8 false), .ptr ⟨some 1, 0, .isize⟩),
         (.rawPtr .mut (.int .i8 false), .ptr ⟨some 2, 0, .isize⟩),
         (.int .isize false, .scalar (mkUint .isize 4))]
        .unit = .error .unsupported) := by
  have hMod4 : (truncateBits .isize (mkUint .isize 4).bits).toNat = 4 := by
    change uintVal (mkUint .isize 4) = 4
    rw [uintVal_mkUint, Anneal.InitLemmas.nat_mod_eq_of_lt (by
      change 4 < Nat.pow 2 64; exact Nat.le_of_ble_eq_true rfl)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hBad
    have hEq := pureStdlibResultV2_ret_unique
      canary_ptrMemory_helpers.2.2.1 hBad
    injection hEq with hSc
    have hNe : (mkUint .i32 84148994).bits.toNat ≠
        (mkUint .i32 0).bits.toNat := by decide
    exact hNe (congrArg (fun x : ScalarVal => x.bits.toNat) hSc)
  · intro hBad
    have hEq := ptrMemResultV2_mem_unique
      canary_ptrMemory_helpers.2.2.2.1 hBad
    have hAllocs := congrArg CallerMemory.allocations hEq
    let wrote :=
      (encodeUInt profileV2TargetEndian 4
        (mkUint .i32 0x12345678).bits.toNat).map
        (fun b => AllocByte.init b none)
    have hWroteLen : wrote.length = 4 := by
      let f : UInt8 → AllocByte := fun b => AllocByte.init b none
      change ((encodeUInt profileV2TargetEndian 4
        (mkUint .i32 0x12345678).bits.toNat).map f).length = 4
      rw [pm_list_map_len f, Anneal.MirWp.LeBytesBridge.encodeUInt_length]
    change (specReplaceBytesAlloc pmBufA 1 wrote) :: [pmBufB] =
      [pmBufA, pmBufB] at hAllocs
    injection hAllocs with hA' _
    have hBytes := congrArg Allocation.bytes hA'
    have hSlice := congrArg (fun bs => (bs.drop 1).take 4) hBytes
    dsimp only [specReplaceBytesAlloc] at hSlice
    rw [← hWroteLen, specWriteSlice_readBack pmBufA.bytes wrote 1 (by
      rw [hWroteLen]; decide)] at hSlice
    have hB0 := congrArg (fun bs => match bs with
      | AllocByte.init x _ :: _ => x.toNat
      | _ => 0) hSlice
    have hLhs : (match wrote with
      | AllocByte.init x _ :: _ => x.toNat
      | _ => 0) = 120 := rfl
    have hRhs : (match (pmBufA.bytes.drop 1).take 4 with
      | AllocByte.init x _ :: _ => x.toNat
      | _ => 0) = 2 := rfl
    rw [hWroteLen, hLhs, hRhs] at hB0
    cases hB0
  · exact coreCall_ptrIsAligned_insufficientAlign_err rfl rfl rfl rfl
      (by decide) rfl rfl (by decide)
  · exact (ptrReadUnaligned_null_ub pmCm .shared .i32 false pmCm_valid).2
  · exact (ptrWriteUnaligned_readonly_ub pmSharedCm .i32 false
      ⟨some 1, 0, .isize⟩ 1 _ (mkUint .i32 42) pmSharedCm_valid rfl
      (checkValV2_mkUint .i32 42) rfl rfl rfl rfl (by decide)).2
  · exact (ptrCopyNonoverlapping_overlap_ub pmCm .mut (.int .i8 false) ⟨1, 0⟩
      1 0 2 (mkUint .isize 4) 4 pmCm_valid rfl rfl rfl rfl
      (checkValV2_mkUint .isize 4) hMod4.symm rfl
      (by change 4 * 1 < Nat.pow 2 63; exact Nat.le_of_ble_eq_true rfl)
      (by decide)
      (by decide)).2
  · exact coreCall_ptrReadUnaligned_prov_err rfl rfl rfl rfl (by decide) rfl
  · exact coreCall_ptrCopyNonoverlapping_prov_err rfl rfl rfl rfl
      (checkValV2_mkUint .isize 4) hMod4.symm rfl
      (by change 4 * 1 < Nat.pow 2 63; exact Nat.le_of_ble_eq_true rfl)
      (by decide)
      rfl rfl (Or.inl (by decide)) rfl rfl (by decide) rfl rfl

end Anneal.Stdlib.Canaries

end
