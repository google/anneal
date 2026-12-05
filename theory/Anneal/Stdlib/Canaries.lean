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

public section

namespace Anneal.Stdlib.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.Option Anneal.Stdlib.Result
open Anneal.Stdlib.Ord Anneal.Stdlib.Num Anneal.Stdlib.Range

/-!
# Concrete Operational Canaries (`Anneal.Stdlib.Canaries`)

Positive and boundary concrete witnesses exercising every Tier-1 hand-written
stdlib MIR model directly through `execProgV2` (`Option`, `Result`, `Ord`,
`u32`/`u64`/`usize` arithmetic, and `Range::contains`).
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

end Anneal.Stdlib.Canaries

end
