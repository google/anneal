-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.AllocContracts
import AllocContractsSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.AllocContracts`

Direct-call negative refutations decoupled from `Boundary.lean` and
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Refutation-local `Except` projection over `CoreCallOutcome`, mapping
`.panicked` to `corePanicTrap`. -/
private noncomputable def coreOutcomeToExcept :
    CoreCallOutcome → Except FaultKind (Val × MemoryState)
  | .ok v m => .ok (v, m)
  | .panicked => .error corePanicTrap
  | .fault k => .error k

/-- Refutation-local `Except` projection over `execCoreContractOpOutcome`. -/
private noncomputable def execCoreContractOp (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind (Val × MemoryState) :=
  coreOutcomeToExcept (execCoreContractOpOutcome m op args dstTy)

/-- Helper memory holding a live outer `&u32` slot (allocId 2) pointing to a
live initialized `u32` (allocId 1, value `7`) and a second outer slot
(allocId 3) pointing to a dead `u32` allocation (allocId 4). -/
private noncomputable def nestedU32Mem : MemoryState :=
  let liveInnerPtrBytes : List AllocByte :=
    [.init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1),
     .init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1)]
  let deadInnerPtrBytes : List AllocByte :=
    [.init 0 (some 4), .init 0 (some 4), .init 0 (some 4), .init 0 (some 4),
     .init 0 (some 4), .init 0 (some 4), .init 0 (some 4), .init 0 (some 4)]
  { allocations := [
      { allocId := 1, alignLog2 := 2, mutability := .shared,
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none],
        live := true },
      { allocId := 2, alignLog2 := 3, mutability := .mut,
        bytes := liveInnerPtrBytes, live := true },
      { allocId := 3, alignLog2 := 3, mutability := .shared,
        bytes := deadInnerPtrBytes, live := true },
      { allocId := 4, alignLog2 := 2, mutability := .shared,
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none],
        live := false }
    ],
    nextAllocId := 5 }



/-! ## Profile v2 Drop Glue

Heap buffers for the `Vec`/`Box` drop-glue guards: allocation `1` holds a
4-byte `Vec<u8>` buffer, `2` a 2-byte buffer, and `3` a 1-byte `Box<u8>`
pointee. Allocation `4` is a 24-byte stack slot for an indirect `Vec<u8>`
local or a `&mut Vec<u8>` pointee. -/

noncomputable def dropHeap (aid : AllocId) (n : Nat) : Allocation :=
  { allocId := aid, alignLog2 := 0, mutability := .mut,
    bytes := List.replicate n (.init 7 none) }

noncomputable def dropStack : Allocation :=
  { allocId := 4, alignLog2 := 3, mutability := .mut,
    bytes := List.replicate 24 .uninit }

noncomputable def dropMem : MemoryState :=
  { nextAllocId := 5,
    allocations := [dropHeap 1 4, dropHeap 2 2, dropHeap 3 1, dropStack] }

noncomputable def dropU8 : MirTy := .int .i8 false

noncomputable def dropVec1 : Val := .vec ⟨some 1, 0, .isize⟩ 4 4

noncomputable def dropVec2 : Val := .vec ⟨some 2, 0, .isize⟩ 2 1

/-- Liveness of allocations `a` and `b` after a drop-glue run. -/
noncomputable def dropLive (r : Except FaultKind MemoryState) (a b : AllocId) :
    Except FaultKind (Option Bool × Option Bool) :=
  r.map (fun m =>
    ((findAllocation a m.allocations).map (·.live),
      (findAllocation b m.allocations).map (·.live)))

/-- Guard `alloc_v2_drop_vec_retire`: dropping a `Vec<u8>` with a nonzero
capacity frees its buffer, so pointers into it dangle afterwards. -/
theorem refute_alloc_v2_drop_vec_retire :
    dropLive (dropGlueV2 dropMem (.vec dropU8) dropVec1) 1 2 =
      .ok (some false, some true) := rfl

/-- Guard `alloc_v2_drop_box_retire`: dropping a non-zero-sized `Box<u8>`
frees its allocation. -/
theorem refute_alloc_v2_drop_box_retire :
    dropLive (dropGlueV2 dropMem (.box dropU8)
      (.boxPtr ⟨some 3, 0, .isize⟩ none)) 3 1 = .ok (some false, some true) :=
    rfl

/-- Guard `alloc_v2_drop_vec_valid`: dropping a `Vec` handle whose capacity
disagrees with its buffer (8 elements claimed, 4 bytes allocated) faults with
`.undefined` instead of freeing the buffer. -/
theorem refute_alloc_v2_drop_vec_valid :
    dropLive (dropGlueV2 dropMem (.vec dropU8) (.vec ⟨some 1, 0, .isize⟩ 8 4))
      1 2 = .error .undefined := rfl

/-- Guard `alloc_v2_drop_box_valid`: dropping a `Box<u8>` whose allocation is
not one `u8` (allocation `2` holds 2 bytes) faults with `.undefined`. -/
theorem refute_alloc_v2_drop_box_valid :
    dropLive (dropGlueV2 dropMem (.box dropU8)
      (.boxPtr ⟨some 2, 0, .isize⟩ none)) 2 1 = .error .undefined := rfl

/-- Guard `alloc_v2_drop_fields`: a tuple drops every field in order, so both
`Vec` buffers of `(Vec<u8>, Vec<u8>)` are freed. -/
theorem refute_alloc_v2_drop_fields :
    dropLive (dropGlueV2 dropMem (.tuple [.vec dropU8, .vec dropU8])
      (.tuple [dropVec1, dropVec2])) 1 2 = .ok (some false, some false) := rfl

/-- Guard `alloc_v2_drop_array_elems`: an array with drop glue drops every
element (checked on `dropGlueV2` directly; no admitted local type is an array
of `Vec`s yet). -/
theorem refute_alloc_v2_drop_array_elems :
    dropLive (dropGlueV2 dropMem (.array (.vec dropU8) 2)
      (.array [dropVec1, dropVec2])) 1 2 = .ok (some false, some false) := rfl

/-- Guard `alloc_v2_drop_shape_mismatch_refused`: dropping a value whose shape
does not match a type with drop glue (a scalar as a `Vec<u8>`) faults with
`.unsupported` instead of skipping the glue. -/
theorem refute_alloc_v2_drop_shape_mismatch_refused :
    dropLive (dropGlueV2 dropMem (.vec dropU8) (.scalar ⟨.i8, false, 0⟩)) 1 2 =
      .error .unsupported := rfl

/-- Guard `alloc_v2_drop_option_some`: dropping `Some(v)` of an
`Option<Vec<u8>>` drops `v` and frees its buffer. -/
theorem refute_alloc_v2_drop_option_some :
    dropLive (dropGlueV2 dropMem (.option (.vec dropU8))
      (.optionVal (some dropVec1))) 1 2 = .ok (some false, some true) := rfl

/-- `struct Node { v: u8, next: Option<Box<Node>> }`: 16 bytes, `next` at 0
and `v` at 8. -/
noncomputable def drNodeTy : MirTy :=
  .recAdt 71 (.struct_ ⟨71, 16, 3, [8, 0]⟩ [dropU8, .option (.box (.recSelf 71))])

/-- The `Node` with `v` and a `next` box to allocation `next`. -/
noncomputable def drNode (v : Nat) (next : Option AllocId) : Val :=
  .tuple [.scalar ⟨.i8, false, BitVec.ofNat 128 v⟩,
    .optionVal (next.map fun a => .boxPtr ⟨some a, 0, .isize⟩ none)]

/-- A heap allocation `aid` holding `drNode v next`. -/
noncomputable def drNodeAlloc (aid : AllocId) (v : Nat) (next : Option AllocId) :
    Allocation :=
  { allocId := aid, alignLog2 := 3, mutability := .mut,
    bytes :=
      match encodeValV2 profileV2TargetEndian drNodeTy (drNode v next) with
      | .ok bs => bs
      | .error _ => [] }

/-- Allocation 6 is a `Node` whose `next` owns allocation 5, the last
`Node`. -/
noncomputable def drChainMem : MemoryState :=
  { nextAllocId := 7, allocations := [drNodeAlloc 5 2 none, drNodeAlloc 6 1 (some 5)] }

/-- Guards `alloc_v2_rec_needs_drop`, `alloc_rec_drop_arm`,
`alloc_rec_drop_self`, and `alloc_rec_drop_box_pointee`: a self-recursive
struct has drop glue, and dropping a `Node` that owns a two-node chain frees
both nodes' buffers, inner first, instead of leaving one live. -/
theorem refute_alloc_v2_rec_needs_drop :
    dropLive (dropGlueV2 drChainMem drNodeTy (drNode 0 (some 6))) 6 5 =
      .ok (some false, some false) := rfl

/-- Guard `alloc_rec_drop_fuel`: the fuel bounds the depth of nested buffers,
and running out faults with `.unsupported` rather than skipping the glue of
the innermost buffer; enough fuel drops the whole chain. -/
theorem refute_alloc_rec_drop_fuel :
    dropLive (dropGlueFuelV2 2 drChainMem drNodeTy (drNode 0 (some 6))) 6 5 =
      .error .unsupported ∧
    dropLive (dropGlueFuelV2 3 drChainMem drNodeTy (drNode 0 (some 6))) 6 5 =
      .ok (some false, some false) :=
  ⟨rfl, rfl⟩

/-- `struct Tree { v: u8, kids: Vec<Tree> }`: 32 bytes, `kids` at 0 and `v`
at 24. -/
noncomputable def drTreeTy : MirTy :=
  .recAdt 81 (.struct_ ⟨81, 32, 3, [24, 0]⟩ [dropU8, .vec (.recSelf 81)])

/-- Allocation 8 holds one `Tree` whose empty `kids` owns allocation 9 (a
one-element buffer); the root's `kids` owns allocation 8. -/
noncomputable def drTreeMem : MemoryState :=
  { nextAllocId := 10,
    allocations := [
      { allocId := 8, alignLog2 := 3, mutability := .mut,
        bytes :=
          match encodeValV2 profileV2TargetEndian drTreeTy
              (.tuple [.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩,
                .vec ⟨some 9, 0, .isize⟩ 1 0]) with
          | .ok bs => bs
          | .error _ => [] },
      { allocId := 9, alignLog2 := 3, mutability := .mut,
        bytes := List.replicate 32 .uninit }] }

/-- Guard `alloc_rec_drop_vec_elems`: dropping a `Tree` drops each element of
its `kids` buffer, so the child's own `kids` buffer is freed too. -/
theorem refute_alloc_rec_drop_vec_elems :
    dropLive (dropGlueV2 drTreeMem drTreeTy
      (.tuple [.scalar ⟨.i8, false, 0⟩, .vec ⟨some 8, 0, .isize⟩ 1 1])) 8 9 =
      .ok (some false, some false) := rfl

/-- Guard `alloc_resize_data_only`: `Vec::resize` on `Box` elements would copy
an owned handle, so it is `.unsupported` before any memory access. -/
theorem refute_alloc_resize_data_only :
    (match evalVecResizeOutcome emptyMemory (.box .bool) ⟨none, 8, .isize⟩ 0
        (.boxPtr ⟨some 1, 0, .isize⟩ none) with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `alloc_extend_from_slice_data_only`: `Vec::extend_from_slice` on
`Box` elements would copy owned handles, so it is `.unsupported`. -/
theorem refute_alloc_extend_from_slice_data_only :
    (match evalVecExtendFromSliceOutcome emptyMemory (.box .bool)
        ⟨none, 8, .isize⟩ ⟨none, 8, .isize⟩ 0 with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- `&Box<Box<bool>>` at allocation 1: the outer box's buffer (allocation 2)
holds an inner box pointing at the `bool` in allocation 3. -/
def boxOfBoxMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 3, mutability := .shared,
      bytes := List.replicate 8 (.init 0 (some 2)), live := true },
    { allocId := 2, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 3)), live := true },
    { allocId := 3, alignLog2 := 0, mutability := .mut,
      bytes := [.init 1 none], live := true }]
  nextAllocId := 4
}

/-- `&Box<[Box<bool>]>` at allocation 1 (pointer to allocation 2, length 1),
with allocations 2 and 3 as in `boxOfBoxMem`. -/
def boxedSliceOfBoxMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 3, mutability := .shared,
      bytes := List.replicate 8 (.init 0 (some 2)) ++
        (.init 1 none :: List.replicate 7 (.init 0 none)), live := true },
    { allocId := 2, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 3)), live := true },
    { allocId := 3, alignLog2 := 0, mutability := .mut,
      bytes := [.init 1 none], live := true }]
  nextAllocId := 4
}

/-- Guard `alloc_box_clone_data_only`: cloning a `Box<Box<bool>>` would copy
the inner owned handle, so it is `.unsupported` even though the outer box is
valid. -/
theorem refute_alloc_box_clone_data_only :
    (match evalBoxClone boxOfBoxMem (.box .bool) ⟨some 1, 0, .isize⟩ with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `alloc_box_clone_slice_data_only`: cloning a `Box<[Box<bool>]>`
would copy owned handles, so it is `.unsupported`. -/
theorem refute_alloc_box_clone_slice_data_only :
    (match evalBoxClone boxedSliceOfBoxMem (.slice (.box .bool))
        ⟨some 1, 0, .isize⟩ with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `alloc_v2_drop_owned_struct`: `dropGlueV2` drops the fields of a
`.struct_` owning heap buffers (`Vec<u8>` + `Box<u8>`), retiring both heap
allocations rather than returning `.ok m` unchanged. -/
theorem refute_step_v2_drop_owned_struct_frees_buffers :
    let structTy : MirTy := .struct_ { id := 0, size := 32, alignLog2 := 3, fieldOffsets := [0, 24] } [.vec (.int .i8 false), .box (.int .i8 false)]
    let structVal : Val := .tuple [dropVec1, .boxPtr ⟨some 3, 0, .isize⟩ none]
    (match dropGlueV2 dropMem structTy structVal with
     | .ok m' =>
       match (m'.allocations.find? (fun a => Nat.beq a.allocId 1)).map (·.live),
             (m'.allocations.find? (fun a => Nat.beq a.allocId 3)).map (·.live) with
       | some false, some false => true
       | _, _ => false
     | .error _ => false) = true :=
  rfl

/-- Guard `alloc_vec_with_capacity_zero_bytes_cap`: `Vec::<()>::with_capacity`
of `2^63` allocates nothing and stores capacity `0`, not the requested value
(which is the `None` niche of `Option<Vec<()>>`). -/
theorem refute_alloc_vec_with_capacity_zero_bytes_cap :
    (match evalVecWithCapacityOutcome emptyMemory .unit
        (UInt64.ofNat (Nat.pow 2 63)) with
     | .ok (.vec _ c _) _ => Nat.beq c.toNat 0
     | _ => false) = true :=
  rfl

/-- Guard `alloc_vec_valid_unsupported_elem`: `vecValidInMem` refuses a
`Vec<(u8, bool)>` with `.unsupported`, even though its empty dangling buffer
would otherwise pass the heap-buffer checks. -/
theorem refute_alloc_vec_valid_unsupported_elem :
    vecValidInMem MemoryState.empty false ⟨acPairTy, acDangling, 0, 0⟩ =
      .error .unsupported :=
  rfl

/-- Guard `alloc_vec_valid_zst_cap_high_bit`: `vecValidInMem` enforces
`cap < 2^63` (`RawVecInner.cap : UsizeNoHighBit`) even for ZST elements
(`Vec<()>`), rejecting `cap = 2^63` while accepting `cap = 2^63 - 1` and
`cap = 0, len = 2^63`. -/
theorem refute_alloc_vec_valid_zst_cap_high_bit :
    vecValidInMem MemoryState.empty false
        ⟨.unit, acDangling, UInt64.ofNat (Nat.pow 2 63), 0⟩ =
      .error .undefined ∧
    vecValidInMem MemoryState.empty false
        ⟨.unit, acDangling, UInt64.ofNat (Nat.pow 2 63 - 1), 0⟩ = .ok () ∧
    vecValidInMem MemoryState.empty false
        ⟨.unit, acDangling, 0, UInt64.ofNat (Nat.pow 2 63)⟩ = .ok () :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `alloc_ensure_vec_cap_zst_unbounded`: for ZST elements
(`lay.size = 0`), `ensureVecCapacityOutcome` allows `minCap < 2^64` without
mutating `self.cap` (matching `RawVecInner::capacity(0) = usize::MAX`) and
panics (`none`) at `2^64`. -/
theorem refute_alloc_ensure_vec_cap_zst_unbounded :
    ensureVecCapacityOutcome MemoryState.empty ⟨0, 0⟩
        ⟨.unit, acDangling, 0, UInt64.ofNat (Nat.pow 2 63)⟩
        (Nat.pow 2 63 + 1) =
      some (.ok (MemoryState.empty,
        ⟨.unit, acDangling, 0, UInt64.ofNat (Nat.pow 2 63)⟩)) ∧
    ensureVecCapacityOutcome MemoryState.empty ⟨0, 0⟩
        ⟨.unit, acDangling, 0, UInt64.ofNat (Nat.pow 2 64 - 1)⟩
        (Nat.pow 2 64) = none :=
  ⟨rfl, rfl⟩

/-- Guard `alloc_box_valid_unsupported_slice_elem`: `boxValidInMem` refuses
an empty `Box<[(u8, bool)]>` with `.unsupported`. -/
theorem refute_alloc_box_valid_unsupported_slice_elem :
    boxValidInMem MemoryState.empty false
        ⟨.slice acPairTy, acDangling, some 0⟩ = .error .unsupported :=
  rfl

/-- Guard `alloc_vec_grow_cap_doubled_overflow`: from capacity `2^62 + 1`,
the doubled capacity `2^63 + 2` of a `Vec<u8>` exceeds `isize::MAX` bytes,
so `vecGrowCap` fails even though `minCap = 2^62 + 2` itself fits. -/
theorem refute_alloc_vec_grow_cap_doubled_overflow :
    vecGrowCap 1 (Nat.pow 2 62 + 1) (Nat.pow 2 62 + 2) = none :=
  rfl

/-- Guard `alloc_vec_with_capacity_overflow`:
`Vec::<u64>::with_capacity(2^62)` needs `2^65` bytes, more than `isize::MAX`,
so it panics (capacity overflow) instead of allocating. -/
theorem refute_alloc_vec_with_capacity_overflow :
    (match evalVecWithCapacityOutcome MemoryState.empty (.int .i64 false)
        (UInt64.ofNat (Nat.pow 2 62)) with
     | .panicked => true
     | _ => false) = true :=
  rfl

/-- Guard `alloc_vec_with_capacity_overflow_panics`: the same capacity
overflow is a panic, which aborts under `--panic abort`, not a fault. -/
theorem refute_alloc_vec_with_capacity_overflow_panics :
    (match evalVecWithCapacityOutcome MemoryState.empty (.int .i64 false)
        (UInt64.ofNat (Nat.pow 2 62)) with
     | .fault _ => false
     | _ => true) = true :=
  rfl

/-- Guard `alloc_vec_index_oob`: indexing a `Vec<u8>` with `len = 1` at index
`1` panics, even though capacity slot `1` holds an initialized byte. -/
theorem refute_alloc_vec_index_oob :
    (match evalVecIndexOutcome (acMem [acVecHandle 2 1, acBuf [acB 7, acB 9]])
        .shared acU8Ty acVecPtr 1 with
     | .panicked => true
     | _ => false) = true :=
  rfl

/-- Guard `alloc_vec_index_oob_panics`: the same out-of-bounds index is a
panic, not a fault. -/
theorem refute_alloc_vec_index_oob_panics :
    (match evalVecIndexOutcome (acMem [acVecHandle 2 1, acBuf [acB 7, acB 9]])
        .shared acU8Ty acVecPtr 1 with
     | .fault _ => false
     | _ => true) = true :=
  rfl

/-- Guard `alloc_vec_grow_capacity_overflow_panics`: growing a `Vec<u8>` from
capacity `2^62 + 1` to `2^62 + 2` overflows the doubled capacity, which
`ensureVecCapacityOutcome` reports as a panic (`none`), not a fault. -/
theorem refute_alloc_vec_grow_capacity_overflow_panics :
    (ensureVecCapacityOutcome MemoryState.empty { size := 1, alignLog2 := 0 }
        ⟨acU8Ty, acBufPtr, UInt64.ofNat (Nat.pow 2 62 + 1),
          UInt64.ofNat (Nat.pow 2 62 + 1)⟩ (Nat.pow 2 62 + 2)).isNone =
      true :=
  rfl

/-- Guard `alloc_vec_reserve_len_overflow_panics`: reserving `2^64 - 1` more
elements on a `Vec<u8>` with `len = 1` overflows `len + additional`, which is a
capacity-overflow panic, not a fault. -/
theorem refute_alloc_vec_reserve_len_overflow_panics :
    (match evalVecReserveOutcome (acMem [acVecHandle 2 1, acBuf [acB 7, acB 9]])
        acU8Ty acVecPtr (UInt64.ofNat (Nat.pow 2 64 - 1)) with
     | .panicked => true
     | _ => false) = true :=
  rfl

/-- Guard `alloc_vec_extend_len_overflow_panics`: extending a `Vec<()>` with
`len = 1` by a `2^64 - 1`-element zero-sized slice overflows `len + srcLen`,
which is a capacity-overflow panic, not a fault. -/
theorem refute_alloc_vec_extend_len_overflow_panics :
    (match evalVecExtendFromSliceOutcome
        (acMem [{ acVecHandle 0 1 with
          bytes := (acB 1 :: List.replicate 7 (acB 0)) ++
            (acB 1 :: List.replicate 7 (acB 0)) ++
            (acB 1 :: List.replicate 7 (acB 0)) }])
        .unit acVecPtr ⟨none, 1, .isize⟩ (UInt64.ofNat (Nat.pow 2 64 - 1)) with
     | .panicked => true
     | _ => false) = true :=
  rfl

/-- Guard `alloc_retire_heap_buffer`: `Box<[u8]>::from` on a `Vec<u8>` with
`cap = 8` and `len = 2` reallocates the buffer and retires the old
allocation, so a read through the old pointer faults with `.undefined`. -/
theorem refute_alloc_retire_heap_buffer :
    (match evalBoxFromVec acStaleMem acU8Ty acBufPtr 8 2 with
     | .ok (_, m') => readBytes m' ⟨2, 0⟩ 2 0
     | .error _ => .ok []) = .error .undefined :=
  rfl

/-- A one-variant payload enum holding a `Vec<u8>`. -/
noncomputable def allocAdtVecTy : MirTy :=
  .adtEnum ⟨7, 24, 3, .isize, true, [0], 0, .i8, false, 0, 0, .single⟩
    [.struct_ ⟨71, 24, 3, [0]⟩ [.vec (.int .i8 false)]]

/-- Guard `alloc_adt_needs_drop`: a payload enum holding a `Vec` has drop
glue. -/
theorem refute_alloc_adt_needs_drop :
    tyNeedsDropV2 allocAdtVecTy = true := rfl

/-- `Result<Vec<u8>, u8>` with `rustc`'s layout: `Ok` is untagged, and `Err`
is the niche value `2^63` of the `Vec` capacity at offset 0. -/
noncomputable def drResVecTy : MirTy :=
  .adtEnum ⟨31, 24, 3, .isize, true, [0, 1], 0, .i64, false, 0,
    9223372036854775808, .niche 0 1 1 9223372036854775808⟩
    [.struct_ ⟨32, 24, 3, [0]⟩ [.vec dropU8],
     .struct_ ⟨33, 24, 3, [8]⟩ [dropU8]]

/-- `Result<u8, Vec<u8>>`: `Err` is untagged and `Ok` is the niche. -/
noncomputable def drResU8Ty : MirTy :=
  .adtEnum ⟨34, 24, 3, .isize, true, [0, 1], 0, .i64, false, 0,
    9223372036854775808, .niche 1 0 0 9223372036854775808⟩
    [.struct_ ⟨35, 24, 3, [8]⟩ [dropU8],
     .struct_ ⟨36, 24, 3, [0]⟩ [.vec dropU8]]

/-- Guard `alloc_adt_drop_active_variant`: dropping `Ok(v)` of a
`Result<Vec<u8>, u8>` drops `v` and frees its buffer. -/
theorem refute_alloc_adt_drop_active_variant :
    dropLive (dropGlueV2 dropMem drResVecTy (.adtVal 0 (.tuple [dropVec1])))
      1 2 = .ok (some false, some true) := rfl

/-- Guard `alloc_adt_drop_nth_variant`: the glue of variant 1 is the glue of
variant 1's payload, so dropping `Err(v)` of a `Result<u8, Vec<u8>>` frees
`v`'s buffer rather than running the (empty) glue of `Ok`'s `u8`. -/
theorem refute_alloc_adt_drop_nth_variant :
    dropLive (dropGlueV2 dropMem drResU8Ty (.adtVal 1 (.tuple [dropVec1])))
      1 2 = .ok (some false, some true) := rfl

/-- Anti-overreach canaries: dropping `Err(u8)` of a `Result<Vec<u8>, u8>`
touches no buffer, a variant index past the variants faults, and a payload
enum under a recursive binder drops its active variant through the fuelled
glue. -/
theorem canary_alloc_adt_drop_glue :
    dropLive (dropGlueV2 dropMem drResVecTy
      (.adtVal 1 (.tuple [.scalar ⟨.i8, false, 0⟩]))) 1 2 =
      .ok (some true, some true) ∧
    dropLive (dropGlueV2 dropMem drResVecTy (.adtVal 2 (.tuple [dropVec1])))
      1 2 = .error .unsupported ∧
    dropLive (dropGlueV2 dropMem (.recAdt 31 drResVecTy)
      (.adtVal 0 (.tuple [dropVec1]))) 1 2 = .ok (some false, some true) :=
  ⟨rfl, rfl, rfl⟩

noncomputable def dropVecEmpty : Val := .vec ⟨none, 1, .isize⟩ 0 0

/-- `dropMem` plus allocation `5`, the buffer of a one-element
`Vec<Vec<u8>>` (24 bytes), holding the handle `dropVec2`. -/
noncomputable def dropNestedMem : MemoryState :=
  let m : MemoryState :=
    { nextAllocId := 6,
      allocations := dropMem.allocations ++
        [{ allocId := 5, alignLog2 := 3, mutability := .mut,
           bytes := List.replicate 24 .uninit }] }
  match storeIndirectV2 m (.vec dropU8) ⟨5, 0⟩ dropVec2 with
  | .ok m1 => m1
  | .error _ => m

/-- Anti-overreach canaries: a double free through a tuple faults, an empty
`Vec` and a `Box<[u8]>` drop without fault, a type without drop glue and a
`None` are no-ops, and a nested `Vec<Vec<u8>>` frees the inner buffer and
then the outer one. -/
theorem canary_alloc_v2_drop_glue :
    dropLive (dropGlueV2 dropMem (.tuple [.vec dropU8, .vec dropU8])
      (.tuple [dropVec1, dropVec1])) 1 2 = .error .undefined ∧
    dropLive (dropGlueV2 dropMem (.vec dropU8) dropVecEmpty) 1 2 =
      .ok (some true, some true) ∧
    dropLive (dropGlueV2 dropMem (.box (.slice dropU8))
      (.boxPtr ⟨some 1, 0, .isize⟩ (some 4))) 1 2 =
      .ok (some false, some true) ∧
    dropLive (dropGlueV2 dropMem dropU8 (.scalar ⟨.i8, false, 0⟩)) 1 2 =
      .ok (some true, some true) ∧
    dropLive (dropGlueV2 dropMem (.option (.vec dropU8)) (.optionVal none))
      1 2 = .ok (some true, some true) ∧
    dropLive (dropGlueV2 dropNestedMem (.vec (.vec dropU8))
      (.vec ⟨some 5, 0, .isize⟩ 1 1)) 2 5 = .ok (some false, some false) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Memory after dropping `dropVec1` (allocation `1` retired). -/
noncomputable def dropMemAfterVec1 : MemoryState :=
  match dropGlueV2 dropMem (.vec dropU8) dropVec1 with
  | .ok m => m
  | .error _ => dropMem

/-- Canary: after a `Vec<u8>` is dropped, a `&[u8]` into its old buffer is
invalid, and loads through a `&u8` or `*const u8` into it fault with
`.undefined`, while the same accesses succeed before the drop. -/
theorem canary_alloc_v2_dangling_after_drop :
    refValidInMem dropMemAfterVec1 .shared (.slice dropU8)
      (.slicePtr ⟨some 1, 0, .isize⟩ 4) = .error .undefined ∧
    loadIndirectV2 dropMemAfterVec1 dropU8 ⟨1, 0⟩ = .error .undefined ∧
    refValidInMem dropMem .shared (.slice dropU8)
      (.slicePtr ⟨some 1, 0, .isize⟩ 4) = .ok () ∧
    loadIndirectV2 dropMem dropU8 ⟨1, 0⟩ =
      .ok (some (.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Canary: a zero-sized `Box<()>` and an empty `Box<[u8]>` (neither owns an
allocation) drop without fault and leave memory unchanged. -/
theorem canary_alloc_v2_drop_zst_boxes :
    dropLive (dropGlueV2 dropMem (.box .unit) (.boxPtr ⟨none, 1, .isize⟩ none))
      1 3 = .ok (some true, some true) ∧
    dropLive (dropGlueV2 dropMem (.box (.slice dropU8))
      (.boxPtr ⟨none, 1, .isize⟩ (some 0))) 1 3 =
      .ok (some true, some true) :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_zero_cap_ptr_null`: `zeroCapPtrValidInMem` rejects the null
pointer for an empty buffer, even with alignment `1`. -/
theorem refute_bytes_zero_cap_ptr_null :
    zeroCapPtrValidInMem MemoryState.empty 0 ⟨none, 0, .isize⟩ =
      .error .undefined :=
  rfl

/-- Guard `bytes_heap_buf_len_gt_cap`: `heapBufValidInMem` rejects
`len = 2 > cap = 1`, even when two initialized bytes follow the pointer. -/
theorem refute_bytes_heap_buf_len_gt_cap :
    heapBufValidInMem (acMem [acBuf [acB 7, acB 9]]) false acU8Ty acBufPtr
        1 2 = .error .undefined :=
  rfl

/-- Guard `bytes_heap_buf_dead_alloc`: `heapBufValidInMem` rejects a buffer
in a deallocated (`live = false`) allocation. -/
theorem refute_bytes_heap_buf_dead_alloc :
    heapBufValidInMem (acMem [{ acBuf [acB 7] with live := false }]) false
        acU8Ty acBufPtr 1 1 = .error .undefined :=
  rfl

/-- Guard `bytes_heap_buf_cap_oob`: `heapBufValidInMem` rejects `cap = 4`
over a 2-byte allocation, even though the `len = 1` initialized prefix is in
bounds. -/
theorem refute_bytes_heap_buf_cap_oob :
    heapBufValidInMem (acMem [acBuf [acB 7, acB 9]]) false acU8Ty acBufPtr
        4 1 = .error .undefined :=
  rfl

/-- Guard `bytes_heap_buf_uninit`: `heapBufValidInMem` rejects an
uninitialized byte inside the `len = 1` prefix of a `u8` buffer. -/
theorem refute_bytes_heap_buf_uninit :
    heapBufValidInMem (acMem [acBuf [.uninit]]) false acU8Ty acBufPtr 1 1 =
      .error .undefined :=
  rfl

/-- Guard `bytes_owned_heap_buf_size`: `ownedHeapBufValidInMem` rejects a
`cap = 2` buffer in a 4-byte allocation, whose layout the buffer could not
have been allocated with. -/
theorem refute_bytes_owned_heap_buf_size :
    ownedHeapBufValidInMem (acMem [acBuf [acB 7, acB 9, acB 1, acB 2]])
        false acU8Ty acBufPtr 2 1 = .error .undefined :=
  rfl

/-- Guard `bytes_box_pointee_slice_owned`: `boxPointeeValidInMem` requires a
`Box<[u8]>` of length `1` to own its whole allocation, so it rejects one
pointing into a 2-byte allocation. -/
theorem refute_bytes_box_pointee_slice_owned :
    boxPointeeValidInMem (acMem [acBuf [acB 7, acB 9]]) false (.slice acU8Ty)
        acBufPtr (some 1) = .error .undefined :=
  rfl

end GuardMutation
