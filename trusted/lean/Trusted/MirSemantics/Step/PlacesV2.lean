-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.State
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

/-!
# Small-Step Execution Cluster: `PlacesV2` (`Trusted.MirSemantics.Step.PlacesV2`)

Profile v2 memory, pointer-offset, projection, place-read, and rodata rules.
-/

/-!
## Profile v2 Memory, Reference, Raw-Pointer, and Core-Primitive Evaluation
-/

/-- Signed `BinOp.offset` in Profile v2: handles both non-negative and negative
`isize` element offsets inside a live allocation (failing `.undefined` on
out-of-bounds or overflow past `isize::MAX`).

`BinOp::Offset` has `ptr::offset` semantics
(`compiler/rustc_middle/src/mir/syntax.rs:1410-1411`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "* `Offset` has the same semantics as [`offset`](pointer::offset), except
>   that the second parameter may be a `usize` as well."

The interpreter computes `count * size` with an overflow check, then requires
the signed byte range to be in bounds of a live allocation
(`compiler/rustc_const_eval/src/interpret/intrinsics.rs:1034-1041`, same
pin):

> "// The offset must be in bounds starting from `ptr`.
> self.check_ptr_access_signed(
>     ptr,
>     offset_bytes,
>     CheckInAllocMsg::InboundsPointerArithmetic,
> )?;
> // This also implies that there is no overflow, so we are done.
> interp_ok(ptr.wrapping_signed_offset(offset_bytes, self))"

In `check_and_deref_ptr` (`memory.rs:531-534,546-552`), size 0 is always
accepted. Otherwise the range is `[offset, offset + size)` for `size >= 0`, or
`[offset - |size|, offset)` for `size < 0`, and it must lie within the
allocation. The non-negative case reuses `ptrAddInMem`. The negative case
checks `delta < 2^63`, provenance, liveness, `offset <= len`, and
`delta <= offset`. Both `isize` and `usize` counts (`IntWidth.isize`) are
accepted. Conservative divergences: a zero offset still requires a live
allocation, and a negative count with a zero-sized pointee and no provenance
is `.undefined`. -/
noncomputable def evalPtrOffsetV2 (mem : MemoryState) (elemSize : Nat)
    (p : PtrVal) (countVal : Val) : Except FaultKind Val :=
  match countVal with
  | .scalar sv =>
    if !IntWidth.beq sv.width .isize then
      .error .unsupported
    else
      match decodeScalar sv with
      | .ofNat n =>
        match ptrAddInMem mem elemSize p n with
        | .ok p' => .ok (.ptr p')
        | .error k => .error k
      | .negSucc k =>
        let absCount := k + 1
        let delta := absCount * elemSize
        if !Nat.blt delta isizeMaxBytes then
          .error .undefined
        else
          match p.allocId with
          | none => .error .undefined
          | some aid =>
            match findAllocation aid mem.allocations with
            | none => .error .undefined
            | some a =>
              if !a.live || !Nat.ble p.offsetBytes.toNat a.bytes.length ||
                  !Nat.ble delta p.offsetBytes.toNat then
                .error .undefined
              else
                .ok (.ptr { p with
                  offsetBytes := UInt64.ofNat (p.offsetBytes.toNat - delta) })
  | _ => .error .unsupported

/-- Promote local `localId` from `.immediate` to a stack `.indirect`
allocation in `mem` when its address is taken (`Rvalue.ref` /
`Rvalue.addressOf`), initializing stack bytes if the local holds an immediate
value.

This mirrors the interpreter's `force_allocation`, which `Rvalue::Ref` and
`Rvalue::RawPtr` both call
(`compiler/rustc_const_eval/src/interpret/place.rs:983-986,1004-1015`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "/// Ensures that a place is in memory, and returns where it is. If the place
> /// currently refers to a local that doesn't yet have a matching allocation,
> /// create such an allocation. This is essentially `force_to_memplace`.
> ...
> let mplace = self.allocate(local_layout, MemoryKind::Stack)?;
> // Preserve old value. (As an optimization, we can skip this if it
> // was uninit.)
> if !matches!(local_val, Immediate::Uninit) {
>     // We don't have to validate as we can assume the local was
>     // already valid for its type. We must not use any part of
>     // `place` here, that could be a projection to a part of the
>     // local!
>     self.write_immediate_to_mplace_no_validate(
>         local_val,
>         local_layout,
>         mplace.mplace,
>     )?;
> }"

A `.dead` local (after `StorageDead`) faults with `.undefined`. Unsized local
types fail closed. -/
noncomputable def promoteLocalToMemory (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (localId : LocalId) :
    Except FaultKind (MirTy × MemPlace × List LocalSlot × MemoryState) :=
  match getElem? bodyLocals localId, getElem? locals localId with
  | some _, some .dead => .error .undefined
  | some localTy, some (.indirect mplace) =>
    if isUnsizedTy localTy then
      .error .unsupported
    else
      .ok (localTy, mplace, locals, mem)
  | some localTy, some (.immediate optVal) =>
    match layoutOfTyV2 localTy with
    | none => .error .unsupported
    | some lay =>
      let (mem1, mplace) := allocateStack mem lay
      match optVal with
      | none =>
        match setElem? locals localId (.indirect mplace) with
        | some locals1 => .ok (localTy, mplace, locals1, mem1)
        | none => .error .unsupported
      | some v =>
        match storeIndirectV2 mem1 localTy mplace v with
        | .error k => .error k
        | .ok mem2 =>
          match setElem? locals localId (.indirect mplace) with
          | some locals1 => .ok (localTy, mplace, locals1, mem2)
          | none => .error .unsupported
  | _, _ => .error .unsupported

/-- Compute the zero-based element index for `ProjectionElem.constantIndex`
(`ConstantIndex { offset, min_length, from_end }` in
`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "The thing being indexed must be at least this long -- otherwise, the
> projection is UB.
>
> For arrays this is always the exact length."
> "If `true`, `offset` is a 1-based offset from the end of the slice.
> Always false when indexing an array."

Returns `.error .undefined` when `len < minLength` or `offset` is out of
range. -/
noncomputable def constantIndexOffset (len off minLen : Nat)
    (fromEnd : Bool) : Except FaultKind Nat :=
  if !Nat.ble minLen len then
    .error .undefined
  else if fromEnd then
    if Nat.beq off 0 || !Nat.ble off len then
      .error .undefined
    else
      .ok (len - off)
  else
    if !Nat.blt off len then
      .error .undefined
    else
      .ok off

/-- Project one tuple, range, or fixed-size array element through an immediate
`Val` in Profile v2, factored out so `projectValFieldV2`'s equation lemma
stays free of `Quot.sound`. -/
noncomputable def projectOneElemV2 (ty : MirTy) (v : Val)
    (proj : ProjectionElem) : Except FaultKind (MirTy × Val) :=
  match proj with
  | .field idx fTy =>
    match ty with
    | .tuple ts =>
      match v with
      | .tuple vs =>
        match getElem? ts idx, getElem? vs idx with
        | some elemTy, some elemVal =>
          if !MirTy.beq elemTy fTy then
            .error .unsupported
          else
            .ok (elemTy, elemVal)
        | _, _ => .error .unsupported
      | _ => .error .unsupported
    | .rangeTo (.int .isize false) =>
      match v with
      | .rangeTo e =>
        if !Nat.beq idx 0 || !MirTy.beq fTy (.int .isize false) then
          .error .unsupported
        else
          .ok (.int .isize false,
            .scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 e.toNat)⟩)
      | _ => .error .unsupported
    | .rangeFrom (.int .isize false) =>
      match v with
      | .rangeFrom s =>
        if !Nat.beq idx 0 || !MirTy.beq fTy (.int .isize false) then
          .error .unsupported
        else
          .ok (.int .isize false,
            .scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 s.toNat)⟩)
      | _ => .error .unsupported
    | .range (.int .isize false) =>
      match v with
      | .range s e =>
        if !MirTy.beq fTy (.int .isize false) then
          .error .unsupported
        else if Nat.beq idx 0 then
          .ok (.int .isize false,
            .scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 s.toNat)⟩)
        else if Nat.beq idx 1 then
          .ok (.int .isize false,
            .scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 e.toNat)⟩)
        else
          .error .unsupported
      | _ => .error .unsupported
    | .struct_ _ fs =>
      match v with
      | .tuple vs =>
        match getElem? fs idx, getElem? vs idx with
        | some elemTy, some elemVal =>
          if !MirTy.beq elemTy fTy then
            .error .unsupported
          else
            .ok (elemTy, elemVal)
        | _, _ => .error .unsupported
      | _ => .error .unsupported
    -- A recursive struct's fields have the types of its one-step unfolding,
    -- in which `Box<Self>` is the closed `Box<.recAdt id defn>`.
    | .recAdt id defn =>
      match unfoldRecV2 id defn, v with
      | .struct_ _ fs, .tuple vs =>
        match getElem? fs idx, getElem? vs idx with
        | some elemTy, some elemVal =>
          if !MirTy.beq elemTy fTy then
            .error .unsupported
          else
            .ok (elemTy, elemVal)
        | _, _ => .error .unsupported
      | _, _ => .error .unsupported
    | _ => .error .unsupported
  | .constantIndex off minLen fromEnd =>
    match ty with
    | .array elem len =>
      match v with
      | .array vs =>
        if !Nat.beq vs.length len then
          .error .unsupported
        else
          match constantIndexOffset len off minLen fromEnd with
          | .error k => .error k
          | .ok idx =>
            match getElem? vs idx with
            | some elemVal => .ok (elem, elemVal)
            | none => .error .undefined
      | _ => .error .unsupported
    | _ => .error .unsupported
  | .deref => .error .unsupported
  | .downcast _ => .error .unsupported
  | .index _ => .error .unsupported
  | .unsupported => .error .unsupported

/-- Project tuple, range, `Option` payload (`.downcast 1` then `.field 0`),
payload enum variant field (`.downcast v` then `.field i`), or fixed-size
array elements through an immediate `Val` in Profile v2. The field of a
variant other than the one the value holds is `.undefined`, as for `None`:
`rustc`'s `project_downcast` does not read the discriminant, but the MIR it
builds for a `match` downcasts only after testing it. -/
noncomputable def projectValFieldV2 (ty : MirTy) (v : Val) :
    List ProjectionElem → Except FaultKind (MirTy × Val)
  | [] => .ok (ty, v)
  | .downcast vi :: .field fi fTy :: rest =>
    match ty, v with
    | .option inner, .optionVal optV =>
      if !Nat.beq vi 1 || !Nat.beq fi 0 || !MirTy.beq inner fTy then
        .error .unsupported
      else
        match optV with
        | some innerVal => projectValFieldV2 inner innerVal rest
        | none => .error .undefined
    | _, .adtVal w p =>
      match adtVariantsV2 ty with
      | none => .error .unsupported
      | some vs =>
        match getElem? vs vi with
        | none => .error .unsupported
        | some pTy =>
          if !Nat.beq vi w then
            .error .undefined
          else
            match projectOneElemV2 pTy p (.field fi fTy) with
            | .error k => .error k
            | .ok (eTy, eV) => projectValFieldV2 eTy eV rest
    | _, _ => .error .unsupported
  | proj :: rest =>
    match projectOneElemV2 ty v proj with
    | .error k => .error k
    | .ok (elemTy, elemVal) => projectValFieldV2 elemTy elemVal rest

/-- Project a memory-backed `MirTy` along `.constantIndex` / fixed-layout
`.field` projections (`overflowPair`, `RangeTo`/`RangeFrom`, and struct fields
at their `StructLayout.fieldOffsets`), returning the leaf `MirTy` and
cumulative byte offset from the base allocation offset. -/
noncomputable def projectMemoryLayoutV2 :
    MirTy → List ProjectionElem → Except FaultKind (MirTy × Nat)
  | ty, [] => .ok (ty, 0)
  | .struct_ l fs, .field idx fTy :: rest =>
    match getElem? fs idx, getElem? l.fieldOffsets idx with
    | some elemTy, some off =>
      if !MirTy.beq elemTy fTy then
        .error .unsupported
      else
        match projectMemoryLayoutV2 elemTy rest with
        | .error k => .error k
        | .ok (leafTy, subOff) => .ok (leafTy, off + subOff)
    | _, _ => .error .unsupported
  | .recAdt id defn, .field idx fTy :: rest =>
    match unfoldRecV2 id defn with
    | .struct_ l fs =>
      match getElem? fs idx, getElem? l.fieldOffsets idx with
      | some elemTy, some off =>
        if !MirTy.beq elemTy fTy then
          .error .unsupported
        else
          match projectMemoryLayoutV2 elemTy rest with
          | .error k => .error k
          | .ok (leafTy, subOff) => .ok (leafTy, off + subOff)
      | _, _ => .error .unsupported
    | _ => .error .unsupported
  | .array elem len, .constantIndex off minLen fromEnd :: rest =>
    match layoutOfTyV2 elem with
    | none => .error .unsupported
    | some elemLay =>
      match constantIndexOffset len off minLen fromEnd with
      | .error k => .error k
      | .ok idx =>
        match projectMemoryLayoutV2 elem rest with
        | .error k => .error k
        | .ok (leafTy, subOff) => .ok (leafTy, idx * elemLay.size + subOff)
  | .tuple [.int w s, .bool], .field 0 fTy :: rest =>
    if !MirTy.beq (.int w s) fTy then
      .error .unsupported
    else
      projectMemoryLayoutV2 (.int w s) rest
  | .tuple [.int w _, .bool], .field 1 fTy :: rest =>
    if !MirTy.beq .bool fTy then
      .error .unsupported
    else
      match projectMemoryLayoutV2 .bool rest with
      | .error k => .error k
      | .ok (leafTy, subOff) => .ok (leafTy, (intLayout w).size + subOff)
  | .rangeTo (.int .isize false), .field 0 fTy :: rest
  | .rangeFrom (.int .isize false), .field 0 fTy :: rest =>
    if !MirTy.beq (.int .isize false) fTy then
      .error .unsupported
    else
      projectMemoryLayoutV2 (.int .isize false) rest
  | _, _ => .error .unsupported

/-- The byte offset of the `Some` payload within an `Option<inner>` in Profile
v2 memory, following `layoutOfTyV2` and `decodeValV2`: `0` for the niche of
`&T` and `Box<T>` (a null pointer) and of `Vec<T>` (capacity `2^63`), and the
tag size `2^align` for a direct-tag layout. `Option<bool>`, `Option<()>`, and
payloads without an `Option` layout have none.

`Option<Vec<T>>` with a zero-sized `T` remains conservatively refused here:
upstream `RawVecInner::capacity` returns `usize::MAX` for ZSTs rather than
reading `cap`, so in-place payload projection on `Option<Vec<ZST>>` is left
unsupported. -/
noncomputable def optionSomeOffsetV2 (inner : MirTy) : Option Nat :=
  match inner with
  | .ref _ _ | .box _ => some 0
  | .vec e =>
    match layoutOfTyV2 e with
    | some lay => if Nat.beq lay.size 0 then none else some 0
    | none => none
  | .bool | .unit => none
  | _ =>
    if !isOptionPayloadSupportedV2 inner then
      none
    else
      match layoutOfTyV2 inner with
      | none => none
      | some lay => some (Nat.pow 2 lay.alignLog2)

/-- Resolve a projected place in allocation `aid` whose projections may
include `Option` payload downcasts (`.downcast 1` then `.field 0`) or payload
enum variant downcasts (`.downcast v` then `.field i`), returning the leaf
type and its byte offset in `aid`. The place `ty` starts at byte
`base`, and `pre` holds the projections since `ty` not yet applied, which
`projectMemoryLayoutV2` resolves statically.

`projectMemoryLayoutV2` has no downcast: the `Some` payload exists only when
the `Option` holds `Some`. So the whole `Option` is read first
(`loadIndirectV2`), which faults on uninitialized or out-of-bounds memory, and
a `None` (or uninitialized) discriminant is `.undefined`. This is stricter
than Rust, where projecting a place does not read the discriminant, but the
MIR that `rustc` builds for a `match` downcasts only after testing it. A
payload enum likewise is read whole, and a variant other than `v` is
`.undefined`; variant `v`'s payload struct starts at the enum's first byte,
with its fields at their offsets in the enum. Any other downcast is
unsupported. -/
noncomputable def projectMemoryPlaceV2 (mem : MemoryState) (aid : AllocId) :
    Nat → MirTy → List ProjectionElem → List ProjectionElem →
      Except FaultKind (MirTy × Nat)
  | base, ty, pre, [] =>
    match projectMemoryLayoutV2 ty pre with
    | .error k => .error k
    | .ok (leafTy, off) => .ok (leafTy, base + off)
  | base, ty, pre, .downcast vi :: .field fi fTy :: rest =>
    match projectMemoryLayoutV2 ty pre with
    | .error k => .error k
    | .ok (.option inner, off) =>
      if !Nat.beq vi 1 || !Nat.beq fi 0 then .error .unsupported else
      match optionSomeOffsetV2 inner with
      | none => .error .unsupported
      | some someOff =>
        if !MirTy.beq inner fTy then
          .error .unsupported
        else
          match loadIndirectV2 mem (.option inner) ⟨aid, base + off⟩ with
          | .error k => .error k
          | .ok (some (.optionVal (some _))) =>
            projectMemoryPlaceV2 mem aid (base + off + someOff) inner [] rest
          | .ok (some (.optionVal none)) | .ok none => .error .undefined
          | .ok (some _) => .error .unsupported
    | .ok (eTy, off) =>
      match adtVariantPayloadV2 eTy vi with
      | none => .error .unsupported
      | some pTy =>
        match loadIndirectV2 mem eTy ⟨aid, base + off⟩ with
        | .error k => .error k
        | .ok (some (.adtVal w _)) =>
          if !Nat.beq w vi then
            .error .undefined
          else
            projectMemoryPlaceV2 mem aid (base + off) pTy [.field fi fTy] rest
        | .ok none => .error .undefined
        | .ok (some _) => .error .unsupported
  | base, ty, pre, p :: rest =>
    projectMemoryPlaceV2 mem aid base ty (pre ++ [p]) rest

/-- Step a static `MirTy` along a tail of field, `ConstantIndex`, and `Index`
projections. -/
noncomputable def stepProjectedTyV2 : MirTy → List ProjectionElem → Option MirTy
  | ty, [] => some ty
  | .tuple fs, .field idx fTy :: rest =>
    match getElem? fs idx with
    | some t => if MirTy.beq t fTy then stepProjectedTyV2 t rest else none
    | none => none
  | .struct_ _ fs, .field idx fTy :: rest =>
    match getElem? fs idx with
    | some t => if MirTy.beq t fTy then stepProjectedTyV2 t rest else none
    | none => none
  | .recAdt id defn, .field idx fTy :: rest =>
    match unfoldRecV2 id defn with
    | .struct_ _ fs =>
      match getElem? fs idx with
      | some t => if MirTy.beq t fTy then stepProjectedTyV2 t rest else none
      | none => none
    | _ => none
  | .rangeTo (.int .isize false), .field 0 fTy :: rest
  | .rangeFrom (.int .isize false), .field 0 fTy :: rest =>
    if MirTy.beq (.int .isize false) fTy then stepProjectedTyV2 fTy rest else none
  | .range (.int .isize false), .field idx fTy :: rest =>
    if (Nat.beq idx 0 || Nat.beq idx 1) &&
        MirTy.beq (.int .isize false) fTy then
      stepProjectedTyV2 fTy rest
    else
      none
  | .array elem _, .constantIndex _ _ _ :: rest => stepProjectedTyV2 elem rest
  | .array elem _, .index _ :: rest => stepProjectedTyV2 elem rest
  | _, _ => none

/-- Step the static `MirTy` of a dereferenced unsized slice pointee `[T]`
along a leading element projection (`Index` or `ConstantIndex`) and the
projections that follow it. -/
noncomputable def sliceProjectedTyV2 :
    MirTy → List ProjectionElem → Option MirTy
  | .slice elem, .index _ :: rest => stepProjectedTyV2 elem rest
  | .slice elem, .constantIndex _ _ _ :: rest => stepProjectedTyV2 elem rest
  | _, _ => none

/-- Resolve the static `MirTy` of a `Place` in Profile v2, supporting single-
step leading `.deref` (into a sized pointee or, followed by an element
projection, a slice), `.field`, `.constantIndex`, and `.index` projections. -/
noncomputable def placeProjectedTyV2 (bodyLocals : List MirTy)
    (place : Place) : Option MirTy :=
  match getElem? bodyLocals place.localId with
  | none => none
  | some baseTy =>
    match place.projection with
    | .deref :: rest =>
      match baseTy with
      | .ref _ pt | .rawPtr _ pt =>
        if isUnsizedTy pt then sliceProjectedTyV2 pt rest
        else stepProjectedTyV2 pt rest
      | _ => none
    | projs => stepProjectedTyV2 baseTy projs

/-- Read the `usize` index of a `ProjectionElem.index localId` projection from
local `localId`, matching `project` in
`compiler/rustc_const_eval/src/interpret/projection.rs` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "Index(local) => {
>     let layout = self.layout_of(self.tcx.types.usize)?;
>     let n = self.local_to_op(local, Some(layout))?;
>     let n = self.read_target_usize(&n)?;
>     self.project_index(base, n)?
> }"

The local must have type `usize`. A dead or uninitialized index local faults
with `.undefined` (`local_to_op` raises `DeadLocal`, and `read_target_usize`
rejects uninitialized bytes). -/
noncomputable def readIndexLocalV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (localId : LocalId) :
    Except FaultKind Nat :=
  match getElem? bodyLocals localId, getElem? locals localId with
  | some (.int .isize false), some .dead => .error .undefined
  | some (.int .isize false), some (.immediate none) => .error .undefined
  | some (.int .isize false), some (.immediate (some (.scalar sv))) =>
    if IntWidth.beq sv.width .isize && !sv.signed then
      .ok sv.bits.toNat
    else
      .error .unsupported
  | some (.int .isize false), some (.indirect mplace) =>
    match loadIndirectV2 mem (.int .isize false) mplace with
    | .ok (some (.scalar sv)) => .ok sv.bits.toNat
    | .ok none => .error .undefined
    | .ok (some _) => .error .unsupported
    | .error k => .error k
  | _, _ => .error .unsupported

/-- Prepend projection `p` to a resolved projection list. -/
noncomputable def consResolvedProjV2 (p : ProjectionElem) :
    Except FaultKind (List ProjectionElem) →
      Except FaultKind (List ProjectionElem)
  | .ok rest => .ok (p :: rest)
  | .error k => .error k

/-- Replace every `ProjectionElem.index localId` in `projs` with
`.constantIndex i (i + 1) false`, where `i` is the value of local `localId`
(`readIndexLocalV2`).

The two projections agree on every array and slice of length `len`
(`compiler/rustc_const_eval/src/interpret/projection.rs`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`): `project_index` faults when
`i >= len` ("if index >= len { ... throw_ub!(BoundsCheckFailed { len, index
}); }"), and `project_constant_index` faults when `len < i + 1` ("if n <
min_length { ... throw_ub!(BoundsCheckFailed { len: min_length, index: n
}); }") before projecting to index `offset = i`. -/
noncomputable def resolveIndexProjsV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) :
    List ProjectionElem → Except FaultKind (List ProjectionElem)
  | [] => .ok []
  | .index l :: rest =>
    match readIndexLocalV2 bodyLocals locals mem l with
    | .error k => .error k
    | .ok i =>
      consResolvedProjV2 (.constantIndex i (i + 1) false)
        (resolveIndexProjsV2 bodyLocals locals mem rest)
  | .deref :: rest =>
    consResolvedProjV2 .deref (resolveIndexProjsV2 bodyLocals locals mem rest)
  | .field idx ty :: rest =>
    consResolvedProjV2 (.field idx ty)
      (resolveIndexProjsV2 bodyLocals locals mem rest)
  | .constantIndex off minLen fromEnd :: rest =>
    consResolvedProjV2 (.constantIndex off minLen fromEnd)
      (resolveIndexProjsV2 bodyLocals locals mem rest)
  | .downcast v :: rest =>
    consResolvedProjV2 (.downcast v)
      (resolveIndexProjsV2 bodyLocals locals mem rest)
  | .unsupported :: rest =>
    consResolvedProjV2 .unsupported
      (resolveIndexProjsV2 bodyLocals locals mem rest)

/-- Resolve the element place `(*p)[i].rest` of a slice `[elem]` addressed by
the wide pointer `(p, len)`, where `projs` starts with the element projection
`.constantIndex` (after `resolveIndexProjsV2`), returning the leaf type, its
allocation, and its byte offset.

The element index must be in bounds (`constantIndexOffset`), and the whole
element must lie in bounds of a live allocation at its alignment
(`.undefined` otherwise). A provenance-free pointer (a dangling slice of
zero-sized elements) is unsupported. -/
noncomputable def sliceElemAddrV2 (mem : MemoryState) (elem : MirTy)
    (p : PtrVal) (len : Nat) :
    List ProjectionElem → Except FaultKind (MirTy × AllocId × Nat)
  | .constantIndex off minLen fromEnd :: rest =>
    match layoutOfTyV2 elem with
    | none => .error .unsupported
    | some elemLay =>
      match constantIndexOffset len off minLen fromEnd with
      | .error k => .error k
      | .ok idx =>
        match projectMemoryLayoutV2 elem rest with
        | .error k => .error k
        | .ok (leafTy, subOff) =>
          match p.allocId with
          | none => .error .unsupported
          | some aid =>
            match findAllocation aid mem.allocations with
            | none => .error .undefined
            | some a =>
              let elemOff := p.offsetBytes.toNat + idx * elemLay.size
              if !a.live || !isInBounds a elemOff elemLay.size ||
                  !isAligned a elemOff elemLay.alignLog2 then
                .error .undefined
              else
                .ok (leafTy, aid, elemOff + subOff)
  | _ => .error .unsupported

/-- Read the dereferenced slice element place `(*p)[i].rest` in Profile v2,
where `slot` holds the wide pointer of type `.ref/.rawPtr _ pt`. (`readPlaceV2`
refuses a `move` of a `.deref` place before reaching here.) -/
noncomputable def readDerefSliceV2 (locals : List LocalSlot)
    (mem : MemoryState) (pt : MirTy) (slot : LocalSlot)
    (rest : List ProjectionElem) :
    Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState) :=
  match pt with
  | .slice elem =>
    let ptrRes : Except FaultKind (Option Val) :=
      match slot with
      | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
      | .immediate optVal => .ok optVal
      | .indirect mplace => loadIndirectV2 mem (.rawPtr .shared pt) mplace
    match ptrRes with
    | .error k => .error k
    | .ok none => .error .undefined
    | .ok (some (.slicePtr p len)) =>
      match sliceElemAddrV2 mem elem p len.toNat rest with
      | .error k => .error k
      | .ok (leafTy, aid, off) =>
        match loadIndirectV2 mem leafTy ⟨aid, off⟩ with
        | .error k => .error k
        | .ok optVal => .ok (leafTy, optVal, locals, mem)
    | .ok (some _) => .error .unsupported
  | _ => .error .unsupported

/-- Read a dereferenced projected place (`*p` followed by `.constantIndex` /
`.field` projections) in Profile v2, including slice element places
`(*p)[i].rest` (`readDerefSliceV2`). Both references (`isRef = true`) and raw
pointers (`isRef = false`) require base-pointer alignment to `pt`; references
additionally require the whole enclosing pointee `pt` to be live and in bounds,
while raw pointers check liveness/bounds on the projected leaf access and, for
any non-zero projection offset, require live provenance with the offset and
leaf span in bounds even when the leaf is zero-sized.

In `rustc_const_eval` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), `project_field`
(`compiler/rustc_const_eval/src/interpret/projection.rs:200`) offsets the place
with `OffsetMode::Inbounds`:

> "base.offset_with_meta(offset, OffsetMode::Inbounds, meta, field_layout,
> self)"

`MemPlace::offset_with_meta_`
(`compiler/rustc_const_eval/src/interpret/place.rs:88-91`) dispatches
`OffsetMode::Inbounds` to `ptr_offset_inbounds`:

> "let ptr = match mode {
>     OffsetMode::Inbounds => {
>         ecx.ptr_offset_inbounds(self.ptr, offset.bytes().try_into().unwrap())?
>     }"

and `ptr_offset_inbounds`
(`compiler/rustc_const_eval/src/interpret/intrinsics.rs:1034-1039`) checks
provenance, liveness, and bounds via `check_ptr_access_signed`:

> "// The offset must be in bounds starting from `ptr`.
> self.check_ptr_access_signed(
>     ptr,
>     offset_bytes,
>     CheckInAllocMsg::InboundsPointerArithmetic,
> )?;"

which delegates to `check_and_deref_ptr` (quoted on `readBytes`), skipping
provenance, liveness, and bounds checks only when `offset_bytes == 0`. -/
noncomputable def readDerefProjectedV2 (locals : List LocalSlot)
    (mem : MemoryState) (isRef : Bool) (pt : MirTy) (slot : LocalSlot)
    (rest : List ProjectionElem) :
    Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState) :=
  if isUnsizedTy pt then
    readDerefSliceV2 locals mem pt slot rest
  else
    match layoutOfTyV2 pt with
    | none => .error .unsupported
    | some ptLay =>
      let ptrRes : Except FaultKind (Option Val) :=
        match slot with
        | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
        | .immediate optVal => .ok optVal
        | .indirect mplace => loadIndirectV2 mem (.rawPtr .shared pt) mplace
      match ptrRes with
      | .error k => .error k
      | .ok none => .error .undefined
      | .ok (some (.ptr pv)) =>
        match projectMemoryLayoutV2 pt rest with
        -- An `Option` payload downcast reads the discriminant in memory
        -- (`projectMemoryPlaceV2`); any other failure is unchanged.
        | .error k =>
          match pv.allocId with
          | none => .error k
          | some aid =>
            match projectMemoryPlaceV2 mem aid pv.offsetBytes.toNat pt [] rest with
            | .error k' => .error k'
            | .ok (leafTy, off) =>
              match layoutOfTyV2 leafTy, findAllocation aid mem.allocations with
              | none, _ => .error .unsupported
              | _, none => .error .undefined
              | some leafLay, some a =>
                if !isAligned a pv.offsetBytes.toNat ptLay.alignLog2 ||
                    (isRef && (!a.live ||
                      !isInBounds a pv.offsetBytes.toNat ptLay.size)) ||
                    (!isRef && Nat.blt 0 leafLay.size && !a.live) ||
                    !Nat.blt off (Nat.pow 2 64) then
                  .error .undefined
                else
                  -- References already checked whole-pointee liveness and
                  -- bounds above; for raw pointers, non-zero projection
                  -- offsets require live in-bounds provenance even for ZSTs.
                  match isRef with
                  | true =>
                    match loadIndirectV2 mem leafTy ⟨aid, off⟩ with
                    | .error k => .error k
                    | .ok optVal => .ok (leafTy, optVal, locals, mem)
                  | false =>
                    if (Nat.blt pv.offsetBytes.toNat off && !a.live) ||
                        (Nat.blt pv.offsetBytes.toNat off &&
                          !isInBounds a off leafLay.size) then
                      .error .undefined
                    else
                      match loadIndirectV2 mem leafTy ⟨aid, off⟩ with
                      | .error k => .error k
                      | .ok optVal => .ok (leafTy, optVal, locals, mem)
        | .ok (leafTy, subOff) =>
          match layoutOfTyV2 leafTy with
          | none => .error .unsupported
          | some leafLay =>
            match pv.allocId with
            | none =>
              let addr := pv.offsetBytes.toNat + subOff
              -- Base alignment to `ptLay.alignLog2` also guarantees leaf
              -- alignment for every non-packed `projectMemoryLayoutV2` offset.
              let badBaseAlign :=
                !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 ptLay.alignLog2)) 0
              let badRefBase :=
                isRef && (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 ptLay.size)
              let badProjOffset := Nat.blt 0 subOff
              let badLeaf :=
                !Nat.blt addr (Nat.pow 2 64) || Nat.beq addr 0 || Nat.blt 0 leafLay.size
              if badBaseAlign || badRefBase || badProjOffset || badLeaf then
                .error .undefined
              else
                match decodeValV2 profileV2TargetEndian leafTy [] with
                | .error k => .error k
                | .ok optVal => .ok (leafTy, optVal, locals, mem)
            | some aid =>
              match findAllocation aid mem.allocations with
              | none => .error .undefined
              | some a =>
                if !isAligned a pv.offsetBytes.toNat ptLay.alignLog2 ||
                    (isRef && (!a.live || !isInBounds a pv.offsetBytes.toNat ptLay.size)) ||
                    (!isRef && Nat.blt 0 leafLay.size && !a.live) ||
                    !Nat.blt (pv.offsetBytes.toNat + subOff) (Nat.pow 2 64) then
                  .error .undefined
                else
                  -- References already checked whole-pointee liveness and
                  -- bounds above; for raw pointers, non-zero projection
                  -- offsets require live in-bounds provenance even for ZSTs.
                  match isRef with
                  | true =>
                    match loadIndirectV2 mem leafTy ⟨aid, pv.offsetBytes.toNat + subOff⟩ with
                    | .error k => .error k
                    | .ok optVal => .ok (leafTy, optVal, locals, mem)
                  | false =>
                    if (Nat.blt 0 subOff && !a.live) ||
                        (Nat.blt 0 subOff &&
                          !isInBounds a pv.offsetBytes.toNat (subOff + leafLay.size)) then
                      .error .undefined
                    else
                      match loadIndirectV2 mem leafTy ⟨aid, pv.offsetBytes.toNat + subOff⟩ with
                      | .error k => .error k
                      | .ok optVal => .ok (leafTy, optVal, locals, mem)
      | .ok (some _) => .error .unsupported

/-- Per-field initialization of a tuple held directly in a local slot:
`some (vs.map some)` for an initialized immediate tuple `vs`, `some fs` for a
partially moved tuple, and `none` otherwise. -/
noncomputable def tupleSlotFields? : LocalSlot → Option (List (Option Val))
  | .immediate (some (.tuple vs)) => some (vs.map some)
  | .partialTuple fs => some fs
  | _ => none

/-- Return `true` when `projs` contains a `.downcast`. -/
noncomputable def projsHaveDowncastV2 : List ProjectionElem → Bool
  | [] => false
  | .downcast _ :: _ => true
  | _ :: rest => projsHaveDowncastV2 rest

/-- A `move` out of the field chain `l.rest` of the local `l`, with no
dereference (`move (_l.f)`, `move ((_l.f).g)`, `move ((_l.f as V).i)`), the
shape `rustc` emits for a partial move out of a struct or out of a variant of
an enum field. The local is first moved to its stack allocation
(`promoteLocalToMemory`, as taking a reference to it does; a local already
there stays put). The leaf at `rest`, whose projections may be field,
constant-index, and variant (`.downcast v` then `.field i`) ones
(`projectMemoryPlaceV2`, which reads the whole enum at a downcast and faults
with `.undefined` unless it holds `v`), is loaded (`loadIndirectV2`
validates it; an uninitialized leaf is `.undefined`, as reading a moved-out
local is).

MIR leaves open whether a move deinitializes its place (see `readPlaceV2`).
Without a downcast the leaf is deinitialized, the stricter reading: the
place is a local rather than caller memory, and a body that reads the moved
field again faults rather than reading the stale bytes. Through a downcast
the leaf is left in place, the reading Miri implements: a variant's field may
hold a niche enum's tag, and a later downcast reads the whole enum, so
deinitializing the field would make both fault. MIR never reads a moved
field again, and drop elaboration never drops an enum whole after a partial
move out of it, so leaving the bytes changes no execution of a body `rustc`
emits. The locals returned are those after the promotion. -/
noncomputable def moveLocalPlaceV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (place : Place) :
    Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState) :=
  match promoteLocalToMemory bodyLocals locals mem place.localId with
  | .error k => .error k
  | .ok (lt, mp, locals1, mem1) =>
    match projectMemoryPlaceV2 mem1 mp.allocId mp.offset lt [] place.projection
        with
    | .error k => .error k
    | .ok (leafTy, off) =>
      let leaf : MemPlace := ⟨mp.allocId, off⟩
      match loadIndirectV2 mem1 leafTy leaf with
      | .error k => .error k
      | .ok none => .error .undefined
      | .ok (some v) =>
        if projsHaveDowncastV2 place.projection then
          .ok (leafTy, some v, locals1, mem1)
        else
          match deinitIndirectV2 mem1 leafTy leaf with
          | .error k => .error k
          | .ok mem2 => .ok (leafTy, some v, locals1, mem2)

/-- Return `true` when every element of `projs` is a `.field` or a
`.downcast`. -/
noncomputable def projsFieldOrDowncastV2 : List ProjectionElem → Bool
  | [] => true
  | .field _ _ :: rest | .downcast _ :: rest => projsFieldOrDowncastV2 rest
  | _ :: _ => false

/-- A `move` out of the nested field/variant chain `(_t.idx).rest` (`rest`
non-empty, holding only `.field` and `.downcast` elements, and containing at
least one `.downcast`) of a tuple `_t` held directly in its local slot `slot`,
such as `move ((_t.1 as Some).0)` after a `match` on a tuple temporary. A
tuple has no layout, so `moveLocalPlaceV2` cannot move it to memory; the leaf
is projected from the value of field `idx` instead (`projectValFieldV2`,
which faults with `.undefined` on a variant the value does not hold), and the
tuple is left in place, as `moveLocalPlaceV2` does through a downcast. A
nested non-downcast tuple move (`move ((_t.0).1)`) fails closed with
`.unsupported` because `LocalSlot.partialTuple` tracks only top-level field
initialization and cannot deinitialize a single sub-field without falsely
faulting sibling sub-fields. -/
noncomputable def moveTuplePathV2 (locals : List LocalSlot)
    (mem : MemoryState) (fs : List (Option Val))
    (ts : List MirTy) (idx : Nat) (fTy : MirTy)
    (rest : List ProjectionElem) :
    Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState) :=
  if !projsFieldOrDowncastV2 rest then
    .error .unsupported
  else if !projsHaveDowncastV2 rest then
    .error .unsupported
  else
    match getElem? ts idx, getElem? fs idx with
    | some elemTy, some (some elemVal) =>
      if !MirTy.beq elemTy fTy then
        .error .unsupported
      else
        match projectValFieldV2 elemTy elemVal rest with
        | .error k => .error k
        | .ok (leafTy, leafVal) =>
          .ok (leafTy, some leafVal, locals, mem)
    | some _, some none => .error .undefined
    | _, _ => .error .unsupported

/-- Read a projected `Place` in Profile v2, supporting unprojected locals,
immediate tuple/range/array `.field`/`.constantIndex` projections, and `.deref`
(optionally followed by sub-projections) on sized references and raw pointers.
`isMove` additionally deinitializes unprojected locals (and memory slots for
indirect stack moves). A `move` of a `.deref` place fails closed with
`.unsupported`. Projections of an `.indirect` local resolve with
`projectMemoryPlaceV2`, as those of a deref place do, so an `Option` payload
downcast (`(x as Some).0`) reads the whole `Option` first.

A `move` of a single-level `.field` of a tuple held directly in a local
deinitializes only that field, leaving the local as a
`LocalSlot.partialTuple`. Rustc emits this shape under `-Coverflow-checks=yes`:
`assert(!move (_t.1: bool))` followed by `_r = move (_t.0: T)` on an
overflow pair `_t`. The moved field takes its `liveUninitSlot` value, as a
moved unprojected local does, so reading it again faults with `.undefined`
unless it is zero-sized. Reading a partially moved tuple as a whole also
faults with `.undefined`. Once every field is uninitialized the slot is
`.immediate none` again, the state a whole-tuple move leaves. MIR leaves open
whether a move deinitializes its place (see below), but the tuple is a local
rather than caller memory, so a body that never reads the moved field again,
as every verified body must, behaves the same under either reading. A move
out of a nested field chain of such a tuple is `moveTuplePathV2`. Every other
move out of a field chain of a local (a field of a struct local, a nested
field, or a field of a local already in memory) is `moveLocalPlaceV2`, which
moves the field out of the local's stack allocation.

The deref case follows the Reference
(`src/behavior-considered-undefined.md:26-28`, `rust-lang/reference`
`ad35aca481751a06afeb23820a672b0f3b11a476`):

> "* Accessing (loading from or storing to) a place that is [dangling] or
>   [based on a misaligned pointer]."

The interpreter turns `*p` into a place aligned for the pointee type
(`deref_pointer`), and `get_place_alloc` checks bounds and liveness before
alignment (`compiler/rustc_const_eval/src/interpret/place.rs:490-497`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "let (size, _align) = self
>     .size_and_align_of_val(mplace)?
>     .unwrap_or((mplace.layout.size, mplace.layout.align.abi));
> // We check alignment separately, and *after* checking everything else.
> // If an access is both OOB and misaligned, we want to see the bounds error.
> let a = self.get_ptr_alloc(mplace.ptr(), size)?;
> self.check_misalign(mplace.mplace.misaligned, CheckAlignMsg::BasedOn)?;"

`get_ptr_alloc` skips the bounds and liveness checks for size 0
(`check_and_deref_ptr`). `loadIndirectV2` reuses `readBytes`, which has
exactly that split.

`move` of a `.deref` place is rejected because MIR leaves its effect
unspecified (`compiler/rustc_middle/src/mir/syntax.rs:1310-1319`, same
`rust-lang/rust` pin):

> "Creates a value by performing loading the place, just like the `Copy`
> operand.
>
> This *may* additionally overwrite the place with `uninit` bytes, depending
> on how we decide in [UCG#188]. You should not emit MIR that may attempt a
> subsequent second load of this place without first re-initializing it.
>
> **Needs clarification:** The operational impact of `Move` is unclear.
> Currently (both in Miri and codegen) it has no effect at all unless it
> appears in an argument to `Call`; for `Call` it allows the argument to be
> passed to the callee "in-place", i.e. the callee might just get a reference
> to this place instead of a full copy."

Deinitializing the pointee could expose `uninit` caller bytes on return
(`extractCallerMemory`) where the real program leaves the old bytes, and
treating the move as a copy would pick the other resolution. Failing closed
avoids committing to either. -/
noncomputable def readPlaceV2 (bodyLocals : List MirTy) (locals : List LocalSlot)
    (mem : MemoryState) (isMove : Bool) (place : Place) :
    Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState) :=
  match getElem? bodyLocals place.localId, getElem? locals place.localId with
  | some _, some .dead => .error .undefined
  | some baseTy, some slot =>
    match place.projection with
    | [] =>
      if !isSupportedV2LocalTy baseTy then
        .error .unsupported
      else
        match slot with
        | .dead => .error .undefined
        | .partialTuple _ => .error .undefined
        | .immediate optVal =>
          if isMove then
            match setElem? locals place.localId (liveUninitSlot baseTy) with
            | some locals1 => .ok (baseTy, optVal, locals1, mem)
            | none => .error .unsupported
          else
            .ok (baseTy, optVal, locals, mem)
        | .indirect mplace =>
          match loadIndirectV2 mem baseTy mplace with
          | .error k => .error k
          | .ok optVal =>
            if isMove then
              match deinitIndirectV2 mem baseTy mplace with
              | .ok mem1 => .ok (baseTy, optVal, locals, mem1)
              | .error k => .error k
            else
              .ok (baseTy, optVal, locals, mem)
        | .movedEnumDiscr _ => .error .undefined
    | .deref :: rest =>
      if isMove then
        .error .unsupported
      else if !rest.isEmpty then
        match resolveIndexProjsV2 bodyLocals locals mem rest with
        | .error k => .error k
        | .ok rest' =>
          match baseTy with
          | .ref _ pt =>
            readDerefProjectedV2 locals mem true pt slot rest'
          | .rawPtr _ pt =>
            readDerefProjectedV2 locals mem false pt slot rest'
          | _ => .error .unsupported
      else
        match baseTy with
        | .ref _ pt | .rawPtr _ pt =>
          if isUnsizedTy pt then
            .error .unsupported
          else
            match layoutOfTyV2 pt with
            | none => .error .unsupported
            | some lay =>
              let ptrRes : Except FaultKind (Option Val) :=
                match slot with
                | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
                | .immediate optVal => .ok optVal
                | .indirect mplace => loadIndirectV2 mem baseTy mplace
              match ptrRes with
              | .error k => .error k
              | .ok none => .error .undefined
              | .ok (some (.ptr pv)) =>
                match pv.allocId with
                -- No provenance: only a zero-sized access at a non-null
                -- aligned address is accepted (`without_provenance` permits
                -- zero-sized accesses "if suitably aligned"; see
                -- `library/core/src/ptr/mod.rs:887-890` at `rust-lang/rust`
                -- `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Null is
                -- rejected even for ZSTs. That matches `core::ptr` ("*every*
                -- non-null pointer", `ptr/mod.rs:19`) and is stricter than
                -- the Reference ("even if it is a null pointer",
                -- `behavior-considered-undefined.md:142-143` at
                -- `ad35aca481751a06afeb23820a672b0f3b11a476`) and rustc's
                -- `check_null.rs:69`. The two sources conflict for
                -- integer-derived pointers: the Reference
                -- (`types/pointer.md:73`) says an integer-*transmuted* pointer
                -- "may not be dereferenced (not even if `T` has [size zero])",
                -- whereas `core::ptr` permits the zero-sized access. This arm
                -- follows `core::ptr`, the library contract unsafe code is
                -- written against.
                | none =>
                  if Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
                      !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0 then
                    .error .undefined
                  else
                    match decodeValV2 profileV2TargetEndian pt [] with
                    | .error k => .error k
                    | .ok optVal => .ok (pt, optVal, locals, mem)
                | some aid =>
                  match loadIndirectV2 mem pt ⟨aid, pv.offsetBytes.toNat⟩ with
                  | .error k => .error k
                  | .ok optVal =>
                    match pt, optVal with
                    -- An inner reference is read only if it is valid. A
                    -- `&mut T` read from behind a shared reference is the
                    -- `deref_copy` a match guard on `&mut self` reads its
                    -- binding with; capture refuses every use of the copy
                    -- but reads through it (`check_nested_mut_ref_copies`),
                    -- so it is never written through.
                    | .ref _ _, some v =>
                      if !refsValidInMem mem pt v then
                        .error .undefined
                      else
                        .ok (pt, some v, locals, mem)
                    | _, _ => .ok (pt, optVal, locals, mem)
              | .ok (some _) => .error .unsupported
        | _ => .error .unsupported
    | .field idx fTy :: rest =>
      if isMove then
        if !rest.isEmpty then
          match slot with
          | .dead | .immediate none | .movedEnumDiscr _ => .error .undefined
          | _ =>
            match baseTy, tupleSlotFields? slot with
            | .tuple ts, some fs =>
              moveTuplePathV2 locals mem fs ts idx fTy rest
            | _, _ => moveLocalPlaceV2 bodyLocals locals mem place
        else
          match slot with
          | .dead | .immediate none | .movedEnumDiscr _ => .error .undefined
          | _ =>
            match baseTy, tupleSlotFields? slot with
            | .tuple ts, some fs =>
              match getElem? ts idx, getElem? fs idx with
              | some elemTy, some (some elemVal) =>
                if !MirTy.beq elemTy fTy then
                  .error .unsupported
                else
                  let movedVal : Option Val :=
                    match liveUninitSlot elemTy with
                    | .immediate v => v
                    | _ => none
                  match setElem? fs idx movedVal with
                  | some fs' =>
                    let slot' : LocalSlot :=
                      if fs'.all Option.isNone then .immediate none
                      else .partialTuple fs'
                    match setElem? locals place.localId slot' with
                    | some locals1 => .ok (elemTy, some elemVal, locals1, mem)
                    | none => .error .unsupported
                  | none => .error .unsupported
              | some _, some none => .error .undefined
              | _, _ => .error .unsupported
            | _, _ => moveLocalPlaceV2 bodyLocals locals mem place
      else
        -- Resolve `Index` projections in `rest` (`t.f[i]`) before reading.
        match resolveIndexProjsV2 bodyLocals locals mem place.projection with
        | .error k => .error k
        | .ok projs =>
          match slot with
          | .dead | .immediate none | .movedEnumDiscr _ => .error .undefined
          | .immediate (some v) =>
            match projectValFieldV2 baseTy v projs with
            | .error k => .error k
            | .ok (fty, fv) => .ok (fty, some fv, locals, mem)
          | .indirect mplace =>
            -- As for a deref place, an `Option` payload downcast reads the
            -- whole `Option` first (`projectMemoryPlaceV2`).
            match projectMemoryPlaceV2 mem mplace.allocId mplace.offset baseTy
                [] projs with
            | .error k => .error k
            | .ok (leafTy, off) =>
              match loadIndirectV2 mem leafTy ⟨mplace.allocId, off⟩ with
              | .error k => .error k
              | .ok optVal => .ok (leafTy, optVal, locals, mem)
          | .partialTuple fs =>
            if !rest.isEmpty then
              .error .unsupported
            else
              match baseTy with
              | .tuple ts =>
                match getElem? ts idx, getElem? fs idx with
                | some elemTy, some (some elemVal) =>
                  if !MirTy.beq elemTy fTy then .error .unsupported
                  else .ok (elemTy, some elemVal, locals, mem)
                | some _, some none => .error .undefined
                | _, _ => .error .unsupported
              | _ => .error .unsupported
    | .constantIndex _ _ _ :: _ | .downcast _ :: _ | .index _ :: _ =>
      -- Only an immediate `Option` local (`(x as Some).0`) or a single-field
      -- variant of an immediate payload enum (`(x as V).0`, including
      -- heap-owning and recursive enums) may be moved out of through a
      -- downcast: the move records `.movedEnumDiscr vi` so drop elaboration's
      -- subsequent `Rvalue.discriminant` still observes variant `vi` while
      -- keeping every payload field uninitialized and unowned. Multi-field
      -- variants (whose sibling fields would be wiped) and in-memory locals
      -- stay refused.
      let allowDowncastMove :=
        match baseTy, place.projection, slot with
        | .option _, [.downcast 1, .field 0 _], .movedEnumDiscr _ => true
        | .option _, [.downcast 1, .field 0 _], .immediate _ => true
        | .adtEnum _ vs, [.downcast vidx, .field 0 _], .movedEnumDiscr _
        | .adtEnum _ vs, [.downcast vidx, .field 0 _], .immediate _
        | .recAdt _ (.adtEnum _ vs), [.downcast vidx, .field 0 _], .movedEnumDiscr _
        | .recAdt _ (.adtEnum _ vs), [.downcast vidx, .field 0 _], .immediate _ =>
            match getElem? vs vidx with
            | some (.struct_ _ [_]) => true
            | _ => false
        | _, _, _ => false
      if isMove && !allowDowncastMove then
        .error .unsupported
      else
        match resolveIndexProjsV2 bodyLocals locals mem place.projection with
        | .error k => .error k
        | .ok projs =>
          match slot with
          | .dead | .immediate none | .movedEnumDiscr _ => .error .undefined
          | .partialTuple _ => .error .unsupported
          | .immediate (some v) =>
            match projectValFieldV2 baseTy v projs with
            | .error k => .error k
            | .ok (fty, fv) =>
              if isMove then
                let movedSlot : LocalSlot :=
                  match place.projection with
                  | [.downcast vi, .field _ _] => .movedEnumDiscr vi
                  | _ => liveUninitSlot baseTy
                match setElem? locals place.localId movedSlot with
                | some locals1 => .ok (fty, some fv, locals1, mem)
                | none => .error .unsupported
              else
                .ok (fty, some fv, locals, mem)
          | .indirect mplace =>
            match projectMemoryPlaceV2 mem mplace.allocId mplace.offset baseTy
                [] projs with
            | .error k => .error k
            | .ok (leafTy, off) =>
              match loadIndirectV2 mem leafTy ⟨mplace.allocId, off⟩ with
              | .error k => .error k
              | .ok optVal => .ok (leafTy, optVal, locals, mem)
    | .unsupported :: _ => .error .unsupported
  | _, _ => .error .unsupported

/-- Return `true` when `ty` is an owned payload enum (`.adtEnum` or
`.recAdt _ (.adtEnum _ _)`) whose active variant decoded from provenance-free
`bytes` is heap-free owned data (`isOwnedDataTyV2 vTy` and
`!tyHasHeapHandleV2 vTy`), guaranteeing that decoding the constant never
fabricates a `Vec`/`Box` heap handle or `RecSelf` from `.rodata` while
admitting heap-free `Option` and nested payload-enum fields. -/
noncomputable def rodataAdtVariantDataOkV2 (ty : MirTy)
    (bytes : List AllocByte) : Bool :=
  if !isOwnedDataTyV2 ty then
    false
  else
    let adt? : Option (AdtEnumLayout × List MirTy) :=
      match ty with
      | .adtEnum l vs => some (l, vs)
      | .recAdt _ (.adtEnum l vs) => some (l, vs)
      | _ => none
    match adt? with
    | none => false
    | some (l, vs) =>
      match layoutOfTyV2 ty with
      | none => false
      | some lay =>
        if !Nat.beq bytes.length lay.size then
          false
        else
          match adtDecodeVariantV2 profileV2TargetEndian l bytes with
          | .ok (some i) =>
            match getElem? vs i with
            | some vTy => isOwnedDataTyV2 vTy && !tyHasHeapHandleV2 vTy
            | none => false
          | _ => false

/-- Return `true` when sized `.rodataRef` pointee `pt` at `offsetBytes` in
`allocBytes` is either pure V2 data or an owned payload enum whose active
variant is heap-free owned data. -/
noncomputable def rodataPointeeOkV2 (pt : MirTy) (allocBytes : List AllocByte)
    (offsetBytes : Nat) : Bool :=
  isSupportedV2DataTy pt ||
    match layoutOfTyV2 pt with
    | some lay =>
      rodataAdtVariantDataOkV2 pt
        ((allocBytes.drop offsetBytes).take lay.size)
    | none => false

/-- Evaluate an immutable `.rodata` constant reference/slice by allocating a
read-only provenance-free `Allocation` in `mem` and checking `refValidInMem`
for reference types. Mutable `&mut`/`*mut` constants into read-only memory and
out-of-range sizes, alignments, offsets, or lengths fail closed with
`.unsupported`.

A shared `&str` constant must additionally hold valid UTF-8
(`strSliceUtf8InMem`). The Reference requires only that a `str` value be
initialized (`src/behavior-considered-undefined.md:180-181`,
`rust-lang/reference` `ad35aca481751a06afeb23820a672b0f3b11a476`), so UTF-8 is
a library safety invariant rather than a validity invariant. Initialized
non-UTF-8 bytes therefore fail closed with `.unsupported` rather than
`.undefined`, mirroring `validatePanicAbortArgs` and the capture-side check in
`validate_constant`. -/
noncomputable def evalRodataRefConstV2 (ty : MirTy) (bytes : List RodataByte)
    (alignLog2 offsetBytes : Nat) (sliceLen : Option Nat)
    (locals : List LocalSlot) (mem : MemoryState) :
    Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState) :=
  if !Nat.blt bytes.length isizeMaxBytes || !Nat.ble alignLog2 29 ||
      !Nat.blt offsetBytes (Nat.pow 2 64) then
    .error .unsupported
  else
    let allocBytes := bytes.map rodataByteToAllocByte
    let (mem1, aid) := allocRodataMemory mem allocBytes alignLog2
    let ptr : PtrVal := ⟨some aid, UInt64.ofNat offsetBytes, .isize⟩
    match ty, sliceLen with
    | .ref reqMut (.slice elem), some len =>
      if !Nat.blt len (Nat.pow 2 64) then
        .error .unsupported
      else if Mutability.beq reqMut .mut then
        .error .unsupported
      else
        let v : Val := .slicePtr ptr (UInt64.ofNat len)
        match refValidInMem mem1 .shared (.slice elem) v with
        | .error k => .error k
        | .ok () => .ok (ty, some v, locals, mem1)
    | .ref reqMut .str, some len =>
      if !Nat.blt len (Nat.pow 2 64) then
        .error .unsupported
      else if Mutability.beq reqMut .mut then
        .error .unsupported
      else
        let v : Val := .slicePtr ptr (UInt64.ofNat len)
        match refValidInMem mem1 .shared .str v with
        | .error k => .error k
        | .ok () =>
          if !strSliceUtf8InMem mem1 ptr (UInt64.ofNat len) then
            .error .unsupported
          else
            .ok (ty, some v, locals, mem1)
    | .rawPtr reqMut (.slice _), some len =>
      if !Nat.blt len (Nat.pow 2 64) then
        .error .unsupported
      else if Mutability.beq reqMut .mut then
        .error .unsupported
      else
        .ok (ty, some (.slicePtr ptr (UInt64.ofNat len)), locals, mem1)
    | .ref reqMut pt, none =>
      if isUnsizedTy pt || !rodataPointeeOkV2 pt allocBytes offsetBytes then
        .error .unsupported
      else if Mutability.beq reqMut .mut then
        .error .unsupported
      else
        let v : Val := .ptr ptr
        match refValidInMem mem1 .shared pt v with
        | .error k => .error k
        | .ok () => .ok (ty, some v, locals, mem1)
    | .rawPtr reqMut pt, none =>
      if isUnsizedTy pt || !isSupportedV2DataTy pt then
        .error .unsupported
      else if Mutability.beq reqMut .mut then
        .error .unsupported
      else
        .ok (ty, some (.ptr ptr), locals, mem1)
    | _, _ => .error .unsupported

end Trusted.MirSemantics

end
