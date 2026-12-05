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
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Data.BitVec.BasicAux
public import Init.Data.UInt.BasicAux
public import Trusted.Framework
public import Trusted.Framework.Instances
public import Trusted.CppAst
public import Trusted.CppSemantics
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Anneal.NatBitwise
public import Anneal.CppEquiv
public import Anneal.MirWp
public import Anneal.MirWp.V2Memory
public import Anneal.MirWp.V2StepShield
public import Anneal.MirSymExec.V2
public import Anneal.SafeTwin.V2
public import Anneal.SafeTwin.Refines
public import Anneal.SafeTwin.SymBridge

public section

/-!
# End-to-End Non-Vacuous Canaries for `Anneal.SafeTwin.SymBridge`

Decoupled from bundled `Anneal.SafeTwin.SymBridge` so Pass-1 `anneal-audit`
checks all three hand-constructed MIR/C11 canaries without shipping canary
fixtures in `theory/bundle-manifest.json`:

- C11 `(ptr, len)` to Rust `&[u8]` first-byte read
  (`cPtrLenToSliceAdapter .shared` on non-null queries plus a separate
  `ExecUbRefines` witness for `NULL`-deref UB upgrading to safe zero return).
- `symExecTreeV2` flag selector with an intentional `ChangeSlice`
  (`DeltaWitnessRealized` + `SourceNonUBWitness`).
- Rust-to-Rust `&[u8]` slice reborrow equivalence via `symExecTreeV2`.
-/

namespace Anneal.SafeTwin

open Trusted.Framework Trusted.CppAst Trusted.CppSemantics
open Trusted.MirAst Trusted.MirSemantics
open Anneal.CppEquiv Anneal.MirWp Anneal.MirSymExec.V2

/-! ## Part IV: End-to-End Non-Vacuous Canaries -/

/-- Standard LP64 little-endian `-fno-exceptions` C11 policy for canaries. -/
@[expose] def sbCppPolicy : CppLangPolicy where
  pointerWidthBits := 64
  charIsSigned := true
  strictAliasing := false
  signedOverflow := .isoUB
  exceptionsOff := true
  littleEndian := true
  intAligns := { i8AlignLog2 := 0, i16AlignLog2 := 1, i32AlignLog2 := 2,
                 i64AlignLog2 := 3, i128AlignLog2 := 4, ptrAlignLog2 := 3,
                 aggregateAlignLog2 := 0 }

/-- C11 `uint8_t`. -/
@[expose] def sbCppU8 : CppTy := .int .w8 .unsigned false

/-- C11 `const uint8_t *`. -/
@[expose] def sbCppConstU8Ptr : CppTy := .ptr sbCppU8 true false false

/-- C11 `uint64_t` (`size_t` on LP64). -/
@[expose] def sbCppU64 : CppTy := .int .w64 .unsigned false

/-- Rust MIR `u8`. -/
@[expose] def sbMirU8 : MirTy := .int .i8 false

/-- Rust MIR `usize`. -/
@[expose] def sbMirUsize : MirTy := .int .isize false

/-- Rust MIR `&[u8]`. -/
@[expose] def sbMirU8SliceRef : MirTy := .ref .shared (.slice sbMirU8)

/-! ### Canary 1: C11 `(const uint8_t *ptr, uint64_t len)` <-> Rust `&[u8]` -/

/-- C11 helper: `uint8_t first_byte_or_zero(const uint8_t *p, uint64_t n)`:
returns `0` when `n == 0`, else `*p`. -/
@[expose] def canaryCppFirstByteBody : CppBody where
  identity := "symbridge_canary::first_byte_or_zero_c"
  isExternal := false
  sig := { abi := .c, params := [sbCppConstU8Ptr, sbCppU64], ret := sbCppU8 }
  locals := [
    { ty := sbCppU8, isParam := false, isConst := false },
    { ty := sbCppConstU8Ptr, isParam := true, isConst := false },
    { ty := sbCppU64, isParam := true, isConst := false }
  ]
  blocks := [
    { stmts := []
      term := .branch
        (.binary .eq .bool
          (.readPlace { base := 2, projs := [] } sbCppU64)
          (.constInt .w64 .unsigned false 0))
        1 2 },
    { stmts := [
        .assign { base := 0, projs := [] } sbCppU8
          (.constInt .w8 .unsigned false 0)
      ]
      term := .ret },
    { stmts := [
        .assign { base := 0, projs := [] } sbCppU8
          (.readPlace { base := 1, projs := [.deref] } sbCppU8)
      ]
      term := .ret }
  ]
  entryBlock := 0

/-- C11 unchecked legacy variant `first_byte_unchecked(p, n)`:
returns `*p` without a length check (UB on `NULL`). -/
@[expose] def canaryCppFirstByteUncheckedBody : CppBody where
  identity := "symbridge_canary::first_byte_unchecked_c"
  isExternal := false
  sig := { abi := .c, params := [sbCppConstU8Ptr, sbCppU64], ret := sbCppU8 }
  locals := [
    { ty := sbCppU8, isParam := false, isConst := false },
    { ty := sbCppConstU8Ptr, isParam := true, isConst := false },
    { ty := sbCppU64, isParam := true, isConst := false }
  ]
  blocks := [
    { stmts := [
        .assign { base := 0, projs := [] } sbCppU8
          (.readPlace { base := 1, projs := [.deref] } sbCppU8)
      ]
      term := .ret }
  ]
  entryBlock := 0

/-- Single-function C11 program wrapping `canaryCppFirstByteBody`. -/
@[expose] def canaryCppFirstByteProg : CppProgram where
  policy := sbCppPolicy
  isPartial := false
  records := []
  bodies := [canaryCppFirstByteBody]
  entryDefId := 0

/-- Single-function C11 program wrapping `canaryCppFirstByteUncheckedBody`. -/
@[expose] def canaryCppFirstByteUncheckedProg : CppProgram where
  policy := sbCppPolicy
  isPartial := false
  records := []
  bodies := [canaryCppFirstByteUncheckedBody]
  entryDefId := 0

/-- Hand-constructed `Trusted.MirAst` Profile v2 body modeling
`first_byte_or_zero(buf: &[u8]) -> u8`: returns `0` when `buf.len() == 0`,
else `buf[0]` (using direct `ConstantIndex` projection after the explicit
length branch). -/
@[expose] def canaryMirFirstByteBody : Body where
  identity := "symbridge_canary::first_byte_or_zero_rs"
  isUnsafe := false
  argumentCount := 1
  locals := [sbMirU8, sbMirU8SliceRef, sbMirUsize, .bool]
  basicBlocks := [
    { statements := [
        .assign ⟨2, []⟩ (.unaryOp .ptrMetadata (.copy ⟨1, []⟩)),
        .assign ⟨3, []⟩ (.binaryOp .eq (.copy ⟨2, []⟩)
          (.constant ⟨sbMirUsize, .scalar (BitVec.ofNat 128 0)⟩))
      ]
      terminator := .switchInt (.copy ⟨3, []⟩) {
        branches := [(BitVec.ofNat 128 0, 2)]
        otherwise := 1
      } },
    { statements := [
        .assign ⟨0, []⟩ (.use (.constant ⟨sbMirU8, .scalar (BitVec.ofNat 128 0)⟩))
      ]
      terminator := .return_ },
    { statements := [
        .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref, .constantIndex 0 1 false]⟩))
      ]
      terminator := .return_ }
  ]

/-- Single-function Rust Profile v2 program wrapping
`canaryMirFirstByteBody`. -/
@[expose] def canaryMirFirstByteProg : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [canaryMirFirstByteBody]

/-- Single-byte C11 query passing `(ptr = &buf[0], len = 1)` with byte `b`. -/
@[expose] def canaryCppByte1Query (b : UInt8) : CppQuery where
  args := [.ptr (some 1) 16 none, .int .w64 .unsigned 1]
  mem := {
    allocs := [{
      allocId := 1
      sizeBytes := 1
      alignBytes := 1
      live := true
      isConst := true
      bytes := [.data b]
      baseAddr := 16
    }]
    nextAllocId := 2
    nextAddr := 32
  }

/-- Matching Rust Profile v2 `&[u8]` query produced by `cPtrLenToSliceQuery`. -/
@[expose] def canaryMirByte1Query (b : UInt8) : Query :=
  cPtrLenToSliceQuery (canaryCppByte1Query b)

/-- Empty Rust Profile v2 `&[u8]` query (length `0`, live allocation `1`). -/
@[expose] def canaryMirEmptySliceQuery : Query where
  args := [.slicePtr ⟨some 1, UInt64.ofNat 0, .isize⟩ (UInt64.ofNat 0)]
  callerMem := {
    allocations := [{
      allocId := 1
      alignLog2 := 0
      mutability := .shared
      bytes := []
      live := true
    }]
  }

/-- Exact C11-to-Rust `u8` return outcome relation ignoring memory details. -/
@[expose] def canaryU8RetRel :
    ComposableOutcomeRel CppVal CppMemory Val CallerMemory where
  onDefined := fun oC oR =>
    ∃ b : UInt8,
      (∃ mC, oC = .returned (.int .w8 .unsigned b.toNat) mC) ∧
      (∃ mR, oR = .returned (u8Val b.toNat) mR)
  onBaseUB := BaseUBPolicy.errReturn (fun v => v = u8Val 0)
  requireBaseDefined := false

/-- Alignment `1` satisfies `validAlignBytes` via `Anneal.NatBitwise`. -/
private theorem validAlignBytes_one : validAlignBytes 1 = true := by
  unfold validAlignBytes
  rw [show (1 : Nat) - 1 = 0 from rfl, Anneal.NatBitwise.land_zero_right]
  rfl

/-- `validCppMemory` holds for `canaryCppByte1Query b` for every `b : UInt8`. -/
private theorem validCppMemory_canaryByte1 (b : UInt8) :
    validCppMemory sbCppPolicy (canaryCppByte1Query b).mem = true := by
  unfold validCppMemory allocsValidAux canaryCppByte1Query
  dsimp only
  rw [validAlignBytes_one]
  rfl

/-- `u8` byte decode bound `b.toNat < 256` in `Nat.blt` form. -/
private theorem blt_u8_256 (b : UInt8) : Nat.blt b.toNat 256 = true :=
  blt_true_of_lt b.toBitVec.isLt

/-- Single-byte little-endian `natOfLeBytes` simplification. -/
private theorem natOfLeBytes_singleton (b : UInt8) :
    natOfLeBytes [b] = b.toNat := by
  change b.toNat + 256 * 0 = b.toNat
  rw [Nat.mul_zero, Nat.add_zero]

/-- Single-byte C11 `decodeValBytes` simplification for `uint8_t`. -/
private theorem decodeValBytes_u8_singleton (b : UInt8) :
    decodeValBytes sbCppPolicy [] [.data b] sbCppU8 =
      some (.int .w8 .unsigned b.toNat) := by
  have hLt : b.toNat < 256 := b.toBitVec.isLt
  change some (CppVal.int .w8 .unsigned (Nat.mod (b.toNat + 256 * 0) 256)) =
    some (CppVal.int .w8 .unsigned b.toNat)
  rw [Nat.mul_zero, Nat.add_zero,
    show Nat.mod b.toNat 256 = b.toNat from Nat.mod_eq_of_lt hLt]

/-- Single-byte Profile v2 `decodeValV2` simplification for `u8`. -/
private theorem decodeValV2_u8_singleton (b : UInt8) :
    decodeValV2 .little (.int .i8 false) [.init b none] =
      .ok (some (u8Val b.toNat)) := by
  have hTrunc :
      truncateBits .i8 (BitVec.ofNat 128 b.toNat) = BitVec.ofNat 128 b.toNat :=
    truncateBits_ofNat_of_lt .i8 b.toBitVec.isLt
  change (match evalConstLit (.int .i8 false)
      (.scalar (BitVec.ofNat 128 (natOfLeBytes [b]))) with
    | .ok v => Except.ok (some v)
    | .error k => Except.error k) = Except.ok (some (u8Val b.toNat))
  rw [natOfLeBytes_singleton]
  unfold evalConstLit
  dsimp only
  rw [hTrunc]
  change (match
      (if (!(BitVec.ofNat 128 b.toNat == BitVec.ofNat 128 b.toNat)) = true then
        Except.error FaultKind.unsupported
      else Except.ok (u8Val b.toNat)) with
    | .ok v => Except.ok (some v)
    | .error k => Except.error k) = Except.ok (some (u8Val b.toNat))
  rw [beq_self_eq_true]
  rfl

/-- `checkValV2` holds on `u8Val b.toNat` for every `b : UInt8`. -/
private theorem checkValV2_u8 (b : UInt8) :
    checkValV2 (u8Val b.toNat) sbMirU8 = true := by
  have hTrunc :
      truncateBits .i8 (BitVec.ofNat 128 b.toNat) = BitVec.ofNat 128 b.toNat :=
    truncateBits_ofNat_of_lt .i8 b.toBitVec.isLt
  unfold checkValV2 checkVal Val.ty? ScalarVal.wf u8Val scalarNatVal sbMirU8
  dsimp only
  rw [hTrunc, beq_self_eq_true]
  rfl

/-- Explicit normal form of `canaryMirByte1Query b`. -/
private theorem canaryMirByte1Query_eq (b : UInt8) :
    canaryMirByte1Query b = {
      args := [.slicePtr ⟨some 1, UInt64.ofNat 0, .isize⟩ (UInt64.ofNat 1)]
      callerMem := {
        allocations := [{
          allocId := 1
          alignLog2 := 0
          mutability := .shared
          bytes := [.init b none]
          live := true
        }]
      }
    } := rfl

/-- `ValidEntryArgsV2` holds on `canaryMirByte1Query b` for every
`b : UInt8`. -/
private theorem validEntryArgsV2_canaryByte1 (b : UInt8) :
    ValidEntryArgsV2 canaryMirFirstByteBody (canaryMirByte1Query b) := by
  rw [canaryMirByte1Query_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- C11 `canaryCppFirstByteBody` returns `b` on `canaryCppByte1Query b` for
every byte `b : UInt8`. -/
private theorem canaryCppFirstByte_exec (b : UInt8) :
    ∃ s0 sEnd : CppState,
      initCppState canaryCppFirstByteProg (canaryCppByte1Query b) = .ok s0 ∧
      CppReaches canaryCppFirstByteProg s0 sEnd ∧
      Trusted.CppSemantics.evalStep canaryCppFirstByteProg sEnd =
        .done (.returned {
          ret := .int .w8 .unsigned b.toNat
          mem := (canaryCppByte1Query b).mem
        }) := by
  let q := canaryCppByte1Query b
  let s0 : CppState := {
    frames := [{
      defId := 0
      blockId := 0
      stmtIdx := 0
      locals := [
        .uninit,
        .val (.ptr (some 1) 16 none),
        .val (.int .w64 .unsigned 1)
      ]
      retDst := none
      retBlock := 0
      stackAllocs := []
    }]
    mem := q.mem
  }
  let s1 : CppState := {
    frames := [{
      defId := 0
      blockId := 2
      stmtIdx := 0
      locals := [
        .uninit,
        .val (.ptr (some 1) 16 none),
        .val (.int .w64 .unsigned 1)
      ]
      retDst := none
      retBlock := 0
      stackAllocs := []
    }]
    mem := q.mem
  }
  let s2 : CppState := {
    frames := [{
      defId := 0
      blockId := 2
      stmtIdx := 1
      locals := [
        .val (.int .w8 .unsigned b.toNat),
        .val (.ptr (some 1) 16 none),
        .val (.int .w64 .unsigned 1)
      ]
      retDst := none
      retBlock := 0
      stackAllocs := []
    }]
    mem := q.mem
  }
  have hInit : initCppState canaryCppFirstByteProg q = Except.ok s0 := by
    unfold initCppState
    change (if false = true then Except.error CppFaultKind.unsupported
      else if (!validCppMemory sbCppPolicy q.mem || false) = true then
        Except.error CppFaultKind.unsupported
      else Except.ok s0) = Except.ok s0
    rw [validCppMemory_canaryByte1 b]
    rfl
  have hSt0 : Trusted.CppSemantics.evalStep canaryCppFirstByteProg s0 = .step s1 :=
    rfl
  have hSt1 : Trusted.CppSemantics.evalStep canaryCppFirstByteProg s1 = .step s2 := by
    have hRead :
        readMemory sbCppPolicy [] q.mem (some 1) 16 none sbCppU8 none =
          .ok (.int .w8 .unsigned b.toNat) := by
      let a1 : CppAlloc := {
        allocId := 1, sizeBytes := 1, alignBytes := 1, live := true,
        isConst := true, bytes := [.data b], baseAddr := 16
      }
      have hAl : allocAlignedAt a1 16 1 = true := by
        unfold allocAlignedAt
        dsimp only [a1]
        rw [show Nat.mod 1 1 = 0 from Nat.mod_self 1]
        rfl
      have hVal :
          validateMemAccess sbCppPolicy [] q.mem (some 1) 16 none sbCppU8 false none =
            .ok (1, a1, 0, 1) := by
        unfold validateMemAccess
        dsimp only [sbCppPolicy, sbCppU8, q, canaryCppByte1Query,
          CppTy.noRestrict, tyHasNoPadding, cppTySize?, cppTyAlign?,
          CppIntWidth.byteSize, findAlloc?, subRangeContains]
        change (if (false || false || !allocAlignedAt a1 16 1 || false) = true then
          Except.error CppFaultKind.undefined
          else Except.ok (1, a1, 0, 1)) = Except.ok (1, a1, 0, 1)
        rw [hAl]
        rfl
      unfold readMemory
      rw [hVal]
      dsimp only [a1, cppListSlice, List.drop, List.take]
      rw [decodeValBytes_u8_singleton b]
      rfl
    have hEval :
        evalExpr canaryCppFirstByteProg canaryCppFirstByteBody
          { defId := 0, blockId := 2, stmtIdx := 0,
            locals := [.uninit, .val (.ptr (some 1) 16 none),
              .val (.int .w64 .unsigned 1)],
            retDst := none, retBlock := 0, stackAllocs := [] }
          q.mem (.readPlace { base := 1, projs := [.deref] } sbCppU8) =
          .ok (.int .w8 .unsigned b.toNat,
            { defId := 0, blockId := 2, stmtIdx := 0,
              locals := [.uninit, .val (.ptr (some 1) 16 none),
                .val (.int .w64 .unsigned 1)],
              retDst := none, retBlock := 0, stackAllocs := [] },
            q.mem) := by
      let fr1 : CppFrame := {
        defId := 0, blockId := 2, stmtIdx := 0,
        locals := [.uninit, .val (.ptr (some 1) 16 none),
          .val (.int .w64 .unsigned 1)],
        retDst := none, retBlock := 0, stackAllocs := []
      }
      let ra1 : ResolvedAddr := {
        allocId := some 1, addr := 16, ty := sbCppU8,
        alignCap := none, subRange := none, enclosingRecords := []
      }
      have hPtrAl : ptrTargetAligned q.mem (some 1) 16 1 = true := by
        unfold ptrTargetAligned findAlloc? allocAlignedAt
        dsimp only [q, canaryCppByte1Query]
        change (Nat.blt 0 1 && (Nat.mod 1 1).beq 0 &&
          Nat.ble 16 16 && (Nat.mod (16 - 16) 1).beq 0) = true
        rw [show Nat.mod 1 1 = 0 from Nat.mod_self 1]
        rfl
      have hDeref : derefCheck canaryCppFirstByteProg q.mem false (some 1) 16 none sbCppU8 =
          .ok 1 := by
        unfold derefCheck
        dsimp only [canaryCppFirstByteProg, sbCppPolicy, sbCppU8,
          cppTySize?, cppTyAlign?, CppIntWidth.byteSize,
          placeInBounds, findAlloc?, q, canaryCppByte1Query, subRangeContains]
        change (if (true && true && ptrTargetAligned q.mem (some 1) 16 1) = true then
          Except.ok 1 else Except.error CppFaultKind.undefined) = Except.ok 1
        rw [hPtrAl]
        rfl
      have hRes :
          resolvePlaceAddr canaryCppFirstByteProg canaryCppFirstByteBody fr1 q.mem false
            { base := 1, projs := [.deref] } =
            .ok (ra1, fr1, q.mem) := by
        change (match derefCheck canaryCppFirstByteProg q.mem false (some 1) 16 none sbCppU8 with
          | Except.ok _ => Except.ok (ra1, fr1, q.mem)
          | Except.error k => Except.error k) = Except.ok (ra1, fr1, q.mem)
        rw [hDeref]
      unfold evalExpr readPlaceVal
      dsimp only [splitBitfield, placeInMemory]
      rw [hRes]
      dsimp only [ra1, canaryCppFirstByteProg]
      rw [hRead]
      rfl
    change (match evalStmt canaryCppFirstByteProg canaryCppFirstByteBody
        { defId := 0, blockId := 2, stmtIdx := 0,
          locals := [.uninit, .val (.ptr (some 1) 16 none),
            .val (.int .w64 .unsigned 1)],
          retDst := none, retBlock := 0, stackAllocs := [] }
        q.mem (.assign { base := 0, projs := [] } sbCppU8
          (.readPlace { base := 1, projs := [.deref] } sbCppU8)) with
      | .error k => CppStepResult.fault k
      | .ok (f', m') => CppStepResult.step { frames := [f'], mem := m' }) =
      CppStepResult.step s2
    dsimp only [evalStmt]
    rw [hEval]
    change (match
      (if (false || !(true && true && Nat.blt b.toNat 256)) = true then
        Except.error CppFaultKind.unsupported
       else Except.ok (
         { defId := 0, blockId := 2, stmtIdx := 1,
           locals := [.val (.int .w8 .unsigned b.toNat),
             .val (.ptr (some 1) 16 none), .val (.int .w64 .unsigned 1)],
           retDst := none, retBlock := 0, stackAllocs := [] }, q.mem)) with
      | .error k => CppStepResult.fault k
      | .ok (f', m') => CppStepResult.step { frames := [f'], mem := m' }) =
      CppStepResult.step s2
    rw [blt_u8_256 b]
    rfl
  have hDone :
      Trusted.CppSemantics.evalStep canaryCppFirstByteProg s2 =
        .done (.returned { ret := .int .w8 .unsigned b.toNat, mem := q.mem }) := by
    change (if !(true && true && Nat.blt b.toNat 256) = true then
      CppStepResult.fault CppFaultKind.unsupported
      else CppStepResult.done
        (CppTerminalOut.returned
          { ret := .int .w8 .unsigned b.toNat, mem := q.mem })) =
      CppStepResult.done
        (CppTerminalOut.returned
          { ret := .int .w8 .unsigned b.toNat, mem := q.mem })
    rw [blt_u8_256 b]
    rfl
  exact ⟨s0, s2, hInit,
    cppReaches_head _ hSt0 (cppReaches_single _ hSt1), hDone⟩

/-- Rust Profile v2 `canaryMirFirstByteBody` terminates with `u8Val b.toNat` on
`canaryMirByte1Query b` for every byte `b : UInt8`. -/
private theorem canaryMirFirstByte_exec (b : UInt8) :
    ∃ fuel : Nat,
      execProgV2 canaryMirFirstByteProg fuel (canaryMirByte1Query b)
        (fun o => o = .returned ⟨u8Val b.toNat, (canaryMirByte1Query b).callerMem⟩) := by
  let ctx : BodyCtx := ⟨canaryMirFirstByteProg, 0, canaryMirFirstByteBody⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl rfl (validEntryArgsV2_canaryByte1 b) rfl
  let cm : CallerMemory := {
    allocations := [{
      allocId := 1
      alignLog2 := 0
      mutability := .shared
      bytes := [.init b none]
      live := true
    }]
  }
  let q : Query := {
    args := [.slicePtr ⟨some 1, UInt64.ofNat 0, .isize⟩ (UInt64.ofNat 1)]
    callerMem := cm
  }
  have hq : canaryMirByte1Query b = q := canaryMirByte1Query_eq b
  rw [hq] at hInit
  rw [hq]
  have hStepLoad :
      evalStepV2 canaryMirFirstByteProg
        (stateV2
          (frameV2 0 2 0 [
            .immediate none,
            .immediate (some (.slicePtr ⟨some 1, UInt64.ofNat 0, .isize⟩ (UInt64.ofNat 1))),
            .immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 1⟩)),
            .immediate (some (.bool false))
          ])
          cm (entryMemoryWithCaller cm)) =
      .step (stateV2
        (frameV2 0 2 1 [
          .immediate (some (u8Val b.toNat)),
          .immediate (some (.slicePtr ⟨some 1, UInt64.ofNat 0, .isize⟩ (UInt64.ofNat 1))),
          .immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 1⟩)),
          .immediate (some (.bool false))
        ])
        cm (entryMemoryWithCaller cm)) := by
    let l0 : List LocalSlot := [
      .immediate none,
      .immediate (some (.slicePtr ⟨some 1, UInt64.ofNat 0, .isize⟩ (UInt64.ofNat 1))),
      .immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 1⟩)),
      .immediate (some (.bool false))
    ]
    have hLoad :
        loadIndirectV2 (entryMemoryWithCaller cm) sbMirU8 ⟨1, 0⟩ =
          .ok (some (u8Val b.toNat)) := by
      change decodeValV2 .little (.int .i8 false) [.init b none] =
        Except.ok (some (u8Val b.toNat))
      exact decodeValV2_u8_singleton b
    have hRv :
        evalRvalueV2 canaryMirFirstByteBody.locals l0 (entryMemoryWithCaller cm) sbMirU8
          (.use (.copy ⟨1, [.deref, .constantIndex 0 1 false]⟩)) =
          .ok (u8Val b.toNat, l0, entryMemoryWithCaller cm) := by
      have hSlice :
          sliceElemAddrV2 (entryMemoryWithCaller cm) sbMirU8
            ⟨some 1, UInt64.ofNat 0, .isize⟩ (UInt64.ofNat 1).toNat
            [.constantIndex 0 1 false] =
            .ok (sbMirU8, 1, 0) := rfl
      have hDeref :
          readDerefSliceV2 l0 (entryMemoryWithCaller cm) (.slice sbMirU8)
            (.immediate (some (.slicePtr ⟨some 1, UInt64.ofNat 0, .isize⟩
              (UInt64.ofNat 1))))
            [.constantIndex 0 1 false] =
            .ok (sbMirU8, some (u8Val b.toNat), l0, entryMemoryWithCaller cm) := by
        unfold readDerefSliceV2
        dsimp only
        rw [hSlice]
        dsimp only
        rw [hLoad]
      have hReadPlace :
          readPlaceV2 canaryMirFirstByteBody.locals l0 (entryMemoryWithCaller cm)
            false ⟨1, [.deref, .constantIndex 0 1 false]⟩ =
            .ok (sbMirU8, some (u8Val b.toNat), l0, entryMemoryWithCaller cm) := by
        change readDerefSliceV2 l0 (entryMemoryWithCaller cm) (.slice sbMirU8)
          (.immediate (some (.slicePtr ⟨some 1, UInt64.ofNat 0, .isize⟩
            (UInt64.ofNat 1))))
          [.constantIndex 0 1 false] = _
        exact hDeref
      unfold evalRvalueV2 evalOperandToSlotV2
      dsimp only
      rw [hReadPlace]
      rfl
    have hW :
        writePlaceDestV2 l0 (entryMemoryWithCaller cm) (.local 0) sbMirU8
          (u8Val b.toNat) =
          .ok ([
            .immediate (some (u8Val b.toNat)),
            .immediate (some (.slicePtr ⟨some 1, UInt64.ofNat 0, .isize⟩ (UInt64.ofNat 1))),
            .immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 1⟩)),
            .immediate (some (.bool false))
          ], entryMemoryWithCaller cm) := by
      unfold writePlaceDestV2
      rw [checkValV2_u8 b]
      rfl
    exact evalStepV2_assign_local rfl rfl rfl rfl hRv hW rfl
  have hRuns :
      RunsV2 canaryMirFirstByteProg
        (fun o => o = .returned ⟨u8Val b.toNat, cm⟩)
        (stateV2
          (frameV2 0 0 0 (initLocalsLoop canaryMirFirstByteBody q.args 0
            canaryMirFirstByteBody.locals))
          cm (entryMemoryWithCaller cm)) := by
    refine runsV2_step rfl ?_
    refine runsV2_step rfl ?_
    refine runsV2_step rfl ?_
    refine runsV2_step hStepLoad ?_
    exact runsV2_done rfl rfl
  exact execProgV2_of_runsV2 hInit hRuns

/-- Rust Profile v2 `canaryMirFirstByteBody` returns `0` on the empty slice
`canaryMirEmptySliceQuery`. -/
private theorem canaryMirFirstByte_empty_exec :
    execProgV2 canaryMirFirstByteProg 6 canaryMirEmptySliceQuery
      (fun o => o = .returned ⟨u8Val 0, canaryMirEmptySliceQuery.callerMem⟩) :=
  rfl

/-- Contract for `canaryMirFirstByteBody` over single-byte `&[u8]` queries. -/
@[expose] def canaryMirFirstByteContract : SafeContractV2 where
  behaviorPre := fun q => ∃ b : UInt8, q = canaryMirByte1Query b
  effects := EffectMaskV2.noAbort
  postReturn := fun q out =>
    ∀ b : UInt8, q = canaryMirByte1Query b →
      out = ⟨u8Val b.toNat, q.callerMem⟩
  postAbort := fun _ _ => False

/-- Canary 1 (`c_ptr_len_to_slice` + `BodySatisfiesSafeContractV2` +
`EquivPartitionContract` + `NonVacuousEntry` + separate `NULL`-deref UB
upgrade): couples non-null C11 `(const uint8_t *ptr, uint64_t len)` queries to
hand-constructed `Trusted.MirAst` `canaryMirFirstByteBody` through
`cPtrLenToSliceAdapter sbCppPolicy .shared`, and separately establishes
`ExecUbRefines` for a `NULL`-pointer UB query paired with
`canaryMirEmptySliceQuery`. -/
theorem canary_symBridge_cpp_to_mirV2_slice_first_byte :
    let dBase : CppQuery → Prop := fun q => ∃ b : UInt8, q = canaryCppByte1Query b
    let qNull : CppQuery := { args := [.ptr none 0 none, .int .w64 .unsigned 0] }
    BodySatisfiesSafeContractV2 canaryMirFirstByteProg 0 canaryMirFirstByteBody
      canaryMirFirstByteContract ∧
    EquivPartitionContract (CppProfileRung0 sbCppPolicy []) MirProfileV2
      canaryCppFirstByteProg canaryMirFirstByteProg
      dBase (cPtrLenToSliceAdapter sbCppPolicy .shared) canaryU8RetRel [] [] ∧
    ExecUbRefines (CppProfileRung0 sbCppPolicy []) MirProfileV2
      canaryCppFirstByteUncheckedProg canaryMirFirstByteProg
      qNull canaryMirEmptySliceQuery canaryU8RetRel ∧
    NonVacuousEntry (CppProfileRung0 sbCppPolicy []) canaryCppFirstByteBody dBase ∧
    NonVacuousEntry MirProfileV2 canaryMirFirstByteBody
      canaryMirFirstByteContract.behaviorPre := by
  intro dBase qNull
  have hContract :
      BodySatisfiesSafeContractV2 canaryMirFirstByteProg 0 canaryMirFirstByteBody
        canaryMirFirstByteContract := by
    apply bodySatisfiesSafeContractV2_of_execProgV2 rfl rfl
    intro q _ hPre
    cases hPre with
    | intro b hq =>
      subst hq
      let ⟨f, hEx⟩ := canaryMirFirstByte_exec b
      refine ⟨f, execProgV2_mono (fun o ho => ?_) hEx⟩
      rw [ho]
      intro b' hb'
      have hBytes := congrArg
        (fun qr : Query =>
          match qr.callerMem.allocations with
          | a :: _ => a.bytes
          | [] => []) hb'
      dsimp only [canaryMirByte1Query, canaryCppByte1Query, cPtrLenToSliceQuery,
        cppMemToCallerMem, cppAllocToRustAlloc, cppBytesToAllocBytes,
        cppByteToAllocByte] at hBytes
      injection hBytes with hHead _
      injection hHead with hBeq _
      subst hBeq
      rfl
  have hCover :
      ∀ qC, dBase qC → (cPtrLenToSliceAdapter sbCppPolicy .shared).dom qC := by
    intro qC hD
    cases hD with
    | intro b hq =>
      subst hq
      refine ⟨1, 16, 1, none, rfl, validCppMemory_canaryByte1 b, rfl, rfl,
        { allocId := 1, sizeBytes := 1, alignBytes := 1, live := true,
          isConst := true, bytes := [.data b], baseAddr := 16 },
        rfl, rfl, Nat.le_refl _, Nat.le_refl _, rfl,
        Nat.lt_of_succ_le
          (Nat.le_of_ble_eq_true
            (rfl : Nat.ble 2 (maxObjSizeBytes sbCppPolicy) = true)),
        rfl, (fun h => by cases h), rfl⟩
  have hSrc :
      SourceNonUBWitness (CppProfileRung0 sbCppPolicy []) canaryCppFirstByteProg
        (fun q => dBase q ∧ ∀ d : DropSupportSlice CppQuery, d ∈ [] → ¬ d.when q)
        ([] : List (ChangeSlice CppQuery CppVal CppMemory Query Val CallerMemory)) := by
    let ⟨s0, sEnd, hInit, hReach, hDone⟩ := canaryCppFirstByte_exec (UInt8.ofNat 42)
    exact sourceNonUBWitness_of_cppTrace
      ⟨⟨UInt8.ofNat 42, rfl⟩, fun _ h => by cases h⟩
      (fun _ h => by cases h) hInit hReach hDone
  have hPart :
      EquivPartitionContract (CppProfileRung0 sbCppPolicy []) MirProfileV2
        canaryCppFirstByteProg canaryMirFirstByteProg
        dBase (cPtrLenToSliceAdapter sbCppPolicy .shared) canaryU8RetRel [] [] := by
    apply equivPartitionContract_default_of_symBridge (pR := canaryMirFirstByteProg)
      (defIdR := 0) hCover hSrc
    intro qC qR hD hRel
    cases hD with
    | intro b hqC =>
      subst hqC
      have hqR : qR = canaryMirByte1Query b := hRel.2
      subst hqR
      let ⟨s0, sEnd, hInitC, hReachC, hDoneC⟩ := canaryCppFirstByte_exec b
      let ⟨hWfC, hNoDivC, hBehC, hUniqC⟩ :=
        cppTerminates_of_trace canaryCppFirstByteProg (canaryCppByte1Query b)
          s0 sEnd _ hInitC hReachC hDoneC
      let ⟨_, hExecR⟩ := canaryMirFirstByte_exec b
      let ⟨_, hBehR, hNoDivR, _⟩ := spec_and_behaviorV2_of_exec_eq hExecR
      exact execUbRefines_of_bodySatisfiesSafeContractV2_on_defined
        (MBase := CppProfileRung0 sbCppPolicy [])
        hWfC (hWfC.2.1 .undefined) hNoDivC
        ⟨_, hBehC, rfl⟩
        (fun oB' hPB' => by
          cases hPB' with
          | intro tC htC =>
            rw [← htC.2, hUniqC tC htC.1])
        hContract (validEntryArgsV2_canaryByte1 b) ⟨b, rfl⟩ hNoDivR ⟨_, hBehR⟩
        (fun tR hPostR => by
          cases tR with
          | returned outR =>
            have hEqOut := hPostR b rfl
            rw [hEqOut]
            exact ⟨b, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
          | unwound _ => exact False.elim hPostR
          | aborted _ => cases hPostR.1)
  have hNullUB : CppFaultsUB canaryCppFirstByteUncheckedProg qNull := by
    let s0Null : CppState := {
      frames := [{
        defId := 0
        blockId := 0
        stmtIdx := 0
        locals := [.uninit, .val (.ptr none 0 none), .val (.int .w64 .unsigned 0)]
        retDst := none
        retBlock := 0
        stackAllocs := []
      }]
      mem := qNull.mem
    }
    exact cppFaultsUB_of_trace canaryCppFirstByteUncheckedProg qNull s0Null s0Null
      rfl (CppReaches.refl s0Null) rfl
  have hUbRef :
      ExecUbRefines (CppProfileRung0 sbCppPolicy []) MirProfileV2
        canaryCppFirstByteUncheckedProg canaryMirFirstByteProg
        qNull canaryMirEmptySliceQuery canaryU8RetRel :=
    execUbRefines_cpp_to_mirV2_on_baseUB rfl hNullUB
      canaryMirFirstByte_empty_exec rfl
  have hNvC : NonVacuousEntry (CppProfileRung0 sbCppPolicy [])
      canaryCppFirstByteBody dBase :=
    Or.inl ⟨canaryCppByte1Query (UInt8.ofNat 42),
      ⟨validCppMemory_canaryByte1 (UInt8.ofNat 42), rfl, rfl, rfl⟩,
      ⟨UInt8.ofNat 42, rfl⟩⟩
  have hNvR : NonVacuousEntry MirProfileV2 canaryMirFirstByteBody
      canaryMirFirstByteContract.behaviorPre :=
    Or.inl ⟨canaryMirByte1Query (UInt8.ofNat 42),
      ⟨rfl, rfl, rfl, rfl, rfl⟩,
      ⟨UInt8.ofNat 42, rfl⟩⟩
  exact ⟨hContract, hPart, hUbRef, hNvC, hNvR⟩

/-! ### Canary 2: `MirSymExec.V2` Flag Selector with `ChangeSlice` -/

/-- C11 helper: `bool flag_second(bool keep, bool x) { return x; }`. -/
@[expose] def canaryCppFlagSecondBody : CppBody where
  identity := "symbridge_canary::flag_second_c"
  isExternal := false
  sig := { abi := .c, params := [.bool, .bool], ret := .bool }
  locals := [
    { ty := .bool, isParam := false, isConst := false },
    { ty := .bool, isParam := true, isConst := false },
    { ty := .bool, isParam := true, isConst := false }
  ]
  blocks := [{
    stmts := [
      .assign { base := 0, projs := [] } .bool
        (.readPlace { base := 2, projs := [] } .bool)
    ]
    term := .ret
  }]
  entryBlock := 0

/-- Single-function C11 program wrapping `canaryCppFlagSecondBody`. -/
@[expose] def canaryCppFlagSecondProg : CppProgram where
  policy := sbCppPolicy
  isPartial := false
  records := []
  bodies := [canaryCppFlagSecondBody]
  entryDefId := 0

/-- Hand-constructed `Trusted.MirAst` Profile v2 body modeling
`fn flag_select(keep: bool, x: bool) -> bool { if keep { x } else { !x } }`. -/
@[expose] def canaryMirFlagSelectBody : Body where
  identity := "symbridge_canary::flag_select_rs"
  isUnsafe := false
  argumentCount := 2
  locals := [.bool, .bool, .bool]
  basicBlocks := [
    { statements := []
      terminator := .switchInt (.copy ⟨1, []⟩) {
        branches := [(BitVec.ofNat 128 0, 2)]
        otherwise := 1
      } },
    { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))]
      terminator := .return_ },
    { statements := [.assign ⟨0, []⟩ (.unaryOp .not (.copy ⟨2, []⟩))]
      terminator := .return_ }
  ]

/-- Single-function Rust Profile v2 program wrapping
`canaryMirFlagSelectBody`. -/
@[expose] def canaryMirFlagSelectProg : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [canaryMirFlagSelectBody]

/-- Input adapter mapping C11 `(bool, bool)` queries to Rust Profile v2
`(bool, bool)` queries with empty caller memory. -/
@[expose] def canaryBool2Adapter : InputAdapter CppQuery Query :=
  InputAdapter.ofPartialFn
    (fun q => ∃ keep x : Bool, q = { args := [.bool keep, .bool x] })
    (fun q =>
      match q.args with
      | [.bool keep, .bool x] => { args := [.bool keep, .bool x], callerMem := ⟨[]⟩ }
      | _ => { args := [], callerMem := ⟨[]⟩ })

/-- Exact boolean return outcome relation (`bC = bR`). -/
@[expose] def canaryBoolRetRel :
    ComposableOutcomeRel CppVal CppMemory Val CallerMemory where
  onDefined := fun oC oR =>
    ∃ b : Bool,
      (∃ mC, oC = .returned (.bool b) mC) ∧
      (∃ mR, oR = .returned (.bool b) mR)
  onBaseUB := fun _ => False
  requireBaseDefined := true

/-- Intentional `ChangeSlice`: on `keep = false`, C11 returns `x` while Rust
returns `!x`. -/
@[expose] def canaryFlagInvertSlice :
    ChangeSlice CppQuery CppVal CppMemory Query Val CallerMemory where
  id := "invert_when_keep_false"
  when := fun q => ∃ x : Bool, q = { args := [.bool false, .bool x] }
  oldClaim := fun q oC =>
    ∀ x : Bool, q = { args := [.bool false, .bool x] } →
      ∃ mC, oC = .returned (.bool x) mC
  newClaim := fun q oR =>
    ∀ x : Bool, q = { args := [.bool false, .bool x], callerMem := ⟨[]⟩ } →
      ∃ mR, oR = .returned (.bool (!x)) mR

/-- `SafeContractV2` for `canaryMirFlagSelectBody`. -/
@[expose] def canaryMirFlagSelectContract : SafeContractV2 where
  behaviorPre := fun _ => True
  effects := EffectMaskV2.noAbort
  postReturn := fun q out =>
    ∀ keep x : Bool, q.args = [.bool keep, .bool x] →
      out = ⟨.bool (if keep then x else !x), q.callerMem⟩
  postAbort := fun _ _ => False

/-- Symbolic tree produced by `Anneal.MirSymExec.V2.symExecTreeV2` on
`canaryMirFlagSelectBody` (`rfl`). -/
private theorem canaryMirFlagSelect_symTree :
    symExecTreeV2 canaryMirFlagSelectBody SymCutConfigV2.empty 8
      (initSymFrameV2 0 canaryMirFlagSelectBody) [] =
      .ok (.splitBool (.arg 0) []
        (.ret .bool (.boolNot (.arg 1))
          [.checkVal (.arg 1) .bool, .checkVal (.boolNot (.arg 1)) .bool])
        (.ret .bool (.arg 1) [.checkVal (.arg 1) .bool])) :=
  rfl

/-- Discharge `execProgV2` universally for `canaryMirFlagSelectBody` via
`execProgV2_of_symExecTreeV2`. -/
private theorem canaryMirFlagSelect_exec_via_symExec {q : Query}
    {keep x : Bool}
    (hValid : ValidEntryArgsV2 canaryMirFlagSelectBody q)
    (hArgs : q.args = [.bool keep, .bool x]) :
    ∃ fuel : Nat,
      execProgV2 canaryMirFlagSelectProg fuel q
        (fun o => o = .returned ⟨.bool (if keep then x else !x), q.callerMem⟩) := by
  have hArgLen : ∀ k, k < canaryMirFlagSelectBody.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v := by
    intro k hk
    rw [hArgs]
    cases k with
    | zero => exact ⟨.bool keep, rfl⟩
    | succ k' =>
      cases k' with
      | zero => exact ⟨.bool x, rfl⟩
      | succ k'' =>
        exact False.elim (Nat.not_lt_zero k''
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  have hEv0 : (SymValV2.arg 0).evalInMem q.args q.callerMem = some (.bool keep) := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hEv1 : (SymValV2.arg 1).evalInMem q.args q.callerMem = some (.bool x) := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hEvNot1 :
      (SymValV2.boolNot (.arg 1)).evalInMem q.args q.callerMem = some (.bool (!x)) := by
    rw [SymValV2.evalInMem_boolNot, hEv1]; rfl
  have hHolds :
      SymTreeHoldsV2 canaryMirFlagSelectProg q
        (fun o => o = .returned ⟨.bool (if keep then x else !x), q.callerMem⟩)
        (fun _ _ _ => False) (fun _ _ _ _ _ _ => False)
        (.splitBool (.arg 0) []
          (.ret .bool (.boolNot (.arg 1))
            [.checkVal (.arg 1) .bool, .checkVal (.boolNot (.arg 1)) .bool] .entry)
          (.ret .bool (.arg 1) [.checkVal (.arg 1) .bool] .entry)) := by
    refine ⟨trivial, keep, hEv0, ?_, ?_⟩
    · intro hF
      subst hF
      refine ⟨⟨⟨.bool x, hEv1, rfl⟩, ⟨.bool (!x), hEvNot1, rfl⟩, trivial⟩,
        entryMemoryWithCaller q.callerMem, .bool (!x), rfl, hEvNot1, rfl, rfl, ?_⟩
      rw [extractCallerMemory_entry q.callerMem hValid.1]; rfl
    · intro hT
      subst hT
      refine ⟨⟨⟨.bool x, hEv1, rfl⟩, trivial⟩,
        entryMemoryWithCaller q.callerMem, .bool x, rfl, hEv1, rfl, rfl, ?_⟩
      rw [extractCallerMemory_entry q.callerMem hValid.1]; rfl
  exact execProgV2_of_symExecTreeV2
    (p := canaryMirFlagSelectProg) (defId := 0) (body := canaryMirFlagSelectBody)
    rfl rfl hValid rfl hArgLen canaryMirFlagSelect_symTree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) hHolds

/-- Universal C11 terminating trace for `canaryCppFlagSecondBody`. -/
private theorem canaryCppFlagSecond_exec (keep x : Bool) :
    ∃ s0 sEnd : CppState,
      initCppState canaryCppFlagSecondProg { args := [.bool keep, .bool x] } =
        .ok s0 ∧
      CppReaches canaryCppFlagSecondProg s0 sEnd ∧
      Trusted.CppSemantics.evalStep canaryCppFlagSecondProg sEnd =
        .done (.returned { ret := .bool x }) := by
  cases keep <;> cases x <;>
    exact ⟨_, _, rfl, cppReaches_single _ rfl, rfl⟩

/-- Invert `checkValV2 v .bool = true`. -/
private theorem checkValV2_bool_inv :
    ∀ {v : Val}, checkValV2 v .bool = true → ∃ b : Bool, v = .bool b
  | .bool b, _ => ⟨b, rfl⟩
  | .scalar _, h => by cases h
  | .ptr _, h => by cases h
  | .slicePtr _ _, h => by cases h
  | .vec _ _ _, h => by cases h
  | .boxPtr _ optLen, h => by cases optLen <;> cases h
  | .rangeTo _, h => by cases h
  | .rangeFrom _, h => by cases h
  | .range _ _, h => by cases h
  | .optionVal optV, h => by cases optV <;> cases h
  | .char _, h => by cases h
  | .ordering _, h => by cases h
  | .unit, h => by cases h
  | .enumVal _ _, h => by cases h
  | .tuple _, h => by cases h
  | .array _, h => by cases h
  | .bytes _, h => by cases h
  | .adtVal _ _, h => by cases h
  | .dynPtr _ _, h => by cases h
  | .dynMeta _, h => by cases h

/-- Canary 2 (`Anneal.MirSymExec.V2` + `BodySatisfiesSafeContractV2` +
`EquivPartitionContract` with `ChangeSlice`, `DeltaWitnessRealized`,
`SourceNonUBWitness`, and `NonVacuousEntry`). -/
theorem canary_symBridge_mirSymExecV2_flag_select_changeSlice :
    let dBase : CppQuery → Prop :=
      fun q => ∃ keep x : Bool, q = { args := [.bool keep, .bool x] }
    BodySatisfiesSafeContractV2 canaryMirFlagSelectProg 0 canaryMirFlagSelectBody
      canaryMirFlagSelectContract ∧
    EquivPartitionContract (CppProfileRung0 sbCppPolicy []) MirProfileV2
      canaryCppFlagSecondProg canaryMirFlagSelectProg
      dBase canaryBool2Adapter canaryBoolRetRel [canaryFlagInvertSlice] [] ∧
    NonVacuousEntry (CppProfileRung0 sbCppPolicy []) canaryCppFlagSecondBody dBase ∧
    NonVacuousEntry MirProfileV2 canaryMirFlagSelectBody
      canaryMirFlagSelectContract.behaviorPre := by
  intro dBase
  have hContract :
      BodySatisfiesSafeContractV2 canaryMirFlagSelectProg 0 canaryMirFlagSelectBody
        canaryMirFlagSelectContract := by
    apply bodySatisfiesSafeContractV2_of_execProgV2 rfl rfl
    intro q hValid _
    let ⟨v0, v1, hA, hC0, hC1⟩ := checkArgsMatchV2_pair_inv hValid.2.1
    let ⟨keep, hv0⟩ := checkValV2_bool_inv hC0
    let ⟨x, hv1⟩ := checkValV2_bool_inv hC1
    rw [hv0, hv1] at hA
    let ⟨f, hEx⟩ := canaryMirFlagSelect_exec_via_symExec hValid hA
    refine ⟨f, execProgV2_mono (fun o ho => ?_) hEx⟩
    rw [ho]
    intro k' x' hEq
    rw [hA] at hEq
    injection hEq with h0 h1
    injection h0 with hk
    injection h1 with h1' _
    injection h1' with hx
    subst hk; subst hx; rfl
  have hSrc :
      SourceNonUBWitness (CppProfileRung0 sbCppPolicy []) canaryCppFlagSecondProg
        (fun q => dBase q ∧ ∀ d : DropSupportSlice CppQuery, d ∈ [] → ¬ d.when q)
        [canaryFlagInvertSlice] := by
    let ⟨s0, sEnd, hInit, hReach, hDone⟩ := canaryCppFlagSecond_exec true true
    exact sourceNonUBWitness_of_cppTrace
      ⟨⟨true, true, rfl⟩, fun _ h => by cases h⟩
      (fun s hMem hWhen => by
        cases hMem with
        | head _ =>
          cases hWhen with
          | intro _ hEq =>
            injection hEq with hArgs _
            injection hArgs with hB _
            cases hB
        | tail _ hT => cases hT)
      hInit hReach hDone
  have hBaseChar :
      BaseCharacterization (CppProfileRung0 sbCppPolicy []) canaryCppFlagSecondProg
        (fun q => dBase q ∧ ∀ d : DropSupportSlice CppQuery, d ∈ [] → ¬ d.when q)
        canaryFlagInvertSlice := by
    intro qC _ hWhen
    cases hWhen with
    | intro x hq =>
      subst hq
      let ⟨s0, sEnd, hInit, hReach, hDone⟩ := canaryCppFlagSecond_exec false x
      let ⟨hWfC, _, _, hUniqC⟩ :=
        cppTerminates_of_trace canaryCppFlagSecondProg _ s0 sEnd _ hInit hReach hDone
      refine ⟨hWfC, hWfC.2.1 .undefined, ?_⟩
      intro oB hPB x' hEq
      cases hPB with
      | intro tC htC =>
        injection hEq with hArgs _
        injection hArgs with _ hRest
        injection hRest with hX _
        injection hX with hxe
        subst hxe
        rw [← htC.2, hUniqC tC htC.1]
        exact ⟨_, rfl⟩
  have hDelta :
      DeltaWitnessRealized (CppProfileRung0 sbCppPolicy []) MirProfileV2
        canaryCppFlagSecondProg canaryMirFlagSelectProg canaryBool2Adapter
        (fun q => dBase q ∧ ∀ d : DropSupportSlice CppQuery, d ∈ [] → ¬ d.when q)
        canaryBoolRetRel canaryFlagInvertSlice := by
    let ⟨s0, sEnd, hInit, hReach, hDone⟩ := canaryCppFlagSecond_exec false true
    have hValidR :
        ValidEntryArgsV2 canaryMirFlagSelectBody
          { args := [.bool false, .bool true], callerMem := ⟨[]⟩ } :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    let ⟨fR, hExecR⟩ := canaryMirFlagSelect_exec_via_symExec hValidR rfl
    exact deltaWitnessRealized_of_cppTrace_and_mirExec
      ⟨⟨false, true, rfl⟩, fun _ h => by cases h⟩
      ⟨false, true, rfl⟩ ⟨⟨false, true, rfl⟩, rfl⟩ ⟨true, rfl⟩
      hInit hReach hDone hExecR
      (fun x' hEq => by
        injection hEq with hArgs _; injection hArgs with _ hR
        injection hR with hX _; injection hX with hx; subst hx; exact ⟨_, rfl⟩)
      (fun x' hEq => by
        injection hEq with hArgs _; injection hArgs with _ hR
        injection hR with hX _; injection hX with hx; subst hx; exact ⟨_, rfl⟩)
      (fun hAgree => by
        let ⟨b, ⟨_, h1⟩, ⟨_, h2⟩⟩ := hAgree
        injection h1 with hB1 _
        injection h2 with hB2 _
        injection hB1 with hb1
        injection hB2 with hb2
        rw [← hb1] at hb2
        cases hb2)
  have hPart :
      EquivPartitionContract (CppProfileRung0 sbCppPolicy []) MirProfileV2
        canaryCppFlagSecondProg canaryMirFlagSelectProg
        dBase canaryBool2Adapter canaryBoolRetRel [canaryFlagInvertSlice] [] := by
    apply equivPartitionContract_singleChange_of_symBridge hContract
      (fun qB hD => hD) hSrc _ hBaseChar _ hDelta
    · intro qC qR hD hNotCh hRel
      cases hD with
      | intro keep h1 =>
        cases h1 with
        | intro x hqC =>
          subst hqC
          cases keep with
          | false => exact False.elim (hNotCh ⟨x, rfl⟩)
          | true =>
            have hqR : qR = { args := [.bool true, .bool x], callerMem := ⟨[]⟩ } :=
              hRel.2
            subst hqR
            let ⟨s0, sEnd, hInit, hReach, hDone⟩ := canaryCppFlagSecond_exec true x
            have hValidR :
                ValidEntryArgsV2 canaryMirFlagSelectBody
                  { args := [.bool true, .bool x], callerMem := ⟨[]⟩ } :=
              ⟨rfl, rfl, rfl, rfl, rfl⟩
            let ⟨fR, hExecR⟩ := canaryMirFlagSelect_exec_via_symExec hValidR rfl
            exact execUbRefines_cpp_to_mirV2_on_defined hInit hReach hDone hExecR
              ⟨x, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · intro qC qR _ hWhen hRel
      cases hWhen with
      | intro x hqC =>
        subst hqC
        have hqR : qR = { args := [.bool false, .bool x], callerMem := ⟨[]⟩ } :=
          hRel.2
        subst hqR
        let ⟨s0, sEnd, hInit, hReach, hDone⟩ := canaryCppFlagSecond_exec false x
        let ⟨_, hNoDivC, _, _⟩ :=
          cppTerminates_of_trace canaryCppFlagSecondProg _ s0 sEnd _ hInit hReach hDone
        have hValidR :
            ValidEntryArgsV2 canaryMirFlagSelectBody
              { args := [.bool false, .bool x], callerMem := ⟨[]⟩ } :=
          ⟨rfl, rfl, rfl, rfl, rfl⟩
        let ⟨fR, hExecR⟩ := canaryMirFlagSelect_exec_via_symExec hValidR rfl
        let ⟨_, _, hNoDivR, _⟩ := spec_and_behaviorV2_of_exec_eq hExecR
        refine ⟨hValidR, trivial,
          ⟨fun h => False.elim (hNoDivR h), fun h => False.elim (hNoDivC h)⟩, ?_⟩
        intro tR hPostR x' hEq
        cases tR with
        | returned outR =>
          injection hEq with hArgs _
          injection hArgs with _ hR
          injection hR with hX _
          injection hX with hx
          subst hx
          rw [hPostR false x rfl]
          exact ⟨_, rfl⟩
        | unwound _ => exact False.elim hPostR
        | aborted _ => cases hPostR.1
  have hNvC : NonVacuousEntry (CppProfileRung0 sbCppPolicy [])
      canaryCppFlagSecondBody dBase :=
    Or.inl ⟨{ args := [.bool true, .bool true] }, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨true, true, rfl⟩⟩
  have hNvR : NonVacuousEntry MirProfileV2 canaryMirFlagSelectBody
      canaryMirFlagSelectContract.behaviorPre :=
    Or.inl ⟨{ args := [.bool true, .bool true], callerMem := ⟨[]⟩ },
      ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
  exact ⟨hContract, hPart, hNvC, hNvR⟩

/-! ### Canary 3: Rust-to-Rust `&[u8]` Slice Reborrow via `MirSymExec.V2` -/

/-- Rust MIR `fn pass_bytes(s: &[u8]) -> &[u8] { s }`. -/
@[expose] def canaryMirSlicePassBody : Body where
  identity := "symbridge_canary::pass_bytes_rs"
  isUnsafe := false
  argumentCount := 1
  locals := [sbMirU8SliceRef, sbMirU8SliceRef]
  basicBlocks := [{
    statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
    terminator := .return_
  }]

/-- Rust MIR `fn reborrow_bytes(s: &[u8]) -> &[u8] { &*s }`. -/
@[expose] def canaryMirSliceReborrowBody : Body where
  identity := "symbridge_canary::reborrow_bytes_rs"
  isUnsafe := false
  argumentCount := 1
  locals := [sbMirU8SliceRef, sbMirU8SliceRef]
  basicBlocks := [{
    statements := [.assign ⟨0, []⟩ (.ref .shared ⟨1, [.deref]⟩)]
    terminator := .return_
  }]

/-- Program wrapping `canaryMirSlicePassBody`. -/
@[expose] def canaryMirSlicePassProg : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [canaryMirSlicePassBody]

/-- Program wrapping `canaryMirSliceReborrowBody`. -/
@[expose] def canaryMirSliceReborrowProg : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [canaryMirSliceReborrowBody]

/-- Canary 3 (`Anneal.MirSymExec.V2` universal `&[u8]` slice reborrow
equivalence): proves `SafeTwinV2QueryEquiv` (under `exactAllocAlphaRel`) and
`ExecUbRefines MirProfileV2 MirProfileV2` across ALL `ValidEntryArgsV2` `&[u8]`
queries with `NonVacuousEntry` witnesses. -/
theorem canary_symBridge_mirSymExecV2_slice_reborrow :
    (∀ q : Query, ValidEntryArgsV2 canaryMirSlicePassBody q →
      SafeTwinV2QueryEquiv canaryMirSlicePassProg canaryMirSliceReborrowProg
        q q exactAllocAlphaRel ∧
      ExecUbRefines MirProfileV2 MirProfileV2
        canaryMirSlicePassProg canaryMirSliceReborrowProg q q
        (ComposableOutcomeRel.exact (fun o₁ o₂ =>
          ∃ t₁ t₂ : TerminalOut,
            mapMirTerminalOut t₁ = o₁ ∧ mapMirTerminalOut t₂ = o₂ ∧
            exactAllocAlphaRel t₁ t₂))) ∧
    NonVacuousEntry MirProfileV2 canaryMirSlicePassBody (fun _ => True) ∧
    NonVacuousEntry MirProfileV2 canaryMirSliceReborrowBody (fun _ => True) := by
  have hTreePass :
      symExecTreeV2 canaryMirSlicePassBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 canaryMirSlicePassBody) [] =
        .ok (.ret sbMirU8SliceRef (.arg 0) [.checkVal (.arg 0) sbMirU8SliceRef]) :=
    rfl
  have hTreeReb :
      symExecTreeV2 canaryMirSliceReborrowBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 canaryMirSliceReborrowBody) [] =
        .ok (.ret sbMirU8SliceRef (.arg 0)
          [.reborrowValid .entry .shared (.slice sbMirU8) (.arg 0),
           .checkVal (.arg 0) sbMirU8SliceRef] .entry) :=
    rfl
  refine ⟨?_,
    Or.inl ⟨canaryMirEmptySliceQuery, ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial⟩,
    Or.inl ⟨canaryMirEmptySliceQuery, ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial⟩⟩
  intro q hValid
  have hMatch : checkArgsMatchV2 q.args [sbMirU8SliceRef] = true := hValid.2.1
  let ⟨v, hArgs, hChk⟩ := checkArgsMatchV2_singleton_inv hMatch
  have hRV : refsValidInMem (entryMemoryWithCaller q.callerMem)
      sbMirU8SliceRef v = true := by
    have h := hValid.2.2.1
    rw [hArgs] at h
    change (refsValidInMem (entryMemoryWithCaller q.callerMem)
      sbMirU8SliceRef v && true) = true at h
    cases hR : refsValidInMem (entryMemoryWithCaller q.callerMem)
      sbMirU8SliceRef v with
    | true => rfl
    | false => rw [hR] at h; cases h
  have hRefOk :
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared
        (.slice sbMirU8) v = .ok () := by
    unfold refsValidInMem sbMirU8SliceRef at hRV
    dsimp only at hRV
    cases hR : refValidInMem (entryMemoryWithCaller q.callerMem) .shared
        (.slice sbMirU8) v with
    | ok u => cases u; rfl
    | error _ => rw [hR] at hRV; cases hRV
  have hDisj :
      spansPairwiseDisjoint
        (valueAccessSpans (entryMemoryWithCaller q.callerMem)
          sbMirU8SliceRef v) = true := by
    have h := hValid.2.2.2.1
    rw [hArgs] at h
    change spansPairwiseDisjoint (refAccessSpans sbMirU8SliceRef v ++ []) = true at h
    rw [List.append_nil] at h
    exact h
  have hArgLen : ∀ k, k < 1 →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨v, rfl⟩
    | succ k' => exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
  have hEv0 : (SymValV2.arg 0).evalInMem q.args q.callerMem = some v := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hValidReb : ValidEntryArgsV2 canaryMirSliceReborrowBody q := hValid
  have hEq := safeTwinV2QueryEquiv_of_symExecTreeV2
    (pSafe := canaryMirSlicePassProg) (safeId := 0) (bodySafe := canaryMirSlicePassBody)
    (pCand := canaryMirSliceReborrowProg) (candId := 0)
    (bodyCand := canaryMirSliceReborrowBody)
    (outSafe := .returned ⟨v, q.callerMem⟩) (outCand := .returned ⟨v, q.callerMem⟩)
    (onCutBlockS := fun _ _ _ => False) (onCutBlockC := fun _ _ _ => False)
    (onCutCallS := fun _ _ _ _ _ _ => False) (onCutCallC := fun _ _ _ _ _ _ => False)
    rfl rfl hValid rfl hArgLen hTreePass
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    (SymTreeHoldsV2.ret_entry ⟨⟨v, hEv0, hChk⟩, trivial⟩ hValid.1 hEv0 hRV hDisj rfl)
    rfl rfl hValidReb rfl hArgLen hTreeReb
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    (SymTreeHoldsV2.ret_entry
      ⟨⟨entryMemoryWithCaller q.callerMem, v, rfl, hEv0, hRefOk⟩,
        ⟨v, hEv0, hChk⟩, trivial⟩ hValid.1 hEv0 hRV hDisj rfl)
    (exactAllocAlphaRel_refl _)
  exact ⟨hEq, execUbRefines_mirV2_of_safeTwinV2 hEq⟩

end Anneal.SafeTwin

end
