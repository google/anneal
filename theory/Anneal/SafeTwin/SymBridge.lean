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

public section

/-!
# Symbolic & Contract Bridge for `SafeTwin` (`Anneal.SafeTwin.SymBridge`)

Connects production Rust Profile v2 proofs (`Anneal.MirWp`,
`Anneal.MirSymExec.V2`, and `Trusted.MirSemantics.BodySatisfiesSafeContractV2`)
and Rung-0 C11 proofs (`Anneal.CppEquiv`) directly into `Anneal.SafeTwin.V2`
and `Anneal.SafeTwin.Refines`, avoiding separate hand-flattened Rust twin
models:

1. **Rust-Side `MirWp` / `MirSymExec.V2` / `BodySatisfiesSafeContractV2`
   Bridge:**
   - `execProgV2_of_symExecTreeV2`, `safeTwinV2QueryEquiv_of_symExecTreeV2`,
     and `execUbRefines_mirV2_of_symExecTreeV2`: lift verified
     `Anneal.MirSymExec.V2` symbolic trees into `execProgV2`,
     `SafeTwinV2QueryEquiv`, and `ExecUbRefines`.
   - `execUbRefines_of_bodySatisfiesSafeContractV2_on_defined` and
     `execUbRefines_of_bodySatisfiesSafeContractV2_on_baseUB`: consume
     `BodySatisfiesSafeContractV2` postconditions paired with termination
     witnesses to discharge `ExecUbRefines` on defined and UB base queries.
2. **C11-Side `Anneal.CppEquiv` & `c_ptr_len_to_slice` `InputAdapter` Bridge:**
   - Computable C11-to-Rust byte and allocation translators
     (`cppByteToAllocByte`, `cppBytesToAllocBytes`, `cppAllocToRustAlloc`,
     `cppMemToCallerMem`) and reusable `InputAdapter.ofPartialFn` adapters
     (`cPtrLenToSliceAdapter` for `(ptr, len) <-> &[u8]` / `&mut [u8]` and
     `cInOutBufsToSlicesAdapter` for disjoint `(in_ptr, in_len, out_ptr,
     out_len) <-> (&[u8], &mut [u8])`) with post-call buffer agreement
     (`cppRustBufSliceAgree`).
   - `execUbRefines_cpp_to_mirV2_of_biTotalEquiv`,
     `execUbRefines_cpp_to_mirV2_of_loopInv`, and
     `execUbRefines_cpp_to_mirV2_of_symExecTreeV2_{on_defined,on_baseUB}`
     bridging `Anneal.CppEquiv` into `SafeTwin.Refines`, plus reusable
     `SourceNonUBWitness` and `DeltaWitnessRealized` builders.
3. **`EquivPartitionContract` Builders & Non-Vacuous Canaries:**
   - `equivPartitionContract_default_of_symBridge` and
     `equivPartitionContract_singleChange_of_symBridge` assemble full
     `EquivPartitionContract` proofs from `BodySatisfiesSafeContractV2`,
     `MirSymExec.V2`, and `CppEquiv` components.
   - Three self-contained non-vacuous canaries with `NonVacuousEntry`
     witnesses over hand-constructed `Trusted.MirAst` and `Trusted.CppAst`
     bodies: (a) C11 `(ptr, len)` to Rust `&[u8]` first-byte read
     (`cPtrLenToSliceAdapter .shared` on non-null queries plus a separate
     `ExecUbRefines` witness for `NULL`-deref UB upgrading to safe zero
     return), (b) `symExecTreeV2` flag selector with an intentional
     `ChangeSlice` (`DeltaWitnessRealized` + `SourceNonUBWitness`), and
     (c) Rust-to-Rust `&[u8]` slice reborrow equivalence via `symExecTreeV2`.
-/

namespace Anneal.SafeTwin

open Trusted.Framework Trusted.CppAst Trusted.CppSemantics
open Trusted.MirAst Trusted.MirSemantics
open Anneal.CppEquiv Anneal.MirWp Anneal.MirSymExec.V2

/-! ## Part I: Rust `MirSymExec.V2` & `BodySatisfiesSafeContractV2` Bridges -/

/-- Package a verified `symExecTreeV2` derivation as an existential-fuel
`execProgV2` certificate (`0` manual fuel arithmetic). -/
theorem execProgV2_of_symExecTreeV2 {p : Program} {defId : DefId} {body : Body}
    {q : Query} {cuts : SymCutConfigV2} {fuel : Nat} {tree : SymTreeV2}
    {out : TerminalOut}
    {onCutBlock : BasicBlockId → FrameState → Prop}
    {onCutCall : DefId → List Val → Trusted.MirAst.LocalId → BasicBlockId → FrameState → Prop}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false)
    (hArgLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v)
    (hExec : symExecTreeV2 body cuts fuel (initSymFrameV2 defId body) [] =
      .ok tree)
    (hCutBlock : ∀ bb fr, onCutBlock bb fr →
      RunsV2 (entryProgForBody p defId) (fun o => o = out)
        (stateV2 fr q.callerMem (entryMemoryWithCaller q.callerMem)))
    (hCutCall : ∀ callee argVals dst tgt fr,
      onCutCall callee argVals dst tgt fr →
      RunsV2 (entryProgForBody p defId) (fun o => o = out)
        (stateV2 fr q.callerMem (entryMemoryWithCaller q.callerMem)))
    (hHolds : SymTreeHoldsV2 (entryProgForBody p defId) q (fun o => o = out)
      onCutBlock onCutCall tree) :
    ∃ execFuel : Nat,
      execProgV2 (entryProgForBody p defId) execFuel q (fun o => o = out) := by
  let ctx : BodyCtx := ⟨p, defId, body⟩
  have hInit := ctx.initStateV2_ok_frameV2 hBody hAdm hValid hNoRaw
  have hConc := initSymFrameV2_concretize (defId := defId) hArgLen
  have hBody' :
      Trusted.MirSemantics.getElem? (entryProgForBody p defId).bodies defId =
        some body := hBody
  have hRuns :=
    symExecTreeV2_sound hValid.1 hCutBlock hCutCall hBody' hConc hExec hHolds
  exact execProgV2_of_runsV2 hInit hRuns

/-- Lift two `symExecTreeV2` derivations on `(bodySafe, bodyCand)` directly into
`SafeTwinV2QueryEquiv`. -/
theorem safeTwinV2QueryEquiv_of_symExecTreeV2
    {pSafe pCand : Program} {safeId candId : DefId} {bodySafe bodyCand : Body}
    {qSafe qCand : Query} {cutsS cutsC : SymCutConfigV2}
    {fuelS fuelC : Nat} {treeS treeC : SymTreeV2}
    {outSafe outCand : TerminalOut}
    {relOut : TerminalOut → TerminalOut → Prop}
    {onCutBlockS onCutBlockC : BasicBlockId → FrameState → Prop}
    {onCutCallS onCutCallC :
      DefId → List Val → Trusted.MirAst.LocalId → BasicBlockId → FrameState → Prop}
    (hBodyS : Trusted.MirSemantics.getElem? pSafe.bodies safeId = some bodySafe)
    (hAdmS : BodyStaticAdmittedV2 pSafe bodySafe = true)
    (hValidS : ValidEntryArgsV2 bodySafe qSafe)
    (hNoRawS : tyListHasRawPtrV2
      ((bodySafe.locals.drop 1).take bodySafe.argumentCount) = false)
    (hArgLenS : ∀ k, k < bodySafe.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? qSafe.args k = some v)
    (hExecS : symExecTreeV2 bodySafe cutsS fuelS
      (initSymFrameV2 safeId bodySafe) [] = .ok treeS)
    (hCutBS : ∀ bb fr, onCutBlockS bb fr →
      RunsV2 (entryProgForBody pSafe safeId) (fun o => o = outSafe)
        (stateV2 fr qSafe.callerMem (entryMemoryWithCaller qSafe.callerMem)))
    (hCutCS : ∀ callee argVals dst tgt fr,
      onCutCallS callee argVals dst tgt fr →
      RunsV2 (entryProgForBody pSafe safeId) (fun o => o = outSafe)
        (stateV2 fr qSafe.callerMem (entryMemoryWithCaller qSafe.callerMem)))
    (hHoldsS : SymTreeHoldsV2 (entryProgForBody pSafe safeId) qSafe
      (fun o => o = outSafe) onCutBlockS onCutCallS treeS)
    (hBodyC : Trusted.MirSemantics.getElem? pCand.bodies candId = some bodyCand)
    (hAdmC : BodyStaticAdmittedV2 pCand bodyCand = true)
    (hValidC : ValidEntryArgsV2 bodyCand qCand)
    (hNoRawC : tyListHasRawPtrV2
      ((bodyCand.locals.drop 1).take bodyCand.argumentCount) = false)
    (hArgLenC : ∀ k, k < bodyCand.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? qCand.args k = some v)
    (hExecC : symExecTreeV2 bodyCand cutsC fuelC
      (initSymFrameV2 candId bodyCand) [] = .ok treeC)
    (hCutBC : ∀ bb fr, onCutBlockC bb fr →
      RunsV2 (entryProgForBody pCand candId) (fun o => o = outCand)
        (stateV2 fr qCand.callerMem (entryMemoryWithCaller qCand.callerMem)))
    (hCutCC : ∀ callee argVals dst tgt fr,
      onCutCallC callee argVals dst tgt fr →
      RunsV2 (entryProgForBody pCand candId) (fun o => o = outCand)
        (stateV2 fr qCand.callerMem (entryMemoryWithCaller qCand.callerMem)))
    (hHoldsC : SymTreeHoldsV2 (entryProgForBody pCand candId) qCand
      (fun o => o = outCand) onCutBlockC onCutCallC treeC)
    (hRel : relOut outSafe outCand) :
    SafeTwinV2QueryEquiv
      (entryProgForBody pSafe safeId) (entryProgForBody pCand candId)
      qSafe qCand relOut := by
  let ⟨fS, hES⟩ :=
    execProgV2_of_symExecTreeV2 hBodyS hAdmS hValidS hNoRawS hArgLenS hExecS
      hCutBS hCutCS hHoldsS
  let ⟨fC, hEC⟩ :=
    execProgV2_of_symExecTreeV2 hBodyC hAdmC hValidC hNoRawC hArgLenC hExecC
      hCutBC hCutCC hHoldsC
  exact safeTwinV2QueryEquiv_of_execProgV2 hES hEC hRel

/-- Lift two `symExecTreeV2` derivations into `ExecUbRefines MirProfileV2
MirProfileV2` over `ComposableOutcomeRel.exact`. -/
theorem execUbRefines_mirV2_of_symExecTreeV2
    {pSafe pCand : Program} {safeId candId : DefId} {bodySafe bodyCand : Body}
    {qSafe qCand : Query} {cutsS cutsC : SymCutConfigV2}
    {fuelS fuelC : Nat} {treeS treeC : SymTreeV2}
    {outSafe outCand : TerminalOut}
    {relOut : TerminalOut → TerminalOut → Prop}
    {onCutBlockS onCutBlockC : BasicBlockId → FrameState → Prop}
    {onCutCallS onCutCallC :
      DefId → List Val → Trusted.MirAst.LocalId → BasicBlockId → FrameState → Prop}
    (hBodyS : Trusted.MirSemantics.getElem? pSafe.bodies safeId = some bodySafe)
    (hAdmS : BodyStaticAdmittedV2 pSafe bodySafe = true)
    (hValidS : ValidEntryArgsV2 bodySafe qSafe)
    (hNoRawS : tyListHasRawPtrV2
      ((bodySafe.locals.drop 1).take bodySafe.argumentCount) = false)
    (hArgLenS : ∀ k, k < bodySafe.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? qSafe.args k = some v)
    (hExecS : symExecTreeV2 bodySafe cutsS fuelS
      (initSymFrameV2 safeId bodySafe) [] = .ok treeS)
    (hCutBS : ∀ bb fr, onCutBlockS bb fr →
      RunsV2 (entryProgForBody pSafe safeId) (fun o => o = outSafe)
        (stateV2 fr qSafe.callerMem (entryMemoryWithCaller qSafe.callerMem)))
    (hCutCS : ∀ callee argVals dst tgt fr,
      onCutCallS callee argVals dst tgt fr →
      RunsV2 (entryProgForBody pSafe safeId) (fun o => o = outSafe)
        (stateV2 fr qSafe.callerMem (entryMemoryWithCaller qSafe.callerMem)))
    (hHoldsS : SymTreeHoldsV2 (entryProgForBody pSafe safeId) qSafe
      (fun o => o = outSafe) onCutBlockS onCutCallS treeS)
    (hBodyC : Trusted.MirSemantics.getElem? pCand.bodies candId = some bodyCand)
    (hAdmC : BodyStaticAdmittedV2 pCand bodyCand = true)
    (hValidC : ValidEntryArgsV2 bodyCand qCand)
    (hNoRawC : tyListHasRawPtrV2
      ((bodyCand.locals.drop 1).take bodyCand.argumentCount) = false)
    (hArgLenC : ∀ k, k < bodyCand.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? qCand.args k = some v)
    (hExecC : symExecTreeV2 bodyCand cutsC fuelC
      (initSymFrameV2 candId bodyCand) [] = .ok treeC)
    (hCutBC : ∀ bb fr, onCutBlockC bb fr →
      RunsV2 (entryProgForBody pCand candId) (fun o => o = outCand)
        (stateV2 fr qCand.callerMem (entryMemoryWithCaller qCand.callerMem)))
    (hCutCC : ∀ callee argVals dst tgt fr,
      onCutCallC callee argVals dst tgt fr →
      RunsV2 (entryProgForBody pCand candId) (fun o => o = outCand)
        (stateV2 fr qCand.callerMem (entryMemoryWithCaller qCand.callerMem)))
    (hHoldsC : SymTreeHoldsV2 (entryProgForBody pCand candId) qCand
      (fun o => o = outCand) onCutBlockC onCutCallC treeC)
    (hRel : relOut outSafe outCand) :
    ExecUbRefines MirProfileV2 MirProfileV2
      (entryProgForBody pSafe safeId) (entryProgForBody pCand candId)
      qSafe qCand
      (ComposableOutcomeRel.exact (fun o₁ o₂ =>
        ∃ t₁ t₂ : TerminalOut,
          mapMirTerminalOut t₁ = o₁ ∧ mapMirTerminalOut t₂ = o₂ ∧
          relOut t₁ t₂)) :=
  execUbRefines_mirV2_of_safeTwinV2
    (safeTwinV2QueryEquiv_of_symExecTreeV2
      hBodyS hAdmS hValidS hNoRawS hArgLenS hExecS hCutBS hCutCS hHoldsS
      hBodyC hAdmC hValidC hNoRawC hArgLenC hExecC hCutBC hCutCC hHoldsC hRel)

/-- Monotonicity of `execOutcomeStateV2` in its normal-termination
postcondition. -/
theorem execOutcomeStateV2_mono {p : Program}
    {onDone₁ onDone₂ : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (hImp : ∀ o, onDone₁ o → onDone₂ o) :
    ∀ {fuel : Nat} {s : State},
      execOutcomeStateV2 p onDone₁ onFault fuel s →
      execOutcomeStateV2 p onDone₂ onFault fuel s
  | 0, _, h => h
  | f + 1, s, h => by
    change (match evalStepV2 p s with
      | .step st' => execOutcomeStateV2 p onDone₁ onFault f st'
      | .done out => onDone₁ out
      | .fault k => onFault k) at h
    change (match evalStepV2 p s with
      | .step st' => execOutcomeStateV2 p onDone₂ onFault f st'
      | .done out => onDone₂ out
      | .fault k => onFault k)
    cases hS : evalStepV2 p s with
    | step st' => rw [hS] at h; exact execOutcomeStateV2_mono hImp h
    | done out => rw [hS] at h; exact hImp out h
    | fault k => rw [hS] at h; exact h

/-- Monotonicity of `execProgV2` in its postcondition. -/
theorem execProgV2_mono {p : Program} {fuel : Nat} {q : Query}
    {post₁ post₂ : TerminalOut → Prop}
    (hImp : ∀ o, post₁ o → post₂ o)
    (h : execProgV2 p fuel q post₁) :
    execProgV2 p fuel q post₂ := by
  unfold execProgV2 at h
  unfold execProgV2
  cases hInit : initStateV2 p q with
  | error _ => rw [hInit] at h; exact False.elim h
  | ok s₀ => rw [hInit] at h; exact execOutcomeStateV2_mono hImp h

/-- Discharge `BodySatisfiesSafeContractV2` from per-query `execProgV2`
certificates satisfying `contract.post q`. -/
theorem bodySatisfiesSafeContractV2_of_execProgV2
    {p : Program} {defId : DefId} {body : Body} {contract : SafeContractV2}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hAll : ∀ q : Query, ValidEntryArgsV2 body q → contract.behaviorPre q →
      ∃ fuel : Nat,
        execProgV2 (entryProgForBody p defId) fuel q (contract.post q)) :
    BodySatisfiesSafeContractV2 p defId body contract :=
  safeContract_soundness_of_execV2.2.1 p defId body contract hBody hAdm hAll

/-- Discharge `ExecUbRefines MBase MirProfileV2` on a well-formed, non-UB,
terminating base query directly from `BodySatisfiesSafeContractV2` plus a Rust
termination witness (`¬ DivergesV2` and an inhabited `BehaviorV2`). -/
theorem execUbRefines_of_bodySatisfiesSafeContractV2_on_defined
    {PB BB SB QB RB MB : Type}
    {MBase : ExecutionModel PB BB SB QB RB MB}
    {pBase : PB} {qBase : QB} {oB : TerminalOutcome RB MB}
    {pR : Program} {defIdR : DefId} {bodyR : Body}
    {contract : SafeContractV2} {qR : Query}
    {rel : ComposableOutcomeRel RB MB Val CallerMemory}
    (hWfB : MBase.wellFormed pBase qBase)
    (hNoUBB : ¬ MBase.faultsUB pBase qBase)
    (hNoDivB : ¬ MBase.diverges pBase qBase)
    (hProdB : MBase.produces pBase qBase oB)
    (hUniqB : ∀ oB', MBase.produces pBase qBase oB' → oB' = oB)
    (hContract : BodySatisfiesSafeContractV2 pR defIdR bodyR contract)
    (hValidR : ValidEntryArgsV2 bodyR qR)
    (hPreR : contract.behaviorPre qR)
    (hNoDivR : ¬ DivergesV2 (entryProgForBody pR defIdR) qR)
    (hExBehR : ∃ tR : TerminalOut, BehaviorV2 (entryProgForBody pR defIdR) qR tR)
    (hPostRel : ∀ tR : TerminalOut,
      contract.post qR tR → rel.onDefined oB (mapMirTerminalOut tR)) :
    ExecUbRefines MBase MirProfileV2 pBase (entryProgForBody pR defIdR)
      qBase qR rel := by
  have hSatR := hContract.2.2 qR hValidR hPreR
  refine ⟨hSatR.1, Or.inl hWfB, fun _ => ⟨hWfB, hNoUBB⟩, ?_, ?_, ?_, ?_⟩
  · intro _ _ oH hPH
    cases hPH with
    | intro tR htR =>
      rw [← htR.2]
      exact ⟨oB, hProdB, hPostRel tR (hSatR.2 tR htR.1)⟩
  · intro _ _ oB' hPB'
    have hEqB := hUniqB oB' hPB'
    rw [hEqB]
    cases hExBehR with
    | intro tR hBehR =>
      exact ⟨mapMirTerminalOut tR, ⟨tR, hBehR, rfl⟩,
        hPostRel tR (hSatR.2 tR hBehR)⟩
  · intro _ _
    exact ⟨fun hDivR => False.elim (hNoDivR hDivR),
           fun hDivB => False.elim (hNoDivB hDivB)⟩
  · intro hUBB
    exact False.elim (hNoUBB hUBB)

/-- Discharge `ExecUbRefines MBase MirProfileV2` on a UB-faulting base query
directly from `BodySatisfiesSafeContractV2` plus `¬ DivergesV2`. -/
theorem execUbRefines_of_bodySatisfiesSafeContractV2_on_baseUB
    {PB BB SB QB RB MB : Type}
    {MBase : ExecutionModel PB BB SB QB RB MB}
    {pBase : PB} {qBase : QB}
    {pR : Program} {defIdR : DefId} {bodyR : Body}
    {contract : SafeContractV2} {qR : Query}
    {rel : ComposableOutcomeRel RB MB Val CallerMemory}
    (hNotReq : rel.requireBaseDefined = false)
    (hBaseUB : MBase.faultsUB pBase qBase)
    (hContract : BodySatisfiesSafeContractV2 pR defIdR bodyR contract)
    (hValidR : ValidEntryArgsV2 bodyR qR)
    (hPreR : contract.behaviorPre qR)
    (hNoDivR : ¬ DivergesV2 (entryProgForBody pR defIdR) qR)
    (hPostUB : ∀ tR : TerminalOut,
      contract.post qR tR → rel.onBaseUB (mapMirTerminalOut tR)) :
    ExecUbRefines MBase MirProfileV2 pBase (entryProgForBody pR defIdR)
      qBase qR rel := by
  have hSatR := hContract.2.2 qR hValidR hPreR
  refine ⟨hSatR.1, Or.inr hBaseUB,
    fun hReq => (by rw [hNotReq] at hReq; cases hReq),
    fun hNoUB _ _ _ => False.elim (hNoUB hBaseUB),
    fun hNoUB _ _ _ => False.elim (hNoUB hBaseUB),
    fun hNoUB _ => False.elim (hNoUB hBaseUB), ?_⟩
  intro _
  refine ⟨?_, hNoDivR⟩
  intro oH hPH
  cases hPH with
  | intro tR htR =>
    rw [← htR.2]
    exact hPostUB tR (hSatR.2 tR htR.1)

/-! ## Part II: C11-Side `Anneal.CppEquiv` & `c_ptr_len_to_slice` Bridges -/

/-- Computable byte translation from `CppByte` to `AllocByte` (`0`
`noncomputable`, `0` `._unsafe_rec`). Pointer fragments collapse to `.uninit`
because byte-slice adapters restrict to initialized provenance-free data bytes
via `cppBytesAllData`. -/
@[expose] def cppByteToAllocByte : CppByte → AllocByte
  | .uninit => .uninit
  | .data b => .init b none
  | .ptrFrag _ _ _ _ _ => .uninit

/-- Computable byte-list translation via `List.foldr` (`0` `._unsafe_rec`). -/
@[expose] def cppBytesToAllocBytes (bs : List CppByte) : List AllocByte :=
  bs.foldr (fun b acc => cppByteToAllocByte b :: acc) []

/-- Computable check that every byte in `bs` is initialized provenance-free
data (`.data _`). -/
@[expose] def cppBytesAllData (bs : List CppByte) : Bool :=
  bs.foldr (fun b acc =>
    match b with
    | .data _ => acc
    | .uninit => false
    | .ptrFrag _ _ _ _ _ => false) true

/-- Computable allocation lookup mirroring `Trusted.CppSemantics.findAlloc?`
(`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] def findCppAlloc (aid : Nat) (allocs : List CppAlloc) :
    Option CppAlloc :=
  allocs.foldr
    (fun a acc => if Nat.beq a.allocId aid then some a else acc)
    none

/-- `findCppAlloc` agrees identically with `Trusted.CppSemantics.findAlloc?`. -/
theorem findCppAlloc_eq_findAlloc? (aid : Nat) :
    ∀ allocs : List CppAlloc, findCppAlloc aid allocs = findAlloc? aid allocs
  | [] => rfl
  | a :: rest => by
    change (if Nat.beq a.allocId aid then some a else findCppAlloc aid rest) =
      (if Nat.beq a.allocId aid then some a else findAlloc? aid rest)
    rw [findCppAlloc_eq_findAlloc? aid rest]

/-- Computable alignment-to-`alignLog2` helper for power-of-two byte alignments
up to `4096` (`0` otherwise; `CppPtrLenSliceValid` enforces
`a.alignBytes = Nat.pow 2 (cppAlignLog2 a.alignBytes)` so unsupported
alignments fail closed). -/
@[expose] def cppAlignLog2 : Nat → Nat
  | 1 => 0
  | 2 => 1
  | 4 => 2
  | 8 => 3
  | 16 => 4
  | 32 => 5
  | 64 => 6
  | 128 => 7
  | 256 => 8
  | 512 => 9
  | 1024 => 10
  | 2048 => 11
  | 4096 => 12
  | _ => 0

/-- Computable translation of a C11 `CppAlloc` into a Rust Profile v2
`Allocation` preserving `allocId`, mutability, liveness, and bytes. -/
@[expose] def cppAllocToRustAlloc (a : CppAlloc) : Allocation where
  allocId := a.allocId
  alignLog2 := cppAlignLog2 a.alignBytes
  mutability := if a.isConst then .shared else .mut
  bytes := cppBytesToAllocBytes a.bytes
  live := a.live

/-- Computable translation of a C11 `CppMemory` into a Rust `CallerMemory`. -/
@[expose] def cppMemToCallerMem (m : CppMemory) : CallerMemory where
  allocations := m.allocs.foldr (fun a acc => cppAllocToRustAlloc a :: acc) []

/-- Length preservation for `cppBytesToAllocBytes`. -/
theorem cppBytesToAllocBytes_length :
    ∀ bs : List CppByte, (cppBytesToAllocBytes bs).length = bs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (cppBytesToAllocBytes_length rest)

/-- Elementwise lookup preservation for `cppBytesToAllocBytes`. -/
theorem cppBytesToAllocBytes_getElem? :
    ∀ (bs : List CppByte) (i : Nat) (b : UInt8),
      Trusted.MirSemantics.getElem? bs i = some (.data b) →
      Trusted.MirSemantics.getElem? (cppBytesToAllocBytes bs) i =
        some (.init b none)
  | [], _, _, h => by cases h
  | x :: _, 0, b, h => by
    cases h
    rfl
  | _ :: rest, i + 1, b, h => cppBytesToAllocBytes_getElem? rest i b h

/-- Lookup preservation across `cppMemToCallerMem`. -/
theorem findAllocation_cppMemToCallerMem (aid : Nat) :
    ∀ (allocs : List CppAlloc) (a : CppAlloc),
      findAlloc? aid allocs = some a →
      findAllocation aid
        (allocs.foldr (fun x acc => cppAllocToRustAlloc x :: acc) []) =
        some (cppAllocToRustAlloc a)
  | [], _, h => by cases h
  | x :: rest, a, h => by
    unfold findAlloc? at h
    change (if Nat.beq x.allocId aid then
      some (cppAllocToRustAlloc x)
    else findAllocation aid
      (rest.foldr (fun y acc => cppAllocToRustAlloc y :: acc) [])) =
      some (cppAllocToRustAlloc a)
    cases hEq : Nat.beq x.allocId aid with
    | true =>
      rw [hEq] at h
      injection h with hxa
      subst hxa
      rfl
    | false =>
      rw [hEq] at h
      exact findAllocation_cppMemToCallerMem aid rest a h

/-- Validity domain for a single C11 `(ptr, len)` byte buffer with optional
subobject range `sr` targeting a Rust slice (`&[u8]` when `reqMut = .shared`,
`&mut [u8]` when `reqMut = .mut`). Enforces C11 pointer entry well-formedness
(`ptrInRangeOrEnd`), subobject containment over `[addr, addr + len)`
(`subRangeContains`), exact power-of-two alignment preservation, and
initialized provenance-free data bytes (`cppBytesAllData`). -/
@[expose] def CppPtrLenSliceValid (policy : CppLangPolicy) (mem : CppMemory)
    (aid addr len : Nat) (sr : Option (Nat × Nat))
    (reqMut : Mutability) : Prop :=
  validCppMemory policy mem = true ∧
  ptrInRangeOrEnd policy mem aid addr sr = true ∧
  subRangeContains sr addr len = true ∧
  ∃ a : CppAlloc,
    findAlloc? aid mem.allocs = some a ∧
    a.live = true ∧
    a.baseAddr ≤ addr ∧
    (addr - a.baseAddr) + len ≤ a.sizeBytes ∧
    a.bytes.length = a.sizeBytes ∧
    len < maxObjSizeBytes policy ∧
    a.alignBytes = Nat.pow 2 (cppAlignLog2 a.alignBytes) ∧
    (reqMut = .mut → a.isConst = false) ∧
    cppBytesAllData (cppListSlice a.bytes (addr - a.baseAddr) len) = true

/-- Query-level validity domain for single-buffer `c_ptr_len_to_slice`: C args
are `[ptr, len]` where `ptr` is non-null with provenance, `sr` satisfies
`ptrInRangeOrEnd` and `subRangeContains` over `[addr, addr + len)`, and the
backing slice is live, in-bounds, mutability-compatible, and initialized. -/
@[expose] def CPtrLenSliceDom (policy : CppLangPolicy) (reqMut : Mutability)
    (q : CppQuery) : Prop :=
  ∃ (aid addr len : Nat) (sr : Option (Nat × Nat)),
    q.args = [.ptr (some aid) addr sr, .int .w64 .unsigned len] ∧
    CppPtrLenSliceValid policy q.mem aid addr len sr reqMut

/-- Computable partial translation from a C11 `(ptr, len)` `CppQuery` to a Rust
Profile v2 `(&[u8])` / `(&mut [u8])` `Query`. -/
@[expose] def cPtrLenToSliceQuery (q : CppQuery) : Query :=
  match q.args with
  | [.ptr (some aid) addr _, .int .w64 .unsigned len] =>
    let off :=
      match findCppAlloc aid q.mem.allocs with
      | some a => addr - a.baseAddr
      | none => 0
    { args := [.slicePtr ⟨some aid, UInt64.ofNat off, .isize⟩ (UInt64.ofNat len)]
      callerMem := cppMemToCallerMem q.mem }
  | _ => { args := [], callerMem := cppMemToCallerMem q.mem }

/-- Reusable `InputAdapter.ofPartialFn` (`Anneal.SafeTwin.V2:83`) mapping C11
`(const uint8_t *ptr, size_t len)` or `(uint8_t *ptr, size_t len)` to a Rust
`&[u8]` or `&mut [u8]` slice. -/
@[expose] def cPtrLenToSliceAdapter (policy : CppLangPolicy)
    (reqMut : Mutability) : InputAdapter CppQuery Query :=
  InputAdapter.ofPartialFn (CPtrLenSliceDom policy reqMut) cPtrLenToSliceQuery

/-- Exact relational characterization of `cPtrLenToSliceAdapter`. -/
theorem cPtrLenToSliceAdapter_relIn_characterize {policy : CppLangPolicy}
    {reqMut : Mutability} {qC : CppQuery} {qR : Query}
    (hRel : (cPtrLenToSliceAdapter policy reqMut).relIn qC qR) :
    ∃ (aid addr len : Nat) (sr : Option (Nat × Nat)) (a : CppAlloc),
      qC.args = [.ptr (some aid) addr sr, .int .w64 .unsigned len] ∧
      findAlloc? aid qC.mem.allocs = some a ∧
      qR = {
        args := [.slicePtr ⟨some aid, UInt64.ofNat (addr - a.baseAddr), .isize⟩
          (UInt64.ofNat len)]
        callerMem := cppMemToCallerMem qC.mem
      } := by
  let ⟨hDom, hEq⟩ := hRel
  let ⟨aid, addr, len, sr, hArgs, hValid⟩ := hDom
  let ⟨_, _, _, a, hFind, _⟩ := hValid
  refine ⟨aid, addr, len, sr, a, hArgs, hFind, ?_⟩
  rw [hEq]
  unfold cPtrLenToSliceQuery
  rw [hArgs]
  dsimp only
  rw [findCppAlloc_eq_findAlloc?, hFind]

/-- `CPtrLenSliceDom` rejects any query whose C11 `subRange` fails
`ptrInRangeOrEnd` (e.g., `sr = some (0, 0)` on an allocation at
`baseAddr = 16`). -/
theorem cPtrLenSliceDom_rejects_invalid_subRange
    {policy : CppLangPolicy} {reqMut : Mutability} {q : CppQuery}
    {aid addr len : Nat} {sr : Option (Nat × Nat)}
    (hArgs : q.args = [.ptr (some aid) addr sr, .int .w64 .unsigned len])
    (hBad : ptrInRangeOrEnd policy q.mem aid addr sr = false) :
    ¬ CPtrLenSliceDom policy reqMut q := by
  intro hDom
  cases hDom with
  | intro aid' h1 =>
    cases h1 with
    | intro addr' h2 =>
      cases h2 with
      | intro len' h3 =>
        cases h3 with
        | intro sr' h4 =>
          have hEq := h4.1
          rw [hArgs] at hEq
          injection hEq with hPtr hTail
          injection hPtr with hOpt hAddr hSr
          injection hOpt with hAid
          subst hAid; subst hAddr; subst hSr
          have hOk := h4.2.2.1
          rw [hBad] at hOk
          cases hOk

/-- `CPtrLenSliceDom` rejects any query whose narrowed C11 `subRange` does not
contain `[addr, addr + len)` (e.g., `sr = some (addr, 0)` when `len = 1`). -/
theorem cPtrLenSliceDom_rejects_narrow_subRange
    {policy : CppLangPolicy} {reqMut : Mutability} {q : CppQuery}
    {aid addr len : Nat} {sr : Option (Nat × Nat)}
    (hArgs : q.args = [.ptr (some aid) addr sr, .int .w64 .unsigned len])
    (hNarrow : subRangeContains sr addr len = false) :
    ¬ CPtrLenSliceDom policy reqMut q := by
  intro hDom
  cases hDom with
  | intro aid' h1 =>
    cases h1 with
    | intro addr' h2 =>
      cases h2 with
      | intro len' h3 =>
        cases h3 with
        | intro sr' h4 =>
          have hEq := h4.1
          rw [hArgs] at hEq
          injection hEq with hPtr hTail
          injection hPtr with hOpt hAddr hSr
          injection hTail with hLen _
          injection hLen with _ _ hLenEq
          subst hAddr; subst hSr; subst hLenEq
          have hOk := h4.2.2.2.1
          rw [hNarrow] at hOk
          cases hOk

/-- Validity domain for two-buffer C11 `(in_ptr, in_len, out_ptr, out_len)`
mapped to disjoint Rust `(&[u8], &mut [u8])` slices (`srcAid ≠ dstAid`). -/
@[expose] def CInOutBufsDom (policy : CppLangPolicy) (q : CppQuery) : Prop :=
  ∃ (srcAid srcAddr srcLen dstAid dstAddr dstLen : Nat)
    (srcSr dstSr : Option (Nat × Nat)),
    q.args = [
      .ptr (some srcAid) srcAddr srcSr, .int .w64 .unsigned srcLen,
      .ptr (some dstAid) dstAddr dstSr, .int .w64 .unsigned dstLen
    ] ∧
    srcAid ≠ dstAid ∧
    CppPtrLenSliceValid policy q.mem srcAid srcAddr srcLen srcSr .shared ∧
    CppPtrLenSliceValid policy q.mem dstAid dstAddr dstLen dstSr .mut

/-- Computable translation from C11 `(in_ptr, in_len, out_ptr, out_len)` to
Rust `(&[u8], &mut [u8])`. -/
@[expose] def cInOutBufsToSlicesQuery (q : CppQuery) : Query :=
  match q.args with
  | [.ptr (some srcAid) srcAddr _, .int .w64 .unsigned srcLen,
     .ptr (some dstAid) dstAddr _, .int .w64 .unsigned dstLen] =>
    let srcOff :=
      match findCppAlloc srcAid q.mem.allocs with
      | some a => srcAddr - a.baseAddr
      | none => 0
    let dstOff :=
      match findCppAlloc dstAid q.mem.allocs with
      | some a => dstAddr - a.baseAddr
      | none => 0
    { args := [
        .slicePtr ⟨some srcAid, UInt64.ofNat srcOff, .isize⟩
          (UInt64.ofNat srcLen),
        .slicePtr ⟨some dstAid, UInt64.ofNat dstOff, .isize⟩
          (UInt64.ofNat dstLen)
      ]
      callerMem := cppMemToCallerMem q.mem }
  | _ => { args := [], callerMem := cppMemToCallerMem q.mem }

/-- Reusable `InputAdapter.ofPartialFn` mapping disjoint C11 input/output
buffers `(src, src_len, dst, dst_len)` to Rust `(&[u8], &mut [u8])`. -/
@[expose] def cInOutBufsToSlicesAdapter (policy : CppLangPolicy) :
    InputAdapter CppQuery Query :=
  InputAdapter.ofPartialFn (CInOutBufsDom policy) cInOutBufsToSlicesQuery

/-- Post-call buffer-output correspondence between C11 `CppMemory` and Rust
`CallerMemory` over initialized slice `[off, off + len)` of allocation `aid`.
Requires both allocations to be live with `off + len ≤ bytes.length` and every
C11 byte in the slice to be initialized provenance-free data
(`cppBytesAllData`), so `CppByte.ptrFrag` never matches `AllocByte.uninit` and
out-of-bounds slices never agree vacuously. -/
@[expose] def cppRustBufSliceAgree (mC : CppMemory) (mR : CallerMemory)
    (aid off len : Nat) : Prop :=
  ∃ (aC : CppAlloc) (aR : Allocation),
    findAlloc? aid mC.allocs = some aC ∧
    findAllocation aid mR.allocations = some aR ∧
    aC.live = true ∧
    aR.live = true ∧
    off + len ≤ aC.bytes.length ∧
    off + len ≤ aR.bytes.length ∧
    cppBytesAllData (cppListSlice aC.bytes off len) = true ∧
    cppBytesToAllocBytes (cppListSlice aC.bytes off len) =
      (aR.bytes.drop off).take len

/-- `cppRustBufSliceAgree` rejects any slice whose leading C11 byte is a
`CppByte.ptrFrag`, even when the Rust buffer holds `.uninit`. -/
theorem cppRustBufSliceAgree_rejects_ptrFrag
    {mC : CppMemory} {mR : CallerMemory} {aid len : Nat}
    {aC : CppAlloc} {ptee : CppTy} {pAid pAddr fragIdx : Nat}
    {pSub : Option (Nat × Nat)} {rest : List CppByte}
    (hFindC : findAlloc? aid mC.allocs = some aC)
    (hBytes : aC.bytes = .ptrFrag ptee pAid pAddr pSub fragIdx :: rest)
    (hLen : 0 < len) :
    ¬ cppRustBufSliceAgree mC mR aid 0 len := by
  intro h
  cases h with
  | intro aC' h1 =>
    cases h1 with
    | intro aR' h2 =>
      have hFC' := h2.1
      have hAll := h2.2.2.2.2.2.2.1
      rw [hFindC] at hFC'
      cases hFC'
      cases len with
      | zero => cases hLen
      | succ n =>
        rw [hBytes] at hAll
        cases hAll

/-- `cppRustBufSliceAgree` rejects any out-of-bounds slice where
`aC.bytes.length < off + len`, preventing vacuous `[] = []` agreement. -/
theorem cppRustBufSliceAgree_rejects_oob
    {mC : CppMemory} {mR : CallerMemory} {aid off len : Nat}
    {aC : CppAlloc}
    (hFindC : findAlloc? aid mC.allocs = some aC)
    (hOob : aC.bytes.length < off + len) :
    ¬ cppRustBufSliceAgree mC mR aid off len := by
  intro h
  cases h with
  | intro aC' h1 =>
    cases h1 with
    | intro aR' h2 =>
      have hFC' := h2.1
      have hBoundC := h2.2.2.2.2.1
      rw [hFindC] at hFC'
      cases hFC'
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hOob hBoundC)

/-- Restrict any `InputAdapter`'s domain to a stronger predicate `extra` while
preserving totality on the intersection. -/
@[expose] def inputAdapterRestrictDom {Q₁ Q₂ : Type}
    (a : InputAdapter Q₁ Q₂) (extra : Q₁ → Prop) : InputAdapter Q₁ Q₂ where
  dom := fun q => a.dom q ∧ extra q
  relIn := fun q₁ q₂ => extra q₁ ∧ a.relIn q₁ q₂
  totalOnDom := fun q₁ h => by
    cases a.totalOnDom q₁ h.1 with
    | intro q₂ hRel => exact ⟨q₂, h.2, hRel⟩

/-- Bridge `Anneal.CppEquiv.BiTotalEquiv` on the C11 side directly with a Rust
`execProgV2` run into `ExecUbRefines (CppProfileRung0 policy pC.records)
MirProfileV2`. -/
theorem execUbRefines_cpp_to_mirV2_of_biTotalEquiv
    {SpecIn SpecOut : Type}
    {policy : CppLangPolicy} {pC : CppProgram} {defIdC : Nat} {bodyC : CppBody}
    {specFn : SpecIn → SpecOut}
    {relInC : SpecIn → CppQuery → Prop}
    {relOutC : SpecIn → SpecOut → CppVal → CppMemory → Prop}
    {x : SpecIn} {qC : CppQuery}
    {pR : Program} {qR : Query} {fuelR : Nat} {outR : TerminalOut}
    {rel : ComposableOutcomeRel CppVal CppMemory Val CallerMemory}
    (hBi : BiTotalEquiv policy pC defIdC bodyC specFn relInC relOutC)
    (hInC : relInC x qC)
    (hMirExec : execProgV2 pR fuelR qR (fun o => o = outR))
    (hAgree : ∀ r m,
      relOutC x (specFn x) r m →
      rel.onDefined (.returned r m) (mapMirTerminalOut outR)) :
    ExecUbRefines (CppProfileRung0 policy pC.records) MirProfileV2
      (cppExecForBody pC defIdC) pR qC qR rel := by
  have hC := hBi.2.2.2.2.2.1 x qC hInC
  have hWfC := hC.2.1
  have hNoDivC := hC.2.2.1
  have hNoUBC : ¬ CppFaultsUB (cppExecForBody pC defIdC) qC := hWfC.2.1 .undefined
  let ⟨hWfR, hBehR, hNoDivR, hSatR⟩ := spec_and_behaviorV2_of_exec_eq hMirExec
  refine ⟨hWfR, Or.inl hWfC, fun _ => ⟨hWfC, hNoUBC⟩, ?_, ?_, ?_, ?_⟩
  · intro _ _ oH hPH
    cases hPH with
    | intro tR htR =>
      have hEqR : tR = outR := (hSatR (fun o => o = outR) rfl).2 tR htR.1
      rw [← htR.2, hEqR]
      let ⟨r, m, hBehC, _, hRelOut⟩ := hC.2.2.2.1
      exact ⟨.returned r m, ⟨.returned ⟨r, m⟩, hBehC, rfl⟩, hAgree r m hRelOut⟩
  · intro _ _ oB hPB
    cases hPB with
    | intro tC htC =>
      let ⟨r, m, hEqOut, _, hRelOut⟩ := hC.2.2.2.2 tC htC.1
      rw [← htC.2, hEqOut]
      exact ⟨mapMirTerminalOut outR, ⟨outR, hBehR, rfl⟩, hAgree r m hRelOut⟩
  · intro _ _
    exact ⟨fun hDivR => False.elim (hNoDivR hDivR),
           fun hDivC => False.elim (hNoDivC hDivC)⟩
  · intro hUBC
    exact False.elim (hNoUBC hUBC)

/-- Bridge a loop-invariant C11 proof (`Anneal.CppEquiv.cppReaches_loop_inv`)
and a Rust `execProgV2` run into `ExecUbRefines (CppProfileRung0 policy
records) MirProfileV2`. -/
theorem execUbRefines_cpp_to_mirV2_of_loopInv
    {policy : CppLangPolicy} {records : List CppRecordDef}
    {pC : CppProgram} {pR : Program} {qC : CppQuery} {qR : Query}
    {Inv : Nat → CppState → Prop} {n : Nat} {s0 : CppState}
    {outC : CppTerminalOut} {fuelR : Nat} {outR : TerminalOut}
    {rel : ComposableOutcomeRel CppVal CppMemory Val CallerMemory}
    (hInitC : initCppState pC qC = .ok s0)
    (hInv0 : Inv n s0)
    (hStep : ∀ (k : Nat) (s : CppState),
      Inv (k + 1) s → ∃ s' : CppState, CppReaches pC s s' ∧ Inv k s')
    (hExit : ∀ sLoopEnd : CppState, Inv 0 sLoopEnd →
      ∃ sDone : CppState,
        CppReaches pC sLoopEnd sDone ∧
        Trusted.CppSemantics.evalStep pC sDone = .done outC)
    (hMirExec : execProgV2 pR fuelR qR (fun o => o = outR))
    (hRelDef :
      rel.onDefined (mapCppTerminalOut outC) (mapMirTerminalOut outR)) :
    ExecUbRefines (CppProfileRung0 policy records) MirProfileV2
      pC pR qC qR rel := by
  let ⟨sLoopEnd, hRLoop, hInvEnd⟩ :=
    cppReaches_loop_inv pC Inv hStep n s0 hInv0
  let ⟨sDone, hREpi, hDone⟩ := hExit sLoopEnd hInvEnd
  exact execUbRefines_cpp_to_mirV2_on_defined hInitC
    (cppReaches_trans pC hRLoop hREpi) hDone hMirExec hRelDef

/-- Bridge a C11 terminating trace and a Rust `symExecTreeV2` proof into
`ExecUbRefines (CppProfileRung0 policy records) MirProfileV2`. -/
theorem execUbRefines_cpp_to_mirV2_of_symExecTreeV2_on_defined
    {policy : CppLangPolicy} {records : List CppRecordDef}
    {pC : CppProgram} {qC : CppQuery}
    {s0 sEnd : CppState} {outC : CppTerminalOut}
    {pR : Program} {defIdR : DefId} {bodyR : Body} {qR : Query}
    {cutsR : SymCutConfigV2} {fuelR : Nat} {treeR : SymTreeV2}
    {outR : TerminalOut}
    {onCutBlock : BasicBlockId → FrameState → Prop}
    {onCutCall : DefId → List Val → Trusted.MirAst.LocalId → BasicBlockId → FrameState → Prop}
    {rel : ComposableOutcomeRel CppVal CppMemory Val CallerMemory}
    (hInitC : initCppState pC qC = .ok s0)
    (hReachC : CppReaches pC s0 sEnd)
    (hDoneC : Trusted.CppSemantics.evalStep pC sEnd = .done outC)
    (hBodyR : Trusted.MirSemantics.getElem? pR.bodies defIdR = some bodyR)
    (hAdmR : BodyStaticAdmittedV2 pR bodyR = true)
    (hValidR : ValidEntryArgsV2 bodyR qR)
    (hNoRawR : tyListHasRawPtrV2
      ((bodyR.locals.drop 1).take bodyR.argumentCount) = false)
    (hArgLenR : ∀ k, k < bodyR.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? qR.args k = some v)
    (hExecR : symExecTreeV2 bodyR cutsR fuelR (initSymFrameV2 defIdR bodyR) [] =
      .ok treeR)
    (hCutBR : ∀ bb fr, onCutBlock bb fr →
      RunsV2 (entryProgForBody pR defIdR) (fun o => o = outR)
        (stateV2 fr qR.callerMem (entryMemoryWithCaller qR.callerMem)))
    (hCutCR : ∀ callee argVals dst tgt fr,
      onCutCall callee argVals dst tgt fr →
      RunsV2 (entryProgForBody pR defIdR) (fun o => o = outR)
        (stateV2 fr qR.callerMem (entryMemoryWithCaller qR.callerMem)))
    (hHoldsR : SymTreeHoldsV2 (entryProgForBody pR defIdR) qR
      (fun o => o = outR) onCutBlock onCutCall treeR)
    (hRelDef :
      rel.onDefined (mapCppTerminalOut outC) (mapMirTerminalOut outR)) :
    ExecUbRefines (CppProfileRung0 policy records) MirProfileV2
      pC (entryProgForBody pR defIdR) qC qR rel := by
  let ⟨fR, hER⟩ :=
    execProgV2_of_symExecTreeV2 hBodyR hAdmR hValidR hNoRawR hArgLenR hExecR
      hCutBR hCutCR hHoldsR
  exact execUbRefines_cpp_to_mirV2_on_defined hInitC hReachC hDoneC hER hRelDef

/-- Bridge a C11 `CppFaultsUB` witness and a Rust `symExecTreeV2` proof into
`ExecUbRefines (CppProfileRung0 policy records) MirProfileV2`. -/
theorem execUbRefines_cpp_to_mirV2_of_symExecTreeV2_on_baseUB
    {policy : CppLangPolicy} {records : List CppRecordDef}
    {pC : CppProgram} {qC : CppQuery}
    {pR : Program} {defIdR : DefId} {bodyR : Body} {qR : Query}
    {cutsR : SymCutConfigV2} {fuelR : Nat} {treeR : SymTreeV2}
    {outR : TerminalOut}
    {onCutBlock : BasicBlockId → FrameState → Prop}
    {onCutCall : DefId → List Val → Trusted.MirAst.LocalId → BasicBlockId → FrameState → Prop}
    {rel : ComposableOutcomeRel CppVal CppMemory Val CallerMemory}
    (hNotReq : rel.requireBaseDefined = false)
    (hCppUB : CppFaultsUB pC qC)
    (hBodyR : Trusted.MirSemantics.getElem? pR.bodies defIdR = some bodyR)
    (hAdmR : BodyStaticAdmittedV2 pR bodyR = true)
    (hValidR : ValidEntryArgsV2 bodyR qR)
    (hNoRawR : tyListHasRawPtrV2
      ((bodyR.locals.drop 1).take bodyR.argumentCount) = false)
    (hArgLenR : ∀ k, k < bodyR.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? qR.args k = some v)
    (hExecR : symExecTreeV2 bodyR cutsR fuelR (initSymFrameV2 defIdR bodyR) [] =
      .ok treeR)
    (hCutBR : ∀ bb fr, onCutBlock bb fr →
      RunsV2 (entryProgForBody pR defIdR) (fun o => o = outR)
        (stateV2 fr qR.callerMem (entryMemoryWithCaller qR.callerMem)))
    (hCutCR : ∀ callee argVals dst tgt fr,
      onCutCall callee argVals dst tgt fr →
      RunsV2 (entryProgForBody pR defIdR) (fun o => o = outR)
        (stateV2 fr qR.callerMem (entryMemoryWithCaller qR.callerMem)))
    (hHoldsR : SymTreeHoldsV2 (entryProgForBody pR defIdR) qR
      (fun o => o = outR) onCutBlock onCutCall treeR)
    (hOnUB : rel.onBaseUB (mapMirTerminalOut outR)) :
    ExecUbRefines (CppProfileRung0 policy records) MirProfileV2
      pC (entryProgForBody pR defIdR) qC qR rel := by
  let ⟨fR, hER⟩ :=
    execProgV2_of_symExecTreeV2 hBodyR hAdmR hValidR hNoRawR hArgLenR hExecR
      hCutBR hCutCR hHoldsR
  exact execUbRefines_cpp_to_mirV2_on_baseUB hNotReq hCppUB hER hOnUB

/-- Build `SourceNonUBWitness` for `CppProfileRung0` from a single terminating
C11 trace on the default slice. -/
theorem sourceNonUBWitness_of_cppTrace
    {policy : CppLangPolicy} {records : List CppRecordDef}
    {pC : CppProgram} {pEff : CppQuery → Prop}
    {changes : List (ChangeSlice CppQuery CppVal CppMemory Query Val CallerMemory)}
    {qC : CppQuery} {s0 sEnd : CppState} {outC : CppTerminalOut}
    (hEff : pEff qC)
    (hNoChange : ∀ s, s ∈ changes → ¬ s.when qC)
    (hInitC : initCppState pC qC = .ok s0)
    (hReachC : CppReaches pC s0 sEnd)
    (hDoneC : Trusted.CppSemantics.evalStep pC sEnd = .done outC) :
    SourceNonUBWitness (CppProfileRung0 policy records) pC pEff changes := by
  let ⟨hWfC, _, hBehC, _⟩ :=
    cppTerminates_of_trace pC qC s0 sEnd outC hInitC hReachC hDoneC
  exact ⟨qC, mapCppTerminalOut outC, hEff, hNoChange, hWfC,
    hWfC.2.1 .undefined, outC, hBehC, rfl⟩

/-- Build `SourceNonUBWitness` for `CppProfileRung0` from `BiTotalEquiv`. -/
theorem sourceNonUBWitness_of_biTotalEquiv
    {SpecIn SpecOut : Type}
    {policy : CppLangPolicy} {pC : CppProgram} {defIdC : Nat} {bodyC : CppBody}
    {specFn : SpecIn → SpecOut}
    {relInC : SpecIn → CppQuery → Prop}
    {relOutC : SpecIn → SpecOut → CppVal → CppMemory → Prop}
    {pEff : CppQuery → Prop}
    {changes : List (ChangeSlice CppQuery CppVal CppMemory Query Val CallerMemory)}
    {x : SpecIn} {qC : CppQuery}
    (hBi : BiTotalEquiv policy pC defIdC bodyC specFn relInC relOutC)
    (hInC : relInC x qC)
    (hEff : pEff qC)
    (hNoChange : ∀ s, s ∈ changes → ¬ s.when qC) :
    SourceNonUBWitness (CppProfileRung0 policy pC.records)
      (cppExecForBody pC defIdC) pEff changes := by
  have hC := hBi.2.2.2.2.2.1 x qC hInC
  have hWfC := hC.2.1
  let ⟨r, m, hBehC, _, _⟩ := hC.2.2.2.1
  exact ⟨qC, .returned r m, hEff, hNoChange, hWfC,
    hWfC.2.1 .undefined, .returned ⟨r, m⟩, hBehC, rfl⟩

/-- Build `DeltaWitnessRealized` for a C11-to-Rust `ChangeSlice` from a C11
trace and a Rust `execProgV2` run whose outcomes genuinely violate
`rel.onDefined`. -/
theorem deltaWitnessRealized_of_cppTrace_and_mirExec
    {policy : CppLangPolicy} {records : List CppRecordDef}
    {pC : CppProgram} {pR : Program}
    {adapter : InputAdapter CppQuery Query} {pEff : CppQuery → Prop}
    {rel : ComposableOutcomeRel CppVal CppMemory Val CallerMemory}
    {slice : ChangeSlice CppQuery CppVal CppMemory Query Val CallerMemory}
    {qC : CppQuery} {qR : Query} {s0 sEnd : CppState} {outC : CppTerminalOut}
    {fuelR : Nat} {outR : TerminalOut}
    (hEff : pEff qC) (hDom : adapter.dom qC) (hRelIn : adapter.relIn qC qR)
    (hWhen : slice.when qC)
    (hInitC : initCppState pC qC = .ok s0)
    (hReachC : CppReaches pC s0 sEnd)
    (hDoneC : Trusted.CppSemantics.evalStep pC sEnd = .done outC)
    (hMirExec : execProgV2 pR fuelR qR (fun o => o = outR))
    (hOld : slice.oldClaim qC (mapCppTerminalOut outC))
    (hNew : slice.newClaim qR (mapMirTerminalOut outR))
    (hDisagree :
      ¬ rel.onDefined (mapCppTerminalOut outC) (mapMirTerminalOut outR)) :
    DeltaWitnessRealized (CppProfileRung0 policy records) MirProfileV2
      pC pR adapter pEff rel slice := by
  let ⟨_, _, hBehC, _⟩ :=
    cppTerminates_of_trace pC qC s0 sEnd outC hInitC hReachC hDoneC
  let ⟨_, hBehR, _, _⟩ := spec_and_behaviorV2_of_exec_eq hMirExec
  exact ⟨qC, qR, mapCppTerminalOut outC, mapMirTerminalOut outR,
    hEff, hDom, hRelIn, hWhen,
    ⟨outC, hBehC, rfl⟩, ⟨outR, hBehR, rfl⟩,
    hOld, hNew, hDisagree⟩

/-! ## Part III: `EquivPartitionContract` Introduction Builders -/

/-- Build a zero-delta (`changes = []`, `drops = []`) `EquivPartitionContract`
into `MirProfileV2`, discharging all list-disjointness and vacuous slice
obligations automatically. -/
theorem equivPartitionContract_default_of_symBridge
    {PB BB SB QB RB MB : Type}
    {MBase : ExecutionModel PB BB SB QB RB MB}
    {pBase : PB} {pR : Program} {defIdR : DefId}
    {dBase : QB → Prop} {adapter : InputAdapter QB Query}
    {rel : ComposableOutcomeRel RB MB Val CallerMemory}
    (hCover : ∀ qB, dBase qB → adapter.dom qB)
    (hSrcWitness :
      SourceNonUBWitness MBase pBase
        (fun q => dBase q ∧ ∀ d : DropSupportSlice QB, d ∈ [] → ¬ d.when q)
        ([] : List (ChangeSlice QB RB MB Query Val CallerMemory)))
    (hRefines : ∀ qB qR, dBase qB → adapter.relIn qB qR →
      ExecUbRefines MBase MirProfileV2 pBase (entryProgForBody pR defIdR)
        qB qR rel) :
    EquivPartitionContract MBase MirProfileV2
      pBase (entryProgForBody pR defIdR) dBase adapter rel [] [] := by
  refine ⟨trivial, (fun _ h => by cases h),
    (fun qB hD _ => hCover qB hD),
    hSrcWitness,
    (fun qB qR hD _ _ hRel => hRefines qB qR hD hRel),
    (fun _ h => by cases h),
    (fun _ h => by cases h),
    (fun _ h => by cases h)⟩

/-- Build a single-`ChangeSlice` (`changes = [slice]`, `drops = []`)
`EquivPartitionContract` into `MirProfileV2`, discharging `changeHeadObls`
directly from `BodySatisfiesSafeContractV2` on the Rust head body. -/
theorem equivPartitionContract_singleChange_of_symBridge
    {PB BB SB QB RB MB : Type}
    {MBase : ExecutionModel PB BB SB QB RB MB}
    {pBase : PB} {pR : Program} {defIdR : DefId} {bodyR : Body}
    {contract : SafeContractV2}
    {dBase : QB → Prop} {adapter : InputAdapter QB Query}
    {rel : ComposableOutcomeRel RB MB Val CallerMemory}
    {slice : ChangeSlice QB RB MB Query Val CallerMemory}
    (hContract : BodySatisfiesSafeContractV2 pR defIdR bodyR contract)
    (hCover : ∀ qB, dBase qB → adapter.dom qB)
    (hSrcWitness :
      SourceNonUBWitness MBase pBase
        (fun q => dBase q ∧ ∀ d : DropSupportSlice QB, d ∈ [] → ¬ d.when q)
        [slice])
    (hDefaultRefines : ∀ qB qR,
      dBase qB → ¬ slice.when qB → adapter.relIn qB qR →
      ExecUbRefines MBase MirProfileV2 pBase (entryProgForBody pR defIdR)
        qB qR rel)
    (hBaseChar :
      BaseCharacterization MBase pBase
        (fun q => dBase q ∧ ∀ d : DropSupportSlice QB, d ∈ [] → ¬ d.when q)
        slice)
    (hChangeHead : ∀ qB qR,
      dBase qB → slice.when qB → adapter.relIn qB qR →
      ValidEntryArgsV2 bodyR qR ∧ contract.behaviorPre qR ∧
        (DivergesV2 (entryProgForBody pR defIdR) qR ↔ MBase.diverges pBase qB) ∧
        (∀ tR : TerminalOut,
          contract.post qR tR → slice.newClaim qR (mapMirTerminalOut tR)))
    (hDeltaWitness :
      DeltaWitnessRealized MBase MirProfileV2 pBase (entryProgForBody pR defIdR)
        adapter
        (fun q => dBase q ∧ ∀ d : DropSupportSlice QB, d ∈ [] → ¬ d.when q)
        rel slice) :
    EquivPartitionContract MBase MirProfileV2
      pBase (entryProgForBody pR defIdR) dBase adapter rel [slice] [] := by
  refine ⟨⟨(fun _ _ _ _ hMem => by cases hMem), trivial⟩,
    (fun _ h => by cases h),
    (fun qB hD _ => hCover qB hD),
    hSrcWitness,
    (fun qB qR hD _ hNoCh hRel =>
      hDefaultRefines qB qR hD (hNoCh slice (.head _)) hRel),
    (fun s hMem => by
      cases hMem with
      | head _ => exact hBaseChar
      | tail _ hTail => cases hTail),
    (fun s hMem qB qR hD _ hWhen hRel => by
      cases hMem with
      | head _ =>
        let ⟨hValidR, hPreR, hDivIff, hPostClaim⟩ :=
          hChangeHead qB qR hD hWhen hRel
        have hSatR := hContract.2.2 qR hValidR hPreR
        refine ⟨hSatR.1, hDivIff, ?_⟩
        intro oH hPH
        cases hPH with
        | intro tR htR =>
          rw [← htR.2]
          exact hPostClaim tR (hSatR.2 tR htR.1)
      | tail _ hTail => cases hTail),
    (fun s hMem => by
      cases hMem with
      | head _ => exact hDeltaWitness
      | tail _ hTail => cases hTail)⟩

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

/-- C11 unchecked legacy variant: `uint8_t first_byte_unchecked(const uint8_t
*p, uint64_t n) { return *p; }` (UB on `NULL`). -/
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
`fn first_byte_or_zero(buf: &[u8]) -> u8 { if buf.len() == 0 { 0 } else {
buf[0] } }` (using direct `ConstantIndex` projection after the explicit length
branch). -/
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
  exact ⟨rfl, rfl, rfl, rfl⟩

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
      ⟨rfl, rfl, rfl, rfl⟩,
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
  have hEv0 : (SymValV2.arg 0).eval q.args = some (.bool keep) := by
    unfold SymValV2.eval; rw [hArgs]; rfl
  have hEv1 : (SymValV2.arg 1).eval q.args = some (.bool x) := by
    unfold SymValV2.eval; rw [hArgs]; rfl
  have hEvNot1 : (SymValV2.boolNot (.arg 1)).eval q.args = some (.bool (!x)) := by
    unfold SymValV2.eval; rw [hArgs]; rfl
  have hHolds :
      SymTreeHoldsV2 canaryMirFlagSelectProg q
        (fun o => o = .returned ⟨.bool (if keep then x else !x), q.callerMem⟩)
        (fun _ _ => False) (fun _ _ _ _ _ => False)
        (.splitBool (.arg 0) []
          (.ret .bool (.boolNot (.arg 1))
            [.checkVal (.arg 1) .bool, .checkVal (.boolNot (.arg 1)) .bool])
          (.ret .bool (.arg 1) [.checkVal (.arg 1) .bool])) := by
    refine ⟨trivial, keep, hEv0, ?_, ?_⟩
    · intro hF
      subst hF
      exact ⟨⟨⟨.bool x, hEv1, rfl⟩, ⟨.bool (!x), hEvNot1, rfl⟩, trivial⟩,
        .bool (!x), hEvNot1, rfl, rfl, rfl⟩
    · intro hT
      subst hT
      exact ⟨⟨⟨.bool x, hEv1, rfl⟩, trivial⟩, .bool x, hEv1, rfl, rfl, rfl⟩
  exact execProgV2_of_symExecTreeV2
    (p := canaryMirFlagSelectProg) (defId := 0) (body := canaryMirFlagSelectBody)
    rfl rfl hValid rfl hArgLen canaryMirFlagSelect_symTree
    (fun _ _ h => False.elim h) (fun _ _ _ _ _ h => False.elim h) hHolds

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
      ⟨rfl, rfl, rfl, rfl⟩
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
              ⟨rfl, rfl, rfl, rfl⟩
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
          ⟨rfl, rfl, rfl, rfl⟩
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
      ⟨rfl, rfl, rfl, rfl⟩, trivial⟩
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
          [.reborrowValid .shared (.slice sbMirU8) (.arg 0),
           .checkVal (.arg 0) sbMirU8SliceRef]) :=
    rfl
  refine ⟨?_,
    Or.inl ⟨canaryMirEmptySliceQuery, ⟨rfl, rfl, rfl, rfl⟩, trivial⟩,
    Or.inl ⟨canaryMirEmptySliceQuery, ⟨rfl, rfl, rfl, rfl⟩, trivial⟩⟩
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
    have h := hValid.2.2.2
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
  have hEv0 : (SymValV2.arg 0).eval q.args = some v := by
    unfold SymValV2.eval; rw [hArgs]; rfl
  have hValidReb : ValidEntryArgsV2 canaryMirSliceReborrowBody q := hValid
  have hEq := safeTwinV2QueryEquiv_of_symExecTreeV2
    (pSafe := canaryMirSlicePassProg) (safeId := 0) (bodySafe := canaryMirSlicePassBody)
    (pCand := canaryMirSliceReborrowProg) (candId := 0)
    (bodyCand := canaryMirSliceReborrowBody)
    (outSafe := .returned ⟨v, q.callerMem⟩) (outCand := .returned ⟨v, q.callerMem⟩)
    (onCutBlockS := fun _ _ => False) (onCutBlockC := fun _ _ => False)
    (onCutCallS := fun _ _ _ _ _ => False) (onCutCallC := fun _ _ _ _ _ => False)
    rfl rfl hValid rfl hArgLen hTreePass
    (fun _ _ h => False.elim h) (fun _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨v, hEv0, hChk⟩, trivial⟩, v, hEv0, hRV, hDisj, rfl⟩
    rfl rfl hValidReb rfl hArgLen hTreeReb
    (fun _ _ h => False.elim h) (fun _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨v, hEv0, hRefOk⟩, ⟨v, hEv0, hChk⟩, trivial⟩, v, hEv0, hRV, hDisj, rfl⟩
    (exactAllocAlphaRel_refl _)
  exact ⟨hEq, execUbRefines_mirV2_of_safeTwinV2 hEq⟩

end Anneal.SafeTwin

end
