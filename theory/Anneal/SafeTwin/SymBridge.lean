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
3. **`EquivPartitionContract` Builders:**
   - `equivPartitionContract_default_of_symBridge` and
     `equivPartitionContract_singleChange_of_symBridge` assemble full
     `EquivPartitionContract` proofs from `BodySatisfiesSafeContractV2`,
     `MirSymExec.V2`, and `CppEquiv` components.
   - End-to-end non-vacuous canaries exercising this bridge are decoupled
     into the unbundled `Anneal.SafeTwin.SymBridgeCanaries` module and
     audited standalone by Pass-1 `anneal-audit`.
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
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → Trusted.MirAst.LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false)
    (hArgLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v)
    (hExec : symExecTreeV2 body cuts fuel (initSymFrameV2 defId body) [] =
      .ok tree)
    (hCutBlock : ∀ bb fr memState, onCutBlock bb fr memState →
      RunsV2 (entryProgForBody p defId) (fun o => o = out)
        (stateV2 fr q.callerMem memState))
    (hCutCall : ∀ callee argVals dst tgt fr memState,
      onCutCall callee argVals dst tgt fr memState →
      RunsV2 (entryProgForBody p defId) (fun o => o = out)
        (stateV2 fr q.callerMem memState))
    (hHolds : SymTreeHoldsV2 (entryProgForBody p defId) q (fun o => o = out)
      onCutBlock onCutCall tree)
    (hNoDyn : tyListHasDynV2
      ((body.locals.drop 1).take body.argumentCount) = false := by rfl) :
    ∃ execFuel : Nat,
      execProgV2 (entryProgForBody p defId) execFuel q (fun o => o = out) := by
  let ctx : BodyCtx := ⟨p, defId, body⟩
  have hInit := ctx.initStateV2_ok_frameV2 hBody hAdm hValid hNoRaw hNoDyn
  have hConc := initSymFrameV2_concretize (defId := defId) (cm := q.callerMem) hArgLen
  have hWf := initSymFrameV2_locals_wf defId body
  have hBody' :
      Trusted.MirSemantics.getElem? (entryProgForBody p defId).bodies defId =
        some body := hBody
  have hRuns :=
    symExecTreeV2_sound hValid.1 hCutBlock hCutCall hBody' rfl hWf hConc hExec
      hHolds
  exact execProgV2_of_runsV2 hInit hRuns

/-- Lift two `symExecTreeV2` derivations on `(bodySafe, bodyCand)` directly into
`SafeTwinV2QueryEquiv`. -/
theorem safeTwinV2QueryEquiv_of_symExecTreeV2
    {pSafe pCand : Program} {safeId candId : DefId} {bodySafe bodyCand : Body}
    {qSafe qCand : Query} {cutsS cutsC : SymCutConfigV2}
    {fuelS fuelC : Nat} {treeS treeC : SymTreeV2}
    {outSafe outCand : TerminalOut}
    {relOut : TerminalOut → TerminalOut → Prop}
    {onCutBlockS onCutBlockC : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCallS onCutCallC :
      DefId → List Val → Trusted.MirAst.LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    (hBodyS : Trusted.MirSemantics.getElem? pSafe.bodies safeId = some bodySafe)
    (hAdmS : BodyStaticAdmittedV2 pSafe bodySafe = true)
    (hValidS : ValidEntryArgsV2 bodySafe qSafe)
    (hNoRawS : tyListHasRawPtrV2
      ((bodySafe.locals.drop 1).take bodySafe.argumentCount) = false)
    (hArgLenS : ∀ k, k < bodySafe.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? qSafe.args k = some v)
    (hExecS : symExecTreeV2 bodySafe cutsS fuelS
      (initSymFrameV2 safeId bodySafe) [] = .ok treeS)
    (hCutBS : ∀ bb fr memState, onCutBlockS bb fr memState →
      RunsV2 (entryProgForBody pSafe safeId) (fun o => o = outSafe)
        (stateV2 fr qSafe.callerMem memState))
    (hCutCS : ∀ callee argVals dst tgt fr memState,
      onCutCallS callee argVals dst tgt fr memState →
      RunsV2 (entryProgForBody pSafe safeId) (fun o => o = outSafe)
        (stateV2 fr qSafe.callerMem memState))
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
    (hCutBC : ∀ bb fr memState, onCutBlockC bb fr memState →
      RunsV2 (entryProgForBody pCand candId) (fun o => o = outCand)
        (stateV2 fr qCand.callerMem memState))
    (hCutCC : ∀ callee argVals dst tgt fr memState,
      onCutCallC callee argVals dst tgt fr memState →
      RunsV2 (entryProgForBody pCand candId) (fun o => o = outCand)
        (stateV2 fr qCand.callerMem memState))
    (hHoldsC : SymTreeHoldsV2 (entryProgForBody pCand candId) qCand
      (fun o => o = outCand) onCutBlockC onCutCallC treeC)
    (hRel : relOut outSafe outCand)
    (hNoDynS : tyListHasDynV2
      ((bodySafe.locals.drop 1).take bodySafe.argumentCount) = false := by rfl)
    (hNoDynC : tyListHasDynV2
      ((bodyCand.locals.drop 1).take bodyCand.argumentCount) = false := by rfl) :
    SafeTwinV2QueryEquiv
      (entryProgForBody pSafe safeId) (entryProgForBody pCand candId)
      qSafe qCand relOut := by
  let ⟨fS, hES⟩ :=
    execProgV2_of_symExecTreeV2 hBodyS hAdmS hValidS hNoRawS hArgLenS hExecS
      hCutBS hCutCS hHoldsS hNoDynS
  let ⟨fC, hEC⟩ :=
    execProgV2_of_symExecTreeV2 hBodyC hAdmC hValidC hNoRawC hArgLenC hExecC
      hCutBC hCutCC hHoldsC hNoDynC
  exact safeTwinV2QueryEquiv_of_execProgV2 hES hEC hRel

/-- Lift two `symExecTreeV2` derivations into `ExecUbRefines MirProfileV2
MirProfileV2` over `ComposableOutcomeRel.exact`. -/
theorem execUbRefines_mirV2_of_symExecTreeV2
    {pSafe pCand : Program} {safeId candId : DefId} {bodySafe bodyCand : Body}
    {qSafe qCand : Query} {cutsS cutsC : SymCutConfigV2}
    {fuelS fuelC : Nat} {treeS treeC : SymTreeV2}
    {outSafe outCand : TerminalOut}
    {relOut : TerminalOut → TerminalOut → Prop}
    {onCutBlockS onCutBlockC : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCallS onCutCallC :
      DefId → List Val → Trusted.MirAst.LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    (hBodyS : Trusted.MirSemantics.getElem? pSafe.bodies safeId = some bodySafe)
    (hAdmS : BodyStaticAdmittedV2 pSafe bodySafe = true)
    (hValidS : ValidEntryArgsV2 bodySafe qSafe)
    (hNoRawS : tyListHasRawPtrV2
      ((bodySafe.locals.drop 1).take bodySafe.argumentCount) = false)
    (hArgLenS : ∀ k, k < bodySafe.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? qSafe.args k = some v)
    (hExecS : symExecTreeV2 bodySafe cutsS fuelS
      (initSymFrameV2 safeId bodySafe) [] = .ok treeS)
    (hCutBS : ∀ bb fr memState, onCutBlockS bb fr memState →
      RunsV2 (entryProgForBody pSafe safeId) (fun o => o = outSafe)
        (stateV2 fr qSafe.callerMem memState))
    (hCutCS : ∀ callee argVals dst tgt fr memState,
      onCutCallS callee argVals dst tgt fr memState →
      RunsV2 (entryProgForBody pSafe safeId) (fun o => o = outSafe)
        (stateV2 fr qSafe.callerMem memState))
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
    (hCutBC : ∀ bb fr memState, onCutBlockC bb fr memState →
      RunsV2 (entryProgForBody pCand candId) (fun o => o = outCand)
        (stateV2 fr qCand.callerMem memState))
    (hCutCC : ∀ callee argVals dst tgt fr memState,
      onCutCallC callee argVals dst tgt fr memState →
      RunsV2 (entryProgForBody pCand candId) (fun o => o = outCand)
        (stateV2 fr qCand.callerMem memState))
    (hHoldsC : SymTreeHoldsV2 (entryProgForBody pCand candId) qCand
      (fun o => o = outCand) onCutBlockC onCutCallC treeC)
    (hRel : relOut outSafe outCand)
    (hNoDynS : tyListHasDynV2
      ((bodySafe.locals.drop 1).take bodySafe.argumentCount) = false := by rfl)
    (hNoDynC : tyListHasDynV2
      ((bodyCand.locals.drop 1).take bodyCand.argumentCount) = false := by rfl) :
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
      hBodyC hAdmC hValidC hNoRawC hArgLenC hExecC hCutBC hCutCC hHoldsC hRel
      hNoDynS hNoDynC)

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
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → Trusted.MirAst.LocalId → BasicBlockId → FrameState → MemoryState → Prop}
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
    (hCutBR : ∀ bb fr memState, onCutBlock bb fr memState →
      RunsV2 (entryProgForBody pR defIdR) (fun o => o = outR)
        (stateV2 fr qR.callerMem memState))
    (hCutCR : ∀ callee argVals dst tgt fr memState,
      onCutCall callee argVals dst tgt fr memState →
      RunsV2 (entryProgForBody pR defIdR) (fun o => o = outR)
        (stateV2 fr qR.callerMem memState))
    (hHoldsR : SymTreeHoldsV2 (entryProgForBody pR defIdR) qR
      (fun o => o = outR) onCutBlock onCutCall treeR)
    (hRelDef :
      rel.onDefined (mapCppTerminalOut outC) (mapMirTerminalOut outR))
    (hNoDynR : tyListHasDynV2
      ((bodyR.locals.drop 1).take bodyR.argumentCount) = false := by rfl) :
    ExecUbRefines (CppProfileRung0 policy records) MirProfileV2
      pC (entryProgForBody pR defIdR) qC qR rel := by
  let ⟨fR, hER⟩ :=
    execProgV2_of_symExecTreeV2 hBodyR hAdmR hValidR hNoRawR hArgLenR hExecR
      hCutBR hCutCR hHoldsR hNoDynR
  exact execUbRefines_cpp_to_mirV2_on_defined hInitC hReachC hDoneC hER hRelDef

/-- Bridge a C11 `CppFaultsUB` witness and a Rust `symExecTreeV2` proof into
`ExecUbRefines (CppProfileRung0 policy records) MirProfileV2`. -/
theorem execUbRefines_cpp_to_mirV2_of_symExecTreeV2_on_baseUB
    {policy : CppLangPolicy} {records : List CppRecordDef}
    {pC : CppProgram} {qC : CppQuery}
    {pR : Program} {defIdR : DefId} {bodyR : Body} {qR : Query}
    {cutsR : SymCutConfigV2} {fuelR : Nat} {treeR : SymTreeV2}
    {outR : TerminalOut}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → Trusted.MirAst.LocalId → BasicBlockId → FrameState → MemoryState → Prop}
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
    (hCutBR : ∀ bb fr memState, onCutBlock bb fr memState →
      RunsV2 (entryProgForBody pR defIdR) (fun o => o = outR)
        (stateV2 fr qR.callerMem memState))
    (hCutCR : ∀ callee argVals dst tgt fr memState,
      onCutCall callee argVals dst tgt fr memState →
      RunsV2 (entryProgForBody pR defIdR) (fun o => o = outR)
        (stateV2 fr qR.callerMem memState))
    (hHoldsR : SymTreeHoldsV2 (entryProgForBody pR defIdR) qR
      (fun o => o = outR) onCutBlock onCutCall treeR)
    (hOnUB : rel.onBaseUB (mapMirTerminalOut outR))
    (hNoDynR : tyListHasDynV2
      ((bodyR.locals.drop 1).take bodyR.argumentCount) = false := by rfl) :
    ExecUbRefines (CppProfileRung0 policy records) MirProfileV2
      pC (entryProgForBody pR defIdR) qC qR rel := by
  let ⟨fR, hER⟩ :=
    execProgV2_of_symExecTreeV2 hBodyR hAdmR hValidR hNoRawR hArgLenR hExecR
      hCutBR hCutCR hHoldsR hNoDynR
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

end Anneal.SafeTwin

end
