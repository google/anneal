-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean
import Experimental.IsaGenericLiveJit.IsaCore
import Experimental.IsaGenericLiveJit.Generic
import Experimental.IsaGenericLiveJit.Riscv
import Experimental.IsaGenericLiveJit.RiscvStencil
import Experimental.IsaGenericLiveJit.X86_64
import Experimental.IsaGenericLiveJit.X86_64Stencil
import Experimental.IsaGenericLiveJit.AArch64
import Experimental.IsaGenericLiveJit.AArch64Stencil
import Experimental.IsaGenericLiveJit.Arm32
import Experimental.IsaGenericLiveJit.Arm32Stencil

/-!
Module-wide kernel hygiene and axiom audit for
`Experimental.IsaGenericLiveJit.*`. Fails closed (`throwError`) if any
declaration in any Milestone 0 module is a custom axiom, emits
`_sparseCasesOn` or `._unsafe_rec`, transitively depends on `sorryAx`, or
exceeds its axiom ceiling (`[]` for every non-`.injEq` declaration in
`IsaCore.*` and `Generic`; `⊆ [propext]` across every declaration in all
audited modules). Also asserts required presence and exact ceilings for key
theorems.
-/

open Lean

private def auditedModules : List (Name × Bool) :=
  -- `(moduleName, allowPropext)`
  [ (`Experimental.IsaGenericLiveJit.IsaCore.Outcome, false)
  , (`Experimental.IsaGenericLiveJit.IsaCore.OpDesc, false)
  , (`Experimental.IsaGenericLiveJit.IsaCore.EffectTree, false)
  , (`Experimental.IsaGenericLiveJit.IsaCore.Spec, false)
  , (`Experimental.IsaGenericLiveJit.IsaCore, false)
  , (`Experimental.IsaGenericLiveJit.Generic, false)
  , (`Experimental.IsaGenericLiveJit.Riscv, true)
  , (`Experimental.IsaGenericLiveJit.RiscvStencil, true)
  , (`Experimental.IsaGenericLiveJit.X86_64, true)
  , (`Experimental.IsaGenericLiveJit.X86_64Stencil, true)
  , (`Experimental.IsaGenericLiveJit.AArch64, true)
  , (`Experimental.IsaGenericLiveJit.AArch64Stencil, true)
  , (`Experimental.IsaGenericLiveJit.Arm32, true)
  , (`Experimental.IsaGenericLiveJit.Arm32Stencil, true)
  ]

private def zeroAxiomDecls : List Name :=
  [ ``Experimental.IsaGenericLiveJit.IsaCore.silicon_safe_of_hardwareRefines_and_softwareSafe
  , ``Experimental.IsaGenericLiveJit.IsaCore.hw_leak_ni_of_dualChoiceLeakNI
  , ``Experimental.IsaGenericLiveJit.IsaCore.runEffectTree_admitsTrace
  , ``Experimental.IsaGenericLiveJit.Generic.imageSemFuel_succ
  , ``Experimental.IsaGenericLiveJit.Generic.imageSemFuel_halted
  , ``Experimental.IsaGenericLiveJit.Generic.liveJitCheck_sound
  , ``Experimental.IsaGenericLiveJit.Generic.CertifiedStencil.has_accepted_image
  , ``Experimental.IsaGenericLiveJit.Generic.liveJitGate_sound
  , ``Experimental.IsaGenericLiveJit.Generic.liveJitWithFallback_total_sound
  , ``Experimental.IsaGenericLiveJit.Generic.TaggedSpec.refines
  , ``Experimental.IsaGenericLiveJit.Generic.liveJitWithFallback_total_sound_tagged
  , ``Experimental.IsaGenericLiveJit.Generic.hwRunFuel_in_imageSemFuel
  , ``Experimental.IsaGenericLiveJit.Generic.liveJitHardware_transfer
  , ``Experimental.IsaGenericLiveJit.Generic.liveJitHardware_transfer_unbounded
  , ``Experimental.IsaGenericLiveJit.Riscv.regRead_zero
  , ``Experimental.IsaGenericLiveJit.Riscv.upd_zero
  , ``Experimental.IsaGenericLiveJit.Riscv.regRead_upd_zero
  , ``Experimental.IsaGenericLiveJit.Riscv.opDesc_coherent
  , ``Experimental.IsaGenericLiveJit.Riscv.prefixUniq
  , ``Experimental.IsaGenericLiveJit.Riscv.encodeLen
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.decA
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.decE
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.decS
  , ``Experimental.IsaGenericLiveJit.X86_64.opDesc_coherent
  , ``Experimental.IsaGenericLiveJit.X86_64.prefixUniq
  , ``Experimental.IsaGenericLiveJit.X86_64.encodeLen
  , ``Experimental.IsaGenericLiveJit.AArch64.opDesc_coherent
  , ``Experimental.IsaGenericLiveJit.AArch64.prefixUniq
  , ``Experimental.IsaGenericLiveJit.AArch64.encodeLen
  , ``Experimental.IsaGenericLiveJit.Arm32.opDesc_coherent
  , ``Experimental.IsaGenericLiveJit.Arm32.prefixUniq
  , ``Experimental.IsaGenericLiveJit.Arm32.encodeLen
  ]

private def propextMaxDecls : List Name :=
  [ ``Experimental.IsaGenericLiveJit.Riscv.sem_to_run
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.zcStencil
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.zc_gate_sound
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.zc_fallback_sound
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.zc_hw_transfer
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.zc_hw_transfer_unbounded
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.zc_gate_accepts
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.zc_gate_rejects_flip
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.zc_gate_rejects_domain
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.zeros_image_uncertifiable
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.overlap_rejected
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.partial_overlap_rejected
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.misaligned_rejected
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.oob_rejected
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.unsorted_rejected
  , ``Experimental.IsaGenericLiveJit.RiscvStencil.real_accepted
  , ``Experimental.IsaGenericLiveJit.X86_64.sem_to_run
  , ``Experimental.IsaGenericLiveJit.X86_64Stencil.dec_andEdi
  , ``Experimental.IsaGenericLiveJit.X86_64Stencil.dec_andEcx
  , ``Experimental.IsaGenericLiveJit.X86_64Stencil.dec_shrRsi
  , ``Experimental.IsaGenericLiveJit.X86_64Stencil.zcStencil
  , ``Experimental.IsaGenericLiveJit.X86_64Stencil.zc_gate_sound
  , ``Experimental.IsaGenericLiveJit.X86_64Stencil.zc_fallback_sound
  , ``Experimental.IsaGenericLiveJit.X86_64Stencil.zc_hw_transfer
  , ``Experimental.IsaGenericLiveJit.X86_64Stencil.zc_hw_transfer_unbounded
  , ``Experimental.IsaGenericLiveJit.X86_64Stencil.zc_gate_accepts_32_16
  , ``Experimental.IsaGenericLiveJit.X86_64Stencil.zc_gate_rejects_flip
  , ``Experimental.IsaGenericLiveJit.X86_64Stencil.zc_gate_rejects_domain
  , ``Experimental.IsaGenericLiveJit.X86_64Stencil.int3_image_uncertifiable
  , ``Experimental.IsaGenericLiveJit.AArch64.sem_to_run
  , ``Experimental.IsaGenericLiveJit.AArch64Stencil.decA
  , ``Experimental.IsaGenericLiveJit.AArch64Stencil.decE
  , ``Experimental.IsaGenericLiveJit.AArch64Stencil.decS
  , ``Experimental.IsaGenericLiveJit.AArch64Stencil.zcStencil
  , ``Experimental.IsaGenericLiveJit.AArch64Stencil.zc_gate_sound
  , ``Experimental.IsaGenericLiveJit.AArch64Stencil.zc_fallback_sound
  , ``Experimental.IsaGenericLiveJit.AArch64Stencil.zc_hw_transfer
  , ``Experimental.IsaGenericLiveJit.AArch64Stencil.zc_hw_transfer_unbounded
  , ``Experimental.IsaGenericLiveJit.AArch64Stencil.zc_gate_accepts_16_32
  , ``Experimental.IsaGenericLiveJit.AArch64Stencil.zc_gate_rejects_flip
  , ``Experimental.IsaGenericLiveJit.AArch64Stencil.zc_gate_rejects_domain
  , ``Experimental.IsaGenericLiveJit.AArch64Stencil.zeros_image_uncertifiable
  , ``Experimental.IsaGenericLiveJit.Arm32.sem_to_run
  , ``Experimental.IsaGenericLiveJit.Arm32Stencil.decA
  , ``Experimental.IsaGenericLiveJit.Arm32Stencil.decE
  , ``Experimental.IsaGenericLiveJit.Arm32Stencil.decS
  , ``Experimental.IsaGenericLiveJit.Arm32Stencil.zcStencil
  , ``Experimental.IsaGenericLiveJit.Arm32Stencil.zc_gate_sound
  , ``Experimental.IsaGenericLiveJit.Arm32Stencil.zc_fallback_sound
  , ``Experimental.IsaGenericLiveJit.Arm32Stencil.zc_hw_transfer
  , ``Experimental.IsaGenericLiveJit.Arm32Stencil.zc_hw_transfer_unbounded
  , ``Experimental.IsaGenericLiveJit.Arm32Stencil.zc_gate_accepts_32_16
  , ``Experimental.IsaGenericLiveJit.Arm32Stencil.zc_gate_rejects_flip
  , ``Experimental.IsaGenericLiveJit.Arm32Stencil.zc_gate_rejects_domain
  , ``Experimental.IsaGenericLiveJit.Arm32Stencil.udf_image_uncertifiable
  ]

private def nameContains (n : Name) (sub : String) : Bool :=
  (n.toString.splitOn sub).length > 1

private def isAutoInjEq (n : Name) : Bool :=
  match n with
  | .str _ "injEq" => true
  | _ => false

#eval show CoreM Unit from do
  let env ← getEnv
  for (m, allowPropext) in auditedModules do
    let some idx := env.getModuleIdx? m
      | throwError "audit failed: module {m} not found in environment"
    let consts := env.constants.toList.filter fun (n, _) => env.getModuleIdxFor? n == some idx
    let sparse := consts.filter fun (n, _) => nameContains n "_sparseCasesOn"
    let unsafeRec := consts.filter fun (n, _) => nameContains n "_unsafe_rec"
    let mut customAxioms : Array Name := #[]
    let mut sorryUsers : Array Name := #[]
    let mut badAxiomUsers : Array (Name × List Name) := #[]
    for (n, ci) in consts do
      if ci.isAxiom then
        customAxioms := customAxioms.push n
      let usesDirectSorry := ci.getUsedConstantsAsSet.contains ``sorryAx ||
        (ci.value?.map (·.hasSorry)).getD false || ci.type.hasSorry
      let axioms ← collectAxioms n
      let usesTransSorry := axioms.contains ``sorryAx
      if usesDirectSorry || usesTransSorry then
        sorryUsers := sorryUsers.push n
      let permPropext := allowPropext || isAutoInjEq n
      let disallowed := axioms.toList.filter fun ax =>
        if permPropext then ax != ``propext else true
      if !disallowed.isEmpty then
        badAxiomUsers := badAxiomUsers.push (n, disallowed)
    IO.println s!"{m}: consts={consts.length} axioms={customAxioms.size} _sparseCasesOn={sparse.length} _unsafe_rec={unsafeRec.length} sorryUsers={sorryUsers.size} badAxioms={badAxiomUsers.size}"
    if !customAxioms.isEmpty then
      throwError "audit failed: {m} declares custom axiom(s): {customAxioms.toList}"
    if !sparse.isEmpty then
      throwError "audit failed: {m} emitted _sparseCasesOn: {sparse.map (·.1)}"
    if !unsafeRec.isEmpty then
      throwError "audit failed: {m} emitted _unsafe_rec: {unsafeRec.map (·.1)}"
    if !sorryUsers.isEmpty then
      throwError "audit failed: {m} depends on sorryAx: {sorryUsers.toList}"
    if !badAxiomUsers.isEmpty then
      throwError "audit failed: {m} exceeds module axiom ceiling: {badAxiomUsers.toList}"

  for d in zeroAxiomDecls do
    if !env.contains d then
      throwError "audit failed: required zero-axiom declaration {d} missing"
    let axioms ← collectAxioms d
    IO.println s!"axioms({d}) = {axioms.toList}"
    if !axioms.isEmpty then
      throwError "audit failed: {d} must depend on zero axioms, got {axioms.toList}"

  for d in propextMaxDecls do
    if !env.contains d then
      throwError "audit failed: required declaration {d} missing"
    let axioms ← collectAxioms d
    IO.println s!"axioms({d}) = {axioms.toList}"
    for ax in axioms do
      if ax != ``propext then
        throwError "audit failed: {d} depends on disallowed axiom {ax} (allowed: propext only)"
