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
public import Anneal.WmmIsa.EffectModel
public import Anneal.WmmIsa.Rc11Mca
public import Anneal.WmmIsa.RiscvDecode
public import Anneal.WmmIsa.AArch64Decode
public import Anneal.WmmIsa.X86Tso
public import Anneal.ElfX86.PrefixDecode
public import Anneal.ElfX86.AtomicsDecode

@[expose] public section

namespace Anneal.WmmIsa.Canaries

open Anneal.WmmIsa
open Anneal.WmmIsa.Rc11Mca
open Anneal.WmmIsa.RiscvDecode
open Anneal.WmmIsa.AArch64Decode
open Anneal.WmmIsa.X86Tso
open Anneal.ElfX86
open Anneal.ElfX86.AtomicsDecode

/-!
# Cross-ISA WMM Encode/Decode Canaries & Negative Controls

Kernel-checked (`rfl` / constructive proofs, `[]` custom axioms) verification
suite across `RISC-V 64`, `AArch64`, `x86-64`, `RC11+P0982R1+P0668R5+MCA`, and
`x86-TSO`.
-/

/-! ## 1. RISC-V 64 Canaries & Decoder Controls -/

theorem rv_fence_rwrw :
    decodeRv32Wmm 0x0330000F = some (.fence 0 3 3) := rfl

theorem rv_fence_tso :
    decodeRv32Wmm 0x8330000F = some (.fence 8 3 3) := rfl

theorem rv_fence_rww :
    decodeRv32Wmm 0x0310000F = some (.fence 0 3 1) := rfl

theorem rv_fence_rrw :
    decodeRv32Wmm 0x0230000F = some (.fence 0 2 3) := rfl

theorem rv_fence_i :
    decodeRv32Wmm 0x0000100F = some .fenceI := rfl

theorem rv_fence_bad_fm_rejected :
    decodeRv32Wmm 0x5330000F = none := rfl

theorem rv_fence_tso_non33_rejected :
    decodeRv32Wmm 0x8310000F = none := rfl

theorem rv_sret_decode :
    decodeRv32Wmm 0x10200073 = some .sret := rfl

theorem rv_mret_decode :
    decodeRv32Wmm 0x30200073 = some .mret := rfl

theorem rv_lw_decode :
    decodeRv32Wmm 0x00052503 = some (.lw 10 10 0) := rfl

theorem rv_lr_d_aq_decode :
    decodeRv32Wmm 0x1405B52F = some (.lr false 10 11 true false) := rfl

theorem rv_sc_d_aqrl_decode :
    decodeRv32Wmm 0x1E05B52F = some (.sc false 10 0 11 true true) := rfl

theorem rv_amoadd_d_x0_aqrl_decode :
    decodeRv32Wmm 0x06A5B02F = some (.amo .add false 0 10 11 true true) := rfl

theorem rv_amocas_d_aqrl_decode :
    decodeRv32Wmm 0x2EA5B52F = some (.amocas false 10 10 11 true true) := rfl

theorem rv_amocas_w_aqrl_decode :
    decodeRv32Wmm 0x2EA5A52F = some (.amocas true 10 10 11 true true) := rfl

theorem rv_lw_sext_neg :
    sext32To64 0x80000000 = 0xFFFFFFFF80000000 := rfl

theorem rv_lw_sext_pos :
    sext32To64 0x7FFFFFFF = 0x000000007FFFFFFF := rfl

theorem rv_sret_vs_regsc_reservation :
    let st : SysState :=
      { initRvSysState with reserved := some (0x1000, 8) }
    (st.applyXret).reserved = some (0x1000, 8) ∧
    ((st.clearReservationDummySc).applyXret).reserved = none :=
  ⟨rfl, rfl⟩

/-! ## 2. AArch64 Canaries & LSE `NoRet` Controls -/

theorem a64_dmb_ish :
    decodeA64WmmWord 0xD5033BBF = some (.dmb 11) := rfl

theorem a64_dmb_ishld :
    decodeA64WmmWord 0xD50339BF = some (.dmb 9) := rfl

theorem a64_dmb_ishst :
    decodeA64WmmWord 0xD5033ABF = some (.dmb 10) := rfl

theorem a64_dmb_sy :
    decodeA64WmmWord 0xD5033FBF = some (.dmb 15) := rfl

theorem a64_dmb_reserved_crm_rejected :
    decodeA64WmmWord 0xD50330BF = none := rfl

theorem a64_dmb_nsh_rejected :
    decodeA64WmmWord 0xD50337BF = none := rfl

theorem a64_dmb_nshld_rejected :
    decodeA64WmmWord 0xD50335BF = none := rfl

theorem a64_dsb_ish :
    decodeA64WmmWord 0xD5033B9F = some (.dsb 11) := rfl

theorem a64_dsb_ishld :
    decodeA64WmmWord 0xD503399F = some (.dsb 9) := rfl

theorem a64_dsb_nsh_rejected :
    decodeA64WmmWord 0xD503379F = none := rfl

theorem a64_isb :
    decodeA64WmmWord 0xD5033FDF = some .isb := rfl

theorem a64_clrex :
    decodeA64WmmWord 0xD5033F5F = some .clrex := rfl

theorem a64_yield :
    decodeA64WmmWord 0xD503203F = some .yield := rfl

theorem a64_eret :
    decodeA64WmmWord 0xD69F03E0 = some .eret := rfl

theorem a64_ldar_w0 :
    decodeA64WmmWord 0x88DFFC00 = some (.ldar 4 0 0) := rfl

theorem a64_ldar_x0 :
    decodeA64WmmWord 0xC8DFFC00 = some (.ldar 8 0 0) := rfl

theorem a64_ldapr_w0 :
    decodeA64WmmWord 0xB8BFC000 = some (.ldapr 4 0 0) := rfl

theorem a64_stlrb_w8 :
    decodeA64WmmWord 0x089FFC08 = some (.stlr 1 8 0) := rfl

theorem a64_stlrh_w8 :
    decodeA64WmmWord 0x489FFC08 = some (.stlr 2 8 0) := rfl

theorem a64_stlr_w8 :
    decodeA64WmmWord 0x889FFC08 = some (.stlr 4 8 0) := rfl

theorem a64_ldaxr_wzr :
    decodeA64WmmWord 0x885FFC1F = some (.ldaxr 4 31 0) := rfl

theorem a64_stlxr_w9_w8 :
    decodeA64WmmWord 0x8809FC08 = some (.stlxr 4 9 8 0) := rfl

theorem a64_ldaddal_ret :
    decodeA64WmmWord 0xB8E80120 =
      some (.lseOp .add 4 true true 8 9 0 false) := rfl

theorem a64_ldaddal_wzr_noret :
    decodeA64WmmWord 0xB8E8013F =
      some (.lseOp .add 4 true true 8 9 31 true) := rfl

theorem a64_stadd_vs_staddl_noret :
    decodeA64WmmWord 0xB828001F =
      some (.lseOp .add 4 false false 8 0 31 true) ∧
    decodeA64WmmWord 0xB868001F =
      some (.lseOp .add 4 false true 8 0 31 true) :=
  ⟨rfl, rfl⟩

theorem a64_swpa_w8_ret :
    decodeA64WmmWord 0xB8A88008 =
      some (.lseOp .swp 4 true false 8 0 8 false) := rfl

theorem a64_swpa_wzr_noret :
    decodeA64WmmWord 0xB8A8801F =
      some (.lseOp .swp 4 true false 8 0 31 true) := rfl

theorem a64_casal_w8_w9 :
    decodeA64WmmWord 0x88E8FC09 =
      some (.cas 4 true true 8 0 9) := rfl

theorem a64_casal_xzr_retains_acq (s : A64State)
    (hAlign : isNaturallyAligned (readBase s 0) 4 = true) :
    decodeA64WmmWord 0x88FFFC09 =
      some (.cas 4 true true 31 0 9) ∧
    AArch64Decode.firstEffectReq (evalA64WmmTree s (.cas 4 true true 31 0 9)) =
      some (.rmwMem (readBase s 0) 4 (.cas 0) (maskByWidth 4 (readGpr s 9))
        .armAcqRel .armAcqStrong DepTag.none) := by
  refine ⟨rfl, ?_⟩
  dsimp only [evalA64WmmTree, AArch64Decode.firstEffectReq]
  rw [hAlign]
  rfl

theorem a64_stlxr_unpredictable_controls (s : A64State)
    (hAlign : isNaturallyAligned (readBase s 31) 4 = true) :
    let sRes : A64State :=
      { s with sys := { s.sys with reserved := some (readBase s 31, 4) } }
    let sNoRes : A64State :=
      { s with sys := { s.sys with reserved := none } }
    evalA64WmmTree s (.stlxr 4 8 8 0) = .pure (.fault .constrainedUnpredictable) ∧
    evalA64WmmTree s (.stxr 4 5 8 5) = .pure (.fault .constrainedUnpredictable) ∧
    AArch64Decode.firstEffectReq (evalA64WmmTree sRes (.stlxr 4 31 8 31)) =
      some (.scWrite (readBase s 31) 4 (maskByWidth 4 (readGpr s 8))
        .armRel DepTag.none) ∧
    AArch64Decode.firstEffectReq (evalA64WmmTree sNoRes (.stlxr 4 31 8 31)) =
      none := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · dsimp only [evalA64WmmTree, AArch64Decode.firstEffectReq, isStxrUnpredictable]
    change AArch64Decode.firstEffectReq
      (match isNaturallyAligned (readBase s 31) 4 with
       | false => _
       | true => match (readBase s 31 == readBase s 31) && Nat.beq 4 4 with
         | true => _
         | false => _) = _
    rw [hAlign, beq_self_eq_true]
    rfl
  · dsimp only [evalA64WmmTree, AArch64Decode.firstEffectReq, isStxrUnpredictable]
    change AArch64Decode.firstEffectReq
      (match isNaturallyAligned (readBase s 31) 4 with
       | false => _
       | true => _) = none
    rw [hAlign]
    rfl

theorem mismatched_reservation_fail_closed_controls :
    let sA64Addr : A64State :=
      { gprs := fun _ => 0x1000, sp := 0x2000, pc := 0, elr := 0,
        sys := { initA64SysState with reserved := some (0x1008, 4) } }
    let sA64Width : A64State :=
      { gprs := fun _ => 0x1000, sp := 0x2000, pc := 0, elr := 0,
        sys := { initA64SysState with reserved := some (0x1000, 1) } }
    let sRvAddr : RvState :=
      { gprs := fun _ => 0x1000, pc := 0, sepc := 0, mepc := 0,
        sys := { initRvSysState with reserved := some (0x1008, 8) } }
    let sRvWidth : RvState :=
      { gprs := fun _ => 0x1000, pc := 0, sepc := 0, mepc := 0,
        sys := { initRvSysState with reserved := some (0x1000, 4) } }
    evalA64WmmTree sA64Addr (.stlxr 4 9 8 0) =
      .pure (.fault .constrainedUnpredictable) ∧
    evalA64WmmTree sA64Width (.stlxr 8 9 8 0) =
      .pure (.fault .constrainedUnpredictable) ∧
    evalRvWmmTree sRvAddr (.sc false 10 11 12 true true) =
      .pure (.fault .unsupported) ∧
    evalRvWmmTree sRvWidth (.sc false 10 11 12 true true) =
      .pure (.fault .unsupported) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem unaligned_atomic_fail_closed_controls :
    let sA64 : A64State :=
      { gprs := fun _ => 0x1002, sp := 0x2002, pc := 0, elr := 0,
        sys := initA64SysState }
    let sRv : RvState :=
      { gprs := fun _ => 0x1002, pc := 0, sepc := 0, mepc := 0,
        sys := initRvSysState }
    evalA64WmmTree sA64 (.ldaxr 4 8 0) = .pure (.fault .unaligned) ∧
    evalA64WmmTree sA64 (.cas 4 true true 8 0 9) = .pure (.fault .unaligned) ∧
    evalRvWmmTree sRv (.lr true 10 11 true false) = .pure (.fault .unaligned) ∧
    evalRvWmmTree sRv (.amo .add false 10 11 12 true true) =
      .pure (.fault .unaligned) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem a64_casp_fail_closed_rejected :
    decodeA64WmmWord 0x48607C82 = none ∧
    decodeA64WmmWord 0x08607C82 = none :=
  ⟨rfl, rfl⟩

/-! ## 3. x86-64 Atomics, Fences, `Rc11Mca`, and `X86Tso` Controls -/

theorem x86_mfence_serializing :
    (match decodeOneWithAtomics { requireRelocForRip := false } [] 0
        [0x0F, 0xAE, 0xF0] with
     | some (ins, len) => Nat.beq len 3 && ins.isTsoSerializing
     | none => false) = true := rfl

theorem x86_lfence_not_tso_serializing :
    (match decodeOneWithAtomics { requireRelocForRip := false } [] 0
        [0x0F, 0xAE, 0xE8] with
     | some (ins, len) => Nat.beq len 3 && !ins.isTsoSerializing
     | none => false) = true := rfl

theorem x86_lock_incq_arc_serializing :
    (match decodeOneWithAtomics { requireRelocForRip := false } [] 0
        [0xF0, 0x48, 0xFF, 0x07] with
     | some (ins, len) => Nat.beq len 4 && ins.isTsoSerializing
     | none => false) = true := rfl

theorem x86_xchg_mem_implicit_serializing :
    (match decodeOneWithAtomics { requireRelocForRip := false } [] 0
        [0x87, 0x07] with
     | some (ins, len) => Nat.beq len 2 && ins.isTsoSerializing
     | none => false) = true := rfl

theorem x86_stack_probe_dead_and_live_disjoint :
    let m0 : TsoMem := fun a => if a == 0x1000 then 0x55 else 0x11
    let buf : ThreadBuf := [(0x2000, 0x42)]
    let dead := execLockOrStackProbeDeadOp m0 buf 0x1000 0
    let live := execLockOrStackProbeLiveOp m0 buf 0x1000 0x2000 0
    dead.2 = [] ∧ dead.1 0x2000 = 0x42 ∧ dead.1 0x1000 = 0x55 ∧
    live.1.2 = [] ∧ live.2 = 0x42 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem rc11_p0668_vs_mca_separation_summary :
    ¬ ConsistentRc11 sbScGraph ∧
    ¬ ConsistentRc11Mca iriwRlxWritesScReadsGraph ∧
    ValidRc11 iriwRlxWritesScReadsGraph ∧
    ValidRc11Mca sbScAcqGraph ∧
    ValidRc11Mca rmwSeqCstGraph ∧
    ¬ ValidRc11 cowrFromInitGraph ∧
    ValidX86Tso sbPlainTsoExec ∧
    ValidX86Tso tsoLockedRmwExec ∧
    ¬ ValidX86Tso tsoCowrFromInitExec :=
  ⟨sbSc_witness_forbidden_p0668,
   iriw_rlx_writes_sc_reads_witness_forbidden_mca,
   iriw_rlx_writes_sc_reads_valid_p0668,
   sbScAcq_valid_mca,
   rmwSeqCst_valid_mca,
   cowrFromInit_forbidden.1,
   sbPlainTsoExec_valid,
   tsoLockedRmw_valid,
   tsoCowrFromInit_forbidden⟩

end Anneal.WmmIsa.Canaries

end
