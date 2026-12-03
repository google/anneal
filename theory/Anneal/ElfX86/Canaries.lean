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
public import Init.Data.Nat.Div.Basic
public import Init.Data.List.Basic
public import Init.SimpLemmas
public import Anneal.ElfX86
public import Anneal.ElfX86.ScalarEval

public section
namespace Anneal.ElfX86.Canaries

open Anneal.ElfX86

/-!
# Kernel-Checked Canaries & Fail-Closed Regression Suite
(`Anneal.ElfX86.Canaries`)

Exercises `Anneal.ElfX86.{PrefixDecode, RelocAndElf, DeadFlagAndSfi}` end to
end with zero axioms (`[]`):

1. Real AVX2 + `R_X86_64_PC32` `.rodata` + `vzeroupper` + `ret` kernel stream
   with 1-to-1 relocation consumption and `StraightLineLeafAbiFixedBasesCert`.
2. Architectural decode-fault exclusions: `>15`-byte `#GP(0)`, `0x66`/REX+VEX
   `#UD` (including sticky `seenRex` across intermediate legacy prefixes
   `48 2E C5 F8 77 C3` and `48 F3 0F 1E FA`), illegal `LOCK` `#UD` and
   conservative rejection of combined `LOCK`+`F2`/`F3` HLE hints
   (`F3 F0 01 07`), `41 90`/`49 90` `xchgAx` vs. `nop`/`F3 90`, `bmi1`-gated
   `F3 0F BC` `tzcnt` vs. `bsf`, `67 48 8B 05 78 56 34 12` `addr32`
   EIP-relative `[eip+disp32]`, `F3 0F 1E FA` `endbr64`, and `66 C3`/`66 EB`/
   `66 E8`/`66 E9`/`66 FF` rejection.
3. Repaired prefix semantics: `0x64`/`0x65` (`FS:`/`GS:`) preservation across
   null segment prefixes, and `d64` `REX.W` precedence (`66 48 50` vs.
   `48 66 50`).
4. Stream & SFI fail-closed regressions: trailing bare prefixes, unconsumed
   extra relocations, missing `vzeroupper`, callee-saved `rbx` clobber,
   `rbp` frame-pointer store (`48 89 45 08`), fixed-base clobber & indexed
   store rejection, `.ripRel` store, `FS:` escape, and traps/syscalls/branches.
5. Complete raw-byte ELF64 `ET_REL` object parsing (`parseElf64Header?`,
   `parseElf64Object?`, `objectHasNoForbiddenElfFeatures`,
   `resolvePc32RodataReloc`, `extractFuncPcRelRelocs?`, `funcTextBytes?`,
   `decodeFuncFromElf?`): header identity rejections (`EI_VERSION`, `e_version`,
   `e_ehsize`, `e_shentsize`, `EI_PAD`), all-zero `SHT_NULL` at section `0`,
   `STN_UNDEF`/`SHN_UNDEF`/`SHN_LORESERVE` rejections, `textSecIdx`
   executable-section (`!SHF_GROUP`, `!SHF_COMPRESSED`) and
   `funcOff + funcSize ≤ shSize` checks, `.rodata` flag exclusions
   (`!SHF_COMPRESSED`, `!SHF_TLS`, `!SHF_STRINGS`), per-operand `.rodata`
   bounds and `SHF_MERGE` enforcement in `decodeFuncFromElf?`, duplicate-RELA
   rejection on a real executable `.text` section, `.shstrtab` & forbidden
   section rejections, `SHF_MERGE` same-entry positive control vs. cross-entry
   and `STT_SECTION` rejections, `STB_LOCAL`, `SHF_GROUP`, writable `.data`,
   `IFUNC`, `IRELATIVE`, and `R_X86_64_32S`.
6. Backward `DeadFlagCollapse` including exact Intel SDM shift-count masking,
   `add; call; adc` / `add; syscall; adc` clobber rejection, and a non-trivial
   flag-reading `TraceStepReadsAgree` witness.
-/

/-! ## 1. Positive AVX2 + `R_X86_64_PC32` `.rodata` + `vzeroupper` + `ret` -/

/-- Minimal real AVX2 sequence extracted from H.264 10-bit IDCT kernels:
`movsxd rdx, edx; vbroadcasti128 ymm0, [rsi]`,
`vpaddd ymm0, ymm0, [rip+0]; vzeroupper; ret`. -/
@[expose] def canaryAvx2Text : List UInt8 :=
  [ 0x48, 0x63, 0xD2,
    0xC4, 0xE2, 0x7D, 0x5A, 0x06,
    0xC5, 0xFD, 0xFE, 0x05, 0x00, 0x00, 0x00, 0x00,
    0xC5, 0xF8, 0x77,
    0xC3 ]

/-- Matching `R_X86_64_PC32` relocation at offset `12` (`disp32` of `vpaddd`)
targeting `.rodata` section `0` with `symValue + addend = -4`. -/
@[expose] def canaryAvx2Relocs : List PcRelReloc :=
  [ { offset := 12, secIdx := 0, target := Int.negSucc 3 } ]

@[expose] def canaryRelocCfg : DecodeConfig :=
  { requireRelocForRip := true, bmi1 := false }

@[expose] def canaryBmi1Cfg : DecodeConfig :=
  { requireRelocForRip := true, bmi1 := true }

@[expose] def canaryNoRelocCfg : DecodeConfig :=
  { requireRelocForRip := false, bmi1 := false }

@[expose] def canaryDecodedAvx2 : List DecodedInsn :=
  match decodeStream canaryRelocCfg canaryAvx2Relocs canaryAvx2Text with
  | some tr => tr.map (fun e => e.2.2)
  | none => []

theorem canary_avx2_local_coverage :
    localDecodeCoverageOk canaryRelocCfg canaryAvx2Relocs canaryAvx2Text =
      true := rfl

theorem canary_avx2_dirty_ymm_cleared :
    dirtyYmmClearedBeforeRet canaryDecodedAvx2 = true := rfl

theorem canary_avx2_abi_sfi_ok :
    checkStraightLineAbiSfiFixedBases [.rdi, .rsi] canaryDecodedAvx2 =
      true := rfl

theorem canary_avx2_abi_sfi_cert :
    StraightLineLeafAbiFixedBasesCert [.rdi, .rsi] canaryDecodedAvx2 :=
  checkStraightLineAbiSfiFixedBases_sound [.rdi, .rsi] canaryDecodedAvx2
    canary_avx2_abi_sfi_ok

theorem canary_avx2_missing_reloc_rejected :
    localDecodeCoverageOk canaryRelocCfg [] canaryAvx2Text = false := rfl

/-- Unconsumed extra relocation in `relocs` is rejected by 1-to-1 relocation
accounting in `localDecodeCoverageOk`. -/
theorem canary_avx2_unconsumed_extra_reloc_rejected :
    localDecodeCoverageOk canaryRelocCfg
      [ { offset := 12, secIdx := 0, target := Int.negSucc 3 },
        { offset := 0, secIdx := 0, target := Int.ofNat 0 } ]
      canaryAvx2Text = false := rfl

/-- Un-relocated base-less SIB `[disp32]` (`48 8B 04 25 00 00 00 00`) is
rejected in relocatable object mode. -/
theorem canary_baseless_sib_rejected_in_reloc_mode :
    decodeOne canaryRelocCfg [] 0
      [0x48, 0x8B, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00] = none := rfl

/-! ## 2. Prefix/Opcode Errata: `#GP(0)`, VEX/REX `#UD`, `LOCK`/`REP`,
`addr32`, `xchg`, `bmi1` `tzcnt`, `endbr64`, `66 C3/EB/E8/E9/FF` -/

@[expose] def overlong16Bytes : List UInt8 :=
  [ 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
    0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x90 ]

@[expose] def exact15Bytes : List UInt8 :=
  [ 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
    0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x90 ]

theorem canary_overlong16_gp0_rejected :
    decodeOne canaryRelocCfg [] 0 overlong16Bytes = none := rfl

theorem canary_exact15_accepted :
    decodeOne canaryRelocCfg [] 0 exact15Bytes = some (.nop, 15) := rfl

/-- Legacy `0x66` or any REX byte anywhere in the prefix run (including
`seenRex` separated by `0x2E`/`0xF3`) before VEX or `endbr64` is rejected. -/
theorem canary_legacy_and_sticky_rex_vex_endbr_rejected :
    decodeOne canaryRelocCfg [] 0 [0x66, 0xC5, 0xF8, 0x77] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0xC4, 0xE2, 0x7D, 0x5A, 0x06] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0xC5, 0xF8, 0x77] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0x2E, 0xC5, 0xF8, 0x77, 0xC3] = none ∧
    localDecodeCoverageOk canaryRelocCfg []
      [0x48, 0x2E, 0xC5, 0xF8, 0x77, 0xC3] = false ∧
    decodeOne canaryRelocCfg [] 0
      [0x48, 0x2E, 0xC4, 0xE2, 0x7D, 0x5A, 0x06] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0xF3, 0x0F, 0x1E, 0xFA] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `LOCK` legality and conservative rejection of combined `LOCK`+`F2`/`F3`
HLE (`XACQUIRE`/`XRELEASE`) prefix hints (unmodeled in this AST). -/
theorem canary_lock_legality_and_hle_policy :
    decodeOne canaryRelocCfg [] 0 [0xF0, 0x90] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF0, 0x01, 0xC0] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0xF0, 0x01, 0x07] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF0, 0xF3, 0x01, 0x07] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF2, 0xF0, 0x83, 0x07, 0x01] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF0, 0x01, 0x07] =
      some (.aluRmReg .s32 true .add
        (.mem (.gpr none false (some .rdi) none 0)) .rax, 3) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- In 64-bit mode, `0x67` + `mod=00, r/m=101` (`67 48 8B 05 ...`,
`67 48 8D 05 ...`) is EIP-relative `[eip+disp32]`, decoded as `.ripRel` with
`addr32 = true` under `requireRelocForRip = false` and rejected fail-closed in
relocatable mode (even with a relocation), `insnHasAddr32`, and both SFI tiers.
-/
theorem canary_addr32_mod0_rm5_eip_relative :
    let movInsn : DecodedInsn :=
      .movRegRm .s64 .rax
        (.mem (.ripRel none true none none (Int.ofNat 0x12345678)))
    let leaInsn : DecodedInsn :=
      .lea .s64 .rax (.ripRel none true none none (Int.ofNat 0x10))
    decodeOne canaryRelocCfg [] 0
      [0x67, 0x48, 0x8B, 0x05, 0x78, 0x56, 0x34, 0x12] = none ∧
    decodeOne canaryRelocCfg
      [ { offset := 4, secIdx := 2, target := Int.negSucc 3 } ] 0
      [0x67, 0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00] = none ∧
    decodeOne canaryNoRelocCfg [] 0
      [0x67, 0x48, 0x8B, 0x05, 0x78, 0x56, 0x34, 0x12] =
      some (movInsn, 8) ∧
    decodeOne canaryNoRelocCfg [] 0
      [0x67, 0x48, 0x8D, 0x05, 0x10, 0x00, 0x00, 0x00] =
      some (leaInsn, 8) ∧
    insnHasAddr32 movInsn = true ∧
    insnHasAddr32 leaInsn = true ∧
    checkStraightLineAbiSfiArgStores [movInsn, .ret] = false ∧
    checkStraightLineAbiSfiStoreBaseNamesOnly [.rdi, .rsi] [leaInsn, .ret] =
      false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `41 90` (`xchg r8d, eax`), `49 90` (`xchg r8, rax`), and `F3 90`
(`pause` rejected) vs. plain `90` (`nop`). -/
theorem canary_xchg_r8_and_pause :
    decodeOne canaryRelocCfg [] 0 [0x41, 0x90] =
      some (.xchgAx .s32 .r8, 2) ∧
    decodeOne canaryRelocCfg [] 0 [0x49, 0x90] =
      some (.xchgAx .s64 .r8, 2) ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0x90] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x90] = some (.nop, 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `F3 0F BC C1` (`tzcnt eax, ecx`) requires `cfg.bmi1 = true` (fails closed
when `bmi1 = false`), while `0F BC C1` (`bsf`) works regardless and
`F2 0F BC C1` is rejected. -/
theorem canary_tzcnt_bmi1_gated_vs_bsf :
    decodeOne canaryRelocCfg [] 0 [0xF3, 0x0F, 0xBC, 0xC1] = none ∧
    decodeOne canaryBmi1Cfg [] 0 [0xF3, 0x0F, 0xBC, 0xC1] =
      some (.tzcnt .s32 .rax (.reg .rcx), 4) ∧
    decodeOne canaryRelocCfg [] 0 [0x0F, 0xBC, 0xC1] =
      some (.bsf .s32 .rax (.reg .rcx), 3) ∧
    decodeOne canaryBmi1Cfg [] 0 [0xF2, 0x0F, 0xBC, 0xC1] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- CET `F3 0F 1E FA` (`endbr64`) decodes cleanly and passes leaf SFI. -/
theorem canary_endbr64_accepted :
    decodeOne canaryRelocCfg [] 0 [0xF3, 0x0F, 0x1E, 0xFA] =
      some (.endbr64, 4) ∧
    checkStraightLineAbiSfiArgStores [.endbr64, .ret] = true :=
  ⟨rfl, rfl⟩

/-- Group-1 `F2`/`F3` prefix conflicts and non-canonical prefixes on mandatory
`F3` instructions (`tzcnt` and `endbr64`) are rejected fail-closed. -/
theorem canary_f2_f3_conflict_and_canonical_mandatory_prefix_rejected :
    decodeOne canaryBmi1Cfg [] 0 [0xF2, 0xF3, 0x0F, 0xBC, 0xC1] = none ∧
    decodeOne canaryBmi1Cfg [] 0 [0xF3, 0xF2, 0x0F, 0xBC, 0xC1] = none ∧
    decodeOne canaryBmi1Cfg [] 0 [0xF3, 0xF3, 0x0F, 0xBC, 0xC1] = none ∧
    decodeOne canaryBmi1Cfg [] 0 [0x64, 0xF3, 0x0F, 0xBC, 0xC1] = none ∧
    decodeOne canaryBmi1Cfg [] 0 [0x67, 0xF3, 0x0F, 0xBC, 0xC1] = none ∧
    decodeOne canaryBmi1Cfg [] 0 [0x66, 0xF3, 0x0F, 0xBC, 0xC1] = none ∧
    decodeOne canaryBmi1Cfg [] 0 [0x48, 0xF3, 0x0F, 0xBC, 0xC1] = none ∧
    decodeOne canaryBmi1Cfg [] 0 [0xF3, 0x48, 0x48, 0x0F, 0xBC, 0xC1] = none ∧
    decodeOne canaryBmi1Cfg [] 0 [0xF3, 0x48, 0x2E, 0x0F, 0xBC, 0xC1] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF2, 0xF3, 0x0F, 0x1E, 0xFA] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x64, 0xF3, 0x0F, 0x1E, 0xFA] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x67, 0xF3, 0x0F, 0x1E, 0xFA] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x2E, 0xF3, 0x0F, 0x1E, 0xFA] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0xF3, 0x0F, 0x1E, 0xFA] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0xF3, 0x0F, 0x1E, 0xFA] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `tzcnt` (`F3 [REX] 0F BC`) accepts a single optional trailing `REX` prefix
(matching `popcnt` and `lzcnt` for 64-bit `REX.W` and `r8..r15`), remains
gated on `cfg.bmi1 = true`, and is rejected by `checkStreamDoitmConstantTime`.
-/
theorem canary_tzcnt_rex_accepted_and_gated :
    decodeOne canaryBmi1Cfg [] 0 [0xF3, 0x48, 0x0F, 0xBC, 0xC1] =
      some (.tzcnt .s64 .rax (.reg .rcx), 5) ∧
    decodeOne canaryBmi1Cfg [] 0 [0xF3, 0x41, 0x0F, 0xBC, 0xC0] =
      some (.tzcnt .s32 .rax (.reg .r8), 5) ∧
    decodeOne canaryBmi1Cfg [] 0 [0xF3, 0x44, 0x0F, 0xBC, 0xC0] =
      some (.tzcnt .s32 .r8 (.reg .rax), 5) ∧
    decodeOne canaryBmi1Cfg [] 0 [0xF3, 0x40, 0x0F, 0xBC, 0xC1] =
      some (.tzcnt .s32 .rax (.reg .rcx), 5) ∧
    decodeOne canaryBmi1Cfg [] 0 [0xF3, 0x4D, 0x0F, 0xBC, 0xC1] =
      some (.tzcnt .s64 .r8 (.reg .r9), 5) ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0x48, 0x0F, 0xBC, 0xC1] = none ∧
    decodeOne doitmImageDecodeCfg [] 0 [0xF3, 0x48, 0x0F, 0xBC, 0xC1] =
      some (.tzcnt .s64 .rax (.reg .rcx), 5) ∧
    checkStreamDoitmConstantTime doitmImageDecodeCfg
      [0xF3, 0x48, 0x0F, 0xBC, 0xC1, 0xC3] = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canonical `F3 C3` (`rep ret`) decodes as `.ret` (length `2`) and passes
coverage and leaf SFI, while every non-canonical prefix combination on `ret`
(`F2 C3`, duplicate/conflicting `F2`/`F3`, `66`/`48`/`64`/`67`/`2E`/`F0` +
`F3 C3`) is rejected fail-closed. -/
theorem canary_rep_ret_canonical_accepted_and_noncanonical_rejected :
    decodeOne canaryRelocCfg [] 0 [0xF3, 0xC3] = some (.ret, 2) ∧
    localDecodeCoverageOk canaryRelocCfg []
      [0xC5, 0xF8, 0x77, 0xF3, 0xC3] = true ∧
    decodeStream canaryRelocCfg [] [0xC5, 0xF8, 0x77, 0xF3, 0xC3] =
      some [(0, 3, .vzeroupper), (3, 2, .ret)] ∧
    checkStraightLineAbiSfiArgStores [.vzeroupper, .ret] = true ∧
    decodeOne canaryRelocCfg [] 0 [0xF2, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0xF3, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF2, 0xF3, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0xF3, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0x66, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0xF3, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0x48, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x64, 0xF3, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x67, 0xF3, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x2E, 0xF3, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0x2E, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF0, 0xF3, 0xC3] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-mandatory `F2`/`F3` prefixes on 1-byte opcodes (other than canonical
`F3 C3`) and silently-ignored `FS:`/`0x67` prefixes on non-memory ops are
rejected, while standard 10-byte `CS:`-prefixed multi-byte NOP
(`66 2E 0F 1F 84 00 00 00 00 00`) decodes. -/
theorem canary_non_mandatory_rep_and_ignored_seg_a32_rejected :
    decodeOne canaryRelocCfg [] 0 [0xF2, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF2, 0xE8, 0x00, 0x00, 0x00, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0xE8, 0x00, 0x00, 0x00, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0x8B, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x64, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x67, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x64, 0x90] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x67, 0x90] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x64, 0xC5, 0xF8, 0x77] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x67, 0xC5, 0xF8, 0x77] = none ∧
    decodeOne canaryRelocCfg [] 0
      [0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] =
      some (.nop, 10) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `0x66` on `ret` (`66 C3`, `48 66 C3`, `66 48 C3`) and 16-bit IP-truncating
control transfers (`66 EB`, `66 E8`, `66 E9`, `66 FF /2`, `66 FF /4`) are all
rejected fail-closed. -/
theorem canary_66_ret_and_control_ops_rejected :
    decodeOne canaryRelocCfg [] 0 [0x66, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0x66, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0x48, 0xC3] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0xEB, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0xE8, 0x00, 0x00, 0x00, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0xE9, 0x00, 0x00, 0x00, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0xFF, 0xD0] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0xFF, 0xE0] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. `FS:`/`GS:` vs. Null Prefix & `d64` `REX.W` Precedence -/

theorem canary_fs_gs_and_d64_precedence :
    decodeOne canaryRelocCfg [] 0 [0x64, 0x26, 0x48, 0x8B, 0x00] =
      some (.movRegRm .s64 .rax
        (.mem (.gpr (some .fs) false (some .rax) none 0)), 5) ∧
    decodeOne canaryRelocCfg [] 0 [0x64, 0x65, 0x2E, 0x48, 0x8B, 0x00] =
      some (.movRegRm .s64 .rax
        (.mem (.gpr (some .gs) false (some .rax) none 0)), 6) ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0x48, 0x50] =
      some (.pushReg .s64 .rax, 3) ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0x66, 0x50] =
      some (.pushReg .s16 .rax, 3) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 4. Trailing Bare Prefix, Missing `vzeroupper`, `rbp` Frame, & Store
Confinement Rejections -/

theorem canary_trailing_bare_prefixes_rejected :
    localDecodeCoverageOk canaryRelocCfg [] [0xC3, 0x66] = false ∧
    localDecodeCoverageOk canaryRelocCfg [] [0xC3, 0x41] = false ∧
    localDecodeCoverageOk canaryRelocCfg [] [0xC3, 0xF0] = false ∧
    localDecodeCoverageOk canaryRelocCfg [] [0xC3, 0x64] = false :=
  ⟨rfl, rfl, rfl, rfl⟩

@[expose] def missingVzeroupperStream : List DecodedInsn :=
  [ .vbin .paddd true 0 0 (.reg 1), .ret ]

theorem canary_missing_vzeroupper_rejected :
    dirtyYmmClearedBeforeRet missingVzeroupperStream = false ∧
    checkStraightLineAbiSfiArgStores missingVzeroupperStream = false ∧
    checkStraightLineAbiSfiStoreBaseNamesOnly [.rdi, .rsi]
      missingVzeroupperStream = false :=
  ⟨rfl, rfl, rfl⟩

@[expose] def decodeOnlyInsns (bs : List UInt8) : List DecodedInsn :=
  match decodeStream canaryRelocCfg [] bs with
  | some tr => tr.map (fun e => e.2.2)
  | none => []

/-- `mov rbx, rax; ret` (`48 89 C3 C3`) clobbers callee-saved `rbx`
(non-vacuous: asserts exact decoded length and first instruction). -/
theorem canary_callee_saved_rbx_clobber_rejected :
    let insns := decodeOnlyInsns [0x48, 0x89, 0xC3, 0xC3]
    insns.length = 2 ∧
    listGet? insns 0 = some (.movRmReg .s64 (.reg .rbx) .rax) ∧
    checkStraightLineAbiSfiArgStores insns = false ∧
    checkStraightLineAbiSfiStoreBaseNamesOnly [.rdi, .rsi] insns = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `mov [rbp+8], rax; ret` (`48 89 45 08 C3`) writes caller's frame via `rbp`
(non-vacuous: asserts exact decoded length and first instruction). -/
theorem canary_rbp_frame_store_rejected :
    let insns := decodeOnlyInsns [0x48, 0x89, 0x45, 0x08, 0xC3]
    insns.length = 2 ∧
    listGet? insns 0 =
      some (.movRmReg .s64 (.mem (.gpr none false (some .rbp) none 8)) .rax) ∧
    checkStraightLineAbiSfiFixedBases [.rdi, .rsi, .rbp] insns = false ∧
    checkStraightLineAbiSfiStoreBaseNamesOnly [.rdi, .rsi, .rbp] insns =
      false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Strict fixed-base confinement rejects clobbering an allowed store base
(`48 89 C7; 48 89 07; C3` = `mov rdi, rax; mov [rdi], rax; ret`) and rejects
any indexed store (`48 89 04 17; C3` = `mov [rdi+rdx], rax; ret`), asserting
non-vacuous decode lengths and first instructions. -/
theorem canary_fixed_base_clobber_and_index_rejected :
    let clobInsns := decodeOnlyInsns [0x48, 0x89, 0xC7, 0x48, 0x89, 0x07, 0xC3]
    let idxInsns := decodeOnlyInsns [0x48, 0x89, 0x04, 0x17, 0xC3]
    clobInsns.length = 3 ∧
    listGet? clobInsns 0 = some (.movRmReg .s64 (.reg .rdi) .rax) ∧
    checkStraightLineAbiSfiArgStores clobInsns = false ∧
    idxInsns.length = 2 ∧
    listGet? idxInsns 0 =
      some (.movRmReg .s64
        (.mem (.gpr none false (some .rdi) (some (.rdx, 1)) 0)) .rax) ∧
    checkStraightLineAbiSfiArgStores idxInsns = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Store-base allowlist: `mov [rdx], rax; ret` (`48 89 02 C3`) is rejected
under `[.rdi, .rsi]` and admitted under `[.rdx]`; `.ripRel` store is always
rejected (non-vacuous decode assertions included). -/
theorem canary_store_base_confinement :
    let insns := decodeOnlyInsns [0x48, 0x89, 0x02, 0xC3]
    insns.length = 2 ∧
    listGet? insns 0 =
      some (.movRmReg .s64 (.mem (.gpr none false (some .rdx) none 0)) .rax) ∧
    checkStraightLineAbiSfiArgStores insns = false ∧
    checkStraightLineAbiSfiFixedBases [.rdx] insns = true ∧
    checkStraightLineAbiSfiArgStores
      [ .movRmReg .s64 (.mem (.ripRel none false (some 0) (some 3) 0)) .rax,
        .ret ] = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem canary_fs_stack_and_traps_rejected :
    checkStraightLineAbiSfiArgStores
      [ .movRegRm .s64 .rax
          (.mem (.gpr (some .fs) false (some .rax) none 0)),
        .ret ] = false ∧
    checkStraightLineAbiSfiArgStores
      [ .pushReg .s64 .rbp, .popReg .s64 .rbp, .ret ] = false ∧
    checkStraightLineAbiSfiArgStores [.syscall, .ret] = false ∧
    checkStraightLineAbiSfiArgStores [.ud2, .ret] = false ∧
    checkStraightLineAbiSfiArgStores [.jmpInd (.reg .rax), .ret] = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Raw-Byte ELF64 Header & Complete Object Relocation Controls -/

@[expose] def u8 (n : Nat) : UInt8 := UInt8.ofNat (Nat.mod n 256)

@[expose] def encU16 (n : Nat) : List UInt8 :=
  [u8 n, u8 (Nat.div n 256)]

@[expose] def encU32 (n : Nat) : List UInt8 :=
  [u8 n, u8 (Nat.div n 256), u8 (Nat.div n 65536), u8 (Nat.div n 16777216)]

@[expose] def encU64 (n : Nat) : List UInt8 :=
  let lo := Nat.mod n 4294967296
  let hi := Nat.div n 4294967296
  [u8 lo, u8 (Nat.div lo 256), u8 (Nat.div lo 65536),
   u8 (Nat.div lo 16777216),
   u8 hi, u8 (Nat.div hi 256), u8 (Nat.div hi 65536),
   u8 (Nat.div hi 16777216)]

@[expose] def encI64 (x : Int) : List UInt8 :=
  match x with
  | Int.ofNat n => encU64 n
  | Int.negSucc k => encU64 (18446744073709551615 - k)

@[expose] def encZero8 : List UInt8 :=
  [0, 0, 0, 0, 0, 0, 0, 0]

@[expose] def encAlign1 : List UInt8 :=
  [1, 0, 0, 0, 0, 0, 0, 0]

@[expose] def encZeroSym : List UInt8 :=
  [0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0]

@[expose] def encZero32 : List UInt8 :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- All-zero 64-byte `SHT_NULL` section header (`sections[0]`), chunked as two
32-byte literals to avoid kernel `Nat.div` overhead and stay under 33 items. -/
@[expose] def encNullShdr : List UInt8 :=
  encZero32 ++ encZero32

@[expose] def encShdr (nameOff shTy shFlg shOff shSz shLnk shInf shEnt : Nat) :
    List UInt8 :=
  encU32 nameOff ++ (encU32 shTy ++ (encU64 shFlg ++ (encZero8 ++
  (encU64 shOff ++ (encU64 shSz ++ (encU32 shLnk ++ (encU32 shInf ++
  (encAlign1 ++ encU64 shEnt))))))))

@[expose] def encSym (nameOff stBind stType stShndx stVal stSz : Nat) :
    List UInt8 :=
  encU32 nameOff ++ ([u8 (stBind * 16 + stType), 0] ++ (encU16 stShndx ++
  (encU64 stVal ++ encU64 stSz)))

@[expose] def encRela (rOff rSym rType : Nat) (rAdd : Int) : List UInt8 :=
  encU64 rOff ++ (encU64 (rSym * 4294967296 + rType) ++ encI64 rAdd)

/-- Parameterized synthetic ELF64 `ET_REL` byte-image builder (521B–617B)
keeping kernel replay well under the 2048 MiB Pass-1 cap:
sections `0:SHT_NULL` (all-zero when `nullShdrZero = true`), `1:.strtab`
(`e_shstrndx = 1`), `2:.rodata`, `3:.text` (`SHT_PROGBITS`, `shSize = 20`,
carrying `canaryAvx2Text` when `includeText = true`), `4:.symtab`
(`sym[0] = STN_UNDEF`, `sym[1]` targeting `symShndx`), `5:.rela.text`
(`shLink = 4`, `shInfo = 3`, `r_sym = relaSymIdx`), plus optional
`6:.init_array`. -/
@[expose] def mkSynElf64Ex
    (eiVer eVer ehSz shEntSz : Nat) (eiPad9 : Nat)
    (dataFlags dataSz dataEnt textFlags : Nat)
    (symBind symType symShndx symVal : Nat)
    (relaOff relaSymIdx relaTy : Nat) (relaAdd : Int)
    (nullShdrZero extraInitArray includeText : Bool) : List UInt8 :=
  -- Minimal string table: `[0]` unless `.init_array` needs name offset 1.
  let strtab : List UInt8 :=
    if extraInitArray then
      [0, 46, 105, 110, 105, 116, 95, 97, 114, 114, 97, 121, 0]
    else [0]
  let strOff : Nat := 64
  let strLen : Nat := if extraInitArray then 13 else 1
  let textBytes : List UInt8 := if includeText then canaryAvx2Text else []
  let textFileOff : Nat := if includeText then strOff + strLen else 0
  let textStoredLen : Nat := if includeText then 20 else 0
  let symOff : Nat := strOff + strLen + textStoredLen
  let symBytes : List UInt8 :=
    encZeroSym ++ encSym 0 symBind symType symShndx symVal 16
  let symSz : Nat := 48
  let relaOffFile : Nat := symOff + symSz
  let relaBytes : List UInt8 := encRela relaOff relaSymIdx relaTy relaAdd
  let relaSz : Nat := 24
  let shOff : Nat := relaOffFile + relaSz
  let shNum : Nat := if extraInitArray then 7 else 6
  let hdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, u8 eiVer, 0, 0, u8 eiPad9,
     0, 0, 0, 0, 0, 0,
     1, 0, 62, 0] ++
    (encU32 eVer ++
    (encZero8 ++ (encZero8 ++ (encU64 shOff ++
    ([0, 0, 0, 0] ++ (encU16 ehSz ++ ([0, 0, 0, 0] ++
    (encU16 shEntSz ++ (encU16 shNum ++ [1, 0])))))))))
  let sh0 : List UInt8 :=
    if nullShdrZero then encNullShdr
    else encShdr 0 shtProgbits shfAlloc 0 64 0 0 0
  let shdrs : List UInt8 :=
    sh0 ++
    (encShdr 0 shtStrtab 0 strOff strLen 0 0 0 ++
    (encShdr 0 shtProgbits dataFlags 0 dataSz 0 0 dataEnt ++
    (encShdr 0 shtProgbits textFlags textFileOff 20 0 0 0 ++
    (encShdr 0 shtSymtab 0 symOff symSz 1 2 24 ++
    (encShdr 0 shtRela 0 relaOffFile relaSz 4 3 24 ++
    (if extraInitArray then
      encShdr 1 shtInitArray (shfWrite + shfAlloc) 0 8 0 0 8
     else []))))))
  hdr ++ (strtab ++ (textBytes ++ (symBytes ++ (relaBytes ++ shdrs))))

/-- Compact synthetic ELF64 `ET_REL` builder with all-zero `SHT_NULL` at `0`,
executable `.text` at `3`, `.rodata` at `2`, and `r_sym = 1` (without embedding
`.text` payload bytes for pure relocation/header tests). -/
@[expose] def mkSynElf64
    (eiVer eVer ehSz shEntSz : Nat) (eiPad9 : Nat)
    (dataFlags dataSz dataEnt : Nat)
    (symBind symType symVal : Nat)
    (relaOff relaTy : Nat) (relaAdd : Int)
    (extraInitArray : Bool) : List UInt8 :=
  mkSynElf64Ex eiVer eVer ehSz shEntSz eiPad9
    dataFlags dataSz dataEnt (shfAlloc + shfExecInstr)
    symBind symType 2 symVal relaOff 1 relaTy relaAdd true extraInitArray false

/-- Full-code synthetic ELF64 `ET_REL` builder embedding `canaryAvx2Text` in
executable `.text` section `3` for `funcTextBytes?` / `decodeFuncFromElf?`. -/
@[expose] def mkSynElf64WithText
    (dataFlags dataSz dataEnt : Nat)
    (symBind symType symVal : Nat)
    (relaOff relaTy : Nat) (relaAdd : Int) : List UInt8 :=
  mkSynElf64Ex 1 1 64 64 0 dataFlags dataSz dataEnt (shfAlloc + shfExecInstr)
    symBind symType 2 symVal relaOff 1 relaTy relaAdd true false true

/-- Clean raw ELF64 images covering `SHF_MERGE` `.LCPI0_0` (`shEntsize = 32`
and `16`) and non-merge `STT_SECTION` `.rodata`. -/
@[expose] def cleanMerge32Elf : List UInt8 :=
  mkSynElf64WithText (shfAlloc + shfMerge) 64 32 stbLocal 0 0
    12 rX86_64_PC32 (Int.negSucc 3)

@[expose] def cleanNonMergeSecSymElf : List UInt8 :=
  mkSynElf64 1 1 64 64 0 shfAlloc 64 0 stbLocal sttSection 0
    12 rX86_64_PC32 (Int.negSucc 3) false

@[expose] def cleanMerge16SameEntryElf : List UInt8 :=
  mkSynElf64 1 1 64 64 0 (shfAlloc + shfMerge) 32 16 stbLocal 0 0
    12 rX86_64_PC32 (Int.negSucc 3) false

/-- Header identity rejections: bad `EI_VERSION`, `e_version`, `e_ehsize`,
oversized `e_shentsize = 72`, and non-zero `EI_PAD[9]`. -/
theorem canary_elf64_header_identity_rejections :
    (parseElf64Header? (mkSynElf64 0 1 64 64 0 shfAlloc 32 0 stbLocal 0 0
      12 rX86_64_PC32 (Int.negSucc 3) false)).isNone = true ∧
    (parseElf64Header? (mkSynElf64 1 0 64 64 0 shfAlloc 32 0 stbLocal 0 0
      12 rX86_64_PC32 (Int.negSucc 3) false)).isNone = true ∧
    (parseElf64Header? (mkSynElf64 1 1 63 64 0 shfAlloc 32 0 stbLocal 0 0
      12 rX86_64_PC32 (Int.negSucc 3) false)).isNone = true ∧
    (parseElf64Header? (mkSynElf64 1 1 64 72 0 shfAlloc 32 0 stbLocal 0 0
      12 rX86_64_PC32 (Int.negSucc 3) false)).isNone = true ∧
    (parseElf64Header? (mkSynElf64 1 1 64 64 1 shfAlloc 32 0 stbLocal 0 0
      12 rX86_64_PC32 (Int.negSucc 3) false)).isNone = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Positive raw-object `objectHasNoForbiddenElfFeatures`,
`resolvePc32RodataReloc`, and `extractFuncPcRelRelocs?` controls on
`cleanMerge32Elf` targeting executable `.text` section `3`. -/
theorem canary_pc32_rodata_positive :
    objectHasNoForbiddenElfFeatures cleanMerge32Elf = true ∧
    resolvePc32RodataReloc cleanMerge32Elf 3 0 16 32 =
      some { secIdx := 2, byteOff := 0, accessBytes := 32 } ∧
    extractFuncPcRelRelocs? cleanMerge32Elf 3 0 20 =
      some [ { offset := 12, secIdx := 2, target := Int.negSucc 3 } ] :=
  ⟨rfl, rfl, rfl⟩

/-- Positive non-merge `STT_SECTION` `.rodata` control. -/
theorem canary_pc32_non_merge_sec_sym_positive :
    resolvePc32RodataReloc cleanNonMergeSecSymElf 3 0 16 32 =
      some { secIdx := 2, byteOff := 0, accessBytes := 32 } := rfl

/-- End-to-end raw-ELF function decode canary: `funcTextBytes?` slices
`canaryAvx2Text` verbatim out of executable `.text` section `3`,
`decodeFuncFromElf?` decodes all 5 instructions with 1-to-1 relocation coverage
and per-operand `.rodata` bounds validation, and certifies
`dirtyYmmClearedBeforeRet` + `checkStraightLineAbiSfiFixedBases` purely from
raw bytes `cleanMerge32Elf`. -/
theorem canary_decode_func_from_elf_end_to_end :
    let insns :=
      match decodeFuncFromElf? canaryRelocCfg cleanMerge32Elf 3 0 20 with
      | some tr => tr.map (fun e => e.2.2)
      | none => []
    funcTextBytes? cleanMerge32Elf 3 0 20 = some canaryAvx2Text ∧
    insns.length = 5 ∧
    dirtyYmmClearedBeforeRet insns = true ∧
    checkStraightLineAbiSfiFixedBases [.rdi, .rsi] insns = true ∧
    decodeFuncFromElf? canaryRelocCfg cleanMerge32Elf 3 0 21 = none ∧
    decodeFuncFromElf? canaryRelocCfg cleanMerge32Elf 2 0 20 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative `decodeFuncFromElf?` canary: negative effective offset
(`rAddend = -100` -> `effOff = -96`) is rejected fail-closed. -/
theorem canary_decode_func_rejects_neg_off :
    decodeFuncFromElf? canaryRelocCfg
      (mkSynElf64WithText shfAlloc 64 0 stbLocal 0 0
        12 rX86_64_PC32 (Int.negSucc 99)) 3 0 20 = none := rfl

/-- Negative `decodeFuncFromElf?` canary: 32-byte OOB `.rodata` read
(`rAddend = 40` -> `[44, 76)` of 64B `.rodata`) is rejected fail-closed. -/
theorem canary_decode_func_rejects_oob32 :
    decodeFuncFromElf? canaryRelocCfg
      (mkSynElf64WithText shfAlloc 64 0 stbLocal 0 0
        12 rX86_64_PC32 (Int.ofNat 40)) 3 0 20 = none := rfl

/-- Negative `decodeFuncFromElf?` canary: `SHF_MERGE` cross-entry escape
(`shEntsize = 16`, `rAddend = 12` -> `effOff = 16`) is rejected fail-closed. -/
theorem canary_decode_func_rejects_merge_cross_entry :
    decodeFuncFromElf? canaryRelocCfg
      (mkSynElf64WithText (shfAlloc + shfMerge) 32 16 stbLocal 0 0
        12 rX86_64_PC32 (Int.ofNat 12)) 3 0 20 = none := rfl

/-- Negative `textSecIdx` validation controls: out-of-range section (`99`) and
non-executable sections (`SHT_NULL` at `0`, `.strtab` at `1`, `.rodata` at `2`)
are rejected fail-closed. -/
theorem canary_text_sec_oob_and_non_exec_rejected :
    extractFuncPcRelRelocs? cleanMerge32Elf 99 0 20 = none ∧
    resolvePc32RodataReloc cleanMerge32Elf 99 0 16 32 = none ∧
    funcTextBytes? cleanMerge32Elf 99 0 20 = none ∧
    extractFuncPcRelRelocs? cleanMerge32Elf 2 0 20 = none ∧
    resolvePc32RodataReloc cleanMerge32Elf 2 0 16 32 = none ∧
    funcTextBytes? cleanMerge32Elf 2 0 20 = none ∧
    extractFuncPcRelRelocs? cleanMerge32Elf 1 0 1 = none ∧
    extractFuncPcRelRelocs? cleanMerge32Elf 0 0 0 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative `textSecIdx` oversize function bounds (`funcSize = 21` and
`16 + 8 > 20`) are rejected fail-closed. -/
theorem canary_text_sec_oversize_rejected :
    extractFuncPcRelRelocs? cleanMerge32Elf 3 0 21 = none ∧
    funcTextBytes? cleanMerge32Elf 3 0 21 = none ∧
    extractFuncPcRelRelocs? cleanMerge32Elf 3 16 8 = none ∧
    funcTextBytes? cleanMerge32Elf 3 16 8 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Negative `SHT_NULL` (`sections[0]`) and `STN_UNDEF` (`r_sym = 0`)
rejections. -/
theorem canary_non_null_sec0_and_rsym_zero_rejected :
    let nonNullSec0Elf :=
      mkSynElf64Ex 1 1 64 64 0 shfAlloc 64 0 (shfAlloc + shfExecInstr)
        stbLocal 0 2 0 12 1 rX86_64_PC32 (Int.negSucc 3) false false false
    let rSymZeroElf :=
      mkSynElf64Ex 1 1 64 64 0 shfAlloc 64 0 (shfAlloc + shfExecInstr)
        stbLocal 0 2 0 12 0 rX86_64_PC32 (Int.negSucc 3) true false false
    (parseElf64Object? nonNullSec0Elf).isNone = true ∧
    resolvePc32RodataReloc rSymZeroElf 3 0 16 32 = none ∧
    extractFuncPcRelRelocs? rSymZeroElf 3 0 20 = none :=
  ⟨rfl, rfl, rfl⟩

/-- Negative `SHN_UNDEF` (`st_shndx = 0`) and `SHN_ABS` (`0xFFF1`)
rejections. -/
theorem canary_shn_undef_and_abs_rejected :
    let shnUndefElf :=
      mkSynElf64Ex 1 1 64 64 0 shfAlloc 64 0 (shfAlloc + shfExecInstr)
        stbLocal 0 0 0 12 1 rX86_64_PC32 (Int.negSucc 3) true false false
    let shnAbsElf :=
      mkSynElf64Ex 1 1 64 64 0 shfAlloc 64 0 (shfAlloc + shfExecInstr)
        stbLocal 0 0xFFF1 0 12 1 rX86_64_PC32 (Int.negSucc 3) true false false
    resolvePc32RodataReloc shnUndefElf 3 0 16 32 = none ∧
    extractFuncPcRelRelocs? shnUndefElf 3 0 20 = none ∧
    resolvePc32RodataReloc shnAbsElf 3 0 16 32 = none ∧
    extractFuncPcRelRelocs? shnAbsElf 3 0 20 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Negative `SHN_COMMON` (`0xFFF2`) and `SHN_XINDEX` (`0xFFFF`) rejections. -/
theorem canary_shn_common_and_xindex_rejected :
    let shnCommonElf :=
      mkSynElf64Ex 1 1 64 64 0 shfAlloc 64 0 (shfAlloc + shfExecInstr)
        stbLocal 0 0xFFF2 0 12 1 rX86_64_PC32 (Int.negSucc 3) true false false
    let shnXindexElf :=
      mkSynElf64Ex 1 1 64 64 0 shfAlloc 64 0 (shfAlloc + shfExecInstr)
        stbLocal 0 0xFFFF 0 12 1 rX86_64_PC32 (Int.negSucc 3) true false false
    resolvePc32RodataReloc shnCommonElf 3 0 16 32 = none ∧
    extractFuncPcRelRelocs? shnCommonElf 3 0 20 = none ∧
    resolvePc32RodataReloc shnXindexElf 3 0 16 32 = none ∧
    extractFuncPcRelRelocs? shnXindexElf 3 0 20 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Negative `.text` flag exclusions: `SHF_GROUP` and `SHF_COMPRESSED` on
`.text` are rejected fail-closed. -/
theorem canary_text_rejects_group_and_compressed :
    let textGroupElf :=
      mkSynElf64Ex 1 1 64 64 0 shfAlloc 64 0
        (shfAlloc + shfExecInstr + shfGroup)
        stbLocal 0 2 0 12 1 rX86_64_PC32 (Int.negSucc 3) true false false
    let textCompElf :=
      mkSynElf64Ex 1 1 64 64 0 shfAlloc 64 0
        (shfAlloc + shfExecInstr + shfCompressed)
        stbLocal 0 2 0 12 1 rX86_64_PC32 (Int.negSucc 3) true false false
    funcTextBytes? textGroupElf 3 0 20 = none ∧
    extractFuncPcRelRelocs? textGroupElf 3 0 20 = none ∧
    decodeFuncFromElf? canaryRelocCfg textGroupElf 3 0 20 = none ∧
    funcTextBytes? textCompElf 3 0 20 = none ∧
    decodeFuncFromElf? canaryRelocCfg textCompElf 3 0 20 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Negative `.rodata` flag exclusions: `SHF_COMPRESSED` and `SHF_TLS` are
rejected fail-closed. -/
theorem canary_rodata_rejects_compressed_and_tls :
    let roCompElf :=
      mkSynElf64 1 1 64 64 0 (shfAlloc + shfCompressed) 64 0 stbLocal 0 0
        12 rX86_64_PC32 (Int.negSucc 3) false
    let roTlsElf :=
      mkSynElf64 1 1 64 64 0 (shfAlloc + shfTls) 64 0 stbLocal 0 0
        12 rX86_64_PC32 (Int.negSucc 3) false
    resolvePc32RodataReloc roCompElf 3 0 16 32 = none ∧
    extractFuncPcRelRelocs? roCompElf 3 0 20 = none ∧
    resolvePc32RodataReloc roTlsElf 3 0 16 32 = none ∧
    extractFuncPcRelRelocs? roTlsElf 3 0 20 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Negative `.rodata` `SHF_STRINGS` rejection. -/
theorem canary_rodata_rejects_strings :
    let roStrElf :=
      mkSynElf64 1 1 64 64 0 (shfAlloc + shfMerge + shfStrings) 64 1 stbLocal
        0 0 12 rX86_64_PC32 (Int.negSucc 3) false
    resolvePc32RodataReloc roStrElf 3 0 16 32 = none ∧
    extractFuncPcRelRelocs? roStrElf 3 0 20 = none :=
  ⟨rfl, rfl⟩

/-- Negative raw-object ELF64 controls (split per-pair to bound kernel WHNF
memory): `SHF_MERGE` straddle and `STB_GLOBAL` symbol rejections. -/
theorem canary_pc32_rejects_merge_straddle_and_global :
    resolvePc32RodataReloc
      (mkSynElf64 1 1 64 64 0 (shfAlloc + shfMerge) 64 32 stbLocal 0 0
        12 rX86_64_PC32 (Int.ofNat 12) false) 3 0 16 32 = none ∧
    resolvePc32RodataReloc
      (mkSynElf64 1 1 64 64 0 shfAlloc 64 0 stbGlobal 1 0
        12 rX86_64_PC32 (Int.negSucc 3) false) 3 0 16 32 = none :=
  ⟨rfl, rfl⟩

/-- Negative raw-object ELF64 controls: `SHF_GROUP` and writable `.data`. -/
theorem canary_pc32_rejects_group_and_writable :
    resolvePc32RodataReloc
      (mkSynElf64 1 1 64 64 0 (shfAlloc + shfGroup) 64 0 stbLocal 0 0
        12 rX86_64_PC32 (Int.negSucc 3) false) 3 0 16 32 = none ∧
    resolvePc32RodataReloc
      (mkSynElf64 1 1 64 64 0 (shfWrite + shfAlloc) 64 0 stbLocal 0 0
        12 rX86_64_PC32 (Int.negSucc 3) false) 3 0 16 32 = none :=
  ⟨rfl, rfl⟩

/-- Negative raw-object ELF64 controls: OOB offset and `R_X86_64_IRELATIVE`. -/
theorem canary_pc32_rejects_oob_and_irelative :
    resolvePc32RodataReloc
      (mkSynElf64 1 1 64 64 0 shfAlloc 64 0 stbLocal 0 0
        12 rX86_64_PC32 (Int.ofNat 40) false) 3 0 16 32 = none ∧
    resolvePc32RodataReloc
      (mkSynElf64 1 1 64 64 0 shfAlloc 64 0 stbLocal 0 0
        12 rX86_64_IRelative (Int.ofNat 0) false) 3 0 16 32 = none :=
  ⟨rfl, rfl⟩

/-- Negative raw-object ELF64 controls: `STT_GNU_IFUNC` and `.init_array`. -/
theorem canary_pc32_rejects_ifunc_and_init_array :
    resolvePc32RodataReloc
      (mkSynElf64 1 1 64 64 0 shfAlloc 64 0 stbLocal sttGnuIfunc 0
        12 rX86_64_PC32 (Int.negSucc 3) false) 3 0 16 32 = none ∧
    resolvePc32RodataReloc
      (mkSynElf64 1 1 64 64 0 shfAlloc 64 0 stbLocal 0 0
        12 rX86_64_PC32 (Int.negSucc 3) true) 3 0 16 32 = none :=
  ⟨rfl, rfl⟩

/-- Negative raw-object ELF64 control: `R_X86_64_32S` in `.rela.text`. -/
theorem canary_extract_rejects_32s :
    extractFuncPcRelRelocs?
      (mkSynElf64 1 1 64 64 0 shfAlloc 64 0 stbLocal 0 0
        4 rX86_64_32S (Int.ofNat 0) false) 3 0 20 = none := rfl

/-- Synthetic raw ELF64 object containing all-zero `SHT_NULL` at index `0`, a
real executable `.text` section at index `3` (`SHT_PROGBITS`,
`SHF_ALLOC | SHF_EXECINSTR`, `shSize = 20`), and TWO `SHT_RELA` sections both
targeting `textSecIdx = 3` (`shInfo = 3`), each carrying a valid `R_X86_64_PC32`
entry. `objectHasNoForbiddenElfFeatures` and `funcTextBytes?` succeed
(confirming rejection is due strictly to duplicate RELA), while
`extractFuncPcRelRelocs?`, `resolvePc32RodataReloc`, and `decodeFuncFromElf?`
all fail closed. -/
@[expose] def dupRelaSameTextElf : List UInt8 :=
  let strtab : List UInt8 := [0]
  let symBytes : List UInt8 :=
    encZeroSym ++ encSym 0 stbLocal 0 2 0 16
  let rela1Bytes : List UInt8 := encRela 12 1 rX86_64_PC32 (Int.negSucc 3)
  let rela2Bytes : List UInt8 := encRela 4 1 rX86_64_PC32 (Int.negSucc 3)
  -- Offsets: hdr=0..63, strtab=64, text=65..84, sym=85..132,
  -- rela1=133..156, rela2=157..180, shOff=181 (7 shdrs = 448B -> total 629B).
  let hdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 0, 62, 0, 1, 0, 0, 0] ++
    (encZero8 ++ (encZero8 ++ (encU64 181 ++
    [0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 64, 0, 7, 0, 1, 0])))
  let shdrs : List UInt8 :=
    encNullShdr ++
    (encShdr 0 shtStrtab 0 64 1 0 0 0 ++
    (encShdr 0 shtProgbits shfAlloc 0 64 0 0 0 ++
    (encShdr 0 shtProgbits (shfAlloc + shfExecInstr) 65 20 0 0 0 ++
    (encShdr 0 shtSymtab 0 85 48 1 2 24 ++
    (encShdr 0 shtRela 0 133 24 4 3 24 ++
    encShdr 0 shtRela 0 157 24 4 3 24)))))
  hdr ++ (strtab ++ (canaryAvx2Text ++ (symBytes ++
    (rela1Bytes ++ (rela2Bytes ++ shdrs)))))

theorem canary_duplicate_rela_for_same_text_rejected :
    objectHasNoForbiddenElfFeatures dupRelaSameTextElf = true ∧
    funcTextBytes? dupRelaSameTextElf 3 0 20 = some canaryAvx2Text ∧
    extractFuncPcRelRelocs? dupRelaSameTextElf 3 0 20 = none ∧
    resolvePc32RodataReloc dupRelaSameTextElf 3 0 16 32 = none ∧
    decodeFuncFromElf? canaryRelocCfg dupRelaSameTextElf 3 0 20 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Synthetic raw ELF64 object containing a valid `.rela.text` (`shInfo = 3`)
PLUS a `.rela.rodata` section (`shInfo = 2`) carrying an `R_X86_64_64`
relocation at offset `0` overlapping the certified `.rodata` access. -/
@[expose] def relaTargetingRodataElf : List UInt8 :=
  let strtab : List UInt8 := [0]
  let symBytes : List UInt8 :=
    encZeroSym ++ encSym 0 stbLocal 0 2 0 32
  let relaTextBytes : List UInt8 := encRela 12 1 rX86_64_PC32 (Int.negSucc 3)
  let relaRodataBytes : List UInt8 := encRela 0 1 rX86_64_64 (Int.ofNat 0)
  -- Offsets: hdr=0..63, strtab=64, text=65..84, sym=85..132,
  -- relaText=133..156, relaRodata=157..180, shOff=181 (7 shdrs = 448B).
  let hdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 0, 62, 0, 1, 0, 0, 0] ++
    (encZero8 ++ (encZero8 ++ (encU64 181 ++
    [0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 64, 0, 7, 0, 1, 0])))
  let shdrs : List UInt8 :=
    encNullShdr ++
    (encShdr 0 shtStrtab 0 64 1 0 0 0 ++
    (encShdr 0 shtProgbits shfAlloc 0 64 0 0 0 ++
    (encShdr 0 shtProgbits (shfAlloc + shfExecInstr) 65 20 0 0 0 ++
    (encShdr 0 shtSymtab 0 85 48 1 2 24 ++
    (encShdr 0 shtRela 0 133 24 4 3 24 ++
    encShdr 0 shtRela 0 157 24 4 2 24)))))
  hdr ++ (strtab ++ (canaryAvx2Text ++ (symBytes ++
    (relaTextBytes ++ (relaRodataBytes ++ shdrs)))))

/-- Negative `.rela.rodata` canary: any `SHT_RELA` section targeting the
resolved `.rodata` section (`shInfo = sym.stShndx = 2`) is rejected by
`resolvePc32RodataReloc`, `extractFuncPcRelRelocs?`, and `decodeFuncFromElf?`.
-/
theorem canary_rela_targeting_rodata_rejected :
    objectHasNoForbiddenElfFeatures relaTargetingRodataElf = true ∧
    funcTextBytes? relaTargetingRodataElf 3 0 20 = some canaryAvx2Text ∧
    resolvePc32RodataReloc relaTargetingRodataElf 3 0 16 32 = none ∧
    extractFuncPcRelRelocs? relaTargetingRodataElf 3 0 20 = none ∧
    decodeFuncFromElf? canaryRelocCfg relaTargetingRodataElf 3 0 20 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Compact ELF64 builder with parameterized metadata flags on `.shstrtab`,
`SHT_SYMTAB`, distinct linked `.strtab`, and `SHT_RELA` (plus `relaLink`). -/
@[expose] def mkMetaFlagElf64 (shstrFlg symFlg strFlg relaFlg relaLink : Nat) :
    List UInt8 :=
  let strtab : List UInt8 := [0]
  let symBytes : List UInt8 :=
    encZeroSym ++ encSym 0 stbLocal 0 2 0 16
  let relaBytes : List UInt8 := encRela 12 1 rX86_64_PC32 (Int.negSucc 3)
  -- Offsets: hdr=0..63, shstr=64, str=65, sym=66..113, rela=114..137,
  -- shOff=138 (7 shdrs: 0:NULL, 1:.shstrtab, 2:.rodata, 3:.text, 4:.symtab,
  -- 5:.rela.text, 6:.strtab).
  let hdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 0, 62, 0, 1, 0, 0, 0] ++
    (encZero8 ++ (encZero8 ++ (encU64 138 ++
    [0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 64, 0, 7, 0, 1, 0])))
  let shdrs : List UInt8 :=
    encNullShdr ++
    (encShdr 0 shtStrtab shstrFlg 64 1 0 0 0 ++
    (encShdr 0 shtProgbits shfAlloc 0 64 0 0 0 ++
    (encShdr 0 shtProgbits (shfAlloc + shfExecInstr) 0 20 0 0 0 ++
    (encShdr 0 shtSymtab symFlg 66 48 6 2 24 ++
    (encShdr 0 shtRela relaFlg 114 24 relaLink 3 24 ++
    encShdr 0 shtStrtab strFlg 65 1 0 0 0)))))
  hdr ++ (strtab ++ (strtab ++ (symBytes ++ (relaBytes ++ shdrs))))

/-- Negative `SHF_COMPRESSED` metadata canaries: compressed `.shstrtab` and
compressed `SHT_SYMTAB` are rejected by `parseElf64Object?`. -/
theorem canary_compressed_shstrtab_and_symtab_rejected :
    (parseElf64Object? (mkMetaFlagElf64 0 0 0 0 4)).isSome = true ∧
    (parseElf64Object? (mkMetaFlagElf64 shfCompressed 0 0 0 4)).isNone = true ∧
    (parseElf64Object? (mkMetaFlagElf64 0 shfCompressed 0 0 4)).isNone = true :=
  ⟨rfl, rfl, rfl⟩

/-- Negative `SHF_COMPRESSED` metadata canaries: compressed linked `.strtab`
and compressed `SHT_RELA` are rejected by `parseElf64Object?`. -/
theorem canary_compressed_strtab_and_rela_rejected :
    (parseElf64Object? (mkMetaFlagElf64 0 0 shfCompressed 0 4)).isNone = true ∧
    (parseElf64Object? (mkMetaFlagElf64 0 0 0 shfCompressed 4)).isNone = true :=
  ⟨rfl, rfl⟩

/-- Proactive ELF metadata & relocation-link canaries: bad `SHT_RELA.shLink`,
COMDAT `SHF_GROUP` on `.rela.text`, `SHF_EXCLUDE` on `.rodata`/`.text`, and
overlapping sibling relocation on the same `PC32` slot are rejected. -/
theorem canary_rela_bad_shlink_and_group_rejected :
    let groupRelaElf := mkMetaFlagElf64 0 0 0 shfGroup 4
    (parseElf64Object? (mkMetaFlagElf64 0 0 0 0 0)).isNone = true ∧
    resolvePc32RodataReloc groupRelaElf 3 0 16 32 = none ∧
    extractFuncPcRelRelocs? groupRelaElf 3 0 20 = none :=
  ⟨rfl, rfl, rfl⟩

/-- Proactive `SHF_EXCLUDE` and overlapping sibling `PC32` relocation
rejections. -/
theorem canary_exclude_flag_and_overlap_pc32_rejected :
    let exRoElf :=
      mkSynElf64 1 1 64 64 0 (shfAlloc + shfExclude) 64 0 stbLocal 0 0
        12 rX86_64_PC32 (Int.negSucc 3) false
    let exTxtElf :=
      mkSynElf64Ex 1 1 64 64 0 shfAlloc 64 0
        (shfAlloc + shfExecInstr + shfExclude)
        stbLocal 0 2 0 12 1 rX86_64_PC32 (Int.negSucc 3) true false false
    let ovRelas : List UInt8 :=
      encRela 12 1 rX86_64_PC32 (Int.negSucc 3) ++
      encRela 13 1 rX86_64_PC32 (Int.negSucc 3)
    let ovHdr : List UInt8 :=
      [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       1, 0, 62, 0, 1, 0, 0, 0] ++
      (encZero8 ++ (encZero8 ++ (encU64 161 ++
      [0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 64, 0, 6, 0, 1, 0])))
    let ovShdrs : List UInt8 :=
      encNullShdr ++
      (encShdr 0 shtStrtab 0 64 1 0 0 0 ++
      (encShdr 0 shtProgbits shfAlloc 0 64 0 0 0 ++
      (encShdr 0 shtProgbits (shfAlloc + shfExecInstr) 0 20 0 0 0 ++
      (encShdr 0 shtSymtab 0 65 48 1 2 24 ++
      encShdr 0 shtRela 0 113 48 4 3 24))))
    let ovElf : List UInt8 :=
      ovHdr ++ ([0] ++ (encZeroSym ++ encSym 0 stbLocal 0 2 0 16 ++
        (ovRelas ++ ovShdrs)))
    resolvePc32RodataReloc exRoElf 3 0 16 32 = none ∧
    funcTextBytes? exTxtElf 3 0 20 = none ∧
    resolvePc32RodataReloc ovElf 3 0 16 32 = none :=
  ⟨rfl, rfl, rfl⟩

/-- Synthetic ELF64 object whose `.text` section `3` holds a base-less SIB
absolute load `48 8B 04 25 78 56 34 12; C3` (`mov rax, [0x12345678]; ret`). -/
@[expose] def baselessSibElf : List UInt8 :=
  let code : List UInt8 :=
    [0x48, 0x8B, 0x04, 0x25, 0x78, 0x56, 0x34, 0x12, 0xC3]
  -- Offsets: hdr=0..63, strtab=64, text=65..73, shOff=74 (4 shdrs).
  let hdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 0, 62, 0, 1, 0, 0, 0] ++
    (encZero8 ++ (encZero8 ++ (encU64 74 ++
    [0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 64, 0, 4, 0, 1, 0])))
  let shdrs : List UInt8 :=
    encNullShdr ++
    (encShdr 0 shtStrtab 0 64 1 0 0 0 ++
    (encShdr 0 shtProgbits shfAlloc 0 64 0 0 0 ++
    encShdr 0 shtProgbits (shfAlloc + shfExecInstr) 65 9 0 0 0))
  hdr ++ ([0] ++ (code ++ shdrs))

/-- `decodeFuncFromElf?` fails closed when `cfg.requireRelocForRip = false`
and rejects base-less SIB `[disp32]` under any `cfg`; SFI tiers also reject
base-less SIB loads directly. -/
theorem canary_decode_func_rejects_noreloc_cfg_and_baseless_sib :
    let rawInsns :=
      match decodeStream canaryNoRelocCfg []
          [0x48, 0x8B, 0x04, 0x25, 0x78, 0x56, 0x34, 0x12, 0xC3] with
      | some tr => tr.map (fun e => e.2.2)
      | none => []
    decodeFuncFromElf? canaryNoRelocCfg cleanMerge32Elf 3 0 20 = none ∧
    decodeFuncFromElf? canaryRelocCfg baselessSibElf 3 0 9 = none ∧
    decodeFuncFromElf? canaryNoRelocCfg baselessSibElf 3 0 9 = none ∧
    rawInsns.length = 2 ∧
    checkStraightLineAbiSfiArgStores rawInsns = false ∧
    checkStraightLineAbiSfiStoreBaseNamesOnly [.rdi, .rsi] rawInsns = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Proactive ELF64 `ET_REL` header checks: non-zero `e_flags` and non-zero
`e_phnum` are rejected by `parseElf64Header?`. -/
theorem canary_header_nonzero_eflags_and_phnum_rejected :
    let badFlagsHdr : List UInt8 :=
      [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       1, 0, 62, 0, 1, 0, 0, 0] ++
      (encZero8 ++ (encZero8 ++ (encU64 64 ++
      [1, 0, 0, 0, 64, 0, 0, 0, 0, 0, 64, 0, 2, 0, 1, 0]))) ++
      encNullShdr ++ encNullShdr
    let badPhnumHdr : List UInt8 :=
      [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       1, 0, 62, 0, 1, 0, 0, 0] ++
      (encZero8 ++ (encZero8 ++ (encU64 64 ++
      [0, 0, 0, 0, 64, 0, 0, 0, 1, 0, 64, 0, 2, 0, 1, 0]))) ++
      encNullShdr ++ encNullShdr
    (parseElf64Header? badFlagsHdr).isNone = true ∧
    (parseElf64Header? badPhnumHdr).isNone = true :=
  ⟨rfl, rfl⟩

/-- Compact ELF64 builder with 36-byte `.text` (`text36`) and two relocations
in `.rela.text` (`shInfo = 3`) for testing adjacent relaxable/TLS relocations
(`REX_GOTPCRELX`, `TLSGD`). -/
@[expose] def mkTwoRelaText36Elf (text36 : List UInt8)
    (r0Off r0Ty : Nat) (r0Add : Int)
    (r1Off r1Ty : Nat) (r1Add : Int) : List UInt8 :=
  let symBytes : List UInt8 :=
    encZeroSym ++ encSym 0 stbLocal 0 2 0 32
  let relaBytes : List UInt8 :=
    encRela r0Off 1 r0Ty r0Add ++ encRela r1Off 1 r1Ty r1Add
  -- Offsets: hdr=0..63, strtab=64, text36=65..100, sym=101..148,
  -- rela=149..196, shOff=197 (6 shdrs).
  let hdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 0, 62, 0, 1, 0, 0, 0] ++
    (encZero8 ++ (encZero8 ++ (encU64 197 ++
    [0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 64, 0, 6, 0, 1, 0])))
  let shdrs : List UInt8 :=
    encNullShdr ++
    (encShdr 0 shtStrtab 0 64 1 0 0 0 ++
    (encShdr 0 shtProgbits shfAlloc 0 64 0 0 0 ++
    (encShdr 0 shtProgbits (shfAlloc + shfExecInstr) 65 36 0 0 0 ++
    (encShdr 0 shtSymtab 0 101 48 1 2 24 ++
    encShdr 0 shtRela 0 149 48 4 3 24))))
  hdr ++ ([0] ++ (text36 ++ (symBytes ++ (relaBytes ++ shdrs))))

/-- Relaxable `R_X86_64_REX_GOTPCRELX` at function end (`rOffset = 20` for
`[0, 20)`) is never treated as disjoint and is rejected fail-closed. -/
theorem canary_relaxable_gotpcrelx_at_func_end_rejected :
    let text36 := canaryAvx2Text ++ (encZero8 ++ encZero8)
    let elf := mkTwoRelaText36Elf text36
      12 rX86_64_PC32 (Int.negSucc 3)
      20 rX86_64_REX_GOTPCRELX (Int.ofNat 0)
    relaDisjointFromFunc 0 20
      { rOffset := 20, rSymIdx := 1, rType := rX86_64_REX_GOTPCRELX,
        rAddend := Int.ofNat 0 } = false ∧
    extractFuncPcRelRelocs? elf 3 0 20 = none ∧
    resolvePc32RodataReloc elf 3 0 16 32 = none ∧
    decodeFuncFromElf? canaryRelocCfg elf 3 0 20 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Relaxable `R_X86_64_TLSGD` before function start (`rOffset = 8` for
`[16, 36)`) is never treated as disjoint and is rejected fail-closed. -/
theorem canary_tlsgd_before_func_start_rejected :
    let text36 := (encZero8 ++ encZero8) ++ canaryAvx2Text
    let elf := mkTwoRelaText36Elf text36
      28 rX86_64_PC32 (Int.negSucc 3)
      8 rX86_64_TLSGD (Int.ofNat 0)
    relaDisjointFromFunc 16 20
      { rOffset := 8, rSymIdx := 1, rType := rX86_64_TLSGD,
        rAddend := Int.ofNat 0 } = false ∧
    extractFuncPcRelRelocs? elf 3 16 20 = none ∧
    resolvePc32RodataReloc elf 3 0 32 32 = none ∧
    decodeFuncFromElf? canaryRelocCfg elf 3 16 20 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Sibling relaxable relocations (`REX_GOTPCRELX` at `targetOff + 4` and
`TLSGD` at `targetOff - 8`) fail closed in both `otherRelaOverlapsPc32` and
`resolvePc32RodataReloc`. -/
theorem canary_sibling_relaxable_overlaps_pc32_rejected :
    let pc32R : Elf64Rela :=
      { rOffset := 12, rSymIdx := 1, rType := rX86_64_PC32,
        rAddend := Int.negSucc 3 }
    let gotR : Elf64Rela :=
      { rOffset := 16, rSymIdx := 1, rType := rX86_64_REX_GOTPCRELX,
        rAddend := Int.ofNat 0 }
    let tlsR : Elf64Rela :=
      { rOffset := 4, rSymIdx := 1, rType := rX86_64_TLSGD,
        rAddend := Int.ofNat 0 }
    let text36 := canaryAvx2Text ++ (encZero8 ++ encZero8)
    let elf := mkTwoRelaText36Elf text36
      12 rX86_64_PC32 (Int.negSucc 3)
      16 rX86_64_REX_GOTPCRELX (Int.ofNat 0)
    otherRelaOverlapsPc32 [pc32R, gotR] 0 12 = true ∧
    otherRelaOverlapsPc32 [pc32R, tlsR] 0 12 = true ∧
    resolvePc32RodataReloc elf 3 0 16 32 = none :=
  ⟨rfl, rfl, rfl⟩

/-- Multi-function ELF64 object whose target section `3` (`.text.target`,
`shSize = 20`) has only an `R_X86_64_PC32` relocation in section `5`, while
sibling section `6` (`.text.other`, `shSize = 20`, section type `otherTy`)
carries the caller-supplied encoded relocations `relaOther` in section `7`. -/
@[expose] def multiFuncSiblingElfWithType (otherTy : Nat)
    (relaOther : List UInt8) : List UInt8 :=
  let symBytes : List UInt8 :=
    encZeroSym ++ encSym 0 stbLocal 0 2 0 32
  let relaTarget : List UInt8 := encRela 12 1 rX86_64_PC32 (Int.negSucc 3)
  -- Offsets: hdr=0..63, strtab=64, textTarget=65..84, sym=85..132,
  -- relaTarget=133..156, relaOther=157.., shOff=157+len (8 shdrs).
  let hdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 0, 62, 0, 1, 0, 0, 0] ++
    (encZero8 ++ (encZero8 ++ (encU64 (157 + relaOther.length) ++
    [0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 64, 0, 8, 0, 1, 0])))
  let shdrs : List UInt8 :=
    encNullShdr ++
    (encShdr 0 shtStrtab 0 64 1 0 0 0 ++
    (encShdr 0 shtProgbits shfAlloc 0 64 0 0 0 ++
    (encShdr 0 shtProgbits (shfAlloc + shfExecInstr) 65 20 0 0 0 ++
    (encShdr 0 shtSymtab 0 85 48 1 2 24 ++
    (encShdr 0 shtRela 0 133 24 4 3 24 ++
    (encShdr 0 otherTy (shfAlloc + shfExecInstr) 65 20 0 0 0 ++
    encShdr 0 shtRela 0 157 relaOther.length 4 6 24))))))
  hdr ++ ([0] ++ (canaryAvx2Text ++ (symBytes ++
    (relaTarget ++ (relaOther ++ shdrs)))))

/-- `multiFuncSiblingElfWithType` with an executable `SHT_PROGBITS` sibling
section `6`. -/
@[expose] def multiFuncSiblingElfWith (relaOther : List UInt8) :
    List UInt8 :=
  multiFuncSiblingElfWithType shtProgbits relaOther

/-- Section types outside `sectionTypeIsKnown` are rejected fail-closed by
`parseElf64Object?`: compact relocation tables (`SHT_CREL`), `SHT_REL`,
`SHT_RELR`, `SHT_DYNSYM`, and an unlisted vendor type (`0x6FFFFF00`), while
the same object with an `SHT_PROGBITS` sibling is accepted. -/
theorem canary_unknown_section_types_rejected :
    objectHasNoForbiddenElfFeatures
      (multiFuncSiblingElfWithType shtProgbits
        (encRela 1 1 rX86_64_PLT32 (Int.negSucc 3))) = true ∧
    parseElf64Object?
      (multiFuncSiblingElfWithType shtCrel
        (encRela 1 1 rX86_64_PLT32 (Int.negSucc 3))) = none ∧
    funcTextBytes?
      (multiFuncSiblingElfWithType shtCrel
        (encRela 1 1 rX86_64_PLT32 (Int.negSucc 3))) 3 0 20 = none ∧
    decodeFuncFromElf? canaryRelocCfg
      (multiFuncSiblingElfWithType shtCrel
        (encRela 1 1 rX86_64_PLT32 (Int.negSucc 3))) 3 0 20 = none ∧
    parseElf64Object?
      (multiFuncSiblingElfWithType shtRel
        (encRela 1 1 rX86_64_PLT32 (Int.negSucc 3))) = none ∧
    parseElf64Object?
      (multiFuncSiblingElfWithType shtRelr
        (encRela 1 1 rX86_64_PLT32 (Int.negSucc 3))) = none ∧
    parseElf64Object?
      (multiFuncSiblingElfWithType shtDynsym
        (encRela 1 1 rX86_64_PLT32 (Int.negSucc 3))) = none ∧
    parseElf64Object?
      (multiFuncSiblingElfWithType 0x6FFFFF00
        (encRela 1 1 rX86_64_PLT32 (Int.negSucc 3))) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ELF64 object shaped like ordinary rustc/LLVM output with unwind tables:
target `.text` (`sec 3`, `PC32` into `.rodata` via `sec 5`), `.eh_frame`
(`sec 6`, `SHT_X86_64_UNWIND`) with `.rela.eh_frame` (`sec 7`, a `PC32`
against the `.text` section symbol), `.llvm_addrsig` (`sec 8`,
`SHT_LLVM_ADDRSIG`, `SHF_EXCLUDE`), a note (`sec 9`, `SHT_NOTE`), and a
COMDAT group (`sec 10`, `SHT_GROUP`, no members). -/
@[expose] def benignSectionTypesElf : List UInt8 :=
  let symBytes : List UInt8 :=
    encZeroSym ++ (encSym 0 stbLocal 0 2 0 32 ++
      encSym 0 stbLocal sttSection 3 0 0)
  let relaTarget : List UInt8 := encRela 12 1 rX86_64_PC32 (Int.negSucc 3)
  let ehFrame : List UInt8 := encZero8 ++ (encZero8 ++ [0, 0, 0, 0])
  let relaEh : List UInt8 := encRela 8 2 rX86_64_PC32 (Int.ofNat 0)
  let note : List UInt8 := encZero8 ++ encZero8
  let group : List UInt8 := [1, 0, 0, 0]
  -- Offsets: hdr=0..63, strtab=64, textTarget=65..84, sym=85..156,
  -- relaTarget=157..180, ehFrame=181..200, relaEh=201..224,
  -- addrsig=225, note=226..241, group=242..245, shOff=246 (11 shdrs).
  let hdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 0, 62, 0, 1, 0, 0, 0] ++
    (encZero8 ++ (encZero8 ++ (encU64 246 ++
    [0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 64, 0, 11, 0, 1, 0])))
  let shdrs : List UInt8 :=
    encNullShdr ++
    (encShdr 0 shtStrtab 0 64 1 0 0 0 ++
    (encShdr 0 shtProgbits shfAlloc 0 64 0 0 0 ++
    (encShdr 0 shtProgbits (shfAlloc + shfExecInstr) 65 20 0 0 0 ++
    (encShdr 0 shtSymtab 0 85 72 1 3 24 ++
    (encShdr 0 shtRela 0 157 24 4 3 24 ++
    (encShdr 0 shtX8664Unwind shfAlloc 181 20 0 0 0 ++
    (encShdr 0 shtRela 0 201 24 4 6 24 ++
    (encShdr 0 shtLlvmAddrsig shfExclude 225 1 4 0 0 ++
    (encShdr 0 shtNote 0 226 16 0 0 0 ++
    encShdr 0 shtGroup 0 242 4 4 1 4)))))))))
  hdr ++ ([0] ++ (canaryAvx2Text ++ (symBytes ++ (relaTarget ++
    (ehFrame ++ (relaEh ++ ([1] ++ (note ++ (group ++ shdrs)))))))))

/-- Benign non-relocation section types that ordinary rustc/LLVM objects carry
(`SHT_X86_64_UNWIND` with its `SHT_RELA`, `SHT_LLVM_ADDRSIG`, `SHT_NOTE`,
`SHT_GROUP`) do not block the target function. -/
theorem canary_benign_section_types_accepted :
    objectHasNoForbiddenElfFeatures benignSectionTypesElf = true ∧
    funcTextBytes? benignSectionTypesElf 3 0 20 = some canaryAvx2Text ∧
    resolvePc32RodataReloc benignSectionTypesElf 3 0 16 32 =
      some { secIdx := 2, byteOff := 0, accessBytes := 32 } ∧
    extractFuncPcRelRelocs? benignSectionTypesElf 3 0 20 =
      some [ { offset := 12, secIdx := 2, target := Int.negSucc 3 } ] ∧
    (decodeFuncFromElf? canaryRelocCfg benignSectionTypesElf
      3 0 20).isSome = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Sibling `.text.other` carrying an ordinary `R_X86_64_PLT32` at offset `1`
(`call` at function start, `[1, 5)`), `R_X86_64_64` at offset `6`
(`[6, 14)`), and a tail-call `R_X86_64_PLT32` at `shSize - 4 = 16`
(`[16, 20)`). -/
@[expose] def multiFuncSiblingExecRelaElf : List UInt8 :=
  multiFuncSiblingElfWith
    (encRela 1 1 rX86_64_PLT32 (Int.negSucc 3) ++
     (encRela 6 1 rX86_64_64 (Int.ofNat 0) ++
      encRela 16 1 rX86_64_PLT32 (Int.negSucc 3)))

/-- Scoped executable-section relocation allowlist: sibling `.text.other`
(`sec 6`) carrying in-bounds non-relaxable `PLT32` (at offset `1` and at
`shSize - 4`) and `R_X86_64_64` does NOT block target `.text.target`
(`sec 3`), while targeting `sec 6` itself is still rejected fail-closed. -/
theorem canary_sibling_text_plt32_accepted :
    objectHasNoForbiddenElfFeatures multiFuncSiblingExecRelaElf = true ∧
    funcTextBytes? multiFuncSiblingExecRelaElf 3 0 20 = some canaryAvx2Text ∧
    resolvePc32RodataReloc multiFuncSiblingExecRelaElf 3 0 16 32 =
      some { secIdx := 2, byteOff := 0, accessBytes := 32 } ∧
    extractFuncPcRelRelocs? multiFuncSiblingExecRelaElf 3 0 20 =
      some [ { offset := 12, secIdx := 2, target := Int.negSucc 3 } ] ∧
    (decodeFuncFromElf? canaryRelocCfg multiFuncSiblingExecRelaElf
      3 0 20).isSome = true ∧
    funcTextBytes? multiFuncSiblingExecRelaElf 6 0 20 = none ∧
    extractFuncPcRelRelocs? multiFuncSiblingExecRelaElf 6 0 20 = none ∧
    decodeFuncFromElf? canaryRelocCfg multiFuncSiblingExecRelaElf 6 0 20 =
      none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Relaxable and TLS relocations in a sibling executable section are
rejected even mid-section (offset `8` of a 20-byte section), because their
linker rewrite footprint is not fixed per type. -/
theorem canary_sibling_relaxable_and_tls_rejected :
    objectHasNoForbiddenElfFeatures
      (multiFuncSiblingElfWith
        (encRela 8 1 rX86_64_GOTPCRELX (Int.negSucc 3))) = false ∧
    objectHasNoForbiddenElfFeatures
      (multiFuncSiblingElfWith
        (encRela 8 1 rX86_64_REX_GOTPCRELX (Int.negSucc 3))) = false ∧
    objectHasNoForbiddenElfFeatures
      (multiFuncSiblingElfWith
        (encRela 8 1 rX86_64_GOTTPOFF (Int.negSucc 3))) = false ∧
    objectHasNoForbiddenElfFeatures
      (multiFuncSiblingElfWith
        (encRela 8 1 rX86_64_TLSGD (Int.negSucc 3))) = false ∧
    objectHasNoForbiddenElfFeatures
      (multiFuncSiblingElfWith
        (encRela 8 1 rX86_64_TLSLD (Int.negSucc 3))) = false ∧
    funcTextBytes?
      (multiFuncSiblingElfWith
        (encRela 8 1 rX86_64_REX_GOTPCRELX (Int.negSucc 3))) 3 0 20 =
      none ∧
    funcTextBytes?
      (multiFuncSiblingElfWith
        (encRela 8 1 rX86_64_TLSLD (Int.negSucc 3))) 3 0 20 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Sibling `.text.other` (`shSize = 20`) carrying `R_X86_64_TLSGD` at
`rOffset = shSize - 4 = 16`, whose linker rewrite could overflow
`.text.other` and overwrite an adjacent certified section. -/
@[expose] def multiFuncSiblingTlsgdOobElf : List UInt8 :=
  multiFuncSiblingElfWith (encRela 16 1 rX86_64_TLSGD (Int.negSucc 3))

/-- Fail-closed sibling relocation bounds: a sibling `.text.other` carrying
`R_X86_64_TLSGD` at `shSize - 4`, or a relocation of an unlisted type (here
`R_X86_64_32S`), is rejected object-wide and across all target entry points,
and `execRelaFootprintInOwnSec` enforces exact boundaries for the admitted
non-relaxable types while rejecting every relaxable, TLS, or unlisted type
at any offset. -/
theorem canary_sibling_text_tlsgd_near_end_rejected :
    objectHasNoForbiddenElfFeatures multiFuncSiblingTlsgdOobElf = false ∧
    funcTextBytes? multiFuncSiblingTlsgdOobElf 3 0 20 = none ∧
    resolvePc32RodataReloc multiFuncSiblingTlsgdOobElf 3 0 16 32 = none ∧
    extractFuncPcRelRelocs? multiFuncSiblingTlsgdOobElf 3 0 20 = none ∧
    decodeFuncFromElf? canaryRelocCfg multiFuncSiblingTlsgdOobElf 3 0 20 =
      none ∧
    objectHasNoForbiddenElfFeatures
      (multiFuncSiblingElfWith
        (encRela 4 1 rX86_64_32S (Int.negSucc 3))) = false ∧
    funcTextBytes?
      (multiFuncSiblingElfWith
        (encRela 4 1 rX86_64_32S (Int.negSucc 3))) 3 0 20 = none ∧
    execRelaFootprintInOwnSec 20
      { rOffset := 16, rSymIdx := 1, rType := rX86_64_PC32, rAddend := 0 } =
      true ∧
    execRelaFootprintInOwnSec 20
      { rOffset := 17, rSymIdx := 1, rType := rX86_64_PC32, rAddend := 0 } =
      false ∧
    execRelaFootprintInOwnSec 20
      { rOffset := 0, rSymIdx := 1, rType := rX86_64_PLT32, rAddend := 0 } =
      true ∧
    execRelaFootprintInOwnSec 20
      { rOffset := 17, rSymIdx := 1, rType := rX86_64_PLT32, rAddend := 0 } =
      false ∧
    execRelaFootprintInOwnSec 20
      { rOffset := 12, rSymIdx := 1, rType := rX86_64_64, rAddend := 0 } =
      true ∧
    execRelaFootprintInOwnSec 20
      { rOffset := 13, rSymIdx := 1, rType := rX86_64_64, rAddend := 0 } =
      false ∧
    execRelaFootprintInOwnSec 20
      { rOffset := 8, rSymIdx := 1, rType := rX86_64_GOTPCRELX,
        rAddend := 0 } = false ∧
    execRelaFootprintInOwnSec 20
      { rOffset := 8, rSymIdx := 1, rType := rX86_64_REX_GOTPCRELX,
        rAddend := 0 } = false ∧
    execRelaFootprintInOwnSec 20
      { rOffset := 8, rSymIdx := 1, rType := rX86_64_GOTTPOFF,
        rAddend := 0 } = false ∧
    execRelaFootprintInOwnSec 20
      { rOffset := 8, rSymIdx := 1, rType := rX86_64_TLSGD, rAddend := 0 } =
      false ∧
    execRelaFootprintInOwnSec 20
      { rOffset := 8, rSymIdx := 1, rType := rX86_64_TLSLD, rAddend := 0 } =
      false ∧
    execRelaFootprintInOwnSec 20
      { rOffset := 4, rSymIdx := 1, rType := rX86_64_32S, rAddend := 0 } =
      false ∧
    execRelaFootprintInOwnSec 20
      { rOffset := 4, rSymIdx := 1, rType := 0, rAddend := 0 } = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Witness exercising `funcTextBytes?_spec` on `cleanMerge32Elf`. -/
theorem canary_funcTextBytes_spec_witness :
    objectHasNoForbiddenElfFeatures cleanMerge32Elf = true ∧
    ∃ obj textSec,
      parseElf64Object? cleanMerge32Elf = some obj ∧
      allExecRelaTypesAllowed obj 3 = true ∧
      listGet? obj.sections 3 = some textSec ∧
      sectionIsExecText textSec = true ∧
      0 + 20 ≤ textSec.shSize ∧
      textSec.shOffset + 0 + 20 ≤ cleanMerge32Elf.length ∧
      canaryAvx2Text = (cleanMerge32Elf.drop (textSec.shOffset + 0)).take 20 ∧
      canaryAvx2Text.length = 20 :=
  funcTextBytes?_spec cleanMerge32Elf 3 0 20 canaryAvx2Text rfl

/-- Synthetic ELF64 object carrying `64 C5 FD FE 05 00 00 00 00; C5 F8 77; C3`
(`fs vpaddd ymm0, ymm0, [rip+0]; vzeroupper; ret`, 13 bytes) with matching
`R_X86_64_PC32` at offset `5`. -/
@[expose] def fsRipRelElf : List UInt8 :=
  let code : List UInt8 :=
    [0x64, 0xC5, 0xFD, 0xFE, 0x05, 0x00, 0x00, 0x00, 0x00,
     0xC5, 0xF8, 0x77, 0xC3]
  let symBytes : List UInt8 :=
    encZeroSym ++ encSym 0 stbLocal 0 2 0 32
  let relaBytes : List UInt8 := encRela 5 1 rX86_64_PC32 (Int.negSucc 3)
  -- Offsets: hdr=0..63, strtab=64, code=65..77, sym=78..125,
  -- rela=126..149, shOff=150 (6 shdrs).
  let hdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 0, 62, 0, 1, 0, 0, 0] ++
    (encZero8 ++ (encZero8 ++ (encU64 150 ++
    [0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 64, 0, 6, 0, 1, 0])))
  let shdrs : List UInt8 :=
    encNullShdr ++
    (encShdr 0 shtStrtab 0 64 1 0 0 0 ++
    (encShdr 0 shtProgbits shfAlloc 0 64 0 0 0 ++
    (encShdr 0 shtProgbits (shfAlloc + shfExecInstr) 65 13 0 0 0 ++
    (encShdr 0 shtSymtab 0 78 48 1 2 24 ++
    encShdr 0 shtRela 0 126 24 4 3 24))))
  hdr ++ ([0] ++ (code ++ (symBytes ++ (relaBytes ++ shdrs))))

/-- Active `FS:`/`GS:` segment overrides on RIP-relative operands
(`64 C5 FD FE 05 ...`, `65 C5 FD FE 05 ...`) are rejected in relocatable
`resolveMemAddr`, `traceEntryRipRelocOk`, and `decodeFuncFromElf?`. -/
theorem canary_fs_gs_rip_rel_rejected :
    let fsBytes : List UInt8 :=
      [0x64, 0xC5, 0xFD, 0xFE, 0x05, 0x00, 0x00, 0x00, 0x00]
    let gsBytes : List UInt8 :=
      [0x65, 0xC5, 0xFD, 0xFE, 0x05, 0x00, 0x00, 0x00, 0x00]
    let rels : List PcRelReloc :=
      [ { offset := 5, secIdx := 2, target := Int.negSucc 3 } ]
    let fsInsn : DecodedInsn :=
      .vbin .paddd true 0 0
        (.mem (.ripRel (some .fs) false (some 2) (some 5) (Int.ofNat 0)))
    decodeOne canaryRelocCfg rels 0 fsBytes = none ∧
    decodeOne canaryRelocCfg rels 0 gsBytes = none ∧
    decodeOne canaryNoRelocCfg rels 0 fsBytes = some (fsInsn, 9) ∧
    traceEntryRipRelocOk fsRipRelElf
      [ { rOffset := 5, rSymIdx := 1, rType := rX86_64_PC32,
          rAddend := Int.negSucc 3 } ] 3 0 (0, 9, fsInsn) = false ∧
    (funcTextBytes? fsRipRelElf 3 0 13).isSome = true ∧
    decodeFuncFromElf? canaryRelocCfg fsRipRelElf 3 0 13 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `SHF_MERGE` `.rodata.cst16` (`shEntsize = 16`, 32 bytes) positive
same-entry control. -/
theorem canary_merge_same_entry_positive :
    resolvePc32RodataReloc cleanMerge16SameEntryElf 3 0 16 16 =
      some { secIdx := 2, byteOff := 0, accessBytes := 16 } := rfl

/-- `SHF_MERGE` `.rodata.cst16` cross-entry `.LCPI0_0 + 16` and `STT_SECTION`
into `SHF_MERGE` rejections. -/
theorem canary_merge_cross_entry_and_sec_sym_rejected :
    let crossEntryElf :=
      mkSynElf64 1 1 64 64 0 (shfAlloc + shfMerge) 32 16 stbLocal 0 0
        12 rX86_64_PC32 (Int.ofNat 12) false
    let mergeSecSymElf :=
      mkSynElf64 1 1 64 64 0 (shfAlloc + shfMerge) 32 16 stbLocal sttSection 0
        12 rX86_64_PC32 (Int.negSucc 3) false
    resolvePc32RodataReloc crossEntryElf 3 0 16 16 = none ∧
    resolvePc32RodataReloc mergeSecSymElf 3 0 16 16 = none ∧
    extractFuncPcRelRelocs? mergeSecSymElf 3 0 20 = none :=
  ⟨rfl, rfl, rfl⟩

/-- `.shstrtab` string parsing and forbidden `.ctors`/`.dtors`/`.init`/`.fini`
section rejections. -/
theorem canary_shstrtab_and_forbidden_sections :
    let baseSec : Elf64SectionHdr :=
      { name := ".rodata", shType := shtProgbits, shFlags := shfAlloc,
        shOffset := 0, shSize := 16, shLink := 0, shInfo := 0, shEntsize := 0 }
    readNullTermString? [0, 46, 99, 116, 111, 114, 115, 0] 1 =
      some ".ctors" ∧
    sectionIsForbidden { baseSec with name := ".ctors.100" } = true ∧
    sectionIsForbidden { baseSec with name := ".dtors" } = true ∧
    sectionIsForbidden { baseSec with name := ".init" } = true ∧
    sectionIsForbidden { baseSec with name := ".fini.startup" } = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 6. Backward `DeadFlagCollapse`, `call`/`syscall` Clobber, &
Non-Trivial `TraceStepReadsAgree` Canaries -/

/-- `0F BC C0; C1 E1 00; 13 D6` (`bsf eax, eax; shl ecx, 0; adc edx, esi`):
`shl ecx, 0` preserves all flags, so undefined `CF` from `bsf` reaches `adc`
and MUST be rejected (`none`). -/
theorem canary_p0a_bsf_shl0_adc_rejected :
    let insns := decodeOnlyInsns
      [0x0F, 0xBC, 0xC0, 0xC1, 0xE1, 0x00, 0x13, 0xD6]
    insns.length = 3 ∧
    listGet? insns 0 = some (.bsf .s32 .rax (.reg .rax)) ∧
    backwardLiveFlags FlagMask.dead insns = none :=
  ⟨rfl, rfl, rfl⟩

/-- `66 C1 E0 11; 48 13 C3` (`shl ax, 17; adc rbx, rax`): 16-bit shift with
masked count `17 ≥ 16` leaves `CF` undefined, so `adc` MUST be rejected
(`none`). -/
theorem canary_p0b_shl16_cnt17_adc_rejected :
    let insns := decodeOnlyInsns [0x66, 0xC1, 0xE0, 0x11, 0x48, 0x13, 0xC3]
    insns.length = 2 ∧
    listGet? insns 0 = some (.shiftRmImm .s16 .shl (.reg .rax) 17) ∧
    backwardLiveFlags FlagMask.dead insns = none :=
  ⟨rfl, rfl, rfl⟩

/-- `add eax, ecx; call +0; adc eax, edx` (`03 C1; E8 00 00 00 00; 13 C2`)
and `add; syscall; adc` are rejected fail-closed because `call`/`syscall` leave
all 6 status flags undefined (wildcard-free `insnFlagEffect`). -/
theorem canary_call_and_syscall_flag_clobber_rejected :
    let callInsns := decodeOnlyInsns
      [0x03, 0xC1, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x13, 0xC2]
    callInsns.length = 3 ∧
    listGet? callInsns 1 = some (.callRel 0) ∧
    backwardLiveFlags FlagMask.dead callInsns = none ∧
    backwardLiveFlags FlagMask.dead
      [ .aluRegRm .s32 .add .rax (.reg .rcx),
        .syscall,
        .aluRegRm .s32 .adc .rax (.reg .rdx) ] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `syscall`, `sysenter`, `int n`, `int3`, and `ud2` observe all six status
flags (`reads := FlagMask.all`), so undefined flags from `bsf` flowing into any
of them are rejected by `backwardLiveFlags`, whereas fully defined flags from
`add` before `syscall` pass. -/
theorem canary_trap_and_syscall_flag_reads_rejected :
    backwardLiveFlags FlagMask.dead
      [ .bsf .s32 .rax (.reg .rax), .syscall ] = none ∧
    backwardLiveFlags FlagMask.dead
      [ .bsf .s32 .rax (.reg .rax), .sysenter ] = none ∧
    backwardLiveFlags FlagMask.dead
      [ .bsf .s32 .rax (.reg .rax), .intImm 0x80 ] = none ∧
    backwardLiveFlags FlagMask.dead
      [ .bsf .s32 .rax (.reg .rax), .int3 ] = none ∧
    backwardLiveFlags FlagMask.dead
      [ .bsf .s32 .rax (.reg .rax), .ud2 ] = none ∧
    backwardLiveFlags FlagMask.dead
      [ .aluRegRm .s32 .add .rax (.reg .rcx), .syscall ] =
      some FlagMask.dead :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `shl eax, 1` defines `OF` while `shl eax, 2` leaves `OF` undefined;
`tzcnt` defines `CF` (feeding `adc`), whereas `bsf` leaves `CF` undefined. -/
theorem canary_shift1_of_and_tzcnt_cf :
    backwardLiveFlags ⟨false, false, false, false, false, true⟩
      [ .shiftRmImm .s32 .shl (.reg .rax) 1 ] = some FlagMask.dead ∧
    backwardLiveFlags ⟨false, false, false, false, false, true⟩
      [ .shiftRmImm .s32 .shl (.reg .rax) 2 ] = none ∧
    backwardLiveFlags FlagMask.dead
      [ .tzcnt .s32 .rax (.reg .rcx),
        .aluRegRm .s32 .adc .rdx (.reg .rsi) ] = some FlagMask.dead ∧
    backwardLiveFlags FlagMask.dead
      [ .bsf .s32 .rax (.reg .rcx),
        .aluRegRm .s32 .adc .rdx (.reg .rsi) ] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Non-trivial `TraceStepReadsAgree` witness: in `xor eax, eax`,
`add eax, ecx`, `adc eax, edx`, `ret`, the `adc` step genuinely reads `CF`
(`detFn` depends on `fl.cf`), and `backwardLiveFlags_volatileRet_reads_agree`
certifies that `adc` observes identical `CF` across arbitrary demonic
`UndefFlags` choices despite volatile `FlagMask.dead` exit. -/
@[expose] def canaryFlagReadTrace (nd0 nd1 nd2 : UndefFlags) :
    List FlagStep :=
  [ { ins := .aluRmReg .s32 false .xor (.reg .rax) .rax
      detFn := fun _ => FlagMask.dead
      nd := nd0
      respectsReads := fun _ _ _ => rfl },
    { ins := .aluRegRm .s32 .add .rax (.reg .rcx)
      detFn := fun _ => ⟨true, false, false, false, false, false⟩
      nd := nd1
      respectsReads := fun _ _ _ => rfl },
    { ins := .aluRegRm .s32 .adc .rax (.reg .rdx)
      detFn := fun fl => ⟨fl.cf, false, false, false, false, false⟩
      nd := nd2
      respectsReads := fun a b h => by
        dsimp only [FlagsAgreeOn, insnFlagEffect, aluFlagEffect] at h
        have hcf : a.cf = b.cf := h.1 rfl
        rw [hcf] },
    { ins := .ret
      detFn := fun _ => FlagMask.dead
      nd := FlagMask.dead
      respectsReads := fun _ _ _ => rfl } ]

theorem canary_volatile_ret_reads_agree_nontrivial
    (nd0 nd1 nd2 f1 f2 : RFlags) :
    TraceStepReadsAgree f1 f2 (canaryFlagReadTrace nd0 nd1 nd2) :=
  backwardLiveFlags_volatileRet_reads_agree
    (canaryFlagReadTrace nd0 nd1 nd2) FlagMask.dead f1 f2 rfl
    (flagsAgreeOn_dead f1 f2)

@[expose] def demonicFlagStream : List DecodedInsn :=
  [ .aluRmReg .s32 false .xor (.reg .rax) .rax,
    .shiftRmImm .s64 .shl (.reg .rcx) 3,
    .imulRegRm .s64 .rax (.reg .rcx),
    .bsf .s64 .rdx (.reg .rax),
    .ret ]

theorem canary_dead_flag_collapse_positive_and_af_reject :
    backwardLiveFlags FlagMask.dead demonicFlagStream = some FlagMask.dead ∧
    backwardLiveFlags ⟨false, false, true, false, false, false⟩
      [ .aluRmReg .s32 false .xor (.reg .rax) .rax ] = none :=
  ⟨rfl, rfl⟩

/-! ## 7. `ET_EXEC`/`ET_DYN` `PT_LOAD`, Zero-Syscall & DOITM Canaries -/

/-- Pad with `n` zero bytes using `@Nat.rec` (`0` `._unsafe_rec`). -/
@[expose] def repZeroBytes (n : Nat) : List UInt8 :=
  @Nat.rec (fun _ => List UInt8) [] (fun _ ih => (0 : UInt8) :: ih) n

/-- Encode a 56-byte `Elf64_Phdr` entry with right-associated `++`. -/
@[expose] def encPhdr (pTy pFlg pOff pVa pPa pFsz pMsz pAln : Nat) :
    List UInt8 :=
  encU32 pTy ++ (encU32 pFlg ++ (encU64 pOff ++ (encU64 pVa ++
  (encU64 pPa ++ (encU64 pFsz ++ (encU64 pMsz ++ encU64 pAln))))))

/-- Compact synthetic ELF64 `ET_EXEC`/`ET_DYN` image builder (`EM_X86_64`) with
3 `PT_LOAD` segments (`RO` at `0x160`, `RX` at `0x168`, `RW` at
`0x168 + code.length - rwOverlap`), `PT_GNU_STACK`, optional `extraPhType`, and
all parameters configurable for isolated positive/negative canaries. -/
@[expose] def mkSynImgElf64
    (eTy baseVa entryOff : Nat)
    (execFlags execAlign execVaDelta : Nat)
    (stackFlags extraPhType : Nat)
    (rwVaSameAsExec rwFileOverlap : Nat)
    (code : List UInt8) : List UInt8 :=
  let phNum : Nat := if Nat.beq extraPhType 0 then 4 else 5
  let phBytesLen : Nat := phNum * elf64PhdrSize
  let execOff : Nat := 0x168
  let execVa : Nat := baseVa + 0x1168 + execVaDelta
  let rwOff : Nat := execOff + code.length - rwFileOverlap
  let rwVa : Nat :=
    if Nat.beq rwVaSameAsExec 1 then execVa
    else baseVa + 0x2000 + rwOff
  let hdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0,
     0, 0, 0, 0, 0, 0, 0, 0] ++
    (encU16 eTy ++ (encU16 emX86_64 ++ (encU32 1 ++
    (encU64 (baseVa + 0x1168 + entryOff) ++ (encU64 64 ++ (encZero8 ++
    ([0, 0, 0, 0] ++ (encU16 64 ++ (encU16 56 ++ (encU16 phNum ++
    (encU16 0 ++ (encU16 0 ++ encU16 0))))))))))))
  let ph0 := encPhdr ptLoad pfR 0x160 (baseVa + 0x160) (baseVa + 0x160)
    8 8 pageSize4k
  let ph1 := encPhdr ptLoad execFlags execOff execVa execVa
    code.length code.length execAlign
  let ph2 := encPhdr ptLoad (pfR + pfW) rwOff rwVa rwVa 4 32 pageSize4k
  let ph3 := encPhdr ptGnuStack stackFlags 0 0 0 0 0 16
  let ph4 :=
    if Nat.beq extraPhType 0 then []
    else encPhdr extraPhType pfR 0x160 (baseVa + 0x160) (baseVa + 0x160) 4 4 1
  let roSeg := repZeroBytes 8
  let rwSeg := repZeroBytes (4 - rwFileOverlap)
  hdr ++ (ph0 ++ (ph1 ++ (ph2 ++ (ph3 ++ (ph4 ++
    (repZeroBytes (0x160 - (64 + phBytesLen)) ++
    (roSeg ++ (code ++ rwSeg))))))))

/-- Clean DOITM constant-time x86-64 machine-code kernel (`17` bytes):
`endbr64; xor eax, eax; add rax, rcx; imul rdx, rax; mov [rdi], rdx; ret`. -/
@[expose] def cleanDoitmKernelBytes : List UInt8 :=
  [ 0xF3, 0x0F, 0x1E, 0xFA,
    0x31, 0xC0,
    0x48, 0x01, 0xC8,
    0x48, 0x0F, 0xAF, 0xD0,
    0x48, 0x89, 0x17,
    0xC3 ]

/-- Anti-naive-regex canary: `movabs rax, 0x050f050f050f050f; ret` embeds
four copies of `[0x0F, 0x05]` inside its immediate operand without executing a
`syscall`. -/
@[expose] def movabsWith0f05Bytes : List UInt8 :=
  [ 0x48, 0xB8, 0x0F, 0x05, 0x0F, 0x05, 0x0F, 0x05, 0x0F, 0x05, 0xC3 ]

theorem canary_div_popcnt_lzcnt_decode_and_reject_doitm :
    -- 64-bit `div rcx` / `idiv rbx` / `div qword ptr [rax]`
    decodeOne doitmImageDecodeCfg [] 0 [0x48, 0xF7, 0xF1] =
      some (.div false false .s64 (.reg .rcx), 3) ∧
    decodeOne doitmImageDecodeCfg [] 0 [0x48, 0xF7, 0xFB] =
      some (.div true false .s64 (.reg .rbx), 3) ∧
    decodeOne doitmImageDecodeCfg [] 0 [0x48, 0xF7, 0x30] =
      some (.div false false .s64
        (.mem (.gpr none false (some .rax) none 0)), 3) ∧
    -- 16-bit `div cx`, 8-bit `div cl`, 8-bit `idiv byte ptr [rax]`
    decodeOne doitmImageDecodeCfg [] 0 [0x66, 0xF7, 0xF1] =
      some (.div false false .s16 (.reg .rcx), 3) ∧
    decodeOne doitmImageDecodeCfg [] 0 [0xF6, 0xF1] =
      some (.div false true .s32 (.reg .rcx), 2) ∧
    decodeOne doitmImageDecodeCfg [] 0 [0xF6, 0x38] =
      some (.div true true .s32
        (.mem (.gpr none false (some .rax) none 0)), 2) ∧
    -- `popcnt rax, rcx` and `lzcnt rax, rcx`
    decodeOne doitmImageDecodeCfg [] 0 [0xF3, 0x48, 0x0F, 0xB8, 0xC1] =
      some (.popcnt .s64 .rax (.reg .rcx), 5) ∧
    decodeOne doitmImageDecodeCfg [] 0 [0xF3, 0x48, 0x0F, 0xBD, 0xC1] =
      some (.lzcnt .s64 .rax (.reg .rcx), 5) ∧
    -- Variable-latency opcodes rejected by `checkStreamDoitmConstantTime`
    checkStreamDoitmConstantTime doitmImageDecodeCfg [0x48, 0xF7, 0xF1, 0xC3] =
      false ∧
    checkStreamDoitmConstantTime doitmImageDecodeCfg [0x48, 0xF7, 0xFB, 0xC3] =
      false ∧
    checkStreamDoitmConstantTime doitmImageDecodeCfg [0xF6, 0xF1, 0xC3] =
      false ∧
    checkStreamDoitmConstantTime doitmImageDecodeCfg
      [0xF3, 0x48, 0x0F, 0xB8, 0xC1, 0xC3] = false ∧
    checkStreamDoitmConstantTime doitmImageDecodeCfg
      [0xF3, 0x48, 0x0F, 0xBD, 0xC1, 0xC3] = false ∧
    checkStreamDoitmConstantTime doitmImageDecodeCfg
      [0xF3, 0x0F, 0xBC, 0xC1, 0xC3] = false ∧
    checkStreamDoitmConstantTime doitmImageDecodeCfg
      [0x0F, 0xBC, 0xC1, 0xC3] = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem canary_stream_syscall_and_anti_regex :
    checkStreamZeroSyscall doitmImageDecodeCfg [0x0F, 0x05, 0xC3] = false ∧
    checkStreamZeroSyscall doitmImageDecodeCfg [0x0F, 0x34, 0xC3] = false ∧
    checkStreamZeroSyscall doitmImageDecodeCfg [0xCD, 0x80, 0xC3] = false ∧
    checkStreamZeroSyscall doitmImageDecodeCfg movabsWith0f05Bytes = true ∧
    checkStreamDoitmConstantTime doitmImageDecodeCfg movabsWith0f05Bytes =
      true ∧
    checkStreamZeroSyscall doitmImageDecodeCfg cleanDoitmKernelBytes = true ∧
    checkStreamDoitmConstantTime doitmImageDecodeCfg cleanDoitmKernelBytes =
      true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[expose] def cleanEtExecImg : List UInt8 :=
  mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0 (pfR + pfW) 0
    0 0 cleanDoitmKernelBytes

@[expose] def cleanEtDynImg : List UInt8 :=
  mkSynImgElf64 etDyn 0 0 (pfR + pfX) pageSize4k 0 (pfR + pfW) 0
    0 0 cleanDoitmKernelBytes

theorem canary_et_exec_and_et_dyn_positive :
    (parseElf64ProgramHdrs? cleanEtExecImg).isSome = true ∧
    (parseElf64ProgramHdrs? cleanEtDynImg).isSome = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      cleanEtExecImg).isSome = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      cleanEtDynImg).isSome = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem canary_et_exec_negatives :
    -- W+X `PT_LOAD` (`PF_R | PF_W | PF_X`) rejected
    (parseElf64ProgramHdrs? (mkSynImgElf64 etExec 0x400000 0
      (pfR + pfW + pfX) pageSize4k 0 (pfR + pfW) 0 0 0
      cleanDoitmKernelBytes)).isNone = true ∧
    -- Executable `PT_GNU_STACK` rejected
    (parseElf64ProgramHdrs? (mkSynImgElf64 etExec 0x400000 0
      (pfR + pfX) pageSize4k 0 (pfR + pfW + pfX) 0 0 0
      cleanDoitmKernelBytes)).isNone = true ∧
    -- `PT_INTERP` rejected
    (parseElf64ProgramHdrs? (mkSynImgElf64 etExec 0x400000 0
      (pfR + pfX) pageSize4k 0 (pfR + pfW) ptInterp 0 0
      cleanDoitmKernelBytes)).isNone = true ∧
    -- `PT_DYNAMIC` rejected
    (parseElf64ProgramHdrs? (mkSynImgElf64 etExec 0x400000 0
      (pfR + pfX) pageSize4k 0 (pfR + pfW) ptDynamic 0 0
      cleanDoitmKernelBytes)).isNone = true ∧
    -- Overlapping virtual addresses between `PT_LOAD`s rejected
    (parseElf64ProgramHdrs? (mkSynImgElf64 etExec 0x400000 0
      (pfR + pfX) pageSize4k 0 (pfR + pfW) 0 1 0
      cleanDoitmKernelBytes)).isNone = true ∧
    -- Overlapping file offsets between `PT_LOAD`s rejected
    (parseElf64ProgramHdrs? (mkSynImgElf64 etExec 0x400000 0
      (pfR + pfX) pageSize4k 0 (pfR + pfW) 0 0 4
      cleanDoitmKernelBytes)).isNone = true ∧
    -- Sub-page `p_align = 2048` rejected
    (parseElf64ProgramHdrs? (mkSynImgElf64 etExec 0x400000 0
      (pfR + pfX) 2048 0 (pfR + pfW) 0 0 0
      cleanDoitmKernelBytes)).isNone = true ∧
    -- `p_offset % p_align != p_vaddr % p_align` rejected
    (parseElf64ProgramHdrs? (mkSynImgElf64 etExec 0x400000 0
      (pfR + pfX) pageSize4k 4 (pfR + pfW) 0 0 0
      cleanDoitmKernelBytes)).isNone = true ∧
    -- `e_entry` outside executable `PT_LOAD` rejected
    (parseElf64ProgramHdrs? (mkSynImgElf64 etExec 0x400000 64
      (pfR + pfX) pageSize4k 0 (pfR + pfW) 0 0 0
      cleanDoitmKernelBytes)).isNone = true ∧
    -- `e_entry` misaligned mid-`endbr64` passes header parse, fails image gate
    (parseElf64ProgramHdrs? (mkSynImgElf64 etExec 0x400000 1
      (pfR + pfX) pageSize4k 0 (pfR + pfW) 0 0 0
      cleanDoitmKernelBytes)).isSome = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etExec 0x400000 1 (pfR + pfX) pageSize4k 0 (pfR + pfW)
        0 0 0 cleanDoitmKernelBytes)).isNone = true ∧
    -- Valid ELF headers with `syscall` or `div rcx` pass phdrs, fail gate
    (parseElf64ProgramHdrs? (mkSynImgElf64 etDyn 0 0
      (pfR + pfX) pageSize4k 0 (pfR + pfW) 0 0 0
      [0x0F, 0x05, 0xC3])).isSome = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etDyn 0 0 (pfR + pfX) pageSize4k 0 (pfR + pfW) 0 0 0
        [0x0F, 0x05, 0xC3])).isNone = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etDyn 0 0 (pfR + pfX) pageSize4k 0 (pfR + pfW) 0 0 0
        [0x48, 0xF7, 0xF1, 0xC3])).isNone = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 8. Gate-1 Regression & Control-Flow Confinement Canaries -/

/-- Negative & config-gating canaries for `popcnt`/`lzcnt`: default
`DecodeConfig` (`popcnt = false, lzcnt = false`) fails closed on `F3 0F B8`
and `F3 0F BD` (with or without `REX`), while `doitmImageDecodeCfg` accepts only
canonical `F3 [REX]` placement and rejects out-of-order/conflicting prefixes
(`48 F3`, `66 F3`, `F3 F3`). -/
theorem canary_popcnt_lzcnt_config_and_prefix_gating :
    (decodeStream (DecodeConfig.mk true false false false) []
      [0xF3, 0x48, 0x0F, 0xB8, 0xC1]).isNone = true ∧
    (decodeStream (DecodeConfig.mk true false false false) []
      [0xF3, 0x48, 0x0F, 0xBD, 0xC1]).isNone = true ∧
    (decodeStream (DecodeConfig.mk true false false false) []
      [0xF3, 0x0F, 0xBD, 0xC1]).isNone = true ∧
    (decodeStream doitmImageDecodeCfg []
      [0xF3, 0x48, 0x0F, 0xB8, 0xC1]).isSome = true ∧
    (decodeStream doitmImageDecodeCfg []
      [0xF3, 0x48, 0x0F, 0xBD, 0xC1]).isSome = true ∧
    (decodeStream doitmImageDecodeCfg []
      [0xF3, 0x0F, 0xBD, 0xC1]).isSome = true ∧
    (decodeStream doitmImageDecodeCfg []
      [0x48, 0xF3, 0x0F, 0xB8, 0xC1]).isNone = true ∧
    (decodeStream doitmImageDecodeCfg []
      [0x48, 0xF3, 0x0F, 0xBD, 0xC1]).isNone = true ∧
    (decodeStream doitmImageDecodeCfg []
      [0x66, 0xF3, 0x0F, 0xBD, 0xC1]).isNone = true ∧
    (decodeStream doitmImageDecodeCfg []
      [0xF3, 0xF3, 0x0F, 0xBD, 0xC1]).isNone = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative CFG confinement canaries for `checkElf64ImageZeroSyscallAndDoitm`:
each image passes `parseElf64ProgramHdrs?`, and the image gate rejects
mid-instruction `jmp +2` into `movabs 0F 05`, backward out-of-payload
`jmp .-0x7E`, non-terminated RX payload, indirect `jmp *%rax` / `call *%rax`,
non-terminated `call +1`, and off-boundary `e_entry`. -/
theorem canary_cfg_confinement_negatives :
    (parseElf64ProgramHdrs?
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0
        (pfR + pfW) 0 0 0
        [0xEB, 0x02, 0x48, 0xB8, 0x0F, 0x05, 0x0F, 0x05,
         0x0F, 0x05, 0x0F, 0x05, 0xC3])).isSome = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0
        (pfR + pfW) 0 0 0
        [0xEB, 0x02, 0x48, 0xB8, 0x0F, 0x05, 0x0F, 0x05,
         0x0F, 0x05, 0x0F, 0x05, 0xC3])).isNone = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0
        (pfR + pfW) 0 0 0 [0xEB, 0x80, 0xC3])).isNone = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0
        (pfR + pfW) 0 0 0 [0x31, 0xC0])).isNone = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0
        (pfR + pfW) 0 0 0 [0xFF, 0xE0, 0xC3])).isNone = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0
        (pfR + pfW) 0 0 0 [0xFF, 0xD0, 0xC3])).isNone = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0
        (pfR + pfW) 0 0 0 [0xE8, 0x00, 0x00, 0x00, 0x00])).isNone = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etExec 0x400000 1 (pfR + pfX) pageSize4k 0
        (pfR + pfW) 0 0 0 [0xEB, 0x02, 0x90, 0x90, 0xC3])).isNone = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Positive CFG-confined direct-branch canaries: intra-payload `jmp +2` and
`call +1` targeting decoded instruction boundaries with terminal `ret`. -/
theorem canary_cfg_confinement_positives :
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0
        (pfR + pfW) 0 0 0 [0xEB, 0x02, 0x90, 0x90, 0xC3])).isSome = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0
        (pfR + pfW) 0 0 0
        [0xE8, 0x01, 0x00, 0x00, 0x00, 0xC3, 0xC3])).isSome = true :=
  ⟨rfl, rfl⟩

/-- Two-`PT_LOAD` synthetic x86-64 image helper for testing `4 KiB` page-rounded
disjointness and `PT_GNU_STACK` presence (`segA` at `off = 0x160`,
`va = 0x401160`, `memsz = aMemsz`; `segB` at `off = 0x168`, `va = bVa`,
`filesz = 4`, `memsz = 4`). -/
@[expose] def mkX86PageShareImg (aMemsz bVa bFlags : Nat)
    (withGnuStack : Bool := true) : List UInt8 :=
  let phNum : Nat := if withGnuStack then 3 else 2
  let hdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0,
     0, 0, 0, 0, 0, 0, 0, 0] ++
    (encU16 etExec ++ (encU16 emX86_64 ++ (encU32 1 ++
    (encU64 0x401160 ++ (encU64 64 ++ (encZero8 ++
    ([0, 0, 0, 0] ++ (encU16 64 ++ (encU16 56 ++ (encU16 phNum ++
    (encU16 0 ++ (encU16 0 ++ encU16 0))))))))))))
  let ph0 := encPhdr ptLoad (pfR + pfX) 0x160 0x401160 0x401160
    4 aMemsz pageSize4k
  let ph1 := encPhdr ptLoad bFlags 0x168 bVa bVa 4 4 pageSize4k
  let ph2 :=
    if withGnuStack then encPhdr ptGnuStack (pfR + pfW) 0 0 0 0 0 16
    else []
  let pad := repZeroBytes (0x160 - (64 + phNum * elf64PhdrSize))
  let codeA : List UInt8 := [0x90, 0x90, 0x90, 0xC3]
  let gap := repZeroBytes 4
  let codeB : List UInt8 := [0x90, 0x90, 0x90, 0xC3]
  hdr ++ (ph0 ++ (ph1 ++ (ph2 ++ (pad ++ (codeA ++ (gap ++ codeB))))))

/-- Page-rounded `PT_LOAD` VA disjointness canaries (`P1-A`):
1. Two byte-disjoint RX segments sharing VA page `0x401000` (`0x401160` and
   `0x401168`) fail both `parseElf64ProgramHdrs?` and image verification.
2. An RX segment + RW segment sharing `0x401000` fails.
3. A `.bss` tail (`memsz = 0x1000`) spilling onto `0x402000` shared with `segB`
   at `0x402168` fails even when byte-disjoint.
4. Moving `segB` cleanly to `0x402168` (`memsz = 4` on `segA`) passes. -/
theorem canary_page_rounded_ptload_disjoint :
    (parseElf64ProgramHdrs?
      (mkX86PageShareImg 4 0x401168 (pfR + pfX))).isNone = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkX86PageShareImg 4 0x401168 (pfR + pfX))).isNone = true ∧
    (parseElf64ProgramHdrs?
      (mkX86PageShareImg 4 0x401168 (pfR + pfW))).isNone = true ∧
    (parseElf64ProgramHdrs?
      (mkX86PageShareImg 0x1000 0x402168 (pfR + pfW))).isNone = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkX86PageShareImg 4 0x402168 (pfR + pfX))).isSome = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkX86PageShareImg 4 0x402168 (pfR + pfW))).isSome = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Return-stack tamper & `PT_GNU_STACK` regression canaries:
1. `lea rax,[rip+4]; push rax; ret; movabs 0F 05...; ret` passes header parsing
   and is rejected by `checkElf64ImageZeroSyscallAndDoitm` (preventing mid-insn
   `ret` gadget jump into `0F 05`).
2. `mov [rsp], rax; ret`, `pop rax; ret`, and `mov rsp, rax; ret` are rejected.
3. Missing `PT_GNU_STACK`, duplicate `PT_GNU_STACK`, and `PT_GNU_STACK` with
   `p_flags = 0` or `pfW` are rejected by `parseElf64ProgramHdrs?`, while
   `p_flags = pfR` is accepted. -/
theorem canary_ret_provenance_and_gnu_stack :
    (parseElf64ProgramHdrs?
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0 (pfR + pfW)
        0 0 0
        [0x48, 0x8D, 0x05, 0x04, 0x00, 0x00, 0x00, 0x50, 0xC3,
         0x48, 0xB8, 0x0F, 0x05, 0xC3, 0x00, 0x00, 0x00, 0x00, 0x00,
         0xC3])).isSome = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0 (pfR + pfW)
        0 0 0
        [0x48, 0x8D, 0x05, 0x04, 0x00, 0x00, 0x00, 0x50, 0xC3,
         0x48, 0xB8, 0x0F, 0x05, 0xC3, 0x00, 0x00, 0x00, 0x00, 0x00,
         0xC3])).isNone = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0 (pfR + pfW)
        0 0 0
        [0x48, 0x8D, 0x05, 0x06, 0x00, 0x00, 0x00,
         0x48, 0x89, 0x04, 0x24, 0xC3])).isNone = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0 (pfR + pfW)
        0 0 0 [0x58, 0xC3])).isNone = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0 (pfR + pfW)
        0 0 0 [0x48, 0x89, 0xC4, 0xC3])).isNone = true ∧
    (parseElf64ProgramHdrs?
      (mkX86PageShareImg 4 0x402168 (pfR + pfW) false)).isNone = true ∧
    (parseElf64ProgramHdrs?
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0 (pfR + pfW)
        ptGnuStack 0 0 cleanDoitmKernelBytes)).isNone = true ∧
    (parseElf64ProgramHdrs?
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0 0
        0 0 0 cleanDoitmKernelBytes)).isNone = true ∧
    (parseElf64ProgramHdrs?
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0 pfW
        0 0 0 cleanDoitmKernelBytes)).isNone = true ∧
    (parseElf64ProgramHdrs?
      (mkSynImgElf64 etExec 0x400000 0 (pfR + pfX) pageSize4k 0 pfR
        0 0 0 cleanDoitmKernelBytes)).isSome = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Allowlisted GNU segments are bounds-checked like `PT_NOTE`: a header whose
file range `[8, 17)` ends past a 16-byte image is rejected, and the same
header with an in-bounds range `[8, 16)` is accepted. -/
theorem canary_gnu_segment_file_range_checked :
    phdrEntryValid (repZeroBytes 16)
      { idx := 0, pType := ptGnuEhFrame, pFlags := pfR, pOffset := 8,
        pVaddr := 0, pPaddr := 0, pFilesz := 9, pMemsz := 9,
        pAlign := 4 } = false ∧
    phdrEntryValid (repZeroBytes 16)
      { idx := 0, pType := ptGnuEhFrame, pFlags := pfR, pOffset := 8,
        pVaddr := 0, pPaddr := 0, pFilesz := 8, pMemsz := 8,
        pAlign := 4 } = true :=
  ⟨rfl, rfl⟩

/-- 8-bit `DIV`/`IDIV` (`0xF6 /6,/7`) distinguishes legacy high-byte registers
`AH`/`CH`/`DH`/`BH` (no active `REX`, including when a preceding `REX` was
nullified by `0x2E`) from `SPL`/`BPL`/`SIL`/`DIL` (active `REX`), so
`div ah`/`div ch` do not alias `rsp`/`rbp` in `DecodedInsn` or SFI. -/
theorem canary_div_idiv_r8_high_byte_vs_rex :
    -- No active REX: `F6 F4..F7` (`div ah/ch/dh/bh`)
    decodeOne canaryNoRelocCfg [] 0 [0xF6, 0xF4] =
      some (.div false true .s32 (.highByte .ah), 2) ∧
    decodeOne canaryNoRelocCfg [] 0 [0xF6, 0xF5] =
      some (.div false true .s32 (.highByte .ch), 2) ∧
    decodeOne canaryNoRelocCfg [] 0 [0xF6, 0xF6] =
      some (.div false true .s32 (.highByte .dh), 2) ∧
    decodeOne canaryNoRelocCfg [] 0 [0xF6, 0xF7] =
      some (.div false true .s32 (.highByte .bh), 2) ∧
    -- No active REX: `F6 FC..FF` (`idiv ah/ch/dh/bh`)
    decodeOne canaryNoRelocCfg [] 0 [0xF6, 0xFC] =
      some (.div true true .s32 (.highByte .ah), 2) ∧
    decodeOne canaryNoRelocCfg [] 0 [0xF6, 0xFD] =
      some (.div true true .s32 (.highByte .ch), 2) ∧
    decodeOne canaryNoRelocCfg [] 0 [0xF6, 0xFE] =
      some (.div true true .s32 (.highByte .dh), 2) ∧
    decodeOne canaryNoRelocCfg [] 0 [0xF6, 0xFF] =
      some (.div true true .s32 (.highByte .bh), 2) ∧
    -- Active REX: `40 F6 F4..F7` (`spl/bpl/sil/dil`) and `41 F6 F4` (`r12b`)
    decodeOne canaryNoRelocCfg [] 0 [0x40, 0xF6, 0xF4] =
      some (.div false true .s32 (.reg .rsp), 3) ∧
    decodeOne canaryNoRelocCfg [] 0 [0x40, 0xF6, 0xF5] =
      some (.div false true .s32 (.reg .rbp), 3) ∧
    decodeOne canaryNoRelocCfg [] 0 [0x40, 0xF6, 0xF6] =
      some (.div false true .s32 (.reg .rsi), 3) ∧
    decodeOne canaryNoRelocCfg [] 0 [0x40, 0xF6, 0xF7] =
      some (.div false true .s32 (.reg .rdi), 3) ∧
    decodeOne canaryNoRelocCfg [] 0 [0x41, 0xF6, 0xF4] =
      some (.div false true .s32 (.reg .r12), 3) ∧
    -- Nullified REX before `0x2E` still decodes as `AH`
    decodeOne canaryNoRelocCfg [] 0 [0x40, 0x2E, 0xF6, 0xF4] =
      some (.div false true .s32 (.highByte .ah), 4) ∧
    decodeOne canaryNoRelocCfg [] 0 [0x41, 0x2E, 0xF6, 0xF4] =
      some (.div false true .s32 (.highByte .ah), 4) ∧
    decodeOne canaryNoRelocCfg [] 0 [0x40, 0x2E, 0xF6, 0xFC] =
      some (.div true true .s32 (.highByte .ah), 4) ∧
    -- Low-byte registers without REX (`al`/`cl`/`dl`/`bl`) unchanged
    decodeOne canaryNoRelocCfg [] 0 [0xF6, 0xF0] =
      some (.div false true .s32 (.reg .rax), 2) ∧
    decodeOne canaryNoRelocCfg [] 0 [0xF6, 0xF3] =
      some (.div false true .s32 (.reg .rbx), 2) ∧
    -- AST distinctness and SFI stack/frame classification
    DecodedInsn.beq
      (.div false true .s32 (.highByte .ah))
      (.div false true .s32 (.reg .rsp)) = false ∧
    insnTouchesStackOrFrame (.div false true .s32 (.highByte .ah)) = false ∧
    insnTouchesStackOrFrame (.div false true .s32 (.highByte .ch)) = false ∧
    insnTampersReturnStack (.div true true .s32 (.highByte .ah)) = false ∧
    insnTouchesStackOrFrame (.div false true .s32 (.reg .rsp)) = true ∧
    insnTouchesStackOrFrame (.div false true .s32 (.reg .rbp)) = true ∧
    insnTampersReturnStack (.div false true .s32 (.reg .rsp)) = true ∧
    checkStreamDoitmConstantTime doitmImageDecodeCfg [0xF6, 0xF4, 0xC3] =
      false ∧
    checkStreamDoitmConstantTime doitmImageDecodeCfg [0x40, 0xF6, 0xF4, 0xC3] =
      false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 9. Scalar Loop & Rotate Ops (`jne`/`nopl`/`not`/`rol`/`ror`/`sub`) -/

/-- Positive decode canaries for scalar `jne` (short `0x75` and near
`0x0F 0x85`), multi-byte `nopl` (`0x0F 0x1F /0`), `not` (`0xF7 /2`), `rol`
(`0xC1 /0`, `0xD1 /0`, `0xD3 /0`), `ror` (`0xC1 /1`, `0xD1 /1`, `0xD3 /1`), and
`sub`/`add` imm32/imm16 (`0x81 /0..7`), including `R_X86_64_PC32` RIP-relative
displacement accounting. -/
theorem canary_six_scalar_ops_decode_positive :
    -- `jne` short (`0x75 rel8`) and near (`0x0F 0x85 rel32`)
    decodeOne canaryRelocCfg [] 0 [0x75, 0xBC] =
      some (.jneRel (Int.negSucc 67), 2) ∧
    decodeOne canaryRelocCfg [] 0 [0x75, 0x0E] =
      some (.jneRel 14, 2) ∧
    decodeOne canaryRelocCfg [] 0 [0x3E, 0x75, 0x04] =
      some (.jneRel 4, 3) ∧
    decodeOne canaryRelocCfg [] 0 [0x0F, 0x85, 0x6E, 0xFF, 0xFF, 0xFF] =
      some (.jneRel (Int.negSucc 145), 6) ∧
    decodeOne canaryRelocCfg [] 0 [0x0F, 0x85, 0x00, 0x01, 0x00, 0x00] =
      some (.jneRel 256, 6) ∧
    -- `nopl`/`nopw` (`0x0F 0x1F /0`) multi-byte ModRM/SIB/disp forms
    decodeOne canaryRelocCfg [] 0 [0x0F, 0x1F, 0x00] = some (.nop, 3) ∧
    decodeOne canaryRelocCfg [] 0 [0x0F, 0x1F, 0x40, 0x00] = some (.nop, 4) ∧
    decodeOne canaryRelocCfg [] 0 [0x0F, 0x1F, 0x44, 0x00, 0x00] =
      some (.nop, 5) ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00] =
      some (.nop, 6) ∧
    decodeOne canaryRelocCfg [] 0
      [0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00] = some (.nop, 7) ∧
    decodeOne canaryRelocCfg [] 0
      [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] = some (.nop, 8) ∧
    decodeOne canaryRelocCfg [] 0
      [0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] = some (.nop, 9) ∧
    decodeOne canaryRelocCfg [] 0 [0x0F, 0x1F, 0xC0] = some (.nop, 3) ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0x0F, 0x1F, 0x40, 0x00] =
      some (.nop, 5) ∧
    -- `not` (`0xF7 /2`, 16/32/64-bit, reg/mem, optional `LOCK` on mem)
    decodeOne canaryRelocCfg [] 0 [0xF7, 0xD2] =
      some (.notRm .s32 false (.reg .rdx), 2) ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0xF7, 0xD0] =
      some (.notRm .s64 false (.reg .rax), 3) ∧
    decodeOne canaryRelocCfg [] 0 [0x41, 0xF7, 0xD7] =
      some (.notRm .s32 false (.reg .r15), 3) ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0xF7, 0xD0] =
      some (.notRm .s16 false (.reg .rax), 3) ∧
    decodeOne canaryRelocCfg [] 0 [0xF0, 0xF7, 0x17] =
      some (.notRm .s32 true
        (.mem (.gpr none false (some .rdi) none 0)), 3) ∧
    -- `rol` (`0xC1 /0 imm8`, `0xD1 /0`, `0xD3 /0`)
    decodeOne canaryRelocCfg [] 0 [0x41, 0xC1, 0xC2, 0x0E] =
      some (.rotateRmImm .s32 .rol (.reg .r10) 14, 4) ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0xC1, 0xC0, 0x05] =
      some (.rotateRmImm .s64 .rol (.reg .rax) 5, 4) ∧
    decodeOne canaryRelocCfg [] 0 [0xD1, 0xC0] =
      some (.rotateRmImm .s32 .rol (.reg .rax) 1, 2) ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0xD1, 0x07] =
      some (.rotateRmImm .s64 .rol
        (.mem (.gpr none false (some .rdi) none 0)) 1, 3) ∧
    decodeOne canaryRelocCfg [] 0 [0xD3, 0xC0] =
      some (.rotateRmCl .s32 .rol (.reg .rax), 2) ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0xD3, 0xC7] =
      some (.rotateRmCl .s64 .rol (.reg .rdi), 3) ∧
    -- `ror` (`0xC1 /1 imm8`, `0xD1 /1`, `0xD3 /1`)
    decodeOne canaryRelocCfg [] 0 [0xC1, 0xC8, 0x07] =
      some (.rotateRmImm .s32 .ror (.reg .rax) 7, 3) ∧
    decodeOne canaryRelocCfg [] 0 [0x41, 0xC1, 0xCF, 0x0D] =
      some (.rotateRmImm .s32 .ror (.reg .r15) 13, 4) ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0xC1, 0xC8, 0x13] =
      some (.rotateRmImm .s64 .ror (.reg .rax) 19, 4) ∧
    decodeOne canaryRelocCfg [] 0 [0xD1, 0xC8] =
      some (.rotateRmImm .s32 .ror (.reg .rax) 1, 2) ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0xD3, 0xCF] =
      some (.rotateRmCl .s64 .ror (.reg .rdi), 3) ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0xD1, 0xC8] =
      some (.rotateRmImm .s16 .ror (.reg .rax) 1, 3) ∧
    -- `sub` / `add` imm32/imm16 (`0x81 /5`, `0x81 /0`) + RIP-rel relocation
    decodeOne canaryRelocCfg [] 0
      [0x48, 0x81, 0xEC, 0xA8, 0x00, 0x00, 0x00] =
      some (.aluRmImm .s64 false .sub (.reg .rsp) 168, 7) ∧
    decodeOne canaryRelocCfg [] 0
      [0x48, 0x81, 0xE8, 0x00, 0x00, 0x00, 0x80] =
      some (.aluRmImm .s64 false .sub (.reg .rax)
        (Int.negSucc 2147483647), 7) ∧
    decodeOne canaryRelocCfg [] 0 [0x81, 0xE8, 0x78, 0x56, 0x34, 0x12] =
      some (.aluRmImm .s32 false .sub (.reg .rax) 0x12345678, 6) ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0x81, 0xE8, 0x34, 0x12] =
      some (.aluRmImm .s16 false .sub (.reg .rax) 0x1234, 5) ∧
    decodeOne canaryRelocCfg [] 0
      [0xF0, 0x81, 0x2F, 0x01, 0x00, 0x00, 0x00] =
      some (.aluRmImm .s32 true .sub
        (.mem (.gpr none false (some .rdi) none 0)) 1, 7) ∧
    decodeOne canaryRelocCfg [] 0
      [0x48, 0x81, 0xC4, 0xA8, 0x00, 0x00, 0x00] =
      some (.aluRmImm .s64 false .add (.reg .rsp) 168, 7) ∧
    decodeOne canaryRelocCfg [⟨2, 0, Int.negSucc 7⟩] 0
      [0x81, 0x2D, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00] =
      some (.aluRmImm .s32 false .sub
        (.mem (.ripRel none false (some 0) (some 2) 0)) 1, 10) ∧
    decodeOne canaryRelocCfg [⟨2, 0, Int.negSucc 4⟩] 0
      [0xC1, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x03] =
      some (.rotateRmImm .s32 .ror
        (.mem (.ripRel none false (some 0) (some 2) 0)) 3, 7) ∧
    -- `decodeOneWordSimd` base precedence for `jne`, `not`, `0x81`, `rol`/`ror`
    decodeOneWordSimd canaryRelocCfg [] 0 [0x75, 0x0E] =
      some (.base (.jneRel 14), 2) ∧
    decodeOneWordSimd canaryRelocCfg [] 0
      [0x0F, 0x85, 0x00, 0x01, 0x00, 0x00] =
      some (.base (.jneRel 256), 6) ∧
    decodeOneWordSimd canaryRelocCfg [] 0 [0xF7, 0xD2] =
      some (.base (.notRm .s32 false (.reg .rdx)), 2) ∧
    decodeOneWordSimd canaryRelocCfg [] 0
      [0x48, 0x81, 0xEC, 0xA8, 0x00, 0x00, 0x00] =
      some (.base (.aluRmImm .s64 false .sub (.reg .rsp) 168), 7) ∧
    decodeOneWordSimd canaryRelocCfg [] 0 [0x41, 0xC1, 0xC2, 0x0E] =
      some (.base (.rotateRmImm .s32 .rol (.reg .r10) 14), 4) ∧
    decodeOneWordSimd canaryRelocCfg [] 0 [0x48, 0xD3, 0xCF] =
      some (.base (.rotateRmCl .s64 .ror (.reg .rdi)), 3) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl⟩

/-- Negative fail-closed decode regressions for `jne`, `nopl`, `not`, `rol`,
`ror`, and `sub` imm32 (illegal `0x66`/`LOCK`/`FS:`/`0x67`/`REP` prefixes,
unmodeled `/1` `0F 1F` and `/2`/`/3` `RCL`/`RCR`, truncated streams, and
un-relocated RIP-relative operands), plus explicit preservation of fail-closed
`.syscall` (`0F 05`) decoding and rejection. -/
theorem canary_six_scalar_ops_decode_negative :
    -- Illegal prefixes & truncation on `jne`
    decodeOne canaryRelocCfg [] 0 [0x66, 0x75, 0x04] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0x0F, 0x85, 0x04, 0x00, 0x00, 0x00] =
      none ∧
    decodeOne canaryRelocCfg [] 0 [0xF0, 0x75, 0x04] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x64, 0x75, 0x04] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x67, 0x75, 0x04] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0x0F, 0x85, 0x04, 0x00, 0x00, 0x00] =
      none ∧
    decodeOne canaryRelocCfg [] 0 [0x75] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x0F, 0x85, 0x01, 0x02] = none ∧
    -- Illegal `0F 1F` extensions, prefixes, & truncation
    decodeOne canaryRelocCfg [] 0 [0x0F, 0x1F, 0x08] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF0, 0x0F, 0x1F, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x64, 0x0F, 0x1F, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x67, 0x0F, 0x1F, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0x0F, 0x1F, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0
      [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00] = none ∧
    -- Illegal `LOCK`/`REP`/un-relocated RIP on `not`
    decodeOne canaryRelocCfg [] 0 [0xF0, 0xF7, 0xD0] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0xF7, 0xD0] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0xF7, 0x15, 0x00, 0x00, 0x00, 0x00] =
      none ∧
    -- Illegal `LOCK`, unmodeled `RCL`/`RCR` (`/2`, `/3`), & truncation on rot
    decodeOne canaryRelocCfg [] 0 [0xF0, 0xC1, 0xC0, 0x01] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF0, 0xD1, 0xC0] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF0, 0xD3, 0xC0] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xC1, 0xD0, 0x01] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xC1, 0xD8, 0x01] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xD1, 0xD0] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xD3, 0xD8] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xC1, 0xC0] = none ∧
    -- Illegal `LOCK` on reg/`cmp`, truncation, & un-relocated RIP on `0x81`
    decodeOne canaryRelocCfg [] 0
      [0xF0, 0x81, 0xE8, 0x01, 0x00, 0x00, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0
      [0xF0, 0x81, 0x3F, 0x01, 0x00, 0x00, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0x81, 0xEC, 0xA8, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0
      [0x81, 0x2D, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00] = none ∧
    -- `.syscall` (`0F 05`) fail-closed decoding and rejection preserved intact
    decodeOne canaryRelocCfg [] 0 [0x0F, 0x05] = some (.syscall, 2) ∧
    checkStraightLineAbiSfiArgStores [.syscall, .ret] = false ∧
    insnIsDoitmConstantTime .syscall = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl⟩

/-- `DeadFlagAndSfi`, `ProgramHdrsAndCt`, and ELF64 image confinement canaries
for `jne`, `nopl`, `not`, `rol`, `ror`, and `sub` imm32. -/
theorem canary_six_scalar_ops_sfi_flags_and_ct :
    let cfMask : FlagMask := ⟨true, false, false, false, false, false⟩
    let ofMask : FlagMask := ⟨false, false, false, false, false, true⟩
    let goodLeaf : List DecodedInsn :=
      [ .notRm .s32 false (.reg .rax),
        .rotateRmImm .s32 .rol (.reg .rax) 7,
        .rotateRmImm .s32 .ror (.reg .rax) 3,
        .rotateRmCl .s32 .rol (.reg .rax),
        .aluRmImm .s32 false .sub (.reg .rax) 0x1000,
        .nop,
        .ret ]
    let loopPayload : List UInt8 :=
      [ 0x81, 0xE8, 0x00, 0x01, 0x00, 0x00,
        0xF7, 0xD2,
        0xC1, 0xC2, 0x07,
        0xC1, 0xCA, 0x03,
        0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x75, 0xE8,
        0xC3 ]
    let badMidJnePayload : List UInt8 :=
      [ 0x81, 0xE8, 0x00, 0x01, 0x00, 0x00,
        0x75, 0xF9,
        0xC3 ]
    let badTailJnePayload : List UInt8 :=
      [ 0x81, 0xE8, 0x00, 0x01, 0x00, 0x00,
        0x75, 0xF8 ]
    -- Backward flag liveness: `not` and `rol`/`ror` preserve `ZF` for `jne`,
    -- `rol 1` defines `CF`/`OF`, `rol 2` undefines `OF`, `rol ax, 16` and
    -- `rol cl` conservatively undefine `CF`/`OF`.
    backwardLiveFlags FlagMask.dead
      [ .aluRmImm .s32 false .sub (.reg .rax) 0x100,
        .notRm .s32 false (.reg .rdx),
        .rotateRmImm .s32 .rol (.reg .rdx) 7,
        .rotateRmCl .s32 .ror (.reg .rdx),
        .jneRel (Int.negSucc 7) ] = some FlagMask.dead ∧
    backwardLiveFlags ofMask
      [ .rotateRmImm .s32 .rol (.reg .rax) 1 ] = some FlagMask.dead ∧
    backwardLiveFlags ofMask
      [ .rotateRmImm .s32 .rol (.reg .rax) 2 ] = none ∧
    backwardLiveFlags cfMask
      [ .rotateRmImm .s16 .rol (.reg .rax) 16 ] = none ∧
    backwardLiveFlags cfMask
      [ .rotateRmCl .s32 .rol (.reg .rax) ] = none ∧
    -- Straight-line SFI positive & negative rejections
    checkStraightLineAbiSfiArgStores goodLeaf = true ∧
    checkStraightLineAbiSfiArgStores [.jneRel (Int.negSucc 3), .ret] = false ∧
    checkStraightLineAbiSfiArgStores
      [.notRm .s64 false (.reg .rbx), .ret] = false ∧
    checkStraightLineAbiSfiArgStores
      [.rotateRmImm .s64 .rol (.reg .rdi) 1, .ret] = false ∧
    checkStraightLineAbiSfiArgStores
      [.aluRmImm .s64 false .sub (.reg .rsp) 168, .ret] = false ∧
    checkStraightLineAbiSfiArgStores
      [.rotateRmCl .s32 .ror (.mem (.gpr none false (some .rax) none 0)),
       .ret] = false ∧
    -- DOITM constant-time & direct-branch classification
    insnIsDoitmConstantTime (.jneRel (Int.negSucc 3)) = true ∧
    insnIsDoitmConstantTime .nop = true ∧
    insnIsDoitmConstantTime (.notRm .s32 false (.reg .rdx)) = true ∧
    insnIsDoitmConstantTime (.rotateRmImm .s32 .rol (.reg .rax) 7) = true ∧
    insnIsDoitmConstantTime (.rotateRmCl .s64 .ror (.reg .rax)) = true ∧
    insnIsDoitmConstantTime
      (.aluRmImm .s64 false .sub (.reg .rax) 0x100) = true ∧
    insnIsDirectBranch (.jneRel (Int.negSucc 3)) = true ∧
    insnIsUncondTerm (.jneRel (Int.negSucc 3)) = false ∧
    directBranchTargetVa? 0x401000 0x10 2 (.jneRel (Int.negSucc 3)) =
      some 0x40100E ∧
    -- ELF64 image gate accepts bounded `jne` loop, rejects mid-insn & falloff
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etDyn 0 0 (pfR + pfX) pageSize4k 0 (pfR + pfW) 0 0 0
        loopPayload)).isSome = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etDyn 0 0 (pfR + pfX) pageSize4k 0 (pfR + pfW) 0 0 0
        badMidJnePayload)).isNone = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etDyn 0 0 (pfR + pfX) pageSize4k 0 (pfR + pfW) 0 0 0
        badTailJnePayload)).isNone = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- End-to-end `ScalarEval` operational canaries for `rol`, `ror`, `not`, `sub`
imm32 (32-bit and sign-extended 64-bit), `nopl`, and `jne` (including exact
`CF`/`OF` updates, `ZF` preservation across `not`/`rol`/`ror`/`nopl`,
fail-closed reads of poisoned `OF`/`CF`/`ZF`, and a decoded multi-iteration
loop). -/
theorem canary_six_scalar_ops_scalar_eval :
    let zeroMem : ByteMem := fun _ => 0
    let mkSt (rax rcx rdx : UInt64) (zf : Bool := false)
        (undef : FlagMask := FlagMask.dead) : ScalarState :=
      { regs := fun r => match r with
          | .rax => rax | .rcx => rcx | .rdx => rdx | _ => 0
        flags := ⟨false, false, false, zf, false, false⟩
        undefFlags := undef
        rip := 0
        mem := zeroMem
        halted := false }
    -- 1. `rol eax, 4` (`C1 C0 04`) on `0x12345678` -> `0x23456781`, `CF=true`,
    --    `OF` poisoned (`undefFlags.of = true`), `ZF` preserved (`true`).
    let stRol4 := stepScalar (mkSt 0x12345678 0 0 true)
      (.ws (.base (.rotateRmImm .s32 .rol (.reg .rax) 4))) 3
    -- 2. `ror eax, 4` (`C1 C8 04`) on `0x12345678` -> `0x81234567`, `CF=true`,
    --    `OF` poisoned, `ZF` preserved (`true`).
    let stRor4 := stepScalar (mkSt 0x12345678 0 0 true)
      (.ws (.base (.rotateRmImm .s32 .ror (.reg .rax) 4))) 3
    -- 3. `ror eax, 1` (`D1 C8`) on `0x00000001` -> `0x80000000` (`CF=true`,
    --    `OF=true`) vs. `0x80000001` -> `0xC0000000` (`CF=true`, `OF=false`).
    let stRor1a := stepScalar (mkSt 0x00000001 0 0 false)
      (.ws (.base (.rotateRmImm .s32 .ror (.reg .rax) 1))) 2
    let stRor1b := stepScalar (mkSt 0x80000001 0 0 false)
      (.ws (.base (.rotateRmImm .s32 .ror (.reg .rax) 1))) 2
    -- 4. `rol rax, cl` (`48 D3 C0`) with `cl = 1` on `0x8000000000000001` ->
    --    `0x0000000000000003`, `CF=true`, `OF=true` (`0 != 1`).
    let stRolCl := stepScalar (mkSt 0x8000000000000001 1 0 false)
      (.ws (.base (.rotateRmCl .s64 .rol (.reg .rax)))) 3
    -- 5. `rol ax, 16` (`66 C1 C0 10`) preserves value/`ZF`, poisons `CF`/`OF`.
    let stRol16 := stepScalar (mkSt 0x00001234 0 0 true)
      (.ws (.base (.rotateRmImm .s16 .rol (.reg .rax) 16))) 4
    -- 6. `not edx` (`F7 D2`) zero-extends 32-bit complement & preserves `ZF`.
    let stNot32 := stepScalar (mkSt 0 0 0xFFFFFFFF0000000F true)
      (.ws (.base (.notRm .s32 false (.reg .rdx)))) 2
    -- 7. `sub rax, -2147483648` (`48 81 E8 00 00 00 80`) sign-extends imm32.
    let stSub64 := stepScalar (mkSt 0 0 0 false)
      (.ws (.base (.aluRmImm .s64 false .sub (.reg .rax)
        (Int.negSucc 2147483647)))) 7
    -- 8. Fail-closed reads of poisoned `OF` (`rol eax, 4; seto al`), poisoned
    --    `CF` (`rol ax, 16; setb al`), and poisoned `ZF` (on `jne`).
    let poisonedOfStep := match stRol4 with
      | some s => stepScalar s (.setcc .o (.reg .rax)) 3
      | none => some (mkSt 0 0 0)
    let poisonedCfStep := match stRol16 with
      | some s => stepScalar s (.setcc .b (.reg .rax)) 3
      | none => some (mkSt 0 0 0)
    let poisonedZfStep := stepScalar
      (mkSt 0 0 0 false ⟨false, false, false, true, false, false⟩)
      (.ws (.base (.jneRel 4))) 2
    -- 9. Decoded 2-iteration loop exercising all 6 mnemonics end to end:
    --    `0: sub eax, 0x100` (6B); `6: rol edx, 4` (3B); `9: ror edx, 3` (3B);
    --    `12: not edx` (2B); `14: nopl 0(%rax,%rax,1)` (8B);
    --    `22: jne -24` (2B, target 0); `24: ret` (1B).
    --    Initial `eax = 0x200`, `edx = 1`:
    --      iter 1: `eax = 0x100` (ZF=0), `edx = 0xFFFFFFFD`, taken -> 0
    --      iter 2: `eax = 0` (ZF=1), `edx = 0x00000004`, not taken -> ret
    let loopBytes : List UInt8 :=
      [ 0x81, 0xE8, 0x00, 0x01, 0x00, 0x00,
        0xC1, 0xC2, 0x04,
        0xC1, 0xCA, 0x03,
        0xF7, 0xD2,
        0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x75, 0xE8,
        0xC3 ]
    let loopOut := match decodeStreamScalar canaryNoRelocCfg [] loopBytes with
      | some prog => evalSteps prog 16 (mkSt 0x200 0 1)
      | none => none
    (match stRol4 with
     | some s => (s.regs .rax).toNat == 0x23456781 && s.flags.cf &&
                 s.flags.zf && !s.undefFlags.cf && s.undefFlags.of
     | none => false) = true ∧
    (match stRor4 with
     | some s => (s.regs .rax).toNat == 0x81234567 && s.flags.cf &&
                 s.flags.zf && !s.undefFlags.cf && s.undefFlags.of
     | none => false) = true ∧
    (match stRor1a with
     | some s => (s.regs .rax).toNat == 0x80000000 && s.flags.cf &&
                 s.flags.of && !s.undefFlags.of
     | none => false) = true ∧
    (match stRor1b with
     | some s => (s.regs .rax).toNat == 0xC0000000 && s.flags.cf &&
                 !s.flags.of && !s.undefFlags.of
     | none => false) = true ∧
    (match stRolCl with
     | some s => (s.regs .rax).toNat == 0x3 && s.flags.cf &&
                 s.flags.of && !s.undefFlags.of
     | none => false) = true ∧
    (match stRol16 with
     | some s => (s.regs .rax).toNat == 0x1234 && s.flags.zf &&
                 s.undefFlags.cf && s.undefFlags.of && !s.undefFlags.zf
     | none => false) = true ∧
    (match stNot32 with
     | some s => (s.regs .rdx).toNat == 0xFFFFFFF0 && s.flags.zf
     | none => false) = true ∧
    (match stSub64 with
     | some s => (s.regs .rax).toNat == 0x80000000
     | none => false) = true ∧
    poisonedOfStep.isNone = true ∧
    poisonedCfStep.isNone = true ∧
    poisonedZfStep.isNone = true ∧
    (match loopOut with
     | some s => s.halted && (s.regs .rax).toNat == 0 &&
                 (s.regs .rdx).toNat == 4 && s.rip == 25
     | none => false) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 10. Scalar `neg`, 2/3-op `imul`, `cl` Shifts, and `leave` -/

/-- Positive decode and `decodeOneWordSimd` base-precedence canaries for
`0xF7 /3` (`neg`), `0x69` (`imul` imm16/32), `0x6B` (`imul` imm8),
`0xD3 /4,/5,/7` (`shl`/`shr`/`sar cl`), and `0xC9` (`leave`), plus VEX
`0x69`/`0x6B` non-collision and `R_X86_64_PC32` RIP displacement tracking. -/
theorem canary_neg_imul_cl_shift_leave_decode_positive :
    -- `neg` (`0xF7 /3`: 64/32/16-bit, reg/mem, `LOCK` on mem, RIP relocation)
    decodeOne canaryRelocCfg [] 0 [0x48, 0xF7, 0xDE] =
      some (.negRm .s64 false (.reg .rsi), 3) ∧
    decodeOne canaryRelocCfg [] 0 [0xF7, 0xD8] =
      some (.negRm .s32 false (.reg .rax), 2) ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0xF7, 0xD8] =
      some (.negRm .s16 false (.reg .rax), 3) ∧
    decodeOne canaryRelocCfg [] 0 [0x49, 0xF7, 0xD8] =
      some (.negRm .s64 false (.reg .r8), 3) ∧
    decodeOne canaryRelocCfg [] 0 [0xF0, 0xF7, 0x1F] =
      some (.negRm .s32 true
        (.mem (.gpr none false (some .rdi) none 0)), 3) ∧
    decodeOne canaryRelocCfg [⟨2, 0, Int.negSucc 3⟩] 0
      [0xF7, 0x1D, 0x00, 0x00, 0x00, 0x00] =
      some (.negRm .s32 false
        (.mem (.ripRel none false (some 0) (some 2) 0)), 6) ∧
    -- `imul imm8` (`0x6B /r imm8`, 64/32/16-bit, signed imm8, mem, RIP)
    decodeOne canaryRelocCfg [] 0 [0x48, 0x6B, 0xFF, 0x03] =
      some (.imulRegRmImm .s64 .rdi (.reg .rdi) 3, 4) ∧
    decodeOne canaryRelocCfg [] 0 [0x6B, 0xC6, 0xFF] =
      some (.imulRegRmImm .s32 .rax (.reg .rsi) (Int.negSucc 0), 3) ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0x6B, 0xC7, 0x7F] =
      some (.imulRegRmImm .s16 .rax (.reg .rdi) 127, 4) ∧
    decodeOne canaryRelocCfg [] 0 [0x4C, 0x6B, 0x06, 0xFE] =
      some (.imulRegRmImm .s64 .r8
        (.mem (.gpr none false (some .rsi) none 0)) (Int.negSucc 1), 4) ∧
    decodeOne canaryRelocCfg [⟨3, 0, Int.negSucc 4⟩] 0
      [0x48, 0x6B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x03] =
      some (.imulRegRmImm .s64 .rax
        (.mem (.ripRel none false (some 0) (some 3) 0)) 3, 8) ∧
    -- `imul imm16/32` (`0x69 /r imm`, 64/32/16-bit, signed imm, RIP)
    decodeOne canaryRelocCfg [] 0
      [0x48, 0x69, 0xC7, 0x78, 0x56, 0x34, 0x12] =
      some (.imulRegRmImm .s64 .rax (.reg .rdi) 0x12345678, 7) ∧
    decodeOne canaryRelocCfg [] 0
      [0x48, 0x69, 0xC7, 0x00, 0x00, 0x00, 0x80] =
      some (.imulRegRmImm .s64 .rax (.reg .rdi)
        (Int.negSucc 2147483647), 7) ∧
    decodeOne canaryRelocCfg [] 0
      [0x69, 0xC7, 0x78, 0x56, 0x34, 0x12] =
      some (.imulRegRmImm .s32 .rax (.reg .rdi) 0x12345678, 6) ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0x69, 0xC7, 0x34, 0x12] =
      some (.imulRegRmImm .s16 .rax (.reg .rdi) 0x1234, 5) ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0x69, 0xC7, 0x00, 0x80] =
      some (.imulRegRmImm .s16 .rax (.reg .rdi) (Int.negSucc 32767), 5) ∧
    decodeOne canaryRelocCfg [⟨3, 0, Int.negSucc 7⟩] 0
      [0x48, 0x69, 0x05, 0x00, 0x00, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00] =
      some (.imulRegRmImm .s64 .rax
        (.mem (.ripRel none false (some 0) (some 3) 0)) 5, 11) ∧
    -- `shl`/`shr`/`sar r/m16/32/64, cl` (`0xD3 /4,/5,/7`)
    decodeOne canaryRelocCfg [] 0 [0xD3, 0xE0] =
      some (.shiftRmCl .s32 .shl (.reg .rax), 2) ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0xD3, 0xE7] =
      some (.shiftRmCl .s64 .shl (.reg .rdi), 3) ∧
    decodeOne canaryRelocCfg [] 0 [0x49, 0xD3, 0xE8] =
      some (.shiftRmCl .s64 .shr (.reg .r8), 3) ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0xD3, 0xFF] =
      some (.shiftRmCl .s16 .sar (.reg .rdi), 3) ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0xD3, 0x3E] =
      some (.shiftRmCl .s64 .sar
        (.mem (.gpr none false (some .rsi) none 0)), 3) ∧
    -- `leave` (`0xC9` and `REX` `48 C9`)
    decodeOne canaryRelocCfg [] 0 [0xC9] = some (.leave, 1) ∧
    decodeOne canaryRelocCfg [] 0 [0x48, 0xC9] = some (.leave, 2) ∧
    -- `decodeOneWordSimd` base precedence & VEX `0x6B` non-collision
    decodeOneWordSimd canaryRelocCfg [] 0 [0x48, 0xF7, 0xDE] =
      some (.base (.negRm .s64 false (.reg .rsi)), 3) ∧
    decodeOneWordSimd canaryRelocCfg [] 0 [0x48, 0x6B, 0xFF, 0x03] =
      some (.base (.imulRegRmImm .s64 .rdi (.reg .rdi) 3), 4) ∧
    decodeOneWordSimd canaryRelocCfg [] 0
      [0x48, 0x69, 0xC7, 0x05, 0x00, 0x00, 0x00] =
      some (.base (.imulRegRmImm .s64 .rax (.reg .rdi) 5), 7) ∧
    decodeOneWordSimd canaryRelocCfg [] 0 [0x48, 0xD3, 0xE7] =
      some (.base (.shiftRmCl .s64 .shl (.reg .rdi)), 3) ∧
    decodeOneWordSimd canaryRelocCfg [] 0 [0xC9] =
      some (.base .leave, 1) ∧
    decodeOne canaryRelocCfg [] 0 [0xC5, 0xED, 0x6B, 0xCB] =
      some (.vbin .packssdw true 1 2 (.reg 3), 4) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl⟩

/-- Negative fail-closed decode regressions for `neg`, `imul` imm16/32/8,
`0xD3` shifts, and `leave` (`LOCK`, `F2`/`F3`, `0x66`/`FS:`/`GS:`/`0x67`,
unmodeled extensions, truncation, and un-relocated RIP operands). -/
theorem canary_neg_imul_cl_shift_leave_decode_negative :
    -- `neg`: `LOCK` on reg, `REP`, un-relocated RIP
    decodeOne canaryRelocCfg [] 0 [0xF0, 0xF7, 0xD8] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0xF7, 0xD8] = none ∧
    decodeOne canaryRelocCfg [] 0
      [0x48, 0xF7, 0x1D, 0x00, 0x00, 0x00, 0x00] = none ∧
    -- `imul imm`: `LOCK`, `F2`/`F3`, truncation, un-relocated RIP
    decodeOne canaryRelocCfg [] 0
      [0xF0, 0x69, 0xC7, 0x01, 0x00, 0x00, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF0, 0x6B, 0xFF, 0x03] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF2, 0x6B, 0xFF, 0x03] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0x6B, 0xFF, 0x03] = none ∧
    decodeOne canaryRelocCfg [] 0
      [0xF2, 0x69, 0xC7, 0x01, 0x00, 0x00, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0
      [0xF3, 0x69, 0xC7, 0x01, 0x00, 0x00, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x69, 0xC7, 0x01, 0x00] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0x69, 0xC7, 0x01] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x6B, 0xFF] = none ∧
    decodeOne canaryRelocCfg [] 0
      [0x48, 0x6B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x03] = none ∧
    -- `0xD3`: `LOCK` and unmodeled extensions `/2` (`rcl`) and `/6` (`sal`)
    decodeOne canaryRelocCfg [] 0 [0xF0, 0xD3, 0xE0] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xD3, 0xD0] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xD3, 0xF0] = none ∧
    -- `leave`: `LOCK`, `0x66`, `FS:`, `GS:`, `0x67`, `F2`/`F3`
    decodeOne canaryRelocCfg [] 0 [0xF0, 0xC9] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x66, 0xC9] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x64, 0xC9] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x65, 0xC9] = none ∧
    decodeOne canaryRelocCfg [] 0 [0x67, 0xC9] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF2, 0xC9] = none ∧
    decodeOne canaryRelocCfg [] 0 [0xF3, 0xC9] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `DeadFlagAndSfi`, `ProgramHdrsAndCt`, and ELF64 image confinement canaries
for `neg`, `imul` imm, `shl`/`shr`/`sar cl`, and `leave`. -/
theorem canary_neg_imul_cl_shift_leave_sfi_flags_and_ct :
    let cfMask : FlagMask := ⟨true, false, false, false, false, false⟩
    let zfMask : FlagMask := ⟨false, false, false, true, false, false⟩
    let sfMask : FlagMask := ⟨false, false, false, false, true, false⟩
    let ofMask : FlagMask := ⟨false, false, false, false, false, true⟩
    let goodLeaf : List DecodedInsn :=
      [ .negRm .s64 false (.reg .rdx),
        .imulRegRmImm .s64 .rax (.reg .rdi) 3,
        .shiftRmCl .s32 .shl (.reg .rax),
        .ret ]
    let goodElfPayload : List UInt8 :=
      [ 0x48, 0xF7, 0xDE,
        0x48, 0x6B, 0xFF, 0x03,
        0x48, 0x69, 0xC0, 0x05, 0x00, 0x00, 0x00,
        0xD3, 0xE0,
        0xC3 ]
    let badLeaveElfPayload : List UInt8 :=
      [ 0x48, 0x89, 0xC0,
        0xC9,
        0xC3 ]
    -- Backward flag liveness
    backwardLiveFlags cfMask [.negRm .s64 false (.reg .rsi)] =
      some FlagMask.dead ∧
    backwardLiveFlags ofMask [.negRm .s64 false (.reg .rsi)] =
      some FlagMask.dead ∧
    backwardLiveFlags cfMask
      [.imulRegRmImm .s64 .rdi (.reg .rdi) 3] = some FlagMask.dead ∧
    backwardLiveFlags ofMask
      [.imulRegRmImm .s64 .rdi (.reg .rdi) 3] = some FlagMask.dead ∧
    backwardLiveFlags zfMask
      [.imulRegRmImm .s64 .rdi (.reg .rdi) 3] = none ∧
    backwardLiveFlags sfMask
      [.imulRegRmImm .s64 .rdi (.reg .rdi) 3] = none ∧
    backwardLiveFlags FlagMask.dead
      [.shiftRmCl .s64 .shl (.reg .rdi)] = some FlagMask.dead ∧
    backwardLiveFlags zfMask [.shiftRmCl .s64 .shl (.reg .rdi)] = none ∧
    backwardLiveFlags cfMask [.shiftRmCl .s64 .shl (.reg .rdi)] = none ∧
    backwardLiveFlags zfMask [.leave] = some zfMask ∧
    -- Straight-line SFI
    checkStraightLineAbiSfiArgStores goodLeaf = true ∧
    checkStraightLineAbiSfiFixedBases [.rdi]
      [.negRm .s64 false (.reg .rsi), .ret] = true ∧
    checkStraightLineAbiSfiArgStores
      [.negRm .s64 false (.reg .rsi), .ret] = false ∧
    checkStraightLineAbiSfiArgStores
      [.imulRegRmImm .s64 .rdi (.reg .rdi) 3, .ret] = false ∧
    checkStraightLineAbiSfiArgStores [.leave, .ret] = false ∧
    checkStraightLineAbiSfiStoreBaseNamesOnly [.rdi] [.leave, .ret] = false ∧
    insnTouchesStackOrFrame .leave = true ∧
    insnTampersReturnStack .leave = true ∧
    insnWritesGprs .leave = [.rbp, .rsp] ∧
    -- DOITM constant-time classification
    insnIsDoitmConstantTime (.negRm .s64 false (.reg .rsi)) = true ∧
    insnIsDoitmConstantTime (.imulRegRmImm .s64 .rdi (.reg .rdi) 3) = true ∧
    insnIsDoitmConstantTime (.shiftRmCl .s64 .shl (.reg .rdi)) = true ∧
    insnIsDoitmConstantTime .leave = true ∧
    -- ELF64 image gate accepts `neg`/`imul`/`shl cl`, rejects `leave`
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etDyn 0 0 (pfR + pfX) pageSize4k 0 (pfR + pfW) 0 0 0
        goodElfPayload)).isSome = true ∧
    (checkElf64ImageZeroSyscallAndDoitm doitmImageDecodeCfg
      (mkSynImgElf64 etDyn 0 0 (pfR + pfX) pageSize4k 0 (pfR + pfW) 0 0 0
        badLeaveElfPayload)).isNone = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- End-to-end `ScalarEval` operational canaries for `neg` (`48 F7 DE`),
2-op/3-op `imul` (`48 6B FF 03`, `0x69`, `0x0F 0xAF`) including `CF`/`OF` and
poisoned-flag rejection, `0xD3` `CL`-count shifts (`CL=0`, `& 0x3f`, `& 0x1f`,
`sar`, 16-bit `CF`/`OF` poisoning), and `leave` frame teardown and invariants.
-/
theorem canary_neg_imul_cl_shift_leave_scalar_eval :
    let zeroMem : ByteMem := fun _ => 0
    let mkSt (rax rcx rdx rsi rdi rsp rbp : UInt64)
        (zf : Bool := false) (cf : Bool := false)
        (mem : ByteMem := zeroMem) : ScalarState :=
      { regs := fun r => match r with
          | .rax => rax | .rcx => rcx | .rdx => rdx | .rsi => rsi
          | .rdi => rdi | .rsp => rsp | .rbp => rbp | _ => 0
        flags := ⟨cf, false, false, zf, false, false⟩
        undefFlags := FlagMask.dead
        rip := 0
        mem := mem
        halted := false }
    let leaveMem := memWrite zeroMem 0x1020 .s64 0x2000
    -- 1. `neg` (`48 F7 DE` neg %rsi): 0 -> 0 (CF=0, OF=0, ZF=1),
    --    5 -> -5 (CF=1, OF=0), INT64_MIN -> INT64_MIN (CF=1, OF=1).
    let stNeg0 := stepScalar (mkSt 0 0 0 0 0 0 0)
      (.ws (.base (.negRm .s64 false (.reg .rsi)))) 3
    let stNeg5 := stepScalar (mkSt 0 0 0 5 0 0 0)
      (.ws (.base (.negRm .s64 false (.reg .rsi)))) 3
    let stNegMin := stepScalar (mkSt 0 0 0 0x8000000000000000 0 0 0)
      (.ws (.base (.negRm .s64 false (.reg .rsi)))) 3
    -- 2. `imul`: 3-op `48 6B FF 03` (`-7 * 3 = -21`, no overflow, ZF/SF undef);
    --    3-op `0x69` 64-bit overflow (`INT64_MIN * 2` -> 0, CF=1, OF=1);
    --    2-op `0x0F 0xAF` (`imul eax, edi`); poisoned `ZF` after `imul` fails.
    let stImulOk := stepScalar (mkSt 0 0 0 0 (UInt64.ofNat (pow2 64 - 7)) 0 0)
      (.ws (.base (.imulRegRmImm .s64 .rdi (.reg .rdi) 3))) 4
    let stImulOv := stepScalar (mkSt 0 0 0 0 0x8000000000000000 0 0)
      (.ws (.base (.imulRegRmImm .s64 .rax (.reg .rdi) 2))) 7
    let stImul32Ov := stepScalar (mkSt 0 0 0 0 0x80000000 0 0)
      (.ws (.base (.imulRegRmImm .s32 .rax (.reg .rdi) (Int.negSucc 0)))) 3
    let stImul2Op := stepScalar (mkSt 0x100000006 0 0 0 7 0 0)
      (.ws (.base (.imulRegRm .s32 .rax (.reg .rdi)))) 3
    let poisonedZfAfterImul := match stImulOk with
      | some s => stepScalar s (.setcc .e (.reg .rax)) 3
      | none => some (mkSt 0 0 0 0 0 0 0)
    -- 3. `0xD3` CL-shifts: `CL=0` preserves `ZF`/`CF`, `CL=0x41` masks to 1
    --    (defines `OF`), 32-bit `sar` (`CL=0x24`) masks to 4, 16-bit
    --    `shl` (`CL=16`) poisons `CF`/`OF`.
    let stShlCl0 := stepScalar (mkSt 1 0 0 0 0 0 0 true true)
      (.ws (.base (.shiftRmCl .s64 .shl (.reg .rax)))) 3
    let stShlCl65 := stepScalar (mkSt 0x8000000000000001 0x41 0 0 0 0 0)
      (.ws (.base (.shiftRmCl .s64 .shl (.reg .rax)))) 3
    let stSarCl36 := stepScalar (mkSt 0x180000000 0x24 0 0 0 0 0)
      (.ws (.base (.shiftRmCl .s32 .sar (.reg .rax)))) 2
    let stShl16Cl16 := stepScalar (mkSt 1 16 0 0 0 0 0)
      (.ws (.base (.shiftRmCl .s16 .shl (.reg .rax)))) 3
    -- 4. `leave`: valid frame pops RBP and restores RSP with 0 flag changes;
    --    misaligned, null, and inverted-frame states fail closed.
    let stLeaveOk := stepScalar (mkSt 0 0 0 0 0 0x1000 0x1020 true true leaveMem)
      (.ws (.base .leave)) 1
    let stLeaveUnaligned := stepScalar
      (mkSt 0 0 0 0 0 0x1000 0x1024 false false leaveMem)
      (.ws (.base .leave)) 1
    let stLeaveNull := stepScalar (mkSt 0 0 0 0 0 0 0 false false leaveMem)
      (.ws (.base .leave)) 1
    let stLeaveInverted := stepScalar
      (mkSt 0 0 0 0 0 0x1028 0x1020 false false leaveMem)
      (.ws (.base .leave)) 1
    -- 5. Decoded stream: `neg %rsi; imulq $3, %rdi, %rdi; shlq %cl, %rax; ret`
    let comboBytes : List UInt8 :=
      [ 0x48, 0xF7, 0xDE,
        0x48, 0x6B, 0xFF, 0x03,
        0x48, 0xD3, 0xE0,
        0xC3 ]
    let comboOut := match decodeStreamScalar canaryNoRelocCfg [] comboBytes with
      | some prog => evalSteps prog 8 (mkSt 5 2 0 10 7 0x1000 0)
      | none => none
    (match stNeg0 with
     | some s => (s.regs .rsi).toNat == 0 && !s.flags.cf && !s.flags.of && s.flags.zf
     | none => false) = true ∧
    (match stNeg5 with
     | some s => (s.regs .rsi).toNat == pow2 64 - 5 && s.flags.cf &&
                 !s.flags.of && s.flags.sf
     | none => false) = true ∧
    (match stNegMin with
     | some s => (s.regs .rsi).toNat == 0x8000000000000000 && s.flags.cf &&
                 s.flags.of && s.flags.sf
     | none => false) = true ∧
    (match stImulOk with
     | some s => (s.regs .rdi).toNat == pow2 64 - 21 && !s.flags.cf &&
                 !s.flags.of && s.undefFlags.zf && s.undefFlags.sf &&
                 s.undefFlags.pf && s.undefFlags.af
     | none => false) = true ∧
    (match stImulOv with
     | some s => (s.regs .rax).toNat == 0 && s.flags.cf && s.flags.of &&
                 s.undefFlags.pf && s.undefFlags.af &&
                 s.undefFlags.zf && s.undefFlags.sf
     | none => false) = true ∧
    (match stImul32Ov with
     | some s => (s.regs .rax).toNat == 0x80000000 && s.flags.cf && s.flags.of
     | none => false) = true ∧
    (match stImul2Op with
     | some s => (s.regs .rax).toNat == 42 && !s.flags.cf && !s.flags.of
     | none => false) = true ∧
    poisonedZfAfterImul.isNone = true ∧
    (match stShlCl0 with
     | some s => (s.regs .rax).toNat == 1 && s.flags.zf && s.flags.cf &&
                 !s.undefFlags.af
     | none => false) = true ∧
    (match stShlCl65 with
     | some s => (s.regs .rax).toNat == 2 && s.flags.cf && s.flags.of &&
                 !s.undefFlags.of
     | none => false) = true ∧
    (match stSarCl36 with
     | some s => (s.regs .rax).toNat == 0xF8000000 && !s.flags.cf &&
                 s.undefFlags.of
     | none => false) = true ∧
    (match stShl16Cl16 with
     | some s => (s.regs .rax).toNat == 0 && s.undefFlags.cf && s.undefFlags.of
     | none => false) = true ∧
    (match stLeaveOk with
     | some s => (s.regs .rbp).toNat == 0x2000 &&
                 (s.regs .rsp).toNat == 0x1028 &&
                 s.flags.zf && s.flags.cf && s.rip == 1
     | none => false) = true ∧
    stLeaveUnaligned.isNone = true ∧
    stLeaveNull.isNone = true ∧
    stLeaveInverted.isNone = true ∧
    scalarInsnWritesGprs (.ws (.base .leave)) = [.rbp, .rsp] ∧
    (match comboOut with
     | some s => s.halted && (s.regs .rsi).toNat == pow2 64 - 10 &&
                 (s.regs .rdi).toNat == 21 && (s.regs .rax).toNat == 20 &&
                 (s.regs .rsp).toNat == 0x1008 && s.rip == 11
     | none => false) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl⟩

/-- End-to-end `ET_REL` ELF64 `decodeFuncFromElf?` canary combining
`neg %rsi`, `imulq $3, %rdi, %rdi`, RIP-relative `imulq $5, [rip], %rax`
(`R_X86_64_PC32` targeting `.rodata` with 8-byte access), `shlq %cl, %rax`,
and `ret`, plus a negative 4-byte `.rodata` bounds rejection for the 8-byte
operand read. -/
theorem canary_neg_imul_cl_shift_leave_elf64_decode_and_reloc :
    let code : List UInt8 :=
      [ 0x48, 0xF7, 0xDE,
        0x48, 0x6B, 0xFF, 0x03,
        0x48, 0x69, 0x05, 0x00, 0x00, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00,
        0x48, 0xD3, 0xE0,
        0xC3 ]
    let mkElf (roSize : Nat) : List UInt8 :=
      let symBytes := encZeroSym ++ encSym 0 stbLocal 0 2 0 roSize
      let relaBytes := encRela 10 1 rX86_64_PC32 (Int.negSucc 7)
      -- Offsets: hdr=0..63, strtab=64, code=65..86, sym=87..134,
      -- rela=135..158, shOff=159 (6 shdrs).
      let hdr :=
        [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         1, 0, 62, 0, 1, 0, 0, 0] ++
        (encZero8 ++ (encZero8 ++ (encU64 159 ++
        [0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 64, 0, 6, 0, 1, 0])))
      let shdrs :=
        encNullShdr ++
        (encShdr 0 shtStrtab 0 64 1 0 0 0 ++
        (encShdr 0 shtProgbits shfAlloc 0 roSize 0 0 0 ++
        (encShdr 0 shtProgbits (shfAlloc + shfExecInstr) 65 22 0 0 0 ++
        (encShdr 0 shtSymtab 0 87 48 1 2 24 ++
        encShdr 0 shtRela 0 135 24 4 3 24))))
      hdr ++ ([0] ++ (code ++ (symBytes ++ (relaBytes ++ shdrs))))
    let goodElf := mkElf 32
    let shortRodataElf := mkElf 4
    let decoded := decodeFuncFromElf? canaryRelocCfg goodElf 3 0 22
    decoded = some
      [ (0, 3, .negRm .s64 false (.reg .rsi)),
        (3, 4, .imulRegRmImm .s64 .rdi (.reg .rdi) 3),
        (7, 11, .imulRegRmImm .s64 .rax
          (.mem (.ripRel none false (some 2) (some 10) 0)) 5),
        (18, 3, .shiftRmCl .s64 .shl (.reg .rax)),
        (21, 1, .ret) ] ∧
    (match decoded with
     | some tr =>
       checkStraightLineAbiSfiFixedBases [.rbx] (tr.map (fun e => e.2.2)) =
         true
     | none => false) ∧
    decodeFuncFromElf? canaryRelocCfg shortRodataElf 3 0 22 = none :=
  ⟨rfl, rfl, rfl⟩

end Anneal.ElfX86.Canaries
end
