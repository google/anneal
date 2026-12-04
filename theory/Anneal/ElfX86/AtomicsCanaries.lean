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
public import Init.Data.List.Basic
public import Anneal.ElfX86.PrefixDecode
public import Anneal.ElfX86.AtomicsDecode

@[expose] public section

namespace Anneal.ElfX86.AtomicsCanaries

open Anneal.ElfX86 Anneal.ElfX86.AtomicsDecode

/-!
# x86-64 Atomic, Fence, and Hint Decode Canaries

Kernel-checked (`rfl`, `[]` axioms) positive and negative decode regression
tests for `Anneal.ElfX86.AtomicsDecode` over real `rustc`/`LLVM` machine-code
byte sequences.
-/

def dec1 (bs : List UInt8) : Option (AtomicX86Insn × Nat) :=
  decodeOneWithAtomics { requireRelocForRip := false } [] 0 bs

theorem canary_pause :
    dec1 [0xF3, 0x90] = some (.pause, 2) := rfl

theorem canary_pause_not_tso_serializing :
    AtomicX86Insn.isTsoSerializing .pause = false := rfl

theorem canary_lfence :
    dec1 [0x0F, 0xAE, 0xE8] = some (.lfence, 3) := rfl

theorem canary_mfence :
    dec1 [0x0F, 0xAE, 0xF0] = some (.mfence, 3) := rfl

theorem canary_mfence_serializing :
    AtomicX86Insn.isTsoSerializing .mfence = true := rfl

theorem canary_sfence :
    dec1 [0x0F, 0xAE, 0xF8] = some (.sfence, 3) := rfl

theorem canary_cmpxchg32_lock :
    dec1 [0xF0, 0x0F, 0xB1, 0x0F] =
      some (.cmpxchg 4 true
        (.mem (.gpr none false (some .rdi) none 0)) (.reg .rcx), 4) := rfl

theorem canary_cmpxchg8_lock :
    dec1 [0xF0, 0x0F, 0xB0, 0x0F] =
      some (.cmpxchg 1 true
        (.mem (.gpr none false (some .rdi) none 0)) (.reg .rcx), 4) := rfl

theorem canary_cmpxchg64_lock_rsp :
    dec1 [0xF0, 0x48, 0x0F, 0xB1, 0x4C, 0x24, 0xF8] =
      some (.cmpxchg 8 true
        (.mem (.gpr none false (some .rsp) none (Int.negOfNat 8)))
        (.reg .rcx), 7) := rfl

theorem canary_cmpxchg8b_lock :
    dec1 [0xF0, 0x0F, 0xC7, 0x0F] =
      some (.cmpxchg8b true (.gpr none false (some .rdi) none 0), 4) := rfl

theorem canary_cmpxchg16b_lock :
    dec1 [0xF0, 0x48, 0x0F, 0xC7, 0x0F] =
      some (.cmpxchg16b true (.gpr none false (some .rdi) none 0), 5) := rfl

theorem canary_xadd32_lock :
    dec1 [0xF0, 0x0F, 0xC1, 0x47, 0x04] =
      some (.xadd 4 true
        (.mem (.gpr none false (some .rdi) none 4)) (.reg .rax), 5) := rfl

theorem canary_xadd8_lock :
    dec1 [0xF0, 0x0F, 0xC0, 0x0F] =
      some (.xadd 1 true
        (.mem (.gpr none false (some .rdi) none 0)) (.reg .rcx), 4) := rfl

theorem canary_xchg32_mem_implicit_lock :
    dec1 [0x87, 0x07] =
      some (.xchgRm 4 true
        (.mem (.gpr none false (some .rdi) none 0)) (.reg .rax), 2) := rfl

theorem canary_xchg8_mem_implicit_lock :
    dec1 [0x86, 0x07] =
      some (.xchgRm 1 true
        (.mem (.gpr none false (some .rdi) none 0)) (.reg .rax), 2) := rfl

theorem canary_xchg64_mem_rsp_implicit_lock :
    dec1 [0x48, 0x87, 0x44, 0x24, 0xF8] =
      some (.xchgRm 8 true
        (.mem (.gpr none false (some .rsp) none (Int.negOfNat 8)))
        (.reg .rax), 5) := rfl

theorem canary_xchg32_reg_not_locked :
    dec1 [0x87, 0xC8] =
      some (.xchgRm 4 false (.reg .rax) (.reg .rcx), 2) := rfl

theorem canary_inc8_lock :
    dec1 [0xF0, 0xFE, 0x07] =
      some (.incDec 1 false true
        (.mem (.gpr none false (some .rdi) none 0)), 3) := rfl

theorem canary_dec8_lock :
    dec1 [0xF0, 0xFE, 0x0F] =
      some (.incDec 1 true true
        (.mem (.gpr none false (some .rdi) none 0)), 3) := rfl

theorem canary_inc64_lock :
    dec1 [0xF0, 0x48, 0xFF, 0x07] =
      some (.incDec 8 false true
        (.mem (.gpr none false (some .rdi) none 0)), 4) := rfl

theorem canary_dec64_lock_disp8 :
    dec1 [0xF0, 0x48, 0xFF, 0x4F, 0x08] =
      some (.incDec 8 true true
        (.mem (.gpr none false (some .rdi) none 8)), 5) := rfl

theorem canary_inc64_lock_rsp :
    dec1 [0xF0, 0x48, 0xFF, 0x44, 0x24, 0xF8] =
      some (.incDec 8 false true
        (.mem (.gpr none false (some .rsp) none (Int.negOfNat 8))), 6) := rfl

theorem canary_bts32_imm8_lock :
    dec1 [0xF0, 0x0F, 0xBA, 0x2F, 0x05] =
      some (.bitTestMod .s32 .bts true
        (.mem (.gpr none false (some .rdi) none 0)) (.imm8 5), 5) := rfl

theorem canary_btr32_imm8_lock :
    dec1 [0xF0, 0x0F, 0xBA, 0x37, 0x03] =
      some (.bitTestMod .s32 .btr true
        (.mem (.gpr none false (some .rdi) none 0)) (.imm8 3), 5) := rfl

theorem canary_btc32_imm8_lock :
    dec1 [0xF0, 0x0F, 0xBA, 0x3F, 0x07] =
      some (.bitTestMod .s32 .btc true
        (.mem (.gpr none false (some .rdi) none 0)) (.imm8 7), 5) := rfl

theorem canary_bts32_reg_lock :
    dec1 [0xF0, 0x0F, 0xAB, 0x07] =
      some (.bitTestMod .s32 .bts true
        (.mem (.gpr none false (some .rdi) none 0)) (.reg .rax), 4) := rfl

theorem canary_btr32_reg_lock :
    dec1 [0xF0, 0x0F, 0xB3, 0x07] =
      some (.bitTestMod .s32 .btr true
        (.mem (.gpr none false (some .rdi) none 0)) (.reg .rax), 4) := rfl

theorem canary_btc32_reg_lock :
    dec1 [0xF0, 0x0F, 0xBB, 0x07] =
      some (.bitTestMod .s32 .btc true
        (.mem (.gpr none false (some .rdi) none 0)) (.reg .rax), 4) := rfl

theorem canary_not8_lock :
    dec1 [0xF0, 0xF6, 0x17] =
      some (.notNeg8 false true
        (.mem (.gpr none false (some .rdi) none 0)), 3) := rfl

theorem canary_neg8_lock :
    dec1 [0xF0, 0xF6, 0x1F] =
      some (.notNeg8 true true
        (.mem (.gpr none false (some .rdi) none 0)), 3) := rfl

theorem canary_neg32_lock_baseline :
    dec1 [0xF0, 0xF7, 0x1F] =
      some (.baseline (.negRm .s32 true
        (.mem (.gpr none false (some .rdi) none 0))), 3) := rfl

theorem canary_lock_orl_stack_probe :
    dec1 [0xF0, 0x83, 0x4C, 0x24, 0xC0, 0x00] =
      some (.baseline (.aluRmImm .s32 true .or
        (.mem (.gpr none false (some .rsp) none (Int.negOfNat 64))) 0),
        6) := rfl

theorem canary_lock_orl_stack_probe_pred :
    (match dec1 [0xF0, 0x83, 0x4C, 0x24, 0xC0, 0x00] with
     | some (ins, _) => ins.isLockOrStackProbe && ins.isTsoSerializing
     | none => false) = true := rfl

theorem canary_baseline_prologue_stream :
    decodeStreamWithAtomics { requireRelocForRip := false } []
        [0xF3, 0x0F, 0x1E, 0xFA, 0x55, 0x48, 0x89, 0xE5, 0xC3] =
      some [ (0, 4, .baseline .endbr64)
           , (4, 1, .baseline (.pushReg .s64 .rbp))
           , (5, 3, .baseline (.movRmReg .s64 (.reg .rbp) .rsp))
           , (8, 1, .baseline .ret) ] := rfl

-- Negative controls (#UD / #GP(0) / invalid prefix combinations)

theorem neg_lock_cmpxchg_reg :
    dec1 [0xF0, 0x0F, 0xB1, 0xC8] = none := rfl

theorem neg_lock_inc_reg :
    dec1 [0xF0, 0x48, 0xFF, 0xC7] = none := rfl

theorem neg_lock_xchg_reg :
    dec1 [0xF0, 0x87, 0xC8] = none := rfl

theorem neg_hle_lock_repne_cmpxchg :
    dec1 [0xF0, 0xF2, 0x0F, 0xB1, 0x0F] = none := rfl

theorem neg_hle_repe_lock_cmpxchg :
    dec1 [0xF3, 0xF0, 0x0F, 0xB1, 0x0F] = none := rfl

theorem neg_f2_90_not_pause :
    dec1 [0xF2, 0x90] = none := rfl

theorem neg_lock_mfence :
    dec1 [0xF0, 0x0F, 0xAE, 0xF0] = none := rfl

theorem neg_lock_bt_readonly :
    dec1 [0xF0, 0x0F, 0xBA, 0x27, 0x00] = none := rfl

theorem neg_cmpxchg8b_reg :
    dec1 [0x0F, 0xC7, 0xC8] = none := rfl

theorem pos_max_15_bytes_lock_cmpxchg :
    dec1 [0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
          0x66, 0x66, 0x66, 0xF0, 0x0F, 0xB1, 0x0F] =
      some (.cmpxchg 2 true (.mem (.gpr none false (some .rdi) none 0))
        (.reg .rcx), 15) := rfl

theorem neg_gp0_over_15_bytes :
    dec1 [0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
          0x66, 0x66, 0x66, 0x66, 0xF0, 0x0F, 0xB1, 0x0F] = none := rfl

theorem neg_fs_lock_orl_not_stack_probe :
    (match dec1 [0x64, 0xF0, 0x83, 0x4C, 0x24, 0xC0, 0x00] with
     | some (ins, len) =>
       Nat.beq len 7 && ins.isTsoSerializing && !ins.isLockOrStackProbe
     | none => false) = true := rfl

end Anneal.ElfX86.AtomicsCanaries

end
