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
public import Init.Data.Option.Basic
public import Anneal.InitLemmas

public section

/-!
# Darwin Mach-O x86-64 Compact Unwind (`__TEXT,__unwind_info`) Verifier
# (`Anneal.CallStackUnwind.CompactUnwind`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, total definitions, zero `_sparseCasesOn`, axioms
`⊆ {propext}`) formalization of Darwin Mach-O x86-64 32-bit compact unwind
encodings (`UNWIND_X86_64_MODE_*`; note that Darwin `arm64` uses a distinct
mode table and is out of scope for this x86-64 codec and unwinder):

1. **x86-64 Compact Unwind Modes (`CompactMode`):** Models `none_` (`0`),
   `rbpFrame` (`1 = UNWIND_X86_64_MODE_RBP_FRAME`), `framelessImmed`
   (`2 = UNWIND_X86_64_MODE_STACK_IMMD`), `framelessIndirect`
   (`3 = UNWIND_X86_64_MODE_STACK_IND`), and `dwarfFallback`
   (`4 = UNWIND_X86_64_MODE_DWARF`, explicit delegation to `.eh_frame`).
2. **Exact 32-Bit Pack/Unpack Round-Trip (`encodeCompactWord`,
   `decodeCompactWord`, `decode_encode_compactWord_roundtrip`):** Packs
   `isNotFunctionStart` (bit `31`, `UNWIND_IS_NOT_FUNCTION_START`), `hasLsda`
   (bit `30`), `personalityIdx` (`2` bits), `mode` (`4` bits), and `payload`
   (`24` bits) into a 32-bit word (`< 2^32`). `decodeCompactWord` fails closed
   with `none` for any `w ≥ 2^32` or unknown mode code (`≥ 5`).
3. **Frame Recovery & Fail-Closed Delegation (`unwindCompactFrame`):**
   - `rbpFrame`: recovers caller `rbp = mem rbp`, `rsp = rbp + 16`, and
     `ra = mem (rbp + 8)`.
   - `framelessImmed`: extracts `stackWords = (payload / 2^16) % 256`; fails
     closed to `.cantUnwind` if `stackWords = 0`, otherwise sets
     `stackBytes = stackWords * 8` (which includes the 8-byte return address
     per Mach-O `UNWIND_X86_64_MODE_STACK_IMMD`),
     `callerRsp = rsp + stackBytes`, and
     `callerRa = mem (rsp + stackBytes - 8)`.
   - `framelessIndirect`: extracts `subOffset` (bits `[23:16]`) and
     `stackAdjust` (bits `[15:13]`), reads the prologue `subq $imm32, %rsp`
     immediate from `codeMem (funcStart + subOffset)`, computes
     `totalBytes = subImm + stackAdjust * 8`, fails closed if `totalBytes < 8`,
     and recovers `callerRsp = rsp + totalBytes`,
     `callerRa = mem (rsp + totalBytes - 8)`.
   - `dwarfFallback`: returns `.delegateDwarf enc.payload` without fabricating
     a frame.
   - `none_`: returns `.cantUnwind`.
-/

namespace Anneal.CallStackUnwind.CompactUnwind

open Anneal.InitLemmas

/-! ## 1. x86-64 Compact Unwind Encoding Word Layout and Pack/Unpack Round-Trip -/

/-- Darwin Mach-O x86-64 4-bit compact unwind mode selector
(`UNWIND_X86_64_MODE_*`, `5` constructors, `0` `_sparseCasesOn`; scoped
specifically to x86-64). -/
inductive CompactMode where
  | none_
  | rbpFrame
  | framelessImmed
  | framelessIndirect
  | dwarfFallback

@[expose] def CompactMode.toCode : CompactMode → Nat
  | .none_ => 0
  | .rbpFrame => 1
  | .framelessImmed => 2
  | .framelessIndirect => 3
  | .dwarfFallback => 4

@[expose] def CompactMode.ofCode : Nat → Option CompactMode
  | 0 => some .none_
  | 1 => some .rbpFrame
  | 2 => some .framelessImmed
  | 3 => some .framelessIndirect
  | 4 => some .dwarfFallback
  | _ => none

theorem compactMode_roundtrip (m : CompactMode) :
    CompactMode.ofCode m.toCode = some m := by
  cases m with
  | none_ => rfl
  | rbpFrame => rfl
  | framelessImmed => rfl
  | framelessIndirect => rfl
  | dwarfFallback => rfl

/-- Decoded 32-bit Darwin compact unwind encoding descriptor:
- `payload < 2^24` (bits `[23:0]`): saved-register / stack-size bitfields,
- `mode` (bits `[27:24]`): `CompactMode`,
- `personalityIdx < 4` (bits `[29:28]`): 1-based personality routine index,
- `hasLsda` (bit `30`): whether an LSDA pointer accompanies this function,
- `isNotFunctionStart` (bit `31`, `UNWIND_IS_NOT_FUNCTION_START`): `false` for
  a function start, `true` for a non-start continuation entry. -/
structure CompactEncoding where
  isNotFunctionStart : Bool
  hasLsda : Bool
  personalityIdx : Nat
  mode : CompactMode
  payload : Nat

@[expose] def payloadMod : Nat := 16777216
@[expose] def modeShift : Nat := payloadMod
@[expose] def persShift : Nat := 16 * modeShift
@[expose] def lsdaShift : Nat := 4 * persShift
@[expose] def startShift : Nat := 2 * lsdaShift
@[expose] def word32Mod : Nat := 2 * startShift

@[expose] def boolBit : Bool → Nat
  | false => 0
  | true => 1

/-- Encodes a `CompactEncoding` into its 32-bit Mach-O compact unwind word. -/
@[expose] def encodeCompactWord (e : CompactEncoding) : Nat :=
  e.payload +
  e.mode.toCode * modeShift +
  e.personalityIdx * persShift +
  boolBit e.hasLsda * lsdaShift +
  boolBit e.isNotFunctionStart * startShift

/-- Decodes a 32-bit Mach-O compact unwind word, failing closed with `none` on
`w ≥ 2^32` or unknown mode codes (`≥ 5`). -/
@[expose] def decodeCompactWord (w : Nat) : Option CompactEncoding :=
  match Nat.blt w word32Mod with
  | false => none
  | true =>
    match CompactMode.ofCode (Nat.mod (Nat.div w modeShift) 16) with
    | none => none
    | some m =>
      some
        { isNotFunctionStart := Nat.beq (Nat.mod (Nat.div w startShift) 2) 1
        , hasLsda := Nat.beq (Nat.mod (Nat.div w lsdaShift) 2) 1
        , personalityIdx := Nat.mod (Nat.div w persShift) 4
        , mode := m
        , payload := Nat.mod w payloadMod }

private theorem nat_div_add_mul_right {a b k : Nat} (hk : 0 < k) :
    Nat.div (a + b * k) k = Nat.div a k + b := by
  rw [Nat.mul_comm b k]
  exact Nat.add_mul_div_left a b hk

private theorem nat_mod_add_mul_right (a b k : Nat) :
    Nat.mod (a + b * k) k = Nat.mod a k := by
  rw [Nat.mul_comm b k]
  exact Nat.add_mul_mod_self_left a k b

private theorem compactMode_toCode_lt_16 (m : CompactMode) :
    m.toCode < 16 := by
  cases m with
  | none_ => decide
  | rbpFrame => decide
  | framelessImmed => decide
  | framelessIndirect => decide
  | dwarfFallback => decide

private theorem boolBit_lt_2 (b : Bool) : boolBit b < 2 := by
  cases b with
  | false => decide
  | true => decide

private theorem nat_beq_boolBit_one (b : Bool) :
    Nat.beq (boolBit b) 1 = b := by
  cases b with
  | false => rfl
  | true => rfl

private theorem payloadMod_pos : 0 < payloadMod :=
  (nat_blt_iff 0 payloadMod).1 rfl

private theorem modeShift_pos : 0 < modeShift :=
  payloadMod_pos

private theorem persShift_pos : 0 < persShift :=
  Nat.mul_pos (by decide : 0 < 16) modeShift_pos

private theorem lsdaShift_pos : 0 < lsdaShift :=
  Nat.mul_pos (by decide : 0 < 4) persShift_pos

private theorem startShift_pos : 0 < startShift :=
  Nat.mul_pos (by decide : 0 < 2) lsdaShift_pos

private theorem nat_add_mul_succ_eq (k x : Nat) :
    x + k * x = (k + 1) * x := by
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem decodeCompactWord_eq_of_fields
    {w pay pers : Nat} {m : CompactMode} {hasLsda isNotStart : Bool}
    (hW32 : w < word32Mod)
    (hPay : Nat.mod w payloadMod = pay)
    (hMode : Nat.mod (Nat.div w modeShift) 16 = m.toCode)
    (hPers : Nat.mod (Nat.div w persShift) 4 = pers)
    (hLsda : Nat.mod (Nat.div w lsdaShift) 2 = boolBit hasLsda)
    (hStart : Nat.mod (Nat.div w startShift) 2 = boolBit isNotStart) :
    decodeCompactWord w =
      some
        { isNotFunctionStart := isNotStart
        , hasLsda := hasLsda
        , personalityIdx := pers
        , mode := m
        , payload := pay } := by
  unfold decodeCompactWord
  rw [(nat_blt_iff w word32Mod).2 hW32]
  dsimp only
  rw [hMode, compactMode_roundtrip]
  dsimp only
  rw [hPay, hPers, hLsda, hStart, nat_beq_boolBit_one, nat_beq_boolBit_one]

/-- Exact lossless pack/unpack round-trip theorem for Darwin compact unwind
words: every valid `CompactEncoding` (`payload < 2^24`, `personalityIdx < 4`)
encodes strictly below `2^32` and decodes back to itself identically. -/
theorem decode_encode_compactWord_roundtrip (e : CompactEncoding)
    (hPay : e.payload < payloadMod)
    (hPers : e.personalityIdx < 4) :
    decodeCompactWord (encodeCompactWord e) = some e := by
  have hModeLt : e.mode.toCode < 16 := compactMode_toCode_lt_16 e.mode
  have hLsdaLt : boolBit e.hasLsda < 2 := boolBit_lt_2 e.hasLsda
  have hStartLt : boolBit e.isNotFunctionStart < 2 :=
    boolBit_lt_2 e.isNotFunctionStart
  have hPersEq : persShift = 16 * modeShift := rfl
  have hLsdaEq : lsdaShift = 4 * persShift := rfl
  have hStartEq : startShift = 2 * lsdaShift := rfl
  have hFactorStart :
      encodeCompactWord e =
        (e.payload + e.mode.toCode * modeShift + e.personalityIdx * persShift +
          boolBit e.hasLsda * lsdaShift) +
        boolBit e.isNotFunctionStart * startShift := rfl
  have hFactorLsda :
      encodeCompactWord e =
        (e.payload + e.mode.toCode * modeShift + e.personalityIdx * persShift) +
          (boolBit e.hasLsda + boolBit e.isNotFunctionStart * 2) * lsdaShift := by
    rw [hFactorStart, hStartEq, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul]
  have hFactorPers :
      encodeCompactWord e =
        (e.payload + e.mode.toCode * modeShift) +
          (e.personalityIdx +
            (boolBit e.hasLsda + boolBit e.isNotFunctionStart * 2) * 4) *
            persShift := by
    rw [hFactorLsda, hLsdaEq, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul]
  have hFactorMode :
      encodeCompactWord e =
        e.payload +
          (e.mode.toCode +
            (e.personalityIdx +
              (boolBit e.hasLsda + boolBit e.isNotFunctionStart * 2) * 4) *
              16) * modeShift := by
    rw [hFactorPers, hPersEq, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul]
  have hPayMode : e.payload < modeShift := hPay
  have hModPay : Nat.mod (encodeCompactWord e) payloadMod = e.payload := by
    change Nat.mod (encodeCompactWord e) modeShift = e.payload
    rw [hFactorMode, nat_mod_add_mul_right, nat_mod_eq_of_lt hPayMode]
  have hDivMode :
      Nat.div (encodeCompactWord e) modeShift =
        e.mode.toCode +
          (e.personalityIdx +
            (boolBit e.hasLsda + boolBit e.isNotFunctionStart * 2) * 4) * 16 := by
    rw [hFactorMode, nat_div_add_mul_right modeShift_pos,
        nat_div_eq_of_lt hPayMode, Nat.zero_add]
  have hModMode : Nat.mod (Nat.div (encodeCompactWord e) modeShift) 16 = e.mode.toCode := by
    rw [hDivMode, nat_mod_add_mul_right, nat_mod_eq_of_lt hModeLt]
  have hLowPersLt : e.payload + e.mode.toCode * modeShift < persShift := by
    have hModeLe : e.mode.toCode ≤ 15 := Nat.le_of_lt_succ hModeLt
    have hMulLe : e.mode.toCode * modeShift ≤ 15 * modeShift :=
      Nat.mul_le_mul_right modeShift hModeLe
    have hBound : modeShift + 15 * modeShift = persShift := by
      rw [nat_add_mul_succ_eq 15 modeShift]; rfl
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hPay (e.mode.toCode * modeShift))
      (by rw [← hBound]; exact Nat.add_le_add_left hMulLe modeShift)
  have hDivPers :
      Nat.div (encodeCompactWord e) persShift =
        e.personalityIdx +
          (boolBit e.hasLsda + boolBit e.isNotFunctionStart * 2) * 4 := by
    rw [hFactorPers, nat_div_add_mul_right persShift_pos,
        nat_div_eq_of_lt hLowPersLt, Nat.zero_add]
  have hModPers : Nat.mod (Nat.div (encodeCompactWord e) persShift) 4 = e.personalityIdx := by
    rw [hDivPers, nat_mod_add_mul_right, nat_mod_eq_of_lt hPers]
  have hLowLsdaLt :
      e.payload + e.mode.toCode * modeShift + e.personalityIdx * persShift <
        lsdaShift := by
    have hPersLe : e.personalityIdx ≤ 3 := Nat.le_of_lt_succ hPers
    have hMulLe : e.personalityIdx * persShift ≤ 3 * persShift :=
      Nat.mul_le_mul_right persShift hPersLe
    have hBound : persShift + 3 * persShift = lsdaShift := by
      rw [nat_add_mul_succ_eq 3 persShift]; rfl
    exact Nat.lt_of_lt_of_le
      (Nat.add_lt_add_right hLowPersLt (e.personalityIdx * persShift))
      (by rw [← hBound]; exact Nat.add_le_add_left hMulLe persShift)
  have hDivLsda :
      Nat.div (encodeCompactWord e) lsdaShift =
        boolBit e.hasLsda + boolBit e.isNotFunctionStart * 2 := by
    rw [hFactorLsda, nat_div_add_mul_right lsdaShift_pos,
        nat_div_eq_of_lt hLowLsdaLt, Nat.zero_add]
  have hModLsda : Nat.mod (Nat.div (encodeCompactWord e) lsdaShift) 2 = boolBit e.hasLsda := by
    rw [hDivLsda, nat_mod_add_mul_right, nat_mod_eq_of_lt hLsdaLt]
  have hLowStartLt :
      e.payload + e.mode.toCode * modeShift + e.personalityIdx * persShift +
        boolBit e.hasLsda * lsdaShift < startShift := by
    have hLsdaLe : boolBit e.hasLsda ≤ 1 := Nat.le_of_lt_succ hLsdaLt
    have hMulLe : boolBit e.hasLsda * lsdaShift ≤ 1 * lsdaShift :=
      Nat.mul_le_mul_right lsdaShift hLsdaLe
    have hBound : lsdaShift + 1 * lsdaShift = startShift := by
      rw [nat_add_mul_succ_eq 1 lsdaShift]; rfl
    exact Nat.lt_of_lt_of_le
      (Nat.add_lt_add_right hLowLsdaLt (boolBit e.hasLsda * lsdaShift))
      (by rw [← hBound]; exact Nat.add_le_add_left hMulLe lsdaShift)
  have hW32 : encodeCompactWord e < word32Mod := by
    have hStartLe : boolBit e.isNotFunctionStart ≤ 1 := Nat.le_of_lt_succ hStartLt
    have hMulLe : boolBit e.isNotFunctionStart * startShift ≤ 1 * startShift :=
      Nat.mul_le_mul_right startShift hStartLe
    have hBound : startShift + 1 * startShift = word32Mod := by
      rw [nat_add_mul_succ_eq 1 startShift]; rfl
    exact Nat.lt_of_lt_of_le
      (Nat.add_lt_add_right hLowStartLt (boolBit e.isNotFunctionStart * startShift))
      (by rw [← hBound]; exact Nat.add_le_add_left hMulLe startShift)
  have hDivStart :
      Nat.div (encodeCompactWord e) startShift = boolBit e.isNotFunctionStart := by
    rw [hFactorStart, nat_div_add_mul_right startShift_pos,
        nat_div_eq_of_lt hLowStartLt, Nat.zero_add]
  have hModStart :
      Nat.mod (Nat.div (encodeCompactWord e) startShift) 2 =
        boolBit e.isNotFunctionStart := by
    rw [hDivStart, nat_mod_eq_of_lt hStartLt]
  exact decodeCompactWord_eq_of_fields hW32 hModPay hModMode hModPers hModLsda hModStart

/-! ## 2. Compact Unwind Frame Recovery and DWARF Fallback -/

/-- Machine snapshot for x86-64 Darwin compact unwind recovery (stack memory
`mem`, text-section `codeMem` storing the 32-bit `subq` immediate for
`UNWIND_X86_64_MODE_STACK_IND`, and current function start address `funcStart`).
 -/
structure CompactMachineState where
  rsp : Nat
  rbp : Nat
  funcStart : Nat
  mem : Nat → Nat
  codeMem : Nat → Nat

/-- Outcome of one Darwin compact unwind step. -/
inductive CompactUnwindOutcome where
  | unwound (callerRsp callerRbp callerRa : Nat)
  | delegateDwarf (dwarfFdeOffset : Nat)
  | cantUnwind

/-- Extracts the 8-bit stack-size field (in 8-byte words, including the return
address slot) from a `framelessImmed` payload (`bits [23:16]`). -/
@[expose] def framelessStackWords (payload : Nat) : Nat :=
  Nat.mod (Nat.div payload 65536) 256

/-- Extracts the 8-bit prologue `subq $imm32, %rsp` offset field from a
`framelessIndirect` payload (`bits [23:16]`). -/
@[expose] def framelessIndSubOffset (payload : Nat) : Nat :=
  Nat.mod (Nat.div payload 65536) 256

/-- Extracts the 3-bit `stackAdjust` field (in 8-byte words) from a
`framelessIndirect` payload (`bits [15:13]`). -/
@[expose] def framelessIndStackAdjust (payload : Nat) : Nat :=
  Nat.mod (Nat.div payload 8192) 8

/-- Extracts the 13-bit saved-register field (`regCount` bits `[12:10]` plus
register permutation bits `[9:0]`) from a frameless payload (`bits [12:0]`). -/
@[expose] def framelessSavedRegBits (payload : Nat) : Nat :=
  Nat.mod payload 8192

/-- Executes one Darwin compact unwind step from a decoded `CompactEncoding`.
Fails closed to `.cantUnwind` when `enc.payload ≥ 2^24` (`payloadMod`), when
reserved `framelessImmed` bits `[15:13]` (`framelessIndStackAdjust`) are
non-zero, or when unsupported saved-register bitfields are non-zero
(`enc.payload ≠ 0` in `.rbpFrame`, or `framelessSavedRegBits ≠ 0` in
`.framelessImmed`/`.framelessIndirect`). -/
@[expose] def unwindCompactFrame (enc : CompactEncoding)
    (st : CompactMachineState) : CompactUnwindOutcome :=
  match Nat.blt enc.payload payloadMod with
  | false => .cantUnwind
  | true =>
    match enc.mode with
    | .none_ => .cantUnwind
    | .rbpFrame =>
      match Nat.beq enc.payload 0 with
      | false => .cantUnwind
      | true =>
        .unwound (st.rbp + 16) (st.mem st.rbp) (st.mem (st.rbp + 8))
    | .framelessImmed =>
      match Nat.beq (framelessSavedRegBits enc.payload) 0 &&
            Nat.beq (framelessIndStackAdjust enc.payload) 0 with
      | false => .cantUnwind
      | true =>
        let words := framelessStackWords enc.payload
        match Nat.beq words 0 with
        | true => .cantUnwind
        | false =>
          let stackBytes := words * 8
          .unwound (st.rsp + stackBytes) st.rbp (st.mem (st.rsp + stackBytes - 8))
    | .framelessIndirect =>
      match Nat.beq (framelessSavedRegBits enc.payload) 0 with
      | false => .cantUnwind
      | true =>
        let subOff := framelessIndSubOffset enc.payload
        let adjWords := framelessIndStackAdjust enc.payload
        let totalBytes := st.codeMem (st.funcStart + subOff) + adjWords * 8
        match Nat.blt totalBytes 8 with
        | true => .cantUnwind
        | false =>
          .unwound (st.rsp + totalBytes) st.rbp (st.mem (st.rsp + totalBytes - 8))
    | .dwarfFallback =>
      .delegateDwarf enc.payload

/-- Standard frame-pointer prologue (`push rbp; mov rbp, rsp`) with zero extra
saved-register payload (`enc.payload = 0`) is inverted by
`CompactMode.rbpFrame`, recovering exact caller `rsp`, `rbp`, and return
address. -/
theorem compact_rbpFrame_restores_caller
    (callerRsp callerRbp callerRa : Nat) (hGe : 16 ≤ callerRsp)
    (st : CompactMachineState) (enc : CompactEncoding)
    (hMode : enc.mode = .rbpFrame)
    (hNoSaved : enc.payload = 0)
    (hRbp : st.rbp = callerRsp - 16)
    (hSavedRbp : st.mem (callerRsp - 16) = callerRbp)
    (hSavedRa : st.mem (callerRsp - 8) = callerRa) :
    unwindCompactFrame enc st = .unwound callerRsp callerRbp callerRa := by
  have h8Le : 8 ≤ callerRsp := Nat.le_trans (by decide : 8 ≤ 16) hGe
  have hPlus8 : (callerRsp - 16) + 8 = callerRsp - 8 := by
    have hStep : ((callerRsp - 16) + 8) + 8 = (callerRsp - 8) + 8 := by
      rw [Nat.add_assoc, Nat.sub_add_cancel hGe, Nat.sub_add_cancel h8Le]
    exact Nat.add_right_cancel hStep
  have h0Lt : Nat.blt 0 payloadMod = true := rfl
  dsimp only [unwindCompactFrame]
  rw [hNoSaved, h0Lt, hMode]
  dsimp only
  rw [hRbp, Nat.sub_add_cancel hGe, hSavedRbp, hPlus8, hSavedRa]

/-- `UNWIND_X86_64_MODE_STACK_IMMD` recovery: when `words > 0`
(`stackBytes = words * 8`, which includes the 8-byte return address at
`[callerRsp - 8]`), `enc.payload < payloadMod`,
`framelessSavedRegBits enc.payload = 0`, and
`framelessIndStackAdjust enc.payload = 0`, `framelessImmed` recovers exact
`callerRsp`, `st.rbp`, and `callerRa`. -/
theorem compact_framelessImmed_restores_caller
    (callerRsp callerRa words : Nat) (hPos : 0 < words)
    (hGe : words * 8 ≤ callerRsp)
    (st : CompactMachineState) (enc : CompactEncoding)
    (hPayLt : Nat.blt enc.payload payloadMod = true)
    (hMode : enc.mode = .framelessImmed)
    (hNoSaved : framelessSavedRegBits enc.payload = 0)
    (hNoRsvd : framelessIndStackAdjust enc.payload = 0)
    (hWords : framelessStackWords enc.payload = words)
    (hRsp : st.rsp = callerRsp - words * 8)
    (hSavedRa : st.mem (callerRsp - 8) = callerRa) :
    unwindCompactFrame enc st = .unwound callerRsp st.rbp callerRa := by
  have hNe0 : Nat.beq words 0 = false := by
    cases words with
    | zero => exact False.elim (Nat.lt_irrefl 0 hPos)
    | succ _ => rfl
  have h00 : (Nat.beq 0 0 && Nat.beq 0 0) = true := rfl
  dsimp only [unwindCompactFrame]
  rw [hPayLt, hMode]
  dsimp only
  rw [hNoSaved, hNoRsvd, h00]
  dsimp only
  rw [hWords, hNe0]
  dsimp only
  rw [hRsp, Nat.sub_add_cancel hGe, hSavedRa]

/-- `UNWIND_X86_64_MODE_STACK_IND` recovery: reading the prologue `subq`
immediate from `st.codeMem (st.funcStart + subOff)` plus `adjWords * 8`
(`totalBytes ≥ 8`) with `enc.payload < payloadMod` and
`framelessSavedRegBits enc.payload = 0` recovers exact `callerRsp`, `st.rbp`,
and `callerRa`. -/
theorem compact_framelessIndirect_restores_caller
    (callerRsp callerRa totalBytes : Nat)
    (hGe8 : 8 ≤ totalBytes) (hGeSp : totalBytes ≤ callerRsp)
    (st : CompactMachineState) (enc : CompactEncoding)
    (hPayLt : Nat.blt enc.payload payloadMod = true)
    (hMode : enc.mode = .framelessIndirect)
    (hNoSaved : framelessSavedRegBits enc.payload = 0)
    (hTotal :
      st.codeMem (st.funcStart + framelessIndSubOffset enc.payload) +
        framelessIndStackAdjust enc.payload * 8 = totalBytes)
    (hRsp : st.rsp = callerRsp - totalBytes)
    (hSavedRa : st.mem (callerRsp - 8) = callerRa) :
    unwindCompactFrame enc st = .unwound callerRsp st.rbp callerRa := by
  have hNotLt8 : Nat.blt totalBytes 8 = false :=
    (nat_blt_false_iff totalBytes 8).2 hGe8
  dsimp only [unwindCompactFrame]
  rw [hPayLt, hMode]
  dsimp only
  rw [hNoSaved]
  dsimp only
  rw [hTotal, hNotLt8]
  dsimp only
  rw [hRsp, Nat.sub_add_cancel hGeSp, hSavedRa]

/-- `CompactMode.dwarfFallback` never fabricates a frame and delegates
deterministically to `.eh_frame` at `enc.payload` when
`enc.payload < payloadMod`. -/
theorem compact_dwarfFallback_delegates (enc : CompactEncoding)
    (st : CompactMachineState)
    (hPayLt : Nat.blt enc.payload payloadMod = true)
    (hMode : enc.mode = .dwarfFallback) :
    unwindCompactFrame enc st = .delegateDwarf enc.payload := by
  dsimp only [unwindCompactFrame]
  rw [hPayLt, hMode]

end Anneal.CallStackUnwind.CompactUnwind

end
