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
public import Anneal.ElfX86.PrefixDecode

@[expose] public section

namespace Anneal.ElfX86.AtomicsDecode

open Anneal.ElfX86

/-!
# x86-64 Atomic, Fence, and Hint Decoder (`AtomicsDecode`)

Pass-1-pure (`prelude` + `Init.*` + `Anneal.ElfX86.PrefixDecode`, zero
`sorry`) atomic/fence/hint extension composing behind
`Anneal.ElfX86.PrefixDecode.decodeOne` without altering any bundle-pinned file:

1. **Barriers & Spin Hints:** `F3 90` (`PAUSE`), `0F AE /5` (`LFENCE`),
   `0F AE /6` (`MFENCE`), `0F AE /7` (`SFENCE`).
2. **Compare-and-Swap & Exchange Atomics:** `0F B0`/`B1` (`[LOCK] CMPXCHG`),
   `0F C7 /1` (`[LOCK] CMPXCHG8B`/`CMPXCHG16B`), `0F C0`/`C1` (`[LOCK] XADD`),
   and `86`/`87` (`XCHG r/m, r` with implicit lock on memory operands).
3. **`Arc` / Bitops / Negation Atomics:** `FE`/`FF /0`/`/1` (`[LOCK] INC`/
   `DEC`), `0F BA /5`/`/6`/`/7` & `0F AB`/`B3`/`BB` (`[LOCK] BTS`/`BTR`/`BTC`),
   and `F6 /2`/`/3` (8-bit `[LOCK] NOT`/`NEG`; 16/32/64-bit `F7 /2`/`/3` and
   `81`/`83` `LOCK OR`/`ADD` are decoded directly by baseline `PrefixDecode`).
4. **Enforces Architectural Invariants:** Preserves the 16-byte fetch window,
   15-byte `#GP(0)` instruction-length bound, `LOCK`-on-register `#UD`
   rejection, and `LOCK + F2/F3` HLE prefix-conflict rejection.
-/

/-! ## 1. Extended Atomic / Fence / Hint AST -/

/-- Bit-test-and-modify operation kinds (`0F BA /5..7`, `0F AB/B3/BB`). -/
inductive BitTestOp where
  | bts | btr | btc

def BitTestOp.toNat : BitTestOp → Nat
  | .bts => 0 | .btr => 1 | .btc => 2

def BitTestOp.beq (a b : BitTestOp) : Bool :=
  Nat.beq a.toNat b.toNat

/-- Source operand of a bit-test-and-modify RMW instruction. -/
inductive BitIndexSrc where
  | imm8 (bit : Nat)
  | reg (r : Gpr)

def BitIndexSrc.beq (a b : BitIndexSrc) : Bool :=
  match a, b with
  | .imm8 x, .imm8 y => Nat.beq x y
  | .reg r1, .reg r2 => Gpr.beq r1 r2
  | _, _ => false

/-- x86-64 instruction AST extending `DecodedInsn` with fences, `PAUSE`, and
hardware RMWs not present in the bundle-pinned baseline decoder. -/
inductive AtomicX86Insn where
  | baseline (ins : DecodedInsn)
  | pause
  | lfence
  | mfence
  | sfence
  | cmpxchg (width : Nat) (locked : Bool) (dst : GpOpnd) (src : GpOpnd)
  | cmpxchg8b (locked : Bool) (dst : MemAddr)
  | cmpxchg16b (locked : Bool) (dst : MemAddr)
  | xadd (width : Nat) (locked : Bool) (dst : GpOpnd) (src : GpOpnd)
  | xchgRm (width : Nat) (locked : Bool) (dst : GpOpnd) (src : GpOpnd)
  | incDec (width : Nat) (isDec locked : Bool) (dst : GpOpnd)
  | bitTestMod (sz : OpSize) (op : BitTestOp) (locked : Bool)
      (dst : GpOpnd) (bit : BitIndexSrc)
  | notNeg8 (isNeg locked : Bool) (dst : GpOpnd)

def AtomicX86Insn.beq (a b : AtomicX86Insn) : Bool :=
  match a, b with
  | .baseline i1, .baseline i2 => DecodedInsn.beq i1 i2
  | .pause, .pause => true
  | .lfence, .lfence => true
  | .mfence, .mfence => true
  | .sfence, .sfence => true
  | .cmpxchg w1 l1 d1 s1, .cmpxchg w2 l2 d2 s2 =>
    Nat.beq w1 w2 && (l1 == l2) && GpOpnd.beq d1 d2 && GpOpnd.beq s1 s2
  | .cmpxchg8b l1 m1, .cmpxchg8b l2 m2 =>
    (l1 == l2) && MemAddr.beq m1 m2
  | .cmpxchg16b l1 m1, .cmpxchg16b l2 m2 =>
    (l1 == l2) && MemAddr.beq m1 m2
  | .xadd w1 l1 d1 s1, .xadd w2 l2 d2 s2 =>
    Nat.beq w1 w2 && (l1 == l2) && GpOpnd.beq d1 d2 && GpOpnd.beq s1 s2
  | .xchgRm w1 l1 d1 s1, .xchgRm w2 l2 d2 s2 =>
    Nat.beq w1 w2 && (l1 == l2) && GpOpnd.beq d1 d2 && GpOpnd.beq s1 s2
  | .incDec w1 d1 l1 dst1, .incDec w2 d2 l2 dst2 =>
    Nat.beq w1 w2 && (d1 == d2) && (l1 == l2) && GpOpnd.beq dst1 dst2
  | .bitTestMod sz1 op1 l1 d1 b1, .bitTestMod sz2 op2 l2 d2 b2 =>
    Nat.beq (opSizeToNat sz1) (opSizeToNat sz2) &&
    BitTestOp.beq op1 op2 && (l1 == l2) &&
    GpOpnd.beq d1 d2 && BitIndexSrc.beq b1 b2
  | .notNeg8 n1 l1 d1, .notNeg8 n2 l2 d2 =>
    (n1 == n2) && (l1 == l2) && GpOpnd.beq d1 d2
  | _, _ => false

/-- True iff `dst` is a memory operand. -/
def gpOpndIsMem : GpOpnd → Bool
  | .mem _ => true
  | _ => false

/-- True iff `ins` guarantees an x86-TSO drain / full ordering barrier:
`MFENCE`, `XCHG` with a memory operand (implicit lock), or any `LOCK`-prefixed
memory RMW (`CMPXCHG*`, `XADD`, `LOCK INC/DEC`, `LOCK BTS/BTR/BTC`, `LOCK OR`,
`LOCK NOT/NEG`, etc.). -/
def AtomicX86Insn.isTsoSerializing : AtomicX86Insn → Bool
  | .mfence => true
  | .pause | .lfence | .sfence => false
  | .cmpxchg _ locked dst _ => locked && gpOpndIsMem dst
  | .cmpxchg8b locked _ => locked
  | .cmpxchg16b locked _ => locked
  | .xadd _ locked dst _ => locked && gpOpndIsMem dst
  | .xchgRm _ locked dst _ => gpOpndIsMem dst && locked
  | .incDec _ _ locked dst => locked && gpOpndIsMem dst
  | .bitTestMod _ _ locked dst _ => locked && gpOpndIsMem dst
  | .notNeg8 _ locked dst => locked && gpOpndIsMem dst
  | .baseline ins =>
    match ins with
    | .aluRmReg _ locked _ dst _ => locked && gpOpndIsMem dst
    | .aluRmImm _ locked _ dst _ => locked && gpOpndIsMem dst
    | .notRm _ locked dst => locked && gpOpndIsMem dst
    | .negRm _ locked dst => locked && gpOpndIsMem dst
    | _ => false

/-- Recognizes LLVM's stack-probe idempotent RMW fence lowering
(`lock orl $0, disp(%rsp)` with no segment override), covering result-live and
result-dead variants. -/
def AtomicX86Insn.isLockOrStackProbe : AtomicX86Insn → Bool
  | .baseline (.aluRmImm .s32 true .or
      (.mem (.gpr none false (some .rsp) none _)) imm) =>
    imm == 0
  | _ => false

/-! ## 2. Extension Decoder Over `Anneal.ElfX86.PrefixDecode` -/

/-- Resolve an 8-bit GP register or memory operand, rejecting `LOCK` on
non-memory register operands (`#UD`). -/
def resolveGpByteOrLockedMem (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (hasLock : Bool) (insnEnd : Nat)
    (hasActiveRex : Bool) (rm : RawRm) : Option GpOpnd :=
  if hasLock then
    match resolveMemAddr cfg relocs insnEnd rm with
    | some m => some (.mem m)
    | none => none
  else
    resolveGpByteOpnd cfg relocs insnEnd hasActiveRex rm

/-- Decode the `0x0F` atomic/fence escape extension after `scanPrefixes`. -/
def decodeAtomicEsc0F (cfg : DecodeConfig) (relocs : List PcRelReloc)
    (pfx : PrefixState) (insnPos : Nat) (after0F : List UInt8) :
    Option (AtomicX86Insn × Nat) :=
  match after0F with
  | [] => none
  | opc2 :: rest2 =>
    if pfx.hasRepConflict || pfx.hasLockRepHle ||
       !RepPrefix.beq pfx.rep .none then none
    else
      let o2 := opc2.toNat
      let rBit := rexR pfx.rex
      let xBit := rexX pfx.rex
      let bBit := rexB pfx.rex
      let sz := opSizeOf pfx
      match parseModRm (insnPos + pfx.count + 2) pfx.segOverride pfx.has67
          rBit xBit bBit rest2 with
      | none => none
      | some (regIdx, rm, mlen, postMrm) =>
        let len2 := pfx.count + 2 + mlen
        let regG := gprOfNat regIdx
        let hasRex := pfx.rex.isSome
        if Nat.beq o2 0xAE then
          if pfx.hasLock || pfx.has66 || pfx.segOverride.isSome ||
             pfx.has67 then none
          else match rm with
          | .reg r =>
            if Nat.beq r 0 && Nat.beq regIdx 5 then some (.lfence, len2)
            else if Nat.beq r 0 && Nat.beq regIdx 6 then some (.mfence, len2)
            else if Nat.beq r 0 && Nat.beq regIdx 7 then some (.sfence, len2)
            else none
          | _ => none
        else if Nat.beq o2 0xB0 then
          if pfx.has66 || rexW pfx.rex then none
          else match resolveGpByteOrLockedMem cfg relocs pfx.hasLock
                (insnPos + len2) hasRex rm,
              resolveGpByteOpnd cfg relocs (insnPos + len2) hasRex
                (.reg regIdx) with
          | some d, some s => some (.cmpxchg 1 pfx.hasLock d s, len2)
          | _, _ => none
        else if Nat.beq o2 0xB1 then
          match resolveGpOrLockedMem cfg relocs pfx.hasLock
              (insnPos + len2) rm with
          | some d =>
            some (.cmpxchg sz.byteWidth pfx.hasLock d (.reg regG), len2)
          | none => none
        else if Nat.beq o2 0xC7 then
          if pfx.has66 || !Nat.beq (Nat.mod regIdx 8) 1 || rBit then none
          else match resolveMemAddr cfg relocs (insnPos + len2) rm with
          | some m =>
            if rexW pfx.rex then some (.cmpxchg16b pfx.hasLock m, len2)
            else some (.cmpxchg8b pfx.hasLock m, len2)
          | none => none
        else if Nat.beq o2 0xC0 then
          if pfx.has66 || rexW pfx.rex then none
          else match resolveGpByteOrLockedMem cfg relocs pfx.hasLock
                (insnPos + len2) hasRex rm,
              resolveGpByteOpnd cfg relocs (insnPos + len2) hasRex
                (.reg regIdx) with
          | some d, some s => some (.xadd 1 pfx.hasLock d s, len2)
          | _, _ => none
        else if Nat.beq o2 0xC1 then
          match resolveGpOrLockedMem cfg relocs pfx.hasLock
              (insnPos + len2) rm with
          | some d => some (.xadd sz.byteWidth pfx.hasLock d (.reg regG), len2)
          | none => none
        else if Nat.beq o2 0xBA then
          let ext := Nat.mod regIdx 8
          let bopOpt : Option BitTestOp :=
            if Nat.beq ext 5 then some .bts
            else if Nat.beq ext 6 then some .btr
            else if Nat.beq ext 7 then some .btc
            else none
          match bopOpt, postMrm with
          | some bop, immB :: _ =>
            let lenImm := len2 + 1
            match resolveGpOrLockedMem cfg relocs pfx.hasLock
                (insnPos + lenImm) rm with
            | some d =>
              some (.bitTestMod sz bop pfx.hasLock d (.imm8 immB.toNat), lenImm)
            | none => none
          | _, _ => none
        else if Nat.beq o2 0xAB || Nat.beq o2 0xB3 || Nat.beq o2 0xBB then
          let bop : BitTestOp :=
            if Nat.beq o2 0xAB then .bts
            else if Nat.beq o2 0xB3 then .btr
            else .btc
          match resolveGpOrLockedMem cfg relocs pfx.hasLock
              (insnPos + len2) rm with
          | some d => some (.bitTestMod sz bop pfx.hasLock d (.reg regG), len2)
          | none => none
        else
          none

/-- Decode atomic/fence/hint extension instructions not handled by baseline
`PrefixDecode.decodeOne`, before enforcing the 15-byte `#GP(0)` cap. -/
def decodeAtomicRaw (cfg : DecodeConfig) (relocs : List PcRelReloc)
    (insnPos : Nat) (window : List UInt8) : Option (AtomicX86Insn × Nat) :=
  let (pfx, rem) := scanPrefixes 16 PrefixState.empty window
  if Nat.ble 16 pfx.count || pfx.hasLockRepHle || pfx.hasRepConflict then none
  else
    match rem with
    | [] => none
    | opc :: afterOpc =>
      let o := opc.toNat
      if Nat.beq o 0x90 then
        if pfx.isCanonicalSingleF3 then some (.pause, 2) else none
      else if Nat.beq o 0x0F then
        decodeAtomicEsc0F cfg relocs pfx insnPos afterOpc
      else if !RepPrefix.beq pfx.rep .none then
        none
      else
        let rBit := rexR pfx.rex
        let xBit := rexX pfx.rex
        let bBit := rexB pfx.rex
        let sz := opSizeOf pfx
        let hasRex := pfx.rex.isSome
        match parseModRm (insnPos + pfx.count + 1) pfx.segOverride pfx.has67
            rBit xBit bBit afterOpc with
        | none => none
        | some (regIdx, rm, mlen, _) =>
          let len1 := pfx.count + 1 + mlen
          let reg3 := Nat.mod regIdx 8
          let regG := gprOfNat regIdx
          if Nat.beq o 0x86 then
            if pfx.has66 || rexW pfx.rex then none
            else match resolveGpByteOrLockedMem cfg relocs pfx.hasLock
                  (insnPos + len1) hasRex rm,
                resolveGpByteOpnd cfg relocs (insnPos + len1) hasRex
                  (.reg regIdx) with
            | some d, some s =>
              some (.xchgRm 1 (pfx.hasLock || gpOpndIsMem d) d s, len1)
            | _, _ => none
          else if Nat.beq o 0x87 then
            match resolveGpOrLockedMem cfg relocs pfx.hasLock
                (insnPos + len1) rm with
            | some d =>
              some (.xchgRm sz.byteWidth (pfx.hasLock || gpOpndIsMem d) d
                (.reg regG), len1)
            | none => none
          else if Nat.beq o 0xFE then
            if pfx.has66 || rexW pfx.rex || !(Nat.beq reg3 0 || Nat.beq reg3 1)
            then none
            else match resolveGpByteOrLockedMem cfg relocs pfx.hasLock
                  (insnPos + len1) hasRex rm with
            | some d => some (.incDec 1 (Nat.beq reg3 1) pfx.hasLock d, len1)
            | none => none
          else if Nat.beq o 0xFF then
            if !(Nat.beq reg3 0 || Nat.beq reg3 1) then none
            else match resolveGpOrLockedMem cfg relocs pfx.hasLock
                  (insnPos + len1) rm with
            | some d =>
              some (.incDec sz.byteWidth (Nat.beq reg3 1) pfx.hasLock d, len1)
            | none => none
          else if Nat.beq o 0xF6 then
            if pfx.has66 || rexW pfx.rex || !(Nat.beq reg3 2 || Nat.beq reg3 3)
            then none
            else match resolveGpByteOrLockedMem cfg relocs pfx.hasLock
                  (insnPos + len1) hasRex rm with
            | some d => some (.notNeg8 (Nat.beq reg3 3) pfx.hasLock d, len1)
            | none => none
          else
            none

/-- Total extended x86-64 single-instruction decoder: checks baseline
`PrefixDecode.decodeOne` first, then atomic/fence/hint extension, strictly
preserving the 16-byte fetch window and 15-byte `#GP(0)` length limit. -/
def decodeOneWithAtomics (cfg : DecodeConfig) (relocs : List PcRelReloc)
    (pos : Nat) (bs : List UInt8) : Option (AtomicX86Insn × Nat) :=
  match Anneal.ElfX86.decodeOne cfg relocs pos bs with
  | some (ins, len) => some (.baseline ins, len)
  | none =>
    let win := listTake 16 bs
    match decodeAtomicRaw cfg relocs pos win with
    | none => none
    | some (ins, len) =>
      if Nat.ble 1 len && Nat.ble len 15 && Nat.ble len win.length then
        some (ins, len)
      else none

/-- Total `@Nat.rec` extended x86-64 byte-stream decoder producing
`(offset, len, insn)`. -/
def decodeStreamWithAtomicsFuel (cfg : DecodeConfig) (relocs : List PcRelReloc)
    (fuel pos : Nat) (bs : List UInt8) :
    Option (List (Nat × Nat × AtomicX86Insn)) :=
  @Nat.rec
    (fun _ => Nat → List UInt8 → Option (List (Nat × Nat × AtomicX86Insn)))
    (fun _ rem =>
      match rem with
      | [] => some []
      | _ => none)
    (fun _ ih curPos rem =>
      match rem with
      | [] => some []
      | _ =>
        match decodeOneWithAtomics cfg relocs curPos rem with
        | none => none
        | some (ins, len) =>
          match ih (curPos + len) (listDrop len rem) with
          | none => none
          | some rest => some ((curPos, len, ins) :: rest))
    fuel pos bs

/-- Stream decoder using the input byte list length as fuel. -/
def decodeStreamWithAtomics (cfg : DecodeConfig) (relocs : List PcRelReloc)
    (bs : List UInt8) : Option (List (Nat × Nat × AtomicX86Insn)) :=
  decodeStreamWithAtomicsFuel cfg relocs bs.length 0 bs

/-! ## 3. Structural Decoder & Preservation Theorems -/

private theorem bandLeftA {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

private theorem bandRightA {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

private theorem iteBoolTrueA {α : Type} {b : Bool} {t e : α}
    (hb : b = true) : (if b then t else e) = t := by
  subst hb
  rfl

private theorem iteBoolFalseA {α : Type} {b : Bool} {t e : α}
    (hb : b = false) : (if b then t else e) = e := by
  subst hb
  rfl

private theorem listTake_idempA {α : Type} (n : Nat) :
    ∀ (xs : List α), listTake n (listTake n xs) = listTake n xs := by
  induction n with
  | zero =>
    intro xs
    rfl
  | succ k ih =>
    intro xs
    cases xs with
    | nil => rfl
    | cons x tl =>
      dsimp only [listTake]
      exact congrArg (List.cons x) (ih tl)

/-- `decodeOneWithAtomics` is functional and deterministic. -/
theorem decodeOneWithAtomics_deterministic (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (pos : Nat) (bs : List UInt8)
    (a b : AtomicX86Insn × Nat)
    (ha : decodeOneWithAtomics cfg relocs pos bs = some a)
    (hb : decodeOneWithAtomics cfg relocs pos bs = some b) : a = b := by
  rw [ha] at hb
  exact Option.some.inj hb

/-- `decodeOneWithAtomics` strictly preserves all baseline `PrefixDecode`
decodings. -/
theorem decodeOneWithAtomics_extends_baseline (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (pos : Nat) (bs : List UInt8)
    (ins : DecodedInsn) (len : Nat)
    (h : Anneal.ElfX86.decodeOne cfg relocs pos bs = some (ins, len)) :
    decodeOneWithAtomics cfg relocs pos bs = some (.baseline ins, len) := by
  dsimp only [decodeOneWithAtomics]
  rw [h]

/-- Every successful `decodeOneWithAtomics` obeys `1 ≤ len ∧ len ≤ 15`
(`#GP(0)` instruction-length bound). -/
theorem decodeOneWithAtomics_len_bounds (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (pos : Nat) (bs : List UInt8)
    (ins : AtomicX86Insn) (len : Nat)
    (h : decodeOneWithAtomics cfg relocs pos bs = some (ins, len)) :
    1 ≤ len ∧ len ≤ 15 := by
  dsimp only [decodeOneWithAtomics] at h
  cases hBase : Anneal.ElfX86.decodeOne cfg relocs pos bs with
  | some p =>
    rw [hBase] at h
    cases p with
    | mk insB lenB =>
      injection h with hPair
      have hLenEq : lenB = len := congrArg Prod.snd hPair
      subst hLenEq
      exact decodeOne_len_bounds cfg relocs pos bs insB lenB hBase
  | none =>
    rw [hBase] at h
    cases hRaw : decodeAtomicRaw cfg relocs pos (listTake 16 bs) with
    | none =>
      rw [hRaw] at h
      nomatch h
    | some p =>
      rw [hRaw] at h
      cases p with
      | mk insA lenA =>
        dsimp only at h
        cases hCond :
            (Nat.ble 1 lenA && Nat.ble lenA 15 &&
              Nat.ble lenA (listTake 16 bs).length) with
        | false =>
          rw [iteBoolFalseA hCond] at h
          nomatch h
        | true =>
          rw [iteBoolTrueA hCond] at h
          injection h with hPair
          have hLenEq : lenA = len := congrArg Prod.snd hPair
          subst hLenEq
          have h12 : (Nat.ble 1 lenA && Nat.ble lenA 15) = true :=
            bandLeftA hCond
          exact ⟨Nat.le_of_ble_eq_true (bandLeftA h12),
                 Nat.le_of_ble_eq_true (bandRightA h12)⟩

/-- `decodeOneWithAtomics` inspects at most the 16-byte fetch window
`listTake 16 bs`. -/
theorem decodeOneWithAtomics_window_local (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (pos : Nat) (bs : List UInt8) :
    decodeOneWithAtomics cfg relocs pos (listTake 16 bs) =
      decodeOneWithAtomics cfg relocs pos bs := by
  dsimp only [decodeOneWithAtomics, Anneal.ElfX86.decodeOne]
  rw [listTake_idempA 16 bs]

end Anneal.ElfX86.AtomicsDecode

end
