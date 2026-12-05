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
public import Init.Data.UInt.BasicAux
public import Init.Data.Int.Basic
public import Anneal.ElfX86.PrefixDecode
public import Anneal.ElfX86.DeadFlagAndSfi
public import Anneal.ElfX86.WordSimd
public import Anneal.ElfX86.BoundedLoopCert

public section
namespace Anneal.ElfX86

/-!
# Reusable x86-64 Scalar Machine-Code Evaluator (`Anneal.ElfX86.ScalarEval`)

Zero-TCB, Pass-1-portable (`0` `._unsafe_rec`, `0` `partial`, `0`
`noncomputable`, `0` `Nat.land`, `[propext]`) operational evaluator and frame
library over `Anneal.ElfX86.DecodedInsn` and `Anneal.ElfX86.WordSimd`:

1. **Scalar AST & decoder extension (`ScalarInsn`, `decodeOneScalar`,
   `decodeStreamScalar`):** Wraps `WordSimdInsn` and adds `bswap`
   (`0x0F 0xC8..0xCF`), `setcc` (`0x0F 0x90..0x9F`), and `cdq`/`cqo` (`0x99`),
   enforcing the 15-byte `#GP(0)` cap and 16-byte fetch-window locality
   (`decodeOneScalar_len_bounds`, `decodeOneScalar_window_local`).
2. **Explicit machine state (`ScalarState`, `ByteMem`, `memRead`, `memWrite`):**
   Models GPRs (`Gpr → UInt64` with x86-64 32-bit zero-extension, 8/16-bit
   upper-bit preservation, and exact `AH`/`CH`/`DH`/`BH` high-byte access),
   explicit `RFlags` (`CF`, `PF`, `AF`, `ZF`, `SF`, `OF`) plus an
   architectural `undefFlags : FlagMask` poison mask (failing closed on reads
   of undefined flags such as shift `OF` for count ≠ 1 or shift `CF` for
   count ≥ operand width), byte-offset `rip : Nat`, `halted : Bool`, and
   little-endian 1/2/4/8-byte memory accesses.
3. **Operational step semantics (`lowerScalar`, `stepScalar`, `evalSeq`,
   `evalSteps`):** Covers `mov`, `add`/`sub`/`adc`/`sbb`/`xor`/`and`/`or`/
   `cmp`/`test`, `imul` (2- and 3-operand signed), `shl`/`shr`/`sar`,
   `rol`/`ror`, `inc`/`dec`, `neg`/`not`, `bswap`, `setcc`, `cmovcc`,
   `movzx`, `movsx`, `movsxd`, `cdq`/`cqo`, `lea`, `leave` (`RSP ← RBP`,
   `RBP ← pop()` with 8-byte alignment and frame bounds), `jmp`/`jcc`, `nop`,
   `endbr64`, and leaf-function `ret` (which advances `rsp += 8` and sets
   `halted := true` without dereferencing `[rsp]` or jumping to the caller's
   return address). Fails closed (`none`) outside the scalar subset, on
   non-architectural memory-to-memory operands, and on reads of poisoned
   undefined flags.
4. **Footprint observers & reusable frame/composition theorems:**
   - Observers: `writeFootprint`, `readFootprint`, `disjointRegions`,
     `disjointFootprint`, `memAgreeOnFootprint`, and `scalarInsnWritesGprs`.
   - Theorems: `memRead_memWrite_same`, `memRead_memWrite_disjoint`,
     `evalCond?_congr_defined`, `stepScalar_mem_frame`,
     `stepScalar_memRead_frame`, `stepScalar_readFootprint_sound`,
     `stepScalar_calleeSaved_preserved`, `evalSeq_calleeSaved_preserved`,
     `evalSteps_calleeSaved_preserved`, `evalSeq_append`, and
     `evalSteps_append`.
5. **Non-vacuous `∀`-quantified functional-equivalence & regression canaries:**
   Proves a real 12-byte decoded x86-64 routine (`mov`/`bswap`/`cmp`/`cmova`/
   `mov`/`ret`) functionally equivalent for all initial states to a pure Lean
   endian-swap and unsigned-clamp specification (with memory framing and
   callee-saved preservation), plus fail-closed regression proofs for undefined
   shift flags, leaf `ret` stack adjustment, and memory-to-memory rejection.
-/

/-! ## 1. Pure Fixed-Width Bit & Arithmetic Primitives (`0` `Nat.land`) -/

@[expose] def pow2 (n : Nat) : Nat := Nat.pow 2 n

@[expose] def bitWidthOf (sz : ScalarOpSize) : Nat :=
  match sz with | .s8 => 8 | .s16 => 16 | .s32 => 32 | .s64 => 64

@[expose] def modOf (sz : ScalarOpSize) : Nat := pow2 (bitWidthOf sz)

@[expose] def maskOf (sz : ScalarOpSize) (x : Nat) : Nat :=
  Nat.mod x (modOf sz)

@[expose] def u32Mod (x : Nat) : Nat := Nat.mod x (pow2 32)
@[expose] def u64Mod (x : Nat) : Nat := Nat.mod x (pow2 64)

@[expose] def signBitOf (sz : ScalarOpSize) (x : Nat) : Bool :=
  Nat.ble (pow2 (bitWidthOf sz - 1)) (maskOf sz x)

@[expose] def intToModBits (bits : Nat) (i : Int) : Nat :=
  let m := pow2 bits
  match i with
  | Int.ofNat n => Nat.mod n m
  | Int.negSucc k => Nat.mod (m - Nat.mod (k + 1) m) m

@[expose] def intToModSz (sz : ScalarOpSize) (i : Int) : Nat :=
  intToModBits (bitWidthOf sz) i

/-- Total `@Nat.rec` fixed-width bitwise combinator (`0` `Nat.land`). -/
@[expose] def bitwiseWidth (f : Bool → Bool → Bool) (bits a b : Nat) : Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ ih x y =>
      let lo := if f (Nat.beq (Nat.mod x 2) 1) (Nat.beq (Nat.mod y 2) 1)
                then 1 else 0
      lo + 2 * ih (Nat.div x 2) (Nat.div y 2))
    bits a b

@[expose] def bitAndSz (sz : ScalarOpSize) (a b : Nat) : Nat :=
  bitwiseWidth (fun x y => x && y) (bitWidthOf sz) a b

@[expose] def bitOrSz (sz : ScalarOpSize) (a b : Nat) : Nat :=
  bitwiseWidth (fun x y => x || y) (bitWidthOf sz) a b

@[expose] def bitXorSz (sz : ScalarOpSize) (a b : Nat) : Nat :=
  bitwiseWidth (fun x y => x != y) (bitWidthOf sz) a b

@[expose] def bitNotSz (sz : ScalarOpSize) (a : Nat) : Nat :=
  modOf sz - 1 - maskOf sz a

@[expose] def maskShiftCount (sz : ScalarOpSize) (cnt : Nat) : Nat :=
  match sz with | .s64 => Nat.mod cnt 64 | _ => Nat.mod cnt 32

@[expose] def shlSz (sz : ScalarOpSize) (v cnt : Nat) : Nat :=
  let c := maskShiftCount sz cnt
  if Nat.blt c (bitWidthOf sz) then Nat.mod (maskOf sz v * pow2 c) (modOf sz)
  else 0

@[expose] def shrSz (sz : ScalarOpSize) (v cnt : Nat) : Nat :=
  let c := maskShiftCount sz cnt
  if Nat.blt c (bitWidthOf sz) then Nat.div (maskOf sz v) (pow2 c) else 0

@[expose] def sarSz (sz : ScalarOpSize) (v cnt : Nat) : Nat :=
  let c := maskShiftCount sz cnt
  let w := bitWidthOf sz
  let m := maskOf sz v
  if !signBitOf sz m then
    if Nat.blt c w then Nat.div m (pow2 c) else 0
  else if Nat.blt c w then (modOf sz - pow2 (w - c)) + Nat.div m (pow2 c)
  else modOf sz - 1

/-- 32-bit byte-order swap (`bswap r32`). -/
@[expose] def bswap32Nat (x : Nat) : Nat :=
  let b0 := Nat.mod x 256
  let b1 := Nat.mod (Nat.div x 256) 256
  let b2 := Nat.mod (Nat.div x 65536) 256
  let b3 := Nat.mod (Nat.div x 16777216) 256
  b3 + 256 * (b2 + 256 * (b1 + 256 * b0))

/-- 64-bit byte-order swap (`bswap r64`). -/
@[expose] def bswap64Nat (x : Nat) : Nat :=
  bswap32Nat (Nat.div (u64Mod x) 4294967296) + 4294967296 * bswap32Nat x

@[expose] def zextSz (dstSz srcSz : ScalarOpSize) (v : Nat) : Nat :=
  maskOf dstSz (maskOf srcSz v)

@[expose] def sextSz (dstSz srcSz : ScalarOpSize) (v : Nat) : Nat :=
  let srcVal := maskOf srcSz v
  if signBitOf srcSz srcVal && Nat.ble (bitWidthOf srcSz) (bitWidthOf dstSz)
  then maskOf dstSz (modOf dstSz - modOf srcSz + srcVal)
  else maskOf dstSz srcVal

/-- Even parity of the low 8 bits (Intel SDM `RFLAGS.PF`). -/
@[expose] def parityLowByte (x : Nat) : Bool :=
  @Nat.rec (fun _ => Nat → Bool → Bool) (fun _ acc => acc)
    (fun _ ih rem acc =>
      ih (Nat.div rem 2) (if Nat.beq (Nat.mod rem 2) 1 then !acc else acc))
    8 (Nat.mod x 256) true

/-- Evaluate an x86-64 architectural condition code against `RFlags`. -/
@[expose] def evalCond (cc : CondCode) (fl : RFlags) : Bool :=
  match cc with
  | .o => fl.of           | .no => !fl.of
  | .b => fl.cf           | .ae => !fl.cf
  | .e => fl.zf           | .ne => !fl.zf
  | .be => fl.cf || fl.zf | .a => !(fl.cf || fl.zf)
  | .s => fl.sf           | .ns => !fl.sf
  | .p => fl.pf           | .np => !fl.pf
  | .l => fl.sf != fl.of  | .ge => fl.sf == fl.of
  | .le => fl.zf || (fl.sf != fl.of)
  | .g => !fl.zf && (fl.sf == fl.of)

/-- Fail-closed architectural condition-code evaluation: returns `none` if any
status flag read by `cc` is poisoned in `undef`. -/
@[expose] def evalCond? (cc : CondCode) (fl : RFlags) (undef : FlagMask) :
    Option Bool :=
  if flagMaskDisjoint (condCodeReadsFlags cc) undef then
    some (evalCond cc fl)
  else none

/-- Undefined-flag mask for bitwise logic ops (`AF` is architecturally
undefined; `CF`, `PF`, `ZF`, `SF`, `OF` are defined). -/
@[expose] def logicUndefMask : FlagMask :=
  ⟨false, false, true, false, false, false⟩

@[expose] def evalAdd (sz : ScalarOpSize) (lhs rhs carryIn : Nat) :
    Nat × RFlags :=
  let a := maskOf sz lhs
  let b := maskOf sz rhs
  let sum := a + b + carryIn
  let res := Nat.mod sum (modOf sz)
  let sa := signBitOf sz a
  let sr := signBitOf sz res
  (res, ⟨Nat.ble (modOf sz) sum, parityLowByte res,
         Nat.ble 16 (Nat.mod a 16 + Nat.mod b 16 + carryIn),
         Nat.beq res 0, sr, (sa == signBitOf sz b) && (sa != sr)⟩)

@[expose] def evalSub (sz : ScalarOpSize) (lhs rhs borrowIn : Nat) :
    Nat × RFlags :=
  let a := maskOf sz lhs
  let b := maskOf sz rhs
  let m := modOf sz
  let sub := b + borrowIn
  let res := if Nat.ble sub a then a - sub else Nat.mod (a + 2 * m - sub) m
  let sa := signBitOf sz a
  let sr := signBitOf sz res
  (res, ⟨Nat.blt a sub, parityLowByte res,
         Nat.blt (Nat.mod a 16) (Nat.mod b 16 + borrowIn),
         Nat.beq res 0, sr, (sa != signBitOf sz b) && (sa != sr)⟩)

@[expose] def logicFlags (sz : ScalarOpSize) (res : Nat) : RFlags :=
  ⟨false, parityLowByte res, false, Nat.beq (maskOf sz res) 0,
   signBitOf sz res, false⟩

/-- Evaluate scalar shifts (`shl`/`shr`/`sar`), returning
`(result, flags, undefFlags)` with Intel SDM undefined-flag tracking:
count `0` preserves `old` and `oldUndef`; count `c > 0` leaves `AF` undefined,
leaves `OF` undefined whenever `c ≠ 1`, and leaves `CF` undefined whenever
`c ≥ bitWidthOf sz`. -/
@[expose] def evalShift (sz : ScalarOpSize) (op : GpShiftOp) (lhs cnt : Nat)
    (old : RFlags) (oldUndef : FlagMask) : Nat × RFlags × FlagMask :=
  let c := maskShiftCount sz cnt
  let a := maskOf sz lhs
  let w := bitWidthOf sz
  if Nat.beq c 0 then (a, old, oldUndef)
  else
    let res := match op with
      | .shl => shlSz sz a cnt | .shr => shrSz sz a cnt | .sar => sarSz sz a cnt
    let cf := match op with
      | .shl =>
        if Nat.ble c w then Nat.beq (Nat.mod (Nat.div a (pow2 (w - c))) 2) 1
        else false
      | .shr =>
        if Nat.ble c w then Nat.beq (Nat.mod (Nat.div a (pow2 (c - 1))) 2) 1
        else false
      | .sar =>
        if Nat.ble c w then Nat.beq (Nat.mod (Nat.div a (pow2 (c - 1))) 2) 1
        else signBitOf sz a
    let of := if Nat.beq c 1 then
      match op with
      | .shl => signBitOf sz res != cf | .shr => signBitOf sz a | .sar => false
      else false
    let undef : FlagMask :=
      ⟨Nat.ble w c, false, true, false, false, !Nat.beq c 1⟩
    (res, ⟨cf, parityLowByte res, false, Nat.beq res 0, signBitOf sz res, of⟩,
     undef)

/-- Fixed-width left bit rotation (`ROL`), masked per Intel SDM (`cnt % 64`
for 64-bit, `cnt % 32` for 8/16/32-bit, reduced mod operand bit width). -/
@[expose] def rolSz (sz : ScalarOpSize) (v cnt : Nat) : Nat :=
  let w := bitWidthOf sz
  let r := Nat.mod (maskShiftCount sz cnt) w
  let a := maskOf sz v
  if Nat.beq r 0 then a
  else Nat.mod (a * pow2 r) (modOf sz) + Nat.div a (pow2 (w - r))

/-- Fixed-width right bit rotation (`ROR`), masked per Intel SDM (`cnt % 64`
for 64-bit, `cnt % 32` for 8/16/32-bit, reduced mod operand bit width). -/
@[expose] def rorSz (sz : ScalarOpSize) (v cnt : Nat) : Nat :=
  let w := bitWidthOf sz
  let r := Nat.mod (maskShiftCount sz cnt) w
  let a := maskOf sz v
  if Nat.beq r 0 then a
  else Nat.div a (pow2 r) + Nat.mod a (pow2 r) * pow2 (w - r)

/-- Evaluate scalar rotates (`rol`/`ror`), returning
`(result, flags, undefFlags)` with Intel SDM / AMD64 flag tracking:
masked count `0` preserves `old` and `oldUndef`; nonzero count preserves
`PF`/`AF`/`ZF`/`SF` (and their `undef` bits), defines `CF` when
`c % bitWidth ≠ 0` (conservatively poisoning `CF` and `OF` when `c > 0` and
`c % bitWidth = 0`, such as 16-bit rotate by 16), defines `OF` only when
`c = 1`, and poisons `OF` for `c > 1`. -/
@[expose] def evalRotate (sz : ScalarOpSize) (op : GpRotateOp) (lhs cnt : Nat)
    (old : RFlags) (oldUndef : FlagMask) : Nat × RFlags × FlagMask :=
  let c := maskShiftCount sz cnt
  let a := maskOf sz lhs
  let w := bitWidthOf sz
  if Nat.beq c 0 then (a, old, oldUndef)
  else if Nat.beq (Nat.mod c w) 0 then
    (a, { old with of := false },
     { oldUndef with cf := true, of := true })
  else
    let res := match op with
      | .rol => rolSz sz a cnt
      | .ror => rorSz sz a cnt
    let cf := match op with
      | .rol => Nat.beq (Nat.mod res 2) 1
      | .ror => signBitOf sz res
    let of := if Nat.beq c 1 then
      match op with
      | .rol => signBitOf sz res != cf
      | .ror =>
        signBitOf sz res !=
          Nat.beq (Nat.mod (Nat.div res (pow2 (w - 2))) 2) 1
      else false
    (res, { old with cf := cf, of := of },
     { oldUndef with cf := false, of := !Nat.beq c 1 })

/-- Signed two's-complement interpretation of `x mod 2^w` at width `sz`. -/
@[expose] def signedOfMod (sz : ScalarOpSize) (x : Nat) : Int :=
  let m := modOf sz
  let xm := Nat.mod x m
  if Nat.blt xm (pow2 (bitWidthOf sz - 1)) then Int.ofNat xm
  else Int.ofNat xm - Int.ofNat m

/-- Evaluate 2- or 3-operand signed scalar multiply (`IMUL`), returning
`(result, flags, undefFlags)`. Sets
`CF := OF := (signed_a * signed_b ≠ signed_res)` and marks
`PF`/`AF`/`ZF`/`SF` architecturally undefined. -/
@[expose] def evalImul (sz : ScalarOpSize) (lhs rhs : Nat) :
    Nat × RFlags × FlagMask :=
  let m := modOf sz
  let res := Nat.mod (maskOf sz lhs * maskOf sz rhs) m
  let prod : Int := signedOfMod sz lhs * signedOfMod sz rhs
  let ov := !intBeq prod (signedOfMod sz res)
  (res, ⟨ov, false, false, false, false, ov⟩,
   ⟨false, true, true, true, true, false⟩)

/-! ## 2. Extended Scalar AST & Total Decoder (`0` `._unsafe_rec`) -/

/-- Scalar instruction AST composing `WordSimdInsn` with `bswap`, `setcc`, and
`cdq`/`cqo`. -/
inductive ScalarInsn where
  | ws (ins : WordSimdInsn)
  | bswap (is64 : Bool) (dst : Gpr)
  | setcc (cc : CondCode) (dst : GpOpnd)
  | cdqCqo (is64 : Bool)

@[expose] def ScalarInsn.beq (a b : ScalarInsn) : Bool :=
  match a, b with
  | .ws x, .ws y => WordSimdInsn.beq x y
  | .bswap w1 d1, .bswap w2 d2 => (w1 == w2) && Gpr.beq d1 d2
  | .setcc c1 d1, .setcc c2 d2 => CondCode.beq c1 c2 && GpOpnd.beq d1 d2
  | .cdqCqo w1, .cdqCqo w2 => w1 == w2
  | _, _ => false

@[expose] def decodeOneScalarExtraRaw (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (insnPos : Nat) (window : List UInt8) :
    Option (ScalarInsn × Nat) :=
  let (pfx, rem) := scanPrefixes 16 PrefixState.empty window
  if Nat.ble 16 pfx.count || pfx.hasLockRepHle || pfx.hasRepConflict ||
     pfx.hasLock || !RepPrefix.beq pfx.rep .none then none
  else match rem with
    | [] => none
    | opc :: afterOpc =>
      let o := opc.toNat
      if Nat.beq o 0x99 then
        if pfx.segOverride.isSome || pfx.has67 then none
        else if rexW pfx.rex then some (.cdqCqo true, pfx.count + 1)
        else if pfx.has66 then none
        else some (.cdqCqo false, pfx.count + 1)
      else if Nat.beq o 0x0F then
        match afterOpc with
        | [] => none
        | opc2 :: rest2 =>
          let o2 := opc2.toNat
          if Nat.beq (Nat.div o2 8) 25 then
            if pfx.segOverride.isSome || pfx.has67 ||
               (pfx.has66 && !rexW pfx.rex) then none
            else
              let dst := gprOfNat (Nat.mod o2 8 + if rexB pfx.rex then 8 else 0)
              some (.bswap (rexW pfx.rex) dst, pfx.count + 2)
          else if Nat.beq (Nat.div o2 16) 9 then
            if pfx.has66 then none
            else match condCodeOfNat (Nat.mod o2 16),
                       parseModRm (insnPos + pfx.count + 2) pfx.segOverride
                         pfx.has67 (rexR pfx.rex) (rexX pfx.rex)
                         (rexB pfx.rex) rest2 with
              | some cc, some (_, rm, mlen, _) =>
                let len2 := pfx.count + 2 + mlen
                match resolveGpOpnd8 cfg relocs pfx.rex.isSome
                    (insnPos + len2) rm with
                | some d => some (.setcc cc d, len2)
                | none => none
              | _, _ => none
          else none
      else none

/-- Total single-instruction scalar decoder delegating first to
`decodeOneWordSimd` and enforcing the 16-byte fetch window and 15-byte
`#GP(0)` cap. -/
@[expose] def decodeOneScalar (cfg : DecodeConfig) (relocs : List PcRelReloc)
    (pos : Nat) (bs : List UInt8) : Option (ScalarInsn × Nat) :=
  match decodeOneWordSimd cfg relocs pos bs with
  | some (ins, len) => some (.ws ins, len)
  | none =>
    let win := listTake 16 bs
    match decodeOneScalarExtraRaw cfg relocs pos win with
    | none => none
    | some (ins, len) =>
      if Nat.ble 1 len && Nat.ble len 15 && Nat.ble len win.length then
        some (ins, len)
      else none

@[expose] def decodeStreamScalarFuel (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (fuel pos : Nat) (bs : List UInt8) :
    Option (List (Nat × Nat × ScalarInsn)) :=
  @Nat.rec (fun _ => Nat → List UInt8 → Option (List (Nat × Nat × ScalarInsn)))
    (fun _ rem => match rem with | [] => some [] | _ :: _ => none)
    (fun _ ih curPos rem =>
      match rem with
      | [] => some []
      | _ :: _ =>
        match decodeOneScalar cfg relocs curPos rem with
        | none => none
        | some (ins, len) =>
          if Nat.beq len 0 then none
          else match ih (curPos + len) (listDrop len rem) with
            | none => none
            | some tl => some ((curPos, len, ins) :: tl))
    fuel pos bs

/-- Decode an entire scalar `.text` buffer starting at offset `0`. -/
@[expose] def decodeStreamScalar (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (bs : List UInt8) :
    Option (List (Nat × Nat × ScalarInsn)) :=
  decodeStreamScalarFuel cfg relocs bs.length 0 bs

/-- `decodeOneScalar` is functional and unique (`[propext]`). -/
theorem decodeOneScalar_deterministic (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (pos : Nat) (bs : List UInt8)
    (a b : ScalarInsn × Nat)
    (ha : decodeOneScalar cfg relocs pos bs = some a)
    (hb : decodeOneScalar cfg relocs pos bs = some b) : a = b := by
  rw [ha] at hb
  exact Option.some.inj hb

/-- Every successful `decodeOneScalar` result obeys `1 ≤ len ∧ len ≤ 15`
(`[propext]`). -/
theorem decodeOneScalar_len_bounds (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (pos : Nat) (bs : List UInt8)
    (ins : ScalarInsn) (len : Nat)
    (h : decodeOneScalar cfg relocs pos bs = some (ins, len)) :
    1 ≤ len ∧ len ≤ 15 := by
  dsimp only [decodeOneScalar] at h
  cases hWs : decodeOneWordSimd cfg relocs pos bs with
  | some p =>
    rw [hWs] at h
    cases p with
    | mk w l =>
      dsimp only at h
      injection h with hPair
      have hLenEq : l = len := congrArg Prod.snd hPair
      subst hLenEq
      exact decodeOneWordSimd_len_bounds cfg relocs pos bs w l hWs
  | none =>
    rw [hWs] at h
    dsimp only at h
    cases hRaw : decodeOneScalarExtraRaw cfg relocs pos (listTake 16 bs) with
    | none => rw [hRaw] at h; nomatch h
    | some p =>
      rw [hRaw] at h
      cases p with
      | mk ins' len' =>
        dsimp only at h
        cases hCond :
            (Nat.ble 1 len' && Nat.ble len' 15 &&
              Nat.ble len' (listTake 16 bs).length) with
        | false => rw [wsIteFalse hCond] at h; nomatch h
        | true =>
          rw [wsIteTrue hCond] at h
          injection h with hPair
          have hLenEq : len' = len := congrArg Prod.snd hPair
          subst hLenEq
          have h12 := wsBandLeft hCond
          exact ⟨Nat.le_of_ble_eq_true (wsBandLeft h12),
                 Nat.le_of_ble_eq_true (wsBandRight h12)⟩

/-- `decodeOneScalar` depends strictly on the 16-byte architectural fetch
window (`listTake 16 bs`) (`[propext]`). -/
theorem decodeOneScalar_window_local (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (pos : Nat) (bs : List UInt8) :
    decodeOneScalar cfg relocs pos (listTake 16 bs) =
      decodeOneScalar cfg relocs pos bs := by
  have hIdemp : ∀ (n : Nat) (xs : List UInt8),
      listTake n (listTake n xs) = listTake n xs := by
    intro n
    induction n with
    | zero => intro xs; rfl
    | succ k ih =>
      intro xs
      cases xs with
      | nil => rfl
      | cons x rest => exact congrArg (List.cons x) (ih rest)
  dsimp only [decodeOneScalar]
  rw [decodeOneWordSimd_window_local, hIdemp 16 bs]

/-! ## 3. Machine State, Registers, & Little-Endian Byte Memory -/

abbrev RegFile := Gpr → UInt64
abbrev ByteMem := UInt64 → UInt8

/-- Explicit x86-64 scalar machine state. `undefFlags` tracks architecturally
undefined status flags; any read of a poisoned flag fails closed (`none`). -/
structure ScalarState where
  regs : RegFile
  flags : RFlags
  undefFlags : FlagMask := FlagMask.dead
  rip : Nat
  mem : ByteMem
  halted : Bool := false

@[expose] def writeReg64 (regs : RegFile) (r : Gpr) (v : UInt64) : RegFile :=
  fun r' => if Gpr.beq r r' then v else regs r'

@[expose] def readRegSz (sz : ScalarOpSize) (regs : RegFile) (r : Gpr) : Nat :=
  maskOf sz (regs r).toNat

/-- Write `val` to `r` at architectural width `sz` (32-bit zero-extends to 64
bits; 8/16-bit preserve upper 56/48 bits). -/
@[expose] def writeRegSz (sz : ScalarOpSize) (regs : RegFile) (r : Gpr)
    (val : Nat) : RegFile :=
  let new64 : UInt64 := match sz with
    | .s64 => UInt64.ofNat (u64Mod val)
    | .s32 => UInt64.ofNat (u32Mod val)
    | .s16 => UInt64.ofNat (Nat.div (regs r).toNat 65536 * 65536 +
        Nat.mod val 65536)
    | .s8 => UInt64.ofNat (Nat.div (regs r).toNat 256 * 256 + Nat.mod val 256)
  writeReg64 regs r new64

@[expose] def addrAdd (base : UInt64) (off : Nat) : UInt64 :=
  UInt64.ofNat (base.toNat + off)

@[expose] def byteAt (val k : Nat) : UInt8 :=
  UInt8.ofNat (Nat.mod (Nat.div val (Nat.pow 256 k)) 256)

@[expose] def memWriteByte (mem : ByteMem) (addr : UInt64) (b : UInt8) :
    ByteMem :=
  fun a => if Nat.beq a.toNat addr.toNat then b else mem a

/-- Little-endian memory read of 1, 2, 4, or 8 bytes starting at `addr`. -/
@[expose] def memRead (mem : ByteMem) (addr : UInt64)
    (sz : ScalarOpSize) : Nat :=
  match sz with
  | .s8 => (mem addr).toNat
  | .s16 => le16Nat (mem addr) (mem (addrAdd addr 1))
  | .s32 => le32Nat (mem addr) (mem (addrAdd addr 1))
              (mem (addrAdd addr 2)) (mem (addrAdd addr 3))
  | .s64 => le64Nat (mem addr) (mem (addrAdd addr 1))
              (mem (addrAdd addr 2)) (mem (addrAdd addr 3))
              (mem (addrAdd addr 4)) (mem (addrAdd addr 5))
              (mem (addrAdd addr 6)) (mem (addrAdd addr 7))

/-- Little-endian memory write of 1, 2, 4, or 8 bytes starting at `addr`. -/
@[expose] def memWrite (mem : ByteMem) (addr : UInt64) (sz : ScalarOpSize)
    (val : Nat) : ByteMem :=
  let m0 := memWriteByte mem addr (byteAt val 0)
  match sz with
  | .s8 => m0
  | .s16 => memWriteByte m0 (addrAdd addr 1) (byteAt val 1)
  | .s32 =>
    let m1 := memWriteByte m0 (addrAdd addr 1) (byteAt val 1)
    let m2 := memWriteByte m1 (addrAdd addr 2) (byteAt val 2)
    memWriteByte m2 (addrAdd addr 3) (byteAt val 3)
  | .s64 =>
    let m1 := memWriteByte m0 (addrAdd addr 1) (byteAt val 1)
    let m2 := memWriteByte m1 (addrAdd addr 2) (byteAt val 2)
    let m3 := memWriteByte m2 (addrAdd addr 3) (byteAt val 3)
    let m4 := memWriteByte m3 (addrAdd addr 4) (byteAt val 4)
    let m5 := memWriteByte m4 (addrAdd addr 5) (byteAt val 5)
    let m6 := memWriteByte m5 (addrAdd addr 6) (byteAt val 6)
    memWriteByte m6 (addrAdd addr 7) (byteAt val 7)

/-- Contiguous byte footprint starting at `base` with byte count `width`. -/
structure MemRegion where
  base : UInt64
  width : Nat

@[expose] def inRegion (a : UInt64) (r : MemRegion) : Prop :=
  ∃ k : Nat, k < r.width ∧ a.toNat = (addrAdd r.base k).toNat

@[expose] def disjointRegions (r1 r2 : MemRegion) : Prop :=
  ∀ a : UInt64, inRegion a r1 → ¬ inRegion a r2

@[expose] def disjointFootprint (fp : Option MemRegion) (r : MemRegion) :
    Prop :=
  match fp with | none => True | some w => disjointRegions w r

/-! ## 4. Orthogonal Scalar IR & Operational Step Semantics -/

/-- Source operand for lowered scalar operations. -/
inductive ScalarSrc where
  | opnd (o : GpOpnd)
  | imm (v : Nat)

/-- Canonical 17-constructor scalar operation IR shared by `stepScalar`,
`writeFootprint`, `readFootprint`, and frame proofs. -/
inductive ScalarOp where
  | lea (sz : ScalarOpSize) (dst : Gpr) (m : MemAddr)
  | mov (sz : ScalarOpSize) (dst : GpOpnd) (src : ScalarSrc)
  | ext (isSigned : Bool) (dstSz srcSz : ScalarOpSize) (dst : Gpr)
      (src : GpOpnd)
  | alu (sz : ScalarOpSize) (op : GpAluOp) (dst : GpOpnd) (rhs : ScalarSrc)
  | imul (sz : ScalarOpSize) (dst : Gpr) (lhs rhs : ScalarSrc)
  | incDec (isDec : Bool) (sz : ScalarOpSize) (dst : GpOpnd)
  | negNot (isNeg : Bool) (sz : ScalarOpSize) (dst : GpOpnd)
  | shift (sz : ScalarOpSize) (op : GpShiftOp) (dst : GpOpnd)
      (cnt : Option Nat)
  | rotate (sz : ScalarOpSize) (op : GpRotateOp) (dst : GpOpnd)
      (cnt : Option Nat)
  | cmov (cc : CondCode) (sz : ScalarOpSize) (dst : Gpr) (src : GpOpnd)
  | bswap (is64 : Bool) (dst : Gpr)
  | setcc (cc : CondCode) (dst : GpOpnd)
  | cdqCqo (is64 : Bool)
  | branch (cc : Option CondCode) (disp : Int)
  | nop
  | leave
  | ret

/-- True iff `op` is a memory operand. -/
@[expose] def isMemOpnd (op : GpOpnd) : Bool :=
  match op with | .mem _ => true | _ => false

/-- Lower a decoded `ScalarInsn` to `ScalarOp`, failing closed (`none`) on
VEX SIMD, traps, calls, indirect jumps, non-architectural memory-to-memory
operands, and unmodeled instructions. -/
@[expose] def lowerScalar (ins : ScalarInsn) : Option ScalarOp :=
  match ins with
  | .ws (.base (.lea sz dst m)) =>
    some (.lea (ScalarOpSize.ofOpSize sz) dst m)
  | .ws (.base (.movsxd dst src)) => some (.ext true .s64 .s32 dst src)
  | .ws (.base (.movRegRm sz dst src)) =>
    some (.mov (ScalarOpSize.ofOpSize sz) (.reg dst) (.opnd src))
  | .ws (.base (.movRmReg sz dst src)) =>
    some (.mov (ScalarOpSize.ofOpSize sz) dst (.opnd (.reg src)))
  | .ws (.base (.movImm sz dst imm)) =>
    some (.mov (ScalarOpSize.ofOpSize sz) (.reg dst) (.imm imm))
  | .ws (.base (.aluRmReg sz _ op dst src)) =>
    some (.alu (ScalarOpSize.ofOpSize sz) op dst (.opnd (.reg src)))
  | .ws (.base (.aluRegRm sz op dst src)) =>
    some (.alu (ScalarOpSize.ofOpSize sz) op (.reg dst) (.opnd src))
  | .ws (.base (.aluRmImm sz _ op dst imm)) =>
    let ssz := ScalarOpSize.ofOpSize sz
    some (.alu ssz op dst (.imm (intToModSz ssz imm)))
  | .ws (.base (.shiftRmImm sz op dst cnt)) =>
    some (.shift (ScalarOpSize.ofOpSize sz) op dst (some cnt))
  | .ws (.base (.shiftRmCl sz op dst)) =>
    some (.shift (ScalarOpSize.ofOpSize sz) op dst none)
  | .ws (.base (.rotateRmImm sz op dst cnt)) =>
    some (.rotate (ScalarOpSize.ofOpSize sz) op dst (some cnt))
  | .ws (.base (.rotateRmCl sz op dst)) =>
    some (.rotate (ScalarOpSize.ofOpSize sz) op dst none)
  | .ws (.base (.notRm sz _ dst)) =>
    some (.negNot false (ScalarOpSize.ofOpSize sz) dst)
  | .ws (.base (.negRm sz _ dst)) =>
    some (.negNot true (ScalarOpSize.ofOpSize sz) dst)
  | .ws (.base (.imulRegRm sz dst src)) =>
    some (.imul (ScalarOpSize.ofOpSize sz) dst (.opnd (.reg dst)) (.opnd src))
  | .ws (.base (.imulRegRmImm sz dst src imm)) =>
    let ssz := ScalarOpSize.ofOpSize sz
    some (.imul ssz dst (.opnd src) (.imm (intToModSz ssz imm)))
  | .ws (.base .nop) | .ws (.base .endbr64) => some .nop
  | .ws (.base (.jmpRel disp)) => some (.branch none disp)
  | .ws (.base (.jneRel disp)) => some (.branch (some .ne) disp)
  | .ws (.base .leave) => some .leave
  | .ws (.base .ret) => some .ret
  | .ws (.jccRel cc disp) => some (.branch (some cc) disp)
  | .ws (.cmovcc cc sz dst src) =>
    some (.cmov cc (ScalarOpSize.ofOpSize sz) dst src)
  | .ws (.aluRmReg8 _ op dst src) =>
    if isMemOpnd src then none else some (.alu .s8 op dst (.opnd src))
  | .ws (.aluRegRm8 op dst src) =>
    if isMemOpnd dst then none else some (.alu .s8 op dst (.opnd src))
  | .ws (.aluRmImm8 _ op dst imm) =>
    some (.alu .s8 op dst (.imm (intToModSz .s8 imm)))
  | .ws (.aluRmImm32 sz _ op dst imm) =>
    let ssz := ScalarOpSize.ofOpSize sz
    some (.alu ssz op dst (.imm (intToModSz ssz imm)))
  | .ws (.aluAccImm sz op imm) =>
    some (.alu sz op (.reg .rax) (.imm (intToModSz sz imm)))
  | .ws (.movRegRm8 dst src) =>
    if isMemOpnd dst then none else some (.mov .s8 dst (.opnd src))
  | .ws (.movRmReg8 dst src) =>
    if isMemOpnd src then none else some (.mov .s8 dst (.opnd src))
  | .ws (.movRmImm sz dst imm) => some (.mov sz dst (.imm (intToModSz sz imm)))
  | .ws (.movImm8 dst imm) =>
    if isMemOpnd dst then none else some (.mov .s8 dst (.imm imm))
  | .ws (.incDec isDec sz _ dst) => some (.incDec isDec sz dst)
  | .ws (.negNot isNeg sz _ dst) => some (.negNot isNeg sz dst)
  | .ws (.shiftRmOne sz op dst) => some (.shift sz op dst (some 1))
  | .ws (.shiftRmCl sz op dst) => some (.shift sz op dst none)
  | .ws (.shiftRmImm8 op dst cnt) => some (.shift .s8 op dst (some cnt))
  | .ws (.movzx dstSz srcSz dst src) =>
    some (.ext false (ScalarOpSize.ofOpSize dstSz) srcSz dst src)
  | .ws (.movsx dstSz srcSz dst src) =>
    some (.ext true (ScalarOpSize.ofOpSize dstSz) srcSz dst src)
  | .bswap is64 dst => some (.bswap is64 dst)
  | .setcc cc dst => some (.setcc cc dst)
  | .cdqCqo is64 => some (.cdqCqo is64)
  | _ => none

@[expose] def evalMemAddr (regs : RegFile) (m : MemAddr) : Option UInt64 :=
  match m with
  | .gpr none false baseOpt idxOpt disp =>
    let bVal := match baseOpt with | some b => (regs b).toNat | none => 0
    let iVal := match idxOpt with
      | some (ix, sc) => (regs ix).toNat * sc | none => 0
    some (UInt64.ofNat (bVal + iVal + intToModBits 64 disp))
  | _ => none

@[expose] def targetRip? (nextRip : Nat) (disp : Int) : Option Nat :=
  match Int.ofNat nextRip + disp with
  | Int.ofNat n => some n
  | Int.negSucc _ => none

/-- Read bits `[15:8]` of the parent GPR for `AH`/`CH`/`DH`/`BH`. -/
@[expose] def readHighByte (regs : RegFile) (h : HighByteReg) : Nat :=
  Nat.mod (Nat.div (regs h.parentGpr).toNat 256) 256

/-- Write bits `[15:8]` of the parent GPR for `AH`/`CH`/`DH`/`BH`, preserving
bits `[63:16]` and `[7:0]`. -/
@[expose] def writeHighByte (regs : RegFile) (h : HighByteReg)
    (val : Nat) : RegFile :=
  let g := h.parentGpr
  let old := (regs g).toNat
  let hi := Nat.div old 65536 * 65536
  let lo := Nat.mod old 256
  let mid := Nat.mod val 256 * 256
  writeReg64 regs g (UInt64.ofNat (hi + mid + lo))

@[expose] def readGpOpnd (st : ScalarState) (sz : ScalarOpSize)
    (op : GpOpnd) : Option Nat :=
  match op with
  | .reg r => some (readRegSz sz st.regs r)
  | .highByte h =>
    match sz with
    | .s8 => some (readHighByte st.regs h)
    | _ => none
  | .mem m =>
    match evalMemAddr st.regs m with
    | some addr => some (memRead st.mem addr sz)
    | none => none

@[expose] def readScalarSrc (st : ScalarState) (sz : ScalarOpSize)
    (src : ScalarSrc) : Option Nat :=
  match src with
  | .opnd o => readGpOpnd st sz o
  | .imm v => some (maskOf sz v)

@[expose] def writeGpOpnd (st : ScalarState) (sz : ScalarOpSize)
    (op : GpOpnd) (val : Nat) : Option ScalarState :=
  match op with
  | .reg r => some { st with regs := writeRegSz sz st.regs r val }
  | .highByte h =>
    match sz with
    | .s8 => some { st with regs := writeHighByte st.regs h val }
    | _ => none
  | .mem m =>
    match evalMemAddr st.regs m with
    | some addr => some { st with mem := memWrite st.mem addr sz val }
    | none => none

/-- Execute a scalar ALU op, returning `(res, flags, undefFlags, writesDst)`
or `none` if `adc`/`sbb` reads a poisoned `CF`. -/
@[expose] def execAlu (sz : ScalarOpSize) (op : GpAluOp) (lhs rhs : Nat)
    (fl : RFlags) (undef : FlagMask) : Option (Nat × RFlags × FlagMask × Bool) :=
  match op with
  | .add => let p := evalAdd sz lhs rhs 0; some (p.1, p.2, FlagMask.dead, true)
  | .adc =>
    if undef.cf then none
    else let p := evalAdd sz lhs rhs (if fl.cf then 1 else 0)
         some (p.1, p.2, FlagMask.dead, true)
  | .sub => let p := evalSub sz lhs rhs 0; some (p.1, p.2, FlagMask.dead, true)
  | .sbb =>
    if undef.cf then none
    else let p := evalSub sz lhs rhs (if fl.cf then 1 else 0)
         some (p.1, p.2, FlagMask.dead, true)
  | .cmp => let p := evalSub sz lhs rhs 0; some (p.1, p.2, FlagMask.dead, false)
  | .and =>
    let r := bitAndSz sz lhs rhs; some (r, logicFlags sz r, logicUndefMask, true)
  | .test =>
    let r := bitAndSz sz lhs rhs; some (r, logicFlags sz r, logicUndefMask, false)
  | .or =>
    let r := bitOrSz sz lhs rhs; some (r, logicFlags sz r, logicUndefMask, true)
  | .xor =>
    let r := bitXorSz sz lhs rhs; some (r, logicFlags sz r, logicUndefMask, true)

/-- True iff both `a` and `b` are memory operands (non-architectural two-memory
sources on x86-64). -/
@[expose] def isTwoMemSrcs (a b : ScalarSrc) : Bool :=
  match a, b with
  | .opnd (.mem _), .opnd (.mem _) => true
  | _, _ => false

/-- True iff `dst` and `src` are both memory operands (non-architectural on
x86-64). -/
@[expose] def isMemToMem (dst : GpOpnd) (src : ScalarSrc) : Bool :=
  match dst, src with
  | .mem _, .opnd (.mem _) => true
  | _, _ => false

/-- Execute a single canonical `ScalarOp`. Fails closed (`none`) on reads of
poisoned undefined status flags, non-architectural memory-to-memory operands,
unresolved addresses, or negative relative branch targets. `ret` models a
halting leaf-function return: it advances `rsp += 8` and sets `halted := true`
without dereferencing `[rsp]` or transferring control to the caller. -/
@[expose] def stepOp (st : ScalarState) (op : ScalarOp) (len : Nat) :
    Option ScalarState :=
  let nextRip := st.rip + len
  match op with
  | .lea sz dst m =>
    match evalMemAddr st.regs m with
    | none => none
    | some addr =>
      some { st with regs := writeRegSz sz st.regs dst addr.toNat,
                     rip := nextRip }
  | .mov sz dst src =>
    if isMemToMem dst src then none
    else match readScalarSrc st sz src with
      | none => none
      | some v => writeGpOpnd { st with rip := nextRip } sz dst v
  | .ext isSigned dsz ssz dst src =>
    match readGpOpnd st ssz src with
    | none => none
    | some v =>
      let res := if isSigned then sextSz dsz ssz v else zextSz dsz ssz v
      some { st with regs := writeRegSz dsz st.regs dst res, rip := nextRip }
  | .alu sz aop dst rhsSrc =>
    if isMemToMem dst rhsSrc then none
    else match readGpOpnd st sz dst, readScalarSrc st sz rhsSrc with
      | some lhs, some rhs =>
        match execAlu sz aop lhs rhs st.flags st.undefFlags with
        | none => none
        | some (res, fl', undef', wb) =>
          let st1 := { st with flags := fl', undefFlags := undef',
                               rip := nextRip }
          if wb then writeGpOpnd st1 sz dst res else some st1
      | _, _ => none
  | .imul sz dst lhsSrc rhsSrc =>
    if isTwoMemSrcs lhsSrc rhsSrc then none
    else match readScalarSrc st sz lhsSrc, readScalarSrc st sz rhsSrc with
      | some lhs, some rhs =>
        let p := evalImul sz lhs rhs
        some { st with
          regs := writeRegSz sz st.regs dst p.1
          flags := p.2.1
          undefFlags := p.2.2
          rip := nextRip }
      | _, _ => none
  | .incDec isDec sz dst =>
    match readGpOpnd st sz dst with
    | none => none
    | some lhs =>
      let p := if isDec then evalSub sz lhs 1 0 else evalAdd sz lhs 1 0
      -- Intel SDM: INC/DEC preserve CF (and its undef status) and define
      -- PF, AF, ZF, SF, OF.
      let undef' : FlagMask :=
        ⟨st.undefFlags.cf, false, false, false, false, false⟩
      writeGpOpnd { st with flags := { p.2 with cf := st.flags.cf },
                            undefFlags := undef', rip := nextRip } sz dst p.1
  | .negNot isNeg sz dst =>
    match readGpOpnd st sz dst with
    | none => none
    | some lhs =>
      if isNeg then
        let p := evalSub sz 0 lhs 0
        writeGpOpnd { st with flags := p.2, undefFlags := FlagMask.dead,
                              rip := nextRip } sz dst p.1
      else
        writeGpOpnd { st with rip := nextRip } sz dst (bitNotSz sz lhs)
  | .shift sz sop dst cntOpt =>
    match readGpOpnd st sz dst with
    | none => none
    | some lhs =>
      let cnt := match cntOpt with
        | some c => c | none => readRegSz .s8 st.regs .rcx
      let p := evalShift sz sop lhs cnt st.flags st.undefFlags
      writeGpOpnd { st with flags := p.2.1, undefFlags := p.2.2,
                            rip := nextRip } sz dst p.1
  | .rotate sz rop dst cntOpt =>
    match readGpOpnd st sz dst with
    | none => none
    | some lhs =>
      let cnt := match cntOpt with
        | some c => c | none => readRegSz .s8 st.regs .rcx
      let p := evalRotate sz rop lhs cnt st.flags st.undefFlags
      writeGpOpnd { st with flags := p.2.1, undefFlags := p.2.2,
                            rip := nextRip } sz dst p.1
  | .cmov cc sz dst src =>
    match evalCond? cc st.flags st.undefFlags, readGpOpnd st sz src with
    | some cond, some srcVal =>
      let v := if cond then srcVal else readRegSz sz st.regs dst
      some { st with regs := writeRegSz sz st.regs dst v, rip := nextRip }
    | _, _ => none
  | .bswap is64 dst =>
    let sz := if is64 then ScalarOpSize.s64 else ScalarOpSize.s32
    let v := if is64 then bswap64Nat (st.regs dst).toNat
             else bswap32Nat (st.regs dst).toNat
    some { st with regs := writeRegSz sz st.regs dst v, rip := nextRip }
  | .setcc cc dst =>
    match evalCond? cc st.flags st.undefFlags with
    | none => none
    | some cond =>
      writeGpOpnd { st with rip := nextRip } .s8 dst (if cond then 1 else 0)
  | .cdqCqo is64 =>
    let sz := if is64 then ScalarOpSize.s64 else ScalarOpSize.s32
    let v := if signBitOf sz (st.regs .rax).toNat then modOf sz - 1 else 0
    some { st with regs := writeRegSz sz st.regs .rdx v, rip := nextRip }
  | .branch ccOpt disp =>
    match ccOpt with
    | none =>
      match targetRip? nextRip disp with
      | none => none
      | some t => some { st with rip := t }
    | some cc =>
      match evalCond? cc st.flags st.undefFlags with
      | none => none
      | some true =>
        match targetRip? nextRip disp with
        | none => none
        | some t => some { st with rip := t }
      | some false => some { st with rip := nextRip }
  | .nop => some { st with rip := nextRip }
  | .leave =>
    let rbpVal := st.regs .rbp
    let rspVal := st.regs .rsp
    if Nat.beq (Nat.mod rbpVal.toNat 8) 0 &&
       Nat.ble 8 rbpVal.toNat &&
       Nat.ble rspVal.toNat rbpVal.toNat then
      let savedRbp := memRead st.mem rbpVal .s64
      let regs1 := writeReg64 st.regs .rbp (UInt64.ofNat (u64Mod savedRbp))
      let regs2 := writeReg64 regs1 .rsp (addrAdd rbpVal 8)
      some { st with regs := regs2, rip := nextRip }
    else none
  | .ret =>
    some { st with
      regs := writeReg64 st.regs .rsp (addrAdd (st.regs .rsp) 8)
      rip := nextRip
      halted := true }

/-- Single-instruction operational step semantics for `ScalarInsn`. -/
@[expose] def stepScalar (st : ScalarState) (ins : ScalarInsn) (len : Nat) :
    Option ScalarState :=
  if st.halted then none
  else match lowerScalar ins with
    | none => none
    | some op => stepOp st op len

@[expose] def fetchInsn (prog : List (Nat × Nat × ScalarInsn)) (rip : Nat) :
    Option (Nat × ScalarInsn) :=
  match listFind? (fun e => Nat.beq e.1 rip) prog with
  | some (_, len, ins) => some (len, ins)
  | none => none

/-- Execute a straight-line list of `(len, insn)` steps in order
(`0` `._unsafe_rec`). -/
@[expose] def evalSeq (insns : List (Nat × ScalarInsn)) (st : ScalarState) :
    Option ScalarState :=
  Anneal.InitLemmas.listFoldrComp
    (fun item cont s =>
      match stepScalar s item.2 item.1 with
      | none => none
      | some s' => cont s')
    (fun s => some s) insns st

/-- Execute up to `fuel` steps of a decoded program `prog`, stopping cleanly
once `st.halted = true` (`0` `._unsafe_rec`). -/
@[expose] def evalSteps (prog : List (Nat × Nat × ScalarInsn)) (fuel : Nat)
    (st : ScalarState) : Option ScalarState :=
  @Nat.rec (fun _ => ScalarState → Option ScalarState) (fun s => some s)
    (fun _ ih s =>
      if s.halted then some s
      else match fetchInsn prog s.rip with
        | none => none
        | some (len, ins) =>
          match stepScalar s ins len with
          | none => none
          | some s' => ih s')
    fuel st

/-! ## 5. Footprint & Register-Write Observers -/

@[expose] def opWriteFootprint (st : ScalarState) (op : ScalarOp) :
    Option MemRegion :=
  let mk (m : MemAddr) (sz : ScalarOpSize) : Option MemRegion :=
    match evalMemAddr st.regs m with
    | some addr => some ⟨addr, sz.byteWidth⟩
    | none => none
  match op with
  | .mov sz (.mem m) _ | .incDec _ sz (.mem m)
  | .negNot _ sz (.mem m) | .shift sz _ (.mem m) _
  | .rotate sz _ (.mem m) _ => mk m sz
  | .alu sz aop (.mem m) _ =>
    match aop with | .cmp | .test => none | _ => mk m sz
  | .setcc _ (.mem m) => mk m .s8
  | _ => none

/-- Optional memory write footprint `(base, width)` of `ins` in state `st`. -/
@[expose] def writeFootprint (st : ScalarState) (ins : ScalarInsn) :
    Option MemRegion :=
  match lowerScalar ins with
  | none => none
  | some op => opWriteFootprint st op

@[expose] def opReadFootprint (st : ScalarState) (op : ScalarOp) :
    Option MemRegion :=
  let mk (m : MemAddr) (sz : ScalarOpSize) : Option MemRegion :=
    match evalMemAddr st.regs m with
    | some addr => some ⟨addr, sz.byteWidth⟩
    | none => none
  match op with
  | .mov sz _ (.opnd (.mem m)) | .cmov _ sz _ (.mem m)
  | .incDec _ sz (.mem m) | .negNot _ sz (.mem m)
  | .shift sz _ (.mem m) _ | .rotate sz _ (.mem m) _ => mk m sz
  | .ext _ _ ssz _ (.mem m) => mk m ssz
  | .alu sz _ (.mem m) _ => mk m sz
  | .alu sz _ (.reg _) (.opnd (.mem m))
  | .alu sz _ (.highByte _) (.opnd (.mem m)) => mk m sz
  | .imul sz _ (.opnd (.mem m)) _ => mk m sz
  | .imul sz _ _ (.opnd (.mem m)) => mk m sz
  | .leave => some ⟨st.regs .rbp, 8⟩
  | _ => none

/-- Optional memory read footprint `(base, width)` of `ins` in state `st`. -/
@[expose] def readFootprint (st : ScalarState) (ins : ScalarInsn) :
    Option MemRegion :=
  match lowerScalar ins with
  | none => none
  | some op => opReadFootprint st op

@[expose] def opWritesGprs (op : ScalarOp) : List Gpr :=
  match op with
  | .lea _ dst _ | .ext _ _ _ dst _ | .cmov _ _ dst _ | .bswap _ dst
  | .imul _ dst _ _ => [dst]
  | .mov _ (.reg g) _ | .incDec _ _ (.reg g) | .negNot _ _ (.reg g)
  | .shift _ _ (.reg g) _ | .rotate _ _ (.reg g) _ | .setcc _ (.reg g) => [g]
  | .mov _ (.highByte h) _ | .incDec _ _ (.highByte h)
  | .negNot _ _ (.highByte h) | .shift _ _ (.highByte h) _
  | .rotate _ _ (.highByte h) _ | .setcc _ (.highByte h) => [h.parentGpr]
  | .alu _ aop (.reg g) _ =>
    match aop with | .cmp | .test => [] | _ => [g]
  | .alu _ aop (.highByte h) _ =>
    match aop with | .cmp | .test => [] | _ => [h.parentGpr]
  | .cdqCqo _ => [.rdx]
  | .leave => [.rbp, .rsp]
  | .ret => [.rsp]
  | _ => []

/-- All GPR destinations written by `ins`. -/
@[expose] def scalarInsnWritesGprs (ins : ScalarInsn) : List Gpr :=
  match lowerScalar ins with
  | some op => opWritesGprs op
  | none =>
    match ins with
    | .ws w => wordInsnWritesGprs w
    | _ => []

@[expose] def scalarInsnWritesGpr (ins : ScalarInsn) (r : Gpr) : Bool :=
  listAny (fun g => Gpr.beq g r) (scalarInsnWritesGprs ins)

/-- True iff `ins` writes no System V AMD64 callee-saved GPR
(`rbx`, `rbp`, `r12`–`r15`). -/
@[expose] def scalarInsnPreservesCalleeSaved (ins : ScalarInsn) : Bool :=
  listAll (fun g => !g.isCalleeSaved) (scalarInsnWritesGprs ins)

/-! ## 6. Frame, Footprint, Callee-Saved, & Composition Theorems -/

private theorem nat_beq_refl (n : Nat) : Nat.beq n n = true := by
  induction n with | zero => rfl | succ _ ih => exact ih

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) :
    Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hb))

private theorem nat_mod_eq_of_lt {a b : Nat} (h : a < b) : Nat.mod a b = a :=
  Nat.mod_eq_of_lt h

private theorem nat_div_one (n : Nat) : Nat.div n 1 = n := Nat.div_one n

private theorem nat_div_div (n a b : Nat) :
    Nat.div (Nat.div n a) b = Nat.div n (a * b) :=
  Nat.div_div_eq_div_mul n a b

private theorem nat_mul_add_mod (m q r : Nat) :
    Nat.mod (m * q + r) m = Nat.mod r m := by
  induction q with
  | zero => rw [Nat.mul_zero, Nat.zero_add]
  | succ k ih =>
    have hEq : m * (k + 1) + r = m + (m * k + r) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (m * k) m, Nat.add_assoc]
    rw [hEq]
    exact Eq.trans (Nat.add_mod_left m (m * k + r)) ih

private theorem nat_lt_of_add_lt_add_right {a b c : Nat} (h : a + c < b + c) :
    a < b := by
  have h1 : (a + 1) + c ≤ b + c := by
    rw [Nat.add_assoc, Nat.add_comm 1 c, ← Nat.add_assoc]
    exact h
  exact Nat.le_of_add_le_add_right h1

private theorem nat_sub_lt_of_lt {a b c : Nat} (h1 : a < b) (h2 : c ≤ a) :
    a - c < b - c := by
  have hLe : c ≤ b := Nat.le_trans h2 (Nat.le_of_lt h1)
  have hSum : (a - c) + c < (b - c) + c := by
    rw [Nat.sub_add_cancel h2, Nat.sub_add_cancel hLe]
    exact h1
  exact nat_lt_of_add_lt_add_right hSum

private theorem nat_mod_mul_split (n a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    Nat.mod n a + a * Nat.mod (Nat.div n a) b = Nat.mod n (a * b) := by
  let q := Nat.div (Nat.div n a) b
  let r1 := Nat.mod (Nat.div n a) b
  let r0 := Nat.mod n a
  have hDiv1 : b * q + r1 = Nat.div n a := Nat.div_add_mod (Nat.div n a) b
  have hDiv0 : a * Nat.div n a + r0 = n := Nat.div_add_mod n a
  have hr0 : r0 < a := Nat.mod_lt n ha
  have hr1 : r1 < b := Nat.mod_lt (Nat.div n a) hb
  have hDecomp : n = (a * b) * q + (r0 + a * r1) := by
    have h1 : n = a * (b * q + r1) + r0 := by rw [← hDiv0, ← hDiv1]
    rw [h1, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, Nat.add_comm (a * r1) r0]
  have hBound : r0 + a * r1 < a * b := by
    have s1 : r0 + a * r1 < a + a * r1 := Nat.add_lt_add_right hr0 (a * r1)
    have s2 : a + a * r1 = a * (r1 + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [s2] at s1
    exact Nat.lt_of_lt_of_le s1 (Nat.mul_le_mul_left a hr1)
  have hStep1 : r0 + a * r1 = Nat.mod (r0 + a * r1) (a * b) :=
    (nat_mod_eq_of_lt hBound).symm
  have hStep2 : Nat.mod (r0 + a * r1) (a * b) =
      Nat.mod ((a * b) * q + (r0 + a * r1)) (a * b) :=
    (nat_mul_add_mod (a * b) q (r0 + a * r1)).symm
  have hStep3 : Nat.mod ((a * b) * q + (r0 + a * r1)) (a * b) =
      Nat.mod n (a * b) := by rw [← hDecomp]
  exact Eq.trans hStep1 (Eq.trans hStep2 hStep3)

private theorem le32_reconstruct (v : Nat) :
    Nat.mod v 256 + 256 * (Nat.mod (Nat.div v 256) 256 +
      256 * (Nat.mod (Nat.div v 65536) 256 +
        256 * Nat.mod (Nat.div v 16777216) 256)) = Nat.mod v 4294967296 := by
  have h23 : Nat.mod (Nat.div v 65536) 256 +
      256 * Nat.mod (Nat.div v 16777216) 256 =
      Nat.mod (Nat.div v 65536) 65536 := by
    rw [← nat_div_div v 65536 256]
    exact nat_mod_mul_split (Nat.div v 65536) 256 256 (by decide) (by decide)
  have h123 : Nat.mod (Nat.div v 256) 256 +
      256 * Nat.mod (Nat.div v 65536) 65536 =
      Nat.mod (Nat.div v 256) 16777216 := by
    rw [← nat_div_div v 256 256]
    exact nat_mod_mul_split (Nat.div v 256) 256 65536 (by decide) (by decide)
  rw [h23, h123]
  exact nat_mod_mul_split v 256 16777216 (by decide) (by decide)

private theorem u8_toNat_byteAt (val k : Nat) :
    (byteAt val k).toNat = Nat.mod (Nat.div val (Nat.pow 256 k)) 256 := by
  change Nat.mod (Nat.mod (Nat.div val (Nat.pow 256 k)) 256) (Nat.pow 2 8) = _
  exact nat_mod_eq_of_lt (Nat.mod_lt _ (by decide))

private theorem nat_mod_sub_of_ge_lt_two {x m : Nat}
    (hGe : m ≤ x) (hLt : x < m + m) : Nat.mod x m = x - m := by
  have hSubLt : x - m < m := by
    have h := nat_sub_lt_of_lt hLt hGe
    rw [Nat.add_sub_cancel] at h
    exact h
  have hEq : x = m + (x - m) := (Nat.add_sub_of_le hGe).symm
  have h1 : Nat.mod x m = Nat.mod (m + (x - m)) m := by rw [← hEq]
  exact Eq.trans h1 (Eq.trans (Nat.add_mod_left m (x - m))
    (nat_mod_eq_of_lt hSubLt))

private theorem addrAdd_ne_of_lt (base : UInt64) {i j : Nat}
    (hij : i < j) (hj : j < 8) :
    (addrAdd base i).toNat ≠ (addrAdd base j).toNat := by
  let x := base.toNat
  let m := Nat.pow 2 64
  have hx : x < m := base.toBitVec.toFin.isLt
  have hjM : j < m := Nat.lt_trans hj (by decide)
  change Nat.mod (x + i) m ≠ Nat.mod (x + j) m
  cases Nat.lt_or_ge (x + j) m with
  | inl hBothLt =>
    have hiLt := Nat.lt_trans (Nat.add_lt_add_left hij x) hBothLt
    rw [nat_mod_eq_of_lt hiLt, nat_mod_eq_of_lt hBothLt]
    exact Nat.ne_of_lt (Nat.add_lt_add_left hij x)
  | inr hjGe =>
    rw [nat_mod_sub_of_ge_lt_two hjGe (Nat.add_lt_add hx hjM)]
    cases Nat.lt_or_ge (x + i) m with
    | inl hiLt =>
      rw [nat_mod_eq_of_lt hiLt]
      have hSubLtJ : x + j - m < j := by
        have h2 := nat_sub_lt_of_lt (Nat.add_lt_add_right hx j) hjGe
        rw [Nat.add_comm m j, Nat.add_sub_cancel] at h2
        exact h2
      have hGe8 : 8 ≤ x + i := by
        have h2 : 8 + j ≤ m :=
          Nat.le_of_lt (Nat.lt_trans (Nat.add_lt_add_left hj 8) (by decide))
        have h4 : 8 ≤ x := Nat.le_of_add_le_add_right (Nat.le_trans h2 hjGe)
        exact Nat.le_trans h4 (Nat.le_add_right x i)
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans hSubLtJ hj) hGe8)
    | inr hiGe =>
      have hiM := Nat.lt_trans hij hjM
      rw [nat_mod_sub_of_ge_lt_two hiGe (Nat.add_lt_add hx hiM)]
      exact Nat.ne_of_lt (nat_sub_lt_of_lt (Nat.add_lt_add_left hij x) hiGe)

private theorem addrAdd_zero_toNat (base : UInt64) :
    (addrAdd base 0).toNat = base.toNat := by
  change Nat.mod (base.toNat + 0) (Nat.pow 2 64) = base.toNat
  rw [Nat.add_zero]
  exact nat_mod_eq_of_lt base.toBitVec.toFin.isLt

private theorem memWriteByte_same (mem : ByteMem) (a : UInt64) (b : UInt8) :
    memWriteByte mem a b a = b := by
  dsimp only [memWriteByte]; rw [nat_beq_refl a.toNat]; rfl

private theorem memWriteByte_other (mem : ByteMem) (a1 a2 : UInt64) (b : UInt8)
    (hNe : a2.toNat ≠ a1.toNat) : memWriteByte mem a1 b a2 = mem a2 := by
  dsimp only [memWriteByte]; rw [nat_beq_false_of_ne hNe]; rfl

private theorem memWriteByte_other_addr (mem : ByteMem) (base : UInt64)
    {i j : Nat} (hij : i < j) (hj : j < 8) (b : UInt8) :
    memWriteByte mem (addrAdd base j) b (addrAdd base i) =
      mem (addrAdd base i) :=
  memWriteByte_other mem _ _ b (addrAdd_ne_of_lt base hij hj)

private theorem memWriteByte_other_addr0 (mem : ByteMem) (base : UInt64)
    {j : Nat} (hj0 : 0 < j) (hj : j < 8) (b : UInt8) :
    memWriteByte mem (addrAdd base j) b base = mem base := by
  apply memWriteByte_other
  rw [← addrAdd_zero_toNat base]
  exact addrAdd_ne_of_lt base hj0 hj

/-- Reading immediately after writing at the same address and width recovers
`maskOf sz val` unconditionally for all 64-bit addresses (`[propext]`). -/
theorem memRead_memWrite_same (mem : ByteMem) (addr : UInt64)
    (sz : ScalarOpSize) (val : Nat) :
    memRead (memWrite mem addr sz val) addr sz = maskOf sz val := by
  cases sz with
  | s8 =>
    dsimp only [memRead, memWrite]
    rw [memWriteByte_same, u8_toNat_byteAt]
    exact congrArg (fun x => Nat.mod x 256) (nat_div_one val)
  | s16 =>
    dsimp only [memRead, memWrite, le16Nat]
    rw [memWriteByte_other_addr0 _ addr (by decide) (by decide),
        memWriteByte_same, memWriteByte_same, u8_toNat_byteAt, u8_toNat_byteAt]
    change Nat.mod (Nat.div val 1) 256 +
        256 * Nat.mod (Nat.div val 256) 256 = Nat.mod val (256 * 256)
    rw [nat_div_one]
    exact nat_mod_mul_split val 256 256 (by decide) (by decide)
  | s32 =>
    dsimp only [memRead, memWrite, le32Nat]
    rw [memWriteByte_other_addr0 _ addr (by decide) (by decide),
        memWriteByte_other_addr0 _ addr (by decide) (by decide),
        memWriteByte_other_addr0 _ addr (by decide) (by decide),
        memWriteByte_same,
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_same,
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_same, memWriteByte_same,
        u8_toNat_byteAt, u8_toNat_byteAt, u8_toNat_byteAt, u8_toNat_byteAt]
    change Nat.mod (Nat.div val 1) 256 + 256 * (Nat.mod (Nat.div val 256) 256 +
      256 * (Nat.mod (Nat.div val 65536) 256 +
        256 * Nat.mod (Nat.div val 16777216) 256)) = Nat.mod val 4294967296
    rw [nat_div_one]
    exact le32_reconstruct val
  | s64 =>
    dsimp only [memRead, memWrite, le64Nat, le32Nat]
    rw [memWriteByte_other_addr0 _ addr (by decide) (by decide),
        memWriteByte_other_addr0 _ addr (by decide) (by decide),
        memWriteByte_other_addr0 _ addr (by decide) (by decide),
        memWriteByte_other_addr0 _ addr (by decide) (by decide),
        memWriteByte_other_addr0 _ addr (by decide) (by decide),
        memWriteByte_other_addr0 _ addr (by decide) (by decide),
        memWriteByte_other_addr0 _ addr (by decide) (by decide),
        memWriteByte_same,
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_same,
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_same,
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_same,
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_same,
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_same,
        memWriteByte_other_addr _ addr (by decide) (by decide),
        memWriteByte_same, memWriteByte_same,
        u8_toNat_byteAt, u8_toNat_byteAt, u8_toNat_byteAt, u8_toNat_byteAt,
        u8_toNat_byteAt, u8_toNat_byteAt, u8_toNat_byteAt, u8_toNat_byteAt]
    let vhi := Nat.div val 4294967296
    have h4 : Nat.div val (Nat.pow 256 4) = vhi := rfl
    have h5 : Nat.div val (Nat.pow 256 5) = Nat.div vhi 256 :=
      (nat_div_div val 4294967296 256).symm
    have h6 : Nat.div val (Nat.pow 256 6) = Nat.div vhi 65536 :=
      (nat_div_div val 4294967296 65536).symm
    have h7 : Nat.div val (Nat.pow 256 7) = Nat.div vhi 16777216 :=
      (nat_div_div val 4294967296 16777216).symm
    change (Nat.mod (Nat.div val 1) 256 + 256 * (Nat.mod (Nat.div val 256) 256 +
      256 * (Nat.mod (Nat.div val 65536) 256 +
        256 * Nat.mod (Nat.div val 16777216) 256))) +
      4294967296 * (Nat.mod (Nat.div val (Nat.pow 256 4)) 256 +
        256 * (Nat.mod (Nat.div val (Nat.pow 256 5)) 256 +
          256 * (Nat.mod (Nat.div val (Nat.pow 256 6)) 256 +
            256 * Nat.mod (Nat.div val (Nat.pow 256 7)) 256))) =
      Nat.mod val (4294967296 * 4294967296)
    rw [nat_div_one, h4, h5, h6, h7, le32_reconstruct val, le32_reconstruct vhi]
    exact nat_mod_mul_split val 4294967296 4294967296 (by decide) (by decide)

/-- Writing to `[wAddr, wAddr + wSz)` leaves any byte outside that region
unchanged (`[propext]`). -/
theorem memWrite_outside (mem : ByteMem) (wAddr a : UInt64)
    (wSz : ScalarOpSize) (val : Nat)
    (hOut : ¬ inRegion a ⟨wAddr, wSz.byteWidth⟩) :
    memWrite mem wAddr wSz val a = mem a := by
  have hNe : ∀ k : Nat, k < wSz.byteWidth →
      a.toNat ≠ (addrAdd wAddr k).toNat := fun k hk hEq => hOut ⟨k, hk, hEq⟩
  have h0Pos : 0 < wSz.byteWidth := by cases wSz <;> decide
  have hNe0 : a.toNat ≠ wAddr.toNat := by
    have h0 := hNe 0 h0Pos
    rw [addrAdd_zero_toNat] at h0
    exact h0
  cases wSz with
  | s8 => exact memWriteByte_other mem wAddr a _ hNe0
  | s16 =>
    dsimp only [memWrite]
    rw [memWriteByte_other _ _ a _ (hNe 1 (by decide))]
    exact memWriteByte_other mem wAddr a _ hNe0
  | s32 =>
    dsimp only [memWrite]
    rw [memWriteByte_other _ _ a _ (hNe 3 (by decide)),
        memWriteByte_other _ _ a _ (hNe 2 (by decide)),
        memWriteByte_other _ _ a _ (hNe 1 (by decide))]
    exact memWriteByte_other mem wAddr a _ hNe0
  | s64 =>
    dsimp only [memWrite]
    rw [memWriteByte_other _ _ a _ (hNe 7 (by decide)),
        memWriteByte_other _ _ a _ (hNe 6 (by decide)),
        memWriteByte_other _ _ a _ (hNe 5 (by decide)),
        memWriteByte_other _ _ a _ (hNe 4 (by decide)),
        memWriteByte_other _ _ a _ (hNe 3 (by decide)),
        memWriteByte_other _ _ a _ (hNe 2 (by decide)),
        memWriteByte_other _ _ a _ (hNe 1 (by decide))]
    exact memWriteByte_other mem wAddr a _ hNe0

/-- Writing to a region disjoint from `[rAddr, rAddr + rSz)` preserves
`memRead` at `(rAddr, rSz)` (`[propext]`). -/
theorem memRead_memWrite_disjoint (mem : ByteMem) (wAddr rAddr : UInt64)
    (wSz rSz : ScalarOpSize) (val : Nat)
    (hDisj : disjointRegions ⟨wAddr, wSz.byteWidth⟩ ⟨rAddr, rSz.byteWidth⟩) :
    memRead (memWrite mem wAddr wSz val) rAddr rSz =
      memRead mem rAddr rSz := by
  have hByte : ∀ k : Nat, k < rSz.byteWidth →
      memWrite mem wAddr wSz val (addrAdd rAddr k) = mem (addrAdd rAddr k) :=
    fun k hk => memWrite_outside mem wAddr _ wSz val
      (fun hInW => hDisj _ hInW ⟨k, hk, rfl⟩)
  have h0Pos : 0 < rSz.byteWidth := by cases rSz <;> decide
  have hByte0 : memWrite mem wAddr wSz val rAddr = mem rAddr :=
    memWrite_outside mem wAddr rAddr wSz val
      (fun hInW => hDisj rAddr hInW ⟨0, h0Pos, (addrAdd_zero_toNat rAddr).symm⟩)
  cases rSz with
  | s8 => dsimp only [memRead]; rw [hByte0]
  | s16 => dsimp only [memRead]; rw [hByte0, hByte 1 (by decide)]
  | s32 =>
    dsimp only [memRead]
    rw [hByte0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
  | s64 =>
    dsimp only [memRead]
    rw [hByte0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide),
        hByte 4 (by decide), hByte 5 (by decide), hByte 6 (by decide),
        hByte 7 (by decide)]

/-- Non-wrapping interval separation implies `disjointRegions` (`[propext]`).
-/
theorem disjointRegions_of_noWrap (r1 r2 : MemRegion)
    (hNW1 : r1.base.toNat + r1.width ≤ Nat.pow 2 64)
    (hNW2 : r2.base.toNat + r2.width ≤ Nat.pow 2 64)
    (hSep : r1.base.toNat + r1.width ≤ r2.base.toNat ∨
            r2.base.toNat + r2.width ≤ r1.base.toNat) :
    disjointRegions r1 r2 := by
  intro a h1 h2
  cases h1 with
  | intro k1 hk1 =>
    cases h2 with
    | intro k2 hk2 =>
      have ha1 : a.toNat = r1.base.toNat + k1 := Eq.trans hk1.2
        (nat_mod_eq_of_lt (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left hk1.1 r1.base.toNat) hNW1))
      have ha2 : a.toNat = r2.base.toNat + k2 := Eq.trans hk2.2
        (nat_mod_eq_of_lt (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left hk2.1 r2.base.toNat) hNW2))
      have hEq : r1.base.toNat + k1 = r2.base.toNat + k2 :=
        Eq.trans ha1.symm ha2
      cases hSep with
      | inl h12 =>
        have hLt := Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left hk1.1 r1.base.toNat) h12
        have hGe : r2.base.toNat ≤ r1.base.toNat + k1 := by
          rw [hEq]; exact Nat.le_add_right _ _
        exact Nat.not_lt_of_ge hGe hLt
      | inr h21 =>
        have hLt := Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left hk2.1 r2.base.toNat) h21
        have hGe : r1.base.toNat ≤ r2.base.toNat + k2 := by
          rw [← hEq]; exact Nat.le_add_right _ _
        exact Nat.not_lt_of_ge hGe hLt

private theorem writeGpOpnd_mem_frame (st st' : ScalarState)
    (sz : ScalarOpSize) (dst : GpOpnd) (val : Nat) (r : MemRegion)
    (hW : writeGpOpnd st sz dst val = some st')
    (hDisj : ∀ m addr, dst = .mem m → evalMemAddr st.regs m = some addr →
      disjointRegions ⟨addr, sz.byteWidth⟩ r)
    (a : UInt64) (ha : inRegion a r) : st'.mem a = st.mem a := by
  cases dst with
  | reg _ =>
    dsimp only [writeGpOpnd] at hW; injection hW with hEq; subst hEq; rfl
  | highByte _ =>
    dsimp only [writeGpOpnd] at hW
    cases sz with
    | s8 => injection hW with hEq; subst hEq; rfl
    | s16 | s32 | s64 => nomatch hW
  | mem m =>
    dsimp only [writeGpOpnd] at hW
    cases hAddr : evalMemAddr st.regs m with
    | none => rw [hAddr] at hW; nomatch hW
    | some addr =>
      rw [hAddr] at hW; injection hW with hEq; subst hEq
      exact memWrite_outside st.mem addr a sz val
        (fun hIn => hDisj m addr rfl hAddr a hIn ha)

/-- Two byte memories agree on every address in an optional `MemRegion`. -/
@[expose] def memAgreeOnFootprint (fp : Option MemRegion)
    (m1 m2 : ByteMem) : Prop :=
  match fp with
  | none => True
  | some r => ∀ a : UInt64, inRegion a r → m1 a = m2 a

private theorem flag_undef_false_of_disjoint {a b : FlagMask}
    (h : flagMaskDisjoint a b = true) :
    (a.cf = true → !b.cf = true) ∧
    (a.pf = true → !b.pf = true) ∧
    (a.af = true → !b.af = true) ∧
    (a.zf = true → !b.zf = true) ∧
    (a.sf = true → !b.sf = true) ∧
    (a.of = true → !b.of = true) := by
  dsimp only [flagMaskDisjoint] at h
  have h1 := wsBandLeft h; have hOf := wsBandRight h
  have h2 := wsBandLeft h1; have hSf := wsBandRight h1
  have h3 := wsBandLeft h2; have hZf := wsBandRight h2
  have h4 := wsBandLeft h3; have hAf := wsBandRight h3
  have hCf := wsBandLeft h4; have hPf := wsBandRight h4
  exact ⟨fun ha => by rw [ha] at hCf; exact hCf,
         fun ha => by rw [ha] at hPf; exact hPf,
         fun ha => by rw [ha] at hAf; exact hAf,
         fun ha => by rw [ha] at hZf; exact hZf,
         fun ha => by rw [ha] at hSf; exact hSf,
         fun ha => by rw [ha] at hOf; exact hOf⟩

/-- `evalCond?` is invariant under arbitrary demonic changes to status flags
marked undefined in `undef` (`[]` axioms). -/
theorem evalCond?_congr_defined (cc : CondCode) (f1 f2 : RFlags)
    (undef : FlagMask)
    (hDef : FlagsAgreeOn (FlagMask.andNot FlagMask.all undef) f1 f2) :
    evalCond? cc f1 undef = evalCond? cc f2 undef := by
  dsimp only [evalCond?]
  cases hD : flagMaskDisjoint (condCodeReadsFlags cc) undef with
  | false => rfl
  | true =>
    change some (evalCond cc f1) = some (evalCond cc f2)
    apply congrArg some
    have hu := flag_undef_false_of_disjoint hD
    cases cc with
    | o => exact hDef.2.2.2.2.2 (hu.2.2.2.2.2 rfl)
    | no => exact congrArg not (hDef.2.2.2.2.2 (hu.2.2.2.2.2 rfl))
    | b => exact hDef.1 (hu.1 rfl)
    | ae => exact congrArg not (hDef.1 (hu.1 rfl))
    | e => exact hDef.2.2.2.1 (hu.2.2.2.1 rfl)
    | ne => exact congrArg not (hDef.2.2.2.1 (hu.2.2.2.1 rfl))
    | be =>
      dsimp only [evalCond]
      rw [hDef.1 (hu.1 rfl), hDef.2.2.2.1 (hu.2.2.2.1 rfl)]
    | a =>
      dsimp only [evalCond]
      rw [hDef.1 (hu.1 rfl), hDef.2.2.2.1 (hu.2.2.2.1 rfl)]
    | s => exact hDef.2.2.2.2.1 (hu.2.2.2.2.1 rfl)
    | ns => exact congrArg not (hDef.2.2.2.2.1 (hu.2.2.2.2.1 rfl))
    | p => exact hDef.2.1 (hu.2.1 rfl)
    | np => exact congrArg not (hDef.2.1 (hu.2.1 rfl))
    | l =>
      dsimp only [evalCond]
      rw [hDef.2.2.2.2.1 (hu.2.2.2.2.1 rfl), hDef.2.2.2.2.2 (hu.2.2.2.2.2 rfl)]
    | ge =>
      dsimp only [evalCond]
      rw [hDef.2.2.2.2.1 (hu.2.2.2.2.1 rfl), hDef.2.2.2.2.2 (hu.2.2.2.2.2 rfl)]
    | le =>
      dsimp only [evalCond]
      rw [hDef.2.2.2.1 (hu.2.2.2.1 rfl), hDef.2.2.2.2.1 (hu.2.2.2.2.1 rfl),
          hDef.2.2.2.2.2 (hu.2.2.2.2.2 rfl)]
    | g =>
      dsimp only [evalCond]
      rw [hDef.2.2.2.1 (hu.2.2.2.1 rfl), hDef.2.2.2.2.1 (hu.2.2.2.2.1 rfl),
          hDef.2.2.2.2.2 (hu.2.2.2.2.2 rfl)]

/-- Step-level memory frame theorem: any byte inside a region `r` disjoint from
`writeFootprint st ins` is unchanged by `stepScalar` (`[propext]`). -/
theorem stepScalar_mem_frame (st st' : ScalarState) (ins : ScalarInsn)
    (len : Nat) (r : MemRegion)
    (hStep : stepScalar st ins len = some st')
    (hDisj : disjointFootprint (writeFootprint st ins) r)
    (a : UInt64) (ha : inRegion a r) :
    st'.mem a = st.mem a := by
  dsimp only [stepScalar] at hStep
  cases hHalt : st.halted with
  | true => rw [wsIteTrue hHalt] at hStep; nomatch hStep
  | false =>
    rw [wsIteFalse hHalt] at hStep
    dsimp only [writeFootprint] at hDisj
    cases hLow : lowerScalar ins with
    | none => rw [hLow] at hStep; nomatch hStep
    | some op =>
      rw [hLow] at hStep hDisj
      dsimp only [stepOp, opWriteFootprint, disjointFootprint] at hStep hDisj
      cases op with
      | lea sz dst m =>
        dsimp only at hStep
        cases hA : evalMemAddr st.regs m with
        | none => rw [hA] at hStep; nomatch hStep
        | some _ => rw [hA] at hStep; injection hStep with hEq; subst hEq; rfl
      | mov sz dst src =>
        dsimp only at hStep hDisj
        cases hM2M : isMemToMem dst src with
        | true => rw [wsIteTrue hM2M] at hStep; nomatch hStep
        | false =>
          rw [wsIteFalse hM2M] at hStep
          cases hR : readScalarSrc st sz src with
          | none => rw [hR] at hStep; nomatch hStep
          | some v =>
            rw [hR] at hStep
            exact writeGpOpnd_mem_frame { st with rip := st.rip + len } st' sz
              dst v r hStep (fun m addr hDst hA => by
                subst hDst; dsimp only at hDisj; rw [hA] at hDisj; exact hDisj)
              a ha
      | ext isS dsz ssz dst src =>
        dsimp only at hStep
        cases hR : readGpOpnd st ssz src with
        | none => rw [hR] at hStep; nomatch hStep
        | some _ => rw [hR] at hStep; injection hStep with hEq; subst hEq; rfl
      | alu sz aop dst rhsSrc =>
        dsimp only at hStep hDisj
        cases hM2M : isMemToMem dst rhsSrc with
        | true => rw [wsIteTrue hM2M] at hStep; nomatch hStep
        | false =>
          rw [wsIteFalse hM2M] at hStep
          cases hL : readGpOpnd st sz dst with
          | none => rw [hL] at hStep; nomatch hStep
          | some lhs =>
            rw [hL] at hStep
            cases hR : readScalarSrc st sz rhsSrc with
            | none => rw [hR] at hStep; nomatch hStep
            | some rhs =>
              rw [hR] at hStep
              cases aop with
              | cmp | test =>
                dsimp only [execAlu] at hStep
                injection hStep with hEq; subst hEq; rfl
              | add | sub | and | or | xor =>
                dsimp only [execAlu] at hStep
                exact writeGpOpnd_mem_frame
                  { st with flags := _, undefFlags := _, rip := st.rip + len }
                  st' sz dst _ r hStep (fun m addr hDst hA => by
                    subst hDst; dsimp only at hDisj; rw [hA] at hDisj; exact hDisj)
                  a ha
              | adc | sbb =>
                dsimp only [execAlu] at hStep
                cases hUcf : st.undefFlags.cf with
                | true => rw [wsIteTrue hUcf] at hStep; nomatch hStep
                | false =>
                  rw [wsIteFalse hUcf] at hStep
                  exact writeGpOpnd_mem_frame
                    { st with flags := _, undefFlags := _, rip := st.rip + len }
                    st' sz dst _ r hStep (fun m addr hDst hA => by
                      subst hDst; dsimp only at hDisj; rw [hA] at hDisj; exact hDisj)
                    a ha
      | imul sz dst lhsSrc rhsSrc =>
        dsimp only at hStep
        cases hM2M : isTwoMemSrcs lhsSrc rhsSrc with
        | true => rw [wsIteTrue hM2M] at hStep; nomatch hStep
        | false =>
          rw [wsIteFalse hM2M] at hStep
          cases hL : readScalarSrc st sz lhsSrc with
          | none => rw [hL] at hStep; nomatch hStep
          | some _ =>
            rw [hL] at hStep
            cases hR : readScalarSrc st sz rhsSrc with
            | none => rw [hR] at hStep; nomatch hStep
            | some _ =>
              rw [hR] at hStep; injection hStep with hEq; subst hEq; rfl
      | incDec isDec sz dst =>
        dsimp only at hStep hDisj
        cases hR : readGpOpnd st sz dst with
        | none => rw [hR] at hStep; nomatch hStep
        | some _ =>
          rw [hR] at hStep
          exact writeGpOpnd_mem_frame
            { st with flags := _, undefFlags := _, rip := st.rip + len }
            st' sz dst _ r hStep (fun m addr hDst hA => by
              subst hDst; dsimp only at hDisj; rw [hA] at hDisj; exact hDisj)
            a ha
      | negNot isNeg sz dst =>
        dsimp only at hStep hDisj
        cases hR : readGpOpnd st sz dst with
        | none => rw [hR] at hStep; nomatch hStep
        | some _ =>
          rw [hR] at hStep
          cases isNeg with
          | true =>
            dsimp only at hStep
            exact writeGpOpnd_mem_frame
              { st with flags := _, undefFlags := _, rip := st.rip + len }
              st' sz dst _ r hStep (fun m addr hDst hA => by
                subst hDst; dsimp only at hDisj; rw [hA] at hDisj; exact hDisj)
              a ha
          | false =>
            dsimp only at hStep
            exact writeGpOpnd_mem_frame { st with rip := st.rip + len }
              st' sz dst _ r hStep (fun m addr hDst hA => by
                subst hDst; dsimp only at hDisj; rw [hA] at hDisj; exact hDisj)
              a ha
      | shift sz sop dst cntOpt =>
        dsimp only at hStep hDisj
        cases hR : readGpOpnd st sz dst with
        | none => rw [hR] at hStep; nomatch hStep
        | some _ =>
          rw [hR] at hStep
          exact writeGpOpnd_mem_frame
            { st with flags := _, undefFlags := _, rip := st.rip + len }
            st' sz dst _ r hStep (fun m addr hDst hA => by
              subst hDst; dsimp only at hDisj; rw [hA] at hDisj; exact hDisj)
            a ha
      | rotate sz rop dst cntOpt =>
        dsimp only at hStep hDisj
        cases hR : readGpOpnd st sz dst with
        | none => rw [hR] at hStep; nomatch hStep
        | some _ =>
          rw [hR] at hStep
          exact writeGpOpnd_mem_frame
            { st with flags := _, undefFlags := _, rip := st.rip + len }
            st' sz dst _ r hStep (fun m addr hDst hA => by
              subst hDst; dsimp only at hDisj; rw [hA] at hDisj; exact hDisj)
            a ha
      | cmov cc sz dst src =>
        dsimp only at hStep
        cases hC : evalCond? cc st.flags st.undefFlags with
        | none => rw [hC] at hStep; nomatch hStep
        | some _ =>
          rw [hC] at hStep
          cases hR : readGpOpnd st sz src with
          | none => rw [hR] at hStep; nomatch hStep
          | some _ => rw [hR] at hStep; injection hStep with hEq; subst hEq; rfl
      | bswap is64 dst =>
        dsimp only at hStep; injection hStep with hEq; subst hEq; rfl
      | setcc cc dst =>
        dsimp only at hStep hDisj
        cases hC : evalCond? cc st.flags st.undefFlags with
        | none => rw [hC] at hStep; nomatch hStep
        | some _ =>
          rw [hC] at hStep
          exact writeGpOpnd_mem_frame { st with rip := st.rip + len } st' .s8
            dst _ r hStep (fun m addr hDst hA => by
              subst hDst; dsimp only at hDisj; rw [hA] at hDisj; exact hDisj)
            a ha
      | cdqCqo is64 =>
        dsimp only at hStep; injection hStep with hEq; subst hEq; rfl
      | branch ccOpt disp =>
        dsimp only at hStep
        cases ccOpt with
        | none =>
          dsimp only at hStep
          cases hT : targetRip? (st.rip + len) disp with
          | none => rw [hT] at hStep; nomatch hStep
          | some _ => rw [hT] at hStep; injection hStep with hEq; subst hEq; rfl
        | some cc =>
          dsimp only at hStep
          cases hC : evalCond? cc st.flags st.undefFlags with
          | none => rw [hC] at hStep; nomatch hStep
          | some b =>
            rw [hC] at hStep
            cases b with
            | false => injection hStep with hEq; subst hEq; rfl
            | true =>
              cases hT : targetRip? (st.rip + len) disp with
              | none => rw [hT] at hStep; nomatch hStep
              | some _ =>
                rw [hT] at hStep; injection hStep with hEq; subst hEq; rfl
      | nop | ret =>
        dsimp only at hStep; injection hStep with hEq; subst hEq; rfl
      | leave =>
        dsimp only at hStep
        cases hOk : (Nat.beq (Nat.mod (st.regs .rbp).toNat 8) 0 &&
            Nat.ble 8 (st.regs .rbp).toNat &&
            Nat.ble (st.regs .rsp).toNat (st.regs .rbp).toNat) with
        | false => rw [wsIteFalse hOk] at hStep; nomatch hStep
        | true =>
          rw [wsIteTrue hOk] at hStep; injection hStep with hEq; subst hEq; rfl

/-- Step-level `memRead` frame corollary: reading a region disjoint from
`writeFootprint st ins` returns the exact pre-step value (`[propext]`). -/
theorem stepScalar_memRead_frame (st st' : ScalarState) (ins : ScalarInsn)
    (len : Nat) (rAddr : UInt64) (rSz : ScalarOpSize)
    (hStep : stepScalar st ins len = some st')
    (hDisj : disjointFootprint (writeFootprint st ins) ⟨rAddr, rSz.byteWidth⟩) :
    memRead st'.mem rAddr rSz = memRead st.mem rAddr rSz := by
  have hB : ∀ k : Nat, k < rSz.byteWidth →
      st'.mem (addrAdd rAddr k) = st.mem (addrAdd rAddr k) :=
    fun k hk => stepScalar_mem_frame st st' ins len ⟨rAddr, rSz.byteWidth⟩
      hStep hDisj (addrAdd rAddr k) ⟨k, hk, rfl⟩
  have h0Pos : 0 < rSz.byteWidth := by cases rSz <;> decide
  have hB0 : st'.mem rAddr = st.mem rAddr :=
    stepScalar_mem_frame st st' ins len ⟨rAddr, rSz.byteWidth⟩ hStep hDisj
      rAddr ⟨0, h0Pos, (addrAdd_zero_toNat rAddr).symm⟩
  cases rSz with
  | s8 => dsimp only [memRead]; rw [hB0]
  | s16 => dsimp only [memRead]; rw [hB0, hB 1 (by decide)]
  | s32 =>
    dsimp only [memRead]
    rw [hB0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide)]
  | s64 =>
    dsimp only [memRead]
    rw [hB0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide),
        hB 4 (by decide), hB 5 (by decide), hB 6 (by decide),
        hB 7 (by decide)]

private theorem memRead_congr (m1 m2 : ByteMem) (addr : UInt64)
    (sz : ScalarOpSize)
    (hAg : ∀ a : UInt64, inRegion a ⟨addr, sz.byteWidth⟩ → m1 a = m2 a) :
    memRead m1 addr sz = memRead m2 addr sz := by
  have hB : ∀ k : Nat, k < sz.byteWidth →
      m1 (addrAdd addr k) = m2 (addrAdd addr k) :=
    fun k hk => hAg (addrAdd addr k) ⟨k, hk, rfl⟩
  have h0Pos : 0 < sz.byteWidth := by cases sz <;> decide
  have hB0 : m1 addr = m2 addr :=
    hAg addr ⟨0, h0Pos, (addrAdd_zero_toNat addr).symm⟩
  cases sz with
  | s8 => dsimp only [memRead]; rw [hB0]
  | s16 => dsimp only [memRead]; rw [hB0, hB 1 (by decide)]
  | s32 =>
    dsimp only [memRead]
    rw [hB0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide)]
  | s64 =>
    dsimp only [memRead]
    rw [hB0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide),
        hB 4 (by decide), hB 5 (by decide), hB 6 (by decide),
        hB 7 (by decide)]

private theorem memWriteByte_eq_of_eq_or_eq (m1 m2 : ByteMem)
    (addr a : UInt64) (b : UInt8)
    (h : a.toNat = addr.toNat ∨ m1 a = m2 a) :
    memWriteByte m1 addr b a = memWriteByte m2 addr b a := by
  dsimp only [memWriteByte]
  cases hb : Nat.beq a.toNat addr.toNat with
  | true => rfl
  | false =>
    cases h with
    | inl hEq =>
      have hT : Nat.beq a.toNat addr.toNat = true := by
        rw [hEq]; exact nat_beq_refl addr.toNat
      rw [hT] at hb; nomatch hb
    | inr hM => exact hM

private theorem memWrite_inRegion_eq (m1 m2 : ByteMem) (addr a : UInt64)
    (sz : ScalarOpSize) (val : Nat)
    (hIn : inRegion a ⟨addr, sz.byteWidth⟩) :
    memWrite m1 addr sz val a = memWrite m2 addr sz val a := by
  cases hIn with
  | intro k hk =>
    have hEqA : a.toNat = (addrAdd addr k).toNat := hk.2
    cases sz with
    | s8 =>
      cases k with
      | zero =>
        exact memWriteByte_eq_of_eq_or_eq m1 m2 addr a _
          (Or.inl (Eq.trans hEqA (addrAdd_zero_toNat addr)))
      | succ k' =>
        exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 1 k') hk.1)
    | s16 =>
      dsimp only [memWrite]
      cases k with
      | zero =>
        exact memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
          (memWriteByte_eq_of_eq_or_eq m1 m2 addr a _
            (Or.inl (Eq.trans hEqA (addrAdd_zero_toNat addr)))))
      | succ k1 =>
        cases k1 with
        | zero => exact memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inl hEqA)
        | succ k' =>
          exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 k') hk.1)
    | s32 =>
      dsimp only [memWrite]
      cases k with
      | zero =>
        exact memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
          (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
            (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
              (memWriteByte_eq_of_eq_or_eq m1 m2 addr a _
                (Or.inl (Eq.trans hEqA (addrAdd_zero_toNat addr)))))))))
      | succ k1 =>
        cases k1 with
        | zero =>
          exact memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
            (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
              (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inl hEqA)))))
        | succ k2 =>
          cases k2 with
          | zero =>
            exact memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
              (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inl hEqA)))
          | succ k3 =>
            cases k3 with
            | zero =>
              exact memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inl hEqA)
            | succ k' =>
              exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 k') hk.1)
    | s64 =>
      dsimp only [memWrite]
      cases k with
      | zero =>
        exact memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
          (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
            (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
              (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                  (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                    (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                      (memWriteByte_eq_of_eq_or_eq m1 m2 addr a _
                        (Or.inl (Eq.trans hEqA (addrAdd_zero_toNat addr)))))))))))))))))
      | succ k1 =>
        cases k1 with
        | zero =>
          exact memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
            (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
              (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                  (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                    (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                      (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inl hEqA)))))))))))))
        | succ k2 =>
          cases k2 with
          | zero =>
            exact memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
              (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                  (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                    (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                      (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inl hEqA)))))))))))
          | succ k3 =>
            cases k3 with
            | zero =>
              exact memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                  (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                    (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                      (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inl hEqA)))))))))
            | succ k4 =>
              cases k4 with
              | zero =>
                exact memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                  (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                    (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                      (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inl hEqA)))))))
              | succ k5 =>
                cases k5 with
                | zero =>
                  exact memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                    (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                      (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inl hEqA)))))
                | succ k6 =>
                  cases k6 with
                  | zero =>
                    exact memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inr
                      (memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inl hEqA)))
                  | succ k7 =>
                    cases k7 with
                    | zero =>
                      exact memWriteByte_eq_of_eq_or_eq _ _ _ a _ (Or.inl hEqA)
                    | succ k' =>
                      exact False.elim
                        (Nat.not_lt_of_ge (Nat.le_add_left 8 k') hk.1)

private theorem readGpOpnd_mem_congr (st : ScalarState) (mem2 : ByteMem)
    (sz : ScalarOpSize) (op : GpOpnd)
    (hAg : ∀ m addr, op = .mem m → evalMemAddr st.regs m = some addr →
      ∀ a : UInt64, inRegion a ⟨addr, sz.byteWidth⟩ → st.mem a = mem2 a) :
    readGpOpnd { st with mem := mem2 } sz op = readGpOpnd st sz op := by
  cases op with
  | reg _ | highByte _ => rfl
  | mem m =>
    dsimp only [readGpOpnd]
    cases hA : evalMemAddr st.regs m with
    | none => rfl
    | some addr =>
      exact congrArg some
        (memRead_congr mem2 st.mem addr sz
          (fun a ha => (hAg m addr rfl hA a ha).symm))

private theorem readScalarSrc_mem_congr (st : ScalarState) (mem2 : ByteMem)
    (sz : ScalarOpSize) (src : ScalarSrc)
    (hAg : ∀ m addr, src = .opnd (.mem m) → evalMemAddr st.regs m = some addr →
      ∀ a : UInt64, inRegion a ⟨addr, sz.byteWidth⟩ → st.mem a = mem2 a) :
    readScalarSrc { st with mem := mem2 } sz src = readScalarSrc st sz src := by
  cases src with
  | imm _ => rfl
  | opnd o =>
    exact readGpOpnd_mem_congr st mem2 sz o
      (fun m addr h => hAg m addr (congrArg ScalarSrc.opnd h))

private theorem writeGpOpnd_mem_congr (st st1' : ScalarState) (mem2 : ByteMem)
    (sz : ScalarOpSize) (dst : GpOpnd) (val : Nat)
    (hW : writeGpOpnd st sz dst val = some st1') :
    ∃ st2' : ScalarState,
      writeGpOpnd { st with mem := mem2 } sz dst val = some st2' ∧
      st2'.regs = st1'.regs ∧
      st2'.flags = st1'.flags ∧
      st2'.undefFlags = st1'.undefFlags ∧
      st2'.rip = st1'.rip ∧
      st2'.halted = st1'.halted ∧
      (∀ m addr, dst = .mem m → evalMemAddr st.regs m = some addr →
        ∀ a : UInt64, inRegion a ⟨addr, sz.byteWidth⟩ →
          st2'.mem a = st1'.mem a) := by
  cases dst with
  | reg _ =>
    dsimp only [writeGpOpnd] at hW; injection hW with hEq; subst hEq
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => nomatch h⟩
  | highByte _ =>
    dsimp only [writeGpOpnd] at hW
    cases sz with
    | s8 =>
      injection hW with hEq; subst hEq
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => nomatch h⟩
    | s16 | s32 | s64 => nomatch hW
  | mem m =>
    dsimp only [writeGpOpnd] at hW
    cases hA : evalMemAddr st.regs m with
    | none => rw [hA] at hW; nomatch hW
    | some addr =>
      rw [hA] at hW; injection hW with hEq; subst hEq
      refine ⟨{ st with mem := memWrite mem2 addr sz val }, ?_,
        rfl, rfl, rfl, rfl, rfl, ?_⟩
      · dsimp only [writeGpOpnd]; rw [hA]
      · intro m' addr' hEqM hA' a hIn
        injection hEqM with hM; subst hM
        rw [hA] at hA'; injection hA' with hAddr; subst hAddr
        exact memWrite_inRegion_eq mem2 st.mem addr a sz val hIn

private theorem stepOp_readFootprint_core (st st1' : ScalarState)
    (mem2 : ByteMem) (op : ScalarOp) (len : Nat)
    (hStep : stepOp st op len = some st1')
    (hAgree : memAgreeOnFootprint (opReadFootprint st op) st.mem mem2) :
    ∃ st2' : ScalarState,
      stepOp { st with mem := mem2 } op len = some st2' ∧
      st2'.regs = st1'.regs ∧
      st2'.flags = st1'.flags ∧
      st2'.undefFlags = st1'.undefFlags ∧
      st2'.rip = st1'.rip ∧
      st2'.halted = st1'.halted ∧
      (∀ w, opWriteFootprint st op = some w →
        ∀ a : UInt64, inRegion a w → st2'.mem a = st1'.mem a) := by
  dsimp only [stepOp, opReadFootprint, memAgreeOnFootprint] at hStep hAgree
  dsimp only [stepOp, opWriteFootprint]
  cases op with
  | lea sz dst m =>
    dsimp only at hStep
    cases hA : evalMemAddr st.regs m with
    | none => rw [hA] at hStep; nomatch hStep
    | some _ =>
      rw [hA] at hStep; injection hStep with hEq
      refine ⟨{ st1' with mem := mem2 }, ?_, rfl, rfl, rfl, rfl, rfl,
        fun _ hW => nomatch hW⟩
      subst hEq; dsimp only; rw [hA]
  | mov sz dst src =>
    dsimp only at hStep hAgree
    cases hM2M : isMemToMem dst src with
    | true => rw [wsIteTrue hM2M] at hStep; nomatch hStep
    | false =>
      rw [wsIteFalse hM2M] at hStep
      have hRS : readScalarSrc { st with mem := mem2 } sz src =
          readScalarSrc st sz src :=
        readScalarSrc_mem_congr st mem2 sz src (fun m addr hSrc hA a ha => by
          subst hSrc; dsimp only at hAgree; rw [hA] at hAgree; exact hAgree a ha)
      cases hR : readScalarSrc st sz src with
      | none => rw [hR] at hStep; nomatch hStep
      | some v =>
        rw [hR] at hStep
        cases writeGpOpnd_mem_congr { st with rip := st.rip + len } st1' mem2
            sz dst v hStep with
        | intro st2' h2 =>
          refine ⟨st2', ?_, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
            h2.2.2.2.2.2.1, ?_⟩
          · dsimp only; rw [wsIteFalse hM2M, hRS, hR]; exact h2.1
          · intro w hFp a ha
            cases dst with
            | reg _ | highByte _ => nomatch hFp
            | mem m =>
              dsimp only at hFp
              cases hA : evalMemAddr st.regs m with
              | none => rw [hA] at hFp; nomatch hFp
              | some addr =>
                rw [hA] at hFp; injection hFp with hW; subst hW
                exact h2.2.2.2.2.2.2 m addr rfl hA a ha
  | ext isS dsz ssz dst src =>
    dsimp only at hStep hAgree
    have hRG : readGpOpnd { st with mem := mem2 } ssz src =
        readGpOpnd st ssz src :=
      readGpOpnd_mem_congr st mem2 ssz src (fun m addr hSrc hA a ha => by
        subst hSrc; dsimp only at hAgree; rw [hA] at hAgree; exact hAgree a ha)
    cases hR : readGpOpnd st ssz src with
    | none => rw [hR] at hStep; nomatch hStep
    | some _ =>
      rw [hR] at hStep; injection hStep with hEq
      refine ⟨{ st1' with mem := mem2 }, ?_, rfl, rfl, rfl, rfl, rfl,
        fun _ hW => nomatch hW⟩
      subst hEq; dsimp only; rw [hRG, hR]
  | alu sz aop dst rhsSrc =>
    dsimp only at hStep hAgree
    cases hM2M : isMemToMem dst rhsSrc with
    | true => rw [wsIteTrue hM2M] at hStep; nomatch hStep
    | false =>
      rw [wsIteFalse hM2M] at hStep
      have hRL : readGpOpnd { st with mem := mem2 } sz dst =
          readGpOpnd st sz dst :=
        readGpOpnd_mem_congr st mem2 sz dst (fun m addr hDst hA a ha => by
          subst hDst; dsimp only at hAgree; rw [hA] at hAgree; exact hAgree a ha)
      have hRR : readScalarSrc { st with mem := mem2 } sz rhsSrc =
          readScalarSrc st sz rhsSrc :=
        readScalarSrc_mem_congr st mem2 sz rhsSrc (fun m addr hSrc hA a ha => by
          subst hSrc
          cases dst with
          | mem _ => nomatch hM2M
          | reg _ => dsimp only at hAgree; rw [hA] at hAgree; exact hAgree a ha
          | highByte _ =>
            dsimp only at hAgree; rw [hA] at hAgree; exact hAgree a ha)
      cases hL : readGpOpnd st sz dst with
      | none => rw [hL] at hStep; nomatch hStep
      | some lhs =>
        rw [hL] at hStep
        cases hR : readScalarSrc st sz rhsSrc with
        | none => rw [hR] at hStep; nomatch hStep
        | some rhs =>
          rw [hR] at hStep
          cases aop with
          | cmp | test =>
            dsimp only [execAlu] at hStep
            injection hStep with hEq
            refine ⟨{ st1' with mem := mem2 }, ?_, rfl, rfl, rfl, rfl, rfl,
              fun _ hW => ?_⟩
            · subst hEq; dsimp only [execAlu]
              rw [wsIteFalse hM2M, hRL, hRR, hL, hR]; rfl
            · cases dst <;> nomatch hW
          | add | sub | and | or | xor =>
            dsimp only [execAlu] at hStep
            cases writeGpOpnd_mem_congr
                { st with flags := _, undefFlags := _, rip := st.rip + len }
                st1' mem2 sz dst _ hStep with
            | intro st2' h2 =>
              refine ⟨st2', ?_, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
                h2.2.2.2.2.2.1, ?_⟩
              · dsimp only; rw [wsIteFalse hM2M, hRL, hRR, hL, hR]; exact h2.1
              · intro w hFp a ha
                cases dst with
                | reg _ | highByte _ => nomatch hFp
                | mem m =>
                  dsimp only at hFp
                  cases hA : evalMemAddr st.regs m with
                  | none => rw [hA] at hFp; nomatch hFp
                  | some addr =>
                    rw [hA] at hFp; injection hFp with hW; subst hW
                    exact h2.2.2.2.2.2.2 m addr rfl hA a ha
          | adc | sbb =>
            dsimp only [execAlu] at hStep
            cases hUcf : st.undefFlags.cf with
            | true => rw [wsIteTrue hUcf] at hStep; nomatch hStep
            | false =>
              rw [wsIteFalse hUcf] at hStep
              cases writeGpOpnd_mem_congr
                  { st with flags := _, undefFlags := _, rip := st.rip + len }
                  st1' mem2 sz dst _ hStep with
              | intro st2' h2 =>
                refine ⟨st2', ?_, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
                  h2.2.2.2.2.2.1, ?_⟩
                · dsimp only [execAlu]
                  rw [wsIteFalse hM2M, hRL, hRR, hL, hR]
                  dsimp only
                  rw [wsIteFalse hUcf]
                  exact h2.1
                · intro w hFp a ha
                  cases dst with
                  | reg _ | highByte _ => nomatch hFp
                  | mem m =>
                    dsimp only at hFp
                    cases hA : evalMemAddr st.regs m with
                    | none => rw [hA] at hFp; nomatch hFp
                    | some addr =>
                      rw [hA] at hFp; injection hFp with hW; subst hW
                      exact h2.2.2.2.2.2.2 m addr rfl hA a ha
  | imul sz dst lhsSrc rhsSrc =>
    dsimp only at hStep hAgree
    cases hM2M : isTwoMemSrcs lhsSrc rhsSrc with
    | true => rw [wsIteTrue hM2M] at hStep; nomatch hStep
    | false =>
      rw [wsIteFalse hM2M] at hStep
      have hRL : readScalarSrc { st with mem := mem2 } sz lhsSrc =
          readScalarSrc st sz lhsSrc :=
        readScalarSrc_mem_congr st mem2 sz lhsSrc (fun m addr hSrc hA a ha => by
          subst hSrc; dsimp only at hAgree; rw [hA] at hAgree; exact hAgree a ha)
      have hRR : readScalarSrc { st with mem := mem2 } sz rhsSrc =
          readScalarSrc st sz rhsSrc :=
        readScalarSrc_mem_congr st mem2 sz rhsSrc (fun m addr hSrc hA a ha => by
          subst hSrc
          cases lhsSrc with
          | imm _ => dsimp only at hAgree; rw [hA] at hAgree; exact hAgree a ha
          | opnd o =>
            cases o with
            | mem _ => nomatch hM2M
            | reg _ | highByte _ =>
              dsimp only at hAgree; rw [hA] at hAgree; exact hAgree a ha)
      cases hL : readScalarSrc st sz lhsSrc with
      | none => rw [hL] at hStep; nomatch hStep
      | some _ =>
        rw [hL] at hStep
        cases hR : readScalarSrc st sz rhsSrc with
        | none => rw [hR] at hStep; nomatch hStep
        | some _ =>
          rw [hR] at hStep; injection hStep with hEq
          refine ⟨{ st1' with mem := mem2 }, ?_, rfl, rfl, rfl, rfl, rfl,
            fun _ hW => nomatch hW⟩
          · subst hEq; dsimp only
            rw [wsIteFalse hM2M, hRL, hRR, hL, hR]
  | incDec isDec sz dst =>
    dsimp only at hStep hAgree
    have hRG : readGpOpnd { st with mem := mem2 } sz dst =
        readGpOpnd st sz dst :=
      readGpOpnd_mem_congr st mem2 sz dst (fun m addr hDst hA a ha => by
        subst hDst; dsimp only at hAgree; rw [hA] at hAgree; exact hAgree a ha)
    cases hR : readGpOpnd st sz dst with
    | none => rw [hR] at hStep; nomatch hStep
    | some _ =>
      rw [hR] at hStep
      cases writeGpOpnd_mem_congr
          { st with flags := _, undefFlags := _, rip := st.rip + len }
          st1' mem2 sz dst _ hStep with
      | intro st2' h2 =>
        refine ⟨st2', ?_, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
          h2.2.2.2.2.2.1, ?_⟩
        · dsimp only; rw [hRG, hR]; exact h2.1
        · intro w hFp a ha
          cases dst with
          | reg _ | highByte _ => nomatch hFp
          | mem m =>
            dsimp only at hFp
            cases hA : evalMemAddr st.regs m with
            | none => rw [hA] at hFp; nomatch hFp
            | some addr =>
              rw [hA] at hFp; injection hFp with hW; subst hW
              exact h2.2.2.2.2.2.2 m addr rfl hA a ha
  | negNot isNeg sz dst =>
    dsimp only at hStep hAgree
    have hRG : readGpOpnd { st with mem := mem2 } sz dst =
        readGpOpnd st sz dst :=
      readGpOpnd_mem_congr st mem2 sz dst (fun m addr hDst hA a ha => by
        subst hDst; dsimp only at hAgree; rw [hA] at hAgree; exact hAgree a ha)
    cases hR : readGpOpnd st sz dst with
    | none => rw [hR] at hStep; nomatch hStep
    | some _ =>
      rw [hR] at hStep
      cases isNeg with
      | true =>
        dsimp only at hStep
        cases writeGpOpnd_mem_congr
            { st with flags := _, undefFlags := _, rip := st.rip + len }
            st1' mem2 sz dst _ hStep with
        | intro st2' h2 =>
          refine ⟨st2', ?_, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
            h2.2.2.2.2.2.1, ?_⟩
          · dsimp only; rw [hRG, hR]; exact h2.1
          · intro w hFp a ha
            cases dst with
            | reg _ | highByte _ => nomatch hFp
            | mem m =>
              dsimp only at hFp
              cases hA : evalMemAddr st.regs m with
              | none => rw [hA] at hFp; nomatch hFp
              | some addr =>
                rw [hA] at hFp; injection hFp with hW; subst hW
                exact h2.2.2.2.2.2.2 m addr rfl hA a ha
      | false =>
        dsimp only at hStep
        cases writeGpOpnd_mem_congr { st with rip := st.rip + len }
            st1' mem2 sz dst _ hStep with
        | intro st2' h2 =>
          refine ⟨st2', ?_, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
            h2.2.2.2.2.2.1, ?_⟩
          · dsimp only; rw [hRG, hR]; exact h2.1
          · intro w hFp a ha
            cases dst with
            | reg _ | highByte _ => nomatch hFp
            | mem m =>
              dsimp only at hFp
              cases hA : evalMemAddr st.regs m with
              | none => rw [hA] at hFp; nomatch hFp
              | some addr =>
                rw [hA] at hFp; injection hFp with hW; subst hW
                exact h2.2.2.2.2.2.2 m addr rfl hA a ha
  | shift sz sop dst cntOpt =>
    dsimp only at hStep hAgree
    have hRG : readGpOpnd { st with mem := mem2 } sz dst =
        readGpOpnd st sz dst :=
      readGpOpnd_mem_congr st mem2 sz dst (fun m addr hDst hA a ha => by
        subst hDst; dsimp only at hAgree; rw [hA] at hAgree; exact hAgree a ha)
    cases hR : readGpOpnd st sz dst with
    | none => rw [hR] at hStep; nomatch hStep
    | some _ =>
      rw [hR] at hStep
      cases writeGpOpnd_mem_congr
          { st with flags := _, undefFlags := _, rip := st.rip + len }
          st1' mem2 sz dst _ hStep with
      | intro st2' h2 =>
        refine ⟨st2', ?_, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
          h2.2.2.2.2.2.1, ?_⟩
        · dsimp only; rw [hRG, hR]; exact h2.1
        · intro w hFp a ha
          cases dst with
          | reg _ | highByte _ => nomatch hFp
          | mem m =>
            dsimp only at hFp
            cases hA : evalMemAddr st.regs m with
            | none => rw [hA] at hFp; nomatch hFp
            | some addr =>
              rw [hA] at hFp; injection hFp with hW; subst hW
              exact h2.2.2.2.2.2.2 m addr rfl hA a ha
  | rotate sz rop dst cntOpt =>
    dsimp only at hStep hAgree
    have hRG : readGpOpnd { st with mem := mem2 } sz dst =
        readGpOpnd st sz dst :=
      readGpOpnd_mem_congr st mem2 sz dst (fun m addr hDst hA a ha => by
        subst hDst; dsimp only at hAgree; rw [hA] at hAgree; exact hAgree a ha)
    cases hR : readGpOpnd st sz dst with
    | none => rw [hR] at hStep; nomatch hStep
    | some _ =>
      rw [hR] at hStep
      cases writeGpOpnd_mem_congr
          { st with flags := _, undefFlags := _, rip := st.rip + len }
          st1' mem2 sz dst _ hStep with
      | intro st2' h2 =>
        refine ⟨st2', ?_, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
          h2.2.2.2.2.2.1, ?_⟩
        · dsimp only; rw [hRG, hR]; exact h2.1
        · intro w hFp a ha
          cases dst with
          | reg _ | highByte _ => nomatch hFp
          | mem m =>
            dsimp only at hFp
            cases hA : evalMemAddr st.regs m with
            | none => rw [hA] at hFp; nomatch hFp
            | some addr =>
              rw [hA] at hFp; injection hFp with hW; subst hW
              exact h2.2.2.2.2.2.2 m addr rfl hA a ha
  | cmov cc sz dst src =>
    dsimp only at hStep hAgree
    have hRG : readGpOpnd { st with mem := mem2 } sz src =
        readGpOpnd st sz src :=
      readGpOpnd_mem_congr st mem2 sz src (fun m addr hSrc hA a ha => by
        subst hSrc; dsimp only at hAgree; rw [hA] at hAgree; exact hAgree a ha)
    cases hC : evalCond? cc st.flags st.undefFlags with
    | none => rw [hC] at hStep; nomatch hStep
    | some _ =>
      rw [hC] at hStep
      cases hR : readGpOpnd st sz src with
      | none => rw [hR] at hStep; nomatch hStep
      | some _ =>
        rw [hR] at hStep; injection hStep with hEq
        refine ⟨{ st1' with mem := mem2 }, ?_, rfl, rfl, rfl, rfl, rfl,
          fun _ hW => nomatch hW⟩
        subst hEq; dsimp only; rw [hC, hRG, hR]
  | bswap is64 dst =>
    dsimp only at hStep; injection hStep with hEq; subst hEq
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, fun _ hW => nomatch hW⟩
  | setcc cc dst =>
    dsimp only at hStep
    cases hC : evalCond? cc st.flags st.undefFlags with
    | none => rw [hC] at hStep; nomatch hStep
    | some _ =>
      rw [hC] at hStep
      cases writeGpOpnd_mem_congr { st with rip := st.rip + len } st1' mem2
          .s8 dst _ hStep with
      | intro st2' h2 =>
        refine ⟨st2', ?_, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
          h2.2.2.2.2.2.1, ?_⟩
        · dsimp only; rw [hC]; exact h2.1
        · intro w hFp a ha
          cases dst with
          | reg _ | highByte _ => nomatch hFp
          | mem m =>
            dsimp only at hFp
            cases hA : evalMemAddr st.regs m with
            | none => rw [hA] at hFp; nomatch hFp
            | some addr =>
              rw [hA] at hFp; injection hFp with hW; subst hW
              exact h2.2.2.2.2.2.2 m addr rfl hA a ha
  | cdqCqo is64 =>
    dsimp only at hStep; injection hStep with hEq; subst hEq
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, fun _ hW => nomatch hW⟩
  | branch ccOpt disp =>
    dsimp only at hStep
    cases ccOpt with
    | none =>
      dsimp only at hStep
      cases hT : targetRip? (st.rip + len) disp with
      | none => rw [hT] at hStep; nomatch hStep
      | some _ =>
        rw [hT] at hStep; injection hStep with hEq
        refine ⟨{ st1' with mem := mem2 }, ?_, rfl, rfl, rfl, rfl, rfl,
          fun _ hW => nomatch hW⟩
        subst hEq; dsimp only; rw [hT]
    | some cc =>
      dsimp only at hStep
      cases hC : evalCond? cc st.flags st.undefFlags with
      | none => rw [hC] at hStep; nomatch hStep
      | some b =>
        rw [hC] at hStep
        cases b with
        | false =>
          injection hStep with hEq
          refine ⟨{ st1' with mem := mem2 }, ?_, rfl, rfl, rfl, rfl, rfl,
            fun _ hW => nomatch hW⟩
          subst hEq; dsimp only; rw [hC]
        | true =>
          cases hT : targetRip? (st.rip + len) disp with
          | none => rw [hT] at hStep; nomatch hStep
          | some _ =>
            rw [hT] at hStep; injection hStep with hEq
            refine ⟨{ st1' with mem := mem2 }, ?_, rfl, rfl, rfl, rfl, rfl,
              fun _ hW => nomatch hW⟩
            subst hEq; dsimp only; rw [hC, hT]
  | nop | ret =>
    dsimp only at hStep; injection hStep with hEq; subst hEq
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, fun _ hW => nomatch hW⟩
  | leave =>
    dsimp only at hStep hAgree
    cases hOk : (Nat.beq (Nat.mod (st.regs .rbp).toNat 8) 0 &&
        Nat.ble 8 (st.regs .rbp).toNat &&
        Nat.ble (st.regs .rsp).toNat (st.regs .rbp).toNat) with
    | false => rw [wsIteFalse hOk] at hStep; nomatch hStep
    | true =>
      rw [wsIteTrue hOk] at hStep; injection hStep with hEq
      have hMemEq : memRead mem2 (st.regs .rbp) .s64 =
          memRead st.mem (st.regs .rbp) .s64 :=
        memRead_congr mem2 st.mem (st.regs .rbp) .s64
          (fun a ha => (hAgree a ha).symm)
      refine ⟨{ st1' with mem := mem2 }, ?_, rfl, rfl, rfl, rfl, rfl,
        fun _ hW => nomatch hW⟩
      · subst hEq; dsimp only
        rw [hMemEq]; exact wsIteTrue rfl

/-- Soundness of `readFootprint`: if `mem2` agrees with `st.mem` on every byte
in `readFootprint st ins`, then `stepScalar` produces identical registers,
flags, undefined-flag mask, `rip`, `halted`, and written bytes, while leaving
every byte outside `writeFootprint st ins` equal to `mem2` (`[propext]`). -/
theorem stepScalar_readFootprint_sound (st st1' : ScalarState)
    (mem2 : ByteMem) (ins : ScalarInsn) (len : Nat)
    (hStep : stepScalar st ins len = some st1')
    (hAgree : memAgreeOnFootprint (readFootprint st ins) st.mem mem2) :
    ∃ st2' : ScalarState,
      stepScalar { st with mem := mem2 } ins len = some st2' ∧
      st2'.regs = st1'.regs ∧
      st2'.flags = st1'.flags ∧
      st2'.undefFlags = st1'.undefFlags ∧
      st2'.rip = st1'.rip ∧
      st2'.halted = st1'.halted ∧
      (∀ w, writeFootprint st ins = some w →
        ∀ a : UInt64, inRegion a w → st2'.mem a = st1'.mem a) ∧
      (∀ a : UInt64,
        (∀ w, writeFootprint st ins = some w → ¬ inRegion a w) →
        st2'.mem a = mem2 a) := by
  dsimp only [stepScalar] at hStep
  dsimp only [readFootprint] at hAgree
  cases hHalt : st.halted with
  | true => rw [wsIteTrue hHalt] at hStep; nomatch hStep
  | false =>
    rw [wsIteFalse hHalt] at hStep
    cases hLow : lowerScalar ins with
    | none => rw [hLow] at hStep; nomatch hStep
    | some op =>
      rw [hLow] at hStep hAgree
      cases stepOp_readFootprint_core st st1' mem2 op len hStep hAgree with
      | intro st2' h2 =>
        have hStep2 : stepScalar { st with mem := mem2 } ins len = some st2' := by
          dsimp only [stepScalar]; rw [wsIteFalse hHalt, hLow]; exact h2.1
        have hStep2F :
            stepScalar { st with mem := mem2, halted := false } ins len =
              some st2' := by
          rw [← hHalt]; exact hStep2
        refine ⟨st2', hStep2F, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
          h2.2.2.2.2.2.1, ?_, ?_⟩
        · intro w hFp a ha
          dsimp only [writeFootprint] at hFp
          rw [hLow] at hFp
          exact h2.2.2.2.2.2.2 w hFp a ha
        · intro a hNotIn
          have hDisj :
              disjointFootprint (writeFootprint { st with mem := mem2 } ins)
                ⟨a, 1⟩ := by
            change disjointFootprint (writeFootprint st ins) ⟨a, 1⟩
            cases hW : writeFootprint st ins with
            | none => exact True.intro
            | some w =>
              intro x hxW hxA
              cases hxA with
              | intro k hk =>
                cases k with
                | zero =>
                  have hXa : x.toNat = a.toNat :=
                    Eq.trans hk.2 (addrAdd_zero_toNat a)
                  cases hxW with
                  | intro kw hkw =>
                    exact hNotIn w hW ⟨kw, hkw.1, Eq.trans hXa.symm hkw.2⟩
                | succ k' =>
                  exact False.elim
                    (Nat.not_lt_of_ge (Nat.le_add_left 1 k') hk.1)
          exact stepScalar_mem_frame { st with mem := mem2 } st2' ins len
            ⟨a, 1⟩ hStep2 hDisj a
            ⟨0, Nat.zero_lt_succ 0, (addrAdd_zero_toNat a).symm⟩

/-- Writing register `r` leaves any other register `r'` unchanged (`[]` axioms).
-/
theorem writeRegSz_other (sz : ScalarOpSize) (regs : RegFile) (r r' : Gpr)
    (val : Nat) (hNe : Gpr.beq r r' = false) :
    writeRegSz sz regs r val r' = regs r' := by
  dsimp only [writeRegSz, writeReg64]; rw [hNe]; rfl

private theorem writeHighByte_other (regs : RegFile) (h : HighByteReg)
    (r' : Gpr) (val : Nat) (hNe : Gpr.beq h.parentGpr r' = false) :
    writeHighByte regs h val r' = regs r' := by
  dsimp only [writeHighByte, writeReg64]; rw [hNe]; rfl

private theorem writeGpOpnd_reg_preserved (st st' : ScalarState)
    (sz : ScalarOpSize) (dst : GpOpnd) (val : Nat) (r : Gpr)
    (hW : writeGpOpnd st sz dst val = some st')
    (hNoW : (∀ g, dst = .reg g → Gpr.beq g r = false) ∧
            (∀ h, dst = .highByte h → Gpr.beq h.parentGpr r = false)) :
    st'.regs r = st.regs r := by
  cases dst with
  | reg g =>
    dsimp only [writeGpOpnd] at hW; injection hW with hEq; subst hEq
    exact writeRegSz_other sz st.regs g r val (hNoW.1 g rfl)
  | highByte h =>
    dsimp only [writeGpOpnd] at hW
    cases sz with
    | s8 =>
      injection hW with hEq; subst hEq
      exact writeHighByte_other st.regs h r val (hNoW.2 h rfl)
    | s16 | s32 | s64 => nomatch hW
  | mem m =>
    dsimp only [writeGpOpnd] at hW
    cases hA : evalMemAddr st.regs m with
    | none => rw [hA] at hW; nomatch hW
    | some _ => rw [hA] at hW; injection hW with hEq; subst hEq; rfl

private theorem beq_false_of_listAny_singleton {g r : Gpr}
    (h : listAny (fun x => Gpr.beq x r) [g] = false) :
    Gpr.beq g r = false := by
  dsimp only [listAny] at h
  rw [Anneal.InitLemmas.listFoldrComp_cons] at h
  dsimp only [Anneal.InitLemmas.listFoldrComp] at h
  cases hb : Gpr.beq g r with
  | false => rfl
  | true => rw [hb] at h; nomatch h

private theorem beq_false_of_listAny_pair {g1 g2 r : Gpr}
    (h : listAny (fun x => Gpr.beq x r) [g1, g2] = false) :
    Gpr.beq g1 r = false ∧ Gpr.beq g2 r = false := by
  dsimp only [listAny] at h
  rw [Anneal.InitLemmas.listFoldrComp_cons,
    Anneal.InitLemmas.listFoldrComp_cons] at h
  dsimp only [Anneal.InitLemmas.listFoldrComp] at h
  cases h1 : Gpr.beq g1 r with
  | true => rw [h1] at h; nomatch h
  | false =>
    cases h2 : Gpr.beq g2 r with
    | true => rw [h1, h2] at h; nomatch h
    | false => exact ⟨rfl, rfl⟩

/-- Single-step register preservation: if `scalarInsnWritesGpr ins r = false`,
`stepScalar` preserves `st.regs r` (`[propext]`). -/
theorem stepScalar_reg_preserved (st st' : ScalarState) (ins : ScalarInsn)
    (len : Nat) (r : Gpr)
    (hStep : stepScalar st ins len = some st')
    (hNoWrite : scalarInsnWritesGpr ins r = false) :
    st'.regs r = st.regs r := by
  dsimp only [stepScalar] at hStep
  dsimp only [scalarInsnWritesGpr, scalarInsnWritesGprs] at hNoWrite
  cases hHalt : st.halted with
  | true => rw [wsIteTrue hHalt] at hStep; nomatch hStep
  | false =>
    rw [wsIteFalse hHalt] at hStep
    cases hLow : lowerScalar ins with
    | none => rw [hLow] at hStep; nomatch hStep
    | some op =>
      rw [hLow] at hStep hNoWrite
      dsimp only [stepOp, opWritesGprs] at hStep hNoWrite
      cases op with
      | lea sz dst m =>
        dsimp only at hStep hNoWrite
        cases hA : evalMemAddr st.regs m with
        | none => rw [hA] at hStep; nomatch hStep
        | some _ =>
          rw [hA] at hStep; injection hStep with hEq; subst hEq
          exact writeRegSz_other _ st.regs dst r _
            (beq_false_of_listAny_singleton hNoWrite)
      | mov sz dst src =>
        dsimp only at hStep hNoWrite
        cases hM2M : isMemToMem dst src with
        | true => rw [wsIteTrue hM2M] at hStep; nomatch hStep
        | false =>
          rw [wsIteFalse hM2M] at hStep
          cases hR : readScalarSrc st sz src with
          | none => rw [hR] at hStep; nomatch hStep
          | some v =>
            rw [hR] at hStep
            exact writeGpOpnd_reg_preserved { st with rip := st.rip + len }
              st' sz dst v r hStep
              ⟨fun g hDst => by
                 subst hDst; exact beq_false_of_listAny_singleton hNoWrite,
               fun h hDst => by
                 subst hDst; exact beq_false_of_listAny_singleton hNoWrite⟩
      | ext isS dsz ssz dst src =>
        dsimp only at hStep hNoWrite
        cases hR : readGpOpnd st ssz src with
        | none => rw [hR] at hStep; nomatch hStep
        | some _ =>
          rw [hR] at hStep; injection hStep with hEq; subst hEq
          exact writeRegSz_other _ st.regs dst r _
            (beq_false_of_listAny_singleton hNoWrite)
      | alu sz aop dst rhsSrc =>
        dsimp only at hStep hNoWrite
        cases hM2M : isMemToMem dst rhsSrc with
        | true => rw [wsIteTrue hM2M] at hStep; nomatch hStep
        | false =>
          rw [wsIteFalse hM2M] at hStep
          cases hL : readGpOpnd st sz dst with
          | none => rw [hL] at hStep; nomatch hStep
          | some lhs =>
            rw [hL] at hStep
            cases hR : readScalarSrc st sz rhsSrc with
            | none => rw [hR] at hStep; nomatch hStep
            | some rhs =>
              rw [hR] at hStep
              cases aop with
              | cmp | test =>
                dsimp only [execAlu] at hStep
                injection hStep with hEq; subst hEq; rfl
              | add | sub | and | or | xor =>
                dsimp only [execAlu] at hStep
                exact writeGpOpnd_reg_preserved
                  { st with flags := _, undefFlags := _, rip := st.rip + len }
                  st' sz dst _ r hStep
                  ⟨fun g hDst => by
                     subst hDst; exact beq_false_of_listAny_singleton hNoWrite,
                   fun h hDst => by
                     subst hDst; exact beq_false_of_listAny_singleton hNoWrite⟩
              | adc | sbb =>
                dsimp only [execAlu] at hStep
                cases hUcf : st.undefFlags.cf with
                | true => rw [wsIteTrue hUcf] at hStep; nomatch hStep
                | false =>
                  rw [wsIteFalse hUcf] at hStep
                  exact writeGpOpnd_reg_preserved
                    { st with flags := _, undefFlags := _, rip := st.rip + len }
                    st' sz dst _ r hStep
                    ⟨fun g hDst => by
                       subst hDst; exact beq_false_of_listAny_singleton hNoWrite,
                     fun h hDst => by
                       subst hDst; exact beq_false_of_listAny_singleton hNoWrite⟩
      | imul sz dst lhsSrc rhsSrc =>
        dsimp only at hStep hNoWrite
        cases hM2M : isTwoMemSrcs lhsSrc rhsSrc with
        | true => rw [wsIteTrue hM2M] at hStep; nomatch hStep
        | false =>
          rw [wsIteFalse hM2M] at hStep
          cases hL : readScalarSrc st sz lhsSrc with
          | none => rw [hL] at hStep; nomatch hStep
          | some _ =>
            rw [hL] at hStep
            cases hR : readScalarSrc st sz rhsSrc with
            | none => rw [hR] at hStep; nomatch hStep
            | some _ =>
              rw [hR] at hStep; injection hStep with hEq; subst hEq
              exact writeRegSz_other _ st.regs dst r _
                (beq_false_of_listAny_singleton hNoWrite)
      | incDec isDec sz dst =>
        dsimp only at hStep hNoWrite
        cases hR : readGpOpnd st sz dst with
        | none => rw [hR] at hStep; nomatch hStep
        | some _ =>
          rw [hR] at hStep
          exact writeGpOpnd_reg_preserved
            { st with flags := _, undefFlags := _, rip := st.rip + len }
            st' sz dst _ r hStep
            ⟨fun g hDst => by
               subst hDst; exact beq_false_of_listAny_singleton hNoWrite,
             fun h hDst => by
               subst hDst; exact beq_false_of_listAny_singleton hNoWrite⟩
      | negNot isNeg sz dst =>
        dsimp only at hStep hNoWrite
        cases hR : readGpOpnd st sz dst with
        | none => rw [hR] at hStep; nomatch hStep
        | some _ =>
          rw [hR] at hStep
          cases isNeg with
          | true =>
            dsimp only at hStep
            exact writeGpOpnd_reg_preserved
              { st with flags := _, undefFlags := _, rip := st.rip + len }
              st' sz dst _ r hStep
              ⟨fun g hDst => by
                 subst hDst; exact beq_false_of_listAny_singleton hNoWrite,
               fun h hDst => by
                 subst hDst; exact beq_false_of_listAny_singleton hNoWrite⟩
          | false =>
            dsimp only at hStep
            exact writeGpOpnd_reg_preserved { st with rip := st.rip + len }
              st' sz dst _ r hStep
              ⟨fun g hDst => by
                 subst hDst; exact beq_false_of_listAny_singleton hNoWrite,
               fun h hDst => by
                 subst hDst; exact beq_false_of_listAny_singleton hNoWrite⟩
      | shift sz sop dst cntOpt =>
        dsimp only at hStep hNoWrite
        cases hR : readGpOpnd st sz dst with
        | none => rw [hR] at hStep; nomatch hStep
        | some _ =>
          rw [hR] at hStep
          exact writeGpOpnd_reg_preserved
            { st with flags := _, undefFlags := _, rip := st.rip + len }
            st' sz dst _ r hStep
            ⟨fun g hDst => by
               subst hDst; exact beq_false_of_listAny_singleton hNoWrite,
             fun h hDst => by
               subst hDst; exact beq_false_of_listAny_singleton hNoWrite⟩
      | rotate sz rop dst cntOpt =>
        dsimp only at hStep hNoWrite
        cases hR : readGpOpnd st sz dst with
        | none => rw [hR] at hStep; nomatch hStep
        | some _ =>
          rw [hR] at hStep
          exact writeGpOpnd_reg_preserved
            { st with flags := _, undefFlags := _, rip := st.rip + len }
            st' sz dst _ r hStep
            ⟨fun g hDst => by
               subst hDst; exact beq_false_of_listAny_singleton hNoWrite,
             fun h hDst => by
               subst hDst; exact beq_false_of_listAny_singleton hNoWrite⟩
      | cmov cc sz dst src =>
        dsimp only at hStep hNoWrite
        cases hC : evalCond? cc st.flags st.undefFlags with
        | none => rw [hC] at hStep; nomatch hStep
        | some _ =>
          rw [hC] at hStep
          cases hR : readGpOpnd st sz src with
          | none => rw [hR] at hStep; nomatch hStep
          | some _ =>
            rw [hR] at hStep; injection hStep with hEq; subst hEq
            exact writeRegSz_other _ st.regs dst r _
              (beq_false_of_listAny_singleton hNoWrite)
      | bswap is64 dst =>
        dsimp only at hStep hNoWrite
        injection hStep with hEq; subst hEq
        exact writeRegSz_other _ st.regs dst r _
          (beq_false_of_listAny_singleton hNoWrite)
      | setcc cc dst =>
        dsimp only at hStep hNoWrite
        cases hC : evalCond? cc st.flags st.undefFlags with
        | none => rw [hC] at hStep; nomatch hStep
        | some _ =>
          rw [hC] at hStep
          exact writeGpOpnd_reg_preserved { st with rip := st.rip + len }
            st' .s8 dst _ r hStep
            ⟨fun g hDst => by
               subst hDst; exact beq_false_of_listAny_singleton hNoWrite,
             fun h hDst => by
               subst hDst; exact beq_false_of_listAny_singleton hNoWrite⟩
      | cdqCqo is64 =>
        dsimp only at hStep hNoWrite
        injection hStep with hEq; subst hEq
        exact writeRegSz_other _ st.regs .rdx r _
          (beq_false_of_listAny_singleton hNoWrite)
      | branch ccOpt disp =>
        dsimp only at hStep
        cases ccOpt with
        | none =>
          dsimp only at hStep
          cases hT : targetRip? (st.rip + len) disp with
          | none => rw [hT] at hStep; nomatch hStep
          | some _ => rw [hT] at hStep; injection hStep with hEq; subst hEq; rfl
        | some cc =>
          dsimp only at hStep
          cases hC : evalCond? cc st.flags st.undefFlags with
          | none => rw [hC] at hStep; nomatch hStep
          | some b =>
            rw [hC] at hStep
            cases b with
            | false => injection hStep with hEq; subst hEq; rfl
            | true =>
              cases hT : targetRip? (st.rip + len) disp with
              | none => rw [hT] at hStep; nomatch hStep
              | some _ =>
                rw [hT] at hStep; injection hStep with hEq; subst hEq; rfl
      | nop =>
        dsimp only at hStep; injection hStep with hEq; subst hEq; rfl
      | leave =>
        dsimp only at hStep hNoWrite
        cases hOk : (Nat.beq (Nat.mod (st.regs .rbp).toNat 8) 0 &&
            Nat.ble 8 (st.regs .rbp).toNat &&
            Nat.ble (st.regs .rsp).toNat (st.regs .rbp).toNat) with
        | false => rw [wsIteFalse hOk] at hStep; nomatch hStep
        | true =>
          rw [wsIteTrue hOk] at hStep; injection hStep with hEq; subst hEq
          have hNe := beq_false_of_listAny_pair hNoWrite
          dsimp only [writeReg64]; rw [hNe.2, hNe.1]; rfl
      | ret =>
        dsimp only at hStep hNoWrite
        injection hStep with hEq; subst hEq
        have hNe := beq_false_of_listAny_singleton hNoWrite
        dsimp only [writeReg64]; rw [hNe]; rfl

private theorem gpr_eq_of_beq_true {a b : Gpr} (h : Gpr.beq a b = true) :
    a = b := by cases a <;> cases b <;> first | rfl | nomatch h

private theorem listAny_beq_false_of_listAll_not_cs (gs : List Gpr) (r : Gpr)
    (hAll : listAll (fun g => !g.isCalleeSaved) gs = true)
    (hCs : r.isCalleeSaved = true) :
    listAny (fun g => Gpr.beq g r) gs = false := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    dsimp only [listAll] at hAll
    rw [Anneal.InitLemmas.listFoldrComp_cons] at hAll
    dsimp only [listAny]
    rw [Anneal.InitLemmas.listFoldrComp_cons]
    have hNe : Gpr.beq g r = false := by
      cases hb : Gpr.beq g r with
      | false => rfl
      | true =>
        have hEq := gpr_eq_of_beq_true hb; subst hEq
        have hgNot := wsBandLeft hAll
        rw [hCs] at hgNot; nomatch hgNot
    rw [hNe]
    exact ih (wsBandRight hAll)

/-- Single-step callee-saved GPR preservation (`rbx`, `rbp`, `r12`–`r15`)
(`[propext]`). -/
theorem stepScalar_calleeSaved_preserved (st st' : ScalarState)
    (ins : ScalarInsn) (len : Nat) (r : Gpr)
    (hStep : stepScalar st ins len = some st')
    (hPres : scalarInsnPreservesCalleeSaved ins = true)
    (hCs : r.isCalleeSaved = true) :
    st'.regs r = st.regs r :=
  stepScalar_reg_preserved st st' ins len r hStep
    (listAny_beq_false_of_listAll_not_cs
      (scalarInsnWritesGprs ins) r hPres hCs)

/-- Straight-line instruction-sequence callee-saved GPR preservation
(`[propext]`). -/
theorem evalSeq_calleeSaved_preserved (insns : List (Nat × ScalarInsn))
    (st st' : ScalarState) (r : Gpr)
    (hEval : evalSeq insns st = some st')
    (hPres : listAll (fun p => scalarInsnPreservesCalleeSaved p.2) insns = true)
    (hCs : r.isCalleeSaved = true) :
    st'.regs r = st.regs r := by
  induction insns generalizing st with
  | nil => dsimp only [evalSeq] at hEval; injection hEval with hEq; subst hEq; rfl
  | cons hd tl ih =>
    cases hd with
    | mk len ins =>
      dsimp only [evalSeq] at hEval
      rw [Anneal.InitLemmas.listFoldrComp_cons] at hEval
      dsimp only [listAll] at hPres
      rw [Anneal.InitLemmas.listFoldrComp_cons] at hPres
      cases hStep : stepScalar st ins len with
      | none => rw [hStep] at hEval; nomatch hEval
      | some st1 =>
        rw [hStep] at hEval
        exact Eq.trans (ih st1 hEval (wsBandRight hPres))
          (stepScalar_calleeSaved_preserved st st1 ins len r hStep
            (wsBandLeft hPres) hCs)

private theorem listFind_satisfies_listAll {α : Type} (p q : α → Bool)
    (xs : List α) (x : α)
    (hFind : listFind? p xs = some x) (hAll : listAll q xs = true) :
    q x = true := by
  induction xs with
  | nil => nomatch hFind
  | cons hd tl ih =>
    dsimp only [listFind?] at hFind
    rw [Anneal.InitLemmas.listFoldrComp_cons] at hFind
    dsimp only [listAll] at hAll
    rw [Anneal.InitLemmas.listFoldrComp_cons] at hAll
    cases hp : p hd with
    | true =>
      rw [wsIteTrue hp] at hFind; injection hFind with hEq; subst hEq
      exact wsBandLeft hAll
    | false =>
      rw [wsIteFalse hp] at hFind; exact ih hFind (wsBandRight hAll)

private theorem evalSteps_succ (prog : List (Nat × Nat × ScalarInsn))
    (k : Nat) (st : ScalarState) :
    evalSteps prog (k + 1) st =
      if st.halted then some st
      else match fetchInsn prog st.rip with
        | none => none
        | some (len, ins) =>
          match stepScalar st ins len with
          | none => none
          | some s' => evalSteps prog k s' := rfl

/-- Program-level bounded-step callee-saved GPR preservation (`[propext]`). -/
theorem evalSteps_calleeSaved_preserved
    (prog : List (Nat × Nat × ScalarInsn)) (fuel : Nat)
    (st st' : ScalarState) (r : Gpr)
    (hEval : evalSteps prog fuel st = some st')
    (hPres : listAll (fun e => scalarInsnPreservesCalleeSaved e.2.2) prog = true)
    (hCs : r.isCalleeSaved = true) :
    st'.regs r = st.regs r := by
  induction fuel generalizing st with
  | zero => dsimp only [evalSteps] at hEval; injection hEval with hEq; subst hEq; rfl
  | succ k ih =>
    rw [evalSteps_succ] at hEval
    cases hHalt : st.halted with
    | true =>
      rw [wsIteTrue hHalt] at hEval; injection hEval with hEq; subst hEq; rfl
    | false =>
      rw [wsIteFalse hHalt] at hEval
      cases hFetch : fetchInsn prog st.rip with
      | none => rw [hFetch] at hEval; nomatch hEval
      | some p =>
        rw [hFetch] at hEval
        cases p with
        | mk len ins =>
          dsimp only at hEval
          cases hStep : stepScalar st ins len with
          | none => rw [hStep] at hEval; nomatch hEval
          | some st1 =>
            rw [hStep] at hEval
            dsimp only [fetchInsn] at hFetch
            cases hFind : listFind? (fun e => Nat.beq e.1 st.rip) prog with
            | none => rw [hFind] at hFetch; nomatch hFetch
            | some entry =>
              rw [hFind] at hFetch
              injection hFetch with hPair
              have hInsEq : entry.2.2 = ins := congrArg Prod.snd hPair
              have hInsPres : scalarInsnPreservesCalleeSaved ins = true := by
                rw [← hInsEq]
                exact listFind_satisfies_listAll _ _ prog entry hFind hPres
              exact Eq.trans (ih st1 hEval)
                (stepScalar_calleeSaved_preserved st st1 ins len r hStep
                  hInsPres hCs)

/-- Straight-line multi-instruction composition (`[propext]`). -/
theorem evalSeq_append (xs ys : List (Nat × ScalarInsn))
    (st st1 : ScalarState) (h1 : evalSeq xs st = some st1) :
    evalSeq (xs ++ ys) st = evalSeq ys st1 := by
  induction xs generalizing st with
  | nil => dsimp only [evalSeq] at h1; injection h1 with hEq; subst hEq; rfl
  | cons hd tl ih =>
    cases hd with
    | mk len ins =>
      dsimp only [List.cons_append, evalSeq] at h1
      rw [Anneal.InitLemmas.listFoldrComp_cons] at h1
      dsimp only [List.cons_append, evalSeq]
      rw [Anneal.InitLemmas.listFoldrComp_cons]
      cases hStep : stepScalar st ins len with
      | none => rw [hStep] at h1; nomatch h1
      | some stNext =>
        rw [hStep] at h1
        dsimp only at h1
        dsimp only
        exact ih stNext h1

/-- A halted machine state is absorbing under `evalSteps` (`[propext]`). -/
theorem evalSteps_halted (prog : List (Nat × Nat × ScalarInsn)) (fuel : Nat)
    (st : ScalarState) (hHalt : st.halted = true) :
    evalSteps prog fuel st = some st := by
  cases fuel with
  | zero => rfl
  | succ k => rw [evalSteps_succ, wsIteTrue hHalt]

/-- Bounded-step multi-instruction composition (`[propext]`). -/
theorem evalSteps_append (prog : List (Nat × Nat × ScalarInsn)) (m n : Nat)
    (st st1 : ScalarState) (h1 : evalSteps prog m st = some st1) :
    evalSteps prog (m + n) st = evalSteps prog n st1 := by
  induction m generalizing st with
  | zero =>
    dsimp only [evalSteps] at h1; injection h1 with hEq; subst hEq
    rw [Nat.zero_add]
  | succ k ih =>
    rw [Nat.succ_add, evalSteps_succ]
    rw [evalSteps_succ] at h1
    cases hHalt : st.halted with
    | true =>
      rw [wsIteTrue hHalt] at h1
      injection h1 with hEq; subst hEq
      exact (evalSteps_halted prog n st hHalt).symm
    | false =>
      rw [wsIteFalse hHalt] at h1
      cases hFetch : fetchInsn prog st.rip with
      | none => rw [hFetch] at h1; nomatch h1
      | some p =>
        rw [hFetch] at h1
        cases p with
        | mk len ins =>
          dsimp only at h1
          dsimp only
          cases hStep : stepScalar st ins len with
          | none => rw [hStep] at h1; nomatch h1
          | some stNext =>
            rw [hStep] at h1
            dsimp only at h1
            dsimp only
            exact ih stNext h1

/-! ## 7. Non-Vacuous `∀`-Quantified Functional-Equivalence Canary -/

/-- Real 12-byte x86-64 machine code:
`mov eax, [rdi]; bswap eax; cmp eax, esi; cmova eax, esi; mov [rdx], eax; ret`
-/
@[expose] def be32ClampStoreBytes : List UInt8 :=
  [0x8B, 0x07, 0x0F, 0xC8, 0x39, 0xF0, 0x0F, 0x47, 0xC6, 0x89, 0x02, 0xC3]

/-- Expected decoded instruction stream for `be32ClampStoreBytes`. -/
@[expose] def be32ClampStoreProg : List (Nat × Nat × ScalarInsn) :=
  [ (0,  2, .ws (.base (.movRegRm .s32 .rax
      (.mem (.gpr none false (some .rdi) none 0))))),
    (2,  2, .bswap false .rax),
    (4,  2, .ws (.base (.aluRmReg .s32 false .cmp (.reg .rax) .rsi))),
    (6,  3, .ws (.cmovcc .a .s32 .rax (.reg .rsi))),
    (9,  2, .ws (.base (.movRmReg .s32
      (.mem (.gpr none false (some .rdx) none 0)) .rax))),
    (11, 1, .ws (.base .ret)) ]

/-- Pure Lean functional specification: byte-swap 32-bit word and clamp
unsigned to at most `limit32 mod 2^32`. -/
@[expose] def be32ClampSpec (rawLe32 limit32 : Nat) : Nat :=
  let swapped := bswap32Nat rawLe32
  let lim := u32Mod limit32
  if Nat.blt lim swapped then lim else swapped

private theorem decodeStreamScalarFuel_cons (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (fuel pos len : Nat) (b : UInt8)
    (rest : List UInt8) (ins : ScalarInsn)
    (tl : List (Nat × Nat × ScalarInsn))
    (hOne : decodeOneScalar cfg relocs pos (b :: rest) = some (ins, len))
    (hLen : Nat.beq len 0 = false)
    (hTl : decodeStreamScalarFuel cfg relocs fuel (pos + len)
        (listDrop len (b :: rest)) = some tl) :
    decodeStreamScalarFuel cfg relocs (fuel + 1) pos (b :: rest) =
      some ((pos, len, ins) :: tl) := by
  change (match decodeOneScalar cfg relocs pos (b :: rest) with
    | none => none
    | some (i, l) =>
      if Nat.beq l 0 then none
      else match decodeStreamScalarFuel cfg relocs fuel (pos + l)
          (listDrop l (b :: rest)) with
        | none => none
        | some rest' => some ((pos, l, i) :: rest')) = _
  rw [hOne]
  dsimp only
  rw [wsIteFalse hLen, hTl]

/-- Default relocatable `DecodeConfig` for scalar decoder canaries. -/
@[expose] def scalarDefaultCfg : DecodeConfig := ⟨true, false, false, false⟩

private theorem decode_bswap_eax_canary :
    decodeOneScalar scalarDefaultCfg [] 2
      [0x0F, 0xC8, 0x39, 0xF0, 0x0F, 0x47, 0xC6, 0x89, 0x02, 0xC3] =
      some (.bswap false .rax, 2) := by
  let bs : List UInt8 :=
    [0x0F, 0xC8, 0x39, 0xF0, 0x0F, 0x47, 0xC6, 0x89, 0x02, 0xC3]
  have hWin : listTake 16 bs = bs := rfl
  have hBase : decodeOne scalarDefaultCfg [] 2 bs = none := rfl
  have hWsRaw : decodeOneWordSimdRaw scalarDefaultCfg [] 2 bs = none := by
    dsimp only [decodeOneWordSimdRaw]
    rw [hBase]
    rfl
  have hWs : decodeOneWordSimd scalarDefaultCfg [] 2 bs = none := by
    dsimp only [decodeOneWordSimd]
    rw [hWin, hWsRaw]
  have hScan : scanPrefixes 16 PrefixState.empty bs =
      (PrefixState.empty, bs) := rfl
  have hEx : decodeOneScalarExtraRaw scalarDefaultCfg [] 2 bs =
      some (.bswap false .rax, 2) := by
    dsimp only [decodeOneScalarExtraRaw]
    rw [hScan]
    rfl
  dsimp only [decodeOneScalar]
  rw [hWs, hWin, hEx]
  rfl

/-- `decodeStreamScalar` decodes `be32ClampStoreBytes` cleanly (`[propext]`).
-/
theorem be32ClampStore_decodes :
    decodeStreamScalar scalarDefaultCfg [] be32ClampStoreBytes =
      some be32ClampStoreProg := by
  have h5 : decodeStreamScalarFuel scalarDefaultCfg [] 7 11 [0xC3] =
      some [(11, 1, .ws (.base .ret))] :=
    decodeStreamScalarFuel_cons scalarDefaultCfg [] 6 11 1 0xC3 [] _ []
      rfl rfl rfl
  have h4 : decodeStreamScalarFuel scalarDefaultCfg [] 8 9 [0x89, 0x02, 0xC3] =
      some ((9, 2, .ws (.base (.movRmReg .s32
        (.mem (.gpr none false (some .rdx) none 0)) .rax))) ::
        [(11, 1, .ws (.base .ret))]) :=
    decodeStreamScalarFuel_cons scalarDefaultCfg [] 7 9 2 0x89 [0x02, 0xC3]
      _ _ rfl rfl h5
  have h3 : decodeStreamScalarFuel scalarDefaultCfg [] 9 6
      [0x0F, 0x47, 0xC6, 0x89, 0x02, 0xC3] =
      some ((6, 3, .ws (.cmovcc .a .s32 .rax (.reg .rsi))) ::
        (9, 2, .ws (.base (.movRmReg .s32
          (.mem (.gpr none false (some .rdx) none 0)) .rax))) ::
        [(11, 1, .ws (.base .ret))]) :=
    decodeStreamScalarFuel_cons scalarDefaultCfg [] 8 6 3 0x0F _ _ _ rfl rfl h4
  have h2 : decodeStreamScalarFuel scalarDefaultCfg [] 10 4
      [0x39, 0xF0, 0x0F, 0x47, 0xC6, 0x89, 0x02, 0xC3] =
      some ((4, 2, .ws (.base (.aluRmReg .s32 false .cmp (.reg .rax) .rsi))) ::
        (6, 3, .ws (.cmovcc .a .s32 .rax (.reg .rsi))) ::
        (9, 2, .ws (.base (.movRmReg .s32
          (.mem (.gpr none false (some .rdx) none 0)) .rax))) ::
        [(11, 1, .ws (.base .ret))]) :=
    decodeStreamScalarFuel_cons scalarDefaultCfg [] 9 4 2 0x39 _ _ _ rfl rfl h3
  have h1 : decodeStreamScalarFuel scalarDefaultCfg [] 11 2
      [0x0F, 0xC8, 0x39, 0xF0, 0x0F, 0x47, 0xC6, 0x89, 0x02, 0xC3] =
      some ((2, 2, .bswap false .rax) ::
        (4, 2, .ws (.base (.aluRmReg .s32 false .cmp (.reg .rax) .rsi))) ::
        (6, 3, .ws (.cmovcc .a .s32 .rax (.reg .rsi))) ::
        (9, 2, .ws (.base (.movRmReg .s32
          (.mem (.gpr none false (some .rdx) none 0)) .rax))) ::
        [(11, 1, .ws (.base .ret))]) :=
    decodeStreamScalarFuel_cons scalarDefaultCfg [] 10 2 2 0x0F _ _ _
      decode_bswap_eax_canary rfl h2
  exact decodeStreamScalarFuel_cons scalarDefaultCfg [] 11 0 2 0x8B _ _ _
    rfl rfl h1

private theorem pack4_lt_u32 {a b c d : Nat}
    (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    a + 256 * (b + 256 * (c + 256 * d)) < Nat.pow 2 32 := by
  have hStep : ∀ {x y m : Nat}, x < 256 → y < m → x + 256 * y < 256 * m := by
    intro x y m hx hy
    have s1 := Nat.add_lt_add_right hx (256 * y)
    have s2 : 256 + 256 * y = 256 * (y + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [s2] at s1
    exact Nat.lt_of_lt_of_le s1 (Nat.mul_le_mul_left 256 hy)
  exact hStep ha (hStep hb (hStep hc hd))

private theorem bswap32Nat_lt (x : Nat) : bswap32Nat x < Nat.pow 2 32 :=
  pack4_lt_u32 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

private theorem memRead_s32_lt (mem : ByteMem) (addr : UInt64) :
    memRead mem addr .s32 < Nat.pow 2 32 :=
  pack4_lt_u32 (mem addr).toBitVec.toFin.isLt
    (mem (addrAdd addr 1)).toBitVec.toFin.isLt
    (mem (addrAdd addr 2)).toBitVec.toFin.isLt
    (mem (addrAdd addr 3)).toBitVec.toFin.isLt

private theorem evalCond_a_sub32_unfold (a b : Nat) :
    evalCond .a (evalSub .s32 a b 0).2 =
      !(Nat.blt (maskOf .s32 a) (maskOf .s32 b + 0) ||
        Nat.beq (if Nat.ble (maskOf .s32 b + 0) (maskOf .s32 a)
          then maskOf .s32 a - (maskOf .s32 b + 0)
          else Nat.mod (maskOf .s32 a + 2 * modOf .s32 -
            (maskOf .s32 b + 0)) (modOf .s32)) 0) := rfl

private theorem evalCond_a_sub32 (a b : Nat)
    (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) :
    evalCond .a (evalSub .s32 a b 0).2 = Nat.blt b a := by
  have hma : maskOf .s32 a = a := nat_mod_eq_of_lt ha
  have hmb : maskOf .s32 b = b := nat_mod_eq_of_lt hb
  rw [evalCond_a_sub32_unfold, hma, hmb, Nat.add_zero]
  cases hLt : Nat.blt a b with
  | true =>
    have hAB : a < b := Nat.le_of_ble_eq_true hLt
    have hNotBA : Nat.blt b a = false := by
      cases hBA : Nat.blt b a with
      | false => rfl
      | true => exact False.elim (Nat.lt_irrefl a
          (Nat.lt_trans hAB (Nat.le_of_ble_eq_true hBA)))
    rw [hNotBA]; rfl
  | false =>
    have hBleBA : Nat.ble b a = true := by
      cases hLe : Nat.ble b a with
      | true => rfl
      | false =>
        have hAB := Nat.lt_of_not_le (Nat.not_le_of_not_ble_eq_true
          (fun ht => by rw [ht] at hLe; nomatch hLe))
        have hTrue : Nat.blt a b = true := Nat.ble_eq_true_of_le hAB
        rw [hTrue] at hLt; nomatch hLt
    rw [wsIteTrue hBleBA]
    have hBA := Nat.le_of_ble_eq_true hBleBA
    cases hEq : Nat.beq (a - b) 0 with
    | true =>
      have hSub0 := Nat.eq_of_beq_eq_true hEq
      have hALeB : a ≤ b := by
        have hSum : a = (a - b) + b := (Nat.sub_add_cancel hBA).symm
        rw [hSub0, Nat.zero_add] at hSum; rw [hSum]; exact Nat.le_refl b
      have hNotBA : Nat.blt b a = false := by
        cases hB : Nat.blt b a with
        | false => rfl
        | true => exact False.elim (Nat.not_lt_of_ge hALeB
            (Nat.le_of_ble_eq_true hB))
      rw [hNotBA]; rfl
    | false =>
      have hPos : 0 < a - b := by
        cases hd : a - b with
        | zero => rw [hd] at hEq; nomatch hEq
        | succ _ => exact Nat.zero_lt_succ _
      have hBLtA : b < a := by
        have hSum := Nat.add_lt_add_right hPos b
        rw [Nat.zero_add, Nat.sub_add_cancel hBA] at hSum; exact hSum
      have hBltTrue : Nat.blt b a = true := Nat.ble_eq_true_of_le hBLtA
      rw [hBltTrue]; rfl

private theorem be32ClampSpec_lt (raw limit : Nat) :
    be32ClampSpec raw limit < Nat.pow 2 32 := by
  dsimp only [be32ClampSpec]
  cases Nat.blt (u32Mod limit) (bswap32Nat raw) with
  | true => exact Nat.mod_lt _ (by decide)
  | false => exact bswap32Nat_lt raw

private theorem u64_ofNat_toNat_u32 (n : Nat) (hLt : n < Nat.pow 2 32) :
    (UInt64.ofNat n).toNat = n :=
  nat_mod_eq_of_lt (Nat.lt_trans hLt (by decide))

private theorem fin_eq_of_val_eq {n : Nat} {a b : Fin n} (h : a.val = b.val) :
    a = b := by
  cases a with
  | mk va ha =>
    cases b with
    | mk vb hb =>
      dsimp only at h
      subst h
      rfl

private theorem u64_ofNat_self (x : UInt64) : UInt64.ofNat x.toNat = x := by
  cases x with
  | ofBitVec bv =>
    cases bv with
    | ofFin f =>
      cases f with
      | mk val isLt =>
        exact congrArg UInt64.ofBitVec (congrArg BitVec.ofFin
          (fin_eq_of_val_eq (nat_mod_eq_of_lt isLt)))

/-- Non-vacuous `∀`-quantified functional-equivalence canary (`[propext]`):
for ALL initial machine states `st` at entry (`rip = 0`, `halted = false`),
executing `be32ClampStoreProg` for 6 steps halts cleanly with `eax` and `[rdx]`
equal to `be32ClampSpec`, preserves every byte outside `[rdx, rdx + 4)`, and
preserves all System V callee-saved GPRs (`rbx`, `rbp`, `r12`–`r15`). -/
theorem be32ClampStore_functional_equiv (st : ScalarState)
    (hRip : st.rip = 0) (hHalt : st.halted = false) :
    ∃ st' : ScalarState,
      evalSteps be32ClampStoreProg 6 st = some st' ∧
      st'.halted = true ∧
      (st'.regs .rax).toNat =
        be32ClampSpec (memRead st.mem (st.regs .rdi) .s32)
          (st.regs .rsi).toNat ∧
      memRead st'.mem (st.regs .rdx) .s32 =
        be32ClampSpec (memRead st.mem (st.regs .rdi) .s32)
          (st.regs .rsi).toNat ∧
      (∀ (a : UInt64), ¬ inRegion a ⟨st.regs .rdx, 4⟩ →
        st'.mem a = st.mem a) ∧
      (∀ (g : Gpr), g.isCalleeSaved = true → st'.regs g = st.regs g) := by
  have hProgPres :
      listAll (fun e => scalarInsnPreservesCalleeSaved e.2.2)
        be32ClampStoreProg = true := rfl
  let raw := memRead st.mem (st.regs .rdi) .s32
  let lim := u32Mod (st.regs .rsi).toNat
  let swapped := bswap32Nat raw
  let expected := be32ClampSpec raw (st.regs .rsi).toNat
  have hRawLt : raw < Nat.pow 2 32 := memRead_s32_lt st.mem (st.regs .rdi)
  have hSwapLt : swapped < Nat.pow 2 32 := bswap32Nat_lt raw
  have hLimLt : lim < Nat.pow 2 32 := Nat.mod_lt _ (by decide)
  have hExpLt : expected < Nat.pow 2 32 :=
    be32ClampSpec_lt raw (st.regs .rsi).toNat
  have hRdiAddr :
      evalMemAddr st.regs (.gpr none false (some .rdi) none 0) =
        some (st.regs .rdi) := by
    change some (UInt64.ofNat ((st.regs .rdi).toNat + 0 + 0)) = some (st.regs .rdi)
    rw [Nat.add_zero, u64_ofNat_self]
  let regs1 := writeRegSz .s32 st.regs .rax raw
  let st1 : ScalarState := { st with regs := regs1, rip := 2 }
  have hS1 : stepScalar st
      (.ws (.base (.movRegRm .s32 .rax
        (.mem (.gpr none false (some .rdi) none 0))))) 2 = some st1 := by
    dsimp only [stepScalar, lowerScalar, stepOp, isMemToMem, readScalarSrc,
      readGpOpnd, writeGpOpnd, ScalarOpSize.ofOpSize]
    rw [wsIteFalse hHalt, hRdiAddr, hRip]; rfl
  have hRax1 : (regs1 .rax).toNat = raw := by
    dsimp only [regs1, writeRegSz, writeReg64, u32Mod, pow2]
    rw [nat_mod_eq_of_lt hRawLt]
    exact u64_ofNat_toNat_u32 raw hRawLt
  let regs2 := writeRegSz .s32 regs1 .rax swapped
  let st2 : ScalarState := { st1 with regs := regs2, rip := 4 }
  have hS2 : stepScalar st1 (.bswap false .rax) 2 = some st2 := by
    dsimp only [stepScalar, lowerScalar, stepOp]
    rw [wsIteFalse hHalt, hRax1]; rfl
  have hRax2 : (regs2 .rax).toNat = swapped := by
    dsimp only [regs2, writeRegSz, writeReg64, u32Mod, pow2]
    rw [nat_mod_eq_of_lt hSwapLt]
    exact u64_ofNat_toNat_u32 swapped hSwapLt
  have hRsi2 : regs2 .rsi = st.regs .rsi :=
    Eq.trans (writeRegSz_other .s32 regs1 .rax .rsi swapped rfl)
      (writeRegSz_other .s32 st.regs .rax .rsi raw rfl)
  let fl3 := (evalSub .s32 swapped lim 0).2
  let st3 : ScalarState :=
    { st2 with flags := fl3, undefFlags := FlagMask.dead, rip := 6 }
  have hS3 : stepScalar st2
      (.ws (.base (.aluRmReg .s32 false .cmp (.reg .rax) .rsi))) 2 =
      some st3 := by
    dsimp only [stepScalar, lowerScalar, stepOp, isMemToMem, readGpOpnd,
      readScalarSrc, readRegSz, execAlu, ScalarOpSize.ofOpSize]
    rw [wsIteFalse hHalt]
    change some { st2 with
      flags := (evalSub .s32 (maskOf .s32 (regs2 .rax).toNat)
        (maskOf .s32 (regs2 .rsi).toNat) 0).2,
      undefFlags := FlagMask.dead,
      rip := 6 } = some st3
    rw [hRax2, hRsi2]
    have hMS : maskOf .s32 swapped = swapped := nat_mod_eq_of_lt hSwapLt
    rw [hMS]; rfl
  have hCond3 : evalCond .a fl3 = Nat.blt lim swapped :=
    evalCond_a_sub32 swapped lim hSwapLt hLimLt
  let regs4 := writeRegSz .s32 regs2 .rax expected
  let st4 : ScalarState := { st3 with regs := regs4, rip := 9 }
  have hS4 : stepScalar st3 (.ws (.cmovcc .a .s32 .rax (.reg .rsi))) 3 =
      some st4 := by
    dsimp only [stepScalar, lowerScalar, stepOp, evalCond?, condCodeReadsFlags,
      flagMaskDisjoint, FlagMask.dead, readGpOpnd, readRegSz,
      ScalarOpSize.ofOpSize]
    rw [wsIteFalse hHalt]
    change some { st3 with
      regs := writeRegSz .s32 regs2 .rax
        (if evalCond .a fl3 then maskOf .s32 (regs2 .rsi).toNat
         else maskOf .s32 (regs2 .rax).toNat),
      rip := 9 } = some st4
    rw [hRsi2, hRax2, hCond3]
    have hMS : maskOf .s32 swapped = swapped := nat_mod_eq_of_lt hSwapLt
    rw [hMS]; rfl
  have hRax4 : (regs4 .rax).toNat = expected := by
    dsimp only [regs4, writeRegSz, writeReg64, u32Mod, pow2]
    rw [nat_mod_eq_of_lt hExpLt]
    exact u64_ofNat_toNat_u32 expected hExpLt
  have hRdx4 : regs4 .rdx = st.regs .rdx :=
    Eq.trans (writeRegSz_other .s32 regs2 .rax .rdx expected rfl)
      (Eq.trans (writeRegSz_other .s32 regs1 .rax .rdx swapped rfl)
        (writeRegSz_other .s32 st.regs .rax .rdx raw rfl))
  have hRdxAddr :
      evalMemAddr regs4 (.gpr none false (some .rdx) none 0) =
        some (st.regs .rdx) := by
    change some (UInt64.ofNat ((regs4 .rdx).toNat + 0 + 0)) = some (st.regs .rdx)
    rw [hRdx4, Nat.add_zero, u64_ofNat_self]
  let mem5 := memWrite st.mem (st.regs .rdx) .s32 expected
  let st5 : ScalarState := { st4 with mem := mem5, rip := 11 }
  have hS5 : stepScalar st4
      (.ws (.base (.movRmReg .s32
        (.mem (.gpr none false (some .rdx) none 0)) .rax))) 2 = some st5 := by
    dsimp only [stepScalar, lowerScalar, stepOp, isMemToMem, readScalarSrc,
      readGpOpnd, writeGpOpnd, readRegSz, ScalarOpSize.ofOpSize]
    rw [wsIteFalse hHalt, hRax4, hRdxAddr]
    have hME : maskOf .s32 expected = expected := nat_mod_eq_of_lt hExpLt
    rw [hME]; rfl
  let st6 : ScalarState :=
    { st5 with
      regs := writeReg64 regs4 .rsp (addrAdd (regs4 .rsp) 8)
      rip := 12
      halted := true }
  have hS6 : stepScalar st5 (.ws (.base .ret)) 1 = some st6 := by
    dsimp only [stepScalar, lowerScalar, stepOp]
    rw [wsIteFalse hHalt]
  have hEval : evalSteps be32ClampStoreProg 6 st = some st6 := by
    rw [evalSteps_succ, wsIteFalse hHalt, hRip]
    change (match stepScalar st
        (.ws (.base (.movRegRm .s32 .rax
          (.mem (.gpr none false (some .rdi) none 0))))) 2 with
      | none => none | some s' => evalSteps be32ClampStoreProg 5 s') = some st6
    rw [hS1]; dsimp only
    rw [evalSteps_succ, wsIteFalse hHalt]
    change (match stepScalar st1 (.bswap false .rax) 2 with
      | none => none | some s' => evalSteps be32ClampStoreProg 4 s') = some st6
    rw [hS2]; dsimp only
    rw [evalSteps_succ, wsIteFalse hHalt]
    change (match stepScalar st2
        (.ws (.base (.aluRmReg .s32 false .cmp (.reg .rax) .rsi))) 2 with
      | none => none | some s' => evalSteps be32ClampStoreProg 3 s') = some st6
    rw [hS3]; dsimp only
    rw [evalSteps_succ, wsIteFalse hHalt]
    change (match stepScalar st3 (.ws (.cmovcc .a .s32 .rax (.reg .rsi))) 3 with
      | none => none | some s' => evalSteps be32ClampStoreProg 2 s') = some st6
    rw [hS4]; dsimp only
    rw [evalSteps_succ, wsIteFalse hHalt]
    change (match stepScalar st4
        (.ws (.base (.movRmReg .s32
          (.mem (.gpr none false (some .rdx) none 0)) .rax))) 2 with
      | none => none | some s' => evalSteps be32ClampStoreProg 1 s') = some st6
    rw [hS5]; dsimp only
    rw [evalSteps_succ, wsIteFalse hHalt]
    change (match stepScalar st5 (.ws (.base .ret)) 1 with
      | none => none | some s' => evalSteps be32ClampStoreProg 0 s') = some st6
    rw [hS6]; rfl
  refine ⟨st6, hEval, rfl, hRax4, ?_, ?_, ?_⟩
  · change memRead (memWrite st.mem (st.regs .rdx) .s32 expected)
        (st.regs .rdx) .s32 = expected
    rw [memRead_memWrite_same]
    exact nat_mod_eq_of_lt hExpLt
  · intro a hOut
    exact memWrite_outside st.mem (st.regs .rdx) a .s32 expected hOut
  · intro g hCs
    exact evalSteps_calleeSaved_preserved be32ClampStoreProg 6 st st6 g
      hEval hProgPres hCs

/-- Decoding and step sanity canary covering `setcc` (`0x0F 0x94`), `cdq`
(`0x99`), `cqo` (`0x48 0x99`), and `bswap r64` (`0x48 0x0F 0xC8`)
(`[propext]`). -/
theorem scalarExtra_decode_canary :
    decodeOneScalarExtraRaw scalarDefaultCfg [] 0 [0x99] =
      some (.cdqCqo false, 1) ∧
    decodeOneScalarExtraRaw scalarDefaultCfg [] 0 [0x48, 0x99] =
      some (.cdqCqo true, 2) ∧
    decodeOneScalarExtraRaw scalarDefaultCfg [] 0 [0x48, 0x0F, 0xC8] =
      some (.bswap true .rax, 3) ∧
    decodeOneScalarExtraRaw scalarDefaultCfg [] 0 [0x0F, 0x94, 0xC0] =
      some (.setcc .e (.reg .rax), 3) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Regression proof: `shl eax, 2; seto al`
(`[0xC1, 0xE0, 0x02, 0x0F, 0x90, 0xC0]`) decodes cleanly and fails closed
(`none`) for all initial states because shift count `2 ≠ 1` poisons `OF`
(`[propext]`). -/
theorem shl_count2_seto_fails_closed :
    let prog : List (Nat × Nat × ScalarInsn) :=
      [(0, 3, .ws (.base (.shiftRmImm .s32 .shl (.reg .rax) 2))),
       (3, 3, .setcc .o (.reg .rax))]
    decodeStreamScalar scalarDefaultCfg []
        [0xC1, 0xE0, 0x02, 0x0F, 0x90, 0xC0] = some prog ∧
      ∀ (st : ScalarState), st.rip = 0 → st.halted = false →
        evalSteps prog 2 st = none := by
  refine ⟨?_, ?_⟩
  · have h2 : decodeStreamScalarFuel scalarDefaultCfg [] 3 3
        [0x0F, 0x90, 0xC0] = some [(3, 3, .setcc .o (.reg .rax))] :=
      decodeStreamScalarFuel_cons scalarDefaultCfg [] 2 3 3 0x0F [0x90, 0xC0]
        _ [] rfl rfl rfl
    exact decodeStreamScalarFuel_cons scalarDefaultCfg [] 5 0 3 0xC1 _ _ _
      rfl rfl h2
  · intro st hRip hHalt
    let p1 := evalShift .s32 .shl (readRegSz .s32 st.regs .rax) 2
      st.flags st.undefFlags
    let st1 : ScalarState :=
      { st with
        regs := writeRegSz .s32 st.regs .rax p1.1
        flags := p1.2.1
        undefFlags := p1.2.2
        rip := 3 }
    have hS1 : stepScalar st
        (.ws (.base (.shiftRmImm .s32 .shl (.reg .rax) 2))) 3 = some st1 := by
      dsimp only [stepScalar, lowerScalar, stepOp, readGpOpnd, writeGpOpnd,
        ScalarOpSize.ofOpSize]
      rw [wsIteFalse hHalt, hRip]
    rw [evalSteps_succ, wsIteFalse hHalt, hRip]
    change (match stepScalar st
        (.ws (.base (.shiftRmImm .s32 .shl (.reg .rax) 2))) 3 with
      | none => none
      | some s' => evalSteps
          [(0, 3, .ws (.base (.shiftRmImm .s32 .shl (.reg .rax) 2))),
           (3, 3, .setcc .o (.reg .rax))] 1 s') = none
    rw [hS1]; dsimp only
    rw [evalSteps_succ, wsIteFalse hHalt]
    change (match stepScalar st1 (.setcc .o (.reg .rax)) 3 with
      | none => none
      | some s' => evalSteps
          [(0, 3, .ws (.base (.shiftRmImm .s32 .shl (.reg .rax) 2))),
           (3, 3, .setcc .o (.reg .rax))] 0 s') = none
    have hS2 : stepScalar st1 (.setcc .o (.reg .rax)) 3 = none := by
      dsimp only [stepScalar, lowerScalar, stepOp, st1, p1]
      rw [wsIteFalse hHalt]; rfl
    rw [hS2]

/-- Regression proof: 8-bit `shl al, 8; setc al`
(`[0xC0, 0xE0, 0x08, 0x0F, 0x92, 0xC0]`) and `shl al, 9; setc al`
(`[0xC0, 0xE0, 0x09, 0x0F, 0x92, 0xC0]`) decode cleanly and fail closed
(`none`) for all initial states because masked count `≥ 8` poisons `CF`
(`[propext]`). -/
theorem shl_al_ge8_setc_fails_closed :
    let prog8 : List (Nat × Nat × ScalarInsn) :=
      [(0, 3, .ws (.shiftRmImm8 .shl (.reg .rax) 8)),
       (3, 3, .setcc .b (.reg .rax))]
    let prog9 : List (Nat × Nat × ScalarInsn) :=
      [(0, 3, .ws (.shiftRmImm8 .shl (.reg .rax) 9)),
       (3, 3, .setcc .b (.reg .rax))]
    decodeStreamScalar scalarDefaultCfg []
        [0xC0, 0xE0, 0x08, 0x0F, 0x92, 0xC0] = some prog8 ∧
    decodeStreamScalar scalarDefaultCfg []
        [0xC0, 0xE0, 0x09, 0x0F, 0x92, 0xC0] = some prog9 ∧
    (∀ (st : ScalarState), st.rip = 0 → st.halted = false →
      evalSteps prog8 2 st = none) ∧
    (∀ (st : ScalarState), st.rip = 0 → st.halted = false →
      evalSteps prog9 2 st = none) := by
  have hSetc : decodeStreamScalarFuel scalarDefaultCfg [] 3 3
      [0x0F, 0x92, 0xC0] = some [(3, 3, .setcc .b (.reg .rax))] :=
    decodeStreamScalarFuel_cons scalarDefaultCfg [] 2 3 3 0x0F [0x92, 0xC0]
      _ [] rfl rfl rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact decodeStreamScalarFuel_cons scalarDefaultCfg [] 5 0 3 0xC0 _ _ _
      rfl rfl hSetc
  · exact decodeStreamScalarFuel_cons scalarDefaultCfg [] 5 0 3 0xC0 _ _ _
      rfl rfl hSetc
  · intro st hRip hHalt
    let p1 := evalShift .s8 .shl (readRegSz .s8 st.regs .rax) 8
      st.flags st.undefFlags
    let st1 : ScalarState :=
      { st with
        regs := writeRegSz .s8 st.regs .rax p1.1
        flags := p1.2.1
        undefFlags := p1.2.2
        rip := 3 }
    have hS1 : stepScalar st
        (.ws (.shiftRmImm8 .shl (.reg .rax) 8)) 3 = some st1 := by
      dsimp only [stepScalar, lowerScalar, stepOp, readGpOpnd, writeGpOpnd]
      rw [wsIteFalse hHalt, hRip]
    rw [evalSteps_succ, wsIteFalse hHalt, hRip]
    change (match stepScalar st
        (.ws (.shiftRmImm8 .shl (.reg .rax) 8)) 3 with
      | none => none
      | some s' => evalSteps
          [(0, 3, .ws (.shiftRmImm8 .shl (.reg .rax) 8)),
           (3, 3, .setcc .b (.reg .rax))] 1 s') = none
    rw [hS1]; dsimp only
    rw [evalSteps_succ, wsIteFalse hHalt]
    change (match stepScalar st1 (.setcc .b (.reg .rax)) 3 with
      | none => none
      | some s' => evalSteps
          [(0, 3, .ws (.shiftRmImm8 .shl (.reg .rax) 8)),
           (3, 3, .setcc .b (.reg .rax))] 0 s') = none
    have hS2 : stepScalar st1 (.setcc .b (.reg .rax)) 3 = none := by
      dsimp only [stepScalar, lowerScalar, stepOp, st1, p1]
      rw [wsIteFalse hHalt]; rfl
    rw [hS2]
  · intro st hRip hHalt
    let p1 := evalShift .s8 .shl (readRegSz .s8 st.regs .rax) 9
      st.flags st.undefFlags
    let st1 : ScalarState :=
      { st with
        regs := writeRegSz .s8 st.regs .rax p1.1
        flags := p1.2.1
        undefFlags := p1.2.2
        rip := 3 }
    have hS1 : stepScalar st
        (.ws (.shiftRmImm8 .shl (.reg .rax) 9)) 3 = some st1 := by
      dsimp only [stepScalar, lowerScalar, stepOp, readGpOpnd, writeGpOpnd]
      rw [wsIteFalse hHalt, hRip]
    rw [evalSteps_succ, wsIteFalse hHalt, hRip]
    change (match stepScalar st
        (.ws (.shiftRmImm8 .shl (.reg .rax) 9)) 3 with
      | none => none
      | some s' => evalSteps
          [(0, 3, .ws (.shiftRmImm8 .shl (.reg .rax) 9)),
           (3, 3, .setcc .b (.reg .rax))] 1 s') = none
    rw [hS1]; dsimp only
    rw [evalSteps_succ, wsIteFalse hHalt]
    change (match stepScalar st1 (.setcc .b (.reg .rax)) 3 with
      | none => none
      | some s' => evalSteps
          [(0, 3, .ws (.shiftRmImm8 .shl (.reg .rax) 9)),
           (3, 3, .setcc .b (.reg .rax))] 0 s') = none
    have hS2 : stepScalar st1 (.setcc .b (.reg .rax)) 3 = none := by
      dsimp only [stepScalar, lowerScalar, stepOp, st1, p1]
      rw [wsIteFalse hHalt]; rfl
    rw [hS2]

/-- Positive shift-flag control: `shl eax, 1; seto al` succeeds cleanly for
all initial states because count `1` leaves `OF` defined (`[propext]`). -/
theorem shl_count1_seto_defined :
    let prog : List (Nat × Nat × ScalarInsn) :=
      [(0, 3, .ws (.base (.shiftRmImm .s32 .shl (.reg .rax) 1))),
       (3, 3, .setcc .o (.reg .rax))]
    ∀ (st : ScalarState), st.rip = 0 → st.halted = false →
      ∃ st' : ScalarState,
        evalSteps prog 2 st = some st' ∧ st'.undefFlags.of = false := by
  dsimp only
  intro st hRip hHalt
  let p1 := evalShift .s32 .shl (readRegSz .s32 st.regs .rax) 1
    st.flags st.undefFlags
  let st1 : ScalarState :=
    { st with
      regs := writeRegSz .s32 st.regs .rax p1.1
      flags := p1.2.1
      undefFlags := p1.2.2
      rip := 3 }
  let st2 : ScalarState :=
    { st1 with
      regs := writeRegSz .s8 st1.regs .rax (if p1.2.1.of then 1 else 0)
      rip := 6 }
  have hS1 : stepScalar st
      (.ws (.base (.shiftRmImm .s32 .shl (.reg .rax) 1))) 3 = some st1 := by
    dsimp only [stepScalar, lowerScalar, stepOp, readGpOpnd, writeGpOpnd,
      ScalarOpSize.ofOpSize]
    rw [wsIteFalse hHalt, hRip]
  have hS2 : stepScalar st1 (.setcc .o (.reg .rax)) 3 = some st2 := by
    dsimp only [stepScalar, lowerScalar, stepOp, st1, st2, p1]
    rw [wsIteFalse hHalt]; rfl
  refine ⟨st2, ?_, rfl⟩
  rw [evalSteps_succ, wsIteFalse hHalt, hRip]
  change (match stepScalar st
      (.ws (.base (.shiftRmImm .s32 .shl (.reg .rax) 1))) 3 with
    | none => none
    | some s' => evalSteps
        [(0, 3, .ws (.base (.shiftRmImm .s32 .shl (.reg .rax) 1))),
         (3, 3, .setcc .o (.reg .rax))] 1 s') = some st2
  rw [hS1]; dsimp only
  rw [evalSteps_succ, wsIteFalse hHalt]
  change (match stepScalar st1 (.setcc .o (.reg .rax)) 3 with
    | none => none
    | some s' => evalSteps
        [(0, 3, .ws (.base (.shiftRmImm .s32 .shl (.reg .rax) 1))),
         (3, 3, .setcc .o (.reg .rax))] 0 s') = some st2
  rw [hS2]; rfl

/-- Regression proof: `adc` fails closed (`none`) when `st.undefFlags.cf` is
poisoned (`[propext]`). -/
theorem adc_poisoned_cf_fails_closed (st : ScalarState) (len : Nat)
    (hHalt : st.halted = false) (hUcf : st.undefFlags.cf = true) :
    stepScalar st (.ws (.base (.aluRmReg .s32 false .adc (.reg .rax) .rcx)))
      len = none := by
  dsimp only [stepScalar, lowerScalar, stepOp, isMemToMem, readGpOpnd,
    readScalarSrc, execAlu, ScalarOpSize.ofOpSize]
  rw [wsIteFalse hHalt, wsIteTrue hUcf]; rfl

/-- Regression proof: leaf-function `ret` advances `rsp += 8`, sets
`halted := true`, and reports `.rsp` in `scalarInsnWritesGprs` (`[propext]`).
-/
theorem ret_advances_rsp_and_halts (st : ScalarState) (len : Nat)
    (hHalt : st.halted = false) :
    stepScalar st (.ws (.base .ret)) len =
      some { st with
        regs := writeReg64 st.regs .rsp (addrAdd (st.regs .rsp) 8)
        rip := st.rip + len
        halted := true } ∧
    scalarInsnWritesGprs (.ws (.base .ret)) = [.rsp] ∧
    scalarInsnWritesGpr (.ws (.base .ret)) .rsp = true := by
  refine ⟨?_, rfl, rfl⟩
  dsimp only [stepScalar, lowerScalar, stepOp]
  rw [wsIteFalse hHalt]

/-- Regression proof: non-architectural two-memory-operand 8-bit ALU and move
forms fail closed (`none`) in `lowerScalar`, `stepScalar`, and `stepOp`
(`[propext]`). -/
theorem mem_to_mem_8bit_fails_closed (st : ScalarState) (len : Nat)
    (m1 m2 : MemAddr) :
    lowerScalar (.ws (.aluRmReg8 false .add (.mem m1) (.mem m2))) = none ∧
    lowerScalar (.ws (.aluRegRm8 .add (.mem m1) (.mem m2))) = none ∧
    lowerScalar (.ws (.movRegRm8 (.mem m1) (.mem m2))) = none ∧
    lowerScalar (.ws (.movRmReg8 (.mem m1) (.mem m2))) = none ∧
    stepScalar st (.ws (.aluRmReg8 false .add (.mem m1) (.mem m2))) len =
      none ∧
    stepOp st (.alu .s8 .add (.mem m1) (.opnd (.mem m2))) len = none ∧
    stepOp st (.mov .s8 (.mem m1) (.opnd (.mem m2))) len = none := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  dsimp only [stepScalar, lowerScalar, isMemOpnd]
  cases st.halted <;> rfl

end Anneal.ElfX86
end
