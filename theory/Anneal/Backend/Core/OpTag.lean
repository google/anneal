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
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas
public import Anneal.NatBitwise
public import Anneal.Backend.Rules
public import Anneal.Backend.Core.ValOutcome

public section

/-!
# Bounded Opcode Families, Flat Scalar Tags, and Width-Parameterized Semantics
(`Anneal.Backend.Core.OpTag`)

Partitions SSA operators into five bounded (`<= 14 <= 38` constructor) families:
- `ArithOp` (14 constructors): wrapping, `nuw`, `nsw`, checked trapping
  arithmetic, and unsigned division/remainder (`udiv`, `urem`).
- `BitOp` (10 constructors): bitwise logic, shifts (`shl`, `shlNuw`, `lshr`,
  `lshrExact`, `ashr`), and byte swap (`bswap`).
- `CmpPred` (10 constructors): unsigned and signed integer comparisons.
- `CastOp` (4 constructors): `zext`, `sext`, `trunc`, `bitcast`.
- `CtrlOp` (7 constructors): `var`, `lit`, `select`, `freeze`,
  `guardTrap`, `trapAlways`, `ext`.

Every family and the unified `OpTag` sum provide total, zero-wildcard
(`SPARSE=0`) scalar `encodeTag` / `decodeTag?` bijections and scalar `beq`.
`CoreOp` pairs `OpTag` with explicit bitwidth `width : Nat`, source width
`srcW : Nat`, and immediate slots, preserving `WellTypedAt` across all widths
and embedding `Anneal.Backend.SsaOp` identically at width `64`.
-/

namespace Anneal.Backend.Core

open Anneal.InitLemmas Anneal.Backend

/-! ## 1. Bounded `<= 38`-Ctor Opcode Families & Flat Zero-Wildcard Tags -/

/-- Bounded 14-constructor arithmetic opcode family. -/
inductive ArithOp where
  | addWrap
  | addNuw
  | addNsw
  | addChecked
  | subWrap
  | subNuw
  | subNsw
  | subChecked
  | mulWrap
  | mulNuw
  | mulNsw
  | mulChecked
  | udiv
  | urem

/-- Bounded 10-constructor bitwise and shift opcode family. -/
inductive BitOp where
  | land
  | lor
  | lxor
  | bitNot
  | shl
  | shlNuw
  | lshr
  | lshrExact
  | ashr
  | bswap

/-- Bounded 10-constructor integer comparison predicate family. -/
inductive CmpPred where
  | eq
  | ne
  | ult
  | ule
  | ugt
  | uge
  | slt
  | sle
  | sgt
  | sge

/-- Bounded 4-constructor bitwidth conversion opcode family. -/
inductive CastOp where
  | zext
  | sext
  | trunc
  | bitcast

/-- Bounded 7-constructor value-source, control-selection, trap, and open
extension opcode family (`OpTag.cmp` is the canonical integer comparison
tag). -/
inductive CtrlOp where
  | var
  | lit
  | select
  | freeze
  | guardTrap
  | trapAlways
  | ext

/-- Unified 5-family opcode tag (`encodeTag` maps injectively to `0..63`). -/
inductive OpTag where
  | arith (op : ArithOp)
  | bit (op : BitOp)
  | cmp (pred : CmpPred)
  | cast (op : CastOp)
  | ctrl (op : CtrlOp)

/-- Flat zero-wildcard scalar tag encoder for `ArithOp` (`0..13`). -/
@[expose] def ArithOp.encodeTag : ArithOp → Nat
  | .addWrap => 0
  | .addNuw => 1
  | .addNsw => 2
  | .addChecked => 3
  | .subWrap => 4
  | .subNuw => 5
  | .subNsw => 6
  | .subChecked => 7
  | .mulWrap => 8
  | .mulNuw => 9
  | .mulNsw => 10
  | .mulChecked => 11
  | .udiv => 12
  | .urem => 13

/-- Total scalar tag decoder for `ArithOp`. -/
@[expose] def ArithOp.decodeTag? (n : Nat) : Option ArithOp :=
  if Nat.beq n 0 then some .addWrap
  else if Nat.beq n 1 then some .addNuw
  else if Nat.beq n 2 then some .addNsw
  else if Nat.beq n 3 then some .addChecked
  else if Nat.beq n 4 then some .subWrap
  else if Nat.beq n 5 then some .subNuw
  else if Nat.beq n 6 then some .subNsw
  else if Nat.beq n 7 then some .subChecked
  else if Nat.beq n 8 then some .mulWrap
  else if Nat.beq n 9 then some .mulNuw
  else if Nat.beq n 10 then some .mulNsw
  else if Nat.beq n 11 then some .mulChecked
  else if Nat.beq n 12 then some .udiv
  else if Nat.beq n 13 then some .urem
  else none

theorem arithOp_decode_encode (op : ArithOp) :
    ArithOp.decodeTag? op.encodeTag = some op := by
  cases op <;> rfl

theorem arithOp_encodeTag_inj {a b : ArithOp}
    (h : a.encodeTag = b.encodeTag) : a = b := by
  have hd : ArithOp.decodeTag? a.encodeTag = ArithOp.decodeTag? b.encodeTag :=
    congrArg ArithOp.decodeTag? h
  rw [arithOp_decode_encode a, arithOp_decode_encode b] at hd
  injection hd

@[expose] def ArithOp.beq (a b : ArithOp) : Bool :=
  Nat.beq a.encodeTag b.encodeTag

theorem arithOp_beq_refl (a : ArithOp) : ArithOp.beq a a = true :=
  nat_beq_refl a.encodeTag

theorem arithOp_eq_of_beq {a b : ArithOp} (h : ArithOp.beq a b = true) :
    a = b :=
  arithOp_encodeTag_inj (nat_eq_of_beq h)

/-- Flat zero-wildcard scalar tag encoder for `BitOp` (`0..9`). -/
@[expose] def BitOp.encodeTag : BitOp → Nat
  | .land => 0
  | .lor => 1
  | .lxor => 2
  | .bitNot => 3
  | .shl => 4
  | .shlNuw => 5
  | .lshr => 6
  | .lshrExact => 7
  | .ashr => 8
  | .bswap => 9

/-- Total scalar tag decoder for `BitOp`. -/
@[expose] def BitOp.decodeTag? (n : Nat) : Option BitOp :=
  if Nat.beq n 0 then some .land
  else if Nat.beq n 1 then some .lor
  else if Nat.beq n 2 then some .lxor
  else if Nat.beq n 3 then some .bitNot
  else if Nat.beq n 4 then some .shl
  else if Nat.beq n 5 then some .shlNuw
  else if Nat.beq n 6 then some .lshr
  else if Nat.beq n 7 then some .lshrExact
  else if Nat.beq n 8 then some .ashr
  else if Nat.beq n 9 then some .bswap
  else none

theorem bitOp_decode_encode (op : BitOp) :
    BitOp.decodeTag? op.encodeTag = some op := by
  cases op <;> rfl

theorem bitOp_encodeTag_inj {a b : BitOp}
    (h : a.encodeTag = b.encodeTag) : a = b := by
  have hd : BitOp.decodeTag? a.encodeTag = BitOp.decodeTag? b.encodeTag :=
    congrArg BitOp.decodeTag? h
  rw [bitOp_decode_encode a, bitOp_decode_encode b] at hd
  injection hd

@[expose] def BitOp.beq (a b : BitOp) : Bool :=
  Nat.beq a.encodeTag b.encodeTag

theorem bitOp_beq_refl (a : BitOp) : BitOp.beq a a = true :=
  nat_beq_refl a.encodeTag

theorem bitOp_eq_of_beq {a b : BitOp} (h : BitOp.beq a b = true) :
    a = b :=
  bitOp_encodeTag_inj (nat_eq_of_beq h)

/-- Flat zero-wildcard scalar tag encoder for `CmpPred` (`0..9`). -/
@[expose] def CmpPred.encodeTag : CmpPred → Nat
  | .eq => 0
  | .ne => 1
  | .ult => 2
  | .ule => 3
  | .ugt => 4
  | .uge => 5
  | .slt => 6
  | .sle => 7
  | .sgt => 8
  | .sge => 9

/-- Total scalar tag decoder for `CmpPred`. -/
@[expose] def CmpPred.decodeTag? (n : Nat) : Option CmpPred :=
  if Nat.beq n 0 then some .eq
  else if Nat.beq n 1 then some .ne
  else if Nat.beq n 2 then some .ult
  else if Nat.beq n 3 then some .ule
  else if Nat.beq n 4 then some .ugt
  else if Nat.beq n 5 then some .uge
  else if Nat.beq n 6 then some .slt
  else if Nat.beq n 7 then some .sle
  else if Nat.beq n 8 then some .sgt
  else if Nat.beq n 9 then some .sge
  else none

theorem cmpPred_decode_encode (p : CmpPred) :
    CmpPred.decodeTag? p.encodeTag = some p := by
  cases p <;> rfl

theorem cmpPred_encodeTag_inj {a b : CmpPred}
    (h : a.encodeTag = b.encodeTag) : a = b := by
  have hd : CmpPred.decodeTag? a.encodeTag = CmpPred.decodeTag? b.encodeTag :=
    congrArg CmpPred.decodeTag? h
  rw [cmpPred_decode_encode a, cmpPred_decode_encode b] at hd
  injection hd

@[expose] def CmpPred.beq (a b : CmpPred) : Bool :=
  Nat.beq a.encodeTag b.encodeTag

theorem cmpPred_beq_refl (a : CmpPred) : CmpPred.beq a a = true :=
  nat_beq_refl a.encodeTag

theorem cmpPred_eq_of_beq {a b : CmpPred} (h : CmpPred.beq a b = true) :
    a = b :=
  cmpPred_encodeTag_inj (nat_eq_of_beq h)

/-- Flat zero-wildcard scalar tag encoder for `CastOp` (`0..3`). -/
@[expose] def CastOp.encodeTag : CastOp → Nat
  | .zext => 0
  | .sext => 1
  | .trunc => 2
  | .bitcast => 3

/-- Total scalar tag decoder for `CastOp`. -/
@[expose] def CastOp.decodeTag? (n : Nat) : Option CastOp :=
  if Nat.beq n 0 then some .zext
  else if Nat.beq n 1 then some .sext
  else if Nat.beq n 2 then some .trunc
  else if Nat.beq n 3 then some .bitcast
  else none

theorem castOp_decode_encode (c : CastOp) :
    CastOp.decodeTag? c.encodeTag = some c := by
  cases c <;> rfl

theorem castOp_encodeTag_inj {a b : CastOp}
    (h : a.encodeTag = b.encodeTag) : a = b := by
  have hd : CastOp.decodeTag? a.encodeTag = CastOp.decodeTag? b.encodeTag :=
    congrArg CastOp.decodeTag? h
  rw [castOp_decode_encode a, castOp_decode_encode b] at hd
  injection hd

@[expose] def CastOp.beq (a b : CastOp) : Bool :=
  Nat.beq a.encodeTag b.encodeTag

theorem castOp_beq_refl (a : CastOp) : CastOp.beq a a = true :=
  nat_beq_refl a.encodeTag

theorem castOp_eq_of_beq {a b : CastOp} (h : CastOp.beq a b = true) :
    a = b :=
  castOp_encodeTag_inj (nat_eq_of_beq h)

/-- Flat zero-wildcard scalar tag encoder for `CtrlOp` (`0..6`). -/
@[expose] def CtrlOp.encodeTag : CtrlOp → Nat
  | .var => 0
  | .lit => 1
  | .select => 2
  | .freeze => 3
  | .guardTrap => 4
  | .trapAlways => 5
  | .ext => 6

/-- Total scalar tag decoder for `CtrlOp`. -/
@[expose] def CtrlOp.decodeTag? (n : Nat) : Option CtrlOp :=
  if Nat.beq n 0 then some .var
  else if Nat.beq n 1 then some .lit
  else if Nat.beq n 2 then some .select
  else if Nat.beq n 3 then some .freeze
  else if Nat.beq n 4 then some .guardTrap
  else if Nat.beq n 5 then some .trapAlways
  else if Nat.beq n 6 then some .ext
  else none

theorem ctrlOp_decode_encode (k : CtrlOp) :
    CtrlOp.decodeTag? k.encodeTag = some k := by
  cases k <;> rfl

theorem ctrlOp_encodeTag_inj {a b : CtrlOp}
    (h : a.encodeTag = b.encodeTag) : a = b := by
  have hd : CtrlOp.decodeTag? a.encodeTag = CtrlOp.decodeTag? b.encodeTag :=
    congrArg CtrlOp.decodeTag? h
  rw [ctrlOp_decode_encode a, ctrlOp_decode_encode b] at hd
  injection hd

@[expose] def CtrlOp.beq (a b : CtrlOp) : Bool :=
  Nat.beq a.encodeTag b.encodeTag

theorem ctrlOp_beq_refl (a : CtrlOp) : CtrlOp.beq a a = true :=
  nat_beq_refl a.encodeTag

theorem ctrlOp_eq_of_beq {a b : CtrlOp} (h : CtrlOp.beq a b = true) :
    a = b :=
  ctrlOp_encodeTag_inj (nat_eq_of_beq h)

/-- Flat zero-wildcard scalar tag encoder for `OpTag`:
- `0..13`: `ArithOp`
- `16..25`: `BitOp`
- `32..41`: `CmpPred`
- `48..51`: `CastOp`
- `56..62`: `CtrlOp` -/
@[expose] def OpTag.encodeTag : OpTag → Nat
  | .arith op => op.encodeTag
  | .bit op => 16 + op.encodeTag
  | .cmp pred => 32 + pred.encodeTag
  | .cast op => 48 + op.encodeTag
  | .ctrl op => 56 + op.encodeTag

/-- Total scalar tag decoder for `OpTag`. -/
@[expose] def OpTag.decodeTag? (n : Nat) : Option OpTag :=
  if Nat.blt n 16 then
    match ArithOp.decodeTag? n with
    | none => none
    | some op => some (.arith op)
  else if Nat.blt n 32 then
    match BitOp.decodeTag? (n - 16) with
    | none => none
    | some op => some (.bit op)
  else if Nat.blt n 48 then
    match CmpPred.decodeTag? (n - 32) with
    | none => none
    | some pred => some (.cmp pred)
  else if Nat.blt n 56 then
    match CastOp.decodeTag? (n - 48) with
    | none => none
    | some op => some (.cast op)
  else
    match CtrlOp.decodeTag? (n - 56) with
    | none => none
    | some op => some (.ctrl op)

theorem opTag_decode_encode (t : OpTag) :
    OpTag.decodeTag? t.encodeTag = some t := by
  cases t with
  | arith op => cases op <;> rfl
  | bit op => cases op <;> rfl
  | cmp pred => cases pred <;> rfl
  | cast op => cases op <;> rfl
  | ctrl op => cases op <;> rfl

theorem opTag_encodeTag_inj {a b : OpTag}
    (h : a.encodeTag = b.encodeTag) : a = b := by
  have hd : OpTag.decodeTag? a.encodeTag = OpTag.decodeTag? b.encodeTag :=
    congrArg OpTag.decodeTag? h
  rw [opTag_decode_encode a, opTag_decode_encode b] at hd
  injection hd

@[expose] def OpTag.beq (a b : OpTag) : Bool :=
  Nat.beq a.encodeTag b.encodeTag

theorem opTag_beq_refl (t : OpTag) : OpTag.beq t t = true :=
  nat_beq_refl t.encodeTag

theorem opTag_eq_of_beq {a b : OpTag} (h : OpTag.beq a b = true) :
    a = b :=
  opTag_encodeTag_inj (nat_eq_of_beq h)

/-! ## 2. Width-Parameterized `CoreOp` and Word Normalization -/

/-- Width-parameterized SSA expression operator combining scalar `OpTag`,
result bitwidth `width`, auxiliary source width `srcW`, and immediates. -/
structure CoreOp where
  tag   : OpTag
  width : Nat
  srcW  : Nat := 0
  imm0  : Nat := 0
  imm1  : Nat := 0

@[expose] def CoreOp.beq (a b : CoreOp) : Bool :=
  OpTag.beq a.tag b.tag &&
  Nat.beq a.width b.width &&
  Nat.beq a.srcW b.srcW &&
  Nat.beq a.imm0 b.imm0 &&
  Nat.beq a.imm1 b.imm1

theorem coreOp_beq_refl (op : CoreOp) : CoreOp.beq op op = true := by
  dsimp only [CoreOp.beq]
  rw [opTag_beq_refl op.tag, nat_beq_refl op.width, nat_beq_refl op.srcW,
      nat_beq_refl op.imm0, nat_beq_refl op.imm1]
  rfl

theorem coreOp_eq_of_beq {a b : CoreOp} (h : CoreOp.beq a b = true) :
    a = b := by
  have hI1 := nat_eq_of_beq (bool_and_right h)
  have c3 := bool_and_left h
  have hI0 := nat_eq_of_beq (bool_and_right c3)
  have c2 := bool_and_left c3
  have hSw := nat_eq_of_beq (bool_and_right c2)
  have c1 := bool_and_left c2
  have hW := nat_eq_of_beq (bool_and_right c1)
  have hTag := opTag_eq_of_beq (bool_and_left c1)
  cases a with
  | mk ta wa swa i0a i1a =>
    cases b with
    | mk tb wb swb i0b i1b =>
      dsimp only at hTag hW hSw hI0 hI1
      rw [hTag, hW, hSw, hI0, hI1]

/-- Smart constructors for width-parameterized `CoreOp`. -/
@[expose] def CoreOp.var (w id : Nat) : CoreOp :=
  { tag := .ctrl .var, width := w, imm0 := id }

@[expose] def CoreOp.lit (w v : Nat) : CoreOp :=
  { tag := .ctrl .lit, width := w, imm0 := v }

@[expose] def CoreOp.addWrap (w : Nat) : CoreOp :=
  { tag := .arith .addWrap, width := w }

@[expose] def CoreOp.addNuw (w : Nat) : CoreOp :=
  { tag := .arith .addNuw, width := w }

@[expose] def CoreOp.addNsw (w : Nat) : CoreOp :=
  { tag := .arith .addNsw, width := w }

@[expose] def CoreOp.addChecked (w : Nat) : CoreOp :=
  { tag := .arith .addChecked, width := w }

@[expose] def CoreOp.subWrap (w : Nat) : CoreOp :=
  { tag := .arith .subWrap, width := w }

@[expose] def CoreOp.subNuw (w : Nat) : CoreOp :=
  { tag := .arith .subNuw, width := w }

@[expose] def CoreOp.subNsw (w : Nat) : CoreOp :=
  { tag := .arith .subNsw, width := w }

@[expose] def CoreOp.subChecked (w : Nat) : CoreOp :=
  { tag := .arith .subChecked, width := w }

@[expose] def CoreOp.mulWrap (w : Nat) : CoreOp :=
  { tag := .arith .mulWrap, width := w }

@[expose] def CoreOp.mulNuw (w : Nat) : CoreOp :=
  { tag := .arith .mulNuw, width := w }

@[expose] def CoreOp.mulNsw (w : Nat) : CoreOp :=
  { tag := .arith .mulNsw, width := w }

@[expose] def CoreOp.mulChecked (w : Nat) : CoreOp :=
  { tag := .arith .mulChecked, width := w }

@[expose] def CoreOp.udiv (w : Nat) : CoreOp :=
  { tag := .arith .udiv, width := w }

@[expose] def CoreOp.urem (w : Nat) : CoreOp :=
  { tag := .arith .urem, width := w }

@[expose] def CoreOp.land (w : Nat) : CoreOp :=
  { tag := .bit .land, width := w }

@[expose] def CoreOp.lor (w : Nat) : CoreOp :=
  { tag := .bit .lor, width := w }

@[expose] def CoreOp.lxor (w : Nat) : CoreOp :=
  { tag := .bit .lxor, width := w }

@[expose] def CoreOp.bitNot (w : Nat) : CoreOp :=
  { tag := .bit .bitNot, width := w }

@[expose] def CoreOp.shl (w : Nat) : CoreOp :=
  { tag := .bit .shl, width := w }

@[expose] def CoreOp.shlNuw (w : Nat) : CoreOp :=
  { tag := .bit .shlNuw, width := w }

@[expose] def CoreOp.lshr (w : Nat) : CoreOp :=
  { tag := .bit .lshr, width := w }

@[expose] def CoreOp.lshrExact (w : Nat) : CoreOp :=
  { tag := .bit .lshrExact, width := w }

@[expose] def CoreOp.ashr (w : Nat) : CoreOp :=
  { tag := .bit .ashr, width := w }

@[expose] def CoreOp.bswap (w : Nat) : CoreOp :=
  { tag := .bit .bswap, width := w }

@[expose] def CoreOp.icmp (srcW : Nat) (pred : CmpPred) : CoreOp :=
  { tag := .cmp pred, width := 1, srcW := srcW }

@[expose] def CoreOp.zext (srcW dstW : Nat) : CoreOp :=
  { tag := .cast .zext, width := dstW, srcW := srcW }

@[expose] def CoreOp.sext (srcW dstW : Nat) : CoreOp :=
  { tag := .cast .sext, width := dstW, srcW := srcW }

@[expose] def CoreOp.trunc (srcW dstW : Nat) : CoreOp :=
  { tag := .cast .trunc, width := dstW, srcW := srcW }

@[expose] def CoreOp.bitcast (srcW dstW : Nat) : CoreOp :=
  { tag := .cast .bitcast, width := dstW, srcW := srcW }

@[expose] def CoreOp.select (w : Nat) : CoreOp :=
  { tag := .ctrl .select, width := w }

@[expose] def CoreOp.freeze (w defaultVal : Nat) : CoreOp :=
  { tag := .ctrl .freeze, width := w, imm0 := defaultVal }

@[expose] def CoreOp.guardTrap (w trapTag : Nat) : CoreOp :=
  { tag := .ctrl .guardTrap, width := w, imm0 := trapTag }

@[expose] def CoreOp.trapAlways (w trapTag : Nat) : CoreOp :=
  { tag := .ctrl .trapAlways, width := w, imm0 := trapTag }

@[expose] def CoreOp.ext (w dialectId opId imm : Nat) : CoreOp :=
  { tag := .ctrl .ext, width := w, srcW := imm, imm0 := dialectId, imm1 := opId }

/-- `2 ^ w`, the modulus of `w`-bit unsigned arithmetic. -/
@[expose] def pow2W (w : Nat) : Nat := Nat.pow 2 w

/-- `2 ^ w - 1`, all-ones mask at width `w`. -/
@[expose] def maskW (w : Nat) : Nat := pow2W w - 1

/-- Normalize a natural number modulo `2 ^ w`. -/
@[expose] def wordW (w n : Nat) : Nat := Nat.mod n (pow2W w)

theorem pow2W_pos (w : Nat) : 0 < pow2W w :=
  nat_two_pow_pos w

theorem wordW_lt (w n : Nat) : wordW w n < pow2W w :=
  nat_mod_lt n (pow2W_pos w)

theorem wordW_of_lt {w n : Nat} (h : n < pow2W w) : wordW w n = n :=
  nat_mod_eq_of_lt h

theorem wordW_idem (w n : Nat) : wordW w (wordW w n) = wordW w n :=
  wordW_of_lt (wordW_lt w n)

theorem wordW_64_eq_word64 (n : Nat) : wordW 64 n = word64 n := rfl

theorem pow2W_64_eq_u64Mod : pow2W 64 = u64Mod := rfl

theorem maskW_lt (w : Nat) : maskW w < pow2W w :=
  Nat.sub_lt (pow2W_pos w) (by decide)

/-- Result well-typedness at width `w`: every `.ok v` satisfies `v < 2 ^ w`. -/
@[expose] def WellTypedAt (w : Nat) : ValOutcome Nat → Prop
  | .ok v => v < pow2W w
  | .trap _ => True
  | .poison => True
  | .immediateUB => True

theorem wellTypedAt_64_ofPoisonOr_iff (p : PoisonOr Nat) :
    WellTypedAt 64 (ValOutcome.ofPoisonOr p) ↔ WellTypedVal p := by
  cases p with
  | poison => exact ⟨fun _ => True.intro, fun _ => True.intro⟩
  | val _ => exact ⟨fun h => h, fun h => h⟩

/-! ## 3. Signed Two's-Complement, Cast, Byte-Swap, and Comparison Helpers -/

@[expose] def intBleW (a b : Int) : Bool :=
  match a, b with
  | .ofNat m, .ofNat n => Nat.ble m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.ble n m

@[expose] def intBltW (a b : Int) : Bool :=
  intBleW (a + 1) b

/-- Interpret an unsigned `w`-bit word (`w > 0`) as a two's-complement `Int`. -/
@[expose] def toSignedIntW (w v : Nat) : Int :=
  if Nat.beq w 0 then 0
  else
    let u := wordW w v
    if Nat.blt u (pow2W (w - 1)) then Int.ofNat u
    else Int.ofNat u - Int.ofNat (pow2W w)

/-- Normalize an `Int` modulo `2 ^ w` into `[0, 2 ^ w)`. -/
@[expose] def ofSignedIntW (w : Nat) (x : Int) : Nat :=
  match x with
  | .ofNat n => wordW w n
  | .negSucc m =>
    let k := wordW w (m + 1)
    wordW w (pow2W w - k)

/-- Check whether `x : Int` lies in `[-2^(w-1), 2^(w-1))` for `w > 0`. -/
@[expose] def inSignedRangeW (w : Nat) (x : Int) : Bool :=
  if Nat.beq w 0 then false
  else
    let half := Int.ofNat (pow2W (w - 1))
    intBleW (Int.neg half) x && intBltW x half

/-- Sign-extend a `srcW`-bit value to `dstW` bits (`0` when `srcW = 0`). -/
@[expose] def sextW (srcW dstW v : Nat) : Nat :=
  if Nat.beq srcW 0 then 0
  else
    let u := wordW srcW v
    if Nat.blt dstW srcW then wordW dstW u
    else if Nat.blt u (pow2W (srcW - 1)) then wordW dstW u
    else wordW dstW (pow2W dstW - pow2W srcW + u)

/-- Arithmetic right shift by `b mod w` at width `w` (`0` when `w = 0`). -/
@[expose] def ashrW (w a b : Nat) : Nat :=
  if Nat.beq w 0 then 0
  else
    let ua := wordW w a
    let sh := Nat.mod b w
    if Nat.blt ua (pow2W (w - 1)) then wordW w (Nat.shiftRight ua sh)
    else wordW w (pow2W w - pow2W (w - sh) + Nat.shiftRight ua sh)

/-- Reverse `numBytes` low bytes of `cur`, bounded structurally via `@Nat.rec`.
-/
@[expose] def bswapBytesAux (numBytes : Nat) : Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat)
    (fun acc _ => acc)
    (fun _ ih acc cur =>
      ih (acc * 256 + Nat.mod cur 256) (Nat.div cur 256))
    numBytes

/-- Byte-swap a `w`-bit word (`w / 8` bytes, normalized to `w` bits). -/
@[expose] def bswapW (w v : Nat) : Nat :=
  wordW w (bswapBytesAux (Nat.div w 8) 0 (wordW w v))

/-- Decode a scalar `Nat` to `TrapCode` for explicit trap opcodes. -/
@[expose] def trapCodeOfNat (n : Nat) : TrapCode :=
  if Nat.beq n 0 then .intDivByZero
  else if Nat.beq n 1 then .intOverflow
  else if Nat.beq n 2 then .shiftOverflow
  else if Nat.beq n 3 then .memOutOfBounds
  else if Nat.beq n 4 then .assertFail
  else .userTrap n

/-- Evaluate `CmpPred` over normalized `w`-bit operands returning `0` or `1`. -/
@[expose] def evalCmpPredW (w : Nat) (pred : CmpPred) (a b : Nat) : Nat :=
  let ua := wordW w a
  let ub := wordW w b
  let res : Bool :=
    match pred with
    | .eq => Nat.beq ua ub
    | .ne => !Nat.beq ua ub
    | .ult => Nat.blt ua ub
    | .ule => Nat.ble ua ub
    | .ugt => Nat.blt ub ua
    | .uge => Nat.ble ub ua
    | .slt => intBltW (toSignedIntW w ua) (toSignedIntW w ub)
    | .sle => intBleW (toSignedIntW w ua) (toSignedIntW w ub)
    | .sgt => intBltW (toSignedIntW w ub) (toSignedIntW w ua)
    | .sge => intBleW (toSignedIntW w ub) (toSignedIntW w ua)
  match res with
  | true => 1
  | false => 0

theorem evalCmpPredW_lt (w : Nat) (pred : CmpPred) (a b : Nat) :
    evalCmpPredW w pred a b < pow2W 1 := by
  dsimp only [evalCmpPredW]
  cases match pred with
    | .eq => Nat.beq (wordW w a) (wordW w b)
    | .ne => !Nat.beq (wordW w a) (wordW w b)
    | .ult => Nat.blt (wordW w a) (wordW w b)
    | .ule => Nat.ble (wordW w a) (wordW w b)
    | .ugt => Nat.blt (wordW w b) (wordW w a)
    | .uge => Nat.ble (wordW w b) (wordW w a)
    | .slt => intBltW (toSignedIntW w (wordW w a)) (toSignedIntW w (wordW w b))
    | .sle => intBleW (toSignedIntW w (wordW w a)) (toSignedIntW w (wordW w b))
    | .sgt => intBltW (toSignedIntW w (wordW w b)) (toSignedIntW w (wordW w a))
    | .sge => intBleW (toSignedIntW w (wordW w b)) (toSignedIntW w (wordW w a)) with
  | true => exact (by decide : 1 < pow2W 1)
  | false => exact (by decide : 0 < pow2W 1)

/-- Evaluate `CastOp` from `srcW` to `dstW`. -/
@[expose] def evalCastOpW (srcW dstW : Nat) (op : CastOp) (a : Nat) : Nat :=
  match op with
  | .zext => wordW dstW (wordW srcW a)
  | .sext => sextW srcW dstW a
  | .trunc => wordW dstW (wordW srcW a)
  | .bitcast => wordW dstW (wordW srcW a)

theorem evalCastOpW_lt (srcW dstW : Nat) (op : CastOp) (a : Nat) :
    evalCastOpW srcW dstW op a < pow2W dstW := by
  cases op with
  | zext => exact wordW_lt dstW _
  | trunc => exact wordW_lt dstW _
  | bitcast => exact wordW_lt dstW _
  | sext =>
    dsimp only [evalCastOpW, sextW]
    cases Nat.beq srcW 0 with
    | true => exact pow2W_pos dstW
    | false =>
      cases Nat.blt dstW srcW with
      | true => exact wordW_lt dstW _
      | false =>
        cases Nat.blt (wordW srcW a) (pow2W (srcW - 1)) with
        | true => exact wordW_lt dstW _
        | false => exact wordW_lt dstW _

/-! ## 4. `CoreOp` Monotonicity, Trap-Freedom, and Semantics (`evalCoreOp`) -/

/-- `false` only for `.ctrl .freeze` (zero wildcards, `0` `_sparseCasesOn`). -/
@[expose] def OpTag.isPoisonMonotone : OpTag → Bool
  | .arith _ => true
  | .bit _ => true
  | .cmp _ => true
  | .cast _ => true
  | .ctrl c =>
    match c with
    | .var => true
    | .lit => true
    | .select => true
    | .freeze => false
    | .guardTrap => true
    | .trapAlways => true
    | .ext => true

@[expose] def ArithOp.isTrapFree : ArithOp → Bool
  | .addWrap => true
  | .addNuw => true
  | .addNsw => true
  | .addChecked => false
  | .subWrap => true
  | .subNuw => true
  | .subNsw => true
  | .subChecked => false
  | .mulWrap => true
  | .mulNuw => true
  | .mulNsw => true
  | .mulChecked => false
  | .udiv => false
  | .urem => false

/-- `true` iff the operator never introduces `.trap` or `.immediateUB` on
well-typed non-trapping operands (zero wildcards). -/
@[expose] def OpTag.isTrapFree : OpTag → Bool
  | .arith a => a.isTrapFree
  | .bit _ => true
  | .cmp _ => true
  | .cast _ => true
  | .ctrl c =>
    match c with
    | .var => true
    | .lit => true
    | .select => true
    | .freeze => true
    | .guardTrap => false
    | .trapAlways => false
    | .ext => false

@[expose] def CoreOp.isPoisonMonotone (op : CoreOp) : Bool :=
  op.tag.isPoisonMonotone

@[expose] def CoreOp.isTrapFree (op : CoreOp) : Bool :=
  op.tag.isTrapFree

/-- Lift a 1-argument `w`-bit evaluator strictly over `ValOutcome`. -/
@[expose] def evalUnaryW (w : Nat) (f : Nat → ValOutcome Nat) :
    ValOutcome Nat → ValOutcome Nat
  | .ok a => f (wordW w a)
  | .trap c => .trap c
  | .poison => .poison
  | .immediateUB => .immediateUB

/-- Lift a 2-argument `w`-bit evaluator strictly via `ValOutcome.seq2`. -/
@[expose] def evalBinaryW (w : Nat) (f : Nat → Nat → ValOutcome Nat)
    (x y : ValOutcome Nat) : ValOutcome Nat :=
  ValOutcome.seq2 x y (fun a b => f (wordW w a) (wordW w b))

/-- Lift a 2-argument `w`-bit trapping evaluator strictly via
`ValOutcome.bindStrict` (so `.poison` inputs escalate to `.immediateUB`). -/
@[expose] def evalBinaryStrictW (w : Nat) (f : Nat → Nat → ValOutcome Nat)
    (x y : ValOutcome Nat) : ValOutcome Nat :=
  x.bindStrict (fun a => y.bindStrict (fun b => f (wordW w a) (wordW w b)))

/-- Freeze deferred `.poison` at width `w`. -/
@[expose] def evalFreezeW (w d : Nat) : ValOutcome Nat → ValOutcome Nat
  | .ok v => .ok (wordW w v)
  | .poison => .ok (wordW w d)
  | .trap c => .trap c
  | .immediateUB => .immediateUB

/-- Evaluate one `ArithOp` at width `w` on normalized operands `a b < 2 ^ w`.
-/
@[expose] def evalArithAtomW (w : Nat) (op : ArithOp) (a b : Nat) :
    ValOutcome Nat :=
  match op with
  | .addWrap => .ok (wordW w (a + b))
  | .addNuw =>
    match Nat.blt (a + b) (pow2W w) with
    | true => .ok (a + b)
    | false => .poison
  | .addNsw =>
    match inSignedRangeW w (toSignedIntW w a + toSignedIntW w b) with
    | true => .ok (wordW w (a + b))
    | false => .poison
  | .addChecked =>
    match Nat.blt (a + b) (pow2W w) with
    | true => .ok (a + b)
    | false => .trap .intOverflow
  | .subWrap => .ok (wordW w (pow2W w + a - b))
  | .subNuw =>
    match Nat.ble b a with
    | true => .ok (a - b)
    | false => .poison
  | .subNsw =>
    match inSignedRangeW w (toSignedIntW w a - toSignedIntW w b) with
    | true => .ok (wordW w (pow2W w + a - b))
    | false => .poison
  | .subChecked =>
    match Nat.ble b a with
    | true => .ok (a - b)
    | false => .trap .intOverflow
  | .mulWrap => .ok (wordW w (a * b))
  | .mulNuw =>
    match Nat.blt (a * b) (pow2W w) with
    | true => .ok (a * b)
    | false => .poison
  | .mulNsw =>
    match inSignedRangeW w (toSignedIntW w a * toSignedIntW w b) with
    | true => .ok (wordW w (a * b))
    | false => .poison
  | .mulChecked =>
    match Nat.blt (a * b) (pow2W w) with
    | true => .ok (a * b)
    | false => .trap .intOverflow
  | .udiv =>
    match Nat.beq b 0 with
    | true => .trap .intDivByZero
    | false => .ok (wordW w (Nat.div a b))
  | .urem =>
    match Nat.beq b 0 with
    | true => .trap .intDivByZero
    | false => .ok (wordW w (Nat.mod a b))

@[expose] def withArg0 (args : List (ValOutcome Nat))
    (k : ValOutcome Nat) : ValOutcome Nat :=
  match args with
  | .nil => k
  | .cons _ _ => .poison

@[expose] def withArg1 (args : List (ValOutcome Nat))
    (k : ValOutcome Nat → ValOutcome Nat) : ValOutcome Nat :=
  match args with
  | .nil => .poison
  | .cons x r1 =>
    match r1 with
    | .nil => k x
    | .cons _ _ => .poison

@[expose] def withArg2 (args : List (ValOutcome Nat))
    (k : ValOutcome Nat → ValOutcome Nat → ValOutcome Nat) : ValOutcome Nat :=
  match args with
  | .nil => .poison
  | .cons x r1 =>
    match r1 with
    | .nil => .poison
    | .cons y r2 =>
      match r2 with
      | .nil => k x y
      | .cons _ _ => .poison

@[expose] def withArg3 (args : List (ValOutcome Nat))
    (k : ValOutcome Nat → ValOutcome Nat → ValOutcome Nat → ValOutcome Nat) :
    ValOutcome Nat :=
  match args with
  | .nil => .poison
  | .cons a r1 =>
    match r1 with
    | .nil => .poison
    | .cons b r2 =>
      match r2 with
      | .nil => .poison
      | .cons c r3 =>
        match r3 with
        | .nil => k a b c
        | .cons _ _ => .poison

/-- Lift an arity `0..3` result while propagating eager `.trap`/`.immediateUB`
outcomes left-to-right across the evaluated `0..3` arguments, and returning
`.poison` on malformed arity `>= 4` to match `evalCoreNodeFuel`'s 3-argument
arena arity bound. -/
@[expose] def withArg0To3 (args : List (ValOutcome Nat))
    (k : ValOutcome Nat) : ValOutcome Nat :=
  match args with
  | .nil => k
  | .cons a0 r1 =>
    match r1 with
    | .nil => ValOutcome.checkEagerTrapUB a0 k
    | .cons a1 r2 =>
      match r2 with
      | .nil =>
        ValOutcome.checkEagerTrapUB a0 (ValOutcome.checkEagerTrapUB a1 k)
      | .cons a2 r3 =>
        match r3 with
        | .nil =>
          ValOutcome.checkEagerTrapUB a0
            (ValOutcome.checkEagerTrapUB a1
              (ValOutcome.checkEagerTrapUB a2 k))
        | .cons _ _ => .poison

/-- Evaluate `.ctrl .select` over eagerly evaluated `(c, t, e)` arguments:
propagates any `.trap` or `.immediateUB` in deterministic left-to-right order
`(c, t, e)` while keeping `.poison` lazy in the untaken arm when `c = .ok cv`.
-/
@[expose] def evalSelectW (w : Nat) (c t e : ValOutcome Nat) :
    ValOutcome Nat :=
  match c with
  | .trap tc => .trap tc
  | .immediateUB => .immediateUB
  | .poison =>
    ValOutcome.checkEagerTrapUB t (ValOutcome.checkEagerTrapUB e .poison)
  | .ok cv =>
    ValOutcome.checkEagerTrapUB t
      (ValOutcome.checkEagerTrapUB e
        (if Nat.beq (wordW 1 cv) 0 then e.map (wordW w)
         else t.map (wordW w)))

/-- Evaluate one `BitOp` at width `w` on child outcomes. -/
@[expose] def evalBitOpW (w : Nat) (op : BitOp)
    (args : List (ValOutcome Nat)) : ValOutcome Nat :=
  match op with
  | .land => withArg2 args (evalBinaryW w (fun a b => .ok (Nat.land a b)))
  | .lor => withArg2 args (evalBinaryW w (fun a b => .ok (Nat.lor a b)))
  | .lxor => withArg2 args (evalBinaryW w (fun a b => .ok (Nat.xor a b)))
  | .bitNot => withArg1 args (evalUnaryW w (fun a => .ok (maskW w - a)))
  | .shl =>
    withArg2 args (evalBinaryW w fun a b =>
      let sh := if Nat.beq w 0 then 0 else Nat.mod b w
      .ok (wordW w (Nat.shiftLeft a sh)))
  | .shlNuw =>
    withArg2 args (evalBinaryW w fun a b =>
      match Nat.blt b w with
      | false => .poison
      | true =>
        let prod := Nat.shiftLeft a b
        match Nat.blt prod (pow2W w) with
        | true => .ok prod
        | false => .poison)
  | .lshr =>
    withArg2 args (evalBinaryW w fun a b =>
      let sh := if Nat.beq w 0 then 0 else Nat.mod b w
      .ok (Nat.shiftRight a sh))
  | .lshrExact =>
    withArg2 args (evalBinaryW w fun a b =>
      match Nat.blt b w with
      | false => .poison
      | true =>
        let q := Nat.shiftRight a b
        match Nat.beq (Nat.shiftLeft q b) a with
        | true => .ok q
        | false => .poison)
  | .ashr => withArg2 args (evalBinaryW w (fun a b => .ok (ashrW w a b)))
  | .bswap => withArg1 args (evalUnaryW w (fun a => .ok (bswapW w a)))

/-- Denotational semantics of a `CoreOp` over child `ValOutcome Nat` arguments.
-/
@[expose] def evalCoreOp (env : Nat → Nat) (op : CoreOp)
    (args : List (ValOutcome Nat)) : ValOutcome Nat :=
  match op.tag with
  | .arith aop =>
    let bin := evalBinaryW op.width (evalArithAtomW op.width aop)
    let binStrict := evalBinaryStrictW op.width (evalArithAtomW op.width aop)
    match aop with
    | .addWrap => withArg2 args bin
    | .addNuw => withArg2 args bin
    | .addNsw => withArg2 args bin
    | .addChecked => withArg2 args binStrict
    | .subWrap => withArg2 args bin
    | .subNuw => withArg2 args bin
    | .subNsw => withArg2 args bin
    | .subChecked => withArg2 args binStrict
    | .mulWrap => withArg2 args bin
    | .mulNuw => withArg2 args bin
    | .mulNsw => withArg2 args bin
    | .mulChecked => withArg2 args binStrict
    | .udiv => withArg2 args binStrict
    | .urem => withArg2 args binStrict
  | .bit bop => evalBitOpW op.width bop args
  | .cmp pred =>
    withArg2 args
      (evalBinaryW op.srcW
        (fun a b => .ok (wordW op.width (evalCmpPredW op.srcW pred a b))))
  | .cast cop =>
    withArg1 args
      (evalUnaryW op.srcW (fun a => .ok (evalCastOpW op.srcW op.width cop a)))
  | .ctrl cop =>
    match cop with
    | .var => withArg0 args (.ok (wordW op.width (env op.imm0)))
    | .lit => withArg0 args (.ok (wordW op.width op.imm0))
    | .select =>
      withArg3 args (evalSelectW op.width)
    | .freeze => withArg1 args (evalFreezeW op.width op.imm0)
    | .guardTrap =>
      withArg1 args (fun c =>
        c.bindStrict (fun cv =>
          if Nat.beq (wordW 1 cv) 0 then .trap (trapCodeOfNat op.imm0)
          else .ok (wordW op.width 1)))
    | .trapAlways => withArg0 args (.trap (trapCodeOfNat op.imm0))
    | .ext => withArg0To3 args (.trap (.userTrap op.imm0))

/-! ## 5. Width Preservation (`WellTypedAt`), Trap-Freedom, & Congruence -/

private theorem evalArithAtomW_wellTyped (w : Nat) (aop : ArithOp)
    (a b : Nat) (ha : a < pow2W w) :
    WellTypedAt w (evalArithAtomW w aop a b) := by
  cases aop with
  | addWrap => exact wordW_lt w (a + b)
  | addNuw =>
    dsimp only [evalArithAtomW]
    cases h : Nat.blt (a + b) (pow2W w) with
    | false => exact True.intro
    | true => exact (nat_blt_iff _ _).1 h
  | addNsw =>
    dsimp only [evalArithAtomW]
    cases inSignedRangeW w (toSignedIntW w a + toSignedIntW w b) with
    | false => exact True.intro
    | true => exact wordW_lt w (a + b)
  | addChecked =>
    dsimp only [evalArithAtomW]
    cases h : Nat.blt (a + b) (pow2W w) with
    | false => exact True.intro
    | true => exact (nat_blt_iff _ _).1 h
  | subWrap => exact wordW_lt w (pow2W w + a - b)
  | subNuw =>
    dsimp only [evalArithAtomW]
    cases h : Nat.ble b a with
    | false => exact True.intro
    | true => exact Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
  | subNsw =>
    dsimp only [evalArithAtomW]
    cases inSignedRangeW w (toSignedIntW w a - toSignedIntW w b) with
    | false => exact True.intro
    | true => exact wordW_lt w (pow2W w + a - b)
  | subChecked =>
    dsimp only [evalArithAtomW]
    cases h : Nat.ble b a with
    | false => exact True.intro
    | true => exact Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
  | mulWrap => exact wordW_lt w (a * b)
  | mulNuw =>
    dsimp only [evalArithAtomW]
    cases h : Nat.blt (a * b) (pow2W w) with
    | false => exact True.intro
    | true => exact (nat_blt_iff _ _).1 h
  | mulNsw =>
    dsimp only [evalArithAtomW]
    cases inSignedRangeW w (toSignedIntW w a * toSignedIntW w b) with
    | false => exact True.intro
    | true => exact wordW_lt w (a * b)
  | mulChecked =>
    dsimp only [evalArithAtomW]
    cases h : Nat.blt (a * b) (pow2W w) with
    | false => exact True.intro
    | true => exact (nat_blt_iff _ _).1 h
  | udiv =>
    dsimp only [evalArithAtomW]
    cases Nat.beq b 0 with
    | true => exact True.intro
    | false => exact wordW_lt w (Nat.div a b)
  | urem =>
    dsimp only [evalArithAtomW]
    cases Nat.beq b 0 with
    | true => exact True.intro
    | false => exact wordW_lt w (Nat.mod a b)

private theorem evalUnaryW_wellTyped (w : Nat) (f : Nat → ValOutcome Nat)
    (hf : ∀ a, a < pow2W w → WellTypedAt w (f a))
    (x : ValOutcome Nat) : WellTypedAt w (evalUnaryW w f x) := by
  cases x with
  | ok a => exact hf (wordW w a) (wordW_lt w a)
  | trap _ => exact True.intro
  | poison => exact True.intro
  | immediateUB => exact True.intro

private theorem evalBinaryW_wellTyped (w ws : Nat) (f : Nat → Nat → ValOutcome Nat)
    (hf : ∀ a b, a < pow2W ws → b < pow2W ws → WellTypedAt w (f a b))
    (x y : ValOutcome Nat) : WellTypedAt w (evalBinaryW ws f x y) := by
  cases x with
  | trap _ => exact True.intro
  | poison => cases y <;> exact True.intro
  | immediateUB => exact True.intro
  | ok a =>
    cases y with
    | trap _ => exact True.intro
    | poison => exact True.intro
    | immediateUB => exact True.intro
    | ok b => exact hf (wordW ws a) (wordW ws b) (wordW_lt ws a) (wordW_lt ws b)

private theorem evalBinaryStrictW_wellTyped (w ws : Nat)
    (f : Nat → Nat → ValOutcome Nat)
    (hf : ∀ a b, a < pow2W ws → b < pow2W ws → WellTypedAt w (f a b))
    (x y : ValOutcome Nat) : WellTypedAt w (evalBinaryStrictW ws f x y) := by
  cases x with
  | trap _ => exact True.intro
  | poison => exact True.intro
  | immediateUB => exact True.intro
  | ok a =>
    cases y with
    | trap _ => exact True.intro
    | poison => exact True.intro
    | immediateUB => exact True.intro
    | ok b => exact hf (wordW ws a) (wordW ws b) (wordW_lt ws a) (wordW_lt ws b)

theorem nat_shiftRight_lt {a k bound : Nat} (ha : a < bound) :
    Nat.shiftRight a k < bound := by
  have h : Nat.shiftRight a k = Nat.div a (Nat.pow 2 k) :=
    Nat.shiftRight_eq_div_pow a k
  rw [h]
  exact Nat.lt_of_le_of_lt (nat_div_le_self a _) ha

private theorem evalBitOpW_wellTyped (w : Nat) (bop : BitOp)
    (args : List (ValOutcome Nat)) :
    WellTypedAt w (evalBitOpW w bop args) := by
  cases bop with
  | land =>
    cases args with
    | nil => exact True.intro
    | cons x r1 =>
      cases r1 with
      | nil => exact True.intro
      | cons y r2 =>
        cases r2 with
        | cons _ _ => exact True.intro
        | nil =>
          exact evalBinaryW_wellTyped w w (fun a b => .ok (Nat.land a b))
            (fun a _ ha _ => Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_left a _) ha)
            x y
  | lor =>
    cases args with
    | nil => exact True.intro
    | cons x r1 =>
      cases r1 with
      | nil => exact True.intro
      | cons y r2 =>
        cases r2 with
        | cons _ _ => exact True.intro
        | nil =>
          exact evalBinaryW_wellTyped w w (fun a b => .ok (Nat.lor a b))
            (fun _ _ ha hb => Anneal.NatBitwise.lor_lt_two_pow ha hb) x y
  | lxor =>
    cases args with
    | nil => exact True.intro
    | cons x r1 =>
      cases r1 with
      | nil => exact True.intro
      | cons y r2 =>
        cases r2 with
        | cons _ _ => exact True.intro
        | nil =>
          exact evalBinaryW_wellTyped w w (fun a b => .ok (Nat.xor a b))
            (fun _ _ ha hb => Anneal.NatBitwise.xor_lt_two_pow ha hb) x y
  | bitNot =>
    cases args with
    | nil => exact True.intro
    | cons x r1 =>
      cases r1 with
      | cons _ _ => exact True.intro
      | nil =>
        exact evalUnaryW_wellTyped w (fun a => .ok (maskW w - a))
          (fun a _ => Nat.lt_of_le_of_lt (Nat.sub_le (maskW w) a) (maskW_lt w)) x
  | shl =>
    cases args with
    | nil => exact True.intro
    | cons x r1 =>
      cases r1 with
      | nil => exact True.intro
      | cons y r2 =>
        cases r2 with
        | cons _ _ => exact True.intro
        | nil =>
          exact evalBinaryW_wellTyped w w
            (fun a b => .ok (wordW w (Nat.shiftLeft a (if Nat.beq w 0 then 0 else Nat.mod b w))))
            (fun _ _ _ _ => wordW_lt w _) x y
  | shlNuw =>
    cases args with
    | nil => exact True.intro
    | cons x r1 =>
      cases r1 with
      | nil => exact True.intro
      | cons y r2 =>
        cases r2 with
        | cons _ _ => exact True.intro
        | nil =>
          dsimp only [evalBitOpW, withArg1, withArg2]
          refine evalBinaryW_wellTyped w w _ (fun a b _ _ => ?_) x y
          cases Nat.blt b w with
          | false => exact True.intro
          | true =>
            dsimp only
            cases hP : Nat.blt (Nat.shiftLeft a b) (pow2W w) with
            | false => exact True.intro
            | true => exact (nat_blt_iff _ _).1 hP
  | lshr =>
    cases args with
    | nil => exact True.intro
    | cons x r1 =>
      cases r1 with
      | nil => exact True.intro
      | cons y r2 =>
        cases r2 with
        | cons _ _ => exact True.intro
        | nil =>
          dsimp only [evalBitOpW, withArg1, withArg2]
          refine evalBinaryW_wellTyped w w _ (fun a b ha _ => ?_) x y
          exact nat_shiftRight_lt ha
  | lshrExact =>
    cases args with
    | nil => exact True.intro
    | cons x r1 =>
      cases r1 with
      | nil => exact True.intro
      | cons y r2 =>
        cases r2 with
        | cons _ _ => exact True.intro
        | nil =>
          dsimp only [evalBitOpW, withArg1, withArg2]
          refine evalBinaryW_wellTyped w w _ (fun a b ha _ => ?_) x y
          cases Nat.blt b w with
          | false => exact True.intro
          | true =>
            dsimp only
            cases Nat.beq (Nat.shiftLeft (Nat.shiftRight a b) b) a with
            | false => exact True.intro
            | true =>
              dsimp only [WellTypedAt]
              exact nat_shiftRight_lt ha
  | ashr =>
    cases args with
    | nil => exact True.intro
    | cons x r1 =>
      cases r1 with
      | nil => exact True.intro
      | cons y r2 =>
        cases r2 with
        | cons _ _ => exact True.intro
        | nil =>
          dsimp only [evalBitOpW, withArg1, withArg2]
          refine evalBinaryW_wellTyped w w _ (fun a b _ _ => ?_) x y
          dsimp only [ashrW]
          cases Nat.beq w 0 with
          | true => exact pow2W_pos w
          | false =>
            cases Nat.blt (wordW w a) (pow2W (w - 1)) with
            | true => exact wordW_lt w _
            | false => exact wordW_lt w _
  | bswap =>
    cases args with
    | nil => exact True.intro
    | cons x r1 =>
      cases r1 with
      | cons _ _ => exact True.intro
      | nil =>
        exact evalUnaryW_wellTyped w (fun a => .ok (bswapW w a))
          (fun _ _ => wordW_lt w _) x

/-- Every `CoreOp` evaluation produces a `WellTypedAt op.width` value
(`< 2 ^ op.width` whenever `.ok`). -/
theorem evalCoreOp_wellTyped (env : Nat → Nat) (op : CoreOp)
    (args : List (ValOutcome Nat)) :
    WellTypedAt op.width (evalCoreOp env op args) := by
  cases hTag : op.tag with
  | arith aop =>
    dsimp only [evalCoreOp]; rw [hTag]; dsimp only
    cases args with
    | nil => cases aop <;> exact True.intro
    | cons x r1 =>
      cases r1 with
      | nil => cases aop <;> exact True.intro
      | cons y r2 =>
        cases r2 with
        | cons _ _ => cases aop <;> exact True.intro
        | nil =>
          have hAtom := evalArithAtomW_wellTyped op.width aop
          cases aop <;>
          · dsimp only [withArg2]
            first
            | exact evalBinaryW_wellTyped op.width op.width _
                (fun a b ha _ => hAtom a b ha) x y
            | exact evalBinaryStrictW_wellTyped op.width op.width _
                (fun a b ha _ => hAtom a b ha) x y
  | bit bop =>
    dsimp only [evalCoreOp, withArg0, withArg1, withArg2, withArg3]; rw [hTag]
    exact evalBitOpW_wellTyped op.width bop args
  | cmp pred =>
    dsimp only [evalCoreOp, withArg0, withArg1, withArg2, withArg3]; rw [hTag]; dsimp only
    cases args with
    | nil => exact True.intro
    | cons x r1 =>
      cases r1 with
      | nil => exact True.intro
      | cons y r2 =>
        cases r2 with
        | cons _ _ => exact True.intro
        | nil =>
          exact evalBinaryW_wellTyped op.width op.srcW
            (fun a b => .ok (wordW op.width (evalCmpPredW op.srcW pred a b)))
            (fun _ _ _ _ => wordW_lt op.width _) x y
  | cast cop =>
    dsimp only [evalCoreOp, withArg0, withArg1, withArg2, withArg3]; rw [hTag]; dsimp only
    cases args with
    | nil => exact True.intro
    | cons x r1 =>
      cases r1 with
      | cons _ _ => exact True.intro
      | nil =>
        cases x with
        | trap _ => exact True.intro
        | poison => exact True.intro
        | immediateUB => exact True.intro
        | ok a => exact evalCastOpW_lt op.srcW op.width cop (wordW op.srcW a)
  | ctrl cop =>
    dsimp only [evalCoreOp, withArg0, withArg1, withArg2, withArg3, withArg0To3]
    rw [hTag]; dsimp only
    cases cop with
    | var =>
      cases args with
      | nil => exact wordW_lt op.width (env op.imm0)
      | cons _ _ => exact True.intro
    | lit =>
      cases args with
      | nil => exact wordW_lt op.width op.imm0
      | cons _ _ => exact True.intro
    | select =>
      cases args with
      | nil => exact True.intro
      | cons c r1 =>
        cases r1 with
        | nil => exact True.intro
        | cons t r2 =>
          cases r2 with
          | nil => exact True.intro
          | cons e r3 =>
            cases r3 with
            | cons _ _ => exact True.intro
            | nil =>
              dsimp only [evalSelectW]
              cases c with
              | trap _ => exact True.intro
              | immediateUB => exact True.intro
              | poison =>
                cases t <;> cases e <;> exact True.intro
              | ok cv =>
                cases t with
                | trap _ => exact True.intro
                | immediateUB => exact True.intro
                | poison =>
                  cases e with
                  | trap _ => exact True.intro
                  | immediateUB => exact True.intro
                  | poison =>
                    dsimp only [ValOutcome.checkEagerTrapUB]
                    cases Nat.beq (wordW 1 cv) 0 <;> exact True.intro
                  | ok ev =>
                    dsimp only [ValOutcome.checkEagerTrapUB]
                    cases Nat.beq (wordW 1 cv) 0 with
                    | true => exact wordW_lt op.width ev
                    | false => exact True.intro
                | ok tv =>
                  cases e with
                  | trap _ => exact True.intro
                  | immediateUB => exact True.intro
                  | poison =>
                    dsimp only [ValOutcome.checkEagerTrapUB]
                    cases Nat.beq (wordW 1 cv) 0 with
                    | true => exact True.intro
                    | false => exact wordW_lt op.width tv
                  | ok ev =>
                    dsimp only [ValOutcome.checkEagerTrapUB]
                    cases Nat.beq (wordW 1 cv) 0 with
                    | true => exact wordW_lt op.width ev
                    | false => exact wordW_lt op.width tv
    | freeze =>
      cases args with
      | nil => exact True.intro
      | cons x r1 =>
        cases r1 with
        | cons _ _ => exact True.intro
        | nil =>
          cases x with
          | ok v => exact wordW_lt op.width v
          | poison => exact wordW_lt op.width op.imm0
          | trap _ => exact True.intro
          | immediateUB => exact True.intro
    | guardTrap =>
      cases args with
      | nil => exact True.intro
      | cons c r1 =>
        cases r1 with
        | cons _ _ => exact True.intro
        | nil =>
          cases c with
          | trap _ => exact True.intro
          | poison => exact True.intro
          | immediateUB => exact True.intro
          | ok cv =>
            dsimp only [ValOutcome.bindStrict]
            cases Nat.beq (wordW 1 cv) 0 with
            | true => exact True.intro
            | false => exact wordW_lt op.width 1
    | trapAlways =>
      cases args with
      | nil => exact True.intro
      | cons _ _ => exact True.intro
    | ext =>
      cases args with
      | nil => exact True.intro
      | cons a0 r1 =>
        cases r1 with
        | nil => cases a0 <;> exact True.intro
        | cons a1 r2 =>
          cases r2 with
          | nil => cases a0 <;> cases a1 <;> exact True.intro
          | cons a2 r3 =>
            cases r3 with
            | nil => cases a0 <;> cases a1 <;> cases a2 <;> exact True.intro
            | cons _ _ => exact True.intro

/-! ## 6. Trap-Freedom, Two-Polarity Congruence, and `SsaOp` Bridge -/

/-- All elements of an argument list satisfy `ValOutcome.NoTrapOrUB`. -/
@[expose] def AllArgsNoTrapOrUB (args : List (ValOutcome Nat)) : Prop :=
  List.foldr (fun x ih => x.NoTrapOrUB ∧ ih) True args

theorem evalUnaryW_noTrapOrUB (w : Nat) (f : Nat → ValOutcome Nat)
    (hf : ∀ a, (f a).NoTrapOrUB) {x : ValOutcome Nat}
    (hx : x.NoTrapOrUB) : (evalUnaryW w f x).NoTrapOrUB := by
  cases x with
  | ok a => exact hf (wordW w a)
  | poison => exact True.intro
  | trap _ => exact False.elim hx
  | immediateUB => exact False.elim hx

theorem evalBinaryW_noTrapOrUB (w : Nat) (f : Nat → Nat → ValOutcome Nat)
    (hf : ∀ a b, (f a b).NoTrapOrUB) {x y : ValOutcome Nat}
    (hx : x.NoTrapOrUB) (hy : y.NoTrapOrUB) :
    (evalBinaryW w f x y).NoTrapOrUB := by
  cases x with
  | poison =>
    cases y with
    | ok _ => exact True.intro
    | poison => exact True.intro
    | trap _ => exact False.elim hy
    | immediateUB => exact False.elim hy
  | trap _ => exact False.elim hx
  | immediateUB => exact False.elim hx
  | ok a =>
    cases y with
    | poison => exact True.intro
    | trap _ => exact False.elim hy
    | immediateUB => exact False.elim hy
    | ok b => exact hf (wordW w a) (wordW w b)

theorem evalCoreOp_noTrapOrUB (env : Nat → Nat) (op : CoreOp)
    (hTf : op.isTrapFree = true) :
    ∀ (args : List (ValOutcome Nat)),
      AllArgsNoTrapOrUB args →
      (evalCoreOp env op args).NoTrapOrUB := by
  intro args hArgs
  dsimp only [CoreOp.isTrapFree] at hTf
  cases hTag : op.tag with
  | arith aop =>
    rw [hTag] at hTf; dsimp only [OpTag.isTrapFree] at hTf
    dsimp only [evalCoreOp]; rw [hTag]; dsimp only
    cases args with
    | nil => cases aop <;> exact True.intro
    | cons x r1 =>
      cases r1 with
      | nil => cases aop <;> exact True.intro
      | cons y r2 =>
        cases r2 with
        | cons _ _ => cases aop <;> exact True.intro
        | nil =>
          dsimp only [withArg2]
          cases aop with
          | addChecked => nomatch hTf
          | subChecked => nomatch hTf
          | mulChecked => nomatch hTf
          | udiv => nomatch hTf
          | urem => nomatch hTf
          | addWrap =>
            refine evalBinaryW_noTrapOrUB op.width _ (fun _ _ => ?_)
              hArgs.1 hArgs.2.1
            exact True.intro
          | addNuw =>
            refine evalBinaryW_noTrapOrUB op.width _ (fun a b => ?_)
              hArgs.1 hArgs.2.1
            dsimp only [evalArithAtomW]
            cases Nat.blt (a + b) (pow2W op.width) <;> exact True.intro
          | addNsw =>
            refine evalBinaryW_noTrapOrUB op.width _ (fun a b => ?_)
              hArgs.1 hArgs.2.1
            dsimp only [evalArithAtomW]
            cases inSignedRangeW op.width (toSignedIntW op.width a + toSignedIntW op.width b) <;>
              exact True.intro
          | subWrap =>
            refine evalBinaryW_noTrapOrUB op.width _ (fun _ _ => ?_)
              hArgs.1 hArgs.2.1
            exact True.intro
          | subNuw =>
            refine evalBinaryW_noTrapOrUB op.width _ (fun a b => ?_)
              hArgs.1 hArgs.2.1
            dsimp only [evalArithAtomW]
            cases Nat.ble b a <;> exact True.intro
          | subNsw =>
            refine evalBinaryW_noTrapOrUB op.width _ (fun a b => ?_)
              hArgs.1 hArgs.2.1
            dsimp only [evalArithAtomW]
            cases inSignedRangeW op.width (toSignedIntW op.width a - toSignedIntW op.width b) <;>
              exact True.intro
          | mulWrap =>
            refine evalBinaryW_noTrapOrUB op.width _ (fun _ _ => ?_)
              hArgs.1 hArgs.2.1
            exact True.intro
          | mulNuw =>
            refine evalBinaryW_noTrapOrUB op.width _ (fun a b => ?_)
              hArgs.1 hArgs.2.1
            dsimp only [evalArithAtomW]
            cases Nat.blt (a * b) (pow2W op.width) <;> exact True.intro
          | mulNsw =>
            refine evalBinaryW_noTrapOrUB op.width _ (fun a b => ?_)
              hArgs.1 hArgs.2.1
            dsimp only [evalArithAtomW]
            cases inSignedRangeW op.width (toSignedIntW op.width a * toSignedIntW op.width b) <;>
              exact True.intro
  | bit bop =>
    dsimp only [evalCoreOp, withArg0, withArg1, withArg2, withArg3]; rw [hTag]
    cases bop with
    | land | lor | lxor | shl | ashr =>
      cases args with
      | nil => exact True.intro
      | cons x r1 =>
        cases r1 with
        | nil => exact True.intro
        | cons y r2 =>
          cases r2 with
          | cons _ _ => exact True.intro
          | nil =>
            dsimp only [evalBitOpW, withArg1, withArg2]
            refine evalBinaryW_noTrapOrUB op.width _ (fun _ _ => ?_)
              hArgs.1 hArgs.2.1
            exact True.intro
    | bitNot | bswap =>
      cases args with
      | nil => exact True.intro
      | cons x r1 =>
        cases r1 with
        | cons _ _ => exact True.intro
        | nil =>
          dsimp only [evalBitOpW, withArg1, withArg2]
          refine evalUnaryW_noTrapOrUB op.width _ (fun _ => ?_) hArgs.1
          exact True.intro
    | shlNuw =>
      cases args with
      | nil => exact True.intro
      | cons x r1 =>
        cases r1 with
        | nil => exact True.intro
        | cons y r2 =>
          cases r2 with
          | cons _ _ => exact True.intro
          | nil =>
            dsimp only [evalBitOpW, withArg1, withArg2]
            refine evalBinaryW_noTrapOrUB op.width _ (fun a b => ?_) hArgs.1 hArgs.2.1
            cases Nat.blt b op.width with
            | false => exact True.intro
            | true =>
              dsimp only
              cases Nat.blt (Nat.shiftLeft a b) (pow2W op.width) <;> exact True.intro
    | lshr =>
      cases args with
      | nil => exact True.intro
      | cons x r1 =>
        cases r1 with
        | nil => exact True.intro
        | cons y r2 =>
          cases r2 with
          | cons _ _ => exact True.intro
          | nil =>
            dsimp only [evalBitOpW, withArg1, withArg2]
            refine evalBinaryW_noTrapOrUB op.width _ (fun _ _ => ?_)
              hArgs.1 hArgs.2.1
            exact True.intro
    | lshrExact =>
      cases args with
      | nil => exact True.intro
      | cons x r1 =>
        cases r1 with
        | nil => exact True.intro
        | cons y r2 =>
          cases r2 with
          | cons _ _ => exact True.intro
          | nil =>
            dsimp only [evalBitOpW, withArg1, withArg2]
            refine evalBinaryW_noTrapOrUB op.width _ (fun a b => ?_) hArgs.1 hArgs.2.1
            cases Nat.blt b op.width with
            | false => exact True.intro
            | true =>
              dsimp only
              cases Nat.beq (Nat.shiftLeft (Nat.shiftRight a b) b) a <;> exact True.intro
  | cmp pred =>
    dsimp only [evalCoreOp, withArg0, withArg1, withArg2, withArg3]; rw [hTag]
    cases args with
    | nil => exact True.intro
    | cons x r1 =>
      cases r1 with
      | nil => exact True.intro
      | cons y r2 =>
        cases r2 with
        | cons _ _ => exact True.intro
        | nil =>
          refine evalBinaryW_noTrapOrUB op.srcW _ (fun _ _ => ?_)
            hArgs.1 hArgs.2.1
          exact True.intro
  | cast cop =>
    dsimp only [evalCoreOp, withArg0, withArg1, withArg2, withArg3]; rw [hTag]
    cases args with
    | nil => exact True.intro
    | cons x r1 =>
      cases r1 with
      | cons _ _ => exact True.intro
      | nil =>
        refine evalUnaryW_noTrapOrUB op.srcW _ (fun _ => ?_) hArgs.1
        exact True.intro
  | ctrl cop =>
    rw [hTag] at hTf
    dsimp only [evalCoreOp, withArg0, withArg1, withArg2, withArg3]; rw [hTag]
    cases cop with
    | guardTrap => nomatch hTf
    | trapAlways => nomatch hTf
    | ext => nomatch hTf
    | var =>
      cases args with
      | nil => exact True.intro
      | cons _ _ => exact True.intro
    | lit =>
      cases args with
      | nil => exact True.intro
      | cons _ _ => exact True.intro
    | select =>
      cases args with
      | nil => exact True.intro
      | cons c r1 =>
        cases r1 with
        | nil => exact True.intro
        | cons t r2 =>
          cases r2 with
          | nil => exact True.intro
          | cons e r3 =>
            cases r3 with
            | cons _ _ => exact True.intro
            | nil =>
              dsimp only [evalSelectW]
              cases c with
              | trap _ => exact False.elim hArgs.1
              | immediateUB => exact False.elim hArgs.1
              | poison =>
                cases t with
                | trap _ => exact False.elim hArgs.2.1
                | immediateUB => exact False.elim hArgs.2.1
                | ok _ | poison =>
                  cases e with
                  | trap _ => exact False.elim hArgs.2.2.1
                  | immediateUB => exact False.elim hArgs.2.2.1
                  | ok _ | poison => exact True.intro
              | ok cv =>
                cases t with
                | trap _ => exact False.elim hArgs.2.1
                | immediateUB => exact False.elim hArgs.2.1
                | ok _ | poison =>
                  cases e with
                  | trap _ => exact False.elim hArgs.2.2.1
                  | immediateUB => exact False.elim hArgs.2.2.1
                  | ok _ | poison =>
                    dsimp only [ValOutcome.checkEagerTrapUB]
                    cases Nat.beq (wordW 1 cv) 0 <;> exact True.intro
    | freeze =>
      cases args with
      | nil => exact True.intro
      | cons x r1 =>
        cases r1 with
        | cons _ _ => exact True.intro
        | nil =>
          cases x with
          | ok _ => exact True.intro
          | poison => exact True.intro
          | trap _ => exact False.elim hArgs.1
          | immediateUB => exact False.elim hArgs.1

/-- Pointwise directional refinement over two equal-length `ValOutcome` argument
lists. -/
@[expose] def CoreArgsRefines (xs0 ys0 : List (ValOutcome Nat)) : Prop :=
  List.foldr
    (fun x ih ys =>
      match ys with
      | [] => False
      | y :: ys' => ValOutcome.Refines x y ∧ ih ys')
    (fun ys => ys = [])
    xs0 ys0

theorem evalUnaryW_mono (w : Nat) (f : Nat → ValOutcome Nat)
    {x y : ValOutcome Nat} (h : ValOutcome.Refines x y)
    (hSafe : ∀ a, (f a).NoTrapOrUB) :
    ValOutcome.Refines (evalUnaryW w f x) (evalUnaryW w f y) := by
  cases x with
  | immediateUB => exact True.intro
  | trap c =>
    cases y with
    | trap c2 =>
      dsimp only [ValOutcome.Refines] at h
      rw [h]
      exact ValOutcome.refines_refl _
    | ok _ => exact False.elim h
    | poison => exact False.elim h
    | immediateUB => exact False.elim h
  | poison =>
    cases y with
    | poison => exact True.intro
    | ok b => exact ValOutcome.refines_of_poison_noTrapOrUB (hSafe (wordW w b))
    | trap _ => exact False.elim h
    | immediateUB => exact False.elim h
  | ok a =>
    cases y with
    | ok b =>
      dsimp only [ValOutcome.Refines] at h
      rw [h]
      exact ValOutcome.refines_refl _
    | trap _ => exact False.elim h
    | poison => exact False.elim h
    | immediateUB => exact False.elim h

theorem evalBinaryW_mono (w : Nat) (f : Nat → Nat → ValOutcome Nat)
    {x1 y1 x2 y2 : ValOutcome Nat}
    (hx : ValOutcome.Refines x1 x2) (hy : ValOutcome.Refines y1 y2)
    (hySafe : y2.NoTrapOrUB)
    (hSafe : ∀ a b, (f a b).NoTrapOrUB) :
    ValOutcome.Refines (evalBinaryW w f x1 y1) (evalBinaryW w f x2 y2) :=
  ValOutcome.seq2_mono_safe hx hy hySafe
    (fun _ _ => ValOutcome.refines_refl _)
    (fun a b => hSafe (wordW w a) (wordW w b))

theorem evalBinaryW_mono_eq_left (w : Nat) (f : Nat → Nat → ValOutcome Nat)
    {x1 x2 y1 y2 : ValOutcome Nat}
    (hx : x1 = x2) (hy : ValOutcome.Refines y1 y2)
    (hSafe : ∀ a b, (f a b).NoTrapOrUB) :
    ValOutcome.Refines (evalBinaryW w f x1 y1) (evalBinaryW w f x2 y2) :=
  ValOutcome.seq2_mono_of_eq_left hx hy
    (fun _ _ => ValOutcome.refines_refl _)
    (fun a b => hSafe (wordW w a) (wordW w b))

/-- Exact equality of child lists lifts across every `CoreOp` (including
`.freeze` and trapping ops). -/
theorem evalCoreOp_cong_eqExact (env : Nat → Nat) (op : CoreOp)
    {xs ys : List (ValOutcome Nat)} (hEq : xs = ys) :
    ValOutcome.evalRel .eqExact (evalCoreOp env op xs) (evalCoreOp env op ys) := by
  rw [hEq]
  rfl

/-- Directional refinement lifts across any `CoreOp` satisfying
`op.isPoisonMonotone = true` and `op.isTrapFree = true`, provided target
arguments satisfy `AllArgsNoTrapOrUB`. -/
theorem evalCoreOp_cong_refines (env : Nat → Nat) (op : CoreOp)
    (hMono : op.isPoisonMonotone = true)
    (hTf : op.isTrapFree = true) :
    ∀ {xs ys : List (ValOutcome Nat)},
      CoreArgsRefines xs ys →
      AllArgsNoTrapOrUB ys →
      ValOutcome.Refines (evalCoreOp env op xs) (evalCoreOp env op ys) := by
  intro xs ys hArgs hYsSafe
  dsimp only [CoreOp.isPoisonMonotone] at hMono
  dsimp only [CoreOp.isTrapFree] at hTf
  cases hTag : op.tag with
  | arith aop =>
    rw [hTag] at hTf; dsimp only [OpTag.isTrapFree] at hTf
    dsimp only [evalCoreOp]; rw [hTag]; dsimp only
    cases xs with
    | nil =>
      rw [hArgs]; exact ValOutcome.refines_refl _
    | cons x1 xs1 =>
      cases ys with
      | nil => exact False.elim hArgs
      | cons y1 ys1 =>
        cases xs1 with
        | nil =>
          rw [hArgs.2]; exact ValOutcome.refines_refl _
        | cons x2 xs2 =>
          cases ys1 with
          | nil => exact False.elim hArgs.2
          | cons y2 ys2 =>
            cases xs2 with
            | nil =>
              rw [hArgs.2.2]
              dsimp only [withArg2]
              cases aop with
              | addChecked => nomatch hTf
              | subChecked => nomatch hTf
              | mulChecked => nomatch hTf
              | udiv => nomatch hTf
              | urem => nomatch hTf
              | addWrap =>
                refine evalBinaryW_mono op.width _ hArgs.1 hArgs.2.1 hYsSafe.2.1
                  (fun _ _ => ?_)
                exact True.intro
              | addNuw =>
                refine evalBinaryW_mono op.width _ hArgs.1 hArgs.2.1 hYsSafe.2.1
                  (fun a b => ?_)
                dsimp only [evalArithAtomW]
                cases Nat.blt (a + b) (pow2W op.width) <;> exact True.intro
              | addNsw =>
                refine evalBinaryW_mono op.width _ hArgs.1 hArgs.2.1 hYsSafe.2.1
                  (fun a b => ?_)
                dsimp only [evalArithAtomW]
                cases inSignedRangeW op.width
                    (toSignedIntW op.width a + toSignedIntW op.width b) <;>
                  exact True.intro
              | subWrap =>
                refine evalBinaryW_mono op.width _ hArgs.1 hArgs.2.1 hYsSafe.2.1
                  (fun _ _ => ?_)
                exact True.intro
              | subNuw =>
                refine evalBinaryW_mono op.width _ hArgs.1 hArgs.2.1 hYsSafe.2.1
                  (fun a b => ?_)
                dsimp only [evalArithAtomW]
                cases Nat.ble b a <;> exact True.intro
              | subNsw =>
                refine evalBinaryW_mono op.width _ hArgs.1 hArgs.2.1 hYsSafe.2.1
                  (fun a b => ?_)
                dsimp only [evalArithAtomW]
                cases inSignedRangeW op.width
                    (toSignedIntW op.width a - toSignedIntW op.width b) <;>
                  exact True.intro
              | mulWrap =>
                refine evalBinaryW_mono op.width _ hArgs.1 hArgs.2.1 hYsSafe.2.1
                  (fun _ _ => ?_)
                exact True.intro
              | mulNuw =>
                refine evalBinaryW_mono op.width _ hArgs.1 hArgs.2.1 hYsSafe.2.1
                  (fun a b => ?_)
                dsimp only [evalArithAtomW]
                cases Nat.blt (a * b) (pow2W op.width) <;> exact True.intro
              | mulNsw =>
                refine evalBinaryW_mono op.width _ hArgs.1 hArgs.2.1 hYsSafe.2.1
                  (fun a b => ?_)
                dsimp only [evalArithAtomW]
                cases inSignedRangeW op.width
                    (toSignedIntW op.width a * toSignedIntW op.width b) <;>
                  exact True.intro
            | cons _ _ =>
              cases ys2 with
              | nil => exact False.elim hArgs.2.2
              | cons _ _ => cases aop <;> exact True.intro
  | bit bop =>
    dsimp only [evalCoreOp, withArg0, withArg1, withArg2, withArg3]; rw [hTag]
    cases bop with
    | bitNot | bswap =>
      cases xs with
      | nil => rw [hArgs]; exact True.intro
      | cons x1 xs1 =>
        cases ys with
        | nil => exact False.elim hArgs
        | cons y1 ys1 =>
          cases xs1 with
          | nil =>
            rw [hArgs.2]
            dsimp only [evalBitOpW, withArg1, withArg2]
            refine evalUnaryW_mono op.width _ hArgs.1 (fun _ => ?_)
            exact True.intro
          | cons _ _ =>
            cases ys1 with
            | nil => exact False.elim hArgs.2
            | cons _ _ => exact True.intro
    | land | lor | lxor | shl | lshr | ashr =>
      cases xs with
      | nil => rw [hArgs]; exact True.intro
      | cons x1 xs1 =>
        cases ys with
        | nil => exact False.elim hArgs
        | cons y1 ys1 =>
          cases xs1 with
          | nil => rw [hArgs.2]; exact True.intro
          | cons x2 xs2 =>
            cases ys1 with
            | nil => exact False.elim hArgs.2
            | cons y2 ys2 =>
              cases xs2 with
              | nil =>
                rw [hArgs.2.2]
                dsimp only [evalBitOpW, withArg1, withArg2]
                refine evalBinaryW_mono op.width _ hArgs.1 hArgs.2.1
                  hYsSafe.2.1 (fun _ _ => ?_)
                exact True.intro
              | cons _ _ =>
                cases ys2 with
                | nil => exact False.elim hArgs.2.2
                | cons _ _ => exact True.intro
    | shlNuw =>
      cases xs with
      | nil => rw [hArgs]; exact True.intro
      | cons x1 xs1 =>
        cases ys with
        | nil => exact False.elim hArgs
        | cons y1 ys1 =>
          cases xs1 with
          | nil => rw [hArgs.2]; exact True.intro
          | cons x2 xs2 =>
            cases ys1 with
            | nil => exact False.elim hArgs.2
            | cons y2 ys2 =>
              cases xs2 with
              | nil =>
                rw [hArgs.2.2]
                dsimp only [evalBitOpW, withArg1, withArg2]
                refine evalBinaryW_mono op.width _ hArgs.1 hArgs.2.1
                  hYsSafe.2.1 (fun a b => ?_)
                cases Nat.blt b op.width with
                | false => exact True.intro
                | true =>
                  dsimp only
                  cases Nat.blt (Nat.shiftLeft a b) (pow2W op.width) <;>
                    exact True.intro
              | cons _ _ =>
                cases ys2 with
                | nil => exact False.elim hArgs.2.2
                | cons _ _ => exact True.intro
    | lshrExact =>
      cases xs with
      | nil => rw [hArgs]; exact True.intro
      | cons x1 xs1 =>
        cases ys with
        | nil => exact False.elim hArgs
        | cons y1 ys1 =>
          cases xs1 with
          | nil => rw [hArgs.2]; exact True.intro
          | cons x2 xs2 =>
            cases ys1 with
            | nil => exact False.elim hArgs.2
            | cons y2 ys2 =>
              cases xs2 with
              | nil =>
                rw [hArgs.2.2]
                dsimp only [evalBitOpW, withArg1, withArg2]
                refine evalBinaryW_mono op.width _ hArgs.1 hArgs.2.1
                  hYsSafe.2.1 (fun a b => ?_)
                cases Nat.blt b op.width with
                | false => exact True.intro
                | true =>
                  dsimp only
                  cases Nat.beq (Nat.shiftLeft (Nat.shiftRight a b) b) a <;>
                    exact True.intro
              | cons _ _ =>
                cases ys2 with
                | nil => exact False.elim hArgs.2.2
                | cons _ _ => exact True.intro
  | cmp pred =>
    dsimp only [evalCoreOp, withArg0, withArg1, withArg2, withArg3]; rw [hTag]
    cases xs with
    | nil => rw [hArgs]; exact True.intro
    | cons x1 xs1 =>
      cases ys with
      | nil => exact False.elim hArgs
      | cons y1 ys1 =>
        cases xs1 with
        | nil => rw [hArgs.2]; exact True.intro
        | cons x2 xs2 =>
          cases ys1 with
          | nil => exact False.elim hArgs.2
          | cons y2 ys2 =>
            cases xs2 with
            | nil =>
              rw [hArgs.2.2]
              refine evalBinaryW_mono op.srcW _ hArgs.1 hArgs.2.1
                hYsSafe.2.1 (fun _ _ => ?_)
              exact True.intro
            | cons _ _ =>
              cases ys2 with
              | nil => exact False.elim hArgs.2.2
              | cons _ _ => exact True.intro
  | cast cop =>
    dsimp only [evalCoreOp, withArg0, withArg1, withArg2, withArg3]; rw [hTag]
    cases xs with
    | nil => rw [hArgs]; exact True.intro
    | cons x1 xs1 =>
      cases ys with
      | nil => exact False.elim hArgs
      | cons y1 ys1 =>
        cases xs1 with
        | nil =>
          rw [hArgs.2]
          refine evalUnaryW_mono op.srcW _ hArgs.1 (fun _ => ?_)
          exact True.intro
        | cons _ _ =>
          cases ys1 with
          | nil => exact False.elim hArgs.2
          | cons _ _ => exact True.intro
  | ctrl cop =>
    rw [hTag] at hMono hTf
    dsimp only [evalCoreOp, withArg0, withArg1, withArg2, withArg3]; rw [hTag]
    cases cop with
    | freeze => nomatch hMono
    | guardTrap => nomatch hTf
    | trapAlways => nomatch hTf
    | ext => nomatch hTf
    | var =>
      cases xs with
      | nil => rw [hArgs]; exact ValOutcome.refines_refl _
      | cons _ _ =>
        cases ys with
        | nil => exact False.elim hArgs
        | cons _ _ => exact True.intro
    | lit =>
      cases xs with
      | nil => rw [hArgs]; exact ValOutcome.refines_refl _
      | cons _ _ =>
        cases ys with
        | nil => exact False.elim hArgs
        | cons _ _ => exact True.intro
    | select =>
      cases xs with
      | nil => rw [hArgs]; exact True.intro
      | cons c1 xs1 =>
        cases ys with
        | nil => exact False.elim hArgs
        | cons c2 ys1 =>
          cases xs1 with
          | nil => rw [hArgs.2]; exact True.intro
          | cons t1 xs2 =>
            cases ys1 with
            | nil => exact False.elim hArgs.2
            | cons t2 ys2 =>
              cases xs2 with
              | nil => rw [hArgs.2.2]; exact True.intro
              | cons e1 xs3 =>
                cases ys2 with
                | nil => exact False.elim hArgs.2.2
                | cons e2 ys3 =>
                  cases xs3 with
                  | cons _ _ =>
                    cases ys3 with
                    | nil => exact False.elim hArgs.2.2.2
                    | cons _ _ => exact True.intro
                  | nil =>
                    rw [hArgs.2.2.2]
                    dsimp only [evalSelectW]
                    have htSafe : t2.NoTrapOrUB := hYsSafe.2.1
                    have heSafe : e2.NoTrapOrUB := hYsSafe.2.2.1
                    have hcRef : ValOutcome.Refines c1 c2 := hArgs.1
                    have htRef : ValOutcome.Refines t1 t2 := hArgs.2.1
                    have heRef : ValOutcome.Refines e1 e2 := hArgs.2.2.1
                    cases c1 with
                    | immediateUB => exact True.intro
                    | trap _ =>
                      cases c2 with
                      | trap _ =>
                        dsimp only [ValOutcome.Refines] at hcRef
                        rw [hcRef]
                        exact ValOutcome.refines_refl _
                      | ok _ | poison | immediateUB => exact False.elim hcRef
                    | poison =>
                      cases t1 with
                      | immediateUB => exact True.intro
                      | trap _ =>
                        cases t2 with
                        | ok _ | poison => exact False.elim htRef
                        | trap _ | immediateUB => exact False.elim htSafe
                      | ok _ | poison =>
                        cases e1 with
                        | immediateUB => exact True.intro
                        | trap _ =>
                          cases e2 with
                          | ok _ | poison => exact False.elim heRef
                          | trap _ | immediateUB => exact False.elim heSafe
                        | ok _ | poison =>
                          cases c2 with
                          | trap _ | immediateUB => exact False.elim hcRef
                          | poison =>
                            cases t2 with
                            | trap _ | immediateUB => exact False.elim htSafe
                            | ok _ | poison =>
                              cases e2 with
                              | trap _ | immediateUB => exact False.elim heSafe
                              | ok _ | poison => exact True.intro
                          | ok cv2 =>
                            cases t2 with
                            | trap _ | immediateUB => exact False.elim htSafe
                            | ok _ | poison =>
                              cases e2 with
                              | trap _ | immediateUB => exact False.elim heSafe
                              | ok _ | poison =>
                                dsimp only [ValOutcome.checkEagerTrapUB]
                                cases Nat.beq (wordW 1 cv2) 0 <;> exact True.intro
                    | ok cv1 =>
                      cases c2 with
                      | trap _ | poison | immediateUB => exact False.elim hcRef
                      | ok cv2 =>
                        dsimp only [ValOutcome.Refines] at hcRef
                        rw [hcRef]
                        cases t1 with
                        | immediateUB => exact True.intro
                        | trap _ =>
                          cases t2 with
                          | ok _ | poison => exact False.elim htRef
                          | trap _ | immediateUB => exact False.elim htSafe
                        | ok _ | poison =>
                          cases t2 with
                          | trap _ | immediateUB => exact False.elim htSafe
                          | ok _ | poison =>
                            cases e1 with
                            | immediateUB => exact True.intro
                            | trap _ =>
                              cases e2 with
                              | ok _ | poison => exact False.elim heRef
                              | trap _ | immediateUB => exact False.elim heSafe
                            | ok _ | poison =>
                              cases e2 with
                              | trap _ | immediateUB => exact False.elim heSafe
                              | ok _ | poison =>
                                dsimp only [ValOutcome.checkEagerTrapUB]
                                cases Nat.beq (wordW 1 cv2) 0 with
                                | true =>
                                  exact ValOutcome.map_mono (wordW op.width) heRef
                                | false =>
                                  exact ValOutcome.map_mono (wordW op.width) htRef

/-! ## 7. Exact Embedding of `Anneal.Backend.SsaOp` at Width 64 -/

/-- Lift an `Anneal.Backend.SsaOp` identically into a 64-bit `CoreOp`
(zero wildcards). -/
@[expose] def CoreOp.ofSsaOp : SsaOp → CoreOp
  | .var id => CoreOp.var 64 id
  | .lit v => CoreOp.lit 64 v
  | .addWrap => CoreOp.addWrap 64
  | .addNuw => CoreOp.addNuw 64
  | .subWrap => CoreOp.subWrap 64
  | .subNuw => CoreOp.subNuw 64
  | .mulWrap => CoreOp.mulWrap 64
  | .land => CoreOp.land 64
  | .lor => CoreOp.lor 64
  | .lshr => CoreOp.lshr 64
  | .shl => CoreOp.shl 64
  | .bitNot => CoreOp.bitNot 64
  | .freeze d => CoreOp.freeze 64 d

/-- Exact semantic agreement between `evalCoreOp` on `CoreOp.ofSsaOp` and
`ValOutcome.ofPoisonOr (evalSsaOp ...)` across all arguments. -/
theorem evalCoreOp_ofSsaOp (env : Nat → Nat) (op : SsaOp)
    (args : List (PoisonOr Nat)) :
    evalCoreOp env (CoreOp.ofSsaOp op) (List.map ValOutcome.ofPoisonOr args) =
      ValOutcome.ofPoisonOr (evalSsaOp env op args) := by
  cases op with
  | var id =>
    cases args with
    | nil => rfl
    | cons _ _ => rfl
  | lit v =>
    cases args with
    | nil => rfl
    | cons _ _ => rfl
  | addWrap =>
    cases args with
    | nil => rfl
    | cons x r1 =>
      cases r1 with
      | nil => rfl
      | cons y r2 =>
        cases r2 with
        | cons _ _ => rfl
        | nil =>
          cases x with
          | poison => cases y <;> rfl
          | val a => cases y <;> rfl
  | addNuw =>
    cases args with
    | nil => rfl
    | cons x r1 =>
      cases r1 with
      | nil => rfl
      | cons y r2 =>
        cases r2 with
        | cons _ _ => rfl
        | nil =>
          cases x with
          | poison => cases y <;> rfl
          | val a =>
            cases y with
            | poison => rfl
            | val b =>
              dsimp only [CoreOp.ofSsaOp, CoreOp.addNuw, evalCoreOp, withArg2, evalBinaryW,
                ValOutcome.seq2, ValOutcome.bind, evalArithAtomW, evalSsaOp,
                evalBinaryPoison, ValOutcome.ofPoisonOr, List.map,
                wordW_64_eq_word64, pow2W_64_eq_u64Mod]
              cases Nat.blt (word64 a + word64 b) u64Mod <;> rfl
  | subWrap =>
    cases args with
    | nil => rfl
    | cons x r1 =>
      cases r1 with
      | nil => rfl
      | cons y r2 =>
        cases r2 with
        | cons _ _ => rfl
        | nil =>
          cases x with
          | poison => cases y <;> rfl
          | val a => cases y <;> rfl
  | subNuw =>
    cases args with
    | nil => rfl
    | cons x r1 =>
      cases r1 with
      | nil => rfl
      | cons y r2 =>
        cases r2 with
        | cons _ _ => rfl
        | nil =>
          cases x with
          | poison => cases y <;> rfl
          | val a =>
            cases y with
            | poison => rfl
            | val b =>
              dsimp only [CoreOp.ofSsaOp, CoreOp.subNuw, evalCoreOp, withArg2, evalBinaryW,
                ValOutcome.seq2, ValOutcome.bind, evalArithAtomW, evalSsaOp,
                evalBinaryPoison, ValOutcome.ofPoisonOr, List.map,
                wordW_64_eq_word64]
              cases Nat.ble (word64 b) (word64 a) <;> rfl
  | mulWrap =>
    cases args with
    | nil => rfl
    | cons x r1 =>
      cases r1 with
      | nil => rfl
      | cons y r2 =>
        cases r2 with
        | cons _ _ => rfl
        | nil =>
          cases x with
          | poison => cases y <;> rfl
          | val a => cases y <;> rfl
  | land =>
    cases args with
    | nil => rfl
    | cons x r1 =>
      cases r1 with
      | nil => rfl
      | cons y r2 =>
        cases r2 with
        | cons _ _ => rfl
        | nil =>
          cases x with
          | poison => cases y <;> rfl
          | val a => cases y <;> rfl
  | lor =>
    cases args with
    | nil => rfl
    | cons x r1 =>
      cases r1 with
      | nil => rfl
      | cons y r2 =>
        cases r2 with
        | cons _ _ => rfl
        | nil =>
          cases x with
          | poison => cases y <;> rfl
          | val a => cases y <;> rfl
  | lshr =>
    cases args with
    | nil => rfl
    | cons x r1 =>
      cases r1 with
      | nil => rfl
      | cons y r2 =>
        cases r2 with
        | cons _ _ => rfl
        | nil =>
          cases x with
          | poison => cases y <;> rfl
          | val a => cases y <;> rfl
  | shl =>
    cases args with
    | nil => rfl
    | cons x r1 =>
      cases r1 with
      | nil => rfl
      | cons y r2 =>
        cases r2 with
        | cons _ _ => rfl
        | nil =>
          cases x with
          | poison => cases y <;> rfl
          | val a => cases y <;> rfl
  | bitNot =>
    cases args with
    | nil => rfl
    | cons x r1 =>
      cases r1 with
      | cons _ _ => rfl
      | nil => cases x <;> rfl
  | freeze d =>
    cases args with
    | nil => rfl
    | cons x r1 =>
      cases r1 with
      | cons _ _ => rfl
      | nil => cases x <;> rfl

end Anneal.Backend.Core

end
