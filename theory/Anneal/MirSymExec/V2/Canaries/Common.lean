-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Anneal.MirSymExec.V2

/-!
# Shared Canary Builders & Types (`Anneal.MirSymExec.V2.Canaries.Common`)

Shared `Body`/`Program` constructors and common `MirTy` abbreviations used
across the `Anneal.MirSymExec.V2.Canaries.*` modules.
-/

public section

namespace Anneal.MirSymExec.V2.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.MirSymExec.V2

@[expose] def mkCanaryBody (name : String) (locals : List MirTy)
    (argCount : Nat) (bbs : List BasicBlock) : Body :=
  { identity := name
    isUnsafe := false
    locals := locals
    argumentCount := argCount
    basicBlocks := bbs }

@[expose] def mkCanaryProg (b : Body) : Program :=
  { bodies := [b]
    pointerWidthBits := 64
    mirProfileVersion := 2
    scope := .unit }

@[expose] def u8Ty : MirTy := .int .i8 false
@[expose] def u16Ty : MirTy := .int .i16 false
@[expose] def u32Ty : MirTy := .int .i32 false
@[expose] def arr2Ty : MirTy := .array u8Ty 2
@[expose] def arr4Ty : MirTy := .array u8Ty 4
@[expose] def arr12Ty : MirTy := .array u8Ty 12

@[expose] def ptrMutU32Ty : MirTy := .rawPtr .mut u32Ty
@[expose] def ptrConstU32Ty : MirTy := .rawPtr .shared u32Ty

end Anneal.MirSymExec.V2.Canaries

end
