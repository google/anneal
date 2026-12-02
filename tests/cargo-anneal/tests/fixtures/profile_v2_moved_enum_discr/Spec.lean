-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def optBoxUnwrapIdentity : String := "rust-path-v1::opt_box_unwrap"

def resBoxTryIdentity : String := "rust-path-v1::res_box_try"

def safetyPre (identity : String) (_ : Query) : Prop :=
  if identity = optBoxUnwrapIdentity then True
  else if identity = resBoxTryIdentity then True
  else False

/-- `opt_box_unwrap` allocates `Box::new(42)` inside `Option::Some`, moves the
box out via `move ((_1 as Some).0)` (leaving `_1` as `.movedEnumDiscr 1`),
reads `*b = 42`, drops the box, and evaluates drop-elaboration
`discriminant(_1)` cleanly before returning `42` with caller memory
unchanged. -/
def optBoxUnwrapPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      WellFormedV2 (entryProgForBody p 0) q ∧
      BehaviorV2 (entryProgForBody p 0) q
        (TerminalOut.returned
          ⟨.scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128 42)⟩,
            q.callerMem⟩)

/-- `res_box_try` wraps `Box::new(7)` in `Result::Ok`, runs `Try::branch`
(`?`), moves the box out of `ControlFlow::Continue` via
`move ((_4 as Continue).0)` (leaving `_4` as `.movedEnumDiscr 0`), evaluates
drop-elaboration `discriminant(_4)`, reads `*b = 7`, drops the box, and
returns `Ok(7)` with caller memory unchanged. -/
def resBoxTryPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 1 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      WellFormedV2 (entryProgForBody p 1) q ∧
      BehaviorV2 (entryProgForBody p 1) q
        (TerminalOut.returned
          ⟨.adtVal 0 (.tuple
            [.scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128 7)⟩]),
            q.callerMem⟩)

def property (p : Program) : Prop :=
  optBoxUnwrapPost p ∧ resBoxTryPost p

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
