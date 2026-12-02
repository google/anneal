-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirAst
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- The `u32` scalar holding `n`. -/
def u32Val (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

/-- `res(x)` is `let v = x?; Ok(v)`, and `opt(x)` is `let v = x?; Some(v)`:
each returns its argument. As payload-enum values, variant `0` of `Result` is
`Ok` and variant `1` is `Err`, and variant `0` of `E` is `Zero` and variant `1`
is `TooBig`. -/
def specs : SpecsV2 :=
  {
    safety := fun _ _ => True
    property := fun prog =>
      (∃ b, Trusted.MirSemantics.getElem? prog.bodies 0 = some b ∧
          b.identity = "rust-path-v1::res" ∧
          ∀ q, ValidEntryArgsV2 b q →
            match q.args with
            -- `Ok(v)` continues and returns `Ok(v)`.
            | [.adtVal 0 (.tuple [v])] =>
              BehaviorV2 (entryProgForBody prog 0) q
                (TerminalOut.returned ⟨.adtVal 0 (.tuple [v]), q.callerMem⟩)
            -- `Err(E::TooBig(v))` breaks and returns `Err(E::TooBig(v))`.
            | [.adtVal 1 (.tuple [.adtVal 1 (.tuple [v])])] =>
              BehaviorV2 (entryProgForBody prog 0) q
                (TerminalOut.returned
                  ⟨.adtVal 1 (.tuple [.adtVal 1 (.tuple [v])]), q.callerMem⟩)
            -- `Err(E::Zero)` breaks and returns `Err(E::Zero)`.
            | [.adtVal 1 (.tuple [.adtVal 0 (.tuple [])])] =>
              BehaviorV2 (entryProgForBody prog 0) q
                (TerminalOut.returned
                  ⟨.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]), q.callerMem⟩)
            | _ => False) ∧
      (∃ b, Trusted.MirSemantics.getElem? prog.bodies 1 = some b ∧
          b.identity = "rust-path-v1::opt" ∧
          ∀ q, ValidEntryArgsV2 b q →
            match q.args with
            -- `Some(v)` continues and returns `Some(v)`.
            | [.optionVal (some v)] =>
              BehaviorV2 (entryProgForBody prog 1) q
                (TerminalOut.returned ⟨.optionVal (some v), q.callerMem⟩)
            -- `None` breaks and returns `None`.
            | [.optionVal none] =>
              BehaviorV2 (entryProgForBody prog 1) q
                (TerminalOut.returned ⟨.optionVal none, q.callerMem⟩)
            | _ => False)
  }

end Spec
