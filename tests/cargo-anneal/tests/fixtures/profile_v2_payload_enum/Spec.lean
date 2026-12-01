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

/-- The value `checked(x)` returns for the `u32` argument `x = n`, as a
`Result<u32, E>` payload-enum value: variant `0` of `Result` is `Ok` and
variant `1` is `Err`; variant `0` of `E` is `Zero` and variant `1` is
`TooBig`. -/
def checkedResult (n : Nat) : Val :=
  if Nat.beq n 0 then
    -- `Err(E::Zero)`
    .adtVal 1 (.tuple [.adtVal 0 (.tuple [])])
  else if Nat.blt 100 n then
    -- `Err(E::TooBig(x))`
    .adtVal 1 (.tuple [.adtVal 1 (.tuple [u32Val n])])
  else
    -- `Ok(x + 1)`
    .adtVal 0 (.tuple [u32Val (n + 1)])

def specs : SpecsV2 :=
  {
    safety := fun _ _ => True
    property := fun prog =>
      (∃ b, Trusted.MirSemantics.getElem? prog.bodies 0 = some b ∧
          b.identity = "rust-path-v1::checked" ∧
          ∀ q, ValidEntryArgsV2 b q →
            match q.args with
            | [.scalar sv] =>
              BehaviorV2 (entryProgForBody prog 0) q
                (TerminalOut.returned
                  ⟨checkedResult sv.bits.toNat, q.callerMem⟩)
            | _ => False) ∧
      (∃ b, Trusted.MirSemantics.getElem? prog.bodies 1 = some b ∧
          b.identity = "rust-path-v1::payload" ∧
          ∀ q, ValidEntryArgsV2 b q →
            match q.args with
            -- `Ok(v)` returns `v`.
            | [.adtVal 0 (.tuple [v])] =>
              BehaviorV2 (entryProgForBody prog 1) q
                (TerminalOut.returned ⟨v, q.callerMem⟩)
            -- `Err(E::TooBig(v))` returns `v`.
            | [.adtVal 1 (.tuple [.adtVal 1 (.tuple [v])])] =>
              BehaviorV2 (entryProgForBody prog 1) q
                (TerminalOut.returned ⟨v, q.callerMem⟩)
            -- `Err(E::Zero)` returns `0`.
            | [.adtVal 1 (.tuple [.adtVal 0 (.tuple [])])] =>
              BehaviorV2 (entryProgForBody prog 1) q
                (TerminalOut.returned ⟨u32Val 0, q.callerMem⟩)
            | _ => False)
  }

end Spec
