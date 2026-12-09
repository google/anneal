-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def uncheckedSubIdentity : String := "rust-path-v1::unchecked_sub_u64"

def uncheckedSubSafety (args : List Val) : Prop :=
  match args with
  | [.scalar lhs, .scalar rhs] => rhs.bits.toNat ≤ lhs.bits.toNat
  | _ => False

def safetyPre (identity : String) (args : List Val) : Prop :=
  if identity = uncheckedSubIdentity then uncheckedSubSafety args else False

noncomputable def uncheckedSubPost (program : Program) : Prop :=
  match Trusted.MirSemantics.getElem? program.bodies 0 with
  | none => False
  | some body =>
    ∀ (args : List Val),
      ValidEntryArgs body args →
      uncheckedSubSafety args →
      match args with
      | [.scalar lhs, .scalar rhs] =>
        let expected : TerminalOut :=
          .returned
            ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (lhs.bits.toNat - rhs.bits.toNat)⟩, ⟨[]⟩⟩
        let entry := entryProgForBody program 0
        SatisfiesPost entry { args := args } (fun out => out = expected) ∧
          (¬ Diverges entry { args := args }) ∧ Behavior entry { args := args } expected
      | _ => False

noncomputable def specs : Specs := ⟨safetyPre, uncheckedSubPost⟩

end Spec

end
