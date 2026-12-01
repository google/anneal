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

/-- `make_bad` returns variant `1` (`Status::Bad`) of a fieldless enum whose
discriminants are `[3, 7]`, and `make_only` returns variant `0` of the
1-variant zero-sized `Single`. A fieldless enum value `Val.enumVal ety vi`
names its variant by index; `ety.discriminants` gives each variant's tag. -/
def specs : SpecsV2 :=
  {
    safety := fun _ _ => True
    property := fun prog =>
      (∃ b, Trusted.MirSemantics.getElem? prog.bodies 0 = some b ∧
          b.identity = "rust-path-v1::make_bad" ∧
          ∃ ety : EnumTy, ety.discriminants = [3, 7] ∧
            ety.tagRepr = .scalar .i8 false ∧
            ∀ q, ValidEntryArgsV2 b q →
              BehaviorV2 (entryProgForBody prog 0) q
                (TerminalOut.returned ⟨.enumVal ety 1, q.callerMem⟩)) ∧
      (∃ b, Trusted.MirSemantics.getElem? prog.bodies 1 = some b ∧
          b.identity = "rust-path-v1::make_only" ∧
          ∃ ety : EnumTy, ety.tagRepr = .zeroSized ∧
            ∀ q, ValidEntryArgsV2 b q →
              BehaviorV2 (entryProgForBody prog 1) q
                (TerminalOut.returned ⟨.enumVal ety 0, q.callerMem⟩))
  }

end Spec
