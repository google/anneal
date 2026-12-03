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

/-- Profile v1 specification for `wrap_add_u8(a, b)`: matches
`a.wrapping_add(b)` for every valid 8-bit unsigned integer pair. -/
def wrapAddU8Spec (program : Program) : Prop :=
  ∃ body, program.bodies = [body] ∧
    ∀ b₁ b₂ : BitVec 128,
      truncateBits .i8 b₁ = b₁ →
      truncateBits .i8 b₂ = b₂ →
      Behavior (entryProgForBody program 0)
        { args := [.scalar ⟨.i8, false, b₁⟩, .scalar ⟨.i8, false, b₂⟩] }
        (.returned
          ⟨.scalar ⟨.i8, false,
            truncateBits .i8
              (bvOfInt 128
                (decodeScalar ⟨.i8, false, b₁⟩ +
                 decodeScalar ⟨.i8, false, b₂⟩))⟩, ⟨[]⟩⟩)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := wrapAddU8Spec }

end Spec

end
