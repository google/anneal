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

/-- `first::<u8>` returns its first argument; its no-drop-glue `drop(_2)`
elides to `goto` during capture, keeping the body in Profile v1. -/
def firstPost (p : Program) : Prop :=
  ∃ body, p.bodies = [body] ∧
    ∀ b0 b1 : BitVec 128,
      truncateBits .i8 b0 = b0 →
      truncateBits .i8 b1 = b1 →
      Behavior (entryProgForBody p 0)
        { args := [.scalar ⟨.i8, false, b0⟩, .scalar ⟨.i8, false, b1⟩] }
        (.returned ⟨.scalar ⟨.i8, false, b0⟩, ⟨[]⟩⟩)

def specs : Specs := ⟨fun _ _ => True, firstPost⟩

end Spec
