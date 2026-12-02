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

/-- Structural equality of two `[u8; N]` values, as
`<[u8; N] as PartialEq>::eq` computes it. -/
noncomputable def arrayBytesEq (a b : List Val) : Bool :=
  match valEqListWith (arrayValEqV2 (.int .i8 false)) a b with
  | .ok r => r
  | .error _ => false

/-- `digests_same(a, b)` (`a == b` on `&Digest`, which `core` forwards to
`<Digest as PartialEq>::eq(*a, *b)`) returns `true` exactly when the digests'
byte arrays are equal. -/
def digestsSamePost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr pa, .ptr pb] =>
        match pa.allocId, pb.allocId with
        | some aa, some ab =>
          ∃ a b : List Val,
            loadIndirectV2 (entryMemoryWithCaller q.callerMem)
              (.array (.int .i8 false) 4) ⟨aa, pa.offsetBytes.toNat⟩ =
                .ok (some (.array a)) ∧
            loadIndirectV2 (entryMemoryWithCaller q.callerMem)
              (.array (.int .i8 false) 4) ⟨ab, pb.offsetBytes.toNat⟩ =
                .ok (some (.array b)) ∧
            BehaviorV2 (entryProgForBody p 0) q
              (TerminalOut.returned ⟨.bool (arrayBytesEq a b), q.callerMem⟩)
        | _, _ => False
      | _ => False

/-- The derived `<Digest as PartialEq>::eq(a, b)` returns `true` exactly when
the digests' byte arrays are equal. -/
def digestEqPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 1 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr pa, .ptr pb] =>
        match pa.allocId, pb.allocId with
        | some aa, some ab =>
          ∃ a b : List Val,
            loadIndirectV2 (entryMemoryWithCaller q.callerMem)
              (.array (.int .i8 false) 4) ⟨aa, pa.offsetBytes.toNat⟩ =
                .ok (some (.array a)) ∧
            loadIndirectV2 (entryMemoryWithCaller q.callerMem)
              (.array (.int .i8 false) 4) ⟨ab, pb.offsetBytes.toNat⟩ =
                .ok (some (.array b)) ∧
            BehaviorV2 (entryProgForBody p 1) q
              (TerminalOut.returned ⟨.bool (arrayBytesEq a b), q.callerMem⟩)
        | _, _ => False
      | _ => False

def property (p : Program) : Prop :=
  digestsSamePost p ∧ digestEqPost p

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
