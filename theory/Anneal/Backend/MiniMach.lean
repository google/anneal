-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Backend.MiniMach.Core
public import Anneal.Backend.MiniMach.Relax
public import Anneal.Backend.MiniMach.ObjCodec
public import Anneal.Backend.MiniMach.Reloc

public section

/-!
# Umbrella Export for `Anneal.Backend.MiniMach`

Re-exports the four Pass-1-pure machine-IR, branch-relaxation, prefix-free
codec, and multi-format relocation modules:

- `Anneal.Backend.MiniMach.Core`: ISA-parameterized 4-form machine IR, layout
  offset calculation, and `BranchSize`-invariant operational semantics.
- `Anneal.Backend.MiniMach.Relax`: monotone fixed-point branch relaxation,
  bounded termination, and execution-semantics preservation.
- `Anneal.Backend.MiniMach.ObjCodec`: prefix-free instruction stream codec
  round-trip and synthetic length-matched x86-64 variable-length / AArch64
  fixed-width model codec instances.
- `Anneal.Backend.MiniMach.Reloc`: ELF64, Mach-O, and COFF relocation range
  verification, two's-complement round-trip, and disjoint byte-image patching.
-/

end
