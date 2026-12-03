-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.IsaCore.Core
public import Anneal.IsaCore.X86_64
public import Anneal.IsaCore.AArch64
public import Anneal.IsaCore.Riscv64
public import Anneal.IsaCore.I686

public section

/-!
# Umbrella Export for `Anneal.IsaCore`

Re-exports the Pass-1-pure, license-clean (`BSD-3` / `Apache-2.0` / `MIT`)
parametric ISA specification core and concrete architectural slices:

- `Anneal.IsaCore.Core`: `EffectTree` (`FreeM`), `MemHandler`, `seqMemHandler`
  with LL/SC reservation tracking, `OpDesc` / `DescCoherent`, `MaskAlgebra`,
  `IsaSpec`, `silicon_safe_of_hardwareRefines_and_softwareSafe`,
  `hw_leak_ni_of_dualChoiceLeakNI`, and `PrefixUniqueDecode`.
- `Anneal.IsaCore.X86_64`: x86-64 decoder (`PrefixUniqueDecode`), 6-bit
  `RFlags` `MaskAlgebra`, atomics (`LOCK XADD`/`CMPXCHG`/`XCHG`, fences), and
  SSE2 128-bit SIMD.
- `Anneal.IsaCore.AArch64`: AArch64 (`+lse`, `+neon`) decoder
  (`PrefixUniqueDecode`), `XZR`/`SP` discipline, 4-bit `NZCV` `MaskAlgebra`,
  LL/SC + LSE atomics (`LDAXR`/`STLXR`/`LDADDAL`/`CASAL`, `DMB`/`DSB`/`ISB`),
  and NEON 128-bit SIMD.
- `Anneal.IsaCore.Riscv64`: mixed 16/32-bit `RV64IMA`+`RVC` decoder
  (`PrefixUniqueDecode`), `x0` hardwired-zero invariant, and `A`-extension
  atomics (`LR.D`/`SC.D`/`AMOADD.D`/`AMOSWAP.D`, `FENCE`/`FENCE.I`).
- `Anneal.IsaCore.I686`: 32-bit `i686` (`+x87,+sse2`) decoder
  (`PrefixUniqueDecode`), non-natural 4-byte `i64`/`f64` ABI alignment
  contract, 32/64-bit atomics (`LOCK CMPXCHG8B`), and SSE2 128-bit SIMD.
-/

end
