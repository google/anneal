-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.WeakMem.ViewModel
public import Anneal.WeakMem.VProp
public import Anneal.WeakMem.FenceModalities
public import Anneal.WeakMem.MustRelease
public import Anneal.WeakMem.Protocols
public import Anneal.WeakMem.ConcurrentContract
public import Anneal.WeakMem.ProtoDenseModel
public import Anneal.WeakMem.MutexSpec

public section

/-!
# Model-Parametric Weak-Memory Logic (`Anneal.WeakMem`)

Umbrella export for `Anneal.WeakMem.ViewModel`, `VProp`, `FenceModalities`,
`MustRelease`, `Protocols`, `ConcurrentContract`, `ProtoDenseModel`, and
`MutexSpec` (`0` `Trusted.*` imports).

`Anneal.WeakMem.MutexSpec.Canaries` is decoupled from this runtime umbrella
and audited standalone by Pass-1 `anneal-audit`.
-/
