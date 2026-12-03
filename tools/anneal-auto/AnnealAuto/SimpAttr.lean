-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean

/-!
# `@[anneal_simp]` Simp Attribute Registration (`AnnealAuto.SimpAttr`)

Declares the `@[anneal_simp]` attribute in a dedicated module so downstream
modules (including `AnnealAuto`) can register constructive, `{propext}`-only
simplification lemmas and invoke `simp only [anneal_simp]`.
-/

register_simp_attr anneal_simp
