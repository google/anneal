-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Ffi.HandleLifecycle
public import Anneal.Ffi.Mutf8
public import Anneal.Ffi.Pinning
public import Anneal.Ffi.UnwindCatch

-- Domain-scoped umbrella for zero-TCB Pass-1 foreign-boundary formal libraries:
-- unwind-catching outcome transformers, linear native handle lifecycles and
-- cross-TU registration invariants, demonic-`isCopy` buffer pinning and nested
-- critical-section confinement, and UTF-16 code-unit Modified UTF-8 validation
-- and encoding (excluding `Anneal.Ffi.Canaries`).
