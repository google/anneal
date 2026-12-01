// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! A self-recursive struct shaped like a no_std eBPF verifier crate's
//! `MemoryId`, which links to its parent through `Option<Box<Self>>`.

pub struct Node {
    pub id: u64,
    pub parent: Option<Box<Node>>,
}

pub fn root() -> Node {
    Node { id: 7, parent: None }
}
