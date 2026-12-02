// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

/// A hand-written `Clone`, so `W` is not `TrivialClone`.
pub struct W(pub u32);

impl Clone for W {
    fn clone(&self) -> W {
        W(self.0)
    }
}

pub fn dup(b: &Box<W>) -> Box<W> {
    b.clone()
}
