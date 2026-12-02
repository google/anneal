// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! A `Vec` of payload-enum elements, borrowed as a slice. Both variants leave
//! padding: bytes 2..4 of `A` and bytes 4..8 of `B`.

pub enum E {
    A(u32),
    B(u16),
}

pub fn count(v: &Vec<E>) -> usize {
    let s: &[E] = v;
    s.len()
}
