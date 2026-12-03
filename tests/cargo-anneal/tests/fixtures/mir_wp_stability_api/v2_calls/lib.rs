// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

pub struct Wrap(pub u32);

impl Clone for Wrap {
    fn clone(&self) -> Wrap {
        Wrap(self.0)
    }
}

impl PartialEq for Wrap {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

pub fn eq_ref(a: &Wrap, b: &Wrap) -> bool {
    a == b
}

pub fn ne_val(a: Wrap, b: Wrap) -> bool {
    a != b
}

pub fn eq_direct(a: &Wrap, b: &Wrap) -> bool {
    Wrap::eq(a, b)
}

pub fn dup_box(b: &Box<Wrap>) -> Box<Wrap> {
    b.clone()
}

pub fn checked_sum_or_abort(a: u64, b: u64) -> u64 {
    assert!(a <= u64::MAX - b);
    a.wrapping_add(b)
}
