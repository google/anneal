// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The attributes accept well-formed specifications and leave the annotated
//! items unchanged.

use anneal_spec_macros as anneal;

pub trait PointerMetadata {
    fn from_elem_count(elems: usize) -> Self;
    fn to_elem_count(self) -> usize;
}

impl PointerMetadata for usize {
    #[anneal::spec(ensures(|ret| ret == elems))]
    fn from_elem_count(elems: usize) -> usize {
        elems
    }

    #[anneal::spec(ensures(|count| count == self))]
    fn to_elem_count(self) -> usize {
        self
    }
}

#[anneal::pure]
fn nonzero(x: u32) -> bool {
    x != 0u32
}

#[anneal::spec(
    safety_requires(nonzero(d)),
    requires(n < 100u32),
    ensures(|q| math(q) * math(d) <= math(n)),
)]
unsafe fn div(n: u32, d: u32) -> u32 {
    n / d
}

#[anneal::spec(
    requires(len < usize::MAX),
    max_steps = 34 * len + 540,
    ensures(|r| r == len),
)]
fn bounded_id(len: usize) -> usize {
    len
}

#[anneal::spec(requires(false), may_diverge, may_unwind, vacuous_ok = "exercises the waiver")]
fn never_called() {}

#[anneal::spec]
fn bare_spec(x: u32) -> u32 {
    x
}

#[anneal::invariant(bounds: self.lo <= self.hi)]
#[anneal::model(card = singleton, vacuous_ok = "exercises model waiver")]
struct ModeledPair {
    lo: u32,
    hi: u32,
}

#[anneal::invariant(id_law: self.lo <= self.hi)]
trait ModeledTrait {
    #[anneal::model(footprint = |self| self)]
    fn width(&self) -> u32;
}

impl ModeledTrait for ModeledPair {
    fn width(&self) -> u32 {
        self.hi - self.lo
    }
}

#[anneal::assume_stub(reason = "exercises the inert external stub attribute")]
fn stubbed_helper(x: u32) -> u32 {
    x
}

#[anneal::spec(ensures(|ret| ret == (b >= b'0' && b <= b'9')))]
fn is_ascii_digit(b: u8) -> bool {
    b.is_ascii_digit()
}

#[anneal::spec(ensures(|ret| ret == (x as u32)))]
fn widen_u8(x: u8) -> u32 {
    x as u32
}

#[allow(dead_code)]
#[anneal::spec(may_panic)]
fn panic_sink() -> ! {
    panic!("sink")
}

#[test]
fn annotated_items_keep_their_behavior() {
    assert_eq!(<usize as PointerMetadata>::from_elem_count(7), 7);
    assert_eq!(7usize.to_elem_count(), 7);
    assert!(nonzero(3));
    // SAFETY: `d` is nonzero.
    assert_eq!(unsafe { div(9, 4) }, 2);
    assert_eq!(bounded_id(12), 12);
    assert_eq!(bare_spec(5), 5);
    assert_eq!(ModeledPair { lo: 1, hi: 4 }.width(), 3);
    assert!(is_ascii_digit(b'5'));
    assert!(!is_ascii_digit(b'a'));
    assert_eq!(widen_u8(42), 42);
    assert_eq!(stubbed_helper(11), 11);
    never_called();
}
