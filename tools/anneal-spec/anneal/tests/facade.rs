// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for the zero-dependency `#![no_std]` `anneal` facade crate under
//! default `features = []`.

#![no_std]
#![allow(unknown_lints, unexpected_cfgs)]

pub fn count_with_hints(n: u32) -> u32 {
    let mut i = 0u32;
    anneal::snapshot!(n0 = n@);
    while i < n {
        anneal::loop_invariant!(i <= n, decreases: n - i);
        i += 1;
    }
    anneal::proof_assert!(i == n);
    anneal::proof_assert!(i == n, by {
        anneal::proof_assert!(i <= n);
    });
    i
}

#[cfg_attr(anneal, anneal::invariant(bounds: self.lo <= self.hi))]
pub struct Pair {
    pub lo: u32,
    pub hi: u32,
}

#[cfg_attr(anneal, anneal::spec)]
pub fn zero_arg_spec_id(x: u32) -> u32 {
    x
}

#[cfg_attr(anneal, anneal::spec(ensures(|r| r == x)))]
pub fn id_with_cfg_attr(x: u32) -> u32 {
    x
}

#[cfg_attr(anneal, anneal::invariant(roundtrip: self.lo <= self.hi))]
pub trait SampleTrait {
    #[cfg_attr(anneal, anneal::model(footprint = |self| self))]
    fn sample_len(&self) -> u32;
}

#[cfg(feature = "spec")]
#[anneal::invariant(bounds: self.lo <= self.hi)]
#[anneal::model(card = singleton, vacuous_ok = "facade model waiver check")]
pub struct CheckedPair {
    pub lo: u32,
    pub hi: u32,
}

#[cfg(feature = "spec")]
#[anneal::pure]
pub fn checked_pure_inc(x: u32) -> u32 {
    x + 1
}

#[cfg(feature = "spec")]
#[anneal::spec]
pub fn checked_zero_arg(x: u32) -> u32 {
    x
}

#[cfg(feature = "spec")]
#[anneal::spec(ensures(|r| r == x), vacuous_ok = "facade spec waiver check")]
pub fn checked_id(x: u32) -> u32 {
    x
}

#[cfg_attr(anneal, anneal::assume_stub(reason = "facade integration check"))]
pub fn assumed_stub_cfg_attr(x: u32) -> u32 {
    x
}

#[cfg(feature = "spec")]
#[anneal::assume_stub(reason = "facade spec feature check")]
pub fn assumed_stub_spec_attr(x: u32) -> u32 {
    x
}

#[test]
fn facade_hints_compile_and_preserve_behavior() {
    assert_eq!(count_with_hints(5), 5);
    assert_eq!(zero_arg_spec_id(9), 9);
    assert_eq!(id_with_cfg_attr(42), 42);
    assert_eq!(assumed_stub_cfg_attr(11), 11);
    let p = Pair { lo: 1, hi: 2 };
    assert_eq!(p.lo + p.hi, 3);
    #[cfg(feature = "spec")]
    {
        assert_eq!(checked_pure_inc(3), 4);
        assert_eq!(checked_zero_arg(4), 4);
        assert_eq!(checked_id(7), 7);
        assert_eq!(assumed_stub_spec_attr(12), 12);
        let cp = CheckedPair { lo: 2, hi: 3 };
        assert_eq!(cp.lo + cp.hi, 5);
    }
}
