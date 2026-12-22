// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `#![no_std]` `anneal` facade macros and `spec`
//! feature attribute syntax under strict `clippy -D warnings`.

#![no_std]
#![forbid(unsafe_code)]
#![allow(unknown_lints, unexpected_cfgs)]

use core::cmp::Ordering;

// Expand `anneal::*` and `::anneal::*` hint macros inside `const fn` with
// nested loops, `by { ... }` blocks, and spec-only tokens.
#[cfg_attr(anneal, anneal::pure)]
const fn const_nested_sum(n: u32, m: u32) -> u32 {
    anneal::snapshot!(n0 = n@);
    ::anneal::snapshot!(sum0 = math(n + m));
    let mut acc = 0u32;
    let mut i = 0u32;
    while i < n {
        anneal::loop_invariant!(
            i <= n && (i < n ==> acc <= i * m),
            decreases: (n - i, m),
        );
        let mut j = 0u32;
        while j < m {
            ::anneal::loop_invariant!(
                j <= m && ((i == 0) <==> (acc == j)),
                decreases: (n - i, m - j),
                lean: "fun _ _ _ => True",
            );
            acc += 1;
            j += 1;
        }
        i += 1;
    }
    anneal::proof_assert!(
        forall(|k: u64| k >= 0) && exists(|k: u64| k == n),
        by {
            anneal::snapshot!(done = acc@);
            ::anneal::proof_assert!(math(acc) == math(n) * math(m));
        },
    );
    acc
}

const CONST_NESTED_RESULT: u32 = const_nested_sum(3, 4);
const CONST_BLOCK_RESULT: u32 = {
    anneal::proof_assert!(
        (CONST_NESTED_RESULT == 12) ==> exists(|k: u64| k == 12),
        lean: "fun _ _ _ => True",
    );
    const_nested_sum(2, 5) + 1
};

// Expand hint macros inside a generic function with `match` arm blocks.
fn generic_max_or<T: Ord + Copy>(items: &[T], init: T) -> T {
    let mut best = init;
    let mut idx = 0usize;
    ::anneal::snapshot!(best0 = best@);
    while idx < items.len() {
        anneal::loop_invariant!(idx <= items.len(), decreases: (items.len() - idx, 0usize));
        match items[idx].cmp(&best) {
            Ordering::Greater => {
                anneal::proof_assert!(
                    math(idx) < math(items.len()),
                    by {
                        anneal::proof_assert!(forall(|k: u64| k >= 0));
                    },
                );
                best = items[idx];
            }
            Ordering::Less | Ordering::Equal => {
                ::anneal::proof_assert!(
                    (idx < items.len()) ==> (best == best),
                );
            }
        }
        idx += 1;
    }
    anneal::proof_assert!((items.is_empty() <==> (idx == 0)) && idx == items.len());
    best
}

#[cfg_attr(anneal, anneal::invariant(bounded: self.count <= self.cap))]
#[cfg_attr(anneal, anneal::model(card = singleton))]
struct BoundedGauge {
    count: u32,
    cap: u32,
}

impl BoundedGauge {
    #[cfg_attr(anneal, anneal::pure)]
    const fn new(cap: u32) -> Self {
        ::anneal::proof_assert!(cap == cap);
        Self { count: 0, cap }
    }

    #[cfg_attr(
        anneal,
        anneal::spec(
            requires(delta <= 100),
            ensures(|r| r <= self.cap),
        )
    )]
    fn advance(&mut self, delta: u32) -> u32 {
        let next = self.count.saturating_add(delta);
        match next.cmp(&self.cap) {
            Ordering::Greater => {
                anneal::proof_assert!(
                    next > self.cap,
                    by {
                        anneal::snapshot!(capped = self.cap@);
                        ::anneal::proof_assert!(math(self.cap) <= math(next));
                    },
                );
                self.count = self.cap;
            }
            Ordering::Less | Ordering::Equal => {
                ::anneal::proof_assert!(next <= self.cap);
                self.count = next;
            }
        }
        self.count
    }
}

#[cfg_attr(anneal, anneal::invariant(self.read_at(0) <= u32::MAX))]
trait GaugeOps {
    #[cfg_attr(anneal, anneal::model(footprint = |self, idx| self))]
    fn read_at(&self, idx: usize) -> u32;
}

impl GaugeOps for BoundedGauge {
    fn read_at(&self, idx: usize) -> u32 {
        let out = self.count.saturating_add(idx as u32);
        anneal::snapshot!(out0 = out@);
        anneal::proof_assert!(out >= self.count);
        out
    }
}

#[cfg_attr(anneal, anneal::assume_stub(reason = "cfg_attr stub parity check"))]
fn cfg_stub_identity(x: u32) -> u32 {
    ::anneal::proof_assert!(x == x);
    x
}

#[cfg(feature = "spec")]
#[anneal::spec]
fn attr_bare_spec(x: u32) -> u32 {
    x + 2
}

#[cfg(feature = "spec")]
#[::anneal::spec(may_panic)]
fn attr_may_panic(x: u32) -> u32 {
    x.saturating_add(1)
}

#[cfg(feature = "spec")]
#[anneal::spec(may_unwind, may_diverge)]
fn attr_unwind_diverge(x: u32) -> u32 {
    x
}

#[cfg(feature = "spec")]
#[anneal::spec(
    safety_requires(x > 0),
    requires(x < 1000),
    max_steps = 16 * x + 8,
    ensures(|r| r == x + 1),
)]
fn attr_safety_and_max_steps(x: u32) -> u32 {
    x + 1
}

#[cfg(feature = "spec")]
#[anneal::spec(
    requires(false),
    vacuous_ok = "exercises spec vacuous_ok waiver",
    instantiate = [["u8"], ["u32", "bool"]],
)]
fn attr_vacuous_and_instantiate(x: u32) -> u32 {
    x
}

#[cfg(feature = "spec")]
#[anneal::pure]
const fn attr_pure_double(x: u32) -> u32 {
    x * 2
}

#[cfg(feature = "spec")]
#[anneal::assume_stub(reason = "spec feature assume_stub exercise")]
fn attr_assume_stub_generic<T: Copy>(v: T) -> T {
    v
}

#[cfg(feature = "spec")]
#[anneal::invariant(self.lo <= self.hi)]
#[anneal::invariant(u8_nonempty: u8::MAX > 0)]
#[anneal::model(
    ty = fn(u8, u16) -> PairMap<u8, u16>,
    fields = (lo, hi),
    decode = |a, b| Codec::<u16, u32>::decode(a, b),
    decode_opt = |x| Some(x),
    card = singleton,
    vacuous_ok = "exercises model syntax matrix",
)]
struct CheckedRange {
    lo: u32,
    hi: u32,
}

#[cfg(feature = "spec")]
#[anneal::invariant(u8::MAX > 0)]
#[anneal::invariant(nonneg: matches!(self.weight(), 0..=u32::MAX))]
enum CheckedScale {
    Low(u32),
    High(u32),
}

#[cfg(feature = "spec")]
#[anneal::invariant(self.span_at(0) <= u32::MAX)]
#[anneal::invariant(nonneg_span: self.span_at(0) >= 0)]
trait CheckedSpan {
    #[anneal::model(footprint = |self, idx| self)]
    fn span_at(&self, idx: u32) -> u32;

    #[anneal::model(footprint = || 0u32)]
    fn zero_footprint(&self) -> u32;
}

#[cfg(feature = "spec")]
impl CheckedRange {
    #[anneal::pure]
    fn width(&self) -> u32 {
        self.hi - self.lo
    }
}

#[cfg(feature = "spec")]
impl CheckedSpan for CheckedRange {
    fn span_at(&self, idx: u32) -> u32 {
        self.width().saturating_add(idx)
    }

    fn zero_footprint(&self) -> u32 {
        self.lo
    }
}

#[cfg(feature = "spec")]
impl CheckedScale {
    #[anneal::spec(ensures(|r| r >= 0))]
    fn weight(&self) -> u32 {
        match *self {
            CheckedScale::Low(v) => v,
            CheckedScale::High(v) => v * 2,
        }
    }
}

#[test]
fn facade_macros_expand_cleanly_in_no_std_contexts() {
    assert_eq!(CONST_NESTED_RESULT, 12);
    assert_eq!(CONST_BLOCK_RESULT, 11);
    assert_eq!(const_nested_sum(0, 5), 0);

    let nums = [3u32, 9, 2, 7];
    assert_eq!(generic_max_or(&nums, 0), 9);
    assert_eq!(generic_max_or(&[], 42u16), 42);

    let mut gauge = BoundedGauge::new(10);
    assert_eq!(gauge.advance(4), 4);
    assert_eq!(gauge.advance(9), 10);
    assert_eq!(gauge.read_at(3), 13);
    assert_eq!(cfg_stub_identity(77), 77);
}

#[cfg(feature = "spec")]
#[test]
fn spec_feature_attributes_preserve_runtime_behavior() {
    assert_eq!(attr_bare_spec(5), 7);
    assert_eq!(attr_may_panic(9), 10);
    assert_eq!(attr_unwind_diverge(13), 13);
    assert_eq!(attr_safety_and_max_steps(10), 11);
    assert_eq!(attr_vacuous_and_instantiate(6), 6);
    assert_eq!(attr_pure_double(8), 16);
    assert_eq!(attr_assume_stub_generic(21u16), 21);

    let range = CheckedRange { lo: 3, hi: 9 };
    assert_eq!(range.width(), 6);
    assert_eq!(range.span_at(2), 8);
    assert_eq!(range.zero_footprint(), 3);

    let low = CheckedScale::Low(4);
    let high = CheckedScale::High(4);
    assert_eq!(low.weight(), 4);
    assert_eq!(high.weight(), 8);
}
