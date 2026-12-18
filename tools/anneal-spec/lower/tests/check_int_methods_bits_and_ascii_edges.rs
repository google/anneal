// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for integer methods, `ascii_class`, `saturate`, SWAR
//! bitops, and `saturating_neg` in `anneal_spec_lower::check`.

#![forbid(unsafe_code)]

use anneal_spec_lower::{lower, Source};

const ARITY_ERR: &str = "E_ANNEAL_SPEC_ARITY";
const TYPE_ERR: &str = "E_ANNEAL_SPEC_TYPE_MISMATCH";
const UNSUP_ERR: &str = "E_ANNEAL_SPEC_UNSUPPORTED_EXPR";
const DIV_ERR: &str = "E_ANNEAL_UNGUARDED_SPEC_DIV";
const LOG_ERR: &str = "E_ANNEAL_UNGUARDED_SPEC_LOG";
const OVF_ERR: &str = "E_ANNEAL_UNGUARDED_SPEC_OVERFLOW";
const AMB_ERR: &str = "E_ANNEAL_AMBIGUOUS_SPEC_ARITH";
const RANGE_ERR: &str = "E_ANNEAL_SPEC_LITERAL_RANGE";

fn lower_ok(body: &str) -> String {
    let text = format!("external_spec! {{\n{body}\n}}");
    let sources = [Source { label: "spec.rs".into(), text, module: Vec::new() }];
    match lower(&sources) {
        Ok(lowered) => lowered.spec_lean,
        Err(errs) => panic!("expected lowering to succeed:\n{}", errs[0].render(&sources)),
    }
}

fn expect_err(body: &str, code: &str, msg: &str, helps: &[&str]) -> String {
    let text = format!("external_spec! {{\n{body}\n}}");
    let sources = [Source { label: "spec.rs".into(), text, module: Vec::new() }];
    let errs = match lower(&sources) {
        Ok(l) => panic!("expected {code}, got:\n{}", l.spec_lean),
        Err(e) => e,
    };
    let d = &errs[0].diag;
    let rendered = errs[0].render(&sources);
    assert_eq!(d.code, code, "{rendered}");
    assert!(d.message.contains(msg), "missing `{msg}` in `{}`", d.message);
    for h in helps {
        let got = d.help.as_deref().unwrap_or("");
        assert!(got.contains(h), "missing help `{h}` in `{got}`");
    }
    rendered
}

fn assert_has(haystack: &str, needle: &str) {
    assert!(haystack.contains(needle), "missing `{needle}` in:\n{haystack}");
}

#[test]
fn ascii_classes_case_conversion_and_clamp_bounds_edges() {
    let lean = lower_ok(
        "
        #[spec(total,
            requires(
                a.is_ascii()
                && a.is_ascii_alphabetic()
                && a.is_ascii_uppercase()
                && a.is_ascii_lowercase()
                && a.is_ascii_alphanumeric()
                && a.is_ascii_digit()
                && a.is_ascii_hexdigit()
                && a.is_ascii_punctuation()
                && a.is_ascii_graphic()
                && a.is_ascii_whitespace()
                && a.is_ascii_control()
            ),
            ensures(|r| r == a.to_ascii_uppercase() && a.to_ascii_lowercase() <= 255u8)
        )]
        fn ascii_all(a: u8) -> u8;

        #[spec(total, ensures(|r|
            math(r) == math(a.min(b)) + math(a.max(10u8)) + math(a.clamp(2, 5)) + 1
                && math(s.clamp(-3, 2)) >= -3
                && a.clamp(1u8, 4) <= 4
        ))]
        fn minmax_clamp(a: u8, b: u8, s: i8) -> u8;
        ",
    );
    // Single-range predicate omits outer parens; multi-range keeps them.
    let le = "\u{2264}";
    let or = "\u{2228}";
    let la = "\u{00ab}";
    let ra = "\u{00bb}";
    assert_has(
        &lean,
        &format!("; (0 : Int) {le} {la}ascii{ra} \u{2227} {la}ascii{ra} {le} (127 : Int))"),
    );
    assert_has(&lean, &format!("(33 : Int) {le} {la}ascii{ra} \u{2227} {la}ascii{ra} {le} (47"));
    assert_has(&lean, &format!("({la}ascii{ra} = (9 : Int)) {or} ({la}ascii{ra} = (10 : Int))"));
    assert_has(&lean, &format!("({la}ascii{ra} = (12 : Int)) {or} ({la}ascii{ra} = (13 : Int))"));
    assert_has(&lean, &format!("({la}ascii{ra} = (32 : Int))"));
    assert_has(&lean, &format!("(123 : Int) {le} {la}ascii{ra}"));
    assert_has(&lean, &format!("{la}ascii{ra} = (127 : Int)"));
    assert_has(&lean, &format!("{la}ascii{ra} - (32 : Int)"));
    assert_has(&lean, &format!("{la}ascii{ra} + (32 : Int)"));
    assert_has(&lean, "(Min.min (Max.max");
    assert_has(&lean, "(Int.neg 3)");

    // ASCII receiver, arity, and clamp diagnostics (message + help + span).
    expect_err(
        "#[spec(requires(w.is_ascii_digit()))] fn f(w: u16);",
        TYPE_ERR,
        "`is_ascii_digit` needs a `u8`, found `u16`",
        &["Rust defines `is_ascii_digit` on `u8` but not on other integer types"],
    );
    expect_err(
        "#[spec(requires(a.is_ascii(1u8)))] fn f(a: u8);",
        ARITY_ERR,
        "`.is_ascii()` takes 0 argument(s), but 1 were given",
        &[],
    );
    expect_err(
        "#[spec(ensures(|r| r == a.clamp(1u8)))] fn f(a: u8) -> u8;",
        ARITY_ERR,
        "`.clamp()` takes 2 argument(s), but 1 were given",
        &[],
    );
    let r_clamp_hi = expect_err(
        "#[spec(ensures(|r| r == a.clamp(1u8, true)))] fn f(a: u8) -> u8;",
        TYPE_ERR,
        "expected `u8`, found `bool`",
        &[],
    );
    assert!(r_clamp_hi.contains("^^^^") && !r_clamp_hi.contains("^^^^^"), "{r_clamp_hi}");
    let clamp_helps = &["clamp to constant bounds", "x.max(lo).min(hi)", "whenever `lo <= hi`"];
    expect_err(
        "#[spec(ensures(|r| r == a.clamp(lo, 5u8)))] fn f(a: u8, lo: u8) -> u8;",
        AMB_ERR,
        "bounds that are not constants",
        clamp_helps,
    );
    expect_err(
        "#[spec(ensures(|r| r == a.clamp(1u8, hi)))] fn f(a: u8, hi: u8) -> u8;",
        AMB_ERR,
        "bounds that are not constants",
        clamp_helps,
    );
    expect_err(
        "#[spec(ensures(|r| r == a.clamp(1u8, if c { 4 } else { 6 })))]
         fn f(a: u8, c: bool) -> u8;",
        AMB_ERR,
        "bounds that are not constants",
        clamp_helps,
    );
    expect_err(
        "#[spec(ensures(|r| r == a.clamp(5u8, 2u8)))] fn f(a: u8) -> u8;",
        RANGE_ERR,
        "are out of order, so Rust panics",
        &[],
    );
    expect_err(
        "#[spec(ensures(|r| r == s.clamp(2i8, -3i8)))] fn f(s: i8) -> i8;",
        RANGE_ERR,
        "`2` and `-3` are out of order",
        &[],
    );
}

#[test]
fn div_multiple_power_of_two_sign_abs_cast_and_rotate_edges() {
    let lean = lower_ok(
        "
        #[spec(total,
            requires(
                x.is_power_of_two()
                && x.is_multiple_of(3u8)
                && x <= 250u8 && z <= 128u8
                && y <= 100u8 && d != 0u8 && d <= 8u8
                && s.is_positive()
                && !n.is_negative()
            ),
            ensures(|r|
                r == x.next_multiple_of(10u8)
                && y.next_multiple_of(d) <= 107u8
                && math(y.div_ceil(d)) + 1 >= 1
                && z.next_power_of_two() >= 1u8
                && (0u8).next_power_of_two() == 1u8
                && s.ilog2() <= 7u32
                && x.rotate_left(if c { 1 } else { 2 }) <= 255u8
                && s.rotate_right(3u32) >= -128i8
                && s.signum() >= -1i8
                && s.unsigned_abs() == x
                && s.saturating_abs() >= 0i8
                && s.wrapping_abs() >= -128i8
                && x.cast_signed() == s
                && s.cast_unsigned() == x
            )
        )]
        fn ops(x: u8, y: u8, z: u8, d: u8, s: i8, n: i8, c: bool) -> u8;
        ",
    );
    let (la, ra) = ("\u{00ab}", "\u{00bb}");
    assert_has(&lean, &format!("0 < {la}power_of_two{ra}"));
    assert_has(&lean, &format!("{la}power_of_two{ra} &&& ({la}power_of_two{ra} - 1) = 0"));
    assert_has(&lean, "Trusted.MirSemantics.intTmod");
    assert_has(
        &lean,
        &format!("Trusted.MirSemantics.intTdiv ({la}n{ra} + {la}d{ra} - 1) {la}d{ra}"),
    );
    assert_has(&lean, &format!("if Trusted.MirSemantics.intTmod {la}n{ra} {la}d{ra} = (0 : Int)"));
    assert_has(&lean, "1 <<< (");
    assert_has(
        &lean,
        &format!("({la}x{ra} <<< {la}k{ra} ||| {la}x{ra} >>> (8 - {la}k{ra})) % 256"),
    );
    assert_has(
        &lean,
        &format!("({la}x{ra} >>> {la}k{ra} ||| {la}x{ra} <<< (8 - {la}k{ra})) % 256"),
    );
    assert_has(&lean, "then (1 : Int) else if");
    assert_has(&lean, "(Int.neg 1) else (0 : Int)");
    assert_has(&lean, "(Int.ofNat (Int.natAbs");
    assert_has(&lean, "(Min.min (Int.ofNat (Int.natAbs");
    assert_has(&lean, "(127 : Int)");

    expect_err(
        "#[spec(requires(s.is_power_of_two()))] fn f(s: i8);",
        TYPE_ERR,
        "`is_power_of_two` needs an unsigned integer, found `i8`",
        &["Rust defines `is_power_of_two` only on unsigned integer types"],
    );
    expect_err(
        "#[spec(ensures(|r| r == x.div_ceil(d)))] fn f(x: u8, d: u8) -> u8;",
        DIV_ERR,
        "the divisor of `div_ceil` may be zero",
        &["guard it, e.g. `d != 0 ==> a.div_ceil(d) == ...`"],
    );
    expect_err(
        "#[spec(ensures(|r| r == x.next_multiple_of(0u8)))] fn f(x: u8) -> u8;",
        DIV_ERR,
        "the divisor of `next_multiple_of` may be zero",
        &["guard it, e.g. `d != 0 ==> a.next_multiple_of(d) == ...`"],
    );
    expect_err(
        "#[spec(requires(d != 0u8 && x.next_multiple_of(d) <= 255u8))] fn f(x: u8, d: u8);",
        OVF_ERR,
        "the result of `next_multiple_of` may overflow `u8`",
        &["bound the operands so that the result fits, e.g. `x <= 100 ==> x.next_multiple_of(8)"],
    );
    expect_err(
        "#[spec(requires(x <= 251u8 && x.next_multiple_of(10u8) <= 255u8))] fn f(x: u8);",
        OVF_ERR,
        "the result of `next_multiple_of` may overflow `u8`",
        &[],
    );
    expect_err(
        "#[spec(requires(x <= 129u8), ensures(|r| r == x.next_power_of_two()))] fn f(x: u8) -> u8;",
        OVF_ERR,
        "the result of `next_power_of_two` may overflow `u8`",
        &["guard it, e.g. `x <= 128 ==> x.next_power_of_two()"],
    );
    expect_err(
        "#[spec(ensures(|r| r == x.rotate_left(true)))] fn f(x: u8) -> u8;",
        TYPE_ERR,
        "`rotate_left` takes a `u32` amount, found `bool`",
        &[],
    );
    expect_err(
        "#[spec(requires(x.is_positive()))] fn f(x: u8);",
        TYPE_ERR,
        "`is_positive` needs a signed integer, found `u8`",
        &["only on signed integer types"],
    );
    expect_err(
        "#[spec(ensures(|r| r == x.cast_unsigned()))] fn f(x: u8) -> u8;",
        TYPE_ERR,
        "`cast_unsigned` needs a signed integer, found `u8`",
        &["only on signed integer types"],
    );
    expect_err(
        "#[spec(ensures(|r| r == s.cast_signed()))] fn f(s: i8) -> u8;",
        TYPE_ERR,
        "`cast_signed` needs an unsigned integer, found `i8`",
        &["only on unsigned integer types"],
    );
}

#[test]
fn division_bitops_shifts_midpoint_mixed_sign_and_neg_edges() {
    let lean = lower_ok(
        "
        #[spec(total,
            requires(du != 0u8 && ds != 0i16 && u != 0u8 && s > 0i16),
            ensures(|r|
                r == u.div_euclid(du).wrapping_rem(du).rem_euclid(du)
                && ds.wrapping_div(ds).wrapping_rem(ds)
                    == ds.wrapping_div_euclid(ds).wrapping_rem_euclid(ds)
                && u.swap_bytes() == u
                && w.swap_bytes() == w
                && ds.swap_bytes() == ds
                && q.reverse_bits() >= 0u128 && ds.reverse_bits() >= -32768i16
                && q.count_ones() <= 128u32 && u.count_zeros() <= 8u32
                && u.leading_zeros() <= 8u32 && q.trailing_zeros() <= 128u32
                && ds.leading_ones() <= 16u32 && w.trailing_ones() <= 32u32
                && u.ilog2() <= 7u32 && s.ilog2() <= 15u32
                && u.unbounded_shl(n) == u.unbounded_shr(n)
                && ds.unbounded_shr(n) >= -32768i16
                && math(u.midpoint(du)) + 1 >= 1
                && u.wrapping_add_signed(if c { 1 } else { -1 })
                    .wrapping_sub_signed(1i8)
                    .saturating_add_signed(1i8)
                    .saturating_sub_signed(-1i8)
                    == u
                && ds.wrapping_add_unsigned(1u16)
                    .wrapping_sub_unsigned(1u16)
                    .saturating_add_unsigned(1u16)
                    .saturating_sub_unsigned(1u16)
                    == ds
            )
        )]
        fn bits_and_div(u: u8, du: u8, ds: i16, s: i16, w: u32, q: u128, n: u32, c: bool) -> u8;
        ",
    );
    let (la, ra, sat) = ("\u{00ab}", "\u{00bb}", "\u{00ab}saturating\u{00bb}");
    let (tdiv, emod) = ("Trusted.MirSemantics.intTdiv", "Trusted.MirSemantics.intEmod");
    assert_has(&lean, emod);
    assert_has(&lean, &format!("{tdiv} ({la}n{ra} - {emod} {la}n{ra} {la}d{ra}) {la}d{ra}"));
    // `u8::swap_bytes` is identity; `u32::swap_bytes` shifts byte 0 by 24 bits.
    assert_has(&lean, &format!("(({la}x{ra} >>> 0) % 256) <<< 24"));
    // 128-bit SWAR masks cover 1-, 2-, 4-bit stages and 64-bit copy/popcount.
    assert_has(&lean, "113427455640312821154458202477256070485");
    assert_has(&lean, &format!("{la}x{ra} + ({la}x{ra} >>> 64)"));
    assert_has(&lean, &format!("{la}x{ra} ||| ({la}x{ra} <<< 64)"));
    assert_has(&lean, &format!("=> 65535 - {la}x{ra}"));
    assert_has(&lean, "((128 : Int) -");
    assert_has(&lean, "- (1 : Int)");
    assert_has(&lean, &format!("if {la}x{ra} < (0 : Int) then (Int.neg 1) else (0 : Int)"));
    assert_has(&lean, "Trusted.MirSemantics.intTdiv (");
    assert_has(&lean, " (2 : Int))");
    assert_has(&lean, &format!("(let {sat} : Int := "));
    assert_has(&lean, &format!("if {sat} < (0 : Int) then (0 : Int) else if (255 : Int) < {sat}"));

    expect_err(
        "#[spec(requires(ds != 0i16 && s.div_euclid(ds) == s))] fn f(s: i16, ds: i16);",
        TYPE_ERR,
        "",
        &[],
    );
    expect_err(
        "#[spec(ensures(|r| r == s.ilog2()))] fn f(s: i16) -> u32;",
        LOG_ERR,
        "the receiver of `ilog2` may not be positive",
        &["guard it, e.g. `x > 0 ==> x.ilog2() == ...`"],
    );
    expect_err(
        "#[spec(ensures(|r| r == u.ilog2()))] fn f(u: u8) -> u32;",
        LOG_ERR,
        "the receiver of `ilog2` may not be positive",
        &["guard it, e.g. `x != 0 ==> x.ilog2() == ...`"],
    );
    expect_err(
        "#[spec(ensures(|r| r == (0u8).ilog2()))] fn f() -> u32;",
        LOG_ERR,
        "the receiver of `ilog2` may not be positive",
        &[],
    );
    expect_err(
        "#[spec(ensures(|r| r == u.wrapping_add_signed(true)))] fn f(u: u8) -> u8;",
        TYPE_ERR,
        "found `bool`",
        &[],
    );
    expect_err(
        "#[spec(ensures(|r| r == s.wrapping_add_signed(1i8)))] fn f(s: i8) -> i8;",
        TYPE_ERR,
        "`wrapping_add_signed` needs an unsigned integer, found `i8`",
        &["only on unsigned integer types"],
    );
    let unsup_helps = [
        "`clamp`",
        "`next_multiple_of`",
        "`saturating_abs`",
        "`unbounded_shl`",
        "`wrapping_div_euclid`",
        "`wrapping_add_signed`",
        "`no_overflow_*`",
    ];
    expect_err(
        "#[spec(ensures(|r| r == u.bogus_method()))] fn f(u: u8) -> u8;",
        UNSUP_ERR,
        "`.bogus_method()` is not a supported integer method",
        &unsup_helps,
    );
    expect_err(
        "#[spec(ensures(|r| r == u.saturating_neg()))] fn f(u: u8) -> u8;",
        TYPE_ERR,
        "`saturating_neg` needs a signed integer, found `u8`",
        &["Rust defines `saturating_neg` only on signed integer types"],
    );
}
