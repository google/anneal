#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for read-only TCB metrics reporter (`ci/report_tcb_metrics.py`)."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

_CI_DIR = str(Path(__file__).resolve().parent)
if _CI_DIR not in sys.path:
    sys.path.insert(0, _CI_DIR)

import report_tcb_metrics as rtm


REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = Path(__file__).resolve().parent / "report_tcb_metrics.py"


class RustCfgTestParsingTests(unittest.TestCase):
    def test_cfg_test_const_bypass_does_not_hide_following_prod_code(self) -> None:
        source = """\
#[cfg(test)]
const _BYPASS: () = ();

pub fn real_prod_one(x: u32) -> u32 {
    x + 1
}

#[cfg(test)]
const _BYPASS_BLOCK: usize = {
    let helper = 2;
    helper + 3
};

pub fn real_prod_two(y: u32) -> u32 {
    real_prod_one(y) * 2
}
"""
        metrics = rtm.analyze_rust_source(source, "bypass.rs")
        self.assertEqual(metrics.prod_code_lines, 6)
        self.assertEqual(metrics.test_code_lines, 7)
        self.assertEqual(metrics.prod_unsafe_lines, 0)

    def test_nested_cfg_test_mod_skipped_with_strings_chars_and_comments(self) -> None:
        source = """\
pub fn before() -> u32 {
    1
}

#[cfg(test)]
mod tests {
    mod inner {
        fn tricky_tokens() {
            let _a = "}";
            let _b = r#"not } a closing brace"#;
            let _c = '}';
            let _d = b'}';
            /* outer /* } inner } */ still comment } */
            unsafe {
                let _x = 0;
            }
        }
    }
}

pub fn after() -> u32 {
    2
}
"""
        metrics = rtm.analyze_rust_source(source, "nested_mod.rs")
        self.assertEqual(metrics.prod_code_lines, 6)
        self.assertEqual(metrics.prod_unsafe_lines, 0)
        self.assertGreater(metrics.test_code_lines, 10)

    def test_cfg_predicate_boolean_semantics(self) -> None:
        source = """\
#[cfg(any(target_os = "linux", test))]
pub fn linux_or_test() {}

#[cfg(all(any(target_os = "linux", test), unix))]
pub fn linux_or_test_unix() {}

#[cfg(not(test))]
pub fn not_test_prod() {}

#[cfg_attr(test, allow(dead_code))]
pub fn cfg_attr_prod() {}

#[cfg(all(test, unix))]
fn unix_test_only() {}

#[cfg(all(test, not(unix)))]
fn non_unix_test_only() {}

#[cfg(not(any(not(test), unix)))]
fn negated_prod_impossible() {}
"""
        metrics = rtm.analyze_rust_source(source, "predicates.rs")
        # 4 production items * 2 lines each (attr + fn) = 8 prod lines
        self.assertEqual(metrics.prod_code_lines, 8)
        # 3 test-only items * 2 lines each = 6 test lines
        self.assertEqual(metrics.test_code_lines, 6)

    def test_cfg_test_struct_fields_initializers_and_let_if_else(self) -> None:
        source = """\
pub struct State {
    pub a: u32,
    #[cfg(test)]
    pub test_only_field: Option<String>,
    pub b: u32,
}

impl State {
    pub fn new() -> Self {
        #[cfg(test)]
        let tag = if true {
            Some("test")
        } else {
            None
        };
        #[cfg(not(test))]
        let tag: Option<&str> = None;
        let _ = tag;
        Self {
            a: 1,
            #[cfg(test)]
            test_only_field: None,
            b: 2,
        }
    }
}
"""
        metrics = rtm.analyze_rust_source(source, "fields_and_let.rs")
        # Skipped: 2 lines field + 6 lines let-if-else + 2 lines init field = 10
        self.assertEqual(metrics.test_code_lines, 10)
        # Remaining non-blank lines = 26 - 10 - 1 (blank line) = 15
        self.assertEqual(metrics.prod_code_lines, 15)

    def test_stacked_attributes_both_orders_and_inner_cfg_test(self) -> None:
        source = """\
#[allow(dead_code)]
#[cfg(test)]
fn attr_before() {}

#[cfg(test)]
#[allow(dead_code)]
fn attr_after() {}

mod inner_cfg_mod {
    #![cfg(test)]
    fn inside_inner_test_mod() {
        unsafe {}
    }
}

pub fn prod_alive() {}
"""
        metrics = rtm.analyze_rust_source(source, "stacked_and_inner.rs")
        # Inner `#![cfg(test)]` removes the entire enclosing `inner_cfg_mod`,
        # leaving only `pub fn prod_alive() {}` as production code.
        self.assertEqual(metrics.prod_code_lines, 1)
        self.assertEqual(metrics.prod_unsafe_lines, 0)

    def test_cfg_test_generic_fields_turbofish_and_if_else_match_arms(self) -> None:
        source = """\
pub struct Registry {
    #[cfg(test)]
    pub map: HashMap<String, u32>,
    #[cfg(test)]
    pub nested: HashMap<
        String,
        Vec<u32>,
    >,
    pub live: u32,
}

pub fn run(x: u32) -> u32 {
    #[cfg(test)]
    foo::<
        A,
        B,
    >();
    let arr = [
        #[cfg(test)]
        x < 1,
        x == 2,
    ];
    let _ = arr;
    match x {
        #[cfg(test)]
        0 => if x == 0 {
            1
        } else if x == 1 {
            2
        } else {
            3
        },
        _ => 4,
    }
}
"""
        metrics = rtm.analyze_rust_source(source, "generics_and_arms.rs")
        # Test-only lines:
        #   lines 2-3 (2: map), 4-8 (5: nested), 13-17 (5: turbofish),
        #   19-20 (2: x < 1), 25-32 (8: match arm if/else-if/else) = 22
        self.assertEqual(metrics.test_code_lines, 22)
        # Total non-blank lines = 34 -> prod = 34 - 22 = 12
        self.assertEqual(metrics.prod_code_lines, 12)

    def test_cfg_test_comparison_lt_gt_not_confused_with_generics(self) -> None:
        arr_source = """\
pub fn arr(x: u32) -> [bool; 2] {
    [
        #[cfg(test)]
        x < 1,
        x > 2,
        x == 3,
    ]
}
"""
        arr_metrics = rtm.analyze_rust_source(arr_source, "arr_cmp.rs")
        self.assertEqual(arr_metrics.prod_code_lines, 6)
        self.assertEqual(arr_metrics.test_code_lines, 2)

        init_source = """\
pub fn init(x: u32) -> S {
    S {
        #[cfg(test)]
        a: x < 1,
        b: x > 2,
        c: 3,
    }
}
"""
        init_metrics = rtm.analyze_rust_source(init_source, "init_cmp.rs")
        self.assertEqual(init_metrics.prod_code_lines, 6)
        self.assertEqual(init_metrics.test_code_lines, 2)

        match_source = """\
pub fn arm(x: u32) -> bool {
    match x {
        #[cfg(test)]
        0 => x < 5,
        1 => x > 9,
        _ => false,
    }
}
"""
        match_metrics = rtm.analyze_rust_source(match_source, "match_cmp.rs")
        self.assertEqual(match_metrics.prod_code_lines, 6)
        self.assertEqual(match_metrics.test_code_lines, 2)

    def test_cfg_test_labelled_loop_and_block_do_not_swallow_following_prod(
        self,
    ) -> None:
        source = """\
pub fn labelled() {
    #[cfg(test)]
    'outer: loop {
        break 'outer;
    }
    let prod_one = 1;
    #[cfg(test)]
    'blk: {
        let _ = 2;
    }
    let prod_two = prod_one + 1;
    let _ = prod_two;
}
"""
        metrics = rtm.analyze_rust_source(source, "labelled.rs")
        # Prod lines: `pub fn labelled() {`, `let prod_one = 1;`,
        # `let prod_two = ...;`, `let _ = prod_two;`, `}` = 5.
        self.assertEqual(metrics.prod_code_lines, 5)
        # Test lines: 4 (`'outer: loop`) + 4 (`'blk:`) = 8.
        self.assertEqual(metrics.test_code_lines, 8)

    def test_cfg_test_struct_patterns_const_generics_match_lit_and_async_move(
        self,
    ) -> None:
        source = """\
#[::core::cfg(test)]
impl<const N: usize> Foo<{ N + 1 }> {
    unsafe fn helper() {}
}

pub fn live_fn(x: S, iter: Vec<S>, mut it: std::vec::IntoIter<S>, tag: u32) -> u32 {
    #[cfg(test)]
    if let S { a } = x && let S { a: b } = x {
        unsafe {
            let _ = a + b;
        }
    }
    #[cfg(test)]
    while let Some(S { a }) = it.next() {
        unsafe {
            let _ = a;
        }
    }
    #[cfg(test)]
    for S { a } in iter {
        unsafe {
            let _ = a;
        }
    }
    #[cfg(test)]
    async move {
        unsafe {
            let _ = 1;
        }
    }
    let prod_after_async = 1;
    let out = match tag {
        #[cfg(test)]
        0 => S { a: 1 }.f(),
        1 => prod_after_async,
        _ => 0,
    };
    out
}
"""
        metrics = rtm.analyze_rust_source(source, "patterns_and_async.rs")
        # Zero test-only `unsafe` may leak into production counts.
        self.assertEqual(metrics.prod_unsafe_lines, 0)
        # Prod lines: fn header (1), `let prod_after_async = 1;` (1),
        # `let out = match tag {` (1), `1 => prod_after_async,` (1),
        # `_ => 0,` (1), `};` (1), `out` (1), closing `}` (1) = 8.
        self.assertEqual(metrics.prod_code_lines, 8)

    def test_unsafe_keyword_counting_precision(self) -> None:
        source = """\
#![forbid(unsafe_code)]
// unsafe { comment_only }
/* nested /* unsafe */ comment */
pub fn safe_uses_strings_and_raw_ident<'a>(r#unsafe: &'a str) -> &'a str {
    let _s = "unsafe { not code }";
    let _raw = r#"unsafe fn fake() {}"#;
    r#unsafe
}

pub unsafe fn real_unsafe_fn() {
    unsafe {
        let _ = 1;
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn exported() {}
"""
        metrics = rtm.analyze_rust_source(source, "unsafe_precision.rs")
        # `pub unsafe fn`, `unsafe {`, `#[unsafe(no_mangle)]` = 3 lines
        self.assertEqual(metrics.prod_unsafe_lines, 3)


class ClarityTelemetryTests(unittest.TestCase):
    def test_packed_one_line_fn_detected_while_repeat_arrays_pass(self) -> None:
        source = """\
pub fn clean_arrays(words: usize, n: usize) {
    let mut fields: [&[u8]; 5] = [b""; 5];
    let mut matrix: Vec<Vec<u64>> = vec![vec![0u64; words]; n];
    let _ = (fields, matrix);
}

pub fn packed_body() { let a = 1; let b = 2; let c = 3; let d = 4; }
"""
        metrics = rtm.analyze_rust_source(source, "packed.rs")
        self.assertEqual(metrics.max_depth0_semicolons, 4)
        self.assertEqual(len(metrics.semicolon_findings), 1)
        finding = metrics.semicolon_findings[0]
        self.assertEqual(finding.file, "packed.rs")
        self.assertEqual(finding.line, 7)
        self.assertEqual(finding.semicolons, 4)

    def test_packed_closure_body_inside_call_argument_is_detected(self) -> None:
        source = """\
pub fn run(v: &[u32]) {
    v.iter().for_each(|x| { let a = *x; let b = a + 1; let c = b + 2; });
}
"""
        metrics = rtm.analyze_rust_source(source, "packed_closure.rs")
        self.assertEqual(len(metrics.semicolon_findings), 1)
        self.assertEqual(metrics.semicolon_findings[0].line, 2)
        self.assertEqual(metrics.semicolon_findings[0].semicolons, 4)

    def test_semicolons_in_parens_strings_comments_and_tests_do_not_trigger(self) -> None:
        source = """\
pub fn benign() {
    let _s = "a; b; c; d; e;";
    // a; b; c; d;
    let _pair = ([1; 4], [2; 4]);
}

#[cfg(test)]
mod tests {
    #[test]
    fn packed_in_test_is_ignored() { let a = 1; let b = 2; let c = 3; let d = 4; }
}
"""
        metrics = rtm.analyze_rust_source(source, "benign.rs")
        self.assertEqual(metrics.semicolon_findings, ())
        self.assertEqual(metrics.max_depth0_semicolons, 1)

    def test_compute_percentile_deterministic(self) -> None:
        self.assertEqual(rtm.compute_percentile([], 99.0), 0)
        self.assertEqual(rtm.compute_percentile([42], 99.0), 42)
        self.assertEqual(rtm.compute_percentile(list(range(1, 101)), 99.0), 99)

    def test_form_feed_and_unicode_line_sep_keep_line_numbers_aligned(self) -> None:
        source = (
            'pub fn a() { let _ = "\x0c\u2028"; }\n'
            "pub fn packed() { let a = 1; let b = 2; let c = 3; }\n"
        )
        metrics = rtm.analyze_rust_source(source, "separators.rs")
        self.assertEqual(len(metrics.semicolon_findings), 1)
        self.assertEqual(metrics.semicolon_findings[0].line, 2)
        self.assertIn("pub fn packed()", metrics.semicolon_findings[0].text)


class LeanNestedCommentTests(unittest.TestCase):
    def test_nested_block_comments_line_comments_strings_and_primes(self) -> None:
        source = """\
/- outer comment
  /- nested inner comment
     def fakeInsideNested := 1
  -/
  still inside outer comment!
  def fakeAfterInner := 2
-/
/-- doc comment -/
/-! module doc comment -/
-- line comment
def realOne (x' : Nat) : String := "-- not comment /- not comment"
def realTwo (h₁' : Nat) : Char := '"'
def «a--b» : Nat := 1 /- inline /- nested -/ comment -/ + 2
/-/ comment opened with slash-dash-slash does not self-close
def fakeAfterSlashDashSlash := 0
-/
def realThree : Nat := 3
"""
        metrics = rtm.analyze_lean_source(source, "nested.lean")
        self.assertEqual(metrics.code_lines, 4)
        self.assertEqual(metrics.raw_lines, 17)

    def test_unclosed_nested_block_comment_stops_counting_gracefully(self) -> None:
        source = """\
def before : Nat := 1
/- outer
  /- inner -/
  still unclosed
def neverCounted : Nat := 2
"""
        metrics = rtm.analyze_lean_source(source, "unclosed.lean")
        self.assertEqual(metrics.code_lines, 1)
        self.assertEqual(metrics.raw_lines, 5)

    def test_raw_string_literals_preserve_following_comments(self) -> None:
        source = """\
def a : String := r#"x " y"#
-- comment line 1
-- comment line 2
def b : String := "z"
def c : String := r"plain -- not comment /- not comment"
"""
        metrics = rtm.analyze_lean_source(source, "raw_strings.lean")
        self.assertEqual(metrics.code_lines, 3)
        self.assertEqual(metrics.raw_lines, 5)


class CargoClosureAndSyntheticRepoTests(unittest.TestCase):
    def test_synthetic_repo_collect_metrics_and_cargo_closures(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # Minimal trusted Rust crates
            (root / "trusted/cargo-anneal/src").mkdir(parents=True)
            (root / "trusted/cargo-anneal/Cargo.toml").write_text(
                """\
[package]
name = "cargo-anneal"
version = "0.1.0"

[dependencies]
alpha = "1.0"
my_beta = { package = "beta", version = "2.0" }

[target.'cfg(unix)'.dependencies]
gamma = "1.0"

[dev-dependencies]
dev_only = "0.1"
""",
                encoding="utf-8",
            )
            (root / "trusted/cargo-anneal/src/lib.rs").write_text(
                """\
#[cfg(test)]
const _BYPASS: () = ();
pub fn prod() -> [u8; 4] {
    let arr: [u8; 4] = [0; 4];
    arr
}
""",
                encoding="utf-8",
            )
            (root / "trusted/cargo-anneal/build.rs").write_text(
                "fn main() {\n    unsafe { let _ = 1; }\n}\n",
                encoding="utf-8",
            )
            (root / "trusted/core-verified/src").mkdir(parents=True)
            (root / "trusted/core-verified/Cargo.toml").write_text(
                """\
[package]
name = "anneal-core-verified"
version = "0.1.0"
""",
                encoding="utf-8",
            )
            (root / "trusted/core-verified/src/lib.rs").write_text(
                "pub fn zero_deps() -> u32 { 7 }\n",
                encoding="utf-8",
            )

            # Minimal trusted Lean files
            (root / "trusted/lean/Trusted").mkdir(parents=True)
            (root / "trusted/lean/Trusted/Core.lean").write_text(
                "/- a /- b -/ c -/\ndef ok : Nat := 1\n",
                encoding="utf-8",
            )

            # Cargo.lock with multi-version external crate + dev-only crate
            (root / "Cargo.lock").write_text(
                """\
version = 4

[[package]]
name = "cargo-anneal"
version = "0.1.0"
dependencies = [
 "alpha",
 "beta 2.0.0",
 "dev_only",
 "gamma",
]

[[package]]
name = "anneal-core-verified"
version = "0.1.0"

[[package]]
name = "alpha"
version = "1.0.0"
source = "registry+local"
dependencies = [
 "shared 1.0.0",
]

[[package]]
name = "beta"
version = "2.0.0"
source = "registry+local"
dependencies = [
 "shared 2.0.0",
]

[[package]]
name = "gamma"
version = "1.0.0"
source = "registry+local"

[[package]]
name = "shared"
version = "1.0.0"
source = "registry+local"

[[package]]
name = "shared"
version = "2.0.0"
source = "registry+local"

[[package]]
name = "dev_only"
version = "0.1.0"
source = "registry+local"
""",
                encoding="utf-8",
            )

            report = rtm.collect_tcb_metrics(root, include_files=True)
            self.assertEqual(report["totals"]["rust_prod_code_lines"], 5)
            self.assertEqual(report["totals"]["rust_prod_unsafe_lines"], 0)
            self.assertEqual(report["totals"]["rust_build_script_prod_code_lines"], 3)
            self.assertEqual(report["totals"]["rust_build_script_prod_unsafe_lines"], 1)
            self.assertEqual(report["totals"]["rust_test_code_lines"], 2)
            self.assertEqual(report["totals"]["lean_prod_code_lines"], 1)
            self.assertEqual(report["totals"]["trusted_prod_code_lines"], 9)
            self.assertEqual(report["clarity"]["semicolon_density_violations"], 0)
            self.assertIn("trusted/cargo-anneal/build.rs", report["rust"]["build_scripts"])

            cargo = report["cargo"]
            self.assertEqual(cargo["workspace_lock"]["external_packages"], 6)
            self.assertEqual(cargo["workspace_lock"]["external_unique_names"], 5)
            # Non-dev closure excludes `dev_only`:
            # alpha, beta, gamma, shared@1, shared@2.
            self.assertEqual(cargo["cargo_anneal"]["external_packages"], 5)
            self.assertEqual(cargo["cargo_anneal"]["external_unique_names"], 4)
            self.assertEqual(
                cargo["cargo_anneal"]["all_lock_dependencies_external_packages"], 6
            )
            self.assertEqual(
                cargo["trusted_crates"]["anneal-core-verified"]["external_packages"], 0
            )

            table = rtm.format_table(report)
            self.assertIn(
                "Anneal First-Party `trusted/` TCB Metrics (Read-Only)", table
            )
            self.assertIn("trusted/core-verified/src", table)
            # Also exercise CLI table output via subprocess on synthetic repo.
            proc = subprocess.run(
                [sys.executable, "-I", "-B", str(SCRIPT), "--repo-root", str(root)],
                check=True,
                capture_output=True,
                text=True,
            )
            self.assertIn(
                "Anneal First-Party `trusted/` TCB Metrics (Read-Only)",
                proc.stdout,
            )
            self.assertIn("Clarity Telemetry (Read-Only):", proc.stdout)

    def test_optional_feature_dep_and_default_features_false_consumer(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "trusted/provider/src").mkdir(parents=True)
            (root / "trusted/provider/src/lib.rs").write_text(
                "pub fn p() {}\n", encoding="utf-8"
            )
            (root / "trusted/provider/Cargo.toml").write_text(
                """\
[package]
name = "provider"
version = "0.1.0"

[features]
default = ["extra"]
extra = ["dep:opt_dep"]

[dependencies]
base_dep = "1.0"
opt_dep = { version = "1.0", optional = true }
""",
                encoding="utf-8",
            )

            (root / "trusted/consumer/src").mkdir(parents=True)
            (root / "trusted/consumer/src/lib.rs").write_text(
                "pub fn c() {}\n", encoding="utf-8"
            )
            (root / "trusted/consumer/Cargo.toml").write_text(
                """\
[package]
name = "consumer"
version = "0.1.0"

[dependencies]
provider = { path = "../provider", default-features = false }
""",
                encoding="utf-8",
            )

            (root / "Cargo.lock").write_text(
                """\
version = 4

[[package]]
name = "provider"
version = "0.1.0"
dependencies = [
 "base_dep",
 "opt_dep",
]

[[package]]
name = "consumer"
version = "0.1.0"
dependencies = [
 "provider",
]

[[package]]
name = "base_dep"
version = "1.0.0"
source = "registry+local"

[[package]]
name = "opt_dep"
version = "1.0.0"
source = "registry+local"
dependencies = [
 "opt_transitive",
]

[[package]]
name = "opt_transitive"
version = "1.0.0"
source = "registry+local"
""",
                encoding="utf-8",
            )

            cargo = rtm.analyze_cargo_closures(root)
            # `provider` with default features pulls `base_dep`, `opt_dep`,
            # and `opt_transitive` (3 external pkgs).
            self.assertEqual(
                cargo["trusted_crates"]["provider"]["external_packages"], 3
            )
            # `consumer` disables `provider`'s default features, so only
            # `base_dep` is reachable (1 external pkg).
            self.assertEqual(
                cargo["trusted_crates"]["consumer"]["external_packages"], 1
            )
            self.assertEqual(
                cargo["trusted_crates"]["consumer"][
                    "all_lock_dependencies_external_packages"
                ],
                3,
            )

    def test_out_of_line_cfg_test_modules_and_submodules_excluded_from_prod(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "trusted/demo/src"
            (src / "tests").mkdir(parents=True)
            (src / "lib.rs").write_text(
                """\
pub fn prod_entry() -> u32 {
    1
}

#[cfg(test)]
mod tests;

#[cfg(test)]
#[path = "custom_tests.rs"]
mod custom;
""",
                encoding="utf-8",
            )
            (src / "tests/mod.rs").write_text(
                """\
mod helpers;

#[test]
fn t() { let a = 1; let b = 2; let c = 3; let d = 4; }
""",
                encoding="utf-8",
            )
            (src / "tests/helpers.rs").write_text(
                """\
pub fn helper() {
    unsafe {
        let _ = 1;
    }
}
""",
                encoding="utf-8",
            )
            (src / "custom_tests.rs").write_text(
                """\
pub fn custom_test_helper() {
    unsafe {}
}
""",
                encoding="utf-8",
            )

            report = rtm.collect_tcb_metrics(root, include_files=True)
            # Only `pub fn prod_entry() -> u32 {`, `1`, and `}` are prod.
            self.assertEqual(report["totals"]["rust_prod_code_lines"], 3)
            self.assertEqual(report["totals"]["rust_prod_unsafe_lines"], 0)
            self.assertEqual(report["clarity"]["semicolon_density_violations"], 0)
            # 5 decl lines in lib.rs + 3 in tests/mod.rs + 5 in helpers.rs +
            # 3 in custom_tests.rs = 16 test-only code lines.
            self.assertEqual(report["totals"]["rust_test_code_lines"], 16)

    def test_file_scope_inner_cfg_test_moves_lead_in_attrs_and_nested_mods(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "trusted/demo/src"
            (src / "support/helpers").mkdir(parents=True)
            (src / "lib.rs").write_text(
                "pub fn live() {}\nmod support;\n",
                encoding="utf-8",
            )
            (src / "support.rs").write_text(
                """\
#![allow(dead_code)]
#![cfg(test)]
mod helpers {
    mod deep;
}
""",
                encoding="utf-8",
            )
            (src / "support/helpers/deep.rs").write_text(
                """\
pub fn deep_helper() {
    unsafe {}
}
""",
                encoding="utf-8",
            )

            report = rtm.collect_tcb_metrics(root, include_files=True)
            by_file = {f["file"]: f for f in report["rust"]["files"]}
            self.assertEqual(by_file["trusted/demo/src/lib.rs"]["prod_code_lines"], 2)
            self.assertEqual(
                by_file["trusted/demo/src/support.rs"]["prod_code_lines"], 0
            )
            self.assertEqual(
                by_file["trusted/demo/src/support.rs"]["test_code_lines"], 5
            )
            self.assertEqual(
                by_file["trusted/demo/src/support/helpers/deep.rs"]["prod_code_lines"],
                0,
            )
            self.assertEqual(
                by_file["trusted/demo/src/support/helpers/deep.rs"][
                    "prod_unsafe_lines"
                ],
                0,
            )
            self.assertEqual(
                by_file["trusted/demo/src/support/helpers/deep.rs"]["test_code_lines"],
                3,
            )
            self.assertEqual(report["totals"]["rust_prod_code_lines"], 2)
            self.assertEqual(report["totals"]["rust_prod_unsafe_lines"], 0)

    def test_dual_mounted_prod_and_cfg_test_mod_preserves_prod_counts(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "trusted/demo/src"
            (src / "foo").mkdir(parents=True)
            (src / "lib.rs").write_text(
                """\
#[cfg(not(test))]
mod foo;
#[cfg(test)]
pub mod foo;

#[cfg(test)]
mod shared;

mod real_prod;
#[cfg(test)]
#[path = "real_prod.rs"]
mod real_prod_alias;
""",
                encoding="utf-8",
            )
            (src / "main.rs").write_text(
                "mod shared;\nfn main() {}\n",
                encoding="utf-8",
            )
            (src / "foo/mod.rs").write_text(
                "mod sub;\npub fn f() { unsafe {} }\n",
                encoding="utf-8",
            )
            (src / "foo/sub.rs").write_text(
                "pub fn s() { unsafe {} }\n",
                encoding="utf-8",
            )
            (src / "shared.rs").write_text(
                "pub fn shared_fn() { unsafe {} }\n",
                encoding="utf-8",
            )
            (src / "real_prod.rs").write_text(
                "pub fn rp() { let a = 1; let b = 2; let c = 3; }\n",
                encoding="utf-8",
            )

            report = rtm.collect_tcb_metrics(root, include_files=True)
            by_file = {f["file"]: f for f in report["rust"]["files"]}
            # All production-mounted modules keep their prod LOC and unsafe.
            self.assertEqual(
                by_file["trusted/demo/src/foo/mod.rs"]["prod_code_lines"], 2
            )
            self.assertEqual(
                by_file["trusted/demo/src/foo/mod.rs"]["prod_unsafe_lines"], 1
            )
            self.assertEqual(
                by_file["trusted/demo/src/foo/sub.rs"]["prod_code_lines"], 1
            )
            self.assertEqual(
                by_file["trusted/demo/src/foo/sub.rs"]["prod_unsafe_lines"], 1
            )
            self.assertEqual(
                by_file["trusted/demo/src/shared.rs"]["prod_code_lines"], 1
            )
            self.assertEqual(
                by_file["trusted/demo/src/shared.rs"]["prod_unsafe_lines"], 1
            )
            self.assertEqual(
                by_file["trusted/demo/src/real_prod.rs"]["prod_code_lines"], 1
            )
            self.assertEqual(report["totals"]["rust_prod_unsafe_lines"], 3)
            self.assertEqual(report["clarity"]["semicolon_density_violations"], 1)

    def test_symlink_under_trusted_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "trusted/demo/src"
            src.mkdir(parents=True)
            outside = root / "outside.rs"
            outside.write_text("pub fn x() {}\n", encoding="utf-8")
            os.symlink(outside, src / "link.rs")
            with self.assertRaisesRegex(ValueError, "symlink"):
                rtm.collect_tcb_metrics(root)

    def test_symlinked_crate_dir_under_trusted_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "trusted").mkdir()
            outside = root / "outside_crate"
            (outside / "src").mkdir(parents=True)
            (outside / "src/lib.rs").write_text("pub fn x() {}\n", encoding="utf-8")
            os.symlink(outside, root / "trusted/linked_crate")
            with self.assertRaisesRegex(ValueError, "symlink"):
                rtm.collect_tcb_metrics(root)
            (root / "Cargo.lock").write_text("version = 4\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "symlink"):
                rtm.analyze_cargo_closures(root)


class LiveMainSmokeTests(unittest.TestCase):
    """Read-only smoke tests verifying CLI exit codes and report schema only.

    These tests intentionally avoid asserting style, crate-layout, or
    dependency thresholds on the live repository so the reporter stays strictly
    read-only telemetry rather than a blocking CI gate.
    """

    def test_live_repo_json_schema_and_exit_zero(self) -> None:
        proc = subprocess.run(
            [
                sys.executable,
                "-I",
                "-B",
                str(SCRIPT),
                "--repo-root",
                str(REPO_ROOT),
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        data = json.loads(proc.stdout)
        self.assertEqual(data["schema_version"], rtm.SCHEMA_VERSION)
        for key in ("totals", "rust", "lean", "clarity", "cargo"):
            self.assertIn(key, data)

        totals = data["totals"]
        self.assertGreater(totals["rust_prod_code_lines"], 0)
        self.assertGreater(totals["lean_prod_code_lines"], 0)
        self.assertEqual(
            totals["trusted_prod_code_lines"],
            totals["rust_prod_code_lines"]
            + totals["rust_build_script_prod_code_lines"]
            + totals["lean_prod_code_lines"],
        )

        clarity = data["clarity"]
        self.assertIsInstance(clarity["semicolon_density_violations"], int)
        self.assertIsInstance(clarity["semicolon_density_findings"], list)
        self.assertEqual(
            clarity["semicolon_density_violations"],
            len(clarity["semicolon_density_findings"]),
        )
        self.assertGreater(clarity["rust_prod_line_length_p99"], 0)
        self.assertGreater(clarity["lean_prod_line_length_p99"], 0)

        self.assertTrue(data["cargo"]["cargo_lock_present"])
        self.assertGreater(data["cargo"]["workspace_lock"]["external_packages"], 0)

        # Render table from the single live pass to avoid scanning twice.
        table = rtm.format_table(data)
        self.assertIn(
            "Anneal First-Party `trusted/` TCB Metrics (Read-Only)", table
        )
        self.assertIn("Clarity Telemetry (Read-Only):", table)


if __name__ == "__main__":
    unittest.main()
