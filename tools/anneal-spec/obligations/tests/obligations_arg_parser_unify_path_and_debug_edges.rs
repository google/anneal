// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `SpecSource` `Debug` formatting, generic argument/type
//! parsing (`r#` raw identifiers, region boundaries, nesting depth, compiler
//! expressions, tuple commas, turbofish paths), `!` monomorphic matching,
//! `impl` pattern unification, and `segments`/`single` instantiation matching.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_obligations::{Receipt, SpecSource};
use serde_json::{json, Value};

fn inst_receipt(census_path: &str, inst_path: &str, args: &[&str], selected_path: &str) -> Value {
    json!({
        "schema_version": 3,
        "status": "selected_unit_verified",
        "taint_reasons": [],
        "experimental": false,
        "spec_warnings": [],
        "scope": {
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [{"path": inst_path, "args": args}],
        },
        "configuration": {"crate_name": "demo"},
        "correspondence_provenance": {"schema_version": 1},
        "census": [{
            "def_id": 1,
            "path": census_path,
            "kind": "Fn",
            "has_body": true,
            "selected": false,
            "required": true,
        }],
        "selected": [{"def_id": 1, "path": selected_path, "body_index": 0}],
        "audit": {
            "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
            "axioms": ["propext"],
            "sorryDeclarations": [],
            "replay": true,
            "exactType": true,
        },
    })
}

fn assert_receipt_ok(
    census: &str,
    inst: &str,
    args: &[&str],
    selected: &str,
    expected: &str,
    ctx: &str,
) {
    let val = inst_receipt(census, inst, args, selected);
    let rec = Receipt::from_json(&val)
        .unwrap_or_else(|err| panic!("{ctx}: expected valid receipt, got `{err}`"));
    assert_eq!(
        rec.selected,
        BTreeSet::from([expected.to_owned()]),
        "{ctx}: unexpected selected set",
    );
}

fn assert_receipt_rejected(
    census: &str,
    inst: &str,
    args: &[&str],
    selected: &str,
    needle: &str,
    ctx: &str,
) {
    let val = inst_receipt(census, inst, args, selected);
    let err = match Receipt::from_json(&val) {
        Ok(rec) => panic!("{ctx}: expected Receipt error, got {rec:?}"),
        Err(err) => err,
    };
    assert!(err.contains(needle), "{ctx}: expected `{needle}` in `{err}`");
}

#[test]
fn spec_source_debug_and_arg_parser_ident_region_depth_edges() {
    let spec = SpecSource::targets(["demo::f"]);
    let dbg = format!("{spec:?}");
    assert!(dbg.contains("SpecSource"), "missing struct name in `{dbg}`");
    assert!(dbg.contains("targets"), "missing field name in `{dbg}`");
    assert!(dbg.contains("demo::f"), "missing target path in `{dbg}`");

    // Raw identifier inside type arguments accepts valid identifiers and
    // rejects raw identifiers starting with a digit.
    assert_receipt_ok(
        "demo::f",
        "demo::f",
        &["demo::r#type"],
        "demo::f::<demo::r#type>",
        "demo::f::<demo::r#type>",
        "valid raw ident in arg",
    );
    assert_receipt_ok(
        "demo::f",
        "demo::f",
        &["demo::r#type"],
        "demo::f::<demo::type>",
        "demo::f::<demo::type>",
        "raw ident normalizes to bare ident",
    );
    assert_receipt_rejected(
        "demo::f",
        "demo::f",
        &["demo::r#1"],
        "demo::f::<demo::r#1>",
        "neither a selected",
        "digit after r#",
    );

    // Request-mode lifetime keywords require a non-identifier boundary, and
    // compiler-mode lifetimes must start with an alphabetic char or `_`.
    assert_receipt_ok(
        "demo::f",
        "demo::f",
        &["&'static x"],
        "demo::f::<&'static x>",
        "demo::f::<&'static x>",
        "valid static ref bound",
    );
    assert_receipt_rejected(
        "demo::f",
        "demo::f",
        &["&'staticx"],
        "demo::f::<&'static x>",
        "neither a selected",
        "static followed by ident char",
    );
    assert_receipt_rejected(
        "demo::f",
        "demo::f",
        &["'_"],
        "demo::f::<'1>",
        "neither a selected",
        "compiler region starting with digit",
    );

    // `parse_arg` enforces nesting depth <= 32 independently of `parse_ty`:
    // one vs two `&` wrappers around 10 `Option<...>` levels reach
    // `parse_arg(32)` (accepted) vs `parse_arg(33)` (rejected) around `0`.
    let chain =
        |refs: usize| format!("{}{}0{}", "&".repeat(refs), "Option<".repeat(10), ">".repeat(10));
    let ok_chain = chain(1);
    let ok_selected = format!("demo::f::<{ok_chain}>");
    assert_receipt_ok(
        "demo::f",
        "demo::f",
        &[&ok_chain],
        &ok_selected,
        &ok_selected,
        "parse_arg depth 32 accepted",
    );
    let deep_chain = chain(2);
    assert_receipt_rejected(
        "demo::f",
        "demo::f",
        &[&deep_chain],
        &format!("demo::f::<{deep_chain}>"),
        "neither a selected",
        "parse_arg depth 33 rejected",
    );
}

#[test]
fn arg_parser_compiler_expr_tuple_comma_and_turbofish_edges() {
    // Unbalanced delimiters at EOF inside a compiler-only `{ ... }` self type
    // fail closed, while balanced `{ [1] }` matches as a `CompilerOnly`
    // wildcard in trait-dispatch `arg_compatible`.
    assert_receipt_ok(
        "demo::Tr::m",
        "demo::Tr::m",
        &["u8"],
        "<{ [1] } as demo::Tr>::m",
        "<{ [1] } as demo::Tr>::m",
        "balanced compiler self expr",
    );
    assert_receipt_rejected(
        "demo::Tr::m",
        "demo::Tr::m",
        &["u8"],
        "<{ [1 as demo::Tr>::m",
        "neither a selected",
        "unbalanced bracket in compiler self expr",
    );

    // 3-element tuple type requires a comma between elements 2 and 3.
    assert_receipt_ok(
        "demo::f",
        "demo::f",
        &["(u8, u16, u32)"],
        "demo::f::<(u8, u16, u32)>",
        "demo::f::<(u8, u16, u32)>",
        "valid 3-tuple",
    );
    assert_receipt_rejected(
        "demo::f",
        "demo::f",
        &["(u8, u16, u32)"],
        "demo::f::<(u8, u16 u32)>",
        "neither a selected",
        "3-tuple missing second comma",
    );

    // Compiler mode strips `::` before `<` on nested turbofish type args.
    assert_receipt_ok(
        "demo::f",
        "demo::f",
        &["demo::Wrap<u8>"],
        "demo::f::<demo::Wrap::<u8>>",
        "demo::f::<demo::Wrap::<u8>>",
        "nested turbofish in type arg",
    );

    // Monomorphic `<impl !>::m` matches lifetime-only `'_` via
    // `monomorphic_arg_eq(Never, Never)`.
    assert_receipt_ok(
        "<impl !>::m",
        "<impl !>::m",
        &["'_"],
        "<impl !>::m::<'_>",
        "<impl !>::m",
        "monomorphic never-type inherent impl",
    );
}

#[test]
fn unify_impl_pattern_and_segments_matching_edges() {
    // `ty.rs` parses `[u8; { 1 + 1 }]` into `CompilerOnly`, which hits
    // `unify_impl_pattern`'s compiler-only wildcard branch.
    assert_receipt_ok(
        "<impl demo::Tr for [u8; N]>::m",
        "<impl demo::Tr for [u8; N]>::m",
        &["2"],
        "<impl demo::Tr for [u8; { 1 + 1 }]>::m",
        "<impl demo::Tr for [u8; { 1 + 1 }]>::m",
        "compiler array expr wildcard",
    );

    // Never type `!` unifies against itself in blanket impl self types.
    assert_receipt_ok(
        "<impl<T> demo::Tr for (!, T)>::m",
        "<impl<T> demo::Tr for (!, T)>::m",
        &["u8"],
        "<impl demo::Tr for (!, u8)>::m",
        "<impl demo::Tr for (!, u8)>::m",
        "never type in blanket impl tuple",
    );

    // Fixed-size array element mismatch in impl pattern must reject even when
    // array lengths match.
    assert_receipt_ok(
        "<impl<T> demo::Tr for ([u8; 2], T)>::m",
        "<impl<T> demo::Tr for ([u8; 2], T)>::m",
        &["bool"],
        "<impl demo::Tr for ([u8; 2], bool)>::m",
        "<impl demo::Tr for ([u8; 2], bool)>::m",
        "matching array element and length in impl",
    );
    assert_receipt_rejected(
        "<impl<T> demo::Tr for ([u8; 2], T)>::m",
        "<impl<T> demo::Tr for ([u8; 2], T)>::m",
        &["bool"],
        "<impl demo::Tr for ([u16; 2], bool)>::m",
        "neither a selected",
        "mismatched array element with equal length",
    );

    // Request with fewer non-region args than method generic args rejects.
    assert_receipt_rejected(
        "<impl demo::Tr for demo::S>::m",
        "<impl demo::Tr for demo::S>::m",
        &["u8"],
        "<impl demo::Tr for demo::S>::m::<u8, u16>",
        "neither a selected",
        "fewer request args than method args",
    );

    // When `impl` args are empty (method-only generics), mismatched trait args
    // between `census_path` and `selected_path` must reject.
    assert_receipt_ok(
        "<impl demo::Tr<u8> for demo::S>::m",
        "<impl demo::Tr<u8> for demo::S>::m",
        &["bool"],
        "<impl demo::Tr<u8> for demo::S>::m::<bool>",
        "<impl demo::Tr<u8> for demo::S>::m::<bool>",
        "matching trait args with method-only generic",
    );
    assert_receipt_rejected(
        "<impl demo::Tr<u8> for demo::S>::m",
        "<impl demo::Tr<u8> for demo::S>::m",
        &["bool"],
        "<impl demo::Tr<u16> for demo::S>::m::<bool>",
        "neither a selected",
        "mismatched trait args with method-only generic",
    );

    // Valid trait-dispatch path matches, whereas an unparseable dispatch path
    // lacking `<` (trailing `:`) must reject.
    assert_receipt_ok(
        "<impl demo::Tr for demo::S>::m",
        "demo::Tr::m",
        &["demo::S"],
        "<demo::S as demo::Tr>::m",
        "<demo::S as demo::Tr>::m",
        "valid dispatch path",
    );
    assert_receipt_rejected(
        "<impl demo::Tr for demo::S>::m",
        "demo::Tr::m:",
        &["demo::S"],
        "<demo::S as demo::Tr>::m",
        "neither a selected",
        "unparseable dispatch path without angle brackets",
    );
}
