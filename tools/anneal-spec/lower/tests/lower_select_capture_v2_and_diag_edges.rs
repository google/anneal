// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Integration tests for `anneal-spec-lower` capture resolution, target
// selection, `V2Module` layout, helper ordering, and UTF-8 diagnostics.

#![forbid(unsafe_code)]

use anneal_spec_lower::{
    diag::Diagnostic, lower_with, module_path, parse::check_external_syntax, CapturedBodySummary,
    CapturedProgramSummary, CapturedSignature, Format, LowerError, Lowered, Options, Scope, Source,
    SourceMap,
};
use proc_macro2::{Span, TokenStream, TokenTree};

fn src(label: &str, text: &str) -> Source {
    Source { label: label.into(), text: text.into(), module: vec![] }
}

fn ext(label: &str, body: &str) -> Source {
    src(label, &format!("external_spec! {{ {body} }}"))
}

fn cap_body(
    id: &str,
    is_unsafe: bool,
    is_external: bool,
    sig: Result<(&[&str], &str), &str>,
    has_raw_ptr_local: bool,
) -> CapturedBodySummary {
    CapturedBodySummary {
        identity: id.into(),
        is_unsafe,
        is_external,
        signature: sig
            .map(|(ps, ret)| CapturedSignature {
                params_lean: ps.iter().map(|p| (*p).into()).collect(),
                ret_lean: ret.into(),
            })
            .map_err(str::to_owned),
        has_raw_ptr_local,
    }
}

fn has_all(hay: &str, packed: &str) {
    for n in packed.split('|') {
        assert!(hay.contains(n), "missing `{n}` in:\n{hay}");
    }
}

fn lower_ok(sources: &[Source], opts: &Options) -> Lowered {
    lower_with(sources, opts).unwrap_or_else(|errs| panic!("unexpected: {}", errs[0].diag))
}

fn expect_err(sources: &[Source], opts: &Options, code: &str, needle: &str) -> Vec<LowerError> {
    let errs = match lower_with(sources, opts) {
        Err(errs) => errs,
        Ok(_) => panic!("expected {code} `{needle}`, lowered succeeded"),
    };
    assert!(
        errs.iter().any(|e| e.diag.code == code && e.diag.message.contains(needle)),
        "expected {code} `{needle}` in {:?}",
        errs.iter().map(|e| (&e.diag.code, &e.diag.message)).collect::<Vec<_>>()
    );
    errs
}

#[test]
fn capture_unannotated_callees_stubs_and_errors() {
    let sources = [ext("ext.rs", "#[spec(ensures(|r| r == 1))] fn ann(x: u32) -> u32;")];
    let ok_sig = Ok((&[".int .i32 false"][..], ".int .i32 false"));
    let cap_opts = |ver, scope, bodies| Options {
        scope,
        capture: Some(CapturedProgramSummary { mir_profile_version: ver, scope, bodies }),
        ..Options::default()
    };

    let bad = |opts: &Options, code, msg| expect_err(&sources, opts, code, msg);
    bad(&cap_opts(3, Scope::Unit, vec![]), "E_ANNEAL_INVALID_OPTIONS", "mir_profile_version");
    let mut mismatch = cap_opts(2, Scope::Crate, vec![]);
    mismatch.scope = Scope::Unit;
    bad(&mismatch, "E_ANNEAL_INVALID_OPTIONS", "conflicts with capture");

    let v2 = |crate_slug: Option<&str>, claim: Option<&str>, msg| {
        let o = Options {
            format: Format::V2Module,
            crate_slug: crate_slug.map(str::to_owned),
            claim: claim.map(str::to_owned),
            ..Options::default()
        };
        bad(&o, "E_ANNEAL_INVALID_OPTIONS", msg);
    };
    bad(
        &Options { crate_slug: Some("slug".into()), ..Options::default() },
        "E_ANNEAL_INVALID_OPTIONS",
        "--format v2-module",
    );
    v2(None, None, "needs `--crate-slug`");
    v2(Some("ok"), None, "needs `--crate-slug`");
    v2(Some("Specs"), Some("ok"), "not a valid crate slug");
    v2(Some("ok"), Some("Specs"), "not a valid claim");

    for (b, code, msg) in [
        (
            cap_body("rust-path-v1::ann", false, true, ok_sig, false),
            "E_ANNEAL_STUB_SPEC_CONFLICT",
            "requires non-external bodies",
        ),
        (
            cap_body("rust-path-v1::s", false, true, Err("bad stub"), false),
            "E_ANNEAL_UNSUPPORTED_CAPTURE_TYPE",
            "bad stub",
        ),
        (
            cap_body("rust-path-v1::u", false, false, Err("bad safe"), false),
            "E_ANNEAL_UNSUPPORTED_CAPTURE_TYPE",
            "bad safe",
        ),
        (
            cap_body("rust-path-v1::u", true, false, ok_sig, false),
            "E_ANNEAL_UNANNOTATED_UNSAFE_CALLEE",
            "implicit contract",
        ),
    ] {
        bad(&cap_opts(1, Scope::Unit, vec![b]), code, msg);
    }

    let full = cap_opts(
        2,
        Scope::Crate,
        vec![
            cap_body("rust-path-v1::ann", false, false, ok_sig, false),
            cap_body("rust-path-v1::helper_safe", false, false, ok_sig, true),
            cap_body("rust-path-v1::ext_stub", false, true, ok_sig, false),
        ],
    );
    let out = lower_ok(&sources, &full);
    has_all(
        &out.spec_lean,
        "def callee0_id : String :=\n  \"rust-path-v1::helper_safe\"|\
         def callee0_sig : MirSignature :=|noncomputable def callee0_contract :|\
         def stub0_id : String :=\n  \"rust-path-v1::ext_stub\"|.assumedExternalCallee stub0_id|\
         .unverifiedDownstream \"uninspected_stub_body\"|.unbridgedSemantics \"mir_profile_v2\"|\
         .callerMemoryThreadIsolation \"mir_profile_v2\"|\
         .callerRawPtrAliasing \"mir_profile_v2\"|stubs := [",
    );
    assert!(!out.spec_lean.contains("callee1_id"));
    assert!(!out.spec_lean.contains(".selectedUnitScope"));
    let v: serde_json::Value = serde_json::from_str(&out.spec_closure).unwrap();
    let gaps = v["envelope_summary"]["gaps"].as_array().unwrap();
    assert!(gaps.iter().any(|g| g == "assumedExternalCallee(rust-path-v1::ext_stub)"));
    assert!(gaps.iter().any(|g| g == "callerRawPtrAliasing(mir_profile_v2)"));
}

#[test]
fn select_v2_module_and_transitive_pure_pruning() {
    assert!(module_path("lib.rs").is_empty());
    assert!(module_path("main.rs").is_empty());
    assert_eq!(module_path("a/main.rs"), ["a", "main"]);
    assert_eq!(module_path("a/b/mod.rs"), ["a", "b"]);
    assert_eq!(module_path("x/y.rs"), ["x", "y"]);

    let empty = [src("empty.rs", "pub fn plain() {}")];
    expect_err(&empty, &Options::default(), "E_ANNEAL_EMPTY_UNIT", "items were found");

    let spec_body = "
        #[pure] fn h_req(x: u32) -> bool { x < 10 }
        #[pure] fn h_sreq(x: u32) -> bool { x > 0 }
        #[pure] fn h_leaf() -> u32 { 7 }
        #[pure] fn h_steps(x: u32) -> u32 { if x > 0 { h_leaf() } else { 1 } }
        #[pure] fn h_ens(r: u32) -> bool { r == 1 }
        #[pure] fn h_dead(x: u32) -> bool { x == 9 }
        #[spec(claim = \"sel_claim\", requires(h_req(x)), safety_requires(h_sreq(x)),
               max_steps = h_steps(x), ensures(|r| h_ens(r)))]
        unsafe fn sel(x: u32) -> u32;
        #[spec(ensures(|r| h_dead(r)))] fn other(x: u32) -> u32;";
    let sources = [ext("lib.rs", spec_body)];

    let mut unk = Options { targets: vec!["missing".into()], ..Options::default() };
    expect_err(&sources, &unk, "E_ANNEAL_UNKNOWN_TARGET", "no item specifies `missing`");

    unk.targets = vec!["sel".into()];
    unk.claim = Some("wrong".into());
    expect_err(&sources, &unk, "E_ANNEAL_UNKNOWN_TARGET", "belongs to claim `sel_claim`");

    let empty_cl = Options { claim: Some("none".into()), ..Options::default() };
    expect_err(&sources, &empty_cl, "E_ANNEAL_EMPTY_CLAIM", "no item belongs to claim `none`");

    let v2_opts = Options {
        targets: vec!["sel".into()],
        claim: Some("sel_claim".into()),
        format: Format::V2Module,
        crate_slug: Some("my_crate".into()),
        ..Options::default()
    };
    assert_eq!(
        v2_opts.validate().unwrap(),
        "Specs.\u{00ab}my_crate\u{00bb}.\u{00ab}sel_claim\u{00bb}"
    );
    let out = lower_ok(&sources, &v2_opts);
    assert!(out.span_map.is_empty());
    assert_eq!(out.module_path.as_deref(), Some("Specs/my_crate/sel_claim.lean"));
    assert_eq!(
        out.outputs(),
        vec![
            ("Specs/my_crate/sel_claim.lean", out.spec_lean.as_str()),
            ("spec-surface.golden.json", out.spec_closure.as_str()),
        ]
    );
    has_all(
        &out.spec_lean,
        "module\nprelude\npublic import Trusted.MirSemantics\n\
         public import Trusted.Framework.Bridge\n\n@[expose] public section|\
         namespace Specs.\u{00ab}my_crate\u{00bb}.\u{00ab}sel_claim\u{00bb}|\
         def pure_h_req|def pure_h_sreq|def pure_h_leaf|\
         def pure_h_steps|def pure_h_ens|def reachesDoneWithin|def contractTerminalPost|\
         def entrySatisfiesStepBound|stepBounds := fun _p__anneal => [|\
         end Specs.\u{00ab}my_crate\u{00bb}.\u{00ab}sel_claim\u{00bb}\n\nend\n",
    );
    assert!(!out.spec_lean.contains("pure_h_dead"));
    assert!(!out.spec_lean.contains("\"rust-path-v1::other\""));
}

#[test]
fn collect_analyze_helper_order_and_syntax_edges() {
    let d = &Options::default();
    let dup = [
        ext("a.rs", "#[spec(ensures(|r| r == 0))] fn f() -> u32;"),
        ext("b.rs", "#[spec(ensures(|r| r == 1))] fn f() -> u32;"),
    ];
    let dup_err = expect_err(&dup, d, "E_ANNEAL_DUPLICATE_TARGET", "more than once");
    assert_eq!(dup_err[0].file, 1);

    let coll = ext(
        "c.rs",
        "mod m { #[spec(ensures(|r| r == 0))] fn x() -> u32; } \
         #[spec(claim = \"m__x\", ensures(|r| r == 0))] fn y() -> u32;",
    );
    let coll_err = expect_err(&[coll], d, "E_ANNEAL_CLAIM_COLLISION", "m::x");
    assert!(coll_err[0].diag.help.as_deref().unwrap().contains("explicit"));

    let re = |b: &str, c, n| {
        expect_err(&[ext("r.rs", b)], d, c, n);
    };
    let s = "#[spec(ensures(|_| true))] fn f();";
    re(
        "#[pure] fn h() -> bool { true } #[pure] fn h() -> bool { false }",
        "E_ANNEAL_DUPLICATE_HELPER",
        "defined twice",
    );
    re("#[pure] fn rec(x: u32) -> bool { rec(x) }", "E_ANNEAL_PURE_RECURSION", "is recursive");
    re(
        "#[pure] fn ca(x: u32) -> bool { cb(x) } #[pure] fn cb(x: u32) -> bool { ca(x) }",
        "E_ANNEAL_PURE_RECURSION",
        "is recursive",
    );
    let topo = ext(
        "topo.rs",
        "#[pure] fn a_outer() -> bool { z_inner() } #[pure] fn z_inner() -> bool { true } \
         #[spec(ensures(|_| a_outer()))] fn g();",
    );
    let topo_out = lower_ok(&[topo], &Options::default());
    let zi = topo_out.spec_lean.find("def pure_z_inner").unwrap();
    let ao = topo_out.spec_lean.find("def pure_a_outer").unwrap();
    assert!(zi < ao, "expected z_inner before a_outer in:\n{}", topo_out.spec_lean);

    expect_err(&[src("bad.rs", "fn broken( {")], d, "E_ANNEAL_SPEC_SYNTAX", "token stream");
    re(&format!("#[vacuous_ok(reason = \"  \")] {s}"), "E_ANNEAL_VACUOUS_OK_REASON", "without");
    re(
        &format!("#[vacuous_ok(reason = \"\\u{{200b}}x\")] {s}"),
        "E_ANNEAL_VACUOUS_OK_REASON",
        "inv",
    );
    re(
        &format!("#[vacuous_ok(reason = \"a\")] #[vacuous_ok(reason = \"b\")] {s}"),
        "E_ANNEAL_DUPLICATE_CLAUSE",
        "at most one",
    );
    re(
        "#[pure] #[vacuous_ok(reason = \"ok\")] fn h() -> bool { true }",
        "E_ANNEAL_VACUOUS_OK_REASON",
        "has no effect",
    );
    re("#[vacuous_ok(reason = \"ok\")] fn f();", "E_ANNEAL_SPEC_SYNTAX", "needs an");
    re("#[assume_stub(reason = \" \")] fn f();", "E_ANNEAL_ASSUME_STUB_REASON", "without control");
    re(
        "#[assume_stub(reason = \"\\u{feff}x\")] fn f();",
        "E_ANNEAL_ASSUME_STUB_REASON",
        "invisible",
    );
    re(
        "#[assume_stub(reason = \"a\")] #[assume_stub(reason = \"b\")] fn f();",
        "E_ANNEAL_DUPLICATE_CLAUSE",
        "at most one",
    );
    re("#[assume_stub(reason = \"ok\")] fn f();", "E_ANNEAL_ASSUME_STUB_REASON", "not allowed");
    re(
        "#[spec(target = \"a\", target = \"b\", ensures(|_| true))] fn f();",
        "E_ANNEAL_DUPLICATE_CLAUSE",
        "at most one",
    );
    re(
        "#[spec(claim = \"a\", claim = \"b\", ensures(|_| true))] fn f();",
        "E_ANNEAL_DUPLICATE_CLAUSE",
        "at most one",
    );
    re("#[spec(target = \"a/b\", ensures(|_| true))] fn f();", "E_ANNEAL_INVALID_TARGET", "Rust");
    re(
        "#[spec(claim = \"Unstable\", ensures(|_| true))] fn f();",
        "E_ANNEAL_INVALID_CLAIM",
        "reserved",
    );

    let ok_ts: TokenStream = "#[spec(ensures(|r| r == 0))] fn z() -> u32;".parse().unwrap();
    assert!(check_external_syntax(ok_ts).is_ok());
    for (bad_s, code, needle) in [
        ("#[spec(ensures(|r| r == 0))] fn z() -> u32 { 0 }", "E_ANNEAL_SPEC_SYNTAX", "end the"),
        ("#[pure] fn h() -> bool;", "E_ANNEAL_SPEC_SYNTAX", "needs a body"),
        ("#[assume_stub(reason = \"ok\")] fn s();", "E_ANNEAL_ASSUME_STUB_REASON", "inside"),
    ] {
        let d = check_external_syntax(bad_s.parse().unwrap()).unwrap_err();
        assert_eq!(d.code, code);
        assert!(d.message.contains(needle), "{d}");
    }
}

#[test]
fn emit_runtime_defs_gaps_and_utf8_diag_render() {
    let rt_body = "#[vacuous_ok(reason = \"waive   spaces\")] \
        #[spec(requires(false), max_steps = u, ensures(|r| (x == -1 || u == r) && !flag))] \
        fn f(x: i32, u: u32, flag: bool) -> u32;";
    let out = lower_ok(&[ext("rt.rs", rt_body)], &Options::default());
    let paths: Vec<_> = out.outputs().into_iter().map(|(p, _)| p).collect();
    assert_eq!(paths, ["Spec.lean", "spec_span_map.json", "spec-surface.golden.json"]);
    has_all(
        &out.spec_lean,
        "def specInt|def specNat|def specBool|def specArg|-- vacuous_ok: waive spaces|\
         requireInhabited := false|.waivedInhabitation fn0_id|.selectedUnitScope",
    );
    let sm: serde_json::Value = serde_json::from_str(&out.span_map).unwrap();
    assert_eq!(sm["schema_version"], 1);
    let cl: serde_json::Value = serde_json::from_str(&out.spec_closure).unwrap();
    let gaps = cl["envelope_summary"]["gaps"].as_array().unwrap();
    for tag in "waivedInhabitation(rust-path-v1::f)|unverifiedDownstream(rustc_mir_opt)|\
                unverifiedDownstream(llvm_codegen)|unverifiedDownstream(linker)|\
                unverifiedDownstream(microarch_timing)"
        .split('|')
    {
        assert!(gaps.iter().any(|g| g == tag), "missing gap `{tag}` in {gaps:?}");
    }

    let utf8_text =
        "/* \u{00e9}\u{2603} */ external_spec! { #[spec(requires(unknown_id))] fn bad(); }";
    let err = expect_err(
        &[src("u.rs", utf8_text)],
        &Options::default(),
        "E_ANNEAL_SPEC_UNKNOWN_IDENT",
        "unknown_id",
    );
    let map = SourceMap::new(utf8_text);
    let sp = map.span(err[0].diag.span);
    assert_eq!(sp.lo_line, 1);
    let char_col = utf8_text[..sp.start_byte].chars().count() + 1;
    assert_eq!(sp.lo_col, char_col);
    assert_eq!(&utf8_text[sp.start_byte..sp.end_byte], "unknown_id");

    let rendered = err[0].render(&[src("u.rs", utf8_text)]);
    assert!(rendered.contains(&format!("--> u.rs:1:{char_col}")));
    assert!(rendered.contains(&format!("{}^^^^^^^^^^", " ".repeat(char_col - 1))));
    assert!(!rendered.contains("= help:"));

    let ml_txt = "\n\n\n\n\n\n\n\n\na\n  {\n      }";
    let ml_map = SourceMap::new(ml_txt);
    let tts: Vec<TokenTree> = ml_txt.parse::<TokenStream>().unwrap().into_iter().collect();
    let (sa, sb) = (ml_map.span(tts[0].span()), ml_map.span(tts[1].span()));
    assert_eq!((sa.join(sb).start_byte, sb.join(sa).end_byte), (sa.start_byte, sb.end_byte));
    assert_eq!((sb.join(sa).lo_line, sa.join(sb).hi_line), (10, 12));
    assert_eq!(ml_map.span(Span::call_site()).end_byte, 0);
    let helper_diag = Diagnostic::new("E_TEST", tts[1].span(), "ml").help("fix it");
    assert_eq!(format!("{helper_diag}"), "error[E_TEST]: ml (help: fix it)");
    let ml_ren = helper_diag.render("m.rs", &ml_map);
    assert!(ml_ren.contains("  --> m.rs:11:3\n   |\n11 |   {\n   |   ^\n   = help: fix it\n"));
}
