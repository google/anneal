// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Wire-protocol `inspect_spec_preflight` and `SpecPreflight.lean` guards.

use std::fs;

use anneal_audit::TargetRole;

use super::super::{Fixture, with_spec_preflight};

pub(super) fn run(spec_base: &str, vectors: &[(&str, &str, &str)]) {
    // 2. End-to-end `run_target` and sandboxed wire-protocol
    //    `inspect_spec_preflight` checks proving `"spec-preflight"` halts with
    //    exit code 1 inside `ExecSeal` BEFORE any target compilation.
    for (label, snippet, expected) in [
        ("e2e-eval", "#eval 1\n", "unsupported command"),
        (
            "e2e-include-str",
            "def s := include_str \"foo\"\n",
            "disallowed syntax Lean.includeStr",
        ),
    ] {
        let mut e2e_f = Fixture::new(
            "import Expected\n\
             theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
        );
        e2e_f.set(
            "Spec",
            TargetRole::Specification,
            &format!("import Model\n{snippet}{spec_base}"),
        );
        let mut c = e2e_f.cargo_checker();
        c.set_allow_unpinned_lean(true);
        let err = c.run_target(&e2e_f.request).unwrap_err();
        assert_eq!(err.code, 1, "{label}: {err}");
        assert_eq!(err.phase, "spec-preflight", "{label}: {err}");
        assert!(err.message.contains(expected), "{label}: {err}");
    }

    let mut base_fixture = Fixture::new(
        "import Expected\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let mut unpinned = base_fixture.cargo_checker();
    unpinned.set_allow_unpinned_lean(true);
    base_fixture.set(
        "Spec",
        TargetRole::Specification,
        &format!("import Model\n{spec_base}"),
    );
    unpinned.run_target(&base_fixture.request).unwrap();

    let wire_samples = [
        "ns-init",
        "ns-internal-uv",
        "decl-bare-nat",
        "axiom-decl",
        "partial-def",
        "unsafe-rec-ident",
        "open-platform-target",
        "attr-impl-by",
        "deriving-unknown",
        "tactic-decide-native",
        "term-quot",
        "auto-param-exploit",
        "scoped-instance",
        "cmd-in-opt-auto-implicit-true",
        "term-get-elem-bang",
        "ident-list-head-bang",
        "ident-option-get-bang",
        "do-while",
        "term-default-or-of-nonempty",
        "term-value-of",
        "open-only-uv",
        "open-renaming-uv",
        "export-uv",
        "export-alias-expected",
        "export-alias-io",
        "export-alias-opt-param",
        "open-renaming-chained-uv",
        "open-renaming-alias-expected",
        "open-renaming-alias-trusted",
        "open-renaming-alias-opt-param",
        "open-renaming-alias-lean",
        "open-std-async",
        "ns-expected",
        "ns-captured",
        "ns-spec-preflight",
        "ns-trusted-boundary",
    ];
    for (idx, (label, snippet, expected)) in vectors
        .iter()
        .filter(|(label, _, _)| wire_samples.contains(label))
        .enumerate()
    {
        let path = base_fixture.root.join(format!("neg_spec_{idx:03}.lean"));
        fs::write(&path, format!("import Model\n{snippet}{spec_base}")).unwrap();
        let err = unpinned
            .inspect_spec_preflight(&[("Spec".to_owned(), path)])
            .unwrap_err();
        assert_eq!(err.code, 1, "{label}: {err}");
        assert_eq!(err.phase, "spec-preflight", "{label}: {err}");
        assert!(
            err.message.contains(expected),
            "{label}: expected {expected:?} in {err}"
        );
    }

    // 3. `SpecPreflight.lean`'s `"spec-preflight"`, which serves the NDJSON
    //    comparator route, admits the base specification during `run_target`
    //    and rejects every wire sample with the same reason on the pinned
    //    toolchain.
    with_spec_preflight(&base_fixture);
    let mut via_sp = base_fixture.cargo_checker();
    via_sp.set_allow_unpinned_lean(true);
    via_sp.set_spec_preflight_mode_via_spec_preflight(true);
    via_sp.run_target(&base_fixture.request).unwrap();
    assert!(
        via_sp.stage().join("control/SpecPreflight.olean").is_file(),
        "`\"spec-preflight\"` did not run SpecPreflight.lean"
    );
    for (idx, (label, snippet, expected)) in
        vectors.iter().filter(|(label, _, _)| wire_samples.contains(label)).enumerate()
    {
        let path = base_fixture.root.join(format!("neg_spec_sp_{idx:03}.lean"));
        fs::write(&path, format!("import Model\n{snippet}{spec_base}")).unwrap();
        let err = via_sp.inspect_spec_preflight(&[("Spec".to_owned(), path)]).unwrap_err();
        assert_eq!(err.code, 1, "SpecPreflight {label}: {err}");
        assert_eq!(err.phase, "spec-preflight", "SpecPreflight {label}: {err}");
        assert!(
            err.message.contains(expected),
            "SpecPreflight {label}: expected {expected:?} in {err}"
        );
    }
}

// Direct wire-protocol SpecPreflight.lean header, module-mode, attribute,
// set_option, System.Platform, and multi-spec grouped run_target guards.
#[test]
fn wire_protocol_spec_preflight_header_modifier_and_grouped_guards() {
    let ok = "def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n";
    let pf =
        "import Expected\ntheorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n";
    let mut f = Fixture::new(pf);
    f.set("Spec", TargetRole::Specification, &format!("import Model\n{ok}"));
    with_spec_preflight(&f);
    let mut sp = f.cargo_checker();
    sp.set_allow_unpinned_lean(true);
    sp.set_spec_preflight_mode_via_spec_preflight(true);
    sp.run_target(&f.request).unwrap();

    let mod_ok = format!(
        "module\nimport Model\n@[expose] public section\n\
         @[expose] public def Spec.ex (n : Nat) : Nat := n\nend\n{ok}"
    );
    let plat_ok = format!(
        "import Model\nopen System.Platform (numBits)\nset_option linter.all true in\n\
         @[simp high] theorem Spec.t : True := trivial\n\
         def Spec.bits : Nat := System.Platform.numBits\n{ok}"
    );
    for (idx, body) in [("mod-ok", mod_ok), ("plat-ok", plat_ok)] {
        let p = f.root.join(format!("pos_{idx}.lean"));
        fs::write(&p, body).unwrap();
        let res = sp.inspect_spec_preflight(&[("Spec".to_owned(), p)]).unwrap();
        assert_eq!(res["checked"], serde_json::json!(["Spec"]), "{idx}: {res}");
    }

    let m = |s: &str| format!("import Model\n{s}\n{ok}");
    for (tag, body, want) in [
        ("hdr-err", "import\n".to_owned(), "header parser error"),
        ("hdr-all", format!("module\nimport all Model\n{ok}"), "import modifiers"),
        ("hdr-meta", format!("module\nmeta import Model\n{ok}"), "unsupported syntax kind"),
        ("hdr-lean", format!("import Lean.Parser\n{ok}"), "disallowed sysroot import"),
        ("nonmod-pub", m("public def Spec.p := 0"), "unsupported declaration modifier"),
        ("nonmod-exp-d", m("@[expose] def Spec.e := 0"), "unsupported attribute expose"),
        ("nonmod-exp-s", m("@[expose] section S\nend S"), "unsupported section/namespace modifier"),
        ("attr-erase", m("attribute [-expose] Nat.add"), "unsupported attribute removal expose"),
        (
            "attr-ext",
            m("@[ext 1 + 1] structure Spec.S where"),
            "unsupported arguments on ext attribute",
        ),
        (
            "attr-spec",
            m("@[specialize IO.println] def Spec.s := 0"),
            "unsupported arguments on specialize attribute",
        ),
        ("opt-pp", m("set_option pp.all true in def Spec.x := 0"), "unsupported option pp.all"),
        (
            "opt-lint",
            m("set_option linter.unusedVariables 1 in def Spec.x := 0"),
            "boolean literal",
        ),
        ("opt-hb", m("set_option maxHeartbeats true in def Spec.x := 0"), "numeric literal"),
        ("cmd-err", m("def Spec.bad :="), "command parser error"),
        ("plat-bad", m("open System.Platform (FS)"), "disallowed open item System.Platform.FS"),
        (
            "mod-meta-s",
            format!("module\nmeta section S\nend S\n{ok}"),
            "unsupported section/namespace modifier",
        ),
    ] {
        let p = f.root.join(format!("neg_{tag}.lean"));
        fs::write(&p, body).unwrap();
        let err = sp.inspect_spec_preflight(&[("Spec".to_owned(), p)]).unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "spec-preflight"), "{tag}: {err}");
        assert!(err.message.contains(want), "{tag}: expected {want:?} in {err}");
    }

    let mut multi = Fixture::new(pf);
    multi.set("Spec", TargetRole::Specification, &format!("import Model\n{ok}"));
    multi.set(
        "SpecB",
        TargetRole::Specification,
        "import Model\n#eval 1\ndef SpecB.ok : Prop := True\n",
    );
    multi.set(
        "Expected",
        TargetRole::Expected,
        "import Captured\nimport Spec\nimport SpecB\n\
         def Expected.claim : Prop := Spec.specs Captured.program ∧ SpecB.ok\n",
    );
    with_spec_preflight(&multi);
    let mut mc = multi.cargo_checker();
    mc.set_allow_unpinned_lean(true);
    mc.set_spec_preflight_mode_via_spec_preflight(true);
    let err = mc.run_target(&multi.request).unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "spec-preflight"), "multi: {err}");
    assert!(err.message.contains("unsupported command"), "multi: {err}");
}
