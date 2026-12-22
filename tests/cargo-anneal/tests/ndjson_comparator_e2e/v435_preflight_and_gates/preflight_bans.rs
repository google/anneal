// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Reserved module root and `#4130` `SpecPreflight.lean` ban tests on
//! Lean `v4.35.0`.

use super::*;

pub(super) fn run() {
    let Some(lean) =
        require_or_skip_v435_lean("spec_preflight_enforces_4130_bans_and_module_reservation_on_v435")
    else {
        return;
    };
    let mut checker = new_v435_checker(&lean);

    // 1. Reserved toolchain/inspector roots must fail closed before preflight.
    for reserved in ["SpecPreflight", "SpecPreflight.Extra", "TrustedBoundary", "Init.System.IO"] {
        let tmp = TempDir::new().unwrap();
        let mut req = build_scalar_target_request(tmp.path(), SCALAR_SPEC, SCALAR_PROOF, false);
        let dummy_src = tmp.path().join("Reserved.lean");
        let bytes = b"prelude\n";
        fs::write(&dummy_src, bytes).unwrap();
        req.modules.push(TargetModule {
            module: reserved.to_owned(),
            source: dummy_src,
            expected_sha256: sha256_bytes(bytes),
            role: TargetRole::Proof,
        });
        let err = checker.run_target(&req).unwrap_err();
        assert_eq!(err.code, 1, "reserved module `{reserved}` must fail with policy code 1: {err}");
        assert_eq!(err.phase, "target-input", "{err}");
    }

    // 2. #4130 spec-preflight parser/identifier bans must hold in
    // `SpecPreflight.lean` on Lean v4.35.0 (not only `TrustedBoundary.lean`).
    let cases = [
        ("term-panic", "def p : Nat := panic! \"boom\"\n", "Lean.Parser.Term.panic"),
        ("direct-panic-core", "def pc : Nat := panicCore \"boom\"\n", "panicCore"),
        (
            "term-mod-cast",
            "theorem mc (n : Nat) : (n : Int) = (n : Int) := mod_cast (rfl : n = n)\n",
            "Lean.modCast",
        ),
        (
            "contract-decl-val",
            "def contracted (n : Nat) : Nat\nrequires True\nensures _ => True\n:= n\n",
            "Lean.Parser.Command.contractDeclVal",
        ),
        ("term-qed-try", "theorem t : True := ∎\n", "«term∎»"),
        ("ns-init", "end Spec\nnamespace Init\nend Init\nnamespace Spec\n", "reserved namespace Init"),
        ("ns-std", "end Spec\nnamespace Std\nend Std\nnamespace Spec\n", "reserved namespace Std"),
        ("ns-nat", "end Spec\nnamespace Nat\nend Nat\nnamespace Spec\n", "reserved namespace Nat"),
        (
            "ns-internal-uv",
            "end Spec\nnamespace Internal.UV\nend Internal.UV\nnamespace Spec\n",
            "Internal.UV",
        ),
        (
            "ns-root-trusted",
            "end Spec\nnamespace _root_.Trusted\nend _root_.Trusted\nnamespace Spec\n",
            "_root_.Trusted",
        ),
        ("decl-bare-nat", "end Spec\ndef Nat : Nat := 0\nnamespace Spec\n", "reserved namespace Nat"),
    ];
    for (label, snippet, expected_tok) in cases {
        let mut bad_spec = SCALAR_SPEC.replace("end Spec", &format!("{snippet}\nend Spec"));
        if label == "term-qed-try" {
            bad_spec = bad_spec.replace(
                "import Trusted.MirSemantics",
                "import Trusted.MirSemantics\npublic import Init",
            );
        }
        let tmp = TempDir::new().unwrap();
        let req = build_scalar_target_request(tmp.path(), &bad_spec, SCALAR_PROOF, false);
        let err = checker.run_target(&req).unwrap_err();
        assert_eq!(err.code, 1, "{label} must fail with policy code 1: {err}");
        assert_eq!(err.phase, "spec-preflight", "{label}: {err}");
        assert!(
            err.message.contains(expected_tok),
            "{label}: expected `{expected_tok}` in `{}`",
            err.message
        );
    }
}

#[test]
fn rejects_additional_reserved_modules_and_role_errors_on_v435() {
    let Some(lean) =
        require_or_skip_v435_lean("rejects_additional_reserved_modules_and_role_errors_on_v435")
    else {
        return;
    };
    let mut checker = new_v435_checker(&lean);
    let tmp = TempDir::new().unwrap();
    let dummy_src = tmp.path().join("Dummy.lean");
    let bytes = b"prelude\n";
    fs::write(&dummy_src, bytes).unwrap();
    let sha = sha256_bytes(bytes);

    // Reject sysroot roots, duplicate names, and malformed module identifiers.
    for mod_name in
        ["Lean", "Lean.Elab", "Std", "Std.Data.Custom", "Lake", "Lake.DSL", "Spec", "Bad-Mod", ""]
    {
        let mut req = build_scalar_target_request(tmp.path(), SCALAR_SPEC, SCALAR_PROOF, false);
        req.modules.push(TargetModule {
            module: mod_name.to_owned(),
            source: dummy_src.clone(),
            expected_sha256: sha.clone(),
            role: TargetRole::Proof,
        });
        let err = checker.run_target(&req).unwrap_err();
        assert_eq!(err.code, 1, "{mod_name}: {err}");
        assert_eq!(err.phase, "target-input", "{mod_name}: {err}");
        assert!(err.message.contains("duplicate, reserved or invalid module"), "{mod_name}: {err}");
    }

    // Reject target requests missing a required Specification module role.
    let mut no_spec = build_scalar_target_request(tmp.path(), SCALAR_SPEC, SCALAR_PROOF, false);
    for m in &mut no_spec.modules {
        if m.role == TargetRole::Specification {
            m.role = TargetRole::Proof;
        }
    }
    let err = checker.run_target(&no_spec).unwrap_err();
    assert_eq!(err.code, 1, "missing spec role: {err}");
    assert_eq!(err.phase, "target-input", "{err}");
    assert!(err.message.contains("missing or incorrect target authority roles"), "{err}");
}

#[test]
fn rejects_additional_4130_spec_preflight_bans_on_v435() {
    let Some(lean) =
        require_or_skip_v435_lean("rejects_additional_4130_spec_preflight_bans_on_v435")
    else {
        return;
    };
    let mut checker = new_v435_checker(&lean);

    // Exercise untested declaration, modifier, command, tactic, option, attr,
    // open/export, bang/_unsafe_rec/optParam identifier, and namespace bans.
    let cases: &[(bool, &str, &str)] = &[
        (false, concat!("ax", "iom badAx : False\n"), "unsupported declaration kind"),
        (false, "opaque badOp : Nat\n", "unsupported declaration kind"),
        (false, "example : True := trivial\n", "unsupported declaration kind"),
        (false, "partial def p : Nat → Nat | n => p n\n", "unsupported declaration modifier"),
        (false, "unsafe def u : Nat := 0\n", "unsupported declaration modifier"),
        (false, "meta def m : Nat := 0\n", "unsupported declaration modifier"),
        (false, "@[scoped simp] theorem sc : True := trivial\n", "only global or local attributes"),
        (false, "#eval 1\n", "unsupported command"),
        (false, "#check Nat\n", "unsupported command"),
        (false, concat!("theorem s : False := sor", "ry\n"), "disallowed syntax"),
        (true, "def inc : String := include_str \"missing.txt\"\n", "disallowed syntax"),
        (false, "def q := `foo\n", "disallowed syntax"),
        (false, "theorem ad : False := by admit\n", "unsupported tactic"),
        (true, "theorem nd : True := by native_decide\n", "unsupported tactic"),
        (true, "theorem dn : True := by decide +native\n", "unsupported decide config option"),
        (false, "@[csimp] theorem cs : True := trivial\n", "unsupported attribute csimp"),
        (false, "@[extern \"c_fn\"] def ex : Nat := 0\n", "unsupported attribute kind"),
        (
            true,
            "structure S where x : Nat\nderiving TypeName\n",
            "unsupported deriving class TypeName",
        ),
        (false, "set_option pp.all true\n", "unsupported option pp.all"),
        (false, "open IO\n", "cannot open forbidden namespace IO"),
        (false, "open System.Platform\n", "cannot open forbidden namespace System.Platform"),
        (false, "open System.Platform (foo)\n", "disallowed open item System.Platform.foo"),
        (true, "export IO (println)\n", "cannot export forbidden namespace IO"),
        (true, "def b (xs : List Nat) : Nat := xs.head!\n", "disallowed identifier"),
        (false, "def ur : Nat := Nat._unsafe_rec\n", "disallowed _unsafe_rec identifier"),
        (false, "def op (n : optParam Nat 0) : Nat := n\n", "disallowed identifier"),
        (
            false,
            "end Spec\nnamespace Lean\nend Lean\nnamespace Spec\n",
            "disallowed reference Lean",
        ),
    ];
    let ns_cases = ["Captured", "Expected", "Anneal", "Quot"].into_iter().map(|ns| {
        (
            false,
            format!("end Spec\nnamespace {ns}\nend {ns}\nnamespace Spec\n"),
            format!("reserved namespace {ns}"),
        )
    });
    for (with_init, snip, exp) in
        cases.iter().map(|&(w, s, e)| (w, s.to_owned(), e.to_owned())).chain(ns_cases)
    {
        let mut spec = SCALAR_SPEC.replace("end Spec", &format!("{snip}\nend Spec"));
        if with_init {
            spec = spec.replace(
                "import Trusted.MirSemantics",
                "import Trusted.MirSemantics\npublic import Init",
            );
        }
        let tmp = TempDir::new().unwrap();
        let req = build_scalar_target_request(tmp.path(), &spec, SCALAR_PROOF, false);
        let err = match checker.run_target(&req) {
            Err(err) => err,
            Ok(_) => panic!("{snip}: expected policy error, got Ok"),
        };
        assert_eq!(err.code, 1, "{snip}: {err}");
        assert_eq!(err.phase, "spec-preflight", "{snip}: {err}");
        assert!(err.message.contains(&exp), "{snip}: expected `{exp}` in `{}`", err.message);
    }

    // Reject `public section` and `public` modifiers when `module` is absent.
    let non_mod_sec = SCALAR_SPEC.replace("module\n", "").replace("public import ", "import ");
    let non_mod_def = non_mod_sec
        .replace("@[expose] public section\n", "")
        .replace("end Spec\n\nend", "public def pu : Nat := 0\nend Spec");
    for (label, spec_src, expected) in [
        ("non-mod-public-section", non_mod_sec, "unsupported section/namespace modifier"),
        ("non-mod-public-def", non_mod_def, "unsupported declaration modifier"),
    ] {
        let tmp = TempDir::new().unwrap();
        let req = build_scalar_target_request(tmp.path(), &spec_src, SCALAR_PROOF, false);
        let err = match checker.run_target(&req) {
            Err(err) => err,
            Ok(_) => panic!("{label}: expected policy error, got Ok"),
        };
        assert_eq!(err.code, 1, "{label}: {err}");
        assert_eq!(err.phase, "spec-preflight", "{label}: {err}");
        assert!(err.message.contains(expected), "{label}: {err}");
    }
}
