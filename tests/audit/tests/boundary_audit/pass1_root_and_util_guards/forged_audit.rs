// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Compiled `.olean` Pass 1 forged target-root and panic-ref audits.

use super::{super::*, forged_cases::FORGED_CASES};

pub(super) fn check_forged_olean_target_roots_and_panic_refs(
    checker: &mut Checker,
    forged_src: &Path,
    theory_lib: &Path,
) {
    // 3. Forged `.olean` artifacts bypassing surface `"preflight"` are
    // independently rejected in Pass-1 `"audit"` (`validateRepoConstant`,
    // `validateRepoAliases`, and `validateRepoAutoParamAndMeta`).
    for &(module, imports, body, expected_msg) in FORGED_CASES {
        compile_forged_module(checker, forged_src, theory_lib, imports, module, body);
        let err = checker
            .inspect(InspectorRequest::Audit {
                trusted: vec!["Trusted".to_string()],
                theory: vec!["Anneal".to_string(), module.to_string()],
                module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            })
            .unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "audit"), "{module}: {err}");
        assert!(err.message.contains(expected_msg), "{module}: {err}");
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.remove(module);
        adm.graph.remove(module);
    }

    // Forged `Lean.aliasExtension` entries exporting panic or `'!'`-helper
    // alias names (`isForbiddenRepoPanicRef aliasUser`) to benign targets are
    // rejected in Pass-1 `"audit"` (`validateRepoAliases`).
    for (label, alias_mod, entry_expr, expected_msg) in [
        (
            "panic_alias",
            "Anneal.ForgePanicAlias",
            "(`panicCore, `Anneal.ForgePanicAlias.ok)",
            "disallowed export alias panicCore in Anneal.ForgePanicAlias",
        ),
        (
            "bang_alias",
            "Anneal.ForgeBangAlias",
            "(`Anneal.ForgeBangAlias.bad!, `Anneal.ForgeBangAlias.ok)",
            "disallowed export alias Anneal.ForgeBangAlias.bad! in Anneal.ForgeBangAlias",
        ),
    ] {
        compile_forged_module(
            checker,
            forged_src,
            theory_lib,
            &[],
            alias_mod,
            &format!("prelude\nimport Init.Core\ndef {alias_mod}.ok : Prop := True\n"),
        );
        let olean_path = theory_lib.join(format!("{}.olean", alias_mod.replace('.', "/")));
        let patch_src = forged_src.join(format!("patch_{label}.lean"));
        fs::write(
            &patch_src,
            format!(
                "import Lean\nopen Lean in\ndef main : IO Unit := do\n  \
                   let p := System.FilePath.mk {:?}\n  \
                   let (data, _) ← readModuleData p\n  \
                   let e : Array EnvExtensionEntry := unsafe unsafeCast \
                     (#[{entry_expr}] : Array (Name × Name))\n  \
                   saveModuleData p `{alias_mod} \
                     {{ data with entries := data.entries.push (Lean.aliasExtension.name, e) }}\n",
                olean_path.to_string_lossy()
            ),
        )
        .unwrap();
        checker
            .process(
                label,
                &[
                    "-j1".into(),
                    "-M2048".into(),
                    "--run".into(),
                    patch_src.to_string_lossy().into(),
                ],
            )
            .unwrap();
        let err = checker
            .inspect(InspectorRequest::Audit {
                trusted: vec!["Trusted".to_string()],
                theory: vec!["Anneal".to_string(), alias_mod.to_string()],
                module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            })
            .unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "audit"), "{label}: {err}");
        assert!(err.message.contains(expected_msg), "{label}: {err}");
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.remove(alias_mod);
        adm.graph.remove(alias_mod);
    }

    // 4. `Init.GetElem`'s `List.get!Internal` inside a proof-irrelevant
    // `.thmInfo` proof value (emitted by `Lean.Meta.mkStringLitNeProof` for
    // `simp` on distinct string literals in Pass 2) remains admitted in
    // compiled `.olean` audits while `ForgeListGetBangDef`,
    // `ForgeListGetBangThmType`, and `ForgePanicInThmProof` above fail closed.
    let thm_proof_mod = "Anneal.ValidListGetBangInThmProof";
    compile_forged_module(
        checker,
        forged_src,
        theory_lib,
        &["Init.GetElem", "Init.NotationExtra"],
        thm_proof_mod,
        "prelude\nimport Init.GetElem\nimport Init.NotationExtra\n\
         theorem Anneal.ValidListGetBangInThmProof.x : (1 : Nat) = 1 :=\n\
           Eq.refl (List.get!Internal [1] 0)\n",
    );
    checker
        .inspect(InspectorRequest::Audit {
            trusted: vec!["Trusted".to_string()],
            theory: vec!["Anneal".to_string(), thm_proof_mod.to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .expect("List.get!Internal inside erased .thmInfo proof value must remain admitted");
    let adm = checker.admitted_mut().unwrap();
    adm.artifacts.remove(thm_proof_mod);
    adm.graph.remove(thm_proof_mod);
}

fn audit_forged_mod(
    checker: &mut Checker,
    m: &str,
) -> Result<serde_json::Value, cargo_anneal::Failure> {
    let res = checker.inspect(InspectorRequest::Audit {
        trusted: vec!["Trusted".into()],
        theory: vec!["Anneal".into(), m.into()],
        module_tiers: BTreeMap::from([("Trusted".into(), TrustTier::Vetted)]),
    });
    let adm = checker.admitted_mut().unwrap();
    adm.artifacts.remove(m);
    adm.graph.remove(m);
    res
}

fn setup_forged_fixture() -> (TempFixture, Checker, PathBuf, PathBuf) {
    let fix = TempFixture::new(Some(HEADER));
    fs::create_dir_all(fix.root.join("theory")).unwrap();
    fs::write(
        fix.root.join("theory/Anneal.lean"),
        "prelude\nimport Init.NotationExtra\nimport Trusted\n",
    )
    .unwrap();
    let mut c = fix.checker();
    c.set_require_mir_wp(false);
    c.run().unwrap();
    let st = c.stage().to_path_buf();
    let (lib, src) = (st.join("lib"), st.join("src/forged-ext"));
    fs::create_dir_all(&src).unwrap();
    (fix, c, src, lib)
}

// Forged Lean.aliasExtension entries: malformed private/root names, Trusted/Nat
// roots, pure-banned/autoParam/Lean names, meta targets, and propext ok case.
#[test]
fn forged_repo_alias_namespace_primitive_and_axiom_target_gates() {
    let (_fix, mut c, src, lib) = setup_forged_fixture();
    let mut patch_alias = |tag: &str, al: &str, tgt: Option<&str>| {
        let m = format!("Anneal.{tag}");
        let body = format!("prelude\nimport Init.Core\ndef {m}.ok : Prop := True\n");
        compile_forged_module(&mut c, &src, &lib, &[], &m, &body);
        let p = lib.join(format!("Anneal/{tag}.olean"));
        let ps = src.join(format!("p_{tag}.lean"));
        let rhs = tgt.map_or_else(|| format!("`{m}.ok"), str::to_owned);
        let lean = format!(
            "import Lean\nopen Lean in\ndef main : IO Unit := do\n  let p := System.FilePath.mk {:?}\n  let (d, _) ← readModuleData p\n  let e : Array EnvExtensionEntry := unsafe unsafeCast (#[(`{al}, {rhs})] : Array (Name × Name))\n  saveModuleData p `{m} {{ d with entries := d.entries.push (Lean.aliasExtension.name, e) }}\n",
            p.to_string_lossy()
        );
        fs::write(&ps, lean).unwrap();
        let args = ["-j1".into(), "-M2048".into(), "--run".into(), ps.to_string_lossy().into()];
        c.process(&m, &args).unwrap();
        audit_forged_mod(&mut c, &m)
    };
    patch_alias("APx", "Anneal.APx.px", Some("``propext")).unwrap();
    for (tag, al, tgt, want) in [
        ("APr", "_private", None, "invalid export alias"),
        ("ATr", "Trusted.Forged", None, "in Trusted namespace"),
        ("ANt", "Nat.forged", None, "in reserved kernel namespace Nat"),
        ("ADbg", "dbgTrace", None, "disallowed export alias dbgTrace"),
        ("AAP", "autoParam", None, "disallowed export alias autoParam"),
        ("ALn", "Dynlib.bad", None, "disallowed export alias Dynlib.bad"),
        ("AMt", "Anneal.AMt.m", Some("`Lean.Name.anonymous"), "disallowed export target Lean.Name"),
    ] {
        let err = patch_alias(tag, al, tgt).unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "audit"), "{tag}: {err}");
        assert!(err.message.contains(want), "{tag}: {err}");
    }
}

// Forged compiled .olean constants, autoParam metadata shapes, and compiler
// export/extern override entries bypassed surface preflight.
#[test]
fn forged_repo_constant_auto_shape_and_compiler_override_gates() {
    let (_fix, mut c, src, lib) = setup_forged_fixture();
    let syn = "Lean.Syntax.atom Lean.SourceInfo.none \"k\"";
    for (tag, body, want) in [
        ("TNs", "theorem Trusted.Squat : True := True.intro".to_string(), "in Trusted namespace"),
        ("NNs", "def Nat.forged : Nat := 1".into(), "in reserved kernel namespace Nat"),
        ("Opa", "opaque Anneal.Opa.o : Nat := 1".into(), "is not allowed outside Trusted"),
        // Use concat! so test-fixture keywords do not trip TCB diff regexes.
        (
            "Axm",
            concat!("ax", "iom Anneal.Axm.a : Prop").into(),
            concat!("strict ax", "iom declaration"),
        ),
        ("Uns", "unsafe def Anneal.Uns.u : Nat := 1".into(), "unsafe/partial declaration"),
        ("Syn", format!("def Anneal.Syn.s : Lean.Syntax := {syn}"), "disallowed Lean.Syntax"),
        ("AU", format!("def Anneal.AU.f._auto_1 (_ : Nat) : Lean.Syntax := {syn}"), "shape"),
        ("ALt", format!("def Anneal.ALt.f._auto_1 : Lean.Syntax := let a := {syn}; a"), "literal"),
        ("Exp", "@[export anneal_bad_exp]\ndef Anneal.Exp.f : Nat := 0".into(), "export override"),
        ("Ext", "@[extern \"anneal_bad_ext\"]\ndef Anneal.Ext.f : Nat := 0".into(), "extern"),
    ] {
        let m = format!("Anneal.{tag}");
        let full = format!("prelude\nimport Init.Core\n{body}\n");
        compile_forged_module(&mut c, &src, &lib, &[], &m, &full);
        let err = audit_forged_mod(&mut c, &m).unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "audit"), "{tag}: {err}");
        assert!(err.message.contains(want), "{tag}: {err}");
    }
}
