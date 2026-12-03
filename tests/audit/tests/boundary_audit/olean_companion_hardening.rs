// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pass 1 and Pass 2 `.olean` companion parity, pre-import alignment/header
//! checks, post-replay `sameConstantShape` parity, vendor Miri companion,
//! override, alias, and alternate-cone checks, and Pass 2 `module`-mode
//! sidecar promotion.

use super::*;

fn compile_3part_module(
    checker: &mut Checker,
    stage: &Path,
    out_root: &Path,
    src_root: &Path,
    module: &str,
    src_body: &str,
    edges: Vec<ImportEdge>,
) -> (PathBuf, PathBuf, PathBuf) {
    let rel = module.replace('.', "/");
    let src_path = src_root.join(format!("{rel}.lean"));
    fs::create_dir_all(src_path.parent().unwrap()).unwrap();
    fs::write(&src_path, src_body).unwrap();
    let setup = checker.write_setup_json(module, &edges).unwrap();
    let out_o = out_root.join(format!("{rel}.olean"));
    fs::create_dir_all(out_o.parent().unwrap()).unwrap();
    let lean_path = env::join_paths([stage.join("lib"), out_root.to_path_buf()]).unwrap();
    checker
        .process_with_path(
            &format!("compile-3part-{module}"),
            &[
                "-j1".to_string(),
                "-M2048".to_string(),
                "-t0".to_string(),
                "-R".to_string(),
                src_root.to_string_lossy().into_owned(),
                "--setup".to_string(),
                setup.to_string_lossy().into_owned(),
                "-o".to_string(),
                out_o.to_string_lossy().into_owned(),
                src_path.to_string_lossy().into_owned(),
            ],
            Some(&lean_path),
        )
        .unwrap();
    let out_s = out_root.join(format!("{rel}.olean.server"));
    let out_p = out_root.join(format!("{rel}.olean.private"));
    assert!(out_o.exists() && out_s.exists() && out_p.exists());
    for ext in ["ir", "ir.sig"] {
        let _ = fs::remove_file(out_root.join(format!("{rel}.{ext}")));
    }
    (out_o, out_s, out_p)
}

fn register_pass1_module(checker: &mut Checker, module: &str, dir: &Path, edges: &[ImportEdge]) {
    let rel = module.replace('.', "/");
    let arts = ModuleArtifacts::from_available(
        &BTreeMap::from([
            ("olean", dir.join(format!("{rel}.olean")).to_string_lossy().into_owned()),
            (
                "olean.server",
                dir.join(format!("{rel}.olean.server")).to_string_lossy().into_owned(),
            ),
            (
                "olean.private",
                dir.join(format!("{rel}.olean.private")).to_string_lossy().into_owned(),
            ),
        ]),
        "test",
        String::new,
    )
    .unwrap();
    let adm = checker.admitted_mut().unwrap();
    adm.artifacts.insert(module.to_string(), arts);
    adm.graph.insert(module.to_string(), edges.to_vec());
}

fn unregister_pass1_module(checker: &mut Checker, module: &str) {
    let adm = checker.admitted_mut().unwrap();
    adm.artifacts.remove(module);
    adm.graph.remove(module);
}

#[test]
fn rejects_forged_companions_alignment_and_recursor_shape_across_repo_passes() {
    let fix = TempFixture::new(None);
    let mut checker = fix.checker();
    checker.set_require_mir_wp(false);
    checker.run().unwrap();
    let stage = checker.stage().to_path_buf();
    let lib_dir = stage.join("lib");
    let work_dir = stage.join("companion-hardening");
    let src_dir = work_dir.join("src");
    let clean_dir = work_dir.join("clean");
    fs::create_dir_all(&src_dir).unwrap();
    fs::create_dir_all(&clean_dir).unwrap();

    let init_core_edge = ImportEdge {
        module: "Init.Core".to_string(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    };
    let (clean_o, clean_s, clean_p) = compile_3part_module(
        &mut checker,
        &stage,
        &clean_dir,
        &src_dir,
        "Anneal.CompMod",
        "module\nprelude\npublic import Init.Core\n@[expose] public section\n\
         def Anneal.CompMod.ok : Nat := 1\nend\n",
        vec![init_core_edge.clone()],
    );

    // Forge 3 poisoned companion variants while keeping `.olean.private` clean:
    // (a) injected `axiom` in `.olean` (part 0),
    // (b) extra import in `.olean.server` (part 1),
    // (c) forged `extraConstNames` entry in `.olean` (part 0).
    let ax_dir = work_dir.join("forged-ax");
    let imp_dir = work_dir.join("forged-imp");
    let extra_dir = work_dir.join("forged-extra");
    for d in [&ax_dir, &imp_dir, &extra_dir] {
        fs::create_dir_all(d.join("Anneal")).unwrap();
    }
    let forge_script = format!(
        "import Lean.Elab.Import\n\
         open Lean\n\
         def main : IO Unit := do\n\
           let parts ← readModuleDataParts #[{:?}, {:?}, {:?}]\n\
           let #[(md0, _), (md1, _), (md2, _)] := parts | throw <| IO.userError \"expected 3 parts\"\n\
           let badAx : ConstantInfo := .axiomInfo {{ name := `Anneal.CompMod.forgedAx, levelParams := [], type := .const `False [], isUnsafe := false }}\n\
           saveModuleDataParts `Anneal.CompMod #[\n\
             ({:?}, {{ md0 with constNames := md0.constNames.push badAx.name, constants := md0.constants.push badAx }}),\n\
             ({:?}, md1),\n\
             ({:?}, md2)]\n\
           saveModuleDataParts `Anneal.CompMod #[\n\
             ({:?}, md0),\n\
             ({:?}, {{ md1 with imports := md1.imports.push {{ module := `Init.Prelude }} }}),\n\
             ({:?}, md2)]\n\
           saveModuleDataParts `Anneal.CompMod #[\n\
             ({:?}, {{ md0 with extraConstNames := md0.extraConstNames.push `True.intro }}),\n\
             ({:?}, md1),\n\
             ({:?}, md2)]\n",
        clean_o.to_string_lossy(),
        clean_s.to_string_lossy(),
        clean_p.to_string_lossy(),
        ax_dir.join("Anneal/CompMod.olean").to_string_lossy(),
        ax_dir.join("Anneal/CompMod.olean.server").to_string_lossy(),
        ax_dir.join("Anneal/CompMod.olean.private").to_string_lossy(),
        imp_dir.join("Anneal/CompMod.olean").to_string_lossy(),
        imp_dir.join("Anneal/CompMod.olean.server").to_string_lossy(),
        imp_dir.join("Anneal/CompMod.olean.private").to_string_lossy(),
        extra_dir.join("Anneal/CompMod.olean").to_string_lossy(),
        extra_dir.join("Anneal/CompMod.olean.server").to_string_lossy(),
        extra_dir.join("Anneal/CompMod.olean.private").to_string_lossy(),
    );
    run_lean_script(
        &mut checker,
        "forge-repo-companions",
        &work_dir.join("forge_repo_companions.lean"),
        &forge_script,
    );

    let comp_cases = [
        (
            "injected-axiom",
            &ax_dir,
            "companion constant Anneal.CompMod.forgedAx missing from private inventory of Anneal.CompMod",
        ),
        ("forged-imports", &imp_dir, "mismatched companion imports in Anneal.CompMod"),
        (
            "forged-extra-const",
            &extra_dir,
            "companion extraConstName True.intro missing from private inventory of Anneal.CompMod",
        ),
    ];

    checker.set_expected_is_module_for_test(BTreeMap::from([
        ("Trusted".to_string(), false),
        ("Anneal.CompMod".to_string(), true),
    ]));
    for (label, dir, want) in comp_cases {
        register_pass1_module(&mut checker, "Anneal.CompMod", dir, &[init_core_edge.clone()]);
        let err1 = checker
            .inspect(InspectorRequest::Audit {
                trusted: vec!["Trusted".to_string()],
                theory: vec!["Anneal.CompMod".to_string()],
                module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            })
            .unwrap_err();
        assert_eq!((err1.code, err1.phase.as_str()), (1, "audit"), "p1-{label}: {err1}");
        assert!(err1.message.contains(want), "p1-{label}: {err1}");
        unregister_pass1_module(&mut checker, "Anneal.CompMod");

        let err2 = checker
            .inspect(InspectorRequest::CorrespondenceAudit {
                search_path: vec![lib_dir.clone(), dir.clone()],
                trusted: vec!["Trusted".to_string()],
                corr_trusted: Vec::new(),
                theory: Vec::new(),
                corr_theory: vec!["Anneal.CompMod".to_string()],
                vendor_miri: Vec::new(),
                module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            })
            .unwrap_err();
        assert_eq!(
            (err2.code, err2.phase.as_str()),
            (1, "correspondence-audit"),
            "p2-{label}: {err2}"
        );
        assert!(err2.message.contains(want), "p2-{label}: {err2}");
    }

    // Pre-import `isModule` mismatch and unaligned root pointer in Pass 1 and
    // Pass 2.
    checker.set_expected_is_module_for_test(BTreeMap::from([
        ("Trusted".to_string(), false),
        ("Anneal.CompMod".to_string(), false),
    ]));
    register_pass1_module(&mut checker, "Anneal.CompMod", &clean_dir, &[init_core_edge.clone()]);
    let err_ismod1 = checker
        .inspect(InspectorRequest::Audit {
            trusted: vec!["Trusted".to_string()],
            theory: vec!["Anneal.CompMod".to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!((err_ismod1.code, err_ismod1.phase.as_str()), (1, "audit"), "{err_ismod1}");
    assert!(
        err_ismod1.message.contains("companion artifact parts unsupported in Anneal.CompMod"),
        "{err_ismod1}"
    );
    unregister_pass1_module(&mut checker, "Anneal.CompMod");

    let err_ismod2 = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![lib_dir.clone(), clean_dir.clone()],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: vec!["Anneal.CompMod".to_string()],
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(
        (err_ismod2.code, err_ismod2.phase.as_str()),
        (1, "correspondence-audit"),
        "{err_ismod2}"
    );
    assert!(
        err_ismod2.message.contains("companion artifact parts unsupported in Anneal.CompMod"),
        "{err_ismod2}"
    );

    let unaligned_dir = work_dir.join("unaligned");
    fs::create_dir_all(unaligned_dir.join("Anneal")).unwrap();
    let mut bad_bytes = fs::read(&clean_o).unwrap();
    let base0 = u64::from_le_bytes(bad_bytes[80..88].try_into().unwrap());
    bad_bytes[88..96].copy_from_slice(&(base0 + 88 + 9).to_le_bytes());
    fs::write(unaligned_dir.join("Anneal/CompMod.olean"), &bad_bytes).unwrap();
    fs::copy(&clean_s, unaligned_dir.join("Anneal/CompMod.olean.server")).unwrap();
    fs::copy(&clean_p, unaligned_dir.join("Anneal/CompMod.olean.private")).unwrap();

    checker.set_expected_is_module_for_test(BTreeMap::from([
        ("Trusted".to_string(), false),
        ("Anneal.CompMod".to_string(), true),
    ]));
    register_pass1_module(
        &mut checker,
        "Anneal.CompMod",
        &unaligned_dir,
        &[init_core_edge.clone()],
    );
    let err_align1 = checker
        .inspect(InspectorRequest::Audit {
            trusted: vec!["Trusted".to_string()],
            theory: vec!["Anneal.CompMod".to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!((err_align1.code, err_align1.phase.as_str()), (1, "audit"), "{err_align1}");
    assert!(
        err_align1.message.contains("unaligned olean root pointer in Anneal.CompMod"),
        "{err_align1}"
    );
    unregister_pass1_module(&mut checker, "Anneal.CompMod");

    let err_align2 = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![lib_dir.clone(), unaligned_dir],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: vec!["Anneal.CompMod".to_string()],
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(
        (err_align2.code, err_align2.phase.as_str()),
        (1, "correspondence-audit"),
        "{err_align2}"
    );
    assert!(
        err_align2.message.contains("unaligned olean root pointer in Anneal.CompMod"),
        "{err_align2}"
    );

    // Forged unaligned companion `.olean.server` root pointer fails closed
    // pre-import in Pass 1 and Pass 2.
    let bad_comp_root_dir = work_dir.join("bad_comp_root");
    fs::create_dir_all(bad_comp_root_dir.join("Anneal")).unwrap();
    fs::copy(&clean_o, bad_comp_root_dir.join("Anneal/CompMod.olean")).unwrap();
    let mut bad_srv = fs::read(&clean_s).unwrap();
    let srv_base = u64::from_le_bytes(bad_srv[80..88].try_into().unwrap());
    bad_srv[88..96].copy_from_slice(&(srv_base + 88 + 9).to_le_bytes());
    fs::write(bad_comp_root_dir.join("Anneal/CompMod.olean.server"), &bad_srv).unwrap();
    fs::copy(&clean_p, bad_comp_root_dir.join("Anneal/CompMod.olean.private")).unwrap();
    register_pass1_module(
        &mut checker,
        "Anneal.CompMod",
        &bad_comp_root_dir,
        &[init_core_edge.clone()],
    );
    let err_comp_root1 = checker
        .inspect(InspectorRequest::Audit {
            trusted: vec!["Trusted".to_string()],
            theory: vec!["Anneal.CompMod".to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!((err_comp_root1.code, err_comp_root1.phase.as_str()), (1, "audit"), "{err_comp_root1}");
    assert!(
        err_comp_root1.message.contains("unaligned olean companion root pointer in Anneal.CompMod"),
        "{err_comp_root1}"
    );
    unregister_pass1_module(&mut checker, "Anneal.CompMod");
    let err_comp_root2 = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![lib_dir.clone(), bad_comp_root_dir],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: vec!["Anneal.CompMod".to_string()],
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(
        (err_comp_root2.code, err_comp_root2.phase.as_str()),
        (1, "correspondence-audit"),
        "{err_comp_root2}"
    );
    assert!(
        err_comp_root2.message.contains("unaligned olean companion root pointer in Anneal.CompMod"),
        "{err_comp_root2}"
    );

    // Forged foundation `.ir.sig` with an unaligned base address fails closed
    // pre-import in Pass 1 `"audit"` before `importEnv` mmaps it.
    let orig_init_core = checker
        .admitted_mut()
        .unwrap()
        .artifacts
        .get("Init.Core")
        .cloned()
        .expect("Init.Core must be in admitted foundation artifacts");
    {
        let mut forged_ir_bytes = fs::read(&clean_o).unwrap();
        let ir_base = u64::from_le_bytes(forged_ir_bytes[80..88].try_into().unwrap());
        forged_ir_bytes[80..88].copy_from_slice(&(ir_base + 8).to_le_bytes());
        let bad_ir_sig = work_dir.join("ForInitCore.ir.sig");
        fs::write(&bad_ir_sig, &forged_ir_bytes).unwrap();
        let mut forged_arts = orig_init_core.clone();
        forged_arts.ir_parts = vec![bad_ir_sig.to_string_lossy().into_owned()];
        checker.admitted_mut().unwrap().artifacts.insert("Init.Core".to_string(), forged_arts);
        let err_fnd_ir = checker
            .inspect(InspectorRequest::Audit {
                trusted: vec!["Trusted".to_string()],
                theory: Vec::new(),
                module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            })
            .unwrap_err();
        checker.admitted_mut().unwrap().artifacts.insert("Init.Core".to_string(), orig_init_core);
        assert_eq!((err_fnd_ir.code, err_fnd_ir.phase.as_str()), (1, "audit"), "{err_fnd_ir}");
        assert!(
            err_fnd_ir.message.contains("unaligned olean base address in Init.Core"),
            "{err_fnd_ir}"
        );
    }

    // Non-sysroot `.ir.sig` or `.ir` siblings beside clean `.olean*` parts
    // fail closed pre-import in Pass 2 before `importCorrEnv` mmaps them.
    let bad_ir_sig_dir = work_dir.join("bad_ir_sig");
    fs::create_dir_all(bad_ir_sig_dir.join("Anneal")).unwrap();
    fs::copy(&clean_o, bad_ir_sig_dir.join("Anneal/CompMod.olean")).unwrap();
    fs::copy(&clean_s, bad_ir_sig_dir.join("Anneal/CompMod.olean.server")).unwrap();
    fs::copy(&clean_p, bad_ir_sig_dir.join("Anneal/CompMod.olean.private")).unwrap();
    fs::write(bad_ir_sig_dir.join("Anneal/CompMod.ir.sig"), &bad_bytes).unwrap();
    let err_ir_sig = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![lib_dir.clone(), bad_ir_sig_dir],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: vec!["Anneal.CompMod".to_string()],
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(
        (err_ir_sig.code, err_ir_sig.phase.as_str()),
        (1, "correspondence-audit"),
        "{err_ir_sig}"
    );
    assert!(
        err_ir_sig
            .message
            .contains("companion artifact parts unsupported in Anneal.CompMod"),
        "{err_ir_sig}"
    );

    let orphan_ir_dir = work_dir.join("orphan_ir");
    fs::create_dir_all(orphan_ir_dir.join("Anneal")).unwrap();
    fs::copy(&clean_o, orphan_ir_dir.join("Anneal/CompMod.olean")).unwrap();
    fs::copy(&clean_s, orphan_ir_dir.join("Anneal/CompMod.olean.server")).unwrap();
    fs::copy(&clean_p, orphan_ir_dir.join("Anneal/CompMod.olean.private")).unwrap();
    fs::write(orphan_ir_dir.join("Anneal/CompMod.ir"), &bad_bytes).unwrap();
    let err_orphan_ir = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![lib_dir.clone(), orphan_ir_dir],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: vec!["Anneal.CompMod".to_string()],
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(
        (err_orphan_ir.code, err_orphan_ir.phase.as_str()),
        (1, "correspondence-audit"),
        "{err_orphan_ir}"
    );
    assert!(
        err_orphan_ir
            .message
            .contains("companion artifact parts unsupported in Anneal.CompMod"),
        "{err_orphan_ir}"
    );

    // Transitively imported unlisted modules on the Pass 2 search path are also
    // pre-import validated before `importCorrEnv` mmaps them.
    let trans_dir = work_dir.join("trans_unlisted");
    let trans_src = work_dir.join("trans_src");
    fs::create_dir_all(&trans_dir).unwrap();
    fs::create_dir_all(&trans_src).unwrap();
    let (td_o, _, _) = compile_3part_module(
        &mut checker,
        &stage,
        &trans_dir,
        &trans_src,
        "Anneal.TransDep",
        "module\nprelude\npublic import Init.Core\n@[expose] public section\n\
         def Anneal.TransDep.v : Nat := 1\nend\n",
        vec![init_core_edge.clone()],
    );
    register_pass1_module(
        &mut checker,
        "Anneal.TransDep",
        &trans_dir,
        &[init_core_edge.clone()],
    );
    compile_3part_module(
        &mut checker,
        &stage,
        &trans_dir,
        &trans_src,
        "Anneal.TransRoot",
        "module\nprelude\npublic import Init.Core\nimport Anneal.TransDep\n\
         @[expose] public section\ndef Anneal.TransRoot.v : Nat := 2\nend\n",
        vec![
            init_core_edge.clone(),
            ImportEdge {
                module: "Anneal.TransDep".to_string(),
                import_all: false,
                is_exported: false,
                is_meta: false,
            },
        ],
    );
    unregister_pass1_module(&mut checker, "Anneal.TransDep");
    let mut bad_td = fs::read(&td_o).unwrap();
    let td_base = u64::from_le_bytes(bad_td[80..88].try_into().unwrap());
    bad_td[88..96].copy_from_slice(&(td_base + 88 + 9).to_le_bytes());
    fs::write(&td_o, &bad_td).unwrap();
    checker.set_expected_is_module_for_test(BTreeMap::new());
    let err_trans = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![lib_dir.clone(), trans_dir],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: vec!["Anneal.TransRoot".to_string()],
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(
        (err_trans.code, err_trans.phase.as_str()),
        (1, "correspondence-audit"),
        "{err_trans}"
    );
    assert!(
        err_trans.message.contains("unaligned olean root pointer in Anneal.TransDep"),
        "{err_trans}"
    );

    // Shadowed transitive sysroot dependencies (`Anneal.SysDepRoot` ->
    // sysroot `Lean.Meta.Tactic.Grind.VarRename` -> shadowed
    // `Std.Data.HashSet`) are also pre-import validated before `importCorrEnv`
    // mmaps them in both `"correspondence-audit"` and
    // `"correspondence-preflight"`.
    let sysdep_dir = work_dir.join("sysdep_root");
    let sysdep_src = work_dir.join("sysdep_src");
    let shadow_dir = work_dir.join("sysroot_shadow");
    fs::create_dir_all(sysdep_dir.join("Anneal")).unwrap();
    fs::create_dir_all(sysdep_src.join("Anneal")).unwrap();
    fs::create_dir_all(shadow_dir.join("Std/Data")).unwrap();
    let sysdep_lean = sysdep_src.join("Anneal/SysDepRoot.lean");
    fs::write(
        &sysdep_lean,
        "prelude\nimport Init.Core\nimport Lean.Meta.Tactic.Grind.VarRename\n\
         def Anneal.SysDepRoot.v : Nat := 1\n",
    )
    .unwrap();
    let sysdep_olean = sysdep_dir.join("Anneal/SysDepRoot.olean");
    let sysdep_path = env::join_paths([&lib_dir, &sysdep_dir]).unwrap();
    checker
        .process_with_path(
            "compile-sysdep-root",
            &[
                "-j1".to_string(),
                "-M2048".to_string(),
                "-t0".to_string(),
                "-R".to_string(),
                sysdep_src.to_string_lossy().into_owned(),
                "-o".to_string(),
                sysdep_olean.to_string_lossy().into_owned(),
                sysdep_lean.to_string_lossy().into_owned(),
            ],
            Some(&sysdep_path),
        )
        .unwrap();
    let mut shadow_bytes = fs::read(&sysdep_olean).unwrap();
    let sh_base = u64::from_le_bytes(shadow_bytes[80..88].try_into().unwrap());
    shadow_bytes[88..96].copy_from_slice(&(sh_base + 88 + 9).to_le_bytes());
    fs::write(shadow_dir.join("Std/Data/HashSet.olean"), &shadow_bytes).unwrap();
    let err_shadow_audit = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![lib_dir.clone(), sysdep_dir.clone(), shadow_dir.clone()],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: vec!["Anneal.SysDepRoot".to_string()],
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(
        (err_shadow_audit.code, err_shadow_audit.phase.as_str()),
        (1, "correspondence-audit"),
        "{err_shadow_audit}"
    );
    assert!(
        err_shadow_audit
            .message
            .contains("unaligned olean root pointer in Std.Data.HashSet"),
        "{err_shadow_audit}"
    );

    // Repository-source preflight persists `export` aliases out of `in`,
    // `mutual`, `section ... end`, and `namespace ... end` wrappers (including
    // nested partial closes and multi-hop chains) and bans `Std.Sync.*`.
    for (label, body, want) in [
        (
            "repo-in-export",
            "prelude\nimport Init.Core\nopen Nat in\nexport Std (Internal)\n\
             def Anneal.badUv : Nat := Internal.UV.Loop.alive\n",
            "Internal.UV",
        ),
        (
            "repo-mutual-export",
            "prelude\nimport Init.Core\nmutual\nexport Std (Internal)\nend\n\
             def Anneal.badMutUv : Nat := Internal.UV.Loop.alive\n",
            "Internal.UV",
        ),
        (
            "repo-section-export",
            "prelude\nimport Init.Core\nsection\nexport Std (Internal)\nend\n\
             def Anneal.badSecUv : Nat := Internal.UV.Loop.alive\n",
            "Internal.UV",
        ),
        (
            "repo-namespace-export",
            "prelude\nimport Init.Core\nnamespace Anneal.ExWrap\n\
             export Std (Internal)\nend Anneal.ExWrap\n\
             def Anneal.badNsUv : Nat := Anneal.ExWrap.Internal.UV.Loop.alive\n",
            "Internal.UV",
        ),
        (
            "repo-namespace-reopen-export",
            "prelude\nimport Init.Core\nnamespace Anneal.ExRe\n\
             export Std (Internal)\nend Anneal.ExRe\nnamespace Anneal.ExRe\n\
             def badReUv : Nat := Internal.UV.Loop.alive\nend Anneal.ExRe\n",
            "Internal.UV",
        ),
        (
            "repo-nested-partial-close-reopen",
            "prelude\nimport Init.Core\nnamespace Anneal\nnamespace ExRe\n\
             export Std (Internal)\nend ExRe\nnamespace ExRe\n\
             def badReUv : Nat := Internal.UV.Loop.alive\nend ExRe\nend Anneal\n",
            "Internal.UV",
        ),
        (
            "repo-nested-partial-close-open",
            "prelude\nimport Init.Core\nnamespace Anneal\nnamespace ExOp\n\
             export Std (Internal)\nend ExOp\nopen ExOp\n\
             def badOpUv : Nat := Internal.UV.Loop.alive\nend Anneal\n",
            "Internal.UV",
        ),
        (
            "repo-3hop-export",
            "prelude\nimport Init.Core\nnamespace Anneal.H1\nexport Std (Internal)\n\
             end Anneal.H1\nnamespace Anneal.H2\nexport Anneal.H1 (Internal)\n\
             end Anneal.H2\nnamespace Anneal.H3\nexport Anneal.H2 (Internal)\n\
             end Anneal.H3\ndef Anneal.bad3Hop : Nat := Anneal.H3.Internal.UV.Loop.alive\n",
            "Internal.UV",
        ),
        (
            "repo-std-sync",
            "prelude\nimport Init.Core\ndef Anneal.badSync : Nat := Std.Sync.Mutex\n",
            "Std.Sync",
        ),
    ] {
        let p = work_dir.join(format!("{label}.lean"));
        fs::write(&p, body).unwrap();
        let err_pf = checker
            .inspect(InspectorRequest::Preflight {
                sources: vec![("Anneal.ExportLeak".to_string(), p)],
                base_trusted_sources: Vec::new(),
                allow_local_semireducible: false,
            })
            .unwrap_err();
        assert_eq!((err_pf.code, err_pf.phase.as_str()), (1, "preflight"), "{label}: {err_pf}");
        assert!(err_pf.message.contains(want), "{label}: {err_pf}");
    }

    // Forged inductive metadata (`isRec := true` on a non-recursive inductive)
    // passes `Environment.replay` (which re-derives `isRec` in the kernel)
    // and fails closed in `replayKernelEnv` via `sameConstantShape`.
    checker.set_expected_is_module_for_test(BTreeMap::new());
    let ind_out_dir = work_dir.join("ind-orig");
    fs::create_dir_all(&ind_out_dir).unwrap();
    compile_forged_module(
        &mut checker,
        &src_dir,
        &ind_out_dir,
        &[],
        "Trusted.BadInd",
        "prelude\nimport Init.Core\ninductive Trusted.BadInd where | mk\n",
    );
    let ind_olean = ind_out_dir.join("Trusted/BadInd.olean");
    let forged_rec_olean = work_dir.join("Trusted/BadInd.olean");
    fs::create_dir_all(forged_rec_olean.parent().unwrap()).unwrap();
    let forge_rec_script = format!(
        "import Lean.Elab.Import\n\
         open Lean\n\
         def main : IO Unit := do\n\
           let (d, _) ← readModuleData {:?}\n\
           let cs := d.constants.map fun ci =>\n\
             match ci with\n\
             | .inductInfo ind =>\n\
               if ind.name == `Trusted.BadInd then\n\
                 .inductInfo {{ ind with isRec := true }}\n\
               else ci\n\
             | _ => ci\n\
           saveModuleData {:?} `Trusted.BadInd {{ d with constants := cs }}\n",
        ind_olean.to_string_lossy(),
        forged_rec_olean.to_string_lossy(),
    );
    run_lean_script(
        &mut checker,
        "forge-bad-rec",
        &work_dir.join("forge_bad_rec.lean"),
        &forge_rec_script,
    );
    let rec_arts = ModuleArtifacts::from_available(
        &BTreeMap::from([("olean", forged_rec_olean.to_string_lossy().into_owned())]),
        "test",
        String::new,
    )
    .unwrap();
    {
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.insert("Trusted.BadInd".to_string(), rec_arts);
        adm.graph.insert("Trusted.BadInd".to_string(), vec![init_core_edge]);
    }
    let err_rec = checker
        .inspect(InspectorRequest::Audit {
            trusted: vec!["Trusted".to_string(), "Trusted.BadInd".to_string()],
            theory: Vec::new(),
            module_tiers: BTreeMap::from([
                ("Trusted".to_string(), TrustTier::Vetted),
                ("Trusted.BadInd".to_string(), TrustTier::Vetted),
            ]),
        })
        .unwrap_err();
    assert_eq!((err_rec.code, err_rec.phase.as_str()), (1, "audit"), "{err_rec}");
    assert!(
        err_rec
            .message
            .contains("replayed declaration Trusted.BadInd differs from audited payload"),
        "{err_rec}"
    );
    unregister_pass1_module(&mut checker, "Trusted.BadInd");

    // Run `"correspondence-preflight"` shadowed-sysroot check last because
    // `InspectorRequest::CorrespondencePreflight` enables `RequireBwrap` on
    // the shared `Checker` instance.
    let err_shadow_pf = checker
        .inspect(InspectorRequest::CorrespondencePreflight {
            search_path: vec![lib_dir, sysdep_dir, shadow_dir],
            trusted: vec!["Trusted".to_string()],
            theory: vec!["Anneal.SysDepRoot".to_string()],
            vendor_miri: Vec::new(),
            base_trusted_sources: vec![(
                "Trusted".to_string(),
                fix.root.join("trusted/lean/Trusted.lean"),
            )],
            sources: Vec::new(),
        })
        .unwrap_err();
    assert_eq!(
        (err_shadow_pf.code, err_shadow_pf.phase.as_str()),
        (1, "correspondence-preflight"),
        "{err_shadow_pf}"
    );
    assert!(
        err_shadow_pf
            .message
            .contains("unaligned olean root pointer in Std.Data.HashSet"),
        "{err_shadow_pf}"
    );
}

#[test]
fn rejects_vendor_miri_companions_overrides_aliases_and_alternate_cone_and_promotes_pass2_module_sidecars()
 {
    let fix = TempFixture::new(Some(
        "-- anneal-trust-tier: vetted\nprelude\nimport Init.NotationExtra\n\
         def Trusted.seed : Nat := 1\n",
    ));
    let mut checker = fix.checker();
    checker.set_require_mir_wp(false);
    checker.run().unwrap();
    let stage = checker.stage().to_path_buf();
    let lib_dir = stage.join("lib");
    let work_dir = stage.join("vendor-hardening");
    let src_dir = work_dir.join("src");
    let clean_dir = work_dir.join("clean");
    fs::create_dir_all(&src_dir).unwrap();
    fs::create_dir_all(&clean_dir).unwrap();

    let init_core_edge = ImportEdge {
        module: "Init.Core".to_string(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    };
    let (v_o, v_s, v_p) = compile_3part_module(
        &mut checker,
        &stage,
        &clean_dir,
        &src_dir,
        "Miri.VendorMod",
        "module\nprelude\npublic import Init.Core\n@[expose] public section\n\
         def Miri.VendorMod.v : Nat := 1\nend\n",
        vec![init_core_edge.clone()],
    );

    let v_ax_dir = work_dir.join("vendor-ax");
    let v_ov_dir = work_dir.join("vendor-ov");
    let v_export_hook_dir = work_dir.join("vendor-export-hook");
    let v_alias_dir = work_dir.join("vendor-alias");
    let v_alias_kern_dir = work_dir.join("vendor-alias-kernel");
    let v_alias_repo_dir = work_dir.join("vendor-alias-repo");
    let v_alias_sorry_dir = work_dir.join("vendor-alias-sorry");
    let v_extra_dir = work_dir.join("vendor-extra-collision");
    for d in [
        &v_ax_dir,
        &v_ov_dir,
        &v_export_hook_dir,
        &v_alias_dir,
        &v_alias_kern_dir,
        &v_alias_repo_dir,
        &v_alias_sorry_dir,
        &v_extra_dir,
    ] {
        fs::create_dir_all(d.join("Miri")).unwrap();
    }

    let forge_vendor = format!(
        "import Lean.Compiler.ExportAttr\n\
         import Lean.Compiler.ImplementedByAttr\n\
         import Lean.Elab.Import\n\
         open Lean\n\
         def main : IO Unit := do\n\
           let parts ← readModuleDataParts #[{:?}, {:?}, {:?}]\n\
           let #[(md0, _), (md1, _), (md2, _)] := parts | throw <| IO.userError \"expected 3 parts\"\n\
           let badAx : ConstantInfo := .axiomInfo {{ name := `Miri.VendorMod.forgedAx, levelParams := [], type := .const `False [], isUnsafe := false }}\n\
           saveModuleDataParts `Miri.VendorMod #[\n\
             ({:?}, {{ md0 with constNames := md0.constNames.push badAx.name, constants := md0.constants.push badAx }}),\n\
             ({:?}, md1),\n\
             ({:?}, md2)]\n\
           let implEntries : Array (Name × Name) := #[(`Miri.VendorMod.v, `Miri.VendorMod.v)]\n\
           let badImplExt : Name × Array EnvExtensionEntry := (Compiler.implementedByAttr.ext.name, unsafe (unsafeCast implEntries))\n\
           saveModuleDataParts `Miri.VendorMod #[\n\
             ({:?}, {{ md0 with entries := md0.entries.push badImplExt }}),\n\
             ({:?}, md1),\n\
             ({:?}, md2)]\n\
           let expEntries : Array (Name × Name) := #[(`Miri.VendorMod.v, `c_vendor_hook)]\n\
           let badExpExt : Name × Array EnvExtensionEntry := (exportAttr.ext.name, unsafe (unsafeCast expEntries))\n\
           saveModuleDataParts `Miri.VendorMod #[\n\
             ({:?}, {{ md0 with entries := md0.entries.push badExpExt }}),\n\
             ({:?}, md1),\n\
             ({:?}, md2)]\n\
           let aliasEntries : Array (Name × Name) := #[(`Trusted.spoofed, `Miri.VendorMod.v)]\n\
           let badAliasExt : Name × Array EnvExtensionEntry := (Lean.aliasExtension.name, unsafe (unsafeCast aliasEntries))\n\
           saveModuleDataParts `Miri.VendorMod #[\n\
             ({:?}, {{ md0 with entries := md0.entries.push badAliasExt }}),\n\
             ({:?}, md1),\n\
             ({:?}, md2)]\n\
           let kernAliasEntries : Array (Name × Name) := #[(`Nat.spoofed, `Miri.VendorMod.v)]\n\
           let badKernAliasExt : Name × Array EnvExtensionEntry := (Lean.aliasExtension.name, unsafe (unsafeCast kernAliasEntries))\n\
           saveModuleDataParts `Miri.VendorMod #[\n\
             ({:?}, {{ md0 with entries := md0.entries.push badKernAliasExt }}),\n\
             ({:?}, md1),\n\
             ({:?}, md2)]\n\
           let repoAliasEntries : Array (Name × Name) := #[(`Miri.VendorMod.leak, `Trusted.seed)]\n\
           let badRepoAliasExt : Name × Array EnvExtensionEntry := (Lean.aliasExtension.name, unsafe (unsafeCast repoAliasEntries))\n\
           saveModuleDataParts `Miri.VendorMod #[\n\
             ({:?}, {{ md0 with entries := md0.entries.push badRepoAliasExt }}),\n\
             ({:?}, md1),\n\
             ({:?}, md2)]\n\
           let sorryAliasEntries : Array (Name × Name) := #[(`Miri.VendorMod.badSorry, `sorryAx)]\n\
           let badSorryAliasExt : Name × Array EnvExtensionEntry := (Lean.aliasExtension.name, unsafe (unsafeCast sorryAliasEntries))\n\
           saveModuleDataParts `Miri.VendorMod #[\n\
             ({:?}, {{ md0 with entries := md0.entries.push badSorryAliasExt }}),\n\
             ({:?}, md1),\n\
             ({:?}, md2)]\n\
           saveModuleDataParts `Miri.VendorMod #[\n\
             ({:?}, {{ md0 with extraConstNames := md0.extraConstNames.push `True.intro }}),\n\
             ({:?}, {{ md1 with extraConstNames := md1.extraConstNames.push `True.intro }}),\n\
             ({:?}, {{ md2 with extraConstNames := md2.extraConstNames.push `True.intro }})]\n",
        v_o.to_string_lossy(),
        v_s.to_string_lossy(),
        v_p.to_string_lossy(),
        v_ax_dir.join("Miri/VendorMod.olean").to_string_lossy(),
        v_ax_dir.join("Miri/VendorMod.olean.server").to_string_lossy(),
        v_ax_dir.join("Miri/VendorMod.olean.private").to_string_lossy(),
        v_ov_dir.join("Miri/VendorMod.olean").to_string_lossy(),
        v_ov_dir.join("Miri/VendorMod.olean.server").to_string_lossy(),
        v_ov_dir.join("Miri/VendorMod.olean.private").to_string_lossy(),
        v_export_hook_dir.join("Miri/VendorMod.olean").to_string_lossy(),
        v_export_hook_dir.join("Miri/VendorMod.olean.server").to_string_lossy(),
        v_export_hook_dir.join("Miri/VendorMod.olean.private").to_string_lossy(),
        v_alias_dir.join("Miri/VendorMod.olean").to_string_lossy(),
        v_alias_dir.join("Miri/VendorMod.olean.server").to_string_lossy(),
        v_alias_dir.join("Miri/VendorMod.olean.private").to_string_lossy(),
        v_alias_kern_dir.join("Miri/VendorMod.olean").to_string_lossy(),
        v_alias_kern_dir.join("Miri/VendorMod.olean.server").to_string_lossy(),
        v_alias_kern_dir.join("Miri/VendorMod.olean.private").to_string_lossy(),
        v_alias_repo_dir.join("Miri/VendorMod.olean").to_string_lossy(),
        v_alias_repo_dir.join("Miri/VendorMod.olean.server").to_string_lossy(),
        v_alias_repo_dir.join("Miri/VendorMod.olean.private").to_string_lossy(),
        v_alias_sorry_dir.join("Miri/VendorMod.olean").to_string_lossy(),
        v_alias_sorry_dir.join("Miri/VendorMod.olean.server").to_string_lossy(),
        v_alias_sorry_dir.join("Miri/VendorMod.olean.private").to_string_lossy(),
        v_extra_dir.join("Miri/VendorMod.olean").to_string_lossy(),
        v_extra_dir.join("Miri/VendorMod.olean.server").to_string_lossy(),
        v_extra_dir.join("Miri/VendorMod.olean.private").to_string_lossy(),
    );
    run_lean_script(
        &mut checker,
        "forge-vendor-miri",
        &work_dir.join("forge_vendor_miri.lean"),
        &forge_vendor,
    );

    for (label, dir, want) in [
        (
            "vendor-companion-axiom",
            &v_ax_dir,
            "companion constant Miri.VendorMod.forgedAx missing from private inventory of Miri.VendorMod",
        ),
        (
            "vendor-impl-override",
            &v_ov_dir,
            "unchecked compiler implemented_by override on Miri.VendorMod.v in Miri.VendorMod",
        ),
        (
            "vendor-non-init-export-hook",
            &v_export_hook_dir,
            "unchecked compiler export override on Miri.VendorMod.v in Miri.VendorMod",
        ),
        (
            "vendor-reserved-alias",
            &v_alias_dir,
            "external module Miri.VendorMod cannot declare constant Trusted.spoofed in reserved Trusted namespace",
        ),
        (
            "vendor-reserved-kernel-alias",
            &v_alias_kern_dir,
            "vendor Miri module Miri.VendorMod cannot export alias Nat.spoofed in reserved kernel namespace Nat",
        ),
        (
            "vendor-alias-to-repo",
            &v_alias_repo_dir,
            "authority violation: Miri.VendorMod.leak references Trusted.seed from Trusted",
        ),
        (
            "vendor-alias-sorry-target",
            &v_alias_sorry_dir,
            "disallowed vendor Miri export target sorryAx in Miri.VendorMod",
        ),
        (
            "vendor-extra-const-collision",
            &v_extra_dir,
            "uninventoried kernel compiler helper True.intro",
        ),
    ] {
        let err = checker
            .inspect(InspectorRequest::CorrespondenceAudit {
                search_path: vec![lib_dir.clone(), dir.clone()],
                trusted: vec!["Trusted".to_string()],
                corr_trusted: Vec::new(),
                theory: Vec::new(),
                corr_theory: Vec::new(),
                vendor_miri: vec!["Miri.VendorMod".to_string()],
                module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            })
            .unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "correspondence-audit"), "{label}: {err}");
        assert!(err.message.contains(want), "{label}: {err}");
    }

    // Positive control: a `.vendorMiri` module using `initialize` (matching
    // pinned `Miri.Input.DecoderValues`) passes vendor override scanning
    // (`loadExts := false`) and proceeds to execution-machine cone checks.
    let v_init_dir = work_dir.join("vendor-init");
    fs::create_dir_all(v_init_dir.join("Miri")).unwrap();
    let v_init_src = src_dir.join("Miri/VendorInit.lean");
    fs::write(
        &v_init_src,
        "import Init.System.IO\ninitialize Miri.VendorInit.cfg : Nat ← pure 42\n\
         def Miri.VendorInit.v : Nat := 1\n",
    )
    .unwrap();
    let v_init_olean = v_init_dir.join("Miri/VendorInit.olean");
    let init_path = env::join_paths([&lib_dir, &v_init_dir]).unwrap();
    checker
        .process_with_path(
            "compile-vendor-init",
            &[
                "-j1".to_string(),
                "-M2048".to_string(),
                "-t0".to_string(),
                "-R".to_string(),
                src_dir.to_string_lossy().into_owned(),
                "-o".to_string(),
                v_init_olean.to_string_lossy().into_owned(),
                v_init_src.to_string_lossy().into_owned(),
            ],
            Some(&init_path),
        )
        .unwrap();
    let err_v_init = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![lib_dir.clone(), v_init_dir],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: Vec::new(),
            vendor_miri: vec!["Miri.VendorInit".to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(
        (err_v_init.code, err_v_init.phase.as_str()),
        (1, "correspondence-audit"),
        "{err_v_init}"
    );
    assert!(
        err_v_init
            .message
            .contains("unknown declaration origin: Miri.Interpreter.ExecutionMachine.step"),
        "{err_v_init}"
    );

    // `vendorAlternateProofs` transitive axiom cone check: two vendor modules
    // export alternate proofs of the same realized theorem (`Miri.AltA.f.eq_1`)
    // where the alternate proof references `propext` (omitted from allowlist),
    // while `Miri.Interpreter.ExecutionMachine` does not touch `f`.
    let alt_dir = work_dir.join("vendor-alt");
    fs::create_dir_all(alt_dir.join("Miri/Interpreter")).unwrap();
    let alt_path = env::join_paths([&lib_dir, &alt_dir]).unwrap();
    let compile_plain = |chk: &mut Checker, module: &str, body: &str| {
        let rel = module.replace('.', "/");
        let src = src_dir.join(format!("{rel}.lean"));
        fs::create_dir_all(src.parent().unwrap()).unwrap();
        fs::write(&src, body).unwrap();
        let out = alt_dir.join(format!("{rel}.olean"));
        fs::create_dir_all(out.parent().unwrap()).unwrap();
        chk.process_with_path(
            &format!("compile-alt-{module}"),
            &[
                "-j1".to_string(),
                "-M2048".to_string(),
                "-t0".to_string(),
                "-R".to_string(),
                src_dir.to_string_lossy().into_owned(),
                "-o".to_string(),
                out.to_string_lossy().into_owned(),
                src.to_string_lossy().into_owned(),
            ],
            Some(&alt_path),
        )
        .unwrap();
        out
    };
    let mut exec_machine_src = String::from("prelude\nimport Init.Core\n");
    for root in [
        "Miri.Interpreter.ExecutionMachine.step",
        "Miri.Interpreter.ExecutionMachine.AllowedStep",
        "Miri.Interpreter.ExecutionMachine.withValidation",
        "Miri.Interpreter.ExecutionMachine.stepHooks",
        "Miri.Interpreter.ExecutionMachine.rvalueHooks",
        "Miri.Interpreter.ExecutionMachine.operandHooks",
        "Miri.Interpreter.ExecutionMachine.projectionHooks",
        "Miri.Interpreter.ExecutionMachine.discriminantHooks",
        "Miri.Interpreter.ExecutionMachine.scalarHooks",
        "Miri.Interpreter.Step.step",
        "Miri.Interpreter.Step.evalStatement",
        "Miri.Interpreter.ControlFlow.goToBlock",
        "Miri.Interpreter.ControlFlow.evalTerminator",
        "Miri.Interpreter.ControlFlow.returnFromCurrentFrame",
        "Miri.Interpreter.ExecutionControl.hooks",
        "Miri.Interpreter.MachineHooks.storageLiveDyn",
        "Miri.Interpreter.MachineHooks.storageDead",
        "Miri.Interpreter.OperandMachine.evalOperand",
        "Miri.Interpreter.OperandMachine.evalPlaceToOp",
        "Miri.Interpreter.PlaceMachine.readImmediate",
        "Miri.Interpreter.PlaceMachine.writeMemory",
        "Miri.Interpreter.ValidityVisitor.validatePlace",
        "Miri.Interpreter.ValidityMemory.bind",
        "Miri.Interpreter.evalRvalueIntoPlace",
        "Miri.Interpreter.TerminatorMachine.beforeTerminatorWithChoice",
        "Miri.Interpreter.ScalarOps.binary",
        "Miri.Interpreter.ScalarOps.unary",
        "Miri.Interpreter.IntegerOps.binary",
        "Miri.Interpreter.IntegerOps.binaryBool",
        "Miri.Interpreter.IntegerOps.unary",
        "Miri.Interpreter.Discriminant.readDiscriminant",
        "Miri.Interpreter.Discriminant.discriminantForVariant",
        "Miri.Memory.ScalarInt.truncateFromUInt",
        "Miri.Memory.ScalarInt.tryFromUInt",
        "Miri.Memory.ScalarInt.tryToBool",
        "Miri.Interpreter.evalOperand",
    ] {
        exec_machine_src.push_str(&format!("def {root} : Nat := 0\n"));
    }
    compile_plain(&mut checker, "Miri.Interpreter.ExecutionMachine", &exec_machine_src);
    compile_plain(
        &mut checker,
        "Miri.AltBase",
        "prelude\nimport Init.Core\n\
         def Miri.AltBase.f : Nat → Nat | 0 => 0 | n + 1 => n\n",
    );
    let alt_a = compile_plain(
        &mut checker,
        "Miri.AltA",
        "prelude\nimport Init.Core\nimport Miri.AltBase\n\
         theorem Miri.AltA.useEq1 : Miri.AltBase.f 0 = 0 := Miri.AltBase.f.eq_1\n",
    );
    let alt_b = compile_plain(
        &mut checker,
        "Miri.AltB",
        "prelude\nimport Init.Core\nimport Miri.AltBase\n\
         theorem Miri.AltB.propextHelper : (True ↔ True) → True = True := propext\n\
         theorem Miri.AltB.usePropext : Miri.AltBase.f 0 = 0 := (fun _ => rfl) (Miri.AltB.propextHelper Iff.rfl)\n",
    );
    let _alt_c = compile_plain(
        &mut checker,
        "Miri.AltC",
        "prelude\nimport Init.Core\nimport Miri.AltBase\n\
         theorem Miri.AltC.useEq1 : Miri.AltBase.f 0 = 0 := Miri.AltBase.f.eq_1\n",
    );
    let splice_alt = format!(
        "import Lean.Elab.Import\n\
         open Lean\n\
         def main : IO Unit := do\n\
           let (da, _) ← readModuleData {:?}\n\
           let (db, _) ← readModuleData {:?}\n\
           let some (.thmInfo ta) := da.constants.find? (·.name == `Miri.AltBase.f.eq_1)\n\
             | throw <| IO.userError \"missing AltBase.f.eq_1\"\n\
           let proofArg := Expr.app (.const `Miri.AltB.propextHelper []) (.app (.const `Iff.refl []) (.const `True []))\n\
           let eqTrue := Expr.app (.app (.app (.const `Eq [.succ .zero]) (.sort .zero)) (.const `True [])) (.const `True [])\n\
           let altVal := Expr.app (.lam `_ eqTrue ta.value .default) proofArg\n\
           let dupThm : ConstantInfo := .thmInfo {{ ta with value := altVal }}\n\
           saveModuleData {:?} `Miri.AltB {{\n\
             db with\n\
               constNames := db.constNames.push dupThm.name,\n\
               constants := db.constants.push dupThm\n\
           }}\n",
        alt_a.to_string_lossy(),
        alt_b.to_string_lossy(),
        alt_b.to_string_lossy(),
    );
    run_lean_script(
        &mut checker,
        "splice-vendor-alt",
        &work_dir.join("splice_vendor_alt.lean"),
        &splice_alt,
    );
    let saved_axioms = checker.admitted().unwrap().axioms.clone();
    checker.admitted_mut().unwrap().axioms.retain(|(ax, _)| ax != "propext");
    let err_alt = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![lib_dir, alt_dir],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: Vec::new(),
            vendor_miri: vec![
                "Miri.Interpreter.ExecutionMachine".to_string(),
                "Miri.AltBase".to_string(),
                "Miri.AltA".to_string(),
                "Miri.AltB".to_string(),
                "Miri.AltC".to_string(),
            ],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    checker.admitted_mut().unwrap().axioms = saved_axioms;
    assert_eq!((err_alt.code, err_alt.phase.as_str()), (1, "correspondence-audit"), "{err_alt}");
    assert!(err_alt.message.contains("unapproved axiom propext from Init.Core"), "{err_alt}");

    // Positive control for Pass 2 `module`-mode sidecar promotion: compiling
    // `module`-mode `Trusted.Correspondence` and
    // `Anneal.MirCorrespondenceProof` promotes `.olean.server` and
    // `.olean.private` cleanly through Pass 2 DAG compilation and reaches
    // `"correspondence-audit"` (failing only later on the synthetic fixture's
    // omitted `Miri.Interpreter.ExecutionMachine` root).
    let mod_fix = TempFixture::new(Some(
        "-- anneal-trust-tier: vetted\n\
         module\n\
         prelude\n\
         public import Init.Core\n\
         @[expose] public section\n\
         namespace Trusted\n\
         def seed : Nat := 1\n\
         end Trusted\n\
         end\n",
    ));
    let mut mod_checker = mod_fix.checker();
    mod_checker.set_require_mir_wp(false);
    mod_checker.run().unwrap();

    let vendor_dir = mod_fix.root.join("vendor/lean-miri");
    fs::create_dir_all(vendor_dir.join("Miri")).unwrap();
    let vendor_src = "module\nprelude\npublic import Init.Core\n@[expose] public section\n\
        def Miri.Leaf.v : Nat := 1\nend\n";
    fs::write(vendor_dir.join("Miri/Leaf.lean"), vendor_src).unwrap();
    let corr_trusted_dir = mod_fix.root.join("trusted/correspondence/Trusted");
    fs::create_dir_all(&corr_trusted_dir).unwrap();
    fs::write(
        corr_trusted_dir.join("Correspondence.lean"),
        "-- anneal-trust-tier: candidate:mir_semantics\n\
         module\n\
         prelude\n\
         public import Init.Core\n\
         public import Trusted\n\
         public import Miri.Leaf\n\
         @[expose] public section\n\
         def Trusted.Correspondence.ok : Nat := Trusted.seed + Miri.Leaf.v\n\
         end\n",
    )
    .unwrap();
    let corr_theory_dir = mod_fix.root.join("correspondence/Anneal");
    fs::create_dir_all(&corr_theory_dir).unwrap();
    fs::write(
        corr_theory_dir.join("MirCorrespondenceProof.lean"),
        "module\n\
         prelude\n\
         public import Init.Core\n\
         public import Trusted.Correspondence\n\
         @[expose] public section\n\
         theorem Anneal.MirCorrespondenceProof.ok : Trusted.Correspondence.ok = 2 := rfl\n\
         end\n",
    )
    .unwrap();
    // Pre-compile `Miri.Leaf` once to obtain its deterministic SHA-256 digests
    // for the synthetic `MiriClosureEntry`.
    let mod_stage = mod_checker.stage().to_path_buf();
    let miri_tmp_lib = mod_stage.join("miri-digests");
    fs::create_dir_all(&miri_tmp_lib).unwrap();
    let (ml_o, ml_s, ml_p) = compile_3part_module(
        &mut mod_checker,
        &mod_stage,
        &miri_tmp_lib,
        &vendor_dir,
        "Miri.Leaf",
        vendor_src,
        vec![init_core_edge],
    );
    let closure = vec![MiriClosureEntry {
        module: "Miri.Leaf".to_string(),
        path: "Miri/Leaf.lean".to_string(),
        olean_sha256: sha256_file(&ml_o, "test").unwrap(),
        olean_server_sha256: Some(sha256_file(&ml_s, "test").unwrap()),
        olean_private_sha256: Some(sha256_file(&ml_p, "test").unwrap()),
    }];
    let expected_sources =
        BTreeMap::from([("Miri/Leaf.lean".to_string(), sha256_bytes(vendor_src.as_bytes()))]);
    let base_tiers = BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]);
    let err_p2_mod = mod_checker
        .run_correspondence_with_closure(
            &base_tiers,
            &vendor_dir,
            "0000000000000000000000000000000000000000",
            &closure,
            &expected_sources,
        )
        .unwrap_err();
    assert_eq!(
        (err_p2_mod.code, err_p2_mod.phase.as_str()),
        (1, "correspondence-audit"),
        "Pass 2 module-mode compilation should succeed and reach correspondence-audit: {err_p2_mod}"
    );
    assert!(
        err_p2_mod
            .message
            .contains("unknown declaration origin: Miri.Interpreter.ExecutionMachine.step"),
        "{err_p2_mod}"
    );
    assert!(
        mod_stage.join("lib/Trusted/Correspondence.olean.private").exists()
            && mod_stage.join("lib/Trusted/Correspondence.olean.server").exists()
            && mod_stage.join("theory-lib/Anneal/MirCorrespondenceProof.olean.private").exists()
            && mod_stage.join("theory-lib/Anneal/MirCorrespondenceProof.olean.server").exists()
            && !mod_stage.join("lib/Trusted.ir").exists()
            && !mod_stage.join("lib/Trusted.ir.sig").exists(),
        "Pass 2 module-mode sidecars must be promoted and Pass 1 stray IR removed"
    );
}
