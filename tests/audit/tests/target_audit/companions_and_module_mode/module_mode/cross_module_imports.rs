// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lazy helper regeneration, duplicate export, and private import checks.

use super::*;

pub(super) fn check_cross_module_declarations(
    make_module_fixture: &dyn Fn(&str, &str) -> Fixture,
    clean_spec: &str,
) {
    // 8. A `module` Proof that regenerates an identical lazy equation helper
    //    passes `"target-audit"`: `Model` privately imports
    //    `Init.Control.Lawful.Instances`, so `Option.map.eq_1` is already
    //    admitted, while `Proof` imports only `Init.Data.Option.Lemmas` and
    //    regenerates `Option.map.eq_1`.
    let opt_proof = "module\nprelude\npublic import Expected\n\
        import Init.Data.BitVec.Lemmas\nimport Init.Data.Option.Lemmas\n\
        private theorem opt_eq : Option.map Nat.succ (some 1) = some 2 := by simp [Option.map]\n\
        private theorem bv_ok : BitVec.and (BitVec.ofNat 8 7) (BitVec.ofNat 8 7) = BitVec.ofNat 8 7 := by exact BitVec.and_self\n\
        public theorem Proof.verify : Expected.claim := (fun _ => And.intro rfl bv_ok) opt_eq\n";
    let mut opt_f = make_module_fixture(clean_spec, opt_proof);
    opt_f.set(
        "Model",
        TargetRole::Model,
        "module\nprelude\npublic import Init.Data.BitVec.Basic\nimport Init.Control.Lawful.Instances\n\
         @[expose] public section\n\
         namespace Trusted.MirSemantics\n\
         structure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
         def UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\n\
         end Trusted.MirSemantics\nend\n",
    );
    let opt_report = opt_f.run().unwrap();
    assert_eq!(opt_report["replay"], true);
    assert_eq!(opt_report["exactType"], true);

    // 9. Non-helper duplicate public declarations (`HelperB` privately imported
    //    by `HelperA` vs `Proof`) still fail closed before `"target-audit"`
    //    returns a verdict (direct `"target-audit"` forged-export deduplication
    //    is pinned by `forged_dup_export` in `headers_rejects_...`).
    let mut dup_nonhelper = make_module_fixture(
        clean_spec,
        "module\nprelude\npublic import Expected\nimport HelperA\n\
         import Init.Data.BitVec.Lemmas\n\
         public def Shared.dup : Nat := 2\n\
         public theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    dup_nonhelper.set(
        "HelperB",
        TargetRole::Proof,
        "module\nprelude\npublic import Init.Core\npublic def Shared.dup : Nat := 1\n",
    );
    dup_nonhelper.set(
        "HelperA",
        TargetRole::Proof,
        "module\nprelude\npublic import Init.Core\nimport HelperB\n",
    );
    let err = dup_nonhelper.run().unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (2, "target-audit"), "{err}");
    assert!(err.message.contains("already contains 'Shared.dup'"), "{err}");

    // 10. Private imports between `module` targets pass `"target-export"` and
    //     `"target-audit"`: `Spec` privately imports a `module` `SpecHelper`,
    //     and `Proof` privately imports a `module` `ExpectedClean`. Neither
    //     helper is imported publicly anywhere, so a `level := .server`
    //     re-import rooted at `Proof` or `Spec` would need their missing `.ir`.
    let mut private_imports = make_module_fixture(
        "module\nprelude\npublic import Model\nimport SpecHelper\n\
         @[expose] public section\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n\
         end\n",
        "module\nprelude\npublic import Expected\n\
         import ExpectedClean\nimport Init.Data.BitVec.Lemmas\n\
         public theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    private_imports.set(
        "SpecHelper",
        TargetRole::Specification,
        "module\nprelude\npublic import Model\n\
         public def SpecHelper.same (p : BitVec 8) : BitVec 8 := p\n",
    );
    private_imports.set(
        "ExpectedClean",
        TargetRole::Expected,
        "module\nprelude\npublic import Init.Core\n\
         public theorem ExpectedClean.ok : True := True.intro\n",
    );
    let private_report = private_imports.run().unwrap();
    assert_eq!(private_report["replay"], true);
    assert_eq!(private_report["exactType"], true);
}

// Cross-module `module` boundaries: disjoint duplicates, alternate theorems,
// transitive private Proof imports, sysroot/root, and authority gates.
#[test]
fn cross_module_import_authority_and_duplicate_boundaries() {
    let make_mod = |spec: &str, proof: &str| -> Fixture {
        let mut f = Fixture::new(proof);
        f.set("Model", TargetRole::Model, "module\nprelude\npublic import Init.Data.BitVec.Basic\n@[expose] public section\nnamespace Trusted.MirSemantics\nstructure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\ndef UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\nend Trusted.MirSemantics\nend\n");
        f.set("Captured", TargetRole::Capture, "module\nprelude\npublic import Model\n@[expose] public section\ndef Captured.program : BitVec 8 := BitVec.ofNat 8 7\nend\n");
        f.set("Spec", TargetRole::Specification, spec);
        f.set("Expected", TargetRole::Expected, "module\nprelude\npublic import Model\npublic import Captured\npublic import Spec\n@[expose] public section\ndef Expected.claim : Prop := Trusted.MirSemantics.UnitTheorem (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\nend\n");
        f
    };
    let clean_spec = "module\nprelude\npublic import Model\n@[expose] public section\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\nend\n";
    let clean_proof = "module\nprelude\npublic import Expected\nimport Init.Data.BitVec.Lemmas\npublic theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n";
    let spec_helper = "module\nprelude\npublic import Model\nimport SpecHelper\n@[expose] public section\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\nend\n";

    // Disjoint `SpecHelper` vs `Proof` duplicates and differing alt type.
    for (helper_def, proof_def, msg) in [
        (
            "public def Shared.crossDup : Nat := 1",
            "public def Shared.crossDup : Nat := 2",
            "already contains 'Shared.crossDup'",
        ),
        (
            "public theorem Shared.alt : True := True.intro",
            "public theorem Shared.alt : 1 = 1 := rfl",
            "already contains 'Shared.alt'",
        ),
    ] {
        let mut f = make_mod(
            spec_helper,
            &format!(
                "module\nprelude\npublic import Expected\nimport Init.Data.BitVec.Lemmas\n{proof_def}\npublic theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n"
            ),
        );
        f.set(
            "SpecHelper",
            TargetRole::Specification,
            &format!("module\nprelude\npublic import Model\n{helper_def}\n"),
        );
        let err = f.run().unwrap_err();
        assert_eq!(err.code, 2, "{err}");
        assert!(err.message.contains(msg), "{err}");
    }

    // Identical realized header with differing proof body passes alt check.
    let mut alt_ok = make_mod(
        spec_helper,
        "module\nprelude\npublic import Expected\nimport Init.Data.BitVec.Lemmas\npublic theorem Shared.alt : True := trivial\npublic theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    alt_ok.set(
        "SpecHelper",
        TargetRole::Specification,
        "module\nprelude\npublic import Model\npublic theorem Shared.alt : True := True.intro\n",
    );
    let rep = alt_ok.run().unwrap();
    assert_eq!((&rep["replay"], &rep["exactType"]), (&Json::from(true), &Json::from(true)));

    // Transitive private Proof chain passes; sysroot, namespace, and role fail.
    let mut trans_ok = make_mod(
        clean_spec,
        "module\nprelude\npublic import Expected\nimport ProofA\nimport Init.Data.BitVec.Lemmas\npublic theorem Proof.verify : Expected.claim := ProofA.verify_ok\n",
    );
    trans_ok.set("ProofB", TargetRole::Proof, "module\nprelude\npublic import Init.Data.BitVec.Basic\nimport Init.Data.BitVec.Lemmas\npublic theorem ProofB.lemma : ∀ p : BitVec 8, BitVec.and p p = p := fun _ => BitVec.and_self\n");
    trans_ok.set("ProofA", TargetRole::Proof, "module\nprelude\npublic import Expected\nimport ProofB\npublic theorem ProofA.verify_ok : Expected.claim := And.intro rfl (ProofB.lemma _)\n");
    assert_eq!(trans_ok.run().unwrap()["replay"], true);

    make_mod(clean_spec, "module\nprelude\npublic import Expected\nimport Init.System.IO\nimport Init.Data.BitVec.Lemmas\npublic theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n").reject("disallowed sysroot import");
    make_mod(clean_spec, "module\nprelude\npublic import Expected\nimport Init.Data.BitVec.Lemmas\npublic def Trusted.MirSemantics.extra : Nat := 1\npublic theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n").reject_audit("cannot declare constant Trusted.MirSemantics.extra in Trusted namespace");
    make_mod(clean_spec, "module\nprelude\npublic import Expected\nimport Init.Data.BitVec.Lemmas\npublic def Option.custom : Nat := 1\npublic theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n").reject_audit("reserved kernel namespace Option");

    let mut auth_bad = make_mod(clean_spec, clean_proof);
    auth_bad.set("Captured", TargetRole::Capture, "module\nprelude\npublic import Model\nimport ProofHelper\n@[expose] public section\ndef Captured.program : BitVec 8 := BitVec.ofNat 8 7\nend\n");
    auth_bad.set("ProofHelper", TargetRole::Proof, "module\nprelude\npublic import Init.Core\n");
    auth_bad.reject("Captured cannot import ProofHelper");
}

// Direct Lean checks on `TrustedBoundary` import modifiers, realized theorem
// metadata, compiler helpers, alternate proofs, inventory layout, and DAGs.
#[test]
fn direct_cross_module_imports_and_realized_helper_unit_probes() {
    let f = Fixture::new(PROOF);
    let mut checker = f.checker();
    let stage = checker.stage().to_path_buf();
    let exp_lit =
        serde_json::to_string(&stage.join("cross_probe_export.json").to_string_lossy()).unwrap();
    let mut src = fs::read_to_string(&checker.tool_admission().unwrap().inspector).unwrap();
    src.push_str(&format!(r##"
#eval do
  let failExpect (lbl want : String) (act : IO Unit) : IO Unit := do
    let ok ← try act; pure false catch e =>
      unless (e.toString.splitOn want).length > 1 do throw <| IO.userError s!"{{lbl}}: {{e}}"
      pure true
    unless ok do throw <| IO.userError s!"{{lbl}}: expected {{want}}"
  let mkImp (m : Lean.Name) (ia ex mt : Bool) : Lean.Import := {{ module := m, importAll := ia, isExported := ex, isMeta := mt }}
  TrustedBoundary.validateTargetImports "S" #[mkImp `Init false true false, mkImp `Init false true true]
  TrustedBoundary.validateTargetImports "S" #[mkImp `H false false false] (allowModule := true)
  TrustedBoundary.validateTargetImports "Anneal.NatBitwise" #[mkImp `Init.Data.Nat.Bitwise.Basic true false false] true true
  for (lbl, am, atAll, imps, want) in #[("priv", false, false, #[mkImp `Init false false false], "import modifiers"), ("all", false, false, #[mkImp `Init true true false], "import modifiers"), ("noTheory", true, false, #[mkImp `Init.Data.Nat.Bitwise.Basic true false false], "import modifiers"), ("badAll", true, true, #[mkImp `Model true false false], "import modifiers"), ("metaInit", false, false, #[mkImp `Init false true true], "meta import Init"), ("metaMod", true, false, #[mkImp `Model false false true], "meta import Model"), ("uv", true, false, #[mkImp `Std.Internal.UV.TCP false true false], "disallowed sysroot import")] do
    failExpect lbl want (TrustedBoundary.validateTargetImports "S" imps am atAll)
  let env ← TrustedBoundary.importEnv (Lean.Json.mkObj [("sysroot", Lean.toJson ""), ("artifacts", Lean.Json.arr #[])]) #[`Init.Control.Lawful.Instances, `Init.Core]
  let hn := `Option.map.eq_1
  let mkT (n : Lean.Name) (lps : List Lean.Name) (ty val : Lean.Expr) (all := [n]) : Lean.ConstantInfo := .thmInfo {{ name := n, levelParams := lps, type := ty, value := val, all }}
  let t0 := mkT hn [`u] (Lean.mkConst `True) (Lean.mkConst `True.intro)
  let tAlt := mkT hn [`u] (Lean.mkConst `True) (Lean.mkConst `trivial)
  let d0 : Lean.ConstantInfo := .defnInfo {{ name := hn, levelParams := [`u], type := Lean.mkConst `True, value := Lean.mkConst `True.intro, hints := .opaque, safety := .safe, all := [hn] }}
  let d1 : Lean.ConstantInfo := .defnInfo {{ name := hn, levelParams := [`u], type := Lean.mkConst `True, value := Lean.mkConst `trivial, hints := .opaque, safety := .safe, all := [hn] }}
  unless TrustedBoundary.sameRealizedThmHeader t0 tAlt do throw <| IO.userError "sameRealized alt"
  for c in [mkT hn [`v] (Lean.mkConst `True) (Lean.mkConst `True.intro), mkT hn [`u] (Lean.mkConst `False) (Lean.mkConst `True.intro), mkT hn [`u] (Lean.mkConst `True) (Lean.mkConst `True.intro) [], d0] do
    if TrustedBoundary.sameRealizedThmHeader t0 c then throw <| IO.userError "sameRealized bad"
  unless TrustedBoundary.isRealizedOrCompilerHelper env {{}} (· == `Option.map) t0 true do throw <| IO.userError "helper eq_1"
  if TrustedBoundary.isRealizedOrCompilerHelper env {{}} (fun _ => false) t0 true then throw <| IO.userError "helper unk"
  if TrustedBoundary.isRealizedOrCompilerHelper env {{}} (· == `X.f) (mkT `X.f.eq_1 [`u] (Lean.mkConst `True) (Lean.mkConst `True.intro)) true then throw <| IO.userError "helper unres"
  if TrustedBoundary.isRealizedOrCompilerHelper env {{}} (· == `Option.map) (mkT `Option.map.dup [`u] (Lean.mkConst `True) (Lean.mkConst `True.intro)) true then throw <| IO.userError "helper dup"
  let spElse := mkT `Option.map._sparseCasesOn_0.else_eq [`u] (Lean.mkConst `True) (Lean.mkConst `True.intro)
  unless TrustedBoundary.isRealizedOrCompilerHelper env {{}} (· == `Option.map) spElse true && !TrustedBoundary.isRealizedOrCompilerHelper env {{}} (· == `Option.map) spElse false do throw <| IO.userError "helper sparse"
  unless (← TrustedBoundary.inventoryAlternates t0 t0).isEmpty && (← TrustedBoundary.inventoryAlternates t0 tAlt).size == 2 do throw <| IO.userError "invAlts"
  failExpect "invTy" "stored declaration type differs" (discard <| TrustedBoundary.inventoryAlternates t0 (mkT hn [`u] (Lean.mkConst `False) (Lean.mkConst `True.intro)))
  failExpect "invSh" "stored declaration differs" (discard <| TrustedBoundary.inventoryAlternates d0 d1)
  TrustedBoundary.checkAlternateProofs env.toKernelEnv #[mkT hn [] (Lean.mkConst `True) (Lean.mkConst `True.intro)]
  failExpect "altDef" "non-theorem alternate" (TrustedBoundary.checkAlternateProofs env.toKernelEnv #[d0])
  failExpect "altProp" "not a proposition" (TrustedBoundary.checkAlternateProofs env.toKernelEnv #[mkT hn [] (Lean.mkConst `Nat) (Lean.mkConst `Nat.zero)])
  failExpect "altPf" "alternate pinned theorem proof check" (TrustedBoundary.checkAlternateProofs env.toKernelEnv #[mkT hn [`u] (Lean.mkConst `True) (Lean.mkConst `Nat.zero)])
  failExpect "invNm" "invalid inventory" (TrustedBoundary.verifyModuleHeaderInventory `P {{ isModule := false, imports := #[], constNames := #[`A], extraConstNames := #[], constants := #[d0], entries := #[] }})
  failExpect "invDp" "duplicate declaration" (TrustedBoundary.verifyModuleHeaderInventory `P {{ isModule := false, imports := #[], constNames := #[hn, hn], extraConstNames := #[], constants := #[d0, d0], entries := #[] }})
  let found := env.header.modules.map (fun (m : Lean.EffectiveImport) => m.module)
  let baseG : List (String × Lean.Json) := (env.header.modules.zip env.header.moduleData).toList.map fun ((m : Lean.EffectiveImport), (d : Lean.ModuleData)) => (m.module.toString, Lean.toJson d.imports)
  let ci := Lean.toJson #[mkImp `Init.Core false true false]
  let mkReq (tMods : List (String × Bool × String)) (exMods : List (String × List Nat × List Lean.Json)) (g : List (String × Lean.Json)) : IO Lean.Json := do
    let p (s : String) := IO.ofExcept <| Lean.Json.parse s
    let ms := exMods.map fun ((m : String), (cn : List Nat), (cs : List Lean.Json)) => Lean.Json.mkObj [("module", Lean.toJson m), ("isModule", Lean.toJson true), ("imports", ci), ("constNames", Lean.toJson cn), ("constants", Lean.toJson cs)]
    let pe := Lean.Json.mkObj [("schemaVersion", Lean.toJson (1 : Nat)), ("names", ← p "[[\"a\"],[\"s\",0,\"Option\"],[\"s\",1,\"map\"],[\"s\",2,\"eq_1\"],[\"s\",0,\"True\"],[\"s\",4,\"intro\"],[\"s\",0,\"Shared\"],[\"s\",6,\"dup\"],[\"s\",0,\"False\"]]"), ("levels", Lean.Json.arr #[]), ("exprs", ← p "[[\"c\",4,[]],[\"c\",5,[]],[\"c\",8,[]]]"), ("modules", Lean.toJson ms), ("compilerOverrides", ← p "{{\"implementedBy\":[],\"extern\":[],\"csimp\":[],\"export\":[],\"init\":[],\"builtinInit\":[],\"cpass\":[],\"constantFold\":[],\"postponedCompile\":[]}}")]
    IO.FS.writeFile {exp_lit} pe.compress
    let tm := tMods.map fun ((m : String), (isM : Bool), (r : String)) => Lean.Json.mkObj [("module", Lean.toJson m), ("expectedSha256", Lean.toJson "0"), ("role", Lean.toJson r), ("isModule", Lean.toJson isM)]
    let b := Lean.Json.mkObj [("requestSha256", "0"), ("captureSha256", "0"), ("modelManifestSha256", "0"), ("specificationManifestSha256", "0")]
    let tgt := Lean.Json.mkObj [("modules", Lean.toJson tm), ("theoremModule", Lean.toJson "Proof"), ("theoremName", Lean.toJson "Proof.verify"), ("expectedModule", Lean.toJson "Expected"), ("expectedDeclaration", Lean.toJson "Expected.claim"), ("canonicalRoot", Lean.toJson "R"), ("subjectDeclaration", Lean.toJson "S"), ("specificationDeclaration", Lean.toJson "P"), ("allowSorryInProof", Lean.toJson false), ("bindings", b)]
    pure <| Lean.Json.mkObj [("mode", Lean.toJson "target-audit"), ("sysroot", Lean.toJson ""), ("artifacts", Lean.Json.arr #[]), ("graph", Lean.Json.mkObj g), ("foundation", Lean.Json.arr #["Init.Control.Lawful.Instances", "Init.Core"]), ("libraries", Lean.Json.arr #[]), ("axioms", ← p "[[\"Classical.choice\",\"Init.Prelude\"],[\"Quot.sound\",\"Init.Prelude\"],[\"propext\",\"Init.Core\"]]"), ("proofExportPath", Lean.toJson {exp_lit}), ("target", tgt)]
  let th (idx tyIdx : Nat) := Lean.Json.parse s!"[\"thm\",{{idx}},[],{{tyIdx}},1,[{{idx}}]]" |>.toOption.get!
  failExpect "forgedEq" "duplicate target declaration Option.map.eq_1" (discard <| TrustedBoundary.targetAudit (← mkReq [("Proof", true, "proof")] [("Proof", [3], [th 3 0])] (("Proof", ci) :: baseG)) found)
  failExpect "forgedDup" "duplicate target declaration Shared.dup" (discard <| TrustedBoundary.targetAudit (← mkReq [("HelperA", true, "proof"), ("Proof", true, "proof")] [("HelperA", [7], [th 7 0]), ("Proof", [7], [th 7 2])] (("HelperA", ci) :: ("Proof", ci) :: baseG)) found)
  failExpect "foreignMod" "foreign exported proof module Foreign" (discard <| TrustedBoundary.targetAudit (← mkReq [("Proof", true, "proof")] [("Foreign", [7], [th 7 0])] (("Proof", ci) :: baseG)) found)
  failExpect "dupMod" "duplicate exported proof module Proof" (discard <| TrustedBoundary.targetAudit (← mkReq [("Proof", true, "proof")] [("Proof", [7], [th 7 0]), ("Proof", [7], [th 7 0])] (("Proof", ci) :: baseG)) found)
  failExpect "missMod" "missing exported proof module Proof" (discard <| TrustedBoundary.targetAudit (← mkReq [("Proof", true, "proof")] [] (("Proof", ci) :: baseG)) found)
  failExpect "dagDiff" "compiled module/import DAG differs" (discard <| TrustedBoundary.targetAudit (← mkReq [("Proof", true, "proof")] [("Proof", [7], [th 7 0])] (("Proof", Lean.Json.arr #[]) :: baseG)) found)
"##));
    let p = stage.join("CrossModuleProbe.lean");
    fs::write(&p, src).unwrap();
    checker.process("cross-module-unit-probe", &[p.to_string_lossy().into_owned()]).unwrap();
}
