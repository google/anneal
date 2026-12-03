// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live parse-tree round-trip and negative-vector probe against
//! `TrustedBoundary`.

use std::fs;

use anneal_audit::Json;

use super::super::{Fixture, PROOF};

pub(super) fn run(spec_base: &str, vectors: &[(&str, &str, &str)]) {
    // 1. Live parse-tree round-trip probe + exhaustive check of all negative
    //    vectors against `TrustedBoundary.parseAndInspectSpecCommands` in one
    //    loaded `Init` + `Std` parser environment (~3 s total).
    let fixture = Fixture::new(PROOF);
    let mut checker = fixture.checker();
    let adm = checker.tool_admission().unwrap().clone();
    let vectors_json_path = checker.stage().join("spec_preflight_vectors.json");
    let vectors_json: Vec<Json> = vectors
        .iter()
        .map(|(label, snippet, expected)| {
            serde_json::json!([label, format!("{snippet}{spec_base}"), expected])
        })
        .collect();
    fs::write(
        &vectors_json_path,
        serde_json::to_vec(&vectors_json).unwrap(),
    )
    .unwrap();
    let struct_rec_src = "structure Spec.WithRec where\n  x : Nat :=\n    let rec sHelper (n : Nat) : Nat :=\n      match n with\n      | 0 => 0\n      | k + 1 => sHelper k\n    sHelper 2\n";
    let struct_rec_dir = checker.stage().join("struct-letrec-fixture");
    fs::create_dir_all(&struct_rec_dir).unwrap();
    let struct_rec_lean = struct_rec_dir.join("SpecWithRec.lean");
    let struct_rec_olean = struct_rec_dir.join("SpecWithRec.olean");
    fs::write(&struct_rec_lean, struct_rec_src).unwrap();
    checker
        .process(
            "compile-struct-letrec",
            &[
                "-j1".to_string(),
                "-M2048".to_string(),
                "-R".to_string(),
                struct_rec_dir.to_string_lossy().into_owned(),
                "-o".to_string(),
                struct_rec_olean.to_string_lossy().into_owned(),
                struct_rec_lean.to_string_lossy().into_owned(),
            ],
        )
        .unwrap();
    let mut source = fs::read_to_string(&adm.inspector).unwrap();
    source.push_str(&format!(
        r#"

#eval do
  Lean.initSearchPath (System.FilePath.mk {:?})
  unsafe Lean.enableInitializersExecution
  let env ← Lean.importModules #[{{ module := `Init }}, {{ module := `Std }}] {{}}
    (trustLevel := 0) (plugins := #[]) (loadExts := true) (level := .private)
  let (cmdKinds, tacKinds) ← TrustedBoundary.collectSpecParserSets env
  unless cmdKinds.contains ``Lean.Parser.Command.eval &&
      cmdKinds.contains ``Lean.Parser.Command.initialize &&
      !cmdKinds.contains ``Lean.Parser.Command.declModifiers do
    throw <| IO.userError "unexpected commandLikeKinds partition"
  unless tacKinds.contains `Lean.Parser.Tactic.bvDecide &&
      tacKinds.contains `Lean.Parser.Tactic.nativeDecide &&
      tacKinds.contains `Lean.Parser.Tactic.grind &&
      tacKinds.contains `Lean.Parser.Tactic.runTac &&
      tacKinds.contains `Lean.Parser.Tactic.Conv.conv do
    throw <| IO.userError "unexpected tacticLikeKinds partition"
  let parseHasKind (src : String) (want : Lean.Name) : IO Unit := do
    let ctx := Lean.Parser.mkInputContext src "<rt>"
    let (stx, st, msgs) := Lean.Parser.parseCommand ctx {{ env := env, options := {{}} }} {{}} {{}}
    if msgs.hasErrors || st.recovering then
      throw <| IO.userError s!"parse failed for: {{src}}"
    let rec hasKind : Lean.Syntax → Bool
      | .node _ k args => k == want || args.any hasKind
      | _ => false
    unless hasKind stx do
      throw <| IO.userError s!"expected syntax kind {{want}} in: {{src}}"
  parseHasKind "def s := include_str \"foo\"" ``Lean.includeStr
  parseHasKind "def e : Nat := by_elab return 0" ``Lean.byElab
  parseHasKind "noncomputable section S" ``Lean.Parser.Command.sectionHeader
  parseHasKind "attribute [local simp] Nat.add_zero" ``Lean.Parser.Term.attrInstance
  parseHasKind "deriving instance BEq for Nat" ``Lean.Parser.Command.derivingClass
  parseHasKind "set_option maxHeartbeats 100 in def f := 1" ``Lean.Parser.Command.set_option
  parseHasKind "def f := set_option maxHeartbeats 100 in 1" ``Lean.Parser.Term.set_option
  parseHasKind "theorem t : 1 = 1 := by decide +native" `Lean.Parser.Tactic.decide
  parseHasKind "def q := `(1 + 2)" `Lean.Parser.Term.quot
  parseHasKind "def dq := `(term| 1 + 2)" `Lean.Parser.Term.dynamicQuot
  parseHasKind "def x := (#[] : Array Nat)[0]!" `«term__[_]_!»
  parseHasKind "def x : Nat := Id.run do\n  let mut i := 1\n  while i > 0 do i := i - 1\n  return i" `Lean.Parser.Term.doWhile
  parseHasKind "def x : Nat := Id.run do\n  repeat break\n  return 0" `Lean.Parser.Term.doRepeat
  parseHasKind "def x : Nat := Id.run do\n  let mut i := 0\n  repeat i := i + 1 until i > 0\n  return i" `Lean.Parser.Term.doRepeatUntil
  let raw ← IO.FS.readFile (System.FilePath.mk {:?})
  let j ← IO.ofExcept (Lean.Json.parse raw)
  let cases ← IO.ofExcept (Lean.fromJson? (α := Array (Array String)) j)
  let rootScope : TrustedBoundary.ParseScope :=
    {{ header := "", currNamespace := .anonymous, openDecls := [] }}
  for row in cases do
    let #[label, body, want] := row
      | throw <| IO.userError "malformed test vector row"
    let ctx := Lean.Parser.mkInputContext body label
    let ok ← try
      TrustedBoundary.parseAndInspectSpecCommands ctx cmdKinds tacKinds env
        [rootScope] `Spec {{}} {{}}
      pure false
    catch e =>
      let msg := e.toString
      unless msg.startsWith "policy:" && (msg.splitOn want).length > 1 do
        throw <| IO.userError s!"{{label}}: expected {{want}} in {{msg}}"
      pure true
    unless ok do
      throw <| IO.userError s!"{{label}}: unexpectedly accepted"
  -- Non-`module` specs reject `@[expose]` attributes and section modifiers.
  for (label, body, want) in #[
      ("nonmod-expose-def", "@[expose] def Spec.e : Nat := 0\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n", "unsupported attribute"),
      ("nonmod-expose-sec", "@[expose] section S\nend S\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n", "unsupported section/namespace modifier")
    ] do
    let ctx := Lean.Parser.mkInputContext body label
    let rejected ← try
      TrustedBoundary.parseAndInspectSpecCommands ctx cmdKinds tacKinds env
        [rootScope] `Spec {{}} {{}} false
      pure false
    catch e =>
      let msg := e.toString
      unless msg.startsWith "policy:" && (msg.splitOn want).length > 1 do
        throw <| IO.userError s!"{{label}}: expected {{want}} in {{msg}}"
      pure true
    unless rejected do
      throw <| IO.userError s!"{{label}}: unexpectedly accepted"
  -- `module`-mode (`isModule := true`) admits `public`, `@[expose]`,
  -- `@[expose] public section`, and `public noncomputable section`, while
  -- rejecting `meta`, `@[local expose]`, and `attribute [-expose]`.
  let modOk := #[
    "@[expose] public section\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\nend\n",
    "public noncomputable section S\ndef Spec.ncHelper : Nat := 0\nend S\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    "@[expose] public def Spec.helper (n : Nat) : Nat := n\npublic theorem Spec.thm : True := trivial\nprivate theorem Spec.privThm : True := trivial\npublic section\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\nend\n",
    "open System.Platform renaming numBits -> nb, getNumBits -> gnb\ndef Spec.okBits : Nat := nb\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    "open Std renaming HashMap -> HM, HashSet -> HS\ndef Spec.okLocal (Async : Nat) : Nat := Async\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n"
  ]
  for body in modOk do
    let ctx := Lean.Parser.mkInputContext body "mod-ok"
    TrustedBoundary.parseAndInspectSpecCommands ctx cmdKinds tacKinds env
      [rootScope] `Spec {{}} {{}} true
  -- Verify `collectCommandSpecDecls` collects `let rec` helpers inside
  -- `structure` and `class` default field initializers as optional `def`s
  -- matching Lean's `<StructName>.<letId>` prefix, and confirm against the
  -- compiled `SpecWithRec.olean` that Lean emits `Spec.WithRec.sHelper.match_1`.
  let (compiledStructMd, _) ← Lean.readModuleData (System.FilePath.mk {:?})
  unless compiledStructMd.constNames.contains `Spec.WithRec.sHelper.match_1 do
    throw <| IO.userError
      s!"expected SpecWithRec.olean to contain Spec.WithRec.sHelper.match_1, got: {{compiledStructMd.constNames}}"
  let structRecSrc :=
    "structure Spec.WithRec where\n  x : Nat :=\n    let rec sHelper (n : Nat) : Nat :=\n      match n with\n      | 0 => 0\n      | k + 1 => sHelper k\n    sHelper 2\n" ++
    "class Spec.ClsRec where\n  y : Nat :=\n    let rec cHelper (n : Nat) : Nat := n\n    cHelper 0\n"
  let structDecls ← TrustedBoundary.parseAndInspectSpecCommandsDecls
    (Lean.Parser.mkInputContext structRecSrc "struct-letrec")
    cmdKinds tacKinds env [rootScope] `Spec {{}} {{}} false
  let hasStructHelper := structDecls.any fun d =>
    (d.getObjValAs? String "name").toOption == some "Spec.WithRec.sHelper" &&
    (d.getObjValAs? Bool "isOptional").toOption == some true
  let hasClassHelper := structDecls.any fun d =>
    (d.getObjValAs? String "name").toOption == some "Spec.ClsRec.cHelper" &&
    (d.getObjValAs? Bool "isOptional").toOption == some true
  unless hasStructHelper && hasClassHelper do
    throw <| IO.userError s!"missing structure/class default let rec decls: {{structDecls}}"
  for (label, body, want) in #[
      ("mod-meta-sec", "meta section S\nend S\n", "unsupported section/namespace modifier"),
      ("mod-public-meta-sec", "public meta section S\nend S\n", "unsupported section/namespace modifier"),
      ("mod-meta-def", "meta def Spec.m : Nat := 0\n", "unsupported declaration modifier"),
      ("mod-public-meta-def", "public meta def Spec.m : Nat := 0\n", "unsupported declaration modifier"),
      ("mod-local-expose", "@[local expose] public def f : Nat := 0\n", "unsupported attribute"),
      ("mod-erase-expose", "attribute [-expose] Nat.add\n", "unsupported attribute removal")
    ] do
    let ctx := Lean.Parser.mkInputContext body label
    let rejected ← try
      TrustedBoundary.parseAndInspectSpecCommands ctx cmdKinds tacKinds env
        [rootScope] `Spec {{}} {{}} true
      pure false
    catch e =>
      let msg := e.toString
      unless msg.startsWith "policy:" && (msg.splitOn want).length > 1 do
        throw <| IO.userError s!"{{label}}: expected {{want}} in {{msg}}"
      pure true
    unless rejected do
      throw <| IO.userError s!"{{label}}: unexpectedly accepted"
"#,
        adm.prefix.to_string_lossy(),
        vectors_json_path.to_string_lossy(),
        struct_rec_olean.to_string_lossy()
    ));
    let probe = checker.stage().join("SpecPreflightRoundTrip.lean");
    fs::write(&probe, source).unwrap();
    checker
        .process(
            "spec-preflight-roundtrip",
            &[probe.to_string_lossy().into_owned()],
        )
        .unwrap();
}
