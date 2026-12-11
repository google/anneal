import Lean
import Lean.Parser

open Lean

def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

def allowedTopKinds : List Name := [
  `Lean.Parser.Command.declaration,
  `Lean.Parser.Command.namespace,
  `Lean.Parser.Command.end,
  `Lean.Parser.Command.open,
  `Lean.Parser.Command.section,
  `Lean.Parser.Command.moduleDoc
]

def allowedDeclKinds : List Name := [
  `Lean.Parser.Command.definition,
  `Lean.Parser.Command.abbrev
]

def allowedOpenNamespaces : List String := [
  "Trusted.MirAst",
  "Trusted.MirSemantics",
  "Trusted.MirSemantics.Val",
  "Trusted.MirSemantics.TerminalOut",
  "Trusted.MirSemantics.FaultKind",
  "Trusted.Framework",
  "Spec",
  "Specs",
  "Endianness"
]

def isAllowedOpenNs (ns : String) : Bool :=
  allowedOpenNamespaces.any fun p => ns == p || ns.startsWith (p ++ ".")

def isAllowedSpecNs (ns : String) (fileStem : String) : Bool :=
  let reservedRoots := [
    "Init", "Std", "Lean", "Trusted", "Proof", "_root_", "Nat", "Int", "Bool",
    "List", "Option", "BitVec", "UInt8", "UInt16", "UInt32", "UInt64", "USize",
    "String", "Char", "Array", "ByteArray", "Classical"
  ]
  if reservedRoots.any (fun r => ns == r || ns.startsWith (r ++ ".")) then false
  else
    ns == "Spec" || ns == "Specs" || ns.startsWith "Spec." || ns.startsWith "Specs."
    || (fileStem.endsWith "Spec" && (ns == fileStem || ns.startsWith (fileStem ++ ".")))

def bannedSubtreeKinds : List Name := [
  `Lean.Parser.Term.open,
  `Lean.Parser.Term.scoped,
  `Lean.Parser.Term.set_option,
  `Lean.Parser.Term.setOption,
  `Lean.Parser.Term.letI,
  `Lean.Parser.Term.haveI,
  `Lean.Parser.Command.openScoped,
  `Lean.Parser.Command.openRenaming,
  `Lean.Parser.Command.openHiding,
  `Lean.Parser.Command.openOnly,
  `Lean.Parser.Command.structure,
  `Lean.Parser.Command.inductive,
  `Lean.Parser.Command.instance,
  `Lean.Parser.Command.axiom,
  `Lean.Parser.Command.opaque,
  `Lean.Parser.Command.theorem,
  `Lean.Parser.Command.example,
  `Lean.Parser.Command.notation,
  `Lean.Parser.Command.mixfix,
  `Lean.Parser.Command.prefix,
  `Lean.Parser.Command.postfix,
  `Lean.Parser.Command.macro,
  `Lean.Parser.Command.macro_rules,
  `Lean.Parser.Command.syntax,
  `Lean.Parser.Command.elab,
  `Lean.Parser.Command.set_option,
  `Lean.Parser.Command.attribute,
  `Lean.Parser.Command.variable,
  `Lean.Parser.Command.export,
  `Lean.Parser.Command.in,
  `Lean.Parser.Command.eval,
  `Lean.Parser.Command.check,
  `Lean.Parser.Command.print
]

def bannedAttrNames : List String := [
  "instance", "default_instance", "scoped", "local", "macro", "elab", "implemented_by", "extern", "csimp"
]

def bannedIdentPatterns : List String := [
  "_flat_ctor", "instSizeOfDefault", "Ord.opposite", "BitVec.Signed", "Classical", "term_"
]

def isAllowedSpecCodePoint (c : Char) : Bool :=
  let v := c.toNat
  if v == 9 || v == 10 || v == 13 || (32 <= v && v <= 126) then true
  else
    -- Audited 29-code-point mathematical + Lean guillemet allowlist
    v ∈ [
      0x00A7, 0x00AB, 0x00AC, 0x00B1, 0x00BB, 0x00D7, 0x03B1,
      0x2080, 0x2081, 0x2082, 0x2083, 0x2084, 0x2085,
      0x2115, 0x2192, 0x2194, 0x2200, 0x2203, 0x2208, 0x2209,
      0x221E, 0x2223, 0x2227, 0x2228, 0x2260, 0x2264, 0x2265,
      0x27E8, 0x27E9
    ]

def allowedImportPrefixes : List String := [
  "Trusted.",
  "Init.Data.BitVec.BasicAux",
  "Init.Data.Nat.Div.Basic",
  "Init.Data.Int.Basic",
  "Init.Data.Nat.Bitwise.Basic",
  "Init.Data.Nat.Basic",
  "Init.Prelude",
  "Endianness"
]

def isAllowedImport (m : String) : Bool :=
  allowedImportPrefixes.any fun p =>
    if p.endsWith "." then m.startsWith p else m == p

partial def walkSubtree (stx : Syntax) (errs : Array String) : Array String :=
  match stx with
  | .missing => errs
  | .atom _ _ => errs
  | .ident _ _ val _ =>
    let s := val.toString
    let errs := if s.startsWith "_root_." || s == "_root_" then
        errs.push s!"banned_root_escape_ident:{s}"
      else errs
    let errs := bannedIdentPatterns.foldl (init := errs) fun acc pat =>
      if hasSub s pat then acc.push s!"banned_ident_pattern:{pat}:{s}" else acc
    errs
  | .node _ k args =>
    let errs := if bannedSubtreeKinds.contains k then
        errs.push s!"banned_syntax_kind:{k}"
      else errs
    -- Check attribute nodes inside modifiers
    let errs := if k == `Lean.Parser.Term.attrInstance then
        let txt := stx.prettyPrint.pretty
        bannedAttrNames.foldl (init := errs) fun acc a =>
          if hasSub txt a then acc.push s!"banned_attr:{a}" else acc
      else errs
    -- Check `noncomputable` / `unsafe` / `partial` modifiers
    let errs := if k == `Lean.Parser.Command.unsafe || k == `Lean.Parser.Command.partial then
        errs.push s!"banned_modifier:{k}"
      else errs
    args.foldl (fun acc a => walkSubtree a acc) errs

partial def collectIdents (stx : Syntax) (acc : Array Name) : Array Name :=
  match stx with
  | .ident _ _ val _ => acc.push val
  | .node _ _ args => args.foldl (fun a c => collectIdents c a) acc
  | _ => acc

def checkFile (env : Environment) (path : System.FilePath) : IO (Array String) := do
  let input ← IO.FS.readFile path
  let mut errs : Array String := #[]

  -- 1. Strict Unicode allowlist check
  for c in input.toList do
    if !isAllowedSpecCodePoint c then
      errs := errs.push s!"banned_unicode:U+{String.ofList (Nat.toDigits 16 c.toNat)}"
      break

  let ictx := Parser.mkInputContext input path.toString
  let (header, parserState, msgs) ← Parser.parseHeader ictx
  if msgs.hasErrors then
    return errs.push "header_parse_error"

  -- 2. Header checks: must have `prelude`, and all imports must be allowlisted
  let headerTxt := header.raw.prettyPrint.pretty
  if !hasSub headerTxt "prelude" then
    errs := errs.push "missing_prelude_header"
  -- Extract import module names from header syntax
  let mut importNames : Array Name := #[]
  let rec collectImports : Syntax → Array Name → Array Name
    | .node _ k args, acc =>
      if k == `Lean.Parser.Module.import then
        let ids := collectIdents (.node .none k args) #[]
        acc ++ ids
      else
        args.foldl (fun a c => collectImports c a) acc
    | _, acc => acc
  importNames := collectImports header.raw #[]
  for imp in importNames do
    if !isAllowedImport imp.toString then
      errs := errs.push s!"banned_import:{imp}"

  -- 3. Parse every command and audit top-level + full recursive subtree
  let mut st := parserState
  let mut msgs := msgs
  let pmctx : Parser.ParserModuleContext := { env, options := {} }
  let mut nsStack : List String := []
  while true do
    let (cmd, st', msgs') := Parser.parseCommand ictx pmctx st msgs
    st := st'; msgs := msgs'
    if Parser.isTerminalCommand cmd then break
    let k := cmd.getKind
    if !allowedTopKinds.contains k then
      errs := errs.push s!"banned_top_command:{k}"
    -- Validate declaration subtype (only def / abbrev, NEVER structure/class/instance/axiom/theorem)
    if k == `Lean.Parser.Command.declaration then
      let body := cmd[1]
      let bk := body.getKind
      if !allowedDeclKinds.contains bk then
        errs := errs.push s!"banned_decl_kind:{bk}"
      -- Check declared identifier doesn't use _root_. and isn't outside Spec/Specs when at root
      let declIdNode := body[1]
      let declIds := collectIdents declIdNode #[]
      for did in declIds do
        let ds := did.toString
        if ds.startsWith "_root_." || ds == "_root_" then
          errs := errs.push s!"banned_decl_root_escape:{ds}"
        if hasSub ds "term_" then
          errs := errs.push s!"banned_operator_decl_name:{ds}"
    -- Validate `namespace` command
    if k == `Lean.Parser.Command.namespace then
      let fileStem := (path.fileStem).getD ""
      let nsIds := collectIdents cmd #[]
      for nid in nsIds do
        let nstr := nid.toString
        let fullNs := if nsStack.isEmpty then nstr else String.intercalate "." (nsStack.reverse ++ [nstr])
        nsStack := nstr :: nsStack
        if !isAllowedSpecNs fullNs fileStem then
          errs := errs.push s!"banned_namespace:{fullNs}"
    -- Validate `end` command
    if k == `Lean.Parser.Command.end then
      if !nsStack.isEmpty then
        nsStack := nsStack.tail!
    -- Validate `open` command: ONLY `openSimple` with allowlisted namespaces
    if k == `Lean.Parser.Command.open then
      let decl := cmd[1]
      if decl.getKind != `Lean.Parser.Command.openSimple then
        errs := errs.push s!"banned_open_form:{decl.getKind}"
      else
        let openIds := collectIdents decl #[]
        for oid in openIds do
          if !isAllowedOpenNs oid.toString then
            errs := errs.push s!"banned_open_namespace:{oid}"

    -- Full recursive subtree walk on every command!
    errs := walkSubtree cmd errs

  if msgs.hasErrors then
    errs := errs.push "command_parse_error"
  return errs

unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init.Prelude }, { module := `Init.Notation }, { module := `Init.NotationExtra }, { module := `Init.Data.List.Notation }] {} (loadExts := true)
  match args with
  | "manifest" :: mPath :: _ =>
    let raw ← IO.FS.readFile mPath
    let arr := ((Json.parse raw).toOption.get!).getArr?.toOption.get!
    let mut results : Array Json := #[]
    for item in arr do
      let src := (item.getObjValAs? String "src").toOption.get!
      let sid := (item.getObjValAs? String "id").toOption.get!
      let errs ← checkFile env src
      results := results.push <| Json.mkObj [
        ("id", sid),
        ("ok", errs.isEmpty),
        ("errors", Json.arr (errs.map Json.str))
      ]
    IO.println (Json.arr results).compress
  | "file" :: fPath :: _ =>
    let errs ← checkFile env fPath
    IO.println (Json.mkObj [("ok", errs.isEmpty), ("errors", Json.arr (errs.map Json.str))]).compress
  | _ =>
    IO.eprintln "Usage: manifest <manifest.json> | file <file.lean>"
    IO.Process.exit 2
