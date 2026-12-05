-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Init.Data.String.Bootstrap
public import Anneal.Interop.AssuranceAlgebra

public section

/-!
# Provenance-Bound Anti-Laundering Guard (`Anneal.Interop.ProvenanceGuard`)

Zero-TCB Pass-1 theory library formalizing the language-agnostic two-pathway
provenance guard for external verification evidence records:

1. **Pathway 1 — Positive `implCapableAdapters` allowlist bound to
   non-self-declared runner provenance:** `target = implementation` is rejected
   by default for every unlisted `(toolName, adapterBase)` pair, and even for
   allowlisted adapters requires out-of-band `RunnerProvenance` (`adapterDigest`
   registered in a well-formed `ProvenancePolicy`, or `verifiedReplay` carrying
   a runner-attested `AdapterId` and `status = reproduced`). Both Pathway 1
   variants bind `rec.reproduceCmd` propositionally to the runner-observed
   `executedCmd` (validated against `allowedCommandPrefix`), bind
   `expectedImplSpec` to the runner-computed `implSpecDigest` (`BEq`-level in
   general, propositional equality under `[LawfulBEq D]`, defeating cross-crate
   or cross-spec relabeling of genuine passing runs), require the
   runner-attested list of executed & passing properties/harnesses
   (`executedProperties`) to contain `rec.summary.property` (defeating zero-test
   replays and subset-selection mismatches such as `--harness trivial --exact`),
   bind `rec.summary.coverage`, `rec.summary.trustedComponents`,
   `rec.exploredStates`, `rec.stateProjection`, `rec.summary.nonVacuity`, and
   `rec.summary.clausesUnchecked` propositionally to runner-attested values
   (plus tool-level coverage ceilings rejecting non-sampled claims for
   sampled-only tools and `.universal` claims for finite-state `stateright`
   across both pathways and targets), require out-of-band runner
   attestation that the execution environment was sanitized on a default-deny
   basis (cleared environment with only an explicit minimal allowlist and pinned
   `PATH`/toolchain, excluding `RUSTC_WRAPPER`, `RUSTC_WORKSPACE_WRAPPER`,
   `RUSTC`, `RUSTDOC`, `RUSTFLAGS`, `RUSTUP_TOOLCHAIN`, `CARGO_*`, `KANI_*`,
   `PROPTEST_*`, `NEXTEST_*`, and forbidding unverified `.cargo/config*`,
   `.config/nextest.toml`, any `[package|workspace.metadata.kani*]` table or
   key — including `.kani.flags` and `.kani.unstable` — unless explicitly
   allowlisted by the runner, and toolchain overrides), require out-of-band
   fresh-build attestation (`buildStateFresh = true`: runner-owned initially
   empty target directory ignoring any pre-existing workspace `target/` plus
   runner-owned dependency caches verified against `Cargo.lock`), and bind
   `rec.sources` to the runner-observed source closure (`BEq`-level in general,
   propositional equality under `[LawfulBEq D]`).
2. **Pathway 2 — Trusted-store kernel-receipt lookup:** Upgrading any
   non-allowlisted, non-sampled model check to `target = implementation`
   requires resolving `refinementReceiptDigest` in a trusted kernel-receipt
   store whose entry satisfies trusted-store raw-byte digest attestation
   (`computedRawDigest == receiptDigest`), read-only `anneal-audit` verification
   (`auditVerified = true`), `outcome = pass`, non-degenerate `Refines`
   endpoints, `modelSpecDigest` and `sources` binding (`BEq`-level), an explicit
   non-empty `.properties` `RefinesScope` covering `rec.summary.property`
   (`.allSafetyInvariants` fails closed at this gate until `EvidenceSummary`
   classifies safety vs. liveness properties), and two-axis non-vacuity.
   Pathway 2 does not consult `RunnerProvenance`: this gate authenticates the
   trusted-store kernel refinement receipt binding, while treating the upstream
   model-check record's claims (verdict, coverage, `nonVacuity`,
   `exploredStates`, tool identity) as unauthenticated inputs that callers must
   authenticate upstream (`rec.summary.trustedComponents` is self-declared
   metadata recording the declared trust boundary, with `noKernelImpersonation`
   preventing external records from claiming `leanKernelId`).

Every theorem below uses baseline axioms only (`zero sorry`,
`zero ._unsafe_rec`, `zero Classical.choice`).
-/

namespace Anneal.Interop

/-! ## String & List Equality Primitives (Zero `Classical.choice`) -/

/-- Exact Boolean equality on `String` derived from `strStrictOrder`. -/
@[expose] def strEq (a b : String) : Bool :=
  match strCmp a b with
  | .eq => true
  | _ => false

theorem strEq_true_iff (a b : String) : strEq a b = true ↔ a = b := by
  dsimp only [strEq, strCmp]
  cases h : strStrictOrder.cmp a b with
  | lt =>
    constructor
    · intro hf; cases hf
    · intro heq; rw [heq, strStrictOrder.cmp_refl] at h; cases h
  | eq =>
    constructor
    · intro _; exact (strStrictOrder.eq_iff a b).1 h
    · intro _; rfl
  | gt =>
    constructor
    · intro hf; cases hf
    · intro heq; rw [heq, strStrictOrder.cmp_refl] at h; cases h

/-- Exact Boolean equality on `List String` via `List.foldr` (computable, zero
`._unsafe_rec`). -/
@[expose] def listStrEq (xs : List String) : List String → Bool :=
  xs.foldr
    (fun x ih ys =>
      match ys with
      | [] => false
      | y :: ys' => strEq x y && ih ys')
    (fun ys =>
      match ys with
      | [] => true
      | _ :: _ => false)

theorem listStrEq_true_iff :
    ∀ (xs ys : List String), listStrEq xs ys = true ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ :: _, [] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | x :: xs, y :: ys => by
    change (strEq x y && listStrEq xs ys) = true ↔ x :: xs = y :: ys
    have ih := listStrEq_true_iff xs ys
    cases hx : strEq x y with
    | false =>
      constructor
      · intro hf; cases hf
      · intro heq
        injection heq with hxy _
        have htr := (strEq_true_iff x y).2 hxy
        rw [htr] at hx; cases hx
    | true =>
      have hxy := (strEq_true_iff x y).1 hx
      rw [Bool.true_and]
      constructor
      · intro hrest
        rw [hxy, ih.1 hrest]
      · intro heq
        injection heq with _ htl
        exact ih.2 htl

/-- Exact Boolean equality on `List Nat` (including `List ComponentId`) via
`List.foldr` (computable, zero `._unsafe_rec`). -/
@[expose] def listNatEq (xs : List Nat) : List Nat → Bool :=
  xs.foldr
    (fun x ih ys =>
      match ys with
      | [] => false
      | y :: ys' => (x == y) && ih ys')
    (fun ys =>
      match ys with
      | [] => true
      | _ :: _ => false)

theorem listNatEq_true_iff :
    ∀ (xs ys : List Nat), listNatEq xs ys = true ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ :: _, [] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | x :: xs, y :: ys => by
    change ((x == y) && listNatEq xs ys) = true ↔ x :: xs = y :: ys
    have ih := listNatEq_true_iff xs ys
    cases hx : (x == y) with
    | false =>
      constructor
      · intro hf; cases hf
      · intro heq
        injection heq with hxy _
        rw [hxy, beq_self_eq_true y] at hx; cases hx
    | true =>
      have hxy : x = y := LawfulBEq.eq_of_beq hx
      rw [Bool.true_and]
      constructor
      · intro hrest
        rw [hxy, ih.1 hrest]
      · intro heq
        injection heq with _ htl
        exact ih.2 htl

/-- Structural membership test in `List String` via `List.foldr` (zero
`._unsafe_rec`). -/
@[expose] def listStrContains (xs : List String) (target : String) : Bool :=
  xs.foldr (fun x acc => strEq x target || acc) false

theorem listStrContains_true_iff :
    ∀ (xs : List String) (target : String),
      listStrContains xs target = true ↔ target ∈ xs
  | [], _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | x :: xs, target => by
    change (strEq x target || listStrContains xs target) = true ↔ target ∈ x :: xs
    have ih := listStrContains_true_iff xs target
    cases hx : strEq x target with
    | true =>
      have hEq : x = target := (strEq_true_iff x target).1 hx
      rw [Bool.true_or]
      constructor
      · intro _; rw [hEq]; exact List.Mem.head _
      · intro _; rfl
    | false =>
      rw [Bool.false_or]
      constructor
      · intro hIn; exact List.Mem.tail _ (ih.1 hIn)
      · intro hMem
        cases hMem with
        | head =>
          have htr := (strEq_true_iff x x).2 rfl
          rw [htr] at hx; cases hx
        | tail _ htl => exact ih.2 htl

/-- Exact Boolean equality on `SampledKind`. -/
@[expose] def sampledKindEq : SampledKind → SampledKind → Bool
  | .fuzzOnly, .fuzzOnly => true
  | .runtimeCheck, .runtimeCheck => true
  | .runtimeCheckAndFuzz, .runtimeCheckAndFuzz => true
  | _, _ => false

theorem sampledKindEq_true_iff :
    ∀ (a b : SampledKind), sampledKindEq a b = true ↔ a = b
  | .fuzzOnly, .fuzzOnly => ⟨fun _ => rfl, fun _ => rfl⟩
  | .runtimeCheck, .runtimeCheck => ⟨fun _ => rfl, fun _ => rfl⟩
  | .runtimeCheckAndFuzz, .runtimeCheckAndFuzz => ⟨fun _ => rfl, fun _ => rfl⟩
  | .fuzzOnly, .runtimeCheck => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .fuzzOnly, .runtimeCheckAndFuzz => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .runtimeCheck, .fuzzOnly => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .runtimeCheck, .runtimeCheckAndFuzz => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .runtimeCheckAndFuzz, .fuzzOnly => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .runtimeCheckAndFuzz, .runtimeCheck => ⟨fun h => (by cases h), fun h => (by cases h)⟩

private theorem natBeq_refl : ∀ (n : Nat), (n == n) = true
  | 0 => rfl
  | Nat.succ n => natBeq_refl n

/-- Exact Boolean equality on `BoundMap` via `List.foldr` (zero
`._unsafe_rec`). -/
@[expose] def boundMapEq (xs : BoundMap) : BoundMap → Bool :=
  xs.foldr
    (fun x ih ys =>
      match ys with
      | [] => false
      | y :: ys' => strEq x.1 y.1 && (x.2 == y.2) && ih ys')
    (fun ys =>
      match ys with
      | [] => true
      | _ :: _ => false)

theorem boundMapEq_true_iff :
    ∀ (xs ys : BoundMap), boundMapEq xs ys = true ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ :: _, [] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | (k1, v1) :: xs, (k2, v2) :: ys => by
    change (strEq k1 k2 && (v1 == v2) && boundMapEq xs ys) = true ↔
      (k1, v1) :: xs = (k2, v2) :: ys
    have ih := boundMapEq_true_iff xs ys
    cases hk : strEq k1 k2 with
    | false =>
      constructor
      · intro hf; cases hf
      · intro heq
        injection heq with hp _
        injection hp with hke _
        have htr := (strEq_true_iff k1 k2).2 hke
        rw [htr] at hk; cases hk
    | true =>
      have hke := (strEq_true_iff k1 k2).1 hk
      rw [Bool.true_and]
      cases hv : (v1 == v2) with
      | false =>
        constructor
        · intro hf; cases hf
        · intro heq
          injection heq with hp _
          injection hp with _ hve
          rw [hve] at hv
          have htr : (v2 == v2) = true := natBeq_refl v2
          rw [htr] at hv; cases hv
      | true =>
        have hve : v1 = v2 := LawfulBEq.eq_of_beq hv
        rw [Bool.true_and]
        constructor
        · intro htl; rw [hke, hve, ih.1 htl]
        · intro heq
          injection heq with _ htl
          exact ih.2 htl

/-- Exact Boolean equality on `Coverage`. -/
@[expose] def coverageEq : Coverage → Coverage → Bool
  | .sampled k1 b1, .sampled k2 b2 => sampledKindEq k1 k2 && boundMapEq b1 b2
  | .exhaustiveWithin b1, .exhaustiveWithin b2 => boundMapEq b1 b2
  | .universal, .universal => true
  | _, _ => false

theorem coverageEq_true_iff (c1 c2 : Coverage) :
    coverageEq c1 c2 = true ↔ c1 = c2 := by
  cases c1 with
  | sampled k1 b1 =>
    cases c2 with
    | sampled k2 b2 =>
      dsimp only [coverageEq]
      cases hk : sampledKindEq k1 k2 with
      | false =>
        constructor
        · intro hf; cases hf
        · intro heq
          injection heq with hke _
          have htr := (sampledKindEq_true_iff k1 k2).2 hke
          rw [htr] at hk; cases hk
      | true =>
        have hke := (sampledKindEq_true_iff k1 k2).1 hk
        rw [Bool.true_and]
        constructor
        · intro hb; rw [hke, (boundMapEq_true_iff b1 b2).1 hb]
        · intro heq
          injection heq with _ hbe
          exact (boundMapEq_true_iff b1 b2).2 hbe
    | exhaustiveWithin _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | universal => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | exhaustiveWithin b1 =>
    cases c2 with
    | sampled _ _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | exhaustiveWithin b2 =>
      dsimp only [coverageEq]
      constructor
      · intro hb; rw [(boundMapEq_true_iff b1 b2).1 hb]
      · intro heq
        injection heq with hbe
        exact (boundMapEq_true_iff b1 b2).2 hbe
    | universal => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | universal =>
    cases c2 with
    | sampled _ _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | exhaustiveWithin _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | universal => exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Exact Boolean equality on `Option Nat`. -/
@[expose] def optNatEq : Option Nat → Option Nat → Bool
  | none, none => true
  | some a, some b => a == b
  | _, _ => false

theorem optNatEq_true_iff (a b : Option Nat) :
    optNatEq a b = true ↔ a = b := by
  cases a with
  | none =>
    cases b with
    | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | some _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | some x =>
    cases b with
    | none => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | some y =>
      dsimp only [optNatEq]
      constructor
      · intro h; rw [LawfulBEq.eq_of_beq h]
      · intro heq
        injection heq with hxy
        rw [hxy]
        exact natBeq_refl y

/-- Exact Boolean equality on `NonVacuity`. -/
@[expose] def nonVacuityEq (a b : NonVacuity) : Bool :=
  (a.habitation == b.habitation) && (a.discrimination == b.discrimination)

theorem nonVacuityEq_true_iff (a b : NonVacuity) :
    nonVacuityEq a b = true ↔ a = b := by
  cases a with
  | mk h1 d1 =>
    cases b with
    | mk h2 d2 =>
      cases h1 <;> cases d1 <;> cases h2 <;> cases d2 <;>
        first
        | exact ⟨fun _ => rfl, fun _ => rfl⟩
        | exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- Exact Boolean equality on `List (String × String)` via `List.foldr` (zero
`._unsafe_rec`). -/
@[expose] def pairStrListEq (xs : List (String × String)) :
    List (String × String) → Bool :=
  xs.foldr
    (fun x ih ys =>
      match ys with
      | [] => false
      | y :: ys' => strEq x.1 y.1 && strEq x.2 y.2 && ih ys')
    (fun ys =>
      match ys with
      | [] => true
      | _ :: _ => false)

theorem pairStrListEq_true_iff :
    ∀ (xs ys : List (String × String)), pairStrListEq xs ys = true ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ :: _, [] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | (a1, b1) :: xs, (a2, b2) :: ys => by
    change (strEq a1 a2 && strEq b1 b2 && pairStrListEq xs ys) = true ↔
      (a1, b1) :: xs = (a2, b2) :: ys
    have ih := pairStrListEq_true_iff xs ys
    cases ha : strEq a1 a2 with
    | false =>
      constructor
      · intro hf; cases hf
      · intro heq
        injection heq with hp _
        injection hp with hae _
        have htr := (strEq_true_iff a1 a2).2 hae
        rw [htr] at ha; cases ha
    | true =>
      have hae := (strEq_true_iff a1 a2).1 ha
      rw [Bool.true_and]
      cases hb : strEq b1 b2 with
      | false =>
        constructor
        · intro hf; cases hf
        · intro heq
          injection heq with hp _
          injection hp with _ hbe
          have htr := (strEq_true_iff b1 b2).2 hbe
          rw [htr] at hb; cases hb
      | true =>
        have hbe := (strEq_true_iff b1 b2).1 hb
        rw [Bool.true_and]
        constructor
        · intro htl; rw [hae, hbe, ih.1 htl]
        · intro heq
          injection heq with _ htl
          exact ih.2 htl

/-! ## Adapter Allowlist and Command-Prefix Rules -/

/-- Unversioned `(toolName, adapterBase)` identity of an external adapter. -/
structure AdapterId where
  toolName : String
  adapterBase : String

@[expose] def AdapterId.beq (a b : AdapterId) : Bool :=
  strEq a.toolName b.toolName && strEq a.adapterBase b.adapterBase

theorem AdapterId.beq_true_iff (a b : AdapterId) :
    AdapterId.beq a b = true ↔ a = b := by
  cases a with
  | mk t1 b1 =>
    cases b with
    | mk t2 b2 =>
      dsimp only [AdapterId.beq]
      cases ht : strEq t1 t2 with
      | false =>
        constructor
        · intro hf; cases hf
        · intro heq
          injection heq with hte _
          have htr := (strEq_true_iff t1 t2).2 hte
          rw [htr] at ht; cases ht
      | true =>
        have hte := (strEq_true_iff t1 t2).1 ht
        rw [Bool.true_and]
        constructor
        · intro hb
          have hbe := (strEq_true_iff b1 b2).1 hb
          rw [hte, hbe]
        · intro heq
          injection heq with _ hbe
          exact (strEq_true_iff b1 b2).2 hbe

/-- Positive, default-deny allowlist of implementation-executing adapters
(formal specification intended for planned downstream runner enforcement). -/
@[expose] def implCapableAdapters : List AdapterId :=
  [ { toolName := "stateright", adapterBase := "anneal-evidence-stateright" }
  , { toolName := "stateright", adapterBase := "anneal-xfv-stateright" }
  , { toolName := "kani", adapterBase := "anneal-evidence-kani" }
  , { toolName := "kani", adapterBase := "anneal-xfv-kani" }
  , { toolName := "proptest", adapterBase := "anneal-evidence-proptest" }
  , { toolName := "proptest", adapterBase := "anneal-xfv-proptest" }
  , { toolName := "runtime_checks", adapterBase := "anneal-evidence-runtime-checks" }
  , { toolName := "runtime_checks", adapterBase := "anneal-xfv-runtime-checks" }
  ]

/-- True iff `a` matches an exact entry in `implCapableAdapters`. -/
@[expose] def isImplCapableAdapter (a : AdapterId) : Bool :=
  implCapableAdapters.any (fun entry => AdapterId.beq entry a)

/-- Structural prefix test over UTF-8 byte lists via `List.foldr` (computable,
zero `._unsafe_rec`). -/
@[expose] def bytesHasPrefix (ps : List UInt8) : List UInt8 → Bool :=
  ps.foldr
    (fun p ih bs =>
      match bs with
      | [] => false
      | b :: bs' => (p == b) && ih bs')
    (fun _ => true)

/-- True iff `s` begins with UTF-8 prefix `pfx`. -/
@[expose] def strStartsWith (s pfx : String) : Bool :=
  bytesHasPrefix pfx.toByteArray.data.toList s.toByteArray.data.toList

/-- True iff ASCII byte `b` is a shell metacharacter (incl. `[`/`]`) or
non-printable byte (formal character filter intended for planned downstream
runner command validation). -/
@[expose] def isForbiddenCommandByte (b : UInt8) : Bool :=
  let n := b.toNat
  Nat.blt n 33 || Nat.blt 126 n ||
  (n == 59) || (n == 38) || (n == 124) || (n == 96) || (n == 36) ||
  (n == 60) || (n == 62) || (n == 40) || (n == 41) || (n == 91) ||
  (n == 93) || (n == 123) || (n == 125) || (n == 92) || (n == 39) ||
  (n == 34) || (n == 33) || (n == 35) || (n == 42) || (n == 63) || (n == 126)

/-- True iff `bs` contains any forbidden shell metacharacter or control byte. -/
@[expose] def hasForbiddenCommandByte (bs : List UInt8) : Bool :=
  bs.foldr (fun b acc => isForbiddenCommandByte b || acc) false

/-- Allowlisted Kani `-Z` verification flags permitted by the provenance guard
(`valid-value-checks`, `uninit-checks`). Both `unstable-options` (which unlocks
unenumerated unstable Kani CLI flags) and `function-contracts` (until dependent
`proof_for_contract` harness closure attestation is modeled alongside
`--harness` filtering) fail closed. -/
@[expose] def isAllowedKaniZFlag (zVal : String) : Bool :=
  strEq zVal "valid-value-checks" ||
  strEq zVal "uninit-checks"

/-- Non-verifying, sampled-playback, setup, or unsound-default `cargo kani`
positional subcommands (`list`, `help`, `playback`, `autoharness`,
`verify-std`, `setup`, `assess`). -/
@[expose] def isForbiddenKaniSubcommand (tok : String) : Bool :=
  strEq tok "list" ||
  strEq tok "help" ||
  strEq tok "playback" ||
  strEq tok "autoharness" ||
  strEq tok "verify-std" ||
  strEq tok "setup" ||
  strEq tok "assess"

/-- True iff `tok` is a bundled single-dash short flag containing `'Z'`, `'h'`,
`'V'`, `'r'`, `'P'`, or `'F'` (ASCII 90, 104, 86, 114, 80, 70). -/
@[expose] def isBundledForbiddenShortFlag (tok : String) : Bool :=
  match tok.toByteArray.data.toList with
  | 45 :: b :: rest =>
    if b == 45 then false
    else (b :: rest).foldr
      (fun x acc =>
        (x.toNat == 90 || x.toNat == 104 || x.toNat == 86 ||
         x.toNat == 114 || x.toNat == 80 || x.toNat == 70) || acc)
      false
  | _ => false

/-- True iff `tok` is always forbidden regardless of adapter (empty, shell
metacharacters, Cargo/nextest config/binary/remap overrides, non-executing, or
Kani soundness-check-disabling flags). -/
@[expose] def isAlwaysForbiddenCommandToken (tok : String) : Bool :=
  let bs := tok.toByteArray.data.toList
  bs.isEmpty ||
  hasForbiddenCommandByte bs ||
  strEq tok "--config" ||
  strStartsWith tok "--config=" ||
  strEq tok "--config-file" ||
  strStartsWith tok "--config-file=" ||
  strEq tok "--user-config-file" ||
  strStartsWith tok "--user-config-file=" ||
  strEq tok "--tool-config-file" ||
  strStartsWith tok "--tool-config-file=" ||
  strEq tok "--archive-file" ||
  strStartsWith tok "--archive-file=" ||
  strEq tok "--binaries-metadata" ||
  strStartsWith tok "--binaries-metadata=" ||
  strEq tok "--cargo-metadata" ||
  strStartsWith tok "--cargo-metadata=" ||
  strEq tok "--workspace-remap" ||
  strStartsWith tok "--workspace-remap=" ||
  strEq tok "--target" ||
  strStartsWith tok "--target=" ||
  strEq tok "--target-dir" ||
  strStartsWith tok "--target-dir=" ||
  strEq tok "--target-dir-remap" ||
  strStartsWith tok "--target-dir-remap=" ||
  strEq tok "--features" ||
  strStartsWith tok "--features=" ||
  strEq tok "-F" ||
  strStartsWith tok "-F=" ||
  strEq tok "--all-features" ||
  strEq tok "--no-default-features" ||
  strEq tok "--all-targets" ||
  strEq tok "--no-tests" ||
  strStartsWith tok "--no-tests=" ||
  strEq tok "--run-ignored" ||
  strStartsWith tok "--run-ignored=" ||
  strEq tok "--ignored" ||
  strEq tok "--exclude-should-panic" ||
  strEq tok "--doc" ||
  strEq tok "--bench" ||
  strStartsWith tok "--bench=" ||
  strEq tok "--benches" ||
  strEq tok "--partition" ||
  strStartsWith tok "--partition=" ||
  strEq tok "--release" ||
  strEq tok "-r" ||
  strEq tok "--profile" ||
  strStartsWith tok "--profile=" ||
  strEq tok "--cargo-profile" ||
  strStartsWith tok "--cargo-profile=" ||
  strEq tok "-P" ||
  strStartsWith tok "-P=" ||
  strEq tok "--retries" ||
  strStartsWith tok "--retries=" ||
  strEq tok "--debugger" ||
  strStartsWith tok "--debugger=" ||
  strEq tok "--tracer" ||
  strStartsWith tok "--tracer=" ||
  strEq tok "--no-run" ||
  strEq tok "--list" ||
  strEq tok "--skip" ||
  strStartsWith tok "--skip=" ||
  strEq tok "--help" ||
  strEq tok "-h" ||
  strEq tok "--version" ||
  strEq tok "-V" ||
  strEq tok "--only-codegen" ||
  strEq tok "--no-codegen" ||
  strStartsWith tok "--no-codegen=" ||
  strEq tok "--dry-run" ||
  strEq tok "--cbmc-args" ||
  strStartsWith tok "--cbmc-args=" ||
  strEq tok "--solver" ||
  strStartsWith tok "--solver=" ||
  strEq tok "--enable-unstable" ||
  strEq tok "--unstable" ||
  strStartsWith tok "--unstable=" ||
  strEq tok "--ignore-global-asm" ||
  strEq tok "--prove-safety-only" ||
  strEq tok "--no-overflow-checks" ||
  strEq tok "--no-assertion-reach-checks" ||
  strEq tok "--no-default-checks" ||
  strEq tok "--no-memory-safety-checks" ||
  strEq tok "--no-unwinding-checks" ||
  strEq tok "--no-undefined-function-checks" ||
  strEq tok "--no-assert-contracts"

/-- True iff `bs` contains adjacent `..` bytes (ASCII 46, 46). -/
@[expose] def bytesHasDotDot (bs : List UInt8) : Bool :=
  (bs.foldr
    (fun b ih prevDot =>
      let isDot := b.toNat == 46
      (isDot && prevDot) || ih isDot)
    (fun _ => false))
    false

/-- True iff `bs` is a safe relative manifest path: non-empty, not starting with
`/` (47) or `-` (45), not carrying a Windows drive separator `:` (58) at byte 1,
no `..`, and no forbidden command bytes. -/
@[expose] def isSafeRelativeManifestBytes (bs : List UInt8) : Bool :=
  match bs with
  | [] => false
  | b0 :: rest =>
    let leadBad := b0.toNat == 47 || b0.toNat == 45
    let driveBad :=
      match rest with
      | b1 :: _ => b1.toNat == 58
      | [] => false
    (!leadBad) && (!driveBad) && (!bytesHasDotDot bs) &&
    (!hasForbiddenCommandByte bs)

/-- True iff `p` is a safe relative manifest path. -/
@[expose] def isSafeRelativeManifestPath (p : String) : Bool :=
  isSafeRelativeManifestBytes p.toByteArray.data.toList

/-- Allowlisted value-taking `cargo kani` flags whose immediately following
argument may be a non-dash value. Every other non-dash token after
`"cargo" :: "kani"` fails closed as an unlisted positional subcommand. -/
@[expose] def isAllowedKaniValueFlag (tok : String) : Bool :=
  strEq tok "--harness" ||
  strEq tok "--default-unwind" ||
  strEq tok "-p" ||
  strEq tok "--package" ||
  strEq tok "--jobs" ||
  strEq tok "-j" ||
  strEq tok "--output-format"

/-- Token-stream validator via `List.foldr` (zero `._unsafe_rec`): enforces
`isAlwaysForbiddenCommandToken` (including `--target` / `--target=<t>`,
`--target-dir` / `--target-dir=<d>`, `--features` / `-F` / `--all-features` /
`--no-default-features`, `--all-targets`, `--no-codegen`, `--solver` /
`--solver=<val>`, `--release` / `-r`, `--profile` / `--profile=<p>`,
`--cargo-profile` / `--cargo-profile=<p>`, `-P` / `-P=<p>`, `--retries` /
`--retries=<n>`, `--debugger` / `--debugger=<cmd>`, `--tracer` /
`--tracer=<cmd>`, and Kani's `--unstable` / `--unstable=<feature>` long alias
for `-Z`), fails closed by default on any non-dash positional token anywhere
after `"cargo" :: "kani"` unless it immediately follows an allowlisted
value-taking Kani flag (`isAllowedKaniValueFlag`, `--manifest-path`, or `-Z`),
rejects `-Z` for non-Kani adapters while allowlisting only `isAllowedKaniZFlag`
for Kani, rejects bundled short flags containing `Z`/`h`/`V`/`r`/`P`/`F`, and
rejects absolute, drive-letter, leading-dash, or `..` `--manifest-path` args. -/
@[expose] def commandTokensValid (isKani : Bool) (tokens : List String) : Bool :=
  let body :=
    if isKani then
      match tokens with
      | "cargo" :: "kani" :: rest => rest
      | _ => tokens
    else
      tokens
  let check :=
    body.foldr
      (fun tok ih expectZ expectManifest expectVal =>
        if expectZ then
          isAllowedKaniZFlag tok && ih false false false
        else if expectManifest then
          isSafeRelativeManifestPath tok && ih false false false
        else if expectVal then
          (!isAlwaysForbiddenCommandToken tok) && (!strStartsWith tok "-") &&
          ih false false false
        else if isAlwaysForbiddenCommandToken tok then
          false
        else if isKani && isForbiddenKaniSubcommand tok then
          false
        else if strEq tok "--manifest-path" then
          ih false true false
        else if strStartsWith tok "--manifest-path=" then
          isSafeRelativeManifestBytes (tok.toByteArray.data.toList.drop 16) &&
          ih false false false
        else if strEq tok "-Z" then
          if isKani then ih true false false else false
        else if strStartsWith tok "-Z" then
          if isKani then
            (strEq tok "-Zvalid-value-checks" ||
             strEq tok "-Zuninit-checks") && ih false false false
          else
            false
        else if isBundledForbiddenShortFlag tok then
          false
        else if isKani && isAllowedKaniValueFlag tok then
          ih false false true
        else if isKani && (!strStartsWith tok "-") then
          false
        else
          ih false false false)
      (fun expectZ expectManifest expectVal =>
        (!expectZ) && (!expectManifest) && (!expectVal))
  check false false false

/-- Exact allowlisted argv prefix check for implementation-capable adapters
(formal driver-prefix rule intended for planned downstream runner validation).
For `kani`, checks that any token immediately following `"cargo" :: "kani"`
begins with `"-"` (and `commandTokensValid` further rejects every non-dash
positional token anywhere after `"cargo" :: "kani"` unless it immediately
follows an allowlisted value-taking Kani flag). -/
@[expose] def hasAllowlistedDriverPrefix (a : AdapterId) (cmd : List String) : Bool :=
  if strEq a.toolName "kani" then
    match cmd with
    | "cargo" :: "kani" :: [] => true
    | "cargo" :: "kani" :: sub :: _ => strStartsWith sub "-"
    | _ => false
  else if strEq a.toolName "stateright" ||
          strEq a.toolName "proptest" ||
          strEq a.toolName "runtime_checks" then
    match cmd with
    | "cargo" :: "test" :: _ => true
    | "cargo" :: "nextest" :: "run" :: _ => true
    | _ => false
  else
    false

/-- Full command check for an allowlisted adapter: `a` must be in
`implCapableAdapters`, match an allowlisted driver prefix, and contain zero
forbidden runner-override, non-executing, or check-disabling tokens. -/
@[expose] def allowedCommandPrefix (a : AdapterId) (cmd : List String) : Bool :=
  isImplCapableAdapter a &&
  hasAllowlistedDriverPrefix a cmd &&
  commandTokensValid (strEq a.toolName "kani") cmd

/-! ## State Projection, Runner Provenance, Policy, and Receipt Store -/

/-- State-bridge projection mode modeled for external implementation adapters
(formal contract intended for planned downstream runner enforcement). -/
inductive StateProjectionMode where
  | none
  | shadowWrapper
  | modelViewTrait
  | inCrateView

/-- Exact Boolean equality on `StateProjectionMode`. -/
@[expose] def stateProjectionEq : StateProjectionMode → StateProjectionMode → Bool
  | .none, .none => true
  | .shadowWrapper, .shadowWrapper => true
  | .modelViewTrait, .modelViewTrait => true
  | .inCrateView, .inCrateView => true
  | _, _ => false

theorem stateProjectionEq_true_iff :
    ∀ (a b : StateProjectionMode), stateProjectionEq a b = true ↔ a = b
  | .none, .none => ⟨fun _ => rfl, fun _ => rfl⟩
  | .shadowWrapper, .shadowWrapper => ⟨fun _ => rfl, fun _ => rfl⟩
  | .modelViewTrait, .modelViewTrait => ⟨fun _ => rfl, fun _ => rfl⟩
  | .inCrateView, .inCrateView => ⟨fun _ => rfl, fun _ => rfl⟩
  | .none, .shadowWrapper => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .none, .modelViewTrait => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .none, .inCrateView => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .shadowWrapper, .none => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .shadowWrapper, .modelViewTrait => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .shadowWrapper, .inCrateView => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .modelViewTrait, .none => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .modelViewTrait, .shadowWrapper => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .modelViewTrait, .inCrateView => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .inCrateView, .none => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .inCrateView, .shadowWrapper => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .inCrateView, .modelViewTrait => ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- Out-of-band replay status reported by a trusted runner. -/
inductive ReplayOutcome where
  | reproduced
  | unsupported

/-- Verdict outcome carried by a stored kernel refinement receipt. -/
inductive ReceiptOutcome where
  | pass
  | incomplete
  | violated

/-- Out-of-band execution attestation emitted by a trusted runner on Pathway 1.
`envSanitized = true` models the default-deny trusted-runner boundary
attestation that every environment variable was cleared except an explicit
minimal allowlist with a pinned `PATH` and toolchain (excluding `RUSTC_WRAPPER`,
`RUSTC_WORKSPACE_WRAPPER`, `RUSTC`, `RUSTDOC`, `RUSTFLAGS`, `RUSTUP_TOOLCHAIN`,
`CARGO_*`, `KANI_*`, `PROPTEST_*`, `NEXTEST_*`, and forbidding unverified
`.cargo/config*`, `.config/nextest.toml`, any
`[package|workspace.metadata.kani*]` table or key — including `.kani.flags` and
`.kani.unstable` — unless explicitly allowlisted by the runner, and
toolchain-file overrides); `buildStateFresh = true` attests that compilation
used a runner-owned, initially empty target directory (excluding or ignoring
any pre-existing workspace `target/`) and runner-owned dependency caches whose
extracted sources were verified against `Cargo.lock`;
`implSpecDigest` records the runner-computed implementation specification digest
bound to `expectedImplSpec` (defeating cross-spec relabeling of genuine passing
runs); `executedCmd` records the runner-observed argv bound propositionally to
`rec.reproduceCmd`; `executedProperties` records the runner-observed list of
executed & passing property/harness IDs (which must contain
`rec.summary.property`, defeating zero-match filters and unrelated subset
selections such as `--harness trivial --exact`); `coverage`,
`trustedComponents`, `exploredStates`, `stateProjection`, `nonVacuity`, and
`clausesUnchecked` bind the runner-observed coverage, trusted-component set,
state-exploration count, state-bridge projection mode, two-axis non-vacuity,
and unchecked-clause list propositionally to the record; and `sources` binds
the runner-observed source closure (including manifests, config, and toolchain
files) to `rec.sources`. -/
structure RunnerRunAttestation (D : Type) where
  implSpecDigest : D
  executedCmd : List String
  executedProperties : List String
  coverage : Coverage
  trustedComponents : List ComponentId
  exploredStates : Option Nat
  stateProjection : StateProjectionMode
  nonVacuity : NonVacuity
  clausesUnchecked : List (String × String)
  sources : List (String × D)
  envSanitized : Bool
  buildStateFresh : Bool

/-- Non-self-declared provenance supplied out-of-band by a trusted runner on
Pathway 1. -/
inductive RunnerProvenance (D : Type) where
  | none
  | adapterDigest (binaryDigest : D) (run : RunnerRunAttestation D)
  | verifiedReplay (attestedAdapter : AdapterId) (run : RunnerRunAttestation D)
      (status : ReplayOutcome)

/-- Trusted policy mapping registered adapter binary/script digests to their
exact allowlisted `AdapterId`. -/
structure ProvenancePolicy (D : Type) where
  trustedAdapterDigests : List (D × AdapterId)

/-- True iff `d` appears in `xs` under `BEq` (via `List.foldr`, zero
`._unsafe_rec`). -/
@[expose] def digestMem {D : Type} [BEq D] (xs : List D) (d : D) : Bool :=
  xs.foldr (fun x acc => (x == d) || acc) false

/-- Structural helper collecting seen digest keys alongside their pairwise
distinctness under `BEq` (via `List.foldr`, zero `._unsafe_rec`). -/
@[expose] def digestsDistinctAux {D : Type} [BEq D]
    (xs : List (D × AdapterId)) : List D × Bool :=
  xs.foldr
    (fun p acc => (p.1 :: acc.1, (!digestMem acc.1 p.1) && acc.2))
    ([], true)

/-- True iff all digest keys in `xs` are pairwise distinct under `BEq`. -/
@[expose] def digestsDistinct {D : Type} [BEq D]
    (xs : List (D × AdapterId)) : Bool :=
  (digestsDistinctAux xs).2

/-- True iff every registered digest in `pol` maps exclusively to an entry in
`implCapableAdapters` and all registered binary digests are pairwise distinct
under `BEq` (preventing list-order shadowing between adapters). -/
@[expose] def policyWellFormed {D : Type} [BEq D]
    (pol : ProvenancePolicy D) : Bool :=
  pol.trustedAdapterDigests.all (fun p => isImplCapableAdapter p.2) &&
  digestsDistinct pol.trustedAdapterDigests

/-- Structural list lookup for `lookupAdapterDigest` via `List.foldr` (zero
`._unsafe_rec`). -/
@[expose] def lookupAdapterDigestList {D : Type} [BEq D]
    (xs : List (D × AdapterId)) (binaryDigest : D) : Option AdapterId :=
  xs.foldr
    (fun p acc =>
      match p.1 == binaryDigest with
      | true => some p.2
      | false => acc)
    none

/-- Looks up `binaryDigest` in `pol.trustedAdapterDigests`. -/
@[expose] def lookupAdapterDigest {D : Type} [BEq D]
    (pol : ProvenancePolicy D) (binaryDigest : D) : Option AdapterId :=
  lookupAdapterDigestList pol.trustedAdapterDigests binaryDigest

/-- Exact equality on canonical `(path, sha256)` source closures via
`List.foldr` (computable, zero `._unsafe_rec`). -/
@[expose] def sourceMapEq {D : Type} [BEq D]
    (xs : List (String × D)) : List (String × D) → Bool :=
  xs.foldr
    (fun x ih ys =>
      match ys with
      | [] => false
      | y :: ys' => strEq x.1 y.1 && (x.2 == y.2) && ih ys')
    (fun ys =>
      match ys with
      | [] => true
      | _ :: _ => false)

/-- Extracts the runner-attested `AdapterId` from out-of-band
`RunnerProvenance` under `pol`, returning `none` when `prov = .none` or
`binaryDigest` is not registered in `pol`. -/
@[expose] def runnerAttestedAdapter {D : Type} [BEq D]
    (pol : ProvenancePolicy D) : RunnerProvenance D → Option AdapterId
  | .none => none
  | .adapterDigest binaryDigest _ => lookupAdapterDigest pol binaryDigest
  | .verifiedReplay attestedAid _ _ => some attestedAid

/-- Extracts the `RunnerRunAttestation` from `RunnerProvenance`. -/
@[expose] def runnerRunAttestation {D : Type} :
    RunnerProvenance D → Option (RunnerRunAttestation D)
  | .none => none
  | .adapterDigest _ run => some run
  | .verifiedReplay _ run _ => some run

/-- Checks that `run` matches all Pathway 1 runner-attested observations for a
record: sanitized environment, fresh build state (runner-owned empty target
directory and `Cargo.lock`-verified dependency caches), runner-computed
implementation specification digest (`expectedImplSpec`), source closure,
executed property membership, coverage, trusted-component set, explored-state
count, state-bridge projection, two-axis non-vacuity, unchecked clauses, and
exact allowlisted argv. -/
@[expose] def runAttestationMatches {D : Type} [BEq D]
    (aid : AdapterId) (expectedImplSpec : D) (recProp : String)
    (recCov : Coverage) (recTrust : List ComponentId) (recStates : Option Nat)
    (recProj : StateProjectionMode) (recNonVac : NonVacuity)
    (recClauses : List (String × String)) (recCmd : List String)
    (recSources : List (String × D)) (run : RunnerRunAttestation D) : Bool :=
  run.envSanitized &&
  run.buildStateFresh &&
  (run.implSpecDigest == expectedImplSpec) &&
  sourceMapEq run.sources recSources &&
  listStrContains run.executedProperties recProp &&
  coverageEq run.coverage recCov &&
  listNatEq run.trustedComponents recTrust &&
  optNatEq run.exploredStates recStates &&
  stateProjectionEq run.stateProjection recProj &&
  nonVacuityEq run.nonVacuity recNonVac &&
  pairStrListEq run.clausesUnchecked recClauses &&
  listStrEq run.executedCmd recCmd &&
  allowedCommandPrefix aid run.executedCmd

/-- Verifies Pathway 1 non-self-declared runner provenance for an allowlisted
adapter `aid` (fails closed standalone on unlisted `aid`, adapter mismatch,
unsanitized environment, non-fresh build state, implementation-spec digest
mismatch, source-closure mismatch, missing/zero executed `recProp`,
coverage/trusted-component/explored-state/projection/non-vacuity/
unchecked-clause mismatch, or mismatched/disallowed runner-observed argv). -/
@[expose] def verifyAdapterProvenance {D : Type} [BEq D]
    (pol : ProvenancePolicy D) (aid : AdapterId) (expectedImplSpec : D)
    (recProp : String) (recCov : Coverage) (recTrust : List ComponentId)
    (recStates : Option Nat) (recProj : StateProjectionMode)
    (recNonVac : NonVacuity) (recClauses : List (String × String))
    (recCmd : List String) (recSources : List (String × D)) :
    RunnerProvenance D → Bool
  | .none => false
  | .adapterDigest binaryDigest run =>
    isImplCapableAdapter aid &&
    policyWellFormed pol &&
    runAttestationMatches aid expectedImplSpec recProp recCov recTrust
      recStates recProj recNonVac recClauses recCmd recSources run &&
    match lookupAdapterDigest pol binaryDigest with
    | some regAid => AdapterId.beq regAid aid
    | none => false
  | .verifiedReplay attestedAid run status =>
    isImplCapableAdapter attestedAid &&
    AdapterId.beq attestedAid aid &&
    match status with
    | .reproduced =>
      runAttestationMatches attestedAid expectedImplSpec recProp recCov
        recTrust recStates recProj recNonVac recClauses recCmd recSources run
    | .unsupported => false

/-- Trusted-store entry for a kernel-checked Lean `Refines` receipt. -/
structure KernelReceiptEntry (D : Type) where
  receiptDigest : D
  computedRawDigest : D
  auditVerified : Bool
  outcome : ReceiptOutcome
  implSpecDigest : D
  modelSpecDigest : D
  sources : List (String × D)
  scope : RefinesScope D
  nonVacuity : NonVacuity
  clausesUnchecked : List (String × String)

/-- Structural validity of a `RefinesScope` on a kernel-only `Refines`
receipt. Because `EvidenceSummary` does not yet classify `property` as safety
vs. liveness, `.allSafetyInvariants _` fails closed at this gate; only explicit
non-empty `.properties ps` allowlists are admitted. -/
@[expose] def kernelReceiptScopeValid {D : Type}
    (scope : RefinesScope D) : Bool :=
  match scope with
  | .properties ps => !ps.isEmpty
  | .allSafetyInvariants _ => false

/-- Trusted-store digest attestation and semantic integrity check for a stored
kernel receipt. -/
@[expose] def receiptEntryValid {D : Type} [BEq D]
    (entry : KernelReceiptEntry D) (reqDisc : Bool) : Bool :=
  let outcomeOk :=
    match entry.outcome with
    | .pass => true
    | .incomplete => false
    | .violated => false
  (entry.computedRawDigest == entry.receiptDigest) &&
  entry.auditVerified &&
  outcomeOk &&
  !(entry.implSpecDigest == entry.modelSpecDigest) &&
  (!entry.sources.isEmpty) &&
  kernelReceiptScopeValid entry.scope &&
  entry.nonVacuity.habitation &&
  (!reqDisc || entry.nonVacuity.discrimination)

/-- Looks up a kernel receipt entry by exact `receiptDigest` via `List.foldr`
(zero `._unsafe_rec`). -/
@[expose] def lookupReceipt {D : Type} [BEq D]
    (xs : List (KernelReceiptEntry D)) (d : D) : Option (KernelReceiptEntry D) :=
  xs.foldr
    (fun e acc =>
      match e.receiptDigest == d with
      | true => some e
      | false => acc)
    none

/-- External evidence record paired with adapter identity, state projection,
source closure, `reproduceCmd`, and optional `refinementReceiptDigest`. -/
structure ProvenanceRecord (D : Type) where
  summary : EvidenceSummary D
  adapter : AdapterId
  stateProjection : StateProjectionMode
  exploredStates : Option Nat
  sources : List (String × D)
  reproduceCmd : List String
  refinementReceiptDigest : Option D

/-- True iff `toolName` is a sampled-only tool (`proptest` or `runtime_checks`)
that may never claim `.universal` or `.exhaustiveWithin` coverage. -/
@[expose] def isSampledOnlyTool (toolName : String) : Bool :=
  strEq toolName "proptest" || strEq toolName "runtime_checks"

/-- Tool-level sampled-only coverage ceiling: `proptest` and `runtime_checks`
must carry `.sampled` coverage across both targets and pathways. -/
@[expose] def sampledOnlyCeilingOk {D : Type} (rec : ProvenanceRecord D) : Bool :=
  (!isSampledOnlyTool rec.adapter.toolName) || (!rec.summary.coverage.isNonSampled)

/-- Tool-level finite-state coverage ceiling: `stateright` performs bounded
finite-state exploration and may never claim `.universal` coverage across
either target or pathway. -/
@[expose] def staterightCeilingOk {D : Type} (rec : ProvenanceRecord D) : Bool :=
  if strEq rec.adapter.toolName "stateright" then
    match rec.summary.coverage with
    | .universal => false
    | _ => true
  else
    true

/-- Adapter-specific direct-execution requirements (Pathway 1), including the
sampled-only and finite-state `stateright` coverage ceilings. -/
@[expose] def adapterRequirementsMet {D : Type} (rec : ProvenanceRecord D) : Bool :=
  let projOk :=
    match rec.stateProjection with
    | .shadowWrapper => false
    | .modelViewTrait => false
    | .none => !(strEq rec.adapter.toolName "stateright")
    | .inCrateView => true
  let statesOk :=
    if strEq rec.adapter.toolName "stateright" then
      match rec.exploredStates with
      | some (Nat.succ _) => true
      | _ => false
    else
      match rec.exploredStates with
      | some 0 => false
      | _ => true
  sampledOnlyCeilingOk rec && staterightCeilingOk rec && projOk && statesOk

/-- Shared state-projection and `exploredStates` sanity rules that hold across
both pathways whenever `target = implementation`. -/
@[expose] def implProjectionSanity {D : Type} (rec : ProvenanceRecord D) : Bool :=
  let projOk :=
    match rec.stateProjection with
    | .shadowWrapper => false
    | .modelViewTrait => false
    | .none => true
    | .inCrateView => true
  let statesOk :=
    match rec.exploredStates with
    | some 0 => false
    | _ => true
  projOk && statesOk

/-- True iff every `(clause, reason)` pair in `xs` appears in `ys`. -/
@[expose] def clausesDisclosed (xs ys : List (String × String)) : Bool :=
  xs.all (fun p => ys.any (fun q => strEq p.1 q.1 && strEq p.2 q.2))

/-- Pathway 2 trusted-store receipt lookup and binding check (`BEq`-level on
`entry.implSpecDigest == expectedImplSpec`,
`entry.modelSpecDigest == rec.summary.specDigest`, and
`sourceMapEq entry.sources rec.sources`, plus explicit `.properties` scope
coverage). Pathway 2 does not consult `RunnerProvenance`; it authenticates only
the trusted-store refinement receipt binding and treats upstream model-check
claims as unauthenticated inputs that callers must authenticate upstream. -/
@[expose] def verifyKernelRefinementBinding {D : Type} [BEq D]
    (rec : ProvenanceRecord D) (reqDigest expectedImplSpec : D)
    (store : List (KernelReceiptEntry D)) (reqDisc : Bool) : Bool :=
  rec.summary.coverage.isNonSampled &&
  rec.summary.nonVacuity.habitation &&
  (!reqDisc || rec.summary.nonVacuity.discrimination) &&
  match lookupReceipt store reqDigest with
  | none => false
  | some entry =>
    receiptEntryValid entry reqDisc &&
    (entry.implSpecDigest == expectedImplSpec) &&
    (entry.modelSpecDigest == rec.summary.specDigest) &&
    sourceMapEq entry.sources rec.sources &&
    entry.scope.covers rec.summary.property &&
    match rec.summary.target with
    | .modelOnly => true
    | .implementation =>
      clausesDisclosed entry.clausesUnchecked rec.summary.clausesUnchecked

/-- Trust status of the upstream model-check record on `.modelOnly` and
Pathway 2 (`.kernelRefinementReceipt`). Its sole constructor records
explicitly in the return type that `admitProvenanceClaim` does not authenticate
the upstream model-check execution itself (only the stored kernel refinement
receipt binding when present); callers must authenticate upstream model-check
records before invoking `admitProvenanceClaim`. -/
inductive UpstreamModelCheckStatus where
  | unauthenticatedUpstream

/-- Admission pathway satisfied by `admitProvenanceClaim`. Pathway 1
(`.allowlistedAdapter`) binds the record to out-of-band `RunnerProvenance`;
`.modelOnly` and Pathway 2 (`.kernelRefinementReceipt`) carry
`UpstreamModelCheckStatus.unauthenticatedUpstream` to make the unauthenticated
upstream model-check boundary explicit to downstream consumers. -/
inductive AdmittedPathway (D : Type) where
  | modelOnly (upstream : UpstreamModelCheckStatus)
  | allowlistedAdapter
  | kernelRefinementReceipt (implSpecDigest : D)
      (upstream : UpstreamModelCheckStatus)

/-- Anti-kernel-impersonation check: external records may never claim
`leanKernelId` (`0`) in `effectiveTrust`. -/
@[expose] def noKernelImpersonation {D : Type} (e : EvidenceSummary D) : Bool :=
  e.effectiveTrust.all (fun c => !(c == leanKernelId))

/-- Passing records may never report `exploredStates = some 0` across either
`modelOnly` or `implementation` targets. -/
@[expose] def exploredStatesNonZero : Option Nat → Bool
  | some 0 => false
  | _ => true

/-- Shared fail-closed base gate checked by `admitProvenanceClaim` across both
pathways and both targets. -/
@[expose] def provenanceBaseOk {D : Type} [BEq D]
    (pol : ProvenancePolicy D) (rec : ProvenanceRecord D) (reqDisc : Bool) :
    Bool :=
  policyWellFormed pol &&
  recordWellFormed rec.summary &&
  noKernelImpersonation rec.summary &&
  exploredStatesNonZero rec.exploredStates &&
  sampledOnlyCeilingOk rec &&
  staterightCeilingOk rec &&
  (!rec.summary.link.isRefines) &&
  (!rec.sources.isEmpty) &&
  rec.summary.nonVacuity.habitation &&
  (!reqDisc || rec.summary.nonVacuity.discrimination)

/-- Fail-closed two-pathway provenance admission gate (formal specification
intended for planned downstream runner validation). Pathway 1
(`.allowlistedAdapter`) authenticates the run via out-of-band
`RunnerProvenance`; `.modelOnly` and Pathway 2 (`.kernelRefinementReceipt`)
verify only the stored kernel refinement receipt binding (when present) and
treat upstream model-check claims as unauthenticated inputs (encoded in
`UpstreamModelCheckStatus.unauthenticatedUpstream`), which callers must
authenticate upstream. -/
@[expose] def admitProvenanceClaim {D : Type} [BEq D]
    (pol : ProvenancePolicy D) (prov : RunnerProvenance D)
    (store : List (KernelReceiptEntry D)) (rec : ProvenanceRecord D)
    (expectedImplSpec : D) (reqDisc : Bool) : Option (AdmittedPathway D) :=
  match provenanceBaseOk pol rec reqDisc with
  | false => none
  | true =>
    match rec.refinementReceiptDigest with
    | some h =>
      match rec.summary.target with
      | .modelOnly =>
        match verifyKernelRefinementBinding rec h expectedImplSpec store reqDisc with
        | true => some (.modelOnly .unauthenticatedUpstream)
        | false => none
      | .implementation =>
        match implProjectionSanity rec &&
              verifyKernelRefinementBinding rec h expectedImplSpec store reqDisc with
        | true => some (.kernelRefinementReceipt expectedImplSpec .unauthenticatedUpstream)
        | false => none
    | none =>
      match rec.summary.target with
      | .modelOnly => some (.modelOnly .unauthenticatedUpstream)
      | .implementation =>
        match isImplCapableAdapter rec.adapter &&
              adapterRequirementsMet rec &&
              (rec.summary.specDigest == expectedImplSpec) &&
              verifyAdapterProvenance pol rec.adapter expectedImplSpec
                rec.summary.property rec.summary.coverage
                rec.summary.trustedComponents rec.exploredStates
                rec.stateProjection rec.summary.nonVacuity
                rec.summary.clausesUnchecked rec.reproduceCmd rec.sources
                prov with
        | true => some .allowlistedAdapter
        | false => none

/-! ## Kernel-Checked Anti-Laundering Theorems (Zero `sorry`) -/

private theorem bool_and_eq_true_elim {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true => exact ⟨rfl, h⟩

/-- Any record claiming `target = implementation` from an unlisted adapter
without a `refinementReceiptDigest` is unconditionally rejected, regardless of
policy, runner provenance, or receipt store contents. -/
theorem admitProvenanceClaim_unlisted_without_receipt_none {D : Type} [BEq D]
    (pol : ProvenancePolicy D) (prov : RunnerProvenance D)
    (store : List (KernelReceiptEntry D)) (rec : ProvenanceRecord D)
    (expectedImplSpec : D) (reqDisc : Bool)
    (hImpl : rec.summary.target = .implementation)
    (hNoRec : rec.refinementReceiptDigest = none)
    (hUnlisted : isImplCapableAdapter rec.adapter = false) :
    admitProvenanceClaim pol prov store rec expectedImplSpec reqDisc = none := by
  dsimp only [admitProvenanceClaim]
  cases hBase : provenanceBaseOk pol rec reqDisc with
  | false => rfl
  | true =>
    rw [hNoRec, hImpl, hUnlisted]
    rfl

/-- Any record claiming `target = implementation` with `prov = .none` and no
`refinementReceiptDigest` is unconditionally rejected: on Pathway 1 (without a
verified kernel refinement receipt), self-declared `(toolName, adapterBase)`
strings can never gain implementation admission. -/
theorem admitProvenanceClaim_self_declared_none_rejected {D : Type} [BEq D]
    (pol : ProvenancePolicy D)
    (store : List (KernelReceiptEntry D)) (rec : ProvenanceRecord D)
    (expectedImplSpec : D) (reqDisc : Bool)
    (hImpl : rec.summary.target = .implementation)
    (hNoRec : rec.refinementReceiptDigest = none) :
    admitProvenanceClaim pol .none store rec expectedImplSpec reqDisc = none := by
  dsimp only [admitProvenanceClaim]
  cases hBase : provenanceBaseOk pol rec reqDisc with
  | false => rfl
  | true =>
    rw [hNoRec, hImpl]
    dsimp only [verifyAdapterProvenance]
    cases isImplCapableAdapter rec.adapter with
    | false => rfl
    | true =>
      cases adapterRequirementsMet rec with
      | false => rfl
      | true =>
        cases (rec.summary.specDigest == expectedImplSpec) with
        | false => rfl
        | true => rfl

/-- Exact two-pathway dichotomy: any accepted `target = implementation` claim
must satisfy either Pathway 1 (allowlisted adapter + requirements + `BEq` match
with `expectedImplSpec` + verified non-self-declared provenance) or Pathway 2
(trusted-store kernel receipt matching `expectedImplSpec` under `BEq`). Under
`[LawfulBEq D]`, these Boolean matches imply propositional equality (see
`admitProvenanceClaim_pathway1_binds_runner_adapter_eq`). -/
theorem admitProvenanceClaim_impl_dichotomy {D : Type} [BEq D]
    (pol : ProvenancePolicy D) (prov : RunnerProvenance D)
    (store : List (KernelReceiptEntry D)) (rec : ProvenanceRecord D)
    (expectedImplSpec : D) (reqDisc : Bool) (pw : AdmittedPathway D)
    (hImpl : rec.summary.target = .implementation)
    (hAdmit : admitProvenanceClaim pol prov store rec expectedImplSpec reqDisc = some pw) :
    (pw = .allowlistedAdapter ∧
     isImplCapableAdapter rec.adapter = true ∧
     adapterRequirementsMet rec = true ∧
     (rec.summary.specDigest == expectedImplSpec) = true ∧
     verifyAdapterProvenance pol rec.adapter expectedImplSpec
       rec.summary.property rec.summary.coverage rec.summary.trustedComponents
       rec.exploredStates rec.stateProjection rec.summary.nonVacuity
       rec.summary.clausesUnchecked rec.reproduceCmd rec.sources prov = true) ∨
    (pw = .kernelRefinementReceipt expectedImplSpec .unauthenticatedUpstream ∧
     ∃ h, rec.refinementReceiptDigest = some h ∧
          verifyKernelRefinementBinding rec h expectedImplSpec store reqDisc = true) := by
  dsimp only [admitProvenanceClaim] at hAdmit
  cases hBase : provenanceBaseOk pol rec reqDisc with
  | false =>
    rw [hBase] at hAdmit
    cases hAdmit
  | true =>
    rw [hBase] at hAdmit
    dsimp only at hAdmit
    cases hRec : rec.refinementReceiptDigest with
    | none =>
      rw [hRec, hImpl] at hAdmit
      dsimp only at hAdmit
      cases hGate :
          (isImplCapableAdapter rec.adapter && adapterRequirementsMet rec &&
           (rec.summary.specDigest == expectedImplSpec) &&
           verifyAdapterProvenance pol rec.adapter expectedImplSpec
             rec.summary.property rec.summary.coverage
             rec.summary.trustedComponents rec.exploredStates
             rec.stateProjection rec.summary.nonVacuity
             rec.summary.clausesUnchecked rec.reproduceCmd rec.sources
             prov) with
      | false =>
        rw [hGate] at hAdmit
        cases hAdmit
      | true =>
        rw [hGate] at hAdmit
        injection hAdmit with hPw
        have h123 := bool_and_eq_true_elim hGate
        have h12 := bool_and_eq_true_elim h123.1
        have h1 := bool_and_eq_true_elim h12.1
        exact Or.inl ⟨hPw.symm, h1.1, h1.2, h12.2, h123.2⟩
    | some h =>
      rw [hRec, hImpl] at hAdmit
      dsimp only at hAdmit
      cases hGate :
          (implProjectionSanity rec &&
           verifyKernelRefinementBinding rec h expectedImplSpec store reqDisc) with
      | false =>
        rw [hGate] at hAdmit
        cases hAdmit
      | true =>
        rw [hGate] at hAdmit
        injection hAdmit with hPw
        have h12 := bool_and_eq_true_elim hGate
        exact Or.inr ⟨hPw.symm, h, rfl, h12.2⟩

/-- Strict two-axis non-vacuity enforcement: whenever `reqDisc = true`,
admission implies both `habitation = true` and `discrimination = true`. -/
theorem admitProvenanceClaim_requires_two_axis_nonVacuity {D : Type} [BEq D]
    (pol : ProvenancePolicy D) (prov : RunnerProvenance D)
    (store : List (KernelReceiptEntry D)) (rec : ProvenanceRecord D)
    (expectedImplSpec : D) (pw : AdmittedPathway D)
    (hAdmit : admitProvenanceClaim pol prov store rec expectedImplSpec true = some pw) :
    rec.summary.nonVacuity.habitation = true ∧
    rec.summary.nonVacuity.discrimination = true := by
  dsimp only [admitProvenanceClaim] at hAdmit
  cases hBase : provenanceBaseOk pol rec true with
  | false =>
    rw [hBase] at hAdmit
    cases hAdmit
  | true =>
    dsimp only [provenanceBaseOk] at hBase
    have h1 := bool_and_eq_true_elim hBase
    have h2 := bool_and_eq_true_elim h1.1
    exact ⟨h2.2, h1.2⟩

/-- Anti-kernel-impersonation theorem: no external record admitted by
`admitProvenanceClaim` can ever claim `leanKernelId`
(`noKernelImpersonation rec.summary = true`) or satisfy
`AssuranceAlgebra.isKernelChecked = true`. -/
theorem admitProvenanceClaim_never_kernelChecked {D : Type} [BEq D]
    (pol : ProvenancePolicy D) (prov : RunnerProvenance D)
    (store : List (KernelReceiptEntry D)) (rec : ProvenanceRecord D)
    (expectedImplSpec : D) (reqDisc : Bool) (pw : AdmittedPathway D)
    (hAdmit : admitProvenanceClaim pol prov store rec expectedImplSpec reqDisc = some pw) :
    noKernelImpersonation rec.summary = true ∧
    isKernelChecked rec.summary = false := by
  dsimp only [admitProvenanceClaim] at hAdmit
  cases hBase : provenanceBaseOk pol rec reqDisc with
  | false =>
    rw [hBase] at hAdmit
    cases hAdmit
  | true =>
    dsimp only [provenanceBaseOk] at hBase
    have h1 := bool_and_eq_true_elim hBase
    have h2 := bool_and_eq_true_elim h1.1
    have h3 := bool_and_eq_true_elim h2.1
    have h4 := bool_and_eq_true_elim h3.1
    have h5 := bool_and_eq_true_elim h4.1
    have h6 := bool_and_eq_true_elim h5.1
    have h7 := bool_and_eq_true_elim h6.1
    have h8 := bool_and_eq_true_elim h7.1
    have hNoKern : noKernelImpersonation rec.summary = true := h8.2
    have hNotKTrust : isKernelOnlyTrust rec.summary.effectiveTrust = false := by
      cases hKt : isKernelOnlyTrust rec.summary.effectiveTrust with
      | false => rfl
      | true =>
        have hKtInfo := (isKernelOnlyTrust_true_iff rec.summary.effectiveTrust).1 hKt
        cases hEff : rec.summary.effectiveTrust with
        | nil => exact absurd hEff hKtInfo.1
        | cons c0 cs =>
          have hc0 : c0 = leanKernelId := hKtInfo.2 c0 (by rw [hEff]; exact List.Mem.head _)
          dsimp only [noKernelImpersonation] at hNoKern
          rw [hEff, hc0] at hNoKern
          cases hNoKern
    have hNotKC : isKernelChecked rec.summary = false := by
      dsimp only [isKernelChecked]
      cases recordWellFormed rec.summary with
      | false => rfl
      | true =>
        cases rec.summary.link.isDischarged with
        | false => rfl
        | true =>
          cases rec.summary.coverage with
          | sampled _ _ => rfl
          | exhaustiveWithin _ => rfl
          | universal =>
            cases rec.summary.target with
            | modelOnly => rfl
            | implementation =>
              rw [hNotKTrust]
              cases rec.summary.nonVacuity.habitation with
              | false => rfl
              | true =>
                cases rec.summary.link.usesExporter with
                | true => rfl
                | false =>
                  cases rec.summary.clausesUnchecked.isEmpty with
                  | false => rfl
                  | true => rfl
    exact ⟨hNoKern, hNotKC⟩

/-- Sampled model simulations can never upgrade via
`refinementReceiptDigest`. -/
theorem admitProvenanceClaim_sampled_cannot_upgrade_via_receipt {D : Type} [BEq D]
    (pol : ProvenancePolicy D) (prov : RunnerProvenance D)
    (store : List (KernelReceiptEntry D)) (rec : ProvenanceRecord D)
    (expectedImplSpec : D) (reqDisc : Bool) (k : SampledKind) (b : BoundMap) (h : D)
    (hCov : rec.summary.coverage = .sampled k b)
    (hRec : rec.refinementReceiptDigest = some h) :
    admitProvenanceClaim pol prov store rec expectedImplSpec reqDisc = none := by
  dsimp only [admitProvenanceClaim]
  cases hBase : provenanceBaseOk pol rec reqDisc with
  | false => rfl
  | true =>
    rw [hRec]
    dsimp only
    have hBind : verifyKernelRefinementBinding rec h expectedImplSpec store reqDisc = false := by
      dsimp only [verifyKernelRefinementBinding]
      rw [hCov]
      rfl
    cases rec.summary.target with
    | modelOnly =>
      dsimp only
      rw [hBind]
    | implementation =>
      dsimp only
      rw [hBind]
      cases implProjectionSanity rec with
      | false => rfl
      | true => rfl

/-- Helper: any entry returned by `lookupReceipt` belongs to `store` and has
matching `receiptDigest`. -/
theorem lookupReceipt_mem {D : Type} [BEq D] :
    ∀ (store : List (KernelReceiptEntry D)) (h : D) (e : KernelReceiptEntry D),
      lookupReceipt store h = some e → e ∈ store ∧ (e.receiptDigest == h) = true
  | [], _, _, hLook => by cases hLook
  | x :: xs, h, e, hLook => by
    dsimp only [lookupReceipt, List.foldr] at hLook
    cases hEq : (x.receiptDigest == h) with
    | true =>
      rw [hEq] at hLook
      injection hLook with hEx
      rw [← hEx]
      exact ⟨List.Mem.head _, hEq⟩
    | false =>
      rw [hEq] at hLook
      have ih := lookupReceipt_mem xs h e hLook
      exact ⟨List.Mem.tail _ ih.1, ih.2⟩

/-- Any tampered, unaudited, or non-`pass` kernel receipt in `store` fails
closed under Pathway 2. -/
theorem admitProvenanceClaim_invalid_receipt_rejected {D : Type} [BEq D]
    (pol : ProvenancePolicy D) (prov : RunnerProvenance D)
    (store : List (KernelReceiptEntry D)) (rec : ProvenanceRecord D)
    (expectedImplSpec : D) (reqDisc : Bool) (h : D)
    (hRec : rec.refinementReceiptDigest = some h)
    (hBad : ∀ e, e ∈ store → (e.receiptDigest == h) = true →
      (e.computedRawDigest == e.receiptDigest) = false ∨
      e.auditVerified = false ∨
      e.outcome ≠ .pass) :
    admitProvenanceClaim pol prov store rec expectedImplSpec reqDisc = none := by
  dsimp only [admitProvenanceClaim]
  cases hBase : provenanceBaseOk pol rec reqDisc with
  | false => rfl
  | true =>
    rw [hRec]
    dsimp only
    have hBind : verifyKernelRefinementBinding rec h expectedImplSpec store reqDisc = false := by
      dsimp only [verifyKernelRefinementBinding]
      cases hLook : lookupReceipt store h with
      | none =>
        dsimp only
        cases rec.summary.coverage.isNonSampled with
        | false => rfl
        | true =>
          cases rec.summary.nonVacuity.habitation with
          | false => rfl
          | true =>
            cases (!reqDisc || rec.summary.nonVacuity.discrimination) with
            | false => rfl
            | true => rfl
      | some e =>
        dsimp only
        have hMem := lookupReceipt_mem store h e hLook
        have hEv : receiptEntryValid e reqDisc = false := by
          dsimp only [receiptEntryValid]
          cases hBad e hMem.1 hMem.2 with
          | inl hDig =>
            rw [hDig]
            rfl
          | inr hRest =>
            cases hRest with
            | inl hAud =>
              rw [hAud]
              cases (e.computedRawDigest == e.receiptDigest) with
              | false => rfl
              | true => rfl
            | inr hOut =>
              cases hO : e.outcome with
              | pass => exact absurd hO hOut
              | incomplete =>
                cases (e.computedRawDigest == e.receiptDigest) with
                | false => rfl
                | true =>
                  cases e.auditVerified with
                  | false => rfl
                  | true => rfl
              | violated =>
                cases (e.computedRawDigest == e.receiptDigest) with
                | false => rfl
                | true =>
                  cases e.auditVerified with
                  | false => rfl
                  | true => rfl
        rw [hEv]
        cases rec.summary.coverage.isNonSampled with
        | false => rfl
        | true =>
          cases rec.summary.nonVacuity.habitation with
          | false => rfl
          | true =>
            cases (!reqDisc || rec.summary.nonVacuity.discrimination) with
            | false => rfl
            | true => rfl
    cases rec.summary.target with
    | modelOnly =>
      dsimp only
      rw [hBind]
    | implementation =>
      dsimp only
      rw [hBind]
      cases implProjectionSanity rec with
      | false => rfl
      | true => rfl

/-- Records carrying a self-declared sampled-only tool label (`proptest` or
`runtime_checks` in `rec.adapter.toolName`) can never gain admission while
claiming non-sampled coverage (`.universal` or `.exhaustiveWithin`) under
either target or pathway. For the runner-attested Pathway 1 guarantee (which
also defeats adapter relabeling), see
`admitProvenanceClaim_pathway1_attested_sampled_only_never_nonSampled`. On
Pathway 2 and `modelOnly` records, `rec.adapter.toolName` and other upstream
model-check claims are unauthenticated inputs that callers must authenticate
upstream. -/
theorem admitProvenanceClaim_sampled_only_adapter_never_nonSampled {D : Type}
    [BEq D] (pol : ProvenancePolicy D) (prov : RunnerProvenance D)
    (store : List (KernelReceiptEntry D)) (rec : ProvenanceRecord D)
    (expectedImplSpec : D) (reqDisc : Bool) (pw : AdmittedPathway D)
    (hSampledOnly : isSampledOnlyTool rec.adapter.toolName = true)
    (hAdmit : admitProvenanceClaim pol prov store rec expectedImplSpec reqDisc = some pw) :
    rec.summary.coverage.isNonSampled = false := by
  dsimp only [admitProvenanceClaim] at hAdmit
  cases hBase : provenanceBaseOk pol rec reqDisc with
  | false =>
    rw [hBase] at hAdmit
    cases hAdmit
  | true =>
    dsimp only [provenanceBaseOk] at hBase
    have h1 := bool_and_eq_true_elim hBase
    have h2 := bool_and_eq_true_elim h1.1
    have h3 := bool_and_eq_true_elim h2.1
    have h4 := bool_and_eq_true_elim h3.1
    have h5 := bool_and_eq_true_elim h4.1
    have h6 := bool_and_eq_true_elim h5.1
    have hSamp : sampledOnlyCeilingOk rec = true := h6.2
    dsimp only [sampledOnlyCeilingOk] at hSamp
    rw [hSampledOnly] at hSamp
    cases hNs : rec.summary.coverage.isNonSampled with
    | false => rfl
    | true =>
      rw [hNs] at hSamp
      cases hSamp

/-- Records carrying a `stateright` tool label can never gain admission while
claiming `.universal` coverage under either target or pathway. For the
runner-attested Pathway 1 guarantee (which also defeats adapter relabeling),
see `admitProvenanceClaim_pathway1_attested_stateright_never_universal`. On
Pathway 2 and `modelOnly` records, `rec.adapter.toolName` and other upstream
model-check claims are unauthenticated inputs that callers must authenticate
upstream. -/
theorem admitProvenanceClaim_stateright_never_universal {D : Type} [BEq D]
    (pol : ProvenancePolicy D) (prov : RunnerProvenance D)
    (store : List (KernelReceiptEntry D)) (rec : ProvenanceRecord D)
    (expectedImplSpec : D) (reqDisc : Bool) (pw : AdmittedPathway D)
    (hSr : rec.adapter.toolName = "stateright")
    (hAdmit : admitProvenanceClaim pol prov store rec expectedImplSpec reqDisc = some pw) :
    rec.summary.coverage ≠ .universal := by
  dsimp only [admitProvenanceClaim] at hAdmit
  cases hBase : provenanceBaseOk pol rec reqDisc with
  | false =>
    rw [hBase] at hAdmit
    cases hAdmit
  | true =>
    dsimp only [provenanceBaseOk] at hBase
    have h1 := bool_and_eq_true_elim hBase
    have h2 := bool_and_eq_true_elim h1.1
    have h3 := bool_and_eq_true_elim h2.1
    have h4 := bool_and_eq_true_elim h3.1
    have h5 := bool_and_eq_true_elim h4.1
    have hSrCeil : staterightCeilingOk rec = true := h5.2
    dsimp only [staterightCeilingOk] at hSrCeil
    have hStrEq : strEq rec.adapter.toolName "stateright" = true :=
      (strEq_true_iff rec.adapter.toolName "stateright").2 hSr
    rw [hStrEq] at hSrCeil
    intro hUniv
    rw [hUniv] at hSrCeil
    cases hSrCeil

/-- Under `[LawfulBEq D]`, `sourceMapEq xs ys = true` implies propositional
equality `xs = ys`. -/
theorem sourceMapEq_eq_of_true {D : Type} [BEq D] [LawfulBEq D] :
    ∀ (xs ys : List (String × D)), sourceMapEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (p1, d1) :: xs, (p2, d2) :: ys, h => by
    change (strEq p1 p2 && (d1 == d2) && sourceMapEq xs ys) = true at h
    have h1 := bool_and_eq_true_elim h
    have h2 := bool_and_eq_true_elim h1.1
    have hp : p1 = p2 := (strEq_true_iff p1 p2).1 h2.1
    have hd : d1 = d2 := LawfulBEq.eq_of_beq h2.2
    have htl : xs = ys := sourceMapEq_eq_of_true xs ys h1.2
    rw [hp, hd, htl]

private theorem digestsDistinctAux_keys {D : Type} [BEq D] :
    ∀ (xs : List (D × AdapterId)),
      (digestsDistinctAux xs).1 = xs.map Prod.fst
  | [] => rfl
  | p :: xs => congrArg (p.1 :: ·) (digestsDistinctAux_keys xs)

private theorem digestMem_of_mem_fst {D : Type} [BEq D] [LawfulBEq D] :
    ∀ (xs : List (D × AdapterId)) (d : D) (a : AdapterId),
      (d, a) ∈ xs → digestMem (xs.map Prod.fst) d = true
  | [], _, _, h => by cases h
  | (d0, a0) :: xs, d, a, h => by
    change ((d0 == d) || digestMem (xs.map Prod.fst) d) = true
    cases h with
    | head =>
      rw [beq_self_eq_true d0]
      rfl
    | tail _ htl =>
      rw [digestMem_of_mem_fst xs d a htl]
      cases (d0 == d) with
      | false => rfl
      | true => rfl

private theorem lookupAdapterDigestList_unique {D : Type} [BEq D] [LawfulBEq D] :
    ∀ (xs : List (D × AdapterId)) (d : D) (a : AdapterId),
      digestsDistinct xs = true → (d, a) ∈ xs →
      lookupAdapterDigestList xs d = some a
  | [], _, _, _, h => by cases h
  | (d0, a0) :: xs, d, a, hDist, hMem => by
    change ((!digestMem (digestsDistinctAux xs).1 d0) && digestsDistinct xs) = true at hDist
    have hD := bool_and_eq_true_elim hDist
    dsimp only [lookupAdapterDigestList, List.foldr]
    cases hMem with
    | head =>
      rw [beq_self_eq_true d0]
    | tail _ htl =>
      cases hEq : (d0 == d) with
      | false =>
        exact lookupAdapterDigestList_unique xs d a hD.2 htl
      | true =>
        have hEqP : d0 = d := LawfulBEq.eq_of_beq hEq
        have hIn : digestMem (xs.map Prod.fst) d0 = true := by
          rw [hEqP]
          exact digestMem_of_mem_fst xs d a htl
        rw [digestsDistinctAux_keys xs, hIn] at hD
        cases hD.1

/-- In a well-formed policy under `[LawfulBEq D]`, every registered `(d, a)`
entry resolves unambiguously via `lookupAdapterDigest pol d = some a`, so no
duplicate digest can shadow another adapter entry. -/
theorem lookupAdapterDigest_unique {D : Type} [BEq D] [LawfulBEq D]
    (pol : ProvenancePolicy D) (d : D) (a : AdapterId)
    (hWf : policyWellFormed pol = true)
    (hMem : (d, a) ∈ pol.trustedAdapterDigests) :
    lookupAdapterDigest pol d = some a := by
  dsimp only [policyWellFormed] at hWf
  have hPair := bool_and_eq_true_elim hWf
  exact lookupAdapterDigestList_unique pol.trustedAdapterDigests d a hPair.2 hMem

/-- Elimination lemma for `runAttestationMatches`: extracts all runner-attested
observations as propositional equalities (plus `BEq`-level `implSpecDigest`,
`sourceMapEq`, and `allowedCommandPrefix aid run.executedCmd = true`). -/
theorem runAttestationMatches_elim {D : Type} [BEq D]
    (aid : AdapterId) (expectedImplSpec : D) (recProp : String)
    (recCov : Coverage) (recTrust : List ComponentId) (recStates : Option Nat)
    (recProj : StateProjectionMode) (recNonVac : NonVacuity)
    (recClauses : List (String × String)) (recCmd : List String)
    (recSources : List (String × D)) (run : RunnerRunAttestation D)
    (hMatch : runAttestationMatches aid expectedImplSpec recProp recCov
      recTrust recStates recProj recNonVac recClauses recCmd recSources
      run = true) :
    run.envSanitized = true ∧
    run.buildStateFresh = true ∧
    (run.implSpecDigest == expectedImplSpec) = true ∧
    sourceMapEq run.sources recSources = true ∧
    recProp ∈ run.executedProperties ∧
    run.coverage = recCov ∧
    run.trustedComponents = recTrust ∧
    run.exploredStates = recStates ∧
    run.stateProjection = recProj ∧
    run.nonVacuity = recNonVac ∧
    run.clausesUnchecked = recClauses ∧
    run.executedCmd = recCmd ∧
    allowedCommandPrefix aid run.executedCmd = true := by
  dsimp only [runAttestationMatches] at hMatch
  have h1 := bool_and_eq_true_elim hMatch
  have h2 := bool_and_eq_true_elim h1.1
  have h3 := bool_and_eq_true_elim h2.1
  have h4 := bool_and_eq_true_elim h3.1
  have h5 := bool_and_eq_true_elim h4.1
  have h6 := bool_and_eq_true_elim h5.1
  have h7 := bool_and_eq_true_elim h6.1
  have h8 := bool_and_eq_true_elim h7.1
  have h9 := bool_and_eq_true_elim h8.1
  have h10 := bool_and_eq_true_elim h9.1
  have h11 := bool_and_eq_true_elim h10.1
  have h12 := bool_and_eq_true_elim h11.1
  exact ⟨h12.1, h12.2, h11.2, h10.2,
    (listStrContains_true_iff run.executedProperties recProp).1 h9.2,
    (coverageEq_true_iff run.coverage recCov).1 h8.2,
    (listNatEq_true_iff run.trustedComponents recTrust).1 h7.2,
    (optNatEq_true_iff run.exploredStates recStates).1 h6.2,
    (stateProjectionEq_true_iff run.stateProjection recProj).1 h5.2,
    (nonVacuityEq_true_iff run.nonVacuity recNonVac).1 h4.2,
    (pairStrListEq_true_iff run.clausesUnchecked recClauses).1 h3.2,
    (listStrEq_true_iff run.executedCmd recCmd).1 h2.2,
    h1.2⟩

/-- Any passing `verifyAdapterProvenance` binds `aid` propositionally to the
out-of-band `runnerAttestedAdapter`, guarantees `aid` is in
`implCapableAdapters`, and produces a `RunnerRunAttestation` whose
`envSanitized`, `buildStateFresh`, `implSpecDigest` (`BEq`-level),
`executedProperties`, `coverage`, `trustedComponents`, `exploredStates`,
`stateProjection`, `nonVacuity`, `clausesUnchecked`, `executedCmd` (validated
against `allowedCommandPrefix`), and `sources` (`BEq`-level; propositional
equalities under `[LawfulBEq D]`) all match the expected implementation spec
and record. -/
theorem verifyAdapterProvenance_binds_runner_adapter {D : Type} [BEq D]
    (pol : ProvenancePolicy D) (aid : AdapterId) (expectedImplSpec : D)
    (recProp : String) (recCov : Coverage) (recTrust : List ComponentId)
    (recStates : Option Nat) (recProj : StateProjectionMode)
    (recNonVac : NonVacuity) (recClauses : List (String × String))
    (recCmd : List String) (recSources : List (String × D))
    (prov : RunnerProvenance D)
    (hProv : verifyAdapterProvenance pol aid expectedImplSpec recProp recCov
      recTrust recStates recProj recNonVac recClauses recCmd recSources
      prov = true) :
    runnerAttestedAdapter pol prov = some aid ∧
    isImplCapableAdapter aid = true ∧
    ∃ run, runnerRunAttestation prov = some run ∧
      run.envSanitized = true ∧
      run.buildStateFresh = true ∧
      (run.implSpecDigest == expectedImplSpec) = true ∧
      sourceMapEq run.sources recSources = true ∧
      recProp ∈ run.executedProperties ∧
      run.coverage = recCov ∧
      run.trustedComponents = recTrust ∧
      run.exploredStates = recStates ∧
      run.stateProjection = recProj ∧
      run.nonVacuity = recNonVac ∧
      run.clausesUnchecked = recClauses ∧
      run.executedCmd = recCmd ∧
      allowedCommandPrefix aid run.executedCmd = true := by
  cases prov with
  | none =>
    dsimp only [verifyAdapterProvenance] at hProv
    cases hProv
  | adapterDigest binaryDigest run =>
    dsimp only [verifyAdapterProvenance] at hProv
    have h1 := bool_and_eq_true_elim hProv
    have h2 := bool_and_eq_true_elim h1.1
    have h3 := bool_and_eq_true_elim h2.1
    have hRun := runAttestationMatches_elim aid expectedImplSpec recProp recCov
      recTrust recStates recProj recNonVac recClauses recCmd recSources run h2.2
    dsimp only [runnerAttestedAdapter, runnerRunAttestation]
    cases hLook : lookupAdapterDigest pol binaryDigest with
    | none =>
      rw [hLook] at h1
      cases h1.2
    | some regAid =>
      rw [hLook] at h1
      have hEq : regAid = aid := (AdapterId.beq_true_iff regAid aid).1 h1.2
      rw [hEq]
      exact ⟨rfl, h3.1, run, rfl, hRun⟩
  | verifiedReplay attestedAid run status =>
    dsimp only [verifyAdapterProvenance] at hProv
    have h1 := bool_and_eq_true_elim hProv
    have h2 := bool_and_eq_true_elim h1.1
    have hEq : attestedAid = aid :=
      (AdapterId.beq_true_iff attestedAid aid).1 h2.2
    cases status with
    | unsupported => cases h1.2
    | reproduced =>
      have hRun := runAttestationMatches_elim attestedAid expectedImplSpec
        recProp recCov recTrust recStates recProj recNonVac recClauses recCmd
        recSources run h1.2
      rw [hEq] at hRun
      dsimp only [runnerAttestedAdapter, runnerRunAttestation]
      rw [hEq]
      exact ⟨rfl, by rw [← hEq]; exact h2.1, run, rfl, hRun⟩

/-- Any Pathway 1 (`.allowlistedAdapter`) admission binds `rec.adapter`
propositionally to the out-of-band runner-attested `AdapterId` (via `pol` lookup
for `.adapterDigest` or `attestedAdapter` for `.verifiedReplay`), matches
`expectedImplSpec` under `BEq` on both `rec.summary.specDigest` and
`run.implSpecDigest`, guarantees
`allowedCommandPrefix rec.adapter rec.reproduceCmd = true`, and produces a
`RunnerRunAttestation` binding `envSanitized`, `buildStateFresh`,
`implSpecDigest`, `executedProperties` membership, `coverage`,
`trustedComponents`, `exploredStates`, `stateProjection`, `nonVacuity`,
`clausesUnchecked`, `executedCmd`, and `sources` (`BEq`-level; propositional
equalities under `[LawfulBEq D]` are proved in
`admitProvenanceClaim_pathway1_binds_runner_adapter_eq`). -/
theorem admitProvenanceClaim_pathway1_binds_runner_adapter {D : Type} [BEq D]
    (pol : ProvenancePolicy D) (prov : RunnerProvenance D)
    (store : List (KernelReceiptEntry D)) (rec : ProvenanceRecord D)
    (expectedImplSpec : D) (reqDisc : Bool)
    (hAdmit : admitProvenanceClaim pol prov store rec expectedImplSpec reqDisc =
      some .allowlistedAdapter) :
    runnerAttestedAdapter pol prov = some rec.adapter ∧
    isImplCapableAdapter rec.adapter = true ∧
    (rec.summary.specDigest == expectedImplSpec) = true ∧
    allowedCommandPrefix rec.adapter rec.reproduceCmd = true ∧
    ∃ run, runnerRunAttestation prov = some run ∧
      run.envSanitized = true ∧
      run.buildStateFresh = true ∧
      (run.implSpecDigest == expectedImplSpec) = true ∧
      sourceMapEq run.sources rec.sources = true ∧
      rec.summary.property ∈ run.executedProperties ∧
      run.coverage = rec.summary.coverage ∧
      run.trustedComponents = rec.summary.trustedComponents ∧
      run.exploredStates = rec.exploredStates ∧
      run.stateProjection = rec.stateProjection ∧
      run.nonVacuity = rec.summary.nonVacuity ∧
      run.clausesUnchecked = rec.summary.clausesUnchecked ∧
      run.executedCmd = rec.reproduceCmd := by
  dsimp only [admitProvenanceClaim] at hAdmit
  cases hBase : provenanceBaseOk pol rec reqDisc with
  | false =>
    rw [hBase] at hAdmit
    cases hAdmit
  | true =>
    rw [hBase] at hAdmit
    dsimp only at hAdmit
    cases hRec : rec.refinementReceiptDigest with
    | some h =>
      rw [hRec] at hAdmit
      dsimp only at hAdmit
      cases hTgt : rec.summary.target with
      | modelOnly =>
        rw [hTgt] at hAdmit
        dsimp only at hAdmit
        cases hBind :
            verifyKernelRefinementBinding rec h expectedImplSpec store reqDisc with
        | false => rw [hBind] at hAdmit; cases hAdmit
        | true => rw [hBind] at hAdmit; cases hAdmit
      | implementation =>
        rw [hTgt] at hAdmit
        dsimp only at hAdmit
        cases hBind :
            (implProjectionSanity rec &&
             verifyKernelRefinementBinding rec h expectedImplSpec store reqDisc) with
        | false => rw [hBind] at hAdmit; cases hAdmit
        | true => rw [hBind] at hAdmit; cases hAdmit
    | none =>
      rw [hRec] at hAdmit
      dsimp only at hAdmit
      cases hTgt : rec.summary.target with
      | modelOnly =>
        rw [hTgt] at hAdmit
        cases hAdmit
      | implementation =>
        rw [hTgt] at hAdmit
        dsimp only at hAdmit
        cases hGate :
            (isImplCapableAdapter rec.adapter && adapterRequirementsMet rec &&
             (rec.summary.specDigest == expectedImplSpec) &&
             verifyAdapterProvenance pol rec.adapter expectedImplSpec
               rec.summary.property rec.summary.coverage
               rec.summary.trustedComponents rec.exploredStates
               rec.stateProjection rec.summary.nonVacuity
               rec.summary.clausesUnchecked rec.reproduceCmd rec.sources
               prov) with
        | false =>
          rw [hGate] at hAdmit
          cases hAdmit
        | true =>
          have h123 := bool_and_eq_true_elim hGate
          have h12 := bool_and_eq_true_elim h123.1
          have hV := verifyAdapterProvenance_binds_runner_adapter pol rec.adapter
            expectedImplSpec rec.summary.property rec.summary.coverage
            rec.summary.trustedComponents rec.exploredStates
            rec.stateProjection rec.summary.nonVacuity
            rec.summary.clausesUnchecked rec.reproduceCmd rec.sources prov
            h123.2
          exact match hV.2.2 with
          | ⟨run, hRun, hEnv, hFresh, hRunSpec, hMap, hProp, hCov, hTrust,
              hStates, hProj, hNv, hCl, hCmd, hPref⟩ =>
            ⟨hV.1, hV.2.1, h12.2,
              Eq.subst (motive := fun c => allowedCommandPrefix rec.adapter c = true)
                hCmd hPref,
              run, hRun, hEnv, hFresh, hRunSpec, hMap, hProp, hCov, hTrust,
              hStates, hProj, hNv, hCl, hCmd⟩

/-- Even if an external record self-labels as `stateright` (or any other
adapter), Pathway 1 admission rejects any non-sampled claim whenever the
out-of-band runner-attested adapter is a sampled-only tool (`proptest` or
`runtime_checks`). -/
theorem admitProvenanceClaim_pathway1_attested_sampled_only_never_nonSampled
    {D : Type} [BEq D] (pol : ProvenancePolicy D) (prov : RunnerProvenance D)
    (store : List (KernelReceiptEntry D)) (rec : ProvenanceRecord D)
    (expectedImplSpec : D) (reqDisc : Bool) (attested : AdapterId)
    (hAtt : runnerAttestedAdapter pol prov = some attested)
    (hSampledOnly : isSampledOnlyTool attested.toolName = true)
    (hAdmit : admitProvenanceClaim pol prov store rec expectedImplSpec reqDisc =
      some .allowlistedAdapter) :
    rec.summary.coverage.isNonSampled = false := by
  have hBind := admitProvenanceClaim_pathway1_binds_runner_adapter pol prov store
    rec expectedImplSpec reqDisc hAdmit
  rw [hAtt] at hBind
  injection hBind.1 with hEq
  have hRecSampled : isSampledOnlyTool rec.adapter.toolName = true := by
    rw [← hEq]
    exact hSampledOnly
  exact admitProvenanceClaim_sampled_only_adapter_never_nonSampled pol prov
    store rec expectedImplSpec reqDisc .allowlistedAdapter hRecSampled hAdmit

/-- Even if an external record self-labels as `kani` (or any other adapter),
Pathway 1 admission rejects any `.universal` coverage claim whenever the
out-of-band runner-attested adapter is finite-state `stateright`. -/
theorem admitProvenanceClaim_pathway1_attested_stateright_never_universal
    {D : Type} [BEq D] (pol : ProvenancePolicy D) (prov : RunnerProvenance D)
    (store : List (KernelReceiptEntry D)) (rec : ProvenanceRecord D)
    (expectedImplSpec : D) (reqDisc : Bool) (attested : AdapterId)
    (hAtt : runnerAttestedAdapter pol prov = some attested)
    (hSr : attested.toolName = "stateright")
    (hAdmit : admitProvenanceClaim pol prov store rec expectedImplSpec reqDisc =
      some .allowlistedAdapter) :
    rec.summary.coverage ≠ .universal := by
  have hBind := admitProvenanceClaim_pathway1_binds_runner_adapter pol prov store
    rec expectedImplSpec reqDisc hAdmit
  rw [hAtt] at hBind
  injection hBind.1 with hEq
  have hRecSr : rec.adapter.toolName = "stateright" := by
    rw [← hEq]
    exact hSr
  exact admitProvenanceClaim_stateright_never_universal pol prov store rec
    expectedImplSpec reqDisc .allowlistedAdapter hRecSr hAdmit

/-- Under `[LawfulBEq D]`, Pathway 1 admission strengthens the `BEq`-level
source-closure and `expectedImplSpec` bindings to propositional equalities
`run.implSpecDigest = expectedImplSpec`, `run.sources = rec.sources`, and
`rec.summary.specDigest = expectedImplSpec` (while preserving
`allowedCommandPrefix rec.adapter rec.reproduceCmd = true`). -/
theorem admitProvenanceClaim_pathway1_binds_runner_adapter_eq {D : Type}
    [BEq D] [LawfulBEq D] (pol : ProvenancePolicy D)
    (prov : RunnerProvenance D) (store : List (KernelReceiptEntry D))
    (rec : ProvenanceRecord D) (expectedImplSpec : D) (reqDisc : Bool)
    (hAdmit : admitProvenanceClaim pol prov store rec expectedImplSpec reqDisc =
      some .allowlistedAdapter) :
    runnerAttestedAdapter pol prov = some rec.adapter ∧
    isImplCapableAdapter rec.adapter = true ∧
    rec.summary.specDigest = expectedImplSpec ∧
    allowedCommandPrefix rec.adapter rec.reproduceCmd = true ∧
    ∃ run, runnerRunAttestation prov = some run ∧
      run.envSanitized = true ∧
      run.buildStateFresh = true ∧
      run.implSpecDigest = expectedImplSpec ∧
      run.sources = rec.sources ∧
      rec.summary.property ∈ run.executedProperties ∧
      run.coverage = rec.summary.coverage ∧
      run.trustedComponents = rec.summary.trustedComponents ∧
      run.exploredStates = rec.exploredStates ∧
      run.stateProjection = rec.stateProjection ∧
      run.nonVacuity = rec.summary.nonVacuity ∧
      run.clausesUnchecked = rec.summary.clausesUnchecked ∧
      run.executedCmd = rec.reproduceCmd := by
  have hBind := admitProvenanceClaim_pathway1_binds_runner_adapter pol prov
    store rec expectedImplSpec reqDisc hAdmit
  have hSpecEq : rec.summary.specDigest = expectedImplSpec :=
    LawfulBEq.eq_of_beq hBind.2.2.1
  exact match hBind.2.2.2.2 with
  | ⟨run, hRun, hEnv, hFresh, hRunSpec, hMap, hProp, hCov, hTrust, hStates,
      hProj, hNv, hCl, hCmd⟩ =>
    ⟨hBind.1, hBind.2.1, hSpecEq, hBind.2.2.2.1, run, hRun, hEnv, hFresh,
      LawfulBEq.eq_of_beq hRunSpec, sourceMapEq_eq_of_true run.sources rec.sources hMap,
      hProp, hCov, hTrust, hStates, hProj, hNv, hCl, hCmd⟩

/-- Any Pathway 2 (`.kernelRefinementReceipt`) admission unpacks every
trusted-store receipt integrity and binding check in
`verifyKernelRefinementBinding` and `receiptEntryValid`: store membership,
exact `receiptDigest` and `computedRawDigest` match, `auditVerified = true`,
`outcome = .pass`, non-degenerate endpoints
(`implSpecDigest != modelSpecDigest`), non-empty sources, explicit
`.properties` scope validity, receipt two-axis non-vacuity,
`implSpecDigest`/`modelSpecDigest`/`sources` binding, property scope coverage,
unchecked-clause disclosure, and non-sampled coverage. -/
theorem admitProvenanceClaim_pathway2_binds_receipt {D : Type} [BEq D]
    (pol : ProvenancePolicy D) (prov : RunnerProvenance D)
    (store : List (KernelReceiptEntry D)) (rec : ProvenanceRecord D)
    (expectedImplSpec : D) (reqDisc : Bool)
    (hAdmit : admitProvenanceClaim pol prov store rec expectedImplSpec reqDisc =
      some (.kernelRefinementReceipt expectedImplSpec .unauthenticatedUpstream)) :
    rec.summary.coverage.isNonSampled = true ∧
    ∃ h entry,
      rec.refinementReceiptDigest = some h ∧
      lookupReceipt store h = some entry ∧
      entry ∈ store ∧
      (entry.receiptDigest == h) = true ∧
      (entry.computedRawDigest == entry.receiptDigest) = true ∧
      entry.auditVerified = true ∧
      entry.outcome = .pass ∧
      (entry.implSpecDigest == entry.modelSpecDigest) = false ∧
      (!entry.sources.isEmpty) = true ∧
      kernelReceiptScopeValid entry.scope = true ∧
      entry.nonVacuity.habitation = true ∧
      (!reqDisc || entry.nonVacuity.discrimination) = true ∧
      (entry.implSpecDigest == expectedImplSpec) = true ∧
      (entry.modelSpecDigest == rec.summary.specDigest) = true ∧
      sourceMapEq entry.sources rec.sources = true ∧
      entry.scope.covers rec.summary.property = true ∧
      clausesDisclosed entry.clausesUnchecked rec.summary.clausesUnchecked = true := by
  dsimp only [admitProvenanceClaim] at hAdmit
  cases hBase : provenanceBaseOk pol rec reqDisc with
  | false =>
    rw [hBase] at hAdmit
    cases hAdmit
  | true =>
    rw [hBase] at hAdmit
    dsimp only at hAdmit
    cases hRec : rec.refinementReceiptDigest with
    | none =>
      rw [hRec] at hAdmit
      dsimp only at hAdmit
      cases hTgt : rec.summary.target with
      | modelOnly =>
        rw [hTgt] at hAdmit
        cases hAdmit
      | implementation =>
        rw [hTgt] at hAdmit
        dsimp only at hAdmit
        cases hGate :
            (isImplCapableAdapter rec.adapter && adapterRequirementsMet rec &&
             (rec.summary.specDigest == expectedImplSpec) &&
             verifyAdapterProvenance pol rec.adapter expectedImplSpec
               rec.summary.property rec.summary.coverage
               rec.summary.trustedComponents rec.exploredStates
               rec.stateProjection rec.summary.nonVacuity
               rec.summary.clausesUnchecked rec.reproduceCmd rec.sources
               prov) with
        | false => rw [hGate] at hAdmit; cases hAdmit
        | true => rw [hGate] at hAdmit; cases hAdmit
    | some h =>
      rw [hRec] at hAdmit
      dsimp only at hAdmit
      cases hTgt : rec.summary.target with
      | modelOnly =>
        rw [hTgt] at hAdmit
        dsimp only at hAdmit
        cases hBind :
            verifyKernelRefinementBinding rec h expectedImplSpec store reqDisc with
        | false => rw [hBind] at hAdmit; cases hAdmit
        | true => rw [hBind] at hAdmit; cases hAdmit
      | implementation =>
        rw [hTgt] at hAdmit
        dsimp only at hAdmit
        cases hGate :
            (implProjectionSanity rec &&
             verifyKernelRefinementBinding rec h expectedImplSpec store reqDisc) with
        | false =>
          rw [hGate] at hAdmit
          cases hAdmit
        | true =>
          have hGatePair := bool_and_eq_true_elim hGate
          have hBind := hGatePair.2
          dsimp only [verifyKernelRefinementBinding] at hBind
          have h1 := bool_and_eq_true_elim hBind
          have h2 := bool_and_eq_true_elim h1.1
          have h3 := bool_and_eq_true_elim h2.1
          have hBody := h1.2
          cases hLook : lookupReceipt store h with
          | none =>
            rw [hLook] at hBody
            cases hBody
          | some entry =>
            rw [hLook, hTgt] at hBody
            dsimp only at hBody
            have hMem := lookupReceipt_mem store h entry hLook
            have he1 := bool_and_eq_true_elim hBody
            have he2 := bool_and_eq_true_elim he1.1
            have he3 := bool_and_eq_true_elim he2.1
            have he4 := bool_and_eq_true_elim he3.1
            have he5 := bool_and_eq_true_elim he4.1
            have hValid := he5.1
            dsimp only [receiptEntryValid] at hValid
            have hr1 := bool_and_eq_true_elim hValid
            have hr2 := bool_and_eq_true_elim hr1.1
            have hr3 := bool_and_eq_true_elim hr2.1
            have hr4 := bool_and_eq_true_elim hr3.1
            have hr5 := bool_and_eq_true_elim hr4.1
            have hr6 := bool_and_eq_true_elim hr5.1
            have hr7 := bool_and_eq_true_elim hr6.1
            have hOutPass : entry.outcome = .pass := by
              have hOk := hr6.2
              cases hOut : entry.outcome with
              | pass => rfl
              | incomplete => rw [hOut] at hOk; cases hOk
              | violated => rw [hOut] at hOk; cases hOk
            have hNonDeg : (entry.implSpecDigest == entry.modelSpecDigest) = false := by
              have hNd := hr5.2
              cases hDeg : (entry.implSpecDigest == entry.modelSpecDigest) with
              | false => rfl
              | true => rw [hDeg] at hNd; cases hNd
            exact ⟨h3.1, h, entry, rfl, hLook, hMem.1, hMem.2, hr7.1, hr7.2,
              hOutPass, hNonDeg, hr4.2, hr3.2, hr2.2, hr1.2, he5.2, he4.2,
              he3.2, he2.2, he1.2⟩

end Anneal.Interop
end
