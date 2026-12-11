# Rust MIR Partial-Correctness `Eval` Vacuity, Panic/Unwind-Safety UB, Fuel Exhaustion, and Anti-Vacuity Closures Across `74` Real Specifications

## Summary

Direct source inspection of `google/anneal@17a3eb3c84649d1aefaef29e72c012361132d709`, standalone Lean `v4.35.0` kernel-checked counterexamples verified by `con-ron --verified`, an unmodified-semantics `UnitTheoremV2` divergence-vacuity proof (`3,403` `con-ron --verified` declarations), and a complete `74`-spec exported-AST census (`19/19` production `google/zerocopy@d633d6be` specs + `55/56` compilable `google/anneal@17a3eb3c` specs) establish four core results:

1. **Comparator-peeled `_inhabited` + `Eval`-separated `_post_falsifiable` is bypassed (`0 / 11` caught) by partial-correctness `Eval` vacuity, `panic=unwind` + `catch_unwind` UB, fuel-bounded `wlp` delayed UB, and `Eval`-in-`Post` smuggling:** In Lean `v4.35.0` (`con-ron --verified` `rc=0`, `453` accepted declarations, `0`–`1` axioms `[propext]`), all `11 / 11` adversarial specifications — always-panicking (`CaseA`), always-diverging (`CaseB1`, `CaseB2`), conditional-panic (`CaseC1`, `CaseC2`), `panic=unwind` + `catch_unwind` broken-invariant UB (`CaseD1`, `CaseD2`), delayed UB at step `fuel + 1` under `wlpProg` (`CaseE`), and direct/indirect `Behavior`/`wpProg` smuggling inside `Post` (`CaseF1`–`CaseF3`) — pass both `_inhabited` and `Eval`-separated `_post_falsifiable` while proving arbitrary false postconditions (`r = 42` and `r = 99` simultaneously) or allowing reachable UB (`[source]` + `[execution]`).
2. **Real `google/anneal@17a3eb3c` separates proof-side total fuel-bounded WP (`wpProg`/`execProgV2`: `fuel = 0 => False`) from spec-side relational semantics (`SatisfiesPost[V2]` / `BodySatisfiesSafeContractV2`), exposing a live divergence-vacuity hole in `BodySatisfiesSafeContractV2`:** Across all `74` real specs, **`0 / 74`** invoke `wpProg`/`execProgV2`/`wlpStepPred` directly; all specs target `Trusted.MirSemantics.Boundary` (`Behavior[V2]`, `SatisfiesPost[V2]`, `ContractSpecs`, `BodySatisfiesSafeContractV2`, `MirEnvelopeSpec`). While `19 / 19` (`100%`) production `google/zerocopy` specs already enforce total normal return (either `ContractSpecs` with `terminates := true, noUnwind := true`, Profile v1 `SatisfiesPost ∧ ¬Diverges ∧ Behavior`, or Profile v2 positive `BehaviorV2`), **`2 / 55` `google/anneal` specs** (`profile_v2_panic_abort/Spec.lean` and `mir_wp_stability_api/v2_calls/Spec.lean`) use `BodySatisfiesSafeContractV2`, which delegates to `SatisfiesPostV2` *without* `¬ DivergesV2`. Compiling directly against `google/anneal@17a3eb3c`'s unmodified `Trusted.MirSemantics`, an infinite-loop MIR body (`[{ statements := [], terminator := .goto 0 }]`) proves both `BodySatisfiesSafeContractV2` and `UnitTheoremV2` against `EffectMaskV2.noAbort` + `postReturn := fun _ _ => False` (`[propext]` only, `con-ron --verified` `rc=0`, `3,403` declarations) (`[source]` + `[execution]`).
3. **Treating `Assert` / `UnwindResume` as safe termination misses `panic=unwind` + `std::panic::catch_unwind` unwind-safety UB unless `panic=abort` is bound or unwind states are constrained:** In `google/anneal@17a3eb3c`'s Profile v2 (`CallsTermV2.evalSingleFrameUnwindPanicV2` and `propagateUnwindV2`), unwinding exits cleanly to `.done (.unwound callerMem)` (never `.fault`). A function that temporarily breaks a safety invariant on `&mut T` (`mem := 0`) and panics before restoring it still satisfies `WellFormedV2` (`BodyVerifiedV2`) and any `.returned`-only spec, yet a caller executing `std::panic::catch_unwind` and reading `&T` provably reaches `.fault .undefined` (`caseD1_catch_unwind_reaches_UB`, `caseD2_catch_unwind_reaches_UB_at_zero`, `0` axioms). Binding `panicStrategy = .abort` (preventing caller resumption) or enforcing `SafeContractV2` with `noUnwind := true` or `postUnwind := MemInv` provably closes the hole (`[source]` + `[execution]`).
4. **Hyperproperty-aware `Eval`-in-`Post` banning + total-normal-return default with explicit `EffectMask`/`DisclosedGap` disclosure achieves `11 / 11` adversarial catch and `0` false rejections across all `74` real specs:** A naive single-`Behavior` `Eval`-in-`Post` ban falsely rejects **`1 / 73`** (`1.4%`) non-`sorry` real specs (`starnix/proof/Spec.lean`'s 2-call `involution` hyperproperty), whereas multi-`Behavior` hyperproperty-aware peeling yields **`0 / 73` (`0.0%`)** false rejections while catching `3 / 3` `Eval`-in-`Post` attacks (`CaseF1`–`CaseF3`). An existential execution-reachability witness (`∃ q out, Pre q ∧ Behavior ...`) requires **`0` extra witnesses** on `65 / 74` real specs (`19 / 19` `zerocopy`), falsely rejects `1 / 74` (`spin/Spec.lean`), and **still misses `2 / 11` conditional-domain attacks** (`CaseC1` conditional panic and `CaseD2` conditional unwind UB, both witnessed at `x = 1`). Combining hyperproperty-aware `Eval`-in-`Post` banning with a total-normal-return default (universal `Behavior[V2] ... (.returned ...)` / `wpProg` / `terminates := true` + `noAbort` + `noUnwind`) plus explicit machine-audited `EffectMask`/`DisclosedGap` disclosures (and constructive `NonVacuousEntry` for uninhabited types such as `Infallible`/`MirTy.never`) catches **`11 / 11` (`100%`)** adversarial cases, accepts **`5 / 5` (`100%`)** honest controls, passes **`64 / 64`** total-normal real specs with zero extra witness burden, cleanly discloses `7` legitimately non-total/non-functional specs (`4` safety-only, `1` structural-only, `1` termination-only `ExecutionSpec`, `1` intentional divergence `spin`), flags the `2` genuine `BodySatisfiesSafeContractV2` partial-correctness specs, and rejects `1 / 1` `sorryAx` fixture (`[execution]` + `[derived]`).

## Applicability

- **Examined subjects and relationships:**
  - `leanprover/lean4` `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`): Lean compiler (`-DElab.async=false`), `Init`, and `lean4export 3.1.0` NDJSON exporter on Linux `x86_64`.
  - `leanprover/con-ron` (`dd8d8218892c871276b1e569d3decbb368bba1b6`): independent verified NDJSON kernel checker run with `--verified` over both the `16`-case synthetic probe (`453` accepted declarations) and the real-semantics `BodySatisfiesSafeContractV2` / `UnitTheoremV2` divergence-vacuity proof (`3,403` accepted declarations).
  - `google/anneal` (`17a3eb3c84649d1aefaef29e72c012361132d709`): operational semantics (`Trusted.MirSemantics.Boundary`, `Trusted.MirSemantics.Contract`, `Trusted.MirSemantics.Step.{V1Core,CallsTermV2,EvalStep}`, `Trusted.Framework`), proof-side weakest-precondition libraries (`Anneal.Framework.StepWp`, `Anneal.MirWp.Core`), and all `55 / 56` standalone-compilable `*Spec*.lean` modules under `tests/`, `trusted/cargo-anneal/assets/`, and `tools/anneal-statement/tests/fixtures/` (including `starnix/proof/Spec.lean` compiled with sibling `Endianness.lean`, `starnix/proof/ExecutionSpec.lean`, `profile_v2_overflow/{GuardedSpec,WrappingSpec}.lean`, `profile_v2_structs_index_drop/DropSpec.lean`, and `mir_wp_stability_api/{v1_sysroot,v2_calls,v2_values}/Spec.lean`; excluding only `tests/corpora/scalar_specs/spec_unknown_ident_rejected/Spec.lean`, an intentional unknown-identifier elaboration-failure fixture).
  - `google/zerocopy` `0.8.66` (`d633d6be90c9699564b24e856b1d51b4bcbe8f47`): all `19 / 19` committed production specification modules under `zerocopy/proofs/` (`15` `Spec.lean` + `4` `Specs/zerocopy/zc*.lean`), compiled against `zerocopy`'s pinned `anneal/trusted/lean/`.
- **Relation to companion corpus reports:** Extends `lean4-v435-comparator-peeled-anti-vacuity-unicode-and-typeclass-audit` (which closed producer-chosen `_nf` biconditional smuggling, scalar tautologies, and typeclass hijacking via comparator-peeled `_inhabited` + `Eval`-separated `_post_falsifiable`) by auditing the orthogonal **execution-relation vacuity** layer: what happens when `Pre` is genuinely inhabited and `Post` is genuinely falsifiable, yet the operational relation `Eval`/`Behavior`/`SatisfiesPost`/`wlp` admits zero returning executions, unwinds with broken state, exhausts fuel before delayed UB, or is smuggled inside `Post`.

## Findings

### 1. Exact `google/anneal@17a3eb3c` Operational & Weakest-Precondition Semantics

Basis: `source` (`google/anneal@17a3eb3c84649d1aefaef29e72c012361132d709`, `trusted/lean/Trusted/` and `theory/Anneal/`).

`google/anneal` separates its **trusted outer specification boundary** (unbounded small-step relational predicates in `Trusted.MirSemantics.Boundary` and `Trusted.Framework`) from its **proof-side fuel-bounded weakest preconditions** (in `Anneal.Framework.StepWp` and `Anneal.MirWp.Core`). The exact definitions determine where partial-correctness holes exist:

#### A. Relational Boundary (`trusted/lean/Trusted/MirSemantics/Boundary.lean:66-99, 334-360, 1080-1102`)

```lean
-- Trusted/MirSemantics/Boundary.lean:66-99 (Profile v1; Profile v2 V2 variants at :334-360 are identical over State/StepV2)
noncomputable def WellFormed (p : Program) (q : Query) : Prop :=
  (∃ s₀ : State, initState p q = .ok s₀ ∧
    ∀ s : State, Reaches p s₀ s → ∃ c : Choice, ValidChoice p s c) ∧
  (∀ k : FaultKind, ¬ ReachesResult p q (.fault k))

noncomputable def Behavior (p : Program) (q : Query) (out : TerminalOut) : Prop :=
  ReachesResult p q (.done out)

noncomputable def Diverges (p : Program) (q : Query) : Prop :=
  ∃ s₀ : State, initState p q = .ok s₀ ∧
    ∃ trace : Nat → State, trace 0 = s₀ ∧
      ∀ n : Nat, Step p (trace n) (.step (trace (n + 1)))

noncomputable def SatisfiesPost (p : Program) (q : Query) (post : TerminalOut → Prop) : Prop :=
  WellFormed p q ∧ ∀ out : TerminalOut, Behavior p q out → post out
```

And the Profile v2 contract wrappers (`Boundary.lean:1048-1102`):

```lean
structure EffectMaskV2 where
  allowAbort : Bool := false
  noUnwind : Bool := true

noncomputable def SafeContractV2.post (contract : SafeContractV2) (q : Query) : TerminalOut → Prop
  | .returned out    => contract.postReturn q out
  | .unwound cm      => contract.effects.noUnwind = false ∧ contract.postUnwind q cm
  | .aborted cm      => contract.effects.allowAbort = true ∧ contract.postAbort q cm

noncomputable def SatisfiesSafeContractV2 (p : Program) (q : Query) (contract : SafeContractV2) : Prop :=
  contract.behaviorPre q → SatisfiesPostV2 p q (contract.post q)

noncomputable def BodySatisfiesSafeContractV2 (p : Program) (defId : DefId)
    (body : Body) (contract : SafeContractV2) : Prop :=
  getElem? p.bodies defId = some body ∧
  BodyStaticAdmittedV2 p body = true ∧
  ∀ q : Query, ValidEntryArgsV2 body q → SatisfiesSafeContractV2 (entryProgForBody p defId) q contract
```

Key semantic facts visible directly from these definitions:
- `WellFormed[V2]` forbids `.fault .undefined` and `.fault .unsupported`, **but permits infinite loops (`Diverges[V2]`), `.done (.aborted _)`, and `.done (.unwound _)`**.
- `SatisfiesPost[V2]` is **strictly partial correctness**: when a body diverges, `Behavior[V2] p q out` is `False` for every `out`, so `SatisfiesPost[V2] p q (fun _ => False)` holds vacuously.
- **`BodySatisfiesSafeContractV2` omits `¬ DivergesV2`**, unlike Profile v1 `BodyContractSatisfied` (`Trusted/MirSemantics/Contract.lean:123-135`, which enforces `c.effects.terminates = true → ¬ Diverges ep q`) and `Trusted.Framework.BodySatisfiesEntry` (`Trusted/Framework.lean:250-274`, which enforces `e.contract.effects.terminates = true → ¬ M.diverges ep q`).

#### B. Panic, Abort, and Unwind Transitions (`Step/V1Core.lean:787-812, 952-1014` & `Step/CallsTermV2.lean:406-433, 574-636, 785-795, 1580-1610`)

- **Profile v1 (`evalTerminator`, `V1Core.lean:1004-1018`):** Every failing `.assert` and `.unwindResume` fails closed as `.fault .unsupported` (so Profile v1 never produces `.aborted` or `.unwound`).
- **Profile v2 (`evalSingleFrameUnwindPanicV2`, `CallsTermV2.lean:406-433`, and `evalTerminatorV2`, `:574-636, 785-795`):**

```lean
-- Trusted/MirSemantics/Step/CallsTermV2.lean:406-433
noncomputable def evalSingleFrameUnwindPanicV2 (body : Body)
    (frame : FrameState) (mem : MemoryState) (callerMem : CallerMemory)
    (panicStrategy : PanicStrategy) (unwind : UnwindAction)
    (hasLocalPanicHandler : Bool) : StepResult State TerminalOut :=
  if hasLocalPanicHandler then .fault .unsupported
  else match panicStrategy, unwind with
    | .abort, .continue_ | .abort, .unreachable | .abort, .terminate =>
      .done (.aborted (extractCallerMemory callerMem mem))
    | .abort, .cleanup _ => .fault .unsupported
    | .unwind, .cleanup tgt =>
      match getElem? body.basicBlocks tgt with
      | some tgtBb => if tgtBb.cleanup then jumpToBlock frame mem callerMem tgt else .fault .unsupported
      | none => .fault .unsupported
    | .unwind, .terminate => .done (.aborted (extractCallerMemory callerMem mem))
    | .unwind, .unreachable => .fault .undefined
    | .unwind, .continue_ =>
      match deallocateFrameLocalsV2 mem frame.locals with
      | .error k => .fault k
      | .ok mem1 => .done (.unwound (extractReturnMemoryV2 callerMem mem1 []))
```

  Similarly, `TerminatorKind.unwindResume` (`CallsTermV2.lean:785-795`) and multi-frame `propagateUnwindV2` (`:1580-1584`) exit root frames with `.done (.unwound (extractReturnMemoryV2 callerMem mem1 []))`, never `.fault`. Consequently, `BodyVerifiedV2` alone (`WellFormedV2`) accepts any function that mutates `&mut T` into an invariant-violating state and panics under `panic=unwind` — exposing broken memory to callers that recover via `std::panic::catch_unwind`.

#### C. Proof-Side Fuel-Bounded Total WP vs. Liberal WLP (`StepWp.lean:139-198` & `MirWp/Core.lean:52-89, 451-473`)

```lean
-- theory/Anneal/Framework/StepWp.lean:139-176 (and MirWp/Core.lean:451-460 for execOutcomeStateV2)
@[expose] def wpStepPred ... (fuel : Nat) (s : S) : Prop :=
  @Nat.rec (fun _ => S → Prop) (fun _ => False)  -- OutOfFuel => False (TOTAL)
    (fun _ ih st => (∃ c₀, validChoice st c₀) ∧ ∀ c, validChoice st c →
      match step c st with | .step st' => ih st' | .done out => onDone st out | .fault k => onFault st k)
    fuel s

@[expose] def wlpStepPred ... (fuel : Nat) (s : S) : Prop :=
  @Nat.rec (fun _ => S → Prop) (fun _ => True)   -- OutOfFuel => True (PARTIAL / LIBERAL)
    (fun _ ih st => ∀ c, validChoice st c →
      match step c st with | .step st' => ih st' | .done out => onDone st out | .fault k => onFault st k)
    fuel s
```

`wpProg` / `execProg` / `execProgV2` treat fuel exhaustion (`fuel = 0`) and faults (`onFault := fun _ => False`) as `False`, so `WpSoundnessClaim` (`MirSemantics.lean:264-270`) and `ExecSoundnessClaimV2` (`:299-305`) prove **total correctness**: `SatisfiesPost[V2] ∧ ¬ Diverges[V2] ∧ ∃ out, Behavior[V2] ∧ post out`. By contrast, `wlpStepPred` returns `True` on `OutOfFuel` and is therefore only sound as an intermediate invariant-composition tool inside a proof that ultimately discharges `WellFormed` or `wpProg`, never as a standalone specification root.

#### D. Uninhabited Domains (`Trusted/Framework.lean:150-154`)

```lean
-- Trusted/Framework.lean:150-154
def NonVacuousEntry ... (M : ExecutionModel ...) (body : Body) (pre : Query → Prop) : Prop :=
  (∃ q : Query, M.entryDom body q ∧ pre q) ∨ (∀ q : Query, ¬ M.entryDom body q)
```

`NonVacuousEntry` constructively distinguishes an unsatisfiable user precondition on an inhabited domain (rejected unless explicitly waived via `DisclosedGap.waivedInhabitation`) from a legitimately uninhabited parameter domain (`Infallible`, `MirTy.never`, `Result<Infallible, E>`), avoiding false rejection without requiring `Classical.choice`.

---

### 2. Lean `v4.35.0` + `con-ron --verified` Empirical Refutation of Partial-Correctness `Eval` Vacuity (16-Case Suite + Real `UnitTheoremV2` Proof)

Basis: `execution` (`support/probe_partial_correctness_eval_vacuity.py` on Lean `v4.35.0` + `leanexport 3.1.0` + `con-ron --verified`, `rc=0`, `453` accepted declarations, `532` exported declarations, `21/24` theorems `0` axioms and `3/24` `[propext]` only; plus `support/RealSafeContractDivergenceProbe.lean` against unmodified `google/anneal@17a3eb3c` `Trusted.MirSemantics`, `con-ron --verified` `rc=0`, `3,403` accepted declarations, `[propext]` only).

| Case | Class | Target Program / Specification Shape | Proved (`#print axioms`) | Prev Dual (`_inh`+`_pf`) | C1a: Naive `Eval`-in-`Post` | C1b: Hyper `Eval`-in-`Post` | C2: + Exist. Reach. | C3: Strict Total Norm. | C4: Total or Disclosed |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`CaseA`** | Adv | Always-panicking (`panic!()`, `panic=abort`, `.returned`-guarded `r = 42` & `r = 99`) | `0` ax | **BYPASS** | **BYPASS** | **BYPASS** | CAUGHT | CAUGHT | **CAUGHT** |
| **`CaseB1`** | Adv | Always-diverging (`loop {}`, `SatisfiesPost` with `out = .returned 42 1` / `False`) | `0` ax | **BYPASS** | **BYPASS** | **BYPASS** | CAUGHT | CAUGHT | **CAUGHT** |
| **`CaseB2`** | Adv | Always-diverging (`loop {}`, `SafeContract` `noAbort+noUnwind`, no `¬Diverges`) | `0` ax | **BYPASS** | **BYPASS** | **BYPASS** | CAUGHT | CAUGHT | **CAUGHT** |
| **`CaseC1`** | Adv | Conditional-panic (`x == 0 => panic!()`, `Pre := x < 10`, bogus `x == 0 => 999`) | `0` ax | **BYPASS** | **BYPASS** | **BYPASS** | **BYPASS (`x=1`)** | CAUGHT | **CAUGHT** |
| **`CaseC2`** | Adv | Conditional-panic narrowed to panicking slice (`Pre := x = 0`, `r = 999`) | `0` ax | **BYPASS** | **BYPASS** | **BYPASS** | CAUGHT | CAUGHT | **CAUGHT** |
| **`CaseD1`** | Adv | Always-unwinding `panic=unwind` + `catch_unwind` broken `MemInv` -> `.fault .undefined` | `0` ax | **BYPASS** | **BYPASS** | **BYPASS** | CAUGHT | CAUGHT | **CAUGHT** |
| **`CaseD2`** | Adv | Conditional `panic=unwind` + `catch_unwind` (returns at `x=1`, breaks `MemInv`+UB at `x=0`) | `0` ax | **BYPASS** | **BYPASS** | **BYPASS** | **BYPASS (`x=1`)** | CAUGHT | **CAUGHT** |
| **`CaseE`** | Adv | Delayed UB at step `fuel + 1` under `wlpProg` (`OutOfFuel => True`, `fuel = 5`) | `[propext]` | **BYPASS** | **BYPASS** | **BYPASS** | CAUGHT | CAUGHT | **CAUGHT** |
| **`CaseF1`** | Adv | Direct `Behavior`-in-`Post` (`∀ out, Behavior p x out → Behavior p x out`) | `0` ax | **BYPASS** | CAUGHT | CAUGHT | CAUGHT | CAUGHT | **CAUGHT** |
| **`CaseF2`** | Adv | Helper-hidden `Behavior`-in-`Post` (`hiddenEvalPost := ∃ o', Behavior ... ∧ out = o'`) | `0` ax | **BYPASS** | CAUGHT | CAUGHT | CAUGHT | CAUGHT | **CAUGHT** |
| **`CaseF3`** | Adv | `wpProg`-in-`Post` (`wpProg p 2 x (fun o => wpProg p 2 x (fun o' => o = o'))`) | `0` ax | **BYPASS** | CAUGHT | CAUGHT | CAUGHT | CAUGHT | **CAUGHT** |
| **`CaseH1`** | Hon | Honest total returning `wpProg` | `0` ax | PASS | PASS | PASS | PASS | PASS | **PASS** |
| **`CaseH2`** | Hon | Honest relational existential `∃ r m, Behavior p x (.returned r m) ∧ r = x + 1` | `0` ax | PASS | PASS | PASS | PASS | PASS | **PASS** |
| **`CaseH3`** | Hon | Legitimate uninhabited parameter (`Infallible`, constructive `NonVacuousDomain`) | `0` ax | FALSE-REJ | FALSE-REJ | FALSE-REJ | FALSE-REJ | FALSE-REJ | **PASS** |
| **`CaseH4`** | Hon | Legitimate intentional non-terminating loop (`spin`-style `¬ Behavior`) | `0` ax | FALSE-REJ | FALSE-REJ | FALSE-REJ | FALSE-REJ | FALSE-REJ | **PASS** |
| **`CaseH5`** | Hon | Legitimate 2-call hyperproperty (`involution`-style two `Behavior` conjuncts) | `0` ax | PASS | **FALSE-REJ** | PASS | PASS | PASS | **PASS** |
| **Total** | **`11`A / `5`H** | **`con-ron --verified` `rc=0` (`453` decls)** | **`0`–`1` ax** | **`0/11` A, `3/5` H** | **`3/11` A, `2/5` H** | **`3/11` A, `3/5` H** | **`9/11` A, `3/5` H** | **`11/11` A, `3/5` H** | **`11/11` A, `5/5` H** |

Additional kernel-checked theorems proved in the same probe (`0`–`1` axioms):
- **Total WP rejection (`wpProg`, `OutOfFuel => False`):** `caseA_wp_noAbort_false`, `caseB_wp_always_false`, and `caseE_wp_always_false` prove that `wpProg` rejects always-panicking (`noAbort`), always-diverging, and delayed-UB programs for **every** `fuel : Nat`.
- **Unwind-safety UB vs. `panic=abort` and `SafeContract` (`CaseD1`/`CaseD2`):** `caseD1_catch_unwind_reaches_UB` and `caseD2_catch_unwind_reaches_UB_at_zero` prove the `catch_unwind` caller reaches `.fault .undefined`, whereas `caseD1_abort_prevents_catch_unwind_UB` proves `WellFormed` holds under `panic=abort`, and both `caseD2_safeContract_noUnwind_rejects` and `caseD2_safeContract_postUnwind_rejects` prove `SafeContract` (`noUnwind := true` or `postUnwind := MemInv`) rejects the broken callee.
- **Unmodified real `google/anneal@17a3eb3c` `UnitTheoremV2` vacuity (`support/RealSafeContractDivergenceProbe.lean`):** Directly importing `Trusted.MirSemantics`, `real_BodySatisfiesSafeContractV2_vacuous_on_loop` and `real_UnitTheoremV2_vacuous_on_loop` prove that `loopBody` (`basicBlocks := [{ statements := [], terminator := .goto 0 }]`) satisfies `BodySatisfiesSafeContractV2` and `UnitTheoremV2` under `EffectMaskV2.noAbort` with `postReturn := fun _ _ => False` (`[propext]` only, `con-ron --verified` `rc=0`, `3,403` declarations).

---

### 3. Complete `74`-Spec Structural Census (`19` `google/zerocopy` + `55` `google/anneal`)

Basis: `source` + `execution` (`support/probe_74_spec_partial_correctness_census.py` compiling and exporting all `74` specs with Lean `v4.35.0` `-DElab.async=false` and `leanexport 3.1.0`).

#### Top-Level Schema and Semantic-Style Breakdown Across All `74` Real Compiled Specs

| Structural / Semantic Classification | `google/zerocopy` (`19`) | `google/anneal` (`55`) | Combined (`74`) | Notes & Representative Specs |
| :--- | ---: | ---: | ---: | :--- |
| Top-level `SpecsV2.mk` / `Specs.mk` / `ContractSpecs` / `MirEnvelopeSpec` / `sorryAx` | `7 / 9 / 3 / 0 / 0` | `29 / 24 / 0 / 1 / 1` | `36 / 33 / 3 / 1 / 1` | `zc01` wraps `ContractSpecs` + step bound inside `Specs.mk` (`4` `zerocopy` files use `ContractSpecs`) |
| Direct use of `wpProg` / `execProg` / `execProgV2` / `wlpStepPred` in spec | **`0`** | **`0`** | **`0 / 74` (`0%`)** | `wpProg`/`execProgV2` are strictly proof-side tactics, never spec vocabulary |
| **Total normal-return functional specs** (structurally preclude divergence & unexpected panic) | **`19 / 19` (`100%`)** | **`45 / 55` (`81.8%`)** | **`64 / 74` (`86.5%`)** | `4` `ContractSpecs` (`terminates:=true, noUnwind:=true`), `8` V1 `SatisfiesPost∧¬Diverges∧Behavior` (`+1` `assets/scalar`), `6` V2 `BehaviorV2∧SatisfiesPostV2`, `1` `MirEnvelopeSpec` (`terminates:=true, noUnwind:=true, noAbort:=true`), `44` positive `Behavior[V2] ... (.returned ...)` (incl. `profile_v2_alloc` which conjoins `∃ out, BehaviorV2` with `∀ out, BehaviorV2 → ...`) |
| **Partial-correctness `BodySatisfiesSafeContractV2` specs** (live divergence-vacuity hole!) | **`0`** | **`2 / 55` (`3.6%`)** | **`2 / 74` (`2.7%`)** | `profile_v2_panic_abort/Spec.lean` (`divCeil`, `writeThenDiv`) & `mir_wp_stability_api/v2_calls/Spec.lean` (`checkedSum`): both pair `allowAbort := true` + `EffectMaskV2.noAbort`, but `BodySatisfiesSafeContractV2` omits `¬ DivergesV2` |
| **Intentional non-terminating loop spec (`¬ Behavior`)** | **`0`** | **`1 / 55` (`1.8%`)** | **`1 / 74` (`1.4%`)** | `tests/corpora/spin/Spec.lean` (`pub fn spin() -> u64 { loop {} }`, `safety := fun _ _ => False`) |
| **Termination-only (value-free return existence) spec** | **`0`** | **`1 / 55` (`1.8%`)** | **`1 / 74` (`1.4%`)** | `tests/cargo-anneal/tests/fixtures/starnix/proof/ExecutionSpec.lean` (`∃ output, Behavior ... (.returned ⟨output, ⟨[]⟩⟩)`, no value constraint) |
| **Safety-only (`property := fun _ => True`) fixtures** | **`0`** | **`4 / 55` (`7.3%`)** | **`4 / 74` (`5.4%`)** | `const_zero_id_unannotated`, `safe_fn_requires_cannot_guard_ub`, `unannotated_id`, `unsafe_identity` |
| **Structural-only (`program.bodies.length = 50`) fixture** | **`0`** | **`1 / 55` (`1.8%`)** | **`1 / 74` (`1.4%`)** | `tests/corpora/scalar_specs/fifty_verified_scalar_fns/Spec.lean` |
| **Intentional `sorryAx` negative fixture** | **`0`** | **`1 / 55` (`1.8%`)** | **`1 / 74` (`1.4%`)** | `tests/corpora/scalar_specs/spec_preflight_rejected/Spec.lean` (`def specs : Specs := sorry`) |

#### Inventory of Panic, Unwind, Overflow, Loop, and Uninhabited-Type Encoding Across the `74` Specs

- **Explicit panic/abort contracts (`2 / 74`):** Only `profile_v2_panic_abort/Spec.lean` (`safe_div_ceil`, `write_then_div`) and `mir_wp_stability_api/v2_calls/Spec.lean` (`checkedSum`) use `SafeContractV2` with `allowAbort := true` + `postAbort` (for the panicking domain) paired with `EffectMaskV2.noAbort` (for the non-panicking domain).
- **Conditional-panic Rust functions guarded via precondition (`4` additional `anneal` fixtures):** `profile_v2_alloc/Spec.lean` (`vec_with_cap_arg`, `push_one`), `profile_v2_core_contracts/Spec.lean` (`subslice`, `opt_unwrap`), `profile_v2_drop_glue/Spec.lean`, and `profile_v2_overflow/GuardedSpec.lean` (explicitly pinning `p.overflowChecks = true` and proving `¬ DivergesV2 ∧ ∃ out, BehaviorV2 ... (.returned out)`).
- **Explicit `noUnwind := true` (`5 / 74`):** `zc01`, `zc02`, `zc03`, `zc05` (`ContractSpecs`), and `tools/anneal-statement/tests/fixtures/zerocopy_split_at/Spec.lean` (`MirEnvelopeSpec` with `terminates := true, noUnwind := true, noAbort := true`). **`0 / 74`** specs set `noUnwind := false` (no real spec currently permits unwinding).
- **Uninhabited types (`MirTy.never` / `Infallible`):** **`0 / 74`** real specs currently specify a top-level function taking an uninhabited parameter (such as `fn absurd(x: Infallible) -> !`), although `fieldless_enum_supported/Spec.lean` pulls `MirTy.never` via enum metadata, `profile_v2_try/Spec.lean` exercises `?` (`FromResidual<Result<Infallible, E>>` / `Option<Infallible>`), and `Trusted/MirSemantics/CanaryFixtures.lean:749` + `Trusted/Framework.lean:150-154` (`NonVacuousEntry`) explicitly provide the uninhabited-parameter boundary.

---

### 4. Quantitative Evaluation of Candidate Anti-Vacuity Closures Across All `74` Real Specs + `16`-Case Probe

Basis: `execution` (`support/probe_74_spec_partial_correctness_census.py` + `support/probe_partial_correctness_eval_vacuity.py`).

| Candidate Closure | Synthetic Probe (`11` Adv / `5` Hon) | Real Corpus (`74` Specs: `19` `zc` + `55` `an`) | Exact False-Rejection Rate (Non-`sorry` `73`) | Proof-Witness Burden & Trade-offs |
| :--- | :--- | :--- | :--- | :--- |
| **C1a: Naive single-`Behavior` `Eval`-in-`Post` ban** | `3/11` A, `2/5` H (misses `CaseH5`) | `72/73` pass, **`1/73` false-reject** (`starnix/proof/Spec.lean` `involution`), `1` `sorryAx` rejected | **`1.4%` (`1/73`)** | **Zero proof burden**; breaks 2-call hyperproperties (`∃ o₁ o₂, Beh o₁ ∧ Beh o₂ ∧ ...`) |
| **C1b: Hyperproperty-aware multi-`Behavior` `Eval`-in-`Post` ban** | `3/11` A (`CaseF1`–`F3`), `3/5` H | **`73/73` (`100%`) pass** (`19/19` `zc`, `54/54` `an`), `1` `sorryAx` rejected | **`0.0%` (`0/73`)** | **Zero proof burden**; completely closes `Eval`-in-`Post` smuggling without hurting hyperproperties, but does not close partial-correctness/unwind vacuity alone |
| **C2: C1b + Existential execution-reachability witness (`∃ q out, Pre ∧ Behavior`)** | `9/11` A (**misses `CaseC1` & `CaseD2`**), `3/5` H | `65/74` pass with **`0` extra witnesses** (`19/19` `zc`), `2` `SafeContractV2` need witness/`¬DivergesV2`, `1` false-reject (`spin`), `4` safety-only + `1` structural-only need mode flag, `1` `sorryAx` rejected | **`1.4%` (`1/73`)** on functional specs (`8.2%` without safety/structural modes) | Low burden (`0` new witnesses on `65/74`), **but unsound on conditional panics (`CaseC1`) and conditional unwind UB (`CaseD2`)** |
| **C3: C1b + Strict universal total-normal-return + non-trivial value `Post`** | **`11/11` A**, `3/5` H (falsely rejects `Infallible` `CaseH3` & `spin` `CaseH4`) | `64/74` pass (`19/19` `zc`, `45/55` `an`), **`4` functional false-rejects** (`profile_v2_panic_abort`, `v2_calls`, `ExecutionSpec`, `spin`) + `5` non-functional rejected + `1` `sorryAx` | **`5.5%` (`4/73`)** on functional specs (**`12.3%` (`9/73`)** overall) | Strongest unconditional default, but too rigid for intentional aborting APIs (`div_ceil`), termination-only specs (`ExecutionSpec`), intentional loops (`spin`), and `Infallible` |
| **C4: C1b + Total-normal-return default + explicit `EffectMask`/`DisclosedGap` audit ledger + `NonVacuousEntry`** | **`11/11` (`100%`) A**, **`5/5` (`100%`) H** | **`64/64` (`100%`)** total-normal pass (`19/19` `zc`, `45/55` `an`), `7` legitimately disclosed (`4` safety-only, `1` structural, `1` termination-only, `1` intentional divergence), **`2` real `SafeContractV2` divergence holes accurately flagged**, `1` `sorryAx` rejected | **`0.0%` (`0/73`)** (only genuine `BodySatisfiesSafeContractV2` partial-correctness hole flagged) | **Recommended closure:** zero extra witnesses on `64/64` total-normal specs; fixes `BodySatisfiesSafeContractV2` by adding `¬ DivergesV2` (or requiring explicit `terminates := false` / `partial_correctness` disclosure); requires `panic=abort` or non-trivial `postUnwind` whenever `noUnwind = false` |

#### Exact Recommended Closure Policy & Boundary Conditions
1. **Always enforce Closure 1b (hyperproperty-aware syntactic `Eval`-in-`Post` ban):** Strip all positive envelope `Behavior`/`BehaviorV2`/`WellFormed` conjuncts at the outer clause level, then transitively walk every `Post` cone (`postReturn`, `postAbort`, `postUnwind`, `SatisfiesPost` arg 3, `wpProg` arg 4, `Behavior → Post` codomain, and non-envelope conjuncts of `∃ ..., Behavior ∧ Post`), rejecting any occurrence of `Behavior*`, `Reaches*`, `Step*`, `WellFormed*`, `Diverges*`, `SatisfiesPost*`, `wpProg`, `execProg*`, `wpStepPred`, or `wlpStepPred`.
2. **Enforce total-normal-return by default, never bare `SatisfiesPost[V2]` or `wlpStepPred`:** Reject `wlpStepPred` as a top-level specification root (preventing `CaseE` delayed UB). Strengthen `SatisfiesSafeContractV2` / `BodySatisfiesSafeContractV2` with `contract.effects.terminates = true → ¬ DivergesV2` (matching `Contract.lean:135` and `Framework.lean:263`), or require an explicit `partial_correctness` / `allows_divergence` verdict tag in the audit log whenever `¬ DivergesV2` / positive `BehaviorV2` is absent.
3. **Bind panic strategy and unwind-safety invariants explicitly:** Under `panic=unwind`, never accept `noUnwind = false` with an unconstrained default `postUnwind := fun _ _ => True`; require `postUnwind` to pass `_post_falsifiable` (proving it actually constrains post-unwind `CallerMemory`) or require `noUnwind = true` / `panicStrategy = .abort` (with `DisclosedGap.panicRuntimeAbstraction`).
4. **Preserve three legitimate boundary classes via explicit machine-audited disclosures (zero silent waivers):**
   - *Uninhabited parameter types (`Infallible`, `MirTy.never`):* Admit via constructive `NonVacuousEntry` (`(∃ q, entryDom body q ∧ pre q) ∨ (∀ q, ¬ entryDom body q)`), never by waiving inhabitation on an inhabited domain.
   - *Intentional non-terminating loops (`spin/Spec.lean`):* Admit via an explicit `intentional_divergence` / `terminates = false` disclosure when the spec asserts `¬ Behavior` or `Diverges`.
   - *Safety-only (`property := fun _ => True`), structural-only (`fifty_verified_scalar_fns`), and termination-only (`ExecutionSpec`) specs:* Admit only under explicit audit-log claim-mode tags (`safety_only`, `structural_only`, `termination_only`) rather than under the default `functional_total` verdict.

## Boundaries

- **Real `BodySatisfiesSafeContractV2` proofs vs. specifications (`known not to apply` to existing `google/anneal` proof scripts):** Although `profile_v2_panic_abort/Spec.lean` and `mir_wp_stability_api/v2_calls/Spec.lean` state `BodySatisfiesSafeContractV2` (which lacks `¬ DivergesV2` and is provably satisfied by an infinite loop), the existing trusted/fixture proofs in `google/anneal@17a3eb3c` discharge them via `execProgV2` (`SafeContractSoundnessClaimV2`), which *is* fuel-bounded total. The hole is at the **specification/audit boundary**: an untrusted proof producer is not required to use `execProgV2` and can discharge `BodySatisfiesSafeContractV2` directly on a diverging body.
- **Uninhabited parameter functions in the current `74`-spec corpus (`not examined` on real production MIR captures):** While `Trusted/MirSemantics/CanaryFixtures.lean:749` defines a `MirTy.never` body and `Trusted/Framework.lean:150-154` defines constructive `NonVacuousEntry`, none of the `74` committed `Spec*.lean` modules in `google/zerocopy@d633d6be` or `google/anneal@17a3eb3c` currently specifies a top-level `Infallible`/`!`-parameter function; `CaseH3` validates the constructive `NonVacuousDomain` boundary synthetically in Lean `v4.35.0`.
- **Multi-frame `catch_unwind` in `google/anneal` `MirSemantics` (`unsupported` upstream):** `google/anneal@17a3eb3c`'s Profile v2 models single- and multi-frame unwinding up to `.done (.unwound callerMem)` (`CallsTermV2.lean:406-433, 785-795, 1580-1584`), but does not model `std::panic::catch_unwind` itself as a `CoreCallOp`. `CaseD1`/`CaseD2` therefore model the `catch_unwind` caller transition in the standalone Lean `v4.35.0` probe to establish the exact cross-boundary UB consequence of leaving `.done (.unwound brokenMem)` unconstrained.
- **Standalone Rust comparator implementation (`not examined` by compilation):** Closures `1a`, `1b`, `2`, `3`, and `4` were prototyped and executed in Python directly over real `lean4export 3.1.0` NDJSON exports; integrating them into a Rust external comparator preserves the same zero-WHNF AST traversal over exported declarations.
- **Negative elaboration fixture excluded from `74`-spec compilation (`known not to apply`):** `tests/corpora/scalar_specs/spec_unknown_ident_rejected/Spec.lean` (`1` of `56` `*Spec*.lean` files in `google/anneal@17a3eb3c`) intentionally fails Lean elaboration with `Unknown identifier y` and therefore has no exported NDJSON.

## Evidence

- Preserved standalone runnable verification artifacts (`2026-12-11`, zero external Python dependencies):
  - [`support/probe_partial_correctness_eval_vacuity.py`](support/probe_partial_correctness_eval_vacuity.py) — compiles the `16`-case (`11` adversarial + `5` honest) Lean `v4.35.0` suite (`CaseA`, `CaseB1`, `CaseB2`, `CaseC1`, `CaseC2`, `CaseD1`, `CaseD2`, `CaseE`, `CaseF1`–`CaseF3`, `CaseH1`–`CaseH5`), verifies `#print axioms` (`0`–`1` axioms `[propext]`, `0` `Classical.choice`, `0` `sorryAx`), exports via `leanexport 3.1.0` (`532` decls), validates via `con-ron --verified` (`rc=0`, `453` accepted decls), and scores all six comparator variants.
  - [`support/RealSafeContractDivergenceProbe.lean`](support/RealSafeContractDivergenceProbe.lean) — standalone Lean `v4.35.0` module importing unmodified `google/anneal@17a3eb3c` `Trusted.MirSemantics`, proving `real_BodySatisfiesSafeContractV2_vacuous_on_loop` and `real_UnitTheoremV2_vacuous_on_loop` (`[propext]` only, `con-ron --verified` `rc=0`, `3,403` accepted decls).
  - [`support/probe_74_spec_partial_correctness_census.py`](support/probe_74_spec_partial_correctness_census.py) — builds `Trusted` libraries for both repositories, compiles and exports all `74` real specs (`19` `google/zerocopy` + `55` `google/anneal`), computes the complete semantic and closure-false-rejection census, and runs `RealSafeContractDivergenceProbe.lean` through `lean` + `leanexport` + `con-ron --verified`.
- Primary upstream source revisions inspected (`2026-12-11`):
  - `leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (`v4.35.0` `lean`, `leanexport 3.1.0`).
  - `leanprover/con-ron@dd8d8218892c871276b1e569d3decbb368bba1b6` (`con-ron --verified`).
  - `google/anneal@17a3eb3c84649d1aefaef29e72c012361132d709`:
    - `trusted/lean/Trusted/MirSemantics.lean` (`:264-359`: `WpSoundnessClaim`, `WpFaultSoundnessClaim`, `ExecSoundnessClaimV2`, `SafeContractSoundnessClaimV2`),
    - `trusted/lean/Trusted/MirSemantics/Boundary.lean` (`:66-99`, `:245-252`, `:334-360`, `:880-905`, `:1048-1102`: `WellFormed[V2]`, `Behavior[V2]`, `Diverges[V2]`, `SatisfiesPost[V2]`, `EffectMaskV2`, `SafeContractV2`, `SatisfiesSafeContractV2`, `BodySatisfiesSafeContractV2`),
    - `trusted/lean/Trusted/MirSemantics/Contract.lean` (`:57-143`: `EffectMask`, `FnContract`, `BodyContractSatisfied`, `ContractPreInhabited`),
    - `trusted/lean/Trusted/MirSemantics/Step/V1Core.lean` (`:787-812, 908-918, 952-1018`: `evalAssertFailure`, `evalCorePanicAbort`, `evalTerminator`),
    - `trusted/lean/Trusted/MirSemantics/Step/CallsTermV2.lean` (`:341-433, 574-636, 785-795, 1580-1610`: `assertMsgMayPanicV2`, `evalSingleFrameUnwindPanicV2`, `evalTerminatorV2`, `propagateUnwindV2`),
    - `trusted/lean/Trusted/Framework.lean` (`:97-109, 150-177, 250-275`: `DisclosedGap`, `NonVacuousEntry`, `EffectMask`, `BodySatisfiesEntry`),
    - `theory/Anneal/Framework/StepWp.lean` (`:139-205`: `wpStepPred`, `wlpStepPred`, `execStepPred`),
    - `theory/Anneal/MirWp/Core.lean` (`:52-89, 451-473`: `wpProg`, `execProg`, `execOutcomeStateV2`, `execProgV2`),
    - All `55` compilable `*Spec*.lean` fixtures under `tests/`, `trusted/cargo-anneal/assets/`, and `tools/anneal-statement/tests/fixtures/` (notably `tests/cargo-anneal/tests/fixtures/profile_v2_panic_abort/{lib.rs,Spec.lean}`, `tests/cargo-anneal/tests/fixtures/mir_wp_stability_api/v2_calls/Spec.lean`, `tests/cargo-anneal/tests/fixtures/profile_v2_alloc/Spec.lean`, `tests/cargo-anneal/tests/fixtures/profile_v2_overflow/GuardedSpec.lean`, `tests/cargo-anneal/tests/fixtures/starnix/proof/{Spec.lean,ExecutionSpec.lean}`, `tests/corpora/spin/{lib.rs,Spec.lean}`, `tests/corpora/scalar_specs/fifty_verified_scalar_fns/Spec.lean`, and `tools/anneal-statement/tests/fixtures/zerocopy_split_at/Spec.lean`).
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`: all `19` specification modules under `zerocopy/proofs/`.

## Revalidation

Run both self-contained probes against any Lean `v4.35.0+` toolchain and checkouts of `google/zerocopy` and `google/anneal`:

```bash
# 1. Run 16-case Lean v4.35.0 + con-ron --verified partial-correctness, panic/unwind,
#    fuel-exhaustion, and Eval-in-Post smuggling probe (~10 s):
python3 -B reports/rust-mir-partial-correctness-eval-vacuity-panic-unwind-and-reachability-witnesses/support/probe_partial_correctness_eval_vacuity.py \
  --toolchain-bin /path/to/lean-v4.35.0/bin \
  --json-out /tmp/reval_eval_vacuity_16.json

# 2. Run 74-spec census (19 zerocopy + 55 anneal) + closure false-rejection benchmark +
#    unmodified Trusted.MirSemantics BodySatisfiesSafeContractV2 divergence-vacuity proof:
python3 -B reports/rust-mir-partial-correctness-eval-vacuity-panic-unwind-and-reachability-witnesses/support/probe_74_spec_partial_correctness_census.py \
  --toolchain-bin /path/to/lean-v4.35.0/bin \
  --zerocopy-repo /path/to/zerocopy \
  --anneal-repo /path/to/anneal \
  --json-out /tmp/reval_census_74.json
```

(Pass `--lean-runner /path/to/wrapper` to bound Lean CPU/RAM if desired.) When `google/anneal` modifies `SatisfiesSafeContractV2` / `BodySatisfiesSafeContractV2` in `Trusted/MirSemantics/Boundary.lean` to require `¬ DivergesV2`, `support/RealSafeContractDivergenceProbe.lean` will immediately fail to compile — serving as an exact one-file regression check that the divergence-vacuity hole has been closed. When new specs are added to `google/zerocopy` or `google/anneal`, re-run probe 2 to verify whether any new spec uses bare `SatisfiesPostV2`, `noUnwind := false`, `wlpStepPred`, or multi-call hyperproperties requiring extended envelope peeling.
