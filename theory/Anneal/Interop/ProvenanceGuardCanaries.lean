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
public import Anneal.Interop.ProvenanceGuard

public section

/-!
# Provenance Guard Canaries (`Anneal.Interop.ProvenanceGuardCanaries`)

Non-re-exported `rfl` positive and negative control suite for
`Anneal.Interop.ProvenanceGuard` (following the `Anneal.Interop.Canaries`
convention so demo fixtures stay out of the `Anneal.Interop` umbrella):

- Unlisted-adapter and arbitrary-digest Pathway 1 rejections (`tlc`, `tlc2`,
  `apalache`, `spin`, `stateright`/`anneal-xfv-tla`, unindexed receipt);
- Self-declared string spoofing, Cargo/nextest runner-override, compilation,
  manifest, and feature-flag bypasses (`--config`, `--no-run`, `--list`,
  `--manifest-path`, `-F`/`--features`, `--target`, `--all-targets`, etc.);
- Kani non-verifying subcommands (`list`, `help`, `playback`, `autoharness`),
  `--no-codegen`, `--unstable` / `-Z` bypasses, and check-disabling flags;
- Runner-attested `AdapterId`, `implSpecDigest`, `executedProperties`,
  `coverage`, `trustedComponents`, `exploredStates`, `stateProjection`,
  `nonVacuity`, `clausesUnchecked`, `sources`, `envSanitized`, and
  `buildStateFresh` binding checks;
- Pathway 2 kernel-receipt store integrity, scope allowlist, stale-source,
  sampled-upgrade, and `stateright` `.universal` ceiling controls across both
  pathways and `modelOnly`.
-/

namespace Anneal.Interop.ProvenanceCanaries

@[expose] def staterightAid : AdapterId :=
  { toolName := "stateright", adapterBase := "anneal-xfv-stateright" }
@[expose] def kaniAid : AdapterId :=
  { toolName := "kani", adapterBase := "anneal-evidence-kani" }
@[expose] def proptestAid : AdapterId :=
  { toolName := "proptest", adapterBase := "anneal-evidence-proptest" }
@[expose] def runtimeChecksAid : AdapterId :=
  { toolName := "runtime_checks", adapterBase := "anneal-evidence-runtime-checks" }

@[expose] def implDigest : Nat := 101
@[expose] def modelDigest : Nat := 202
@[expose] def srBinDigest : Nat := 301
@[expose] def kaniBinDigest : Nat := 302
@[expose] def goodReceiptDigest : Nat := 401
@[expose] def tamperedReceiptDigest : Nat := 402
@[expose] def unaudReceiptDigest : Nat := 403
@[expose] def incReceiptDigest : Nat := 404
@[expose] def allSafetyReceiptDigest : Nat := 405
@[expose] def srcList : List (String × Nat) := [("src/proto.rs", 555)]
@[expose] def staleSrcList : List (String × Nat) := [("src/proto.rs", 777)]

@[expose] def demoPolicy : ProvenancePolicy Nat where
  trustedAdapterDigests :=
    [ (srBinDigest, { toolName := "stateright", adapterBase := "anneal-xfv-stateright" })
    , (kaniBinDigest, { toolName := "kani", adapterBase := "anneal-evidence-kani" })
    ]

@[expose] def mkSummary (dig : Nat) (tgt : TargetKind) (disc : Bool) : EvidenceSummary Nat where
  specDigest := dig
  property := "SafetyInv"
  coverage := .exhaustiveWithin [("N", 4)]
  trustedComponents := [1]
  target := tgt
  link := .sameSpec dig
  nonVacuity := { habitation := true, discrimination := disc }
  clausesUnchecked := []

@[expose] def mkImplRec (tool adapter : String) (cmd : List String)
    (proj : StateProjectionMode) (recDig : Option Nat) : ProvenanceRecord Nat where
  summary := mkSummary implDigest .implementation true
  adapter := { toolName := tool, adapterBase := adapter }
  stateProjection := proj
  exploredStates := some 64
  sources := srcList
  reproduceCmd := cmd
  refinementReceiptDigest := recDig

@[expose] def mkModelUpRec (tool adapter : String) (cmd : List String)
    (srcs : List (String × Nat)) (recDig : Nat) : ProvenanceRecord Nat where
  summary := mkSummary modelDigest .implementation true
  adapter := { toolName := tool, adapterBase := adapter }
  stateProjection := .none
  exploredStates := some 64
  sources := srcs
  reproduceCmd := cmd
  refinementReceiptDigest := some recDig

@[expose] def mkNoDiscImplRec : ProvenanceRecord Nat where
  summary := mkSummary implDigest .implementation false
  adapter := { toolName := "stateright", adapterBase := "anneal-xfv-stateright" }
  stateProjection := .inCrateView
  exploredStates := some 64
  sources := srcList
  reproduceCmd := ["cargo", "test"]
  refinementReceiptDigest := none

@[expose] def goodReceipt : KernelReceiptEntry Nat where
  receiptDigest := goodReceiptDigest
  computedRawDigest := goodReceiptDigest
  auditVerified := true
  outcome := .pass
  implSpecDigest := implDigest
  modelSpecDigest := modelDigest
  sources := srcList
  scope := .properties ["SafetyInv"]
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def demoStore : List (KernelReceiptEntry Nat) :=
  [ goodReceipt
  , { goodReceipt with
      receiptDigest := tamperedReceiptDigest
      computedRawDigest := 999 }
  , { goodReceipt with
      receiptDigest := unaudReceiptDigest
      computedRawDigest := unaudReceiptDigest
      auditVerified := false }
  , { goodReceipt with
      receiptDigest := incReceiptDigest
      computedRawDigest := incReceiptDigest
      outcome := .incomplete }
  , { goodReceipt with
      receiptDigest := allSafetyReceiptDigest
      computedRawDigest := allSafetyReceiptDigest
      scope := .allSafetyInvariants modelDigest
      clausesUnchecked := [] }
  ]

@[expose] def defaultCov : Coverage := .exhaustiveWithin [("N", 4)]
@[expose] def defaultStates : Option Nat := some 64
@[expose] def defaultNonVac : NonVacuity := { habitation := true, discrimination := true }

@[expose] def mkRun (cmd : List String)
    (cov : Coverage := defaultCov) (states : Option Nat := defaultStates)
    (proj : StateProjectionMode := .inCrateView) :
    RunnerRunAttestation Nat where
  implSpecDigest := implDigest
  executedCmd := cmd
  executedProperties := ["SafetyInv"]
  coverage := cov
  trustedComponents := [1]
  exploredStates := states
  stateProjection := proj
  nonVacuity := defaultNonVac
  clausesUnchecked := []
  sources := srcList
  envSanitized := true
  buildStateFresh := true

@[expose] def mkDigestProv (dig : Nat) (cmd : List String)
    (cov : Coverage := defaultCov) (states : Option Nat := defaultStates) :
    RunnerProvenance Nat :=
  let proj := if dig == srBinDigest then .inCrateView else .none
  .adapterDigest dig (mkRun cmd cov states proj)

@[expose] def mkReplayProv (aid : AdapterId) (cmd : List String)
    (cov : Coverage := defaultCov) (states : Option Nat := defaultStates) :
    RunnerProvenance Nat :=
  let proj := if strEq aid.toolName "stateright" then .inCrateView else .none
  .verifiedReplay aid (mkRun cmd cov states proj) .reproduced

-- All 6 unlisted-adapter / arbitrary-digest bypasses fail closed (`none`).
theorem canary_reject_tlc_impl :
    admitProvenanceClaim demoPolicy
      (mkReplayProv { toolName := "tlc", adapterBase := "anneal-evidence-tlc" }
        ["cargo", "test"]) demoStore
      (mkImplRec "tlc" "anneal-evidence-tlc" ["cargo", "test"] .none none) implDigest true = none := rfl

theorem canary_reject_tlc2_impl :
    admitProvenanceClaim demoPolicy
      (mkReplayProv { toolName := "tlc2", adapterBase := "anneal-evidence-tlc2" }
        ["cargo", "test"]) demoStore
      (mkImplRec "tlc2" "anneal-evidence-tlc2" ["cargo", "test"] .none none) implDigest true = none := rfl

theorem canary_reject_apalache_impl :
    admitProvenanceClaim demoPolicy
      (mkReplayProv { toolName := "apalache", adapterBase := "anneal-evidence-apalache" }
        ["cargo", "test"]) demoStore
      (mkImplRec "apalache" "anneal-evidence-apalache" ["cargo", "test"] .none none) implDigest true = none := rfl

theorem canary_reject_spin_impl :
    admitProvenanceClaim demoPolicy
      (mkReplayProv { toolName := "spin", adapterBase := "anneal-evidence-spin" }
        ["cargo", "test"]) demoStore
      (mkImplRec "spin" "anneal-evidence-spin" ["cargo", "test"] .none none) implDigest true = none := rfl

theorem canary_reject_stateright_tla_adapter_impl :
    admitProvenanceClaim demoPolicy
      (mkReplayProv { toolName := "stateright", adapterBase := "anneal-xfv-tla" }
        ["cargo", "test"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-tla" ["cargo", "test"] .inCrateView none) implDigest true = none := rfl

theorem canary_reject_unindexed_receipt_digest :
    admitProvenanceClaim demoPolicy .none demoStore
      (mkModelUpRec "tlc" "anneal-evidence-tlc" ["tlc", "P.tla"] srcList 9999)
      implDigest true = none := rfl

-- Self-declared string spoofing (unscrubbed, scrubbed, forged cmd w/o
-- provenance, and Cargo `--config` runner override) all fail closed.
theorem canary_reject_spoof_unscrubbed_reproduce :
    admitProvenanceClaim demoPolicy (mkDigestProv srBinDigest ["tlc", "P.tla"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright" ["tlc", "P.tla"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_spoof_scrubbed_reproduce :
    admitProvenanceClaim demoPolicy (mkDigestProv srBinDigest []) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright" [] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_spoof_self_declared_none :
    admitProvenanceClaim demoPolicy .none demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright" ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_cargo_config_override :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "--config", "runner=tlc"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--config", "runner=tlc"] .inCrateView none)
      implDigest true = none := rfl

-- Pathway 1 positive controls (adapterDigest and verifiedReplay).
theorem canary_accept_stateright_adapter_digest :
    admitProvenanceClaim demoPolicy (mkDigestProv srBinDigest ["cargo", "test"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright" ["cargo", "test"] .inCrateView none)
      implDigest true = some .allowlistedAdapter := rfl

theorem canary_accept_stateright_verified_replay :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "--offline"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright" ["cargo", "test", "--offline"]
        .inCrateView none)
      implDigest true = some .allowlistedAdapter := rfl

-- Pathway 2 positive and adversarial negative controls.
theorem canary_accept_tlc_verified_kernel_receipt :
    admitProvenanceClaim demoPolicy .none demoStore
      (mkModelUpRec "tlc" "anneal-evidence-tlc" ["tlc", "P.tla"] srcList goodReceiptDigest)
      implDigest true =
        some (.kernelRefinementReceipt implDigest .unauthenticatedUpstream) := rfl

theorem canary_reject_tampered_receipt :
    admitProvenanceClaim demoPolicy .none demoStore
      (mkModelUpRec "tlc" "anneal-evidence-tlc" ["tlc", "P.tla"] srcList tamperedReceiptDigest)
      implDigest true = none := rfl

theorem canary_reject_unaudited_receipt :
    admitProvenanceClaim demoPolicy .none demoStore
      (mkModelUpRec "tlc" "anneal-evidence-tlc" ["tlc", "P.tla"] srcList unaudReceiptDigest)
      implDigest true = none := rfl

theorem canary_reject_incomplete_receipt :
    admitProvenanceClaim demoPolicy .none demoStore
      (mkModelUpRec "tlc" "anneal-evidence-tlc" ["tlc", "P.tla"] srcList incReceiptDigest)
      implDigest true = none := rfl

theorem canary_reject_stale_sources_receipt :
    admitProvenanceClaim demoPolicy .none demoStore
      (mkModelUpRec "tlc" "anneal-evidence-tlc" ["tlc", "P.tla"] staleSrcList goodReceiptDigest)
      implDigest true = none := rfl

theorem canary_reject_missing_discrimination :
    admitProvenanceClaim demoPolicy (mkDigestProv srBinDigest ["cargo", "test"]) demoStore
      mkNoDiscImplRec implDigest true = none := rfl

@[expose] def mkKernelImpersonationRec : ProvenanceRecord Nat where
  summary :=
    { specDigest := implDigest
      property := "SafetyInv"
      coverage := .universal
      trustedComponents := [leanKernelId]
      target := .implementation
      link := .sameSpec implDigest
      nonVacuity := { habitation := true, discrimination := true }
      clausesUnchecked := [] }
  adapter := { toolName := "kani", adapterBase := "anneal-evidence-kani" }
  stateProjection := .none
  exploredStates := some 64
  sources := srcList
  reproduceCmd := ["cargo", "kani", "--exact"]
  refinementReceiptDigest := none

@[expose] def mkModelZeroStatesRec : ProvenanceRecord Nat where
  summary := mkSummary modelDigest .modelOnly true
  adapter := { toolName := "tlc", adapterBase := "anneal-evidence-tlc" }
  stateProjection := .none
  exploredStates := some 0
  sources := srcList
  reproduceCmd := ["tlc", "P.tla"]
  refinementReceiptDigest := none

theorem canary_reject_kernel_impersonation :
    admitProvenanceClaim demoPolicy
      (.adapterDigest kaniBinDigest
        { mkRun ["cargo", "kani", "--exact"] .universal defaultStates .none with
          trustedComponents := [leanKernelId] })
      demoStore
      mkKernelImpersonationRec implDigest true = none := rfl

theorem canary_reject_manifest_drive_letter_split :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "test", "--manifest-path", "C:/evil/Cargo.toml"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--manifest-path", "C:/evil/Cargo.toml"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_manifest_drive_letter_inline :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "test", "--manifest-path=C:/evil/Cargo.toml"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--manifest-path=C:/evil/Cargo.toml"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_manifest_leading_dash :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "test", "--manifest-path", "--no-run"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--manifest-path", "--no-run"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_model_only_zero_explored_states :
    admitProvenanceClaim demoPolicy .none demoStore
      mkModelZeroStatesRec implDigest true = none := rfl

theorem canary_reject_standalone_unlisted_verified_replay :
    verifyAdapterProvenance demoPolicy
      { toolName := "stateright", adapterBase := "anneal-xfv-tla" }
      implDigest "SafetyInv" defaultCov [1] defaultStates .inCrateView
      defaultNonVac [] ["cargo", "test"] srcList
      (mkReplayProv { toolName := "stateright", adapterBase := "anneal-xfv-tla" }
        ["cargo", "test"]) = false := rfl

-- Nextest metadata/config/remap, test-filtering, Kani soundness-weakening
-- flags, and sampled-only (`proptest`/`runtime_checks`) coverage escalation
-- all fail closed (`none`).
theorem canary_reject_nextest_binaries_metadata :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "nextest", "run", "--binaries-metadata", "m.json"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "--binaries-metadata", "m.json"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_nextest_cargo_metadata :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "nextest", "run", "--cargo-metadata=m.json"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "--cargo-metadata=m.json"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_nextest_tool_config_file :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "nextest", "run", "--tool-config-file", "t.toml"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "--tool-config-file", "t.toml"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_nextest_workspace_remap :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "nextest", "run", "--workspace-remap", "/tmp/x"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "--workspace-remap", "/tmp/x"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_nextest_target_dir_remap :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "nextest", "run", "--target-dir-remap=/tmp/t"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "--target-dir-remap=/tmp/t"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_cargo_test_ignored :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "--ignored"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--ignored"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_kani_cbmc_args :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "--cbmc-args", "--no-assertions"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--cbmc-args", "--no-assertions"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_enable_unstable :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "--enable-unstable"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--enable-unstable"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_no_overflow_checks :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "--no-overflow-checks"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--no-overflow-checks"] .none none)
      implDigest true = none := rfl

theorem canary_reject_proptest_claiming_exhaustive :
    admitProvenanceClaim demoPolicy
      (mkReplayProv proptestAid ["cargo", "test"]) demoStore
      (mkImplRec "proptest" "anneal-evidence-proptest" ["cargo", "test"] .none none)
      implDigest true = none := rfl

theorem canary_reject_runtime_checks_claiming_universal :
    admitProvenanceClaim demoPolicy
      (mkReplayProv runtimeChecksAid ["cargo", "test"] .universal) demoStore
      { mkImplRec "runtime_checks" "anneal-evidence-runtime-checks" ["cargo", "test"] .none none with
        summary :=
          { mkSummary implDigest .implementation true with coverage := .universal } }
      implDigest true = none := rfl

-- Pathway 2 wrong `expectedImplSpec` over identical `sources`, plus `--bench`,
-- `--benches`, nextest `--partition`, and Kani `--ignore-global-asm` fail
-- closed (`none`).
theorem canary_reject_wrong_impl_spec_digest_receipt :
    admitProvenanceClaim demoPolicy .none demoStore
      (mkModelUpRec "tlc" "anneal-evidence-tlc" ["tlc", "P.tla"] srcList goodReceiptDigest)
      999 true = none := rfl

theorem canary_reject_cargo_bench :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "--", "--bench"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--", "--bench"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_cargo_benches :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "--benches"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--benches"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_nextest_partition :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "nextest", "run", "--partition", "count:1/2"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "--partition", "count:1/2"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_kani_ignore_global_asm :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "--ignore-global-asm"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--ignore-global-asm"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_prove_safety_only :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "--prove-safety-only"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--prove-safety-only"] .none none)
      implDigest true = none := rfl

theorem canary_reject_pathway1_wrong_impl_spec :
    admitProvenanceClaim demoPolicy (mkDigestProv srBinDigest ["cargo", "test"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright" ["cargo", "test"] .inCrateView none)
      999 true = none := rfl

-- Kani `--no-codegen`, positional subcommands (`list`, `help`, `playback`,
-- `autoharness`, `verify-std`, `setup`, `assess`, or unknown), `--unstable` /
-- `--unstable=<feature>` long alias for `-Z`, `verifiedReplay` adapter
-- relabeling, zero-test replay, unsanitized environments, and source-closure
-- mismatches all fail closed.
theorem canary_accept_kani_allowed_z_flags :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid
        ["cargo", "kani", "-Z", "valid-value-checks", "-Z", "uninit-checks"])
      demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "-Z", "valid-value-checks", "-Z", "uninit-checks"]
        .none none)
      implDigest true = some .allowlistedAdapter := rfl

theorem canary_reject_kani_unstable_options_split :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid
        ["cargo", "kani", "-Z", "unstable-options", "--unlisted-flag"])
      demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "-Z", "unstable-options", "--unlisted-flag"]
        .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_unstable_options_inline :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid
        ["cargo", "kani", "-Zunstable-options"])
      demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "-Zunstable-options"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_function_contracts_split :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid
        ["cargo", "kani", "-Z", "function-contracts"])
      demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "-Z", "function-contracts"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_function_contracts_inline :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid
        ["cargo", "kani", "-Zfunction-contracts"])
      demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "-Zfunction-contracts"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_no_codegen :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid
        ["cargo", "kani", "--no-codegen"])
      demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--no-codegen"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_subcmd_list :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "list"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani" ["cargo", "kani", "list"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_subcmd_help :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "help"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani" ["cargo", "kani", "help"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_subcmd_playback :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "playback"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani" ["cargo", "kani", "playback"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_subcmd_autoharness :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "autoharness"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani" ["cargo", "kani", "autoharness"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_subcmd_autoharness_after_flag :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "--tests", "autoharness"])
      demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--tests", "autoharness"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_subcmd_verify_std :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "verify-std", "std"])
      demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "verify-std", "std"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_subcmd_setup :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "setup"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani" ["cargo", "kani", "setup"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_subcmd_assess :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "assess"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani" ["cargo", "kani", "assess"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_subcmd_unknown :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "future-subcmd"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "future-subcmd"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_future_subcmd_after_flag :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "--tests", "future-subcmd"])
      demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--tests", "future-subcmd"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_unstable_split :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "--unstable", "stubbing"])
      demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--unstable", "stubbing"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_unstable_inline :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "--unstable=stubbing"])
      demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--unstable=stubbing"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_unstable_allowlisted_name :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid
        ["cargo", "kani", "--unstable=uninit-checks"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--unstable=uninit-checks"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_z_stubbing :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "-Z", "stubbing"])
      demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "-Z", "stubbing"] .none none)
      implDigest true = none := rfl

theorem canary_reject_proptest_relabeling_as_stateright :
    admitProvenanceClaim demoPolicy
      (.verifiedReplay proptestAid
        (mkRun ["cargo", "test"] defaultCov defaultStates .inCrateView)
        .reproduced) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_runtime_checks_relabeling_as_stateright :
    admitProvenanceClaim demoPolicy
      (.verifiedReplay runtimeChecksAid
        (mkRun ["cargo", "test"] defaultCov defaultStates .inCrateView)
        .reproduced) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_unlisted_attested_relabeling_as_stateright :
    admitProvenanceClaim demoPolicy
      (.verifiedReplay { toolName := "tlc", adapterBase := "anneal-evidence-tlc" }
        (mkRun ["cargo", "test"] defaultCov defaultStates .inCrateView)
        .reproduced) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_verified_replay_zero_tests :
    admitProvenanceClaim demoPolicy
      (.verifiedReplay staterightAid
        { mkRun ["cargo", "test", "no_such_test"] with executedProperties := [] }
        .reproduced) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "no_such_test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_pathway1_unsanitized_env_replay :
    admitProvenanceClaim demoPolicy
      (.verifiedReplay staterightAid
        { mkRun ["cargo", "test"] with envSanitized := false } .reproduced)
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_pathway1_unsanitized_env_digest :
    admitProvenanceClaim demoPolicy
      (.adapterDigest srBinDigest
        { mkRun ["cargo", "test"] with envSanitized := false })
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_pathway1_mismatched_sources_replay :
    admitProvenanceClaim demoPolicy
      (.verifiedReplay staterightAid
        { mkRun ["cargo", "test"] with sources := staleSrcList } .reproduced)
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_pathway1_mismatched_sources_digest :
    admitProvenanceClaim demoPolicy
      (.adapterDigest srBinDigest
        { mkRun ["cargo", "test"] with sources := staleSrcList })
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

-- Kani `--solver` override, deny-listed Kani subcommand after flags,
-- `adapterDigest` command mismatch and zero-test execution, and Cargo/nextest
-- check-weakening flags (`--release`, `-r`, `--profile`, `--retries`) all fail
-- closed.
theorem canary_reject_kani_solver_bin_split :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "--solver", "bin=./fake"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--solver", "bin=./fake"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_solver_bin_inline :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "--solver=bin=./fake"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--solver=bin=./fake"] .none none)
      implDigest true = none := rfl

theorem canary_reject_kani_subcmd_setup_after_flag :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid ["cargo", "kani", "--tests", "setup"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--tests", "setup"] .none none)
      implDigest true = none := rfl

-- Isolate `listStrEq run.executedCmd recCmd`: both commands are allowlisted,
-- so rejection comes solely from the runner/record argv mismatch.
theorem canary_reject_adapter_digest_mismatched_exec_cmd :
    admitProvenanceClaim demoPolicy
      (.adapterDigest srBinDigest (mkRun ["cargo", "test", "--offline"]))
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_verified_replay_mismatched_exec_cmd :
    admitProvenanceClaim demoPolicy
      (.verifiedReplay staterightAid
        (mkRun ["cargo", "test", "--offline"]) .reproduced)
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_adapter_digest_disallowed_exec_cmd :
    admitProvenanceClaim demoPolicy
      (.adapterDigest srBinDigest (mkRun ["cargo", "test", "--no-run"]))
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_adapter_digest_zero_tests :
    admitProvenanceClaim demoPolicy
      (.adapterDigest srBinDigest
        { mkRun ["cargo", "test", "no_such_test"] with executedProperties := [] })
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "no_such_test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_cargo_release_flag :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "--release"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--release"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_cargo_release_short_flag :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "-r"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "-r"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_cargo_profile_flag :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "--profile", "release"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--profile", "release"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_cargo_profile_inline :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "--profile=release"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--profile=release"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_nextest_retries_split :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "nextest", "run", "--retries", "3"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "--retries", "3"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_nextest_retries_inline :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "nextest", "run", "--retries=3"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "--retries=3"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_nextest_cargo_profile_split :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "nextest", "run", "--cargo-profile", "release"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "--cargo-profile", "release"]
        .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_nextest_cargo_profile_inline :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "nextest", "run", "--cargo-profile=release"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "--cargo-profile=release"]
        .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_nextest_profile_short_split :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "nextest", "run", "-P", "ci"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "-P", "ci"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_nextest_profile_short_bundled :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "nextest", "run", "-Pci"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "-Pci"] .inCrateView none)
      implDigest true = none := rfl

-- Pathway 2 `.allSafetyInvariants` fails closed so non-safety (e.g. liveness)
-- properties cannot piggyback on a safety-only refinement receipt.
theorem canary_reject_all_safety_invariants_liveness_property :
    admitProvenanceClaim demoPolicy .none demoStore
      { mkModelUpRec "tlc" "anneal-evidence-tlc" ["tlc", "P.tla"] srcList
          allSafetyReceiptDigest with
        summary :=
          { mkSummary modelDigest .implementation true with
            property := "EventuallyResponds" } }
      implDigest true = none := rfl

-- Nextest execution wrappers (`--debugger`, `--tracer`) fail closed, and
-- positive controls confirm plain `cargo nextest run`, sampled `proptest` /
-- `runtime_checks`, and safe relative `--manifest-path` are accepted.
theorem canary_reject_nextest_debugger_split :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "nextest", "run", "--debugger", "./fake", "some_test"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "--debugger", "./fake", "some_test"]
        .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_nextest_debugger_inline :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "nextest", "run", "--debugger=./fake", "some_test"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "--debugger=./fake", "some_test"]
        .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_nextest_tracer_split :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "nextest", "run", "--tracer", "./fake", "some_test"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "--tracer", "./fake", "some_test"]
        .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_nextest_tracer_inline :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "nextest", "run", "--tracer=./fake", "some_test"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "--tracer=./fake", "some_test"]
        .inCrateView none)
      implDigest true = none := rfl

theorem canary_accept_stateright_nextest_run :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "nextest", "run"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run"] .inCrateView none)
      implDigest true = some .allowlistedAdapter := rfl

theorem canary_accept_proptest_sampled :
    admitProvenanceClaim demoPolicy
      (mkReplayProv proptestAid ["cargo", "test"]
        (.sampled .fuzzOnly [("cases", 256)])) demoStore
      { mkImplRec "proptest" "anneal-evidence-proptest"
          ["cargo", "test"] .none none with
        summary :=
          { mkSummary implDigest .implementation true with
            coverage := .sampled .fuzzOnly [("cases", 256)] } }
      implDigest true = some .allowlistedAdapter := rfl

theorem canary_accept_runtime_checks_sampled :
    admitProvenanceClaim demoPolicy
      (mkReplayProv runtimeChecksAid ["cargo", "test"]
        (.sampled .runtimeCheck [])) demoStore
      { mkImplRec "runtime_checks" "anneal-evidence-runtime-checks"
          ["cargo", "test"] .none none with
        summary :=
          { mkSummary implDigest .implementation true with
            coverage := .sampled .runtimeCheck [] } }
      implDigest true = some .allowlistedAdapter := rfl

theorem canary_accept_safe_relative_manifest_path_split :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "test", "--manifest-path", "crates/x/Cargo.toml"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--manifest-path", "crates/x/Cargo.toml"]
        .inCrateView none)
      implDigest true = some .allowlistedAdapter := rfl

theorem canary_accept_safe_relative_manifest_path_inline :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "test", "--manifest-path=crates/x/Cargo.toml"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--manifest-path=crates/x/Cargo.toml"]
        .inCrateView none)
      implDigest true = some .allowlistedAdapter := rfl

-- Cargo/nextest `--target-dir` artifact-substitution overrides fail closed.
theorem canary_reject_cargo_target_dir_split :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "test", "--target-dir", "/tmp/prebaked"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--target-dir", "/tmp/prebaked"]
        .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_cargo_target_dir_inline :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "nextest", "run", "--target-dir=/tmp/prebaked"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "nextest", "run", "--target-dir=/tmp/prebaked"]
        .inCrateView none)
      implDigest true = none := rfl

-- Runner-attested `executedProperties` binding rejects subset-selection runs
-- that omit `rec.summary.property` (e.g. `--harness trivial --exact`) and
-- accepts runs that executed the claimed property.
theorem canary_reject_kani_wrong_harness_property :
    admitProvenanceClaim demoPolicy
      (.verifiedReplay kaniAid
        { mkRun ["cargo", "kani", "--harness", "trivial", "--exact"]
            defaultCov defaultStates .none with
          executedProperties := ["trivial"] } .reproduced) demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--harness", "trivial", "--exact"] .none none)
      implDigest true = none := rfl

theorem canary_reject_adapter_digest_wrong_harness_property :
    admitProvenanceClaim demoPolicy
      (.adapterDigest kaniBinDigest
        { mkRun ["cargo", "kani", "--harness", "trivial", "--exact"]
            defaultCov defaultStates .none with
          executedProperties := ["trivial"] }) demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--harness", "trivial", "--exact"] .none none)
      implDigest true = none := rfl

theorem canary_accept_kani_matching_harness_property :
    admitProvenanceClaim demoPolicy
      (mkReplayProv kaniAid
        ["cargo", "kani", "--harness", "SafetyInv", "--exact"])
      demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--harness", "SafetyInv", "--exact"] .none none)
      implDigest true = some .allowlistedAdapter := rfl

-- Finite-state `stateright` `.universal` ceiling and Pathway 1 runner-attested
-- `coverage` / `exploredStates` binding all fail closed on escalation.
theorem canary_reject_stateright_claiming_universal :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test"] .universal) demoStore
      { mkImplRec "stateright" "anneal-xfv-stateright"
          ["cargo", "test"] .inCrateView none with
        summary :=
          { mkSummary implDigest .implementation true with
            coverage := .universal } }
      implDigest true = none := rfl

theorem canary_reject_pathway1_coverage_escalation_replay :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test"]
        (.exhaustiveWithin [("N", 2)])) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_pathway1_coverage_escalation_digest :
    admitProvenanceClaim demoPolicy
      (mkDigestProv kaniBinDigest ["cargo", "kani", "--exact"]
        (.exhaustiveWithin [("N", 2)])) demoStore
      { mkImplRec "kani" "anneal-evidence-kani"
          ["cargo", "kani", "--exact"] .none none with
        summary :=
          { mkSummary implDigest .implementation true with
            coverage := .universal } }
      implDigest true = none := rfl

theorem canary_reject_pathway1_explored_states_mismatch :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test"] defaultCov (some 16))
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

-- Feature-selection, `--all-targets`, `--target`, and unattested Pathway 1
-- `nonVacuity` / `clausesUnchecked` claims all fail closed.
theorem canary_reject_cargo_features_split :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "--features", "skip-checks"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--features", "skip-checks"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_cargo_features_inline :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "--features=skip-checks"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--features=skip-checks"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_cargo_features_short_split :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "-F", "skip-checks"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "-F", "skip-checks"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_cargo_features_short_bundled :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "-Fskip-checks"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "-Fskip-checks"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_cargo_all_features :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "--all-features"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--all-features"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_cargo_no_default_features :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "--no-default-features"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--no-default-features"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_cargo_all_targets :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test", "--all-targets"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--all-targets"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_cargo_target_override :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid
        ["cargo", "test", "--target", "x86_64-unknown-none"])
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test", "--target", "x86_64-unknown-none"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_pathway1_unattested_nonvacuity :
    admitProvenanceClaim demoPolicy
      (.verifiedReplay staterightAid
        { mkRun ["cargo", "test"] with
          nonVacuity := { habitation := true, discrimination := false } }
        .reproduced) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_pathway1_undisclosed_clauses_unchecked :
    admitProvenanceClaim demoPolicy
      (.adapterDigest srBinDigest
        { mkRun ["cargo", "test"] with
          clausesUnchecked := [("post", "skipped")] }) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

-- Pathway 1 runner-attested `stateProjection` binding and invalid projection
-- modes (`shadowWrapper` relabeled as `inCrateView`, `modelViewTrait`, and
-- `stateright` with `.none`) all fail closed.
theorem canary_reject_shadow_wrapper_relabeled_as_in_crate_view :
    admitProvenanceClaim demoPolicy
      (.verifiedReplay staterightAid
        (mkRun ["cargo", "test"] defaultCov defaultStates .shadowWrapper)
        .reproduced) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_model_view_trait_projection :
    admitProvenanceClaim demoPolicy
      (.verifiedReplay staterightAid
        (mkRun ["cargo", "test"] defaultCov defaultStates .modelViewTrait)
        .reproduced) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .modelViewTrait none)
      implDigest true = none := rfl

theorem canary_reject_stateright_none_projection :
    admitProvenanceClaim demoPolicy
      (.verifiedReplay staterightAid
        (mkRun ["cargo", "test"] defaultCov defaultStates .none)
        .reproduced) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .none none)
      implDigest true = none := rfl

-- Pathway 1 cross-spec relabeling: a genuine passing run whose runner-attested
-- `implSpecDigest` is `implDigest` cannot be relabeled as evidence for a
-- different `expectedImplSpec` (even when `rec.summary.specDigest` and `.link`
-- are rewritten to match `999`).
theorem canary_reject_pathway1_relabeled_impl_spec_replay :
    admitProvenanceClaim demoPolicy
      (mkReplayProv staterightAid ["cargo", "test"]) demoStore
      { mkImplRec "stateright" "anneal-xfv-stateright"
          ["cargo", "test"] .inCrateView none with
        summary := mkSummary 999 .implementation true }
      999 true = none := rfl

theorem canary_reject_pathway1_relabeled_impl_spec_digest :
    admitProvenanceClaim demoPolicy
      (mkDigestProv srBinDigest ["cargo", "test"]) demoStore
      { mkImplRec "stateright" "anneal-xfv-stateright"
          ["cargo", "test"] .inCrateView none with
        summary := mkSummary 999 .implementation true }
      999 true = none := rfl

-- Finite-state `stateright` `.universal` ceiling applies across `modelOnly`
-- and Pathway 2 (`kernelRefinementReceipt`), not only Pathway 1.
theorem canary_reject_stateright_universal_model_only :
    admitProvenanceClaim demoPolicy .none demoStore
      { mkImplRec "stateright" "anneal-xfv-stateright"
          ["cargo", "test"] .inCrateView none with
        summary := { mkSummary modelDigest .modelOnly true with
          coverage := .universal } }
      implDigest true = none := rfl

theorem canary_reject_stateright_universal_pathway2_receipt :
    admitProvenanceClaim demoPolicy .none demoStore
      { mkModelUpRec "stateright" "anneal-xfv-stateright"
          ["cargo", "test"] srcList goodReceiptDigest with
        summary := { mkSummary modelDigest .implementation true with
          coverage := .universal } }
      implDigest true = none := rfl

-- Pathway 1 non-fresh build state (pre-populated `target/` or unverified
-- dependency caches) fails closed on both `verifiedReplay` and `adapterDigest`.
theorem canary_reject_stale_build_state_replay :
    admitProvenanceClaim demoPolicy
      (.verifiedReplay staterightAid
        { mkRun ["cargo", "test"] with buildStateFresh := false } .reproduced)
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_stale_build_state_digest :
    admitProvenanceClaim demoPolicy
      (.adapterDigest srBinDigest
        { mkRun ["cargo", "test"] with buildStateFresh := false })
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

-- Duplicate binary digests in `ProvenancePolicy` fail closed via
-- `policyWellFormed` (preventing list-order shadowing between adapters).
theorem canary_reject_duplicate_policy_digest :
    admitProvenanceClaim
      { trustedAdapterDigests :=
          [ (srBinDigest, staterightAid)
          , (srBinDigest, proptestAid)
          ] }
      (mkDigestProv srBinDigest ["cargo", "test"]) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

-- Pathway 1 mis-declared `trustedComponents` (record under-reports the
-- runner-attested trust set) fails closed on `verifiedReplay`/`adapterDigest`.
theorem canary_reject_pathway1_misdeclared_trust_replay :
    admitProvenanceClaim demoPolicy
      (.verifiedReplay staterightAid
        { mkRun ["cargo", "test"] with trustedComponents := [1, 2] }
        .reproduced)
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

theorem canary_reject_pathway1_misdeclared_trust_digest :
    admitProvenanceClaim demoPolicy
      (.adapterDigest srBinDigest
        { mkRun ["cargo", "test"] with trustedComponents := [1, 2] })
      demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

-- Pathway 2 receipt binding negative controls: wrong property scope, wrong
-- `modelSpecDigest`, undisclosed receipt `clausesUnchecked`, and degenerate
-- `implSpecDigest == modelSpecDigest` all fail closed.
theorem canary_reject_receipt_wrong_property_scope :
    admitProvenanceClaim demoPolicy .none
      [{ goodReceipt with scope := .properties ["OtherInv"] }]
      (mkModelUpRec "tlc" "anneal-evidence-tlc" ["tlc", "P.tla"] srcList
        goodReceiptDigest)
      implDigest true = none := rfl

theorem canary_reject_receipt_wrong_model_spec_digest :
    admitProvenanceClaim demoPolicy .none
      [{ goodReceipt with modelSpecDigest := 888 }]
      (mkModelUpRec "tlc" "anneal-evidence-tlc" ["tlc", "P.tla"] srcList
        goodReceiptDigest)
      implDigest true = none := rfl

theorem canary_reject_receipt_undisclosed_clauses :
    admitProvenanceClaim demoPolicy .none
      [{ goodReceipt with clausesUnchecked := [("post", "skipped")] }]
      (mkModelUpRec "tlc" "anneal-evidence-tlc" ["tlc", "P.tla"] srcList
        goodReceiptDigest)
      implDigest true = none := rfl

theorem canary_reject_receipt_degenerate_same_endpoints :
    admitProvenanceClaim demoPolicy .none
      [{ goodReceipt with
         implSpecDigest := implDigest
         modelSpecDigest := implDigest }]
      { mkModelUpRec "tlc" "anneal-evidence-tlc" ["tlc", "P.tla"] srcList
          goodReceiptDigest with
        summary := mkSummary implDigest .implementation true }
      implDigest true = none := rfl

-- Pathway 1 Kani `.adapterDigest` positive control plus unregistered and
-- cross-adapter digest negative controls.
theorem canary_accept_kani_adapter_digest :
    admitProvenanceClaim demoPolicy
      (mkDigestProv kaniBinDigest ["cargo", "kani", "--exact"]) demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--exact"] .none none)
      implDigest true = some .allowlistedAdapter := rfl

theorem canary_reject_unregistered_adapter_digest :
    admitProvenanceClaim demoPolicy
      (.adapterDigest 9999
        (mkRun ["cargo", "kani", "--exact"] defaultCov defaultStates .none))
      demoStore
      (mkImplRec "kani" "anneal-evidence-kani"
        ["cargo", "kani", "--exact"] .none none)
      implDigest true = none := rfl

theorem canary_reject_cross_adapter_digest :
    admitProvenanceClaim demoPolicy
      (.adapterDigest kaniBinDigest (mkRun ["cargo", "test"])) demoStore
      (mkImplRec "stateright" "anneal-xfv-stateright"
        ["cargo", "test"] .inCrateView none)
      implDigest true = none := rfl

end Anneal.Interop.ProvenanceCanaries
end
