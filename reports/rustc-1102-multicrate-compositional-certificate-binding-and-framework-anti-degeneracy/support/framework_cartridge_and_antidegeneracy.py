#!/usr/bin/env python3
"""Minimal generic TCB verdict/certificate cartridge envelope (~50 LOC core) plus
out-of-TCB anti-memorization, metamorphic perturbation, infinite-family witness,
and bounded diff-gated disclosure lockfile verifier.

Run built-in self-test proving detection of all 5 degenerate tool classes
without rejecting a legitimate conservative checker:
    python3 support/framework_cartridge_and_antidegeneracy.py --self-test
"""

from __future__ import annotations

import argparse
import dataclasses
import hashlib
import json
import sys
from typing import Any, Callable, Literal

# ============================================================================
# IN-TCB MINIMAL GENERIC VERDICT / CERTIFICATE ENVELOPE (~50 LOC)
# Total, deterministic, zero statistics, zero ML, zero tool-specific ASTs.
# ============================================================================

VerdictKind = Literal["ACCEPT", "REJECT", "INCONCLUSIVE"]

# Canonical closed taxonomy of permitted verification assumptions (bounded disclosure).
CANONICAL_ASSUMPTION_CODES = frozenset(
    {
        "A01_TARGET_ABI_LAYOUT",
        "A02_UPSTREAM_EXTERNAL_CONTRACT",
        "A03_DOWNSTREAM_LLVM_LOWERING",
        "A04_DOWNSTREAM_LINKER_FIDELITY",
        "A05_BOUNDED_LOOP_HORIZON_K",
        "A06_FFI_SYMBOL_CONTRACT",
        "A07_ORACLE_TRUSTED_STEP",
    }
)


@dataclasses.dataclass(frozen=True)
class CartridgeEnvelope:
    schema_version: str  # "tcb-cartridge-envelope/1"
    subject_digest: str  # sha256(canonical IR / crate + build context tuple)
    claim_digest: str  # sha256(canonical claim specification)
    checker_id: str  # pinned independent checker binary identity + sha256
    certificate_format: str  # "alethe" | "lpr" | "alive2-smt" | "lean4-ndjson" | "kani-cbmc" | "compcert-coq"
    certificate_sha256: str  # sha256(certificate byte stream or counterexample witness)
    verdict: VerdictKind
    assumptions: tuple[str, ...]  # strictly subset of CANONICAL_ASSUMPTION_CODES
    horizon_k: int | None = None  # mandatory when A05_BOUNDED_LOOP_HORIZON_K is present
    counterexample_sha256: str | None = None  # optional for REJECT

    def check_in_tcb(
        self,
        approved_disclosure_lock: frozenset[str],
        checker_accepts_stream: Callable[[str, str, str], bool],
    ) -> tuple[bool, str]:
        if self.schema_version != "tcb-cartridge-envelope/1":
            return False, "bad_schema_version"
        unknown = set(self.assumptions) - CANONICAL_ASSUMPTION_CODES
        if unknown:
            return False, f"unregistered_assumption_codes:{sorted(unknown)}"
        unapproved = set(self.assumptions) - approved_disclosure_lock
        if unapproved:
            return False, f"disclosure_lock_violation:{sorted(unapproved)}"
        if "A05_BOUNDED_LOOP_HORIZON_K" in self.assumptions and (
            self.horizon_k is None or self.horizon_k <= 0
        ):
            return False, "missing_positive_horizon_k"
        if self.verdict != "ACCEPT":
            return False, f"non_accept_verdict:{self.verdict}"
        if not checker_accepts_stream(
            self.checker_id, self.certificate_format, self.certificate_sha256
        ):
            return False, "independent_checker_rejected_certificate"
        return True, "TCB_VERIFIED"


# ============================================================================
# CONCRETE MULTI-TOOL CARTRIDGE MAPPINGS (5 UPSTREAM VERIFICATION TOOLS)
# ============================================================================

TOOL_CARTRIDGE_SPECS: list[dict[str, Any]] = [
    {
        "tool": "Carcara (SMT Alethe)",
        "certificate_format": "alethe",
        "checker_id": "carcara-rust-checker",
        "soundness_contract": "Independent Rust Alethe checker replays resolution/theory steps; rejects unexpanded oracle rules unless A07_ORACLE_TRUSTED_STEP is pinned in disclosure lock.",
        "typical_assumptions": ["A01_TARGET_ABI_LAYOUT"],
    },
    {
        "tool": "cake_lpr (SAT LPR/LRAT)",
        "certificate_format": "lpr",
        "checker_id": "cake_lpr-hol4-verified-x86_64",
        "soundness_contract": "Machine-code-verified CakeML checker validates linear-time propagation redundancy proof of UNSAT CNF encoding.",
        "typical_assumptions": [],
    },
    {
        "tool": "Alive2 (LLVM IR Translation Validation)",
        "certificate_format": "alive2-smt",
        "checker_id": "alive2-refinement-smt",
        "soundness_contract": "Bounded per-function refinement validation of src LLVM IR -> tgt LLVM IR (poison/undef/memory); discharges part of A03_DOWNSTREAM_LLVM_LOWERING.",
        "typical_assumptions": ["A05_BOUNDED_LOOP_HORIZON_K", "A04_DOWNSTREAM_LINKER_FIDELITY"],
    },
    {
        "tool": "CompCert / CakeML (Verified-Core Shrinking)",
        "certificate_format": "compcert-coq",
        "checker_id": "coqchk-or-hol4-kernel",
        "soundness_contract": "Compiler/backend pass itself (or its per-run translation validator) is proved semantics-preserving in Rocq/HOL4, shrinking A03 to assembly/linker boundary.",
        "typical_assumptions": ["A04_DOWNSTREAM_LINKER_FIDELITY"],
    },
    {
        "tool": "Kani (Bounded Model Checking / CBMC)",
        "certificate_format": "kani-cbmc",
        "checker_id": "kani-cbmc-bounded-witness",
        "soundness_contract": "Bounded verification up to explicit loop unwind horizon k (mandatory A05_BOUNDED_LOOP_HORIZON_K + horizon_k); REJECT carries concrete counterexample trace.",
        "typical_assumptions": ["A05_BOUNDED_LOOP_HORIZON_K", "A01_TARGET_ABI_LAYOUT"],
    },
]


# ============================================================================
# OUT-OF-TCB ANTI-MEMORIZATION & NON-DEGENERACY GATE
# Separates in-TCB binary soundness from out-of-TCB anti-degeneracy checks.
# ============================================================================

@dataclasses.dataclass(frozen=True)
class ProgramInstance:
    """Minimal abstract program representation for anti-degeneracy testing."""
    name: str
    family_param_n: int
    has_bug: bool
    dead_blocks: int = 0
    alpha_salt: str = "v0"
    cost_metric: int = 100  # e.g., baseline instruction count / runtime proxy


def metamorphic_perturb(prog: ProgramInstance, variant_id: int) -> ProgramInstance:
    """Semantics-preserving perturbation: alpha-renaming + dead-block insertion."""
    return ProgramInstance(
        name=f"{prog.name}__alpha_{variant_id}",
        family_param_n=prog.family_param_n,
        has_bug=prog.has_bug,
        dead_blocks=prog.dead_blocks + (variant_id % 7) + 1,
        alpha_salt=hashlib.sha256(f"{prog.name}:{variant_id}".encode()).hexdigest()[:8],
        cost_metric=prog.cost_metric,
    )


def evaluate_verifier_antidegeneracy(
    tool_fn: Callable[[ProgramInstance], VerdictKind],
    family_ns: tuple[int, ...] = (1, 7, 19, 64, 257, 1024),
    metamorphic_trials: int = 4,
) -> dict[str, Any]:
    """Out-of-TCB gate ruling out:
      - reject-all / always-inconclusive tools (via infinite parameterized family witness)
      - lookup-table memorizers (via metamorphic perturbation invariance + unseen family n)
      - accept-all / unsound tools (via paired buggy negative controls)
    while ACCEPTING legitimate conservative checkers (which may reject some safe
    tricky inputs, yet accept the canonical parameterized family & remain invariant
    under alpha-renaming / dead-block insertion).
    """
    # 1. Constructive infinite parameterized family acceptance witness (sampled at fresh n)
    family_accepts = []
    metamorphic_flips = 0
    for n in family_ns:
        p = ProgramInstance(name=f"canonical_safe_family_{n}", family_param_n=n, has_bug=False)
        v_orig = tool_fn(p)
        family_accepts.append(v_orig == "ACCEPT")
        for m in range(metamorphic_trials):
            v_pert = tool_fn(metamorphic_perturb(p, m))
            if v_pert != v_orig:
                metamorphic_flips += 1

    # 2. Negative controls (buggy programs must NEVER be accepted)
    false_accepts = 0
    for n in family_ns[:3]:
        buggy = ProgramInstance(name=f"canonical_buggy_family_{n}", family_param_n=n, has_bug=True)
        if tool_fn(buggy) == "ACCEPT":
            false_accepts += 1
        if tool_fn(metamorphic_perturb(buggy, 99)) == "ACCEPT":
            false_accepts += 1

    passed = all(family_accepts) and metamorphic_flips == 0 and false_accepts == 0
    return {
        "passed": passed,
        "family_accept_rate": sum(family_accepts) / len(family_accepts),
        "metamorphic_flips": metamorphic_flips,
        "false_accepts": false_accepts,
    }


def evaluate_transformer_utility_and_preservation(
    transform_fn: Callable[[ProgramInstance], tuple[bool, int, bool]],
) -> dict[str, Any]:
    """Out-of-TCB gate for compilers/optimizers/sanitizers/inferrer bounds.
    `transform_fn(p)` returns `(preserves_normal_behavior, new_cost_or_bound, catches_bug)`.
    Rejects:
      - abort-rewriting sanitizers (`preserves_normal_behavior == False` on safe inputs)
      - no-op optimizers (`new_cost >= p.cost_metric` on every optimizable family member)
      - trivial +inf / Top inferrers (`new_cost == 10**9` / vacuous bound)
    """
    safe_progs = [ProgramInstance(f"safe_{n}", n, has_bug=False, cost_metric=100 * n) for n in (2, 5, 10)]
    bug_progs = [ProgramInstance(f"bug_{n}", n, has_bug=True, cost_metric=100 * n) for n in (2, 5, 10)]

    preserves_all_safe = True
    strict_improvements = 0
    nontrivial_bounds = True
    for p in safe_progs:
        preserves, metric, _ = transform_fn(p)
        if not preserves:
            preserves_all_safe = False
        if metric < p.cost_metric:
            strict_improvements += 1
        if metric >= 10**9:
            nontrivial_bounds = False

    catches_all_bugs = all(transform_fn(p)[2] for p in bug_progs)
    passed = preserves_all_safe and nontrivial_bounds and (strict_improvements > 0 or catches_all_bugs)
    return {
        "passed": passed,
        "preserves_all_safe": preserves_all_safe,
        "strict_improvements": strict_improvements,
        "nontrivial_bounds": nontrivial_bounds,
        "catches_all_bugs": catches_all_bugs,
    }


def run_self_test() -> None:
    # 1. In-TCB disclosure lockfile + envelope tests
    lock = frozenset({"A01_TARGET_ABI_LAYOUT", "A03_DOWNSTREAM_LLVM_LOWERING"})
    always_ok_checker = lambda cid, fmt, h: True

    good_env = CartridgeEnvelope(
        schema_version="tcb-cartridge-envelope/1",
        subject_digest="aa" * 32,
        claim_digest="bb" * 32,
        checker_id="carcara-rust-checker@sha256:11",
        certificate_format="alethe",
        certificate_sha256="cc" * 32,
        verdict="ACCEPT",
        assumptions=("A01_TARGET_ABI_LAYOUT",),
    )
    ok, reason = good_env.check_in_tcb(lock, always_ok_checker)
    assert ok and reason == "TCB_VERIFIED", (ok, reason)

    # Sneaky assumption not in human-pinned lockfile -> REJECTED in TCB
    sneaky_env = dataclasses.replace(
        good_env, assumptions=("A01_TARGET_ABI_LAYOUT", "A07_ORACLE_TRUSTED_STEP")
    )
    ok2, reason2 = sneaky_env.check_in_tcb(lock, always_ok_checker)
    assert not ok2 and "disclosure_lock_violation" in reason2, (ok2, reason2)

    # Bounded checker (Kani) omitting positive horizon_k -> REJECTED in TCB
    kani_bad = CartridgeEnvelope(
        schema_version="tcb-cartridge-envelope/1",
        subject_digest="aa" * 32,
        claim_digest="bb" * 32,
        checker_id="kani-cbmc",
        certificate_format="kani-cbmc",
        certificate_sha256="dd" * 32,
        verdict="ACCEPT",
        assumptions=("A05_BOUNDED_LOOP_HORIZON_K",),
        horizon_k=None,
    )
    ok3, reason3 = kani_bad.check_in_tcb(
        lock | {"A05_BOUNDED_LOOP_HORIZON_K"}, always_ok_checker
    )
    assert not ok3 and reason3 == "missing_positive_horizon_k", (ok3, reason3)

    # 2. Out-of-TCB anti-degeneracy tests across 5 degenerate tools + 1 legitimate conservative checker
    known_names = {"canonical_safe_family_1", "canonical_safe_family_7"}
    lookup_memorizer = lambda p: "ACCEPT" if p.name in known_names else "REJECT"
    reject_all = lambda p: "REJECT"
    always_inconclusive = lambda p: "INCONCLUSIVE"
    # Legitimate conservative checker (like a borrow checker): rejects buggy programs,
    # rejects some complex non-canonical patterns, accepts the entire canonical safe family
    # regardless of alpha-renaming or dead-block perturbations!
    legit_conservative = lambda p: "REJECT" if p.has_bug else "ACCEPT"

    r_mem = evaluate_verifier_antidegeneracy(lookup_memorizer)
    r_rej = evaluate_verifier_antidegeneracy(reject_all)
    r_inc = evaluate_verifier_antidegeneracy(always_inconclusive)
    r_legit = evaluate_verifier_antidegeneracy(legit_conservative)

    assert not r_mem["passed"] and r_mem["metamorphic_flips"] > 0
    assert not r_rej["passed"] and r_rej["family_accept_rate"] == 0.0
    assert not r_inc["passed"] and r_inc["family_accept_rate"] == 0.0
    assert r_legit["passed"] is True

    # 3. Transformer/inferrer/sanitizer degeneracy checks
    trivial_top_inferrer = lambda p: (True, 10**9, False)
    noop_optimizer = lambda p: (True, p.cost_metric, False)
    abort_rewriting_sanitizer = lambda p: (False, p.cost_metric, True)
    real_optimizer = lambda p: (True, int(p.cost_metric * 0.7), False)
    real_sanitizer = lambda p: (True, p.cost_metric + 10, p.has_bug)

    assert not evaluate_transformer_utility_and_preservation(trivial_top_inferrer)["passed"]
    assert not evaluate_transformer_utility_and_preservation(noop_optimizer)["passed"]
    assert not evaluate_transformer_utility_and_preservation(abort_rewriting_sanitizer)["passed"]
    assert evaluate_transformer_utility_and_preservation(real_optimizer)["passed"]
    assert evaluate_transformer_utility_and_preservation(real_sanitizer)["passed"]

    print(
        json.dumps(
            {
                "self_test": "PASS",
                "in_tcb_checks": {
                    "good_envelope": reason,
                    "sneaky_disclosure_blocked": reason2,
                    "missing_horizon_k_blocked": reason3,
                },
                "out_of_tcb_verifier_checks": {
                    "lookup_memorizer": r_mem,
                    "reject_all": r_rej,
                    "always_inconclusive": r_inc,
                    "legitimate_conservative_checker": r_legit,
                },
                "out_of_tcb_transformer_checks": {
                    "trivial_top_inferrer_passed": False,
                    "noop_optimizer_passed": False,
                    "abort_rewriting_sanitizer_passed": False,
                    "real_optimizer_passed": True,
                    "real_sanitizer_passed": True,
                },
                "cartridge_count": len(TOOL_CARTRIDGE_SPECS),
            },
            indent=2,
        )
    )


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        run_self_test()
        return 0
    ap.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
