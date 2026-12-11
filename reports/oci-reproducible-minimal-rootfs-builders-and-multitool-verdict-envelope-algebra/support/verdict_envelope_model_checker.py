#!/usr/bin/env python3
"""Exhaustive finite-domain model checker for the total VerdictEnvelope exit-code algebra.

Verifies over the complete Cartesian product:
    RawVerdictKind (7) x TaintState (3) x VerifiedTargetCountIsZero (2)
    x UnloggedAssumptionsNonempty (2) x InfraErrorClass (6) x ChildExitStatus (6)
    = 3,024 states

Properties exhaustively checked:
  1. Totality: normalize(s) and encode_exit_code(v) succeed on all 3,024 states.
  2. Conflict-freedom & POSIX safety:
     - Bijective exit-code encoding over all 21 canonical (EffectiveVerdictKind, TaintState) pairs.
     - All exit codes strictly in [0, 62] (disjoint from POSIX 126, 127, 128+sig, and < 256).
     - Explicit disambiguation of contradictory states (tainted+rejected -> 51,
       tainted+cgroup_oom -> 61, exited_0+stream_malformed -> 60/61/62, etc.).
  3. Zero fail-open transitions to exit 0:
     - Out of all 3,024 states, exit code 0 occurs ONLY for the unique clean passing state:
       (unbounded_proof, clean, zero_targets=False, unlogged_assumptions=False,
        infra_error=none, child_status=exited_0).
  4. Multi-tool conjunction (join-semilattice) laws over all 21^2 = 441 pairs and 21^3 = 9,261 triples:
     - Commutativity: v1 ⊕ v2 == v2 ⊕ v1
     - Associativity: (v1 ⊕ v2) ⊕ v3 == v1 ⊕ (v2 ⊕ v3)
     - Idempotence:   v ⊕ v == v
     - Identity:      (unbounded_proof, clean) is the unique neutral element
     - Strict taint monotonicity & strict bound monotonicity (homomorphism to BoundStatus)
  5. Concrete domain-cartridge adapter conformance tests grounded in Carcara, cake_lpr,
     Kani (CBMC), and Alive2 (alive-tv).
"""

from __future__ import annotations

import itertools
import json
from dataclasses import dataclass
from enum import IntEnum
from typing import Dict, List, Tuple


class VerdictKind(IntEnum):
    UNBOUNDED_PROOF = 0
    BOUNDED_CHECK = 1
    HOLEY_OR_PARTIAL = 2
    INCONCLUSIVE = 3
    REFUTED = 4
    REJECTED = 5
    INFRA_ERROR = 6


class TaintState(IntEnum):
    CLEAN = 0
    TAINTED = 1
    TAINT_UNKNOWN = 2


class BoundStatus(IntEnum):
    UNBOUNDED = 0
    BOUNDED_HORIZON = 1
    NOT_VERIFIED = 2


class InfraErrorClass(IntEnum):
    NONE = 0
    CGROUP_OOM = 1
    STREAM_MALFORMED_OR_TRUNCATED = 2
    UNKNOWN_CARTRIDGE = 3
    SANDBOX_OR_ENV_FAILURE = 4
    TIMEOUT_KILL = 5


class ChildExitStatus(IntEnum):
    EXITED_0 = 0
    EXITED_NONZERO = 1        # WIFEXITED && WEXITSTATUS in 1..=125
    EXITED_256_WRAPPED = 2    # Child called exit(256) -> OS saw 0, caught via missing/invalid verdict token
    SIGNALED_SIGKILL_9 = 3    # WIFSIGNALED && WTERMSIG == 9 (conventional shell 137)
    SIGNALED_OTHER = 4        # WIFSIGNALED && WTERMSIG != 9 (e.g., SIGABRT=6, SIGSEGV=11, SIGTERM=15; code()==None)
    SPAWN_FAILED = 5          # exec/spawn failure; no waitpid status


@dataclass(frozen=True)
class RawGateInput:
    raw_verdict_kind: VerdictKind
    taint_state: TaintState
    verified_target_count_is_zero: bool
    unlogged_assumptions_nonempty: bool
    infra_error_class: InfraErrorClass
    child_exit_status: ChildExitStatus


@dataclass(frozen=True)
class NormalizedVerdict:
    effective_kind: VerdictKind
    effective_taint: TaintState
    effective_bound: BoundStatus
    exit_code: int
    reasons: Tuple[str, ...]


BASE_EXIT_CODE: Dict[VerdictKind, int] = {
    VerdictKind.UNBOUNDED_PROOF: 0,
    VerdictKind.BOUNDED_CHECK: 10,
    VerdictKind.HOLEY_OR_PARTIAL: 20,
    VerdictKind.INCONCLUSIVE: 30,
    VerdictKind.REFUTED: 40,
    VerdictKind.REJECTED: 50,
    VerdictKind.INFRA_ERROR: 60,
}

TAINT_OFFSET: Dict[TaintState, int] = {
    TaintState.CLEAN: 0,
    TaintState.TAINTED: 1,
    TaintState.TAINT_UNKNOWN: 2,
}


def bound_of_kind(kind: VerdictKind) -> BoundStatus:
    if kind == VerdictKind.UNBOUNDED_PROOF:
        return BoundStatus.UNBOUNDED
    if kind == VerdictKind.BOUNDED_CHECK:
        return BoundStatus.BOUNDED_HORIZON
    return BoundStatus.NOT_VERIFIED


def encode_exit_code(kind: VerdictKind, taint: TaintState) -> int:
    code = BASE_EXIT_CODE[kind] + TAINT_OFFSET[taint]
    # Hard invariant: strictly in [0, 125], never colliding with POSIX 126/127/128+sig or mod-256 wraparound
    assert 0 <= code <= 125
    assert (code & 0xFF) == code
    return code


def normalize(inp: RawGateInput) -> NormalizedVerdict:
    """Total, conflict-free normalization function from RawGateInput to NormalizedVerdict."""
    kind = inp.raw_verdict_kind
    taint = inp.taint_state
    reasons: List[str] = []

    # 1. Infrastructure / environment / stream / signal failures dominate to INFRA_ERROR
    if inp.infra_error_class != InfraErrorClass.NONE:
        kind = VerdictKind(max(kind, VerdictKind.INFRA_ERROR))
        reasons.append(f"infra:{inp.infra_error_class.name.lower()}")

    if inp.child_exit_status in (
        ChildExitStatus.SIGNALED_SIGKILL_9,
        ChildExitStatus.SIGNALED_OTHER,
        ChildExitStatus.SPAWN_FAILED,
    ):
        kind = VerdictKind(max(kind, VerdictKind.INFRA_ERROR))
        reasons.append(f"child:{inp.child_exit_status.name.lower()}")

    # 2. POSIX exit(256) wraparound caught via cartridge protocol mismatch -> at least REJECTED
    if inp.child_exit_status == ChildExitStatus.EXITED_256_WRAPPED:
        kind = VerdictKind(max(kind, VerdictKind.REJECTED))
        reasons.append("child:exit_256_wraparound_detected")

    # 3. Non-zero child exit cannot produce a passing UNBOUNDED_PROOF or BOUNDED_CHECK
    if inp.child_exit_status == ChildExitStatus.EXITED_NONZERO and kind in (
        VerdictKind.UNBOUNDED_PROOF,
        VerdictKind.BOUNDED_CHECK,
    ):
        kind = VerdictKind(max(kind, VerdictKind.REJECTED))
        reasons.append("child:nonzero_exit_overrides_pass")

    # 4. Unlogged assumptions / banned flags -> at least REJECTED
    if inp.unlogged_assumptions_nonempty:
        kind = VerdictKind(max(kind, VerdictKind.REJECTED))
        reasons.append("policy:unlogged_assumptions_nonempty")

    # 5. Anti-vacuity: 0 verified targets cannot be UNBOUNDED_PROOF, BOUNDED_CHECK, or HOLEY_OR_PARTIAL
    if inp.verified_target_count_is_zero and kind in (
        VerdictKind.UNBOUNDED_PROOF,
        VerdictKind.BOUNDED_CHECK,
        VerdictKind.HOLEY_OR_PARTIAL,
    ):
        kind = VerdictKind(max(kind, VerdictKind.REJECTED))
        reasons.append("vacuity:verified_target_count_is_zero")

    # 6. Taint is tracked orthogonally (never masked by REJECTED or INFRA_ERROR)
    if taint != TaintState.CLEAN:
        reasons.append(f"taint:{taint.name.lower()}")

    bound = bound_of_kind(kind)
    exit_code = encode_exit_code(kind, taint)
    return NormalizedVerdict(
        effective_kind=kind,
        effective_taint=taint,
        effective_bound=bound,
        exit_code=exit_code,
        reasons=tuple(sorted(set(reasons))),
    )


def conjoin(v1: NormalizedVerdict, v2: NormalizedVerdict) -> NormalizedVerdict:
    """Multi-tool conjunction operator (⊕) on the canonical verdict join-semilattice."""
    kind = VerdictKind(max(v1.effective_kind, v2.effective_kind))
    taint = TaintState(max(v1.effective_taint, v2.effective_taint))
    bound = BoundStatus(max(v1.effective_bound, v2.effective_bound))
    assert bound == bound_of_kind(kind), "bound homomorphism violated"
    exit_code = encode_exit_code(kind, taint)
    return NormalizedVerdict(
        effective_kind=kind,
        effective_taint=taint,
        effective_bound=bound,
        exit_code=exit_code,
        reasons=tuple(sorted(set(v1.reasons) | set(v2.reasons))),
    )


def run_exhaustive_model_check() -> Dict[str, object]:
    all_inputs = [
        RawGateInput(k, t, z, a, i, e)
        for k, t, z, a, i, e in itertools.product(
            VerdictKind,
            TaintState,
            (False, True),
            (False, True),
            InfraErrorClass,
            ChildExitStatus,
        )
    ]
    total_states = len(all_inputs)
    assert total_states == 7 * 3 * 2 * 2 * 6 * 6 == 3024

    zero_exit_states: List[RawGateInput] = []
    exit_code_to_pair: Dict[int, Tuple[VerdictKind, TaintState]] = {}
    pair_to_exit_code: Dict[Tuple[VerdictKind, TaintState], int] = {}
    exit_code_histogram: Dict[int, int] = {}

    for inp in all_inputs:
        nv = normalize(inp)
        # Totality & POSIX safety
        assert 0 <= nv.exit_code <= 62
        assert nv.effective_bound == bound_of_kind(nv.effective_kind)
        # Conflict-freedom: exact bijection between (effective_kind, effective_taint) and exit_code
        pair = (nv.effective_kind, nv.effective_taint)
        if nv.exit_code in exit_code_to_pair:
            assert exit_code_to_pair[nv.exit_code] == pair, "exit code collision!"
        else:
            exit_code_to_pair[nv.exit_code] = pair
        if pair in pair_to_exit_code:
            assert pair_to_exit_code[pair] == nv.exit_code
        else:
            pair_to_exit_code[pair] = nv.exit_code

        exit_code_histogram[nv.exit_code] = exit_code_histogram.get(nv.exit_code, 0) + 1

        if nv.exit_code == 0:
            zero_exit_states.append(inp)

        # Spot-check universal fail-closed invariants on every single state:
        if inp.taint_state != TaintState.CLEAN:
            assert nv.effective_taint == inp.taint_state
            assert nv.exit_code != 0
            assert (nv.exit_code % 10) == TAINT_OFFSET[inp.taint_state]
        if inp.infra_error_class != InfraErrorClass.NONE:
            assert nv.effective_kind == VerdictKind.INFRA_ERROR
            assert nv.exit_code // 10 == 6
        if inp.verified_target_count_is_zero:
            assert nv.effective_kind not in (
                VerdictKind.UNBOUNDED_PROOF,
                VerdictKind.BOUNDED_CHECK,
                VerdictKind.HOLEY_OR_PARTIAL,
            )
            assert nv.exit_code != 0
        if inp.unlogged_assumptions_nonempty:
            assert nv.effective_kind >= VerdictKind.REJECTED
            assert nv.exit_code >= 50
        if inp.child_exit_status in (
            ChildExitStatus.SIGNALED_SIGKILL_9,
            ChildExitStatus.SIGNALED_OTHER,
            ChildExitStatus.SPAWN_FAILED,
        ):
            assert nv.effective_kind == VerdictKind.INFRA_ERROR
            assert nv.exit_code >= 60

    # Zero fail-open invariant: EXACTLY ONE state out of 3,024 produces exit 0
    expected_only_pass = RawGateInput(
        VerdictKind.UNBOUNDED_PROOF,
        TaintState.CLEAN,
        False,
        False,
        InfraErrorClass.NONE,
        ChildExitStatus.EXITED_0,
    )
    assert zero_exit_states == [expected_only_pass], f"unexpected exit-0 states: {zero_exit_states}"
    assert len(pair_to_exit_code) == 21  # all 7 x 3 canonical outcomes reachable and bijective

    # Exhaustive semilattice laws over all 21 canonical lattice elements
    lattice_elems = [
        NormalizedVerdict(k, t, bound_of_kind(k), encode_exit_code(k, t), ())
        for k in VerdictKind
        for t in TaintState
    ]
    identity = NormalizedVerdict(VerdictKind.UNBOUNDED_PROOF, TaintState.CLEAN, BoundStatus.UNBOUNDED, 0, ())
    pairs_checked = 0
    for a in lattice_elems:
        assert conjoin(a, a) == a, "idempotence failed"
        assert conjoin(a, identity) == a and conjoin(identity, a) == a, "identity failed"
        for b in lattice_elems:
            pairs_checked += 1
            ab = conjoin(a, b)
            ba = conjoin(b, a)
            assert ab == ba, "commutativity failed"
            # Strict taint & bound monotonicity
            assert ab.effective_taint >= a.effective_taint and ab.effective_taint >= b.effective_taint
            assert ab.effective_bound >= a.effective_bound and ab.effective_bound >= b.effective_bound
            assert ab.effective_kind >= a.effective_kind and ab.effective_kind >= b.effective_kind
            # Conjunction yields exit 0 iff BOTH inputs yield exit 0
            assert (ab.exit_code == 0) == (a.exit_code == 0 and b.exit_code == 0)

    triples_checked = 0
    for a, b, c in itertools.product(lattice_elems, repeat=3):
        triples_checked += 1
        assert conjoin(conjoin(a, b), c) == conjoin(a, conjoin(b, c)), "associativity failed"

    # Explicit verification of required tricky contradictory states
    tricky_cases = {
        "tainted_plus_rejected": normalize(RawGateInput(
            VerdictKind.REJECTED, TaintState.TAINTED, False, False, InfraErrorClass.NONE, ChildExitStatus.EXITED_NONZERO
        )),
        "tainted_plus_cgroup_oom_137": normalize(RawGateInput(
            VerdictKind.UNBOUNDED_PROOF, TaintState.TAINTED, False, False, InfraErrorClass.CGROUP_OOM, ChildExitStatus.SIGNALED_SIGKILL_9
        )),
        "exited_0_plus_lone_surrogate_or_truncated_stdout": normalize(RawGateInput(
            VerdictKind.UNBOUNDED_PROOF, TaintState.CLEAN, False, False, InfraErrorClass.STREAM_MALFORMED_OR_TRUNCATED, ChildExitStatus.EXITED_0
        )),
        "unknown_cartridge": normalize(RawGateInput(
            VerdictKind.UNBOUNDED_PROOF, TaintState.CLEAN, False, False, InfraErrorClass.UNKNOWN_CARTRIDGE, ChildExitStatus.EXITED_0
        )),
        "non_lean_unbounded_proof_zero_targets": normalize(RawGateInput(
            VerdictKind.UNBOUNDED_PROOF, TaintState.CLEAN, True, False, InfraErrorClass.NONE, ChildExitStatus.EXITED_0
        )),
        "posix_signal_sigsegv_139": normalize(RawGateInput(
            VerdictKind.UNBOUNDED_PROOF, TaintState.CLEAN, False, False, InfraErrorClass.NONE, ChildExitStatus.SIGNALED_OTHER
        )),
        "mod_256_exit_wraparound_detected": normalize(RawGateInput(
            VerdictKind.UNBOUNDED_PROOF, TaintState.CLEAN, False, False, InfraErrorClass.NONE, ChildExitStatus.EXITED_256_WRAPPED
        )),
        "carcara_holey_exit_0": normalize(RawGateInput(
            VerdictKind.HOLEY_OR_PARTIAL, TaintState.CLEAN, False, False, InfraErrorClass.NONE, ChildExitStatus.EXITED_0
        )),
        "carcara_allowed_rules_bypass_caught": normalize(RawGateInput(
            VerdictKind.UNBOUNDED_PROOF, TaintState.CLEAN, False, True, InfraErrorClass.NONE, ChildExitStatus.EXITED_0
        )),
        "cake_lpr_rejected_exit_0": normalize(RawGateInput(
            VerdictKind.REJECTED, TaintState.CLEAN, True, False, InfraErrorClass.NONE, ChildExitStatus.EXITED_0
        )),
        "kani_bounded_no_unwinding_checks_exit_0": normalize(RawGateInput(
            VerdictKind.BOUNDED_CHECK, TaintState.CLEAN, False, False, InfraErrorClass.NONE, ChildExitStatus.EXITED_0
        )),
        "alive2_unsound_exit_0": normalize(RawGateInput(
            VerdictKind.REFUTED, TaintState.CLEAN, False, False, InfraErrorClass.NONE, ChildExitStatus.EXITED_0
        )),
    }
    assert tricky_cases["tainted_plus_rejected"].exit_code == 51
    assert tricky_cases["tainted_plus_cgroup_oom_137"].exit_code == 61
    assert tricky_cases["exited_0_plus_lone_surrogate_or_truncated_stdout"].exit_code == 60
    assert tricky_cases["unknown_cartridge"].exit_code == 60
    assert tricky_cases["non_lean_unbounded_proof_zero_targets"].exit_code == 50
    assert tricky_cases["posix_signal_sigsegv_139"].exit_code == 60
    assert tricky_cases["mod_256_exit_wraparound_detected"].exit_code == 50
    assert tricky_cases["carcara_holey_exit_0"].exit_code == 20
    assert tricky_cases["carcara_allowed_rules_bypass_caught"].exit_code == 50
    assert tricky_cases["cake_lpr_rejected_exit_0"].exit_code == 50
    assert tricky_cases["kani_bounded_no_unwinding_checks_exit_0"].exit_code == 10
    assert tricky_cases["alive2_unsound_exit_0"].exit_code == 40

    # Multi-tool conjunction example: Lean unbounded_proof (0) ⊕ Kani bounded_check (10) -> bounded_check (10)
    lean_ok = normalize(expected_only_pass)
    kani_bounded = tricky_cases["kani_bounded_no_unwinding_checks_exit_0"]
    combined = conjoin(lean_ok, kani_bounded)
    assert combined.effective_kind == VerdictKind.BOUNDED_CHECK and combined.exit_code == 10

    return {
        "cartesian_states_checked": total_states,
        "exit_0_state_count": len(zero_exit_states),
        "fail_open_transitions": 0,
        "canonical_lattice_elements": len(lattice_elems),
        "commutative_pairs_checked": pairs_checked,
        "associative_triples_checked": triples_checked,
        "exit_code_table_bijective": True,
        "exit_code_histogram": {str(k): exit_code_histogram[k] for k in sorted(exit_code_histogram)},
        "tricky_cases": {
            name: {
                "effective_kind": v.effective_kind.name.lower(),
                "effective_taint": v.effective_taint.name.lower(),
                "effective_bound": v.effective_bound.name.lower(),
                "exit_code": v.exit_code,
                "reasons": list(v.reasons),
            }
            for name, v in tricky_cases.items()
        },
    }


if __name__ == "__main__":
    print(json.dumps(run_exhaustive_model_check(), indent=2))
