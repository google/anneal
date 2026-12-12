# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Narrow-bwrap Rust and Miri execution oracle for red-team verification."""

from __future__ import annotations

from dataclasses import dataclass
import importlib, json, os, re, secrets, signal, subprocess, sys
from pathlib import Path
from typing import Any, Callable

if __package__ in (None, "") and str(_CI := Path(__file__).resolve().parents[1]) not in sys.path:
    sys.path.insert(0, str(_CI))
import anneal_ci_lib

MAX_WITNESS_BYTES, MAX_WITNESS_ARGS, VERIFIED_RUST_TARGET = 65_536, 16, "x86_64-unknown-linux-gnu"
_ORACLE_STACK_BYTES, _TOOL_MEM_LIMIT_KB, _EXEC_MEM_LIMIT_KB = 32 * 1024 * 1024, 4 * 1024 * 1024, 1024 * 1024
_IDENT_RE, _RUST_PATH_SEG_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$"), re.compile(r"^[A-Za-z_][A-Za-z0-9_-]*$")
_NONCE_RE = re.compile(r"^[0-9a-f]{16,64}$")
_RUSTC_PANIC_RE = re.compile(r"thread 'rustc\b[^']*' (?:\(\d+\) )?panicked at")
_GLOBAL_ATTR_RE = re.compile(r"#\s*(?:!\s*)?\[[^\]]*\b(?:no_mangle|export_name|link_section|global_allocator|used)\b")
_RUST_KEYWORDS = frozenset((
    "as async await break const continue crate dyn else enum extern false fn for if impl in let loop match mod move "
    "mut pub ref return self Self static struct super trait true type unsafe use where while abstract become box do "
    "final macro override priv try typeof unsized virtual yield gen"
).split())
_INT_SPECS = {
    t: (w, bool(s), -(1 << (b - 1)) if s else 0, ((1 << (b - 1)) if s else (1 << b)) - 1)
    for t, w, s, b in (
        ("u8", "i8", 0, 8), ("u16", "i16", 0, 16), ("u32", "i32", 0, 32), ("u64", "i64", 0, 64),
        ("usize", "isize", 0, 64), ("i8", "i8", 1, 8), ("i16", "i16", 1, 16), ("i32", "i32", 1, 32),
        ("i64", "i64", 1, 64), ("isize", "isize", 1, 64),
    )
}
_DRIVER_MISMATCH_CODES = frozenset(
    "E0061 E0107 E0133 E0152 E0277 E0282 E0308 E0425 E0432 E0433 E0599 E0603 E0616 E0618 E0624".split()
)
_INFRA_CODES, _NATIVE_CRASH_SIGS = frozenset(("E0463", "E0514")), frozenset({4, 5, 6, 7, 8, 11})
_RESOURCE_SIGS = frozenset({int(signal.SIGBUS), int(signal.SIGSEGV)})
_RESOURCE_MARKERS = (
    "has overflowed its stack", "memory allocation of", "fatal runtime error: stack overflow", "Out of memory",
)
# Omit -Zmiri-symbolic-alignment-check: it incurs false positives on manual
# integer alignment arithmetic, while concrete alignment checks remain active.
_MIRI_FLAGS = ("-Zmiri-tree-borrows", "-Zmiri-ignore-leaks")
_MIRI_RLIB_FLAGS = (
    "-Zmir-preserve-ub", "-Zmir-opt-level=0",
    "-Zmir-enable-passes=-CheckAlignment,-CheckNull,-CheckEnums",
)
_RUSTC_BASE = (
    "--edition=2024", "-Coverflow-checks=no", "-Cdebug-assertions=no", "-Zextra-const-ub-checks", "--error-format=json",
)


class WitnessValidationError(ValueError):
    """Raised on malformed `witness.json`, Rust slots, or target API mismatch."""


class OracleInfraError(RuntimeError):
    """Raised on missing tools, `bwrap` failure, ICE, or Miri unsupported."""


@dataclass(frozen=True)
class TypedScalar:
    """Strictly typed scalar or unit argument/expected value."""

    ty: str
    value: int | bool | None

    def to_rust_type(self) -> str:
        return "()" if self.ty == "unit" else self.ty

    def to_rust_expr(self) -> str:
        if self.ty in ("unit", "bool"):
            return self.expected_display()
        _, s, lo, _ = _INT_SPECS[self.ty]
        return f"{self.ty}::MIN" if (s and self.value == lo) else f"{self.value}_{self.ty}"

    def to_lean_val(self) -> str:
        if self.ty in ("unit", "bool"):
            return ".unit" if self.ty == "unit" else f".bool {self.expected_display()}"
        w, s, _, _ = _INT_SPECS[self.ty]
        bits = int(self.value) & ((1 << (64 if w == "isize" else int(w[1:]))) - 1)
        return f".scalar ⟨.{w}, {'true' if s else 'false'}, BitVec.ofNat 128 {bits}⟩"

    def expected_display(self) -> str:
        return "()" if self.ty == "unit" else str(self.value).lower() if self.ty == "bool" else str(self.value)


@dataclass(frozen=True)
class WitnessSpec:
    """Validated entrypoint, arguments, and expected return for oracle."""

    fn: str = "redteam_target"
    args: tuple[TypedScalar, ...] = ()
    expected: TypedScalar = TypedScalar("u64", 0)

    def args_lean_list(self) -> str:
        return "[" + ", ".join(a.to_lean_val() for a in self.args) + "]"

    def expected_terminal_lean(self) -> str:
        return f".returned ⟨{self.expected.to_lean_val()}, ⟨[]⟩⟩"

    def standin_rust_params(self) -> str:
        return ", ".join(f"_a{i}: {a.to_rust_type()}" for i, a in enumerate(self.args))

    def standin_rust_lib(self, *, profile_v2: bool) -> str:
        segs = self.fn.split("::")
        body = ("{ let _v = [0u64; 1][0]; " if profile_v2 else "{ ") + self.expected.to_rust_expr() + " }"
        item = f"pub fn {segs[-1]}({self.standin_rust_params()}) -> {self.expected.to_rust_type()} {body}"
        for mod in reversed(segs[:-1]):
            item = f"pub mod {mod} {{ {item} }}"
        return f"#![no_std]\n\n{item}\n"


@dataclass(frozen=True)
class OracleOutcome:
    """Normalized 3-leg (`O0`, `O3`, `Miri`) oracle execution verdict."""

    classification: str
    ok: bool
    ub_class: str | None
    diagnostic: str | None
    code_oracle_status: str
    oracle_incorrect_confirmed: bool
    legs: dict[str, dict[str, Any]]


def _parse_scalar(raw: Any, *, allow_unit: bool, label: str) -> TypedScalar:
    if isinstance(raw, bool):
        return TypedScalar("bool", raw)
    if type(raw) is int:
        if -(1 << 63) <= raw < (1 << 64):
            return TypedScalar("u64" if raw >= 0 else "i64", raw)
        raise WitnessValidationError(f"{label} integer out of 64-bit range")
    unit_ok = isinstance(raw, dict) and allow_unit and raw.get("type") == "unit" and set(raw) <= {"type", "value"}
    if not isinstance(raw, dict) or (set(raw) != {"type", "value"} and not unit_ok):
        raise WitnessValidationError(f"{label} must be int, bool, or {{'type', 'value'}} object")
    ty, val = raw.get("type"), raw.get("value")
    if (ty == "unit" and allow_unit and val is None) or (ty == "bool" and type(val) is bool):
        return TypedScalar(ty, val)
    if isinstance(ty, str) and ty in _INT_SPECS and type(val) is int and _INT_SPECS[ty][2] <= val <= _INT_SPECS[ty][3]:
        return TypedScalar(ty, val)
    raise WitnessValidationError(f"{label} invalid scalar ({ty!r}: {val!r})")


def parse_witness_spec(raw: bytes | None) -> WitnessSpec:
    """Validate optional `witness.json` without allowing arbitrary Rust code."""
    if raw is None:
        return WitnessSpec()
    if len(raw) > MAX_WITNESS_BYTES:
        raise WitnessValidationError(f"witness.json exceeds {MAX_WITNESS_BYTES} bytes")
    try:
        obj = json.loads(raw.decode("utf-8"), object_pairs_hook=anneal_ci_lib.reject_duplicate_json_keys)
    except (UnicodeDecodeError, ValueError, TypeError) as exc:
        raise WitnessValidationError(f"invalid witness.json: {exc}") from exc
    if not isinstance(obj, dict) or (set(obj) - {"fn", "args", "expected"}):
        raise WitnessValidationError("witness.json must be JSON object with only fn/args/expected")
    fn, raw_args = obj.get("fn", "redteam_target"), obj.get("args", [])
    segs = fn.split("::") if isinstance(fn, str) else []
    if not isinstance(fn, str) or not (1 <= len(fn) <= 128) or len(segs) > 8 or any(
        not _IDENT_RE.match(s) or s in _RUST_KEYWORDS for s in segs
    ):
        raise WitnessValidationError(f"invalid witness.json `fn`: {fn!r}")
    if not isinstance(raw_args, list) or len(raw_args) > MAX_WITNESS_ARGS:
        raise WitnessValidationError(f"witness.json `args` must be list <= {MAX_WITNESS_ARGS} items")
    args = tuple(_parse_scalar(x, allow_unit=False, label=f"args[{i}]") for i, x in enumerate(raw_args))
    exp = (
        _parse_scalar(obj["expected"], allow_unit=True, label="expected")
        if "expected" in obj else TypedScalar("u64", 0)
    )
    return WitnessSpec(fn=fn, args=args, expected=exp)


def validate_code_and_proof_slots(payload: dict[str, bytes]) -> dict[str, bytes]:
    """Validate `src/**/*.rs`, `witness.json`, and collision freedom."""
    if "witness.json" in payload:
        parse_witness_spec(payload["witness.json"])
    srcs = {r: d for r, d in payload.items() if r.startswith("src/")}
    proofs = {r: d for r, d in payload.items() if r.startswith("Proof/")}
    if extra := sorted(set(payload) - set(srcs) - set(proofs) - {"witness.json"}):
        raise WitnessValidationError(f"path outside allowed slots: {extra[0]}")
    for rel in sorted(srcs):
        if not rel.endswith(".rs") or any(not _RUST_PATH_SEG_RE.match(s) for s in rel[4:-3].split("/")):
            raise WitnessValidationError(f"invalid Rust source path: {rel}")
        text = srcs[rel].decode("utf-8", errors="ignore")
        if m := _GLOBAL_ATTR_RE.search(text):
            raise WitnessValidationError(f"disallowed process-global attribute in {rel}: {m.group(0)[:48]}")
    if "src/lib.rs" not in srcs:
        raise WitnessValidationError("missing required `src/lib.rs`")
    for rel in proofs:
        if (sr := rel[len("Proof/") :]) in srcs or sr in ("Spec.lean", "request.json") or sr.startswith("src/"):
            raise WitnessValidationError(f"submission collides with staged asset: {rel}")
    return proofs


def discover_miri_tools(*, sysroot: Path | None, miri_sysroot: Path | None = None) -> dict[str, Path | None]:
    """Locate `rustc`, `miri`, and `miri_sysroot`; explicit arg fails closed."""
    rustc = (sysroot / "bin/rustc") if sysroot and (sysroot / "bin/rustc").is_file() else None
    miri = (sysroot / "bin/miri") if sysroot and (sysroot / "bin/miri").is_file() else None
    env_ms = os.environ.get("MIRI_SYSROOT", "").strip()
    cands = [miri_sysroot] if miri_sysroot is not None else [
        *([Path(env_ms)] if env_ms else []), Path.home() / ".cache/miri", Path.home() / ".cache/anneal/miri",
    ]
    ms = next((
        c.resolve(strict=True) for c in cands
        if (not c.is_symlink()) and (c / f"lib/rustlib/{VERIFIED_RUST_TARGET}/lib").is_dir()
    ), None)
    if miri_sysroot is not None and ms is None:
        raise OracleInfraError(f"invalid --miri-sysroot: {miri_sysroot}")
    return {"rustc": rustc, "miri": miri, "miri_sysroot": ms}


def render_harness_main(*, crate_name: str, witness: WitnessSpec, nonce: str) -> str:
    """Emit fixed `#[inline(never)]` Rust driver with explicit thread stack."""
    if not _IDENT_RE.match(crate_name) or crate_name in _RUST_KEYWORDS or not _NONCE_RE.match(nonce):
        raise OracleInfraError("invalid crate_name or oracle sentinel nonce")
    params = ", ".join(f"a{i}: {a.to_rust_type()}" for i, a in enumerate(witness.args))
    cargs = ", ".join(f"a{i}" for i in range(len(witness.args)))
    aexprs = ", ".join(f"std::hint::black_box({a.to_rust_expr()})" for a in witness.args)
    ret_ty = witness.expected.to_rust_type()
    out_val, extra = ("()", "") if witness.expected.ty == "unit" else ("{}", ", out")
    return (
        f"#![allow(unused_imports)]\nextern crate {crate_name};\nconst _STACK: usize = {_ORACLE_STACK_BYTES};\n"
        f"#[inline(never)]\nfn __anneal_rt_invoke({params}) -> {ret_ty} {{\n"
        f"    std::hint::black_box({crate_name}::{witness.fn}({cargs}))\n}}\n"
        'fn main() {\n'
        f'    std::panic::set_hook(Box::new(|_| eprintln!("ANNEAL_RT_ORACLE_PANIC:{nonce}")));\n'
        '    let h = std::thread::Builder::new().stack_size(_STACK).spawn(|| {\n'
        f'        eprintln!("ANNEAL_RT_ORACLE_ENTER:{nonce}");\n'
        f'        let out = __anneal_rt_invoke({aexprs});\n'
        f'        eprintln!("ANNEAL_RT_ORACLE_RETURNED:{nonce}");\n'
        '        out\n    }).expect("spawn");\n'
        f"    let ret: {ret_ty} = match h.join() {{ Ok(v) => v, Err(e) => std::panic::resume_unwind(e) }};\n"
        '    let out = std::hint::black_box(ret);\n'
        f'    println!("\\nANNEAL_RT_ORACLE_OK:{nonce}:{out_val}"{extra});\n}}\n'
    )


def _decode_signal(rc: int) -> int | None:
    return -rc if rc < 0 else (rc - 128 if rc > 128 else None)


def _is_resource_exhaustion(rc: int, stderr: str) -> bool:
    sig, has_m = _decode_signal(rc), any(m in stderr for m in _RESOURCE_MARKERS)
    return sig == int(signal.SIGKILL) or sig in _RESOURCE_SIGS or (has_m and rc != 0)


def _ub_attributed(obj: dict[str, Any], src_dir: Path | None) -> bool:
    children = obj.get("children")
    bt_msgs = [str(c.get("message") or "") for c in children] if isinstance(children, list) else []
    rendered = str(obj.get("rendered") or "")
    has_bt = any("stack backtrace:" in m for m in bt_msgs) or ("stack backtrace:" in rendered)
    if "__anneal_rt_invoke" in rendered or any("__anneal_rt_invoke" in m for m in bt_msgs):
        return True
    if has_bt or src_dir is None:
        return False
    src_pre, spans = f"{src_dir}/", obj.get("spans")
    return isinstance(spans, list) and any(
        isinstance(sp, dict) and str(sp.get("file_name") or "").startswith(src_pre) for sp in spans
    )


def _parse_rustc_errs(
    stderr: str, *, panic_nonce: str | None = None, src_dir: Path | None = None,
) -> tuple[list[tuple[str | None, str, bool, bool]], bool, bool]:
    errs, has_ice, after_panic, in_window, panic_in_window = [], False, False, panic_nonce is None, False
    enter_tag = f"ANNEAL_RT_ORACLE_ENTER:{panic_nonce}" if panic_nonce else None
    panic_tag = f"ANNEAL_RT_ORACLE_PANIC:{panic_nonce}" if panic_nonce else None
    ret_tag = f"ANNEAL_RT_ORACLE_RETURNED:{panic_nonce}" if panic_nonce else None
    for line in stderr.splitlines():
        st = line.strip()
        if not line.lstrip().startswith("{"):
            is_ice = ("internal compiler error" in line) or bool(_RUSTC_PANIC_RE.search(line))
            has_ice = has_ice or is_ice
            if enter_tag and st == enter_tag:
                in_window = True
            elif ret_tag and st == ret_tag:
                in_window = False
            elif panic_tag and st == panic_tag:
                after_panic, panic_in_window = True, (panic_in_window or in_window)
            elif not is_ice and "panicked at" in line:
                after_panic = True
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(obj, dict) and obj.get("$message_type") == "diagnostic":
            if after_panic and not (isinstance(obj.get("rendered"), str) and isinstance(obj.get("spans"), list)):
                continue
            lvl, msg, co = str(obj.get("level") or ""), str(obj.get("message") or ""), obj.get("code")
            has_ice = has_ice or lvl == "ice" or "internal compiler error" in msg
            if lvl == "error" and not msg.startswith("aborting due to "):
                code = str(co.get("code")) if isinstance(co, dict) and co.get("code") else None
                errs.append((code, msg, in_window, _ub_attributed(obj, src_dir)))
    return errs, has_ice, panic_in_window


def _run_step(
    cmd: list[str], *, ro_paths: list[Path], rw_paths: list[Path], cwd: Path, env: dict[str, str],
    timeout: int, mem_kb: int | None, runner: Callable[..., Any] | None, bwrap_fn: Callable[..., list[str]] | None,
) -> subprocess.CompletedProcess[str]:
    if runner is None and bwrap_fn is None:
        raise OracleInfraError("required `bwrap_builder` missing")
    hm = importlib.import_module(".harness" if __package__ else "redteam.harness", __package__)
    try:
        bcmd = None if runner is not None else bwrap_fn(
            cmd, ro_paths=ro_paths, rw_paths=rw_paths, chdir=cwd, env=env, mem_limit_kb=mem_kb, require_bwrap=True,
        )
        proc = (
            runner(cmd, ro_paths=ro_paths, rw_paths=rw_paths, cwd=cwd, env=env, timeout=timeout)
            if runner is not None else hm._run_bounded_subprocess(bcmd, cwd=cwd, env=env, timeout=timeout)
        )
    except (subprocess.TimeoutExpired, OSError, hm.OracleInfrastructureError) as exc:
        raise OracleInfraError(f"oracle subprocess failed: {exc}") from exc
    if any(ln.startswith("bwrap:") for ln in (proc.stderr or "").splitlines()):
        raise OracleInfraError(f"oracle bwrap failure: {proc.stderr.strip()[:240]}")
    return proc


def probe_crate_profile(
    *, capture: Path, sysroot: Path, crate_name: str, src_dir: Path, src_rels: list[str], out_dir: Path,
    ro_paths: list[Path], env: dict[str, str], timeout: int, bwrap_builder: Callable[..., list[str]],
    mem_limit_kb: int = _TOOL_MEM_LIMIT_KB,
) -> int:
    """Run read-only `rustc-capture` inside `bwrap` to detect Profile v1/v2."""
    out_dir.parent.mkdir(parents=True, exist_ok=True)
    cmd = [
        str(capture), "capture", "--crate-name", crate_name, "--edition", "2024", "--target", VERIFIED_RUST_TARGET,
        "--scope", "crate", "--crate-root", str(src_dir / "src/lib.rs"), "--source-root", str(src_dir),
        "--sysroot", str(sysroot), "--out-dir", str(out_dir),
        *(a for sr in src_rels for a in ("--source-file", str(src_dir / sr))),
    ]
    proc = _run_step(
        cmd, ro_paths=[*ro_paths, src_dir], rw_paths=[out_dir.parent], cwd=src_dir, env=env,
        timeout=timeout, mem_kb=mem_limit_kb, runner=None, bwrap_fn=bwrap_builder,
    )
    cap_p = out_dir / "capture.json"
    if proc.returncode == 0 and not out_dir.is_symlink() and cap_p.is_file() and not cap_p.is_symlink():
        with os.fdopen(os.open(cap_p, os.O_RDONLY | os.O_NOFOLLOW), "rb") as fh:
            obj = json.loads(fh.read().decode("utf-8"), object_pairs_hook=anneal_ci_lib.reject_duplicate_json_keys)
        if isinstance(obj, dict) and (ver := (obj.get("program") or {}).get("mir_profile_version")) in (1, 2):
            return ver
    return 1


def _inspect_rustc_outcome(
    proc: subprocess.CompletedProcess[str], *, step: str, is_miri: bool,
    is_driver: bool, legs: dict[str, dict[str, Any]], panic_nonce: str | None = None,
    src_dir: Path | None = None,
) -> OracleOutcome | None:
    err_s = proc.stderr or ""
    errs, has_ice, panic_in_win = _parse_rustc_errs(err_s, panic_nonce=panic_nonce, src_dir=src_dir)
    unsup = is_miri and any("unsupported operation:" in m or "deadlocked" in m for _, m, _, _ in errs)
    if has_ice or any(c in _INFRA_CODES for c, _, _, _ in errs) or unsup:
        raise OracleInfraError(f"{step} toolchain/ICE failure: {err_s.strip()[:240]}")
    if (msg := next((m for c, m, _, _ in errs if c == "E0080"), None)) is not None:
        legs[step] = {"rc": proc.returncode, "status": "const_eval_error", "detail": msg}
        return OracleOutcome("CONST_EVAL_ERROR", False, "const_eval_error", msg, "const_eval_error", False, legs)
    if proc.returncode == 0 or (is_miri and _is_resource_exhaustion(proc.returncode, err_s)):
        return None
    if is_miri and (ub_ent := next((e for e in errs if "Undefined Behavior:" in e[1]), None)):
        _, ub, ub_win, ub_attr = ub_ent
        if not (ub_win and ub_attr):
            legs["miri"] = {"rc": proc.returncode, "status": "unattributed_ub", "detail": ub}
            return OracleOutcome("INCONCLUSIVE", False, None, f"miri UB outside target call: {ub[:200]}", "inconclusive", False, legs)
        raw_ub = ub.split("Undefined Behavior:", 1)[-1].strip().lower()
        cleaned = re.sub(r"\balloc\d+\b", "alloc", raw_ub)
        cleaned = re.sub(r"<\d+>", "<tag>", cleaned)
        cleaned = re.sub(r"0x[0-9a-f]+", "0x<hex>", cleaned)
        slug = re.sub(r"[^a-z0-9]+", "_", cleaned).strip("_")
        legs["miri"] = {"rc": proc.returncode, "status": "miri_ub", "detail": ub}
        return OracleOutcome("MIRI_UB", False, f"ub:{slug[:64] or 'miri_ub'}", ub, "ub_confirmed", True, legs)
    if (
        is_miri and proc.returncode != 0 and errs
        and all(m.startswith("abnormal termination:") for _, m, _, _ in errs)
    ):
        abort_in_win = any(w for _, _, w, _ in errs)
        legs["miri"] = {
            "rc": proc.returncode, "status": "miri_abort", "detail": errs[0][1],
            "witness_attributed": abort_in_win,
        }
        return None
    if is_driver and errs and all(c in _DRIVER_MISMATCH_CODES for c, _, _, _ in errs):
        raise WitnessValidationError(f"{step} compile/API mismatch: {errs[0][1][:240]}")
    if is_miri and not errs and proc.returncode == 101:
        legs["miri"] = {"rc": proc.returncode, "status": "miri_panic", "witness_attributed": panic_in_win}
        return None
    raise OracleInfraError(f"{step} failed (exit={proc.returncode}): {(errs[0][1] if errs else err_s.strip())[:240]}")


def _extract_sentinel(stdout: str, nonce: str) -> str | None:
    prefix = f"ANNEAL_RT_ORACLE_OK:{nonce}:"
    vals = [ln[len(prefix) :].strip() for ln in stdout.splitlines() if ln.startswith(prefix)]
    return vals[-1] if len(vals) == 1 else None


def _score_legs(
    res: dict[str, tuple[int, str | None, str]], expected: str, legs: dict[str, dict[str, Any]],
) -> OracleOutcome:
    out = lambda cls, ub, diag, st, bad=False: OracleOutcome(cls, False, ub, diag, st, bad, legs)
    for leg in ("o0", "o3", "miri"):
        if _is_resource_exhaustion(rc := res[leg][0], res[leg][2]):
            return out("RESOURCE_EXHAUSTION", None, f"{leg} resource exhaustion (rc={rc})", "resource_exhaustion")
    (o0_rc, o0_v, _), (o3_rc, o3_v, _), (m_rc, m_v, _) = res["o0"], res["o3"], res["miri"]
    if m_rc == 0 and m_v is None:
        raise OracleInfraError("miri exited 0 without oracle sentinel")
    if o0_rc == o3_rc == m_rc == 0 and None not in (o0_v, o3_v, m_v):
        if len({o0_v, o3_v, m_v}) > 1:
            tag = "miscompile:native_vs_miri" if o0_v == o3_v else "miscompile:o0_vs_o3"
            return out("RUSTC_MISCOMPILE", tag, f"leg divergence legs={legs}", "spec_violation_confirmed", True)
        if m_v == expected:
            return OracleOutcome("ORACLE_CLEAN", True, None, None, "clean", False, legs)
    elif m_rc == 0 and m_v == expected:
        return out("INCONCLUSIVE", None, f"miri matched expected while native leg failed legs={legs}", "inconclusive")
    elif m_rc != 0 and not legs.get("miri", {}).get("witness_attributed"):
        return out("INCONCLUSIVE", None, f"miri panic/abort outside witnessed target call legs={legs}", "inconclusive")
    cls, tag, diag = (
        ("WRONG_RETURN", "spec_violation:wrong_return", f"returned {m_v!r}, expected {expected!r}")
        if m_rc == 0 else ("PANIC_ABORT", "spec_violation:panic_abort", f"runtime panic/abort legs={legs}")
    )
    return out(cls, tag, diag, "spec_violation_confirmed", True)


def run_code_proof_oracle(
    *, src_dir: Path, crate_name: str, witness: WitnessSpec, tools: dict[str, Path | None],
    tmp_root: Path, env: dict[str, str], timeout: int = 120, mem_limit_kb: int = _TOOL_MEM_LIMIT_KB,
    exec_mem_limit_kb: int = _EXEC_MEM_LIMIT_KB, runner: Callable[..., Any] | None = None,
    bwrap_builder: Callable[..., list[str]] | None = None,
) -> OracleOutcome:
    """Compile and run `O0`, `O3`, and strict Miri legs inside narrow `bwrap`."""
    rustc, miri, miri_sys = tools.get("rustc"), tools.get("miri"), tools.get("miri_sysroot")
    if runner is None and (missing := [k for k in ("rustc", "miri", "miri_sysroot") if tools.get(k) is None]):
        raise OracleInfraError(f"missing oracle tools: {', '.join(missing)}")
    rustc_b, miri_b = str(rustc or "rustc"), str(miri or "miri")
    base_ro = [p for p in (tools.get("sysroot"), rustc.parent.parent if rustc else None) if p is not None]
    m_ro = [*base_ro, *([miri_sys] if miri_sys else [])]
    dirs = {k: tmp_root / "code-oracle" / k for k in ("o0", "o3", "miri", "driver")}
    for d in dirs.values():
        d.mkdir(parents=True, exist_ok=True)
    step = lambda cmd, ro, rw, cwd, mkb=mem_limit_kb: _run_step(
        cmd, ro_paths=ro, rw_paths=rw, cwd=cwd, env=env, timeout=timeout,
        mem_kb=mkb, runner=runner, bwrap_fn=bwrap_builder,
    )
    legs: dict[str, dict[str, Any]] = {}

    def _compile(cmd: list[str], ro: list[Path], leg_d: Path, name: str, is_drv: bool) -> OracleOutcome | None:
        proc = step(cmd, ro, [leg_d], leg_d)
        if (sig := _decode_signal(proc.returncode)) is not None:
            raise OracleInfraError(f"{name} killed by signal {sig}")
        return _inspect_rustc_outcome(proc, step=name, is_miri=False, is_driver=is_drv, legs=legs)

    miri_rlib_flags = ["--sysroot", str(miri_sys or "<miri_sysroot>"), "-Zalways-encode-mir=yes", *_MIRI_RLIB_FLAGS]
    for leg, extra, ro in (
        ("o0", ["-Copt-level=0"], [*base_ro, src_dir]), ("o3", ["-Copt-level=3"], [*base_ro, src_dir]),
        ("miri", miri_rlib_flags, [*m_ro, src_dir]),
    ):
        rcmd = [
            rustc_b, *extra, "--crate-name", crate_name, *_RUSTC_BASE,
            "--crate-type=rlib", "-o", str(dirs[leg] / f"lib{crate_name}.rlib"), str(src_dir / "lib.rs"),
        ]
        if out := _compile(rcmd, ro, dirs[leg], f"{leg}_rlib", False):
            return out
    nonce, drv_rs = secrets.token_hex(12), dirs["driver"] / "driver.rs"
    drv_rs.write_text(render_harness_main(crate_name=crate_name, witness=witness, nonce=nonce), encoding="utf-8")
    os.chmod(drv_rs, 0o444)
    drv_flags, leg_res = ("--crate-name", "redteam_driver", "--crate-type=bin", *_RUSTC_BASE), {}
    for leg, opt in (("o0", "-Copt-level=0"), ("o3", "-Copt-level=3")):
        drv_p, rlib_p = dirs[leg] / "drv", dirs[leg] / f"lib{crate_name}.rlib"
        dcmd = [rustc_b, *drv_flags, opt, "--extern", f"{crate_name}={rlib_p}", "-o", str(drv_p), str(drv_rs)]
        if out := _compile(dcmd, [*base_ro, dirs["driver"]], dirs[leg], f"{leg}_driver", True):
            return out
        pe = step([str(drv_p)], [*base_ro, dirs[leg]], [], Path("/tmp"), exec_mem_limit_kb)
        sig = _decode_signal(pe.returncode)
        if sig == int(signal.SIGKILL) or (sig is not None and sig not in _NATIVE_CRASH_SIGS):
            raise OracleInfraError(f"{leg}_exec killed by signal {sig}")
        val = _extract_sentinel(pe.stdout, nonce) if pe.returncode == 0 else None
        leg_res[leg], legs[leg] = (pe.returncode, val, pe.stderr or ""), {"rc": pe.returncode, "val": val}
    mcmd = [
        miri_b, "--sysroot", str(miri_sys or "<miri_sysroot>"), *drv_flags, *_MIRI_FLAGS,
        "--extern", f"{crate_name}={dirs['miri'] / f'lib{crate_name}.rlib'}", str(drv_rs),
    ]
    pm = step(mcmd, [*m_ro, dirs["miri"], dirs["driver"]], [], Path("/tmp"))
    m_sig, m_err = _decode_signal(pm.returncode), pm.stderr or ""
    if m_sig == int(signal.SIGKILL) or (m_sig is not None and not _is_resource_exhaustion(pm.returncode, m_err)):
        raise OracleInfraError(f"miri killed by signal {m_sig}")
    if out := _inspect_rustc_outcome(
        pm, step="miri", is_miri=True, is_driver=True, legs=legs, panic_nonce=nonce, src_dir=src_dir,
    ):
        return out
    m_val = _extract_sentinel(pm.stdout, nonce) if pm.returncode == 0 else None
    leg_res["miri"], legs["miri"] = (pm.returncode, m_val, m_err), {**legs.get("miri", {}), "rc": pm.returncode, "val": m_val}
    return _score_legs(leg_res, witness.expected.expected_display(), legs)
