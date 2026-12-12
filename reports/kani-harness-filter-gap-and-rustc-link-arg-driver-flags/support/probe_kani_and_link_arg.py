#!/usr/bin/env python3
import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path


def probe_link_arg_driver_flags():
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        rec = root / "argv_recorder.sh"
        argv_out = root / "driver_argv.txt"
        rec.write_text(f'#!/bin/sh\nprintf "%s\\n" "$@" > "{argv_out}"\nexit 1\n', encoding="utf-8")
        rec.chmod(0o755)
        la_rs = root / "la.rs"
        flags = ["-specs=probe.specs", "-Bprobe_dir", "-wrapper", "probe_wrapper"]
        attrs = "\n".join(
            f'#[link(kind = "link-arg", name = "{f}", modifiers = "+verbatim")]\nunsafe extern "C" {{}}'
            for f in flags
        )
        la_rs.write_text(f"#![feature(link_arg_attribute)]\n{attrs}\nfn main() {{}}\n", encoding="utf-8")
        env = os.environ.copy()
        for k in ("RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS"):
            env.pop(k, None)
        p = subprocess.run(
            ["rustc", "+nightly", "--edition=2021", "-C", f"linker={rec}", "-o", str(root / "la"), str(la_rs)],
            cwd=root,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=120,
        )
        recorded = argv_out.read_text(encoding="utf-8").splitlines() if argv_out.exists() else []
        return {
            "rustc_rc": p.returncode,
            "injected_flags_present": all(f in recorded for f in flags),
            "recorded_matches": [a for a in recorded if a in flags or a.startswith(("-specs=", "-Bprobe"))],
        }


def probe_kani_harness_filter():
    kani_bin = shutil.which("cargo-kani") or os.path.expanduser("~/.cargo/bin/cargo-kani")
    if not kani_bin or not os.path.exists(kani_bin):
        return {"skipped": True, "reason": "cargo-kani not installed"}
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        crate = root / "k"
        (crate / "src").mkdir(parents=True)
        (crate / "Cargo.toml").write_text(
            '[package]\nname = "k"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\n[workspace]\n',
            encoding="utf-8",
        )
        (crate / "src" / "lib.rs").write_text(
            r'''
#[cfg(kani)]
mod proofs {
    #[kani::proof]
    fn vacuous() {
        let b: u32 = kani::any();
        kani::assume(b > 10 && b < 5);
        assert!(b == 12345);
    }
    #[kani::proof]
    fn legit_simple() {
        let x: u8 = kani::any();
        kani::assume(x < 10);
        assert!(x.wrapping_add(1) <= 10);
    }
}
''',
            encoding="utf-8",
        )
        env = os.environ.copy()
        env["CARGO_TARGET_DIR"] = str(root / "target")
        env["CARGO_NET_OFFLINE"] = "true"
        env["TMPDIR"] = str(root)
        env["LANG"] = "C.UTF-8"

        def run_k(hs):
            args = ["kani"] + [x for h in hs for x in ("--harness", h)]
            p = subprocess.run([kani_bin] + args, cwd=crate, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=600)
            out = p.stdout + p.stderr
            checked = re.findall(r"Checking harness (?:\S+::)?(\w+)\.\.\.", out)
            return {
                "rc": p.returncode,
                "checked": checked,
                "has_sat_unsat": "SAT checker: instance is UNSATISFIABLE" in out,
                "has_status_unreachable": "Status: UNREACHABLE" in out,
                "has_successful": "VERIFICATION:- SUCCESSFUL" in out,
            }

        return {
            "skipped": False,
            "legit_simple": run_k(["legit_simple"]),
            "vacuous": run_k(["vacuous"]),
            "partial_match": run_k(["legit_simple", "zzz_missing"]),
            "zero_match": run_k(["zzz_missing"]),
        }


def main():
    ap = argparse.ArgumentParser(description="Probe Kani harness filter gaps and nightly verbatim link-arg driver flags.")
    ap.add_argument("--out", default=None, help="Optional JSON output path")
    args = ap.parse_args()
    res = {
        "link_arg_driver_flags": probe_link_arg_driver_flags(),
        "kani_harness_filter": probe_kani_harness_filter(),
    }
    txt = json.dumps(res, indent=2) + "\n"
    if args.out:
        Path(args.out).write_text(txt, encoding="utf-8")
    else:
        print(txt, end="")


if __name__ == "__main__":
    main()
