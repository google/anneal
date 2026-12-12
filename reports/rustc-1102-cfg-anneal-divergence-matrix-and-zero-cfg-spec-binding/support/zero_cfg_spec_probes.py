#!/usr/bin/env python3
"""Reproducible probes for zero-`--cfg-anneal` spec binding alternatives
(structured doc comments, unconditional no-op attribute proc-macro,
`#![register_tool(anneal)]`, and external out-of-band `DefPathHash` stability).

Usage:
  python3 zero_cfg_spec_probes.py --driver /tmp/mir_equiv_driver
"""

import argparse
import json
import os
import pathlib
import subprocess
import tempfile


def run_driver(driver: pathlib.Path, code: str, extra_args: list[str], crate_name: str = "alt_probe"):
    with tempfile.TemporaryDirectory(prefix="zcfg_") as td:
        td = pathlib.Path(td)
        rs = td / "lib.rs"
        rs.write_text(code)
        out_dir = td / "out"
        out_dir.mkdir()
        rlib = td / f"lib{crate_name}.rlib"
        env = dict(os.environ)
        env["MIR_CAPTURE_OUT_DIR"] = str(out_dir)
        env["MIR_CAPTURE_CRATE"] = crate_name
        proc = subprocess.run(
            [str(driver), "--crate-name", crate_name, "--crate-type=lib", "--edition=2021",
             "-Z", "mir-opt-level=0", "-Z", "mir-preserve-ub=yes",
             "-o", str(rlib), str(rs)] + extra_args,
            env=env, capture_output=True, text=True,
        )
        snaps = [json.loads(f.read_text()) for f in sorted(out_dir.glob("*.json"))]
        return proc.returncode, snaps[0] if snaps else None, proc.stderr


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--driver", type=pathlib.Path, default=pathlib.Path("/tmp/mir_equiv_driver"))
    args = ap.parse_args()

    plain = (
        "pub struct Header { pub a: u32, pub b: u32 }\n"
        "impl Header {\n"
        "    pub fn sum(&self) -> u32 { self.a.wrapping_add(self.b) }\n"
        "}\n"
        "pub fn add_hdr(h: &Header) -> u32 { h.sum() }\n"
    )
    _, s_base, _ = run_driver(args.driver, plain, ["-C", "metadata=aaa111"])
    _, s_meta, _ = run_driver(args.driver, plain, ["-C", "metadata=bbb222"])
    _, s_opt3, _ = run_driver(args.driver, plain, ["-C", "metadata=aaa111", "-C", "opt-level=3"])
    _, s_impl, _ = run_driver(
        args.driver,
        "pub struct Header { pub a: u32, pub b: u32 }\n"
        "impl Header { pub fn extra(&self) -> u32 { self.a } }\n"
        "impl Header { pub fn sum(&self) -> u32 { self.a.wrapping_add(self.b) } }\n"
        "pub fn add_hdr(h: &Header) -> u32 { h.sum() }\n",
        ["-C", "metadata=aaa111"],
    )

    def dphs(s):
        return {
            "stable_crate_id": s["stable_crate_id"],
            "bodies": {b["def_path"]: b["def_path_hash"] for b in s["bodies"]},
        }

    print(json.dumps({
        "base_meta_aaa111": dphs(s_base),
        "different_metadata_bbb222": dphs(s_meta),
        "opt_level_3_same_metadata": dphs(s_opt3),
        "inserted_prior_inherent_impl": dphs(s_impl),
    }, indent=2))


if __name__ == "__main__":
    main()
