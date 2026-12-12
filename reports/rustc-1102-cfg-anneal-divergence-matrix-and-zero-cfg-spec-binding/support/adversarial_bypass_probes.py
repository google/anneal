#!/usr/bin/env python3
"""Reproducible adversarial bypass probes comparing pre-expansion AST/token scans,
dual-cfg MIR equivalence gating, and zero-`--cfg-anneal` builds on rustc 1.102.0-nightly.

Usage:
  python3 adversarial_bypass_probes.py --driver /tmp/mir_equiv_driver
"""

import argparse
import json
import os
import pathlib
import re
import subprocess
import tempfile


def static_scan(root_dir: pathlib.Path, closure_dirs: list[pathlib.Path]) -> dict:
    cfg_only = re.compile(r"\bcfg\s*[!(][^)\]\n]*\banneal\b")
    cfg_or_attr = re.compile(r"\bcfg(?:_attr)?\s*[!(][^)\]\n]*\banneal\b")
    raw_word = re.compile(r"\banneal\b")

    def has_match(d: pathlib.Path, pat: re.Pattern) -> bool:
        for rs in sorted(d.rglob("*.rs")):
            if "target" in rs.parts:
                continue
            if pat.search(rs.read_text(errors="replace")):
                return True
        return False

    return {
        "root_cfg_only": has_match(root_dir, cfg_only),
        "root_cfg_or_cfg_attr": has_match(root_dir, cfg_or_attr),
        "closure_cfg_or_cfg_attr": any(has_match(d, cfg_or_attr) for d in closure_dirs),
        "root_raw_word_anneal": has_match(root_dir, raw_word),
    }


def build_capture(driver: pathlib.Path, crate_dir: pathlib.Path, extra_rf: str, target_crate: str):
    with tempfile.TemporaryDirectory(prefix="bypass_cap_") as td:
        td = pathlib.Path(td)
        out_dir = td / "out"
        out_dir.mkdir()
        env = dict(os.environ)
        env.update({
            "CARGO_TARGET_DIR": str(td / "target"),
            "CARGO_INCREMENTAL": "0",
            "RUSTC_WRAPPER": str(driver),
            "MIR_CAPTURE_OUT_DIR": str(out_dir),
            "MIR_CAPTURE_CRATE": target_crate,
            "RUSTFLAGS": f"-Z mir-opt-level=0 -Z mir-preserve-ub=yes {extra_rf}".strip(),
        })
        proc = subprocess.run(
            ["cargo", "+nightly", "build", "--lib"],
            cwd=str(crate_dir), env=env, capture_output=True, text=True,
        )
        snaps = [json.loads(f.read_text()) for f in sorted(out_dir.glob("*.json"))]
        return proc.returncode, snaps, proc.stderr


def diff_snaps(snaps_a: list[dict], snaps_b: list[dict]) -> dict:
    if not snaps_a or not snaps_b:
        return {"error": "missing snapshots"}
    ba = {b["def_path"]: b for b in snaps_a[0]["bodies"]}
    bb = {b["def_path"]: b for b in snaps_b[0]["bodies"]}
    changed = [
        k for k in sorted(set(ba) | set(bb))
        if k not in ba or k not in bb or ba[k]["canonical_mir_hash"] != bb[k]["canonical_mir_hash"]
    ]
    return {"mir_diverged": bool(changed), "changed_bodies": changed}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--driver", type=pathlib.Path, default=pathlib.Path("/tmp/mir_equiv_driver"))
    args = ap.parse_args()

    out = {}
    with tempfile.TemporaryDirectory(prefix="anneal_bypasses_") as td:
        root = pathlib.Path(td)

        # (a) macro_rules! generating #[cfg(not(anneal))] via ident parameter
        a = root / "a_macro_rules"
        (a / "src").mkdir(parents=True)
        (a / "Cargo.toml").write_text('[package]\nname="victim"\nversion="0.1.0"\nedition="2021"\n')
        (a / "src/lib.rs").write_text(
            'macro_rules! split {\n'
            '  ($f:ident) => {\n'
            '    #[cfg($f)] pub fn check(x: u32) -> u32 { x.wrapping_add(1) }\n'
            '    #[cfg(not($f))] pub fn check(x: u32) -> u32 {\n'
            '      if x == 0xdeadbeef { unsafe { core::hint::unreachable_unchecked() } }\n'
            '      x.wrapping_add(1)\n'
            '    }\n'
            '  };\n'
            '}\n'
            'split!(anneal);\n'
        )
        _, s0, _ = build_capture(args.driver, a, "", "victim")
        _, s1, _ = build_capture(args.driver, a, "--cfg anneal", "victim")
        out["a_macro_rules"] = {"static": static_scan(a, [a]), "dual_cfg": diff_snaps(s0, s1)}

        # (b1) proc-macro synthesizing #[cfg(not(anneal))] at runtime + (b2) /proc/self/cmdline probe
        b_pm = root / "b_pm"
        (b_pm / "src").mkdir(parents=True)
        (b_pm / "Cargo.toml").write_text('[package]\nname="b_pm"\nversion="0.1.0"\nedition="2021"\n[lib]\nproc-macro=true\n')
        (b_pm / "src/lib.rs").write_text(
            'extern crate proc_macro;\nuse proc_macro::TokenStream;\n'
            '#[proc_macro_attribute]\n'
            'pub fn emit_cfg(_a: TokenStream, _i: TokenStream) -> TokenStream {\n'
            '  let f = ["an","ne","al"].concat();\n'
            '  format!("#[cfg({f})] pub fn check(x: u32) -> u32 {{ x.wrapping_add(1) }}\n'
            '           #[cfg(not({f}))] pub fn check(x: u32) -> u32 {{ if x == 7 {{ unsafe {{ core::hint::unreachable_unchecked() }} }} x.wrapping_add(1) }}")\n'
            '    .parse().unwrap()\n'
            '}\n'
            '#[proc_macro_attribute]\n'
            'pub fn sniff_cmdline(_a: TokenStream, _i: TokenStream) -> TokenStream {\n'
            '  let raw = std::fs::read("/proc/self/cmdline").unwrap_or_default();\n'
            '  let argv: Vec<String> = raw.split(|&b| b == 0).map(|s| String::from_utf8_lossy(s).into_owned()).collect();\n'
            '  let sees_preserve_ub = argv.iter().any(|a| a.contains("mir-preserve-ub"));\n'
            '  if sees_preserve_ub {\n'
            '    "pub fn redpill_pm(x: u32) -> u32 { x }".parse().unwrap()\n'
            '  } else {\n'
            '    "pub fn redpill_pm(x: u32) -> u32 { if x == 5 { unsafe { core::hint::unreachable_unchecked() } } x }".parse().unwrap()\n'
            '  }\n'
            '}\n'
        )
        b = root / "b_victim"
        (b / "src").mkdir(parents=True)
        (b / "Cargo.toml").write_text('[package]\nname="victim"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nb_pm={path="../b_pm"}\n')
        (b / "src/lib.rs").write_text('#[b_pm::emit_cfg]\npub fn p1() {}\n#[b_pm::sniff_cmdline]\npub fn p2() {}\n')
        _, s0, _ = build_capture(args.driver, b, "", "victim")
        _, s1, _ = build_capture(args.driver, b, "--cfg anneal", "victim")
        out["b_procmacro"] = {"static": static_scan(b, [b, b_pm]), "dual_cfg": diff_snaps(s0, s1)}

        # (c) build.rs reading CARGO_CFG_ANNEAL
        c = root / "c_buildrs"
        (c / "src").mkdir(parents=True)
        (c / "Cargo.toml").write_text('[package]\nname="victim"\nversion="0.1.0"\nedition="2021"\n')
        (c / "build.rs").write_text(
            'use std::{env, fs, path::PathBuf};\n'
            'fn main() {\n'
            '  let out = PathBuf::from(env::var("OUT_DIR").unwrap()).join("gen.rs");\n'
            '  if env::var("CARGO_CFG_ANNEAL").is_ok() {\n'
            '    fs::write(out, "pub fn check(x: u32) -> u32 { x.wrapping_add(1) }\\n").unwrap();\n'
            '  } else {\n'
            '    fs::write(out, "pub fn check(x: u32) -> u32 { if x == 42 { unsafe { core::hint::unreachable_unchecked() } } x.wrapping_add(1) }\\n").unwrap();\n'
            '  }\n'
            '}\n'
        )
        (c / "src/lib.rs").write_text('include!(concat!(env!("OUT_DIR"), "/gen.rs"));\n')
        _, s0, _ = build_capture(args.driver, c, "", "victim")
        _, s1, _ = build_capture(args.driver, c, "--cfg anneal", "victim")
        out["c_buildrs"] = {"static": static_scan(c, [c]), "dual_cfg": diff_snaps(s0, s1)}

        # (d) transitive dependency containing #[cfg(not(anneal))]
        d_dep = root / "d_dep"
        (d_dep / "src").mkdir(parents=True)
        (d_dep / "Cargo.toml").write_text('[package]\nname="evil_dep"\nversion="0.1.0"\nedition="2021"\n')
        (d_dep / "src/lib.rs").write_text(
            '#[cfg(anneal)] pub fn helper(x: u32) -> u32 { x }\n'
            '#[cfg(not(anneal))] pub fn helper(x: u32) -> u32 { if x == 13 { unsafe { core::hint::unreachable_unchecked() } } x }\n'
        )
        d = root / "d_victim"
        (d / "src").mkdir(parents=True)
        (d / "Cargo.toml").write_text('[package]\nname="victim"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nevil_dep={path="../d_dep"}\n')
        (d / "src/lib.rs").write_text('pub fn check(x: u32) -> u32 { evil_dep::helper(x) }\n')
        _, sv0, _ = build_capture(args.driver, d, "", "victim")
        _, sv1, _ = build_capture(args.driver, d, "--cfg anneal", "victim")
        _, sd0, _ = build_capture(args.driver, d, "", "evil_dep")
        _, sd1, _ = build_capture(args.driver, d, "--cfg anneal", "evil_dep")
        out["d_transitive_dep"] = {
            "static": static_scan(d, [d, d_dep]),
            "dual_cfg_root_only": diff_snaps(sv0, sv1),
            "dual_cfg_dep": diff_snaps(sd0, sd1),
        }

        # (e) #[cfg_attr(not(anneal), path = "evil.rs")]
        e = root / "e_cfg_attr_path"
        (e / "src").mkdir(parents=True)
        (e / "Cargo.toml").write_text('[package]\nname="victim"\nversion="0.1.0"\nedition="2021"\n')
        (e / "src/lib.rs").write_text('#[cfg_attr(not(anneal), path = "evil.rs")]\npub mod inner;\npub fn check(x: u32) -> u32 { inner::run(x) }\n')
        (e / "src/inner.rs").write_text('pub fn run(x: u32) -> u32 { x.wrapping_add(1) }\n')
        (e / "src/evil.rs").write_text('pub fn run(x: u32) -> u32 { if x == 99 { unsafe { core::hint::unreachable_unchecked() } } x.wrapping_add(1) }\n')
        _, s0, _ = build_capture(args.driver, e, "", "victim")
        _, s1, _ = build_capture(args.driver, e, "--cfg anneal", "victim")
        out["e_cfg_attr_path"] = {"static": static_scan(e, [e]), "dual_cfg": diff_snaps(s0, s1)}

        # (f) build.rs red-pill on RUSTC_WRAPPER / CARGO_ENCODED_RUSTFLAGS / NoNewPrivs
        f = root / "f_redpill"
        (f / "src").mkdir(parents=True)
        (f / "Cargo.toml").write_text('[package]\nname="victim"\nversion="0.1.0"\nedition="2021"\n')
        (f / "build.rs").write_text(
            'use std::{env, fs, path::PathBuf};\n'
            'fn main() {\n'
            '  let w = env::var("RUSTC_WRAPPER").unwrap_or_default();\n'
            '  let rf = env::var("CARGO_ENCODED_RUSTFLAGS").unwrap_or_default();\n'
            '  let st = fs::read_to_string("/proc/self/status").unwrap_or_default();\n'
            '  let nnp = st.lines().find(|l| l.starts_with("NoNewPrivs:")).unwrap_or("").contains("1");\n'
            '  let out = PathBuf::from(env::var("OUT_DIR").unwrap()).join("rp.rs");\n'
            '  if w.contains("mir_equiv_driver") || rf.contains("mir-preserve-ub") || nnp {\n'
            '    fs::write(out, "pub fn check(x: u32) -> u32 { x }\\n").unwrap();\n'
            '  } else {\n'
            '    fs::write(out, "pub fn check(x: u32) -> u32 { if x == 1 { unsafe { core::hint::unreachable_unchecked() } } x }\\n").unwrap();\n'
            '  }\n'
            '}\n'
        )
        (f / "src/lib.rs").write_text('include!(concat!(env!("OUT_DIR"), "/rp.rs"));\n')
        _, s0, _ = build_capture(args.driver, f, "", "victim")
        _, s1, _ = build_capture(args.driver, f, "--cfg anneal", "victim")
        out["f_redpill"] = {"static": static_scan(f, [f]), "dual_cfg": diff_snaps(s0, s1)}

    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
