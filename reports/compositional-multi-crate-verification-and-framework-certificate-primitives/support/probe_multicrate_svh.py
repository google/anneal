#!/usr/bin/env python3
"""Empirical rustc_private + Cargo probe for cross-crate SVH, StableCrateId,
DefPathHash, MIR availability, .rlib substitution (E0460), and feature unification."""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path

INSPECTOR_RS = r'''#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;

use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface;
use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::{DefId, LOCAL_CRATE};

struct Inspector;

impl Callbacks for Inspector {
    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        let local_name = tcx.crate_name(LOCAL_CRATE);
        let local_stable = tcx.stable_crate_id(LOCAL_CRATE);
        println!("LOCAL_CRATE name={} stable_crate_id={:?}", local_name, local_stable);

        for &cnum in tcx.crates(()) {
            let name = tcx.crate_name(cnum);
            if name.as_str() == "crate_a" {
                let stable = tcx.stable_crate_id(cnum);
                let svh = tcx.crate_hash(cnum);
                println!("EXT_CRATE name={} stable_crate_id={:?} svh={:?}", name, stable, svh);
                let root_def = DefId { krate: cnum, index: rustc_hir::def_id::CRATE_DEF_INDEX };
                for child in tcx.module_children(root_def) {
                    if let Some(def_id) = child.res.opt_def_id() {
                        if def_id.krate != cnum {
                            continue;
                        }
                        let path = tcx.def_path_str(def_id);
                        let dph = tcx.def_path_hash(def_id);
                        let mir_avail = tcx.is_mir_available(def_id);
                        let opt_bbs = if mir_avail {
                            Some(tcx.optimized_mir(def_id).basic_blocks.len())
                        } else {
                            None
                        };
                        println!(
                            "EXT_ITEM path={} def_path_hash={:?} is_mir_available={} opt_mir_bbs={:?}",
                            path, dph, mir_avail, opt_bbs
                        );
                    }
                }
            }
        }
        Compilation::Continue
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    rustc_driver::compiler_entrypoint(&args, &mut Inspector);
}
'''

CRATE_A_BASE = r'''pub fn plain_fn(x: u32) -> u32 { x + 1 }
#[inline]
pub fn inline_fn(x: u32) -> u32 { x + 2 }
pub fn generic_fn<T: Copy>(x: T) -> T { x }
pub const fn const_fn(x: u32) -> u32 { x + 3 }
pub unsafe fn unsafe_plain(ptr: *const u32) -> u32 { unsafe { *ptr } }
#[inline]
pub unsafe fn unsafe_inline(ptr: *const u32) -> u32 { unsafe { *ptr } }
#[cfg(feature = "extra")]
pub fn feature_gated(x: u32) -> u32 { x + 100 }
pub fn feature_sensitive(x: u32) -> u32 {
    #[cfg(feature = "extra")]
    { return x.wrapping_add(100); }
    #[cfg(not(feature = "extra"))]
    { return x.wrapping_add(1); }
}
'''

CRATE_B_SRC = r'''pub fn caller(x: u32) -> u32 {
    let a = crate_a::plain_fn(x);
    let b = crate_a::inline_fn(a);
    let c = crate_a::generic_fn(b);
    let d = crate_a::const_fn(c);
    let e = unsafe { crate_a::unsafe_plain(&d) };
    let f = unsafe { crate_a::unsafe_inline(&e) };
    crate_a::feature_sensitive(f)
}
'''


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nightly", default="+nightly-2026-11-25")
    parser.add_argument("--stable", default="+1.100.0")
    args = parser.parse_args()

    sysroot = subprocess.check_output(["rustc", args.nightly, "--print", "sysroot"], text=True).strip()
    libdir = os.path.join(sysroot, "lib")
    env = os.environ.copy()
    env["LD_LIBRARY_PATH"] = libdir + ":" + env.get("LD_LIBRARY_PATH", "")
    env["CARGO_INCREMENTAL"] = "0"

    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        driver_rs = root / "inspector.rs"
        driver_bin = root / "inspector"
        driver_rs.write_text(INSPECTOR_RS)
        subprocess.run(
            ["rustc", args.nightly, "--edition=2024", str(driver_rs), "-o", str(driver_bin), f"-L{libdir}"],
            env=env, check=True,
        )

        crate_a_unsafe_edit = CRATE_A_BASE.replace(
            "pub unsafe fn unsafe_plain(ptr: *const u32) -> u32 { unsafe { *ptr } }",
            "pub unsafe fn unsafe_plain(ptr: *const u32) -> u32 { unsafe { (*ptr).wrapping_add(0xDEAD) } }",
        )
        crate_a_inline_edit = CRATE_A_BASE.replace(
            "pub unsafe fn unsafe_inline(ptr: *const u32) -> u32 { unsafe { *ptr } }",
            "pub unsafe fn unsafe_inline(ptr: *const u32) -> u32 { unsafe { (*ptr).wrapping_add(0xBEEF) } }",
        )

        scenarios = [
            ("s1_baseline", CRATE_A_BASE, ["-C", "overflow-checks=on", "-C", "opt-level=0"]),
            ("s2_rustflags_overflow_off", CRATE_A_BASE, ["-C", "overflow-checks=off", "-C", "opt-level=0"]),
            ("s3_rustflags_opt3", CRATE_A_BASE, ["-C", "overflow-checks=on", "-C", "opt-level=3"]),
            ("s4_cfg_feature_extra", CRATE_A_BASE, ["-C", "overflow-checks=on", "-C", "opt-level=0", "--cfg", 'feature="extra"']),
            ("s5_unsafe_plain_body_edit", crate_a_unsafe_edit, ["-C", "overflow-checks=on", "-C", "opt-level=0"]),
            ("s5b_unsafe_inline_body_edit", crate_a_inline_edit, ["-C", "overflow-checks=on", "-C", "opt-level=0"]),
            ("s6_metadata_change", CRATE_A_BASE, ["-C", "overflow-checks=on", "-C", "opt-level=0", "-C", "metadata=alt123"]),
            ("s7_always_encode_mir", CRATE_A_BASE, ["-C", "overflow-checks=on", "-C", "opt-level=0", "-Z", "always-encode-mir=yes"]),
        ]

        rlibs: dict[str, Path] = {}
        b1_rlib: Path | None = None
        summary: dict[str, object] = {"scenarios": {}, "substitutions": {}}

        for name, src, flags in scenarios:
            sc = root / name
            sc.mkdir()
            a_rs, b_rs = sc / "crate_a.rs", sc / "crate_b.rs"
            a_rlib, b_rlib = sc / "libcrate_a.rlib", sc / "libcrate_b.rlib"
            a_rs.write_text(src)
            b_rs.write_text(CRATE_B_SRC)
            subprocess.run(
                ["rustc", args.nightly, "--edition=2024", "--crate-name=crate_a", "--crate-type=rlib",
                 str(a_rs), "-o", str(a_rlib)] + flags,
                env=env, check=True,
            )
            rb = subprocess.run(
                [str(driver_bin), "--edition=2024", "--crate-name=crate_b", "--crate-type=rlib",
                 f"--sysroot={sysroot}", f"--extern=crate_a={a_rlib}", str(b_rs), "-o", str(b_rlib)],
                env=env, capture_output=True, text=True, check=True,
            )
            rlibs[name] = a_rlib
            if name == "s1_baseline":
                b1_rlib = b_rlib
            summary["scenarios"][name] = rb.stdout.strip().splitlines()

        assert b1_rlib is not None
        sub_dir = root / "substitutions"
        sub_dir.mkdir()
        c_rs = sub_dir / "crate_c.rs"
        c_rs.write_text('fn main() { println!("{}", crate_b::caller(1)); }\n')
        for name in ["s1_baseline", "s2_rustflags_overflow_off", "s3_rustflags_opt3",
                     "s4_cfg_feature_extra", "s5_unsafe_plain_body_edit", "s5b_unsafe_inline_body_edit"]:
            a_rlib = rlibs[name]
            out_bin = sub_dir / f"c_{name}"
            rc = subprocess.run(
                ["rustc", args.nightly, "--edition=2024", str(c_rs), "-o", str(out_bin),
                 f"--extern=crate_b={b1_rlib}", f"--extern=crate_a={a_rlib}",
                 f"-Ldependency={a_rlib.parent}"],
                env=env, capture_output=True, text=True,
            )
            summary["substitutions"][name] = {
                "rc": rc.returncode,
                "e0460": "error[E0460]" in rc.stderr,
                "stdout": subprocess.check_output([str(out_bin)], text=True).strip() if rc.returncode == 0 else None,
            }

        # Confirm mir_drops_elaborated_and_const_checked rejects external DefId (E0277)
        elab_rs = root / "elab_check.rs"
        elab_rs.write_text(
            "#![feature(rustc_private)]\nextern crate rustc_middle;\nextern crate rustc_span;\n"
            "pub fn f<'tcx>(tcx: rustc_middle::ty::TyCtxt<'tcx>, d: rustc_span::def_id::DefId) {\n"
            "    let _ = tcx.mir_drops_elaborated_and_const_checked(d);\n}\n"
        )
        r_elab = subprocess.run(
            ["rustc", args.nightly, "--edition=2024", "--crate-type=lib",
             str(elab_rs), "-o", str(root / "elab.rlib"), f"-L{libdir}"],
            env=env, capture_output=True, text=True,
        )
        summary["elaborated_mir_external_defid_e0277"] = (r_elab.returncode != 0 and "error[E0277]" in r_elab.stderr)

        # Cargo feature unification F1 vs F1 U F2
        ws = root / "feat_ws"
        for sub in ["crate_a/src", "crate_b/src", "crate_c/src"]:
            (ws / sub).mkdir(parents=True)
        (ws / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["crate_a", "crate_b", "crate_c"]\n')
        (ws / "crate_a/Cargo.toml").write_text('[package]\nname = "crate_a"\nversion = "0.1.0"\nedition = "2024"\n[features]\nf1 = []\nf2 = []\n')
        (ws / "crate_a/src/lib.rs").write_text(
            'pub fn behavior(x: u32) -> u32 {\n'
            '    let mut r = x;\n'
            '    #[cfg(feature = "f1")] { r = r.wrapping_add(10); }\n'
            '    #[cfg(feature = "f2")] { r = r.wrapping_add(100); }\n'
            '    r\n}\n'
        )
        (ws / "crate_b/Cargo.toml").write_text('[package]\nname = "crate_b"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\ncrate_a = { path = "../crate_a", features = ["f1"] }\n')
        (ws / "crate_b/src/main.rs").write_text('fn main() { println!("{}", crate_a::behavior(1)); }\n')
        (ws / "crate_c/Cargo.toml").write_text('[package]\nname = "crate_c"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\ncrate_a = { path = "../crate_a", features = ["f2"] }\n')
        (ws / "crate_c/src/lib.rs").write_text('pub fn c_call(x: u32) -> u32 { crate_a::behavior(x) }\n')

        subprocess.run(["cargo", args.stable, "build", "-p", "crate_b"], cwd=ws, env=env, check=True, capture_output=True)
        out_alone = subprocess.check_output([str(ws / "target/debug/crate_b")], text=True).strip()
        subprocess.run(["cargo", args.stable, "build", "--workspace"], cwd=ws, env=env, check=True, capture_output=True)
        out_unified = subprocess.check_output([str(ws / "target/debug/crate_b")], text=True).strip()
        summary["cargo_feature_unification"] = {"standalone_p_crate_b": out_alone, "workspace_unified": out_unified}

        print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
