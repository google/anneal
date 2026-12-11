#!/usr/bin/env python3
"""Standalone probe for rustc sysroot ET_DYN inventory, proc-macro dlopen, and Clean User --sysroot isolation.

Requires a nightly rustc toolchain with `rustc-dev` and `rust-src` installed, and
optionally `thumbv7m-none-eabi` and `wasm32-unknown-unknown` `rust-std` targets.
All build artifacts are confined to a temporary directory.
"""

from __future__ import annotations

import os
import pathlib
import shutil
import subprocess
import sys
import tempfile


def is_et_dyn(path: pathlib.Path) -> bool:
    if not path.is_file():
        return False
    with path.open("rb") as fh:
        hdr = fh.read(20)
    return hdr[:4] == b"\x7fELF" and len(hdr) >= 18 and int.from_bytes(hdr[16:18], "little") == 3


def main() -> int:
    sysroot = pathlib.Path(subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip())
    host = subprocess.check_output(["rustc", "-vV"], text=True)
    host_triple = next(l.split(": ", 1)[1].strip() for l in host.splitlines() if l.startswith("host: "))
    rustlib = sysroot / "lib/rustlib"
    host_lib = rustlib / host_triple / "lib"

    # 1. Inventory host rustlib/lib
    et_dyn = sorted(p.name for p in host_lib.iterdir() if is_et_dyn(p))
    rlibs = sorted(p.name for p in host_lib.iterdir() if p.suffix == ".rlib")
    rmetas = sorted(p.name for p in host_lib.iterdir() if p.suffix == ".rmeta")
    print(f"[inventory] host={host_triple} total={len(list(host_lib.iterdir()))} ET_DYN={len(et_dyn)} rlib={len(rlibs)} rmeta={len(rmetas)}")
    for name in et_dyn:
        print(f"  ET_DYN: {name}")

    with tempfile.TemporaryDirectory(prefix="rustc_sysroot_probe_") as td:
        work = pathlib.Path(td)

        # 2. Reproduce proc-macro dlopen with ZERO --extern and ZERO -L flags
        cases = {
            "with_feature_allow_empty_and_use": (
                '#![feature(rustc_private)]\nextern crate thiserror_impl;\n'
                '#[derive(thiserror_impl::Error)]\n#[error("x")]\npub struct E;\n',
                ["-Z", "allow-features="],
            ),
            "without_feature_and_use": (
                'extern crate thiserror_impl;\n#[derive(thiserror_impl::Error)]\n#[error("x")]\npub struct E;\n',
                [],
            ),
        }
        for name, (src, extra) in cases.items():
            rs = work / f"{name}.rs"
            rs.write_text(src)
            env = os.environ.copy()
            env["LD_DEBUG"] = "libs"
            p = subprocess.run(
                ["rustc", "--crate-type=lib", "--emit=metadata", "-o", str(work / f"{name}.rmeta")]
                + extra
                + [str(rs)],
                env=env,
                capture_output=True,
                text=True,
            )
            dlopen_init = any("calling init:" in l and "libthiserror_impl" in l for l in p.stderr.splitlines())
            macro_ran = "originates in the derive macro `thiserror_impl::Error`" in p.stderr
            print(f"[repro] {name}: exit={p.returncode} dlopen_init={dlopen_init} macro_ran={macro_ran}")

        # 3. Construct minimal Clean User --sysroot (strictly rust-std .rlib/.rmeta, 0 ET_DYN, 0 rustc-dev)
        clean_sysroot = work / "clean_sysroot"
        installed_targets = [
            tgt for tgt in [host_triple, "thumbv7m-none-eabi", "wasm32-unknown-unknown"]
            if (rustlib / f"manifest-rust-std-{tgt}").exists()
        ]
        for tgt in installed_targets:
            manifest = rustlib / f"manifest-rust-std-{tgt}"
            dst_dir = clean_sysroot / "lib/rustlib" / tgt / "lib"
            dst_dir.mkdir(parents=True)
            copied = 0
            for line in manifest.read_text().splitlines():
                if not line.startswith("file:"):
                    continue
                src_file = sysroot / line[len("file:"):]
                if src_file.suffix in (".rlib", ".rmeta"):
                    shutil.copy2(src_file, dst_dir / src_file.name)
                    copied += 1
            print(f"[clean-sysroot] {tgt}: copied={copied} (.rlib/.rmeta)")

        clean_et_dyn = sum(1 for p in clean_sysroot.rglob("*") if is_et_dyn(p))
        assert clean_et_dyn == 0, f"expected 0 ET_DYN in clean sysroot, found {clean_et_dyn}"
        print(f"[clean-sysroot] verified ET_DYN={clean_et_dyn}")

        # 4. Build a minimal rustc_private driver with private ELF RPATH pointing to <sysroot>/lib
        driver_rs = work / "clean_driver.rs"
        driver_rs.write_text(
            "#![feature(rustc_private)]\n"
            "extern crate rustc_driver;\n"
            "extern crate rustc_interface;\n"
            "extern crate rustc_middle;\n"
            "struct Cb;\n"
            "impl rustc_driver::Callbacks for Cb {\n"
            "    fn after_analysis<'tcx>(\n"
            "        &mut self,\n"
            "        _: &rustc_interface::interface::Compiler,\n"
            "        tcx: rustc_middle::ty::TyCtxt<'tcx>,\n"
            "    ) -> rustc_driver::Compilation {\n"
            "        eprintln!(\"CLEAN_DRIVER_OK target={} mir_keys={}\", tcx.sess.opts.target_triple.tuple(), tcx.mir_keys(()).len());\n"
            "        rustc_driver::Compilation::Stop\n"
            "    }\n"
            "}\n"
            "fn main() -> std::process::ExitCode {\n"
            "    let args: Vec<String> = std::env::args().collect();\n"
            "    let mut cb = Cb;\n"
            "    rustc_driver::catch_with_exit_code(|| {\n"
            "        rustc_driver::compiler_entrypoint(&args, &mut cb);\n"
            "    })\n"
            "}\n"
        )
        driver_bin = work / "clean_driver"
        subprocess.run(
            [
                "rustc", "--edition=2024", "-O",
                "-L", f"dependency={host_lib}",
                "-C", f"link-arg=-Wl,--disable-new-dtags,-rpath,{sysroot / 'lib'}",
                "-o", str(driver_bin), str(driver_rs),
            ],
            check=True,
        )

        # 5. Run clean_driver with LD_LIBRARY_PATH unset and --sysroot clean_sysroot
        clean_env = {k: v for k, v in os.environ.items() if k not in ("LD_LIBRARY_PATH", "RUSTFLAGS")}
        clean_env["LD_DEBUG"] = "libs"

        checks = [
            ("native_std", host_triple, "pub fn f(x: u32) -> usize { vec![x].len() }\n", 0),
            ("adv_thiserror", host_triple, "#![feature(rustc_private)]\nextern crate thiserror_impl;\n", 1),
        ]
        if "thumbv7m-none-eabi" in installed_targets:
            checks.append(("cross_thumbv7m", "thumbv7m-none-eabi", "#![no_std]\nextern crate alloc;\npub fn f(x: u32) -> usize { alloc::vec![x].len() }\n", 0))
        if "wasm32-unknown-unknown" in installed_targets:
            checks.append(("cross_wasm32", "wasm32-unknown-unknown", "pub fn f(x: u32) -> usize { vec![x].len() }\n", 0))

        for name, tgt, src, expected_rc in checks:
            rs = work / f"{name}.rs"
            rs.write_text(src)
            p = subprocess.run(
                [str(driver_bin), "--sysroot", str(clean_sysroot), "--target", tgt, "--crate-type=lib", "--edition=2024", str(rs)],
                env=clean_env,
                capture_output=True,
                text=True,
            )
            dlopen_thiserror = any("libthiserror_impl" in l and "calling init:" in l for l in p.stderr.splitlines())
            has_e0463 = "E0463" in p.stderr
            print(f"[clean-driver] {name} ({tgt}): exit={p.returncode} expected={expected_rc} E0463={has_e0463} dlopen_thiserror={dlopen_thiserror}")
            assert p.returncode == expected_rc, p.stderr
            assert not dlopen_thiserror, "unexpected dlopen of libthiserror_impl"
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
