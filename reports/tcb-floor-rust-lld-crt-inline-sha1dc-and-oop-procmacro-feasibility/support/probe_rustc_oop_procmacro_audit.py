#!/usr/bin/env python3
"""Revalidation probe: verifies the exact in-process proc-macro `dlopen` call
chain and absence of out-of-process proc-macro hooks in a `rustc-src` tree
(targeted at `rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`).

Usage:
  python3 -B probe_rustc_oop_procmacro_audit.py [--rustc-src /path/to/rust]
"""

from __future__ import annotations

import argparse
import subprocess
from pathlib import Path


CHECKS = [
    (
        "compiler/rustc_metadata/src/host_dylib.rs",
        "libloading::Library::new(path)",
        "in-process dlopen() via libloading",
    ),
    (
        "compiler/rustc_metadata/src/host_dylib.rs",
        "std::mem::forget(lib);",
        "intentionally leaks loaded dylib handle",
    ),
    (
        "compiler/rustc_metadata/src/creader.rs",
        "Some(self.dlsym_proc_macros(dlsym_dylib, dlsym_root.stable_crate_id())?)",
        "unconditional dlsym during register_crate",
    ),
    (
        "compiler/rustc_metadata/src/rmeta/decoder/cstore_impl.rs",
        "pub fn load_macro_untracked(&self, tcx: TyCtxt<'_>, id: DefId) -> LoadedMacro",
        "direct untracked CStore method (not a Providers query)",
    ),
    (
        "compiler/rustc_metadata/src/rmeta/decoder.rs",
        "SyntaxExtensionKind::Derive(Arc::new(DeriveProcMacro { client }))",
        "binds raw ProcMacroClient into SyntaxExtension",
    ),
    (
        "library/proc_macro/src/bridge/client.rs",
        'pub(super) run: extern "C" fn(BridgeConfig<\'_>) -> Buffer,',
        "Client is a raw in-process C ABI function pointer",
    ),
    (
        "library/proc_macro/src/bridge/server.rs",
        "fn dispatch(&mut self, mut buf: Buffer) -> Buffer {",
        "Dispatcher already speaks pure byte-Buffer RPC",
    ),
    (
        "compiler/rustc_interface/src/passes.rs",
        "CStore::new(compiler.codegen_backend.metadata_loader())",
        "CStore unconditionally instantiated in create_and_enter_global_ctxt",
    ),
    (
        "compiler/rustc_expand/src/proc_macro_server.rs",
        "fn track_path(&mut self, path: &str) {",
        "opt-in tracked::path depinfo hook (does not intercept std::fs)",
    ),
]


def default_rustc_src() -> Path:
    sysroot = Path(subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip())
    return sysroot / "lib/rustlib/rustc-src/rust"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--rustc-src", default=None)
    args = ap.parse_args()

    root = Path(args.rustc_src) if args.rustc_src else default_rustc_src()
    assert root.exists(), f"rustc-src not found at {root} (install `rustup component add rustc-dev rust-src` or pass --rustc-src)"

    for rel, needle, desc in CHECKS:
        fp = root / rel
        text = fp.read_text()
        matches = [i + 1 for i, line in enumerate(text.splitlines()) if needle in line]
        assert matches, f"MISSING expected anchor in {rel}: {needle!r}"
        print(f"OK  {rel}:{matches[0]}  [{desc}]")

    # Verify rustc_interface::Config has no proc-macro loader/runner field
    iface = (root / "compiler/rustc_interface/src/interface.rs").read_text()
    cfg_block = iface.split("pub struct Config {", 1)[1].split("\n}", 1)[0]
    assert "proc_macro" not in cfg_block, "Unexpected proc_macro hook appeared in rustc_interface::Config!"
    print("OK  compiler/rustc_interface/src/interface.rs: Config has ZERO proc_macro fields")

    # Verify rustc_driver_impl::Callbacks has no proc-macro hook
    drv = (root / "compiler/rustc_driver_impl/src/lib.rs").read_text()
    cb_block = drv.split("pub trait Callbacks {", 1)[1].split("\n}", 1)[0]
    assert "proc_macro" not in cb_block, "Unexpected proc_macro hook appeared in rustc_driver::Callbacks!"
    print("OK  compiler/rustc_driver_impl/src/lib.rs: Callbacks has ZERO proc_macro methods")


if __name__ == "__main__":
    main()
