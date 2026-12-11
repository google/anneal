#!/usr/bin/env python3
"""Standalone probe for Cargo 1.102 multi-crate feature unification (resolver v1/v2/v3,
optional verbatim zerocopy 3-crate workspace), duplicate semver versions, and
workspace.exclude / default-members / autobins scope-evasion edge cases."""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import subprocess
import tempfile


def get_sysroot(tc: str) -> pathlib.Path:
    return pathlib.Path(
        subprocess.check_output(["rustc", f"+{tc}", "--print", "sysroot"], text=True).strip()
    )


def parse_log(log_path: pathlib.Path) -> list[dict[str, str]]:
    rows = []
    if not log_path.exists():
        return rows
    for line in log_path.read_text().splitlines():
        if not line.startswith("INSPECT|"):
            continue
        rec = {}
        for part in line.split("|")[1:]:
            if "=" in part:
                k, v = part.split("=", 1)
                rec[k] = v
        rows.append(rec)
    return rows


def run_inspected(tc: str, inspector: pathlib.Path, ws_dir: pathlib.Path, cargo_args: list[str], vendor_dir: pathlib.Path | None = None) -> list[dict[str, str]]:
    with tempfile.TemporaryDirectory(prefix="insp_") as td:
        root = pathlib.Path(td)
        ch = root / "ch"
        ch.mkdir()
        log_path = root / "insp.log"
        env = {
            "PATH": os.environ["PATH"],
            "HOME": os.environ["HOME"],
            "RUSTUP_HOME": os.environ.get("RUSTUP_HOME", os.path.expanduser("~/.rustup")),
            "RUSTUP_TOOLCHAIN": tc,
            "CARGO_HOME": str(ch),
            "CARGO_TARGET_DIR": str(root / "target"),
            "CARGO_INCREMENTAL": "0",
            "RUSTC_WRAPPER": str(inspector),
            "SVH_INSPECT_LOG": str(log_path),
        }
        cmd = ["cargo", f"+{tc}"] + cargo_args + ["--offline"]
        if vendor_dir is not None and vendor_dir.exists():
            cmd.extend([
                "--config", 'source.crates-io.replace-with="vendored-sources"',
                "--config", f'source.vendored-sources.directory="{vendor_dir}"',
            ])
        proc = subprocess.run(cmd, cwd=str(ws_dir), env=env, capture_output=True, text=True)
        assert proc.returncode == 0, f"cargo {cargo_args} failed:\n{proc.stderr[-1500:]}"
        return parse_log(log_path)


def check_adversarial_resolvers(tc: str, inspector: pathlib.Path) -> None:
    for res_ver in ("1", "2", "3"):
        with tempfile.TemporaryDirectory(prefix=f"adv_r{res_ver}_") as td:
            ws = pathlib.Path(td)
            (ws / "Cargo.toml").write_text(f'[workspace]\nresolver = "{res_ver}"\nmembers = ["core_lib", "mid_lib", "app", "ws_sibling"]\n')
            for name in ("core_lib", "mid_lib", "app", "ws_sibling"):
                (ws / name / "src").mkdir(parents=True)
            (ws / "core_lib/Cargo.toml").write_text('[package]\nname = "core_lib"\nversion = "0.1.0"\nedition = "2021"\n[features]\nsafe_mode = []\n')
            (ws / "core_lib/src/lib.rs").write_text('''pub struct Guard(pub u32);
#[cfg(feature = "safe_mode")]
impl Drop for Guard { fn drop(&mut self) { self.0 = 0; } }
#[cfg(feature = "safe_mode")]
pub fn critical(p: *const u32) -> u32 { let _g = Guard(1); if p.is_null() { 0 } else { unsafe { *p } } }
#[cfg(not(feature = "safe_mode"))]
pub fn critical(p: *const u32) -> u32 { let _g = Guard(1); unsafe { *p } }
#[cfg(feature = "safe_mode")]
pub fn extra_safe_helper(x: u32) -> u32 { x.saturating_add(1) }
''')
            (ws / "mid_lib/Cargo.toml").write_text('[package]\nname = "mid_lib"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\ncore_lib = { path = "../core_lib" }\n')
            (ws / "mid_lib/src/lib.rs").write_text('pub fn wrap_critical(p: *const u32) -> u32 { let _g = core_lib::Guard(2); core_lib::critical(p) }\n')
            (ws / "app/Cargo.toml").write_text('[package]\nname = "app"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\nmid_lib = { path = "../mid_lib" }\ncore_lib = { path = "../core_lib" }\n[dev-dependencies]\ncore_lib = { path = "../core_lib", features = ["safe_mode"] }\n')
            (ws / "app/src/lib.rs").write_text('pub fn entry(p: *const u32) -> u32 { let _g = core_lib::Guard(3); mid_lib::wrap_critical(p) }\n#[cfg(test)]\nmod tests { use super::*; #[test] fn t() { assert_eq!(entry(core::ptr::null()), 0); } }\n')
            (ws / "ws_sibling/Cargo.toml").write_text('[package]\nname = "ws_sibling"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\ncore_lib = { path = "../core_lib", features = ["safe_mode"] }\n')
            (ws / "ws_sibling/src/lib.rs").write_text('pub fn sib() -> u32 { core_lib::extra_safe_helper(1) }\n')

            r_check = {r["crate"]: r for r in run_inspected(tc, inspector, ws, ["check", "-p", "app"])}
            r_all = {r["crate"]: r for r in run_inspected(tc, inspector, ws, ["check", "-p", "app", "--all-targets"]) if r["types"] == "[Rlib]"}
            r_test = {r["crate"]: r for r in run_inspected(tc, inspector, ws, ["test", "-p", "app", "--no-run"]) if r["types"] == "[Rlib]"}
            r_ws = {r["crate"]: r for r in run_inspected(tc, inspector, ws, ["check", "--workspace"])}

            if res_ver == "1":
                assert "safe_mode" in r_check["core_lib"]["cfgs"]
                assert r_check["core_lib"]["mir_keys"] == "4"
            else:
                assert "safe_mode" not in r_check["core_lib"]["cfgs"]
                assert r_check["core_lib"]["mir_keys"] == "2"
                assert r_check["core_lib"]["drop_glues"] == "[]"
                assert "safe_mode" in r_all["core_lib"]["cfgs"]
                assert r_all["core_lib"]["mir_keys"] == "4"
                assert "real_drop:true" in r_all["app"]["drop_glues"]
                assert r_check["core_lib"]["stable_id"] != r_all["core_lib"]["stable_id"]
                assert r_all["core_lib"]["stable_id"] != r_test["core_lib"]["stable_id"]
                assert "safe_mode" in r_ws["core_lib"]["cfgs"]
            print(f"[PASS] resolver={res_ver} unification & Svh/StableCrateId/DropGlue assertions")


def check_duplicate_semver_and_evasion(tc: str, inspector: pathlib.Path) -> None:
    with tempfile.TemporaryDirectory(prefix="dup_semver_") as td:
        ws = pathlib.Path(td)
        (ws / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["app"]\nexclude = ["foo1", "foo2"]\n')
        for d in ("foo1", "foo2", "app"):
            (ws / d / "src").mkdir(parents=True)
        (ws / "foo1/Cargo.toml").write_text('[package]\nname = "foo"\nversion = "1.0.0"\nedition = "2021"\n')
        (ws / "foo1/src/lib.rs").write_text('pub fn val() -> u32 { 100 }\n')
        (ws / "foo2/Cargo.toml").write_text('[package]\nname = "foo"\nversion = "2.0.0"\nedition = "2021"\n')
        (ws / "foo2/src/lib.rs").write_text('pub fn val() -> u32 { 200 }\npub fn extra() -> u32 { 201 }\n')
        (ws / "app/Cargo.toml").write_text('[package]\nname = "app"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\nfoo_v1 = { package = "foo", version = "1.0.0", path = "../foo1" }\nfoo_v2 = { package = "foo", version = "2.0.0", path = "../foo2" }\n')
        (ws / "app/src/lib.rs").write_text('pub fn sum() -> u32 { foo_v1::val() + foo_v2::val() }\n')
        recs = run_inspected(tc, inspector, ws, ["check", "-p", "app"])
        foos = [r for r in recs if r["crate"] == "foo"]
        app = [r for r in recs if r["crate"] == "app"][0]
        assert len(foos) == 2 and foos[0]["stable_id"] != foos[1]["stable_id"]
        assert app["deps"].count("foo(") == 2
        print("[PASS] Duplicate semver versions produce 2 distinct CrateNums with identical crate_name='foo'")

    with tempfile.TemporaryDirectory(prefix="evasion_") as td:
        ws = pathlib.Path(td)
        (ws / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["safe_member", "unsafe_member"]\ndefault-members = ["safe_member"]\nexclude = ["excluded_crate"]\n')
        for d in ("safe_member/src/bin", "safe_member/examples", "safe_member/tests", "safe_member/benches",
                  "unsafe_member/src/bin", "unsafe_member/examples", "unsafe_member/tests", "excluded_crate/src"):
            (ws / d).mkdir(parents=True)
        (ws / "safe_member/Cargo.toml").write_text('[package]\nname = "safe_member"\nversion = "0.1.0"\nedition = "2021"\nautobins = false\nautoexamples = false\nautotests = false\nautobenches = false\n')
        (ws / "safe_member/src/lib.rs").write_text('pub fn f() -> u32 { 1 }\n')
        (ws / "safe_member/src/bin/hidden_bin.rs").write_text('fn main() {}\n')
        (ws / "unsafe_member/Cargo.toml").write_text('[package]\nname = "unsafe_member"\nversion = "0.1.0"\nedition = "2021"\n')
        (ws / "unsafe_member/src/lib.rs").write_text('pub fn g() -> u32 { 2 }\n')
        (ws / "unsafe_member/src/bin/auto_bin.rs").write_text('fn main() {}\n')
        (ws / "unsafe_member/examples/auto_ex.rs").write_text('fn main() {}\n')
        (ws / "unsafe_member/tests/auto_test.rs").write_text('#[test] fn t() {}\n')
        (ws / "excluded_crate/Cargo.toml").write_text('[package]\nname = "excluded_crate"\nversion = "0.1.0"\nedition = "2021"\n')
        (ws / "excluded_crate/src/lib.rs").write_text('pub fn h() -> u32 { 3 }\n')

        meta = json.loads(subprocess.check_output(["cargo", f"+{tc}", "metadata", "--no-deps", "--format-version=1"], cwd=str(ws), text=True))
        names = {p["name"] for p in meta["packages"]}
        assert "excluded_crate" not in names
        bare = {r["crate"] for r in run_inspected(tc, inspector, ws, ["check"])}
        assert bare == {"safe_member"}
        all_t = {r["crate"] for r in run_inspected(tc, inspector, ws, ["check", "--workspace", "--all-targets"])}
        assert "hidden_bin" not in all_t and "excluded_crate" not in all_t and "auto_ex" in all_t and "auto_test" in all_t
        print("[PASS] Workspace exclude / default-members / autobins=false scope-evasion matrix")


def check_zerocopy_3crate(tc: str, inspector: pathlib.Path, zc_dir: pathlib.Path) -> None:
    with tempfile.TemporaryDirectory(prefix="zc_3crate_") as td:
        ws = pathlib.Path(td)
        cons = ws / "zc_consumer"
        (cons / "src").mkdir(parents=True)
        (ws / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["zc_consumer"]\n')
        (cons / "Cargo.toml").write_text(f'''[package]
name = "zc_consumer"
version = "0.1.0"
edition = "2024"
[dependencies]
zerocopy = {{ path = "{zc_dir}", default-features = false, features = ["derive"] }}
[dev-dependencies]
zerocopy = {{ path = "{zc_dir}", features = ["std", "alloc", "derive"] }}
''')
        (cons / "src/lib.rs").write_text('''use zerocopy::{FromBytes, IntoBytes, Immutable, KnownLayout};
#[derive(FromBytes, IntoBytes, Immutable, KnownLayout)]
#[repr(C)]
pub struct Packet { pub tag: u32, pub len: u32 }
pub fn parse_packet(bytes: &[u8]) -> Option<&Packet> { Packet::ref_from_bytes(bytes).ok() }
#[cfg(test)]
mod tests { use super::*; #[test] fn rt() { let p = Packet { tag: 1, len: 2 }; assert_eq!(parse_packet(p.as_bytes()).unwrap().tag, 1); } }
''')
        vendor = zc_dir / "vendor"
        c1 = [r for r in run_inspected(tc, inspector, ws, ["check", "-p", "zc_consumer"], vendor) if r["crate"] == "zerocopy"][0]
        c2 = [r for r in run_inspected(tc, inspector, ws, ["check", "-p", "zc_consumer", "--all-targets"], vendor) if r["crate"] == "zerocopy"][0]
        c3 = [r for r in run_inspected(tc, inspector, ws, ["test", "-p", "zc_consumer", "--no-run"], vendor) if r["crate"] == "zerocopy"][0]
        assert int(c1["mir_keys"]) < int(c2["mir_keys"]) and c1["stable_id"] != c2["stable_id"] and c2["stable_id"] != c3["stable_id"]
        print(f"[PASS] zerocopy 3-crate unification: check mir_keys={c1['mir_keys']} -> all-targets/test mir_keys={c2['mir_keys']}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--toolchain", default="nightly")
    ap.add_argument("--zerocopy-dir", type=pathlib.Path, default=None)
    args = ap.parse_args()

    sr = get_sysroot(args.toolchain)
    insp_src = pathlib.Path(__file__).resolve().parent / "svh_mir_inspector.rs"
    with tempfile.TemporaryDirectory(prefix="build_insp_") as td:
        inspector = pathlib.Path(td) / "svh_mir_inspector"
        subprocess.check_call([
            "rustc", f"+{args.toolchain}", "--edition=2024", "-O",
            "-L", f"dependency={sr}/lib/rustlib/x86_64-unknown-linux-gnu/lib",
            "-C", f"link-arg=-Wl,--disable-new-dtags,-rpath,{sr}/lib",
            "-o", str(inspector), str(insp_src),
        ])
        check_adversarial_resolvers(args.toolchain, inspector)
        check_duplicate_semver_and_evasion(args.toolchain, inspector)
        if args.zerocopy_dir is not None:
            check_zerocopy_3crate(args.toolchain, inspector, args.zerocopy_dir.resolve())
    print("[PASS] All Cargo multi-crate unification & scope-evasion probes succeeded.")


if __name__ == "__main__":
    main()
