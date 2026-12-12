#!/usr/bin/env python3
"""Definitive End-to-End Cargo-Free `--unit-graph` + `cargo metadata` Replayer Probe.

Tests Cargo-free replay derived strictly from `cargo ... -Z unstable-options --unit-graph`
and `cargo metadata --format-version=1` (plus an optional `.cargo/config.toml` `[env]`
augmentation pass to isolate residual failures) across:
  (a) unmodified `google/zerocopy` (`--lib --features derive`),
  (b) unmodified `google/zerocopy` (`--all-targets --features derive,alloc`),
  (c) a synthetic multi-crate workspace featuring `links` (`DEP_<LINKS>_<KEY>`),
      `metabuild`, dual-semver diamond dependencies (`shared` 1.0.0 + 2.0.0),
      dynamic `cargo::rustc-{cfg,env,link-arg}`, and `CARGO_BIN_EXE_*`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
from typing import Any


def run_cmd(
    cmd: list[str],
    cwd: Path,
    env: dict[str, str] | None = None,
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        text=True,
        capture_output=True,
        timeout=timeout,
    )


def get_rustc_cfg_map(rustc: str = "rustc") -> dict[str, list[str]]:
    res = subprocess.run(
        [rustc, "--print=cfg"],
        text=True,
        capture_output=True,
        check=True,
    )
    cfgs: dict[str, list[str]] = {}
    for line in res.stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        if "=" in line:
            k, v = line.split("=", 1)
            cfgs.setdefault(k, []).append(v.strip('"'))
        else:
            cfgs.setdefault(line, [])
    return cfgs


def get_host_triple(rustc: str = "rustc") -> str:
    res = subprocess.run([rustc, "-vV"], text=True, capture_output=True, check=True)
    for line in res.stdout.splitlines():
        if line.startswith("host: "):
            return line.split("host: ", 1)[1].strip()
    raise RuntimeError("Could not determine rustc host triple")


def parse_build_script_stdout(stdout: str) -> dict[str, Any]:
    out: dict[str, Any] = {
        "cfgs": [],
        "check_cfgs": [],
        "envs": {},
        "link_libs": [],
        "link_search": [],
        "link_args": [],
        "link_arg_bins": [],
        "link_arg_tests": [],
        "metadata": {},
        "warnings": [],
    }
    for raw in stdout.splitlines():
        line = raw.strip()
        if line.startswith("cargo::"):
            body = line[len("cargo::") :]
        elif line.startswith("cargo:"):
            body = line[len("cargo:") :]
        else:
            continue
        if "=" not in body:
            continue
        k, v = body.split("=", 1)
        if k == "rustc-cfg":
            out["cfgs"].append(v)
        elif k == "rustc-check-cfg":
            out["check_cfgs"].append(v)
        elif k == "rustc-env":
            if "=" in v:
                ek, ev = v.split("=", 1)
                out["envs"][ek] = ev
        elif k == "rustc-link-lib":
            out["link_libs"].append(v)
        elif k == "rustc-link-search":
            out["link_search"].append(v)
        elif k == "rustc-link-arg":
            out["link_args"].append(v)
        elif k == "rustc-link-arg-bin":
            out["link_arg_bins"].append(v)
        elif k == "rustc-link-arg-tests":
            out["link_arg_tests"].append(v)
        elif k == "metadata":
            if "=" in v:
                mk, mv = v.split("=", 1)
                out["metadata"][mk] = mv
        elif k in (
            "rerun-if-changed",
            "rerun-if-env-changed",
            "warning",
            "error",
            "rustc-cdylib-link-arg",
            "rustc-flags",
        ):
            if k == "warning":
                out["warnings"].append(v)
        else:
            # Legacy `cargo:KEY=VALUE` metadata syntax for `links` crates
            out["metadata"][k] = v
    return out


class UnitGraphReplayer:
    """Best-effort Cargo-free replayer consuming only `--unit-graph` + `cargo metadata`."""

    def __init__(
        self,
        workspace_dir: Path,
        unit_graph: dict[str, Any],
        metadata: dict[str, Any],
        out_root: Path,
        *,
        load_cargo_config_env: bool = False,
        synthesize_metadata_hash: bool = True,
    ) -> None:
        self.workspace_dir = workspace_dir
        self.ug = unit_graph
        self.meta = metadata
        self.out_root = out_root
        self.load_cargo_config_env = load_cargo_config_env
        self.synthesize_metadata_hash = synthesize_metadata_hash
        self.host = get_host_triple()
        self.rustc_cfgs = get_rustc_cfg_map()
        self.pkg_by_id: dict[str, dict[str, Any]] = {
            p["id"]: p for p in metadata["packages"]
        }
        self.config_env: dict[str, str] = {}
        if load_cargo_config_env:
            cfg_path = workspace_dir / ".cargo" / "config.toml"
            if cfg_path.exists():
                parsed = tomllib.loads(cfg_path.read_text())
                for k, v in parsed.get("env", {}).items():
                    if isinstance(v, str):
                        self.config_env[k] = v
                    elif isinstance(v, dict) and "value" in v:
                        self.config_env[k] = str(v["value"])

        self.unit_artifacts: dict[int, Path] = {}
        self.unit_build_out: dict[int, dict[str, Any]] = {}
        self.unit_out_dir: dict[int, Path] = {}
        self.unit_results: list[dict[str, Any]] = []

    def _pkg_env(self, pkg: dict[str, Any], unit: dict[str, Any]) -> dict[str, str]:
        manifest_path = Path(pkg["manifest_path"])
        manifest_dir = manifest_path.parent
        ver = pkg["version"]
        parts = ver.split("-", 1)
        nums = (parts[0].split(".") + ["0", "0", "0"])[:3]
        pre = parts[1] if len(parts) > 1 else ""
        crate_name = unit["target"]["name"].replace("-", "_")
        env: dict[str, str] = {
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "HOME": os.environ.get("HOME", "/tmp"),
            "CARGO": shutil.which("cargo") or "cargo",
            "CARGO_MANIFEST_DIR": str(manifest_dir),
            "CARGO_MANIFEST_PATH": str(manifest_path),
            "CARGO_PKG_VERSION": ver,
            "CARGO_PKG_VERSION_MAJOR": nums[0],
            "CARGO_PKG_VERSION_MINOR": nums[1],
            "CARGO_PKG_VERSION_PATCH": nums[2],
            "CARGO_PKG_VERSION_PRE": pre,
            "CARGO_PKG_AUTHORS": ":".join(pkg.get("authors") or []),
            "CARGO_PKG_NAME": pkg["name"],
            "CARGO_PKG_DESCRIPTION": pkg.get("description") or "",
            "CARGO_PKG_HOMEPAGE": pkg.get("homepage") or "",
            "CARGO_PKG_REPOSITORY": pkg.get("repository") or "",
            "CARGO_PKG_LICENSE": pkg.get("license") or "",
            "CARGO_PKG_LICENSE_FILE": pkg.get("license_file") or "",
            "CARGO_PKG_RUST_VERSION": pkg.get("rust_version") or "",
            "CARGO_CRATE_NAME": crate_name,
        }
        if self.config_env:
            env.update(self.config_env)
        for feat in unit.get("features", []):
            fk = "CARGO_FEATURE_" + feat.upper().replace("-", "_")
            env[fk] = "1"
        return env

    def _unit_tag(self, idx: int, unit: dict[str, Any]) -> str:
        # Synthetic deterministic hash (NOT Cargo's real UnitHash!)
        key = json.dumps(
            {
                "idx": idx,
                "pkg_id": unit["pkg_id"],
                "target": unit["target"]["name"],
                "kind": unit["target"]["kind"],
                "mode": unit["mode"],
                "features": unit.get("features", []),
            },
            sort_keys=True,
        )
        return hashlib.sha256(key.encode()).hexdigest()[:16]

    def _topo_order(self) -> list[int]:
        units = self.ug["units"]
        n = len(units)
        visited = [0] * n
        order: list[int] = []

        def dfs(u: int) -> None:
            visited[u] = 1
            for dep in units[u].get("dependencies", []):
                v = dep["index"]
                if visited[v] == 0:
                    dfs(v)
            visited[u] = 2
            order.append(u)

        for i in range(n):
            if visited[i] == 0:
                dfs(i)
        return order

    def replay(self) -> dict[str, Any]:
        t0 = time.monotonic()
        self.out_root.mkdir(parents=True, exist_ok=True)
        deps_dir = self.out_root / "deps"
        deps_dir.mkdir(parents=True, exist_ok=True)
        units = self.ug["units"]
        order = self._topo_order()
        failed_indices: set[int] = set()

        for idx in order:
            unit = units[idx]
            pkg = self.pkg_by_id.get(unit["pkg_id"])
            mode = unit["mode"]
            target = unit["target"]
            crate_name = target["name"].replace("-", "_")
            kinds = target["kind"]
            src_path = target.get("src_path")

            dep_failures = [
                d["index"] for d in unit.get("dependencies", []) if d["index"] in failed_indices
            ]
            if dep_failures:
                failed_indices.add(idx)
                self.unit_results.append(
                    {
                        "index": idx,
                        "pkg": pkg["name"] if pkg else unit["pkg_id"],
                        "target": target["name"],
                        "kind": kinds,
                        "mode": mode,
                        "status": "blocked_by_dep",
                        "failed_deps": dep_failures,
                    }
                )
                continue

            if pkg is None:
                failed_indices.add(idx)
                self.unit_results.append(
                    {
                        "index": idx,
                        "pkg": unit["pkg_id"],
                        "target": target["name"],
                        "kind": kinds,
                        "mode": mode,
                        "status": "failed",
                        "reason": "pkg_id_missing_from_cargo_metadata",
                    }
                )
                continue

            if mode == "run-custom-build":
                # Find the compiled build script binary in dependencies
                bs_bin = None
                for d in unit.get("dependencies", []):
                    cand = self.unit_artifacts.get(d["index"])
                    if cand is not None:
                        bs_bin = cand
                        break
                if bs_bin is None:
                    failed_indices.add(idx)
                    self.unit_results.append(
                        {
                            "index": idx,
                            "pkg": pkg["name"],
                            "target": target["name"],
                            "kind": kinds,
                            "mode": mode,
                            "status": "failed",
                            "reason": "missing_custom_build_binary_dep",
                        }
                    )
                    continue
                tag = self._unit_tag(idx, unit)
                out_dir = self.out_root / "build" / f"{pkg['name']}-{tag}" / "out"
                out_dir.mkdir(parents=True, exist_ok=True)
                self.unit_out_dir[idx] = out_dir
                env = self._pkg_env(pkg, unit)
                env.update(
                    {
                        "OUT_DIR": str(out_dir),
                        "TARGET": unit.get("platform") or self.host,
                        "HOST": self.host,
                        "NUM_JOBS": "1",
                        "OPT_LEVEL": str(unit["profile"].get("opt_level", "0")),
                        "DEBUG": "true" if unit["profile"].get("debuginfo") else "false",
                        "PROFILE": "release"
                        if str(unit["profile"].get("opt_level", "0")) != "0"
                        else "debug",
                        "RUSTC": shutil.which("rustc") or "rustc",
                        "RUSTDOC": shutil.which("rustdoc") or "rustdoc",
                        "RUSTC_LINKER": "cc",
                    }
                )
                if pkg.get("links"):
                    env["CARGO_MANIFEST_LINKS"] = pkg["links"]
                for k, vals in self.rustc_cfgs.items():
                    ck = "CARGO_CFG_" + k.upper().replace("-", "_")
                    env[ck] = ",".join(vals) if vals else ""
                # Note: Cargo injects DEP_<LINKS>_<KEY> from direct dependencies' run-custom-build,
                # NOT from run-custom-build's own unit-graph dependencies (which only lists the build-script binary!).
                # We deliberately check whether unit-graph carries links edges for run-custom-build: it does NOT!
                manifest_dir = Path(pkg["manifest_path"]).parent
                res = run_cmd([str(bs_bin)], cwd=manifest_dir, env=env)
                if res.returncode != 0:
                    failed_indices.add(idx)
                    self.unit_results.append(
                        {
                            "index": idx,
                            "pkg": pkg["name"],
                            "target": target["name"],
                            "kind": kinds,
                            "mode": mode,
                            "status": "failed",
                            "reason": "build_script_nonzero_exit",
                            "stderr": res.stderr[-800:],
                        }
                    )
                else:
                    parsed = parse_build_script_stdout(res.stdout)
                    self.unit_build_out[idx] = parsed
                    self.unit_results.append(
                        {
                            "index": idx,
                            "pkg": pkg["name"],
                            "target": target["name"],
                            "kind": kinds,
                            "mode": mode,
                            "status": "ok",
                            "emitted_cfgs": len(parsed["cfgs"]),
                            "emitted_envs": list(parsed["envs"].keys()),
                            "emitted_metadata": list(parsed["metadata"].keys()),
                        }
                    )
                continue

            # Compile unit (mode == "build" or mode == "test")
            if not src_path:
                failed_indices.add(idx)
                self.unit_results.append(
                    {
                        "index": idx,
                        "pkg": pkg["name"],
                        "target": target["name"],
                        "kind": kinds,
                        "mode": mode,
                        "status": "failed",
                        "reason": "src_path_is_null",
                    }
                )
                continue

            tag = self._unit_tag(idx, unit)
            cmd = [
                "rustc",
                "--crate-name",
                crate_name,
                f"--edition={target.get('edition', '2021')}",
                src_path,
            ]
            if mode == "test":
                cmd.append("--test")
                out_path = deps_dir / f"{crate_name}-{tag}"
                cmd.extend(["-o", str(out_path)])
            elif "proc-macro" in kinds:
                cmd.extend(["--crate-type", "proc-macro", "--extern", "proc_macro"])
                out_path = deps_dir / f"lib{crate_name}-{tag}.so"
                cmd.extend(["-o", str(out_path)])
            elif "custom-build" in kinds or "bin" in kinds:
                cmd.extend(["--crate-type", "bin"])
                out_path = deps_dir / f"{crate_name}-{tag}"
                cmd.extend(["-o", str(out_path)])
            else:
                cmd.extend(["--crate-type", "lib"])
                out_path = deps_dir / f"lib{crate_name}-{tag}.rlib"
                cmd.extend(["-o", str(out_path)])

            if self.synthesize_metadata_hash:
                cmd.extend(["-C", f"metadata={tag}", "-C", f"extra-filename=-{tag}"])

            prof = unit["profile"]
            cmd.extend(["-C", f"opt-level={prof.get('opt_level', '0')}"])
            if prof.get("debuginfo"):
                cmd.extend(["-C", f"debuginfo={prof['debuginfo']}"])

            # Non-workspace dependencies get `--cap-lints allow` in Cargo
            ws_members = set(self.meta.get("workspace_members", []))
            if unit["pkg_id"] not in ws_members:
                cmd.extend(["--cap-lints", "allow"])

            for feat in unit.get("features", []):
                cmd.extend(["--cfg", f'feature="{feat}"'])

            cmd.extend(["-L", f"dependency={deps_dir}"])

            env = self._pkg_env(pkg, unit)
            if unit["pkg_id"] in ws_members:
                env["CARGO_PRIMARY_PACKAGE"] = "1"

            # Wire dependencies (both crate deps and run-custom-build deps)
            for d in unit.get("dependencies", []):
                d_idx = d["index"]
                d_unit = units[d_idx]
                if d_unit["mode"] == "run-custom-build":
                    if d_idx in self.unit_out_dir:
                        env["OUT_DIR"] = str(self.unit_out_dir[d_idx])
                    bs = self.unit_build_out.get(d_idx, {})
                    for c in bs.get("cfgs", []):
                        cmd.extend(["--cfg", c])
                    for cc in bs.get("check_cfgs", []):
                        cmd.extend(["--check-cfg", cc])
                    for ek, ev in bs.get("envs", {}).items():
                        env[ek] = ev
                    for ls in bs.get("link_search", []):
                        cmd.extend(["-L", ls])
                    for ll in bs.get("link_libs", []):
                        cmd.extend(["-l", ll])
                    for la in bs.get("link_args", []):
                        cmd.extend(["-C", f"link-arg={la}"])
                    if mode == "test":
                        for la in bs.get("link_arg_tests", []):
                            cmd.extend(["-C", f"link-arg={la}"])
                else:
                    art = self.unit_artifacts.get(d_idx)
                    if art is not None:
                        ext_name = d["extern_crate_name"]
                        cmd.extend(["--extern", f"{ext_name}={art}"])

            res = run_cmd(cmd, cwd=self.workspace_dir, env=env)
            if res.returncode != 0:
                failed_indices.add(idx)
                self.unit_results.append(
                    {
                        "index": idx,
                        "pkg": pkg["name"],
                        "target": target["name"],
                        "kind": kinds,
                        "mode": mode,
                        "status": "failed",
                        "reason": "rustc_nonzero_exit",
                        "stderr_head": res.stderr[:600],
                    }
                )
            else:
                self.unit_artifacts[idx] = out_path
                self.unit_results.append(
                    {
                        "index": idx,
                        "pkg": pkg["name"],
                        "target": target["name"],
                        "kind": kinds,
                        "mode": mode,
                        "status": "ok",
                        "artifact": str(out_path.name),
                    }
                )

        elapsed = time.monotonic() - t0
        ok = sum(1 for r in self.unit_results if r["status"] == "ok")
        failed = sum(1 for r in self.unit_results if r["status"] == "failed")
        blocked = sum(1 for r in self.unit_results if r["status"] == "blocked_by_dep")
        return {
            "total_units": len(units),
            "ok": ok,
            "failed": failed,
            "blocked_by_dep": blocked,
            "elapsed_sec": round(elapsed, 3),
            "failures": [r for r in self.unit_results if r["status"] == "failed"],
            "blocked_sample": [
                {"index": r["index"], "pkg": r["pkg"], "target": r["target"], "failed_deps": r["failed_deps"]}
                for r in self.unit_results
                if r["status"] == "blocked_by_dep"
            ][:15],
        }


def build_synthetic_workspace(ws: Path) -> None:
    """Create a multi-crate workspace testing links, metabuild, dual-semver diamond, dynamic build.rs, and CARGO_BIN_EXE_*."""
    ws.mkdir(parents=True, exist_ok=True)
    (ws / "Cargo.toml").write_text(
        """[workspace]
members = ["left", "right", "native_lib", "mb_tool", "mb_user", "app"]
exclude = ["shared_v1", "shared_v2"]
resolver = "2"
"""
    )
    # shared v1.0.0
    (ws / "shared_v1" / "src").mkdir(parents=True)
    (ws / "shared_v1" / "Cargo.toml").write_text(
        '[package]\nname = "shared"\nversion = "1.0.0"\nedition = "2021"\n'
    )
    (ws / "shared_v1" / "src" / "lib.rs").write_text(
        "pub struct Token;\npub fn ver() -> u32 { 1 }\n"
    )
    # shared v2.0.0
    (ws / "shared_v2" / "src").mkdir(parents=True)
    (ws / "shared_v2" / "Cargo.toml").write_text(
        '[package]\nname = "shared"\nversion = "2.0.0"\nedition = "2021"\n'
    )
    (ws / "shared_v2" / "src" / "lib.rs").write_text(
        "pub struct Token;\npub fn ver() -> u32 { 2 }\n"
    )
    # left -> shared 1.0.0
    (ws / "left" / "src").mkdir(parents=True)
    (ws / "left" / "Cargo.toml").write_text(
        '[package]\nname = "left"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\nshared = { path = "../shared_v1" }\n'
    )
    (ws / "left" / "src" / "lib.rs").write_text(
        "pub fn left_ver() -> u32 { shared::ver() }\npub fn left_tid() -> core::any::TypeId { core::any::TypeId::of::<shared::Token>() }\n"
    )
    # right -> shared 2.0.0
    (ws / "right" / "src").mkdir(parents=True)
    (ws / "right" / "Cargo.toml").write_text(
        '[package]\nname = "right"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\nshared = { path = "../shared_v2" }\n'
    )
    (ws / "right" / "src" / "lib.rs").write_text(
        "pub fn right_ver() -> u32 { shared::ver() }\npub fn right_tid() -> core::any::TypeId { core::any::TypeId::of::<shared::Token>() }\n"
    )
    # native_lib with links = "native_demo"
    (ws / "native_lib" / "src").mkdir(parents=True)
    (ws / "native_lib" / "Cargo.toml").write_text(
        '[package]\nname = "native_lib"\nversion = "0.1.0"\nedition = "2021"\nlinks = "native_demo"\n'
    )
    (ws / "native_lib" / "build.rs").write_text(
        """fn main() {
    println!("cargo::metadata=API_VER=42");
    println!("cargo::rustc-cfg=native_ready");
    println!("cargo::rustc-env=NATIVE_GREETING=from_native_build_rs");
    println!("cargo::rustc-link-arg=-Wl,--defsym=NATIVE_DEMO_MARKER=0");
}
"""
    )
    (ws / "native_lib" / "src" / "lib.rs").write_text(
        """#[cfg(not(native_ready))]
compile_error!("missing dynamic cfg native_ready");
pub fn greeting() -> &'static str { env!("NATIVE_GREETING") }
"""
    )
    # mb_tool + mb_user (metabuild)
    (ws / "mb_tool" / "src").mkdir(parents=True)
    (ws / "mb_tool" / "Cargo.toml").write_text(
        '[package]\nname = "mb_tool"\nversion = "0.1.0"\nedition = "2021"\n'
    )
    (ws / "mb_tool" / "src" / "lib.rs").write_text(
        'pub fn metabuild() { println!("cargo::rustc-env=MB_STAMP=metabuild_ran"); }\n'
    )
    (ws / "mb_user" / "src").mkdir(parents=True)
    (ws / "mb_user" / "Cargo.toml").write_text(
        'cargo-features = ["metabuild"]\n[package]\nname = "mb_user"\nversion = "0.1.0"\nedition = "2021"\nmetabuild = ["mb_tool"]\n[build-dependencies]\nmb_tool = { path = "../mb_tool" }\n'
    )
    (ws / "mb_user" / "src" / "lib.rs").write_text(
        """pub fn stamp() -> &'static str { env!("MB_STAMP") }\n"""
    )
    # app binary + build.rs reading DEP_NATIVE_DEMO_API_VER + integration test reading CARGO_BIN_EXE_app
    (ws / "app" / "src").mkdir(parents=True)
    (ws / "app" / "tests").mkdir(parents=True)
    (ws / "app" / "Cargo.toml").write_text(
        """[package]
name = "app"
version = "0.1.0"
edition = "2021"
[dependencies]
left = { path = "../left" }
right = { path = "../right" }
native_lib = { path = "../native_lib" }
mb_user = { path = "../mb_user" }
"""
    )
    (ws / "app" / "build.rs").write_text(
        """fn main() {
    let api = std::env::var("DEP_NATIVE_DEMO_API_VER").expect("missing DEP_NATIVE_DEMO_API_VER");
    println!("cargo::rustc-env=APP_SEEN_API={api}");
    println!("cargo::rustc-cfg=app_build_ok");
}
"""
    )
    (ws / "app" / "src" / "main.rs").write_text(
        """#[cfg(not(app_build_ok))]
compile_error!("missing app_build_ok");
fn main() {
    println!(
        "left={}|right={}|diff_tid={}|native={}|api={}|mb={}",
        left::left_ver(),
        right::right_ver(),
        left::left_tid() != right::right_tid(),
        native_lib::greeting(),
        env!("APP_SEEN_API"),
        mb_user::stamp(),
    );
}
"""
    )
    (ws / "app" / "tests" / "cli_test.rs").write_text(
        """#[test]
fn invokes_app_bin() {
    let bin = env!("CARGO_BIN_EXE_app");
    let out = std::process::Command::new(bin).output().expect("run app");
    assert!(out.status.success());
    let s = String::from_utf8(out.stdout).unwrap();
    assert!(s.contains("left=1|right=2|diff_tid=true|native=from_native_build_rs|api=42|mb=metabuild_ran"), "got: {s}");
}
"""
    )


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--zerocopy-dir", required=True)
    ap.add_argument("--out-json", required=True)
    args = ap.parse_args()
    zc_dir = Path(args.zerocopy_dir).resolve()
    replayer_loc = len(Path(__file__).read_text().splitlines())

    report: dict[str, Any] = {
        "replayer_script_loc": replayer_loc,
        "cases": {},
    }

    with tempfile.TemporaryDirectory(prefix="ug_replay_") as tmp_s:
        tmp = Path(tmp_s)

        # Case (a): zerocopy --lib --features derive
        ug_a = json.loads(
            run_cmd(
                ["cargo", "build", "--offline", "--frozen", "--lib", "--features", "derive", "-Z", "unstable-options", "--unit-graph"],
                cwd=zc_dir,
            ).stdout
        )
        meta_zc = json.loads(
            run_cmd(["cargo", "metadata", "--offline", "--frozen", "--format-version=1"], cwd=zc_dir).stdout
        )
        r_a_strict = UnitGraphReplayer(zc_dir, ug_a, meta_zc, tmp / "zc_lib_strict", load_cargo_config_env=False).replay()
        r_a_cfg = UnitGraphReplayer(zc_dir, ug_a, meta_zc, tmp / "zc_lib_cfg", load_cargo_config_env=True).replay()
        report["cases"]["zerocopy_lib_derive"] = {
            "strict_ug_metadata": r_a_strict,
            "with_cargo_config_env": r_a_cfg,
        }

        # Case (b): zerocopy --all-targets --features derive,alloc
        ug_b = json.loads(
            run_cmd(
                ["cargo", "build", "--offline", "--frozen", "--all-targets", "--features", "derive,alloc", "-Z", "unstable-options", "--unit-graph"],
                cwd=zc_dir,
            ).stdout
        )
        r_b_strict = UnitGraphReplayer(zc_dir, ug_b, meta_zc, tmp / "zc_all_strict", load_cargo_config_env=False).replay()
        r_b_cfg = UnitGraphReplayer(zc_dir, ug_b, meta_zc, tmp / "zc_all_cfg", load_cargo_config_env=True).replay()
        report["cases"]["zerocopy_all_targets"] = {
            "strict_ug_metadata": r_b_strict,
            "with_cargo_config_env": r_b_cfg,
        }

        # Case (c): synthetic torture workspace (links, metabuild, dual-semver diamond, dynamic build.rs, CARGO_BIN_EXE_*)
        syn_ws = tmp / "syn_ws"
        build_synthetic_workspace(syn_ws)
        # Ground truth Cargo test
        gt_target = tmp / "syn_gt_target"
        gt_res = run_cmd(
            ["cargo", "test", "--all-targets", "--target-dir", str(gt_target)],
            cwd=syn_ws,
        )
        # Check cargo ground truth TypeId & OUT_DIR on synthetic workspace + zerocopy_lib
        ug_c_res = run_cmd(
            ["cargo", "test", "--no-run", "--all-targets", "-Z", "unstable-options", "--unit-graph"],
            cwd=syn_ws,
        )
        if ug_c_res.returncode != 0:
            raise RuntimeError(f"ug_c failed ({ug_c_res.returncode}): {ug_c_res.stderr}")
        ug_c = json.loads(ug_c_res.stdout)
        meta_c = json.loads(run_cmd(["cargo", "metadata", "--format-version=1"], cwd=syn_ws).stdout)
        r_c_strict = UnitGraphReplayer(syn_ws, ug_c, meta_c, tmp / "syn_strict", load_cargo_config_env=False).replay()
        # Also test synthetic workspace WITHOUT synthetic metadata hash (pure --unit-graph fields only) to show dual-semver collision
        r_c_no_synth_hash = UnitGraphReplayer(
            syn_ws, ug_c, meta_c, tmp / "syn_no_hash", load_cargo_config_env=False, synthesize_metadata_hash=False
        ).replay()
        report["cases"]["synthetic_multi_crate"] = {
            "cargo_ground_truth_rc": gt_res.returncode,
            "cargo_ground_truth_stdout": gt_res.stdout[-400:],
            "strict_ug_metadata_with_synth_hash": r_c_strict,
            "strict_ug_metadata_no_synth_hash": r_c_no_synth_hash,
        }

        # Case (d): isolated failure-mode workspace (dual-semver diamond + TypeId drift + CARGO_BIN_EXE_* + .cargo/config.toml [env])
        iso_ws = tmp / "iso_ws"
        iso_ws.mkdir()
        (iso_ws / ".cargo").mkdir()
        (iso_ws / ".cargo" / "config.toml").write_text('[env]\nCONFIG_TOKEN = "from_dot_cargo_config"\n')
        (iso_ws / "Cargo.toml").write_text(
            '[workspace]\nmembers = ["left", "right", "diamond_app", "tool_crate", "cfg_env_crate", "deny_check_cfg_crate"]\nexclude = ["shared_v1", "shared_v2"]\nresolver = "2"\n'
        )
        for v, n in [("1.0.0", "shared_v1"), ("2.0.0", "shared_v2")]:
            (iso_ws / n / "src").mkdir(parents=True)
            (iso_ws / n / "Cargo.toml").write_text(f'[package]\nname = "shared"\nversion = "{v}"\nedition = "2021"\n')
            (iso_ws / n / "src" / "lib.rs").write_text(f"pub struct Token;\npub fn ver() -> u32 {{ {v[0]} }}\n")
        for side, dep in [("left", "shared_v1"), ("right", "shared_v2")]:
            (iso_ws / side / "src").mkdir(parents=True)
            (iso_ws / side / "Cargo.toml").write_text(f'[package]\nname = "{side}"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\nshared = {{ path = "../{dep}" }}\n')
            (iso_ws / side / "src" / "lib.rs").write_text("pub fn v() -> u32 { shared::ver() }\npub fn tid() -> core::any::TypeId { core::any::TypeId::of::<shared::Token>() }\n")
        (iso_ws / "diamond_app" / "src").mkdir(parents=True)
        (iso_ws / "diamond_app" / "Cargo.toml").write_text('[package]\nname = "diamond_app"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\nleft = { path = "../left" }\nright = { path = "../right" }\n')
        (iso_ws / "diamond_app" / "src" / "main.rs").write_text('fn main() { println!("{}|{}|{:?}|{:?}", left::v(), right::v(), left::tid(), right::tid()); }\n')
        (iso_ws / "tool_crate" / "src").mkdir(parents=True)
        (iso_ws / "tool_crate" / "tests").mkdir(parents=True)
        (iso_ws / "tool_crate" / "Cargo.toml").write_text('[package]\nname = "tool_crate"\nversion = "0.1.0"\nedition = "2021"\n')
        (iso_ws / "tool_crate" / "src" / "main.rs").write_text('fn main() { println!("tool_ok"); }\n')
        (iso_ws / "tool_crate" / "tests" / "uses_bin.rs").write_text('#[test]\nfn t() { let p = env!("CARGO_BIN_EXE_tool_crate"); assert!(!p.is_empty()); }\n')
        (iso_ws / "cfg_env_crate" / "src").mkdir(parents=True)
        (iso_ws / "cfg_env_crate" / "Cargo.toml").write_text('[package]\nname = "cfg_env_crate"\nversion = "0.1.0"\nedition = "2021"\n')
        (iso_ws / "cfg_env_crate" / "src" / "lib.rs").write_text('pub const TOK: &str = env!("CONFIG_TOKEN");\n')
        (iso_ws / "deny_check_cfg_crate" / "src").mkdir(parents=True)
        (iso_ws / "deny_check_cfg_crate" / "Cargo.toml").write_text('[package]\nname = "deny_check_cfg_crate"\nversion = "0.1.0"\nedition = "2021"\n[features]\nalpha = []\n')
        (iso_ws / "deny_check_cfg_crate" / "src" / "lib.rs").write_text('#![deny(unexpected_cfgs)]\n#[cfg(feature = "alpha")] pub fn a() {}\n')

        iso_gt_t = tmp / "iso_gt_target"
        iso_gt_test = run_cmd(["cargo", "test", "--all-targets", "--target-dir", str(iso_gt_t)], cwd=iso_ws)
        iso_gt_bins = run_cmd(["cargo", "build", "--bins", "--target-dir", str(iso_gt_t)], cwd=iso_ws)
        iso_gt_diamond = run_cmd([str(iso_gt_t / "debug" / "diamond_app")], cwd=iso_ws).stdout.strip()
        ug_d = json.loads(run_cmd(["cargo", "build", "--all-targets", "-Z", "unstable-options", "--unit-graph"], cwd=iso_ws).stdout)
        meta_d = json.loads(run_cmd(["cargo", "metadata", "--format-version=1"], cwd=iso_ws).stdout)
        rep_d_no = UnitGraphReplayer(iso_ws, ug_d, meta_d, tmp / "iso_no_hash", load_cargo_config_env=False, synthesize_metadata_hash=False)
        r_d_no = rep_d_no.replay()
        rep_d_sy = UnitGraphReplayer(iso_ws, ug_d, meta_d, tmp / "iso_synth_hash", load_cargo_config_env=False, synthesize_metadata_hash=True)
        r_d_sy = rep_d_sy.replay()
        replayed_diamond = ""
        for idx, art in rep_d_sy.unit_artifacts.items():
            u = ug_d["units"][idx]
            if u["target"]["name"] == "diamond_app" and u["mode"] == "build":
                replayed_diamond = run_cmd([str(art)], cwd=iso_ws).stdout.strip()
        report["cases"]["synthetic_isolated_failures"] = {
            "cargo_gt_test_rc": iso_gt_test.returncode,
            "cargo_gt_bins_rc": iso_gt_bins.returncode,
            "cargo_gt_diamond_output": iso_gt_diamond,
            "replayed_diamond_output": replayed_diamond,
            "typeid_matches_cargo_gt": replayed_diamond == iso_gt_diamond,
            "strict_no_synth_hash": r_d_no,
            "strict_with_synth_hash": r_d_sy,
        }

    Path(args.out_json).write_text(json.dumps(report, indent=2))
    print(json.dumps(
        {
            "replayer_script_loc": report["replayer_script_loc"],
            "zerocopy_lib_derive_strict": {k: v for k, v in report["cases"]["zerocopy_lib_derive"]["strict_ug_metadata"].items() if k in ("total_units", "ok", "failed", "blocked_by_dep", "elapsed_sec")},
            "zerocopy_lib_derive_cfg": {k: v for k, v in report["cases"]["zerocopy_lib_derive"]["with_cargo_config_env"].items() if k in ("total_units", "ok", "failed", "blocked_by_dep", "elapsed_sec")},
            "zerocopy_all_strict": {k: v for k, v in report["cases"]["zerocopy_all_targets"]["strict_ug_metadata"].items() if k in ("total_units", "ok", "failed", "blocked_by_dep", "elapsed_sec")},
            "zerocopy_all_cfg": {k: v for k, v in report["cases"]["zerocopy_all_targets"]["with_cargo_config_env"].items() if k in ("total_units", "ok", "failed", "blocked_by_dep", "elapsed_sec")},
            "synthetic_gt_rc": report["cases"]["synthetic_multi_crate"]["cargo_ground_truth_rc"],
            "synthetic_strict_synth_hash": {k: v for k, v in report["cases"]["synthetic_multi_crate"]["strict_ug_metadata_with_synth_hash"].items() if k in ("total_units", "ok", "failed", "blocked_by_dep", "elapsed_sec")},
            "synthetic_strict_no_hash": {k: v for k, v in report["cases"]["synthetic_multi_crate"]["strict_ug_metadata_no_synth_hash"].items() if k in ("total_units", "ok", "failed", "blocked_by_dep", "elapsed_sec")},
        },
        indent=2,
    ))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
