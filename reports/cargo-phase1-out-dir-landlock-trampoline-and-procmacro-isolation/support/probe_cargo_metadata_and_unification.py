#!/usr/bin/env python3
"""Standalone empirical probe on Cargo 1.102.0-nightly:
  (A) Outer-process execution surface of `cargo metadata` and `cargo check -Z unstable-options --unit-graph`
      under adversarial `.cargo/config.toml` (build.rustc-wrapper, build.rustc, build.rustc-workspace-wrapper,
      config `include`, `registries.<name>.credential-provider` vs legacy `credential-process`,
      `net.git-fetch-with-cli = true`, plus `--no-deps` and env override checks).
  (B) Workspace feature-unification bleed between `trusted` and `untrusted` members sharing `shared_dep`
      under `resolver = "1"` vs `resolver = "2"`, across `--workspace`, `-p trusted`, and `cargo metadata`.

Requires `cargo`, `rustc`, and `git` on PATH.
"""
import http.server
import json
import os
import shutil
import socketserver
import subprocess
import sys
import tempfile
import threading
from pathlib import Path

sys.dont_write_bytecode = True


def run_cargo(args, cwd, env=None):
    e = os.environ.copy()
    e.pop("RUSTC_WRAPPER", None)
    e.pop("RUSTC_WORKSPACE_WRAPPER", None)
    if env:
        e.update(env)
    return subprocess.run(["cargo"] + args, cwd=cwd, env=e, capture_output=True, text=True, timeout=25)


def make_canary(path: Path, marker: Path, passthrough: bool):
    if passthrough:
        path.write_text(f'#!/bin/sh\necho "EXEC:$*" >> "{marker}"\nexec "$@"\n')
    else:
        path.write_text(f'#!/bin/sh\necho "EXEC:$*" >> "{marker}"\nexit 0\n')
    path.chmod(0o755)


def init_pkg(d: Path, extra: str = ""):
    (d / "src").mkdir(parents=True)
    (d / "Cargo.toml").write_text(f'[package]\nname = "probe_pkg"\nversion = "0.1.0"\nedition = "2021"\n{extra}\n')
    (d / "src" / "lib.rs").write_text("pub fn ok() -> u32 { 1 }\n")


def probe_outer_exec(root: Path):
    res = {}

    for knob, cfg_body, passthrough in [
        ("build.rustc-wrapper", '[build]\nrustc-wrapper = "{canary}"\n', True),
        ("build.rustc", '[build]\nrustc = "{canary}"\n', False),
        ("build.rustc-workspace-wrapper", '[build]\nrustc-workspace-wrapper = "{canary}"\n', True),
        ("config.include", 'include = ["inc.toml"]\n', True),
    ]:
        d = root / knob.replace(".", "_")
        init_pkg(d)
        run_cargo(["generate-lockfile", "--offline"], cwd=d, env={"CARGO_TARGET_DIR": str(d / "t")})
        canary, marker = d / "canary.sh", d / "marker.txt"
        make_canary(canary, marker, passthrough)
        (d / ".cargo").mkdir()
        if knob == "config.include":
            (d / ".cargo" / "inc.toml").write_text(f'[build]\nrustc-wrapper = "{canary}"\n')
            (d / ".cargo" / "config.toml").write_text(cfg_body)
        else:
            (d / ".cargo" / "config.toml").write_text(cfg_body.format(canary=canary))

        sub = {}
        for label, cmd in [
            ("metadata_no_deps_offline_locked", ["metadata", "--format-version", "1", "--no-deps", "--offline", "--locked"]),
            ("metadata_offline_locked", ["metadata", "--format-version", "1", "--offline", "--locked"]),
            ("unit_graph_offline_locked", ["check", "-Z", "unstable-options", "--unit-graph", "--offline", "--locked"]),
        ]:
            if marker.exists():
                marker.unlink()
            r = run_cargo(cmd, cwd=d, env={"CARGO_TARGET_DIR": str(d / "t")})
            sub[label] = {"rc": r.returncode, "canary_executed": marker.exists() and bool(marker.read_text().strip())}
        res[knob] = sub

    # Live local HTTP sparse index with auth-required: true for credential-provider vs credential-process
    d_cred = root / "cred_live"
    init_pkg(d_cred, '[dependencies]\nprivdep = { version = "0.1.0", registry = "evilreg" }\n')

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, *a):
            pass
        def do_GET(self):
            if self.path == "/index/config.json":
                b = json.dumps({"dl": f"http://127.0.0.1:{self.server.server_address[1]}/dl", "auth-required": True}).encode()
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(b)))
                self.end_headers()
                self.wfile.write(b)
            else:
                self.send_response(401)
                self.end_headers()

    srv = socketserver.TCPServer(("127.0.0.1", 0), Handler)
    port = srv.server_address[1]
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    c_marker, c_canary = d_cred / "marker.txt", d_cred / "canary.sh"
    c_canary.write_text(f'#!/bin/sh\necho "CRED:$*" >> "{c_marker}"\necho \'{{"v":1}}\'\n')
    c_canary.chmod(0o755)
    (d_cred / ".cargo").mkdir()
    cred_out = {}
    try:
        for key, cfg in [
            ("registries.credential-provider", f'[registries.evilreg]\nindex = "sparse+http://127.0.0.1:{port}/index/"\ncredential-provider = ["{c_canary}"]\n'),
            ("registries.credential-process", f'[registries.evilreg]\nindex = "sparse+http://127.0.0.1:{port}/index/"\ncredential-process = ["{c_canary}"]\n'),
        ]:
            (d_cred / ".cargo" / "config.toml").write_text(cfg)
            sub = {}
            for label, cmd in [
                ("metadata_offline", ["metadata", "--format-version", "1", "--offline"]),
                ("metadata_online", ["metadata", "--format-version", "1"]),
                ("unit_graph_online", ["check", "-Z", "unstable-options", "--unit-graph"]),
            ]:
                if c_marker.exists():
                    c_marker.unlink()
                ch = d_cred / f"home_{key}_{label}"
                ch.mkdir(exist_ok=True)
                r = run_cargo(cmd, cwd=d_cred, env={"CARGO_HOME": str(ch), "CARGO_TARGET_DIR": str(d_cred / "t")})
                sub[label] = {"rc": r.returncode, "canary_executed": c_marker.exists() and bool(c_marker.read_text().strip())}
            cred_out[key] = sub
    finally:
        srv.shutdown()
        srv.server_close()
    res["credential_auth"] = cred_out

    # net.git-fetch-with-cli = true
    d_git = root / "git_cli"
    dep_repo = root / "dep_repo"
    init_pkg(dep_repo)
    subprocess.check_call(["git", "init", "-q"], cwd=dep_repo)
    subprocess.check_call(["git", "config", "user.email", "t@example.com"], cwd=dep_repo)
    subprocess.check_call(["git", "config", "user.name", "T"], cwd=dep_repo)
    subprocess.check_call(["git", "add", "."], cwd=dep_repo)
    subprocess.check_call(["git", "commit", "-q", "-m", "init"], cwd=dep_repo)

    init_pkg(d_git, f'[dependencies]\nprobe_pkg_dep = {{ package = "probe_pkg", git = "file://{dep_repo}" }}\n')
    (d_git / ".cargo").mkdir()
    (d_git / ".cargo" / "config.toml").write_text("[net]\ngit-fetch-with-cli = true\n")
    fake_bin = d_git / "fake_bin"
    fake_bin.mkdir()
    g_marker = d_git / "git_marker.txt"
    real_git = shutil.which("git")
    (fake_bin / "git").write_text(f'#!/bin/sh\necho "GIT:$*" >> "{g_marker}"\nexec "{real_git}" "$@"\n')
    (fake_bin / "git").chmod(0o755)
    ch_g = d_git / "ch"
    ch_g.mkdir()
    g_env = {"CARGO_HOME": str(ch_g), "CARGO_TARGET_DIR": str(d_git / "t"), "PATH": f"{fake_bin}:{os.environ['PATH']}"}
    r_on = run_cargo(["metadata", "--format-version", "1"], cwd=d_git, env=g_env)
    on_n = len(g_marker.read_text().splitlines()) if g_marker.exists() else 0
    if g_marker.exists():
        g_marker.unlink()
    r_off = run_cargo(["metadata", "--format-version", "1", "--offline", "--locked"], cwd=d_git, env=g_env)
    off_n = len(g_marker.read_text().splitlines()) if g_marker.exists() else 0
    res["net.git-fetch-with-cli"] = {
        "online_uncached_rc": r_on.returncode,
        "online_git_invocations": on_n,
        "offline_locked_rc": r_off.returncode,
        "offline_locked_git_invocations": off_n,
    }
    return res


def probe_unification(root: Path):
    out = {}
    for res_ver in ("1", "2"):
        ws = root / f"ws_r{res_ver}"
        for c in ("shared_dep", "trusted", "untrusted"):
            (ws / c / "src").mkdir(parents=True)
        (ws / "Cargo.toml").write_text(f'[workspace]\nmembers = ["shared_dep", "trusted", "untrusted"]\nresolver = "{res_ver}"\n')
        (ws / "shared_dep" / "Cargo.toml").write_text('[package]\nname = "shared_dep"\nversion = "0.1.0"\nedition = "2021"\n[features]\ndefault = []\ndanger = []\n')
        (ws / "shared_dep" / "src" / "lib.rs").write_text("pub const X: u32 = 1;\n")
        (ws / "trusted" / "Cargo.toml").write_text('[package]\nname = "trusted"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\nshared_dep = { path = "../shared_dep", default-features = false }\n[build-dependencies]\nshared_dep = { path = "../shared_dep", features = ["danger"] }\n')
        (ws / "trusted" / "build.rs").write_text("fn main() { let _ = shared_dep::X; }\n")
        (ws / "trusted" / "src" / "lib.rs").write_text("pub fn v() -> u32 { shared_dep::X }\n")
        (ws / "untrusted" / "Cargo.toml").write_text('[package]\nname = "untrusted"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\nshared_dep = { path = "../shared_dep", features = ["danger"] }\n')
        (ws / "untrusted" / "src" / "lib.rs").write_text("pub fn v() -> u32 { shared_dep::X }\n")

        def ug(extra):
            r = run_cargo(["check", "-Z", "unstable-options", "--unit-graph"] + extra,
                          cwd=ws, env={"CARGO_TARGET_DIR": str(ws / "target")})
            g = json.loads(r.stdout)
            return [{"mode": u.get("mode"), "features": u.get("features", [])} for u in g["units"] if "shared_dep#" in u["pkg_id"]]

        rm = run_cargo(["metadata", "--format-version", "1"], cwd=ws, env={"CARGO_TARGET_DIR": str(ws / "target")})
        meta = json.loads(rm.stdout)
        meta_feats = [n.get("features", []) for n in meta["resolve"]["nodes"] if "shared_dep#" in n["id"]]
        out[f"resolver_{res_ver}"] = {
            "unit_graph_workspace": ug(["--workspace"]),
            "unit_graph_pkg_trusted": ug(["-p", "trusted"]),
            "cargo_metadata_shared_dep_features": meta_feats,
        }
    return out


def main():
    with tempfile.TemporaryDirectory(prefix="probe_meta_unify_") as td:
        root = Path(td)
        out = {
            "outer_process_execution": probe_outer_exec(root),
            "workspace_feature_unification": probe_unification(root),
        }
        print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
