#!/usr/bin/env python3
"""Revalidation probe for cargo install lockfile traps, .cargo_vcs_info.json, and rust-toolchain.toml."""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import subprocess
import tarfile
import tempfile
from pathlib import Path


def run(cmd: list[str], cwd: Path | None = None, env: dict[str, str] | None = None) -> dict:
    merged = os.environ.copy()
    if env:
        merged.update(env)
    proc = subprocess.run(cmd, cwd=cwd, env=merged, capture_output=True, text=True)
    return {"rc": proc.returncode, "stdout": proc.stdout.strip(), "stderr": proc.stderr.strip()}


def cargo_cmd(toolchain: str | None, *args: str) -> list[str]:
    if toolchain:
        return ["cargo", f"+{toolchain}", *args]
    return ["cargo", *args]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--toolchain", default=None, help="Optional rustup toolchain selector (e.g. 1.99.1 or 1.100.0)")
    args = ap.parse_args()

    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        dl_dir = base / "dl"
        idx_dir = base / "idx"
        dl_dir.mkdir()
        idx_dir.mkdir()

        run(["git", "init", "-b", "main"], cwd=idx_dir)
        run(["git", "config", "user.email", "probe@example.com"], cwd=idx_dir)
        run(["git", "config", "user.name", "Probe"], cwd=idx_dir)
        (idx_dir / "config.json").write_text(json.dumps({"dl": f"file://{dl_dir}/{{crate}}/{{version}}/download"}))
        run(["git", "add", "."], cwd=idx_dir)
        run(["git", "commit", "-m", "init"], cwd=idx_dir)

        def add_index(name: str, vers: str, deps: list[dict], cksum: str) -> None:
            rel = Path(name[:2]) / name[2:4] / name
            p = idx_dir / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            with p.open("a", encoding="utf-8") as f:
                f.write(
                    json.dumps(
                        {"name": name, "vers": vers, "deps": deps, "cksum": cksum, "features": {}, "yanked": False}
                    )
                    + "\n"
                )
            run(["git", "add", "."], cwd=idx_dir)
            run(["git", "commit", "-m", f"add {name} {vers}"], cwd=idx_dir)

        for ver in ("0.1.0", "0.1.1"):
            sd = base / f"subdep_{ver}"
            (sd / "src").mkdir(parents=True)
            (sd / "Cargo.toml").write_text(f'[package]\nname = "subdep"\nversion = "{ver}"\nedition = "2021"\n')
            (sd / "src" / "lib.rs").write_text(f'pub fn tag() -> &\'static str {{ "subdep-{ver}" }}\n')
            r = run(cargo_cmd(args.toolchain, "package", "--no-verify"), cwd=sd)
            assert r["rc"] == 0, r
            data = (sd / "target" / "package" / f"subdep-{ver}.crate").read_bytes()
            (dl_dir / "subdep" / ver).mkdir(parents=True)
            (dl_dir / "subdep" / ver / "download").write_bytes(data)
            add_index("subdep", ver, [], hashlib.sha256(data).hexdigest())

        ch_build = base / "ch_build"
        ch_build.mkdir()
        (ch_build / "config.toml").write_text(f'[registries.local]\nindex = "file://{idx_dir}"\n')

        app = base / "app"
        (app / "src").mkdir(parents=True)
        (app / "Cargo.toml").write_text(
            '[package]\nname = "demoapp"\nversion = "0.1.0"\nedition = "2021"\n\n'
            '[dependencies]\nsubdep = { version = "0.1.0", registry = "local" }\n'
        )
        (app / "src" / "main.rs").write_text('fn main() { println!("RESOLVED={}", subdep::tag()); }\n')
        run(["git", "init", "-b", "main"], cwd=app)
        run(["git", "config", "user.email", "probe@example.com"], cwd=app)
        run(["git", "config", "user.name", "Probe"], cwd=app)
        run(cargo_cmd(args.toolchain, "generate-lockfile"), cwd=app, env={"CARGO_HOME": str(ch_build)})
        run(
            cargo_cmd(args.toolchain, "update", "-p", "subdep", "--precise", "0.1.0"),
            cwd=app,
            env={"CARGO_HOME": str(ch_build)},
        )
        run(["git", "add", "."], cwd=app)
        run(["git", "commit", "-m", "clean"], cwd=app)

        r_clean = run(cargo_cmd(args.toolchain, "package", "--no-verify"), cwd=app, env={"CARGO_HOME": str(ch_build)})
        assert r_clean["rc"] == 0, r_clean
        orig_crate = app / "target" / "package" / "demoapp-0.1.0.crate"

        # Publish 0.1.0 (with Cargo.lock pinning subdep 0.1.0)
        d0 = orig_crate.read_bytes()
        (dl_dir / "demoapp" / "0.1.0").mkdir(parents=True)
        (dl_dir / "demoapp" / "0.1.0" / "download").write_bytes(d0)
        deps_meta = [
            {
                "name": "subdep",
                "req": "^0.1.0",
                "features": [],
                "optional": False,
                "default_features": True,
                "target": None,
                "kind": "normal",
                "registry": None,
            }
        ]
        add_index("demoapp", "0.1.0", deps_meta, hashlib.sha256(d0).hexdigest())

        # Publish 0.1.1 (stripped Cargo.lock)
        nolock = base / "demoapp-0.1.1.crate"
        with tarfile.open(orig_crate, "r:gz") as stf, tarfile.open(nolock, "w:gz") as dtf:
            for m in stf.getmembers():
                if m.name.endswith("/Cargo.lock"):
                    continue
                raw = stf.extractfile(m).read() if m.isfile() else b""
                nn = m.name.replace("demoapp-0.1.0", "demoapp-0.1.1")
                if nn.endswith("/Cargo.toml") or nn.endswith("/Cargo.toml.orig"):
                    raw = raw.replace(b'name = "demoapp"\nversion = "0.1.0"', b'name = "demoapp"\nversion = "0.1.1"')
                ti = tarfile.TarInfo(name=nn)
                ti.size = len(raw)
                ti.mode = m.mode
                dtf.addfile(ti, io.BytesIO(raw))
        d1 = nolock.read_bytes()
        (dl_dir / "demoapp" / "0.1.1").mkdir(parents=True)
        (dl_dir / "demoapp" / "0.1.1" / "download").write_bytes(d1)
        add_index("demoapp", "0.1.1", deps_meta, hashlib.sha256(d1).hexdigest())

        # Publish 0.1.2 (forged .cargo_vcs_info.json + valid Cargo.lock)
        forged = base / "demoapp-0.1.2.crate"
        with tarfile.open(orig_crate, "r:gz") as stf, tarfile.open(forged, "w:gz") as dtf:
            for m in stf.getmembers():
                raw = stf.extractfile(m).read() if m.isfile() else b""
                nn = m.name.replace("demoapp-0.1.0", "demoapp-0.1.2")
                if nn.endswith("/Cargo.toml") or nn.endswith("/Cargo.toml.orig") or nn.endswith("/Cargo.lock"):
                    raw = raw.replace(b'name = "demoapp"\nversion = "0.1.0"', b'name = "demoapp"\nversion = "0.1.2"')
                elif nn.endswith("/.cargo_vcs_info.json"):
                    raw = json.dumps({"git": {"sha1": "deadbeef" * 5}, "path_in_vcs": ""}).encode("utf-8")
                ti = tarfile.TarInfo(name=nn)
                ti.size = len(raw)
                ti.mode = m.mode
                dtf.addfile(ti, io.BytesIO(raw))
        d2 = forged.read_bytes()
        (dl_dir / "demoapp" / "0.1.2").mkdir(parents=True)
        (dl_dir / "demoapp" / "0.1.2" / "download").write_bytes(d2)
        add_index("demoapp", "0.1.2", deps_meta, hashlib.sha256(d2).hexdigest())

        # Dirty package test
        (app / "src" / "main.rs").write_text('fn main() { println!("dirty"); }\n')
        r_dirty_fail = run(cargo_cmd(args.toolchain, "package", "--no-verify"), cwd=app, env={"CARGO_HOME": str(ch_build)})
        r_dirty_ok = run(
            cargo_cmd(args.toolchain, "package", "--no-verify", "--allow-dirty"),
            cwd=app,
            env={"CARGO_HOME": str(ch_build)},
        )
        dirty_vcs = None
        if r_dirty_ok["rc"] == 0:
            with tarfile.open(orig_crate, "r:gz") as tf:
                for m in tf.getmembers():
                    if m.name.endswith("/.cargo_vcs_info.json"):
                        dirty_vcs = json.loads(tf.extractfile(m).read().decode("utf-8"))

        # Install matrix
        installs = {}
        for label, ver, locked in (
            ("with_lock_unlocked", "=0.1.0", False),
            ("with_lock_locked", "=0.1.0", True),
            ("no_lock_locked", "=0.1.1", True),
            ("forged_vcs_locked", "=0.1.2", True),
        ):
            ch = base / f"ch_{label}"
            rt = base / f"rt_{label}"
            ch.mkdir()
            rt.mkdir()
            (ch / "config.toml").write_text(f'[registries.local]\nindex = "file://{idx_dir}"\n')
            cmd = cargo_cmd(args.toolchain, "install", "--registry", "local", "--root", str(rt))
            if locked:
                cmd.append("--locked")
            cmd += ["demoapp", "--version", ver]
            ri = run(cmd, cwd=base, env={"CARGO_HOME": str(ch)})
            bo = run([str(rt / "bin" / "demoapp")])["stdout"] if (rt / "bin" / "demoapp").exists() else None
            installs[label] = {
                "rc": ri["rc"],
                "resolved": bo,
                "missing_lock_warning": "no Cargo.lock file published" in ri["stderr"],
            }

        # rust-toolchain.toml unknown sha256 field probe
        rt_dir = base / "rt_toml"
        rt_dir.mkdir()
        tc_chan = args.toolchain or "stable"
        (rt_dir / "rust-toolchain.toml").write_text(
            f'[toolchain]\nchannel = "{tc_chan}"\nsha256 = "0000000000000000000000000000000000000000000000000000000000000000"\n'
        )
        rt_probe = run(["rustc", "--version"], cwd=rt_dir)

        out = {
            "cargo_version": run(cargo_cmd(args.toolchain, "--version"))["stdout"],
            "dirty_pkg_without_flag_rc": r_dirty_fail["rc"],
            "dirty_pkg_with_allow_dirty_rc": r_dirty_ok["rc"],
            "dirty_vcs_info_has_dirty_true": bool(dirty_vcs and dirty_vcs.get("git", {}).get("dirty") is True),
            "installs": installs,
            "rust_toolchain_toml_unknown_sha256_rc": rt_probe["rc"],
            "rust_toolchain_toml_unknown_sha256_stderr": rt_probe["stderr"],
        }
        print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
