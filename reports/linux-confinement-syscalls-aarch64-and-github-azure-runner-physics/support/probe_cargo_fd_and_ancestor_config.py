#!/usr/bin/env python3
"""Empirical probe for:
(A) Inherited O_CLOEXEC-cleared SOCK_SEQPACKET / pipe FD survival across
    `cargo check` into `RUSTC_WRAPPER`, `build.rs`, and proc-macro execution
    (both unconfined and under Landlock + seccomp `--socketpair-only`).
(B) Cargo ancestor `.cargo/config[.toml]` discovery under Landlock confinement
    when an ancestor directory (such as `/home/runner/.cargo`) is outside the
    Landlock allowlist.

Usage:
    gcc -O2 support/probe_landlock_unix.c -o /tmp/probe_landlock_unix
    python3 support/probe_cargo_fd_and_ancestor_config.py /tmp/probe_landlock_unix
"""

from __future__ import annotations

import os
import shutil
import socket
import subprocess
import sys
import tempfile
from pathlib import Path


def write_text(path: Path, text: str, executable: bool = False) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    if executable:
        path.chmod(path.stat().st_mode | 0o755)


def make_test_crate(crate_dir: Path, include_build_rs: bool = True, include_procmacro: bool = True) -> None:
    if include_procmacro:
        write_text(
            crate_dir / "Cargo.toml",
            """[package]
name = "probe_crate"
version = "0.1.0"
edition = "2021"

[dependencies]
pm = { path = "pm" }
""",
        )
        write_text(
            crate_dir / "pm" / "Cargo.toml",
            """[package]
name = "pm"
version = "0.1.0"
edition = "2021"

[lib]
proc-macro = true
""",
        )
        write_text(
            crate_dir / "pm" / "src" / "lib.rs",
            r'''extern crate proc_macro;
use proc_macro::TokenStream;

extern "C" {
    fn write(fd: i32, buf: *const u8, count: usize) -> isize;
}

#[proc_macro]
pub fn probe_macro(_input: TokenStream) -> TokenStream {
    if let Ok(fd_str) = std::env::var("RECORDER_FD") {
        if let Ok(fd) = fd_str.parse::<i32>() {
            let msg = format!("FROM_PROCMACRO:pid={}:fd={}", std::process::id(), fd);
            let _ = unsafe { write(fd, msg.as_ptr(), msg.len()) };
        }
    }
    "pub fn macro_generated() -> u32 { 7 }".parse().unwrap()
}
''',
        )
        write_text(
            crate_dir / "src" / "lib.rs",
            "pm::probe_macro!();\npub fn check_ok() -> u32 { macro_generated() }\n",
        )
    else:
        write_text(
            crate_dir / "Cargo.toml",
            """[package]
name = "probe_crate"
version = "0.1.0"
edition = "2021"
""",
        )
        write_text(crate_dir / "src" / "lib.rs", "pub fn check_ok() -> u32 { 42 }\n")

    if include_build_rs:
        write_text(
            crate_dir / "build.rs",
            r'''extern "C" {
    fn write(fd: i32, buf: *const u8, count: usize) -> isize;
}

fn main() {
    if let Ok(fd_str) = std::env::var("RECORDER_FD") {
        if let Ok(fd) = fd_str.parse::<i32>() {
            let msg = format!("FROM_BUILD_RS:pid={}:fd={}", std::process::id(), fd);
            let _ = unsafe { write(fd, msg.as_ptr(), msg.len()) };
        }
    }
}
''',
        )


def make_rustc_wrapper(wrapper_path: Path) -> None:
    write_text(
        wrapper_path,
        """#!/usr/bin/env python3
import os, sys

fd_str = os.environ.get("RECORDER_FD")
crate_name = ""
for i, a in enumerate(sys.argv):
    if a == "--crate-name" and i + 1 < len(sys.argv):
        crate_name = sys.argv[i + 1]
        break

if fd_str is not None:
    fd = int(fd_str)
    msg = f"FROM_RUSTC_WRAPPER:pid={os.getpid()}:crate={crate_name}:fd={fd}".encode()
    try:
        os.write(fd, msg)
    except OSError:
        pass

os.execvp(sys.argv[1], sys.argv[1:])
""",
        executable=True,
    )


def standard_ro_paths() -> list[str]:
    paths = ["/usr", "/lib", "/lib64", "/bin", "/etc", "/proc", "/dev/null", "/dev/urandom"]
    for env_var in ("RUSTUP_HOME", "CARGO_HOME"):
        val = os.environ.get(env_var)
        if val and os.path.exists(val):
            paths.append(val)
    home = Path.home()
    for d in (home / ".rustup", home / ".cargo"):
        if d.exists() and str(d) not in paths:
            paths.append(str(d))
    cargo_bin = shutil.which("cargo")
    if cargo_bin:
        p = Path(cargo_bin).resolve()
        for anc in list(p.parents)[:4]:
            if str(anc) not in ("/", "/usr", "/usr/local", str(home)):
                paths.append(str(anc))
    seen = set()
    out = []
    for p in paths:
        if os.path.exists(p) and p not in seen:
            seen.add(p)
            out.append(p)
    return out


def run_part_a(harness_bin: str) -> None:
    print("=== PART A: Phase-1 Recorder FD Inheritance through cargo check ===")
    for kind in ("seqpacket", "pipe"):
        for confined in (False, True):
            with tempfile.TemporaryDirectory(prefix="probe_fd_") as td:
                root = Path(td)
                crate_dir = root / "crate"
                target_dir = root / "target"
                tmp_dir = root / "tmp"
                clean_home = root / "home"
                for d in (target_dir, tmp_dir, clean_home):
                    d.mkdir()
                make_test_crate(crate_dir, include_build_rs=True, include_procmacro=True)
                wrapper = root / "rustc_wrapper.py"
                make_rustc_wrapper(wrapper)

                if kind == "seqpacket":
                    s_parent, s_child = socket.socketpair(socket.AF_UNIX, socket.SOCK_SEQPACKET)
                    parent_fd = s_parent.fileno()
                    child_fd = s_child.fileno()
                else:
                    parent_fd, child_fd = os.pipe()
                    s_parent = s_child = None

                os.set_inheritable(child_fd, True)

                env = os.environ.copy()
                env["RECORDER_FD"] = str(child_fd)
                env["RUSTC_WRAPPER"] = str(wrapper)
                env["CARGO_TARGET_DIR"] = str(target_dir)
                env["TMPDIR"] = str(tmp_dir)
                env["HOME"] = str(clean_home)
                if "RUSTUP_HOME" not in env and (Path.home() / ".rustup").exists():
                    env["RUSTUP_HOME"] = str(Path.home() / ".rustup")
                if "CARGO_HOME" not in env and (Path.home() / ".cargo").exists():
                    env["CARGO_HOME"] = str(Path.home() / ".cargo")

                cmd = ["cargo", "check", "--offline", "--manifest-path", str(crate_dir / "Cargo.toml")]
                if confined:
                    ll_cmd = [harness_bin, "--exec-landlock", "--socketpair-only"]
                    for p in standard_ro_paths():
                        ll_cmd += ["--ro", p]
                    ll_cmd += ["--ro", str(wrapper), "--rw", str(root)]
                    ll_cmd += ["--"] + cmd
                    cmd = ll_cmd

                proc = subprocess.Popen(
                    cmd,
                    cwd=str(crate_dir),
                    env=env,
                    pass_fds=(child_fd,),
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                )
                if s_child is not None:
                    s_child.close()
                else:
                    os.close(child_fd)

                frames: list[str] = []
                if s_parent is not None:
                    s_parent.settimeout(30.0)
                    while True:
                        try:
                            data = s_parent.recv(4096)
                            if not data:
                                break
                            frames.append(data.decode("utf-8", errors="replace"))
                        except socket.timeout:
                            frames.append("TIMEOUT")
                            break
                    s_parent.close()
                else:
                    buf = b""
                    while True:
                        chunk = os.read(parent_fd, 4096)
                        if not chunk:
                            break
                        buf += chunk
                    os.close(parent_fd)
                    frames = [buf.decode("utf-8", errors="replace")]

                _, err = proc.communicate(timeout=30)
                saw_wrapper = any("FROM_RUSTC_WRAPPER" in f for f in frames)
                saw_build_rs = any("FROM_BUILD_RS" in f for f in frames)
                saw_procmacro = any("FROM_PROCMACRO" in f for f in frames)
                print(
                    f"kind={kind:9s} confined={str(confined):5s} | rc={proc.returncode} | "
                    f"frames={len(frames)} | wrapper={saw_wrapper} build_rs={saw_build_rs} procmacro={saw_procmacro}"
                )
                if proc.returncode != 0:
                    print("  STDERR:", err.decode("utf-8", errors="replace").strip()[:400])


def run_part_b(harness_bin: str) -> None:
    print("\n=== PART B: Ancestor .cargo/config[.toml] EACCES under Landlock ===")
    cases = [
        ("B1:empty_ancestor_.cargo_dir", None, False, False),
        ("B2:ancestor_.cargo/config.toml", "config.toml", False, False),
        ("B3:ancestor_.cargo/config_legacy", "config", False, False),
        ("B4:ancestor_config.toml+clean_HOME", "config.toml", True, False),
        ("B5:moved_repo_outside_ancestor+clean_HOME", "config.toml", True, True),
    ]
    for name, cfg_file, clean_home_override, move_outside in cases:
        with tempfile.TemporaryDirectory(prefix="probe_anc_") as td:
            root = Path(td)
            sim_runner_home = root / "home" / "runner"
            anc_cargo = sim_runner_home / ".cargo"
            anc_cargo.mkdir(parents=True)
            if cfg_file is not None:
                write_text(anc_cargo / cfg_file, "# empty config\n")

            if move_outside:
                repo_dir = root / "outside_work" / "repo"
            else:
                repo_dir = sim_runner_home / "work" / "repo" / "repo"
            make_test_crate(repo_dir, include_build_rs=False, include_procmacro=False)

            isolated_cargo_home = root / "isolated_cargo_home"
            isolated_cargo_home.mkdir()
            target_dir = root / "target"
            target_dir.mkdir()
            tmp_dir = root / "tmp"
            tmp_dir.mkdir()
            clean_home = root / "clean_home"
            clean_home.mkdir()

            env = os.environ.copy()
            env["HOME"] = str(clean_home if clean_home_override else sim_runner_home)
            env["CARGO_HOME"] = str(isolated_cargo_home)
            env["CARGO_TARGET_DIR"] = str(target_dir)
            env["TMPDIR"] = str(tmp_dir)
            if "RUSTUP_HOME" not in env and (Path.home() / ".rustup").exists():
                env["RUSTUP_HOME"] = str(Path.home() / ".rustup")

            ll_cmd = [harness_bin, "--exec-landlock", "--socketpair-only"]
            for p in standard_ro_paths():
                ll_cmd += ["--ro", p]
            for rw in (repo_dir, isolated_cargo_home, target_dir, tmp_dir, clean_home):
                ll_cmd += ["--rw", str(rw)]
            ll_cmd += ["--", "cargo", "check", "--offline"]

            res = subprocess.run(ll_cmd, cwd=str(repo_dir), env=env, capture_output=True, text=True)
            print(f"{name:44s} | rc={res.returncode}")
            for line in res.stderr.splitlines():
                if line.strip():
                    print("   ", line)


def main() -> int:
    if len(sys.argv) < 2:
        print("usage: probe_cargo_fd_and_ancestor_config.py <path-to-compiled-probe_landlock_unix>", file=sys.stderr)
        return 2
    run_part_a(sys.argv[1])
    run_part_b(sys.argv[1])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
