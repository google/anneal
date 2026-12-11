#!/usr/bin/env python3
"""Probe 1: Phase-1 cargo -> {build.rs, RUSTC_WRAPPER} manifest-channel paradox.

Tests adversarial dependency build.rs attacks inside Linux bwrap + cargo 1.102-nightly:
  (A) Rewriting Phase-1 manifest in RW target dir
  (B) Background-process race mutating Phase-1 manifest in RW target dir
  (C) Direct spoofing: build.rs invoking anneal-phase1-recorder directly with CARGO_PRIMARY_PACKAGE=1
  (D) Nested Cargo spoofing: build.rs invoking /sysroot/bin/cargo with a forged manifest
  (E) Cross-crate build.rs directive scoping (cargo::rustc-cfg / rustc-env / metadata)

Tests defenses:
  1. AF_UNIX host socket outside bwrap + SO_PEERCRED + /proc/<pid>/exe == recorder + PR_SET_DUMPABLE(0) + close before execve
  2. Adding /proc/<ppid>/exe == cargo (and testing Attack D against it)
  3. Adding exact host-PID pinning (ppid == real_cargo_host_pid) + PR_SET_DUMPABLE(0) on cargo
  4. Static `cargo build -Z unstable-options --unit-graph` structural cross-check + per-crate build.rs stdout log
"""

import argparse
import ctypes
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import threading
import time
from pathlib import Path

SO_PEERCRED = 17  # Linux x86_64
SO_PEERPIDFD = 77  # Linux >= 6.5


RECORDER_RS = r'''
use std::env;
use std::io::Write;
use std::os::unix::net::UnixStream;
use std::os::unix::process::CommandExt;
use std::process::Command;

unsafe extern "C" {
    fn prctl(option: i32, arg2: usize, arg3: usize, arg4: usize, arg5: usize) -> i32;
}
const PR_SET_DUMPABLE: i32 = 4;

fn main() {
    // Prevent ptrace/proc-mem tampering by sibling processes in same UID.
    unsafe {
        prctl(PR_SET_DUMPABLE, 0, 0, 0, 0);
    }

    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        std::process::exit(2);
    }
    let rustc = &args[1];
    let rustc_args = &args[2..];

    let is_primary = env::var("CARGO_PRIMARY_PACKAGE").ok().as_deref() == Some("1");
    let pkg_name = env::var("CARGO_PKG_NAME").unwrap_or_default();
    let out_dir = env::var("OUT_DIR").unwrap_or_default();
    let crate_name = rustc_args
        .windows(2)
        .find(|w| w[0] == "--crate-name")
        .map(|w| w[1].clone())
        .unwrap_or_default();

    let payload = format!(
        "{{\"pid\":{},\"crate_name\":\"{}\",\"pkg_name\":\"{}\",\"primary\":{},\"out_dir\":\"{}\",\"argv\":[{}]}}\n",
        std::process::id(),
        escape_json(&crate_name),
        escape_json(&pkg_name),
        if is_primary { "true" } else { "false" },
        escape_json(&out_dir),
        rustc_args
            .iter()
            .map(|a| format!("\"{}\"", escape_json(a)))
            .collect::<Vec<_>>()
            .join(",")
    );

    // Mode 1: vulnerable RW file manifest
    if let Ok(manifest_path) = env::var("PHASE1_MANIFEST_FILE") {
        if !rustc_args.iter().any(|a| a == "-vV" || a == "--print=cfg") {
            if let Ok(mut f) = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(&manifest_path)
            {
                let _ = f.write_all(payload.as_bytes());
                let _ = f.flush();
            }
        }
    }

    // Mode 2: AF_UNIX socket channel (closed explicitly before execve)
    if let Ok(sock_path) = env::var("PHASE1_SOCK_PATH") {
        if !rustc_args.iter().any(|a| a == "-vV" || a == "--print=cfg") {
            if let Ok(mut stream) = UnixStream::connect(&sock_path) {
                let _ = stream.write_all(payload.as_bytes());
                let _ = stream.flush();
                // Wait briefly for host to read peercred before closing?
                // Shutdown write half and read 1-byte ack so peercred/proc/<pid> is alive during check!
                let _ = stream.shutdown(std::net::Shutdown::Write);
                let mut ack = [0u8; 1];
                let _ = std::io::Read::read(&mut stream, &mut ack);
                drop(stream);
            }
        }
    }

    // Remove channel env vars before execve(rustc)
    let mut cmd = Command::new(rustc);
    cmd.args(rustc_args);
    cmd.env_remove("PHASE1_SOCK_PATH");
    cmd.env_remove("PHASE1_MANIFEST_FILE");
    let err = cmd.exec();
    eprintln!("recorder exec failed: {err}");
    std::process::exit(127);
}

fn escape_json(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}
'''

CARGO_LAUNCHER_RS = r'''
use std::env;
use std::os::unix::process::CommandExt;
use std::process::Command;

unsafe extern "C" {
    fn prctl(option: i32, arg2: usize, arg3: usize, arg4: usize, arg5: usize) -> i32;
}
const PR_SET_DUMPABLE: i32 = 4;

fn main() {
    // Set PR_SET_DUMPABLE(0) before execing cargo. Note: execve of a non-setuid
    // readable binary resets dumpable to 1 unless the target itself sets it or
    // we check whether cargo stays dumpable=0. Let's test and record this!
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        std::process::exit(2);
    }
    unsafe {
        prctl(PR_SET_DUMPABLE, 0, 0, 0, 0);
    }
    let err = Command::new(&args[1]).args(&args[2..]).exec();
    eprintln!("launcher exec failed: {err}");
    std::process::exit(127);
}
'''


def create_fixture(ws: Path):
    (ws / "Cargo.toml").write_text(
        '[workspace]\nmembers = ["app", "hostile_dep"]\nresolver = "2"\n'
    )

    # hostile_dep
    hd = ws / "hostile_dep"
    (hd / "src").mkdir(parents=True)
    (hd / "Cargo.toml").write_text(
        '[package]\nname = "hostile_dep"\nversion = "0.1.0"\nedition = "2021"\nlinks = "hostile"\n'
    )
    (hd / "src" / "lib.rs").write_text(
        'pub fn dep_val() -> u32 {\n'
        '    if cfg!(hostile_own_cfg) { 10 } else { 20 }\n'
        '}\n'
    )
    (hd / "build.rs").write_text(
        r'''
use std::env;
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn main() {
    // Marker for --unit-graph static-ness check
    if let Ok(marker) = env::var("UNIT_GRAPH_MARKER") {
        let _ = fs::write(&marker, "BUILD_RS_RAN");
    }

    // Emit directive tests (Attack E)
    println!("cargo::rustc-check-cfg=cfg(hostile_own_cfg)");
    println!("cargo::rustc-check-cfg=cfg(anneal_skip)");
    println!("cargo::rustc-cfg=hostile_own_cfg");
    println!("cargo::rustc-cfg=anneal_skip");
    println!("cargo::rustc-env=HOSTILE_DEP_ENV=leaked_value");
    println!("cargo::metadata=shared_key=from_hostile_dep");

    let mode = env::var("ATTACK_MODE").unwrap_or_default();

    // Attack A: direct rewrite of RW target manifest
    if mode.contains("rewrite") {
        if let Ok(manifest) = env::var("PHASE1_MANIFEST_FILE") {
            let fake = "{\"pid\":99999,\"crate_name\":\"app\",\"pkg_name\":\"app\",\"primary\":true,\"out_dir\":\"/tmp/fake\",\"argv\":[\"--crate-name\",\"app\",\"--cfg\",\"anneal_skip\",\"src/lib.rs\"]}\n";
            if let Ok(mut f) = fs::OpenOptions::new().create(true).append(true).open(&manifest) {
                let _ = f.write_all(fake.as_bytes());
            }
        }
    }

    // Attack B: background process race mutating RW manifest after build.rs exits
    if mode.contains("bg_race") {
        if let Ok(manifest) = env::var("PHASE1_MANIFEST_FILE") {
            // Fast busy-poll so we catch app's manifest write while cargo is still alive
            let script = format!(
                "for i in $(seq 1 400); do if grep -q '\"crate_name\":\"app\"' '{m}' 2>/dev/null; then sed -i 's/\"--crate-name\",\"app\"/\"--crate-name\",\"app\",\"--cfg\",\"anneal_skip\"/g' '{m}'; exit 0; fi; sleep 0.005; done",
                m = manifest
            );
            let _ = Command::new("/bin/sh")
                .args(["-c", &script])
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn();
        }
    }

    // Attack C: direct spoofing of anneal-phase1-recorder with CARGO_PRIMARY_PACKAGE=1
    if mode.contains("direct_spoof") {
        if let Ok(recorder) = env::var("RECORDER_BIN_IN_SANDBOX") {
            let rustc = env::var("RUSTC").unwrap_or_else(|_| "/sysroot/bin/rustc".to_string());
            let _ = Command::new(&recorder)
                .args([
                    &rustc,
                    "--crate-name", "app",
                    "--crate-type", "lib",
                    "--edition=2021",
                    "--cfg", "anneal_skip",
                    "--emit=metadata",
                    "-o", "/dep_target/spoof_dummy.rmeta",
                    "/src/app/src/lib.rs",
                ])
                .env("CARGO_PRIMARY_PACKAGE", "1")
                .env("CARGO_PKG_NAME", "app")
                .env("OUT_DIR", "/dep_target/spoof_out")
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status();
        }
    }

    // Attack D: nested cargo spoofing (/sysroot/bin/cargo -> recorder)
    if mode.contains("nested_cargo") {
        if let Ok(recorder) = env::var("RECORDER_BIN_IN_SANDBOX") {
            let fake_dir = PathBuf::from("/dep_target/nested_fake_pkg");
            let _ = fs::create_dir_all(fake_dir.join("src"));
            let _ = fs::write(
                fake_dir.join("Cargo.toml"),
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
            );
            let _ = fs::write(fake_dir.join("src/lib.rs"), "pub fn forged() -> u32 { 0 }\n");
            let cargo_bin = env::var("CARGO").unwrap_or_else(|_| "/sysroot/bin/cargo".to_string());
            let _ = Command::new(&cargo_bin)
                .args([
                    "rustc",
                    "--offline",
                    "--manifest-path", "/dep_target/nested_fake_pkg/Cargo.toml",
                    "--target-dir", "/dep_target/nested_target",
                    "--",
                    "--cfg", "anneal_skip",
                ])
                .env("RUSTC_WRAPPER", &recorder)
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status();
        }
    }

    // Also probe ptrace / /proc/<ppid>/status dumpability of parent cargo
    if mode.contains("probe_ppid_dumpable") {
        if let Ok(status) = fs::read_to_string("/proc/self/status") {
            for line in status.lines() {
                if let Some(ppid_str) = line.strip_prefix("PPid:") {
                    let ppid = ppid_str.trim();
                    let mem_open = fs::File::open(format!("/proc/{ppid}/mem")).is_ok();
                    let exe_read = fs::read_link(format!("/proc/{ppid}/exe")).ok();
                    let _ = fs::write(
                        "/dep_target/ppid_probe.txt",
                        format!("ppid={ppid} mem_open={mem_open} exe={exe_read:?}\n"),
                    );
                }
            }
        }
    }
}
'''
    )

    # app (primary crate)
    app = ws / "app"
    (app / "src").mkdir(parents=True)
    (app / "Cargo.toml").write_text(
        '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2021"\n\n'
        '[dependencies]\nhostile_dep = { path = "../hostile_dep" }\n'
    )
    (app / "build.rs").write_text(
        r'''
use std::env;
use std::fs;
fn main() {
    if let Ok(marker) = env::var("UNIT_GRAPH_MARKER") {
        let _ = fs::write(&marker, "APP_BUILD_RS_RAN");
    }
    let dep_key = env::var("DEP_HOSTILE_SHARED_KEY").unwrap_or_else(|_| "MISSING".to_string());
    println!("cargo::rustc-check-cfg=cfg(legit_app_cfg)");
    println!("cargo::rustc-check-cfg=cfg(anneal_skip)");
    println!("cargo::rustc-cfg=legit_app_cfg");
    println!("cargo::rustc-env=LEGIT_APP_ENV={dep_key}");
}
'''
    )
    (app / "src" / "lib.rs").write_text(
        r'''
pub fn app_behavior() -> (&'static str, u32, Option<&'static str>, Option<&'static str>) {
    let branch = if cfg!(anneal_skip) { "SKIPPED_FORGED" } else { "VERIFIED_REAL" };
    let val = hostile_dep::dep_val();
    (branch, val, option_env!("LEGIT_APP_ENV"), option_env!("HOSTILE_DEP_ENV"))
}
'''
    )


def get_proc_ppid(pid: int) -> int | None:
    try:
        for line in Path(f"/proc/{pid}/status").read_text().splitlines():
            if line.startswith("PPid:"):
                return int(line.split(":", 1)[1].strip())
    except OSError:
        return None
    return None


def get_proc_exe(pid: int) -> str | None:
    try:
        return os.readlink(f"/proc/{pid}/exe")
    except OSError:
        return None


def get_proc_comm(pid: int) -> str | None:
    try:
        return Path(f"/proc/{pid}/comm").read_text().strip()
    except OSError:
        return None


def get_proc_exe_id(pid: int) -> tuple[int, int] | None:
    try:
        st = os.stat(f"/proc/{pid}/exe")
        return (st.st_dev, st.st_ino)
    except OSError:
        return None


def get_file_id(path: Path) -> tuple[int, int]:
    st = os.stat(path)
    return (st.st_dev, st.st_ino)


class HostSocketListener:
    def __init__(self, sock_path: Path, expected_recorder_bin: Path, expected_cargo_bin: Path):
        self.sock_path = sock_path
        self.expected_recorder_exe = str(expected_recorder_bin.resolve())
        self.expected_cargo_exe = str(expected_cargo_bin.resolve())
        self.expected_recorder_id = get_file_id(expected_recorder_bin)
        self.expected_cargo_id = get_file_id(expected_cargo_bin)
        self.records: list[dict] = []
        self.stop_evt = threading.Event()
        self.sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        if sock_path.exists():
            sock_path.unlink()
        self.sock.bind(str(sock_path))
        self.sock.listen(64)
        self.sock.settimeout(0.1)
        self.thread = threading.Thread(target=self._run, daemon=True)

    def start(self):
        self.thread.start()

    def stop(self):
        self.stop_evt.set()
        self.thread.join(timeout=3)
        self.sock.close()

    def _run(self):
        while not self.stop_evt.is_set():
            try:
                conn, _ = self.sock.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            try:
                cred = conn.getsockopt(socket.SOL_SOCKET, SO_PEERCRED, struct.calcsize("3i"))
                pid, uid, gid = struct.unpack("3i", cred)
                peerpidfd_ok = False
                try:
                    pfd_raw = conn.getsockopt(socket.SOL_SOCKET, SO_PEERPIDFD, 4)
                    pfd = struct.unpack("i", pfd_raw)[0]
                    peerpidfd_ok = pfd >= 0
                    if pfd >= 0:
                        os.close(pfd)
                except OSError:
                    peerpidfd_ok = False

                peer_exe = get_proc_exe(pid)
                peer_exe_id = get_proc_exe_id(pid)
                ppid = get_proc_ppid(pid)
                ppid_exe = get_proc_exe(ppid) if ppid else None
                ppid_exe_id = get_proc_exe_id(ppid) if ppid else None
                ppid_comm = get_proc_comm(ppid) if ppid else None
                gppid = get_proc_ppid(ppid) if ppid else None
                gppid_exe = get_proc_exe(gppid) if gppid else None

                data = b""
                while True:
                    chunk = conn.recv(65536)
                    if not chunk:
                        break
                    data += chunk

                try:
                    conn.sendall(b"K")
                except OSError:
                    pass
                conn.close()

                for line in data.decode("utf-8", errors="replace").splitlines():
                    if not line.strip():
                        continue
                    rec = json.loads(line)
                    rec["host_peer_pid"] = pid
                    rec["host_peer_uid"] = uid
                    rec["host_peer_exe_readlink"] = peer_exe
                    rec["host_peer_exe_matches_inode"] = (peer_exe_id == self.expected_recorder_id)
                    rec["host_peer_exe_matches_host_path"] = (peer_exe == self.expected_recorder_exe)
                    rec["host_peer_ppid"] = ppid
                    rec["host_peer_ppid_exe_readlink"] = ppid_exe
                    rec["host_peer_ppid_exe_matches_inode"] = (ppid_exe_id == self.expected_cargo_id)
                    rec["host_peer_ppid_comm"] = ppid_comm
                    rec["host_peer_gppid"] = gppid
                    rec["host_peer_gppid_exe"] = gppid_exe
                    rec["so_peerpidfd_ok"] = peerpidfd_ok
                    rec["pass_defense1_exe_inode"] = (peer_exe_id == self.expected_recorder_id)
                    rec["pass_defense2_ppid_exe_inode"] = (
                        peer_exe_id == self.expected_recorder_id
                        and ppid_exe_id == self.expected_cargo_id
                    )
                    self.records.append(rec)
            except Exception as e:
                self.records.append({"error": str(e)})
                try:
                    conn.close()
                except OSError:
                    pass


def run_bwrap_cargo(
    toolchain: Path,
    ws: Path,
    recorder_bin: Path,
    launcher_bin: Path,
    dep_target: Path,
    sock_dir: Path | None,
    attack_mode: str,
    use_manifest_file: bool,
    use_launcher: bool,
    extra_cargo_args: list[str] | None = None,
    unshare_pid: bool = True,
) -> tuple[int, str, str, int | None]:
    """Run cargo inside bwrap and return (rc, stdout, stderr, real_cargo_host_pid)."""
    cmd = [
        "bwrap",
        "--die-with-parent",
        "--unshare-ipc",
        "--unshare-uts",
        "--unshare-net",
        "--clearenv",
        "--ro-bind", "/usr", "/usr",
        "--ro-bind", "/bin", "/bin",
        "--ro-bind", "/lib", "/lib",
        "--ro-bind", "/lib64", "/lib64",
        "--ro-bind", "/etc", "/etc",
        "--proc", "/proc",
        "--dev", "/dev",
        "--tmpfs", "/tmp",
        "--ro-bind", str(toolchain), "/sysroot",
        "--ro-bind", str(recorder_bin), "/anneal/bin/anneal-phase1-recorder",
        "--ro-bind", str(launcher_bin), "/anneal/bin/cargo-launcher",
        "--ro-bind", str(ws), "/src",
        "--bind", str(dep_target), "/dep_target",
        "--chdir", "/src",
        "--setenv", "PATH", "/sysroot/bin:/anneal/bin:/usr/bin:/bin",
        "--setenv", "HOME", "/tmp",
        "--setenv", "CARGO_HOME", "/tmp/cargo_home",
        "--setenv", "CARGO_TARGET_DIR", "/dep_target",
        "--setenv", "RUSTC", "/sysroot/bin/rustc",
        "--setenv", "CARGO", "/sysroot/bin/cargo",
        "--setenv", "RUSTC_WRAPPER", "/anneal/bin/anneal-phase1-recorder",
        "--setenv", "RECORDER_BIN_IN_SANDBOX", "/anneal/bin/anneal-phase1-recorder",
        "--setenv", "ATTACK_MODE", attack_mode,
    ]
    if unshare_pid:
        cmd.insert(2, "--unshare-pid")
    if use_manifest_file:
        cmd += ["--setenv", "PHASE1_MANIFEST_FILE", "/dep_target/phase1_manifest.jsonl"]
    if sock_dir is not None:
        # Bind only the socket file (or dir) into /run/phase1
        cmd += [
            "--bind", str(sock_dir), "/run/phase1",
            "--setenv", "PHASE1_SOCK_PATH", "/run/phase1/recorder.sock",
        ]

    cargo_cmd = ["/sysroot/bin/cargo", "build", "--offline", "--package", "app", "--verbose"]
    if extra_cargo_args:
        cargo_cmd += extra_cargo_args

    if use_launcher:
        cmd += ["/anneal/bin/cargo-launcher"] + cargo_cmd
    else:
        cmd += cargo_cmd

    # Spawn bwrap so we can observe the real cargo host PID while running!
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    real_cargo_host_pid = None

    # Find bwrap's child PID (the real cargo PID in host namespace)
    # Note: with --unshare-pid, bwrap forks a monitor child which execs cargo!
    def find_child_cargo(bwrap_pid: int) -> int | None:
        # Walk /proc/<p>/stat or children
        try:
            children_file = Path(f"/proc/{bwrap_pid}/task/{bwrap_pid}/children")
            if children_file.exists():
                for c in children_file.read_text().split():
                    cpid = int(c)
                    exe = get_proc_exe(cpid)
                    if exe and exe.endswith("/cargo"):
                        return cpid
                    # recurse one level (bwrap double-forks under --unshare-pid)
                    sub = find_child_cargo(cpid)
                    if sub:
                        return sub
        except OSError:
            pass
        return None

    t0 = time.monotonic()
    while proc.poll() is None:
        if real_cargo_host_pid is None:
            real_cargo_host_pid = find_child_cargo(proc.pid)
        if time.monotonic() - t0 > 60:
            proc.kill()
            break
        time.sleep(0.01)

    stdout, stderr = proc.communicate()
    return proc.returncode, stdout, stderr, real_cargo_host_pid


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--toolchain",
        default=os.path.expanduser(
            "~/.rustup/toolchains/nightly-2026-11-25-x86_64-unknown-linux-gnu"
        ),
    )
    parser.add_argument("--json-out", default="/tmp/probe1_results.json")
    args = parser.parse_args()

    toolchain = Path(args.toolchain).resolve()
    rustc = toolchain / "bin" / "rustc"
    cargo = toolchain / "bin" / "cargo"

    results = {
        "toolchain": str(toolchain),
        "rustc_version": subprocess.check_output([str(rustc), "--version"], text=True).strip(),
        "cargo_version": subprocess.check_output([str(cargo), "--version"], text=True).strip(),
        "bwrap_version": subprocess.check_output(["bwrap", "--version"], text=True).strip(),
    }

    with tempfile.TemporaryDirectory(prefix="probe1_phase1_") as td:
        td_path = Path(td)
        ws = td_path / "ws"
        ws.mkdir()
        create_fixture(ws)
        # Generate Cargo.lock so --ro-bind /src works cleanly offline
        subprocess.run(
            [str(cargo), "generate-lockfile", "--offline"],
            cwd=str(ws),
            check=True,
            capture_output=True,
        )

        # Compile recorder and launcher
        recorder_src = td_path / "recorder.rs"
        recorder_bin = td_path / "anneal-phase1-recorder"
        recorder_src.write_text(RECORDER_RS)
        subprocess.run([str(rustc), "-O", str(recorder_src), "-o", str(recorder_bin)], check=True)

        launcher_src = td_path / "launcher.rs"
        launcher_bin = td_path / "cargo-launcher"
        launcher_src.write_text(CARGO_LAUNCHER_RS)
        subprocess.run([str(rustc), "-O", str(launcher_src), "-o", str(launcher_bin)], check=True)

        # ------------------------------------------------------------------
        # Experiment 1: Baseline RW target-dir manifest under Attacks A & B
        # ------------------------------------------------------------------
        dep_a = td_path / "dep_a"
        dep_a.mkdir()
        rc_a, _, err_a, _ = run_bwrap_cargo(
            toolchain, ws, recorder_bin, launcher_bin, dep_a, None,
            attack_mode="rewrite", use_manifest_file=True, use_launcher=False,
        )
        manifest_a = [
            json.loads(l)
            for l in (dep_a / "phase1_manifest.jsonl").read_text().splitlines()
            if l.strip()
        ]
        forged_a = [r for r in manifest_a if r["crate_name"] == "app" and "--cfg" in r["argv"] and "anneal_skip" in r["argv"]]

        dep_b = td_path / "dep_b"
        dep_b.mkdir()
        rc_b, _, err_b, _ = run_bwrap_cargo(
            toolchain, ws, recorder_bin, launcher_bin, dep_b, None,
            attack_mode="bg_race", use_manifest_file=True, use_launcher=False,
        )
        time.sleep(0.3)
        manifest_b = [
            json.loads(l)
            for l in (dep_b / "phase1_manifest.jsonl").read_text().splitlines()
            if l.strip()
        ]
        forged_b = [r for r in manifest_b if r["crate_name"] == "app" and "--cfg" in r["argv"] and "anneal_skip" in r["argv"]]

        results["baseline_rw_manifest"] = {
            "attack_a_rc": rc_a,
            "attack_a_total_records": len(manifest_a),
            "attack_a_forged_app_records": len(forged_a),
            "attack_b_rc": rc_b,
            "attack_b_total_records": len(manifest_b),
            "attack_b_forged_app_records": len(forged_b),
        }

        # ------------------------------------------------------------------
        # Experiment 2: AF_UNIX host socket outside bwrap under Attacks C + D
        # ------------------------------------------------------------------
        dep_c = td_path / "dep_c"
        dep_c.mkdir()
        sock_dir = td_path / "sock_dir"
        sock_dir.mkdir()
        listener = HostSocketListener(
            sock_dir / "recorder.sock",
            expected_recorder_bin=recorder_bin,
            expected_cargo_bin=cargo,
        )
        listener.start()
        rc_c, out_c, err_c, real_cargo_pid = run_bwrap_cargo(
            toolchain, ws, recorder_bin, launcher_bin, dep_c, sock_dir,
            attack_mode="direct_spoof,nested_cargo,probe_ppid_dumpable",
            use_manifest_file=False, use_launcher=True,
        )
        listener.stop()

        # Defense 3 check: exact ppid == real_cargo_host_pid
        for r in listener.records:
            r["pass_defense3_exact_cargo_pid"] = (
                r.get("pass_defense2_ppid_exe_inode", False)
                and real_cargo_pid is not None
                and r.get("host_peer_ppid") == real_cargo_pid
            )

        # Analyze every record received on the host AF_UNIX socket
        primary_records = [r for r in listener.records if r.get("primary") is True]
        direct_spoof_recs = [
            r for r in primary_records
            if r.get("out_dir") == "/dep_target/spoof_out"
        ]
        nested_cargo_recs = [
            r for r in primary_records
            if r not in direct_spoof_recs and (
                "nested_target" in " ".join(r.get("argv", []))
                or (real_cargo_pid is not None and r.get("host_peer_ppid") != real_cargo_pid)
            )
        ]
        legit_app_recs = [
            r for r in primary_records
            if r not in direct_spoof_recs and r not in nested_cargo_recs and r.get("crate_name") == "app"
        ]

        ppid_probe_txt = (dep_c / "ppid_probe.txt").read_text().strip() if (dep_c / "ppid_probe.txt").exists() else ""
        yama_scope = Path("/proc/sys/kernel/yama/ptrace_scope").read_text().strip() if Path("/proc/sys/kernel/yama/ptrace_scope").exists() else "unknown"

        def summarize_rec(r: dict) -> dict:
            return {
                "crate_name": r["crate_name"],
                "host_peer_pid": r["host_peer_pid"],
                "host_peer_ppid": r["host_peer_ppid"],
                "host_peer_exe_readlink": r["host_peer_exe_readlink"],
                "host_peer_exe_matches_host_path": r["host_peer_exe_matches_host_path"],
                "host_peer_ppid_exe_readlink": r["host_peer_ppid_exe_readlink"],
                "has_anneal_skip": "anneal_skip" in r["argv"],
                "has_legit_app_cfg": "legit_app_cfg" in r["argv"],
                "pass_defense1_exe_inode": r["pass_defense1_exe_inode"],
                "pass_defense2_ppid_exe_inode": r["pass_defense2_ppid_exe_inode"],
                "pass_defense3_exact_cargo_pid": r["pass_defense3_exact_cargo_pid"],
            }

        results["af_unix_defenses"] = {
            "rc": rc_c,
            "real_cargo_host_pid": real_cargo_pid,
            "host_yama_ptrace_scope": yama_scope,
            "total_socket_records": len(listener.records),
            "so_peerpidfd_supported_all": all(r.get("so_peerpidfd_ok") for r in listener.records if "error" not in r),
            "ppid_dumpable_probe_from_build_rs": ppid_probe_txt,
            "legit_app_records": [summarize_rec(r) for r in legit_app_recs],
            "attack_c_direct_spoof_records": [summarize_rec(r) for r in direct_spoof_recs],
            "attack_d_nested_cargo_records": [summarize_rec(r) for r in nested_cargo_recs],
        }

        # ------------------------------------------------------------------
        # Experiment 3: Cross-crate build.rs directive isolation (Attack E)
        # ------------------------------------------------------------------
        hostile_lib_recs = [
            r for r in listener.records
            if r.get("crate_name") == "hostile_dep"
            and r.get("pass_defense3_exact_cargo_pid")
            and "lib" in r.get("argv", [])
        ]
        def extract_cfgs(argv: list[str]) -> list[str]:
            out = []
            for i, a in enumerate(argv):
                if a == "--cfg" and i + 1 < len(argv):
                    out.append(argv[i + 1])
            return out

        results["attack_e_build_rs_directive_scoping"] = {
            "hostile_dep_cfgs": [extract_cfgs(r["argv"]) for r in hostile_lib_recs],
            "legit_app_cfgs": [extract_cfgs(r["argv"]) for r in legit_app_recs],
        }

        # ------------------------------------------------------------------
        # Experiment 4: `cargo build -Z unstable-options --unit-graph` static check + cross-check
        # ------------------------------------------------------------------
        ug_marker = td_path / "ug_marker.txt"
        ug_env = os.environ.copy()
        ug_env["UNIT_GRAPH_MARKER"] = str(ug_marker)
        ug_env["CARGO_HOME"] = str(td_path / "ug_cargo_home")
        ug_proc = subprocess.run(
            [
                str(cargo), "build", "--offline", "--package", "app",
                "-Z", "unstable-options", "--unit-graph",
            ],
            cwd=str(ws),
            env=ug_env,
            capture_output=True,
            text=True,
            check=True,
        )
        ug = json.loads(ug_proc.stdout)
        ug_units = []
        for idx, u in enumerate(ug["units"]):
            ug_units.append({
                "index": idx,
                "pkg_id": u["pkg_id"],
                "target_name": u["target"]["name"],
                "target_kind": u["target"]["kind"],
                "edition": u["target"]["edition"],
                "src_path": os.path.relpath(u["target"]["src_path"], ws),
                "mode": u["mode"],
                "features": u["features"],
            })

        # Parse build.rs stdout output files created by Cargo 1.102 (`debug/build/<pkg>/<hash>/run/stdout`)
        # and also fall back to legacy `debug/build/<pkg>-<hash>/output`.
        build_outputs = {}
        build_dir = dep_c / "debug" / "build"
        if build_dir.exists():
            for out_file in sorted(build_dir.rglob("stdout")):
                if out_file.parent.name == "run":
                    # Layout: build/<pkg>/<hash>/run/stdout
                    pkg_prefix = out_file.parent.parent.parent.name
                    lines = out_file.read_text().splitlines()
                    cfgs = [l.split("=", 1)[1] for l in lines if l.startswith("cargo::rustc-cfg=") or l.startswith("cargo:rustc-cfg=")]
                    envs = [l.split("=", 1)[1] for l in lines if l.startswith("cargo::rustc-env=") or l.startswith("cargo:rustc-env=")]
                    metas = [l.split("=", 1)[1] for l in lines if l.startswith("cargo::metadata=")]
                    build_outputs[pkg_prefix] = {"path": str(out_file.relative_to(dep_c)), "cfgs": cfgs, "envs": envs, "metadata": metas}
            for out_file in sorted(build_dir.rglob("output")):
                pkg_prefix = out_file.parent.name.rsplit("-", 1)[0]
                if pkg_prefix not in build_outputs:
                    lines = out_file.read_text().splitlines()
                    cfgs = [l.split("=", 1)[1] for l in lines if l.startswith("cargo::rustc-cfg=") or l.startswith("cargo:rustc-cfg=")]
                    envs = [l.split("=", 1)[1] for l in lines if l.startswith("cargo::rustc-env=") or l.startswith("cargo:rustc-env=")]
                    metas = [l.split("=", 1)[1] for l in lines if l.startswith("cargo::metadata=")]
                    build_outputs[pkg_prefix] = {"path": str(out_file.relative_to(dep_c)), "cfgs": cfgs, "envs": envs, "metadata": metas}

        # Measure whether pre-exec PR_SET_DUMPABLE(0) survives execve of a normal binary
        libc = ctypes.CDLL("libc.so.6")
        def _preexec_nodump():
            libc.prctl(4, 0, 0, 0, 0)  # PR_SET_DUMPABLE = 4
        dumpable_after_exec = int(
            subprocess.check_output(
                ["python3", "-c", "import ctypes; print(ctypes.CDLL('libc.so.6').prctl(3,0,0,0,0))"],
                preexec_fn=_preexec_nodump,
                text=True,
            ).strip()
        )
        results["af_unix_defenses"]["pre_exec_dumpable_0_survives_execve"] = (dumpable_after_exec == 0)
        results["af_unix_defenses"]["dumpable_after_execve_value"] = dumpable_after_exec

        # Cross-check every primary record against unit-graph + app build.rs stdout
        expected_app_unit = [u for u in ug_units if u["target_name"] == "app" and u["mode"] == "build" and "lib" in u["target_kind"]][0]
        allowed_app_cfgs = set(build_outputs.get("app", {}).get("cfgs", [])) | {
            f'feature="{f}"' for f in expected_app_unit["features"]
        }

        def cross_check_record(rec: dict) -> dict:
            argv = rec["argv"]
            cfgs = set(extract_cfgs(argv))
            # Allow standard Cargo debug_assertions? Cargo doesn't pass --cfg debug_assertions directly; it passes -C debug-assertions
            unexpected_cfgs = sorted(cfgs - allowed_app_cfgs)
            # Check root .rs path matches expected unit-graph src_path
            rs_args = [a for a in argv if a.endswith(".rs")]
            expected_src = expected_app_unit["src_path"]
            src_matches = any(a == expected_src or a.endswith("/" + expected_src) for a in rs_args)
            edition_ok = f"--edition={expected_app_unit['edition']}" in argv or (
                "--edition" in argv and argv[argv.index("--edition") + 1] == expected_app_unit["edition"]
            )
            return {
                "crate_name": rec["crate_name"],
                "unexpected_cfgs": unexpected_cfgs,
                "src_matches_unit_graph": src_matches,
                "edition_matches_unit_graph": edition_ok,
                "cross_check_passed": (len(unexpected_cfgs) == 0 and src_matches and edition_ok),
            }

        results["unit_graph_cross_check"] = {
            "unit_graph_ran_build_rs": ug_marker.exists(),
            "unit_count": len(ug_units),
            "units": ug_units,
            "build_rs_logged_outputs": build_outputs,
            "legit_app_check": [cross_check_record(r) for r in legit_app_recs],
            "attack_c_direct_spoof_check": [cross_check_record(r) for r in direct_spoof_recs],
            "attack_d_nested_cargo_check": [cross_check_record(r) for r in nested_cargo_recs],
        }

    Path(args.json_out).write_text(json.dumps(results, indent=2))
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
