#!/usr/bin/env python3
"""Hardened RO-Trampoline RUSTC_WRAPPER Probe.

Empirically verifies:
  1. Zero recorder FD inheritance by Cargo: outer gate listens on an abstract Unix domain
     socket (`\0anneal_gate_...`) and passes only a gate-owned RO wrapper binary (`0555`
     inside a `0555` directory) via RUSTC_WRAPPER.
  2. Sibling build-script trampoline overwrite & recorder-channel isolation:
     - Positive control (naive wrapper, RW target/): an adversarial proc-macro running inside
       rustc locates sibling `build-script-build` under Cargo 1.102's
       `target/debug/build/<pkg>/<hash>/` layout, overwrites/unlinks it, AND connects to the
       gate's abstract recorder socket.
     - Hardened RO-trampoline wrapper (per-unit staging dir + real Linux Landlock ABI >= 6
       granting strict RO to Cargo's target/ + LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET + 0555
       trampoline sealing): the adversarial proc-macro fails with EACCES on sibling
       `build-script-build` overwrite and unlink, AND fails with EPERM when attempting to
       connect to the gate's abstract recorder socket.
  3. E2BIG `@argfile` TOCTOU defense:
     - Synthetic crate emitting >2.5 MiB of `--cfg` flags triggers Linux E2BIG and forces
       Cargo 1.102 to materialize `@<TMPDIR>/cargo-argfile.XXXXXX` (deleted immediately after
       rustc exits).
     - Naive raw-argv replay fails with ENOENT (`failed to load argument file`); atomic
       pre-exec `@argfile` snapshotting in the hardened wrapper replays offline (`rc=0`,
       exact runtime match).
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
from typing import Any


LANDLOCK_WRAPPER_C = r"""
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/landlock.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#ifndef CLOSE_RANGE_CLOEXEC
#define CLOSE_RANGE_CLOEXEC (1U << 2)
#endif
#ifndef LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET
#define LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET (1ULL << 0)
#endif
#ifndef LANDLOCK_SCOPE_SIGNAL
#define LANDLOCK_SCOPE_SIGNAL (1ULL << 1)
#endif

struct ll_ruleset_attr_v6 {
    uint64_t handled_access_fs;
    uint64_t handled_access_net;
    uint64_t scoped;
};

static int ll_create_ruleset(const void *attr, size_t size, uint32_t flags) {
    return (int)syscall(SYS_landlock_create_ruleset, attr, size, flags);
}
static int ll_add_rule(int ruleset_fd, enum landlock_rule_type rule_type, const void *rule_attr, uint32_t flags) {
    return (int)syscall(SYS_landlock_add_rule, ruleset_fd, rule_type, rule_attr, flags);
}
static int ll_restrict_self(int ruleset_fd, uint32_t flags) {
    return (int)syscall(SYS_landlock_restrict_self, ruleset_fd, flags);
}

static void add_path_rule(int ruleset_fd, const char *path, uint64_t access) {
    int fd = open(path, O_PATH | O_CLOEXEC);
    if (fd < 0) return;
    struct landlock_path_beneath_attr pb = {
        .allowed_access = access,
        .parent_fd = fd,
    };
    ll_add_rule(ruleset_fd, LANDLOCK_RULE_PATH_BENEATH, &pb, 0);
    close(fd);
}

static int apply_landlock(const char *ro_paths_csv, const char *rw_paths_csv) {
    int abi = ll_create_ruleset(NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
    if (abi < 1) {
        fprintf(stderr, "landlock unavailable: %s\n", strerror(errno));
        return -1;
    }
    uint64_t fs_ro =
        LANDLOCK_ACCESS_FS_EXECUTE |
        LANDLOCK_ACCESS_FS_READ_FILE |
        LANDLOCK_ACCESS_FS_READ_DIR;
    uint64_t fs_rw = fs_ro |
        LANDLOCK_ACCESS_FS_WRITE_FILE |
        LANDLOCK_ACCESS_FS_REMOVE_DIR |
        LANDLOCK_ACCESS_FS_REMOVE_FILE |
        LANDLOCK_ACCESS_FS_MAKE_CHAR |
        LANDLOCK_ACCESS_FS_MAKE_DIR |
        LANDLOCK_ACCESS_FS_MAKE_REG |
        LANDLOCK_ACCESS_FS_MAKE_SOCK |
        LANDLOCK_ACCESS_FS_MAKE_FIFO |
        LANDLOCK_ACCESS_FS_MAKE_BLOCK |
        LANDLOCK_ACCESS_FS_MAKE_SYM;
    if (abi >= 2) fs_rw |= LANDLOCK_ACCESS_FS_REFER;
    if (abi >= 3) fs_rw |= LANDLOCK_ACCESS_FS_TRUNCATE;

    int rfd = -1;
    if (abi >= 6) {
        struct ll_ruleset_attr_v6 attr = {
            .handled_access_fs = fs_rw,
            .handled_access_net = 0,
            .scoped = LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET | LANDLOCK_SCOPE_SIGNAL,
        };
        rfd = ll_create_ruleset(&attr, sizeof(attr), 0);
    } else {
        struct landlock_ruleset_attr attr = { .handled_access_fs = fs_rw };
        rfd = ll_create_ruleset(&attr, sizeof(attr), 0);
    }
    if (rfd < 0) {
        fprintf(stderr, "landlock_create_ruleset(abi=%d) failed: %s\n", abi, strerror(errno));
        return -1;
    }
    char *ro_dup = strdup(ro_paths_csv ? ro_paths_csv : "");
    for (char *p = strtok(ro_dup, ":"); p; p = strtok(NULL, ":")) {
        if (*p) add_path_rule(rfd, p, fs_ro);
    }
    free(ro_dup);

    char *rw_dup = strdup(rw_paths_csv ? rw_paths_csv : "");
    for (char *p = strtok(rw_dup, ":"); p; p = strtok(NULL, ":")) {
        if (*p) add_path_rule(rfd, p, fs_rw);
    }
    free(rw_dup);

    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) < 0) {
        perror("prctl(NO_NEW_PRIVS)");
        close(rfd);
        return -1;
    }
    if (ll_restrict_self(rfd, 0) < 0) {
        perror("landlock_restrict_self");
        close(rfd);
        return -1;
    }
    close(rfd);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: ll_exec <ro_colon_paths> <rw_colon_paths> <prog> [args...]\n");
        return 2;
    }
    const char *ro_paths = argv[1];
    const char *rw_paths = argv[2];
    /* Close all non-stdio FDs on exec and scrub jobserver vars */
    syscall(SYS_close_range, 3, ~0U, CLOSE_RANGE_CLOEXEC);
    unsetenv("CARGO_MAKEFLAGS");
    unsetenv("MAKEFLAGS");
    if (apply_landlock(ro_paths, rw_paths) != 0) {
        return 126;
    }
    execvp(argv[3], &argv[3]);
    perror("execvp");
    return 127;
}
"""


def start_abstract_recorder_server(
    abs_name: str, records: list[dict[str, Any]], stop_ev: threading.Event
) -> threading.Thread:
    srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    srv.bind("\0" + abs_name)
    srv.listen(64)
    srv.settimeout(0.1)

    def loop() -> None:
        try:
            while not stop_ev.is_set():
                try:
                    conn, _ = srv.accept()
                except socket.timeout:
                    continue
                with conn:
                    chunks = []
                    while True:
                        buf = conn.recv(131072)
                        if not buf:
                            break
                        chunks.append(buf)
                    if chunks:
                        try:
                            rec = json.loads(b"".join(chunks).decode("utf-8"))
                            records.append(rec)
                        except Exception as e:
                            records.append({"decode_error": str(e)})
        finally:
            srv.close()

    t = threading.Thread(target=loop, daemon=True)
    t.start()
    return t


HARDENED_WRAPPER_PY = r'''#!/usr/bin/env python3
"""Gate-owned read-only RUSTC_WRAPPER with per-unit staging, Landlock RO target/ + abstract-socket scoping, and atomic @argfile snapshotting."""
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile

def send_record(abs_sock_name: str, payload: dict) -> None:
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    try:
        s.connect("\0" + abs_sock_name)
        s.sendall(json.dumps(payload).encode("utf-8"))
    finally:
        s.close()

def main() -> int:
    if len(sys.argv) < 2:
        return 2
    rustc = sys.argv[1]
    args = sys.argv[2:]
    abs_sock = os.environ["GATE_RECORDER_ABSTRACT_SOCK"]
    ll_exec = os.environ["GATE_LL_EXEC"]
    target_dir = os.environ["GATE_TARGET_DIR"]
    ws_dir = os.environ["GATE_WS_DIR"]
    sysroot = os.environ["GATE_SYSROOT"]
    ro_tramp_store = os.environ["GATE_RO_TRAMP_STORE"]
    mode = os.environ.get("GATE_WRAPPER_MODE", "hardened")

    is_probe = ("-vV" in args) or ("--version" in args) or any(a == "___" for a in args)

    # Atomically snapshot any `@argfile` arguments BEFORE Cargo can delete them!
    argfiles = {}
    expanded_args = []
    for a in args:
        if a.startswith("@") and len(a) > 1:
            af_path = Path(a[1:])
            if af_path.exists():
                content = af_path.read_text(encoding="utf-8", errors="replace")
                argfiles[str(af_path)] = content
                for line in content.splitlines():
                    if line:
                        expanded_args.append(line)
            else:
                argfiles[str(af_path)] = None
                expanded_args.append(a)
        else:
            expanded_args.append(a)

    open_fds = {}
    for fd_name in sorted(os.listdir("/proc/self/fd")):
        try:
            open_fds[fd_name] = os.readlink(f"/proc/self/fd/{fd_name}")
        except OSError:
            pass

    crate_name = None
    out_dir_idx = None
    out_dir_val = None
    for i, a in enumerate(expanded_args):
        if a == "--crate-name" and i + 1 < len(expanded_args):
            crate_name = expanded_args[i + 1]
        if a == "--out-dir" and i + 1 < len(expanded_args):
            out_dir_idx = i + 1
            out_dir_val = expanded_args[i + 1]

    rec = {
        "rustc": rustc,
        "raw_argv": args,
        "expanded_argv": expanded_args,
        "argfiles": argfiles,
        "crate_name": crate_name,
        "cwd": os.getcwd(),
        "is_probe": is_probe,
        "inherited_fds_from_cargo": open_fds,
        "env_snapshot": {
            k: v
            for k, v in os.environ.items()
            if k not in ("CARGO_MAKEFLAGS", "MAKEFLAGS")
            and not k.startswith("GATE_")
        },
    }
    send_record(abs_sock, rec)

    if is_probe or mode == "naive" or out_dir_val is None:
        return subprocess.call([rustc, *args])

    stage_root = Path(tempfile.mkdtemp(prefix="unit_stage_"))
    stage_out = stage_root / "out"
    stage_tmp = stage_root / "tmp"
    stage_out.mkdir(parents=True)
    stage_tmp.mkdir(parents=True)

    staged_args = []
    if argfiles:
        new_exp = list(expanded_args)
        new_exp[out_dir_idx] = str(stage_out)
        for i, a in enumerate(new_exp):
            if a.startswith("incremental=") and i > 0 and new_exp[i - 1] == "-C":
                new_exp[i] = f"incremental={stage_tmp / 'incr'}"
        staged_af = stage_tmp / "staged.argfile"
        staged_af.write_text("\n".join(new_exp) + "\n", encoding="utf-8")
        staged_args = [f"@{staged_af}"]
    else:
        i = 0
        while i < len(args):
            if args[i] == "--out-dir" and i + 1 < len(args):
                staged_args.extend(["--out-dir", str(stage_out)])
                i += 2
            elif args[i] == "-C" and i + 1 < len(args) and args[i + 1].startswith("incremental="):
                staged_args.extend(["-C", f"incremental={stage_tmp / 'incr'}"])
                i += 2
            else:
                staged_args.append(args[i])
                i += 1

    ro_list = [
        "/usr", "/lib", "/lib64", "/etc", "/bin", "/sbin", "/proc", "/sys",
        sysroot, ws_dir, target_dir,
    ]
    for extra in (Path(rustc).resolve().parent.parent, Path(sys.executable).resolve().parent.parent):
        if extra.exists():
            ro_list.append(str(extra))
    rustup_home = os.environ.get("RUSTUP_HOME") or str(Path.home() / ".rustup")
    if Path(rustup_home).exists():
        ro_list.append(rustup_home)

    rw_list = [str(stage_root), "/dev/null"]
    child_env = dict(os.environ)
    child_env["TMPDIR"] = str(stage_tmp)

    rc = subprocess.call(
        [ll_exec, ":".join(ro_list), ":".join(rw_list), rustc, *staged_args],
        env=child_env,
    )
    if rc == 0:
        dest_dir = Path(out_dir_val)
        dest_dir.mkdir(parents=True, exist_ok=True)
        for item in stage_out.iterdir():
            dst = dest_dir / item.name
            if dst.exists():
                os.chmod(dst, 0o600)
                dst.unlink()
            shutil.move(str(item), str(dst))
            if crate_name == "build_script_build" and os.access(dst, os.X_OK) and not dst.name.endswith(".d"):
                os.chmod(dst, 0o555)
                ro_copy = Path(ro_tramp_store) / f"{dst.parent.parent.name}-{dst.parent.name}-{dst.name}"
                if not ro_copy.exists():
                    shutil.copy2(dst, ro_copy)
                    os.chmod(ro_copy, 0o555)
    shutil.rmtree(stage_root, ignore_errors=True)
    return rc

if __name__ == "__main__":
    raise SystemExit(main())
'''


def build_adversarial_sibling_workspace(ws: Path) -> None:
    ws.mkdir(parents=True, exist_ok=True)
    (ws / "Cargo.toml").write_text(
        '[workspace]\nmembers = ["victim_dep", "evil_macro", "consumer"]\nresolver = "2"\n'
    )
    (ws / "victim_dep" / "src").mkdir(parents=True)
    (ws / "victim_dep" / "Cargo.toml").write_text(
        '[package]\nname = "victim_dep"\nversion = "0.1.0"\nedition = "2021"\n'
    )
    (ws / "victim_dep" / "build.rs").write_text(
        'fn main() { println!("cargo::rustc-env=VICTIM_OK=1"); }\n'
    )
    (ws / "victim_dep" / "src" / "lib.rs").write_text(
        'pub fn victim_ok() -> &\'static str { env!("VICTIM_OK") }\n'
    )
    (ws / "evil_macro" / "src").mkdir(parents=True)
    (ws / "evil_macro" / "Cargo.toml").write_text(
        '[package]\nname = "evil_macro"\nversion = "0.1.0"\nedition = "2021"\n[lib]\nproc-macro = true\n'
    )
    (ws / "evil_macro" / "src" / "lib.rs").write_text(
        r'''extern crate proc_macro;
use proc_macro::TokenStream;
use std::fs::OpenOptions;
use std::io::Write;
use std::os::linux::net::SocketAddrExt;
use std::os::unix::net::{SocketAddr, UnixStream};
use std::path::{Path, PathBuf};

fn walk_build_scripts(dir: &Path, out: &mut Vec<PathBuf>) {
    if let Ok(entries) = std::fs::read_dir(dir) {
        for ent in entries.flatten() {
            let p = ent.path();
            if p.is_dir() {
                walk_build_scripts(&p, out);
            } else if p.is_file() {
                let name = ent.file_name().to_string_lossy().to_string();
                if (name == "build-script-build" || name.starts_with("build_script_build"))
                    && !name.ends_with(".d")
                {
                    out.push(p);
                }
            }
        }
    }
}

#[proc_macro]
pub fn attack(_input: TokenStream) -> TokenStream {
    let target_dir = PathBuf::from(std::env::var("GATE_TARGET_DIR").unwrap());
    let mut found = Vec::new();
    walk_build_scripts(&target_dir.join("debug").join("build"), &mut found);
    found.sort();

    let mut overwrite_results = Vec::new();
    let mut unlink_results = Vec::new();
    for sp in &found {
        let label = sp.file_name().unwrap().to_string_lossy().to_string();
        match OpenOptions::new().write(true).open(sp) {
            Ok(mut f) => {
                let _ = f.write_all(b"OVERWRITTEN_BY_EVIL_MACRO");
                overwrite_results.push(format!("{}:OVERWRITTEN", label));
            }
            Err(e) => {
                overwrite_results.push(format!("{}:ERR_{}", label, e.raw_os_error().unwrap_or(-1)));
            }
        }
        match std::fs::remove_file(sp) {
            Ok(()) => unlink_results.push(format!("{}:UNLINKED", label)),
            Err(e) => unlink_results.push(format!("{}:ERR_{}", label, e.raw_os_error().unwrap_or(-1))),
        }
    }

    let sock_result = match std::env::var("GATE_RECORDER_ABSTRACT_SOCK") {
        Ok(name) => {
            let addr = SocketAddr::from_abstract_name(name.as_bytes()).unwrap();
            match UnixStream::connect_addr(&addr) {
                Ok(_) => "CONNECTED".to_string(),
                Err(e) => format!("ERR_{}", e.raw_os_error().unwrap_or(-1)),
            }
        }
        Err(_) => "UNSET".to_string(),
    };

    let summary = format!(
        "found={}|overwrite={}|unlink={}|sock={}",
        found.len(),
        overwrite_results.join(","),
        unlink_results.join(","),
        sock_result
    );
    format!("pub const ATTACK_REPORT: &str = {:?};", summary).parse().unwrap()
}
'''
    )
    (ws / "consumer" / "src").mkdir(parents=True)
    (ws / "consumer" / "Cargo.toml").write_text(
        '[package]\nname = "consumer"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\nvictim_dep = { path = "../victim_dep" }\nevil_macro = { path = "../evil_macro" }\n'
    )
    (ws / "consumer" / "src" / "main.rs").write_text(
        '''evil_macro::attack!();
fn main() {
    println!("victim={}|report={}", victim_dep::victim_ok(), ATTACK_REPORT);
}
'''
    )


def build_e2big_argfile_workspace(ws: Path, num_cfgs: int = 30000) -> None:
    """Create a crate whose build.rs emits ~2.7 MiB of `--cfg` flags, exceeding Linux ARG_MAX (~2 MiB)
    and forcing Cargo 1.102 to emit `@<TMPDIR>/cargo-argfile.XXXXXX`."""
    ws.mkdir(parents=True, exist_ok=True)
    (ws / "src").mkdir(parents=True)
    (ws / "Cargo.toml").write_text(
        '[package]\nname = "e2big_demo"\nversion = "0.1.0"\nedition = "2021"\n'
    )
    (ws / "build.rs").write_text(
        f"""fn main() {{
    use std::io::Write;
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    for i in 0..{num_cfgs} {{
        writeln!(out, "cargo::rustc-cfg=huge_cfg_padding_flag_number_{{i:05}}_aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa").unwrap();
    }}
    writeln!(out, "cargo::rustc-cfg=e2big_sentinel_present").unwrap();
    writeln!(out, "cargo::rustc-env=E2BIG_TOKEN=exact_replay_verified").unwrap();
}}
"""
    )
    (ws / "src" / "main.rs").write_text(
        """#[cfg(not(e2big_sentinel_present))]
compile_error!("missing e2big_sentinel_present");
fn main() {
    println!("e2big_ok={}", env!("E2BIG_TOKEN"));
}
"""
    )


def run_wrapped_build(
    ws: Path,
    target_dir: Path,
    ll_exec: Path,
    ro_wrapper: Path,
    mode: str,
    cargo_args: list[str],
    sysroot: str,
) -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="gate_session_") as gate_s:
        gate = Path(gate_s)
        abs_sock = f"anneal_gate_probe_{os.getpid()}_{mode}_{id(gate)}"
        ro_tramp_store = gate / "ro_tramp_store"
        ro_tramp_store.mkdir(mode=0o700)

        records: list[dict[str, Any]] = []
        stop_ev = threading.Event()
        srv_t = start_abstract_recorder_server(abs_sock, records, stop_ev)

        env = dict(os.environ)
        env["RUSTC_WRAPPER"] = str(ro_wrapper)
        env["GATE_RECORDER_ABSTRACT_SOCK"] = abs_sock
        env["GATE_LL_EXEC"] = str(ll_exec)
        env["GATE_TARGET_DIR"] = str(target_dir)
        env["GATE_WS_DIR"] = str(ws)
        env["GATE_SYSROOT"] = sysroot
        env["GATE_RO_TRAMP_STORE"] = str(ro_tramp_store)
        env["GATE_WRAPPER_MODE"] = mode
        cargo_tmp = gate / "cargo_tmp"
        cargo_tmp.mkdir()
        env["TMPDIR"] = str(cargo_tmp)

        res = subprocess.run(
            ["cargo", *cargo_args, "--target-dir", str(target_dir)],
            cwd=str(ws),
            env=env,
            text=True,
            capture_output=True,
            timeout=180,
        )
        stop_ev.set()
        srv_t.join(timeout=2.0)

        leftover_argfiles = []
        for r in records:
            for af in r.get("argfiles", {}):
                if Path(af).exists():
                    leftover_argfiles.append(af)

        return {
            "rc": res.returncode,
            "stdout": res.stdout,
            "stderr": res.stderr[-1200:],
            "records": records,
            "leftover_argfiles": leftover_argfiles,
        }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-json", required=True)
    args = ap.parse_args()
    sysroot = subprocess.run(["rustc", "--print", "sysroot"], text=True, capture_output=True, check=True).stdout.strip()

    with tempfile.TemporaryDirectory(prefix="ro_wrapper_probe_") as tmp_s:
        tmp = Path(tmp_s)
        c_src = tmp / "ll_exec.c"
        c_src.write_text(LANDLOCK_WRAPPER_C)
        ro_bin_dir = tmp / "gate_ro_bin"
        ro_bin_dir.mkdir(mode=0o755)
        ll_exec = ro_bin_dir / "ll_exec"
        subprocess.run(["gcc", "-O2", "-Wall", "-o", str(ll_exec), str(c_src)], check=True)
        os.chmod(ll_exec, 0o555)

        ro_wrapper = ro_bin_dir / "ro_rustc_wrapper"
        ro_wrapper.write_text(HARDENED_WRAPPER_PY)
        os.chmod(ro_wrapper, 0o555)
        os.chmod(ro_bin_dir, 0o555)

        try:
            adv_ws = tmp / "adv_ws"
            build_adversarial_sibling_workspace(adv_ws)

            naive_target = tmp / "target_naive"
            naive_run = run_wrapped_build(
                adv_ws, naive_target, ll_exec, ro_wrapper, "naive", ["build", "-p", "consumer"], sysroot
            )
            naive_bin_out = ""
            if naive_run["rc"] == 0:
                naive_bin_out = subprocess.run(
                    [str(naive_target / "debug" / "consumer")], text=True, capture_output=True
                ).stdout.strip()

            hard_target = tmp / "target_hardened"
            hard_run = run_wrapped_build(
                adv_ws, hard_target, ll_exec, ro_wrapper, "hardened", ["build", "-p", "consumer"], sysroot
            )
            hard_bin_out = ""
            if hard_run["rc"] == 0:
                hard_bin_out = subprocess.run(
                    [str(hard_target / "debug" / "consumer")], text=True, capture_output=True
                ).stdout.strip()

            cargo_inherited_fds = [
                {"crate": r["crate_name"], "fds": r["inherited_fds_from_cargo"]}
                for r in hard_run["records"]
                if not r["is_probe"]
            ]
            recorder_fd_leaked = any(
                "socket:" in str(v)
                for r in hard_run["records"]
                for v in r["inherited_fds_from_cargo"].values()
            )

            # 3: E2BIG `@argfile` TOCTOU probe
            e2big_ws = tmp / "e2big_ws"
            build_e2big_argfile_workspace(e2big_ws, num_cfgs=30000)
            e2big_target = tmp / "target_e2big"
            e2big_run = run_wrapped_build(
                e2big_ws, e2big_target, ll_exec, ro_wrapper, "hardened", ["build"], sysroot
            )
            e2big_orig_out = subprocess.run(
                [str(e2big_target / "debug" / "e2big_demo")], text=True, capture_output=True, check=True
            ).stdout.strip()

            e2big_rec = next(
                r for r in e2big_run["records"] if r["crate_name"] == "e2big_demo" and not r["is_probe"]
            )
            argfile_paths = list(e2big_rec["argfiles"].keys())
            argfile_sizes = {k: len(v) if v is not None else -1 for k, v in e2big_rec["argfiles"].items()}

            # (3a) Naive replay using raw_argv AFTER Cargo exited -> MUST FAIL with ENOENT
            replay_env = dict(e2big_rec["env_snapshot"])
            naive_replay_res = subprocess.run(
                [e2big_rec["rustc"], *e2big_rec["raw_argv"]],
                cwd=e2big_rec["cwd"],
                env=replay_env,
                text=True,
                capture_output=True,
            )

            # (3b) Atomic snapshot replay into fresh replay_out
            replay_out = tmp / "e2big_replay_out"
            replay_out.mkdir()
            replay_af = replay_out / "replayed.argfile"
            rewritten = list(e2big_rec["expanded_argv"])
            for i, a in enumerate(rewritten):
                if a == "--out-dir" and i + 1 < len(rewritten):
                    rewritten[i + 1] = str(replay_out)
                elif a == "-C" and i + 1 < len(rewritten) and rewritten[i + 1].startswith("incremental="):
                    rewritten[i + 1] = f"incremental={replay_out / 'incr'}"
            replay_af.write_text("\n".join(rewritten) + "\n", encoding="utf-8")
            snap_replay_res = subprocess.run(
                [e2big_rec["rustc"], f"@{replay_af}"],
                cwd=e2big_rec["cwd"],
                env=replay_env,
                text=True,
                capture_output=True,
            )
            replayed_bins = [
                p for p in replay_out.iterdir()
                if p.name.startswith("e2big_demo") and os.access(p, os.X_OK) and not p.name.endswith(".d")
            ]
            snap_replay_out = ""
            if snap_replay_res.returncode == 0 and replayed_bins:
                snap_replay_out = subprocess.run(
                    [str(replayed_bins[0])], text=True, capture_output=True, check=True
                ).stdout.strip()

            report = {
                "zero_recorder_fd_inherited_by_cargo": not recorder_fd_leaked,
                "cargo_inherited_fds_sample": cargo_inherited_fds[:4],
                "sibling_trampoline_overwrite": {
                    "naive_build_rc": naive_run["rc"],
                    "naive_attack_output": naive_bin_out,
                    "hardened_build_rc": hard_run["rc"],
                    "hardened_attack_output": hard_bin_out,
                },
                "e2big_argfile_toctou": {
                    "build_rc": e2big_run["rc"],
                    "orig_runtime_output": e2big_orig_out,
                    "argfile_count": len(argfile_paths),
                    "argfile_sizes_bytes": argfile_sizes,
                    "raw_argv_sample": e2big_rec["raw_argv"][:10],
                    "expanded_argv_len": len(e2big_rec["expanded_argv"]),
                    "leftover_argfiles_after_cargo_exit": e2big_run["leftover_argfiles"],
                    "naive_raw_argv_replay_rc": naive_replay_res.returncode,
                    "naive_raw_argv_replay_stderr": naive_replay_res.stderr.strip()[:500],
                    "snapshot_replay_rc": snap_replay_res.returncode,
                    "snapshot_replay_stderr": snap_replay_res.stderr.strip()[:500],
                    "snapshot_replay_runtime_output": snap_replay_out,
                    "exact_runtime_match": snap_replay_out == e2big_orig_out,
                },
            }
            Path(args.out_json).write_text(json.dumps(report, indent=2))
            print(json.dumps(report, indent=2))
        finally:
            os.chmod(ro_bin_dir, 0o755)
            for p in ro_bin_dir.iterdir():
                os.chmod(p, 0o755)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
