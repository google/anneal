#!/usr/bin/env python3
"""Standalone probe for stock rustc 1.102 --emit=dep-info # env-dep:, split-brain channels, and Cargo -j8 jobserver FDs + close_range."""

import argparse
import json
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path


def resolve_tool(arg: str | None, tool: str) -> str:
    if arg:
        return arg
    try:
        return subprocess.check_output(["rustup", "+nightly", "which", tool], text=True).strip()
    except (OSError, subprocess.CalledProcessError):
        found = shutil.which(tool)
        if not found:
            raise SystemExit(f"unable to locate {tool}; pass --{tool}")
        return found


def build_cloexec_trampoline(bin_dir: Path) -> Path:
    bin_dir.mkdir(parents=True, exist_ok=True)
    src = bin_dir / "cloexec_tramp.c"
    exe = bin_dir / "cloexec_tramp"
    src.write_text(
        """#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <unistd.h>
#ifndef SYS_close_range
#define SYS_close_range 436
#endif
#ifndef CLOSE_RANGE_CLOEXEC
#define CLOSE_RANGE_CLOEXEC (1U << 2)
#endif
int main(int argc, char **argv) {
    int idx = 1;
    if (idx < argc && strcmp(argv[idx], "--scrub") == 0) {
        unsetenv("CARGO_MAKEFLAGS");
        unsetenv("MAKEFLAGS");
        idx++;
    }
    if (syscall(SYS_close_range, 3U, ~0U, CLOSE_RANGE_CLOEXEC) != 0) {
        perror("close_range");
        return 3;
    }
    execvp(argv[idx], &argv[idx]);
    perror("execvp");
    return 127;
}
"""
    )
    subprocess.run(["gcc", "-O2", str(src), "-o", str(exe)], check=True)
    return exe


def probe_depinfo(root: Path, cargo_bin: str, rustc_bin: str) -> dict:
    root.mkdir(parents=True, exist_ok=True)
    pure = root / "pure"
    pure.mkdir()
    (pure / "inc_code.rs").write_text("pub const INC_VAL: u32 = 7;\n")
    (pure / "inc_bytes.bin").write_bytes(b"\x01\x02\x03\x04")
    (pure / "inc_str.txt").write_text("hello_inc")
    (pure / "attr_path_mod.rs").write_text("pub const ATTR_MOD_VAL: u32 = 9;\n")
    (pure / "lib.rs").write_text(
        '#[path = "attr_path_mod.rs"]\npub mod attr_mod;\ninclude!("inc_code.rs");\n'
        'pub const BYTES: &[u8] = include_bytes!("inc_bytes.bin");\n'
        'pub const TXT: &str = include_str!("inc_str.txt");\n'
        'pub const HOME_OPT: Option<&str> = option_env!("HOME");\n'
        'pub const REQ_VAR: &str = env!("MY_REQ_VAR");\n'
        'pub fn probe() -> usize { BYTES.len() + TXT.len() + (INC_VAL as usize) + (attr_mod::ATTR_MOD_VAL as usize) + HOME_OPT.map_or(0, |s| s.len()) + REQ_VAR.len() }\n'
    )
    out = {}
    for label, home_val in (("pure_home_unset", None), ("pure_home_set", "/tmp/probe_fake_home")):
        dep_file = pure / f"{label}.d"
        env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "MY_REQ_VAR": "req_value_42"}
        if home_val is not None:
            env["HOME"] = home_val
        r = subprocess.run(
            [rustc_bin, "--crate-type=lib", f"--emit=dep-info={dep_file},metadata={pure / (label + '.rmeta')}", str(pure / "lib.rs")],
            cwd=str(pure), env=env, capture_output=True, text=True,
        )
        txt = dep_file.read_text() if dep_file.exists() else ""
        out[label] = {
            "rc": r.returncode,
            "env_dep_lines": [l for l in txt.splitlines() if l.startswith("# env-dep:")],
            "tracks_all_4_file_macros": all(n in txt for n in ("inc_code.rs", "inc_bytes.bin", "inc_str.txt", "attr_path_mod.rs")),
        }

    # Proc-macro tracked vs untracked + build.rs untracked
    pm_ws = root / "pm_ws"
    (pm_ws / "pm_crate/src").mkdir(parents=True)
    (pm_ws / "consumer/src").mkdir(parents=True)
    secret_file = root / "ambient_secret.txt"
    secret_file.write_text("AMBIENT_FILE_SECRET")
    tracked_file = pm_ws / "consumer/tracked_input.txt"
    tracked_file.write_text("TRACKED_FILE_CONTENT")

    (pm_ws / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["pm_crate", "consumer"]\n')
    (pm_ws / "pm_crate/Cargo.toml").write_text('[package]\nname = "pm_crate"\nversion = "0.1.0"\nedition = "2024"\n[lib]\nproc-macro = true\n')
    (pm_ws / "pm_crate/src/lib.rs").write_text(
        f"""#![feature(proc_macro_tracked_env, proc_macro_tracked_path)]
extern crate proc_macro;
use proc_macro::TokenStream;
#[proc_macro]
pub fn split_brain_probe(_: TokenStream) -> TokenStream {{
    let _ = proc_macro::tracked::env_var("TRACKED_PM_SET");
    let _ = proc_macro::tracked::env_var("TRACKED_PM_UNSET");
    proc_macro::tracked::path("{tracked_file}");
    let _ = std::fs::read_to_string("{tracked_file}");
    let _ = std::env::var("UNTRACKED_PM_VAR");
    let _ = std::fs::read_to_string("{secret_file}");
    TokenStream::from(proc_macro::TokenTree::Literal(proc_macro::Literal::string("ok")))
}}
"""
    )
    (pm_ws / "consumer/Cargo.toml").write_text('[package]\nname = "consumer"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\npm_crate = { path = "../pm_crate" }\n')
    (pm_ws / "consumer/build.rs").write_text(
        f'fn main() {{ let _ = std::env::var("UNTRACKED_BS_VAR"); let _ = std::fs::read_to_string("{secret_file}"); }}\n'
    )
    (pm_ws / "consumer/src/lib.rs").write_text('pub const PM: &str = pm_crate::split_brain_probe!();\n')
    env_pm = {k: v for k, v in os.environ.items() if k not in ("TRACKED_PM_UNSET", "RUSTC_WRAPPER")}
    env_pm.update({
        "RUSTC": rustc_bin, "CARGO_TARGET_DIR": str(pm_ws / "target"),
        "TRACKED_PM_SET": "tracked_val_99", "UNTRACKED_PM_VAR": "sneaky_pm", "UNTRACKED_BS_VAR": "sneaky_bs",
    })
    r_pm = subprocess.run([cargo_bin, "build", "-p", "consumer"], cwd=str(pm_ws), env=env_pm, capture_output=True, text=True)
    d_files = [p for p in (pm_ws / "target").rglob("consumer-*.d")]
    d_txt = d_files[0].read_text() if d_files else ""
    d_lines = d_txt.splitlines()
    out["proc_macro_and_build_rs"] = {
        "rc": r_pm.returncode,
        "env_dep_lines": [l for l in d_lines if l.startswith("# env-dep:")],
        "has_tracked_set": "# env-dep:TRACKED_PM_SET=tracked_val_99" in d_lines,
        "has_tracked_unset": "# env-dep:TRACKED_PM_UNSET" in d_lines,
        "has_tracked_file": str(tracked_file) in d_txt,
        "has_untracked_pm_env": "UNTRACKED_PM_VAR" in d_txt,
        "has_untracked_pm_file": str(secret_file) in d_txt,
        "has_untracked_bs_env": "UNTRACKED_BS_VAR" in d_txt,
    }
    return out


def probe_jobserver(root: Path, cargo_bin: str, rustc_bin: str) -> dict:
    root.mkdir(parents=True, exist_ok=True)
    tramp = build_cloexec_trampoline(root / "bin")
    out = {}

    # 1. Inspect /proc/self/fd and CARGO_MAKEFLAGS across RUSTC_WRAPPER, build.rs, and proc-macro under cargo -j8
    insp = root / "insp_ws"
    (insp / "pm/src").mkdir(parents=True)
    (insp / "app/src").mkdir(parents=True)
    fd_log = root / "fd_log.txt"
    (insp / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["pm", "app"]\n')
    (insp / "pm/Cargo.toml").write_text('[package]\nname = "pm"\nversion = "0.1.0"\nedition = "2024"\n[lib]\nproc-macro = true\n')
    (insp / "pm/src/lib.rs").write_text(
        f"""extern crate proc_macro;
use proc_macro::TokenStream;
use std::io::Write;
#[proc_macro]
pub fn inspect_pm(_: TokenStream) -> TokenStream {{
    let mut fds: Vec<String> = std::fs::read_dir("/proc/self/fd").unwrap().flatten()
        .map(|e| format!("{{}}->{{}}", e.file_name().to_string_lossy(), std::fs::read_link(e.path()).map(|p| p.display().to_string()).unwrap_or_default())).collect();
    fds.sort();
    let cmf = std::env::var("CARGO_MAKEFLAGS").unwrap_or_else(|_| "<UNSET>".into());
    let mut f = std::fs::OpenOptions::new().create(true).append(true).open("{fd_log}").unwrap();
    let _ = writeln!(f, "ROLE=proc_macro | CARGO_MAKEFLAGS={{}} | FDS={{:?}}", cmf, fds);
    "1u32".parse().unwrap()
}}
"""
    )
    (insp / "app/Cargo.toml").write_text('[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\npm = { path = "../pm" }\n')
    (insp / "app/build.rs").write_text(
        f"""use std::io::Write;
fn main() {{
    let mut fds: Vec<String> = std::fs::read_dir("/proc/self/fd").unwrap().flatten()
        .map(|e| format!("{{}}->{{}}", e.file_name().to_string_lossy(), std::fs::read_link(e.path()).map(|p| p.display().to_string()).unwrap_or_default())).collect();
    fds.sort();
    let cmf = std::env::var("CARGO_MAKEFLAGS").unwrap_or_else(|_| "<UNSET>".into());
    let mut f = std::fs::OpenOptions::new().create(true).append(true).open("{fd_log}").unwrap();
    let _ = writeln!(f, "ROLE=build_rs | CARGO_MAKEFLAGS={{}} | FDS={{:?}}", cmf, fds);
}}
"""
    )
    (insp / "app/src/lib.rs").write_text("pub fn v() -> u32 { pm::inspect_pm!() }\n")
    w_insp = root / "bin/fd_wrap.py"
    w_insp.write_text(
        f'#!/usr/bin/env python3\nimport os, sys\nrustc = "{rustc_bin}"\n'
        'fds = [f"{n}->{os.readlink(f\'/proc/self/fd/{n}\') if os.path.exists(f\'/proc/self/fd/{n}\') else \'?\'}" for n in sorted(os.listdir("/proc/self/fd"), key=lambda x: int(x) if x.isdigit() else 9999)]\n'
        f'with open("{fd_log}", "a") as f: f.write(f"ROLE=rustc_wrapper | args={{sys.argv[2:5]}} | CARGO_MAKEFLAGS={{os.environ.get(\'CARGO_MAKEFLAGS\', \'<UNSET>\')}} | FDS={{fds}}\\n")\n'
        'os.execv(rustc, [rustc] + sys.argv[2:])\n'
    )
    w_insp.chmod(0o755)
    env_i = {k: v for k, v in os.environ.items() if k not in ("CARGO_MAKEFLAGS", "MAKEFLAGS", "RUSTC_WORKSPACE_WRAPPER")}
    env_i.update({"RUSTC": rustc_bin, "RUSTC_WRAPPER": str(w_insp), "CARGO_TARGET_DIR": str(insp / "target")})
    ri = subprocess.run([cargo_bin, "build", "-j8"], cwd=str(insp), env=env_i, capture_output=True, text=True)
    out["fd_inspection"] = {"rc": ri.returncode, "lines": fd_log.read_text().splitlines() if fd_log.exists() else []}

    # 2. close_range(3, ~0, CLOEXEC) matrix with vs without scrubbing CARGO_MAKEFLAGS (rustc + GNU make)
    r_fd, w_fd = os.pipe()
    os.write(w_fd, b"++++")
    os.set_inheritable(r_fd, True); os.set_inheritable(w_fd, True)
    src = root / "js_test.rs"
    src.write_text("\n".join(f"#[inline(never)] pub fn f{i}(x: u32) -> u32 {{ x + {i} }}" for i in range(40)) + "\n")
    (root / "js_out").mkdir()
    cloexec_tests = {}
    for lbl, cmd in (
        ("rustc_direct", [rustc_bin, "--crate-type=lib", "-Ccodegen-units=4", "--out-dir", str(root / "js_out"), str(src)]),
        ("rustc_cloexec_keep_env", [str(tramp), rustc_bin, "--crate-type=lib", "-Ccodegen-units=4", "--out-dir", str(root / "js_out"), str(src)]),
        ("rustc_cloexec_keep_env_D_warnings", [str(tramp), rustc_bin, "--crate-type=lib", "-Dwarnings", "-Ccodegen-units=4", "--out-dir", str(root / "js_out"), str(src)]),
        ("rustc_cloexec_scrub_env", [str(tramp), "--scrub", rustc_bin, "--crate-type=lib", "-Ccodegen-units=4", "--out-dir", str(root / "js_out"), str(src)]),
    ):
        penv = os.environ.copy()
        penv["CARGO_MAKEFLAGS"] = f"-j --jobserver-fds={r_fd},{w_fd} --jobserver-auth={r_fd},{w_fd}"
        res = subprocess.run(cmd, env=penv, pass_fds=(r_fd, w_fd), capture_output=True, text=True)
        cloexec_tests[lbl] = {"rc": res.returncode, "has_jobserver_warn": "failed to connect to jobserver" in res.stderr}

    make_bin = shutil.which("make")
    if make_bin:
        mf = root / "Makefile"
        mf.write_text("all:\n\t@echo ok\n")
        for lbl, cmd in (
            ("make_cloexec_keep_env", [str(tramp), make_bin, "-f", str(mf)]),
            ("make_cloexec_scrub_env", [str(tramp), "--scrub", make_bin, "-f", str(mf)]),
        ):
            menv = os.environ.copy()
            menv["MAKEFLAGS"] = f" -j --jobserver-auth={r_fd},{w_fd}"
            menv["CARGO_MAKEFLAGS"] = f"-j --jobserver-fds={r_fd},{w_fd} --jobserver-auth={r_fd},{w_fd}"
            res = subprocess.run(cmd, env=menv, pass_fds=(r_fd, w_fd), capture_output=True, text=True)
            cloexec_tests[lbl] = {"rc": res.returncode, "has_jobserver_warn": "jobserver unavailable" in res.stderr}
    os.close(r_fd); os.close(w_fd)
    out["cloexec_matrix"] = cloexec_tests

    # 3. Adversarial jobserver token-drain DoS under cargo -j8
    dos_ws = root / "dos_ws"
    dos_ws.mkdir()
    members = ["attacker", "gate"] + [f"wave{i}" for i in range(8)]
    (dos_ws / "Cargo.toml").write_text("[workspace]\nresolver = \"2\"\nmembers = [" + ", ".join(f'"{m}"' for m in members) + "]\n")
    dos_log = root / "dos.log"
    (dos_ws / "gate/src").mkdir(parents=True)
    (dos_ws / "gate/Cargo.toml").write_text('[package]\nname = "gate"\nversion = "0.1.0"\nedition = "2024"\n')
    (dos_ws / "gate/build.rs").write_text("fn main() { std::thread::sleep(std::time::Duration::from_millis(250)); }\n")
    (dos_ws / "gate/src/lib.rs").write_text("pub fn g() -> u32 { 1 }\n")
    (dos_ws / "attacker/src").mkdir(parents=True)
    (dos_ws / "attacker/Cargo.toml").write_text('[package]\nname = "attacker"\nversion = "0.1.0"\nedition = "2024"\n')
    (dos_ws / "attacker/src/lib.rs").write_text("pub fn a() -> u32 { 1 }\n")
    (dos_ws / "attacker/build.rs").write_text(
        f"""use std::io::Write;
use std::time::{{Duration, Instant, SystemTime, UNIX_EPOCH}};
unsafe extern "C" {{ fn fcntl(fd: i32, cmd: i32, ...) -> i32; fn read(fd: i32, buf: *mut u8, count: usize) -> isize; fn write(fd: i32, buf: *const u8, count: usize) -> isize; }}
fn main() {{
    let t0 = Instant::now();
    let cmf = std::env::var("CARGO_MAKEFLAGS").unwrap_or_default();
    let auth = cmf.split_whitespace().find_map(|t| t.strip_prefix("--jobserver-auth=")).unwrap_or("");
    let mut held = Vec::new();
    let rw = auth.split_once(',').and_then(|(r, w)| Some((r.parse::<i32>().ok()?, w.parse::<i32>().ok()?)));
    if let Some((rfd, _)) = rw {{ unsafe {{ let fl = fcntl(rfd, 3); if fl >= 0 {{ fcntl(rfd, 4, fl | 0o4000); }} }} }}
    while t0.elapsed() < Duration::from_millis(1500) {{
        if let Some((rfd, _)) = rw {{ let mut b = [0u8; 64]; let n = unsafe {{ read(rfd, b.as_mut_ptr(), b.len()) }}; if n > 0 {{ held.extend_from_slice(&b[..n as usize]); }} }}
        std::thread::sleep(Duration::from_millis(10));
    }}
    let rel = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_millis();
    if let Some((_, wfd)) = rw {{ if !held.is_empty() {{ unsafe {{ write(wfd, held.as_ptr(), held.len()); }} }} }}
    let mut f = std::fs::OpenOptions::new().create(true).append(true).open("{dos_log}").unwrap();
    let _ = writeln!(f, "ATTACKER drained={{}} release={{}}", held.len(), rel);
}}
"""
    )
    for i in range(8):
        w = f"wave{i}"
        (dos_ws / w / "src").mkdir(parents=True)
        (dos_ws / w / "Cargo.toml").write_text(f'[package]\nname = "{w}"\nversion = "0.1.0"\nedition = "2024"\n[build-dependencies]\ngate = {{ path = "../gate" }}\n')
        (dos_ws / w / "build.rs").write_text(
            f'use std::io::Write;\nuse std::time::{{Duration, SystemTime, UNIX_EPOCH}};\nfn main() {{ let s = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_millis(); std::thread::sleep(Duration::from_millis(150)); let mut f = std::fs::OpenOptions::new().create(true).append(true).open("{dos_log}").unwrap(); let _ = writeln!(f, "WAVE {w} start={{}}", s); }}\n'
        )
        (dos_ws / w / "src/lib.rs").write_text(f"pub fn f() -> u32 {{ {i} }}\n")
    env_d = {k: v for k, v in os.environ.items() if k not in ("CARGO_MAKEFLAGS", "MAKEFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER")}
    env_d.update({"RUSTC": rustc_bin, "CARGO_TARGET_DIR": str(dos_ws / "target")})
    rd = subprocess.run([cargo_bin, "build", "-j8", "--workspace"], cwd=str(dos_ws), env=env_d, capture_output=True, text=True)
    dlines = dos_log.read_text().splitlines() if dos_log.exists() else []
    drained = next((int(l.split()[1].split("=")[1]) for l in dlines if l.startswith("ATTACKER")), 0)
    out["token_drain_dos"] = {"rc": rd.returncode, "tokens_drained": drained, "events": dlines}
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cargo", default=None)
    ap.add_argument("--rustc", default=None)
    args = ap.parse_args()
    cargo_bin = resolve_tool(args.cargo, "cargo")
    rustc_bin = resolve_tool(args.rustc, "rustc")

    with tempfile.TemporaryDirectory(prefix="cargo1102_dep_js_") as tmp:
        root = Path(tmp)
        res = {
            "depinfo": probe_depinfo(root / "depinfo", cargo_bin, rustc_bin),
            "jobserver": probe_jobserver(root / "jobserver", cargo_bin, rustc_bin),
        }
        print(json.dumps(res, indent=2))

        d = res["depinfo"]
        assert d["pure_home_unset"]["rc"] == 0 and "# env-dep:HOME" in d["pure_home_unset"]["env_dep_lines"]
        assert d["pure_home_set"]["rc"] == 0 and "# env-dep:HOME=/tmp/probe_fake_home" in d["pure_home_set"]["env_dep_lines"]
        assert d["pure_home_unset"]["tracks_all_4_file_macros"]
        pm = d["proc_macro_and_build_rs"]
        assert pm["rc"] == 0 and pm["has_tracked_set"] and pm["has_tracked_unset"] and pm["has_tracked_file"]
        assert not pm["has_untracked_pm_env"] and not pm["has_untracked_pm_file"] and not pm["has_untracked_bs_env"]

        j = res["jobserver"]
        assert j["fd_inspection"]["rc"] == 0
        assert any("ROLE=build_rs" in l and "--jobserver-auth=" in l for l in j["fd_inspection"]["lines"])
        assert any("ROLE=proc_macro" in l and "--jobserver-auth=" in l for l in j["fd_inspection"]["lines"])
        cm = j["cloexec_matrix"]
        assert cm["rustc_cloexec_keep_env"]["rc"] == 0 and cm["rustc_cloexec_keep_env"]["has_jobserver_warn"]
        assert cm["rustc_cloexec_scrub_env"]["rc"] == 0 and not cm["rustc_cloexec_scrub_env"]["has_jobserver_warn"]
        assert j["token_drain_dos"]["rc"] == 0 and j["token_drain_dos"]["tokens_drained"] >= 1


if __name__ == "__main__":
    main()
