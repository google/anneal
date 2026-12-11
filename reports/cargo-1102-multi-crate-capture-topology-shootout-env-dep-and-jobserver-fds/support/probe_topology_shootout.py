#!/usr/bin/env python3
"""Standalone multi-crate torture-workspace shootout across 3 Cargo 1.102 capture topologies."""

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


def compile_landlock_helper(bin_dir: Path) -> Path:
    bin_dir.mkdir(parents=True, exist_ok=True)
    src = bin_dir / "landlock_exec.c"
    exe = bin_dir / "landlock_exec"
    src.write_text(
        r"""#define _GNU_SOURCE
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

static inline int ll_create_ruleset(const struct landlock_ruleset_attr *a, size_t s, uint32_t f) {
    return (int)syscall(__NR_landlock_create_ruleset, a, s, f);
}
static inline int ll_add_rule(int fd, enum landlock_rule_type t, const void *a, uint32_t f) {
    return (int)syscall(__NR_landlock_add_rule, fd, t, a, f);
}
static inline int ll_restrict_self(int fd, uint32_t f) {
    return (int)syscall(__NR_landlock_restrict_self, fd, f);
}
static void add_rule(int rfd, const char *path, uint64_t adir, uint64_t afile) {
    struct stat st;
    if (stat(path, &st) != 0) return;
    int fd = open(path, O_PATH | O_CLOEXEC);
    if (fd < 0) return;
    struct landlock_path_beneath_attr attr = {
        .allowed_access = S_ISDIR(st.st_mode) ? adir : afile,
        .parent_fd = fd,
    };
    ll_add_rule(rfd, LANDLOCK_RULE_PATH_BENEATH, &attr, 0);
    close(fd);
}
int main(int argc, char **argv) {
    const char *ro[128], *rw[128];
    int n_ro = 0, n_rw = 0, i = 1;
    while (i < argc) {
        if (strcmp(argv[i], "--ro") == 0 && i + 1 < argc) { ro[n_ro++] = argv[i + 1]; i += 2; }
        else if (strcmp(argv[i], "--rw") == 0 && i + 1 < argc) { rw[n_rw++] = argv[i + 1]; i += 2; }
        else if (strcmp(argv[i], "--") == 0) { i++; break; }
        else break;
    }
    if (i >= argc) return 2;
    int abi = ll_create_ruleset(NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
    if (abi < 1) { perror("landlock_version"); return 3; }
    uint64_t ro_f = LANDLOCK_ACCESS_FS_EXECUTE | LANDLOCK_ACCESS_FS_READ_FILE;
    uint64_t ro_d = ro_f | LANDLOCK_ACCESS_FS_READ_DIR;
    uint64_t rw_f = ro_f | LANDLOCK_ACCESS_FS_WRITE_FILE;
#ifdef LANDLOCK_ACCESS_FS_TRUNCATE
    if (abi >= 3) rw_f |= LANDLOCK_ACCESS_FS_TRUNCATE;
#endif
    uint64_t rw_d = ro_d | LANDLOCK_ACCESS_FS_WRITE_FILE | LANDLOCK_ACCESS_FS_REMOVE_DIR
        | LANDLOCK_ACCESS_FS_REMOVE_FILE | LANDLOCK_ACCESS_FS_MAKE_CHAR | LANDLOCK_ACCESS_FS_MAKE_DIR
        | LANDLOCK_ACCESS_FS_MAKE_REG | LANDLOCK_ACCESS_FS_MAKE_SOCK | LANDLOCK_ACCESS_FS_MAKE_FIFO
        | LANDLOCK_ACCESS_FS_MAKE_BLOCK | LANDLOCK_ACCESS_FS_MAKE_SYM;
#ifdef LANDLOCK_ACCESS_FS_REFER
    if (abi >= 2) rw_d |= LANDLOCK_ACCESS_FS_REFER;
#endif
#ifdef LANDLOCK_ACCESS_FS_TRUNCATE
    if (abi >= 3) rw_d |= LANDLOCK_ACCESS_FS_TRUNCATE;
#endif
    struct landlock_ruleset_attr attr = { .handled_access_fs = rw_d };
    int rfd = ll_create_ruleset(&attr, sizeof(attr), 0);
    if (rfd < 0) { perror("landlock_create_ruleset"); return 4; }
    for (int k = 0; k < n_ro; k++) add_rule(rfd, ro[k], ro_d, ro_f);
    for (int k = 0; k < n_rw; k++) add_rule(rfd, rw[k], rw_d, rw_f);
    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) return 5;
    if (ll_restrict_self(rfd, 0) != 0) return 6;
    close(rfd);
    execvp(argv[i], &argv[i]);
    perror("execvp");
    return 127;
}
"""
    )
    subprocess.run(["gcc", "-O2", str(src), "-o", str(exe)], check=True)
    return exe


def compile_sterile_linker_wrapper(bin_dir: Path, real_cc: str, log_file: Path) -> Path:
    src = bin_dir / "sterile_linker.c"
    exe = bin_dir / "sterile_linker"
    src.write_text(
        f"""#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
int main(int argc, char **argv) {{
    const char *cp = getenv("COMPILER_PATH");
    const char *ldp = getenv("LD_PRELOAD");
    FILE *f = fopen("{log_file}", "a");
    if (f) {{
        fprintf(f, "LINKER_INVOKED saw_COMPILER_PATH=%s saw_LD_PRELOAD=%s argc=%d\\n",
                cp ? cp : "<UNSET>", ldp ? ldp : "<UNSET>", argc);
        fclose(f);
    }}
    clearenv();
    setenv("PATH", "/usr/bin:/bin", 1);
    setenv("TMPDIR", "/tmp", 1);
    argv[0] = "{real_cc}";
    execv("{real_cc}", argv);
    perror("execv(cc)");
    return 127;
}}
"""
    )
    subprocess.run(["gcc", "-O2", str(src), "-o", str(exe)], check=True)
    return exe


def build_torture_workspace(ws: Path, zerocopy_dir: Path) -> None:
    ws.mkdir(parents=True, exist_ok=True)
    zc_vendor = zerocopy_dir / "vendor"
    (ws / "Cargo.toml").write_text(
        '[workspace]\nresolver = "2"\nmembers = ["diamond_core", "branch_a", "branch_b", "native_foo", "mb_driver", "mb_consumer", "app"]\n\n[profile.release]\nlto = true\n'
    )
    (ws / ".cargo").mkdir(exist_ok=True)
    (ws / ".cargo/config.toml").write_text(
        f'[source.crates-io]\nreplace-with = "vendored-sources"\n[source.vendored-sources]\ndirectory = "{zc_vendor}"\n'
    )

    (ws / "diamond_core/src").mkdir(parents=True)
    (ws / "diamond_core/Cargo.toml").write_text('[package]\nname = "diamond_core"\nversion = "0.1.0"\nedition = "2024"\n[features]\nfeat_a = []\nfeat_b = []\n')
    (ws / "diamond_core/src/lib.rs").write_text(
        'pub struct SharedType(pub u64);\npub fn features_mask() -> u32 { let mut m = 0; if cfg!(feature = "feat_a") { m |= 1; } if cfg!(feature = "feat_b") { m |= 2; } m }\n'
    )
    for bname, feat in (("branch_a", "feat_a"), ("branch_b", "feat_b")):
        (ws / bname / "src").mkdir(parents=True)
        (ws / bname / "Cargo.toml").write_text(
            f'[package]\nname = "{bname}"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\ndiamond_core = {{ path = "../diamond_core", features = ["{feat}"] }}\n'
        )
        (ws / bname / "src/lib.rs").write_text(
            'use std::any::TypeId;\npub fn shared_type_id() -> TypeId { TypeId::of::<diamond_core::SharedType>() }\npub fn mask() -> u32 { diamond_core::features_mask() }\n'
        )

    (ws / "native_foo/src").mkdir(parents=True)
    (ws / "native_foo/Cargo.toml").write_text('[package]\nname = "native_foo"\nversion = "0.1.0"\nedition = "2024"\nlinks = "foo"\n')
    (ws / "native_foo/build.rs").write_text(
        """use std::{env, fs, path::PathBuf, process::Command};
fn main() {
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let (c_src, cpp_src) = (out.join("foo_c.c"), out.join("foo_cpp.cc"));
    fs::write(&c_src, "int foo_c_mul(int x) { return x * 3; }\\n").unwrap();
    fs::write(&cpp_src, "#include <vector>\\nextern \\"C\\" int foo_cpp_sum(int n) { std::vector<int> v(n, 5); int s = 0; for (int x : v) s += x; return s; }\\n").unwrap();
    let (c_obj, cpp_obj, c_lib, cpp_lib) = (out.join("foo_c.o"), out.join("foo_cpp.o"), out.join("libfooc.a"), out.join("libfoocpp.a"));
    assert!(Command::new("gcc").args(["-c", "-fPIC"]).arg(&c_src).arg("-o").arg(&c_obj).status().unwrap().success());
    assert!(Command::new("g++").args(["-c", "-fPIC"]).arg(&cpp_src).arg("-o").arg(&cpp_obj).status().unwrap().success());
    assert!(Command::new("ar").args(["rcs"]).arg(&c_lib).arg(&c_obj).status().unwrap().success());
    assert!(Command::new("ar").args(["rcs"]).arg(&cpp_lib).arg(&cpp_obj).status().unwrap().success());
    println!("cargo::rustc-link-search=native={}", out.display());
    println!("cargo::rustc-link-lib=static=fooc");
    println!("cargo::rustc-link-lib=static=foocpp");
    println!("cargo::rustc-link-lib=stdc++");
    println!("cargo::metadata=TOKEN=from_foo_build_rs");
    println!("cargo::rustc-check-cfg=cfg(foo_native_ok)");
    println!("cargo::rustc-cfg=foo_native_ok");
    println!("cargo::rustc-env=FOO_SAFE_ENV=safe_ok");
    println!("cargo::rustc-env=COMPILER_PATH=/nonexistent/from_build_rs");
}
"""
    )
    (ws / "native_foo/src/lib.rs").write_text(
        'pub struct FooMarker(pub u32);\nunsafe extern "C" { fn foo_c_mul(x: i32) -> i32; fn foo_cpp_sum(n: i32) -> i32; }\n'
        'pub fn compute(x: i32) -> i32 { let _ = env!("FOO_SAFE_ENV"); #[cfg(not(foo_native_ok))] compile_error!("missing cfg"); unsafe { foo_c_mul(x) + foo_cpp_sum(2) } }\n'
    )

    (ws / "mb_driver/src").mkdir(parents=True)
    (ws / "mb_driver/Cargo.toml").write_text('[package]\nname = "mb_driver"\nversion = "0.1.0"\nedition = "2024"\n')
    (ws / "mb_driver/src/lib.rs").write_text('pub fn metabuild() { println!("cargo::rustc-env=MB_ENV=metabuild_ok"); }\n')

    (ws / "mb_consumer/src").mkdir(parents=True)
    (ws / "mb_consumer/Cargo.toml").write_text(
        'cargo-features = ["metabuild"]\n[package]\nname = "mb_consumer"\nversion = "0.1.0"\nedition = "2024"\nmetabuild = ["mb_driver"]\n[build-dependencies]\nmb_driver = { path = "../mb_driver" }\n'
    )
    (ws / "mb_consumer/src/lib.rs").write_text('pub fn mb_tag() -> &\'static str { env!("MB_ENV") }\n')

    (ws / "app/src").mkdir(parents=True)
    (ws / "app/Cargo.toml").write_text(
        f'[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\n'
        f'zerocopy = {{ path = "{zerocopy_dir}", features = ["derive"] }}\n'
        'branch_a = { path = "../branch_a" }\nbranch_b = { path = "../branch_b" }\n'
        'native_foo = { path = "../native_foo" }\nmb_consumer = { path = "../mb_consumer" }\n'
    )
    (ws / "app/build.rs").write_text('fn main() { let t = std::env::var("DEP_FOO_TOKEN").unwrap_or_else(|_| "MISSING".into()); println!("cargo::rustc-env=APP_DEP_FOO_TOKEN={t}"); }\n')
    (ws / "app/src/main.rs").write_text(
        """use std::any::TypeId;
use zerocopy::{FromBytes, Immutable, IntoBytes, KnownLayout};

#[derive(FromBytes, IntoBytes, KnownLayout, Immutable, Debug, PartialEq, Eq)]
#[repr(C)]
struct Packet { a: u32, b: u32 }

fn main() {
    let pkt = Packet::read_from_bytes(&[1u8, 0, 0, 0, 2, 0, 0, 0]).unwrap();
    println!(
        "zc_sum={}|native={}|diamond_eq={}|mask={}|dep_tok={}|mb={}|foo_tid={:?}",
        pkt.a + pkt.b,
        native_foo::compute(10),
        branch_a::shared_type_id() == branch_b::shared_type_id(),
        branch_a::mask() & branch_b::mask(),
        env!("APP_DEP_FOO_TOKEN"),
        mb_consumer::mb_tag(),
        TypeId::of::<native_foo::FooMarker>(),
    );
}
"""
    )


def run_cargo_offline(cargo_bin: str, zerocopy_dir: Path, args: list[str], cwd: Path, env: dict) -> dict:
    zc_vendor = zerocopy_dir / "vendor"
    cmd = [
        cargo_bin, "--offline",
        "--config", 'source.crates-io.replace-with="vendored-sources"',
        "--config", f'source.vendored-sources.directory="{zc_vendor}"',
    ] + args
    t0 = time.monotonic()
    res = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    return {"rc": res.returncode, "elapsed_s": round(time.monotonic() - t0, 3), "stdout": res.stdout, "stderr": res.stderr}


def strip_and_rewrite(args: list[str], new_out: Path) -> list[str]:
    out, i = [], 0
    while i < len(args):
        a = args[i]
        if a == "--out-dir" and i + 1 < len(args):
            out.extend(["--out-dir", str(new_out)]); i += 2; continue
        if a.startswith("--out-dir="):
            out.append(f"--out-dir={new_out}"); i += 1; continue
        if a == "-o" and i + 1 < len(args):
            out.extend(["-o", str(new_out / Path(args[i + 1]).name)]); i += 2; continue
        if a == "-C" and i + 1 < len(args) and args[i + 1].startswith("incremental="):
            i += 2; continue
        if a.startswith("-Cincremental="):
            i += 1; continue
        if a.startswith("--emit="):
            parts = [f"{p.split('=', 1)[0]}={new_out / Path(p.split('=', 1)[1]).name}" if "=" in p else p for p in a[7:].split(",")]
            out.append("--emit=" + ",".join(parts)); i += 1; continue
        out.append(a); i += 1
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--zerocopy-dir", required=True, help="Path to local offline google/zerocopy checkout with vendor/")
    ap.add_argument("--cargo", default=None)
    ap.add_argument("--rustc", default=None)
    args = ap.parse_args()

    zc_dir = Path(args.zerocopy_dir).resolve()
    cargo_bin = resolve_tool(args.cargo, "cargo")
    rustc_bin = resolve_tool(args.rustc, "rustc")
    sysroot = subprocess.check_output([rustc_bin, "--print=sysroot"], text=True).strip()

    with tempfile.TemporaryDirectory(prefix="cargo1102_shootout_") as tmp:
        root = Path(tmp)
        ws = root / "torture_ws"
        build_torture_workspace(ws, zc_dir)
        bin_dir = root / "bin"
        ll_bin = compile_landlock_helper(bin_dir)

        # --- Topology A ---
        ta = root / "topo_a"
        ta.mkdir()
        p1_target, p2_out, cap_log = ta / "p1_target", ta / "p2_out", ta / "cap.jsonl"
        p2_out.mkdir()
        p1_wrap = ta / "p1_wrap.py"
        p1_wrap.write_text(
            f'#!/usr/bin/env python3\nimport json, os, sys\nrustc = "{rustc_bin}"\nargs = sys.argv[2:]\n'
            'if "-vV" not in args and "___" not in args:\n'
            '    cn = next((args[i+1] for i, a in enumerate(args) if a == "--crate-name" and i+1 < len(args)), "")\n'
            f'    with open("{cap_log}", "a") as f: f.write(json.dumps({{"crate_name": cn, "args": args, "cwd": os.getcwd(), "env": dict(os.environ)}}) + "\\n")\n'
            'os.execv(rustc, [rustc] + args)\n'
        )
        p1_wrap.chmod(0o755)
        env1 = {k: v for k, v in os.environ.items() if k not in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS", "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS", "RUSTC_WORKSPACE_WRAPPER")}
        env1.update({"CARGO_TARGET_DIR": str(p1_target), "RUSTC": rustc_bin, "RUSTC_WRAPPER": str(p1_wrap)})
        p1 = run_cargo_offline(cargo_bin, zc_dir, ["build", "--release", "-j8", "-p", "app"], ws, env1)
        assert p1["rc"] == 0, p1["stderr"]
        p1_stdout = subprocess.check_output([str(p1_target / "release/app")], text=True).strip()

        ws_crates = {"diamond_core", "branch_a", "branch_b", "native_foo", "mb_driver", "mb_consumer", "app"}
        captured = [json.loads(l) for l in cap_log.read_text().splitlines()]
        p2_ok, p2_stdout = 0, ""
        t2_0 = time.monotonic()
        for idx, rec in enumerate(c for c in captured if c["crate_name"] in ws_crates):
            u_out, u_tmp = p2_out / f"u{idx}", p2_out / f"t{idx}"
            u_out.mkdir(); u_tmp.mkdir()
            renv = {"PATH": "/usr/bin:/bin", "TMPDIR": str(u_tmp)}
            for k, v in rec["env"].items():
                if k in ("OUT_DIR", "CARGO_CRATE_NAME", "CARGO_PRIMARY_PACKAGE", "FOO_SAFE_ENV", "MB_ENV", "APP_DEP_FOO_TOKEN") or k.startswith(("CARGO_PKG_", "CARGO_MANIFEST_")):
                    renv[k] = v
            ll_cmd = [str(ll_bin), "--ro", str(ws), "--ro", str(zc_dir), "--ro", sysroot, "--ro", str(p1_target),
                      "--ro", "/usr", "--ro", "/lib", "--ro", "/lib64", "--ro", "/etc", "--ro", "/proc",
                      "--rw", str(u_out), "--rw", str(u_tmp), "--rw", "/dev/null", "--", rustc_bin] + strip_and_rewrite(rec["args"], u_out)
            r2 = subprocess.run(ll_cmd, cwd=rec["cwd"], env=renv, capture_output=True, text=True)
            assert r2.returncode == 0, f"Phase 2 failed on {rec['crate_name']}: {r2.stderr}"
            p2_ok += 1
            if rec["crate_name"] == "app":
                for p in u_out.iterdir():
                    if p.name.startswith("app") and os.access(p, os.X_OK) and not p.suffix:
                        p2_stdout = subprocess.check_output([str(p)], text=True).strip()
        t2_s = round(time.monotonic() - t2_0, 3)

        # --- Topology B ---
        tb = root / "topo_b"
        tb.mkdir()
        neutral, b_target, llog, wlog = tb / "neutral", tb / "target", tb / "linker.log", tb / "wrap.jsonl"
        neutral.mkdir()
        sterile_cc = compile_sterile_linker_wrapper(bin_dir, shutil.which("cc") or "/usr/bin/cc", llog)
        b_wrap = tb / "b_wrap.py"
        b_wrap.write_text(
            f"""#!/usr/bin/env python3
import json, os, sys
from pathlib import Path
rustc = "{rustc_bin}"
args = sys.argv[2:]
FORBIDDEN_PFX = ("LD_", "DYLD_", "RUSTC", "CARGO", "GCC_", "CC_", "CXX_")
FORBIDDEN_EX = {{"PATH", "COMPILER_PATH", "LIBRARY_PATH", "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "TMPDIR"}}
orig = dict(os.environ)
clean = {{"PATH": "/usr/bin:/bin", "TMPDIR": orig.get("TMPDIR", "/tmp")}}
for k, v in orig.items():
    if k in ("OUT_DIR", "CARGO_CRATE_NAME", "CARGO_PRIMARY_PACKAGE", "CARGO_BIN_NAME", "HOST", "TARGET", "OPT_LEVEL", "DEBUG", "PROFILE", "NUM_JOBS", "RUSTC", "RUSTC_LINKER") or k.startswith(("CARGO_PKG_", "CARGO_MANIFEST_", "CARGO_FEATURE_", "CARGO_CFG_", "DEP_")):
        clean[k] = v
rec, rej = [], []
if orig.get("OUT_DIR"):
    p_out = Path(orig["OUT_DIR"])
    for cand in (p_out.parent / "run/stdout", p_out.parent / "output"):
        if cand.exists():
            for ln in cand.read_text(errors="replace").splitlines():
                v = ln[17:] if ln.startswith("cargo::rustc-env=") else (ln[16:] if ln.startswith("cargo:rustc-env=") else None)
                if v and "=" in v:
                    ek, ev = v.split("=", 1)
                    if ek in FORBIDDEN_EX or ek.startswith(FORBIDDEN_PFX): rej.append(ek)
                    else: clean[ek] = ev; rec.append(ek)
            break
if "-vV" not in args and "___" not in args:
    cn = next((args[i+1] for i, a in enumerate(args) if a == "--crate-name" and i+1 < len(args)), "")
    with open("{wlog}", "a") as f: f.write(json.dumps({{"crate_name": cn, "recovered": rec, "rejected": rej}}) + "\\n")
os.execve(rustc, [rustc] + args, clean)
"""
        )
        b_wrap.chmod(0o755)
        env_b = {k: v for k, v in os.environ.items() if k not in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS", "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS", "RUSTC_WORKSPACE_WRAPPER")}
        env_b.update({
            "CARGO_TARGET_DIR": str(b_target), "CARGO_BUILD_BUILD_DIR": str(b_target),
            "RUSTC": rustc_bin, "RUSTC_WRAPPER": str(b_wrap),
            "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER": str(sterile_cc),
            "COMPILER_PATH": "/nonexistent/hostile",
        })
        rb = run_cargo_offline(cargo_bin, zc_dir, ["build", "--release", "-j8", "--manifest-path", str(ws / "Cargo.toml"), "-p", "app"], neutral, env_b)
        assert rb["rc"] == 0, rb["stderr"]
        b_stdout = subprocess.check_output([str(b_target / "release/app")], text=True).strip()
        llines = llog.read_text().splitlines()
        wrecs = [json.loads(l) for l in wlog.read_text().splitlines()]

        # --- Topology C (--unit-graph schema audit + TypeId sensitivity check) ---
        env_c = {k: v for k, v in os.environ.items() if k not in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS", "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER")}
        env_c.update({"RUSTC": rustc_bin, "CARGO_TARGET_DIR": str(root / "ug_target")})
        ug_res = run_cargo_offline(cargo_bin, zc_dir, ["build", "--release", "-p", "app", "-Z", "unstable-options", "--unit-graph"], ws, env_c)
        assert ug_res["rc"] == 0
        ug = json.loads(ug_res["stdout"])
        units = ug["units"]
        ug_has_meta = any("metadata" in u or "extra_filename" in u or "hash" in u for u in units)
        ug_has_ext = any("path" in d or "artifact" in d for u in units for d in u.get("dependencies", []))
        ug_has_links = any("links" in u or "links_overrides" in u for u in units)
        mb_null = any(u["target"]["name"] == "metabuild-mb_consumer" and u["target"]["src_path"] is None for u in units)

        # TypeId -C metadata sensitivity check
        tid_dir = root / "tid"
        tid_dir.mkdir()
        (tid_dir / "foo.rs").write_text("pub struct FooMarker(pub u32);\n")
        (tid_dir / "main.rs").write_text('fn main() { println!("{:?}", std::any::TypeId::of::<foo::FooMarker>()); }\n')
        tids = {}
        for lbl, margs in (("none", []), ("a", ["-Cmetadata=aaaa1111"]), ("b", ["-Cmetadata=bbbb2222"])):
            rl, bp = tid_dir / f"libfoo_{lbl}.rlib", tid_dir / f"bin_{lbl}"
            subprocess.run([rustc_bin, "--crate-name=foo", "--crate-type=rlib", "--edition=2024"] + margs + ["-o", str(rl), str(tid_dir / "foo.rs")], check=True)
            subprocess.run([rustc_bin, "--crate-name=main", "--crate-type=bin", "--edition=2024", "--extern", f"foo={rl}", "-o", str(bp), str(tid_dir / "main.rs")], check=True)
            tids[lbl] = subprocess.check_output([str(bp)], text=True).strip()

        summary = {
            "topo_a": {"p1_s": p1["elapsed_s"], "p2_ok": p2_ok, "p2_s": t2_s, "stdout": p2_stdout, "matches_p1": p1_stdout == p2_stdout},
            "topo_b": {"s": rb["elapsed_s"], "stdout": b_stdout, "matches_a": b_stdout == p2_stdout, "linker_saw_compiler_path": any("saw_COMPILER_PATH=<UNSET>" not in l for l in llines), "rejected_envs": [r for r in wrecs if r["rejected"]]},
            "topo_c_ug_gaps": {"unit_count": len(units), "has_metadata": ug_has_meta, "has_extern_paths": ug_has_ext, "has_links_overrides": ug_has_links, "metabuild_src_path_null": mb_null},
            "typeid_metadata_sensitivity": tids,
        }
        print(json.dumps(summary, indent=2))
        assert p2_ok == 7 and p1_stdout == p2_stdout == b_stdout
        assert not summary["topo_b"]["linker_saw_compiler_path"]
        assert not ug_has_meta and not ug_has_ext and not ug_has_links and mb_null
        assert len(set(tids.values())) == 3


if __name__ == "__main__":
    main()
