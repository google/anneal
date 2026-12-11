#!/usr/bin/env python3
"""Standalone probe for rustc_parse::new_parser_from_file std::fs::read diagnostic fallback leak,
Linux Landlock ABI v3 closure, and legitimate workspace edge cases (sibling path deps,
intra/escaping symlinks, duplicate mod/path, OUT_DIR include_bytes!)."""
from __future__ import annotations

import argparse
import os
import pathlib
import shutil
import subprocess
import tempfile

SECRET_MARKER = "TOP_SECRET_CREDENTIAL_XYZ_987654"


def get_sysroot(tc: str) -> pathlib.Path:
    return pathlib.Path(
        subprocess.check_output(["rustc", f"+{tc}", "--print", "sysroot"], text=True).strip()
    )


def run_probe(
    driver: pathlib.Path,
    sr: pathlib.Path,
    cwd: pathlib.Path,
    rustc_args: list[str],
    allowed_dirs: list[pathlib.Path],
    exists_mode: str = "deny",
    landlock_ro: list[pathlib.Path] | None = None,
    landlock_rw: list[pathlib.Path] | None = None,
    extra_env: dict[str, str] | None = None,
    use_strace: bool = False,
) -> dict:
    env = {
        "PATH": os.environ["PATH"],
        "HOME": os.environ["HOME"],
        "VFL_ALLOWED_DIRS": ":".join(str(p) for p in allowed_dirs),
        "VFL_EXISTS_MODE": exists_mode,
    }
    if landlock_ro is not None:
        env["VFL_LANDLOCK_DIRS"] = ":".join(str(p) for p in landlock_ro)
    if landlock_rw is not None:
        env["VFL_LANDLOCK_RW"] = ":".join(str(p) for p in landlock_rw)
        env["TMPDIR"] = str(landlock_rw[0])
    if extra_env:
        env.update(extra_env)

    cmd = [str(driver), "--edition=2024", "--sysroot", str(sr)] + rustc_args
    strace_log = None
    if use_strace and shutil.which("strace"):
        strace_log = cwd / "strace.log"
        cmd = ["strace", "-f", "-s", "160", "-e", "trace=openat,openat2,read,statx", "-o", str(strace_log)] + cmd
    proc = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    strace_hits = []
    if strace_log and strace_log.exists():
        lines = strace_log.read_text().splitlines()
        for i, line in enumerate(lines):
            if any(tok in line for tok in ("secret", "outside", "link_out")):
                strace_hits.append(line)
                if "openat(" in line and "= -1" not in line and i + 2 < len(lines):
                    for nxt in lines[i + 1 : i + 4]:
                        if "read(" in nxt:
                            strace_hits.append(nxt)
        strace_log.unlink(missing_ok=True)
    combined = proc.stdout + proc.stderr
    leaked_stderr = (SECRET_MARKER in combined) or ("T\u2400O\u2400P\u2400_\u2400S\u2400E\u2400C\u2400R\u2400E\u2400T" in combined)
    return {
        "rc": proc.returncode,
        "leaked_stderr": leaked_stderr,
        "openat_eacces": any("openat(" in s and "EACCES" in s for s in strace_hits),
        "openat_ok": any("openat(" in s and "= -1" not in s for s in strace_hits),
        "stderr": proc.stderr,
        "vfl_logs": [l for l in proc.stderr.splitlines() if l.startswith("VFL_LOG:")],
    }


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--toolchain", default="nightly")
    args = ap.parse_args()

    sr = get_sysroot(args.toolchain)
    src = pathlib.Path(__file__).resolve().parent / "verifying_fileloader_probe.rs"
    has_strace = shutil.which("strace") is not None

    with tempfile.TemporaryDirectory(prefix="vfl_reval_") as td:
        root = pathlib.Path(td)
        driver = root / "verifying_fileloader_probe"
        subprocess.check_call([
            "rustc", f"+{args.toolchain}", "--edition=2024", "-O",
            "-L", f"dependency={sr}/lib/rustlib/x86_64-unknown-linux-gnu/lib",
            "-C", f"link-arg=-Wl,--disable-new-dtags,-rpath,{sr}/lib",
            "-o", str(driver), str(src),
        ])

        (root / "secret_nonutf8.rs").write_bytes(f'const S: &str = "{SECRET_MARKER}";\xff\n'.encode("latin1"))
        (root / "secret_utf16.rs").write_bytes(b"\xff\xfe" + f'const S: &str = "{SECRET_MARKER}";\n'.encode("utf-16-le"))
        (root / "outside_nonutf8.rs").write_bytes(f'const O: &str = "{SECRET_MARKER}";\xff\n'.encode("latin1"))
        (root / "secret.txt").write_text(f"{SECRET_MARKER}\n")

        ws_shallow = root / "ws_shallow"
        ws_shallow.mkdir()
        ws = root / "ws"
        crate_a = ws / "crate_a"
        (crate_a / "src").mkdir(parents=True)
        out_dir = root / "out_dir"
        out_dir.mkdir()
        build_out = root / "build_out"
        build_out.mkdir()

        # 1. Confirm leak without Landlock & closure with Landlock
        for cname, code, extra_args in [
            ("include_nonutf8", 'include!("../secret_nonutf8.rs");\n', []),
            ("include_utf16", 'include!("../secret_utf16.rs");\n', []),
            ("path_attr_nonutf8", '#[path = "../outside_nonutf8.rs"]\nmod outside;\n', []),
            ("rsp_argfile_secret", 'pub fn ok() {}\n', ["@../secret.txt"]),
        ]:
            (ws_shallow / "lib.rs").write_text(code)
            r_no_ll = run_probe(
                driver, sr, ws_shallow,
                ["--crate-type=lib", "--emit=metadata", "--crate-name=shallow", "lib.rs", "-o", str(build_out / "libshallow.rmeta")] + extra_args,
                allowed_dirs=[ws_shallow, out_dir], use_strace=True,
            )
            r_ll = run_probe(
                driver, sr, ws_shallow,
                ["--crate-type=lib", "--emit=metadata", "--crate-name=shallow", "lib.rs", "-o", str(build_out / "libshallow.rmeta")] + extra_args,
                allowed_dirs=[ws_shallow, out_dir], landlock_ro=[ws_shallow, sr, out_dir], landlock_rw=[build_out], use_strace=True,
            )
            assert r_no_ll["leaked_stderr"], f"Expected stderr leak without Landlock for {cname}"
            assert not r_ll["leaked_stderr"], f"Unexpected stderr leak with Landlock for {cname}"
            if has_strace:
                assert r_no_ll["openat_ok"] and r_ll["openat_eacces"], f"Unexpected strace outcome for {cname}"
            print(f"[PASS] {cname}: leaked_without_ll=True -> closed_with_ll=True (EACCES)")

        # 2. Sibling path dependency (extern rlib + workspace-scoped vs crate-scoped #[path])
        sib = ws / "sibling"
        (sib / "src").mkdir(parents=True)
        (sib / "src/lib.rs").write_text("pub fn from_sibling() -> u32 { 42 }\n")
        assert run_probe(driver, sr, sib, ["--crate-type=rlib", "--crate-name=sibling", "src/lib.rs", "-o", str(build_out / "libsibling.rlib")],
                         allowed_dirs=[ws], landlock_ro=[ws, sr], landlock_rw=[build_out])["rc"] == 0
        (crate_a / "src/lib.rs").write_text("pub fn use_sib() -> u32 { sibling::from_sibling() }\n")
        assert run_probe(driver, sr, crate_a, ["--crate-type=lib", "--emit=metadata", "--crate-name=crate_a", "--extern", f"sibling={build_out / 'libsibling.rlib'}", "src/lib.rs", "-o", str(build_out / "libcrate_a.rmeta")],
                         allowed_dirs=[ws], landlock_ro=[ws, sr], landlock_rw=[build_out])["rc"] == 0
        print("[PASS] Sibling path dependency compiles cleanly under VerifyingFileLoader + Landlock")

        # 3. Symlinks inside src/ (intra-workspace succeeds; escaping #[path] leaks without LL and closes with LL)
        (crate_a / "src/real_in.rs").write_text("pub fn inside() -> u32 { 7 }\n")
        (crate_a / "src/link_in.rs").symlink_to("real_in.rs")
        (crate_a / "src/link_out.rs").symlink_to(root / "secret_nonutf8.rs")
        (crate_a / "src/lib.rs").write_text("mod link_in;\npub fn f() -> u32 { link_in::inside() }\n")
        assert run_probe(driver, sr, crate_a, ["--crate-type=lib", "--emit=metadata", "--crate-name=crate_a", "src/lib.rs", "-o", str(build_out / "libcrate_a.rmeta")],
                         allowed_dirs=[ws], landlock_ro=[ws, sr], landlock_rw=[build_out])["rc"] == 0
        (crate_a / "src/lib.rs").write_text('#[path = "link_out.rs"]\nmod link_out;\n')
        assert run_probe(driver, sr, crate_a, ["--crate-type=lib", "--emit=metadata", "--crate-name=crate_a", "src/lib.rs", "-o", str(build_out / "libcrate_a.rmeta")],
                         allowed_dirs=[ws])["leaked_stderr"]
        r_sym_ll = run_probe(driver, sr, crate_a, ["--crate-type=lib", "--emit=metadata", "--crate-name=crate_a", "src/lib.rs", "-o", str(build_out / "libcrate_a.rmeta")],
                             allowed_dirs=[ws], landlock_ro=[ws, sr], landlock_rw=[build_out])
        assert r_sym_ll["rc"] != 0 and not r_sym_ll["leaked_stderr"]
        print("[PASS] Intra-workspace symlink ok; escaping symlink leak closed by Landlock")

        # 4. Duplicate `mod a; #[path = "a.rs"] mod b;`
        (crate_a / "src/a.rs").write_text("pub fn val() -> u32 { 9 }\n")
        (crate_a / "src/lib.rs").write_text('mod a;\n#[path = "a.rs"]\nmod b;\npub fn both() -> u32 { a::val() + b::val() }\n')
        r_dup = run_probe(driver, sr, crate_a, ["--crate-type=lib", "--emit=metadata", "--crate-name=crate_a", "src/lib.rs", "-o", str(build_out / "libcrate_a.rmeta")],
                          allowed_dirs=[ws], landlock_ro=[ws, sr], landlock_rw=[build_out])
        assert r_dup["rc"] == 0
        assert sum(1 for l in r_dup["vfl_logs"] if l.startswith("VFL_LOG: READ_FILE path=src/a.rs")) == 2
        print("[PASS] Duplicate mod a; #[path='a.rs'] mod b; succeeds (read_file called twice)")

        # 5. OUT_DIR include_bytes!
        (out_dir / "blob.bin").write_bytes(b"\x01\x02\x03\x04hello")
        (crate_a / "src/lib.rs").write_text('pub const BLOB: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/blob.bin"));\n')
        assert run_probe(driver, sr, crate_a, ["--crate-type=lib", "--emit=metadata", "--crate-name=crate_a", "src/lib.rs", "-o", str(build_out / "libcrate_a.rmeta")],
                         allowed_dirs=[ws, out_dir], landlock_ro=[ws, sr, out_dir], landlock_rw=[build_out], extra_env={"OUT_DIR": str(out_dir)})["rc"] == 0
        assert run_probe(driver, sr, crate_a, ["--crate-type=lib", "--emit=metadata", "--crate-name=crate_a", "src/lib.rs", "-o", str(build_out / "libcrate_a.rmeta")],
                         allowed_dirs=[ws], landlock_ro=[ws, sr], landlock_rw=[build_out], extra_env={"OUT_DIR": str(out_dir)})["rc"] != 0
        print("[PASS] OUT_DIR include_bytes! succeeds when allowlisted and fails closed when omitted")

    print("[PASS] All FileLoader diagnostic leak & Landlock closure probes succeeded.")


if __name__ == "__main__":
    main()
