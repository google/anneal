#!/usr/bin/env python3
"""Standalone Zone-2 reproducible probe for vendored .cargo/config.toml isolation and offline TCB correspondence."""

import argparse
import hashlib
import io
import json
import os
import shutil
import subprocess
import tarfile
import tempfile
import time
from pathlib import Path

STABLE_TC = "1.100.0-x86_64-unknown-linux-gnu"
NIGHTLY_TC = "nightly-2026-11-25-x86_64-unknown-linux-gnu"
TOOLCHAINS = Path.home() / ".rustup/toolchains"
RUSTC = TOOLCHAINS / STABLE_TC / "bin/rustc"
CARGO = TOOLCHAINS / STABLE_TC / "bin/cargo"

def run_cmd(cmd, cwd=None, env=None):
    t0 = time.monotonic()
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    return {"rc": p.returncode, "ms": round((time.monotonic() - t0) * 1000, 1), "stderr": p.stderr.strip()[:600]}

def probe_zerocopy(work: Path, zc_dir: Path) -> dict:
    empty_cfg = work / "empty.toml"
    empty_cfg.write_text("# empty\n")
    vendor_cfg = work / "vendor_only.toml"
    vendor_cfg.write_text('[source.crates-io]\nreplace-with = "vendored-sources"\n[source.vendored-sources]\ndirectory = "vendor"\n')
    ch = work / "cargo_home"
    fh = work / "fake_home"
    ch.mkdir()
    fh.mkdir()
    base_env = {"PATH": "/usr/bin:/bin", "HOME": str(fh), "CARGO_HOME": str(ch), "RUSTC": str(RUSTC), "CARGO_INCREMENTAL": "0", "TMPDIR": "/tmp"}

    res = {}
    td1 = work / "td_intact"
    res["intact"] = run_cmd([str(CARGO), "check", "--offline", "--locked", "--lib", "--features", "derive"], cwd=zc_dir, env=base_env | {"CARGO_TARGET_DIR": str(td1)})
    td2 = work / "td_empty"
    res["masked"] = run_cmd(["bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp", "--bind", str(work), str(work), "--ro-bind", str(empty_cfg), str(zc_dir / ".cargo/config.toml"), str(CARGO), "check", "--offline", "--locked", "--lib", "--features", "derive"], cwd=zc_dir, env=base_env | {"CARGO_TARGET_DIR": str(td2)})
    td3 = work / "td_vendor"
    res["vendor_only"] = run_cmd(["bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp", "--bind", str(work), str(work), "--ro-bind", str(vendor_cfg), str(zc_dir / ".cargo/config.toml"), str(CARGO), "check", "--offline", "--locked", "--lib", "--features", "derive"], cwd=zc_dir, env=base_env | {"CARGO_TARGET_DIR": str(td3)})
    return res

def canonical_tcb_tree_hash(repo: Path, commit: str, prefixes: list[str]) -> tuple[str, dict[str, bytes]]:
    env = {"PATH": "/usr/bin:/bin", "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_LITERAL_PATHSPECS": "1"}
    raw = subprocess.check_output(["git", "-C", str(repo), "ls-tree", "-r", "-z", commit, "--"] + prefixes, env=env)
    entries = []
    seen_lower = set()
    for rec in raw.split(b"\x00"):
        if not rec:
            continue
        meta, path_b = rec.split(b"\t", 1)
        mode_s, typ_s, oid_s = meta.decode("ascii").split(" ")
        path_s = path_b.decode("utf-8")
        if mode_s == "120000":
            raise ValueError(f"SYMLINK_IN_TCB: {path_s}")
        if mode_s == "160000" or typ_s == "commit":
            raise ValueError(f"GITLINK_IN_TCB: {path_s}")
        if typ_s != "blob":
            raise ValueError(f"NON_BLOB_IN_TCB: {path_s}")
        if path_s.lower() in seen_lower:
            raise ValueError(f"CASE_COLLISION: {path_s}")
        seen_lower.add(path_s.lower())
        entries.append((path_s, mode_s, oid_s))
    entries.sort(key=lambda x: x[0])

    inp = "".join(f"{oid}\n" for _, _, oid in entries).encode("ascii")
    p = subprocess.Popen(["git", "-C", str(repo), "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=env)
    out_bytes, _ = p.communicate(inp)
    assert p.returncode == 0
    stream = io.BytesIO(out_bytes)
    h = hashlib.sha256()
    blobs: dict[str, bytes] = {}
    for path_s, mode_s, oid_s in entries:
        hdr = stream.readline().decode("ascii").rstrip("\n")
        parts = hdr.split(" ")
        assert parts[0] == oid_s and parts[1] == "blob"
        data = stream.read(int(parts[2]))
        assert stream.read(1) == b"\n"
        h.update(f"{mode_s} {path_s} {hashlib.sha256(data).hexdigest()}\n".encode("utf-8"))
        blobs[path_s] = data
    return h.hexdigest(), blobs

def verify_offline_tcb_inventory(repo: Path, commit: str, prefixes: list[str], crate_path: Path, crate_prefix: str, binary_path: Path, audit_log_path: Path) -> tuple[bool, str, float]:
    t0 = time.monotonic()
    try:
        h_tcb, tcb_blobs = canonical_tcb_tree_hash(repo, commit, prefixes)
        audit = json.loads(audit_log_path.read_text())
        if audit.get("tcb_tree_sha256") != h_tcb:
            raise ValueError("AUDIT_LOG_TREE_HASH_MISMATCH")
        actual_bin_sha = hashlib.sha256(binary_path.read_bytes()).hexdigest()
        if audit.get("binary_sha256") != actual_bin_sha:
            raise ValueError("AUDIT_LOG_BIN_HASH_MISMATCH")

        prefix = None
        tar_files: dict[str, bytes] = {}
        with tarfile.open(crate_path, "r:gz") as tf:
            for m in tf.getmembers():
                if m.issym() or m.islnk() or not m.isfile():
                    raise ValueError(f"TAR_NON_REGULAR_MEMBER: {m.name}")
                parts = m.name.split("/", 1)
                if len(parts) != 2:
                    raise ValueError(f"TAR_BAD_ROOT: {m.name}")
                prefix = parts[0] if prefix is None else prefix
                if parts[0] != prefix:
                    raise ValueError("TAR_MIXED_ROOT")
                rel = parts[1]
                if rel in tar_files:
                    raise ValueError(f"TAR_DUPLICATE_MEMBER: {rel}")
                tar_files[rel] = tf.extractfile(m).read()

        if "Cargo.lock" not in tar_files:
            raise ValueError("CRATE_MISSING_CARGO_LOCK")
        if ".cargo_vcs_info.json" not in tar_files:
            raise ValueError("CRATE_MISSING_VCS_INFO")
        vcs_info = json.loads(tar_files[".cargo_vcs_info.json"].decode("utf-8"))
        if vcs_info.get("git", {}).get("sha1") != commit:
            raise ValueError("CRATE_VCS_SHA_MISMATCH")
        if vcs_info.get("dirty"):
            raise ValueError("CRATE_VCS_DIRTY")
        if "Cargo.toml.orig" not in tar_files:
            raise ValueError("CRATE_MISSING_CARGO_TOML_ORIG")

        git_sub = {k[len(crate_prefix) + 1:]: v for k, v in tcb_blobs.items() if k.startswith(crate_prefix + "/")}
        if tar_files["Cargo.toml.orig"] != git_sub.get("Cargo.toml"):
            raise ValueError("CARGO_TOML_ORIG_MISMATCH")
        if "[workspace]" not in git_sub["Cargo.toml"].decode("utf-8"):
            raise ValueError("TCB_CARGO_TOML_MISSING_STANDALONE_WORKSPACE")
        for rel, data in tar_files.items():
            if rel in {"Cargo.toml", ".cargo_vcs_info.json", "Cargo.toml.orig"}:
                continue
            if rel not in git_sub:
                raise ValueError(f"CRATE_UNTRACKED_OR_OUTSIDE_FILE: {rel}")
            if data != git_sub[rel]:
                raise ValueError(f"CRATE_BLOB_MISMATCH: {rel}")
        for rel in git_sub:
            if rel != "Cargo.toml" and rel not in tar_files:
                raise ValueError(f"CRATE_MISSING_GIT_FILE: {rel}")
        return True, f"VERIFIED(h_tcb={h_tcb[:12]})", round((time.monotonic() - t0) * 1000, 2)
    except Exception as e:
        return False, str(e), round((time.monotonic() - t0) * 1000, 2)

def probe_audit(work: Path) -> dict:
    w = work / "audit_repo"
    (w / "tcb/src").mkdir(parents=True)
    (w / "non_tcb/src").mkdir(parents=True)
    git_env = {
        "PATH": "/usr/bin:/bin",
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": "/dev/null",
        "GIT_AUTHOR_NAME": "Test",
        "GIT_AUTHOR_EMAIL": "test@example.com",
        "GIT_COMMITTER_NAME": "Test",
        "GIT_COMMITTER_EMAIL": "test@example.com",
    }
    subprocess.run(["git", "init", "--ref-format=files", "-b", "main", str(w)], env=git_env, check=True, capture_output=True)
    (w / "tcb/Cargo.toml").write_text('[workspace]\n\n[package]\nname = "tcb_gate"\nversion = "0.1.0"\nedition = "2024"\n')
    (w / "tcb/src/main.rs").write_text('fn main() { println!("TCB_OK"); }\n')
    (w / "tcb/pins.lock.json").write_text('{"rustc":"1.100.0"}\n')
    (w / "non_tcb/Cargo.toml").write_text('[workspace]\n\n[package]\nname = "non_tcb"\nversion = "0.1.0"\nedition = "2024"\n')
    (w / "non_tcb/src/lib.rs").write_text("pub fn v() -> u32 { 1 }\n")

    fh = work / "audit_home"
    fh.mkdir(exist_ok=True)
    b_env = {"PATH": "/usr/bin:/bin", "HOME": str(fh), "RUSTC": str(RUSTC), "CARGO_INCREMENTAL": "0"}
    subprocess.run([str(CARGO), "generate-lockfile", "--offline"], cwd=w / "tcb", env=b_env, check=True)
    subprocess.run(["git", "-C", str(w), "add", "tcb", "non_tcb"], env=git_env, check=True)
    subprocess.run(["git", "-C", str(w), "commit", "-m", "init"], env=git_env, check=True, capture_output=True)
    c1 = subprocess.check_output(["git", "-C", str(w), "rev-parse", "HEAD"], text=True).strip()

    (w / "non_tcb/src/lib.rs").write_text("pub fn v() -> u32 { 2 }\n")
    subprocess.run(["git", "-C", str(w), "add", "non_tcb/src/lib.rs"], env=git_env, check=True)
    subprocess.run(["git", "-C", str(w), "commit", "-m", "churn"], env=git_env, check=True, capture_output=True)
    c2 = subprocess.check_output(["git", "-C", str(w), "rev-parse", "HEAD"], text=True).strip()

    h_c1, _ = canonical_tcb_tree_hash(w, c1, ["tcb"])
    h_c2, _ = canonical_tcb_tree_hash(w, c2, ["tcb"])
    subprocess.run([str(CARGO), "build", "--release", "--locked", "--offline"], cwd=w / "tcb", env=b_env, check=True)
    bin_c2 = w / "tcb/target/release/tcb_gate"
    bin_sha = hashlib.sha256(bin_c2.read_bytes()).hexdigest()
    subprocess.run([str(CARGO), "package", "--offline", "--locked", "--no-verify", "--allow-dirty"], cwd=w / "tcb", env=b_env, check=True)
    crate_c2 = w / "tcb/target/package/tcb_gate-0.1.0.crate"

    audit_clean = work / "audit_clean.json"
    audit_clean.write_text(json.dumps({"tcb_tree_sha256": h_c2, "binary_sha256": bin_sha}))
    cases = {}
    ok, msg, ms = verify_offline_tcb_inventory(w, c2, ["tcb"], crate_c2, "tcb", bin_c2, audit_clean)
    cases["clean_pass_across_non_tcb_churn"] = {"ok": ok, "h_c1_eq_h_c2": h_c1 == h_c2, "msg": msg, "ms": ms}

    audit_bad = work / "audit_bad.json"
    audit_bad.write_text(json.dumps({"tcb_tree_sha256": "0" * 64, "binary_sha256": bin_sha}))
    cases["neg_forged_audit_log_tree_hash"] = dict(zip(["ok", "msg", "ms"], verify_offline_tcb_inventory(w, c2, ["tcb"], crate_c2, "tcb", bin_c2, audit_bad)))

    subprocess.run([str(CARGO), "package", "--offline", "--locked", "--no-verify", "--allow-dirty", "--exclude-lockfile"], cwd=w / "tcb", env=b_env, check=True)
    crate_nolock = work / "nolock.crate"
    shutil.copy2(crate_c2, crate_nolock)
    subprocess.run([str(CARGO), "package", "--offline", "--locked", "--no-verify", "--allow-dirty"], cwd=w / "tcb", env=b_env, check=True)
    cases["neg_exclude_lockfile_crate"] = dict(zip(["ok", "msg", "ms"], verify_offline_tcb_inventory(w, c2, ["tcb"], crate_nolock, "tcb", bin_c2, audit_clean)))

    crate_extra = work / "extra.crate"
    with tarfile.open(crate_c2, "r:gz") as tin, tarfile.open(crate_extra, "w:gz") as tout:
        for m in tin.getmembers():
            tout.addfile(m, tin.extractfile(m))
        ti = tarfile.TarInfo("tcb_gate-0.1.0/build.rs")
        pl = b'fn main() {}\n'
        ti.size = len(pl)
        tout.addfile(ti, io.BytesIO(pl))
    cases["neg_extra_build_rs_in_crate"] = dict(zip(["ok", "msg", "ms"], verify_offline_tcb_inventory(w, c2, ["tcb"], crate_extra, "tcb", bin_c2, audit_clean)))
    cases["neg_vcs_info_commit_mismatch"] = dict(zip(["ok", "msg", "ms"], verify_offline_tcb_inventory(w, c1, ["tcb"], crate_c2, "tcb", bin_c2, audit_clean)))

    os.symlink("../non_tcb/src/lib.rs", w / "tcb/src/escape.rs")
    subprocess.run(["git", "-C", str(w), "add", "tcb/src/escape.rs"], env=git_env, check=True)
    subprocess.run(["git", "-C", str(w), "commit", "-m", "sym"], env=git_env, check=True, capture_output=True)
    c3 = subprocess.check_output(["git", "-C", str(w), "rev-parse", "HEAD"], text=True).strip()
    cases["neg_symlink_escape_in_git_tcb"] = dict(zip(["ok", "msg", "ms"], verify_offline_tcb_inventory(w, c3, ["tcb"], crate_c2, "tcb", bin_c2, audit_clean)))

    w2 = work / "shared_ws_repo"
    (w2 / "tcb/src").mkdir(parents=True)
    subprocess.run(["git", "init", "--ref-format=files", "-b", "main", str(w2)], env=git_env, check=True, capture_output=True)
    (w2 / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["tcb"]\n[workspace.package]\nversion = "0.1.0"\n')
    (w2 / "tcb/Cargo.toml").write_text('[package]\nname = "tcb_shared"\nversion.workspace = true\nedition = "2024"\n')
    (w2 / "tcb/src/main.rs").write_text("fn main() {}\n")
    subprocess.run(["git", "-C", str(w2), "add", "."], env=git_env, check=True)
    subprocess.run(["git", "-C", str(w2), "commit", "-m", "shared ws"], env=git_env, check=True, capture_output=True)
    c_sh = subprocess.check_output(["git", "-C", str(w2), "rev-parse", "HEAD"], text=True).strip()
    subprocess.run([str(CARGO), "package", "--offline", "--no-verify", "--allow-dirty"], cwd=w2 / "tcb", env=b_env, check=True)
    crate_sh = w2 / "target/package/tcb_shared-0.1.0.crate"
    h_sh, _ = canonical_tcb_tree_hash(w2, c_sh, ["tcb"])
    audit_sh = work / "audit_sh.json"
    audit_sh.write_text(json.dumps({"tcb_tree_sha256": h_sh, "binary_sha256": bin_sha}))
    cases["neg_shared_workspace_missing_standalone_ws"] = dict(zip(["ok", "msg", "ms"], verify_offline_tcb_inventory(w2, c_sh, ["tcb"], crate_sh, "tcb", bin_c2, audit_sh)))
    return cases

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", choices=["all", "zerocopy", "audit"], default="audit")
    ap.add_argument("--zerocopy-dir", type=Path, default=None)
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="probe_zc_audit_") as td:
        work = Path(td)
        out = {}
        if args.part in ("all", "audit"):
            out["audit"] = probe_audit(work)
        if args.part in ("all", "zerocopy") and args.zerocopy_dir is not None:
            out["zerocopy"] = probe_zerocopy(work, args.zerocopy_dir)
        print(json.dumps(out, indent=2))

if __name__ == "__main__":
    main()
