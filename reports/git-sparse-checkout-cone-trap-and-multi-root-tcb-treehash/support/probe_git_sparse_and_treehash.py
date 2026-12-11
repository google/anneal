#!/usr/bin/env python3
"""Self-contained probe for Git 2.56.1 sparse-checkout (--cone vs --no-cone,
partial clone --filter=blob:none) + Cargo workspace root bleed, and multi-root
canonical TCB tree-hash stability across Merge Queue squash/rebase transitions.
"""
import argparse
import hashlib
import json
import os
import subprocess
import tempfile


def run(cmd, cwd=None, env=None):
    e = os.environ.copy()
    if env:
        e.update(env)
    p = subprocess.run(cmd, cwd=cwd, env=e, capture_output=True, text=True, timeout=60)
    return {"rc": p.returncode, "stdout": p.stdout.strip(), "stderr": p.stderr.strip()}


def git(repo, args, env=None):
    return run(["git", "-C", repo] + args, env=env)


def walk_files(root):
    res = []
    for dp, dns, fns in os.walk(root):
        if ".git" in dns:
            dns.remove(".git")
        for fn in fns:
            res.append(os.path.relpath(os.path.join(dp, fn), root))
    return sorted(res)


def compute_multi_root_tcb_hash(repo, rev, tcb_prefixes):
    p = subprocess.run(
        ["git", "-C", repo, "ls-tree", "-r", "-z", rev],
        capture_output=True,
        timeout=30,
        check=True,
    )
    entries = []
    for rec in p.stdout.split(b"\0"):
        if not rec:
            continue
        meta, path_b = rec.split(b"\t", 1)
        mode_b, _typ_b, oid_b = meta.split(b" ")
        path = path_b.decode("utf-8")
        mode = mode_b.decode("ascii")
        oid = oid_b.decode("ascii")
        matched = any(
            path == pref.rstrip("/") or (pref.endswith("/") and path.startswith(pref))
            for pref in tcb_prefixes
        )
        if matched:
            if mode in ("120000", "160000"):
                raise ValueError(f"forbidden git object mode {mode} at TCB path {path}")
            entries.append((path, mode, oid))
    entries.sort(key=lambda x: x[0])
    h = hashlib.sha256()
    for path, mode, oid in entries:
        h.update(f"{mode} {oid} {path}\0".encode("utf-8"))
    return h.hexdigest(), entries


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cargo", default="cargo")
    args = parser.parse_args()

    with tempfile.TemporaryDirectory() as td:
        git_env = {
            "GIT_AUTHOR_NAME": "Probe",
            "GIT_AUTHOR_EMAIL": "probe@example.com",
            "GIT_COMMITTER_NAME": "Probe",
            "GIT_COMMITTER_EMAIL": "probe@example.com",
        }
        origin = os.path.join(td, "origin.git")
        work = os.path.join(td, "work")
        os.makedirs(work)
        git(work, ["init", "-b", "main"])
        os.makedirs(os.path.join(work, "tcb/src"))
        os.makedirs(os.path.join(work, "non_tcb/src"))
        os.makedirs(os.path.join(work, ".cargo"))
        with open(os.path.join(work, "Cargo.toml"), "w") as f:
            f.write('[workspace]\nresolver = "2"\nmembers = ["non_tcb"]\n')
        with open(os.path.join(work, "rust-toolchain.toml"), "w") as f:
            f.write('[toolchain]\nchannel = "nightly"\n')
        with open(os.path.join(work, ".gitattributes"), "w") as f:
            f.write("*.rs ident\n")
        with open(os.path.join(work, ".cargo/config.toml"), "w") as f:
            f.write('[build]\nrustflags = ["--cfg", "root_dot_cargo_injected"]\n')
        with open(os.path.join(work, "tcb/Cargo.toml"), "w") as f:
            f.write('[package]\nname = "tcb"\nversion = "0.1.0"\nedition = "2024"\n')
        with open(os.path.join(work, "tcb/src/lib.rs"), "w") as f:
            f.write('pub fn id() -> u32 { if cfg!(root_dot_cargo_injected) { 999 } else { 1 } }\n')
        with open(os.path.join(work, "non_tcb/Cargo.toml"), "w") as f:
            f.write('[package]\nname = "non_tcb"\nversion = "0.1.0"\nedition = "2024"\n')
        with open(os.path.join(work, "non_tcb/src/lib.rs"), "w") as f:
            f.write('pub const NON_TCB: &str = "payload";\n')
        git(work, ["add", "."])
        git(work, ["commit", "-m", "init"], env=git_env)
        run(["git", "clone", "--bare", work, origin])
        run(["git", "--git-dir", origin, "config", "uploadpack.allowFilter", "true"])

        cone_dir = os.path.join(td, "sparse_cone")
        run(["git", "clone", "--no-local", "--sparse", f"file://{origin}", cone_dir])
        git(cone_dir, ["sparse-checkout", "set", "--cone", "tcb"])
        cone_files = walk_files(cone_dir)
        cone_cargo = run([args.cargo, "check", "--offline"], cwd=os.path.join(cone_dir, "tcb"))

        nocone_dir = os.path.join(td, "sparse_nocone")
        run(["git", "clone", "--no-local", "--sparse", f"file://{origin}", nocone_dir])
        git(nocone_dir, ["sparse-checkout", "set", "--no-cone", "/tcb/"])
        nocone_files = walk_files(nocone_dir)
        nocone_cargo = run([args.cargo, "check", "--offline"], cwd=os.path.join(nocone_dir, "tcb"))
        nocone_git_show = git(nocone_dir, ["show", "HEAD:non_tcb/src/lib.rs"])

        blobless_dir = os.path.join(td, "sparse_blobless")
        run(["git", "clone", "--no-local", "--filter=blob:none", "--sparse", f"file://{origin}", blobless_dir])
        git(blobless_dir, ["sparse-checkout", "set", "--no-cone", "/tcb/"])
        blobless_files = walk_files(blobless_dir)
        miss = git(blobless_dir, ["rev-list", "--objects", "--all", "--missing=print"])
        missing_blobs = [l for l in miss["stdout"].splitlines() if l.startswith("?")]
        blobless_git_show = git(blobless_dir, ["show", "HEAD:non_tcb/src/lib.rs"])

        tcb_prefixes = ["tcb/", "Cargo.lock", ".github/workflows/tcb-release.yml"]
        r2 = os.path.join(td, "repo2")
        os.makedirs(os.path.join(r2, "tcb/src"))
        os.makedirs(os.path.join(r2, "non_tcb"))
        os.makedirs(os.path.join(r2, ".github/workflows"))
        git(r2, ["init", "-b", "main"])
        with open(os.path.join(r2, "tcb/src/lib.rs"), "w") as f:
            f.write("pub fn gate() -> bool { true }\n")
        with open(os.path.join(r2, "Cargo.lock"), "w") as f:
            f.write("# lock v1\n")
        with open(os.path.join(r2, ".github/workflows/tcb-release.yml"), "w") as f:
            f.write("name: release\n")
        with open(os.path.join(r2, "non_tcb/proof.lean"), "w") as f:
            f.write("theorem p : True := trivial\n")
        git(r2, ["add", "."])
        git(r2, ["commit", "-m", "base"], env=git_env)
        base_sha = git(r2, ["rev-parse", "HEAD"])["stdout"]
        h_base, _ = compute_multi_root_tcb_hash(r2, "HEAD", tcb_prefixes)

        git(r2, ["checkout", "-b", "pr_nontcb", base_sha])
        with open(os.path.join(r2, "non_tcb/proof.lean"), "w") as f:
            f.write("theorem p : True := trivial\ntheorem p2 : True := trivial\n")
        git(r2, ["commit", "-am", "non-tcb proof edit"], env=git_env)
        pr1_sha = git(r2, ["rev-parse", "HEAD"])["stdout"]

        git(r2, ["checkout", "-b", "pr_tcb", base_sha])
        with open(os.path.join(r2, "tcb/src/lib.rs"), "w") as f:
            f.write("pub fn gate() -> bool { 1 + 1 == 2 }\n")
        git(r2, ["commit", "-am", "tcb edit"], env=git_env)
        pr2_sha = git(r2, ["rev-parse", "HEAD"])["stdout"]
        h_pr2_pre, _ = compute_multi_root_tcb_hash(r2, pr2_sha, tcb_prefixes)
        whole_tree_pr2_pre = git(r2, ["rev-parse", f"{pr2_sha}^{{tree}}"])["stdout"]

        git(r2, ["checkout", "main"])
        git(r2, ["merge", "--squash", pr1_sha])
        git(r2, ["commit", "-m", "squash pr1"], env=git_env)
        main_after_pr1 = git(r2, ["rev-parse", "HEAD"])["stdout"]
        h_main_after_pr1, _ = compute_multi_root_tcb_hash(r2, main_after_pr1, tcb_prefixes)

        mt_res = git(r2, ["merge-tree", "--write-tree", main_after_pr1, pr2_sha])
        mq_tree = mt_res["stdout"].splitlines()[0]
        h_pr2_post_mq, _ = compute_multi_root_tcb_hash(r2, mq_tree, tcb_prefixes)

        git(r2, ["checkout", "-b", "pr_symlink", main_after_pr1])
        os.symlink("../non_tcb/proof.lean", os.path.join(r2, "tcb/escape.lean"))
        git(r2, ["add", "tcb/escape.lean"])
        git(r2, ["commit", "-m", "add escaping symlink"], env=git_env)
        raw_subtree_oid_1 = git(r2, ["rev-parse", "HEAD:tcb"])["stdout"]
        try:
            compute_multi_root_tcb_hash(r2, "HEAD", tcb_prefixes)
            sym_rejected = False
        except ValueError as exc:
            sym_rejected = str(exc)

        with open(os.path.join(r2, "non_tcb/proof.lean"), "w") as f:
            f.write("theorem p : False := sorry\n")
        git(r2, ["commit", "-am", "mutate symlink target"], env=git_env)
        raw_subtree_oid_2 = git(r2, ["rev-parse", "HEAD:tcb"])["stdout"]

        out = {
            "sparse_checkout": {
                "cone_materialized_files": cone_files,
                "cone_cargo_check_rc": cone_cargo["rc"],
                "nocone_materialized_files": nocone_files,
                "nocone_cargo_check_rc": nocone_cargo["rc"],
                "nocone_git_show_rc": nocone_git_show["rc"],
                "blobless_materialized_files": blobless_files,
                "blobless_missing_blobs_before_show": len(missing_blobs),
                "blobless_git_show_rc": blobless_git_show["rc"],
            },
            "multi_root_tcb_tree_hash": {
                "h_base": h_base,
                "h_main_after_nontcb_pr1": h_main_after_pr1,
                "invariant_across_nontcb_merge": h_base == h_main_after_pr1,
                "h_pr2_pre_mq": h_pr2_pre,
                "h_pr2_post_mq": h_pr2_post_mq,
                "tcb_hash_invariant_across_mq_rebase": h_pr2_pre == h_pr2_post_mq,
                "whole_tree_changed_across_mq_rebase": whole_tree_pr2_pre != mq_tree,
                "symlink_rejected_by_strict_tcb_hasher": sym_rejected,
                "raw_subtree_oid_unchanged_when_target_mutated": raw_subtree_oid_1 == raw_subtree_oid_2,
            },
        }
        print(json.dumps(out, indent=2))
        assert cone_cargo["rc"] == 101
        assert nocone_cargo["rc"] == 0
        assert nocone_git_show["rc"] == 0
        assert len(missing_blobs) > 0
        assert blobless_git_show["rc"] == 0
        assert h_base == h_main_after_pr1
        assert h_pr2_pre == h_pr2_post_mq
        assert whole_tree_pr2_pre != mq_tree
        assert bool(sym_rejected)
        assert raw_subtree_oid_1 == raw_subtree_oid_2


if __name__ == "__main__":
    main()
