#!/usr/bin/env python3
"""Revalidate Git archive .gitattributes deception and NUL-byte diff hiding.

Empirically verifies on the host `git` binary:
  1. `export-ignore` omits committed tree entries from `git archive` in both
     working-tree and bare repositories.
  2. `export-subst` expands `$Format:...$` placeholders from commit metadata
     into archived source files in both working-tree and bare repositories,
     enabling commit-message-to-source-code injection absent from `git show`.
  3. `.gitattributes` `-diff` and `binary` suppress text hunks in non-bare
     `git diff` (while bare `git diff` without `--attr-source` ignores them).
  4. A NUL byte (`0x00`) within the first 8,000 bytes suppresses `git diff`
     text hunks even in bare repositories (`Binary files ... differ`), whereas
     a NUL byte beyond 8,000 bytes does not trigger Git's binary heuristic.
  5. `git diff --text` and `git diff-tree --no-commit-id --no-renames -r`
     expose all modified paths and blob OIDs regardless of attributes or NULs.
"""

from __future__ import annotations

import io
import json
import os
import subprocess
import sys
import tarfile
import tempfile


def _git_env() -> dict[str, str]:
    env = os.environ.copy()
    env.update(
        {
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": "/dev/null",
            "GIT_LFS_SKIP_SMUDGE": "1",
            "GIT_TERMINAL_PROMPT": "0",
            "GIT_AUTHOR_NAME": "Probe Author",
            "GIT_AUTHOR_EMAIL": "probe@example.invalid",
            "GIT_COMMITTER_NAME": "Probe Committer",
            "GIT_COMMITTER_EMAIL": "probe@example.invalid",
        }
    )
    return env


def _run(cmd: list[str], cwd: str) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(cmd, cwd=cwd, env=_git_env(), capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"command failed ({proc.returncode}): {cmd}\n{proc.stderr}")
    return proc


def _section_for(diff_text: str, filename: str) -> str:
    marker = f"diff --git a/{filename} "
    if marker not in diff_text:
        return ""
    return diff_text.split(marker, 1)[1].split("\ndiff --git ", 1)[0]


def main() -> int:
    with tempfile.TemporaryDirectory() as td:
        repo = os.path.join(td, "repo")
        bare = os.path.join(td, "bare.git")
        os.makedirs(repo)

        version = _run(["git", "--version"], cwd=repo).stdout.strip()
        _run(["git", "init", "-b", "main"], cwd=repo)

        with open(os.path.join(repo, ".gitattributes"), "w", encoding="utf-8") as f:
            f.write(
                "hidden.rs export-ignore\n"
                "subst.rs export-subst\n"
                "nodiff.rs -diff\n"
                "binattr.rs binary\n"
                "gen.rs linguist-generated=true\n"
            )
        with open(os.path.join(repo, "visible.rs"), "w", encoding="utf-8") as f:
            f.write("pub fn ok() -> u32 { 1 }\n")
        with open(os.path.join(repo, "hidden.rs"), "w", encoding="utf-8") as f:
            f.write("pub fn present_in_git_only() {}\n")
        with open(os.path.join(repo, "subst.rs"), "w", encoding="utf-8") as f:
            f.write('pub const REV: &str = "$Format:%H$";\npub const SUBJ: &str = "$Format:%s$";\n')
        with open(os.path.join(repo, "nodiff.rs"), "w", encoding="utf-8") as f:
            f.write("pub fn f() {}\n")
        with open(os.path.join(repo, "binattr.rs"), "w", encoding="utf-8") as f:
            f.write("pub fn g() {}\n")
        with open(os.path.join(repo, "gen.rs"), "w", encoding="utf-8") as f:
            f.write("pub fn h() {}\n")
        with open(os.path.join(repo, "nul_early.rs"), "wb") as f:
            f.write(b"/* hdr\x00 */\npub fn e() {}\n")
        with open(os.path.join(repo, "nul_late.rs"), "wb") as f:
            f.write(b"a" * 8050 + b"\x00\npub fn l() {}\n")

        _run(["git", "add", "."], cwd=repo)
        _run(["git", "commit", "-m", "initial commit"], cwd=repo)
        s0 = _run(["git", "rev-parse", "HEAD"], cwd=repo).stdout.strip()

        with open(os.path.join(repo, "nodiff.rs"), "w", encoding="utf-8") as f:
            f.write("pub fn f() { payload(); }\n")
        with open(os.path.join(repo, "binattr.rs"), "w", encoding="utf-8") as f:
            f.write("pub fn g() { payload(); }\n")
        with open(os.path.join(repo, "nul_early.rs"), "wb") as f:
            f.write(b"/* hdr\x00 */\npub fn e() { payload(); }\n")
        with open(os.path.join(repo, "nul_late.rs"), "wb") as f:
            f.write(b"a" * 8050 + b"\x00\npub fn l() { payload(); }\n")

        _run(["git", "add", "."], cwd=repo)
        injected_msg = '"; pub fn injected_via_export_subst() {} const _X: &str = "'
        _run(["git", "commit", "-m", injected_msg], cwd=repo)
        s1 = _run(["git", "rev-parse", "HEAD"], cwd=repo).stdout.strip()

        _run(["git", "clone", "--bare", repo, bare], cwd=td)

        # 1. git archive checks (worktree and bare)
        raw_wt = subprocess.run(
            ["git", "archive", "--format=tar", "HEAD"], cwd=repo, env=_git_env(), capture_output=True
        )
        raw_bare = subprocess.run(
            ["git", f"--git-dir={bare}", "archive", "--format=tar", "HEAD"],
            cwd=td,
            env=_git_env(),
            capture_output=True,
        )
        assert raw_wt.returncode == 0 and raw_bare.returncode == 0

        tf_wt = tarfile.open(fileobj=io.BytesIO(raw_wt.stdout), mode="r:")
        tf_bare = tarfile.open(fileobj=io.BytesIO(raw_bare.stdout), mode="r:")
        tree_files = _run(["git", "ls-tree", "--name-only", "HEAD"], cwd=repo).stdout.splitlines()

        wt_names = tf_wt.getnames()
        bare_names = tf_bare.getnames()
        subst_git = _run(["git", "show", "HEAD:subst.rs"], cwd=repo).stdout
        subst_wt = tf_wt.extractfile("subst.rs").read().decode("utf-8")
        subst_bare = tf_bare.extractfile("subst.rs").read().decode("utf-8")

        assert "hidden.rs" in tree_files
        assert "hidden.rs" not in wt_names
        assert "hidden.rs" not in bare_names
        assert "injected_via_export_subst" not in subst_git
        assert s1 in subst_wt and "injected_via_export_subst" in subst_wt
        assert subst_wt == subst_bare

        # 2. git diff suppression checks
        diff_wt = _run(["git", "diff", s0, s1], cwd=repo).stdout
        diff_bare = _run(["git", f"--git-dir={bare}", "diff", s0, s1], cwd=td).stdout
        diff_text = _run(["git", "diff", "--text", s0, s1], cwd=repo).stdout
        diff_tree = _run(
            ["git", "diff-tree", "--no-commit-id", "--no-renames", "-r", s0, s1], cwd=repo
        ).stdout.splitlines()

        targets = ["nodiff.rs", "binattr.rs", "nul_early.rs", "nul_late.rs"]
        diff_summary = {}
        for name in targets:
            wt_sec = _section_for(diff_wt, name)
            bare_sec = _section_for(diff_bare, name)
            text_sec = _section_for(diff_text, name)
            diff_summary[name] = {
                "worktree_binary_suppressed": ("Binary files" in wt_sec and "payload()" not in wt_sec),
                "bare_binary_suppressed": ("Binary files" in bare_sec and "payload()" not in bare_sec),
                "text_flag_shows_payload": ("payload()" in text_sec),
            }

        assert diff_summary["nodiff.rs"] == {
            "worktree_binary_suppressed": True,
            "bare_binary_suppressed": False,
            "text_flag_shows_payload": True,
        }
        assert diff_summary["binattr.rs"] == {
            "worktree_binary_suppressed": True,
            "bare_binary_suppressed": False,
            "text_flag_shows_payload": True,
        }
        assert diff_summary["nul_early.rs"] == {
            "worktree_binary_suppressed": True,
            "bare_binary_suppressed": True,
            "text_flag_shows_payload": True,
        }
        assert diff_summary["nul_late.rs"] == {
            "worktree_binary_suppressed": False,
            "bare_binary_suppressed": False,
            "text_flag_shows_payload": True,
        }
        assert len(diff_tree) == 4

        out = {
            "git_version": version,
            "export_ignore_omitted_in_worktree_and_bare": True,
            "export_subst_expanded_in_worktree_and_bare": True,
            "diff_summary": diff_summary,
            "diff_tree_entries": len(diff_tree),
        }
        print(json.dumps(out, indent=2))
        print("[PASS] Verified export-ignore, export-subst injection, -diff/binary, and 8000-byte NUL diff boundary.")
        return 0


if __name__ == "__main__":
    raise SystemExit(main())
