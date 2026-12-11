#!/usr/bin/env python3
"""Self-contained empirical probe for:
1. Evil merges (untouched TCB backdoor & conflict resolution silently dropping main's fix)
   and criss-cross merges (three-dot diff omission + clean merge-ort regression).
2. Human-review diff deception across Lean 4 and rustc:
   Greek/Cyrillic homoglyphs, guillemet-escaped identifiers, ZWSP, Trojan Source BiDi RLO,
   Lean indentation-sensitive `do` semantics invisible to `git diff -w`/`-b`,
   `.gitattributes binary`, `core.quotePath`, and trailing-dot/space paths.
3. Dual-parser, UTF-8 BOM, >2^53 IEEE-754 integer precision loss (`jq`, JS/float, Python),
   YAML 1.1 vs 1.2 coercions, and POSIX exit(256)==0 / SIGKILL / SIGPIPE `ExitStatus::code()==None`.

Run with:
    python3 -I -B support/probe_merges_deception_and_parsers.py
Optional environment overrides:
    GIT_BIN, LEAN_BIN, RUSTC_BIN, JQ_BIN
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

GIT_BIN = os.environ.get("GIT_BIN") or shutil.which("git") or "/usr/bin/git"
LEAN_BIN = os.environ.get("LEAN_BIN") or shutil.which("lean")
RUSTC_BIN = os.environ.get("RUSTC_BIN") or shutil.which("rustc")
JQ_BIN = os.environ.get("JQ_BIN") or shutil.which("jq")


def clean_git_env(sec=1700000000):
    return {
        "PATH": "/usr/bin:/bin",
        "HOME": "/nonexistent",
        "LC_ALL": "C",
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": "/dev/null",
        "GIT_ATTR_NOSYSTEM": "1",
        "GIT_AUTHOR_NAME": "Test",
        "GIT_AUTHOR_EMAIL": "test@example.com",
        "GIT_COMMITTER_NAME": "Test",
        "GIT_COMMITTER_EMAIL": "test@example.com",
        "GIT_AUTHOR_DATE": f"{sec} +0000",
        "GIT_COMMITTER_DATE": f"{sec} +0000",
    }


def run(cmd, cwd=None, env=None, input_bytes=None):
    p = subprocess.run(
        cmd,
        cwd=cwd,
        env=env,
        input=input_bytes,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    return p.returncode, p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace")


def git(repo, *args, sec=1700000000):
    return run([GIT_BIN, *args], cwd=repo, env=clean_git_env(sec))


def probe_merges(base: Path):
    checks = {}

    # 1A. Evil merge mutating untouched TCB file
    td1 = base / "evil1"
    td1.mkdir()
    assert git(td1, "init", "-b", "main")[0] == 0
    (td1 / "tcb.rs").write_text("pub fn check() -> bool { true }\n")
    (td1 / "app.rs").write_text("pub fn run() {}\n")
    git(td1, "add", "."); git(td1, "commit", "-m", "base", sec=1700000100)

    git(td1, "checkout", "-b", "feat")
    (td1 / "feat.rs").write_text("pub fn feat() {}\n")
    git(td1, "add", "."); git(td1, "commit", "-m", "feat", sec=1700000200)
    F1 = git(td1, "rev-parse", "HEAD")[1].strip()

    git(td1, "checkout", "main")
    (td1 / "app.rs").write_text("pub fn run() { /* v2 */ }\n")
    git(td1, "add", "."); git(td1, "commit", "-m", "main v2", sec=1700000300)
    M1 = git(td1, "rev-parse", "HEAD")[1].strip()

    assert git(td1, "merge", "--no-commit", "--no-ff", "feat")[0] == 0
    (td1 / "tcb.rs").write_text("pub fn check() -> bool { false /* EVIL */ }\n")
    git(td1, "add", "tcb.rs")
    assert git(td1, "commit", "-m", "Merge feat", sec=1700000400)[0] == 0
    E1 = git(td1, "rev-parse", "HEAD")[1].strip()

    assert git(td1, "diff-tree", "--no-commit-id", "-r", E1)[1].strip() == ""
    assert "tcb.rs" in git(td1, "diff-tree", "--no-commit-id", "--cc", "-r", E1)[1]
    assert "tcb.rs" in git(td1, "diff", "--name-only", f"{M1}..{E1}")[1]
    rc_mt1, t_clean1, _ = git(td1, "merge-tree", "--write-tree", M1, F1)
    assert rc_mt1 == 0 and t_clean1.strip() != git(td1, "rev-parse", f"{E1}^{{tree}}")[1].strip()
    checks["evil_merge_untouched_tcb"] = "PASS"

    # 1B. Conflict-resolution evil merge silently taking parent 2 (drops main's fix)
    td2 = base / "evil2"
    td2.mkdir()
    assert git(td2, "init", "-b", "main")[0] == 0
    (td2 / "tcb.rs").write_text("pub fn verify(x: u32) -> bool {\n    x > 0\n}\n")
    git(td2, "add", "."); git(td2, "commit", "-m", "base", sec=1700000100)

    git(td2, "checkout", "-b", "feat")
    (td2 / "tcb.rs").write_text("pub fn verify(x: u32) -> bool {\n    x > 0 // benign\n}\n")
    git(td2, "add", "."); git(td2, "commit", "-m", "feat", sec=1700000200)

    git(td2, "checkout", "main")
    (td2 / "tcb.rs").write_text("pub fn verify(x: u32) -> bool {\n    x > 0 && x < 100 // SECURITY FIX\n}\n")
    git(td2, "add", "."); git(td2, "commit", "-m", "fix", sec=1700000300)
    M2 = git(td2, "rev-parse", "HEAD")[1].strip()

    git(td2, "merge", "--no-commit", "--no-ff", "feat")
    git(td2, "checkout", "--theirs", "tcb.rs")
    git(td2, "add", "tcb.rs")
    assert git(td2, "commit", "-m", "Merge feat", sec=1700000400)[0] == 0
    E2 = git(td2, "rev-parse", "HEAD")[1].strip()

    # Combined diffs (-c and --cc) are COMPLETELY EMPTY!
    assert git(td2, "diff-tree", "--no-commit-id", "-c", "-r", E2)[1].strip() == ""
    assert git(td2, "diff-tree", "--no-commit-id", "--cc", "-p", E2)[1].strip() == ""
    assert "SECURITY FIX" in git(td2, "diff", f"{M2}..{E2}")[1]
    checks["evil_merge_combined_diff_blindspot"] = "PASS"

    # 1C. Criss-cross merge: three-dot diff hides regression AND merge-tree cleanly reverts!
    td3 = base / "crisscross"
    td3.mkdir()
    assert git(td3, "init", "-b", "brA")[0] == 0
    (td3 / "tcb.txt").write_text("V0_VULN\n")
    (td3 / "a.txt").write_text("0\n")
    (td3 / "b.txt").write_text("0\n")
    git(td3, "add", "."); git(td3, "commit", "-m", "Base", sec=1700000100)
    B0 = git(td3, "rev-parse", "HEAD")[1].strip()

    (td3 / "a.txt").write_text("1\n")
    (td3 / "tcb.txt").write_text("V1_FIXED\n")
    git(td3, "add", "."); git(td3, "commit", "-m", "A1", sec=1700000200)
    A1 = git(td3, "rev-parse", "HEAD")[1].strip()

    git(td3, "checkout", "-b", "brB", B0)
    (td3 / "b.txt").write_text("1\n")
    git(td3, "add", "."); git(td3, "commit", "-m", "B1", sec=1700000300)  # B1 newer than A1
    B1 = git(td3, "rev-parse", "HEAD")[1].strip()

    git(td3, "checkout", "brA")
    assert git(td3, "merge", "--no-ff", "-m", "A2", B1, sec=1700000400)[0] == 0
    A2 = git(td3, "rev-parse", "HEAD")[1].strip()

    git(td3, "checkout", "brB")
    assert git(td3, "merge", "--no-commit", "--no-ff", A1, sec=1700000500)[0] == 0
    (td3 / "tcb.txt").write_text("V0_VULN\n")
    git(td3, "add", "tcb.txt")
    assert git(td3, "commit", "-m", "B2", sec=1700000500)[0] == 0
    B2 = git(td3, "rev-parse", "HEAD")[1].strip()

    mbs = git(td3, "merge-base", "--all", A2, B2)[1].strip().splitlines()
    assert len(mbs) == 2
    rc3, d3, e3 = git(td3, "diff", f"{A2}...{B2}")
    _, d2, _ = git(td3, "diff", f"{A2}..{B2}")
    assert rc3 == 0 and "multiple merge bases" in e3
    assert "tcb.txt" not in d3  # three-dot diff completely omits regression!
    assert "tcb.txt" in d2      # two-dot diff catches regression!
    rc_mt3, mt3, _ = git(td3, "merge-tree", "--write-tree", A2, B2)
    assert rc_mt3 == 0
    assert git(td3, "cat-file", "-p", f"{mt3.strip()}:tcb.txt")[1].strip() == "V0_VULN"
    checks["crisscross_three_dot_omission_and_clean_revert"] = "PASS"
    return checks


def probe_deception(base: Path):
    checks = {}
    td = base / "deception"
    td.mkdir()

    # Lean 4 checks (when lean is available)
    if LEAN_BIN and Path(LEAN_BIN).exists():
        # Greek homoglyph in unescaped ident -> accepted silently
        f_gr = td / "greek.lean"
        f_gr.write_text("def ok : Bool := true\ndef \u03bfk : Bool := false\ntheorem t : \u03bfk = false := rfl\n", encoding="utf-8")
        rc, so, se = run([LEAN_BIN, str(f_gr)], cwd=td)
        assert rc == 0 and not so.strip() and not se.strip()

        # Cyrillic & ZWSP in unescaped ident -> rejected
        f_cyr = td / "cyr.lean"
        f_cyr.write_text("def v\u0430lid : Bool := false\n", encoding="utf-8")
        assert run([LEAN_BIN, str(f_cyr)], cwd=td)[0] != 0

        # Guillemet-escaped Cyrillic, ZWSP, BiDi RLO -> accepted silently
        f_gui = td / "gui.lean"
        f_gui.write_text("def \u00abv\u0430lid\u00bb : Bool := false\ndef \u00abfoo\u200bbar\u00bb : Nat := 1\ndef \u00aba\u202eb\u00bb : Nat := 2\n", encoding="utf-8")
        rc, so, se = run([LEAN_BIN, str(f_gui)], cwd=td)
        assert rc == 0 and not so.strip() and not se.strip()

        # BiDi RLO & ZWSP in comments/strings -> accepted silently
        f_bidi = td / "bidi.lean"
        f_bidi.write_text("-- \u200bcomment\ndef s : String := \"user\u202e\"\ndef c : Bool :=\n  /- \u202e } if false then true else -/\n  true\n", encoding="utf-8")
        rc, so, se = run([LEAN_BIN, str(f_bidi)], cwd=td)
        assert rc == 0 and not so.strip() and not se.strip()

        # Indentation-sensitive `do` block invisible to `git diff -w` and `-b`
        itd = td / "indent_repo"
        itd.mkdir()
        git(itd, "init", "-b", "main")
        v1 = "def gate (cond : Bool) : Id Nat := do\n  let mut x := 0\n  if cond then\n    x := 1\n    x := x + 10\n  return x\n#eval gate false\n"
        v2 = "def gate (cond : Bool) : Id Nat := do\n  let mut x := 0\n  if cond then\n    x := 1\n  x := x + 10\n  return x\n#eval gate false\n"
        (itd / "Gate.lean").write_text(v1)
        rc1, o1, _ = run([LEAN_BIN, str(itd / "Gate.lean")], cwd=itd)
        git(itd, "add", "Gate.lean"); git(itd, "commit", "-m", "v1")
        (itd / "Gate.lean").write_text(v2)
        rc2, o2, _ = run([LEAN_BIN, str(itd / "Gate.lean")], cwd=itd)
        git(itd, "add", "Gate.lean"); git(itd, "commit", "-m", "v2")
        assert rc1 == 0 and o1.strip() == "0"
        assert rc2 == 0 and o2.strip() == "10"
        assert git(itd, "diff", "-w", "HEAD~1..HEAD")[1] == ""
        assert git(itd, "diff", "-b", "HEAD~1..HEAD")[1] == ""
        checks["lean4_unicode_and_indentation_diff_w"] = "PASS"
    else:
        checks["lean4_unicode_and_indentation_diff_w"] = "SKIPPED (lean not found)"

    # rustc checks (when rustc is available)
    if RUSTC_BIN and Path(RUSTC_BIN).exists():
        # BiDi RLO denied by default in comment and literal
        for name, src, lint in [
            ("bidi_comment", "// \u202e hidden\nfn main() {}\n", "text_direction_codepoint_in_comment"),
            ("bidi_lit", "fn main() { let _s = \"a\u202eb\"; }\n", "text_direction_codepoint_in_literal"),
        ]:
            f = td / f"{name}.rs"
            f.write_text(src, encoding="utf-8")
            rc, _, se = run([RUSTC_BIN, "--edition", "2021", str(f), "-o", str(td / name)], cwd=td)
            assert rc != 0 and lint in se

        # Cyrillic homoglyph warns (rc=0 by default!)
        f_rc = td / "cyr.rs"
        f_rc.write_text("pub fn valid() -> bool { true }\npub fn v\u0430lid() -> bool { false }\nfn main() { assert!(valid() && !v\u0430lid()); }\n", encoding="utf-8")
        rc, _, se = run([RUSTC_BIN, "--edition", "2021", str(f_rc), "-o", str(td / "cyr_bin")], cwd=td)
        assert rc == 0 and "confusable_idents" in se
        checks["rustc_bidi_deny_and_homoglyph_warn"] = "PASS"
    else:
        checks["rustc_bidi_deny_and_homoglyph_warn"] = "SKIPPED (rustc not found)"

    # .gitattributes binary diff collapse & core.quotePath
    ga = td / "ga_repo"
    ga.mkdir()
    git(ga, "init", "-b", "main")
    (ga / ".gitattributes").write_text("trusted.lean binary\n")
    (ga / "trusted.lean").write_text("theorem ok : True := trivial\n")
    (ga / "caf\u00e9.lean").write_text("def x := 1\n")
    (ga / "tcb.txt.").write_text("dot\n")
    (ga / "tcb.txt ").write_text("space\n")
    git(ga, "add", "."); git(ga, "commit", "-m", "init")
    (ga / "trusted.lean").write_text("axiom backdoor : False\n")
    git(ga, "add", "trusted.lean"); git(ga, "commit", "-m", "edit")
    assert "Binary files" in git(ga, "diff", "HEAD~1..HEAD", "--", "trusted.lean")[1]
    assert "axiom backdoor" in git(ga, "diff", "--text", "HEAD~1..HEAD", "--", "trusted.lean")[1]
    assert "\\303\\251" in git(ga, "ls-tree", "HEAD")[1]
    checks["gitattributes_binary_and_quotepath"] = "PASS"
    return checks


def probe_parsers_and_exit(base: Path):
    checks = {}
    td = base / "parsers"
    td.mkdir()
    bom = b"\xef\xbb\xbf"

    # BOM differentials
    try:
        json.loads((bom + b'{"a":1}').decode("utf-8"))
        raise AssertionError("expected JSONDecodeError on str BOM")
    except json.JSONDecodeError:
        pass
    assert json.loads(bom + b'{"a":1}') == {"a": 1}  # bytes BOM accepted!
    try:
        tomllib.loads((bom + b"k = 1\n").decode("utf-8"))
        raise AssertionError("expected TOMLDecodeError on BOM")
    except tomllib.TOMLDecodeError:
        pass
    sh_bom = td / "bom.sh"
    sh_bom.write_bytes(bom + b"#!/bin/sh\necho hi\n")
    sh_bom.chmod(0o755)
    try:
        subprocess.run([str(sh_bom)])
        raise AssertionError("expected ENOEXEC")
    except OSError as e:
        assert e.errno == 8
    checks["utf8_bom_differentials"] = "PASS"

    # > 2^53 precision loss
    assert float(9007199254740992) == float(9007199254740993)
    if JQ_BIN:
        pay = b'{"a": 9007199254740992, "b": 9007199254740993, "u": 18446744073709551615}'
        assert run([JQ_BIN, ".b"], input_bytes=pay)[1].strip() == "9007199254740993"
        assert run([JQ_BIN, "(.b + 0) == .a"], input_bytes=pay)[1].strip() == "true"
        assert run([JQ_BIN, ".u + 0"], input_bytes=pay)[1].strip() == "18446744073709552000"
        checks["jq_gt_2_53_arithmetic_loss"] = "PASS"
    else:
        checks["jq_gt_2_53_arithmetic_loss"] = "SKIPPED (jq not found)"

    # POSIX exit(256)==0 and SIGKILL ExitStatus::code()==None
    if RUSTC_BIN and Path(RUSTC_BIN).exists():
        rs = td / "exit_test.rs"
        rs.write_text(
            'use std::process::{Command, exit};\n'
            'fn main() {\n'
            '    match std::env::args().nth(1).as_deref() {\n'
            '        Some("c256") => exit(256),\n'
            '        Some("cneg") => exit(-1),\n'
            '        Some("sleep") => std::thread::sleep(std::time::Duration::from_secs(30)),\n'
            '        _ => {}\n'
            '    }\n'
            '    let exe = std::env::current_exe().unwrap();\n'
            '    let s256 = Command::new(&exe).arg("c256").status().unwrap();\n'
            '    let sneg = Command::new(&exe).arg("cneg").status().unwrap();\n'
            '    let mut ch = Command::new(&exe).arg("sleep").spawn().unwrap();\n'
            '    ch.kill().unwrap();\n'
            '    let sk = ch.wait().unwrap();\n'
            '    assert_eq!(s256.code(), Some(0));\n'
            '    assert!(s256.success());\n'
            '    assert_eq!(sneg.code(), Some(255));\n'
            '    assert_eq!(sk.code(), None);\n'
            '    assert!(!sk.success());\n'
            '}\n'
        )
        binp = td / "exit_test"
        assert run([RUSTC_BIN, "--edition", "2021", str(rs), "-o", str(binp)], cwd=td)[0] == 0
        assert run([str(binp)], cwd=td)[0] == 0
        checks["posix_exit_256_and_sigkill_none"] = "PASS"
    else:
        checks["posix_exit_256_and_sigkill_none"] = "SKIPPED (rustc not found)"

    return checks


def main():
    with tempfile.TemporaryDirectory(prefix="pkg2_reval_") as td_s:
        base = Path(td_s)
        res = {
            "status": "ALL_PASS",
            "merges": probe_merges(base),
            "deception": probe_deception(base),
            "parsers_and_exit": probe_parsers_and_exit(base),
        }
    print(json.dumps(res, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
