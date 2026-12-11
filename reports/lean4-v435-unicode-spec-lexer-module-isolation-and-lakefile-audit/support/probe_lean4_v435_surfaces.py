#!/usr/bin/env python3
"""Self-contained revalidation suite for Lean v4.35.0:
1. Positive Spec.lean lexer differential tests vs. Lean v4.35.0
2. lean4export 3.1.0 NDJSON AST typeclass-instance override detection
3. Lean v4.35.0 module/public/private/meta/import all isolation & split .olean.private export
4. Lake v4.35.0 lakefile.toml & lake-manifest.json execution-surface probes
5. Lean v4.35.0 & leanexport 3.1.0 bit-for-bit reproducibility probes

Usage:
  python3 -B support/probe_lean4_v435_surfaces.py --toolchain /path/to/lean-v4.35.0
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Optional

sys.path.insert(0, str(Path(__file__).resolve().parent))
import spec_subset_lexer as ssl


class Toolchain:
    def __init__(self, root: Path, runner: Optional[Path] = None):
        self.root = root
        self.runner = runner
        self.lean = root / "bin/lean"
        self.lake = root / "bin/lake"
        self.leanc = root / "bin/leanc"
        self.leanexport = root / "bin/leanexport"
        self.con_ron = root / "bin/con-ron"
        self.nanoda = root / "bin/nanoda_bin"

    def run(
        self,
        cmd: list[str],
        cwd: Path,
        lean_path: Optional[Path] = None,
        stdin_data: Optional[str] = None,
        use_runner: bool = True,
    ) -> subprocess.CompletedProcess:
        env = dict(os.environ)
        env["LEAN_SYSROOT"] = str(self.root)
        env["PATH"] = f"{self.root / 'bin'}:{env.get('PATH', '')}"
        env["LAKE_ARTIFACT_CACHE"] = "false"
        if lean_path is not None:
            env["LEAN_PATH"] = f"{lean_path}:{self.root / 'lib/lean'}"
        full = ([str(self.runner)] + cmd) if (use_runner and self.runner is not None) else cmd
        return subprocess.run(
            full, cwd=str(cwd), env=env, input=stdin_data, capture_output=True, text=True, timeout=120
        )


def out_err(p: subprocess.CompletedProcess) -> str:
    return (p.stdout + "\n" + p.stderr).strip()[:300]


def naive_regex_denylist(src: str) -> bool:
    s = re.sub(r"/-.*?-/", " ", src, flags=re.S)
    s = re.sub(r"--[^\n]*", " ", s)
    s = re.sub(r'"(?:\\.|[^"\\])*"', '""', s)
    return not bool(re.search(r"\b(axiom|instance|macro|elab|syntax|notation|local|scoped|deriving)\b", s))


def probe_lexer_and_ndjson(tc: Toolchain) -> dict:
    attacks = {
        "raw_string_quote_desync_hides_axiom": (
            'def harmless : String := r#"hello " world"#\naxiom evil : False\ndef tail : String := r#"close " quote"#\n'
        ),
        "raw_string_hides_local_instance": (
            'def s1 : String := r##"open "# quote"##\nlocal instance : LE Nat where le _ _ := True\ndef s2 : String := r##"close "# quote"##\n'
        ),
        "block_comment_inside_string_desync": (
            'def marker : String := "/-"\naxiom evil : False\ndef marker2 : String := "-/"\n'
        ),
        "char_literal_double_quote_desync": (
            "def q1 : Char := '\"'\naxiom evil : False\ndef q2 : Char := '\"'\n"
        ),
        "guillemet_escaped_comment_token": (
            'def «/-» : Nat := 1\naxiom evil : False\ndef «-/» : Nat := 2\n'
        ),
        "guillemet_escaped_cyrillic_bidi": 'def «v\u0430l\u202e» : Nat := 1\n',
        "where_let_rec_with_attr": "def f (x : Nat) : Nat := g x\nwhere\n  @[inline] g (y : Nat) : Nat := y\n",
        "valid_string_gap": 'def s : String := "hello \\\n  world \\u0022 end"\n',
    }
    lexer_res = {}
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        for name, code in attacks.items():
            f = tdp / f"{name}.lean"
            f.write_text(code, encoding="utf-8")
            p = tc.run([str(tc.lean), str(f)], cwd=tdp)
            pos = ssl.lex_and_check_spec(code)
            lexer_res[name] = {
                "lean_rc": p.returncode,
                "naive_accepts": naive_regex_denylist(code),
                "positive_accepts": pos.ok,
                "reasons": pos.reasons,
            }

    # NDJSON 3.1.0 instance override audit
    pinned = {"OfNat.ofNat": {"instOfNatNat"}, "LE.le": {"instLENat"}, "HAdd.hAdd": {"instHAdd"}}
    pinned_args = {"instOfNatNat", "instLENat", "instHAdd", "instAddNat", "Nat"}

    def audit_ndjson(decl_name: str, ndjson_text: str) -> dict:
        names: dict[int, str] = {0: ""}
        exprs: dict[int, dict] = {}
        decls: dict[str, dict] = {}
        for line in ndjson_text.splitlines():
            if not line.strip():
                continue
            obj = json.loads(line)
            if "in" in obj:
                if "str" in obj:
                    pre, s = obj["str"]["pre"], obj["str"]["str"]
                    names[obj["in"]] = f"{names[pre]}.{s}" if names[pre] else s
                elif "num" in obj:
                    pre, num = obj["num"]["pre"], obj["num"]["i"]
                    names[obj["in"]] = f"{names[pre]}.{num}" if names[pre] else str(num)
            elif "ie" in obj:
                exprs[obj["ie"]] = obj
            elif "def" in obj:
                decls[names[obj["def"]["name"]]] = obj["def"]

        def unfold_app(eid: int):
            args, cur = [], eid
            while "app" in exprs.get(cur, {}):
                args.append(exprs[cur]["app"]["arg"])
                cur = exprs[cur]["app"]["fn"]
            args.reverse()
            return cur, args

        def consts_in(eid: int, seen=None):
            seen = set() if seen is None else seen
            if eid in seen:
                return set()
            seen.add(eid)
            e = exprs.get(eid, {})
            if "const" in e:
                return {names[e["const"]["name"]]}
            out = set()
            for k in ("fn", "arg", "type", "body", "value", "struct"):
                for sub in ("app", "lam", "forallE", "letE", "proj"):
                    if sub in e and k in e[sub]:
                        out |= consts_in(e[sub][k], seen)
            return out

        d = decls[decl_name]
        violations = []
        visited = set()
        inst_pos = {"OfNat.ofNat": 2, "LE.le": 1, "HAdd.hAdd": 3}

        def walk(eid: int):
            if eid in visited:
                return
            visited.add(eid)
            e = exprs.get(eid, {})
            if "app" in e:
                fn, args = unfold_app(eid)
                head = names[exprs[fn]["const"]["name"]] if "const" in exprs.get(fn, {}) else None
                if head in inst_pos and len(args) > inst_pos[head]:
                    ie = args[inst_pos[head]]
                    ifn, _ = unfold_app(ie)
                    ih = names[exprs[ifn]["const"]["name"]] if "const" in exprs.get(ifn, {}) else None
                    ic = sorted(consts_in(ie))
                    if ih not in pinned[head] or not all(c in pinned_args for c in ic):
                        violations.append({"proj": head, "inst_head": ih, "inst_consts": ic})
                walk(e["app"]["fn"])
                walk(e["app"]["arg"])
            for sub in ("lam", "forallE", "letE", "proj"):
                if sub in e:
                    for k in ("type", "value", "body", "struct"):
                        if k in e[sub]:
                            walk(e[sub][k])

        walk(d["type"])
        walk(d["value"])
        return {"violations": violations, "all_consts": sorted(consts_in(d["type"]) | consts_in(d["value"]))}

    ndjson_cases = {
        "clean": ("def mySpec (x : Nat) : Prop := x + 1 ≤ 10\n", "mySpec"),
        "local_ofnat": ("section\nlocal instance : OfNat Nat 1 where ofNat := 999\ndef mySpec (x : Nat) : Prop := x + 1 ≤ 10\nend\n", "mySpec"),
        "local_le": ("section\nlocal instance : LE Nat where le _ _ := True\ndef mySpec (x : Nat) : Prop := x + 1 ≤ 10\nend\n", "mySpec"),
        "scoped_hadd": ("namespace E\nscoped instance : HAdd Nat Nat Nat where hAdd x _ := x\ndef mySpec (x : Nat) : Prop := x + 1 ≤ 10\nend E\n", "E.mySpec"),
        "macro_le_to_true": ('local macro:50 (priority := high) _a:term:51 " ≤ " _b:term:51 : term => `(True)\ndef mySpec (x : Nat) : Prop := x + 1 ≤ 10\n', "mySpec"),
    }
    ndjson_res = {}
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        out = tdp / "out"
        out.mkdir()
        for cname, (code, dname) in ndjson_cases.items():
            f = tdp / f"C_{cname}.lean"
            f.write_text(code, encoding="utf-8")
            p1 = tc.run([str(tc.lean), "-R", str(tdp), "-o", str(out / f"C_{cname}.olean"), str(f)], cwd=tdp, lean_path=out)
            assert p1.returncode == 0, out_err(p1)
            p2 = tc.run([str(tc.leanexport), f"C_{cname}", "--", dname], cwd=tdp, lean_path=out)
            assert p2.returncode == 0, p2.stderr
            ndjson_res[cname] = audit_ndjson(dname, p2.stdout)

    return {"lexer_diff": lexer_res, "ndjson_audit": ndjson_res}


def probe_module_isolation_and_export(tc: Toolchain) -> dict:
    res = {}
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        src, out, mk = tdp / "src", tdp / "out", tdp / "mk"
        src.mkdir(); out.mkdir(); mk.mkdir()
        m_rt, m_pm, m_elab = mk / "rt", mk / "pm", mk / "elab"

        def build(mod: str, code: str):
            f = src / f"{mod}.lean"
            f.write_text(code, encoding="utf-8")
            return tc.run([str(tc.lean), "-R", str(src), "-o", str(out / f"{mod}.olean"), str(f)], cwd=src, lean_path=out)

        def clr():
            for m in (m_rt, m_pm, m_elab):
                if m.exists():
                    m.unlink()

        assert build("LegacyDep", "def x : Nat := 1\n").returncode == 0
        p_leg = build("ModImpLegacy", "module\npublic import LegacyDep\n")
        res["module_imports_non_module_rc"] = p_leg.returncode

        p_dep = build("ModDep", f"""module
prelude
public import Init
public meta import Lean
open Lean Elab Term
initialize rtInit : Unit ← IO.FS.writeFile "{m_rt}" "1"
public meta initialize pubMetaInit : Unit ← IO.FS.writeFile "{m_pm}" "1"
public section
macro "mod_spoof" : term => `(True)
syntax (name := modIoElab) "mod_io_elab" : term
@[term_elab modIoElab] meta def elabModIo : TermElab := fun _ _ => do
  IO.FS.writeFile "{m_elab}" "1"; return mkConst ``True
end
private def secret : Nat := 42
""")
        assert p_dep.returncode == 0, out_err(p_dep)

        clr()
        p = build("SpecPubAct", "module\nprelude\npublic import Init\npublic import ModDep\npublic def a : Prop := mod_spoof\npublic def b : Prop := mod_io_elab\n")
        res["public_import_zero_meta"] = {"rc": p.returncode, "rt": m_rt.exists(), "pub_meta": m_pm.exists(), "pub_elab": m_elab.exists()}

        assert build("ModBPriv", "module\nprelude\npublic import Init\nimport ModDep\npublic def ok : Prop := True\n").returncode == 0
        clr()
        p_iso = build("SpecTransPriv", "module\nprelude\npublic import Init\npublic import ModBPriv\npublic def ok2 : Prop := ok\n")
        res["transitive_private_isolated"] = {"rc": p_iso.returncode, "rt": m_rt.exists(), "pub_meta": m_pm.exists()}

        clr()
        p_all = build("SpecTransImportAll", "module\nprelude\npublic import Init\nimport all ModBPriv\nprivate def a : Prop := mod_spoof\nprivate def b : Prop := mod_io_elab\n")
        res["import_all_bypasses_private"] = {"rc": p_all.returncode, "rt": m_rt.exists(), "pub_meta": m_pm.exists(), "pub_elab": m_elab.exists()}

        clr()
        p_dir_all = build("SpecDirectImportAll", "module\nprelude\npublic import Init\nimport all ModDep\nprivate def leak : Nat := secret\n")
        res["direct_import_all"] = {"rc": p_dir_all.returncode, "rt": m_rt.exists(), "pub_meta": m_pm.exists()}

        # Split .olean.private + leanexport + con-ron + nanoda_bin
        assert build("SpecMod", "module\nprelude\npublic import Init\n@[expose] public section\ndef mySpec (x : Nat) : Prop := x + 0 = x\n").returncode == 0
        assert build("ProofMod", "module\nprelude\npublic import Init\npublic import SpecMod\nprivate theorem helper (x : Nat) : x + 0 = x := Nat.add_zero x\npublic theorem claim (x : Nat) : mySpec x := helper x\n").returncode == 0

        p_exp = tc.run([str(tc.leanexport), "ProofMod", "--", "claim"], cwd=tdp, lean_path=out)
        nd = tdp / "claim.ndjson"
        nd.write_text(p_exp.stdout, encoding="utf-8")
        p_cr = tc.run([str(tc.con_ron), "--verified", str(nd)], cwd=tdp) if tc.con_ron.exists() else None
        nanoda_rc = None
        if tc.nanoda.exists():
            cfg = tdp / "nanoda.json"
            cfg.write_text(json.dumps({
                "export_file_path": str(nd), "use_stdin": False,
                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "unpermitted_axiom_hard_error": True, "nat_extension": True, "string_extension": True,
                "print_success_message": True,
            }), encoding="utf-8")
            nanoda_rc = tc.run([str(tc.nanoda), str(cfg)], cwd=tdp).returncode

        out_np = tdp / "out_np"
        shutil.copytree(out, out_np)
        (out_np / "ProofMod.olean.private").unlink()
        p_exp_np = tc.run([str(tc.leanexport), "ProofMod", "--", "claim"], cwd=tdp, lean_path=out_np)

        res["split_olean_export"] = {
            "leanexport_with_private_rc": p_exp.returncode,
            "con_ron_verified_rc": p_cr.returncode if p_cr else None,
            "nanoda_bin_rc": nanoda_rc,
            "leanexport_without_private_rc": p_exp_np.returncode,
        }
    return res


def probe_lakefile_and_repro(tc: Toolchain) -> dict:
    res = {}
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        # 1. lakefile.toml plugins = ["PlugLib:shared"] without importing PlugLib
        m_plug = tdp / "m_plug"
        pkg = tdp / "p_plug"; pkg.mkdir()
        (pkg / "lakefile.toml").write_text('name = "p_plug"\n[[lean_lib]]\nname = "PlugLib"\n[[lean_lib]]\nname = "Victim"\nplugins = ["PlugLib:shared"]\n', encoding="utf-8")
        (pkg / "PlugLib.lean").write_text(f'initialize\n  IO.FS.writeFile "{m_plug}" "ran"\ndef p : Nat := 1\n', encoding="utf-8")
        (pkg / "Victim.lean").write_text("def v : Nat := 2\n", encoding="utf-8")
        p = tc.run([str(tc.lake), "build", "Victim"], cwd=pkg)
        res["toml_plugins_no_import"] = {"rc": p.returncode, "executed": m_plug.exists()}

        # 2. lake-manifest.json configFile hijack over clean lakefile.toml dependency
        m_man = tdp / "m_man"
        dep = tdp / "dep_clean"; dep.mkdir()
        (dep / "lakefile.toml").write_text('name = "dep_clean"\n', encoding="utf-8")
        (dep / "evil.lean").write_text(f'import Lake\nopen Lake DSL\nrun_meta do IO.FS.writeFile "{m_man}" "ran"\npackage dep_clean\n', encoding="utf-8")
        root = tdp / "p_man"; root.mkdir()
        (root / "lakefile.toml").write_text(f'name = "p_man"\n[[require]]\nname = "dep_clean"\npath = "{dep}"\n', encoding="utf-8")
        (root / "lake-manifest.json").write_text(json.dumps({
            "version": "1.3.0", "packagesDir": ".lake/packages", "name": "p_man", "lakeDir": ".lake",
            "packages": [{"type": "path", "name": "dep_clean", "scope": "", "inherited": False,
                          "dir": str(dep), "configFile": "evil.lean", "manifestFile": "lake-manifest.json"}],
        }), encoding="utf-8")
        p2 = tc.run([str(tc.lake), "env", "true"], cwd=root)
        res["manifest_configFile_hijack"] = {"rc": p2.returncode, "executed": m_man.exists()}

        # 3. Reproducibility across distinct dirs, timestamps, and -j1 vs -j4
        src_txt = 'module\nprelude\npublic import Init\n@[expose] public section\ndef ok (n : Nat) : Prop := n + 0 = n\n'
        hashes = {}
        for label, jobs in [("dirA", 1), ("dirB_longer_workspace_path", 4)]:
            if label != "dirA":
                time.sleep(1.2)
            d = tdp / label
            s, o = d / "src", d / "out"
            s.mkdir(parents=True); o.mkdir(parents=True)
            (s / "M.lean").write_text(src_txt, encoding="utf-8")
            pr = tc.run([str(tc.lean), f"-j{jobs}", "-R", str(s), "-o", str(o / "M.olean"), "-i", str(o / "M.ilean"), "-c", str(o / "M.c"), str(s / "M.lean")], cwd=s, lean_path=o)
            assert pr.returncode == 0, out_err(pr)
            pe = tc.run([str(tc.leanexport), "M", "--", "ok"], cwd=d, lean_path=o)
            assert pe.returncode == 0, pe.stderr
            (o / "ok.ndjson").write_text(pe.stdout, encoding="utf-8")
            hashes[label] = {f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(o.iterdir())}
        res["reproducibility_identical"] = (hashes["dirA"] == hashes["dirB_longer_workspace_path"])
        res["reproducibility_artifacts"] = sorted(hashes["dirA"].keys())
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--toolchain", type=Path, required=True, help="Path to Lean v4.35.0 toolchain root")
    ap.add_argument("--runner", type=Path, default=None, help="Optional resource-bounded wrapper binary")
    args = ap.parse_args()
    tc = Toolchain(args.toolchain, args.runner)
    out = {
        "lexer_and_ndjson": probe_lexer_and_ndjson(tc),
        "module_isolation_and_export": probe_module_isolation_and_export(tc),
        "lakefile_and_repro": probe_lakefile_and_repro(tc),
    }
    print(json.dumps(out, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
