#!/usr/bin/env python3
"""Standalone parameterized probe covering:
1. `nanoda_bin 0.4.19` name-only `permitted_axioms` acceptance of forged `propext` / `Classical.choice` /
   `Quot.sound` and the `10`-declaration (`16`-constant, `225`-line) structural cone pin.
2. `lean4export 3.1.0` operational edge cases: `PATH` shell-out to `lean --print-prefix`, `env_clear()`
   failure, `rc=0` 1-line output on missing constants and `unsafe def`s, `safety` vs `isUnsafe` schemas,
   `partial def` lowering to `opaque`, full `Init` export census, and `rfl` `List`/`Array` indexing
   reaching `opaque String.Internal.append`.
3. Lean `v4.35.0` sysroot layout: `9,024`-byte `bin/lean` launcher SHA collision with `v4.35.0-rc2`,
   `$ORIGIN` `RUNPATH` / `fexecve` resolution, `3,955`-entry `Init`-only manifest (`766.59 MiB`, warm vs
   `POSIX_FADV_DONTNEED` timing), `.ir`/`.ir.sig` necessity, `Std`/`Lean` unpinned fanout under
   `strace`, and silent `Std.Sat.CNF.Literal.negate` tamper passing `Init`-only pins and `nanoda_bin`.
4. Real Sigstore Fulcio DER extension layout (`real_fulcio_sigstore_js_release.der`) and GitHub Actions
   workflow run approvals schema (`real_uv_run_48565260873_approvals.json`).
"""
import argparse
import collections
import fnmatch
import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True

SC_RE = re.compile(r'^(\d+)\s+(openat|open|openat2|execve|execveat)\((.*)\)\s+=\s+(-?\d+)')


def run_cmd(cmd, cwd=None, env=None, input_bytes=None, timeout=600):
    t0 = time.monotonic()
    p = subprocess.run(cmd, cwd=cwd, env=env, input=input_bytes, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    return p.returncode, p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace"), time.monotonic() - t0


def write_file(path, text, mode=None):
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    if mode is not None:
        os.chmod(path, mode)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def default_elan_toolchain(name):
    eh = os.environ.get("ELAN_HOME", os.path.join(os.path.expanduser("~"), ".elan"))
    p = os.path.join(eh, "toolchains", name)
    return p if os.path.isdir(p) else None


def parse_ndjson_names(ndjson_text):
    names, decls = {}, {}
    for line in ndjson_text.splitlines():
        if not line.strip():
            continue
        obj = json.loads(line)
        if "in" in obj:
            v = obj.get("str") or obj.get("num")
            pre = names.get(v.get("pre")) if v.get("pre") else None
            names[obj["in"]] = (pre + "." if pre else "") + str(v.get("str", v.get("i")))
            continue
        for k in ("def", "thm", "axiom", "opaque", "quot"):
            if k in obj:
                decls[names[obj[k]["name"]]] = (k, obj[k])
        if "inductive" in obj:
            ind = obj["inductive"]
            for t in ind["types"] + ind["ctors"] + ind["recs"]:
                decls[names[t["name"]]] = ("inductive", t)
    return names, decls


def run_nanoda(nanoda_bin, work_dir, ndjson_text):
    cfg = {
        "use_stdin": True,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": True,
        "unsafe_permit_all_axioms": False,
        "nat_extension": True,
        "string_extension": True,
        "print_success_message": False,
    }
    cfgp = os.path.join(work_dir, "nanoda_cfg.json")
    write_file(cfgp, json.dumps(cfg))
    rc, o, e, _ = run_cmd([nanoda_bin, cfgp], env={}, input_bytes=ndjson_text.encode("utf-8"))
    return rc, (o + e).strip()


def manifest_scope(root):
    paths = ["bin/lean", "bin/leanexport"]
    libroot = os.path.join(root, "lib")
    for dp, dns, fns in os.walk(libroot, followlinks=False):
        for n in list(fns) + [d for d in dns if os.path.islink(os.path.join(dp, d))]:
            if fnmatch.fnmatch(n, "*.so*"):
                paths.append(os.path.relpath(os.path.join(dp, n), root))
    ll = os.path.join(root, "lib", "lean")
    for n in sorted(os.listdir(ll)):
        full = os.path.join(ll, n)
        if n.startswith("Init.") and not os.path.isdir(full):
            paths.append(os.path.relpath(full, root))
    initdir = os.path.join(ll, "Init")
    for dp, _, fns in os.walk(initdir, followlinks=False):
        for n in fns:
            paths.append(os.path.relpath(os.path.join(dp, n), root))
    return sorted(set(paths))


def manifest_build(root):
    out = {}
    for rel in manifest_scope(root):
        p = os.path.join(root, rel)
        out[rel] = ("L", os.readlink(p)) if os.path.islink(p) else ("F", sha256_file(p))
    return out


def manifest_verify(root, pin, workers=1):
    t0 = time.monotonic()
    paths = manifest_scope(root)
    ps = set(paths)
    reasons = [f"unexpected:{r}" for r in sorted(ps - set(pin))] + [f"missing:{r}" for r in sorted(set(pin) - ps)]
    todo = [r for r in paths if r in pin]

    def entry(rel):
        p = os.path.join(root, rel)
        if os.path.islink(p):
            return ("L", os.readlink(p))
        return ("F", sha256_file(p))

    if workers > 1:
        with ThreadPoolExecutor(workers) as ex:
            vals = list(ex.map(entry, todo))
    else:
        vals = [entry(r) for r in todo]
    reasons += [f"mismatch:{r}" for r, v in zip(todo, vals) if v != pin[r]]
    return (not reasons), reasons, time.monotonic() - t0


def fadvise_evict(root, rels):
    count = 0
    for rel in rels:
        p = os.path.join(root, rel)
        if os.path.islink(p) or not os.path.isfile(p):
            continue
        try:
            fd = os.open(p, os.O_RDONLY)
            try:
                os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)
                count += 1
            finally:
                os.close(fd)
        except OSError:
            pass
    return count


def strace_open_paths(strace_bin, cmd, cwd, env, log_path):
    full = [strace_bin, "-f", "-qq", "-s", "4096", "-e", "trace=openat,open,openat2,execve,execveat", "-o", log_path, "--"] + cmd
    rc, o, e, _ = run_cmd(full, cwd=cwd, env=env)
    opened = set()
    with open(log_path, encoding="utf-8", errors="replace") as f:
        for line in f:
            m = SC_RE.match(line)
            if not m or int(m.group(4)) < 0:
                continue
            sm = re.search(r'"((?:[^"\\]|\\.)*)"', m.group(3))
            if not sm:
                continue
            p = sm.group(1)
            if not os.path.isabs(p):
                p = os.path.join(cwd, p)
            opened.add(os.path.realpath(p))
    return rc, o, e, opened


def decode_fulcio_der(openssl_bin, der_path):
    _, san_txt, _, _ = run_cmd([openssl_bin, "x509", "-inform", "DER", "-in", der_path, "-noout", "-ext", "subjectAltName"])
    sans = re.findall(r"URI:(\S+)", san_txt)
    _, subj_txt, _, _ = run_cmd([openssl_bin, "x509", "-inform", "DER", "-in", der_path, "-noout", "-subject", "-issuer", "-dates"])
    _, asn1_txt, _, _ = run_cmd([openssl_bin, "asn1parse", "-inform", "DER", "-in", der_path])
    lines = asn1_txt.splitlines()
    exts = {}
    for i, line in enumerate(lines):
        m = re.search(r":(1\.3\.6\.1\.4\.1\.57264\.1\.\d+)\s*$", line)
        if m and i + 1 < len(lines):
            nxt = lines[i + 1]
            oid = m.group(1)
            if "[HEX DUMP]:" in nxt:
                raw = bytes.fromhex(nxt.split("[HEX DUMP]:")[1].strip())
                is_utf8_der = len(raw) >= 2 and raw[0] == 0x0C and raw[1] < 0x80 and raw[1] == len(raw) - 2
                val = raw[2:] if is_utf8_der else raw
                exts[oid] = {"der_utf8string": is_utf8_der, "value": val.decode("utf-8", "replace")}
            else:
                exts[oid] = {"der_utf8string": False, "value": nxt.split(":", 3)[-1].strip()}
    return {"metadata": subj_txt.splitlines(), "san": sans, "oids": exts}


def main():
    ap = argparse.ArgumentParser(description="Standalone verification probe for Lean v4.35.0 export/sysroot/nanoda_bin behaviors and Fulcio/approvals schemas.")
    ap.add_argument("--lean435", default=default_elan_toolchain("leanprover--lean4---v4.35.0"))
    ap.add_argument("--lean435-rc2", default=default_elan_toolchain("leanprover--lean4---v4.35.0-rc2"))
    ap.add_argument("--nanoda-bin", default=None)
    ap.add_argument("--fixtures-dir", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "fixtures"))
    ap.add_argument("--bwrap", default=shutil.which("bwrap"))
    ap.add_argument("--strace", default=shutil.which("strace"))
    ap.add_argument("--openssl", default=shutil.which("openssl"))
    ap.add_argument("--skip-full-init-census", action="store_true")
    ap.add_argument("--skip-sysroot-tamper", action="store_true")
    ap.add_argument("--json-out")
    args = ap.parse_args()

    if not args.lean435 or not os.path.isdir(args.lean435):
        raise SystemExit("Lean v4.35.0 toolchain not found; pass --lean435")

    pin_bin = os.path.join(args.lean435, "bin")
    pin_lib = os.path.join(args.lean435, "lib", "lean")
    lean_exe = os.path.join(pin_bin, "lean")
    leanexport_exe = os.path.join(pin_bin, "leanexport")
    nanoda_exe = args.nanoda_bin or os.path.join(pin_bin, "nanoda_bin")
    if not os.path.exists(nanoda_exe):
        nanoda_exe = shutil.which("nanoda_bin")

    report = {
        "versions": {
            "lean435": run_cmd([lean_exe, "--version"], env={"PATH": pin_bin})[1].strip(),
            "bin_lean_sha256": sha256_file(lean_exe),
            "bin_lean_bytes": os.path.getsize(lean_exe),
            "bin_leanexport_sha256": sha256_file(leanexport_exe),
            "bin_leanexport_bytes": os.path.getsize(leanexport_exe),
            "libleanshared_bytes": os.path.getsize(os.path.realpath(os.path.join(pin_lib, "libleanshared.so"))),
        }
    }

    with tempfile.TemporaryDirectory(prefix="lean_tcb_probe_") as W:
        # 1. nanoda_bin forged axiom names & 10-decl / 16-const / 225-line PinGen cone
        pg = os.path.join(W, "pg"); os.makedirs(pg)
        write_file(os.path.join(pg, "PinGen.lean"), "-- empty\n")
        base_env = {"PATH": pin_bin, "LEAN_PATH": pin_lib + ":" + pg}
        run_cmd([lean_exe, "PinGen.lean", "-o", "PinGen.olean"], cwd=pg, env=base_env)
        _, cone_nd, _, _ = run_cmd([leanexport_exe, "PinGen", "--", "propext", "Classical.choice", "Quot.sound"], cwd=pg, env=base_env)
        _, cone_decls = parse_ndjson_names(cone_nd)
        # Count declaration lines directly
        cone_decl_records = sum(1 for l in cone_nd.splitlines() if any(f'{{"{k}"' in l[:16] for k in ("def", "thm", "axiom", "opaque", "quot", "inductive")))

        forge_specs = {
            "propext": ("def obl : Prop := (255 : Nat) + 1 <= 255\naxiom cheat : obl\ntheorem proof : obl := cheat\n", "proof", '"str":"cheat"', '"str":"propext"'),
            "Classical.choice": ("def obl : Prop := (255 : Nat) + 1 <= 255\nnamespace Classical\naxiom x_choice : obl\nend Classical\ntheorem proof : obl := Classical.x_choice\n", "proof", '"str":"x_choice"', '"str":"choice"'),
            "Quot.sound": ("def obl : Prop := (255 : Nat) + 1 <= 255\nnamespace Quot\naxiom x_sound : obl\nend Quot\ntheorem proof : obl := Quot.x_sound\n", "proof", '"str":"x_sound"', '"str":"sound"'),
        }
        forged_results = {}
        if nanoda_exe and os.path.exists(nanoda_exe):
            for idx, (target_ax, (fsrc, fthm, old_tok, new_tok)) in enumerate(forge_specs.items()):
                mod = f"Forge{idx}"
                write_file(os.path.join(pg, f"{mod}.lean"), fsrc)
                run_cmd([lean_exe, f"{mod}.lean", "-o", f"{mod}.olean"], cwd=pg, env=base_env)
                _, fbase, _, _ = run_cmd([leanexport_exe, mod, "--", fthm], cwd=pg, env=base_env)
                mut_nd = fbase.replace(old_tok, new_tok)
                assert mut_nd != fbase, f"token replace failed for {target_ax}"
                nrc, nout = run_nanoda(nanoda_exe, W, mut_nd)
                forged_results[target_ax] = {"nanoda_rc": nrc, "nanoda_out": nout}

        # 2. lean4export operational semantics: PATH dependency, missing/unsafe exit 0, partial def, rfl List opaque
        rc_nopath, _, err_nopath, _ = run_cmd([leanexport_exe, "PinGen", "--", "propext"], cwd=pg, env={"LEAN_PATH": pin_lib + ":" + pg})
        ambient_bin = os.path.join(W, "amb_bin"); amb_mark = os.path.join(W, "amb.mark")
        write_file(os.path.join(ambient_bin, "lean"), f'#!/bin/sh\necho "AMBIENT_LEAN" > {amb_mark}\nexec {lean_exe} "$@"\n', 0o755)
        run_cmd([leanexport_exe, "PinGen", "--", "propext"], cwd=pg, env={"PATH": ambient_bin + ":" + pin_bin, "LEAN_PATH": pin_lib + ":" + pg})

        write_file(os.path.join(pg, "RT.lean"),
                   "partial def loopy (n : Nat) : Nat := if n = 0 then 0 else loopy (n - 1)\n"
                   "unsafe def uns (n : Nat) : Nat := n + 1\n"
                   "def ok_list : Prop := ([1, 2, 3] : List Nat)[1]? = some 2\n"
                   "theorem thm_list : ok_list := rfl\n")
        run_cmd([lean_exe, "RT.lean", "-o", "RT.olean"], cwd=pg, env=base_env)
        rc_miss, nd_miss, err_miss, _ = run_cmd([leanexport_exe, "RT", "--", "does_not_exist"], cwd=pg, env=base_env)
        rc_uns, nd_uns, err_uns, _ = run_cmd([leanexport_exe, "RT", "--", "uns"], cwd=pg, env=base_env)
        rc_urec, nd_urec, err_urec, _ = run_cmd([leanexport_exe, "RT", "--", "uns._unsafe_rec"], cwd=pg, env=base_env)
        _, nd_loopy, _, _ = run_cmd([leanexport_exe, "RT", "--", "loopy"], cwd=pg, env=base_env)
        _, nd_lrec, _, _ = run_cmd([leanexport_exe, "RT", "--", "loopy._unsafe_rec"], cwd=pg, env=base_env)
        _, nd_list, _, _ = run_cmd([leanexport_exe, "RT", "--", "thm_list"], cwd=pg, env=base_env)
        _, decls_loopy = parse_ndjson_names(nd_loopy)
        _, decls_lrec = parse_ndjson_names(nd_lrec)
        _, decls_list = parse_ndjson_names(nd_list)
        list_nanoda_rc = run_nanoda(nanoda_exe, W, nd_list)[0] if (nanoda_exe and os.path.exists(nanoda_exe)) else None

        report["leanexport_and_nanoda"] = {
            "cone_lines_total": len(cone_nd.splitlines()),
            "cone_decl_records": cone_decl_records,
            "cone_exported_constants": sorted(cone_decls.keys()),
            "cone_constant_count": len(cone_decls),
            "nanoda_forged_axioms": forged_results,
            "leanexport_empty_path": {"rc": rc_nopath, "stderr_tail": err_nopath.strip().splitlines()[-1] if err_nopath.strip() else ""},
            "leanexport_execs_ambient_path_lean": os.path.exists(amb_mark),
            "leanexport_missing_const": {"rc": rc_miss, "lines": len(nd_miss.splitlines())},
            "leanexport_unsafe_def": {"rc": rc_uns, "lines": len(nd_uns.splitlines())},
            "leanexport_unsafe_rec": {"rc": rc_urec, "lines": len(nd_urec.splitlines()), "stderr_nonempty": bool(err_urec.strip())},
            "partial_def_kind": decls_loopy.get("loopy", (None,))[0],
            "partial_def_isUnsafe": decls_loopy.get("loopy", (None, {}))[1].get("isUnsafe"),
            "partial_rec_kind": decls_lrec.get("loopy._unsafe_rec", (None,))[0],
            "partial_rec_safety": decls_lrec.get("loopy._unsafe_rec", (None, {}))[1].get("safety"),
            "list_rfl_nanoda_rc": list_nanoda_rc,
            "list_rfl_axioms": sorted(n for n, (k, _) in decls_list.items() if k == "axiom"),
            "list_rfl_has_String_Internal_append": "String.Internal.append" in decls_list,
        }

        if not args.skip_full_init_census:
            write_file(os.path.join(pg, "Z.lean"), "def z : Nat := 1\n")
            run_cmd([lean_exe, "Z.lean", "-o", "Z.olean"], cwd=pg, env=base_env)
            proc = subprocess.Popen(["/usr/bin/env", "-i", "PATH=" + pin_bin, "LEAN_PATH=" + pin_lib + ":" + pg, leanexport_exe, "Z"],
                                    cwd=pg, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            c = collections.Counter()
            nlines = 0
            for raw_l in proc.stdout:
                nlines += 1
                if raw_l.startswith(b'{"def"'):
                    c["def:" + str(json.loads(raw_l)["def"].get("safety"))] += 1
                elif raw_l.startswith(b'{"opaque"'):
                    c["opaque:isUnsafe=" + str(json.loads(raw_l)["opaque"].get("isUnsafe"))] += 1
                elif raw_l.startswith(b'{"axiom"'):
                    c["axiom:isUnsafe=" + str(json.loads(raw_l)["axiom"].get("isUnsafe"))] += 1
                elif raw_l.startswith(b'{"inductive"'):
                    ind = json.loads(raw_l)["inductive"]
                    c["inductive:anyUnsafe=" + str(any(x.get("isUnsafe") for x in ind["types"] + ind["ctors"] + ind["recs"]))] += 1
                elif raw_l.startswith(b'{"quot"'):
                    c["quot"] += 1
                elif raw_l.startswith(b'{"thm"'):
                    c["thm"] += 1
            proc.wait()
            report["leanexport_and_nanoda"]["full_init_census"] = {"rc": proc.returncode, "lines": nlines, "counts": dict(c)}

        # 3. Sysroot layout, rc2 launcher collision, strace Std/Lean fanout & Std.Sat tamper
        _, relf_d, _, _ = run_cmd(["readelf", "-d", lean_exe], env={"PATH": "/usr/bin:/bin"})
        runpaths = [l.split("[")[1].rstrip("]") for l in relf_d.splitlines() if "RUNPATH" in l]
        needed = [l.split("[")[1].rstrip("]") for l in relf_d.splitlines() if "NEEDED" in l]
        sys_info = {"runpath": runpaths, "needed": needed}
        if args.lean435_rc2 and os.path.isdir(args.lean435_rc2):
            rc2_lean = os.path.join(args.lean435_rc2, "bin", "lean")
            rc2_exp = os.path.join(args.lean435_rc2, "bin", "leanexport")
            rc2_so = os.path.realpath(os.path.join(args.lean435_rc2, "lib", "lean", "libleanshared.so"))
            fexec_code = "import os, sys\nfd = os.open(sys.argv[1], os.O_RDONLY)\nos.execve(fd, ['lean', '--version'], {})\n"
            fexec_out = subprocess.run([sys.executable, "-c", fexec_code, rc2_lean], stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout.decode("utf-8", "replace").strip()
            sys_info["rc2_comparison"] = {
                "rc2_version": run_cmd([rc2_lean, "--version"], env={})[1].strip(),
                "bin_lean_identical": sha256_file(lean_exe) == sha256_file(rc2_lean),
                "bin_leanexport_identical": sha256_file(leanexport_exe) == sha256_file(rc2_exp),
                "libleanshared_rc2_bytes": os.path.getsize(rc2_so),
                "fexecve_rc2_version_resolved": fexec_out,
            }

        pin = manifest_build(args.lean435)
        counts = {"bin": 0, "so": 0, "so_symlinks": 0, "init": 0, "total": len(pin)}
        reg_bytes = 0
        for rel, (kind, _) in pin.items():
            if rel.startswith("bin/"):
                counts["bin"] += 1
            elif rel.startswith("lib/lean/Init"):
                counts["init"] += 1
            else:
                counts["so"] += 1
                if kind == "L":
                    counts["so_symlinks"] += 1
            if kind == "F":
                reg_bytes += os.path.getsize(os.path.join(args.lean435, rel))

        evicted = fadvise_evict(args.lean435, list(pin))
        ok_cs, _, dt_cs = manifest_verify(args.lean435, pin, workers=1)
        ok_ws, _, dt_ws = manifest_verify(args.lean435, pin, workers=1)
        fadvise_evict(args.lean435, list(pin))
        ok_cp, _, dt_cp = manifest_verify(args.lean435, pin, workers=8)
        ok_wp, _, dt_wp = manifest_verify(args.lean435, pin, workers=8)
        sys_info["init_manifest"] = {
            "counts": counts, "regular_mib": round(reg_bytes / (1 << 20), 2),
            "evicted": evicted, "serial_cold_s": round(dt_cs, 3), "serial_warm_s": round(dt_ws, 3),
            "parallel8_cold_s": round(dt_cp, 3), "parallel8_warm_s": round(dt_wp, 3),
            "all_ok": ok_cs and ok_ws and ok_cp and ok_wp,
        }

        if args.strace and os.path.exists(args.strace):
            rs435 = os.path.realpath(args.lean435)
            def rel_sys(paths):
                return {os.path.relpath(p, rs435) for p in paths if (p == rs435 or p.startswith(rs435 + os.sep)) and os.path.isfile(p)}

            # Compare Init-only vs Std.Data.HashMap vs import Lean
            write_file(os.path.join(pg, "Base.lean"), "def Anneal.Base.x : Nat := 1\n")
            rc_b, _, _, op_b1 = strace_open_paths(args.strace, [lean_exe, "Base.lean", "-o", "Base.olean"], pg, base_env, os.path.join(W, "b1.st"))
            _, _, _, op_b2 = strace_open_paths(args.strace, [leanexport_exe, "Base", "--", "Anneal.Base.x"], pg, base_env, os.path.join(W, "b2.st"))
            base_unc = sorted(r for r in rel_sys(op_b1 | op_b2) if r not in pin)
            sys_info["init_only_opened_files"] = len(rel_sys(op_b1 | op_b2))
            sys_info["init_only_uncovered"] = len(base_unc)

            fanout = {}
            for tag, src in [("UStd", "import Std.Data.HashMap\ndef uhm : Prop := (((∅ : Std.HashMap Nat Nat).insert 1 2).size = 1)\n"),
                             ("ULean", "import Lean\nopen Lean in\ndef unm : Prop := (Name.mkSimple \"a\").toString = \"a\"\n")]:
                ud = os.path.join(W, "u_" + tag); os.makedirs(ud)
                write_file(os.path.join(ud, tag + ".lean"), src)
                u_env = {"PATH": pin_bin, "LEAN_PATH": pin_lib + ":" + ud}
                _, _, _, op_u = strace_open_paths(args.strace, [lean_exe, tag + ".lean", "-o", tag + ".olean"], ud, u_env, os.path.join(W, f"{tag}.st"))
                unc = sorted(r for r in rel_sys(op_u) if r not in pin)
                by_top = {}
                for r in unc:
                    parts = r.split("/")
                    key = "/".join(parts[:3]) if len(parts) > 3 else r
                    if parts[:3] == ["lib", "lean", "Std"] and len(parts) > 3:
                        key = "lib/lean/Std/**"
                    elif parts[:3] == ["lib", "lean", "Lean"] and len(parts) > 3:
                        key = "lib/lean/Lean/**"
                    else:
                        key = "top_level"
                    by_top[key] = by_top.get(key, 0) + 1
                fanout[tag] = {"uncovered_count": len(unc), "by_bucket": by_top, "top_level_files": sorted(r for r in unc if len(r.split("/")) == 3)}
            sys_info["std_lean_fanout"] = fanout

        if not args.skip_sysroot_tamper:
            hc = os.path.join(W, "sysroot_copy")
            run_cmd(["cp", "-al", args.lean435, hc], env={"PATH": "/usr/bin:/bin"})
            # Tamper Init/Prelude.ir: rejected by full pin, ignored by olean-only scope
            ir_p = os.path.join(hc, "lib", "lean", "Init", "Prelude.ir")
            orig_ir = open(ir_p, "rb").read()
            tmp_ir = ir_p + ".tmp"
            bad_ir = bytearray(orig_ir); bad_ir[len(bad_ir)//2] ^= 0x01
            open(tmp_ir, "wb").write(bad_ir); os.chmod(tmp_ir, 0o644); os.replace(tmp_ir, ir_p)
            ok_full, rs_full, _ = manifest_verify(hc, pin)
            ok_ir_lean = run_cmd([os.path.join(hc, "bin", "lean"), "Base.lean", "-o", "BaseT.olean"], cwd=pg,
                                 env={"PATH": os.path.join(hc, "bin"), "LEAN_PATH": os.path.join(hc, "lib", "lean") + ":" + pg})[0]
            # Restore link
            tmp_res = ir_p + ".res"; os.link(os.path.join(args.lean435, "lib/lean/Init/Prelude.ir"), tmp_res); os.replace(tmp_res, ir_p)

            # Std.Sat.CNF.Literal silent semantic tamper
            src_lit = os.path.join(args.lean435, "src/lean/Std/Sat/CNF/Literal.lean")
            sat_res = {}
            if os.path.exists(src_lit):
                fg = os.path.join(W, "fg", "Std/Sat/CNF"); os.makedirs(fg); fgo = os.path.join(W, "fgo"); os.makedirs(fgo)
                orig_s = open(src_lit).read()
                forged_s = orig_s.replace("def negate (l : Literal α) : Literal α := (l.1, !l.2)", "def negate (l : Literal α) : Literal α := (l.1, l.2)")
                write_file(os.path.join(fg, "Literal.lean"), forged_s)
                rc_f = run_cmd([lean_exe, "--root=.", "Std/Sat/CNF/Literal.lean", "-o", os.path.join(fgo, "Literal.olean"), "-i", os.path.join(fgo, "Literal.ilean")],
                               cwd=os.path.join(W, "fg"), env={"PATH": pin_bin, "LEAN_PATH": pin_lib})[0]
                for fn in sorted(os.listdir(fgo)):
                    dst = os.path.join(hc, "lib/lean/Std/Sat/CNF", fn)
                    tmp = dst + ".tmp"; open(tmp, "wb").write(open(os.path.join(fgo, fn), "rb").read()); os.chmod(tmp, 0o644); os.replace(tmp, dst)
                ok_sat_pin, _, _ = manifest_verify(hc, pin)
                sd_dir = os.path.join(W, "sd"); os.makedirs(sd_dir)
                write_file(os.path.join(sd_dir, "BadNeg.lean"),
                           "import Std.Sat.CNF.Literal\ntheorem bad_neg : Std.Sat.Literal.negate ((1 : Nat), true) = ((1 : Nat), true) := rfl\n")
                rc_tampered = run_cmd([os.path.join(hc, "bin", "lean"), "BadNeg.lean", "-o", "BadNeg.olean"], cwd=sd_dir,
                                      env={"PATH": os.path.join(hc, "bin"), "LEAN_PATH": os.path.join(hc, "lib", "lean") + ":" + sd_dir})[0]
                _, nd_bad, _, _ = run_cmd([os.path.join(hc, "bin", "leanexport"), "BadNeg", "--", "bad_neg"], cwd=sd_dir,
                                          env={"PATH": os.path.join(hc, "bin"), "LEAN_PATH": os.path.join(hc, "lib", "lean") + ":" + sd_dir})
                nan_bad = run_nanoda(nanoda_exe, W, nd_bad)[0] if (nanoda_exe and os.path.exists(nanoda_exe) and nd_bad) else None
                rc_genuine = run_cmd([lean_exe, "BadNeg.lean", "-o", "BadNegG.olean"], cwd=sd_dir, env={"PATH": pin_bin, "LEAN_PATH": pin_lib + ":" + sd_dir})[0]
                sat_res = {
                    "forge_compile_rc": rc_f, "init_manifest_accepts": ok_sat_pin,
                    "tampered_lean_rc": rc_tampered, "tampered_nanoda_rc": nan_bad,
                    "genuine_lean_rc": rc_genuine,
                }
            sys_info["tamper_checks"] = {
                "init_ir_tamper_rejected_by_full_manifest": not ok_full,
                "init_ir_tamper_reason": rs_full,
                "init_ir_tamper_lean_rc": ok_ir_lean,
                "std_sat_tamper": sat_res,
            }

        report["sysroot"] = sys_info

        # 4. Decode public fixtures
        fdir = args.fixtures_dir
        der_p = os.path.join(fdir, "real_fulcio_sigstore_js_release.der")
        app_p = os.path.join(fdir, "real_uv_run_48565260873_approvals.json")
        fx_res = {}
        if args.openssl and os.path.exists(der_p):
            dec = decode_fulcio_der(args.openssl, der_p)
            fx_res["fulcio"] = {
                "der_bytes": os.path.getsize(der_p),
                "der_sha256": sha256_file(der_p),
                "san": dec["san"],
                "metadata": dec["metadata"],
                "legacy_untagged_oids": sorted(k for k, v in dec["oids"].items() if not v["der_utf8string"]),
                "utf8string_oids": sorted(k for k, v in dec["oids"].items() if v["der_utf8string"]),
                "has_oid_1_23": "1.3.6.1.4.1.57264.1.23" in dec["oids"],
                "sha_oids": {k: dec["oids"][k]["value"] for k in ("1.3.6.1.4.1.57264.1.3", "1.3.6.1.4.1.57264.1.10", "1.3.6.1.4.1.57264.1.13", "1.3.6.1.4.1.57264.1.19") if k in dec["oids"]},
            }
        if os.path.exists(app_p):
            app = json.load(open(app_p))
            fx_res["github_approvals"] = {
                "json_bytes": os.path.getsize(app_p),
                "json_sha256": sha256_file(app_p),
                "entry_count": len(app),
                "top_keys": sorted(app[0].keys()) if app else [],
                "user_keys": sorted(app[0]["user"].keys()) if app else [],
                "user_type": app[0]["user"].get("type") if app else None,
                "user_login": app[0]["user"].get("login") if app else None,
                "user_id": app[0]["user"].get("id") if app else None,
                "state": app[0].get("state") if app else None,
                "environments_count": len(app[0].get("environments", [])) if app else 0,
                "environment_names": [e.get("name") for e in app[0].get("environments", [])] if app else [],
                "has_created_at": "created_at" in (app[0] if app else {}),
            }
        report["fixtures"] = fx_res

    out_s = json.dumps(report, indent=2, sort_keys=True)
    if args.json_out:
        write_file(args.json_out, out_s + "\n")
    print(out_s)


if __name__ == "__main__":
    main()
