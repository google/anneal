#!/usr/bin/env python3
import argparse
import json
import os
import struct
import subprocess
import tempfile


def run_cmd(cmd, cwd=None):
    env = os.environ.copy()
    for var in (
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
        "RUSTFLAGS",
        "CARGO_ENCODED_RUSTFLAGS",
        "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER",
    ):
        env.pop(var, None)
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    return {"rc": p.returncode, "stdout": p.stdout.strip(), "stderr": p.stderr.strip()}


def parse_elf64_syms_and_sections(data: bytes):
    if len(data) < 64 or data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        return None
    e_shoff = struct.unpack_from("<Q", data, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
    if e_shoff == 0 or e_shnum == 0:
        return {"sections": [], "defined_syms": [], "has_bitcode": False}
    shdrs = []
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        shdrs.append(struct.unpack_from("<IIQQQQIIQQ", data, off))
    shstr_off = shdrs[e_shstrndx][4]
    shstr_sz = shdrs[e_shstrndx][5]
    shstr = data[shstr_off:shstr_off + shstr_sz]

    def get_str(tbl, idx):
        end = tbl.find(b"\x00", idx)
        if end == -1:
            end = len(tbl)
        return tbl[idx:end].decode("utf-8", errors="replace")

    sec_names = [get_str(shstr, s[0]) for s in shdrs]
    has_bitcode = any(n in (".llvmbc", ".llvmcmd") for n in sec_names)

    defined_syms = []
    for s in shdrs:
        sh_type, sh_offset, sh_size, sh_link, sh_entsize = s[1], s[4], s[5], s[6], s[9]
        if sh_type in (2, 11):
            str_s = shdrs[sh_link]
            strtbl = data[str_s[4]:str_s[4] + str_s[5]]
            entsz = sh_entsize or 24
            for off in range(sh_offset, sh_offset + sh_size, entsz):
                st_name, st_info, _st_other, st_shndx, _st_val, _st_size = struct.unpack_from("<IBBHQQ", data, off)
                bind = st_info >> 4
                stype = st_info & 0x0F
                if st_shndx != 0 and bind in (1, 2):
                    name = get_str(strtbl, st_name)
                    if name:
                        defined_syms.append({
                            "name": name,
                            "bind": "WEAK" if bind == 2 else "GLOBAL",
                            "type": stype,
                            "shndx": st_shndx,
                        })
    return {"sections": sec_names, "defined_syms": defined_syms, "has_bitcode": has_bitcode}


def audit_prelink_inputs(archive_paths):
    findings = []
    global_defs = {}
    weak_defs = []
    bitcode_members = []

    for path in archive_paths:
        data = open(path, "rb").read()
        if data.startswith(b"!<thin>\n"):
            findings.append({"kind": "thin_archive", "path": os.path.basename(path)})
            continue
        if data[:4] == b"\x7fELF":
            info = parse_elf64_syms_and_sections(data)
            for s in info["defined_syms"]:
                if s["bind"] == "WEAK":
                    weak_defs.append((os.path.basename(path), "<elf>", s["name"]))
                else:
                    global_defs.setdefault(s["name"], []).append((os.path.basename(path), "<elf>"))
            if info["has_bitcode"]:
                bitcode_members.append((os.path.basename(path), "<elf>"))
            continue
        if not data.startswith(b"!<arch>\n"):
            findings.append({"kind": "unknown_magic", "path": os.path.basename(path)})
            continue
        pos = 8
        longnames = b""
        while pos + 60 <= len(data):
            hdr = data[pos:pos + 60]
            pos += 60
            name_raw = hdr[:16].decode("ascii", errors="replace").rstrip(" ")
            size = int(hdr[48:58].decode("ascii").strip())
            payload = data[pos:pos + size]
            pos += size + (size % 2)
            if name_raw == "//":
                longnames = payload
                continue
            if name_raw in ("/", "/SYM64/"):
                continue
            if name_raw.startswith("/") and name_raw[1:].rstrip("/").isdigit():
                off = int(name_raw[1:].rstrip("/"))
                end = longnames.find(b"/\n", off)
                if end == -1:
                    end = longnames.find(b"\n", off)
                mname = longnames[off:end].decode("utf-8", errors="replace")
            else:
                mname = name_raw.rstrip("/")

            if payload.startswith(b"BC\xc0\xde"):
                bitcode_members.append((os.path.basename(path), mname))
            elif payload[:4] == b"\x7fELF":
                info = parse_elf64_syms_and_sections(payload)
                if info["has_bitcode"]:
                    bitcode_members.append((os.path.basename(path), mname))
                for s in info["defined_syms"]:
                    if s["bind"] == "WEAK":
                        weak_defs.append((os.path.basename(path), mname, s["name"]))
                    else:
                        global_defs.setdefault(s["name"], []).append((os.path.basename(path), mname))

    dup_globals = {k: v for k, v in global_defs.items() if len(v) > 1}
    return {
        "findings": findings,
        "weak_defs": weak_defs,
        "dup_globals": dup_globals,
        "bitcode_members": bitcode_members,
        "clean": (not findings and not weak_defs and not dup_globals and not bitcode_members),
    }


def postlink_symtab_check(bin_path, sym_name):
    data = open(bin_path, "rb").read()
    info = parse_elf64_syms_and_sections(data)
    return [s for s in info["defined_syms"] if s["name"] == sym_name]


def run_probe():
    results = {}
    with tempfile.TemporaryDirectory() as td:
        weak_c = os.path.join(td, "weak.c")
        strong_c = os.path.join(td, "strong.c")
        good_c = os.path.join(td, "good.c")
        main_rs = os.path.join(td, "main.rs")

        with open(weak_c, "w") as f:
            f.write('#include <stdint.h>\n__attribute__((weak)) uint32_t probe_target(void) { return 42; }\n')
        with open(strong_c, "w") as f:
            f.write('#include <stdint.h>\nuint32_t probe_target(void) { return 0xcafebabe; }\nuint32_t helper_hook(void) { return 1; }\n')
        with open(good_c, "w") as f:
            f.write('#include <stdint.h>\nuint32_t probe_target(void) { return 42; }\n')
        with open(main_rs, "w") as f:
            f.write(
                'unsafe extern "C" { fn probe_target() -> u32; }\n'
                'fn main() { println!("0x{:x}", unsafe { probe_target() }); }\n'
            )

        for src, obj in [(weak_c, "weak.o"), (strong_c, "strong.o"), (good_c, "good.o")]:
            r = run_cmd(["gcc", "-c", "-O2", src, "-o", os.path.join(td, obj)])
            assert r["rc"] == 0, r

        run_cmd(["ar", "rcs", os.path.join(td, "libweak.a"), os.path.join(td, "weak.o")])
        run_cmd(["ar", "rcs", os.path.join(td, "libstrong.a"), os.path.join(td, "strong.o")])
        run_cmd(["ar", "rcs", os.path.join(td, "libgood.a"), os.path.join(td, "good.o")])
        run_cmd(["ar", "rcsT", os.path.join(td, "libthin.a"), os.path.join(td, "strong.o")])

        bin_p0 = os.path.join(td, "bin_p0")
        rc_p0 = run_cmd([
            "rustc", "+nightly", "--edition=2024", main_rs, "-o", bin_p0,
            "-C", f"link-arg={os.path.join(td, 'libgood.a')}",
        ])
        out_p0 = run_cmd([bin_p0])
        results["P0_clean_single_global"] = {
            "rustc_rc": rc_p0["rc"],
            "runtime_stdout": out_p0["stdout"],
            "postlink_syms": postlink_symtab_check(bin_p0, "probe_target"),
            "prelink_audit": audit_prelink_inputs([os.path.join(td, "libgood.a")]),
        }

        bin_n1a = os.path.join(td, "bin_n1a")
        rc_n1a = run_cmd([
            "rustc", "+nightly", "--edition=2024", main_rs, "-o", bin_n1a,
            "-C", f"link-arg={os.path.join(td, 'libstrong.a')}",
            "-C", f"link-arg={os.path.join(td, 'libweak.a')}",
        ])
        out_n1a = run_cmd([bin_n1a])
        results["N1a_strong_archive_before_weak_archive"] = {
            "rustc_rc": rc_n1a["rc"],
            "runtime_stdout": out_n1a["stdout"],
            "postlink_syms": postlink_symtab_check(bin_n1a, "probe_target"),
            "prelink_audit": audit_prelink_inputs([
                os.path.join(td, "libstrong.a"),
                os.path.join(td, "libweak.a"),
            ]),
        }

        main2_rs = os.path.join(td, "main2.rs")
        with open(main2_rs, "w") as f:
            f.write(
                'unsafe extern "C" { fn probe_target() -> u32; fn helper_hook() -> u32; }\n'
                'fn main() { println!("0x{:x},{}", unsafe { probe_target() }, unsafe { helper_hook() }); }\n'
            )
        bin_n1b = os.path.join(td, "bin_n1b")
        rc_n1b = run_cmd([
            "rustc", "+nightly", "--edition=2024", main2_rs, "-o", bin_n1b,
            "-C", f"link-arg={os.path.join(td, 'weak.o')}",
            "-C", f"link-arg={os.path.join(td, 'libstrong.a')}",
        ])
        out_n1b = run_cmd([bin_n1b])
        results["N1b_weak_obj_interposed_by_strong_archive"] = {
            "rustc_rc": rc_n1b["rc"],
            "runtime_stdout": out_n1b["stdout"],
            "postlink_syms": postlink_symtab_check(bin_n1b, "probe_target"),
            "prelink_audit": audit_prelink_inputs([
                os.path.join(td, "weak.o"),
                os.path.join(td, "libstrong.a"),
            ]),
        }

        bin_n2 = os.path.join(td, "bin_n2")
        rc_n2 = run_cmd([
            "rustc", "+nightly", "--edition=2024", main_rs, "-o", bin_n2,
            "-C", f"link-arg={os.path.join(td, 'libstrong.a')}",
            "-C", f"link-arg={os.path.join(td, 'libgood.a')}",
        ])
        out_n2 = run_cmd([bin_n2])
        results["N2_duplicate_global_across_archives"] = {
            "rustc_rc": rc_n2["rc"],
            "runtime_stdout": out_n2["stdout"],
            "postlink_syms": postlink_symtab_check(bin_n2, "probe_target"),
            "prelink_audit": audit_prelink_inputs([
                os.path.join(td, "libstrong.a"),
                os.path.join(td, "libgood.a"),
            ]),
        }

        bin_n3 = os.path.join(td, "bin_n3")
        rc_n3 = run_cmd([
            "rustc", "+nightly", "--edition=2024", main_rs, "-o", bin_n3,
            "-C", f"link-arg={os.path.join(td, 'libthin.a')}",
        ])
        out_n3 = run_cmd([bin_n3])
        results["N3_thin_archive"] = {
            "rustc_rc": rc_n3["rc"],
            "runtime_stdout": out_n3["stdout"],
            "prelink_audit": audit_prelink_inputs([os.path.join(td, "libthin.a")]),
        }

        lib_rs = os.path.join(td, "rlib_dep.rs")
        with open(lib_rs, "w") as f:
            f.write("pub fn val() -> u32 { 42 }\n")
        for label, extra in [
            ("rlib_embed_no", ["-C", "embed-bitcode=no"]),
            ("rlib_embed_default", []),
            ("rlib_lto_fat", ["-C", "lto=fat"]),
        ]:
            out_rlib = os.path.join(td, f"lib{label}.rlib")
            rr = run_cmd(["rustc", "+nightly", "--edition=2024", "--crate-type=rlib", "--crate-name=rlib_dep", lib_rs, "-o", out_rlib] + extra)
            results[f"N4_{label}"] = {
                "rustc_rc": rr["rc"],
                "prelink_audit": audit_prelink_inputs([out_rlib]) if rr["rc"] == 0 else None,
            }

    return results


def main():
    ap = argparse.ArgumentParser(description="Probe pre-link archive weak/global interposition and bitcode auditing.")
    ap.add_argument("--out", default=None, help="Optional JSON output path")
    args = ap.parse_args()
    results = run_probe()
    payload = json.dumps(results, indent=2) + "\n"
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            f.write(payload)
    else:
        print(payload, end="")


if __name__ == "__main__":
    main()
