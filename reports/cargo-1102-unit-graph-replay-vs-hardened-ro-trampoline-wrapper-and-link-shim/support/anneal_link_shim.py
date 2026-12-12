#!/usr/bin/env python3
"""Minimal `anneal-link-shim`: sterile env, positive `cc` argv allowlist, `-Wl,-t` 4-class
total input classification, and relocation-aware ELF64 `.init`/`.fini`/`.init_array` audit."""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys


ALLOWED_EXACT_FLAGS = {
    "-m64",
    "-pie",
    "-shared",
    "-nodefaultlibs",
    "-fuse-ld=lld",
    "-Wl,--as-needed",
    "-Wl,-Bstatic",
    "-Wl,-Bdynamic",
    "-Wl,--eh-frame-hdr",
    "-Wl,-z,noexecstack",
    "-Wl,--gc-sections",
    "-Wl,-z,relro,-z,now",
    "-Wl,--no-undefined-version",
    "-Wl,--export-dynamic",
    "-Wl,-O1",
    "-Wl,--strip-debug",
    "-Wl,--discard-all",
    "-Wl,--icf=all",
    "-Wl,--build-id=none",
    "-Wl,--hash-style=gnu",
    "-rdynamic",
    "-static-pie",
    "-nostartfiles",
}

ALLOWED_SYSTEM_LIBS = {
    "gcc_s",
    "util",
    "rt",
    "pthread",
    "m",
    "dl",
    "c",
    "gcc",
    "unwind",
}

SYSTEM_CRT_AND_LIB_RE = re.compile(
    r"^(?:Scrt1|crt1|crti|crtn|crtbeginS|crtendS|crtbegin|crtend|crtbeginT|crtendT)\.o$"
    r"|^lib(?:gcc_s|gcc|c|c_nonshared|m|mvec|pthread|dl|rt|util)\.(?:so(?:\.[0-9]+)*|a)$"
    r"|^ld-linux-x86-64\.so\.2$"
)

EXPORT_SYM_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.$]*$")


def read_elf64_sections_and_syms(path: Path) -> dict:
    data = path.read_bytes()
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        raise ValueError(f"not ELF64 LE: {path}")
    e_shoff = struct.unpack_from("<Q", data, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
    shdrs = []
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        fields = struct.unpack_from("<IIQQQQIIQQ", data, off)
        shdrs.append(
            {
                "sh_name": fields[0],
                "sh_type": fields[1],
                "sh_flags": fields[2],
                "sh_addr": fields[3],
                "sh_offset": fields[4],
                "sh_size": fields[5],
                "sh_link": fields[6],
                "sh_info": fields[7],
                "sh_addralign": fields[8],
                "sh_entsize": fields[9],
            }
        )
    shstr_off = shdrs[e_shstrndx]["sh_offset"]

    def cstr(base: int, idx: int) -> str:
        end = data.index(b"\x00", base + idx)
        return data[base + idx : end].decode("utf-8", errors="replace")

    sections: dict[str, dict] = {}
    for s in shdrs:
        name = cstr(shstr_off, s["sh_name"])
        s["name"] = name
        s["bytes"] = data[s["sh_offset"] : s["sh_offset"] + s["sh_size"]] if s["sh_type"] != 8 else b""
        sections[name] = s

    # Parse .symtab (if present) for address -> symbol names
    addr_to_syms: dict[int, list[str]] = {}
    if ".symtab" in sections and ".strtab" in sections:
        symsec = sections[".symtab"]
        str_off = sections[".strtab"]["sh_offset"]
        entsize = symsec["sh_entsize"] or 24
        for off in range(symsec["sh_offset"], symsec["sh_offset"] + symsec["sh_size"], entsize):
            st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from("<IBBHQQ", data, off)
            if st_name != 0 and st_value != 0:
                sname = cstr(str_off, st_name)
                addr_to_syms.setdefault(st_value, []).append(sname)

    # Parse .rela.dyn for R_X86_64_RELATIVE (type 8)
    rel_map: dict[int, tuple[int, int]] = {}
    if ".rela.dyn" in sections:
        rsec = sections[".rela.dyn"]
        entsize = rsec["sh_entsize"] or 24
        for off in range(rsec["sh_offset"], rsec["sh_offset"] + rsec["sh_size"], entsize):
            r_offset, r_info, r_addend = struct.unpack_from("<QQq", data, off)
            r_type = r_info & 0xFFFFFFFF
            rel_map[r_offset] = (r_type, r_addend)

    return {"sections": sections, "addr_to_syms": addr_to_syms, "rel_map": rel_map}


def is_under(path_str: str, roots: list[str]) -> bool:
    rp = os.path.realpath(path_str)
    for r in roots:
        if not r:
            continue
        rr = os.path.realpath(r)
        if rp == rr or rp.startswith(rr + os.sep):
            return True
    return False


def expand_rsp_args(argv: list[str], rustc_tmp_roots: list[str]) -> tuple[list[str], list[str]]:
    expanded: list[str] = []
    errors: list[str] = []
    for a in argv:
        if a.startswith("@"):
            p = a[1:]
            # Allow response files ONLY if inside rustc's temp dir (rustcXXXXXX/linker-arguments)
            if not (os.path.basename(p) == "linker-arguments" and "rustc" in os.path.basename(os.path.dirname(p))):
                errors.append(f"disallowed response file: {a}")
                continue
            try:
                raw = Path(p).read_text(encoding="utf-8")
            except OSError as e:
                errors.append(f"unreadable response file {p}: {e}")
                continue
            import shlex
            expanded.extend(shlex.split(raw))
        else:
            expanded.append(a)
    return expanded, errors


def check_positive_argv_allowlist(
    argv: list[str], sysroot: str, allowed_build_roots: list[str]
) -> tuple[str | None, set[str], list[str]]:
    out_path: str | None = None
    explicit_inputs: set[str] = set()
    rejections: list[str] = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a in ALLOWED_EXACT_FLAGS:
            i += 1
        elif a == "-o" and i + 1 < len(argv):
            out_path = argv[i + 1]
            i += 2
        elif a == "-L" and i + 1 < len(argv):
            d = argv[i + 1]
            if not (is_under(d, [sysroot, "/usr/lib", "/lib", *allowed_build_roots]) or "rustc" in d):
                rejections.append(f"disallowed -L dir: {d}")
            i += 2
        elif a.startswith("-L") and len(a) > 2:
            d = a[2:]
            if not (is_under(d, [sysroot, "/usr/lib", "/lib", *allowed_build_roots]) or "rustc" in d):
                rejections.append(f"disallowed -L dir: {d}")
            i += 1
        elif a == "-l" and i + 1 < len(argv):
            lib = argv[i + 1]
            if lib not in ALLOWED_SYSTEM_LIBS:
                rejections.append(f"disallowed -l lib: {lib}")
            i += 2
        elif a.startswith("-l") and len(a) > 2:
            lib = a[2:]
            if lib not in ALLOWED_SYSTEM_LIBS:
                rejections.append(f"disallowed -l lib: {lib}")
            i += 1
        elif a.startswith("-B"):
            bdir = a[2:]
            if not is_under(bdir, [sysroot]):
                rejections.append(f"disallowed -B dir outside sysroot: {a}")
            i += 1
        elif a.startswith("-Wl,--version-script="):
            vs = a.split("=", 1)[1]
            if not (os.path.basename(vs) == "list" and "rustc" in os.path.basename(os.path.dirname(vs))):
                rejections.append(f"disallowed version-script outside rustc tmpdir: {a}")
            i += 1
        elif a.startswith("-Wl,--export-dynamic-symbol="):
            sym = a.split("=", 1)[1]
            if not EXPORT_SYM_RE.match(sym):
                rejections.append(f"disallowed export-dynamic-symbol: {a}")
            i += 1
        elif a.startswith("-Wl,-rpath,"):
            rp = a.split(",", 2)[2]
            if not is_under(rp, [sysroot, *allowed_build_roots]):
                rejections.append(f"disallowed rpath: {a}")
            i += 1
        elif not a.startswith("-"):
            # Positional object / archive / shared object input from rustc
            bn = os.path.basename(a)
            in_rustc_tmp = "rustc" in os.path.basename(os.path.dirname(a))
            if not (
                a.endswith((".rcgu.o", ".rlib", ".so"))
                or (in_rustc_tmp and bn in ("symbols.o", "rmeta.o"))
                or ".so." in bn
            ):
                rejections.append(f"disallowed positional non-rustc input: {a}")
            else:
                explicit_inputs.add(os.path.realpath(a))
            i += 1
        else:
            rejections.append(f"disallowed flag (not in positive allowlist): {a}")
            i += 1
    return out_path, explicit_inputs, rejections


def classify_trace_input(
    line: str,
    sysroot: str,
    allowed_build_roots: list[str],
    explicit_inputs: set[str],
    allowlisted_native: set[str],
) -> str | None:
    s = line.strip()
    if not s:
        return "skip"
    if s.startswith("(") and ")" in s:
        base_path = s[1 : s.index(")")]
    elif "(" in s and s.endswith(")"):
        base_path = s[: s.index("(")]
    else:
        base_path = s
    if not os.path.isabs(base_path) and not os.path.exists(base_path):
        return None
    rp = os.path.realpath(base_path)

    # Class 2: Rust sysroot
    if is_under(rp, [sysroot]):
        return "class2_rust_sysroot"

    # Class 3: Pinned system CRT and standard C/runtime libraries under /usr/lib or /lib
    if is_under(rp, ["/usr/lib", "/lib", "/lib64"]):
        if SYSTEM_CRT_AND_LIB_RE.match(os.path.basename(rp)):
            return "class3_system_crt_libc"
        return None

    # Class 1: Verified/captured Rust build unit object/archive explicitly passed on rustc's argv
    if rp in explicit_inputs and (
        is_under(rp, allowed_build_roots) or "rustc" in os.path.basename(os.path.dirname(rp))
    ):
        return "class1_rust_unit_object"

    # Class 4: Explicit allowlisted native library
    if rp in allowlisted_native:
        return "class4_allowlisted_native"

    return None


def audit_elf_init_fini(out_path: Path) -> list[str]:
    errs: list[str] = []
    elf = read_elf64_sections_and_syms(out_path)
    secs = elf["sections"]
    addr_to_syms = elf["addr_to_syms"]
    rel_map = elf["rel_map"]

    # Reference crti.o / crtn.o
    crti = read_elf64_sections_and_syms(Path("/usr/lib/x86_64-linux-gnu/crti.o"))["sections"]
    crtn = read_elf64_sections_and_syms(Path("/usr/lib/x86_64-linux-gnu/crtn.o"))["sections"]
    expected_init = crti[".init"]["bytes"] + crtn[".init"]["bytes"]
    expected_fini = crti[".fini"]["bytes"] + crtn[".fini"]["bytes"]

    if ".init" in secs:
        got_init = secs[".init"]["bytes"]
        if len(got_init) != len(expected_init):
            errs.append(f".init length mismatch: got {len(got_init)}, expected {len(expected_init)}")
        elif got_init[:7] + got_init[11:] != expected_init[:7] + expected_init[11:]:
            errs.append(".init bytes outside [7..11) __gmon_start__ GOT reloc differ from crti.o+crtn.o")

    if ".fini" in secs:
        got_fini = secs[".fini"]["bytes"]
        if got_fini != expected_fini:
            errs.append(".fini bytes differ from crti.o+crtn.o")

    if ".preinit_array" in secs and secs[".preinit_array"]["sh_size"] > 0:
        errs.append(f"non-empty .preinit_array ({secs['.preinit_array']['sh_size']} bytes)")

    def resolve_array_targets(sec_name: str) -> list[tuple[int, int, list[str]]]:
        if sec_name not in secs:
            return []
        sec = secs[sec_name]
        res = []
        raw = sec["bytes"]
        base_vaddr = sec["sh_addr"]
        for off in range(0, len(raw), 8):
            slot_vaddr = base_vaddr + off
            if slot_vaddr in rel_map and rel_map[slot_vaddr][0] == 8:  # R_X86_64_RELATIVE
                target_vaddr = rel_map[slot_vaddr][1]
            else:
                target_vaddr = struct.unpack_from("<Q", raw, off)[0]
            syms = addr_to_syms.get(target_vaddr, [])
            res.append((slot_vaddr, target_vaddr, syms))
        return res

    for slot, tgt, syms in resolve_array_targets(".init_array"):
        allowed = any(
            (s == "frame_dummy") or ("ARGV_INIT_ARRAY" in s and "init_wrapper" in s)
            for s in syms
        )
        if not allowed:
            errs.append(f"disallowed .init_array entry at 0x{slot:x} -> 0x{tgt:x} (syms={syms})")

    for slot, tgt, syms in resolve_array_targets(".fini_array"):
        allowed = any(s == "__do_global_dtors_aux" for s in syms)
        if not allowed:
            errs.append(f"disallowed .fini_array entry at 0x{slot:x} -> 0x{tgt:x} (syms={syms})")

    return errs


def main() -> int:
    raw_argv = sys.argv[1:]
    # Read shim config from fixed control env vars BEFORE clearing env for cc!
    sysroot = os.environ["ANNEAL_SHIM_SYSROOT"]
    build_roots = [p for p in os.environ.get("ANNEAL_SHIM_BUILD_ROOTS", "").split(":") if p]
    log_path = os.environ.get("ANNEAL_SHIM_LOG")
    allowlisted_native = set(
        os.path.realpath(p)
        for p in os.environ.get("ANNEAL_SHIM_ALLOW_NATIVE", "").split(":")
        if p
    )

    # Check if any dangerous or user env vars leaked into linker process env!
    leaked_env = sorted(
        k
        for k in os.environ
        if k in ("LIBRARY_PATH", "COMPILER_PATH", "GCC_EXEC_PREFIX", "LD_PRELOAD", "LD_LIBRARY_PATH")
        or k.startswith("CARGO_PKG_")
        or k == "USER_SECRET_ENV"
    )

    expanded_argv, rsp_errs = expand_rsp_args(raw_argv, build_roots)
    out_path_str, explicit_inputs, argv_errs = check_positive_argv_allowlist(expanded_argv, sysroot, build_roots)

    record = {
        "out": out_path_str,
        "leaked_env_seen_by_shim": leaked_env,
        "rsp_errs": rsp_errs,
        "argv_errs": argv_errs,
        "trace_counts": {},
        "trace_rejects": [],
        "elf_errs": [],
        "status": "pending",
    }

    def emit_log() -> None:
        if log_path:
            with open(log_path, "a", encoding="utf-8") as f:
                f.write(json.dumps(record) + "\n")

    if rsp_errs or argv_errs or out_path_str is None:
        record["status"] = "rejected_argv"
        emit_log()
        sys.stderr.write(f"anneal-link-shim: REJECTED argv: {rsp_errs + argv_errs}\n")
        return 101

    # Invoke /usr/bin/cc with env_clear() + -Wl,-t!
    sterile_env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
    cc_cmd = ["/usr/bin/cc", *raw_argv, "-Wl,-t"]
    proc = subprocess.run(cc_cmd, env=sterile_env, text=True, capture_output=True)
    if proc.returncode != 0:
        record["status"] = "cc_failed"
        record["cc_stderr"] = proc.stderr[-500:]
        emit_log()
        sys.stderr.write(proc.stderr)
        return proc.returncode

    # Classify 100% of `-Wl,-t` resolved linker inputs into the 4 classes
    counts: dict[str, int] = {}
    rejects: list[str] = []
    for line in proc.stdout.splitlines():
        cls = classify_trace_input(line, sysroot, build_roots, explicit_inputs, allowlisted_native)
        if cls == "skip":
            continue
        if cls is None:
            rejects.append(line.strip())
        else:
            counts[cls] = counts.get(cls, 0) + 1
    record["trace_counts"] = counts
    record["trace_rejects"] = rejects

    out_path = Path(out_path_str)
    if rejects:
        record["status"] = "rejected_trace"
        if out_path.exists():
            out_path.unlink()
        emit_log()
        sys.stderr.write(f"anneal-link-shim: REJECTED unclassified linker inputs: {rejects}\n")
        return 102

    # Post-link relocation-aware ELF64 .init / .fini / .init_array / .fini_array audit
    elf_errs = audit_elf_init_fini(out_path)
    record["elf_errs"] = elf_errs
    if elf_errs:
        record["status"] = "rejected_elf"
        if out_path.exists():
            out_path.unlink()
        emit_log()
        sys.stderr.write(f"anneal-link-shim: REJECTED ELF init/fini audit: {elf_errs}\n")
        return 103

    record["status"] = "ok"
    emit_log()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
