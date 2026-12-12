#!/usr/bin/env python3
"""Zero-dependency ELF64 2-part positive static-PIE musl discriminator.

Parses ELF64 headers, program headers (`PT_INTERP`, `PT_DYNAMIC`, `PT_NOTE`),
section headers (`.init`, `.fini`, `.init_array`, `.rela.*`, `.symtab`, `.dynsym`),
GNU notes (`NT_GNU_ABI_TAG = 1`, `NT_GNU_BUILD_ID = 3`), relocations
(`R_X86_64_IRELATIVE = 37`, `R_AARCH64_IRELATIVE = 1032`), and symbols directly
from binary bytes without depending on external `readelf` output formatting.

2-Part Positive Static-PIE musl Acceptance Predicate:
  Part 1 (Static-PIE Structural Invariant):
    - `e_type == ET_DYN (3)`
    - `PT_INTERP` absent (`0`)
    - `PT_DYNAMIC` present AND `DT_NEEDED == 0`
  Part 2 (Zero-glibc / Zero-IFUNC / Zero-dlopen Musl Invariant):
    - `NT_GNU_ABI_TAG` (`name == "GNU"`, `type == 1`) absent (`0`)
      (allows optional `NT_GNU_BUILD_ID` (`type == 3`) and `NT_GNU_PROPERTY_TYPE_0` (`type == 5`))
    - `R_X86_64_IRELATIVE` / `R_AARCH64_IRELATIVE` count == `0`
    - `STT_GNU_IFUNC` (`st_info & 0xf == 10`) count == `0`
    - `.init_array` entry count <= `1` (`1` for musl `std`, `0` for `#![no_std]` static-PIE)
    - `_dl_open` / `dlopen` / `__libc_dlopen_mode` / `gconv` / `nss` symbol count == `0`
    - Absent `GNU C Library` string marker (survives `strip --strip-all`)

Usage:
  python3 elf_musl_discriminator.py <elf_path> [<elf_path> ...]
"""

import json
import os
import struct
import sys

ET_EXEC = 2
ET_DYN = 3
EM_X86_64 = 62
EM_AARCH64 = 183

PT_DYNAMIC = 2
PT_INTERP = 3
PT_NOTE = 4

DT_NULL = 0
DT_NEEDED = 1
DT_STRTAB = 5
DT_FLAGS = 30
DT_FLAGS_1 = 0x6ffffffb

SHT_SYMTAB = 2
SHT_RELA = 4
SHT_NOTE = 7
SHT_DYNSYM = 11
SHT_INIT_ARRAY = 14
SHT_FINI_ARRAY = 15

STT_GNU_IFUNC = 10

R_X86_64_IRELATIVE = 37
R_AARCH64_IRELATIVE = 1032

NT_GNU_ABI_TAG = 1
NT_GNU_BUILD_ID = 3
NT_GNU_PROPERTY_TYPE_0 = 5


def read_cstr(blob: bytes, off: int) -> str:
    if off < 0 or off >= len(blob):
        return ""
    end = blob.find(b"\x00", off)
    if end == -1:
        end = len(blob)
    return blob[off:end].decode("utf-8", errors="replace")


def align4(n: int) -> int:
    return (n + 3) & ~3


def parse_notes(blob: bytes, offset: int, size: int, p_align: int = 4):
    notes = []
    pos = offset
    end = min(len(blob), offset + size)
    step_align = 8 if p_align == 8 else 4
    while pos + 12 <= end:
        namesz, descsz, ntype = struct.unpack_from("<III", blob, pos)
        pos += 12
        if namesz == 0 and descsz == 0 and ntype == 0:
            break
        name_raw = blob[pos : pos + namesz]
        name = name_raw.rstrip(b"\x00").decode("utf-8", errors="replace")
        pos += (namesz + (step_align - 1)) & ~(step_align - 1) if step_align == 8 else align4(namesz)
        desc = blob[pos : pos + descsz]
        pos += (descsz + (step_align - 1)) & ~(step_align - 1) if step_align == 8 else align4(descsz)
        notes.append({"name": name, "type": ntype, "descsz": descsz, "desc_hex": desc[:16].hex()})
    return notes


def inspect_elf64(path: str) -> dict:
    with open(path, "rb") as f:
        data = f.read()

    if len(data) < 64 or data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        return {"path": path, "error": "not ELF64 little-endian", "accept_musl_static_pie": False}

    (
        e_type, e_machine, _e_version, e_entry, e_phoff, e_shoff,
        _e_flags, _e_ehsize, e_phentsize, e_phnum, e_shentsize, e_shnum, e_shstrndx
    ) = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)

    # Program headers
    pt_interp = None
    has_pt_dynamic = False
    pt_dynamic_off = pt_dynamic_sz = 0
    notes = []
    seen_note_keys = set()

    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, p_flags, p_offset, p_vaddr, _p_paddr, p_filesz, p_memsz, p_align = struct.unpack_from(
            "<IIQQQQQQ", data, off
        )
        if p_type == PT_INTERP:
            pt_interp = data[p_offset : p_offset + p_filesz].rstrip(b"\x00").decode("utf-8", errors="replace")
        elif p_type == PT_DYNAMIC:
            has_pt_dynamic = True
            pt_dynamic_off, pt_dynamic_sz = p_offset, p_filesz
        elif p_type == PT_NOTE:
            for n in parse_notes(data, p_offset, p_filesz, p_align):
                key = (n["name"], n["type"], n["descsz"])
                if key not in seen_note_keys:
                    seen_note_keys.add(key)
                    notes.append(n)

    # Dynamic entries (DT_NEEDED)
    dt_needed_count = 0
    dt_flags = 0
    dt_flags_1 = 0
    if has_pt_dynamic and pt_dynamic_sz >= 16:
        pos = pt_dynamic_off
        end = min(len(data), pt_dynamic_off + pt_dynamic_sz)
        while pos + 16 <= end:
            d_tag, d_val = struct.unpack_from("<qQ", data, pos)
            pos += 16
            if d_tag == DT_NULL:
                break
            elif d_tag == DT_NEEDED:
                dt_needed_count += 1
            elif d_tag == DT_FLAGS:
                dt_flags = d_val
            elif d_tag == DT_FLAGS_1:
                dt_flags_1 = d_val

    # Section headers
    sections = []
    if e_shoff > 0 and e_shnum > 0:
        shstr_off = e_shoff + e_shstrndx * e_shentsize
        shstr_file_off = struct.unpack_from("<Q", data, shstr_off + 24)[0]
        shstr_size = struct.unpack_from("<Q", data, shstr_off + 32)[0]
        shstrtab = data[shstr_file_off : shstr_file_off + shstr_size]
        for i in range(e_shnum):
            off = e_shoff + i * e_shentsize
            sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_link, sh_info, sh_addralign, sh_entsize = (
                struct.unpack_from("<IIQQQQIIQQ", data, off)
            )
            sections.append({
                "name": read_cstr(shstrtab, sh_name),
                "type": sh_type,
                "offset": sh_offset,
                "size": sh_size,
                "link": sh_link,
                "entsize": sh_entsize,
                "addralign": sh_addralign,
            })

    init_array_entries = 0
    fini_array_entries = 0
    init_bytes_len = 0
    fini_bytes_len = 0
    irelative_count = 0
    ifunc_sym_count = 0
    dlopen_syms = set()
    gconv_syms = set()
    nss_syms = set()
    has_symtab = False

    irel_type = R_X86_64_IRELATIVE if e_machine == EM_X86_64 else R_AARCH64_IRELATIVE

    for s in sections:
        if s["type"] == SHT_INIT_ARRAY or s["name"] == ".init_array":
            init_array_entries += s["size"] // 8
        elif s["type"] == SHT_FINI_ARRAY or s["name"] == ".fini_array":
            fini_array_entries += s["size"] // 8
        elif s["name"] == ".init":
            init_bytes_len = s["size"]
        elif s["name"] == ".fini":
            fini_bytes_len = s["size"]
        elif s["type"] == SHT_NOTE:
            # Also parse section-level notes in case PT_NOTE alignment differed
            for n in parse_notes(data, s["offset"], s["size"], s["addralign"]):
                key = (n["name"], n["type"], n["descsz"])
                if key not in seen_note_keys:
                    seen_note_keys.add(key)
                    notes.append(n)
        elif s["type"] == SHT_RELA and s["entsize"] >= 24:
            pos = s["offset"]
            end = min(len(data), s["offset"] + s["size"])
            while pos + 24 <= end:
                _r_off, r_info, _r_add = struct.unpack_from("<QQq", data, pos)
                pos += s["entsize"]
                if (r_info & 0xffffffff) == irel_type:
                    irelative_count += 1
        elif s["type"] in (SHT_SYMTAB, SHT_DYNSYM) and s["entsize"] >= 24:
            if s["type"] == SHT_SYMTAB:
                has_symtab = True
            strsec = sections[s["link"]] if s["link"] < len(sections) else None
            strtab = data[strsec["offset"] : strsec["offset"] + strsec["size"]] if strsec else b""
            pos = s["offset"]
            end = min(len(data), s["offset"] + s["size"])
            while pos + 24 <= end:
                st_name, st_info, _st_other, _st_shndx, _st_val, _st_size = struct.unpack_from("<IBBHQQ", data, pos)
                pos += s["entsize"]
                if (st_info & 0x0f) == STT_GNU_IFUNC:
                    ifunc_sym_count += 1
                sname = read_cstr(strtab, st_name)
                if not sname:
                    continue
                if "_dl_open" in sname or "__libc_dlopen" in sname or sname in ("dlopen", "__dlopen"):
                    dlopen_syms.add(sname)
                if "gconv" in sname:
                    gconv_syms.add(sname)
                if "nss_" in sname or "__nss" in sname:
                    nss_syms.add(sname)

    gnu_abi_tag_count = sum(1 for n in notes if n["name"] == "GNU" and n["type"] == NT_GNU_ABI_TAG)
    gnu_build_id_count = sum(1 for n in notes if n["name"] == "GNU" and n["type"] == NT_GNU_BUILD_ID)
    has_glibc_banner = b"GNU C Library" in data

    # 2-Part Positive Discriminator Evaluation
    part1_failures = []
    if e_type != ET_DYN:
        part1_failures.append(f"e_type={e_type} != ET_DYN(3)")
    if pt_interp is not None:
        part1_failures.append(f"PT_INTERP present ({pt_interp})")
    if not has_pt_dynamic:
        part1_failures.append("PT_DYNAMIC absent")
    if dt_needed_count != 0:
        part1_failures.append(f"DT_NEEDED={dt_needed_count} != 0")

    part2_failures = []
    if gnu_abi_tag_count != 0:
        part2_failures.append(f"NT_GNU_ABI_TAG present ({gnu_abi_tag_count})")
    if irelative_count != 0:
        part2_failures.append(f"IRELATIVE={irelative_count} != 0")
    if ifunc_sym_count != 0:
        part2_failures.append(f"STT_GNU_IFUNC={ifunc_sym_count} != 0")
    if init_array_entries > 1:
        part2_failures.append(f".init_array entries={init_array_entries} > 1")
    if dlopen_syms or gconv_syms or nss_syms:
        part2_failures.append(
            f"glibc_dl_syms(dlopen={len(dlopen_syms)},gconv={len(gconv_syms)},nss={len(nss_syms)})"
        )
    if has_glibc_banner:
        part2_failures.append("GNU C Library banner present")

    accept = (len(part1_failures) == 0) and (len(part2_failures) == 0)
    return {
        "path": os.path.basename(path),
        "size_bytes": len(data),
        "e_type": {ET_EXEC: "ET_EXEC", ET_DYN: "ET_DYN"}.get(e_type, str(e_type)),
        "stripped_symtab": not has_symtab,
        "pt_interp": pt_interp,
        "dt_needed": dt_needed_count,
        "notes": [(n["name"], n["type"], n["descsz"]) for n in notes],
        "nt_gnu_abi_tag": gnu_abi_tag_count,
        "nt_gnu_build_id": gnu_build_id_count,
        "irelative": irelative_count,
        "stt_gnu_ifunc": ifunc_sym_count,
        "init_array_entries": init_array_entries,
        "fini_array_entries": fini_array_entries,
        "init_bytes": init_bytes_len,
        "fini_bytes": fini_bytes_len,
        "dlopen_syms": len(dlopen_syms),
        "gconv_syms": len(gconv_syms),
        "nss_syms": len(nss_syms),
        "has_glibc_banner": has_glibc_banner,
        "part1_ok": len(part1_failures) == 0,
        "part2_ok": len(part2_failures) == 0,
        "part1_failures": part1_failures,
        "part2_failures": part2_failures,
        "accept_musl_static_pie": accept,
    }


def main():
    if len(sys.argv) < 2:
        sys.exit("Usage: elf_musl_discriminator.py <elf_path> [<elf_path> ...]")
    out = [inspect_elf64(p) for p in sys.argv[1:]]
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
