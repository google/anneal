#!/usr/bin/env python3
"""Parameterized .olean raw-heap mmap deserialization mutation probe.
Inspects the packed 88-byte v2/v3 header and feeds targeted byte mutations to
`lean --trust=0`, `leanchecker`, and `leanexport`, recording crash signals vs clean errors."""
import argparse
import json
import os
import signal
import struct
import subprocess
import tempfile
from pathlib import Path


def parse_olean_header(data: bytes) -> dict:
    marker, ver, flags, lver, ghash, base_addr = struct.unpack("<5sBB33s40sQ", data[:88])
    return {
        "total_size": len(data),
        "marker": marker.decode("ascii", errors="replace"),
        "version": ver,
        "flags": flags,
        "gmp_flag": bool(flags & 1),
        "lean_version": lver.rstrip(b"\x00").decode("ascii", errors="replace"),
        "githash": ghash.rstrip(b"\x00").decode("ascii", errors="replace"),
        "base_addr_hex": hex(base_addr),
        "base_addr_aligned_64k": (base_addr % 65536) == 0,
        "root_ptr_hex": hex(struct.unpack("<Q", data[88:96])[0]) if len(data) >= 96 else None,
    }


def classify_rc(rc: int) -> str:
    if rc == 0:
        return "ok(0)"
    if rc > 0:
        return f"clean_error({rc})"
    sig = -rc
    try:
        name = signal.Signals(sig).name
    except ValueError:
        name = f"SIG{sig}"
    return f"CRASH({name}, rc={rc})"


def run_tool(cmd: list[str], env: dict[str, str], cwd: str) -> dict:
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, env=env, cwd=cwd, timeout=20)
        return {"rc": p.returncode, "status": classify_rc(p.returncode), "stderr": p.stderr.strip()[:200]}
    except subprocess.TimeoutExpired:
        return {"rc": -999, "status": "TIMEOUT", "stderr": ""}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--toolchain", required=True, help="Path to Lean v4.35.0 toolchain root")
    ap.add_argument("--json-out", help="Optional path to write JSON output")
    args = ap.parse_args()
    tc = Path(args.toolchain)
    tc_bin, tc_lib = tc / "bin", tc / "lib" / "lean"

    with tempfile.TemporaryDirectory(prefix="olean_mmap_probe_") as td:
        work = Path(td)
        (work / "Target.lean").write_text("prelude\ninductive MyBool : Type where | ff | tt\ndef idb (b : MyBool) : MyBool := b\n", encoding="utf-8")
        (work / "Consumer.lean").write_text("import Target\ndef u : MyBool := idb MyBool.tt\n", encoding="utf-8")
        env = os.environ.copy()
        env["PATH"] = f"{tc_bin}:/usr/bin:/bin"
        env["LEAN_PATH"] = f"{work}:{tc_lib}"

        subprocess.run([str(tc_bin / "lean"), "-R", str(work), "-o", str(work / "Target.olean"), str(work / "Target.lean")],
                       check=True, env=env, cwd=str(work), capture_output=True)
        orig = (work / "Target.olean").read_bytes()
        hdr = parse_olean_header(orig)
        base_addr = struct.unpack("<Q", orig[80:88])[0]
        root_off = struct.unpack("<Q", orig[88:96])[0] - base_addr

        in_region_ptr_off = next(
            (off for off in range(96, len(orig) - 8, 8)
             if base_addr + 96 <= struct.unpack("<Q", orig[off:off + 8])[0] < base_addr + len(orig)),
            None,
        )

        # Build consistently relocated copy at unmappable base_addr = 0x1000 (forces malloc + slow-path walk)
        reloc_base = 0x1000
        reloc = bytearray(orig)
        struct.pack_into("<Q", reloc, 80, reloc_base)
        for off in range(88, len(reloc) - 7, 8):
            val = struct.unpack("<Q", reloc[off:off + 8])[0]
            if base_addr <= val < base_addr + len(orig):
                struct.pack_into("<Q", reloc, off, reloc_base + (val - base_addr))

        mutations: list[tuple[str, bytes]] = [("baseline_valid", orig)]
        b = bytearray(orig); b[0] ^= 0xFF; mutations.append(("header_magic_flip", bytes(b)))
        b = bytearray(orig); b[5] = 99; mutations.append(("header_version_99", bytes(b)))
        b = bytearray(orig); b[6] ^= 1; mutations.append(("header_flags_gmp_flip", bytes(b)))
        b = bytearray(orig); b[7] = ord("X"); mutations.append(("header_lean_version_flip", bytes(b)))
        b = bytearray(orig); b[40] = ord("0") if b[40] != ord("0") else ord("1"); mutations.append(("header_githash_flip", bytes(b)))
        b = bytearray(orig); struct.pack_into("<Q", b, 80, 0x10000); mutations.append(("header_base_addr_mismatch", bytes(b)))
        b = bytearray(orig); struct.pack_into("<Q", b, 88, 0x0000414141414140); mutations.append(("root_ptr_unmapped_0x4141", bytes(b)))
        b = bytearray(orig); struct.pack_into("<Q", b, 88, 0); mutations.append(("root_ptr_null", bytes(b)))
        b = bytearray(orig); b[root_off + 7] = 254; mutations.append(("fastpath_root_tag_external_254", bytes(b)))
        b = bytearray(orig); b[root_off + 7] = 245; mutations.append(("fastpath_root_tag_closure_245", bytes(b)))
        b = bytearray(orig); struct.pack_into("<i", b, root_off, 1); mutations.append(("root_obj_rc_nonpersistent_1", bytes(b)))
        if in_region_ptr_off is not None:
            b = bytearray(orig); struct.pack_into("<Q", b, in_region_ptr_off, 0x0000424242424240); mutations.append(("interior_ptr_unmapped_0x4242", bytes(b)))
        b = bytearray(orig); b[5] = 3; struct.pack_into("<Q", b, 88, 0x10000000); mutations.append(("v3_header_oob_data_size", bytes(b)))
        mutations.append(("truncated_after_header_88B", orig[:88]))
        mutations.append(("slowpath_clean_reloc_0x1000", bytes(reloc)))
        b = bytearray(reloc); b[root_off + 7] = 254; mutations.append(("slowpath_root_tag_external_254", bytes(b)))

        results = []
        for name, data in mutations:
            (work / "Target.olean").write_bytes(data)
            r_lean = run_tool([str(tc_bin / "lean"), "--trust=0", str(work / "Consumer.lean")], env, str(work))
            r_chk = run_tool([str(tc_bin / "leanchecker"), "Target"], env, str(work))
            r_exp = run_tool([str(tc_bin / "leanexport"), "Target"], env, str(work))
            results.append({"mutation": name, "lean_trust0": r_lean, "leanchecker": r_chk, "leanexport": r_exp})
            print(f"  {name:32s} | lean={r_lean['status']:22s} | chk={r_chk['status']:22s} | exp={r_exp['status']:22s}")

        if args.json_out:
            Path(args.json_out).write_text(json.dumps({"header": hdr, "results": results}, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
