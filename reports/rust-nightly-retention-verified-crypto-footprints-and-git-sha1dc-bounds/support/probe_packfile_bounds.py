#!/usr/bin/env python3
"""Zero-dependency Git packfile v2 scanner and anti-DoS cap verifier.

Measures OBJ_OFS_DELTA / OBJ_REF_DELTA chain depths, per-type inflated sizes,
zlib inflation ratios, and delta-expansion ratios on any Git packfile or repository,
and includes a --self-test mode synthesizing exponential delta bombs and zlib bombs
to verify fail-closed anti-DoS enforcement.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import struct
import subprocess
import zlib
from pathlib import Path

OBJ_NAMES = {
    1: "commit",
    2: "tree",
    3: "blob",
    4: "tag",
    6: "ofs_delta",
    7: "ref_delta",
}


def read_varint_size(data: bytes, pos: int) -> tuple[int, int, int]:
    b = data[pos]
    pos += 1
    obj_type = (b >> 4) & 7
    size = b & 0x0F
    shift = 4
    while b & 0x80:
        b = data[pos]
        pos += 1
        size |= (b & 0x7F) << shift
        shift += 7
    return obj_type, size, pos


def read_ofs_delta_dist(data: bytes, pos: int) -> tuple[int, int]:
    b = data[pos]
    pos += 1
    val = b & 0x7F
    while b & 0x80:
        b = data[pos]
        pos += 1
        val = ((val + 1) << 7) | (b & 0x7F)
    return val, pos


def read_delta_varint(buf: bytes, pos: int) -> tuple[int, int]:
    val = 0
    shift = 0
    while True:
        b = buf[pos]
        pos += 1
        val |= (b & 0x7F) << shift
        if not (b & 0x80):
            return val, pos
        shift += 7


def scan_packfile(pack_path: Path) -> dict:
    data = pack_path.read_bytes()
    mv = memoryview(data)
    if data[:4] != b"PACK":
        raise ValueError(f"invalid packfile magic in {pack_path}")
    version, num_objs = struct.unpack(">II", data[4:12])
    pos = 12
    data_len = len(data)

    entries: dict[int, dict] = {}
    ref_deltas: list[int] = []
    type_counts = {k: 0 for k in OBJ_NAMES.values()}
    max_zlib_ratio = 0.0
    max_zlib_info = None

    for _ in range(num_objs):
        obj_offset = pos
        otype, hdr_size, pos = read_varint_size(data, pos)
        tname = OBJ_NAMES.get(otype, f"unknown_{otype}")
        type_counts[tname] = type_counts.get(tname, 0) + 1

        base_ofs = None
        base_oid = None
        if otype == 6:
            dist, pos = read_ofs_delta_dist(data, pos)
            base_ofs = obj_offset - dist
        elif otype == 7:
            base_oid = data[pos : pos + 20].hex()
            pos += 20

        decomp = zlib.decompressobj()
        chunks = []
        cur = pos
        while not decomp.eof:
            end = min(data_len, cur + 65536)
            if cur >= data_len:
                raise ValueError(f"truncated zlib stream at offset {obj_offset}")
            chunks.append(decomp.decompress(mv[cur:end]))
            cur = end
        inflated = b"".join(chunks)
        consumed = (cur - pos) - len(decomp.unused_data)
        pos += consumed

        if consumed > 0:
            zratio = len(inflated) / consumed
            if zratio > max_zlib_ratio:
                max_zlib_ratio = zratio
                max_zlib_info = {
                    "type": tname,
                    "inflated": len(inflated),
                    "compressed": consumed,
                    "ratio": round(zratio, 3),
                }

        entry = {
            "type": otype,
            "hdr_size": hdr_size,
            "inflated_len": len(inflated),
            "compressed_len": consumed,
            "base_ofs": base_ofs,
            "base_oid": base_oid,
            "target_size": len(inflated),
        }
        if otype in (6, 7):
            src_sz, p2 = read_delta_varint(inflated, 0)
            dst_sz, _ = read_delta_varint(inflated, p2)
            entry["delta_src_size"] = src_sz
            entry["target_size"] = dst_sz
            if otype == 7:
                ref_deltas.append(obj_offset)
        entries[obj_offset] = entry

    idx_oid_to_ofs: dict[str, int] = {}
    if ref_deltas:
        idx_path = pack_path.with_suffix(".idx")
        if idx_path.exists():
            idx = idx_path.read_bytes()
            if idx[:4] == b"\xfftOc":
                total = struct.unpack(">I", idx[8 + 255 * 4 : 8 + 256 * 4])[0]
                oid_base = 8 + 256 * 4
                ofs_base = oid_base + total * 24
                ofs64_base = ofs_base + total * 4
                for j in range(total):
                    oid = idx[oid_base + j * 20 : oid_base + (j + 1) * 20].hex()
                    raw_ofs = struct.unpack(">I", idx[ofs_base + j * 4 : ofs_base + (j + 1) * 4])[0]
                    if raw_ofs & 0x80000000:
                        idx64 = raw_ofs & 0x7FFFFFFF
                        ofs = struct.unpack(">Q", idx[ofs64_base + idx64 * 8 : ofs64_base + (idx64 + 1) * 8])[0]
                    else:
                        ofs = raw_ofs
                    idx_oid_to_ofs[oid] = ofs

    memo: dict[int, tuple[int, str, int, int]] = {}

    def resolve(ofs: int) -> tuple[int, str, int, int]:
        if ofs in memo:
            return memo[ofs]
        stack = []
        cur = ofs
        while cur not in memo:
            ce = entries[cur]
            if ce["type"] not in (6, 7):
                memo[cur] = (0, OBJ_NAMES[ce["type"]], 0, 0)
                break
            p_ofs = ce["base_ofs"]
            if p_ofs is None and ce["base_oid"] is not None:
                p_ofs = idx_oid_to_ofs.get(ce["base_oid"])
            if p_ofs is None or p_ofs not in entries:
                memo[cur] = (1, "external_ref", ce["inflated_len"], ce["compressed_len"])
                break
            stack.append((cur, p_ofs))
            cur = p_ofs
        for child, parent in reversed(stack):
            pd, ptype, p_raw, p_comp = memo[parent]
            ce = entries[child]
            memo[child] = (pd + 1, ptype, p_raw + ce["inflated_len"], p_comp + ce["compressed_len"])
        return memo[ofs]

    depths: list[int] = []
    max_size_by_type: dict[str, int] = {}
    max_single_raw = None
    max_single_comp = None
    max_chain_comp = None
    max_depth = 0
    for ofs, e in entries.items():
        d, btype, _, s_comp = resolve(ofs)
        tsz = e["target_size"]
        if tsz > max_size_by_type.get(btype, 0):
            max_size_by_type[btype] = tsz
        if d > 0:
            depths.append(d)
            if d > max_depth:
                max_depth = d
            if e["inflated_len"] > 0:
                r = tsz / e["inflated_len"]
                if max_single_raw is None or r > max_single_raw["ratio"]:
                    max_single_raw = {"base_type": btype, "target_size": tsz, "raw_delta": e["inflated_len"], "ratio": round(r, 2), "depth": d}
            if e["compressed_len"] > 0:
                r = tsz / e["compressed_len"]
                if max_single_comp is None or r > max_single_comp["ratio"]:
                    max_single_comp = {"base_type": btype, "target_size": tsz, "comp_delta": e["compressed_len"], "ratio": round(r, 2), "depth": d}
            if s_comp > 0:
                r = tsz / s_comp
                if max_chain_comp is None or r > max_chain_comp["ratio"]:
                    max_chain_comp = {"base_type": btype, "target_size": tsz, "sum_comp_delta": s_comp, "ratio": round(r, 2), "depth": d}

    depths.sort()
    pct = lambda p: depths[min(len(depths) - 1, int(len(depths) * p))] if depths else 0
    return {
        "pack_bytes": data_len,
        "version": version,
        "num_objects": num_objs,
        "type_counts": type_counts,
        "delta_depth": {
            "p50": pct(0.50),
            "p95": pct(0.95),
            "p99": pct(0.99),
            "p999": pct(0.999),
            "max": max_depth,
            "gt_25": sum(1 for x in depths if x > 25),
            "gt_50": sum(1 for x in depths if x > 50),
        },
        "max_inflated_size_by_type": max_size_by_type,
        "max_zlib_ratio": max_zlib_info,
        "max_single_delta_raw_ratio": max_single_raw,
        "max_single_delta_comp_ratio": max_single_comp,
        "max_chain_delta_comp_ratio": max_chain_comp,
    }


def enforce_pack_caps(
    pack_bytes: bytes,
    max_depth: int = 64,
    max_obj_bytes: int = 64 * 1024 * 1024,
    max_zlib_ratio: float = 256.0,
    zlib_ratio_min_inflated: int = 1024 * 1024,
    max_pack_expansion_ratio: int = 128,
    max_total_materialized_ceiling: int = 16 * 1024 * 1024 * 1024,
) -> dict:
    mv = memoryview(pack_bytes)
    if pack_bytes[:4] != b"PACK":
        return {"accepted": False, "reason": "bad_magic"}
    _, num = struct.unpack(">II", pack_bytes[4:12])
    pos = 12
    depths: dict[int, int] = {}
    total_mat = 0
    total_budget = min(max_total_materialized_ceiling, max(512 * 1024 * 1024, len(pack_bytes) * max_pack_expansion_ratio))
    for _ in range(num):
        off = pos
        otype, hdr_sz, pos = read_varint_size(pack_bytes, pos)
        if hdr_sz > max_obj_bytes:
            return {"accepted": False, "reason": f"header_size_exceeds_cap:{hdr_sz}>{max_obj_bytes}"}
        if otype == 6:
            dist, pos = read_ofs_delta_dist(pack_bytes, pos)
            d = depths.get(off - dist, 0) + 1
            if d > max_depth:
                return {"accepted": False, "reason": f"delta_depth_exceeds_cap:{d}>{max_depth}"}
            depths[off] = d
        elif otype == 7:
            pos += 20
            depths[off] = 1
        else:
            depths[off] = 0

        decomp = zlib.decompressobj()
        chunks = []
        inf_len = 0
        cur = pos
        while not decomp.eof:
            end = min(len(pack_bytes), cur + 65536)
            chunk = decomp.decompress(mv[cur:end], max_obj_bytes - inf_len + 1)
            inf_len += len(chunk)
            if inf_len > max_obj_bytes:
                return {"accepted": False, "reason": f"inflated_exceeds_cap:>{max_obj_bytes}"}
            chunks.append(chunk)
            cur = end
        consumed = (cur - pos) - len(decomp.unused_data)
        pos += consumed
        if consumed > 0 and inf_len >= zlib_ratio_min_inflated and (inf_len / consumed) > max_zlib_ratio:
            return {"accepted": False, "reason": f"zlib_ratio_exceeds_cap:{inf_len / consumed:.1f}>{max_zlib_ratio}"}
        inflated = b"".join(chunks)
        target_sz = inf_len
        if otype in (6, 7):
            _, p2 = read_delta_varint(inflated, 0)
            target_sz, _ = read_delta_varint(inflated, p2)
            if target_sz > max_obj_bytes:
                return {"accepted": False, "reason": f"delta_target_size_exceeds_cap:{target_sz}>{max_obj_bytes}"}
        total_mat += target_sz
        if total_mat > total_budget:
            return {"accepted": False, "reason": f"total_materialized_exceeds_cap:{total_mat}>{total_budget}"}
    return {
        "accepted": True,
        "objects": num,
        "total_materialized": total_mat,
        "pack_expansion_ratio": round(total_mat / max(1, len(pack_bytes)), 2),
    }


def _enc_hdr(otype: int, size: int) -> bytes:
    out = bytearray([((otype & 7) << 4) | (size & 0x0F)])
    size >>= 4
    if size:
        out[0] |= 0x80
    while size:
        nxt = size & 0x7F
        size >>= 7
        out.append(nxt | (0x80 if size else 0))
    return bytes(out)


def _enc_ofs(dist: int) -> bytes:
    buf = [dist & 0x7F]
    dist >>= 7
    while dist > 0:
        dist -= 1
        buf.append((dist & 0x7F) | 0x80)
        dist >>= 7
    buf.reverse()
    return bytes(buf)


def _enc_dvar(val: int) -> bytes:
    out = bytearray()
    while True:
        b = val & 0x7F
        val >>= 7
        out.append(b | (0x80 if val else 0))
        if not val:
            return bytes(out)


def _delta_double(src_size: int) -> bytes:
    out = bytearray(_enc_dvar(src_size) + _enc_dvar(src_size * 2))
    for _ in range(2):
        rem, off = src_size, 0
        while rem > 0:
            chunk = min(rem, 0x00FF0000)
            cmd, args = 0x80, bytearray()
            for shift, bit in ((0, 1), (8, 2), (16, 4), (24, 8)):
                if (off >> shift) & 0xFF:
                    cmd |= bit
                    args.append((off >> shift) & 0xFF)
            for shift, bit in ((0, 0x10), (8, 0x20), (16, 0x40)):
                if (chunk >> shift) & 0xFF:
                    cmd |= bit
                    args.append((chunk >> shift) & 0xFF)
            out.append(cmd)
            out.extend(args)
            off += chunk
            rem -= chunk
    return bytes(out)


def run_self_test() -> dict:
    # 1. Exponential depth-20 delta bomb: 1 KiB -> 1 GiB
    b1 = bytearray(b"PACK" + struct.pack(">II", 2, 21))
    prev = len(b1)
    b1.extend(_enc_hdr(3, 1024) + zlib.compress(b"X" * 1024))
    sz = 1024
    for _ in range(20):
        cur = len(b1)
        d = _delta_double(sz)
        b1.extend(_enc_hdr(6, len(d)) + _enc_ofs(cur - prev) + zlib.compress(d))
        prev = cur
        sz *= 2
    b1.extend(hashlib.sha1(b1).digest())

    # 2. Depth-70 delta bomb (1 B -> small steps exceeding depth=64)
    b2 = bytearray(b"PACK" + struct.pack(">II", 2, 71))
    prev = len(b2)
    b2.extend(_enc_hdr(3, 1) + zlib.compress(b"X"))
    for _ in range(70):
        cur = len(b2)
        d = _enc_dvar(1) + _enc_dvar(1) + bytes([0x01, ord("X")])
        b2.extend(_enc_hdr(6, len(d)) + _enc_ofs(cur - prev) + zlib.compress(d))
        prev = cur
    b2.extend(hashlib.sha1(b2).digest())

    # 3. 60 MiB all-zero zlib bomb (<64 MiB obj cap, >128x zlib ratio)
    b3 = bytearray(b"PACK" + struct.pack(">II", 2, 1))
    z = zlib.compress(b"\x00" * (60 * 1024 * 1024), level=9)
    b3.extend(_enc_hdr(3, 60 * 1024 * 1024) + z)
    b3.extend(hashlib.sha1(b3).digest())

    res = {
        "exp_delta_bomb_depth20": {"pack_bytes": len(b1), "target_bytes": sz, "result": enforce_pack_caps(bytes(b1))},
        "depth70_delta_bomb": {"pack_bytes": len(b2), "result": enforce_pack_caps(bytes(b2))},
        "zlib_bomb_60mib": {"pack_bytes": len(b3), "compressed_bytes": len(z), "result": enforce_pack_caps(bytes(b3))},
    }
    return res


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--pack", type=Path, help="Path to a .pack file to scan and cap-check")
    ap.add_argument("--repo", type=Path, help="Path to a Git repository whose packs should be scanned")
    ap.add_argument("--self-test", action="store_true", help="Run synthetic delta-bomb and zlib-bomb rejection tests")
    args = ap.parse_args()

    out: dict = {}
    if args.self_test:
        out["self_test"] = run_self_test()
    if args.pack:
        out["pack"] = {"scan": scan_packfile(args.pack), "caps": enforce_pack_caps(args.pack.read_bytes())}
    if args.repo:
        gdir = subprocess.run(["git", "-C", str(args.repo), "rev-parse", "--git-common-dir"], capture_output=True, text=True, check=True).stdout.strip()
        pdir = (Path(gdir) if os.path.isabs(gdir) else (args.repo / gdir)) / "objects" / "pack"
        out["repo_packs"] = [
            {"name": p.name, "scan": scan_packfile(p), "caps": enforce_pack_caps(p.read_bytes())}
            for p in sorted(pdir.glob("*.pack"))
        ]
    print(json.dumps(out, indent=2))
    if args.self_test:
        for v in out["self_test"].values():
            if v["result"]["accepted"]:
                return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
