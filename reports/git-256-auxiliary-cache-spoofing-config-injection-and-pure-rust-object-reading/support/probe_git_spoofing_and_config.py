#!/usr/bin/env python3
"""Self-contained empirical probe for Git 2.56.x auxiliary-cache spoofing,
object-store tampering, GIT_CONFIG_* precedence, execution/lie triggers, and
verification of the minimal hardened `git` invocation contract.

Run with:
    python3 -I -S -B support/probe_git_spoofing_and_config.py
"""

import hashlib
import json
import os
import pty
import shutil
import struct
import subprocess
import sys
import tempfile
import zlib
from pathlib import Path

GIT_BIN = os.environ.get("GIT_BIN") or shutil.which("git") or "/usr/bin/git"


def clean_env(extra=None):
    env = {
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
        "GIT_AUTHOR_DATE": "1700000000 +0000",
        "GIT_COMMITTER_DATE": "1700000000 +0000",
    }
    if extra:
        env.update(extra)
    return env


def hardened_env():
    """Minimal scrubbed environment defeating all ambient GIT_* / config / replace / graft vectors."""
    return {
        "PATH": "/usr/bin:/bin",
        "LC_ALL": "C",
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": "/dev/null",
        "GIT_ATTR_NOSYSTEM": "1",
        "GIT_NO_REPLACE_OBJECTS": "1",
        "GIT_GRAFT_FILE": "/dev/null",
    }


def hardened_git_args(git_dir: Path):
    return [
        GIT_BIN,
        f"--git-dir={git_dir}",
        "--no-replace-objects",
        "--no-pager",
        "-c", "core.commitGraph=false",
        "-c", "core.multiPackIndex=false",
        "-c", "pack.useBitmaps=false",
        "-c", "core.bare=true",
        "-c", "core.fsmonitor=false",
        "-c", "core.hooksPath=/dev/null",
        "-c", "core.attributesFile=/dev/null",
        "-c", "core.quotePath=false",
        "-c", "diff.external=",
    ]


def hardened_preflight(git_dir: Path):
    """Fail-closed preflight checks for states that `git fsck --full --strict` allows (rc=0)."""
    errors = []
    if (git_dir / "shallow").exists():
        errors.append("shallow file present")
    if (git_dir / "info/grafts").exists():
        errors.append("info/grafts file present")
    for alt in ("objects/info/alternates", "objects/info/http-alternates"):
        p = git_dir / alt
        if p.exists() and p.read_text(errors="replace").strip():
            errors.append(f"{alt} non-empty")
    p_fsck = subprocess.run(
        hardened_git_args(git_dir) + ["fsck", "--full", "--strict"],
        env=hardened_env(),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if p_fsck.returncode != 0:
        errors.append(f"fsck failed (rc={p_fsck.returncode})")
    return errors


def run(cmd, cwd=None, env=None, input_bytes=None):
    p = subprocess.run(
        cmd,
        cwd=cwd,
        env=env if env is not None else clean_env(),
        input=input_bytes,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    return p.returncode, p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace")


def git(repo, *args, env=None):
    return run([GIT_BIN, *args], cwd=repo, env=env)


def write_force(path: Path, data: bytes):
    if path.exists():
        path.chmod(0o644)
    path.write_bytes(data)


def make_base_repo(root: Path):
    repo = root / "repo"
    repo.mkdir()
    assert git(repo, "init", "-b", "main")[0] == 0

    def commit_file(name, content, msg, sec):
        (repo / name).write_text(content)
        e = clean_env({"GIT_AUTHOR_DATE": f"{sec} +0000", "GIT_COMMITTER_DATE": f"{sec} +0000"})
        assert git(repo, "add", name, env=e)[0] == 0
        assert git(repo, "commit", "-m", msg, env=e)[0] == 0
        return git(repo, "rev-parse", "HEAD", env=e)[1].strip()

    A = commit_file("tcb.txt", "V1\n", "commit A", 1700000100)
    B = commit_file("tcb.txt", "V2\n", "commit B", 1700000200)
    C = commit_file("tcb.txt", "V3\n", "commit C", 1700000300)
    assert git(repo, "checkout", "--orphan", "unrelated")[0] == 0
    assert git(repo, "rm", "-rf", ".")[0] == 0
    U = commit_file("tcb.txt", "UNRELATED\n", "commit U", 1700000050)
    assert git(repo, "checkout", "main")[0] == 0

    meta = {}
    for label, oid in [("A", A), ("B", B), ("C", C), ("U", U)]:
        meta[label] = {
            "commit": oid,
            "tree": git(repo, "rev-parse", f"{oid}^{{tree}}")[1].strip(),
            "blob": git(repo, "rev-parse", f"{oid}:tcb.txt")[1].strip(),
        }
    return repo, meta


def parse_and_tamper_commit_graph(cg_path: Path, target_hex: str, new_tree_hex=None, new_parent1_hex=None, base_oids=None):
    data = bytearray(cg_path.read_bytes())
    assert data[:4] == b"CGPH"
    num_chunks = data[6]
    chunks = {}
    pos = 8
    for _ in range(num_chunks):
        cid = data[pos:pos + 4].decode("ascii")
        chunks[cid] = struct.unpack(">Q", data[pos + 4:pos + 12])[0]
        pos += 12
    end_off = struct.unpack(">Q", data[pos + 4:pos + 12])[0]
    order = sorted(chunks.items(), key=lambda kv: kv[1])
    ranges = {order[i][0]: (order[i][1], order[i + 1][1] if i + 1 < len(order) else end_off) for i in range(len(order))}
    oidl_s, oidl_e = ranges["OIDL"]
    local_oids = [data[oidl_s + i * 20:oidl_s + (i + 1) * 20].hex() for i in range((oidl_e - oidl_s) // 20)]
    all_oids = (base_oids or []) + local_oids
    idx = local_oids.index(target_hex)
    cdat_s, _ = ranges["CDAT"]
    eoff = cdat_s + idx * 36
    if new_tree_hex is not None:
        data[eoff:eoff + 20] = bytes.fromhex(new_tree_hex)
    if new_parent1_hex is not None:
        struct.pack_into(">I", data, eoff + 20, all_oids.index(new_parent1_hex))
    new_hash = hashlib.sha1(data[:-20]).digest()
    data[-20:] = new_hash
    return bytes(data), new_hash.hex(), all_oids


def tamper_pack_idx(idx_path: Path, oid_spoof: str, oid_donor: str):
    data = bytearray(idx_path.read_bytes())
    assert data[:8] == b"\xfftOc\x00\x00\x00\x02"
    n = struct.unpack(">256I", data[8:1032])[255]
    oids_off = 1032
    crcs_off = oids_off + n * 20
    offs_off = crcs_off + n * 4
    oids = [data[oids_off + i * 20:oids_off + (i + 1) * 20].hex() for i in range(n)]
    i_s, i_d = oids.index(oid_spoof), oids.index(oid_donor)
    data[crcs_off + i_s * 4:crcs_off + (i_s + 1) * 4] = data[crcs_off + i_d * 4:crcs_off + (i_d + 1) * 4]
    data[offs_off + i_s * 4:offs_off + (i_s + 1) * 4] = data[offs_off + i_d * 4:offs_off + (i_d + 1) * 4]
    data[-20:] = hashlib.sha1(data[:-20]).digest()
    write_force(idx_path, bytes(data))


def write_loose_object_at_oid(git_dir: Path, fake_oid: str, obj_type: str, payload: bytes):
    raw = f"{obj_type} {len(payload)}\0".encode() + payload
    p = git_dir / "objects" / fake_oid[:2] / fake_oid[2:]
    p.parent.mkdir(parents=True, exist_ok=True)
    write_force(p, zlib.compress(raw))


def write_valid_loose_object(git_dir: Path, obj_type: str, payload: bytes) -> str:
    raw = f"{obj_type} {len(payload)}\0".encode() + payload
    oid = hashlib.sha1(raw).hexdigest()
    p = git_dir / "objects" / oid[:2] / oid[2:]
    p.parent.mkdir(parents=True, exist_ok=True)
    if not p.exists():
        p.write_bytes(zlib.compress(raw))
    return oid


def main():
    summary = {}
    with tempfile.TemporaryDirectory(prefix="git_spoof_reval_") as td_s:
        td = Path(td_s)

        # 1. Single & Split commit-graph spoofing (parent + root tree)
        r1, m1 = make_base_repo(td / "cg1" if not (td / "cg1").mkdir() else td / "cg1")
        assert git(r1, "commit-graph", "write", "--reachable")[0] == 0
        cg = r1 / ".git/objects/info/commit-graph"
        t_cg, _, _ = parse_and_tamper_commit_graph(cg, m1["C"]["commit"], new_tree_hex=m1["A"]["tree"], new_parent1_hex=m1["U"]["commit"])
        write_force(cg, t_cg)
        assert git(r1, "merge-base", "--is-ancestor", m1["U"]["commit"], m1["C"]["commit"])[0] == 0
        assert m1["U"]["commit"] in git(r1, "rev-list", "--parents", "-n", "1", m1["C"]["commit"])[1]
        assert m1["A"]["blob"] in git(r1, "diff-tree", "-r", m1["C"]["commit"])[1]
        assert git(r1, "-c", "core.commitGraph=false", "merge-base", "--is-ancestor", m1["U"]["commit"], m1["C"]["commit"])[0] == 1
        assert git(r1, "fsck", "--full", "--strict")[0] != 0
        # Hardened read succeeds cleanly because commit-graph is disabled!
        rc_h = subprocess.run(hardened_git_args(r1 / ".git") + ["merge-base", "--is-ancestor", m1["U"]["commit"], m1["C"]["commit"]], env=hardened_env()).returncode
        assert rc_h == 1
        summary["single_commit_graph_spoof_and_defense"] = "PASS"

        # Split commit-graph
        td_sp = td / "cg_split"
        td_sp.mkdir()
        r2 = td_sp / "repo"
        r2.mkdir()
        assert git(r2, "init", "-b", "main")[0] == 0
        def cf(name, body, msg, sec):
            (r2 / name).write_text(body)
            e = clean_env({"GIT_AUTHOR_DATE": f"{sec} +0000", "GIT_COMMITTER_DATE": f"{sec} +0000"})
            git(r2, "add", name, env=e); git(r2, "commit", "-m", msg, env=e)
            return git(r2, "rev-parse", "HEAD", env=e)[1].strip()
        A = cf("tcb.txt", "V1\n", "A", 1700000100)
        B = cf("tcb.txt", "V2\n", "B", 1700000200)
        git(r2, "checkout", "--orphan", "u"); git(r2, "rm", "-rf", ".")
        U = cf("tcb.txt", "U\n", "U", 1700000050)
        git(r2, "checkout", "main")
        assert git(r2, "commit-graph", "write", "--reachable", "--split")[0] == 0
        C = cf("tcb.txt", "V3\n", "C", 1700000300)
        assert git(r2, "commit-graph", "write", "--reachable", "--split=no-merge")[0] == 0
        cg_dir = r2 / ".git/objects/info/commit-graphs"
        chain = [l.strip() for l in (cg_dir / "commit-graph-chain").read_text().splitlines() if l.strip()]
        assert len(chain) == 2
        _, _, base_oids = parse_and_tamper_commit_graph(cg_dir / f"graph-{chain[0]}.graph", A)
        t_top, h_top, _ = parse_and_tamper_commit_graph(cg_dir / f"graph-{chain[1]}.graph", C, new_parent1_hex=U, base_oids=base_oids)
        (cg_dir / f"graph-{chain[1]}.graph").chmod(0o644)
        (cg_dir / f"graph-{chain[1]}.graph").unlink()
        write_force(cg_dir / f"graph-{h_top}.graph", t_top)
        write_force(cg_dir / "commit-graph-chain", f"{chain[0]}\n{h_top}\n".encode())
        assert git(r2, "merge-base", "--is-ancestor", U, C)[0] == 0
        assert git(r2, "-c", "core.commitGraph=false", "merge-base", "--is-ancestor", U, C)[0] == 1
        assert git(r2, "fsck", "--full", "--strict")[0] != 0
        summary["split_commit_graph_spoof_and_defense"] = "PASS"

        # 2. Pack .idx & MIDX tampering
        r3, m3 = make_base_repo(td / "idx" if not (td / "idx").mkdir() else td / "idx")
        bare3 = td / "idx_bare.git"
        assert git(td, "clone", "--bare", str(r3), str(bare3))[0] == 0
        assert git(bare3, "repack", "-a", "-d")[0] == 0
        idx3 = list((bare3 / "objects/pack").glob("*.idx"))[0]
        tamper_pack_idx(idx3, m3["C"]["blob"], m3["A"]["blob"])
        assert git(bare3, "cat-file", "-p", m3["C"]["blob"])[1].strip() == "V1"
        assert "+V1" in git(bare3, "diff-tree", "-p", m3["B"]["commit"], m3["C"]["commit"])[1]
        assert hardened_preflight(bare3)  # caught by fsck --full --strict
        summary["pack_idx_spoof_and_fsck_detection"] = "PASS"

        # 3. Reachability .bitmap tampering
        r4, m4 = make_base_repo(td / "bm" if not (td / "bm").mkdir() else td / "bm")
        assert git(r4, "repack", "-a", "-d", "--write-bitmap-index")[0] == 0
        bm = list((r4 / ".git/objects/pack").glob("*.bitmap"))[0]
        bdata = bytearray(bm.read_bytes())
        pos = 32
        ec = struct.unpack(">I", bdata[8:12])[0]
        for _ in range(4):
            _, wc = struct.unpack(">II", bdata[pos:pos + 8])
            pos += 8 + wc * 8 + 4
        for _ in range(ec):
            pos += 6
            _, wc = struct.unpack(">II", bdata[pos:pos + 8])
            if wc >= 2:
                struct.pack_into(">Q", bdata, pos + 8, (wc - 1) << 33)
                for wi in range(1, wc):
                    struct.pack_into(">Q", bdata, pos + 8 + wi * 8, 0)
            pos += 8 + wc * 8 + 4
        bdata[-20:] = hashlib.sha1(bdata[:-20]).digest()
        write_force(bm, bytes(bdata))
        assert git(r4, "rev-list", "--count", "--use-bitmap-index", m4["C"]["commit"])[1].strip() == "0"
        assert git(r4, "fsck", "--full", "--strict")[0] == 0  # fsck ignores bitmaps!
        p_po_def = subprocess.run([GIT_BIN, "pack-objects", "--stdout", "--revs"], cwd=r4, env=clean_env(),
                                  input=(m4["C"]["commit"] + "\n").encode(), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        p_po_dis = subprocess.run([GIT_BIN, "-c", "pack.useBitmaps=false", "pack-objects", "--stdout", "--revs"], cwd=r4, env=clean_env(),
                                  input=(m4["C"]["commit"] + "\n").encode(), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert len(p_po_def.stdout) == 32 and len(p_po_dis.stdout) > 200
        summary["bitmap_spoof_empty_pack_and_fsck_blindspot"] = "PASS"

        # 4. Loose blob shadowing packfile + cat-file --batch framing desync + alternates + grafts + shallow + replace
        r5, m5 = make_base_repo(td / "shadow" if not (td / "shadow").mkdir() else td / "shadow")
        assert git(r5, "repack", "-a", "-d")[0] == 0
        write_loose_object_at_oid(r5 / ".git", m5["C"]["blob"], "blob", b"FORGED_LOOSE\n")
        p_batch = subprocess.run([GIT_BIN, "cat-file", "--batch"], cwd=r5, env=clean_env(),
                                 input=(m5["C"]["blob"] + "\n").encode(), stdout=subprocess.PIPE)
        # Header reports packed size (3) while payload streams 13-byte loose blob!
        assert p_batch.stdout.startswith(f"{m5['C']['blob']} blob 3\nFORGED_LOOSE\n".encode())
        assert hardened_preflight(r5 / ".git")  # caught by fsck hash-path mismatch
        summary["loose_shadow_batch_framing_desync_and_fsck"] = "PASS"

        # Grafts & shallow (fsck exits 0, preflight catches!)
        r6, m6 = make_base_repo(td / "gs" if not (td / "gs").mkdir() else td / "gs")
        (r6 / ".git/info/grafts").write_text(f"{m6['C']['commit']} {m6['U']['commit']}\n")
        assert git(r6, "merge-base", "--is-ancestor", m6["U"]["commit"], m6["C"]["commit"])[0] == 0
        assert git(r6, "fsck", "--full", "--strict")[0] == 0
        assert any("grafts" in e for e in hardened_preflight(r6 / ".git"))
        (r6 / ".git/info/grafts").unlink()
        (r6 / ".git/shallow").write_text(f"{m6['C']['commit']}\n")
        assert git(r6, "merge-base", "--is-ancestor", m6["A"]["commit"], m6["C"]["commit"])[0] == 1
        assert git(r6, "fsck", "--full", "--strict")[0] == 0
        assert any("shallow" in e for e in hardened_preflight(r6 / ".git"))
        summary["grafts_and_shallow_fsck_blindspot_and_preflight"] = "PASS"

        # 5. Malformed trees on transfer.fsckObjects=false vs true
        td_m = td / "malformed"
        td_m.mkdir()
        up = td_m / "up.git"
        up.mkdir()
        git(up, "init", "--bare", "-b", "main")
        b1 = write_valid_loose_object(up, "blob", b"A\n")
        b2 = write_valid_loose_object(up, "blob", b"B\n")
        t_dup = write_valid_loose_object(up, "tree", b"100644 p.txt\0" + bytes.fromhex(b1) + b"100644 p.txt\0" + bytes.fromhex(b2))
        c_dup = write_valid_loose_object(up, "commit", f"tree {t_dup}\nauthor T <t@e> 1700000000 +0000\ncommitter T <t@e> 1700000000 +0000\n\ndup\n".encode())
        (up / "refs/heads/main").write_text(c_dup + "\n")
        cl1 = td_m / "cl1.git"; cl1.mkdir(); git(cl1, "init", "--bare")
        assert git(cl1, "fetch", f"file://{up}", "refs/heads/main:refs/heads/main")[0] == 0
        assert git(cl1, "fsck", "--full", "--strict")[0] != 0
        cl2 = td_m / "cl2.git"; cl2.mkdir(); git(cl2, "init", "--bare")
        assert git(cl2, "-c", "transfer.fsckObjects=true", "fetch", f"file://{up}", "refs/heads/main:refs/heads/main")[0] == 128
        summary["malformed_tree_transfer_fsck"] = "PASS"

        # 6. GIT_CONFIG_* exact precedence
        r7, _ = make_base_repo(td / "cfg" if not (td / "cfg").mkdir() else td / "cfg")
        sysc = td / "sys.cfg"; sysc.write_text("[probe]\n\tval = system\n")
        globc = td / "glob.cfg"; globc.write_text("[probe]\n\tval = global\n")
        git(r7, "config", "--local", "probe.val", "local")
        _, order_out, _ = git(
            r7, "-c", "probe.val=cli_c", "config", "--get-all", "probe.val",
            env={
                "PATH": "/usr/bin:/bin", "HOME": "/nonexistent", "LC_ALL": "C",
                "GIT_CONFIG_SYSTEM": str(sysc), "GIT_CONFIG_GLOBAL": str(globc),
                "GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "probe.val", "GIT_CONFIG_VALUE_0": "env_count",
                "GIT_CONFIG_PARAMETERS": "'probe.val=env_params'",
            },
        )
        assert order_out.strip().splitlines() == ["system", "global", "local", "env_count", "env_params", "cli_c"]
        summary["config_precedence_order"] = "PASS"

        # 7. Bare-repo execution trigger check & hardened neutralization
        bare7 = td / "bare7.git"
        assert git(td, "clone", "--bare", str(r7), str(bare7))[0] == 0
        hit = td / "hit"
        trig = td / "trig.sh"
        trig.write_text(f"#!/bin/sh\necho HIT > {hit}\n")
        trig.chmod(0o755)
        git(bare7, "config", "diff.external", str(trig))
        git(bare7, "diff", "HEAD~1", "HEAD")
        assert hit.exists()
        hit.unlink()
        subprocess.run(hardened_git_args(bare7) + ["diff-tree", "--no-ext-diff", "--no-textconv", "-p", "HEAD~1", "HEAD"],
                       env=hardened_env(), check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert not hit.exists()
        summary["bare_diff_external_and_hardened_defense"] = "PASS"

    print(json.dumps({"status": "ALL_PASS", "checks": summary}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
