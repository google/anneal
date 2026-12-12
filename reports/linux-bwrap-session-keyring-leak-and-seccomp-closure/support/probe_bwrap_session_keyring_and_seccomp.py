#!/usr/bin/env python3
"""Reproducible probe of Linux kernel keyring leaks across `bwrap --unshare-all` and seccomp/keyring closure.

Tests on Linux x86_64/aarch64 with unprivileged user namespaces and bubblewrap:
1. Parent adds secret keys to KEY_SPEC_SESSION_KEYRING (-3) and KEY_SPEC_USER_KEYRING (-4).
2. Disjoint `bwrap --unshare-all` child checks:
   - `KEYCTL_GET_KEYRING_ID(-3)` vs parent's session keyring ID (identical across CLONE_NEWUSER!),
   - `KEYCTL_GET_KEYRING_ID(-4)` vs parent's user keyring ID (distinct under CLONE_NEWUSER),
   - `KEYCTL_SEARCH(-4, ...)` (ENOKEY=126) vs `request_key(...)` (succeeds on both -3 and -4!),
   - `add_key(..., -3)` from inside `bwrap` (readable by outer parent).
3. Two consecutive disjoint `bwrap --unshare-all` invocations communicate covertly via `-3`.
4. Closure A: `keyctl(KEYCTL_JOIN_SESSION_KEYRING, NULL)` isolates the session keyring (`ENOKEY=126`).
5. Closure B: `seccomp-bpf` returning `EPERM` on `add_key`, `request_key`, `keyctl` closes all keyring ops.
"""
from __future__ import annotations

import argparse
import ctypes
import ctypes.util
import json
import os
import platform
import shutil
import struct
import subprocess
import sys

ARCH_CONFIG = {
    "x86_64": {
        "audit_arch": 0xC000003E,
        "add_key": 248,
        "request_key": 249,
        "keyctl": 250,
    },
    "aarch64": {
        "audit_arch": 0xC00000B7,
        "add_key": 217,
        "request_key": 218,
        "keyctl": 219,
    },
}

KEY_SPEC_SESSION_KEYRING = -3
KEY_SPEC_USER_KEYRING = -4
KEYCTL_GET_KEYRING_ID = 0
KEYCTL_JOIN_SESSION_KEYRING = 1
KEYCTL_SEARCH = 10
KEYCTL_READ = 11
KEYCTL_INVALIDATE = 21


def build_bwrap_base() -> list[str]:
    cmd = ["bwrap", "--tmpfs", "/tmp"]
    for d in ("/usr/bin", "/usr/lib", "/usr/lib64", "/lib", "/lib64", "/bin"):
        if os.path.islink(d):
            target = os.readlink(d)
            cmd.extend(["--symlink", target, d])
        elif os.path.isdir(d):
            cmd.extend(["--ro-bind", d, d])
    # Also ensure python3 prefix if outside /usr/bin (e.g., /usr/local)
    py_exe = os.path.realpath(sys.executable)
    if not (py_exe.startswith("/usr/bin/") or py_exe.startswith("/usr/lib")):
        py_bin_dir = os.path.dirname(py_exe)
        cmd.extend(["--ro-bind", py_bin_dir, py_bin_dir])
    cmd.extend(["--unshare-all", "--die-with-parent"])
    return cmd


CHILD_INSPECT_AND_WRITE = r"""
import ctypes, ctypes.util, json, platform, struct, sys

cfg = json.loads(sys.argv[1])
mode = sys.argv[2]
libc = ctypes.CDLL(ctypes.util.find_library("c"), use_errno=True)

def sc(*args):
    ctypes.set_errno(0)
    r = int(libc.syscall(*args))
    return r, ctypes.get_errno()

if mode == "inspect_and_write":
    rid_sess, e_sess = sc(cfg["keyctl"], 0, -3, 0)
    rid_user, e_user = sc(cfg["keyctl"], 0, -4, 0)

    def read_key(k):
        if k <= 0:
            return None
        buf = ctypes.create_string_buffer(128)
        n, _ = sc(cfg["keyctl"], 11, k, buf, 128)
        return buf.raw[:n].decode("utf-8", "replace") if n >= 0 else None

    k_s_search, es_search = sc(cfg["keyctl"], 10, -3, b"user", b"probe_sess_key", 0)
    k_u_search, eu_search = sc(cfg["keyctl"], 10, -4, b"user", b"probe_user_key", 0)
    k_s_req, es_req = sc(cfg["request_key"], b"user", b"probe_sess_key", None, 0)
    k_u_req, eu_req = sc(cfg["request_key"], b"user", b"probe_user_key", None, 0)
    k_c_add, ec_add = sc(cfg["add_key"], b"user", b"probe_child_to_parent", b"CHILD_WRITE_SESS", 16, -3)

    print(json.dumps({
        "ring_id_session": [rid_sess, e_sess],
        "ring_id_user": [rid_user, e_user],
        "session_search": [k_s_search, es_search, read_key(k_s_search)],
        "user_search": [k_u_search, eu_search, read_key(k_u_search)],
        "session_request_key": [k_s_req, es_req, read_key(k_s_req)],
        "user_request_key": [k_u_req, eu_req, read_key(k_u_req)],
        "child_add_session": [k_c_add, ec_add],
    }))
elif mode == "cross_writer":
    rid, _ = sc(cfg["keyctl"], 0, -3, 0)
    k, err = sc(cfg["add_key"], b"user", b"probe_cross_sandbox", b"CROSS_SANDBOX_DATA", 18, -3)
    print(json.dumps({"ring_id_session": rid, "add_key": [k, err]}))
elif mode == "cross_reader":
    rid, _ = sc(cfg["keyctl"], 0, -3, 0)
    k, err = sc(cfg["keyctl"], 10, -3, b"user", b"probe_cross_sandbox", 0)
    data = None
    if k > 0:
        buf = ctypes.create_string_buffer(128)
        n, _ = sc(cfg["keyctl"], 11, k, buf, 128)
        if n >= 0:
            data = buf.raw[:n].decode("utf-8", "replace")
    print(json.dumps({"ring_id_session": rid, "search_key": [k, err, data]}))
elif mode == "join_session_closure":
    j_id, j_err = sc(cfg["keyctl"], 1, None)
    rid, _ = sc(cfg["keyctl"], 0, -3, 0)
    k_s, es = sc(cfg["keyctl"], 10, -3, b"user", b"probe_sess_key", 0)
    k_c, ec = sc(cfg["keyctl"], 10, -3, b"user", b"probe_cross_sandbox", 0)
    print(json.dumps({"joined_ring": [j_id, j_err], "ring_id_session": rid, "sess_search": [k_s, es], "cross_search": [k_c, ec]}))
elif mode == "seccomp_closure":
    # Install PR_SET_NO_NEW_PRIVS + seccomp-bpf returning EPERM (0x00050001) on add_key, request_key, keyctl
    assert libc.prctl(38, 1, 0, 0, 0) == 0
    insns = [
        struct.pack("<HBBI", 0x20, 0, 0, 4),                  # ld [4] (arch)
        struct.pack("<HBBI", 0x15, 1, 0, cfg["audit_arch"]),  # jeq audit_arch -> skip kill
        struct.pack("<HBBI", 0x06, 0, 0, 0x00000000),         # ret KILL_PROCESS
        struct.pack("<HBBI", 0x20, 0, 0, 0),                  # ld [0] (nr)
        struct.pack("<HBBI", 0x15, 3, 0, cfg["add_key"]),     # jeq add_key -> eperm
        struct.pack("<HBBI", 0x15, 2, 0, cfg["request_key"]), # jeq request_key -> eperm
        struct.pack("<HBBI", 0x15, 1, 0, cfg["keyctl"]),      # jeq keyctl -> eperm
        struct.pack("<HBBI", 0x06, 0, 0, 0x7fff0000),         # ret ALLOW
        struct.pack("<HBBI", 0x06, 0, 0, 0x00050001),         # ret ERRNO(EPERM=1)
    ]
    raw_insns = b"".join(insns)
    buf = ctypes.create_string_buffer(raw_insns, len(raw_insns))
    class SockFprog(ctypes.Structure):
        _fields_ = [("len", ctypes.c_ushort), ("filter", ctypes.c_void_p)]
    fprog = SockFprog(len(insns), ctypes.addressof(buf))
    rc_sc = libc.prctl(22, 2, ctypes.byref(fprog), 0, 0)
    assert rc_sc == 0, f"prctl seccomp failed: {ctypes.get_errno()}"
    r1, e1 = sc(cfg["add_key"], b"user", b"blocked", b"x", 1, -3)
    r2, e2 = sc(cfg["request_key"], b"user", b"probe_sess_key", None, 0)
    r3, e3 = sc(cfg["keyctl"], 10, -3, b"user", b"probe_sess_key", 0)
    r4, e4 = sc(cfg["keyctl"], 0, -3, 0)
    print(json.dumps({
        "seccomp_installed": True,
        "add_key": [r1, e1],
        "request_key": [r2, e2],
        "keyctl_search": [r3, e3],
        "keyctl_get_id": [r4, e4],
    }))
"""


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--json-out")
    args = ap.parse_args()

    mach = platform.machine()
    if platform.system() != "Linux" or mach not in ARCH_CONFIG:
        raise SystemExit(f"Unsupported platform: {platform.system()} {mach}")
    if not shutil.which("bwrap"):
        raise SystemExit("bwrap not found")

    cfg = ARCH_CONFIG[mach]
    cfg_json = json.dumps(cfg)
    libc = ctypes.CDLL(ctypes.util.find_library("c"), use_errno=True)

    def sc(*call_args):
        ctypes.set_errno(0)
        r = int(libc.syscall(*call_args))
        return r, ctypes.get_errno()

    created_keys = []
    try:
        parent_rid_sess, _ = sc(cfg["keyctl"], KEYCTL_GET_KEYRING_ID, KEY_SPEC_SESSION_KEYRING, 0)
        parent_rid_user, _ = sc(cfg["keyctl"], KEYCTL_GET_KEYRING_ID, KEY_SPEC_USER_KEYRING, 0)
        k_s, es = sc(cfg["add_key"], b"user", b"probe_sess_key", b"PARENT_SESS_SECRET", 18, KEY_SPEC_SESSION_KEYRING)
        k_u, eu = sc(cfg["add_key"], b"user", b"probe_user_key", b"PARENT_USER_SECRET", 18, KEY_SPEC_USER_KEYRING)
        for k in (k_s, k_u):
            if k > 0:
                created_keys.append(k)

        bwrap_cmd = build_bwrap_base()

        def run_child(mode: str) -> dict:
            p = subprocess.run(
                [*bwrap_cmd, sys.executable, "-c", CHILD_INSPECT_AND_WRITE, cfg_json, mode],
                capture_output=True,
                text=True,
                timeout=10,
                check=True,
            )
            return json.loads(p.stdout)

        r_inspect = run_child("inspect_and_write")
        if r_inspect["child_add_session"][0] > 0:
            created_keys.append(r_inspect["child_add_session"][0])

        # Verify parent reads key written by bwrap child
        kp_back, ep_back = sc(cfg["keyctl"], KEYCTL_SEARCH, KEY_SPEC_SESSION_KEYRING, b"user", b"probe_child_to_parent", 0)
        back_data = None
        if kp_back > 0:
            buf = ctypes.create_string_buffer(128)
            n, _ = sc(cfg["keyctl"], KEYCTL_READ, kp_back, buf, 128)
            if n >= 0:
                back_data = buf.raw[:n].decode("utf-8", "replace")

        r_cross_w = run_child("cross_writer")
        if r_cross_w["add_key"][0] > 0:
            created_keys.append(r_cross_w["add_key"][0])
        r_cross_r = run_child("cross_reader")
        r_join = run_child("join_session_closure")
        r_seccomp = run_child("seccomp_closure")

        out = {
            "platform": {"system": platform.system(), "release": platform.release(), "machine": mach},
            "bwrap_cmd": bwrap_cmd,
            "parent": {
                "ring_id_session": parent_rid_sess,
                "ring_id_user": parent_rid_user,
                "add_session_key": [k_s, es],
                "add_user_key": [k_u, eu],
                "readback_child_session_key": [kp_back, ep_back, back_data],
            },
            "bwrap_inspect_and_write": r_inspect,
            "bwrap_cross_sandbox": {
                "writer": r_cross_w,
                "reader": r_cross_r,
            },
            "closure_join_session_keyring": r_join,
            "closure_seccomp_eperm": r_seccomp,
        }
    finally:
        for k in created_keys:
            sc(cfg["keyctl"], KEYCTL_INVALIDATE, k)

    rendered = json.dumps(out, indent=2)
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            f.write(rendered + "\n")
    else:
        print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
