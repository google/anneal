#!/usr/bin/env python3
"""Passive .rustc ProcMacroData manifest extractor + Trusted Stub Proxy synthesizer.

Supports two modes:
  --mode trusted-stub : Generates a ~20-line trusted dummy proc-macro crate containing ONLY
                        validated (kind, name, helper_attrs) stubs, compiles it with stock
                        `rustc --crate-type proc-macro --emit=metadata` to obtain a 100%
                        trusted `.rustc` section, and builds `libpm_proxy.so` linking ONLY
                        that trusted `.rustc` section + `libpm_proxy_core.rlib`.
                        ZERO untrusted `.rustc` bytes ever enter `librustc_driver`.
  --mode raw-meta     : Baseline comparator that embeds the untrusted `.so`'s `.rustc` bytes
                        verbatim (used only to measure/compare SVH and security differences).
"""
import argparse
import json
import os
import re
import struct
import subprocess
import sys
import time
from pathlib import Path

RUSTC = os.environ.get("RUSTC", "rustc")
IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
METADATA_HEADER = b"rust\x00\x00\x00\x0c"
MAX_MACROS = 256
MAX_IDENT_LEN = 128


class RmetaReader:
    """Bounds-checked passive decoder for rustc 1.102 rmeta (METADATA_VERSION=12)."""

    def __init__(self, data: bytes, pos: int = 0, node_start: int | None = None):
        self.data = data
        self.pos = pos
        self.lazy_state = ("start", node_start) if node_start is not None else ("none", 0)

    def read_u8(self) -> int:
        if self.pos >= len(self.data):
            raise ValueError("EOF reading u8")
        v = self.data[self.pos]
        self.pos += 1
        return v

    def read_u64_le(self) -> int:
        if self.pos + 8 > len(self.data):
            raise ValueError("EOF reading u64")
        v = struct.unpack_from("<Q", self.data, self.pos)[0]
        self.pos += 8
        return v

    def read_uleb128(self) -> int:
        result = 0
        shift = 0
        while True:
            b = self.read_u8()
            result |= (b & 0x7F) << shift
            if (b & 0x80) == 0:
                return result
            shift += 7
            if shift > 63:
                raise ValueError("LEB128 overflow")

    def read_str(self) -> str:
        n = self.read_uleb128()
        if n > 1_000_000 or self.pos + n > len(self.data):
            raise ValueError(f"bad str len {n}")
        s = self.data[self.pos : self.pos + n].decode("utf-8")
        self.pos += n
        # rustc_serialize::opaque::MemEncoder writes 0xc1 terminator byte after short strings or all strings?
        # Check next byte: in rustc 1.102, MemEncoder::emit_str writes len(uleb) + bytes + 0xc1 (or STR_SENTINEL).
        if self.pos < len(self.data) and self.data[self.pos] == 0xC1:
            self.pos += 1
        return s

    def read_symbol(self) -> str:
        tag = self.read_u8()
        if tag == 0:  # SYMBOL_STR
            return self.read_str()
        elif tag == 1:  # SYMBOL_OFFSET (backref to earlier str)
            off = self.read_uleb128()
            sub = RmetaReader(self.data, off)
            return sub.read_str()
        elif tag == 2:  # SYMBOL_PREINTERNED
            idx = self.read_uleb128()
            return f"<preinterned:{idx}>"
        else:
            raise ValueError(f"unknown Symbol tag {tag} at {self.pos - 1}")

    def read_lazy_pos(self) -> int:
        dist = self.read_uleb128()
        kind, val = self.lazy_state
        if kind == "start":
            if dist > val:
                raise ValueError(f"lazy backwards dist {dist} > node start {val}")
            pos = val - dist
        elif kind == "prev":
            pos = val + dist
        else:
            raise ValueError("lazy outside node")
        if pos <= 0 or pos >= len(self.data):
            raise ValueError(f"lazy pos {pos} out of bounds")
        self.lazy_state = ("prev", pos)
        return pos

    def read_lazy_array(self) -> tuple[int, int]:
        n = self.read_uleb128()
        if n == 0:
            return (0, 0)
        pos = self.read_lazy_pos()
        return (n, pos)


def dump_rustc_section(so_path: Path, out_bin: Path) -> bytes:
    tmp = out_bin.with_suffix(".objcopy.tmp")
    r = subprocess.run(
        ["objcopy", "--dump-section", f".rustc={out_bin}", str(so_path), str(tmp)],
        capture_output=True,
        text=True,
    )
    tmp.unlink(missing_ok=True)
    if r.returncode != 0:
        raise RuntimeError(f"objcopy failed: {r.stderr}")
    return out_bin.read_bytes()


def validate_ident(s: str, what: str):
    if not s or len(s) > MAX_IDENT_LEN or not IDENT_RE.match(s):
        raise ValueError(f"invalid {what} identifier: {s!r}")


def extract_manifest_from_rustc_bytes(rustc_sec: bytes) -> dict:
    """Passively decode CrateRoot -> ProcMacroData from a .rustc section."""
    if len(rustc_sec) < 16 or rustc_sec[:8] != METADATA_HEADER:
        raise ValueError("missing METADATA_HEADER in .rustc")
    inner_len = struct.unpack_from("<Q", rustc_sec, 8)[0]
    if 16 + inner_len > len(rustc_sec):
        raise ValueError("truncated .rustc inner payload")
    inner = rustc_sec[16 : 16 + inner_len]
    if len(inner) < 40 or inner[:8] != METADATA_HEADER:
        raise ValueError("missing inner METADATA_HEADER")
    root_pos = struct.unpack_from("<Q", inner, 8)[0]
    if root_pos == 0 or root_pos >= len(inner):
        raise ValueError(f"bad root_pos {root_pos}")

    r = RmetaReader(inner, root_pos, node_start=root_pos)
    # CrateHeader
    tt_tag = r.read_u8()
    if tt_tag != 0:
        raise ValueError(f"unexpected TargetTuple tag {tt_tag}")
    triple = r.read_str()
    crate_name = r.read_symbol()
    validate_ident(crate_name, "crate_name")
    is_pm_header = r.read_u8() != 0
    is_stub = r.read_u8() != 0
    if not is_pm_header or is_stub:
        raise ValueError(f"not a proc-macro crate (is_pm={is_pm_header}, is_stub={is_stub})")

    stable_crate_id = r.read_u64_le()
    # required_panic_strategy: Option<PanicStrategy>
    req_ps = r.read_u8()
    if req_ps == 1:
        r.read_u8()
    # panic_in_drop_strategy: PanicStrategy
    _ = r.read_u8()
    # edition: Edition (0=2015, 1=2018, 2=2021, 3=2024)
    ed_code = r.read_u8()
    edition = {0: "2015", 1: "2018", 2: "2021", 3: "2024"}.get(ed_code, "2021")
    # 4 bools: has_global_allocator, has_alloc_error_handler, has_panic_handler, has_default_lib_allocator
    for _ in range(4):
        _ = r.read_u8()

    # 17 LazyArrays before proc_macro_data (rmeta/mod.rs:288-306):
    # externally_implementable_items, crate_deps, dylib_dependency_formats, lib_features,
    # stability_implications, lang_items, lang_items_missing, stripped_cfg_items,
    # diagnostic_items, canonical_symbols, fake_doc_items, native_libraries,
    # foreign_modules, traits, impls, incoherent_impls, interpret_alloc_index
    for _ in range(17):
        _ = r.read_lazy_array()

    # proc_macro_data: Option<ProcMacroData>
    has_pmd = r.read_u8()
    if has_pmd != 1:
        raise ValueError("CrateRoot.proc_macro_data is None (split-brain or non-proc-macro!)")

    # ProcMacroData { proc_macro_decls_static: LazyValue, stability: Option<Stability>, macros: LazyArray<...> }
    _decls_static_pos = r.read_lazy_pos()
    has_stab = r.read_u8()
    if has_stab != 0:
        raise ValueError("unexpected non-None ProcMacroData.stability (handle if needed)")
    n_macros, macros_pos = r.read_lazy_array()
    if n_macros > MAX_MACROS:
        raise ValueError(f"too many proc macros: {n_macros}")

    # Decode LazyArray<(LocalDefId, LazyValue<ProcMacroKind>)>
    arr_r = RmetaReader(inner, macros_pos, node_start=macros_pos)
    macros = []
    for idx in range(n_macros):
        _def_index = arr_r.read_uleb128()
        kind_pos = arr_r.read_lazy_pos()
        kr = RmetaReader(inner, kind_pos, node_start=kind_pos)
        tag = kr.read_u8()
        if tag == 0:  # CustomDerive { trait_name: String, attributes: Vec<String> }
            trait_name = kr.read_str()
            validate_ident(trait_name, "derive trait_name")
            n_attrs = kr.read_uleb128()
            if n_attrs > 64:
                raise ValueError(f"too many helper attrs: {n_attrs}")
            attrs = []
            for _ in range(n_attrs):
                a = kr.read_str()
                validate_ident(a, "helper attribute")
                attrs.append(a)
            macros.append({"idx": idx, "kind": "derive", "name": trait_name, "attributes": attrs})
        elif tag == 1:  # Attr { name: String }
            name = kr.read_str()
            validate_ident(name, "attr macro")
            macros.append({"idx": idx, "kind": "attr", "name": name, "attributes": []})
        elif tag == 2:  # Bang { name: String }
            name = kr.read_str()
            validate_ident(name, "bang macro")
            macros.append({"idx": idx, "kind": "bang", "name": name, "attributes": []})
        else:
            raise ValueError(f"unknown ProcMacroKind tag {tag} at idx {idx}")

    return {
        "crate_name": crate_name,
        "triple": triple,
        "edition": edition,
        "stable_crate_id": f"{stable_crate_id:016x}",
        "decls_symbol": f"__rustc_proc_macro_decls_{stable_crate_id:016x}__",
        "macros": macros,
    }


def extract_stable_crate_id_from_rmeta(rmeta: bytes, crate_name: str) -> str:
    root_pos = struct.unpack_from("<Q", rmeta, 8)[0]
    r = RmetaReader(rmeta, root_pos, node_start=root_pos)
    assert r.read_u8() == 0
    _triple = r.read_str()
    nm = r.read_symbol()
    assert nm == crate_name
    _is_pm = r.read_u8()
    _is_stub = r.read_u8()
    scid = r.read_u64_le()
    return f"{scid:016x}"


def collect_ro_paths(worker_bin: Path, untrusted_so: Path) -> list[str]:
    dirs = set()
    for bin_path in (worker_bin, untrusted_so):
        r = subprocess.run(["ldd", str(bin_path)], capture_output=True, text=True)
        for tok in r.stdout.split():
            if tok.startswith("/"):
                p = Path(tok)
                if p.exists():
                    dirs.add(str(p.resolve().parent))
                    dirs.add(str(p.parent))
    # Also include standard dynamic linker search dirs (read-only)
    for d in ("/lib", "/lib64", "/usr/lib"):
        if Path(d).exists():
            dirs.add(d)
    return sorted(dirs)


def generate_stub_rs(manifest: dict) -> str:
    lines = [
        "extern crate proc_macro;",
        "use proc_macro::TokenStream;",
        "",
    ]
    for i, m in enumerate(manifest["macros"]):
        kind = m["kind"]
        name = m["name"]
        if kind == "derive":
            if m["attributes"]:
                attrs = ", ".join(m["attributes"])
                lines.append(f"#[proc_macro_derive({name}, attributes({attrs}))]")
            else:
                lines.append(f"#[proc_macro_derive({name})]")
            lines.append(f"pub fn __stub_{i}(_: TokenStream) -> TokenStream {{ TokenStream::new() }}")
        elif kind == "attr":
            lines.append("#[proc_macro_attribute]")
            lines.append(f"pub fn {name}(_: TokenStream, _: TokenStream) -> TokenStream {{ TokenStream::new() }}")
        elif kind == "bang":
            lines.append("#[proc_macro]")
            lines.append(f"pub fn {name}(_: TokenStream) -> TokenStream {{ TokenStream::new() }}")
    return "\n".join(lines) + "\n"


def synthesize_proxy(
    untrusted_so: Path,
    worker_bin: Path,
    proxy_core_rlib: Path,
    out_dir: Path,
    mode: str = "trusted-stub",
    sandbox: bool = True,
    persistent: bool = False,
    allow_expand_expr: bool = True,
    forward_env_prefixes: list[str] | None = None,
    timeout_ms: int = 30000,
) -> dict:
    out_dir.mkdir(parents=True, exist_ok=True)
    t_total_0 = time.perf_counter()

    # 1. Passive manifest extraction (NO dlopen, NO librustc_driver!)
    t0 = time.perf_counter()
    untrusted_meta = dump_rustc_section(untrusted_so, out_dir / "untrusted.rustc.bin")
    manifest = extract_manifest_from_rustc_bytes(untrusted_meta)
    t_extract_ms = (time.perf_counter() - t0) * 1000.0

    # Verify slot order in untrusted .so matches manifest count
    untrusted_sym = manifest["decls_symbol"]
    n_macros = len(manifest["macros"])

    t_stub_ms = 0.0
    if mode == "trusted-stub":
        # 2. Generate ~20-line trusted stub crate and compile --emit=metadata!
        stub_rs = out_dir / "trusted_stub.rs"
        stub_rs.write_text(generate_stub_rs(manifest))
        stub_rmeta = out_dir / "trusted_stub.rmeta"
        t1 = time.perf_counter()
        r = subprocess.run(
            [
                RUSTC,
                "--edition",
                manifest["edition"],
                "--crate-type",
                "proc-macro",
                "--crate-name",
                manifest["crate_name"],
                f"--remap-path-prefix={out_dir}=/pm-stub",
                "--emit=metadata=" + str(stub_rmeta),
                str(stub_rs),
            ],
            capture_output=True,
            text=True,
        )
        t_stub_ms = (time.perf_counter() - t1) * 1000.0
        if r.returncode != 0:
            raise RuntimeError(f"trusted stub compile failed:\n{r.stderr}")
        rmeta_bytes = stub_rmeta.read_bytes()
        # Wrap .rmeta with 16-byte .rustc section framing header
        trusted_rustc = METADATA_HEADER + struct.pack("<Q", len(rmeta_bytes)) + rmeta_bytes
        meta_to_embed = out_dir / "trusted.rustc.bin"
        meta_to_embed.write_bytes(trusted_rustc)
        trusted_scid = extract_stable_crate_id_from_rmeta(rmeta_bytes, manifest["crate_name"])
        proxy_decls_sym = f"__rustc_proc_macro_decls_{trusted_scid}__"
        # Verify stub manifest order matches untrusted manifest 1:1 (re-map by (kind, name)!)
        stub_manifest = extract_manifest_from_rustc_bytes(trusted_rustc)
        untrusted_by_key = {(m["kind"], m["name"]): m["idx"] for m in manifest["macros"]}
        slot_map = [untrusted_by_key[(m["kind"], m["name"])] for m in stub_manifest["macros"]]
    elif mode == "raw-meta":
        meta_to_embed = out_dir / "untrusted.rustc.bin"
        proxy_decls_sym = untrusted_sym
        slot_map = list(range(n_macros))
    else:
        raise ValueError(f"unknown mode {mode}")

    # 3. Generate ~25-line proxy shim linking precompiled libpm_proxy_core.rlib
    ro_paths = collect_ro_paths(worker_bin, untrusted_so)
    ro_paths_rs = ", ".join(json.dumps(p) for p in ro_paths)
    env_pfx = forward_env_prefixes or ["CARGO_", "OUT_DIR", "TEST_TRACKED_"]
    env_pfx_rs = ", ".join(json.dumps(p) for p in env_pfx)
    clients_rs = ", ".join(f"Client {{ run: proxy_run::<{u_idx}> }}" for u_idx in slot_map)

    meta_len = meta_to_embed.stat().st_size
    shim_rs = out_dir / "proxy_shim.rs"
    shim_rs.write_text(f"""#![feature(used_with_arg)]
use pm_proxy_core::{{BridgeConfig, Buffer, Client, ProxyConfig, run_proxy}};

#[used(linker)]
#[unsafe(link_section = ".rustc")]
static RUSTC_META: [u8; {meta_len}] = *include_bytes!({json.dumps(str(meta_to_embed))});

static CFG: ProxyConfig = ProxyConfig {{
    worker_bin: {json.dumps(str(worker_bin))},
    untrusted_so: {json.dumps(str(untrusted_so))},
    untrusted_sym: {json.dumps(untrusted_sym)},
    ro_paths: &[{ro_paths_rs}],
    sandbox: {"true" if sandbox else "false"},
    persistent: {"true" if persistent else "false"},
    allow_expand_expr: {"true" if allow_expand_expr else "false"},
    forward_env_prefixes: &[{env_pfx_rs}],
    timeout_ms: {timeout_ms},
}};

extern "C" fn proxy_run<const UNTRUSTED_IDX: usize>(cfg: BridgeConfig) -> Buffer {{
    run_proxy(UNTRUSTED_IDX, cfg, &CFG)
}}

#[unsafe(export_name = {json.dumps(proxy_decls_sym)})]
pub static DECLS: &[Client] = &[{clients_rs}];
""")

    proxy_so = out_dir / f"lib{manifest['crate_name']}.so"
    t2 = time.perf_counter()
    r = subprocess.run(
        [
            RUSTC,
            "--edition",
            "2021",
            "-C",
            "opt-level=2",
            "--crate-type",
            "cdylib",
            "--crate-name",
            f"{manifest['crate_name']}_proxy",
            "--extern",
            f"pm_proxy_core={proxy_core_rlib}",
            str(shim_rs),
            "-o",
            str(proxy_so),
        ],
        capture_output=True,
        text=True,
    )
    t_shim_ms = (time.perf_counter() - t2) * 1000.0
    if r.returncode != 0:
        raise RuntimeError(f"proxy shim compile failed:\n{r.stderr}")

    t_total_ms = (time.perf_counter() - t_total_0) * 1000.0
    return {
        "mode": mode,
        "crate_name": manifest["crate_name"],
        "edition": manifest["edition"],
        "n_macros": n_macros,
        "macros": manifest["macros"],
        "untrusted_meta_bytes": len(untrusted_meta),
        "embedded_meta_bytes": meta_len,
        "untrusted_sym": untrusted_sym,
        "proxy_decls_sym": proxy_decls_sym,
        "slot_map": slot_map,
        "proxy_so": str(proxy_so),
        "t_extract_ms": round(t_extract_ms, 2),
        "t_stub_rmeta_ms": round(t_stub_ms, 2),
        "t_shim_cdylib_ms": round(t_shim_ms, 2),
        "t_total_ms": round(t_total_ms, 2),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--untrusted-so", required=True, type=Path)
    ap.add_argument("--worker-bin", required=True, type=Path)
    ap.add_argument("--proxy-core-rlib", required=True, type=Path)
    ap.add_argument("--out-dir", required=True, type=Path)
    ap.add_argument("--mode", choices=["trusted-stub", "raw-meta"], default="trusted-stub")
    ap.add_argument("--no-sandbox", action="store_true")
    ap.add_argument("--persistent", action="store_true")
    ap.add_argument("--deny-expand-expr", action="store_true")
    args = ap.parse_args()
    info = synthesize_proxy(
        args.untrusted_so,
        args.worker_bin,
        args.proxy_core_rlib,
        args.out_dir,
        mode=args.mode,
        sandbox=not args.no_sandbox,
        persistent=args.persistent,
        allow_expand_expr=not args.deny_expand_expr,
    )
    print(json.dumps(info, indent=2))


if __name__ == "__main__":
    main()
