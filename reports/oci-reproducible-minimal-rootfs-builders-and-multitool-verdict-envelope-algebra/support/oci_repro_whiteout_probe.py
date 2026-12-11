#!/usr/bin/env python3
"""Local reproducible multi-arch OCI builder, zstd/gzip determinism, and .wh.* whiteout probe.

Tests:
  1. Pure FROM scratch multi-arch (linux/amd64 + linux/arm64) OCI Image Layout built twice
     across distinct directories, skewed file mtimes, and randomized creation order ->
     verifies bit-for-bit identical diff_id, compressed layer, config, per-arch manifest,
     and Image Index SHA-256 digests.
  2. Compression determinism matrix using system zstd (1.5.7) and gzip (1.14):
     - zstd -3 -T1 (single-threaded): bit-identical across runs
     - zstd -3 -T1 vs zstd -3 -T4 (multi-threaded): tests whether thread count alters framing/SHA-256
     - gzip -6 -n (no name/mtime) vs gzip -6 (embeds mtime): verifies non-determinism trap
     - GNU tar normalized (--sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner --format=ustar)
       vs unnormalized GNU tar
  3. Multi-arch Image Index vs per-platform manifest digest isolation:
     mutating only the arm64 layer changes the Image Index digest and arm64 manifest digest,
     while leaving the amd64 manifest digest strictly unchanged.
  4. OCI .wh.<name> explicit whiteout and .wh..wh..opq opaque whiteout semantics executed
     live inside rootless podman (oci:<layout>) using a tiny statically linked Rust probe binary
     (compiled to a temporary directory, never saved in the corpus).
"""

from __future__ import annotations

import gzip
import hashlib
import io
import json
import os
import shutil
import subprocess
import tarfile
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Tuple


def sha256_bytes(data: bytes) -> str:
    return "sha256:" + hashlib.sha256(data).hexdigest()


def canonical_json(obj: object) -> bytes:
    return json.dumps(obj, separators=(",", ":"), sort_keys=True).encode("utf-8")


def build_deterministic_tar(entries: List[Tuple[str, str, Optional[bytes], int]]) -> bytes:
    """Create a canonical POSIX ustar tar archive.

    entries: list of (arcname, kind ['dir'|'file'], payload_or_None, mode)
    Sorted lexicographically by UTF-8 path; uid=0, gid=0, uname='', gname='', mtime=0.
    """
    buf = io.BytesIO()
    seen = set()
    with tarfile.open(fileobj=buf, mode="w", format=tarfile.USTAR_FORMAT) as tf:
        for arcname, kind, payload, mode in sorted(entries, key=lambda e: e[0].encode("utf-8")):
            assert arcname not in seen, f"duplicate tar path: {arcname}"
            seen.add(arcname)
            ti = tarfile.TarInfo(name=arcname)
            ti.uid = 0
            ti.gid = 0
            ti.uname = ""
            ti.gname = ""
            ti.mtime = 0
            ti.mode = mode
            if kind == "dir":
                ti.type = tarfile.DIRTYPE
                ti.size = 0
                tf.addfile(ti)
            elif kind == "file":
                assert payload is not None
                ti.type = tarfile.REGTYPE
                ti.size = len(payload)
                tf.addfile(ti, io.BytesIO(payload))
            else:
                raise ValueError(f"unsupported kind: {kind}")
    return buf.getvalue()


def compress_zstd(raw: bytes, level: int = 3, threads: int = 1) -> bytes:
    res = subprocess.run(
        ["zstd", f"-{level}", f"-T{threads}", "-q", "-c", "--no-check"],
        input=raw,
        capture_output=True,
        check=True,
    )
    return res.stdout


def compress_zstd_with_checksum(raw: bytes, level: int = 3, threads: int = 1) -> bytes:
    res = subprocess.run(
        ["zstd", f"-{level}", f"-T{threads}", "-q", "-c"],
        input=raw,
        capture_output=True,
        check=True,
    )
    return res.stdout


def compress_gzip_deterministic(raw: bytes, level: int = 6) -> bytes:
    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buf, compresslevel=level, mtime=0) as gz:
        gz.write(raw)
    return buf.getvalue()


def write_oci_layout(
    layout_dir: Path,
    arch_specs: Dict[str, List[bytes]],
    codec: str,
    entrypoint: List[str],
) -> Dict[str, object]:
    """Write a complete multi-arch OCI Image Layout (image-spec v1.1)."""
    blobs_dir = layout_dir / "blobs" / "sha256"
    blobs_dir.mkdir(parents=True, exist_ok=True)
    (layout_dir / "oci-layout").write_bytes(canonical_json({"imageLayoutVersion": "1.0.0"}))

    def put_blob(data: bytes) -> Tuple[str, int]:
        dgst = sha256_bytes(data)
        (blobs_dir / dgst.split(":", 1)[1]).write_bytes(data)
        return dgst, len(data)

    layer_mt = (
        "application/vnd.oci.image.layer.v1.tar+zstd"
        if codec == "zstd"
        else "application/vnd.oci.image.layer.v1.tar+gzip"
    )
    index_manifests = []
    per_arch_report: Dict[str, object] = {}

    for arch in sorted(arch_specs.keys()):
        raw_layers = arch_specs[arch]
        diff_ids = []
        layer_descs = []
        for raw in raw_layers:
            diff_ids.append(sha256_bytes(raw))
            comp = compress_zstd_with_checksum(raw, 3, 1) if codec == "zstd" else compress_gzip_deterministic(raw, 6)
            ld, lsz = put_blob(comp)
            layer_descs.append({"mediaType": layer_mt, "digest": ld, "size": lsz})

        config_obj = {
            "architecture": arch,
            "os": "linux",
            "created": "1970-01-01T00:00:00Z",
            "config": {"Entrypoint": entrypoint, "Env": ["PATH=/bin"]},
            "rootfs": {"type": "layers", "diff_ids": diff_ids},
            "history": [{"created": "1970-01-01T00:00:00Z", "created_by": f"scratch-layer-{i}"} for i in range(len(raw_layers))],
        }
        cfg_bytes = canonical_json(config_obj)
        cfg_d, cfg_sz = put_blob(cfg_bytes)

        manifest_obj = {
            "schemaVersion": 2,
            "mediaType": "application/vnd.oci.image.manifest.v1+json",
            "config": {
                "mediaType": "application/vnd.oci.image.config.v1+json",
                "digest": cfg_d,
                "size": cfg_sz,
            },
            "layers": layer_descs,
        }
        man_bytes = canonical_json(manifest_obj)
        man_d, man_sz = put_blob(man_bytes)
        platform = {"os": "linux", "architecture": arch}
        if arch == "arm64":
            platform["variant"] = "v8"
        index_manifests.append(
            {
                "mediaType": "application/vnd.oci.image.manifest.v1+json",
                "digest": man_d,
                "size": man_sz,
                "platform": platform,
            }
        )
        per_arch_report[arch] = {
            "diff_ids": diff_ids,
            "layer_digests": [d["digest"] for d in layer_descs],
            "layer_sizes": [d["size"] for d in layer_descs],
            "config_digest": cfg_d,
            "manifest_digest": man_d,
        }

    index_obj = {
        "schemaVersion": 2,
        "mediaType": "application/vnd.oci.image.index.v1+json",
        "manifests": index_manifests,
    }
    index_bytes = canonical_json(index_obj)
    (layout_dir / "index.json").write_bytes(index_bytes)
    return {
        "codec": codec,
        "index_digest": sha256_bytes(index_bytes),
        "index_size": len(index_bytes),
        "platforms": per_arch_report,
    }


def compile_static_probe_binary(build_dir: Path) -> bytes:
    """Compile a tiny static x86_64 Rust binary that inspects rootfs files and prints JSON."""
    src = build_dir / "probe.rs"
    src.write_text(
        r'''
use std::fs;
use std::path::Path;
fn list_dir(p: &str) -> Vec<String> {
    let mut out = Vec::new();
    if let Ok(rd) = fs::read_dir(p) {
        for e in rd.flatten() {
            if let Some(s) = e.file_name().to_str() {
                out.push(s.to_string());
            }
        }
    }
    out.sort();
    out
}
fn main() {
    let bin_entries = list_dir("/bin");
    let etc_entries = list_dir("/etc");
    let dir_entries = list_dir("/dir");
    let keep_exists = Path::new("/bin/keep.txt").exists();
    let removed_exists = Path::new("/bin/remove_me.txt").exists();
    let wh_visible = Path::new("/bin/.wh.remove_me.txt").exists();
    let opq_visible = Path::new("/dir/.wh..wh..opq").exists();
    let old_a_exists = Path::new("/dir/a.txt").exists();
    let new_c_exists = Path::new("/dir/c.txt").exists();
    println!(
        "{{\"bin\":{:?},\"etc\":{:?},\"dir\":{:?},\"keep\":{},\"removed\":{},\"wh_visible\":{},\"opq_visible\":{},\"old_a\":{},\"new_c\":{}}}",
        bin_entries, etc_entries, dir_entries, keep_exists, removed_exists, wh_visible, opq_visible, old_a_exists, new_c_exists
    );
}
'''
    )
    out_bin = build_dir / "probe_bin"
    subprocess.run(
        [
            "rustc",
            "-O",
            "-C",
            "target-feature=+crt-static",
            "-C",
            "relocation-model=pie",
            "-C",
            "codegen-units=1",
            "-C",
            "symbol-mangling-version=v0",
            "--remap-path-prefix",
            f"{build_dir}=/src",
            str(src),
            "-o",
            str(out_bin),
        ],
        check=True,
        capture_output=True,
    )
    return out_bin.read_bytes()


def run_probe() -> Dict[str, object]:
    report: Dict[str, object] = {}
    with tempfile.TemporaryDirectory(prefix="oci_repro_probe_") as td:
        root = Path(td)
        probe_elf = compile_static_probe_binary(root)
        report["static_probe_elf_bytes"] = len(probe_elf)
        report["static_probe_elf_sha256"] = sha256_bytes(probe_elf)

        # -------------------------------------------------------------------
        # 1. Reproducibility across two distinct staging dirs with skewed mtimes
        # -------------------------------------------------------------------
        def stage_and_pack_from_disk(stage_dir: Path, mtime_val: int, reverse_creation: bool) -> Tuple[bytes, bytes]:
            (stage_dir / "bin").mkdir(parents=True)
            (stage_dir / "etc").mkdir(parents=True)
            files = [
                ("bin/verifier", probe_elf, 0o755),
                ("etc/policy.json", b'{"quorum":2,"mode":"strict"}\n', 0o644),
                ("etc/trust.vkey", b"example.org/log+01020304+AAAA\n", 0o644),
            ]
            if reverse_creation:
                files = list(reversed(files))
            for rel, content, mode in files:
                p = stage_dir / rel
                p.write_bytes(content)
                os.chmod(p, mode)
                os.utime(p, (mtime_val, mtime_val))
            for d in [stage_dir, stage_dir / "bin", stage_dir / "etc"]:
                os.utime(d, (mtime_val, mtime_val))

            # Normalized GNU tar
            norm_tar = subprocess.run(
                [
                    "tar",
                    "--sort=name",
                    "--mtime=@0",
                    "--owner=0",
                    "--group=0",
                    "--numeric-owner",
                    "--format=ustar",
                    "-C",
                    str(stage_dir),
                    "-cf",
                    "-",
                    ".",
                ],
                capture_output=True,
                check=True,
            ).stdout
            # Unnormalized GNU tar
            raw_tar = subprocess.run(
                ["tar", "-C", str(stage_dir), "-cf", "-", "."],
                capture_output=True,
                check=True,
            ).stdout
            return norm_tar, raw_tar

        norm1, raw1 = stage_and_pack_from_disk(root / "stage_a", 1700000111, False)
        norm2, raw2 = stage_and_pack_from_disk(root / "stage_b", 1799999999, True)
        report["gnu_tar_normalized_identical"] = sha256_bytes(norm1) == sha256_bytes(norm2)
        report["gnu_tar_normalized_sha256"] = sha256_bytes(norm1)
        report["gnu_tar_unnormalized_identical"] = sha256_bytes(raw1) == sha256_bytes(raw2)

        # -------------------------------------------------------------------
        # 2. Compression determinism: zstd --single-thread vs -T1/-T2/-T4/-T0, gzip -n vs default
        # -------------------------------------------------------------------
        # Build a 24 MiB payload (> 16 MiB zstd -3 ZSTDMT job size) to expose
        # --single-thread (nbWorkers=0) vs -T1..-T0 (ZSTDMT block framing).
        seed = hashlib.sha256(b"oci-repro-seed").digest()
        buf24 = bytearray()
        for idx in range(24 * 1024 * 32):
            if idx % 4 == 0:
                seed = hashlib.sha256(seed).digest()
            buf24.extend(seed)
        big_payload = bytes(buf24)

        def run_zstd(flag: str) -> bytes:
            return subprocess.run(
                ["zstd", "-3", flag, "-q", "-c"],
                input=big_payload,
                capture_output=True,
                check=True,
            ).stdout

        z_st_a = run_zstd("--single-thread")
        z_st_b = run_zstd("--single-thread")
        z_t1_a = run_zstd("-T1")
        z_t2_a = run_zstd("-T2")
        z_t4_a = run_zstd("-T4")
        z_t0_a = run_zstd("-T0")

        # System gzip with -n vs without -n across two files with different mtimes
        f1 = root / "g1.tar"
        f2 = root / "g2.tar"
        f1.write_bytes(norm1)
        f2.write_bytes(norm2)
        os.utime(f1, (1700000111, 1700000111))
        os.utime(f2, (1799999999, 1799999999))
        gz_n1 = subprocess.run(["gzip", "-6", "-n", "-c", str(f1)], capture_output=True, check=True).stdout
        gz_n2 = subprocess.run(["gzip", "-6", "-n", "-c", str(f2)], capture_output=True, check=True).stdout
        gz_def1 = subprocess.run(["gzip", "-6", "-c", str(f1)], capture_output=True, check=True).stdout
        gz_def2 = subprocess.run(["gzip", "-6", "-c", str(f2)], capture_output=True, check=True).stdout

        report["compression_determinism"] = {
            "big_payload_bytes": len(big_payload),
            "zstd_3_single_thread_repeatable": z_st_a == z_st_b,
            "zstd_3_single_thread_bytes": len(z_st_a),
            "zstd_3_single_thread_sha256": sha256_bytes(z_st_a),
            "zstd_3_T1_bytes": len(z_t1_a),
            "zstd_3_T1_sha256": sha256_bytes(z_t1_a),
            "zstd_3_single_thread_equals_T1": z_st_a == z_t1_a,
            "zstd_3_T1_equals_T2_T4_T0": (z_t1_a == z_t2_a == z_t4_a == z_t0_a),
            "gzip_6_n_identical": gz_n1 == gz_n2,
            "gzip_6_n_bytes": len(gz_n1),
            "gzip_6_default_identical": gz_def1 == gz_def2,
        }

        # -------------------------------------------------------------------
        # 3. Full multi-arch OCI Layout reproducibility & Index/Platform digest isolation
        # -------------------------------------------------------------------
        arm64_placeholder = b"\x7fELF\x02\x01\x01\x00" + b"ARM64_PLACEHOLDER_V1" * 64
        arm64_placeholder_v2 = b"\x7fELF\x02\x01\x01\x00" + b"ARM64_PLACEHOLDER_V2" * 64

        amd64_layer = build_deterministic_tar([
            ("bin", "dir", None, 0o755),
            ("bin/probe", "file", probe_elf, 0o755),
            ("etc", "dir", None, 0o755),
            ("etc/policy.json", "file", b'{"mode":"strict"}\n', 0o644),
        ])
        arm64_layer_v1 = build_deterministic_tar([
            ("bin", "dir", None, 0o755),
            ("bin/probe", "file", arm64_placeholder, 0o755),
            ("etc", "dir", None, 0o755),
            ("etc/policy.json", "file", b'{"mode":"strict"}\n', 0o644),
        ])
        arm64_layer_v2 = build_deterministic_tar([
            ("bin", "dir", None, 0o755),
            ("bin/probe", "file", arm64_placeholder_v2, 0o755),
            ("etc", "dir", None, 0o755),
            ("etc/policy.json", "file", b'{"mode":"strict"}\n', 0o644),
        ])

        idx_zstd_1 = write_oci_layout(root / "oci_zstd_1", {"amd64": [amd64_layer], "arm64": [arm64_layer_v1]}, "zstd", ["/bin/probe"])
        idx_zstd_2 = write_oci_layout(root / "oci_zstd_2", {"amd64": [amd64_layer], "arm64": [arm64_layer_v1]}, "zstd", ["/bin/probe"])
        idx_zstd_arm_mut = write_oci_layout(root / "oci_zstd_mut", {"amd64": [amd64_layer], "arm64": [arm64_layer_v2]}, "zstd", ["/bin/probe"])
        idx_gzip_1 = write_oci_layout(root / "oci_gzip_1", {"amd64": [amd64_layer], "arm64": [arm64_layer_v1]}, "gzip", ["/bin/probe"])
        idx_gzip_2 = write_oci_layout(root / "oci_gzip_2", {"amd64": [amd64_layer], "arm64": [arm64_layer_v1]}, "gzip", ["/bin/probe"])

        report["multi_arch_repro"] = {
            "zstd_index_run1_eq_run2": idx_zstd_1 == idx_zstd_2,
            "gzip_index_run1_eq_run2": idx_gzip_1 == idx_gzip_2,
            "zstd_index_digest": idx_zstd_1["index_digest"],
            "gzip_index_digest": idx_gzip_1["index_digest"],
            "zstd_amd64_manifest_digest": idx_zstd_1["platforms"]["amd64"]["manifest_digest"],
            "zstd_arm64_manifest_digest": idx_zstd_1["platforms"]["arm64"]["manifest_digest"],
            "arm64_mutation_changes_index": idx_zstd_1["index_digest"] != idx_zstd_arm_mut["index_digest"],
            "arm64_mutation_preserves_amd64_manifest": (
                idx_zstd_1["platforms"]["amd64"]["manifest_digest"]
                == idx_zstd_arm_mut["platforms"]["amd64"]["manifest_digest"]
            ),
            "amd64_layer_bytes_zstd": idx_zstd_1["platforms"]["amd64"]["layer_sizes"][0],
            "amd64_layer_bytes_gzip": idx_gzip_1["platforms"]["amd64"]["layer_sizes"][0],
        }

        # -------------------------------------------------------------------
        # 4. Live Podman whiteout (.wh.<name> + .wh..wh..opq) execution test
        # -------------------------------------------------------------------
        wh_layer0 = build_deterministic_tar([
            ("bin", "dir", None, 0o755),
            ("bin/probe", "file", probe_elf, 0o755),
            ("bin/keep.txt", "file", b"keep\n", 0o644),
            ("bin/remove_me.txt", "file", b"secret_in_lower_layer\n", 0o644),
            ("dir", "dir", None, 0o755),
            ("dir/a.txt", "file", b"lower_a\n", 0o644),
            ("dir/b.txt", "file", b"lower_b\n", 0o644),
            ("etc", "dir", None, 0o755),
            ("etc/base.txt", "file", b"base\n", 0o644),
        ])
        wh_layer1 = build_deterministic_tar([
            ("bin", "dir", None, 0o755),
            ("bin/.wh.remove_me.txt", "file", b"", 0o644),
            ("dir", "dir", None, 0o755),
            ("dir/.wh..wh..opq", "file", b"", 0o644),
            ("dir/c.txt", "file", b"upper_c\n", 0o644),
        ])
        wh_layout = root / "oci_whiteout"
        wh_meta = write_oci_layout(wh_layout, {"amd64": [wh_layer0, wh_layer1]}, "zstd", ["/bin/probe"])

        pod_res = subprocess.run(
            ["podman", "run", "--rm", "--network=none", f"oci:{wh_layout}"],
            capture_output=True,
            text=True,
        )
        wh_obs = json.loads(pod_res.stdout.strip()) if pod_res.returncode == 0 else {"error": pod_res.stderr}
        report["podman_whiteout_execution"] = {
            "rc": pod_res.returncode,
            "manifest_digest": wh_meta["platforms"]["amd64"]["manifest_digest"],
            "observed_rootfs": wh_obs,
            "explicit_wh_hid_lower_file": wh_obs.get("removed") is False and wh_obs.get("keep") is True,
            "whiteout_markers_hidden": wh_obs.get("wh_visible") is False and wh_obs.get("opq_visible") is False,
            "opaque_wh_cleared_lower_and_kept_same_layer": wh_obs.get("old_a") is False and wh_obs.get("new_c") is True,
        }

    return report


if __name__ == "__main__":
    print(json.dumps(run_probe(), indent=2))
