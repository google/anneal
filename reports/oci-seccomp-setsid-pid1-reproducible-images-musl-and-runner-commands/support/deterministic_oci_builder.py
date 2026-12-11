#!/usr/bin/env python3
"""Bit-for-bit deterministic multi-arch OCI Image Layout + Image Index builder.

Constructs an OCI Image Layout (v1.0.0) with:
  - Deterministic ustar tar layers: mtime=0 (SOURCE_DATE_EPOCH=0), uid=0, gid=0,
    uname="", gname="", normalized permissions, strict lexicographical path sort.
  - Deterministic compression: single-threaded zstd (-T1) or gzip (mtime=0).
  - Canonical sorted-key compact JSON configs, per-arch Image Manifests, and a
    multi-arch OCI Image Index (linux/amd64 + linux/arm64).

Run with --self-test to verify bit-for-bit identical digests across two distinct
build directories with distinct file mtimes.
"""
import argparse
import gzip
import hashlib
import json
import os
import shutil
import stat
import subprocess
import tarfile
import tempfile
import time
from pathlib import Path

OCI_LAYOUT_VERSION = "1.0.0"
MT_INDEX = "application/vnd.oci.image.index.v1+json"
MT_MANIFEST = "application/vnd.oci.image.manifest.v1+json"
MT_CONFIG = "application/vnd.oci.image.config.v1+json"
MT_LAYER_ZSTD = "application/vnd.oci.image.layer.v1.tar+zstd"
MT_LAYER_GZIP = "application/vnd.oci.image.layer.v1.tar+gzip"


def canonical_json(obj) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return "sha256:" + hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> tuple[str, int]:
    h = hashlib.sha256()
    n = 0
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
            n += len(chunk)
    return "sha256:" + h.hexdigest(), n


def write_deterministic_tar(root_dir: Path, tar_path: Path) -> tuple[str, int]:
    """Write a deterministic ustar tar of root_dir and return (diff_id, raw_bytes)."""
    entries: list[tuple[str, Path]] = []
    for dirpath, dirnames, filenames in os.walk(root_dir, followlinks=False):
        dirnames.sort()
        filenames.sort()
        rel_dir = Path(dirpath).relative_to(root_dir)
        if str(rel_dir) != ".":
            entries.append((rel_dir.as_posix(), Path(dirpath)))
        for fn in filenames:
            fp = Path(dirpath) / fn
            rel = fp.relative_to(root_dir).as_posix()
            entries.append((rel, fp))
    entries.sort(key=lambda x: x[0].encode("utf-8"))

    with tarfile.open(tar_path, mode="w", format=tarfile.USTAR_FORMAT) as tf:
        for rel, full in entries:
            st = os.lstat(full)
            ti = tarfile.TarInfo(name=rel)
            ti.mtime = 0
            ti.uid = 0
            ti.gid = 0
            ti.uname = ""
            ti.gname = ""
            if stat.S_ISLNK(st.st_mode):
                ti.type = tarfile.SYMTYPE
                ti.linkname = os.readlink(full)
                ti.mode = 0o777
                ti.size = 0
                tf.addfile(ti)
            elif stat.S_ISDIR(st.st_mode):
                ti.type = tarfile.DIRTYPE
                ti.mode = 0o755
                ti.size = 0
                tf.addfile(ti)
            elif stat.S_ISREG(st.st_mode):
                ti.type = tarfile.REGTYPE
                ti.mode = 0o755 if (st.st_mode & 0o111) else 0o644
                ti.size = st.st_size
                with open(full, "rb") as f:
                    tf.addfile(ti, f)
    return sha256_file(tar_path)


def compress_layer(tar_path: Path, out_path: Path, codec: str, level: int) -> tuple[str, int, str]:
    if codec == "zstd":
        subprocess.run(
            ["zstd", f"-{level}", "-T1", "--no-progress", "-q", "-f", str(tar_path), "-o", str(out_path)],
            check=True,
        )
        digest, size = sha256_file(out_path)
        return digest, size, MT_LAYER_ZSTD
    if codec == "gzip":
        with open(tar_path, "rb") as fin, open(out_path, "wb") as raw_out:
            with gzip.GzipFile(filename="", mode="wb", compresslevel=level, fileobj=raw_out, mtime=0) as gz:
                shutil.copyfileobj(fin, gz, length=1 << 20)
        digest, size = sha256_file(out_path)
        return digest, size, MT_LAYER_GZIP
    raise ValueError(f"unsupported codec: {codec}")


def write_blob(blobs_dir: Path, data: bytes) -> tuple[str, int]:
    digest = sha256_bytes(data)
    hex_part = digest.split(":", 1)[1]
    dest = blobs_dir / hex_part
    if not dest.exists():
        dest.write_bytes(data)
    return digest, len(data)


def build_multiarch_oci_layout(
    arch_roots: dict[str, Path],
    layout_dir: Path,
    codec: str = "zstd",
    level: int = 3,
    entrypoint: list[str] | None = None,
) -> dict:
    if layout_dir.exists():
        shutil.rmtree(layout_dir)
    blobs_dir = layout_dir / "blobs/sha256"
    blobs_dir.mkdir(parents=True)
    (layout_dir / "oci-layout").write_bytes(canonical_json({"imageLayoutVersion": OCI_LAYOUT_VERSION}))

    index_manifests = []
    summary = {"codec": codec, "level": level, "arches": {}}

    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        for arch in sorted(arch_roots.keys()):
            root_dir = arch_roots[arch]
            raw_tar = td_path / f"{arch}.tar"
            comp_tar = td_path / f"{arch}.tar.{codec}"
            diff_id, raw_size = write_deterministic_tar(root_dir, raw_tar)
            layer_digest, layer_size, layer_mt = compress_layer(raw_tar, comp_tar, codec, level)
            shutil.copy2(comp_tar, blobs_dir / layer_digest.split(":", 1)[1])

            config_obj = {
                "architecture": arch,
                "config": {
                    "Entrypoint": entrypoint or ["/bin/gate"],
                    "Env": ["PATH=/usr/local/bin:/usr/bin:/bin"],
                    "User": "0:0",
                    "WorkingDir": "/",
                },
                "created": "1970-01-01T00:00:00Z",
                "os": "linux",
                "rootfs": {
                    "diff_ids": [diff_id],
                    "type": "layers",
                },
            }
            config_digest, config_size = write_blob(blobs_dir, canonical_json(config_obj))

            manifest_obj = {
                "config": {
                    "digest": config_digest,
                    "mediaType": MT_CONFIG,
                    "size": config_size,
                },
                "layers": [
                    {
                        "digest": layer_digest,
                        "mediaType": layer_mt,
                        "size": layer_size,
                    }
                ],
                "mediaType": MT_MANIFEST,
                "schemaVersion": 2,
            }
            manifest_digest, manifest_size = write_blob(blobs_dir, canonical_json(manifest_obj))

            index_manifests.append({
                "digest": manifest_digest,
                "mediaType": MT_MANIFEST,
                "platform": {"architecture": arch, "os": "linux"},
                "size": manifest_size,
            })
            summary["arches"][arch] = {
                "diff_id": diff_id,
                "raw_tar_bytes": raw_size,
                "layer_digest": layer_digest,
                "layer_bytes": layer_size,
                "config_digest": config_digest,
                "manifest_digest": manifest_digest,
            }

    index_obj = {
        "manifests": index_manifests,
        "mediaType": MT_INDEX,
        "schemaVersion": 2,
    }
    index_bytes = canonical_json(index_obj)
    (layout_dir / "index.json").write_bytes(index_bytes)
    summary["index_digest"] = sha256_bytes(index_bytes)
    summary["index_bytes"] = len(index_bytes)
    return summary


def self_test():
    results = {}
    for codec, level in [("zstd", 3), ("gzip", 6)]:
        summaries = []
        for run_idx in (1, 2):
            with tempfile.TemporaryDirectory(prefix=f"oci_det_run{run_idx}_") as td:
                td_p = Path(td)
                arches = {}
                for arch in ("amd64", "arm64"):
                    r = td_p / f"rootfs_{arch}_{run_idx}"
                    (r / "bin").mkdir(parents=True)
                    (r / "etc").mkdir(parents=True)
                    (r / "bin/gate").write_bytes(f"#!/bin/sh\necho deterministic-{arch}\n".encode())
                    os.chmod(r / "bin/gate", 0o755)
                    (r / "etc/os-release").write_text("ID=minimal\nVERSION_ID=1\n")
                    os.symlink("gate", r / "bin/gate-link")
                    t = 1700000000 + run_idx * 12345
                    for p in [r / "bin/gate", r / "etc/os-release", r / "bin", r / "etc"]:
                        os.utime(p, (t, t))
                    arches[arch] = r
                layout = td_p / "layout"
                summaries.append(build_multiarch_oci_layout(arches, layout, codec=codec, level=level))
            if run_idx == 1:
                time.sleep(0.05)

        s1, s2 = summaries
        identical = s1 == s2
        results[f"{codec}-{level}"] = {
            "bit_identical": identical,
            "index_digest": s1["index_digest"],
            "amd64_manifest": s1["arches"]["amd64"]["manifest_digest"],
            "arm64_manifest": s1["arches"]["arm64"]["manifest_digest"],
            "amd64_layer": s1["arches"]["amd64"]["layer_digest"],
            "amd64_diff_id": s1["arches"]["amd64"]["diff_id"],
        }
        assert identical, f"Digest mismatch for {codec}-{level}"
    print(json.dumps(results, indent=2))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        self_test()


if __name__ == "__main__":
    main()
