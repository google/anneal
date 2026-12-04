// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `prefix-seal.json` v2 manifest validation and deterministic balanced chunk
//! packing.

use std::{
    fs::{self, File},
    io::{self, BufRead, BufReader, BufWriter, Read, Write},
    path::{Component, Path, PathBuf},
};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::error::MergeError;

/// Normative maximum raw byte size per prefix NDJSON chunk (128 MiB).
pub const MAX_CHUNK_RAW_BYTES: u64 = 128 * 1024 * 1024;

/// Supported Lean 4 NDJSON export format version.
pub const SUPPORTED_EXPORT_FORMAT_VERSION: &str = "3.1.0";

/// Maximum accepted `prefix-seal.json` file size (16 MiB).
const MAX_SEAL_JSON_BYTES: u64 = 16 * 1024 * 1024;

/// Top-level `prefix-seal.json` v2 manifest (subset consumed by the merger).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PrefixSealV2 {
    pub schema_version: u32,
    #[serde(default)]
    pub toolchain: Option<String>,
    #[serde(default)]
    pub lean_version: Option<String>,
    pub prefix_ndjson_cache: PrefixNdjsonCache,
    #[serde(default)]
    pub sysroot_inventory: Option<SysrootInventoryRef>,
}

/// Optional reference to a release-pinned `sysroot_inventory.json`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SysrootInventoryRef {
    pub file: String,
    pub sha256: String,
    #[serde(default)]
    pub name_count: Option<u64>,
}

/// Chunked prefix NDJSON cache section of `prefix-seal.json` v2.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PrefixNdjsonCache {
    #[serde(default)]
    pub file: Option<String>,
    pub chunk_max_raw_bytes: u64,
    pub chunks: Vec<PrefixChunkEntry>,
    pub export_format_version: String,
    #[serde(default)]
    pub root_policy: Option<String>,
    /// SHA-256 of the ordered concatenation of all `chunks[]` files as stored
    /// on disk.
    pub zstd_sha256: String,
    /// SHA-256 of the ordered concatenation of all decompressed chunks.
    pub raw_sha256: String,
    pub zstd_bytes: u64,
    pub raw_bytes: u64,
    #[serde(default)]
    pub prefix_module_count: Option<u64>,
    #[serde(default)]
    pub root_count: Option<u64>,
    /// Count of declaration records (`axiom`, `def`, `thm`, `opaque`, `quot`,
    /// `inductive`).
    pub decl_count: u64,
    #[serde(default)]
    pub decl_count_semantics: Option<String>,
    #[serde(default)]
    pub trusted: bool,
}

/// One chunk entry inside `prefix_ndjson_cache.chunks[]`.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct PrefixChunkEntry {
    pub file: String,
    pub zstd_sha256: String,
    pub raw_sha256: String,
    pub zstd_bytes: u64,
    pub raw_bytes: u64,
}

/// Validated seal plus its on-disk SHA-256 and parent directory.
#[derive(Debug, Clone)]
pub struct ValidatedSeal {
    pub seal: PrefixSealV2,
    pub seal_sha256: String,
    pub seal_dir: PathBuf,
}

/// Return `true` when `hex` is a canonical 64-character lowercase SHA-256 hex
/// digest.
pub fn is_valid_sha256_hex(hex: &str) -> bool {
    hex.len() == 64 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Format a 32-byte SHA-256 digest as canonical lowercase hex.
pub fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Compute the SHA-256 hex digest of a regular file (rejecting symlinks).
pub fn sha256_regular_file(path: &Path) -> Result<(String, u64), MergeError> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| MergeError::Io(format!("cannot stat `{}`: {e}", path.display())))?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(MergeError::SealPolicy(format!(
            "`{}` must be a regular file (symlinks are disallowed)",
            path.display()
        )));
    }
    let mut file = File::open(path)
        .map_err(|e| MergeError::Io(format!("cannot open `{}`: {e}", path.display())))?;
    let mut hasher = Sha256::new();
    let mut buf = vec![0u8; 256 * 1024];
    let mut total = 0u64;
    loop {
        let n = file
            .read(&mut buf)
            .map_err(|e| MergeError::Io(format!("read error on `{}`: {e}", path.display())))?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
        total = total.saturating_add(n as u64);
    }
    Ok((encode_hex(&hasher.finalize()), total))
}

/// Verify that `name` is a single normal filename component (no directories,
/// `..`, or roots).
pub fn validate_single_filename(name: &str, context: &str) -> Result<(), MergeError> {
    if name.is_empty() || name.contains('/') || name.contains('\\') {
        return Err(MergeError::SealPolicy(format!(
            "{context}: unsafe filename `{name}` (must be a bare file name)"
        )));
    }
    let mut comps = Path::new(name).components();
    match (comps.next(), comps.next()) {
        (Some(Component::Normal(_)), None) => Ok(()),
        _ => Err(MergeError::SealPolicy(format!(
            "{context}: unsafe filename `{name}` (must be a single normal path component)"
        ))),
    }
}

/// Load, optionally pin-verify, and structurally validate `prefix-seal.json`
/// v2.
pub fn load_and_validate_seal(
    seal_path: &Path,
    expect_seal_sha256: Option<&str>,
) -> Result<ValidatedSeal, MergeError> {
    let meta = fs::symlink_metadata(seal_path)
        .map_err(|e| MergeError::Io(format!("cannot stat seal `{}`: {e}", seal_path.display())))?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(MergeError::SealPolicy(format!(
            "seal `{}` must be a regular file (symlinks are disallowed)",
            seal_path.display()
        )));
    }
    let file = File::open(seal_path)
        .map_err(|e| MergeError::Io(format!("cannot open seal `{}`: {e}", seal_path.display())))?;
    let fmd = file
        .metadata()
        .map_err(|e| MergeError::Io(format!("cannot fstat seal `{}`: {e}", seal_path.display())))?;
    if !fmd.is_file() {
        return Err(MergeError::SealPolicy(format!(
            "seal `{}` must be a regular file",
            seal_path.display()
        )));
    }
    if fmd.len() > MAX_SEAL_JSON_BYTES {
        return Err(MergeError::SealPolicy(format!(
            "seal `{}` exceeds {MAX_SEAL_JSON_BYTES} bytes",
            seal_path.display()
        )));
    }
    let cap = usize::try_from(fmd.len().min(MAX_SEAL_JSON_BYTES)).unwrap_or(0);
    let mut bytes = Vec::with_capacity(cap);
    file.take(MAX_SEAL_JSON_BYTES + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| MergeError::Io(format!("cannot read seal `{}`: {e}", seal_path.display())))?;
    if bytes.len() as u64 > MAX_SEAL_JSON_BYTES {
        return Err(MergeError::SealPolicy(format!(
            "seal `{}` exceeded {MAX_SEAL_JSON_BYTES} bytes during read",
            seal_path.display()
        )));
    }
    let seal_sha256 = encode_hex(&Sha256::digest(&bytes));
    if let Some(expected) = expect_seal_sha256 {
        if !is_valid_sha256_hex(expected) {
            return Err(MergeError::Usage(format!(
                "invalid --expect-seal-sha256 digest `{expected}` (expected 64 lowercase hex chars)"
            )));
        }
        if seal_sha256 != expected {
            return Err(MergeError::IntegrityMismatch(format!(
                "seal sha256 mismatch: got {seal_sha256}, expected {expected} -> fallback to Tier-3 overlay"
            )));
        }
    }

    let seal: PrefixSealV2 = serde_json::from_slice(&bytes).map_err(|e| {
        MergeError::SealPolicy(format!("malformed prefix-seal JSON `{}`: {e}", seal_path.display()))
    })?;
    validate_seal_policy(&seal)?;
    let seal_dir = seal_path.parent().unwrap_or_else(|| Path::new(".")).to_path_buf();
    Ok(ValidatedSeal { seal, seal_sha256, seal_dir })
}

/// Validate structural and policy invariants on a parsed [`PrefixSealV2`].
pub fn validate_seal_policy(seal: &PrefixSealV2) -> Result<(), MergeError> {
    if seal.schema_version != 2 {
        return Err(MergeError::SealPolicy(format!(
            "unsupported prefix-seal schema_version {} (expected 2)",
            seal.schema_version
        )));
    }
    let cache = &seal.prefix_ndjson_cache;
    if cache.trusted {
        return Err(MergeError::SealPolicy(
            "prefix_ndjson_cache.trusted must be false (cache is strictly out-of-TCB)".into(),
        ));
    }
    if cache.export_format_version != SUPPORTED_EXPORT_FORMAT_VERSION {
        return Err(MergeError::SealPolicy(format!(
            "unsupported prefix export_format_version `{}` (expected `{SUPPORTED_EXPORT_FORMAT_VERSION}`)",
            cache.export_format_version
        )));
    }
    if cache.chunk_max_raw_bytes == 0 || cache.chunk_max_raw_bytes > MAX_CHUNK_RAW_BYTES {
        return Err(MergeError::SealPolicy(format!(
            "seal chunk_max_raw_bytes ({}) exceeds 128 MiB ({MAX_CHUNK_RAW_BYTES}) or is zero",
            cache.chunk_max_raw_bytes
        )));
    }
    if cache.chunks.is_empty() {
        return Err(MergeError::SealPolicy("seal prefix_ndjson_cache.chunks is empty".into()));
    }
    if !is_valid_sha256_hex(&cache.zstd_sha256) {
        return Err(MergeError::SealPolicy(
            "invalid top-level prefix_ndjson_cache.zstd_sha256".into(),
        ));
    }
    if !is_valid_sha256_hex(&cache.raw_sha256) {
        return Err(MergeError::SealPolicy(
            "invalid top-level prefix_ndjson_cache.raw_sha256".into(),
        ));
    }

    let mut sum_zstd = 0u64;
    let mut sum_raw = 0u64;
    let mut seen_files = std::collections::BTreeSet::new();
    for (idx, chunk) in cache.chunks.iter().enumerate() {
        validate_single_filename(&chunk.file, &format!("chunks[{idx}]"))?;
        if !chunk.file.ends_with(".ndjson.zst") && !chunk.file.ends_with(".ndjson") {
            return Err(MergeError::SealPolicy(format!(
                "chunks[{idx}] filename `{}` must end with `.ndjson.zst` or `.ndjson`",
                chunk.file
            )));
        }
        if !seen_files.insert(chunk.file.as_str()) {
            return Err(MergeError::SealPolicy(format!(
                "duplicate chunk filename `{}` in prefix_ndjson_cache.chunks",
                chunk.file
            )));
        }
        if !is_valid_sha256_hex(&chunk.zstd_sha256) || !is_valid_sha256_hex(&chunk.raw_sha256) {
            return Err(MergeError::SealPolicy(format!(
                "chunks[{idx}] (`{}`) has invalid sha256 hex digest",
                chunk.file
            )));
        }
        if chunk.zstd_bytes == 0 {
            return Err(MergeError::SealPolicy(format!(
                "chunks[{idx}] (`{}`) declares zstd_bytes == 0",
                chunk.file
            )));
        }
        if chunk.raw_bytes == 0 {
            return Err(MergeError::SealPolicy(format!(
                "chunks[{idx}] (`{}`) declares raw_bytes == 0",
                chunk.file
            )));
        }
        if chunk.raw_bytes > cache.chunk_max_raw_bytes {
            return Err(MergeError::SealPolicy(format!(
                "chunks[{idx}] (`{}`) raw_bytes ({}) exceeds chunk_max_raw_bytes ({})",
                chunk.file, chunk.raw_bytes, cache.chunk_max_raw_bytes
            )));
        }
        if chunk.file.ends_with(".ndjson")
            && (chunk.zstd_bytes != chunk.raw_bytes || chunk.zstd_sha256 != chunk.raw_sha256)
        {
            return Err(MergeError::SealPolicy(format!(
                "uncompressed chunks[{idx}] (`{}`) must have zstd_bytes == raw_bytes and zstd_sha256 == raw_sha256",
                chunk.file
            )));
        }
        sum_zstd = sum_zstd
            .checked_add(chunk.zstd_bytes)
            .ok_or_else(|| MergeError::SealPolicy("chunk zstd_bytes sum overflow".into()))?;
        sum_raw = sum_raw
            .checked_add(chunk.raw_bytes)
            .ok_or_else(|| MergeError::SealPolicy("chunk raw_bytes sum overflow".into()))?;
    }
    if sum_zstd != cache.zstd_bytes {
        return Err(MergeError::SealPolicy(format!(
            "seal zstd_bytes ({}) does not match sum of chunks ({sum_zstd})",
            cache.zstd_bytes
        )));
    }
    if sum_raw != cache.raw_bytes {
        return Err(MergeError::SealPolicy(format!(
            "seal raw_bytes ({}) does not match sum of chunks ({sum_raw})",
            cache.raw_bytes
        )));
    }
    if let Some(ref inv) = seal.sysroot_inventory {
        validate_single_filename(&inv.file, "sysroot_inventory")?;
        if !is_valid_sha256_hex(&inv.sha256) {
            return Err(MergeError::SealPolicy(
                "invalid sysroot_inventory.sha256 in prefix-seal".into(),
            ));
        }
    }
    Ok(())
}

/// Configuration for deterministic balanced chunk packing (`pack-chunks`).
#[derive(Debug, Clone)]
pub struct PackChunksConfig {
    pub input: PathBuf,
    pub out_dir: PathBuf,
    pub max_chunk_raw_bytes: u64,
    pub zstd_level: i32,
    pub uncompressed: bool,
    pub toolchain: String,
    pub lean_version: String,
    pub prefix_module_count: Option<u64>,
    pub root_count: Option<u64>,
}

/// Summary report emitted by [`pack_ndjson_chunks`].
#[derive(Debug, Clone, Serialize)]
pub struct PackChunksReport {
    pub seal_path: PathBuf,
    pub seal_sha256: String,
    pub n_chunks: usize,
    pub raw_bytes: u64,
    pub zstd_bytes: u64,
    pub decl_count: u64,
    pub max_chunk_raw_bytes: u64,
    pub max_line_bytes: usize,
}

fn trim_json_ws_start(mut bytes: &[u8]) -> &[u8] {
    while let Some((&b, rest)) = bytes.split_first() {
        if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
            bytes = rest;
        } else {
            break;
        }
    }
    bytes
}

/// Return `true` if a raw NDJSON line begins with a Lean declaration record
/// tag (`{ "axiom" : ... }`, `def`, `thm`, `opaque`, `quot`, or `inductive`),
/// allowing optional JSON ASCII whitespace and requiring an exact `:`
/// delimiter.
pub fn is_decl_line(line: &[u8]) -> bool {
    const TAGS: [&[u8]; 6] = [b"axiom", b"def", b"thm", b"opaque", b"quot", b"inductive"];
    let Some(rest) = trim_json_ws_start(line).strip_prefix(b"{") else {
        return false;
    };
    let Some(rest) = trim_json_ws_start(rest).strip_prefix(b"\"") else {
        return false;
    };
    for tag in TAGS {
        if let Some(after_tag) = rest.strip_prefix(tag)
            && let Some(after_quote) = after_tag.strip_prefix(b"\"")
        {
            return trim_json_ws_start(after_quote).starts_with(b":");
        }
    }
    false
}

fn open_input_reader(path: &Path) -> Result<Box<dyn Read>, MergeError> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| MergeError::Io(format!("cannot stat `{}`: {e}", path.display())))?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(MergeError::SealPolicy(format!(
            "input `{}` must be a regular file",
            path.display()
        )));
    }
    let file = File::open(path)
        .map_err(|e| MergeError::Io(format!("cannot open `{}`: {e}", path.display())))?;
    if path.extension().and_then(|s| s.to_str()) == Some("zst") {
        let dec = zstd::stream::read::Decoder::new(file).map_err(|e| {
            MergeError::Io(format!("failed to create zstd decoder for `{}`: {e}", path.display()))
        })?;
        Ok(Box::new(dec))
    } else {
        Ok(Box::new(file))
    }
}

/// Stream an NDJSON (`.ndjson` or `.ndjson.zst`) export into balanced `<=
/// max_chunk_raw_bytes` chunks and emit a validated `prefix-seal.json` v2
/// manifest.
pub fn pack_ndjson_chunks(cfg: &PackChunksConfig) -> Result<PackChunksReport, MergeError> {
    if cfg.max_chunk_raw_bytes == 0 || cfg.max_chunk_raw_bytes > MAX_CHUNK_RAW_BYTES {
        return Err(MergeError::SealPolicy(format!(
            "max_chunk_raw_bytes ({}) must be in 1..={MAX_CHUNK_RAW_BYTES}",
            cfg.max_chunk_raw_bytes
        )));
    }
    fs::create_dir_all(&cfg.out_dir).map_err(|e| {
        MergeError::Io(format!("cannot create out_dir `{}`: {e}", cfg.out_dir.display()))
    })?;

    // Pass 1: streaming raw byte count so we can compute exact balanced chunk
    // targets.
    let mut total_raw = 0u64;
    {
        let mut r = open_input_reader(&cfg.input)?;
        let mut buf = vec![0u8; 256 * 1024];
        loop {
            let n = r.read(&mut buf).map_err(|e| {
                MergeError::Io(format!("error sizing `{}`: {e}", cfg.input.display()))
            })?;
            if n == 0 {
                break;
            }
            total_raw = total_raw.saturating_add(n as u64);
        }
    }
    if total_raw == 0 {
        return Err(MergeError::MalformedNdjson("input NDJSON stream is empty".into()));
    }

    // Reserve slack when computing balanced cut points so no single line pushes
    // a chunk over `max_chunk_raw_bytes`.
    let mut n_chunks = total_raw.div_ceil(cfg.max_chunk_raw_bytes);
    let target_per_chunk = total_raw.div_ceil(n_chunks);
    if target_per_chunk == cfg.max_chunk_raw_bytes && n_chunks > 1 {
        n_chunks += 1;
    }

    let mut reader = BufReader::with_capacity(256 * 1024, open_input_reader(&cfg.input)?);
    let mut full_raw_hasher = Sha256::new();
    let mut chunks = Vec::new();
    let mut decl_count = 0u64;
    let mut max_line_bytes = 0usize;
    let mut cumulative_raw = 0u64;
    let mut chunk_idx = 0usize;

    enum ChunkSink {
        Zstd(zstd::stream::write::Encoder<'static, BufWriter<File>>),
        Raw(BufWriter<File>),
    }

    impl ChunkSink {
        fn open(path: &Path, uncompressed: bool, level: i32) -> Result<Self, MergeError> {
            let file = File::create(path)
                .map_err(|e| MergeError::Io(format!("cannot create `{}`: {e}", path.display())))?;
            let bw = BufWriter::with_capacity(256 * 1024, file);
            if uncompressed {
                Ok(Self::Raw(bw))
            } else {
                let enc = zstd::stream::write::Encoder::new(bw, level).map_err(|e| {
                    MergeError::Io(format!(
                        "zstd encoder init failed for `{}`: {e}",
                        path.display()
                    ))
                })?;
                Ok(Self::Zstd(enc))
            }
        }

        fn write_all(&mut self, data: &[u8]) -> io::Result<()> {
            match self {
                Self::Zstd(enc) => enc.write_all(data),
                Self::Raw(bw) => bw.write_all(data),
            }
        }

        fn finish(self) -> Result<(), MergeError> {
            match self {
                Self::Zstd(enc) => {
                    let mut bw = enc
                        .finish()
                        .map_err(|e| MergeError::Io(format!("zstd finish failed: {e}")))?;
                    bw.flush().map_err(|e| MergeError::Io(format!("flush failed: {e}")))
                }
                Self::Raw(mut bw) => {
                    bw.flush().map_err(|e| MergeError::Io(format!("flush failed: {e}")))
                }
            }
        }
    }

    let ext = if cfg.uncompressed { "ndjson" } else { "ndjson.zst" };
    let make_chunk_name = |idx: usize| format!("prefix_segment.part{idx:02}.{ext}");

    let mut cur_name = make_chunk_name(chunk_idx);
    let mut cur_path = cfg.out_dir.join(&cur_name);
    let mut cur_sink = ChunkSink::open(&cur_path, cfg.uncompressed, cfg.zstd_level)?;
    let mut cur_raw_hasher = Sha256::new();
    let mut cur_raw_bytes = 0u64;

    let mut line = Vec::with_capacity(16 * 1024);
    loop {
        line.clear();
        let n = reader
            .read_until(b'\n', &mut line)
            .map_err(|e| MergeError::Io(format!("read error on `{}`: {e}", cfg.input.display())))?;
        if n == 0 {
            break;
        }
        let line_len = n as u64;
        if line_len > cfg.max_chunk_raw_bytes {
            return Err(MergeError::SealPolicy(format!(
                "single NDJSON line ({line_len} B) exceeds max_chunk_raw_bytes ({})",
                cfg.max_chunk_raw_bytes
            )));
        }
        max_line_bytes = max_line_bytes.max(n);
        if is_decl_line(&line) {
            decl_count += 1;
        }

        // Roll over BEFORE writing if adding this line would exceed the hard
        // cap.
        if cur_raw_bytes > 0 && cur_raw_bytes + line_len > cfg.max_chunk_raw_bytes {
            cur_sink.finish()?;
            let (zstd_sha256, zstd_bytes) = sha256_regular_file(&cur_path)?;
            chunks.push(PrefixChunkEntry {
                file: cur_name,
                zstd_sha256,
                raw_sha256: encode_hex(&cur_raw_hasher.finalize()),
                zstd_bytes,
                raw_bytes: cur_raw_bytes,
            });
            chunk_idx += 1;
            cur_name = make_chunk_name(chunk_idx);
            cur_path = cfg.out_dir.join(&cur_name);
            cur_sink = ChunkSink::open(&cur_path, cfg.uncompressed, cfg.zstd_level)?;
            cur_raw_hasher = Sha256::new();
            cur_raw_bytes = 0;
        }

        cur_sink
            .write_all(&line)
            .map_err(|e| MergeError::Io(format!("write error on `{}`: {e}", cur_path.display())))?;
        cur_raw_hasher.update(&line);
        full_raw_hasher.update(&line);
        cur_raw_bytes += line_len;
        cumulative_raw += line_len;

        // Balanced cut point at line boundary when we haven't reached the final
        // planned chunk.
        let planned_cut = (chunk_idx as u64 + 1).saturating_mul(total_raw).div_ceil(n_chunks);
        if (chunk_idx as u64) + 1 < n_chunks
            && cumulative_raw >= planned_cut
            && cumulative_raw < total_raw
        {
            cur_sink.finish()?;
            let (zstd_sha256, zstd_bytes) = sha256_regular_file(&cur_path)?;
            chunks.push(PrefixChunkEntry {
                file: cur_name,
                zstd_sha256,
                raw_sha256: encode_hex(&cur_raw_hasher.finalize()),
                zstd_bytes,
                raw_bytes: cur_raw_bytes,
            });
            chunk_idx += 1;
            cur_name = make_chunk_name(chunk_idx);
            cur_path = cfg.out_dir.join(&cur_name);
            cur_sink = ChunkSink::open(&cur_path, cfg.uncompressed, cfg.zstd_level)?;
            cur_raw_hasher = Sha256::new();
            cur_raw_bytes = 0;
        }
    }

    if cur_raw_bytes > 0 {
        cur_sink.finish()?;
        let (zstd_sha256, zstd_bytes) = sha256_regular_file(&cur_path)?;
        chunks.push(PrefixChunkEntry {
            file: cur_name,
            zstd_sha256,
            raw_sha256: encode_hex(&cur_raw_hasher.finalize()),
            zstd_bytes,
            raw_bytes: cur_raw_bytes,
        });
    }

    // Compute ordered concatenated archive digest across chunks.
    let mut archive_hasher = Sha256::new();
    let mut total_zstd_bytes = 0u64;
    let mut max_actual_raw = 0u64;
    let mut buf = vec![0u8; 256 * 1024];
    for c in &chunks {
        let p = cfg.out_dir.join(&c.file);
        let mut f = File::open(&p)
            .map_err(|e| MergeError::Io(format!("cannot reopen chunk `{}`: {e}", p.display())))?;
        loop {
            let n = f
                .read(&mut buf)
                .map_err(|e| MergeError::Io(format!("read error on `{}`: {e}", p.display())))?;
            if n == 0 {
                break;
            }
            archive_hasher.update(&buf[..n]);
        }
        total_zstd_bytes += c.zstd_bytes;
        max_actual_raw = max_actual_raw.max(c.raw_bytes);
    }

    let seal = PrefixSealV2 {
        schema_version: 2,
        toolchain: Some(cfg.toolchain.clone()),
        lean_version: Some(cfg.lean_version.clone()),
        prefix_ndjson_cache: PrefixNdjsonCache {
            file: Some(format!("prefix_segment.{ext}")),
            chunk_max_raw_bytes: cfg.max_chunk_raw_bytes,
            chunks,
            export_format_version: SUPPORTED_EXPORT_FORMAT_VERSION.to_owned(),
            root_policy: Some("public_non_partial_non_unsafe".to_owned()),
            zstd_sha256: encode_hex(&archive_hasher.finalize()),
            raw_sha256: encode_hex(&full_raw_hasher.finalize()),
            zstd_bytes: total_zstd_bytes,
            raw_bytes: cumulative_raw,
            prefix_module_count: cfg.prefix_module_count,
            root_count: cfg.root_count,
            decl_count,
            decl_count_semantics: Some("ndjson_decl_records".to_owned()),
            trusted: false,
        },
        sysroot_inventory: None,
    };
    validate_seal_policy(&seal)?;

    let seal_path = cfg.out_dir.join("prefix-seal.json");
    let seal_json = serde_json::to_string_pretty(&seal)
        .map_err(|e| MergeError::Io(format!("failed to serialize prefix-seal.json: {e}")))?;
    fs::write(&seal_path, format!("{seal_json}\n"))
        .map_err(|e| MergeError::Io(format!("failed to write `{}`: {e}", seal_path.display())))?;
    let (seal_sha256, _) = sha256_regular_file(&seal_path)?;

    Ok(PackChunksReport {
        seal_path,
        seal_sha256,
        n_chunks: seal.prefix_ndjson_cache.chunks.len(),
        raw_bytes: cumulative_raw,
        zstd_bytes: total_zstd_bytes,
        decl_count,
        max_chunk_raw_bytes: max_actual_raw,
        max_line_bytes,
    })
}
