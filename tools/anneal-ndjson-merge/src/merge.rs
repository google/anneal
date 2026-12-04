// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Reachable-slice NDJSON merger with stdlib-module-membership clean-sysroot
//! supplement, overlapped emission, and Lean `Expr` `BEq` hash-consing.

use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fs::{self, File, OpenOptions},
    io::{self, BufWriter, Read, Write},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::Instant,
};

use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::{
    artifacts::is_valid_lean_module_name,
    error::MergeError,
    ndjson::{
        CanonName, CompactDecl, CompactExpr, CompactLevel, CompactName, ExportMeta, InductCtorDecl,
        InductRecDecl, InductTypeDecl, MAX_SINGLE_CACHE_RAW_BYTES, NdjsonSource, ReducibilityHints,
        StreamRole, StrictStringMap, load_sealed_cache, load_single_stream_with_role,
        parse_ndjson_bytes,
    },
    seal::{encode_hex, is_valid_sha256_hex, load_and_validate_seal},
};

/// Maximum per-unit NDJSON byte threshold (256 MiB, matching the comparator
/// limit).
pub const MAX_UNIT_NDJSON_BYTES: u64 = 256 * 1024 * 1024;

/// Maximum accepted `sysroot_inventory.json` file size (64 MiB).
const MAX_SYSROOT_INVENTORY_BYTES: u64 = 64 * 1024 * 1024;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Prefix cache input mode: either a validated `prefix-seal.json` v2 manifest
/// (normative chunked mode) or a standalone `.ndjson`/`.ndjson.zst` file.
#[derive(Debug, Clone)]
pub enum PrefixInput {
    Seal { seal_path: PathBuf, expect_seal_sha256: Option<String> },
    SingleFile { cache_path: PathBuf, expect_zstd_sha256: Option<String> },
}

/// Optional clean-sysroot supplement configuration.
#[derive(Debug, Clone)]
pub struct SysrootSupplementConfig {
    pub inventory_path: PathBuf,
    pub expect_inventory_sha256: Option<String>,
    pub leanexport_bin: PathBuf,
    pub stdlib_dir: PathBuf,
}

/// Complete configuration for [`merge_ndjson`].
#[derive(Debug, Clone)]
pub struct MergeConfig {
    pub prefix: PrefixInput,
    pub suffix_path: PathBuf,
    pub out_path: PathBuf,
    pub supplement: Option<SysrootSupplementConfig>,
    pub no_supp: bool,
    pub threads: usize,
    /// Test-only negative-control hook: omit named reached prefix declarations.
    pub drop_decls: Vec<String>,
}

/// Clean-sysroot supplement execution telemetry.
#[derive(Debug, Clone, Serialize)]
pub struct SysrootSupplementStats {
    pub invoked: bool,
    pub requested_names: Vec<String>,
    pub requested_modules: Vec<String>,
    pub supp_decls: usize,
    pub supp_selected: usize,
    pub supp_emitted: usize,
    pub batch2_cache_emitted: usize,
    pub leanexport_wall_s: f64,
}

/// Phase timing telemetry (seconds).
#[derive(Debug, Clone, Serialize)]
pub struct MergeTimingStats {
    pub load_cache_s: f64,
    pub load_suffix_s: f64,
    pub select_s: f64,
    pub emit_s: f64,
    pub total_s: f64,
}

/// Machine-readable statistics returned on a successful merge.
#[derive(Debug, Clone, Serialize)]
pub struct MergeStats {
    pub cache_raw_sha256: Option<String>,
    pub seal_sha256: Option<String>,
    pub threads: usize,
    pub cache_decls: usize,
    pub cache_exprs: usize,
    pub cache_max_line_bytes: usize,
    pub suffix_decls: usize,
    pub external_refs: usize,
    pub selected_prefix_decls: usize,
    pub missing_from_cache: Vec<String>,
    pub non_sysroot_missing: Vec<String>,
    pub suffix_overlap_with_selected_cache: Vec<String>,
    pub suffix_emitted: usize,
    pub suffix_dedup_identical: usize,
    pub dropped: Vec<String>,
    pub sysroot_supplement: SysrootSupplementStats,
    pub out_decls: usize,
    pub out_lines: usize,
    pub out_names: usize,
    pub out_levels: usize,
    pub out_exprs: usize,
    pub expr_dedup_hits: usize,
    pub out_bytes: u64,
    pub under_256mib: bool,
    pub timing: MergeTimingStats,
}

// ---------------------------------------------------------------------------
// RAII temp-file guard (guarantees zero partial output on any failure path)
// ---------------------------------------------------------------------------

struct TempOutputGuard {
    path: PathBuf,
    committed: bool,
}

impl TempOutputGuard {
    fn new(final_out: &Path) -> Result<(Self, File), MergeError> {
        let parent = final_out
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        fs::create_dir_all(parent).map_err(|e| {
            MergeError::Io(format!("cannot create output directory `{}`: {e}", parent.display()))
        })?;
        let file_name = final_out.file_name().and_then(|s| s.to_str()).unwrap_or("merged.ndjson");
        let pid = std::process::id();
        for _ in 0..1024 {
            let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
            let tmp_path = parent.join(format!(".{file_name}.tmp.{pid}.{seq}"));
            match OpenOptions::new().write(true).create_new(true).open(&tmp_path) {
                Ok(file) => return Ok((Self { path: tmp_path, committed: false }, file)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(MergeError::Io(format!(
                        "cannot create temp output `{}`: {e}",
                        tmp_path.display()
                    )));
                }
            }
        }
        Err(MergeError::Io(format!(
            "exhausted unique temp output attempts in `{}`",
            parent.display()
        )))
    }

    fn commit(mut self, final_out: &Path) -> Result<u64, MergeError> {
        fs::rename(&self.path, final_out).map_err(|e| {
            MergeError::Io(format!(
                "cannot rename `{}` to `{}`: {e}",
                self.path.display(),
                final_out.display()
            ))
        })?;
        self.committed = true;
        let meta = fs::metadata(final_out)
            .map_err(|e| MergeError::Io(format!("cannot stat `{}`: {e}", final_out.display())))?;
        Ok(meta.len())
    }
}

impl Drop for TempOutputGuard {
    fn drop(&mut self) {
        if !self.committed {
            let _ = fs::remove_file(&self.path);
        }
    }
}

// ---------------------------------------------------------------------------
// Output writer & Lean Expr BEq hash-consing emitter
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum OutNameKey {
    Str(u32, Box<str>),
    Num(u32, u64),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum OutLevelKey {
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

/// Hash-consing key matching Lean 4's kernel `Expr.eqv` / `BEq Expr`:
/// binder names and `binderInfo` are ignored for `lam`/`forallE`, `nondep`
/// is ignored for `letE`, and `mdata` wrappers collapse transparently to their
/// inner expression.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum OutExprKey {
    BVar(u64),
    Sort(u32),
    Const(u32, Vec<u32>),
    App(u32, u32),
    Lam(u32, u32),
    ForallE(u32, u32),
    LetE(u32, u32, u32),
    Proj(u32, u64, u32),
    NatVal(Box<str>),
    StrVal(Box<str>),
}

struct NdjsonWriter {
    out: BufWriter<File>,
    names: HashMap<OutNameKey, u32>,
    levels: HashMap<OutLevelKey, u32>,
    exprs: HashMap<OutExprKey, u32>,
    next_name: u32,
    next_level: u32,
    next_expr: u32,
    n_lines: usize,
    n_decls: usize,
    expr_dedup_hits: usize,
    line_buf: Vec<u8>,
}

impl NdjsonWriter {
    fn new(file: File) -> Self {
        Self {
            out: BufWriter::with_capacity(512 * 1024, file),
            names: HashMap::with_capacity(16_384),
            levels: HashMap::with_capacity(512),
            exprs: HashMap::with_capacity(65_536),
            next_name: 1,  // 0 = anonymous
            next_level: 1, // 0 = zero
            next_expr: 0,
            n_lines: 0,
            n_decls: 0,
            expr_dedup_hits: 0,
            line_buf: Vec::with_capacity(4096),
        }
    }

    fn write_raw_line(&mut self, bytes: &[u8]) -> Result<(), MergeError> {
        self.out
            .write_all(bytes)
            .and_then(|()| self.out.write_all(b"\n"))
            .map_err(|e| MergeError::Io(format!("write failed: {e}")))?;
        self.n_lines += 1;
        Ok(())
    }

    fn write_meta(&mut self, meta: &ExportMeta) -> Result<(), MergeError> {
        let mut buf = Vec::with_capacity(256);
        buf.extend_from_slice(b"{\"meta\":{\"exporter\":{\"name\":");
        push_json_str(&mut buf, &meta.exporter_name);
        buf.extend_from_slice(b",\"version\":");
        push_json_str(&mut buf, &meta.exporter_version);
        buf.extend_from_slice(b"},\"format\":{\"version\":");
        push_json_str(&mut buf, &meta.format_version);
        buf.extend_from_slice(b"},\"lean\":{\"githash\":");
        push_json_str(&mut buf, &meta.lean_githash);
        buf.extend_from_slice(b",\"version\":");
        push_json_str(&mut buf, &meta.lean_version);
        buf.extend_from_slice(b"}}}");
        self.write_raw_line(&buf)
    }

    fn intern_name_str(&mut self, pre: u32, s: &str) -> Result<u32, MergeError> {
        let key = OutNameKey::Str(pre, s.into());
        if let Some(&id) = self.names.get(&key) {
            return Ok(id);
        }
        let id = self.next_name;
        self.next_name = self
            .next_name
            .checked_add(1)
            .ok_or_else(|| MergeError::Io("out name overflow".into()))?;
        self.names.insert(key, id);
        self.line_buf.clear();
        let _ = write!(&mut self.line_buf, "{{\"in\":{id},\"str\":{{\"pre\":{pre},\"str\":");
        push_json_str(&mut self.line_buf, s);
        self.line_buf.extend_from_slice(b"}}");
        let line = std::mem::take(&mut self.line_buf);
        let res = self.write_raw_line(&line);
        self.line_buf = line;
        res?;
        Ok(id)
    }

    fn intern_name_num(&mut self, pre: u32, i: u64) -> Result<u32, MergeError> {
        let key = OutNameKey::Num(pre, i);
        if let Some(&id) = self.names.get(&key) {
            return Ok(id);
        }
        let id = self.next_name;
        self.next_name = self
            .next_name
            .checked_add(1)
            .ok_or_else(|| MergeError::Io("out name overflow".into()))?;
        self.names.insert(key, id);
        self.line_buf.clear();
        let _ = write!(&mut self.line_buf, "{{\"in\":{id},\"num\":{{\"i\":{i},\"pre\":{pre}}}}}");
        let line = std::mem::take(&mut self.line_buf);
        let res = self.write_raw_line(&line);
        self.line_buf = line;
        res?;
        Ok(id)
    }

    fn intern_level(&mut self, key: OutLevelKey) -> Result<u32, MergeError> {
        if let Some(&id) = self.levels.get(&key) {
            return Ok(id);
        }
        let id = self.next_level;
        self.next_level = self
            .next_level
            .checked_add(1)
            .ok_or_else(|| MergeError::Io("out level overflow".into()))?;
        self.levels.insert(key, id);
        self.line_buf.clear();
        match key {
            OutLevelKey::Succ(a) => {
                let _ = write!(&mut self.line_buf, "{{\"il\":{id},\"succ\":{a}}}");
            }
            OutLevelKey::Max(a, b) => {
                let _ = write!(&mut self.line_buf, "{{\"il\":{id},\"max\":[{a},{b}]}}");
            }
            OutLevelKey::IMax(a, b) => {
                let _ = write!(&mut self.line_buf, "{{\"il\":{id},\"imax\":[{a},{b}]}}");
            }
            OutLevelKey::Param(p) => {
                let _ = write!(&mut self.line_buf, "{{\"il\":{id},\"param\":{p}}}");
            }
        }
        let line = std::mem::take(&mut self.line_buf);
        let res = self.write_raw_line(&line);
        self.line_buf = line;
        res?;
        Ok(id)
    }

    fn flush(mut self) -> Result<(), MergeError> {
        self.out.flush().map_err(|e| MergeError::Io(format!("flush failed: {e}")))
    }
}

fn push_json_str(buf: &mut Vec<u8>, s: &str) {
    // `serde_json::to_writer` on `&str` is infallible into a `Vec<u8>` and
    // guarantees exact RFC 8259 JSON escaping.
    serde_json::to_writer(buf, s).expect("writing JSON string to Vec cannot fail");
}

fn push_u32_array(buf: &mut Vec<u8>, items: &[u32]) {
    buf.push(b'[');
    for (i, &v) in items.iter().enumerate() {
        if i > 0 {
            buf.push(b',');
        }
        let _ = write!(buf, "{v}");
    }
    buf.push(b']');
}

/// Stateful per-source remapper translating one [`NdjsonSource`]'s
/// `in`/`il`/`ie` tables into the shared [`NdjsonWriter`].
struct Remapper<'a> {
    src: &'a NdjsonSource,
    nmap: Vec<u32>,
    lmap: Vec<u32>,
    emap: Vec<u32>,
}

const UNMAPPED: u32 = u32::MAX;

impl<'a> Remapper<'a> {
    fn new(src: &'a NdjsonSource) -> Self {
        let mut nmap = vec![UNMAPPED; src.names.len()];
        nmap[0] = 0;
        let mut lmap = vec![UNMAPPED; src.levels.len()];
        lmap[0] = 0;
        let emap = vec![UNMAPPED; src.exprs.len()];
        Self { src, nmap, lmap, emap }
    }

    fn remap_name(&mut self, id: u32, w: &mut NdjsonWriter) -> Result<u32, MergeError> {
        let cached = self.nmap[id as usize];
        if cached != UNMAPPED {
            return Ok(cached);
        }
        let mut chain = Vec::new();
        let mut cur = id;
        while self.nmap[cur as usize] == UNMAPPED {
            chain.push(cur);
            cur = match &self.src.names[cur as usize] {
                CompactName::Anonymous => 0,
                CompactName::Str(p, _) | CompactName::Num(p, _) => *p,
            };
        }
        for j in chain.into_iter().rev() {
            let mapped = match &self.src.names[j as usize] {
                CompactName::Anonymous => 0,
                CompactName::Str(p, s) => {
                    let pre = self.nmap[*p as usize];
                    w.intern_name_str(pre, s)?
                }
                CompactName::Num(p, n) => {
                    let pre = self.nmap[*p as usize];
                    w.intern_name_num(pre, *n)?
                }
            };
            self.nmap[j as usize] = mapped;
        }
        Ok(self.nmap[id as usize])
    }

    fn remap_level(&mut self, id: u32, w: &mut NdjsonWriter) -> Result<u32, MergeError> {
        let cached = self.lmap[id as usize];
        if cached != UNMAPPED {
            return Ok(cached);
        }
        let mut stack = vec![id];
        while let Some(&j) = stack.last() {
            if self.lmap[j as usize] != UNMAPPED {
                stack.pop();
                continue;
            }
            match self.src.levels[j as usize] {
                CompactLevel::Zero => {
                    stack.pop();
                    self.lmap[j as usize] = 0;
                }
                CompactLevel::Succ(a) => {
                    if self.lmap[a as usize] == UNMAPPED {
                        stack.push(a);
                        continue;
                    }
                    stack.pop();
                    let ma = self.lmap[a as usize];
                    self.lmap[j as usize] = w.intern_level(OutLevelKey::Succ(ma))?;
                }
                CompactLevel::Max(a, b) => {
                    let mut pushed = false;
                    if self.lmap[b as usize] == UNMAPPED {
                        stack.push(b);
                        pushed = true;
                    }
                    if self.lmap[a as usize] == UNMAPPED {
                        stack.push(a);
                        pushed = true;
                    }
                    if pushed {
                        continue;
                    }
                    stack.pop();
                    let ma = self.lmap[a as usize];
                    let mb = self.lmap[b as usize];
                    self.lmap[j as usize] = w.intern_level(OutLevelKey::Max(ma, mb))?;
                }
                CompactLevel::IMax(a, b) => {
                    let mut pushed = false;
                    if self.lmap[b as usize] == UNMAPPED {
                        stack.push(b);
                        pushed = true;
                    }
                    if self.lmap[a as usize] == UNMAPPED {
                        stack.push(a);
                        pushed = true;
                    }
                    if pushed {
                        continue;
                    }
                    stack.pop();
                    let ma = self.lmap[a as usize];
                    let mb = self.lmap[b as usize];
                    self.lmap[j as usize] = w.intern_level(OutLevelKey::IMax(ma, mb))?;
                }
                CompactLevel::Param(nid) => {
                    stack.pop();
                    let mn = self.remap_name(nid, w)?;
                    self.lmap[j as usize] = w.intern_level(OutLevelKey::Param(mn))?;
                }
            }
        }
        Ok(self.lmap[id as usize])
    }

    fn remap_expr(&mut self, id: u32, w: &mut NdjsonWriter) -> Result<u32, MergeError> {
        let cached = self.emap[id as usize];
        if cached != UNMAPPED {
            return Ok(cached);
        }
        let mut stack = vec![id];
        while let Some(&j) = stack.last() {
            if self.emap[j as usize] != UNMAPPED {
                stack.pop();
                continue;
            }
            let expr = self.src.exprs[j as usize];
            let mut pushed = false;
            match expr {
                CompactExpr::App { fn_expr, arg } => {
                    if self.emap[arg as usize] == UNMAPPED {
                        stack.push(arg);
                        pushed = true;
                    }
                    if self.emap[fn_expr as usize] == UNMAPPED {
                        stack.push(fn_expr);
                        pushed = true;
                    }
                }
                CompactExpr::Lam { ty, body, .. } | CompactExpr::ForallE { ty, body, .. } => {
                    if self.emap[body as usize] == UNMAPPED {
                        stack.push(body);
                        pushed = true;
                    }
                    if self.emap[ty as usize] == UNMAPPED {
                        stack.push(ty);
                        pushed = true;
                    }
                }
                CompactExpr::LetE { ty, value, body, .. } => {
                    if self.emap[body as usize] == UNMAPPED {
                        stack.push(body);
                        pushed = true;
                    }
                    if self.emap[value as usize] == UNMAPPED {
                        stack.push(value);
                        pushed = true;
                    }
                    if self.emap[ty as usize] == UNMAPPED {
                        stack.push(ty);
                        pushed = true;
                    }
                }
                CompactExpr::Proj { struct_expr, .. } => {
                    if self.emap[struct_expr as usize] == UNMAPPED {
                        stack.push(struct_expr);
                        pushed = true;
                    }
                }
                CompactExpr::MData { expr: inner, .. } => {
                    if self.emap[inner as usize] == UNMAPPED {
                        stack.push(inner);
                        pushed = true;
                    }
                }
                CompactExpr::BVar(_)
                | CompactExpr::Sort(_)
                | CompactExpr::Const { .. }
                | CompactExpr::NatVal(_)
                | CompactExpr::StrVal(_) => {}
            }
            if pushed {
                continue;
            }
            stack.pop();

            let key = match expr {
                CompactExpr::BVar(v) => OutExprKey::BVar(v),
                CompactExpr::Sort(l) => OutExprKey::Sort(self.remap_level(l, w)?),
                CompactExpr::Const { name, us_start, us_len } => {
                    let mn = self.remap_name(name, w)?;
                    let src_us = self.src.const_us(us_start, us_len);
                    let mut us = Vec::with_capacity(src_us.len());
                    for &u in src_us {
                        us.push(self.remap_level(u, w)?);
                    }
                    OutExprKey::Const(mn, us)
                }
                CompactExpr::App { fn_expr, arg } => {
                    OutExprKey::App(self.emap[fn_expr as usize], self.emap[arg as usize])
                }
                CompactExpr::Lam { ty, body, .. } => {
                    OutExprKey::Lam(self.emap[ty as usize], self.emap[body as usize])
                }
                CompactExpr::ForallE { ty, body, .. } => {
                    OutExprKey::ForallE(self.emap[ty as usize], self.emap[body as usize])
                }
                CompactExpr::LetE { ty, value, body, .. } => OutExprKey::LetE(
                    self.emap[ty as usize],
                    self.emap[value as usize],
                    self.emap[body as usize],
                ),
                CompactExpr::Proj { type_name, idx, struct_expr } => OutExprKey::Proj(
                    self.remap_name(type_name, w)?,
                    idx,
                    self.emap[struct_expr as usize],
                ),
                CompactExpr::NatVal(i) => OutExprKey::NatVal(self.src.nat_lits[i as usize].clone()),
                CompactExpr::StrVal(i) => OutExprKey::StrVal(self.src.str_lits[i as usize].clone()),
                CompactExpr::MData { expr: inner } => {
                    // Lean 4 `Expr.eqv` / `BEq Expr` ignores `mdata` wrappers;
                    // collapse transparently to the already-remapped inner expr
                    // so differing `mdata` annotations never split `ie` IDs or
                    // trigger false Conflict errors on overlapping decls.
                    self.emap[j as usize] = self.emap[inner as usize];
                    w.expr_dedup_hits += 1;
                    continue;
                }
            };

            if let Some(&existing) = w.exprs.get(&key) {
                w.expr_dedup_hits += 1;
                self.emap[j as usize] = existing;
                continue;
            }

            // Remap cosmetic binder names strictly on first insertion (matches
            // leanexport).
            let binder_name = match expr {
                CompactExpr::Lam { name, .. }
                | CompactExpr::ForallE { name, .. }
                | CompactExpr::LetE { name, .. } => Some(self.remap_name(name, w)?),
                _ => None,
            };

            let out_id = w.next_expr;
            w.next_expr = w
                .next_expr
                .checked_add(1)
                .ok_or_else(|| MergeError::Io("out expr overflow".into()))?;
            let mut buf = std::mem::take(&mut w.line_buf);
            buf.clear();
            match (&key, expr) {
                (OutExprKey::App(f, a), _) => {
                    let _ =
                        write!(&mut buf, "{{\"app\":{{\"arg\":{a},\"fn\":{f}}},\"ie\":{out_id}}}");
                }
                (OutExprKey::BVar(v), _) => {
                    let _ = write!(&mut buf, "{{\"bvar\":{v},\"ie\":{out_id}}}");
                }
                (OutExprKey::Const(n, us), _) => {
                    let _ = write!(&mut buf, "{{\"const\":{{\"name\":{n},\"us\":");
                    push_u32_array(&mut buf, us);
                    let _ = write!(&mut buf, "}},\"ie\":{out_id}}}");
                }
                (OutExprKey::ForallE(t, bd), CompactExpr::ForallE { binder_info, .. }) => {
                    let bn = binder_name.expect("binder_name populated");
                    let _ = write!(
                        &mut buf,
                        "{{\"forallE\":{{\"binderInfo\":\"{}\",\"body\":{bd},\"name\":{bn},\"type\":{t}}},\"ie\":{out_id}}}",
                        binder_info.as_str()
                    );
                }
                (OutExprKey::Lam(t, bd), CompactExpr::Lam { binder_info, .. }) => {
                    let bn = binder_name.expect("binder_name populated");
                    let _ = write!(
                        &mut buf,
                        "{{\"ie\":{out_id},\"lam\":{{\"binderInfo\":\"{}\",\"body\":{bd},\"name\":{bn},\"type\":{t}}}}}",
                        binder_info.as_str()
                    );
                }
                (OutExprKey::LetE(t, v, bd), _) => {
                    let bn = binder_name.expect("binder_name populated");
                    let _ = write!(
                        &mut buf,
                        "{{\"ie\":{out_id},\"letE\":{{\"body\":{bd},\"name\":{bn},\"nondep\":false,\"type\":{t},\"value\":{v}}}}}"
                    );
                }
                (OutExprKey::NatVal(s), _) => {
                    let _ = write!(&mut buf, "{{\"ie\":{out_id},\"natVal\":");
                    push_json_str(&mut buf, s);
                    buf.push(b'}');
                }
                (OutExprKey::Proj(tn, idx, st), _) => {
                    let _ = write!(
                        &mut buf,
                        "{{\"ie\":{out_id},\"proj\":{{\"idx\":{idx},\"struct\":{st},\"typeName\":{tn}}}}}"
                    );
                }
                (OutExprKey::Sort(l), _) => {
                    let _ = write!(&mut buf, "{{\"ie\":{out_id},\"sort\":{l}}}");
                }
                (OutExprKey::StrVal(s), _) => {
                    let _ = write!(&mut buf, "{{\"ie\":{out_id},\"strVal\":");
                    push_json_str(&mut buf, s);
                    buf.push(b'}');
                }
                _ => unreachable!("key/expr mismatch"),
            }
            w.exprs.insert(key, out_id);
            let res = w.write_raw_line(&buf);
            w.line_buf = buf;
            res?;
            self.emap[j as usize] = out_id;
        }
        Ok(self.emap[id as usize])
    }

    fn remap_uparams(&mut self, ps: &[u32], w: &mut NdjsonWriter) -> Result<Vec<u32>, MergeError> {
        let mut out = Vec::with_capacity(ps.len());
        for &p in ps {
            let mp = self.remap_name(p, w)?;
            // Stock `leanexport`'s `dumpUparams` also emits `{"il": ...,
            // "param": mp}`.
            let _ = w.intern_level(OutLevelKey::Param(mp))?;
            out.push(mp);
        }
        Ok(out)
    }

    fn remap_name_list(
        &mut self,
        ns: &[u32],
        w: &mut NdjsonWriter,
    ) -> Result<Vec<u32>, MergeError> {
        let mut out = Vec::with_capacity(ns.len());
        for &n in ns {
            out.push(self.remap_name(n, w)?);
        }
        Ok(out)
    }

    /// Remap a declaration record into canonical sorted-key JSON bytes (without
    /// writing it yet).
    fn render_decl(
        &mut self,
        decl: &CompactDecl,
        w: &mut NdjsonWriter,
    ) -> Result<Vec<u8>, MergeError> {
        let mut buf = Vec::with_capacity(256);
        match decl {
            CompactDecl::Axiom { name, level_params, ty, is_unsafe } => {
                let n = self.remap_name(*name, w)?;
                let lp = self.remap_uparams(level_params, w)?;
                let t = self.remap_expr(*ty, w)?;
                let _ = write!(&mut buf, "{{\"axiom\":{{\"isUnsafe\":{is_unsafe},\"levelParams\":");
                push_u32_array(&mut buf, &lp);
                let _ = write!(&mut buf, ",\"name\":{n},\"type\":{t}}}}}");
            }
            CompactDecl::Def { name, level_params, ty, value, hints, safety, all } => {
                let n = self.remap_name(*name, w)?;
                let lp = self.remap_uparams(level_params, w)?;
                let t = self.remap_expr(*ty, w)?;
                let v = self.remap_expr(*value, w)?;
                let a = self.remap_name_list(all, w)?;
                buf.extend_from_slice(b"{\"def\":{\"all\":");
                push_u32_array(&mut buf, &a);
                buf.extend_from_slice(b",\"hints\":");
                match hints {
                    ReducibilityHints::Opaque => buf.extend_from_slice(b"\"opaque\""),
                    ReducibilityHints::Abbrev => buf.extend_from_slice(b"\"abbrev\""),
                    ReducibilityHints::Regular(h) => {
                        let _ = write!(&mut buf, "{{\"regular\":{h}}}");
                    }
                }
                buf.extend_from_slice(b",\"levelParams\":");
                push_u32_array(&mut buf, &lp);
                let _ = write!(
                    &mut buf,
                    ",\"name\":{n},\"safety\":\"{}\",\"type\":{t},\"value\":{v}}}}}",
                    safety.as_str()
                );
            }
            CompactDecl::Thm { name, level_params, ty, value, all } => {
                let n = self.remap_name(*name, w)?;
                let lp = self.remap_uparams(level_params, w)?;
                let t = self.remap_expr(*ty, w)?;
                let v = self.remap_expr(*value, w)?;
                let a = self.remap_name_list(all, w)?;
                buf.extend_from_slice(b"{\"thm\":{\"all\":");
                push_u32_array(&mut buf, &a);
                buf.extend_from_slice(b",\"levelParams\":");
                push_u32_array(&mut buf, &lp);
                let _ = write!(&mut buf, ",\"name\":{n},\"type\":{t},\"value\":{v}}}}}");
            }
            CompactDecl::Opaque { name, level_params, ty, value, is_unsafe, all } => {
                let n = self.remap_name(*name, w)?;
                let lp = self.remap_uparams(level_params, w)?;
                let t = self.remap_expr(*ty, w)?;
                let v = self.remap_expr(*value, w)?;
                let a = self.remap_name_list(all, w)?;
                buf.extend_from_slice(b"{\"opaque\":{\"all\":");
                push_u32_array(&mut buf, &a);
                let _ = write!(&mut buf, ",\"isUnsafe\":{is_unsafe},\"levelParams\":");
                push_u32_array(&mut buf, &lp);
                let _ = write!(&mut buf, ",\"name\":{n},\"type\":{t},\"value\":{v}}}}}");
            }
            CompactDecl::Quot { name, level_params, ty, kind } => {
                let n = self.remap_name(*name, w)?;
                let lp = self.remap_uparams(level_params, w)?;
                let t = self.remap_expr(*ty, w)?;
                let _ = write!(
                    &mut buf,
                    "{{\"quot\":{{\"kind\":\"{}\",\"levelParams\":",
                    kind.as_str()
                );
                push_u32_array(&mut buf, &lp);
                let _ = write!(&mut buf, ",\"name\":{n},\"type\":{t}}}}}");
            }
            CompactDecl::Inductive { types, ctors, recs } => {
                buf.extend_from_slice(b"{\"inductive\":{\"ctors\":[");
                for (i, c) in ctors.iter().enumerate() {
                    if i > 0 {
                        buf.push(b',');
                    }
                    self.render_ctor(c, w, &mut buf)?;
                }
                buf.extend_from_slice(b"],\"recs\":[");
                for (i, r) in recs.iter().enumerate() {
                    if i > 0 {
                        buf.push(b',');
                    }
                    self.render_rec(r, w, &mut buf)?;
                }
                buf.extend_from_slice(b"],\"types\":[");
                for (i, t) in types.iter().enumerate() {
                    if i > 0 {
                        buf.push(b',');
                    }
                    self.render_induct_type(t, w, &mut buf)?;
                }
                buf.extend_from_slice(b"]}}");
            }
        }
        Ok(buf)
    }

    fn render_induct_type(
        &mut self,
        t: &InductTypeDecl,
        w: &mut NdjsonWriter,
        buf: &mut Vec<u8>,
    ) -> Result<(), MergeError> {
        let n = self.remap_name(t.name, w)?;
        let lp = self.remap_uparams(&t.level_params, w)?;
        let ty = self.remap_expr(t.ty, w)?;
        let all = self.remap_name_list(&t.all, w)?;
        let ctors = self.remap_name_list(&t.ctors, w)?;
        buf.extend_from_slice(b"{\"all\":");
        push_u32_array(buf, &all);
        buf.extend_from_slice(b",\"ctors\":");
        push_u32_array(buf, &ctors);
        let _ = write!(
            buf,
            ",\"isRec\":{},\"isReflexive\":{},\"isUnsafe\":{},\"levelParams\":",
            t.is_rec, t.is_reflexive, t.is_unsafe
        );
        push_u32_array(buf, &lp);
        let _ = write!(
            buf,
            ",\"name\":{n},\"numIndices\":{},\"numNested\":{},\"numParams\":{},\"type\":{ty}}}",
            t.num_indices, t.num_nested, t.num_params
        );
        Ok(())
    }

    fn render_ctor(
        &mut self,
        c: &InductCtorDecl,
        w: &mut NdjsonWriter,
        buf: &mut Vec<u8>,
    ) -> Result<(), MergeError> {
        let n = self.remap_name(c.name, w)?;
        let lp = self.remap_uparams(&c.level_params, w)?;
        let ty = self.remap_expr(c.ty, w)?;
        let ind = self.remap_name(c.induct, w)?;
        let _ = write!(
            buf,
            "{{\"cidx\":{},\"induct\":{ind},\"isUnsafe\":{},\"levelParams\":",
            c.cidx, c.is_unsafe
        );
        push_u32_array(buf, &lp);
        let _ = write!(
            buf,
            ",\"name\":{n},\"numFields\":{},\"numParams\":{},\"type\":{ty}}}",
            c.num_fields, c.num_params
        );
        Ok(())
    }

    fn render_rec(
        &mut self,
        r: &InductRecDecl,
        w: &mut NdjsonWriter,
        buf: &mut Vec<u8>,
    ) -> Result<(), MergeError> {
        let n = self.remap_name(r.name, w)?;
        let lp = self.remap_uparams(&r.level_params, w)?;
        let ty = self.remap_expr(r.ty, w)?;
        let all = self.remap_name_list(&r.all, w)?;
        let mut rendered_rules = Vec::with_capacity(r.rules.len());
        for ru in &r.rules {
            rendered_rules.push((
                self.remap_name(ru.ctor, w)?,
                ru.nfields,
                self.remap_expr(ru.rhs, w)?,
            ));
        }
        buf.extend_from_slice(b"{\"all\":");
        push_u32_array(buf, &all);
        let _ = write!(buf, ",\"isUnsafe\":{},\"k\":{},\"levelParams\":", r.is_unsafe, r.k);
        push_u32_array(buf, &lp);
        let _ = write!(
            buf,
            ",\"name\":{n},\"numIndices\":{},\"numMinors\":{},\"numMotives\":{},\"numParams\":{},\"rules\":[",
            r.num_indices, r.num_minors, r.num_motives, r.num_params
        );
        for (i, (ctor, nfields, rhs)) in rendered_rules.into_iter().enumerate() {
            if i > 0 {
                buf.push(b',');
            }
            let _ = write!(buf, "{{\"ctor\":{ctor},\"nfields\":{nfields},\"rhs\":{rhs}}}");
        }
        let _ = write!(buf, "],\"type\":{ty}}}");
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Clean-sysroot inventory & overlapped subprocess execution
// ---------------------------------------------------------------------------

fn load_sysroot_inventory(
    path: &Path,
    expect_sha256: Option<&str>,
    expect_name_count: Option<u64>,
) -> Result<BTreeMap<CanonName, String>, MergeError> {
    let md = fs::symlink_metadata(path).map_err(|e| {
        MergeError::Io(format!("cannot stat sysroot inventory `{}`: {e}", path.display()))
    })?;
    if md.file_type().is_symlink() || !md.is_file() {
        return Err(MergeError::SealPolicy(format!(
            "sysroot inventory `{}` must be a regular file (symlinks are disallowed)",
            path.display()
        )));
    }
    if md.len() > MAX_SYSROOT_INVENTORY_BYTES {
        return Err(MergeError::SealPolicy(format!(
            "sysroot inventory `{}` exceeds {MAX_SYSROOT_INVENTORY_BYTES} bytes",
            path.display()
        )));
    }
    if let Some(expected) = expect_sha256
        && !is_valid_sha256_hex(expected)
    {
        return Err(MergeError::Usage(format!("invalid sysroot inventory sha256 `{expected}`")));
    }

    // Single bounded read prevents TOCTOU drift between hashing and parsing.
    let file = File::open(path).map_err(|e| {
        MergeError::Io(format!("cannot open sysroot inventory `{}`: {e}", path.display()))
    })?;
    let fmd = file.metadata().map_err(|e| {
        MergeError::Io(format!("cannot fstat sysroot inventory `{}`: {e}", path.display()))
    })?;
    if !fmd.is_file() {
        return Err(MergeError::SealPolicy(format!(
            "sysroot inventory `{}` changed to non-regular file",
            path.display()
        )));
    }
    let cap = usize::try_from(fmd.len().min(MAX_SYSROOT_INVENTORY_BYTES)).unwrap_or(0);
    let mut bytes = Vec::with_capacity(cap);
    file.take(MAX_SYSROOT_INVENTORY_BYTES + 1).read_to_end(&mut bytes).map_err(|e| {
        MergeError::Io(format!("cannot read sysroot inventory `{}`: {e}", path.display()))
    })?;
    if bytes.len() as u64 > MAX_SYSROOT_INVENTORY_BYTES {
        return Err(MergeError::SealPolicy(format!(
            "sysroot inventory `{}` exceeded {MAX_SYSROOT_INVENTORY_BYTES} bytes during read",
            path.display()
        )));
    }

    if let Some(expected) = expect_sha256 {
        let got = encode_hex(&Sha256::digest(&bytes));
        if got != expected {
            return Err(MergeError::IntegrityMismatch(format!(
                "sysroot inventory sha256 mismatch: got {got}, expected {expected}"
            )));
        }
    }

    let raw_map: StrictStringMap = serde_json::from_slice(&bytes).map_err(|e| {
        MergeError::SealPolicy(format!(
            "malformed sysroot inventory JSON `{}`: {e}",
            path.display()
        ))
    })?;
    if let Some(want_count) = expect_name_count
        && raw_map.0.len() as u64 != want_count
    {
        return Err(MergeError::IntegrityMismatch(format!(
            "sysroot inventory name_count {} != sealed {want_count}",
            raw_map.0.len()
        )));
    }

    let mut parsed = BTreeMap::new();
    for (raw_name, module) in raw_map.0 {
        let canon = CanonName::parse_lean_name(&raw_name).ok_or_else(|| {
            MergeError::SealPolicy(format!(
                "invalid Lean constant name `{raw_name}` in sysroot inventory `{}`",
                path.display()
            ))
        })?;
        if !is_valid_lean_module_name(&module) {
            return Err(MergeError::SealPolicy(format!(
                "invalid Lean module name `{module}` for `{raw_name}` in sysroot inventory `{}`",
                path.display()
            )));
        }
        if parsed.insert(canon, module.into_string()).is_some() {
            return Err(MergeError::SealPolicy(format!(
                "duplicate canonical name `{raw_name}` in sysroot inventory `{}`",
                path.display()
            )));
        }
    }
    Ok(parsed)
}

/// Owned handle to an overlapped clean-sysroot `leanexport` subprocess.
///
/// If dropped before [`Self::finish`] (e.g., on an early Step-6 error), `Drop`
/// kills and reaps the child and joins both pipe-draining threads so no child
/// process or thread is ever leaked.
struct SuppProcessHandle {
    child: Option<Child>,
    stdout_thread: Option<thread::JoinHandle<Result<Vec<u8>, MergeError>>>,
    stderr_thread: Option<thread::JoinHandle<Result<Vec<u8>, MergeError>>>,
    started_at: Instant,
    requested_names: Vec<String>,
    requested_modules: Vec<String>,
}

impl SuppProcessHandle {
    fn finish(mut self) -> Result<(Vec<u8>, f64), MergeError> {
        let mut child = self.child.take().expect("child still active");
        let status = child.wait().map_err(|e| {
            MergeError::SupplementFailed(format!("failed waiting on clean-sysroot leanexport: {e}"))
        })?;
        let elapsed = self.started_at.elapsed().as_secs_f64();
        let stdout =
            self.stdout_thread.take().expect("stdout thread present").join().map_err(|_| {
                MergeError::SupplementFailed("supplement stdout reader panicked".into())
            })??;
        let stderr =
            self.stderr_thread.take().expect("stderr thread present").join().map_err(|_| {
                MergeError::SupplementFailed("supplement stderr reader panicked".into())
            })??;
        if !status.success() {
            let stderr_s = String::from_utf8_lossy(&stderr);
            let tail: String =
                stderr_s.chars().rev().take(600).collect::<String>().chars().rev().collect();
            return Err(MergeError::SupplementFailed(format!(
                "clean-sysroot leanexport exited with {status}: {tail}"
            )));
        }
        Ok((stdout, elapsed))
    }
}

impl Drop for SuppProcessHandle {
    fn drop(&mut self) {
        if let Some(mut child) = self.child.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
        if let Some(h) = self.stdout_thread.take() {
            let _ = h.join();
        }
        if let Some(h) = self.stderr_thread.take() {
            let _ = h.join();
        }
    }
}

/// Spawn clean-sysroot `leanexport <modules> -- <names>` with `env_clear()`,
/// `LEAN_PATH` restricted strictly to `stdlib_dir`, and `PATH` restricted to
/// the toolchain `bin` directory containing `leanexport`.
fn spawn_clean_sysroot_supplement(
    supp_cfg: &SysrootSupplementConfig,
    modules: Vec<String>,
    names: Vec<String>,
    cli_root_args: Vec<String>,
) -> Result<SuppProcessHandle, MergeError> {
    let leanexport_canon = fs::canonicalize(&supp_cfg.leanexport_bin).map_err(|e| {
        MergeError::SupplementFailed(format!(
            "cannot resolve leanexport binary `{}`: {e}",
            supp_cfg.leanexport_bin.display()
        ))
    })?;
    let toolchain_bin = leanexport_canon.parent().ok_or_else(|| {
        MergeError::SupplementFailed("leanexport binary has no parent directory".into())
    })?;
    let stdlib_canon = fs::canonicalize(&supp_cfg.stdlib_dir).map_err(|e| {
        MergeError::SupplementFailed(format!(
            "cannot resolve stdlib dir `{}`: {e}",
            supp_cfg.stdlib_dir.display()
        ))
    })?;

    let mut cmd = Command::new(&leanexport_canon);
    cmd.env_clear()
        .env("LEAN_PATH", &stdlib_canon)
        .env("PATH", toolchain_bin)
        .args(&modules)
        .arg("--")
        .args(&cli_root_args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let started_at = Instant::now();
    let mut child = cmd.spawn().map_err(|e| {
        MergeError::SupplementFailed(format!(
            "failed to spawn clean-sysroot leanexport `{}`: {e}",
            leanexport_canon.display()
        ))
    })?;

    let stdout_pipe = child.stdout.take().expect("stdout piped");
    let stderr_pipe = child.stderr.take().expect("stderr piped");
    let stdout_thread = thread::spawn(move || {
        let mut buf = Vec::new();
        stdout_pipe
            .take(MAX_UNIT_NDJSON_BYTES + 1)
            .read_to_end(&mut buf)
            .map_err(|e| MergeError::SupplementFailed(format!("supplement stdout read: {e}")))?;
        Ok(buf)
    });
    let stderr_thread = thread::spawn(move || {
        let mut buf = Vec::new();
        stderr_pipe
            .take(1024 * 1024)
            .read_to_end(&mut buf)
            .map_err(|e| MergeError::SupplementFailed(format!("supplement stderr read: {e}")))?;
        Ok(buf)
    });

    Ok(SuppProcessHandle {
        child: Some(child),
        stdout_thread: Some(stdout_thread),
        stderr_thread: Some(stderr_thread),
        started_at,
        requested_names: names,
        requested_modules: modules,
    })
}

// ---------------------------------------------------------------------------
// Backward-reachability closure walk & topological ordering
// ---------------------------------------------------------------------------

fn quot_and_eq_names() -> [CanonName; 5] {
    [
        CanonName::from_dotted("Quot"),
        CanonName::from_dotted("Quot.mk"),
        CanonName::from_dotted("Quot.lift"),
        CanonName::from_dotted("Quot.ind"),
        CanonName::from_dotted("Eq"),
    ]
}

fn is_quot_name(name: &CanonName) -> bool {
    let q = quot_and_eq_names();
    q[..4].iter().any(|cand| cand == name)
}

/// Collect every constant name referenced by declaration `decl` (expression
/// constants, structural inductive/mutual constants, and implicit literal /
/// `Quot` dependencies).
fn collect_decl_direct_deps(
    src: &NdjsonSource,
    decl: &CompactDecl,
    visited: &mut [bool],
    out_deps: &mut Vec<CanonName>,
) {
    let mut expr_roots = Vec::new();
    decl.root_expr_ids(&mut expr_roots);
    let (has_nat, has_str) = src.collect_consts(&expr_roots, visited, out_deps);
    if has_nat {
        out_deps.push(CanonName::from_dotted("Nat"));
    }
    if has_str {
        out_deps.push(CanonName::from_dotted("String"));
        out_deps.push(CanonName::from_dotted("Char.ofNat"));
        out_deps.push(CanonName::from_dotted("String.ofList"));
    }
    let mut struct_ids = Vec::new();
    decl.structural_const_name_ids(&mut struct_ids);
    for nid in struct_ids {
        out_deps.push(src.canon_name(nid));
    }
}

/// Strictly acyclic Lean kernel ordering edges among `{Eq, Quot, Quot.mk,
/// Quot.lift, Quot.ind}` (`Eq -> Quot -> Quot.mk -> {Quot.lift, Quot.ind}`).
///
/// Reachability co-selection pulls all five primitives together whenever any
/// `Quot*` primitive is referenced, while topological ordering uses only this
/// acyclic chain so supplementing multiple `Quot*` primitives never induces a
/// synthetic cycle.
fn push_acyclic_quot_order_deps(
    src: &NdjsonSource,
    decl: &CompactDecl,
    out_deps: &mut Vec<CanonName>,
) {
    let mut intro_ids = Vec::new();
    decl.introduced_name_ids(&mut intro_ids);
    for nid in intro_ids {
        let cn = src.canon_name(nid);
        if cn == CanonName::from_dotted("Quot") {
            out_deps.push(CanonName::from_dotted("Eq"));
        } else if cn == CanonName::from_dotted("Quot.mk") {
            out_deps.push(CanonName::from_dotted("Quot"));
        } else if cn == CanonName::from_dotted("Quot.lift")
            || cn == CanonName::from_dotted("Quot.ind")
        {
            out_deps.push(CanonName::from_dotted("Quot.mk"));
        }
    }
}

/// Walk backward-reachable declarations across `sources` starting from `seeds`.
///
/// Prefix and supplement declarations are never permitted to depend on
/// suffix-only declarations (which are emitted last), so every unresolved
/// dependency encountered inside `sources` is recorded in the returned
/// `missing` set. Whenever any `Quot*` primitive is reached (whether found or
/// missing), the full `{Quot, Quot.mk, Quot.lift, Quot.ind, Eq}` co-selection
/// family is queued so clean-sysroot supplement receives every missing member.
fn walk_reachable(
    seeds: impl IntoIterator<Item = CanonName>,
    sources: &[&NdjsonSource],
    selected_by_src: &mut [BTreeSet<usize>],
    visited_by_src: &mut [Vec<bool>],
) -> BTreeSet<CanonName> {
    let mut work: Vec<CanonName> = seeds.into_iter().collect();
    let mut missing = BTreeSet::new();
    let mut deps = Vec::new();
    let mut intro_ids = Vec::new();
    let mut quot_family_queued = false;

    while let Some(nm) = work.pop() {
        if !quot_family_queued && is_quot_name(&nm) {
            quot_family_queued = true;
            for q in quot_and_eq_names() {
                if q != nm {
                    work.push(q);
                }
            }
        }
        let mut found = None;
        for (si, sr) in sources.iter().enumerate() {
            if let Some(&di) = sr.decl_of.get(&nm) {
                found = Some((si, di));
                break;
            }
        }
        let Some((si, di)) = found else {
            missing.insert(nm);
            continue;
        };
        if !selected_by_src[si].insert(di) {
            continue;
        }
        let sr = sources[si];
        let decl = &sr.decls[di];
        if !quot_family_queued {
            intro_ids.clear();
            decl.introduced_name_ids(&mut intro_ids);
            if intro_ids.iter().any(|&nid| is_quot_name(&sr.canon_name(nid))) {
                quot_family_queued = true;
                work.extend(quot_and_eq_names());
            }
        }
        deps.clear();
        collect_decl_direct_deps(sr, decl, &mut visited_by_src[si], &mut deps);
        for dep in deps.drain(..) {
            if !quot_family_queued && is_quot_name(&dep) {
                quot_family_queued = true;
                for q in quot_and_eq_names() {
                    if q != dep {
                        work.push(q);
                    }
                }
            }
            let mut dep_found = None;
            for (dsi, dsr) in sources.iter().enumerate() {
                if let Some(&ddi) = dsr.decl_of.get(&dep) {
                    dep_found = Some((dsi, ddi));
                    break;
                }
            }
            match dep_found {
                None => {
                    missing.insert(dep);
                }
                Some((dsi, ddi)) => {
                    if !selected_by_src[dsi].contains(&ddi) {
                        work.push(dep);
                    }
                }
            }
        }
    }
    missing
}

/// Partition `selected` cache declarations into `(closed_batch1, deferred)`
/// where every declaration in `closed_batch1` has its entire transitive
/// dependency cone satisfied within `cache` (safe to emit overlapped with
/// clean-sysroot `leanexport`).
///
/// Runs in `O(|reachable_exprs| + |selected|)` time via bipartite backward
/// taint propagation over `(exprs, selected decls)` with zero per-declaration
/// expression-table allocations.
fn split_closed_batch1(
    cache: &NdjsonSource,
    selected: &BTreeSet<usize>,
) -> (BTreeSet<usize>, BTreeSet<usize>) {
    let mut expr_visited = vec![false; cache.exprs.len()];
    let mut tainted_expr = vec![false; cache.exprs.len()];
    let mut expr_parents: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut expr_to_decls: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut decl_to_exprs: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut decl_parents: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut tainted_decls: BTreeSet<usize> = BTreeSet::new();
    let mut expr_q: Vec<usize> = Vec::new();
    let mut decl_q: Vec<usize> = Vec::new();
    let mut expr_walk: Vec<usize> = Vec::new();
    let mut roots: Vec<u32> = Vec::new();
    let mut direct_deps: Vec<CanonName> = Vec::new();
    let mut struct_ids: Vec<u32> = Vec::new();

    let nat_name = CanonName::from_dotted("Nat");
    let string_name = CanonName::from_dotted("String");
    let char_name = CanonName::from_dotted("Char.ofNat");
    let str_name = CanonName::from_dotted("String.ofList");

    let record_expr_const = |cn: &CanonName,
                             eid: usize,
                             decl_to_exprs: &mut HashMap<usize, Vec<usize>>,
                             tainted_expr: &mut [bool],
                             expr_q: &mut Vec<usize>| {
        match cache.decl_of.get(cn) {
            Some(&dep_di) => {
                decl_to_exprs.entry(dep_di).or_default().push(eid);
            }
            None => {
                if !tainted_expr[eid] {
                    tainted_expr[eid] = true;
                    expr_q.push(eid);
                }
            }
        }
    };

    for &di in selected {
        let decl = &cache.decls[di];
        roots.clear();
        decl.root_expr_ids(&mut roots);
        for &rid in &roots {
            let r = rid as usize;
            expr_to_decls.entry(r).or_default().push(di);
            if !expr_visited[r] {
                expr_visited[r] = true;
                expr_walk.push(r);
            }
        }
        while let Some(eid) = expr_walk.pop() {
            match cache.exprs[eid] {
                CompactExpr::App { fn_expr, arg } => {
                    for child in [fn_expr as usize, arg as usize] {
                        expr_parents.entry(child).or_default().push(eid);
                        if !expr_visited[child] {
                            expr_visited[child] = true;
                            expr_walk.push(child);
                        }
                    }
                }
                CompactExpr::Lam { ty, body, .. } | CompactExpr::ForallE { ty, body, .. } => {
                    for child in [ty as usize, body as usize] {
                        expr_parents.entry(child).or_default().push(eid);
                        if !expr_visited[child] {
                            expr_visited[child] = true;
                            expr_walk.push(child);
                        }
                    }
                }
                CompactExpr::LetE { ty, value, body, .. } => {
                    for child in [ty as usize, value as usize, body as usize] {
                        expr_parents.entry(child).or_default().push(eid);
                        if !expr_visited[child] {
                            expr_visited[child] = true;
                            expr_walk.push(child);
                        }
                    }
                }
                CompactExpr::Proj { type_name, struct_expr, .. } => {
                    let child = struct_expr as usize;
                    expr_parents.entry(child).or_default().push(eid);
                    if !expr_visited[child] {
                        expr_visited[child] = true;
                        expr_walk.push(child);
                    }
                    let cn = cache.canon_name(type_name);
                    record_expr_const(&cn, eid, &mut decl_to_exprs, &mut tainted_expr, &mut expr_q);
                }
                CompactExpr::MData { expr, .. } => {
                    let child = expr as usize;
                    expr_parents.entry(child).or_default().push(eid);
                    if !expr_visited[child] {
                        expr_visited[child] = true;
                        expr_walk.push(child);
                    }
                }
                CompactExpr::Const { name, .. } => {
                    let cn = cache.canon_name(name);
                    record_expr_const(&cn, eid, &mut decl_to_exprs, &mut tainted_expr, &mut expr_q);
                }
                CompactExpr::NatVal(_) => {
                    record_expr_const(
                        &nat_name,
                        eid,
                        &mut decl_to_exprs,
                        &mut tainted_expr,
                        &mut expr_q,
                    );
                }
                CompactExpr::StrVal(_) => {
                    record_expr_const(
                        &string_name,
                        eid,
                        &mut decl_to_exprs,
                        &mut tainted_expr,
                        &mut expr_q,
                    );
                    record_expr_const(
                        &char_name,
                        eid,
                        &mut decl_to_exprs,
                        &mut tainted_expr,
                        &mut expr_q,
                    );
                    record_expr_const(
                        &str_name,
                        eid,
                        &mut decl_to_exprs,
                        &mut tainted_expr,
                        &mut expr_q,
                    );
                }
                CompactExpr::BVar(_) | CompactExpr::Sort(_) => {}
            }
        }

        struct_ids.clear();
        decl.structural_const_name_ids(&mut struct_ids);
        direct_deps.clear();
        for &nid in &struct_ids {
            direct_deps.push(cache.canon_name(nid));
        }
        push_acyclic_quot_order_deps(cache, decl, &mut direct_deps);
        for dep in direct_deps.drain(..) {
            match cache.decl_of.get(&dep) {
                Some(&dep_di) => {
                    if dep_di != di {
                        decl_parents.entry(dep_di).or_default().push(di);
                    }
                }
                None => {
                    if tainted_decls.insert(di) {
                        decl_q.push(di);
                    }
                }
            }
        }
    }

    while !expr_q.is_empty() || !decl_q.is_empty() {
        while let Some(e) = expr_q.pop() {
            if let Some(parents) = expr_parents.get(&e) {
                for &pe in parents {
                    if !tainted_expr[pe] {
                        tainted_expr[pe] = true;
                        expr_q.push(pe);
                    }
                }
            }
            if let Some(decls) = expr_to_decls.get(&e) {
                for &di in decls {
                    if tainted_decls.insert(di) {
                        decl_q.push(di);
                    }
                }
            }
        }
        while let Some(di) = decl_q.pop() {
            if let Some(exprs) = decl_to_exprs.get(&di) {
                for &e in exprs {
                    if !tainted_expr[e] {
                        tainted_expr[e] = true;
                        expr_q.push(e);
                    }
                }
            }
            if let Some(parents) = decl_parents.get(&di) {
                for &pdi in parents {
                    if tainted_decls.insert(pdi) {
                        decl_q.push(pdi);
                    }
                }
            }
        }
    }

    let closed: BTreeSet<usize> = selected.difference(&tainted_decls).copied().collect();
    (closed, tainted_decls)
}

/// Deterministic topological sort across remaining `(src_idx, decl_idx)` nodes
/// (`src_idx == 0` for cache, `src_idx == 1` for supplement) with dependencies
/// already satisfied by `emitted_cache`. Ties break in `(src_idx, decl_idx)`
/// order so newly reached cache decls still precede independent supplement
/// decls.
///
/// Precomputes one linear `O(|exprs|)` reachability mask per source and reuses
/// epoch stamp arrays so sub-DAGs referencing only `emitted_cache` are pruned
/// in `O(1)` with zero per-declaration allocations.
fn topo_order_remaining(
    sources: &[&NdjsonSource; 2],
    emitted_cache: &BTreeSet<usize>,
    remaining_nodes: &BTreeSet<(usize, usize)>,
) -> Result<Vec<(usize, usize)>, MergeError> {
    let mut rem_names: HashSet<CanonName> = HashSet::with_capacity(remaining_nodes.len() * 2);
    for &(si, di) in remaining_nodes {
        for cn in decl_canon_names(sources[si], &sources[si].decls[di]) {
            rem_names.insert(cn);
        }
    }
    let masks = [
        sources[0].compute_expr_reaches_mask(|cn| rem_names.contains(cn)),
        sources[1].compute_expr_reaches_mask(|cn| rem_names.contains(cn)),
    ];
    let mut vis_epochs = [vec![0u32; sources[0].exprs.len()], vec![0u32; sources[1].exprs.len()]];
    let mut epochs = [0u32, 0u32];

    let mut indegree: HashMap<(usize, usize), usize> =
        remaining_nodes.iter().map(|&n| (n, 0usize)).collect();
    let mut adj: HashMap<(usize, usize), Vec<(usize, usize)>> = HashMap::new();
    let mut expr_roots = Vec::new();
    let mut struct_ids = Vec::new();
    let mut deps = Vec::new();

    for &(si, di) in remaining_nodes {
        let sr = sources[si];
        let decl = &sr.decls[di];
        expr_roots.clear();
        decl.root_expr_ids(&mut expr_roots);
        deps.clear();
        let (has_nat, has_str) = sr.collect_consts_filtered_epoch(
            &expr_roots,
            Some(&masks[si]),
            &mut vis_epochs[si],
            &mut epochs[si],
            &mut deps,
        );
        if has_nat {
            deps.push(CanonName::from_dotted("Nat"));
        }
        if has_str {
            deps.push(CanonName::from_dotted("String"));
            deps.push(CanonName::from_dotted("Char.ofNat"));
            deps.push(CanonName::from_dotted("String.ofList"));
        }
        struct_ids.clear();
        decl.structural_const_name_ids(&mut struct_ids);
        for &nid in &struct_ids {
            deps.push(sr.canon_name(nid));
        }
        push_acyclic_quot_order_deps(sr, decl, &mut deps);

        let mut seen_parents = BTreeSet::new();
        for dep in deps.drain(..) {
            let owner = if let Some(&cdi) = sources[0].decl_of.get(&dep) {
                if emitted_cache.contains(&cdi) {
                    continue;
                }
                Some((0usize, cdi))
            } else {
                sources[1].decl_of.get(&dep).map(|&sdi| (1usize, sdi))
            };
            if let Some(parent) = owner
                && parent != (si, di)
                && remaining_nodes.contains(&parent)
                && seen_parents.insert(parent)
            {
                adj.entry(parent).or_default().push((si, di));
                *indegree.get_mut(&(si, di)).unwrap() += 1;
            }
        }
    }

    let mut ready: BTreeSet<(usize, usize)> =
        indegree.iter().filter(|&(_, &deg)| deg == 0).map(|(&n, _)| n).collect();
    let mut ordered = Vec::with_capacity(remaining_nodes.len());
    while let Some(node) = ready.pop_first() {
        ordered.push(node);
        if let Some(children) = adj.get(&node) {
            for &ch in children {
                let deg = indegree.get_mut(&ch).unwrap();
                *deg -= 1;
                if *deg == 0 {
                    ready.insert(ch);
                }
            }
        }
    }

    if ordered.len() != remaining_nodes.len() {
        return Err(MergeError::Conflict(
            "cyclic dependency detected across prefix cache and clean-sysroot supplement".into(),
        ));
    }
    Ok(ordered)
}

enum EmitDisposition {
    Emitted,
    DedupIdentical,
}

/// Check `names` against `emitted_by_name` (deduping strictly identical full
/// overlaps and rejecting partial or differing duplicates fail-closed) and
/// write `rendered` when new.
fn check_and_emit_decl(
    names: &[CanonName],
    rendered: &[u8],
    source_label: &str,
    emitted_by_name: &mut HashMap<CanonName, Vec<u8>>,
    writer: &mut NdjsonWriter,
) -> Result<EmitDisposition, MergeError> {
    let mut any_prev = false;
    let mut all_prev_identical = true;
    for nm in names {
        match emitted_by_name.get(nm) {
            Some(prev) => {
                any_prev = true;
                if prev.as_slice() != rendered {
                    return Err(MergeError::Conflict(format!(
                        "{source_label} declaration `{}` differs from previously emitted declaration of the same name",
                        nm.to_dotted()
                    )));
                }
            }
            None => {
                all_prev_identical = false;
            }
        }
    }
    if any_prev {
        if all_prev_identical {
            return Ok(EmitDisposition::DedupIdentical);
        }
        return Err(MergeError::Conflict(format!(
            "partial inductive/declaration overlap on `{}` in {source_label}",
            names[0].to_dotted()
        )));
    }
    for nm in names {
        emitted_by_name.insert(nm.clone(), rendered.to_vec());
    }
    writer.write_raw_line(rendered)?;
    writer.n_decls += 1;
    Ok(EmitDisposition::Emitted)
}

fn decl_canon_names(src: &NdjsonSource, decl: &CompactDecl) -> Vec<CanonName> {
    let mut ids = Vec::new();
    decl.introduced_name_ids(&mut ids);
    ids.into_iter().map(|id| src.canon_name(id)).collect()
}

// ---------------------------------------------------------------------------
// Public entry point
// ---------------------------------------------------------------------------

/// Execute the full streaming reachable-slice NDJSON merge protocol.
pub fn merge_ndjson(cfg: &MergeConfig) -> Result<MergeStats, MergeError> {
    let t_total = Instant::now();
    let threads = cfg.threads.max(1);

    // 1. Load & verify prefix cache (chunked seal or single file).
    let t0 = Instant::now();
    let (cache, seal_sha256, seal_sysroot_sha256, seal_sysroot_count) = match &cfg.prefix {
        PrefixInput::Seal { seal_path, expect_seal_sha256 } => {
            let validated = load_and_validate_seal(seal_path, expect_seal_sha256.as_deref())?;
            let inv_sha = validated.seal.sysroot_inventory.as_ref().map(|i| i.sha256.clone());
            let inv_cnt = validated.seal.sysroot_inventory.as_ref().and_then(|i| i.name_count);
            let src = load_sealed_cache(&validated.seal, &validated.seal_dir, threads)?;
            (src, Some(validated.seal_sha256), inv_sha, inv_cnt)
        }
        PrefixInput::SingleFile { cache_path, expect_zstd_sha256 } => {
            let src = load_single_stream_with_role(
                cache_path,
                expect_zstd_sha256.as_deref(),
                "cache",
                Some(MAX_SINGLE_CACHE_RAW_BYTES),
                StreamRole::SingleCache,
            )?;
            (src, None, None, None)
        }
    };
    let load_cache_s = t0.elapsed().as_secs_f64();

    // 2. Load suffix NDJSON stream.
    let t1 = Instant::now();
    let suffix = load_single_stream_with_role(
        &cfg.suffix_path,
        None,
        "suffix",
        Some(MAX_UNIT_NDJSON_BYTES),
        StreamRole::Suffix,
    )?;
    let load_suffix_s = t1.elapsed().as_secs_f64();

    if cache.meta != suffix.meta {
        return Err(MergeError::Conflict(format!(
            "meta mismatch between prefix cache ({:?}) and suffix ({:?})",
            cache.meta, suffix.meta
        )));
    }

    // 3. Collect suffix-declared names and external constant references
    //    (including structural inductive references and Quot family).
    let t2 = Instant::now();
    let suf_declared: BTreeSet<CanonName> = suffix.decl_of.keys().cloned().collect();
    let mut suf_visited = vec![false; suffix.exprs.len()];
    let mut ext_refs = BTreeSet::new();
    let mut deps = Vec::new();
    let mut intro_ids = Vec::new();
    for decl in &suffix.decls {
        deps.clear();
        collect_decl_direct_deps(&suffix, decl, &mut suf_visited, &mut deps);
        intro_ids.clear();
        decl.introduced_name_ids(&mut intro_ids);
        if intro_ids.iter().any(|&nid| is_quot_name(&suffix.canon_name(nid))) {
            deps.extend(quot_and_eq_names());
        }
        for nm in deps.drain(..) {
            if !suf_declared.contains(&nm) {
                ext_refs.insert(nm);
            }
        }
    }

    // Also include any suffix-declared names that ALSO exist in the prefix
    // cache so Step 8 verifies they are structurally identical rather than
    // silently shadowing.
    let mut overlap_with_cache: Vec<CanonName> = Vec::new();
    for nm in &suf_declared {
        if cache.decl_of.contains_key(nm) {
            overlap_with_cache.push(nm.clone());
        }
    }

    // 4. Backward-reachable closure walk over the prefix cache.
    let mut selected_by_src = vec![BTreeSet::new()];
    let mut visited_by_src = vec![vec![false; cache.exprs.len()]];
    let missing_initial = walk_reachable(
        ext_refs.iter().cloned().chain(overlap_with_cache.iter().cloned()),
        &[&cache],
        &mut selected_by_src,
        &mut visited_by_src,
    );
    let selected_initial = selected_by_src.pop().unwrap();
    let mut cache_visited = visited_by_src.pop().unwrap();

    // Restrict overlapped Batch-1 emission strictly to cache declarations
    // whose transitive cone is closed inside `cache` (zero forward refs to
    // supplement).
    let (batch1_closed, deferred_cache) = if missing_initial.is_empty() {
        (selected_initial.clone(), BTreeSet::new())
    } else {
        split_closed_batch1(&cache, &selected_initial)
    };
    let select_s = t2.elapsed().as_secs_f64();

    // 5. Classify unresolved names strictly by structural CanonName membership
    //    in the pinned toolchain sysroot inventory (never by namespace prefix).
    let missing_initial_strs: Vec<String> =
        missing_initial.iter().map(CanonName::to_dotted).collect();
    let mut supp_handle: Option<SuppProcessHandle> = None;

    // Validate CLI sysroot-inventory SHA-256 format and CLI-vs-seal pin
    // agreement unconditionally (even on 0-miss merges) while keeping
    // inventory file I/O lazy.
    if let Some(supp_cfg) = cfg.supplement.as_ref() {
        if let Some(cli_sha) = supp_cfg.expect_inventory_sha256.as_deref()
            && !is_valid_sha256_hex(cli_sha)
        {
            return Err(MergeError::Usage(format!(
                "invalid --expect-sysroot-inventory-sha256 digest `{cli_sha}`"
            )));
        }
        if let (Some(cli_sha), Some(seal_sha)) =
            (supp_cfg.expect_inventory_sha256.as_deref(), seal_sysroot_sha256.as_deref())
            && cli_sha != seal_sha
        {
            return Err(MergeError::IntegrityMismatch(format!(
                "conflicting sysroot inventory sha256 pins: CLI {cli_sha} != seal {seal_sha}"
            )));
        }
    }

    if !missing_initial.is_empty() {
        let Some(supp_cfg) = cfg.supplement.as_ref().filter(|_| !cfg.no_supp) else {
            return Err(MergeError::Unresolved {
                missing: missing_initial_strs.clone(),
                non_sysroot_missing: Vec::new(),
                supplement_invoked: false,
                detail: format!(
                    "{} unresolved constant(s) missing from prefix cache (clean-sysroot supplement disabled): {}",
                    missing_initial_strs.len(),
                    missing_initial_strs.iter().take(8).cloned().collect::<Vec<_>>().join(", ")
                ),
            });
        };

        let expect_inv_sha =
            supp_cfg.expect_inventory_sha256.as_deref().or(seal_sysroot_sha256.as_deref());
        let inventory =
            load_sysroot_inventory(&supp_cfg.inventory_path, expect_inv_sha, seal_sysroot_count)?;

        let mut non_sysroot = Vec::new();
        let mut supp_modules = BTreeSet::new();
        let mut cli_root_args = Vec::with_capacity(missing_initial.len());
        for canon in &missing_initial {
            match inventory.get(canon) {
                Some(module) => {
                    let Some(lit) = canon.render_leanexport_name() else {
                        non_sysroot.push(canon.to_dotted());
                        continue;
                    };
                    supp_modules.insert(module.clone());
                    cli_root_args.push(lit);
                }
                None => {
                    non_sysroot.push(canon.to_dotted());
                }
            }
        }
        if !non_sysroot.is_empty() {
            return Err(MergeError::Unresolved {
                missing: missing_initial_strs,
                non_sysroot_missing: non_sysroot.clone(),
                supplement_invoked: false,
                detail: format!(
                    "{} unresolved non-sysroot constant(s) rejected fail-closed (supplement not invoked): {}",
                    non_sysroot.len(),
                    non_sysroot.iter().take(8).cloned().collect::<Vec<_>>().join(", ")
                ),
            });
        }

        // Spawn clean-sysroot `leanexport` immediately so it overlaps Batch-1
        // closed cache emission.
        supp_handle = Some(spawn_clean_sysroot_supplement(
            supp_cfg,
            supp_modules.into_iter().collect(),
            missing_initial_strs.clone(),
            cli_root_args,
        )?);
    }

    // 6. Emit merged NDJSON to a temp file (atomic rename on commit,
    //    auto-removed on error).
    let t3 = Instant::now();
    let (guard, out_file) = TempOutputGuard::new(&cfg.out_path)?;
    let mut writer = NdjsonWriter::new(out_file);
    writer.write_meta(&cache.meta)?;

    let drop_indices: BTreeSet<usize> = cfg
        .drop_decls
        .iter()
        .filter_map(|name| cache.decl_of.get(&CanonName::from_dotted(name)).copied())
        .collect();
    let dropped: Vec<String> = cfg
        .drop_decls
        .iter()
        .filter(|name| {
            cache
                .decl_of
                .get(&CanonName::from_dotted(name))
                .is_some_and(|di| selected_initial.contains(di))
        })
        .cloned()
        .collect();

    let mut cache_remapper = Remapper::new(&cache);
    let mut emitted_by_name: HashMap<CanonName, Vec<u8>> =
        HashMap::with_capacity(selected_initial.len() * 2);

    // Batch 1: closed prefix cache declarations in ascending cache order.
    for &di in &batch1_closed {
        if drop_indices.contains(&di) {
            continue;
        }
        let decl = &cache.decls[di];
        let rendered = cache_remapper.render_decl(decl, &mut writer)?;
        writer.write_raw_line(&rendered)?;
        writer.n_decls += 1;
        for nm in decl_canon_names(&cache, decl) {
            emitted_by_name.insert(nm, rendered.clone());
        }
    }

    // 7. Join clean-sysroot supplement (if spawned), perform mandatory
    //    post-supplement resolution re-walk, and emit deferred/Batch-2 cache
    //    and supplement decls in verified topological order.
    let mut supp_stats = SysrootSupplementStats {
        invoked: false,
        requested_names: Vec::new(),
        requested_modules: Vec::new(),
        supp_decls: 0,
        supp_selected: 0,
        supp_emitted: 0,
        batch2_cache_emitted: 0,
        leanexport_wall_s: 0.0,
    };

    let mut total_selected_cache = selected_initial.len();

    if let Some(handle) = supp_handle {
        supp_stats.invoked = true;
        supp_stats.requested_names = handle.requested_names.clone();
        supp_stats.requested_modules = handle.requested_modules.clone();

        let (supp_stdout, leanexport_wall_s) = handle.finish()?;
        supp_stats.leanexport_wall_s = (leanexport_wall_s * 1000.0).round() / 1000.0;

        let supp_src = parse_ndjson_bytes(&supp_stdout, "supplement", MAX_UNIT_NDJSON_BYTES)?;
        if supp_src.meta != cache.meta {
            return Err(MergeError::Conflict(format!(
                "meta mismatch between prefix cache ({:?}) and clean-sysroot supplement ({:?})",
                cache.meta, supp_src.meta
            )));
        }
        supp_stats.supp_decls = supp_src.decls.len();

        // Mandatory post-supplement resolution re-walk: catches stock
        // leanexport returning rc=0 while silently omitting an unknown root
        // (e.g. lying inventory).
        let mut sel_pair = vec![selected_initial.clone(), BTreeSet::new()];
        let mut vis_pair =
            vec![std::mem::take(&mut cache_visited), vec![false; supp_src.exprs.len()]];
        let still_missing = walk_reachable(
            missing_initial.iter().cloned(),
            &[&cache, &supp_src],
            &mut sel_pair,
            &mut vis_pair,
        );
        if !still_missing.is_empty() {
            let still_strs: Vec<String> = still_missing.iter().map(CanonName::to_dotted).collect();
            return Err(MergeError::Unresolved {
                missing: still_strs.clone(),
                non_sysroot_missing: still_strs.clone(),
                supplement_invoked: true,
                detail: format!(
                    "{} constant(s) remained unresolved after clean-sysroot supplement (fail-closed): {}",
                    still_strs.len(),
                    still_strs.iter().take(8).cloned().collect::<Vec<_>>().join(", ")
                ),
            });
        }

        let sel_cache_after = sel_pair.remove(0);
        let sel_supp = sel_pair.remove(0);
        supp_stats.supp_selected = sel_supp.len();
        total_selected_cache = sel_cache_after.len();

        let mut remaining_nodes = BTreeSet::new();
        for &di in &sel_cache_after {
            if !batch1_closed.contains(&di) {
                remaining_nodes.insert((0usize, di));
            }
        }
        for &di in &deferred_cache {
            remaining_nodes.insert((0usize, di));
        }
        for &di in &sel_supp {
            remaining_nodes.insert((1usize, di));
        }

        let ordered = topo_order_remaining(&[&cache, &supp_src], &batch1_closed, &remaining_nodes)?;
        let mut supp_remapper = Remapper::new(&supp_src);
        for (si, di) in ordered {
            if si == 0 {
                if drop_indices.contains(&di) {
                    continue;
                }
                let decl = &cache.decls[di];
                let names = decl_canon_names(&cache, decl);
                let rendered = cache_remapper.render_decl(decl, &mut writer)?;
                if matches!(
                    check_and_emit_decl(
                        &names,
                        &rendered,
                        "prefix cache",
                        &mut emitted_by_name,
                        &mut writer,
                    )?,
                    EmitDisposition::Emitted
                ) && !selected_initial.contains(&di)
                {
                    supp_stats.batch2_cache_emitted += 1;
                }
            } else {
                let decl = &supp_src.decls[di];
                let names = decl_canon_names(&supp_src, decl);
                let rendered = supp_remapper.render_decl(decl, &mut writer)?;
                if matches!(
                    check_and_emit_decl(
                        &names,
                        &rendered,
                        "clean-sysroot supplement",
                        &mut emitted_by_name,
                        &mut writer,
                    )?,
                    EmitDisposition::Emitted
                ) {
                    supp_stats.supp_emitted += 1;
                }
            }
        }
    }

    // 8. Emit suffix declarations, deduping identical overlaps and rejecting
    //    conflicts.
    let mut suffix_remapper = Remapper::new(&suffix);
    let mut suffix_emitted = 0usize;
    let mut suffix_dedup_identical = 0usize;
    for decl in &suffix.decls {
        let names = decl_canon_names(&suffix, decl);
        let rendered = suffix_remapper.render_decl(decl, &mut writer)?;
        match check_and_emit_decl(&names, &rendered, "suffix", &mut emitted_by_name, &mut writer)? {
            EmitDisposition::Emitted => suffix_emitted += 1,
            EmitDisposition::DedupIdentical => suffix_dedup_identical += 1,
        }
    }

    let out_decls = writer.n_decls;
    let out_lines = writer.n_lines;
    let out_names = writer.next_name as usize;
    let out_levels = writer.next_level as usize;
    let out_exprs = writer.next_expr as usize;
    let expr_dedup_hits = writer.expr_dedup_hits;
    writer.flush()?;
    let out_bytes = guard.commit(&cfg.out_path)?;

    let emit_s = t3.elapsed().as_secs_f64();
    let total_s = t_total.elapsed().as_secs_f64();

    let suffix_overlap: Vec<String> = overlap_with_cache
        .iter()
        .filter(|nm| cache.decl_of.get(*nm).is_some_and(|di| selected_initial.contains(di)))
        .map(CanonName::to_dotted)
        .collect();

    Ok(MergeStats {
        cache_raw_sha256: cache.raw_sha256,
        seal_sha256,
        threads,
        cache_decls: cache.decls.len(),
        cache_exprs: cache.exprs.len(),
        cache_max_line_bytes: cache.max_line_bytes,
        suffix_decls: suffix.decls.len(),
        external_refs: ext_refs.len(),
        selected_prefix_decls: total_selected_cache,
        missing_from_cache: missing_initial_strs,
        non_sysroot_missing: Vec::new(),
        suffix_overlap_with_selected_cache: suffix_overlap,
        suffix_emitted,
        suffix_dedup_identical,
        dropped,
        sysroot_supplement: supp_stats,
        out_decls,
        out_lines,
        out_names,
        out_levels,
        out_exprs,
        expr_dedup_hits,
        out_bytes,
        under_256mib: out_bytes <= MAX_UNIT_NDJSON_BYTES,
        timing: MergeTimingStats {
            load_cache_s: round3(load_cache_s),
            load_suffix_s: round3(load_suffix_s),
            select_s: round3(select_s),
            emit_s: round3(emit_s),
            total_s: round3(total_s),
        },
    })
}

fn round3(v: f64) -> f64 {
    (v * 1000.0).round() / 1000.0
}
