// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Minimal deterministic JSON helpers (zero external dependencies).

use std::fmt::Write as _;

/// Escape a UTF-8 slice as an RFC 8259 JSON string literal.
pub fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Format a string array in JSON.
pub fn json_str_array(items: &[String]) -> String {
    let mut out = String::from("[");
    for (idx, item) in items.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str(&json_str(item));
    }
    out.push(']');
    out
}

/// Deterministic SHA-256-free FNV-1a + Sip-style 128-bit digest hex helper for
/// content-addressed worktree keys and reproducer hashes without external deps.
pub fn digest128_hex(data: &[u8]) -> String {
    let mut h1: u64 = 0xcbf29ce484222325;
    let mut h2: u64 = 0xaf63bd4c8601b7df;
    for (idx, &b) in data.iter().enumerate() {
        h1 ^= u64::from(b);
        h1 = h1.wrapping_mul(0x100000001b3);
        h2 ^= u64::from(b).wrapping_add((idx as u64).rotate_left(7));
        h2 = h2.wrapping_mul(0x9e3779b97f4a7c15);
    }
    format!("{h1:016x}{h2:016x}")
}

/// Exclusively created (`0o700`) temporary directory removed cleanly on Drop.
#[derive(Debug)]
pub struct OwnedTempDir {
    path: std::path::PathBuf,
    keep: bool,
}

impl OwnedTempDir {
    pub fn new(prefix: &str) -> std::io::Result<Self> {
        use std::{
            sync::atomic::{AtomicU64, Ordering},
            time::{SystemTime, UNIX_EPOCH},
        };
        static NEXT_ID: AtomicU64 = AtomicU64::new(0);
        let base = std::env::temp_dir();
        let pid = std::process::id();
        for _ in 0..32 {
            let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
            let nanos =
                SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_nanos() as u64;
            let mixed = nanos ^ (u64::from(pid).wrapping_mul(0x9e37_79b9_7f4a_7c15)) ^ seq;
            let path = base.join(format!("{prefix}-{pid}-{mixed:016x}"));
            let mut builder = std::fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&path) {
                Ok(()) => return Ok(Self { path, keep: false }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
        Err(std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            "exhausted unique OwnedTempDir attempts",
        ))
    }

    pub fn path(&self) -> &std::path::Path {
        &self.path
    }

    pub fn persist(mut self) -> std::path::PathBuf {
        self.keep = true;
        self.path.clone()
    }
}

/// Maximum captured stdout/stderr bytes per child stream (`4 MiB`).
pub const MAX_CHILD_CAPTURE_BYTES: usize = 4 * 1024 * 1024;

/// Create leaf directory `path` exclusively (`0o700` on Unix), rejecting
/// symlinks, permissive modes, and directories owned by another user without
/// altering caller-owned parent directories.
pub fn create_private_leaf_dir_0700(path: &std::path::Path) -> std::io::Result<()> {
    let mut builder = std::fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    match builder.create(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            let meta = std::fs::symlink_metadata(path)?;
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::AlreadyExists,
                    "refusing symlink or non-dir at private leaf path",
                ));
            }
            #[cfg(unix)]
            {
                use std::os::unix::fs::{MetadataExt, PermissionsExt};
                if meta.permissions().mode() & 0o077 != 0 {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::PermissionDenied,
                        "existing private leaf directory has permissive mode",
                    ));
                }
                let owner_probe = OwnedTempDir::new("anneal-uid-check")?;
                let current_uid = std::fs::symlink_metadata(owner_probe.path())?.uid();
                if meta.uid() != current_uid {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::PermissionDenied,
                        "existing private leaf directory owned by another user",
                    ));
                }
            }
            Ok(())
        }
        Err(e) => Err(e),
    }
}

impl Drop for OwnedTempDir {
    fn drop(&mut self) {
        if !self.keep {
            let _ = std::fs::remove_dir_all(&self.path);
        }
    }
}

fn spawn_capped_pipe_reader(
    pipe: Option<impl std::io::Read + Send + 'static>,
) -> std::sync::mpsc::Receiver<Vec<u8>> {
    let (tx, rx) = std::sync::mpsc::sync_channel(1);
    std::thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut r) = pipe {
            let mut chunk = [0u8; 8192];
            let mut truncated = false;
            loop {
                match r.read(&mut chunk) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => {
                        let rem = MAX_CHILD_CAPTURE_BYTES.saturating_sub(buf.len());
                        if rem > 0 {
                            let take = n.min(rem);
                            buf.extend_from_slice(&chunk[..take]);
                            if take < n {
                                truncated = true;
                            }
                        } else {
                            truncated = true;
                        }
                    }
                }
            }
            if truncated {
                buf.extend_from_slice(b"\n...[truncated at 4MiB capture limit]");
            }
        }
        let _ = tx.send(buf);
    });
    rx
}

/// Execute `cmd` with null stdin, capped capture (bytes past 4 MiB are dropped
/// with a marker), and bounded timeout killing the direct child PID on expiry
/// (descendants holding pipes past a 150ms drain yield empty stream capture).
pub fn run_command_with_timeout(
    cmd: &mut std::process::Command,
    timeout: std::time::Duration,
) -> Result<(Option<i32>, String, String, bool), String> {
    use std::{
        process::Stdio,
        time::{Duration, Instant},
    };
    cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| format!("spawn command: {e}"))?;
    let out_rx = spawn_capped_pipe_reader(child.stdout.take());
    let err_rx = spawn_capped_pipe_reader(child.stderr.take());
    let start = Instant::now();
    let mut timed_out = false;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if start.elapsed() >= timeout {
                    timed_out = true;
                    let _ = child.kill();
                    break child.wait().map_err(|e| format!("wait killed child: {e}"))?;
                }
                std::thread::sleep(Duration::from_millis(15));
            }
            Err(e) => return Err(format!("poll child status: {e}")),
        }
    };
    let grace = if timed_out { Duration::from_millis(150) } else { Duration::from_secs(2) };
    let stdout_bytes = out_rx.recv_timeout(grace).unwrap_or_default();
    let stderr_bytes = err_rx.recv_timeout(grace).unwrap_or_default();
    Ok((
        status.code(),
        String::from_utf8_lossy(&stdout_bytes).into_owned(),
        String::from_utf8_lossy(&stderr_bytes).into_owned(),
        timed_out,
    ))
}
