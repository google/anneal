// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Synchronous OCI Distribution v1.1 CAS client (`ghcr.io` / local fake
//! registry),
//! 72-character tag grammar, bounded concurrency (`<= 16`), exponential
//! backoff,
//! size-scaled timeouts, and streaming safe `tar+zstd` rootfs extractor.

pub mod extract;
pub mod oci;
pub mod tags;

use std::path::PathBuf;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use thiserror::Error;

pub use extract::{
    ArchiveCompression, ExtractReport, HashingReader, OCI_ENV_SIDECAR_FILENAME,
    extract_safe_tar_stream, extract_verified_archive_file, extract_verified_archive_stream,
    load_oci_env_for_rootfs, normalize_sha256_digest, oci_env_sidecar_candidates,
    oci_env_sidecar_path, open_regular_nofollow, parse_oci_config_env, sha256_digest_prefixed,
    verify_sha256_bytes, write_oci_env_for_rootfs,
};
pub use oci::{
    DEFAULT_REGISTRY_URL, ENV_REGISTRY_URL, ManifestHead, OCI_EMPTY_CONFIG_MEDIA_TYPE,
    OCI_IMAGE_CONFIG_MEDIA_TYPE, OCI_LAYER_TAR_MEDIA_TYPE, OCI_LAYER_TAR_ZSTD_MEDIA_TYPE,
    OCI_MANIFEST_MEDIA_TYPE, OciClient, OciDescriptor, OciManifest, RegistryConfig,
    SIGSTORE_BUNDLE_V0_3_MEDIA_TYPE, is_retryable_status,
};
pub use tags::{CAS_TAG_LEN, CasTag, CasTagKind};

/// Hard ceiling on concurrent registry HTTP requests (`spec/SPEC.md` §2.1(6)).
pub const MAX_CONCURRENCY: usize = 16;

/// Base HTTP timeout (60s) before size scaling.
pub const BASE_TIMEOUT_SECS: u64 = 60;
/// Additional 1s per 2 MiB of transfer size.
pub const BYTES_PER_EXTRA_TIMEOUT_SEC: u64 = 2 * 1024 * 1024;

#[derive(Debug, Error)]
pub enum CasError {
    #[error("invalid 72-char CAS tag `{tag}`: {reason}")]
    InvalidTag { tag: String, reason: String },

    #[error("invalid sha256 digest `{0}` (expected `sha256:<64-lower-hex>`)")]
    InvalidDigest(String),

    #[error("SHA-256 digest mismatch: expected `{expected}`, actual `{actual}`")]
    DigestMismatch { expected: String, actual: String },

    #[error("OCI artifact not found: `{0}`")]
    NotFound(String),

    #[error("HTTP status {status} during {op}: {body}")]
    HttpStatus {
        op: String,
        status: u16,
        body: String,
    },

    #[error("HTTP transport error during {op}: {detail}")]
    HttpTransport { op: String, detail: String },

    #[error("OCI protocol error: {0}")]
    Protocol(String),

    #[error("zstd decompression failed: {0}")]
    Decompression(String),

    #[error("unsafe tar extraction rejected on entry `{entry}`: {reason}")]
    UnsafeExtraction { entry: String, reason: String },

    #[error("I/O error ({path:?}): {source}")]
    Io {
        path: Option<PathBuf>,
        #[source]
        source: std::io::Error,
    },
}

/// Exponential backoff configuration for HTTP `429`/`500`/`502`/`503`/`504`
/// retries.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RetryPolicy {
    pub max_attempts: u32,
    pub initial_backoff_ms: u64,
    pub max_backoff_ms: u64,
}

impl Default for RetryPolicy {
    fn default() -> Self {
        Self {
            max_attempts: 6,
            initial_backoff_ms: 250,
            max_backoff_ms: 8_000,
        }
    }
}

impl RetryPolicy {
    /// Compute bounded exponential backoff duration for 1-based `attempt`.
    pub fn backoff_for_attempt(&self, attempt: u32, retry_after: Option<Duration>) -> Duration {
        let shift = attempt.saturating_sub(1).min(16);
        let computed_ms = self
            .initial_backoff_ms
            .saturating_mul(1u64 << shift)
            .min(self.max_backoff_ms);
        let computed = Duration::from_millis(computed_ms);
        match retry_after {
            Some(ra) => ra.min(Duration::from_millis(self.max_backoff_ms)).max(computed),
            None => computed,
        }
    }
}

/// Compute size-scaled HTTP transfer timeout: `base 60s + 1s per 2 MiB`.
pub fn scaled_timeout(size_bytes: u64) -> Duration {
    let extra = size_bytes / BYTES_PER_EXTRA_TIMEOUT_SEC;
    Duration::from_secs(BASE_TIMEOUT_SECS.saturating_add(extra))
}

/// Execute `f` over `items` using a bounded synchronous thread pool clamped
/// strictly to `1..=16`.
/// Results preserve input order deterministically.
pub fn parallel_map_bounded<T, R, F>(items: &[T], max_concurrency: usize, f: F) -> Vec<R>
where
    T: Sync,
    R: Send,
    F: Fn(&T) -> R + Sync,
{
    if items.is_empty() {
        return Vec::new();
    }
    let workers = max_concurrency.clamp(1, MAX_CONCURRENCY).min(items.len());
    if workers == 1 {
        return items.iter().map(f).collect();
    }

    let next_idx = AtomicUsize::new(0);
    let results: Mutex<Vec<Option<R>>> = Mutex::new((0..items.len()).map(|_| None).collect());

    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if idx >= items.len() {
                        break;
                    }
                    let val = f(&items[idx]);
                    if let Ok(mut guard) = results.lock() {
                        guard[idx] = Some(val);
                    }
                }
            });
        }
    });

    let mut out = Vec::with_capacity(items.len());
    if let Ok(mut guard) = results.into_inner() {
        for val in guard.drain(..).flatten() {
            out.push(val);
        }
    }
    out
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    #[test]
    fn size_scaled_timeout_matches_spec_formula() {
        assert_eq!(scaled_timeout(0), Duration::from_secs(60));
        assert_eq!(scaled_timeout(2 * 1024 * 1024 - 1), Duration::from_secs(60));
        assert_eq!(scaled_timeout(2 * 1024 * 1024), Duration::from_secs(61));
        assert_eq!(scaled_timeout(200 * 1024 * 1024), Duration::from_secs(160));
    }

    #[test]
    fn retry_backoff_scales_exponentially_and_caps() {
        let policy = RetryPolicy {
            max_attempts: 5,
            initial_backoff_ms: 100,
            max_backoff_ms: 500,
        };
        assert_eq!(policy.backoff_for_attempt(1, None), Duration::from_millis(100));
        assert_eq!(policy.backoff_for_attempt(2, None), Duration::from_millis(200));
        assert_eq!(policy.backoff_for_attempt(3, None), Duration::from_millis(400));
        assert_eq!(policy.backoff_for_attempt(4, None), Duration::from_millis(500));
        assert_eq!(
            policy.backoff_for_attempt(1, Some(Duration::from_secs(10))),
            Duration::from_millis(500)
        );
    }

    #[test]
    fn parallel_map_clamps_concurrency_to_16_and_preserves_order() {
        let active = AtomicUsize::new(0);
        let max_seen = AtomicUsize::new(0);
        let inputs: Vec<usize> = (0..64).collect();
        let outputs = parallel_map_bounded(&inputs, 100, |&x| {
            let cur = active.fetch_add(1, Ordering::SeqCst) + 1;
            max_seen.fetch_max(cur, Ordering::SeqCst);
            std::thread::sleep(Duration::from_millis(2));
            active.fetch_sub(1, Ordering::SeqCst);
            x * 2
        });
        assert_eq!(outputs.len(), 64);
        assert!(max_seen.load(Ordering::SeqCst) <= MAX_CONCURRENCY);
        for (i, &v) in outputs.iter().enumerate() {
            assert_eq!(v, i * 2);
        }
    }
}
