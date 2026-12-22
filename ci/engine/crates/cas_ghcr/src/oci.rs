// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Synchronous OCI Distribution v1.1 HTTP client for GHCR and local test
//! registries.
//!
//! Features:
//! - Configurable registry base URL (default `https://ghcr.io`, overridable via
//!   `ANNEAL_CI_REGISTRY_URL` or explicit `RegistryConfig`).
//! - Bearer token auth + automatic OCI `WWW-Authenticate: Bearer ...` token
//!   exchange.
//! - Exponential backoff retry on HTTP `429`, `500`, `502`, `503`, `504` and
//!   transient I/O errors.
//! - Size-scaled timeouts (`60s + 1s per 2 MiB`).
//! - Strict byte-for-byte `sha256:<64hex>` verification on every blob
//!   read/write.
//! - Bounded thread-pool concurrency (`<= 16`) for batch HEAD/GET/PUT
//!   operations.
//! - Streaming safe rootfs extraction from OCI manifests (`tar+zstd` and `tar`
//!   layers).

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{Read as _, Write as _};
use std::path::Path;
use std::sync::{Mutex, RwLock};
use std::time::Duration;

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64_STD;
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use ureq::{Agent, AgentBuilder, Response};

use crate::extract::{
    ArchiveCompression, ExtractReport, HashingReader, extract_verified_archive_stream,
    normalize_sha256_digest, open_regular_nofollow, parse_oci_config_env, sha256_digest_prefixed,
    verify_sha256_bytes, write_oci_env_for_rootfs,
};
use crate::tags::CasTag;
use crate::{CasError, RetryPolicy, parallel_map_bounded, scaled_timeout};

/// Default OCI registry base URL.
pub const DEFAULT_REGISTRY_URL: &str = "https://ghcr.io";
/// Environment variable overriding the OCI registry base URL.
pub const ENV_REGISTRY_URL: &str = "ANNEAL_CI_REGISTRY_URL";
/// Secondary environment variable alias for local E2E fake GHCR servers.
pub const ENV_GHCR_URL: &str = "ANNEAL_CI_GHCR_URL";

/// Standard OCI image manifest v1 media type.
pub const OCI_MANIFEST_MEDIA_TYPE: &str = "application/vnd.oci.image.manifest.v1+json";
/// Standard OCI image config v1 media type.
pub const OCI_IMAGE_CONFIG_MEDIA_TYPE: &str = "application/vnd.oci.image.config.v1+json";
/// OCI empty config media type (used for artifact/claim manifests).
pub const OCI_EMPTY_CONFIG_MEDIA_TYPE: &str = "application/vnd.oci.empty.v1+json";
/// Zstd-compressed tar rootfs layer media type.
pub const OCI_LAYER_TAR_ZSTD_MEDIA_TYPE: &str = "application/vnd.oci.image.layer.v1.tar+zstd";
/// Uncompressed tar layer media type.
pub const OCI_LAYER_TAR_MEDIA_TYPE: &str = "application/vnd.oci.image.layer.v1.tar";
/// Sigstore DSSE Bundle v0.3 media type.
pub const SIGSTORE_BUNDLE_V0_3_MEDIA_TYPE: &str = "application/vnd.dev.sigstore.bundle.v0.3+json";

/// OCI Distribution v1.1 manifest descriptor.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OciDescriptor {
    #[serde(rename = "mediaType")]
    pub media_type: String,
    pub digest: String,
    pub size: u64,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub annotations: BTreeMap<String, String>,
}

/// OCI Distribution v1.1 Image/Artifact Manifest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OciManifest {
    #[serde(rename = "schemaVersion")]
    pub schema_version: u32,
    #[serde(rename = "mediaType", default = "default_manifest_media_type")]
    pub media_type: String,
    #[serde(rename = "artifactType", default, skip_serializing_if = "Option::is_none")]
    pub artifact_type: Option<String>,
    pub config: OciDescriptor,
    pub layers: Vec<OciDescriptor>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub annotations: BTreeMap<String, String>,
}

fn default_manifest_media_type() -> String {
    OCI_MANIFEST_MEDIA_TYPE.to_string()
}

/// Metadata returned by `HEAD /v2/<repo>/manifests/<ref>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestHead {
    pub digest: Option<String>,
    pub content_length: Option<u64>,
    pub content_type: Option<String>,
}

/// Result entry returned by [`OciClient::batch_get_claims`].
pub type ClaimFetchResult = (CasTag, Result<Option<Vec<u8>>, CasError>);

/// Configuration for [`OciClient`].
#[derive(Debug, Clone)]
pub struct RegistryConfig {
    /// Registry base URL (e.g. `https://ghcr.io` or `http://127.0.0.1:18080`).
    pub base_url: String,
    /// Repository path under `/v2/` (e.g. `google/anneal/ci-cas`).
    pub repository: String,
    /// Optional initial bearer token or GHCR password/PAT for token exchange.
    pub bearer_token: Option<String>,
    /// Retry / exponential backoff parameters.
    pub retry_policy: RetryPolicy,
}

impl RegistryConfig {
    /// Build a registry config for `<repo_slug>/ci-cas`, honoring
    /// `ANNEAL_CI_REGISTRY_URL`
    /// and `ANNEAL_CI_GHCR_URL`.
    pub fn for_repo_slug(repo_slug: &str, bearer_token: Option<String>) -> Self {
        let base_url = std::env::var(ENV_REGISTRY_URL)
            .ok()
            .filter(|v| !v.trim().is_empty())
            .or_else(|| {
                std::env::var(ENV_GHCR_URL)
                    .ok()
                    .filter(|v| !v.trim().is_empty())
            })
            .unwrap_or_else(|| DEFAULT_REGISTRY_URL.to_string());
        Self::with_base_url(base_url, format!("{repo_slug}/ci-cas"), bearer_token)
    }

    pub fn with_base_url(
        base_url: impl Into<String>,
        repository: impl Into<String>,
        bearer_token: Option<String>,
    ) -> Self {
        let base = base_url.into().trim_end_matches('/').to_string();
        let repo = repository.into().trim_matches('/').to_string();
        Self {
            base_url: base,
            repository: repo,
            bearer_token,
            retry_policy: RetryPolicy::default(),
        }
    }
}

/// Required OCI registry permission scope for an HTTP request.
///
/// Ordered strictly monotonically (`Pull < PullPush`) so a slower read thread
/// can never downgrade a cached `pull,push` bearer token back to `pull`-only
/// during concurrent `batch_put_claims` uploads.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum TokenScope {
    Pull = 1,
    PullPush = 2,
}

#[derive(Debug, Clone)]
struct ExchangedToken {
    token: String,
    scope: TokenScope,
}

/// Synchronous OCI Distribution v1.1 client with bounded concurrency and
/// retry/backoff.
pub struct OciClient {
    config: RegistryConfig,
    /// Cached exchanged bearer token (if a 401 WWW-Authenticate exchange
    /// succeeded), tagged with its granted scope (`Pull` vs `PullPush`).
    exchanged_token: RwLock<Option<ExchangedToken>>,
    /// Serializes bearer token exchanges and stale-token invalidation so
    /// concurrent workers share one exchange per scope upgrade and never race
    /// to downgrade `PullPush` -> `Pull`.
    auth_exchange_lock: Mutex<()>,
}

impl OciClient {
    pub fn new(config: RegistryConfig) -> Self {
        Self {
            config,
            exchanged_token: RwLock::new(None),
            auth_exchange_lock: Mutex::new(()),
        }
    }

    pub fn config(&self) -> &RegistryConfig {
        &self.config
    }

    fn build_agent(&self, timeout: Duration) -> Agent {
        AgentBuilder::new()
            .timeout_connect(Duration::from_secs(15))
            .timeout(timeout)
            .build()
    }

    fn is_ghcr_or_github_token(&self) -> bool {
        if self.config.base_url.to_ascii_lowercase().contains("ghcr.io") {
            return true;
        }
        self.config.bearer_token.as_deref().is_some_and(|t| {
            t.starts_with("ghs_") || t.starts_with("ghp_") || t.starts_with("github_pat_")
        })
    }

    /// Returns `(authorization_header, used_exchanged_raw_token)` suitable for
    /// a request needing `required_scope`.
    ///
    /// If the cached exchanged token only grants `Pull` and the caller needs
    /// `PullPush`, returns `(None, None)` so GHCR responds with a clean
    /// `401 WWW-Authenticate: ...scope="...:pull,push"` challenge instead of
    /// `403 DENIED` without `WWW-Authenticate`.
    fn current_auth_header(&self, required_scope: TokenScope) -> (Option<String>, Option<String>) {
        if let Ok(guard) = self.exchanged_token.read()
            && let Some(cached) = guard.as_ref()
        {
            if cached.scope >= required_scope {
                return (
                    Some(format!("Bearer {}", cached.token)),
                    Some(cached.token.clone()),
                );
            }
            return (None, None);
        }
        // Never send a raw GitHub token (`ghs_...`/`ghp_...`) as `Bearer`
        // directly to GHCR `/v2/`;
        // GHCR rejects it with 403 `DENIED: invalid token` instead of issuing a
        // 401 token challenge.
        if self.is_ghcr_or_github_token() {
            return (None, None);
        }
        (
            self.config
                .bearer_token
                .as_ref()
                .map(|t| format!("Bearer {t}")),
            None,
        )
    }

    fn manifest_url(&self, reference: &str) -> String {
        format!(
            "{}/v2/{}/manifests/{}",
            self.config.base_url, self.config.repository, reference
        )
    }

    fn blob_url(&self, digest: &str) -> String {
        format!(
            "{}/v2/{}/blobs/{}",
            self.config.base_url, self.config.repository, digest
        )
    }

    fn blob_uploads_url(&self) -> String {
        format!(
            "{}/v2/{}/blobs/uploads/",
            self.config.base_url, self.config.repository
        )
    }

    /// Execute an HTTP request closure with exponential backoff on retryable
    /// status codes
    /// (`429`, `500`, `502`, `503`, `504`) and automatic OCI Bearer token
    /// exchange on `401`.
    fn execute_with_retry<F>(
        &self,
        op_desc: &str,
        expected_size_bytes: u64,
        required_scope: TokenScope,
        mut send_once: F,
    ) -> Result<Response, CasError>
    where
        F: FnMut(&Agent, Option<&str>) -> Result<Response, Box<ureq::Error>>,
    {
        self.execute_with_retry_fallible(
            op_desc,
            expected_size_bytes,
            required_scope,
            |agent, auth| Ok(send_once(agent, auth)),
        )
    }

    fn execute_with_retry_fallible<F>(
        &self,
        op_desc: &str,
        expected_size_bytes: u64,
        required_scope: TokenScope,
        mut send_once: F,
    ) -> Result<Response, CasError>
    where
        F: FnMut(&Agent, Option<&str>) -> Result<Result<Response, Box<ureq::Error>>, CasError>,
    {
        let timeout = scaled_timeout(expected_size_bytes);
        let agent = self.build_agent(timeout);
        let max_attempts = self.config.retry_policy.max_attempts.max(1);
        let mut did_auth_exchange = false;
        let mut did_invalidate_stale = false;
        let mut attempt: u32 = 1;

        while attempt <= max_attempts {
            let (auth, used_exchanged_tok) = self.current_auth_header(required_scope);
            match send_once(&agent, auth.as_deref())? {
                Ok(resp) => return Ok(resp),
                Err(boxed_err) => match *boxed_err {
                    ureq::Error::Status(code @ (401 | 403), resp)
                        if !did_auth_exchange && resp.header("www-authenticate").is_some() =>
                    {
                        did_auth_exchange = true;
                        let www_auth = resp.header("www-authenticate").unwrap_or("").to_string();
                        let _lock = self
                            .auth_exchange_lock
                            .lock()
                            .unwrap_or_else(|e| e.into_inner());
                        // Single-flight check: another thread may already have
                        // exchanged/upgraded the token while we waited on the
                        // lock.
                        let already_upgraded = self.exchanged_token.read().ok().is_some_and(|g| {
                            g.as_ref().is_some_and(|cur| {
                                cur.scope >= required_scope
                                    && Some(cur.token.as_str()) != used_exchanged_tok.as_deref()
                            })
                        });
                        if already_upgraded {
                            continue;
                        }
                        if let Some((tok, granted_scope)) =
                            self.exchange_bearer_token(&agent, &www_auth, required_scope)?
                        {
                            if let Ok(mut guard) = self.exchanged_token.write() {
                                let should_store = match guard.as_ref() {
                                    None => true,
                                    Some(cur) => {
                                        granted_scope >= cur.scope
                                            || Some(cur.token.as_str())
                                                == used_exchanged_tok.as_deref()
                                    }
                                };
                                if should_store {
                                    *guard = Some(ExchangedToken {
                                        token: tok,
                                        scope: granted_scope,
                                    });
                                }
                            }
                            // Auth token exchange is a standard OCI handshake,
                            // not a retryable failure.
                            continue;
                        }
                        return Err(CasError::HttpStatus {
                            op: op_desc.to_string(),
                            status: code,
                            body: read_error_body(resp),
                        });
                    }
                    ureq::Error::Status(401 | 403, _resp)
                        if !did_invalidate_stale
                            && !did_auth_exchange
                            && used_exchanged_tok.is_some() =>
                    {
                        // Cached exchanged token was rejected without a
                        // `WWW-Authenticate` header (e.g., expired or
                        // scope-insufficient). Invalidate only if the cache
                        // still holds that exact token, then retry once to
                        // obtain a fresh OCI challenge.
                        did_invalidate_stale = true;
                        let _lock = self
                            .auth_exchange_lock
                            .lock()
                            .unwrap_or_else(|e| e.into_inner());
                        if let Ok(mut guard) = self.exchanged_token.write()
                            && guard.as_ref().map(|cur| cur.token.as_str())
                                == used_exchanged_tok.as_deref()
                        {
                            *guard = None;
                        }
                        continue;
                    }
                    ureq::Error::Status(code, resp) => {
                        if is_retryable_status(code) && attempt < max_attempts {
                            let retry_after = resp
                                .header("retry-after")
                                .and_then(|v| v.trim().parse::<u64>().ok())
                                .map(Duration::from_secs);
                            let sleep_dur = self
                                .config
                                .retry_policy
                                .backoff_for_attempt(attempt, retry_after);
                            std::thread::sleep(sleep_dur);
                            attempt += 1;
                            continue;
                        }
                        return Err(CasError::HttpStatus {
                            op: op_desc.to_string(),
                            status: code,
                            body: read_error_body(resp),
                        });
                    }
                    ureq::Error::Transport(err) => {
                        if attempt < max_attempts {
                            let sleep_dur =
                                self.config.retry_policy.backoff_for_attempt(attempt, None);
                            std::thread::sleep(sleep_dur);
                            attempt += 1;
                            continue;
                        }
                        return Err(CasError::HttpTransport {
                            op: op_desc.to_string(),
                            detail: err.to_string(),
                        });
                    }
                },
            }
        }

        Err(CasError::HttpTransport {
            op: op_desc.to_string(),
            detail: "exhausted retry attempts".to_string(),
        })
    }

    fn exchange_bearer_token(
        &self,
        agent: &Agent,
        www_authenticate: &str,
        required_scope: TokenScope,
    ) -> Result<Option<(String, TokenScope)>, CasError> {
        let params = parse_bearer_challenge(www_authenticate);
        let Some(realm) = params.get("realm") else {
            return Ok(None);
        };
        let granted_scope = match scope_grants_push(params.get("scope").map(String::as_str)) {
            Some(true) => TokenScope::PullPush,
            Some(false) => TokenScope::Pull,
            None => required_scope,
        };
        let mut url = realm.clone();
        let mut sep = if url.contains('?') { '&' } else { '?' };
        if let Some(service) = params.get("service") {
            url.push(sep);
            url.push_str("service=");
            url.push_str(service);
            sep = '&';
        }
        if let Some(scope) = params.get("scope") {
            url.push(sep);
            url.push_str("scope=");
            url.push_str(scope);
        }

        let mut req = agent.get(&url);
        if let Some(tok) = &self.config.bearer_token {
            if realm.to_ascii_lowercase().contains("ghcr.io") || self.is_ghcr_or_github_token() {
                let basic = BASE64_STD.encode(format!("x-access-token:{tok}"));
                req = req.set("Authorization", &format!("Basic {basic}"));
            } else {
                req = req.set("Authorization", &format!("Bearer {tok}"));
            }
        }

        let resp = match req.call() {
            Ok(r) => r,
            Err(ureq::Error::Status(code, r)) => {
                return Err(CasError::HttpStatus {
                    op: format!("bearer token exchange {url}"),
                    status: code,
                    body: read_error_body(r),
                });
            }
            Err(ureq::Error::Transport(e)) => {
                return Err(CasError::HttpTransport {
                    op: format!("bearer token exchange {url}"),
                    detail: e.to_string(),
                });
            }
        };

        #[derive(Deserialize)]
        struct TokenResponse {
            token: Option<String>,
            access_token: Option<String>,
        }

        let body: TokenResponse = resp
            .into_json()
            .map_err(|e| CasError::Protocol(format!("malformed bearer token JSON: {e}")))?;
        Ok(body.token.or(body.access_token).map(|t| (t, granted_scope)))
    }

    /// `HEAD /v2/<repo>/manifests/<reference>`. Returns `Ok(None)` on HTTP 404.
    pub fn head_manifest(&self, reference: &str) -> Result<Option<ManifestHead>, CasError> {
        let url = self.manifest_url(reference);
        let res = self.execute_with_retry(
            &format!("HEAD manifest {reference}"),
            0,
            TokenScope::Pull,
            |agent, auth| {
            let mut req = agent
                .head(&url)
                .set("Accept", OCI_MANIFEST_MEDIA_TYPE);
            if let Some(a) = auth {
                req = req.set("Authorization", a);
            }
            req.call().map_err(Box::new)
        });

        match res {
            Ok(resp) => {
                let digest = resp
                    .header("docker-content-digest")
                    .map(ToString::to_string);
                let content_length = resp
                    .header("content-length")
                    .and_then(|v| v.parse::<u64>().ok());
                let content_type = resp.header("content-type").map(ToString::to_string);
                Ok(Some(ManifestHead {
                    digest,
                    content_length,
                    content_type,
                }))
            }
            Err(CasError::HttpStatus { status: 404, .. }) => Ok(None),
            Err(e) => Err(e),
        }
    }

    /// `GET /v2/<repo>/manifests/<reference>`. Returns `Ok(None)` on HTTP 404.
    ///
    /// If `reference` is a `sha256:<64hex>` digest, verifies the downloaded
    /// manifest bytes
    /// strictly against that digest before parsing.
    pub fn get_manifest(
        &self,
        reference: &str,
    ) -> Result<Option<(OciManifest, String)>, CasError> {
        let url = self.manifest_url(reference);
        let res = self.execute_with_retry(
            &format!("GET manifest {reference}"),
            0,
            TokenScope::Pull,
            |agent, auth| {
            let mut req = agent
                .get(&url)
                .set("Accept", OCI_MANIFEST_MEDIA_TYPE);
            if let Some(a) = auth {
                req = req.set("Authorization", a);
            }
            req.call().map_err(Box::new)
        });

        let resp = match res {
            Ok(r) => r,
            Err(CasError::HttpStatus { status: 404, .. }) => return Ok(None),
            Err(e) => return Err(e),
        };

        let mut bytes = Vec::new();
        resp.into_reader()
            .take(16 * 1024 * 1024)
            .read_to_end(&mut bytes)
            .map_err(|source| CasError::Io { path: None, source })?;

        let actual_digest = if reference.starts_with("sha256:") {
            verify_sha256_bytes(&bytes, reference)?
        } else {
            sha256_digest_prefixed(&bytes)
        };

        let manifest: OciManifest = serde_json::from_slice(&bytes)
            .map_err(|e| CasError::Protocol(format!("invalid OCI manifest JSON: {e}")))?;
        Ok(Some((manifest, actual_digest)))
    }

    /// `PUT /v2/<repo>/manifests/<reference>`. Returns the manifest
    /// `sha256:<64hex>` digest.
    pub fn put_manifest(
        &self,
        reference: &str,
        manifest: &OciManifest,
    ) -> Result<String, CasError> {
        let bytes = serde_json::to_vec(manifest)
            .map_err(|e| CasError::Protocol(format!("failed to serialize OCI manifest: {e}")))?;
        let digest = sha256_digest_prefixed(&bytes);
        let url = self.manifest_url(reference);

        let _resp = self.execute_with_retry(
            &format!("PUT manifest {reference}"),
            bytes.len() as u64,
            TokenScope::PullPush,
            |agent, auth| {
                let mut req = agent
                    .put(&url)
                    .set("Content-Type", OCI_MANIFEST_MEDIA_TYPE);
                if let Some(a) = auth {
                    req = req.set("Authorization", a);
                }
                req.send_bytes(&bytes).map_err(Box::new)
            },
        )?;

        Ok(digest)
    }

    /// `HEAD /v2/<repo>/blobs/<digest>`.
    pub fn blob_exists(&self, digest: &str) -> Result<bool, CasError> {
        let norm = normalize_sha256_digest(digest)?;
        let url = self.blob_url(&norm);
        let res = self.execute_with_retry(
            &format!("HEAD blob {norm}"),
            0,
            TokenScope::Pull,
            |agent, auth| {
            let mut req = agent.head(&url);
            if let Some(a) = auth {
                req = req.set("Authorization", a);
            }
            req.call().map_err(Box::new)
        });
        match res {
            Ok(_) => Ok(true),
            Err(CasError::HttpStatus { status: 404, .. }) => Ok(false),
            Err(e) => Err(e),
        }
    }

    /// `GET /v2/<repo>/blobs/<digest>` with mandatory byte-for-byte SHA-256
    /// verification.
    pub fn get_blob_bytes(&self, digest: &str, expected_size_bytes: u64) -> Result<Vec<u8>, CasError> {
        let norm = normalize_sha256_digest(digest)?;
        let url = self.blob_url(&norm);
        let resp = self.execute_with_retry(
            &format!("GET blob {norm}"),
            expected_size_bytes,
            TokenScope::Pull,
            |agent, auth| {
                let mut req = agent.get(&url);
                if let Some(a) = auth {
                    req = req.set("Authorization", a);
                }
                req.call().map_err(Box::new)
            },
        )?;

        let mut bytes = Vec::new();
        resp.into_reader()
            .read_to_end(&mut bytes)
            .map_err(|source| CasError::Io { path: None, source })?;
        verify_sha256_bytes(&bytes, &norm)?;
        Ok(bytes)
    }

    fn initiate_blob_upload(&self, digest: &str) -> Result<String, CasError> {
        let init_url = self.blob_uploads_url();
        let init_resp = self.execute_with_retry(
            &format!("POST blob upload init {digest}"),
            0,
            TokenScope::PullPush,
            |agent, auth| {
                let mut req = agent.post(&init_url);
                if let Some(a) = auth {
                    req = req.set("Authorization", a);
                }
                req.call().map_err(Box::new)
            },
        )?;
        let location = init_resp
            .header("location")
            .ok_or_else(|| {
                CasError::Protocol(
                    "blob upload init response missing `Location` header".to_string(),
                )
            })?
            .to_string();
        Ok(resolve_upload_location(
            &self.config.base_url,
            &location,
            digest,
        ))
    }

    /// Execute a two-step OCI blob upload (`POST /blobs/uploads/` followed by
    /// `PUT ?digest=...`), re-initiating a fresh upload session if GHCR drops
    /// the ephemeral upload UUID with `404 BLOB_UPLOAD_UNKNOWN`.
    fn upload_blob_with_session_retry<F>(
        &self,
        digest: &str,
        mut put_once: F,
    ) -> Result<(), CasError>
    where
        F: FnMut(&str) -> Result<(), CasError>,
    {
        let max_sessions = self.config.retry_policy.max_attempts.max(1);
        for session_attempt in 1..=max_sessions {
            let upload_url = self.initiate_blob_upload(digest)?;
            match put_once(&upload_url) {
                Ok(()) => return Ok(()),
                Err(CasError::HttpStatus {
                    status: 404,
                    ref body,
                    ..
                }) if body.contains("BLOB_UPLOAD_UNKNOWN") && session_attempt < max_sessions => {
                    // Check existence first in case a prior PUT committed right
                    // before a dropped connection consumed the upload UUID.
                    if self.blob_exists(digest)? {
                        return Ok(());
                    }
                    let sleep_dur = self
                        .config
                        .retry_policy
                        .backoff_for_attempt(session_attempt, None);
                    std::thread::sleep(sleep_dur);
                }
                Err(e) => return Err(e),
            }
        }
        Err(CasError::HttpTransport {
            op: format!("PUT blob {digest}"),
            detail: "exhausted blob upload session retries".to_string(),
        })
    }

    /// Upload an OCI blob via standard Distribution v1.1 `POST /blobs/uploads/`
    /// and `PUT ?digest=...`.
    /// Skips upload if `HEAD /blobs/<digest>` already returns 200.
    pub fn put_blob_bytes(&self, bytes: &[u8]) -> Result<String, CasError> {
        let digest = sha256_digest_prefixed(bytes);
        if self.blob_exists(&digest)? {
            return Ok(digest);
        }

        self.upload_blob_with_session_retry(&digest, |upload_url| {
            let _put_resp = self.execute_with_retry(
                &format!("PUT blob {digest}"),
                bytes.len() as u64,
                TokenScope::PullPush,
                |agent, auth| {
                    let mut req = agent
                        .put(upload_url)
                        .set("Content-Type", "application/octet-stream");
                    if let Some(a) = auth {
                        req = req.set("Authorization", a);
                    }
                    req.send_bytes(bytes).map_err(Box::new)
                },
            )?;
            Ok(())
        })?;

        Ok(digest)
    }

    /// Stream a regular file on disk (`O_NOFOLLOW`, `S_ISREG`) to the OCI
    /// registry via `POST /blobs/uploads/` and `PUT ?digest=...` without
    /// buffering the entire file in memory. Skips upload if
    /// `HEAD /blobs/<digest>` already returns 200.
    pub fn put_blob_file(
        &self,
        path: &Path,
        expected_sha256: Option<&str>,
    ) -> Result<(String, u64), CasError> {
        let hash_file = open_regular_nofollow(path)?;
        let (digest, size_bytes) = HashingReader::new(hash_file)
            .finish_and_drain()
            .map_err(|source| CasError::Io {
                path: Some(path.to_path_buf()),
                source,
            })?;
        if let Some(exp) = expected_sha256 {
            let norm = normalize_sha256_digest(exp)?;
            if digest != norm {
                return Err(CasError::DigestMismatch {
                    expected: norm,
                    actual: digest,
                });
            }
        }
        if self.blob_exists(&digest)? {
            return Ok((digest, size_bytes));
        }

        let size_hdr = size_bytes.to_string();
        self.upload_blob_with_session_retry(&digest, |upload_url| {
            let _put_resp = self.execute_with_retry_fallible(
                &format!("PUT blob file {digest}"),
                size_bytes,
                TokenScope::PullPush,
                |agent, auth| {
                    let file = open_regular_nofollow(path)?;
                    let mut req = agent
                        .put(upload_url)
                        .set("Content-Type", "application/octet-stream")
                        .set("Content-Length", &size_hdr);
                    if let Some(a) = auth {
                        req = req.set("Authorization", a);
                    }
                    Ok(req.send(file).map_err(Box::new))
                },
            )?;
            Ok(())
        })?;

        Ok((digest, size_bytes))
    }

    /// Upload a signed Sigstore `Bundle0_3` JSON claim manifest at a validated
    /// 72-char `CasTag`.
    pub fn put_sigstore_claim(&self, tag: &CasTag, bundle_json: &[u8]) -> Result<String, CasError> {
        let empty_cfg = b"{}";
        let cfg_digest = self.put_blob_bytes(empty_cfg)?;
        let bundle_digest = self.put_blob_bytes(bundle_json)?;

        let manifest = OciManifest {
            schema_version: 2,
            media_type: OCI_MANIFEST_MEDIA_TYPE.to_string(),
            artifact_type: Some(SIGSTORE_BUNDLE_V0_3_MEDIA_TYPE.to_string()),
            config: OciDescriptor {
                media_type: OCI_EMPTY_CONFIG_MEDIA_TYPE.to_string(),
                digest: cfg_digest,
                size: empty_cfg.len() as u64,
                annotations: BTreeMap::new(),
            },
            layers: vec![OciDescriptor {
                media_type: SIGSTORE_BUNDLE_V0_3_MEDIA_TYPE.to_string(),
                digest: bundle_digest,
                size: bundle_json.len() as u64,
                annotations: BTreeMap::new(),
            }],
            annotations: BTreeMap::new(),
        };

        self.put_manifest(tag.as_str(), &manifest)
    }

    /// Fetch and SHA-256 verify a Sigstore `Bundle0_3` JSON claim manifest at
    /// `tag`.
    /// Returns `Ok(None)` when the tag is absent (404).
    pub fn get_sigstore_claim(&self, tag: &CasTag) -> Result<Option<Vec<u8>>, CasError> {
        let Some((manifest, _manifest_digest)) = self.get_manifest(tag.as_str())? else {
            return Ok(None);
        };
        let layer = manifest
            .layers
            .iter()
            .find(|l| l.media_type == SIGSTORE_BUNDLE_V0_3_MEDIA_TYPE)
            .or_else(|| manifest.layers.first())
            .ok_or_else(|| {
                CasError::Protocol(format!("claim manifest `{tag}` contains zero layers"))
            })?;
        let bytes = self.get_blob_bytes(&layer.digest, layer.size)?;
        Ok(Some(bytes))
    }

    /// Upload a `tar+zstd` OCI artifact/rootfs manifest at `tag`.
    pub fn put_tar_zstd_artifact(
        &self,
        tag: &CasTag,
        tar_zstd_bytes: &[u8],
    ) -> Result<String, CasError> {
        let empty_cfg = b"{}";
        let cfg_digest = self.put_blob_bytes(empty_cfg)?;
        let layer_digest = self.put_blob_bytes(tar_zstd_bytes)?;

        let manifest = OciManifest {
            schema_version: 2,
            media_type: OCI_MANIFEST_MEDIA_TYPE.to_string(),
            artifact_type: None,
            config: OciDescriptor {
                media_type: OCI_EMPTY_CONFIG_MEDIA_TYPE.to_string(),
                digest: cfg_digest,
                size: empty_cfg.len() as u64,
                annotations: BTreeMap::new(),
            },
            layers: vec![OciDescriptor {
                media_type: OCI_LAYER_TAR_ZSTD_MEDIA_TYPE.to_string(),
                digest: layer_digest,
                size: tar_zstd_bytes.len() as u64,
                annotations: BTreeMap::new(),
            }],
            annotations: BTreeMap::new(),
        };

        self.put_manifest(tag.as_str(), &manifest)
    }

    /// Stream a `tar+zstd` archive file on disk to GHCR as an OCI artifact
    /// manifest at `tag` without loading the archive into RAM.
    pub fn put_tar_zstd_artifact_file(
        &self,
        tag: &CasTag,
        path: &Path,
        expected_sha256: Option<&str>,
    ) -> Result<String, CasError> {
        let empty_cfg = b"{}";
        let cfg_digest = self.put_blob_bytes(empty_cfg)?;
        let (layer_digest, size_bytes) = self.put_blob_file(path, expected_sha256)?;

        let manifest = OciManifest {
            schema_version: 2,
            media_type: OCI_MANIFEST_MEDIA_TYPE.to_string(),
            artifact_type: None,
            config: OciDescriptor {
                media_type: OCI_EMPTY_CONFIG_MEDIA_TYPE.to_string(),
                digest: cfg_digest,
                size: empty_cfg.len() as u64,
                annotations: BTreeMap::new(),
            },
            layers: vec![OciDescriptor {
                media_type: OCI_LAYER_TAR_ZSTD_MEDIA_TYPE.to_string(),
                digest: layer_digest,
                size: size_bytes,
                annotations: BTreeMap::new(),
            }],
            annotations: BTreeMap::new(),
        };

        self.put_manifest(tag.as_str(), &manifest)
    }

    /// Stream a single-layer `tar+zstd` OCI artifact manifest directly to
    /// `dest_path`, verifying exact byte-for-byte SHA-256 and enforcing
    /// `max_bytes` before atomically committing `dest_path`.
    pub fn download_single_tar_zstd_layer_to_file(
        &self,
        reference: &str,
        dest_path: &Path,
        max_bytes: u64,
    ) -> Result<(u64, String), CasError> {
        let Some((manifest, _digest)) = self.get_manifest(reference)? else {
            return Err(CasError::NotFound(reference.to_string()));
        };
        if manifest.layers.len() != 1 {
            return Err(CasError::Protocol(format!(
                "OCI artifact manifest `{reference}` expected 1 layer, found {}",
                manifest.layers.len()
            )));
        }
        let layer = &manifest.layers[0];
        if layer.media_type != OCI_LAYER_TAR_ZSTD_MEDIA_TYPE && !layer.media_type.ends_with("+zstd")
        {
            return Err(CasError::Protocol(format!(
                "unsupported artifact layer mediaType `{}` (expected tar+zstd)",
                layer.media_type
            )));
        }
        if layer.size > max_bytes {
            return Err(CasError::Protocol(format!(
                "OCI artifact `{reference}` size ({} bytes) exceeds cap ({max_bytes} bytes)",
                layer.size
            )));
        }
        let norm_digest = normalize_sha256_digest(&layer.digest)?;
        let url = self.blob_url(&norm_digest);
        let resp = self.execute_with_retry(
            &format!("GET artifact layer {norm_digest}"),
            layer.size,
            TokenScope::Pull,
            |agent, auth| {
                let mut req = agent.get(&url);
                if let Some(a) = auth {
                    req = req.set("Authorization", a);
                }
                req.call().map_err(Box::new)
            },
        )?;

        if let Some(parent) = dest_path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent).map_err(|source| CasError::Io {
                path: Some(parent.to_path_buf()),
                source,
            })?;
        }
        let mut part_name = dest_path
            .file_name()
            .unwrap_or_else(|| std::ffi::OsStr::new("artifact"))
            .to_os_string();
        part_name.push(".part");
        let part_path = dest_path.with_file_name(part_name);
        if part_path.exists() {
            let _ = fs::remove_file(&part_path);
        }

        let stream_res = (|| -> Result<(u64, String), CasError> {
            let mut out = File::create(&part_path).map_err(|source| CasError::Io {
                path: Some(part_path.clone()),
                source,
            })?;
            let mut reader = resp.into_reader();
            let mut hasher = Sha256::new();
            let mut buf = [0u8; 64 * 1024];
            let mut total: u64 = 0;
            loop {
                let n = reader.read(&mut buf).map_err(|source| CasError::Io {
                    path: Some(part_path.clone()),
                    source,
                })?;
                if n == 0 {
                    break;
                }
                total = total.saturating_add(n as u64);
                if total > max_bytes {
                    return Err(CasError::Protocol(format!(
                        "OCI artifact `{reference}` stream exceeded cap ({max_bytes} bytes)"
                    )));
                }
                hasher.update(&buf[..n]);
                out.write_all(&buf[..n]).map_err(|source| CasError::Io {
                    path: Some(part_path.clone()),
                    source,
                })?;
            }
            out.flush().map_err(|source| CasError::Io {
                path: Some(part_path.clone()),
                source,
            })?;
            let actual_digest =
                format!("sha256:{}", anneal_ci_model::hex_encode(&hasher.finalize()));
            if actual_digest != norm_digest {
                return Err(CasError::DigestMismatch {
                    expected: norm_digest,
                    actual: actual_digest,
                });
            }
            Ok((total, actual_digest))
        })();

        match stream_res {
            Ok(pair) => {
                fs::rename(&part_path, dest_path).map_err(|source| CasError::Io {
                    path: Some(dest_path.to_path_buf()),
                    source,
                })?;
                Ok(pair)
            }
            Err(err) => {
                let _ = fs::remove_file(&part_path);
                Err(err)
            }
        }
    }

    /// Upload an OCI image manifest with an explicit OCI `config` JSON blob
    /// (carrying `config.Env`)
    /// and a `tar+zstd` rootfs layer at `tag`.
    pub fn put_oci_image_zstd(
        &self,
        tag: &CasTag,
        config_json: &[u8],
        tar_zstd_bytes: &[u8],
    ) -> Result<String, CasError> {
        let cfg_digest = self.put_blob_bytes(config_json)?;
        let layer_digest = self.put_blob_bytes(tar_zstd_bytes)?;

        let manifest = OciManifest {
            schema_version: 2,
            media_type: OCI_MANIFEST_MEDIA_TYPE.to_string(),
            artifact_type: None,
            config: OciDescriptor {
                media_type: OCI_IMAGE_CONFIG_MEDIA_TYPE.to_string(),
                digest: cfg_digest,
                size: config_json.len() as u64,
                annotations: BTreeMap::new(),
            },
            layers: vec![OciDescriptor {
                media_type: OCI_LAYER_TAR_ZSTD_MEDIA_TYPE.to_string(),
                digest: layer_digest,
                size: tar_zstd_bytes.len() as u64,
                annotations: BTreeMap::new(),
            }],
            annotations: BTreeMap::new(),
        };

        self.put_manifest(tag.as_str(), &manifest)
    }

    /// Streaming safe rootfs extractor:
    /// Downloads OCI manifest -> verifies every layer's declared
    /// `sha256:<64hex>` digest ->
    /// streams `HTTP -> SHA-256 -> zstd/tar -> safe tar extraction` into a
    /// staging dir ->
    /// commits verified rootfs into `dest_dir`, and extracts optional OCI image
    /// `config.Env`
    /// into an `oci-env.json` sidecar alongside `dest_dir`.
    pub fn extract_rootfs_from_manifest(
        &self,
        reference: &str,
        dest_dir: &Path,
    ) -> Result<ExtractReport, CasError> {
        let Some((manifest, _digest)) = self.get_manifest(reference)? else {
            return Err(CasError::NotFound(reference.to_string()));
        };
        if manifest.layers.is_empty() {
            return Err(CasError::Protocol(format!(
                "OCI rootfs manifest `{reference}` contains zero layers"
            )));
        }

        let mut total = ExtractReport {
            files_extracted: 0,
            dirs_extracted: 0,
            symlinks_extracted: 0,
            hardlinks_extracted: 0,
            bytes_extracted: 0,
            verified_sha256: None,
            oci_env: BTreeMap::new(),
        };

        for layer in &manifest.layers {
            let norm_digest = normalize_sha256_digest(&layer.digest)?;
            let compression = if layer.media_type == OCI_LAYER_TAR_ZSTD_MEDIA_TYPE
                || layer.media_type.ends_with("+zstd")
            {
                ArchiveCompression::Zstd
            } else if layer.media_type == OCI_LAYER_TAR_MEDIA_TYPE
                || layer.media_type.ends_with(".tar")
            {
                ArchiveCompression::None
            } else {
                return Err(CasError::Protocol(format!(
                    "unsupported rootfs layer mediaType `{}` (expected tar+zstd or tar)",
                    layer.media_type
                )));
            };

            let url = self.blob_url(&norm_digest);
            let resp = self.execute_with_retry(
                &format!("GET rootfs layer {norm_digest}"),
                layer.size,
                TokenScope::Pull,
                |agent, auth| {
                    let mut req = agent.get(&url);
                    if let Some(a) = auth {
                        req = req.set("Authorization", a);
                    }
                    req.call().map_err(Box::new)
                },
            )?;

            let layer_report = extract_verified_archive_stream(
                resp.into_reader(),
                &norm_digest,
                compression,
                dest_dir,
            )?;
            total.files_extracted += layer_report.files_extracted;
            total.dirs_extracted += layer_report.dirs_extracted;
            total.symlinks_extracted += layer_report.symlinks_extracted;
            total.hardlinks_extracted += layer_report.hardlinks_extracted;
            total.bytes_extracted = total
                .bytes_extracted
                .saturating_add(layer_report.bytes_extracted);
            total.verified_sha256 = layer_report.verified_sha256;
        }

        // Extract optional OCI image config (`config.Env`) into `oci-env.json`
        // alongside rootfs.
        if manifest.config.media_type != OCI_EMPTY_CONFIG_MEDIA_TYPE
            && manifest.config.size > 0
            && !manifest.config.digest.is_empty()
        {
            let cfg_bytes = self.get_blob_bytes(&manifest.config.digest, manifest.config.size)?;
            let oci_env = parse_oci_config_env(&cfg_bytes)?;
            if !oci_env.is_empty() {
                write_oci_env_for_rootfs(dest_dir, &oci_env)?;
                total.oci_env = oci_env;
            }
        }

        Ok(total)
    }

    /// Bounded-parallel (`<= 16`) manifest existence lookup for `plan`.
    pub fn batch_head_manifests(
        &self,
        tags: &[CasTag],
        max_concurrency: usize,
    ) -> Vec<(CasTag, Result<Option<ManifestHead>, CasError>)> {
        parallel_map_bounded(tags, max_concurrency, |tag| {
            (tag.clone(), self.head_manifest(tag.as_str()))
        })
    }

    /// Bounded-parallel (`<= 16`) Sigstore claim fetch for `plan`.
    pub fn batch_get_claims(
        &self,
        tags: &[CasTag],
        max_concurrency: usize,
    ) -> Vec<ClaimFetchResult> {
        parallel_map_bounded(tags, max_concurrency, |tag| {
            (tag.clone(), self.get_sigstore_claim(tag))
        })
    }

    /// Bounded-parallel (`<= 16`) Sigstore claim upload for `publish-receipts`.
    pub fn batch_put_claims(
        &self,
        items: &[(CasTag, Vec<u8>)],
        max_concurrency: usize,
    ) -> Vec<(CasTag, Result<String, CasError>)> {
        parallel_map_bounded(items, max_concurrency, |(tag, bundle)| {
            (tag.clone(), self.put_sigstore_claim(tag, bundle))
        })
    }
}

/// Returns true for HTTP status codes requiring exponential backoff retry.
pub fn is_retryable_status(status: u16) -> bool {
    matches!(status, 429 | 500 | 502 | 503 | 504)
}

fn read_error_body(resp: Response) -> String {
    let mut s = String::new();
    let _ = resp.into_reader().take(4096).read_to_string(&mut s);
    s.trim().to_string()
}

fn resolve_upload_location(base_url: &str, location: &str, digest: &str) -> String {
    let full = if location.starts_with("http://") || location.starts_with("https://") {
        location.to_string()
    } else if location.starts_with('/') {
        format!("{}{location}", base_url.trim_end_matches('/'))
    } else {
        format!("{}/{location}", base_url.trim_end_matches('/'))
    };
    let sep = if full.contains('?') { '&' } else { '?' };
    format!("{full}{sep}digest={digest}")
}

/// Determine whether an OCI Bearer `scope` string grants `push` (or `*`).
///
/// Returns `None` if `scope` is absent or empty so callers can fall back to the
/// scope of the triggering request.
fn scope_grants_push(scope: Option<&str>) -> Option<bool> {
    let raw = scope?.trim();
    if raw.is_empty() {
        return None;
    }
    let has_push = raw.split_whitespace().any(|entry| {
        entry
            .rsplit_once(':')
            .map(|(_, actions)| actions)
            .unwrap_or(entry)
            .split(',')
            .any(|act| {
                let a = act.trim();
                a.eq_ignore_ascii_case("push") || a == "*"
            })
    });
    Some(has_push)
}

/// Parse `WWW-Authenticate: Bearer realm="...",service="...",scope="..."` using
/// quote-aware
/// RFC 7235 splitting so commas inside quoted values (e.g.
/// `scope="repository:o/r:pull,push"`)
/// are preserved intact.
fn parse_bearer_challenge(header: &str) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    let rest = header
        .trim()
        .strip_prefix("Bearer ")
        .or_else(|| header.trim().strip_prefix("bearer "))
        .unwrap_or("");
    let mut parts = Vec::new();
    let mut current = String::new();
    let mut in_quotes = false;
    let mut escaped = false;
    for ch in rest.chars() {
        if escaped {
            current.push(ch);
            escaped = false;
            continue;
        }
        match ch {
            '\\' if in_quotes => {
                escaped = true;
            }
            '"' => {
                in_quotes = !in_quotes;
                current.push(ch);
            }
            ',' if !in_quotes => {
                parts.push(std::mem::take(&mut current));
            }
            _ => current.push(ch),
        }
    }
    if !current.is_empty() {
        parts.push(current);
    }
    for part in parts {
        let part = part.trim();
        if let Some((k, v)) = part.split_once('=') {
            let key = k.trim().to_ascii_lowercase();
            let val = v.trim().trim_matches('"').to_string();
            map.insert(key, val);
        }
    }
    map
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use std::io::{BufRead as _, BufReader};
    use std::net::TcpListener;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// Minimal synchronous fake-GHCR OCI Distribution v1.1 HTTP server for
    /// unit/E2E tests.
    struct FakeRegistry {
        base_url: String,
        blobs: Arc<RwLock<BTreeMap<String, Vec<u8>>>>,
        _manifests: Arc<RwLock<BTreeMap<String, Vec<u8>>>>,
        _fail_first_n: Arc<AtomicUsize>,
        request_count: Arc<AtomicUsize>,
    }

    impl FakeRegistry {
        fn start(fail_first_n: usize) -> Self {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            let blobs = Arc::new(RwLock::new(BTreeMap::new()));
            let manifests = Arc::new(RwLock::new(BTreeMap::new()));
            let fail_cnt = Arc::new(AtomicUsize::new(fail_first_n));
            let req_cnt = Arc::new(AtomicUsize::new(0));

            let b = Arc::clone(&blobs);
            let m = Arc::clone(&manifests);
            let f = Arc::clone(&fail_cnt);
            let rc = Arc::clone(&req_cnt);

            std::thread::spawn(move || {
                for stream in listener.incoming().flatten() {
                    let b = Arc::clone(&b);
                    let m = Arc::clone(&m);
                    let f = Arc::clone(&f);
                    let rc = Arc::clone(&rc);
                    std::thread::spawn(move || {
                        handle_conn(stream, &b, &m, &f, &rc);
                    });
                }
            });

            Self {
                base_url: format!("http://{addr}"),
                blobs,
                _manifests: manifests,
                _fail_first_n: fail_cnt,
                request_count: req_cnt,
            }
        }
    }

    fn handle_conn(
        mut stream: std::net::TcpStream,
        blobs: &RwLock<BTreeMap<String, Vec<u8>>>,
        manifests: &RwLock<BTreeMap<String, Vec<u8>>>,
        fail_first_n: &AtomicUsize,
        req_cnt: &AtomicUsize,
    ) {
        let mut reader = BufReader::new(stream.try_clone().unwrap());
        let mut req_line = String::new();
        if reader.read_line(&mut req_line).unwrap_or(0) == 0 {
            return;
        }
        let parts: Vec<&str> = req_line.split_whitespace().collect();
        if parts.len() < 2 {
            return;
        }
        let method = parts[0];
        let target = parts[1];

        let mut content_len = 0usize;
        loop {
            let mut line = String::new();
            if reader.read_line(&mut line).unwrap_or(0) == 0 {
                break;
            }
            if line == "\r\n" || line == "\n" {
                break;
            }
            if let Some((k, v)) = line.split_once(':')
                && k.trim().eq_ignore_ascii_case("content-length")
            {
                content_len = v.trim().parse().unwrap_or(0);
            }
        }

        let mut body = vec![0u8; content_len];
        if content_len > 0 {
            let _ = reader.read_exact(&mut body);
        }

        req_cnt.fetch_add(1, Ordering::SeqCst);

        // Inject transient HTTP 503 for retry tests.
        let prev = fail_first_n.load(Ordering::SeqCst);
        if prev > 0
            && fail_first_n
                .compare_exchange(prev, prev - 1, Ordering::SeqCst, Ordering::SeqCst)
                .is_ok()
        {
            let resp = "HTTP/1.1 503 Service Unavailable\r\nContent-Length: 9\r\nConnection: close\r\n\r\ntransient";
            let _ = stream.write_all(resp.as_bytes());
            return;
        }

        let (path, query) = target.split_once('?').unwrap_or((target, ""));

        if method == "POST" && path.ends_with("/blobs/uploads/") {
            let loc = path.trim_end_matches('/').to_string() + "/uuid-1";
            let resp = format!(
                "HTTP/1.1 202 Accepted\r\nLocation: {loc}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
            );
            let _ = stream.write_all(resp.as_bytes());
            return;
        }

        if method == "PUT" && path.contains("/blobs/uploads/") {
            let digest = query
                .split('&')
                .find_map(|p| p.strip_prefix("digest="))
                .unwrap_or("")
                .to_string();
            blobs.write().unwrap().insert(digest.clone(), body);
            let resp = format!(
                "HTTP/1.1 201 Created\r\nDocker-Content-Digest: {digest}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
            );
            let _ = stream.write_all(resp.as_bytes());
            return;
        }

        if let Some(idx) = path.find("/blobs/") {
            let digest = &path[idx + "/blobs/".len()..];
            let map = blobs.read().unwrap();
            if let Some(data) = map.get(digest) {
                let hdr = format!(
                    "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nDocker-Content-Digest: {digest}\r\nConnection: close\r\n\r\n",
                    data.len()
                );
                let _ = stream.write_all(hdr.as_bytes());
                if method != "HEAD" {
                    let _ = stream.write_all(data);
                }
            } else {
                let _ = stream.write_all(
                    b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                );
            }
            return;
        }

        if let Some(idx) = path.find("/manifests/") {
            let reference = &path[idx + "/manifests/".len()..];
            if method == "PUT" {
                let dig = sha256_digest_prefixed(&body);
                let mut map = manifests.write().unwrap();
                map.insert(reference.to_string(), body.clone());
                map.insert(dig.clone(), body);
                let resp = format!(
                    "HTTP/1.1 201 Created\r\nDocker-Content-Digest: {dig}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                );
                let _ = stream.write_all(resp.as_bytes());
                return;
            }
            let map = manifests.read().unwrap();
            if let Some(data) = map.get(reference) {
                let dig = sha256_digest_prefixed(data);
                let hdr = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: {OCI_MANIFEST_MEDIA_TYPE}\r\nContent-Length: {}\r\nDocker-Content-Digest: {dig}\r\nConnection: close\r\n\r\n",
                    data.len()
                );
                let _ = stream.write_all(hdr.as_bytes());
                if method != "HEAD" {
                    let _ = stream.write_all(data);
                }
            } else {
                let _ = stream.write_all(
                    b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                );
            }
            return;
        }

        let _ = stream.write_all(
            b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
        );
    }

    #[test]
    fn roundtrip_sigstore_claim_and_retry_on_503() {
        let reg = FakeRegistry::start(2);
        let mut cfg = RegistryConfig::with_base_url(&reg.base_url, "google/anneal/ci-cas", None);
        cfg.retry_policy = RetryPolicy {
            max_attempts: 4,
            initial_backoff_ms: 5,
            max_backoff_ms: 20,
        };
        let client = OciClient::new(cfg);

        let tag = CasTag::parse(format!("asha256-{}", "a".repeat(64))).unwrap();
        let payload = br#"{"mediaType":"application/vnd.dev.sigstore.bundle.v0.3+json"}"#;

        let manifest_digest = client.put_sigstore_claim(&tag, payload).unwrap();
        assert!(manifest_digest.starts_with("sha256:"));
        assert!(reg.request_count.load(Ordering::SeqCst) >= 3);

        let head = client.head_manifest(tag.as_str()).unwrap().unwrap();
        assert_eq!(head.digest.as_deref(), Some(manifest_digest.as_str()));

        let fetched = client.get_sigstore_claim(&tag).unwrap().unwrap();
        assert_eq!(fetched, payload);

        // Missing tag returns None
        let miss = CasTag::parse(format!("asha256-{}", "b".repeat(64))).unwrap();
        assert!(client.get_sigstore_claim(&miss).unwrap().is_none());
    }

    #[test]
    fn detects_corrupted_blob_digest_on_download() {
        let reg = FakeRegistry::start(0);
        let cfg = RegistryConfig::with_base_url(&reg.base_url, "google/anneal/ci-cas", None);
        let client = OciClient::new(cfg);

        let good_digest = sha256_digest_prefixed(b"expected-bytes");
        // Tamper stored blob bytes in registry under `good_digest`
        reg.blobs
            .write()
            .unwrap()
            .insert(good_digest.clone(), b"corrupted-bytes".to_vec());

        let err = client.get_blob_bytes(&good_digest, 15).unwrap_err();
        assert!(matches!(err, CasError::DigestMismatch { .. }));
    }

    #[test]
    fn streaming_rootfs_extract_from_fake_registry() {
        let reg = FakeRegistry::start(0);
        let cfg = RegistryConfig::with_base_url(&reg.base_url, "google/anneal/ci-cas", None);
        let client = OciClient::new(cfg);

        // Build tar+zstd layer
        let mut tar_bytes = Vec::new();
        {
            let mut b = tar::Builder::new(&mut tar_bytes);
            let mut h = tar::Header::new_gnu();
            h.set_entry_type(tar::EntryType::Regular);
            h.set_mode(0o644);
            h.set_size(5);
            h.set_cksum();
            b.append_data(&mut h, "etc/ok", &b"hello"[..]).unwrap();
            b.finish().unwrap();
        }
        let mut child = std::process::Command::new("zstd")
            .args(["-q", "-c", "-"])
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.as_mut().unwrap().write_all(&tar_bytes).unwrap();
        let zst_bytes = child.wait_with_output().unwrap().stdout;

        let tag = CasTag::parse(format!("msha256-{}", "c".repeat(64))).unwrap();
        let _dig = client.put_tar_zstd_artifact(&tag, &zst_bytes).unwrap();

        let tmp = tempfile::tempdir().unwrap();
        let rootfs = tmp.path().join("rootfs");
        let report = client
            .extract_rootfs_from_manifest(tag.as_str(), &rootfs)
            .unwrap();
        assert_eq!(report.files_extracted, 1);
        assert_eq!(std::fs::read_to_string(rootfs.join("etc/ok")).unwrap(), "hello");
        assert!(report.oci_env.is_empty());

        // Also test full OCI image with `config.Env` extracted to
        // `oci-env.json` alongside rootfs!
        let cfg_json = br#"{
            "architecture": "amd64",
            "os": "linux",
            "config": {
                "Env": [
                    "PATH=/opt/anneal-lean/bin:/opt/cargo/bin:/usr/bin:/bin",
                    "RUSTUP_HOME=/opt/rustup",
                    "CARGO_HOME=/opt/cargo"
                ]
            }
        }"#;
        let img_tag = CasTag::parse(format!("msha256-{}", "d".repeat(64))).unwrap();
        let _img_dig = client
            .put_oci_image_zstd(&img_tag, cfg_json, &zst_bytes)
            .unwrap();
        let img_dir = tmp.path().join("env-img");
        let img_rootfs = img_dir.join("rootfs");
        let img_report = client
            .extract_rootfs_from_manifest(img_tag.as_str(), &img_rootfs)
            .unwrap();
        assert_eq!(img_report.files_extracted, 1);
        assert_eq!(
            img_report.oci_env.get("RUSTUP_HOME").map(String::as_str),
            Some("/opt/rustup")
        );
        assert!(img_dir.join("oci-env.json").is_file());
        let loaded_env = crate::load_oci_env_for_rootfs(&img_rootfs).unwrap();
        assert_eq!(loaded_env, img_report.oci_env);
    }

    #[test]
    fn batch_put_and_head_uses_bounded_concurrency() {
        let reg = FakeRegistry::start(0);
        let cfg = RegistryConfig::with_base_url(&reg.base_url, "google/anneal/ci-cas", None);
        let client = OciClient::new(cfg);

        let items: Vec<(CasTag, Vec<u8>)> = (0..20usize)
            .map(|i| {
                let tag = CasTag::parse(format!("asha256-{i:064x}")).unwrap();
                (tag, format!("{{\"i\":{i}}}").into_bytes())
            })
            .collect();
        let put_results = client.batch_put_claims(&items, 32);
        assert_eq!(put_results.len(), 20);
        for (_, r) in &put_results {
            assert!(r.is_ok());
        }

        let tags: Vec<CasTag> = items.into_iter().map(|(t, _)| t).collect();
        let head_results = client.batch_head_manifests(&tags, 16);
        assert_eq!(head_results.len(), 20);
        for (_, r) in head_results {
            assert!(r.unwrap().is_some());
        }
    }

    #[test]
    fn streaming_put_and_download_tar_zstd_artifact_file_roundtrip() {
        let reg = FakeRegistry::start(0);
        let cfg = RegistryConfig::with_base_url(&reg.base_url, "google/anneal/ci-cas", None);
        let client = OciClient::new(cfg);

        let tmp = tempfile::tempdir().unwrap();
        let src_path = tmp.path().join("slot.tar.zst");
        let payload = vec![0x28u8, 0xb5, 0x2f, 0xfd, 1, 2, 3, 4, 5, 6, 7, 8];
        fs::write(&src_path, &payload).unwrap();
        let expected_sha = sha256_digest_prefixed(&payload);

        let tag = CasTag::parse(format!("msha256-{}", "e".repeat(64))).unwrap();
        let manifest_digest = client
            .put_tar_zstd_artifact_file(&tag, &src_path, Some(&expected_sha))
            .unwrap();
        assert!(manifest_digest.starts_with("sha256:"));

        let dst_path = tmp.path().join("downloaded.tar.zst");
        let (sz, actual_sha) = client
            .download_single_tar_zstd_layer_to_file(&manifest_digest, &dst_path, 1024)
            .unwrap();
        assert_eq!(sz, payload.len() as u64);
        assert_eq!(actual_sha, expected_sha);
        assert_eq!(fs::read(&dst_path).unwrap(), payload);

        // Cap enforcement must fail closed and leave no partial file behind.
        let capped_path = tmp.path().join("too-big.tar.zst");
        let err = client
            .download_single_tar_zstd_layer_to_file(&manifest_digest, &capped_path, 4)
            .unwrap_err();
        assert!(err.to_string().contains("exceeds cap"));
        assert!(!capped_path.exists());
    }

    #[test]
    fn parse_bearer_challenge_preserves_commas_in_quoted_scope() {
        let header = r#"Bearer realm="https://ghcr.io/token",service="ghcr.io",scope="repository:example/anneal/ci-cas:pull,push""#;
        let parsed = parse_bearer_challenge(header);
        assert_eq!(
            parsed.get("realm").map(String::as_str),
            Some("https://ghcr.io/token")
        );
        assert_eq!(parsed.get("service").map(String::as_str), Some("ghcr.io"));
        assert_eq!(
            parsed.get("scope").map(String::as_str),
            Some("repository:example/anneal/ci-cas:pull,push")
        );
    }

    #[test]
    fn scope_grants_push_parses_oci_scopes() {
        assert_eq!(scope_grants_push(None), None);
        assert_eq!(scope_grants_push(Some("   ")), None);
        assert_eq!(
            scope_grants_push(Some("repository:google/anneal/ci-cas:pull")),
            Some(false)
        );
        assert_eq!(
            scope_grants_push(Some("repository:google/anneal/ci-cas:pull,push")),
            Some(true)
        );
        assert_eq!(
            scope_grants_push(Some("repository:google/anneal/ci-cas:push")),
            Some(true)
        );
        assert_eq!(
            scope_grants_push(Some("repository:google/anneal/ci-cas:*")),
            Some(true)
        );
        assert_eq!(
            scope_grants_push(Some(
                "repository:google/anneal/a:pull repository:google/anneal/b:pull,push"
            )),
            Some(true)
        );
    }

    /// Strict GHCR-faithful OCI mock server enforcing scoped Bearer tokens:
    /// - Rejects raw GitHub tokens (`ghs_...`) with `403 DENIED` (no
    ///   `WWW-Authenticate`).
    /// - Issues `401 WWW-Authenticate: ...scope="...:pull"` on unauthenticated
    ///   reads (`HEAD`/`GET`) and `scope="...:pull,push"` on unauthenticated
    ///   writes (`POST`/`PUT`).
    /// - Rejects `pull`-only tokens on writes with `403 DENIED` and NO
    ///   `WWW-Authenticate` header (exact GHCR behavior).
    /// - Optionally delays `/token?...:pull` to deterministically trigger
    ///   slow-read vs fast-write races, and supports token revocation via
    ///   `min_valid_gen` or permanent write denial via `deny_all_push`.
    struct ScopedAuthFakeRegistry {
        base_url: String,
        token_exchanges: Arc<AtomicUsize>,
        write_403_count: Arc<AtomicUsize>,
        min_valid_gen: Arc<AtomicUsize>,
        deny_all_push: Arc<std::sync::atomic::AtomicBool>,
    }

    impl ScopedAuthFakeRegistry {
        fn start(pull_token_delay_ms: u64) -> Self {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            let base_url = format!("http://{addr}");
            let blobs = Arc::new(RwLock::new(BTreeMap::<String, Vec<u8>>::new()));
            let manifests = Arc::new(RwLock::new(BTreeMap::<String, Vec<u8>>::new()));
            let token_exchanges = Arc::new(AtomicUsize::new(0));
            let write_403_count = Arc::new(AtomicUsize::new(0));
            let min_valid_gen = Arc::new(AtomicUsize::new(1));
            let deny_all_push = Arc::new(std::sync::atomic::AtomicBool::new(false));

            let b = Arc::clone(&blobs);
            let m = Arc::clone(&manifests);
            let te = Arc::clone(&token_exchanges);
            let w403 = Arc::clone(&write_403_count);
            let mvg = Arc::clone(&min_valid_gen);
            let dap = Arc::clone(&deny_all_push);
            let realm = format!("{base_url}/token");

            std::thread::spawn(move || {
                for stream in listener.incoming().flatten() {
                    let b = Arc::clone(&b);
                    let m = Arc::clone(&m);
                    let te = Arc::clone(&te);
                    let w403 = Arc::clone(&w403);
                    let mvg = Arc::clone(&mvg);
                    let dap = Arc::clone(&dap);
                    let realm = realm.clone();
                    std::thread::spawn(move || {
                        handle_scoped_auth_conn(
                            stream,
                            &realm,
                            pull_token_delay_ms,
                            &b,
                            &m,
                            &te,
                            &w403,
                            &mvg,
                            &dap,
                        );
                    });
                }
            });

            Self {
                base_url,
                token_exchanges,
                write_403_count,
                min_valid_gen,
                deny_all_push,
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn handle_scoped_auth_conn(
        mut stream: std::net::TcpStream,
        realm: &str,
        pull_token_delay_ms: u64,
        blobs: &RwLock<BTreeMap<String, Vec<u8>>>,
        manifests: &RwLock<BTreeMap<String, Vec<u8>>>,
        token_exchanges: &AtomicUsize,
        write_403_count: &AtomicUsize,
        min_valid_gen: &AtomicUsize,
        deny_all_push: &std::sync::atomic::AtomicBool,
    ) {
        let mut reader = BufReader::new(stream.try_clone().unwrap());
        let mut req_line = String::new();
        if reader.read_line(&mut req_line).unwrap_or(0) == 0 {
            return;
        }
        let parts: Vec<&str> = req_line.split_whitespace().collect();
        if parts.len() < 2 {
            return;
        }
        let method = parts[0];
        let target = parts[1];

        let mut content_len = 0usize;
        let mut auth_header: Option<String> = None;
        loop {
            let mut line = String::new();
            if reader.read_line(&mut line).unwrap_or(0) == 0 {
                break;
            }
            if line == "\r\n" || line == "\n" {
                break;
            }
            if let Some((k, v)) = line.split_once(':') {
                if k.trim().eq_ignore_ascii_case("content-length") {
                    content_len = v.trim().parse().unwrap_or(0);
                } else if k.trim().eq_ignore_ascii_case("authorization") {
                    auth_header = Some(v.trim().to_string());
                }
            }
        }

        let mut body = vec![0u8; content_len];
        if content_len > 0 {
            let _ = reader.read_exact(&mut body);
        }

        let (path, query) = target.split_once('?').unwrap_or((target, ""));

        if path == "/token" {
            let expected_basic = format!(
                "Basic {}",
                BASE64_STD.encode("x-access-token:ghs_test_secret")
            );
            if auth_header.as_deref() != Some(expected_basic.as_str()) {
                let _ = stream.write_all(
                    b"HTTP/1.1 401 Unauthorized\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                );
                return;
            }
            let scope = query
                .split('&')
                .find_map(|p| p.strip_prefix("scope="))
                .unwrap_or("");
            let is_push = scope.contains("push");
            if !is_push && pull_token_delay_ms > 0 {
                std::thread::sleep(Duration::from_millis(pull_token_delay_ms));
            }
            let tok_gen = token_exchanges.fetch_add(1, Ordering::SeqCst) + 1;
            let tok = if is_push {
                format!("tok-push-{tok_gen}")
            } else {
                format!("tok-pull-{tok_gen}")
            };
            let payload = format!(r#"{{"token":"{tok}"}}"#);
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                payload.len(),
                payload
            );
            let _ = stream.write_all(resp.as_bytes());
            return;
        }

        let is_write = matches!(method, "POST" | "PUT" | "PATCH" | "DELETE");
        let needed_scope = if is_write {
            "repository:google/anneal/ci-cas:pull,push"
        } else {
            "repository:google/anneal/ci-cas:pull"
        };

        let Some(auth) = auth_header.as_deref() else {
            let resp = format!(
                "HTTP/1.1 401 Unauthorized\r\nWWW-Authenticate: Bearer realm=\"{realm}\",service=\"ghcr.io\",scope=\"{needed_scope}\"\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
            );
            let _ = stream.write_all(resp.as_bytes());
            return;
        };

        let Some(tok) = auth.strip_prefix("Bearer ") else {
            let body = r#"{"errors":[{"code":"DENIED","message":"denied"}]}"#;
            let resp = format!(
                "HTTP/1.1 403 Forbidden\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                body.len(),
                body
            );
            let _ = stream.write_all(resp.as_bytes());
            return;
        };

        let min_gen = min_valid_gen.load(Ordering::SeqCst);
        let parsed_token = tok
            .strip_prefix("tok-push-")
            .and_then(|g| g.parse::<usize>().ok().map(|n| (true, n)))
            .or_else(|| {
                tok.strip_prefix("tok-pull-")
                    .and_then(|g| g.parse::<usize>().ok().map(|n| (false, n)))
            });

        let authorized = match parsed_token {
            Some((has_push, tok_gen)) if tok_gen >= min_gen => {
                if is_write {
                    has_push && !deny_all_push.load(Ordering::SeqCst)
                } else {
                    true
                }
            }
            _ => false,
        };

        if !authorized {
            if is_write {
                write_403_count.fetch_add(1, Ordering::SeqCst);
            }
            let body = r#"{"errors":[{"code":"DENIED","message":"denied"}]}"#;
            let resp = format!(
                "HTTP/1.1 403 Forbidden\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                body.len(),
                body
            );
            let _ = stream.write_all(resp.as_bytes());
            return;
        }

        if method == "POST" && path.ends_with("/blobs/uploads/") {
            let loc = path.trim_end_matches('/').to_string() + "/uuid-1";
            let resp = format!(
                "HTTP/1.1 202 Accepted\r\nLocation: {loc}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
            );
            let _ = stream.write_all(resp.as_bytes());
            return;
        }
        if method == "PUT" && path.contains("/blobs/uploads/") {
            let digest = query
                .split('&')
                .find_map(|p| p.strip_prefix("digest="))
                .unwrap_or("")
                .to_string();
            blobs.write().unwrap().insert(digest.clone(), body);
            let resp = format!(
                "HTTP/1.1 201 Created\r\nDocker-Content-Digest: {digest}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
            );
            let _ = stream.write_all(resp.as_bytes());
            return;
        }
        if let Some(idx) = path.find("/blobs/") {
            let digest = &path[idx + "/blobs/".len()..];
            let map = blobs.read().unwrap();
            if let Some(data) = map.get(digest) {
                let hdr = format!(
                    "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nDocker-Content-Digest: {digest}\r\nConnection: close\r\n\r\n",
                    data.len()
                );
                let _ = stream.write_all(hdr.as_bytes());
                if method != "HEAD" {
                    let _ = stream.write_all(data);
                }
            } else {
                let _ = stream.write_all(
                    b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                );
            }
            return;
        }
        if let Some(idx) = path.find("/manifests/") {
            let reference = &path[idx + "/manifests/".len()..];
            if method == "PUT" {
                let dig = sha256_digest_prefixed(&body);
                let mut map = manifests.write().unwrap();
                map.insert(reference.to_string(), body.clone());
                map.insert(dig.clone(), body);
                let resp = format!(
                    "HTTP/1.1 201 Created\r\nDocker-Content-Digest: {dig}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                );
                let _ = stream.write_all(resp.as_bytes());
                return;
            }
            let map = manifests.read().unwrap();
            if let Some(data) = map.get(reference) {
                let dig = sha256_digest_prefixed(data);
                let hdr = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: {OCI_MANIFEST_MEDIA_TYPE}\r\nContent-Length: {}\r\nDocker-Content-Digest: {dig}\r\nConnection: close\r\n\r\n",
                    data.len()
                );
                let _ = stream.write_all(hdr.as_bytes());
                if method != "HEAD" {
                    let _ = stream.write_all(data);
                }
            } else {
                let _ = stream.write_all(
                    b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                );
            }
        }
    }

    #[test]
    fn concurrent_batch_put_never_downgrades_push_token_to_pull() {
        let reg = ScopedAuthFakeRegistry::start(40);
        let cfg = RegistryConfig::with_base_url(
            &reg.base_url,
            "google/anneal/ci-cas",
            Some("ghs_test_secret".to_string()),
        );
        let client = OciClient::new(cfg);

        let items: Vec<(CasTag, Vec<u8>)> = (0..24usize)
            .map(|i| {
                let tag = CasTag::parse(format!("asha256-{i:064x}")).unwrap();
                (tag, format!("{{\"claim\":{i}}}").into_bytes())
            })
            .collect();

        let results = client.batch_put_claims(&items, 16);
        assert_eq!(results.len(), 24);
        for (tag, res) in &results {
            assert!(
                res.is_ok(),
                "concurrent batch_put_claims failed for {tag}: {res:?}"
            );
        }
        // Writes must never send a pull-only token or trigger 403 DENIED.
        assert_eq!(reg.write_403_count.load(Ordering::SeqCst), 0);
        // Single-flight exchange: at most 1 pull + 1 pull,push upgrade.
        let exchanges = reg.token_exchanges.load(Ordering::SeqCst);
        assert!(
            exchanges <= 2,
            "expected <= 2 single-flight token exchanges, got {exchanges}"
        );
    }

    #[test]
    fn write_after_read_upgrades_pull_token_without_403() {
        let reg = ScopedAuthFakeRegistry::start(0);
        let cfg = RegistryConfig::with_base_url(
            &reg.base_url,
            "google/anneal/ci-cas",
            Some("ghs_test_secret".to_string()),
        );
        let client = OciClient::new(cfg);

        let tag = CasTag::parse(format!("asha256-{}", "1".repeat(64))).unwrap();
        assert!(client.head_manifest(tag.as_str()).unwrap().is_none());
        let dig = client
            .put_sigstore_claim(&tag, br#"{"ok":true}"#)
            .unwrap();
        assert!(dig.starts_with("sha256:"));
        assert_eq!(reg.write_403_count.load(Ordering::SeqCst), 0);
        assert_eq!(reg.token_exchanges.load(Ordering::SeqCst), 2);
    }

    #[test]
    fn stale_token_403_without_www_authenticate_invalidates_and_recovers() {
        let reg = ScopedAuthFakeRegistry::start(0);
        let cfg = RegistryConfig::with_base_url(
            &reg.base_url,
            "google/anneal/ci-cas",
            Some("ghs_test_secret".to_string()),
        );
        let client = OciClient::new(cfg);

        let tag1 = CasTag::parse(format!("asha256-{}", "2".repeat(64))).unwrap();
        client
            .put_sigstore_claim(&tag1, br#"{"first":true}"#)
            .unwrap();
        let gen_after_first = reg.token_exchanges.load(Ordering::SeqCst);

        // Revoke all previously minted tokens so the next write receives a
        // bare 403 DENIED without `WWW-Authenticate`.
        reg.min_valid_gen
            .store(gen_after_first + 1, Ordering::SeqCst);

        let tag2 = CasTag::parse(format!("asha256-{}", "3".repeat(64))).unwrap();
        let dig2 = client
            .put_sigstore_claim(&tag2, br#"{"second":true}"#)
            .unwrap();
        assert!(dig2.starts_with("sha256:"));
        assert!(reg.token_exchanges.load(Ordering::SeqCst) > gen_after_first);

        // Permanent 403 denial must fail closed with HTTP 403 (not loop or
        // mask as 401).
        reg.deny_all_push.store(true, Ordering::SeqCst);
        let tag3 = CasTag::parse(format!("asha256-{}", "4".repeat(64))).unwrap();
        let err = client
            .put_sigstore_claim(&tag3, br#"{"third":true}"#)
            .unwrap_err();
        assert!(
            matches!(err, CasError::HttpStatus { status: 403, .. }),
            "expected HTTP 403 on permanent denial, got {err:?}"
        );
    }

    #[test]
    fn put_blob_restarts_session_on_blob_upload_unknown_404() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let base_url = format!("http://{addr}");
        let blobs = Arc::new(RwLock::new(BTreeMap::<String, Vec<u8>>::new()));
        let init_count = Arc::new(AtomicUsize::new(0));
        let fail_put_remaining = Arc::new(AtomicUsize::new(1));

        let b = Arc::clone(&blobs);
        let ic = Arc::clone(&init_count);
        let fpr = Arc::clone(&fail_put_remaining);

        std::thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let b = Arc::clone(&b);
                let ic = Arc::clone(&ic);
                let fpr = Arc::clone(&fpr);
                std::thread::spawn(move || {
                    let mut stream = stream;
                    let mut reader = BufReader::new(stream.try_clone().unwrap());
                    let mut req_line = String::new();
                    if reader.read_line(&mut req_line).unwrap_or(0) == 0 {
                        return;
                    }
                    let parts: Vec<&str> = req_line.split_whitespace().collect();
                    if parts.len() < 2 {
                        return;
                    }
                    let method = parts[0];
                    let target = parts[1];
                    let mut content_len = 0usize;
                    loop {
                        let mut line = String::new();
                        if reader.read_line(&mut line).unwrap_or(0) == 0 {
                            break;
                        }
                        if line == "\r\n" || line == "\n" {
                            break;
                        }
                        if let Some((k, v)) = line.split_once(':')
                            && k.trim().eq_ignore_ascii_case("content-length")
                        {
                            content_len = v.trim().parse().unwrap_or(0);
                        }
                    }
                    let mut body = vec![0u8; content_len];
                    if content_len > 0 {
                        let _ = reader.read_exact(&mut body);
                    }
                    let (path, query) = target.split_once('?').unwrap_or((target, ""));

                    if method == "POST" && path.ends_with("/blobs/uploads/") {
                        let n = ic.fetch_add(1, Ordering::SeqCst) + 1;
                        let loc = format!("{}/uuid-{n}", path.trim_end_matches('/'));
                        let resp = format!(
                            "HTTP/1.1 202 Accepted\r\nLocation: {loc}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                        );
                        let _ = stream.write_all(resp.as_bytes());
                        return;
                    }
                    if method == "PUT" && path.contains("/blobs/uploads/") {
                        let rem = fpr.load(Ordering::SeqCst);
                        if rem > 0
                            && fpr
                                .compare_exchange(rem, rem - 1, Ordering::SeqCst, Ordering::SeqCst)
                                .is_ok()
                        {
                            let err_body = r#"{"errors":[{"code":"BLOB_UPLOAD_UNKNOWN","message":"blob upload unknown to registry"}]}"#;
                            let resp = format!(
                                "HTTP/1.1 404 Not Found\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                                err_body.len(),
                                err_body
                            );
                            let _ = stream.write_all(resp.as_bytes());
                            return;
                        }
                        let digest = query
                            .split('&')
                            .find_map(|p| p.strip_prefix("digest="))
                            .unwrap_or("")
                            .to_string();
                        b.write().unwrap().insert(digest.clone(), body);
                        let resp = format!(
                            "HTTP/1.1 201 Created\r\nDocker-Content-Digest: {digest}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                        );
                        let _ = stream.write_all(resp.as_bytes());
                        return;
                    }
                    if let Some(idx) = path.find("/blobs/") {
                        let digest = &path[idx + "/blobs/".len()..];
                        if b.read().unwrap().contains_key(digest) {
                            let _ = stream.write_all(
                                b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                            );
                        } else {
                            let _ = stream.write_all(
                                b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                            );
                        }
                    }
                });
            }
        });

        let mut cfg = RegistryConfig::with_base_url(&base_url, "google/anneal/ci-cas", None);
        cfg.retry_policy = RetryPolicy {
            max_attempts: 3,
            initial_backoff_ms: 5,
            max_backoff_ms: 20,
        };
        let client = OciClient::new(cfg);

        // First PUT gets 404 BLOB_UPLOAD_UNKNOWN; outer session retry must
        // issue a second POST /blobs/uploads/ and succeed.
        let dig = client.put_blob_bytes(b"hello-upload-session-retry").unwrap();
        assert!(dig.starts_with("sha256:"));
        assert_eq!(init_count.load(Ordering::SeqCst), 2);

        // Permanent BLOB_UPLOAD_UNKNOWN past max_attempts must fail closed
        // with HTTP 404.
        fail_put_remaining.store(10, Ordering::SeqCst);
        let err = client.put_blob_bytes(b"always-dropped-upload").unwrap_err();
        assert!(
            matches!(err, CasError::HttpStatus { status: 404, .. }),
            "expected HTTP 404 on persistent BLOB_UPLOAD_UNKNOWN, got {err:?}"
        );
    }
}
