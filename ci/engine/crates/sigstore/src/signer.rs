// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Checkout-free Sigstore OIDC + Fulcio DSSEv1 `Bundle0_3` signing client.
//!
//! Strictly invoked from checkout-free trusted publisher jobs (`publish-envs`,
//! `publish-ws-caches`, `publish-receipts`) and never inside `pull_request` or
//! sandboxed jobs.

use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use anneal_ci_model::{Claim, to_jcs_bytes};
use base64::Engine as _;
use base64::engine::general_purpose::{STANDARD as BASE64_STD, URL_SAFE_NO_PAD as BASE64_URL};
use der::asn1::BitString;
use der::pem::LineEnding;
use der::{DecodePem as _, Encode as _, EncodePem as _};
use p256::ecdsa::signature::Signer as _;
use p256::ecdsa::{DerSignature, SigningKey};
use serde::{Deserialize, Serialize};
use ureq::{Agent, AgentBuilder};
use x509_cert::Certificate;
use x509_cert::spki::{AlgorithmIdentifierOwned, SubjectPublicKeyInfoOwned};

use crate::{
    BUNDLE_V0_3_MEDIA_TYPE, Bundle0_3, DsseEnvelope, DsseSignature, OID_EC_PUBLIC_KEY,
    OID_SECP256R1, SigstoreError, TlogEntry, TlogInclusionPromise, TlogKindVersion, TlogLogId,
    VerificationMaterial, X509CertMaterial, X509CertificateChain, dsse_pae,
};

/// Default Sigstore Fulcio v2 base URL.
pub const DEFAULT_FULCIO_URL: &str = "https://fulcio.sigstore.dev";
/// Default Sigstore Rekor v1 base URL.
pub const DEFAULT_REKOR_URL: &str = "https://rekor.sigstore.dev";
/// Default OIDC audience requested from GitHub Actions for Sigstore Fulcio.
pub const DEFAULT_OIDC_AUDIENCE: &str = "sigstore";
/// Default DSSE payloadType for `anneal-ci` v2 claims.
pub const DEFAULT_CLAIM_PAYLOAD_TYPE: &str = "application/vnd.anneal.ci.claim.v2+json";

/// Resolve the default Rekor transparency-log URL for a given Fulcio URL.
///
/// Defaults to `Some("https://rekor.sigstore.dev")` ONLY when `fulcio_url`
/// starts with
/// `https://fulcio.sigstore.dev` (unless overridden by a non-empty `REKOR_URL`
/// env var);
/// otherwise returns `REKOR_URL` if set and non-empty, else `None` (keeping
/// mock Fulcio tests local).
pub fn resolve_rekor_url(fulcio_url: &str) -> Option<String> {
    if let Ok(v) = std::env::var("REKOR_URL") {
        let trimmed = v.trim();
        if !trimmed.is_empty() {
            return Some(trimmed.to_string());
        }
    }
    if fulcio_url.starts_with(DEFAULT_FULCIO_URL) {
        Some(DEFAULT_REKOR_URL.to_string())
    } else {
        None
    }
}

/// Resolve whether transient Rekor 5xx/429/transport outages may fall back to
/// short-lived (10m)
/// Fulcio-only bundles. Defaults to `true` unless `ANNEAL_CI_REQUIRE_REKOR` is
/// set to `1`/`true`.
pub fn resolve_allow_rekor_fallback() -> bool {
    match std::env::var("ANNEAL_CI_REQUIRE_REKOR") {
        Ok(v) => {
            let norm = v.trim().to_ascii_lowercase();
            !(norm == "1" || norm == "true" || norm == "yes")
        }
        Err(_) => true,
    }
}

/// Configuration for online checkout-free OIDC/Fulcio signing
/// (`sign_claim_with_oidc`).
#[derive(Debug, Clone)]
pub struct OidcSignerConfig {
    /// GitHub Actions `ACTIONS_ID_TOKEN_REQUEST_URL` (or local mock OIDC URL).
    pub oidc_request_url: String,
    /// GitHub Actions `ACTIONS_ID_TOKEN_REQUEST_TOKEN` bearer token.
    pub oidc_request_token: String,
    /// OIDC token audience (default `"sigstore"`).
    pub oidc_audience: String,
    /// Fulcio v2 base URL (default `"https://fulcio.sigstore.dev"`, overridable
    /// via `FULCIO_URL`).
    pub fulcio_url: String,
    /// Optional Rekor v1 base URL (default `Some("https://rekor.sigstore.dev")`
    /// only for Public Good Fulcio).
    pub rekor_url: Option<String>,
    /// When true, if Rekor fails all retry attempts with a transient outage
    /// (`429`/`5xx`/transport),
    /// emit a warning and return a valid short-lived (10m) Fulcio-only bundle
    /// instead of failing the
    /// publish job. Client errors (`4xx` other than `409`/`429`) always fail
    /// closed.
    pub allow_rekor_fallback_on_outage: bool,
    /// DSSE payload type (default `"application/vnd.anneal.ci.claim.v2+json"`).
    pub payload_type: String,
    /// HTTP timeout per OIDC / Fulcio / Rekor request.
    pub timeout: Duration,
}

impl OidcSignerConfig {
    /// Load OIDC signing configuration from standard GitHub Actions / Fulcio
    /// environment variables.
    pub fn from_env() -> Result<Self, SigstoreError> {
        let oidc_request_url = std::env::var("ACTIONS_ID_TOKEN_REQUEST_URL").map_err(|_| {
            SigstoreError::Signing(
                "missing ACTIONS_ID_TOKEN_REQUEST_URL environment variable".to_string(),
            )
        })?;
        let oidc_request_token = std::env::var("ACTIONS_ID_TOKEN_REQUEST_TOKEN").map_err(|_| {
            SigstoreError::Signing(
                "missing ACTIONS_ID_TOKEN_REQUEST_TOKEN environment variable".to_string(),
            )
        })?;
        let fulcio_url = std::env::var("FULCIO_URL")
            .ok()
            .filter(|v| !v.trim().is_empty())
            .or_else(|| {
                std::env::var("ANNEAL_CI_FULCIO_URL")
                    .ok()
                    .filter(|v| !v.trim().is_empty())
            })
            .unwrap_or_else(|| DEFAULT_FULCIO_URL.to_string());
        let rekor_url = resolve_rekor_url(&fulcio_url);
        Ok(Self {
            oidc_request_url,
            oidc_request_token,
            oidc_audience: DEFAULT_OIDC_AUDIENCE.to_string(),
            fulcio_url,
            rekor_url,
            allow_rekor_fallback_on_outage: resolve_allow_rekor_fallback(),
            payload_type: DEFAULT_CLAIM_PAYLOAD_TYPE.to_string(),
            timeout: Duration::from_secs(30),
        })
    }
}

/// Generate a fresh cryptographically random ephemeral ECDSA P-256 `SigningKey`
/// using OS entropy.
pub fn generate_ephemeral_p256_key() -> Result<SigningKey, SigstoreError> {
    for _ in 0..32 {
        let mut seed = [0u8; 32];
        getrandom::fill(&mut seed)
            .map_err(|e| SigstoreError::Signing(format!("OS entropy failure: {e}")))?;
        if let Ok(key) = SigningKey::from_bytes((&seed).into()) {
            return Ok(key);
        }
    }
    Err(SigstoreError::Signing(
        "failed to generate valid P-256 ephemeral key".to_string(),
    ))
}

/// Sign a [`Claim`] using a caller-supplied ephemeral ECDSA P-256 `signing_key`
/// and DER
/// leaf certificate (plus optional intermediate chain), returning a complete
/// Sigstore `Bundle0_3`.
pub fn sign_claim_with_ephemeral_key(
    claim: &Claim,
    signing_key: &SigningKey,
    leaf_cert_der: &[u8],
    intermediate_certs_der: &[Vec<u8>],
    payload_type: Option<&str>,
) -> Result<Bundle0_3, SigstoreError> {
    let ptype = payload_type.unwrap_or(DEFAULT_CLAIM_PAYLOAD_TYPE);
    let payload_bytes = to_jcs_bytes(claim)
        .map_err(|e| SigstoreError::Signing(format!("failed to canonicalize claim: {e}")))?;
    let pae = dsse_pae(ptype, &payload_bytes);
    let sig: DerSignature = signing_key.sign(&pae);

    let chain = if intermediate_certs_der.is_empty() {
        None
    } else {
        Some(X509CertificateChain {
            certificates: intermediate_certs_der
                .iter()
                .map(|c| X509CertMaterial {
                    raw_bytes: BASE64_STD.encode(c),
                })
                .collect(),
        })
    };

    Ok(Bundle0_3 {
        media_type: BUNDLE_V0_3_MEDIA_TYPE.to_string(),
        verification_material: VerificationMaterial {
            certificate: Some(X509CertMaterial {
                raw_bytes: BASE64_STD.encode(leaf_cert_der),
            }),
            x509_certificate_chain: chain,
            tlog_entries: Vec::new(),
        },
        dsse_envelope: DsseEnvelope {
            payload_type: ptype.to_string(),
            payload: BASE64_STD.encode(&payload_bytes),
            signatures: vec![DsseSignature {
                keyid: String::new(),
                sig: BASE64_STD.encode(sig.as_bytes()),
            }],
        },
    })
}

/// Default maximum retry attempts for transient OIDC / Fulcio / Rekor HTTP
/// failures.
const DEFAULT_HTTP_MAX_ATTEMPTS: usize = 5;
/// Initial backoff delay before the first retry (doubles on each subsequent
/// attempt, capped at 5s).
const DEFAULT_HTTP_INITIAL_BACKOFF: Duration = Duration::from_millis(300);
/// Maximum error response body bytes echoed in diagnostics.
const MAX_ERROR_BODY_BYTES: usize = 512;

fn is_retryable_status(code: u16) -> bool {
    code == 429 || (500..=599).contains(&code)
}

fn format_ureq_error(err: ureq::Error) -> String {
    match err {
        ureq::Error::Status(code, resp) => {
            let url = resp.get_url().to_string();
            let raw_body = resp.into_string().unwrap_or_default();
            let trimmed = raw_body.trim();
            if trimmed.is_empty() {
                format!("{url}: status code {code}")
            } else {
                let snippet: String = trimmed.chars().take(MAX_ERROR_BODY_BYTES).collect();
                format!("{url}: status code {code}: {snippet}")
            }
        }
        ureq::Error::Transport(t) => format!("transport error: {t}"),
    }
}

fn retry_http<F>(op_name: &str, mut f: F) -> Result<ureq::Response, SigstoreError>
where
    F: FnMut() -> Result<ureq::Response, Box<ureq::Error>>,
{
    let mut backoff = DEFAULT_HTTP_INITIAL_BACKOFF;
    for attempt in 1..=DEFAULT_HTTP_MAX_ATTEMPTS {
        match f() {
            Ok(resp) => return Ok(resp),
            Err(err) => match *err {
                ureq::Error::Status(code, resp)
                    if is_retryable_status(code) && attempt < DEFAULT_HTTP_MAX_ATTEMPTS =>
                {
                    let detail = format_ureq_error(ureq::Error::Status(code, resp));
                    eprintln!(
                        "anneal-ci-sigstore: transient {op_name} error (attempt {attempt}/{DEFAULT_HTTP_MAX_ATTEMPTS}), retrying in {}ms: {detail}",
                        backoff.as_millis()
                    );
                    std::thread::sleep(backoff);
                    backoff = (backoff * 2).min(Duration::from_secs(5));
                }
                ureq::Error::Transport(t) if attempt < DEFAULT_HTTP_MAX_ATTEMPTS => {
                    eprintln!(
                        "anneal-ci-sigstore: transient {op_name} transport error (attempt {attempt}/{DEFAULT_HTTP_MAX_ATTEMPTS}), retrying in {}ms: {t}",
                        backoff.as_millis()
                    );
                    std::thread::sleep(backoff);
                    backoff = (backoff * 2).min(Duration::from_secs(5));
                }
                other => {
                    return Err(SigstoreError::Signing(format!(
                        "{op_name} failed: {}",
                        format_ureq_error(other)
                    )));
                }
            },
        }
    }
    Err(SigstoreError::Signing(format!(
        "{op_name} failed after {DEFAULT_HTTP_MAX_ATTEMPTS} attempts"
    )))
}

/// Reusable short-lived Fulcio signing session (1 OIDC JWT + 1 ephemeral P-256
/// keypair + 1 Fulcio
/// X.509 leaf certificate valid for ~10 minutes) shared across a batch of
/// claims in a single
/// trusted publisher job, while submitting an independent DSSE signature and
/// Rekor transparency
/// log entry per claim.
pub struct OidcSigningSession {
    signing_key: SigningKey,
    leaf_der: Vec<u8>,
    leaf_pem: String,
    intermediates_der: Vec<Vec<u8>>,
    job_workflow_sha: Option<String>,
    payload_type: String,
    rekor_url: Option<String>,
    allow_rekor_fallback_on_outage: bool,
    rekor_degraded: AtomicBool,
    timeout: Duration,
}

impl OidcSigningSession {
    /// Fetch a GitHub Actions OIDC JWT and obtain a short-lived Fulcio X.509
    /// leaf certificate
    /// bound to a freshly generated ephemeral ECDSA P-256 keypair.
    pub fn acquire(config: &OidcSignerConfig) -> Result<Self, SigstoreError> {
        let signing_key = generate_ephemeral_p256_key()?;
        let agent = AgentBuilder::new()
            .timeout_connect(Duration::from_secs(15))
            .timeout(config.timeout)
            .build();

        // 1. Fetch OIDC JWT from ACTIONS_ID_TOKEN_REQUEST_URL (or local mock
        // endpoint).
        let sep = if config.oidc_request_url.contains('?') {
            '&'
        } else {
            '?'
        };
        let oidc_url = format!(
            "{}{sep}audience={}",
            config.oidc_request_url, config.oidc_audience
        );
        let auth_header = format!("Bearer {}", config.oidc_request_token);
        let oidc_resp = retry_http("OIDC token request", || {
            agent
                .get(&oidc_url)
                .set("Authorization", &auth_header)
                .set("Accept", "application/json")
                .call()
                .map_err(Box::new)
        })?;

        #[derive(Deserialize)]
        struct OidcTokenResp {
            value: String,
        }
        let token_resp: OidcTokenResp = oidc_resp
            .into_json()
            .map_err(|e| SigstoreError::Signing(format!("invalid OIDC token JSON: {e}")))?;
        let jwt = token_resp.value;

        // 2. Extract `sub` (and optional `job_workflow_sha`) from JWT payload
        // and sign `sub` for PoP.
        let jwt_claims = extract_jwt_claims(&jwt)?;
        let job_workflow_sha = jwt_claims.resolve_job_workflow_sha();
        let pop_sig: DerSignature = signing_key.sign(jwt_claims.sub.as_bytes());
        let spki_pem = encode_p256_spki_pem(&signing_key)?;

        // 3. Submit signingCert request to Fulcio v2 `/api/v2/signingCert`.
        #[derive(Serialize)]
        struct FulcioCertRequest<'a> {
            credentials: FulcioCredentials<'a>,
            #[serde(rename = "publicKeyRequest")]
            public_key_request: FulcioPublicKeyRequest<'a>,
        }
        #[derive(Serialize)]
        struct FulcioCredentials<'a> {
            #[serde(rename = "oidcIdentityToken")]
            oidc_identity_token: &'a str,
        }
        #[derive(Serialize)]
        struct FulcioPublicKeyRequest<'a> {
            #[serde(rename = "publicKey")]
            public_key: FulcioPublicKey<'a>,
            #[serde(rename = "proofOfPossession")]
            proof_of_possession: String,
        }
        #[derive(Serialize)]
        struct FulcioPublicKey<'a> {
            algorithm: &'a str,
            content: &'a str,
        }

        let trimmed_fulcio = config.fulcio_url.trim_end_matches('/');
        let fulcio_endpoint = if trimmed_fulcio.ends_with("/api/v2/signingCert") {
            trimmed_fulcio.to_string()
        } else {
            format!("{trimmed_fulcio}/api/v2/signingCert")
        };
        let req_body = FulcioCertRequest {
            credentials: FulcioCredentials {
                oidc_identity_token: &jwt,
            },
            public_key_request: FulcioPublicKeyRequest {
                public_key: FulcioPublicKey {
                    algorithm: "ECDSA",
                    content: &spki_pem,
                },
                proof_of_possession: BASE64_STD.encode(pop_sig.as_bytes()),
            },
        };
        let req_json = serde_json::to_value(&req_body).map_err(|e| {
            SigstoreError::Signing(format!("failed to encode Fulcio request: {e}"))
        })?;

        let fulcio_resp = retry_http("Fulcio signingCert request", || {
            agent
                .post(&fulcio_endpoint)
                .set("Content-Type", "application/json")
                .set("Accept", "application/json")
                .send_json(req_json.clone())
                .map_err(Box::new)
        })?;

        let fulcio_json: serde_json::Value = fulcio_resp
            .into_json()
            .map_err(|e| SigstoreError::Signing(format!("invalid Fulcio response JSON: {e}")))?;

        let cert_pems = extract_fulcio_cert_chain_pems(&fulcio_json)?;
        if cert_pems.is_empty() {
            return Err(SigstoreError::Signing(
                "Fulcio response returned zero certificates".to_string(),
            ));
        }

        let leaf_cert = Certificate::from_pem(&cert_pems[0])
            .map_err(|e| SigstoreError::Certificate(format!("invalid Fulcio leaf PEM: {e}")))?;
        let leaf_der = leaf_cert.to_der().map_err(|e| {
            SigstoreError::Certificate(format!("failed to DER-encode leaf cert: {e}"))
        })?;
        let leaf_pem = leaf_cert.to_pem(LineEnding::LF).map_err(|e| {
            SigstoreError::Certificate(format!("failed to PEM-encode Fulcio leaf cert: {e}"))
        })?;

        let mut intermediates_der = Vec::new();
        for pem in cert_pems.iter().skip(1) {
            let cert = Certificate::from_pem(pem).map_err(|e| {
                SigstoreError::Certificate(format!("invalid Fulcio chain cert PEM: {e}"))
            })?;
            // Include intermediate CAs (skip self-signed roots so verifier
            // matches against TrustRoot).
            if cert.tbs_certificate.issuer != cert.tbs_certificate.subject {
                let der_bytes = cert.to_der().map_err(|e| {
                    SigstoreError::Certificate(format!("failed to DER-encode chain cert: {e}"))
                })?;
                intermediates_der.push(der_bytes);
            }
        }

        Ok(Self {
            signing_key,
            leaf_der,
            leaf_pem,
            intermediates_der,
            job_workflow_sha,
            payload_type: config.payload_type.clone(),
            rekor_url: config.rekor_url.clone(),
            allow_rekor_fallback_on_outage: config.allow_rekor_fallback_on_outage,
            rekor_degraded: AtomicBool::new(false),
            timeout: config.timeout,
        })
    }

    /// Sign `claim` with this session's Fulcio certificate and ephemeral key,
    /// submitting a
    /// transparency-log entry to Rekor when configured.
    pub fn sign_claim(&self, claim: &Claim) -> Result<Bundle0_3, SigstoreError> {
        let mut effective_claim = claim.clone();
        if effective_claim.job_workflow_sha.is_empty() {
            let sha = self.job_workflow_sha.clone().ok_or_else(|| {
                SigstoreError::Signing(
                    "claim missing job_workflow_sha and OIDC JWT carries no valid 40-hex job_workflow_sha"
                        .to_string(),
                )
            })?;
            effective_claim.job_workflow_sha = sha;
        }

        let mut bundle = sign_claim_with_ephemeral_key(
            &effective_claim,
            &self.signing_key,
            &self.leaf_der,
            &self.intermediates_der,
            Some(&self.payload_type),
        )?;

        if let Some(rekor_url) = &self.rekor_url
            && !(self.allow_rekor_fallback_on_outage && self.rekor_degraded.load(Ordering::Relaxed))
        {
            let agent = AgentBuilder::new()
                .timeout_connect(Duration::from_secs(15))
                .timeout(self.timeout)
                .build();
            match submit_dsse_to_rekor(
                &agent,
                rekor_url,
                &bundle.dsse_envelope,
                &self.leaf_pem,
                self.allow_rekor_fallback_on_outage,
            )? {
                Some(tlog_entry) => {
                    bundle.verification_material.tlog_entries.push(tlog_entry);
                }
                None => {
                    self.rekor_degraded.store(true, Ordering::Relaxed);
                }
            }
        }

        Ok(bundle)
    }
}

/// Request an ephemeral GitHub Actions OIDC JWT, obtain a short-lived Fulcio
/// X.509 leaf
/// certificate bound to a fresh ephemeral P-256 keypair, and sign `claim` into
/// a `Bundle0_3`.
pub fn sign_claim_with_oidc(
    claim: &Claim,
    config: &OidcSignerConfig,
) -> Result<Bundle0_3, SigstoreError> {
    OidcSigningSession::acquire(config)?.sign_claim(claim)
}

fn submit_dsse_to_rekor(
    agent: &Agent,
    rekor_url: &str,
    envelope: &DsseEnvelope,
    leaf_cert_pem: &str,
    allow_fallback_on_outage: bool,
) -> Result<Option<TlogEntry>, SigstoreError> {
    let envelope_json_str = serde_json::to_string(envelope).map_err(|e| {
        SigstoreError::Signing(format!("failed to serialize DSSE envelope for Rekor: {e}"))
    })?;
    let verifier_b64 = BASE64_STD.encode(leaf_cert_pem.as_bytes());
    let req_payload = serde_json::json!({
        "apiVersion": "0.0.1",
        "kind": "dsse",
        "spec": {
            "proposedContent": {
                "envelope": envelope_json_str,
                "verifiers": [verifier_b64],
            }
        }
    });

    let trimmed = rekor_url.trim_end_matches('/');
    let endpoint = if trimmed.ends_with("/api/v1/log/entries") {
        trimmed.to_string()
    } else {
        format!("{trimmed}/api/v1/log/entries")
    };

    let mut backoff = DEFAULT_HTTP_INITIAL_BACKOFF;
    for attempt in 1..=DEFAULT_HTTP_MAX_ATTEMPTS {
        match agent
            .post(&endpoint)
            .set("Content-Type", "application/json")
            .set("Accept", "application/json")
            .send_json(req_payload.clone())
        {
            Ok(resp) => {
                let resp_json: serde_json::Value = resp.into_json().map_err(|e| {
                    SigstoreError::Signing(format!("invalid Rekor log entry response JSON: {e}"))
                })?;
                return Ok(Some(parse_rekor_entry_response(&resp_json)?));
            }
            Err(ureq::Error::Status(409, resp)) => {
                let loc = resp.header("location").ok_or_else(|| {
                    SigstoreError::Signing(
                        "Rekor returned 409 Conflict without Location header".to_string(),
                    )
                })?;
                let get_url = if loc.starts_with("http://") || loc.starts_with("https://") {
                    loc.to_string()
                } else if loc.starts_with('/') {
                    let base = trimmed
                        .strip_suffix("/api/v1/log/entries")
                        .unwrap_or(trimmed);
                    format!("{base}{loc}")
                } else {
                    let base = trimmed
                        .strip_suffix("/api/v1/log/entries")
                        .unwrap_or(trimmed);
                    format!("{base}/{loc}")
                };
                let get_resp = retry_http("Rekor GET existing entry", || {
                    agent
                        .get(&get_url)
                        .set("Accept", "application/json")
                        .call()
                        .map_err(Box::new)
                })?;
                let resp_json: serde_json::Value = get_resp.into_json().map_err(|e| {
                    SigstoreError::Signing(format!(
                        "invalid Rekor existing entry response JSON: {e}"
                    ))
                })?;
                return Ok(Some(parse_rekor_entry_response(&resp_json)?));
            }
            Err(ureq::Error::Status(code, resp)) if is_retryable_status(code) => {
                let detail = format_ureq_error(ureq::Error::Status(code, resp));
                if attempt < DEFAULT_HTTP_MAX_ATTEMPTS {
                    eprintln!(
                        "anneal-ci-sigstore: transient Rekor log entry submission error (attempt {attempt}/{DEFAULT_HTTP_MAX_ATTEMPTS}), retrying in {}ms: {detail}",
                        backoff.as_millis()
                    );
                    std::thread::sleep(backoff);
                    backoff = (backoff * 2).min(Duration::from_secs(5));
                } else if allow_fallback_on_outage {
                    eprintln!(
                        "::warning title=Rekor transparency log unavailable::Rekor returned transient outage error after {DEFAULT_HTTP_MAX_ATTEMPTS} attempts ({detail}); falling back to short-lived (10m) Fulcio-only receipts without Rekor SET. Receipts remain Fulcio 8-OID verified until leaf expiry and will be re-stamped once Rekor recovers."
                    );
                    return Ok(None);
                } else {
                    return Err(SigstoreError::Signing(format!(
                        "Rekor log entry submission failed: {detail}"
                    )));
                }
            }
            Err(ureq::Error::Transport(t)) => {
                if attempt < DEFAULT_HTTP_MAX_ATTEMPTS {
                    eprintln!(
                        "anneal-ci-sigstore: transient Rekor transport error (attempt {attempt}/{DEFAULT_HTTP_MAX_ATTEMPTS}), retrying in {}ms: {t}",
                        backoff.as_millis()
                    );
                    std::thread::sleep(backoff);
                    backoff = (backoff * 2).min(Duration::from_secs(5));
                } else if allow_fallback_on_outage {
                    eprintln!(
                        "::warning title=Rekor transparency log unavailable::Rekor transport error after {DEFAULT_HTTP_MAX_ATTEMPTS} attempts ({t}); falling back to short-lived (10m) Fulcio-only receipts without Rekor SET."
                    );
                    return Ok(None);
                } else {
                    return Err(SigstoreError::Signing(format!(
                        "Rekor log entry submission failed: transport error: {t}"
                    )));
                }
            }
            Err(e) => {
                return Err(SigstoreError::Signing(format!(
                    "Rekor log entry submission failed: {}",
                    format_ureq_error(e)
                )));
            }
        }
    }

    Err(SigstoreError::Signing(format!(
        "Rekor log entry submission failed after {DEFAULT_HTTP_MAX_ATTEMPTS} attempts"
    )))
}

fn parse_rekor_entry_response(val: &serde_json::Value) -> Result<TlogEntry, SigstoreError> {
    let map = val.as_object().ok_or_else(|| {
        SigstoreError::Signing("Rekor response must be a JSON object keyed by entry UUID".to_string())
    })?;
    let Some((_uuid, entry_val)) = map.iter().next() else {
        return Err(SigstoreError::Signing(
            "Rekor response object contained zero log entries".to_string(),
        ));
    };

    #[derive(Deserialize)]
    struct RekorApiEntry {
        body: String,
        #[serde(rename = "integratedTime")]
        integrated_time: i64,
        #[serde(rename = "logID")]
        log_id: String,
        #[serde(rename = "logIndex")]
        log_index: i64,
        verification: RekorApiVerification,
    }
    #[derive(Deserialize)]
    struct RekorApiVerification {
        #[serde(rename = "signedEntryTimestamp")]
        signed_entry_timestamp: String,
    }

    let api_entry: RekorApiEntry = serde_json::from_value(entry_val.clone()).map_err(|e| {
        SigstoreError::Signing(format!("malformed Rekor log entry payload: {e}"))
    })?;

    let key_id_bytes = decode_hex_bytes(&api_entry.log_id)?;
    let key_id_b64 = BASE64_STD.encode(&key_id_bytes);

    Ok(TlogEntry {
        log_index: api_entry.log_index,
        log_id: TlogLogId { key_id: key_id_b64 },
        kind_version: TlogKindVersion {
            kind: "dsse".to_string(),
            version: "0.0.1".to_string(),
        },
        integrated_time: api_entry.integrated_time,
        inclusion_promise: Some(TlogInclusionPromise {
            signed_entry_timestamp: api_entry.verification.signed_entry_timestamp,
        }),
        canonicalized_body: api_entry.body,
    })
}

fn decode_hex_bytes(hex: &str) -> Result<Vec<u8>, SigstoreError> {
    let trimmed = hex.trim();
    if trimmed.len() != 64 || !anneal_ci_model::is_lower_hex(trimmed, 64) {
        return Err(SigstoreError::Signing(format!(
            "Rekor logID must be 64 lowercase hex chars, got `{trimmed}`"
        )));
    }
    let mut out = Vec::with_capacity(32);
    let bytes = trimmed.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let hi = hex_nibble(bytes[i])?;
        let lo = hex_nibble(bytes[i + 1])?;
        out.push((hi << 4) | lo);
        i += 2;
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, SigstoreError> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        _ => Err(SigstoreError::Signing(format!(
            "invalid hex byte 0x{b:02x} in Rekor logID"
        ))),
    }
}

fn encode_p256_spki_pem(signing_key: &SigningKey) -> Result<String, SigstoreError> {
    let verifying_key = signing_key.verifying_key();
    let pub_bytes = verifying_key.to_encoded_point(false);
    let spki = SubjectPublicKeyInfoOwned {
        algorithm: AlgorithmIdentifierOwned {
            oid: OID_EC_PUBLIC_KEY,
            parameters: Some(
                der::Any::encode_from(&OID_SECP256R1)
                    .map_err(|e| SigstoreError::Signing(format!("SPKI params encode failed: {e}")))?,
            ),
        },
        subject_public_key: BitString::from_bytes(pub_bytes.as_bytes())
            .map_err(|e| SigstoreError::Signing(format!("SPKI bitstring encode failed: {e}")))?,
    };
    let der_bytes = spki
        .to_der()
        .map_err(|e| SigstoreError::Signing(format!("SPKI DER encode failed: {e}")))?;
    der::pem::encode_string("PUBLIC KEY", LineEnding::LF, &der_bytes)
        .map_err(|e| SigstoreError::Signing(format!("SPKI PEM encode failed: {e}")))
}

#[derive(Deserialize)]
struct JwtPayloadClaims {
    sub: String,
    #[serde(default)]
    job_workflow_sha: Option<String>,
    #[serde(default)]
    job_workflow_ref: Option<String>,
}

impl JwtPayloadClaims {
    fn resolve_job_workflow_sha(&self) -> Option<String> {
        if let Some(sha) = &self.job_workflow_sha
            && anneal_ci_model::is_lower_hex(sha, 40)
        {
            return Some(sha.clone());
        }
        if let Some(wf_ref) = &self.job_workflow_ref
            && let Some((_, sha)) = wf_ref.rsplit_once('@')
            && anneal_ci_model::is_lower_hex(sha, 40)
        {
            return Some(sha.to_string());
        }
        None
    }
}

fn extract_jwt_claims(jwt: &str) -> Result<JwtPayloadClaims, SigstoreError> {
    let mut parts = jwt.split('.');
    let _header = parts.next();
    let payload_b64 = parts
        .next()
        .ok_or_else(|| SigstoreError::Signing("malformed OIDC JWT: missing payload segment".to_string()))?;
    let payload_bytes = BASE64_URL
        .decode(payload_b64)
        .or_else(|_| BASE64_STD.decode(payload_b64))
        .map_err(|e| SigstoreError::Signing(format!("failed to decode OIDC JWT payload: {e}")))?;

    let parsed: JwtPayloadClaims = serde_json::from_slice(&payload_bytes)
        .map_err(|e| SigstoreError::Signing(format!("OIDC JWT payload missing `sub`: {e}")))?;
    if parsed.sub.is_empty() {
        return Err(SigstoreError::Signing(
            "OIDC JWT `sub` claim is empty".to_string(),
        ));
    }
    Ok(parsed)
}

fn extract_fulcio_cert_chain_pems(val: &serde_json::Value) -> Result<Vec<String>, SigstoreError> {
    let chain_arr = val
        .pointer("/signedCertificateEmbeddedSct/chain/certificates")
        .or_else(|| val.pointer("/signedCertificateDetachedSct/chain/certificates"))
        .and_then(serde_json::Value::as_array)
        .ok_or_else(|| {
            SigstoreError::Signing(
                "Fulcio response missing signedCertificate{Embedded,Detached}Sct.chain.certificates"
                    .to_string(),
            )
        })?;
    let mut out = Vec::with_capacity(chain_arr.len());
    for item in chain_arr {
        let Some(pem) = item.as_str() else {
            return Err(SigstoreError::Signing(
                "Fulcio certificate chain entry is not a PEM string".to_string(),
            ));
        };
        out.push(pem.to_string());
    }
    Ok(out)
}
