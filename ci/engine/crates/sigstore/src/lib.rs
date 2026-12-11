// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Offline Sigstore `Bundle0_3` DSSE + 8-OID GitHub Actions Fulcio X.509
//! verifier.
//!
//! Strictly verification-only (zero signing keys or OIDC network calls in the
//! core verifier).
//! Enforces:
//! - Sigstore `Bundle0_3` JSON structure
//!   (`verificationMaterial.certificate.rawBytes` + `dsseEnvelope`)
//! - DSSEv1 PAE ECDSA P-256 signature verification against the leaf X.509
//!   public key
//! - Leaf X.509 certificate signature and validity-window verification against
//!   a caller-supplied `TrustRoot`
//! - All 8 GitHub Actions Fulcio X.509 v3 extensions (`.1.8`..`.1.20`),
//!   decoding both
//!   Fulcio v2 ASN.1 `UTF8String`-wrapped and Fulcio v1 raw `OCTET STRING`
//!   encodings
//! - `job_workflow_sha` membership in `trusted_engine_shas`,
//!   `claim.schema_version == 2`,
//!   and `claim.cas_epoch == policy.cas_epoch`

pub mod signer;

use std::collections::BTreeMap;

use anneal_ci_model::{Claim, ManifestV2, hex_encode, is_lower_hex, to_jcs_bytes};
use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64_STD;
use der::asn1::Utf8StringRef;
use der::oid::ObjectIdentifier;
use der::pem::LineEnding;
use der::{Decode, DecodePem, Encode};
use p256::ecdsa::signature::Verifier as _;
use p256::ecdsa::{DerSignature, Signature, VerifyingKey};
use serde::{Deserialize, Deserializer, Serialize};
use sha2::{Digest as _, Sha256};
use thiserror::Error;
use x509_cert::Certificate;
use x509_cert::ext::pkix::BasicConstraints;
use x509_cert::spki::SubjectPublicKeyInfoOwned;

pub use signer::{
    DEFAULT_CLAIM_PAYLOAD_TYPE, DEFAULT_FULCIO_URL, DEFAULT_OIDC_AUDIENCE, DEFAULT_REKOR_URL,
    OidcSignerConfig, OidcSigningSession, generate_ephemeral_p256_key,
    resolve_allow_rekor_fallback, resolve_rekor_url, sign_claim_with_ephemeral_key,
    sign_claim_with_oidc,
};

/// Expected Sigstore bundle v0.3 media type.
pub const BUNDLE_V0_3_MEDIA_TYPE: &str = "application/vnd.dev.sigstore.bundle.v0.3+json";
/// Expected GitHub Actions OIDC issuer (Fulcio `.1.8`).
pub const GITHUB_ACTIONS_ISSUER: &str = "https://token.actions.githubusercontent.com";
/// Expected GitHub Actions runner environment (Fulcio `.1.11`).
pub const GITHUB_HOSTED_RUNNER_ENV: &str = "github-hosted";

/// Accepted DSSE payload types per `spec/EXTERNAL_CONTRACTS.md` §2.
pub const ALLOWED_DSSE_PAYLOAD_TYPES: &[&str] = &[
    "application/vnd.anneal.ci.claim.v2+json",
    "application/vnd.in-toto+json",
];

// Cryptographic algorithm OIDs (ECDSA P-256/SHA-256 and P-384/SHA-384).
pub(crate) const OID_EC_PUBLIC_KEY: ObjectIdentifier =
    ObjectIdentifier::new_unwrap("1.2.840.10045.2.1");
pub(crate) const OID_SECP256R1: ObjectIdentifier =
    ObjectIdentifier::new_unwrap("1.2.840.10045.3.1.7");
pub(crate) const OID_SECP384R1: ObjectIdentifier = ObjectIdentifier::new_unwrap("1.3.132.0.34");
const OID_ECDSA_WITH_SHA256: ObjectIdentifier = ObjectIdentifier::new_unwrap("1.2.840.10045.4.3.2");
const OID_ECDSA_WITH_SHA384: ObjectIdentifier = ObjectIdentifier::new_unwrap("1.2.840.10045.4.3.3");
const OID_BASIC_CONSTRAINTS: ObjectIdentifier = ObjectIdentifier::new_unwrap("2.5.29.19");

/// Maximum forward clock skew permitted for Rekor `integratedTime` relative to
/// `now_unix`.
pub const MAX_TLOG_CLOCK_SKEW_SECS: i64 = 60;

/// Official Sigstore Public Good Fulcio v1 Root CA certificate (P-384 /
/// SHA-384).
pub const SIGSTORE_PUBLIC_GOOD_FULCIO_ROOT_PEM: &str = "\
-----BEGIN CERTIFICATE-----
MIIB9zCCAXygAwIBAgIUALZNAPFdxHPwjeDloDwyYChAO/4wCgYIKoZIzj0EAwMw
KjEVMBMGA1UEChMMc2lnc3RvcmUuZGV2MREwDwYDVQQDEwhzaWdzdG9yZTAeFw0y
MTEwMDcxMzU2NTlaFw0zMTEwMDUxMzU2NThaMCoxFTATBgNVBAoTDHNpZ3N0b3Jl
LmRldjERMA8GA1UEAxMIc2lnc3RvcmUwdjAQBgcqhkjOPQIBBgUrgQQAIgNiAAT7
XeFT4rb3PQGwS4IajtLk3/OlnpgangaBclYpsYBr5i+4ynB07ceb3LP0OIOZdxex
X69c5iVuyJRQ+Hz05yi+UF3uBWAlHpiS5sh0+H2GHE7SXrk1EC5m1Tr19L9gg92j
YzBhMA4GA1UdDwEB/wQEAwIBBjAPBgNVHRMBAf8EBTADAQH/MB0GA1UdDgQWBBRY
wB5fkUWlZql6zJChkyLQKsXF+jAfBgNVHSMEGDAWgBRYwB5fkUWlZql6zJChkyLQ
KsXF+jAKBggqhkjOPQQDAwNpADBmAjEAj1nHeXZp+13NWBNa+EDsDP8G1WWg1tCM
WP/WHPqpaVo0jhsweNFZgSs0eE7wYI4qAjEA2WB9ot98sIkoF3vZYdd3/VtWB5b9
TNMea7Ix/stJ5TfcLLeABLE4BNJOsQ4vnBHJ
-----END CERTIFICATE-----";

/// Official Sigstore Public Good Rekor v1 public verifying key (ECDSA P-256).
pub const SIGSTORE_PUBLIC_GOOD_REKOR_PUB_PEM: &str = "\
-----BEGIN PUBLIC KEY-----
MFkwEwYHKoZIzj0CAQYIKoZIzj0DAQcDQgAE2G2Y+2tabdTV5BcGiBIx0a9fAFwr
kBbmLSGtks4L3qX6yYY0zufBnhC8Ur/iy55GhWP/9A/bY2LhC30M9+RYtw==
-----END PUBLIC KEY-----";

// The enforced GitHub Actions Fulcio X.509 v3 extension OIDs (.1.8 through
// .1.20).
pub const OID_FULCIO_ISSUER: ObjectIdentifier =
    ObjectIdentifier::new_unwrap("1.3.6.1.4.1.57264.1.8");
pub const OID_FULCIO_BUILD_SIGNER_URI: ObjectIdentifier =
    ObjectIdentifier::new_unwrap("1.3.6.1.4.1.57264.1.9");
pub const OID_FULCIO_RUNNER_ENV: ObjectIdentifier =
    ObjectIdentifier::new_unwrap("1.3.6.1.4.1.57264.1.11");
pub const OID_FULCIO_SOURCE_REPO_URI: ObjectIdentifier =
    ObjectIdentifier::new_unwrap("1.3.6.1.4.1.57264.1.12");
pub const OID_FULCIO_SOURCE_REPO_DIGEST: ObjectIdentifier =
    ObjectIdentifier::new_unwrap("1.3.6.1.4.1.57264.1.13");
pub const OID_FULCIO_SOURCE_REPO_REF: ObjectIdentifier =
    ObjectIdentifier::new_unwrap("1.3.6.1.4.1.57264.1.14");
pub const OID_FULCIO_SOURCE_REPO_ID: ObjectIdentifier =
    ObjectIdentifier::new_unwrap("1.3.6.1.4.1.57264.1.15");
pub const OID_FULCIO_SOURCE_REPO_OWNER_URI: ObjectIdentifier =
    ObjectIdentifier::new_unwrap("1.3.6.1.4.1.57264.1.16");
pub const OID_FULCIO_SOURCE_REPO_OWNER_ID: ObjectIdentifier =
    ObjectIdentifier::new_unwrap("1.3.6.1.4.1.57264.1.17");
pub const OID_FULCIO_BUILD_TRIGGER: ObjectIdentifier =
    ObjectIdentifier::new_unwrap("1.3.6.1.4.1.57264.1.20");

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum SigstoreError {
    #[error("failed to parse Bundle0_3 JSON: {0}")]
    BundleParse(String),

    #[error("invalid bundle mediaType `{0}` (expected `{BUNDLE_V0_3_MEDIA_TYPE}`)")]
    InvalidMediaType(String),

    #[error("invalid base64 encoding in `{field}`: {reason}")]
    Base64Decode { field: &'static str, reason: String },

    #[error("X.509 certificate error: {0}")]
    Certificate(String),

    #[error("certificate chain verification failed: {0}")]
    ChainVerification(String),

    #[error("certificate validity window violation: {0}")]
    ValidityWindow(String),

    #[error("DSSE envelope verification failed: {0}")]
    DsseVerification(String),

    #[error("Fulcio X.509 extension `{oid}` violation: {reason}")]
    FulcioExtension { oid: String, reason: String },

    #[error("claim policy verification failed: {0}")]
    ClaimPolicy(String),

    #[error("transparency log verification failed: {0}")]
    TransparencyLog(String),

    #[error("OIDC/DSSE signing failed: {0}")]
    Signing(String),
}

/// Caller-supplied root CA trust anchor(s) and optional Rekor transparency-log
/// verifying key(s)
/// for offline certificate chain & inclusion-promise verification.
#[derive(Debug, Clone)]
pub struct TrustRoot {
    roots: Vec<Certificate>,
    rekor_keys: Vec<VerifyingKey>,
}

impl TrustRoot {
    /// Embedded official Sigstore Public Good trust root (Fulcio v1 Root CA +
    /// Rekor v1 P-256 key).
    pub fn sigstore_public_good() -> Self {
        let mut roots = Vec::new();
        if let Ok(cert) = Certificate::from_pem(SIGSTORE_PUBLIC_GOOD_FULCIO_ROOT_PEM) {
            roots.push(cert);
        }
        let mut rekor_keys = Vec::new();
        if let Ok(vk) = parse_p256_spki_pem(SIGSTORE_PUBLIC_GOOD_REKOR_PUB_PEM) {
            rekor_keys.push(vk);
        }
        Self { roots, rekor_keys }
    }

    /// Load one or more trusted root CA certificates from raw DER byte slices.
    pub fn from_der_certs<T: AsRef<[u8]>>(der_certs: &[T]) -> Result<Self, SigstoreError> {
        if der_certs.is_empty() {
            return Err(SigstoreError::Certificate(
                "TrustRoot must contain at least one CA certificate".to_string(),
            ));
        }
        let mut roots = Vec::with_capacity(der_certs.len());
        for raw in der_certs {
            let cert = Certificate::from_der(raw.as_ref())
                .map_err(|e| SigstoreError::Certificate(format!("invalid DER root CA: {e}")))?;
            roots.push(cert);
        }
        Ok(Self {
            roots,
            rekor_keys: Vec::new(),
        })
    }

    /// Load one or more trusted root CA certificates (and any optional `PUBLIC
    /// KEY` Rekor blocks)
    /// from a PEM string.
    pub fn from_pem(pem_bundle: &str) -> Result<Self, SigstoreError> {
        let mut roots = Vec::new();
        let begin_marker = "-----BEGIN CERTIFICATE-----";
        let end_marker = "-----END CERTIFICATE-----";

        let mut rest = pem_bundle;
        while let Some(start) = rest.find(begin_marker) {
            let after_start = &rest[start..];
            let Some(end_rel) = after_start.find(end_marker) else {
                return Err(SigstoreError::Certificate(
                    "unterminated PEM CERTIFICATE block".to_string(),
                ));
            };
            let block_end = end_rel + end_marker.len();
            let block = &after_start[..block_end];
            let cert = Certificate::from_pem(block)
                .map_err(|e| SigstoreError::Certificate(format!("invalid PEM root CA: {e}")))?;
            roots.push(cert);
            rest = &after_start[block_end..];
        }

        if roots.is_empty() {
            return Err(SigstoreError::Certificate(
                "PEM trust root contained zero CERTIFICATE blocks".to_string(),
            ));
        }

        let mut rekor_keys = Vec::new();
        let pk_begin = "-----BEGIN PUBLIC KEY-----";
        let pk_end = "-----END PUBLIC KEY-----";
        let mut pk_rest = pem_bundle;
        while let Some(start) = pk_rest.find(pk_begin) {
            let after_start = &pk_rest[start..];
            let Some(end_rel) = after_start.find(pk_end) else {
                return Err(SigstoreError::Certificate(
                    "unterminated PEM PUBLIC KEY block".to_string(),
                ));
            };
            let block_end = end_rel + pk_end.len();
            let block = &after_start[..block_end];
            rekor_keys.push(parse_p256_spki_pem(block)?);
            pk_rest = &after_start[block_end..];
        }

        Ok(Self { roots, rekor_keys })
    }

    /// Attach a Rekor P-256 public key (SPKI PEM) for offline `tlogEntries` SET
    /// verification.
    pub fn with_rekor_public_key_pem(&mut self, pem: &str) -> Result<&mut Self, SigstoreError> {
        let vk = parse_p256_spki_pem(pem)?;
        self.rekor_keys.push(vk);
        Ok(self)
    }

    /// Number of configured Rekor transparency-log verifying keys.
    pub fn rekor_key_count(&self) -> usize {
        self.rekor_keys.len()
    }

    /// Export the first root CA as PEM (useful for diagnostics/tests).
    pub fn to_pem_strings(&self) -> Result<Vec<String>, SigstoreError> {
        use der::EncodePem as _;
        let mut out = Vec::with_capacity(self.roots.len());
        for cert in &self.roots {
            let pem = cert
                .to_pem(LineEnding::LF)
                .map_err(|e| SigstoreError::Certificate(format!("PEM encode failed: {e}")))?;
            out.push(pem);
        }
        Ok(out)
    }

    pub fn len(&self) -> usize {
        self.roots.len()
    }

    pub fn is_empty(&self) -> bool {
        self.roots.is_empty()
    }
}

/// Verification policy derived from `ManifestV2` (from trusted `origin/main`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerificationPolicy {
    pub repo_slug: String,
    pub repo_id: String,
    pub repo_owner_id: Option<String>,
    pub default_branch: String,
    pub trusted_workflow_path: String,
    pub trusted_engine_shas: Vec<String>,
    pub cas_epoch: u64,
}

impl VerificationPolicy {
    /// Construct a `VerificationPolicy` directly from a `ManifestV2`.
    pub fn from_manifest(manifest: &ManifestV2) -> Self {
        Self {
            repo_slug: manifest.repo.slug.clone(),
            repo_id: manifest.repo.id.clone(),
            repo_owner_id: manifest.repo.owner_id.clone(),
            default_branch: manifest.repo.default_branch.clone(),
            trusted_workflow_path: manifest.repo.trusted_workflow_path.clone(),
            trusted_engine_shas: manifest.repo.trusted_engine_shas.clone(),
            cas_epoch: manifest.cas_epoch,
        }
    }
}

/// Sigstore `Bundle0_3` JSON document.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Bundle0_3 {
    #[serde(rename = "mediaType")]
    pub media_type: String,
    #[serde(rename = "verificationMaterial")]
    pub verification_material: VerificationMaterial,
    #[serde(rename = "dsseEnvelope")]
    pub dsse_envelope: DsseEnvelope,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerificationMaterial {
    #[serde(default)]
    pub certificate: Option<X509CertMaterial>,
    #[serde(rename = "x509CertificateChain", default)]
    pub x509_certificate_chain: Option<X509CertificateChain>,
    #[serde(rename = "tlogEntries", default, skip_serializing_if = "Vec::is_empty")]
    pub tlog_entries: Vec<TlogEntry>,
}

/// Sigstore `Bundle0_3` transparency log entry
/// (`verificationMaterial.tlogEntries[]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TlogEntry {
    #[serde(rename = "logIndex", deserialize_with = "deserialize_i64_or_string")]
    pub log_index: i64,
    #[serde(rename = "logId")]
    pub log_id: TlogLogId,
    #[serde(rename = "kindVersion")]
    pub kind_version: TlogKindVersion,
    #[serde(
        rename = "integratedTime",
        deserialize_with = "deserialize_i64_or_string"
    )]
    pub integrated_time: i64,
    #[serde(
        rename = "inclusionPromise",
        default,
        skip_serializing_if = "Option::is_none"
    )]
    pub inclusion_promise: Option<TlogInclusionPromise>,
    #[serde(rename = "canonicalizedBody")]
    pub canonicalized_body: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TlogLogId {
    #[serde(rename = "keyId")]
    pub key_id: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TlogKindVersion {
    pub kind: String,
    pub version: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TlogInclusionPromise {
    #[serde(rename = "signedEntryTimestamp")]
    pub signed_entry_timestamp: String,
}

fn deserialize_i64_or_string<'de, D: Deserializer<'de>>(deserializer: D) -> Result<i64, D::Error> {
    struct I64OrStringVisitor;

    impl serde::de::Visitor<'_> for I64OrStringVisitor {
        type Value = i64;

        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("an integer or decimal string representing i64")
        }

        fn visit_i64<E: serde::de::Error>(self, v: i64) -> Result<Self::Value, E> {
            Ok(v)
        }

        fn visit_u64<E: serde::de::Error>(self, v: u64) -> Result<Self::Value, E> {
            i64::try_from(v).map_err(|_| E::custom(format!("integer {v} overflows i64")))
        }

        fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<Self::Value, E> {
            v.trim()
                .parse::<i64>()
                .map_err(|e| E::custom(format!("invalid i64 string `{v}`: {e}")))
        }
    }

    deserializer.deserialize_any(I64OrStringVisitor)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct X509CertMaterial {
    #[serde(rename = "rawBytes")]
    pub raw_bytes: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct X509CertificateChain {
    #[serde(default)]
    pub certificates: Vec<X509CertMaterial>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DsseEnvelope {
    #[serde(rename = "payloadType")]
    pub payload_type: String,
    pub payload: String,
    pub signatures: Vec<DsseSignature>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DsseSignature {
    #[serde(default)]
    pub keyid: String,
    pub sig: String,
}

/// Extracted and verified Fulcio GitHub Actions identity claims.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedFulcioIdentity {
    pub issuer: String,
    pub build_signer_uri: String,
    pub job_workflow_sha: String,
    pub runner_environment: String,
    pub source_repository_uri: String,
    pub source_repository_digest: String,
    pub source_repository_ref: String,
    pub source_repository_id: String,
    pub source_repository_owner_uri: Option<String>,
    pub source_repository_owner_id: Option<String>,
    pub build_trigger: String,
}

/// Verified receipt returned after all cryptographic, X.509, 8-OID, and policy
/// checks pass.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedBundle {
    pub claim: Claim,
    pub identity: VerifiedFulcioIdentity,
    pub payload_type: String,
}

/// Compute the canonical DSSEv1 Pre-Authentication Encoding (PAE):
/// `"DSSEv1 " + len(payloadType) + " " + payloadType + " " + len(payload) + " "
/// + payload`.
pub fn dsse_pae(payload_type: &str, payload: &[u8]) -> Vec<u8> {
    let prefix = format!(
        "DSSEv1 {} {} {} ",
        payload_type.len(),
        payload_type,
        payload.len()
    );
    let mut out = Vec::with_capacity(prefix.len() + payload.len());
    out.extend_from_slice(prefix.as_bytes());
    out.extend_from_slice(payload);
    out
}

/// Parse a `Bundle0_3` JSON string and verify it offline against `trust_root`,
/// `policy`, and `now_unix`.
pub fn verify_bundle_json(
    bundle_json: &str,
    trust_root: &TrustRoot,
    policy: &VerificationPolicy,
    now_unix: i64,
) -> Result<VerifiedBundle, SigstoreError> {
    let bundle: Bundle0_3 = serde_json::from_str(bundle_json)
        .map_err(|e| SigstoreError::BundleParse(e.to_string()))?;
    verify_bundle(&bundle, trust_root, policy, now_unix)
}

/// Offline verification of a parsed Sigstore `Bundle0_3`.
pub fn verify_bundle(
    bundle: &Bundle0_3,
    trust_root: &TrustRoot,
    policy: &VerificationPolicy,
    now_unix: i64,
) -> Result<VerifiedBundle, SigstoreError> {
    if bundle.media_type != BUNDLE_V0_3_MEDIA_TYPE {
        return Err(SigstoreError::InvalidMediaType(bundle.media_type.clone()));
    }

    // 1. Decode leaf certificate (and any optional intermediates).
    let (leaf_cert, intermediates) = decode_bundle_certs(&bundle.verification_material)?;

    // 2 & 3. Verify certificate chain, DSSE signature, and (when present) Rekor
    // transparency log.
    // - If `tlogEntries` is empty, enforce leaf/chain validity strictly against
    //   `now_unix`.
    // - If `tlogEntries` is non-empty, verify at least one Rekor entry
    //   cryptographically
    //   (SET signature + canonicalizedBody payloadHash/signature/verifier +
    // integratedTime <= now_unix + 60)
    //   and check the certificate chain validity window at `integratedTime`.
    let payload_bytes = if bundle.verification_material.tlog_entries.is_empty() {
        verify_cert_chain(&leaf_cert, &intermediates, trust_root, now_unix)?;
        let (payload_bytes, _verified_sig) = verify_dsse_envelope(&bundle.dsse_envelope, &leaf_cert)?;
        payload_bytes
    } else {
        let (payload_bytes, verified_sig) = verify_dsse_envelope(&bundle.dsse_envelope, &leaf_cert)?;
        verify_tlog_entries(
            &bundle.verification_material.tlog_entries,
            &verified_sig,
            &payload_bytes,
            &leaf_cert,
            &intermediates,
            trust_root,
            now_unix,
        )?;
        payload_bytes
    };

    // 4. Parse and validate all 8 GitHub Actions Fulcio X.509 v3 extensions.
    let identity = extract_and_verify_fulcio_oids(&leaf_cert, policy)?;

    // 5. Deserialize and validate the signed `Claim` against policy and
    // certificate identity.
    let claim = parse_claim_payload(&bundle.dsse_envelope.payload_type, &payload_bytes)?;

    if claim.schema_version != 2 {
        return Err(SigstoreError::ClaimPolicy(format!(
            "claim schema_version must be 2, got {}",
            claim.schema_version
        )));
    }
    if claim.cas_epoch != policy.cas_epoch {
        return Err(SigstoreError::ClaimPolicy(format!(
            "claim cas_epoch {} does not match manifest cas_epoch {}",
            claim.cas_epoch, policy.cas_epoch
        )));
    }
    if claim.job_workflow_sha != identity.job_workflow_sha {
        return Err(SigstoreError::ClaimPolicy(format!(
            "claim job_workflow_sha `{}` does not match Fulcio .1.9 SHA `{}`",
            claim.job_workflow_sha, identity.job_workflow_sha
        )));
    }
    if !policy
        .trusted_engine_shas
        .iter()
        .any(|s| s == &claim.job_workflow_sha)
    {
        return Err(SigstoreError::ClaimPolicy(format!(
            "job_workflow_sha `{}` is not in trusted_engine_shas",
            claim.job_workflow_sha
        )));
    }
    if claim.commit_sha != identity.source_repository_digest {
        return Err(SigstoreError::ClaimPolicy(format!(
            "claim commit_sha `{}` does not match Fulcio .1.13 digest `{}`",
            claim.commit_sha, identity.source_repository_digest
        )));
    }
    if let Some(claim_ref) = &claim.source_ref
        && claim_ref != &identity.source_repository_ref
    {
        return Err(SigstoreError::ClaimPolicy(format!(
            "claim source_ref `{claim_ref}` does not match Fulcio .1.14 ref `{}`",
            identity.source_repository_ref
        )));
    }
    if let Some(claim_event) = &claim.event_name
        && claim_event != &identity.build_trigger
    {
        return Err(SigstoreError::ClaimPolicy(format!(
            "claim event_name `{claim_event}` does not match Fulcio .1.20 trigger `{}`",
            identity.build_trigger
        )));
    }

    Ok(VerifiedBundle {
        claim,
        identity,
        payload_type: bundle.dsse_envelope.payload_type.clone(),
    })
}

fn parse_claim_payload(payload_type: &str, payload_bytes: &[u8]) -> Result<Claim, SigstoreError> {
    if let Ok(claim) = Claim::from_json_slice(payload_bytes) {
        return Ok(claim);
    }
    if payload_type == "application/vnd.in-toto+json" {
        #[derive(Deserialize)]
        struct InTotoStatement {
            predicate: serde_json::Value,
        }
        if let Ok(stmt) = serde_json::from_slice::<InTotoStatement>(payload_bytes)
            && let Ok(pred_bytes) = serde_json::to_vec(&stmt.predicate)
            && let Ok(claim) = Claim::from_json_slice(&pred_bytes)
        {
            return Ok(claim);
        }
    }
    Err(SigstoreError::ClaimPolicy(
        "DSSE payload is not a valid Claim (v2) JSON document".to_string(),
    ))
}

fn decode_bundle_certs(
    vm: &VerificationMaterial,
) -> Result<(Certificate, Vec<Certificate>), SigstoreError> {
    let mut intermediates = Vec::new();
    let leaf_b64 = if let Some(cert_mat) = &vm.certificate {
        if let Some(chain) = &vm.x509_certificate_chain {
            for extra in &chain.certificates {
                let der = decode_b64("verificationMaterial.x509CertificateChain", &extra.raw_bytes)?;
                let c = Certificate::from_der(&der).map_err(|e| {
                    SigstoreError::Certificate(format!("invalid intermediate cert DER: {e}"))
                })?;
                intermediates.push(c);
            }
        }
        &cert_mat.raw_bytes
    } else if let Some(chain) = &vm.x509_certificate_chain {
        let Some(first) = chain.certificates.first() else {
            return Err(SigstoreError::Certificate(
                "x509CertificateChain is empty".to_string(),
            ));
        };
        for extra in chain.certificates.iter().skip(1) {
            let der = decode_b64("verificationMaterial.x509CertificateChain", &extra.raw_bytes)?;
            let c = Certificate::from_der(&der).map_err(|e| {
                SigstoreError::Certificate(format!("invalid intermediate cert DER: {e}"))
            })?;
            intermediates.push(c);
        }
        &first.raw_bytes
    } else {
        return Err(SigstoreError::Certificate(
            "verificationMaterial is missing certificate.rawBytes".to_string(),
        ));
    };

    let leaf_der = decode_b64("verificationMaterial.certificate.rawBytes", leaf_b64)?;
    let leaf = Certificate::from_der(&leaf_der)
        .map_err(|e| SigstoreError::Certificate(format!("invalid leaf certificate DER: {e}")))?;
    Ok((leaf, intermediates))
}

fn decode_b64(field: &'static str, input: &str) -> Result<Vec<u8>, SigstoreError> {
    BASE64_STD
        .decode(input.trim())
        .map_err(|e| SigstoreError::Base64Decode {
            field,
            reason: e.to_string(),
        })
}

fn verify_cert_chain(
    leaf: &Certificate,
    intermediates: &[Certificate],
    trust_root: &TrustRoot,
    now_unix: i64,
) -> Result<(), SigstoreError> {
    if trust_root.roots.is_empty() {
        return Err(SigstoreError::ChainVerification(
            "empty TrustRoot".to_string(),
        ));
    }

    // Leaf must not be a CA and must be valid at `now_unix`.
    check_validity_window(leaf, now_unix, "leaf")?;
    if is_ca_cert(leaf)? {
        return Err(SigstoreError::ChainVerification(
            "leaf certificate must not have BasicConstraints CA=true".to_string(),
        ));
    }

    // Walk up from leaf through optional intermediates (bounded depth) to a
    // trusted root CA.
    let mut current = leaf;
    let max_depth = intermediates.len() + 1;
    for _ in 0..max_depth {
        // First check if a root CA in TrustRoot directly issued `current`.
        for root in &trust_root.roots {
            if current.tbs_certificate.issuer == root.tbs_certificate.subject
                && is_ca_cert(root)?
            {
                check_validity_window(root, now_unix, "root CA")?;
                if verify_cert_signature(current, root).is_ok() {
                    return Ok(());
                }
            }
        }

        // Otherwise look for a matching intermediate CA.
        let mut advanced = false;
        for inter in intermediates {
            if current.tbs_certificate.issuer == inter.tbs_certificate.subject
                && inter.tbs_certificate.subject != current.tbs_certificate.subject
                && is_ca_cert(inter)?
            {
                check_validity_window(inter, now_unix, "intermediate CA")?;
                verify_cert_signature(current, inter)?;
                current = inter;
                advanced = true;
                break;
            }
        }
        if !advanced {
            break;
        }
    }

    Err(SigstoreError::ChainVerification(
        "leaf certificate did not chain to any trusted CA in TrustRoot".to_string(),
    ))
}

fn check_validity_window(
    cert: &Certificate,
    now_unix: i64,
    label: &str,
) -> Result<(), SigstoreError> {
    let not_before = cert.tbs_certificate.validity.not_before.to_unix_duration().as_secs() as i64;
    let not_after = cert.tbs_certificate.validity.not_after.to_unix_duration().as_secs() as i64;
    if not_before > not_after {
        return Err(SigstoreError::ValidityWindow(format!(
            "{label} certificate has inverted validity window ({not_before} > {not_after})"
        )));
    }
    if now_unix < not_before {
        return Err(SigstoreError::ValidityWindow(format!(
            "{label} certificate is not yet valid (now={now_unix} < not_before={not_before})"
        )));
    }
    if now_unix > not_after {
        return Err(SigstoreError::ValidityWindow(format!(
            "{label} certificate has expired (now={now_unix} > not_after={not_after})"
        )));
    }
    Ok(())
}

fn is_ca_cert(cert: &Certificate) -> Result<bool, SigstoreError> {
    let Some(exts) = &cert.tbs_certificate.extensions else {
        return Ok(false);
    };
    let mut found = None;
    for ext in exts {
        if ext.extn_id == OID_BASIC_CONSTRAINTS {
            if found.is_some() {
                return Err(SigstoreError::Certificate(
                    "duplicate BasicConstraints extension".to_string(),
                ));
            }
            let bc = BasicConstraints::from_der(ext.extn_value.as_bytes()).map_err(|e| {
                SigstoreError::Certificate(format!("malformed BasicConstraints extension: {e}"))
            })?;
            found = Some(bc.ca);
        }
    }
    Ok(found.unwrap_or(false))
}

fn parse_p256_spki_pem(pem: &str) -> Result<VerifyingKey, SigstoreError> {
    let (label, spki_der) = der::pem::decode_vec(pem.as_bytes()).map_err(|e| {
        SigstoreError::Certificate(format!("invalid P-256 public key PEM: {e}"))
    })?;
    if label != "PUBLIC KEY" {
        return Err(SigstoreError::Certificate(format!(
            "unexpected PEM label `{label}` (expected `PUBLIC KEY`)"
        )));
    }
    let spki = SubjectPublicKeyInfoOwned::from_der(&spki_der)
        .map_err(|e| SigstoreError::Certificate(format!("invalid SPKI DER: {e}")))?;
    extract_p256_verifying_key_from_spki(&spki)
}

fn extract_p256_verifying_key_from_spki(
    spki: &SubjectPublicKeyInfoOwned,
) -> Result<VerifyingKey, SigstoreError> {
    if spki.algorithm.oid != OID_EC_PUBLIC_KEY {
        return Err(SigstoreError::Certificate(format!(
            "unsupported public key algorithm OID `{}` (expected ECDSA P-256)",
            spki.algorithm.oid
        )));
    }
    let curve_oid: ObjectIdentifier = spki
        .algorithm
        .parameters
        .as_ref()
        .ok_or_else(|| SigstoreError::Certificate("missing EC curve parameters".to_string()))?
        .decode_as()
        .map_err(|e| SigstoreError::Certificate(format!("invalid EC curve OID parameter: {e}")))?;
    if curve_oid != OID_SECP256R1 {
        return Err(SigstoreError::Certificate(format!(
            "unsupported EC curve OID `{curve_oid}` (expected P-256 / secp256r1)"
        )));
    }
    VerifyingKey::from_sec1_bytes(spki.subject_public_key.raw_bytes())
        .map_err(|e| SigstoreError::Certificate(format!("invalid P-256 public key bytes: {e}")))
}

fn extract_p256_verifying_key(cert: &Certificate) -> Result<VerifyingKey, SigstoreError> {
    extract_p256_verifying_key_from_spki(&cert.tbs_certificate.subject_public_key_info)
}

fn extract_p384_verifying_key(
    cert: &Certificate,
) -> Result<p384::ecdsa::VerifyingKey, SigstoreError> {
    let spki = &cert.tbs_certificate.subject_public_key_info;
    if spki.algorithm.oid != OID_EC_PUBLIC_KEY {
        return Err(SigstoreError::Certificate(format!(
            "unsupported public key algorithm OID `{}` (expected ECDSA P-384)",
            spki.algorithm.oid
        )));
    }
    let curve_oid: ObjectIdentifier = spki
        .algorithm
        .parameters
        .as_ref()
        .ok_or_else(|| SigstoreError::Certificate("missing EC curve parameters".to_string()))?
        .decode_as()
        .map_err(|e| SigstoreError::Certificate(format!("invalid EC curve OID parameter: {e}")))?;
    if curve_oid != OID_SECP384R1 {
        return Err(SigstoreError::Certificate(format!(
            "unsupported EC curve OID `{curve_oid}` (expected P-384 / secp384r1)"
        )));
    }
    p384::ecdsa::VerifyingKey::from_sec1_bytes(spki.subject_public_key.raw_bytes())
        .map_err(|e| SigstoreError::Certificate(format!("invalid P-384 public key bytes: {e}")))
}

fn verify_cert_signature(child: &Certificate, issuer: &Certificate) -> Result<(), SigstoreError> {
    let tbs_der = child
        .tbs_certificate
        .to_der()
        .map_err(|e| SigstoreError::Certificate(format!("failed to encode TBS DER: {e}")))?;

    if child.signature_algorithm.oid == OID_ECDSA_WITH_SHA256 {
        let issuer_key = extract_p256_verifying_key(issuer)?;
        let der_sig = DerSignature::from_bytes(child.signature.raw_bytes()).map_err(|e| {
            SigstoreError::ChainVerification(format!("malformed DER ECDSA P-256 cert signature: {e}"))
        })?;
        let sig = Signature::from_der(der_sig.as_bytes()).map_err(|e| {
            SigstoreError::ChainVerification(format!("invalid ECDSA P-256 cert signature: {e}"))
        })?;
        issuer_key
            .verify(&tbs_der, &sig)
            .map_err(|e| SigstoreError::ChainVerification(format!("cert signature mismatch: {e}")))
    } else if child.signature_algorithm.oid == OID_ECDSA_WITH_SHA384 {
        let issuer_key = extract_p384_verifying_key(issuer)?;
        let der_sig =
            p384::ecdsa::DerSignature::from_bytes(child.signature.raw_bytes()).map_err(|e| {
                SigstoreError::ChainVerification(format!(
                    "malformed DER ECDSA P-384 cert signature: {e}"
                ))
            })?;
        let sig = p384::ecdsa::Signature::from_der(der_sig.as_bytes()).map_err(|e| {
            SigstoreError::ChainVerification(format!("invalid ECDSA P-384 cert signature: {e}"))
        })?;
        issuer_key
            .verify(&tbs_der, &sig)
            .map_err(|e| SigstoreError::ChainVerification(format!("cert signature mismatch: {e}")))
    } else {
        Err(SigstoreError::ChainVerification(format!(
            "unsupported certificate signature algorithm `{}` (expected ecdsa-with-SHA256 or ecdsa-with-SHA384)",
            child.signature_algorithm.oid
        )))
    }
}

fn verify_dsse_envelope(
    env: &DsseEnvelope,
    leaf_cert: &Certificate,
) -> Result<(Vec<u8>, Vec<u8>), SigstoreError> {
    if !ALLOWED_DSSE_PAYLOAD_TYPES.contains(&env.payload_type.as_str()) {
        return Err(SigstoreError::DsseVerification(format!(
            "disallowed DSSE payloadType `{}`",
            env.payload_type
        )));
    }
    if env.signatures.is_empty() {
        return Err(SigstoreError::DsseVerification(
            "DSSE envelope contains zero signatures".to_string(),
        ));
    }

    let payload_bytes = decode_b64("dsseEnvelope.payload", &env.payload)?;
    let pae = dsse_pae(&env.payload_type, &payload_bytes);
    let leaf_key = extract_p256_verifying_key(leaf_cert)?;

    let mut verified_sig: Option<Vec<u8>> = None;
    for sig_entry in &env.signatures {
        let sig_bytes = decode_b64("dsseEnvelope.signatures[].sig", &sig_entry.sig)?;
        let Ok(der_sig) = DerSignature::from_bytes(&sig_bytes) else {
            continue;
        };
        let Ok(sig) = Signature::from_der(der_sig.as_bytes()) else {
            continue;
        };
        if leaf_key.verify(&pae, &sig).is_ok() {
            verified_sig = Some(sig_bytes);
            break;
        }
    }

    let Some(sig_bytes) = verified_sig else {
        return Err(SigstoreError::DsseVerification(
            "no valid ECDSA P-256 DSSE PAE signature matched the leaf certificate public key"
                .to_string(),
        ));
    };

    Ok((payload_bytes, sig_bytes))
}

fn verify_tlog_entries(
    entries: &[TlogEntry],
    dsse_sig_bytes: &[u8],
    payload_bytes: &[u8],
    leaf_cert: &Certificate,
    intermediates: &[Certificate],
    trust_root: &TrustRoot,
    now_unix: i64,
) -> Result<i64, SigstoreError> {
    if trust_root.rekor_keys.is_empty() {
        return Err(SigstoreError::TransparencyLog(
            "TrustRoot has no Rekor public verifying key configured".to_string(),
        ));
    }
    let expected_payload_sha256 = hex_encode(&Sha256::digest(payload_bytes));
    let leaf_der = leaf_cert
        .to_der()
        .map_err(|e| SigstoreError::Certificate(format!("failed to encode leaf cert DER: {e}")))?;

    let mut last_err = SigstoreError::TransparencyLog("no tlogEntries provided".to_string());
    for entry in entries {
        match verify_single_tlog_entry(
            entry,
            dsse_sig_bytes,
            &expected_payload_sha256,
            &leaf_der,
            leaf_cert,
            intermediates,
            trust_root,
            now_unix,
        ) {
            Ok(integrated_time) => return Ok(integrated_time),
            Err(e) => last_err = e,
        }
    }
    Err(last_err)
}

#[allow(clippy::too_many_arguments)]
fn verify_single_tlog_entry(
    entry: &TlogEntry,
    dsse_sig_bytes: &[u8],
    expected_payload_sha256: &str,
    leaf_der: &[u8],
    leaf_cert: &Certificate,
    intermediates: &[Certificate],
    trust_root: &TrustRoot,
    now_unix: i64,
) -> Result<i64, SigstoreError> {
    if entry.log_index < 0 {
        return Err(SigstoreError::TransparencyLog(format!(
            "invalid negative logIndex {}",
            entry.log_index
        )));
    }
    if entry.integrated_time <= 0 {
        return Err(SigstoreError::TransparencyLog(format!(
            "invalid non-positive integratedTime {}",
            entry.integrated_time
        )));
    }
    if entry.integrated_time > now_unix.saturating_add(MAX_TLOG_CLOCK_SKEW_SECS) {
        return Err(SigstoreError::TransparencyLog(format!(
            "Rekor integratedTime {} exceeds now_unix + {MAX_TLOG_CLOCK_SKEW_SECS} ({})",
            entry.integrated_time,
            now_unix.saturating_add(MAX_TLOG_CLOCK_SKEW_SECS)
        )));
    }

    // (a) Verify Rekor ECDSA P-256 SET signature over JCS canonicalized entry
    // metadata.
    let promise = entry.inclusion_promise.as_ref().ok_or_else(|| {
        SigstoreError::TransparencyLog(
            "tlogEntry is missing inclusionPromise.signedEntryTimestamp".to_string(),
        )
    })?;
    let set_der = decode_b64(
        "tlogEntries[].inclusionPromise.signedEntryTimestamp",
        &promise.signed_entry_timestamp,
    )?;
    let set_der_sig = DerSignature::from_bytes(&set_der).map_err(|e| {
        SigstoreError::TransparencyLog(format!("malformed DER Rekor SET signature: {e}"))
    })?;
    let set_sig = Signature::from_der(set_der_sig.as_bytes()).map_err(|e| {
        SigstoreError::TransparencyLog(format!("invalid ECDSA Rekor SET signature: {e}"))
    })?;

    let key_id_bytes = decode_b64("tlogEntries[].logId.keyId", &entry.log_id.key_id)?;
    if key_id_bytes.len() != 32 {
        return Err(SigstoreError::TransparencyLog(format!(
            "Rekor logId.keyId must decode to 32 bytes, got {}",
            key_id_bytes.len()
        )));
    }
    let log_id_hex = hex_encode(&key_id_bytes);

    #[derive(Serialize)]
    struct RekorSetPayload<'a> {
        body: &'a str,
        #[serde(rename = "integratedTime")]
        integrated_time: i64,
        #[serde(rename = "logID")]
        log_id: &'a str,
        #[serde(rename = "logIndex")]
        log_index: i64,
    }
    let set_payload = RekorSetPayload {
        body: &entry.canonicalized_body,
        integrated_time: entry.integrated_time,
        log_id: &log_id_hex,
        log_index: entry.log_index,
    };
    let set_jcs = to_jcs_bytes(&set_payload).map_err(|e| {
        SigstoreError::TransparencyLog(format!("failed to JCS-canonicalize Rekor SET payload: {e}"))
    })?;

    let set_verified = trust_root
        .rekor_keys
        .iter()
        .any(|rk| rk.verify(&set_jcs, &set_sig).is_ok());
    if !set_verified {
        return Err(SigstoreError::TransparencyLog(
            "Rekor inclusionPromise.signedEntryTimestamp failed ECDSA P-256 verification"
                .to_string(),
        ));
    }

    // (b) Decode `canonicalizedBody` (dsse v0.0.1) and bind payloadHash,
    // signature, and leaf cert.
    if entry.kind_version.kind != "dsse" || entry.kind_version.version != "0.0.1" {
        return Err(SigstoreError::TransparencyLog(format!(
            "unsupported tlogEntry kindVersion `{}:{}` (expected `dsse:0.0.1`)",
            entry.kind_version.kind, entry.kind_version.version
        )));
    }
    let body_bytes = decode_b64("tlogEntries[].canonicalizedBody", &entry.canonicalized_body)?;

    #[derive(Deserialize)]
    struct RekorDsseEntry {
        #[serde(rename = "apiVersion")]
        api_version: String,
        kind: String,
        spec: RekorDsseSpec,
    }
    #[derive(Deserialize)]
    struct RekorDsseSpec {
        #[serde(rename = "payloadHash")]
        payload_hash: RekorHash,
        #[serde(default)]
        signatures: Vec<RekorDsseSig>,
    }
    #[derive(Deserialize)]
    struct RekorHash {
        algorithm: String,
        value: String,
    }
    #[derive(Deserialize)]
    struct RekorDsseSig {
        signature: String,
        verifier: String,
    }

    let body_entry: RekorDsseEntry = serde_json::from_slice(&body_bytes).map_err(|e| {
        SigstoreError::TransparencyLog(format!(
            "failed to parse decoded tlogEntry canonicalizedBody as dsse v0.0.1 JSON: {e}"
        ))
    })?;
    if body_entry.kind != "dsse" || body_entry.api_version != "0.0.1" {
        return Err(SigstoreError::TransparencyLog(format!(
            "unexpected canonicalizedBody kind/apiVersion `{}:{}` (expected `dsse:0.0.1`)",
            body_entry.kind, body_entry.api_version
        )));
    }
    if body_entry.spec.payload_hash.algorithm != "sha256"
        || body_entry.spec.payload_hash.value != expected_payload_sha256
    {
        return Err(SigstoreError::TransparencyLog(format!(
            "Rekor dsse spec.payloadHash mismatch: expected sha256:{expected_payload_sha256}, got {}:{}",
            body_entry.spec.payload_hash.algorithm, body_entry.spec.payload_hash.value
        )));
    }
    let Some(sig0) = body_entry.spec.signatures.first() else {
        return Err(SigstoreError::TransparencyLog(
            "Rekor dsse canonicalizedBody contains zero signatures".to_string(),
        ));
    };
    let rekor_sig_bytes = decode_b64(
        "tlogEntries[].canonicalizedBody.spec.signatures[0].signature",
        &sig0.signature,
    )?;
    if rekor_sig_bytes != dsse_sig_bytes {
        return Err(SigstoreError::TransparencyLog(
            "Rekor dsse spec.signatures[0].signature does not match DSSE envelope signature"
                .to_string(),
        ));
    }
    let verifier_pem_bytes = decode_b64(
        "tlogEntries[].canonicalizedBody.spec.signatures[0].verifier",
        &sig0.verifier,
    )?;
    let verifier_pem = std::str::from_utf8(&verifier_pem_bytes).map_err(|e| {
        SigstoreError::TransparencyLog(format!("Rekor verifier PEM is not valid UTF-8: {e}"))
    })?;
    let verifier_cert = Certificate::from_pem(verifier_pem).map_err(|e| {
        SigstoreError::TransparencyLog(format!("Rekor verifier is not a valid X.509 PEM: {e}"))
    })?;
    let verifier_der = verifier_cert.to_der().map_err(|e| {
        SigstoreError::TransparencyLog(format!("failed to encode Rekor verifier DER: {e}"))
    })?;
    if verifier_der != leaf_der {
        return Err(SigstoreError::TransparencyLog(
            "Rekor dsse spec.signatures[0].verifier does not match bundle leaf certificate"
                .to_string(),
        ));
    }

    // (c) Verify the certificate chain validity window at Rekor's
    // `integratedTime`.
    verify_cert_chain(leaf_cert, intermediates, trust_root, entry.integrated_time)?;

    Ok(entry.integrated_time)
}

/// Decode a Fulcio extension value supporting BOTH:
/// - Fulcio v2 ASN.1 DER `UTF8String`-wrapped bytes (`0x0C <len> <utf8>`), AND
/// - Fulcio v1 raw UTF-8 `OCTET STRING` bytes.
fn decode_fulcio_ext_string(oid: &ObjectIdentifier, raw: &[u8]) -> Result<String, SigstoreError> {
    if raw.is_empty() {
        return Err(SigstoreError::FulcioExtension {
            oid: oid.to_string(),
            reason: "extension value is empty".to_string(),
        });
    }

    // Attempt strict Fulcio v2 DER UTF8String decoding first (must consume
    // entire byte slice).
    if let Ok(utf8_ref) = Utf8StringRef::from_der(raw) {
        let s = utf8_ref.as_str();
        if s.is_empty() {
            return Err(SigstoreError::FulcioExtension {
                oid: oid.to_string(),
                reason: "DER UTF8String extension value is empty".to_string(),
            });
        }
        return Ok(s.to_string());
    }

    // Fallback to Fulcio v1 raw UTF-8 OCTET STRING bytes.
    let s = std::str::from_utf8(raw).map_err(|e| SigstoreError::FulcioExtension {
        oid: oid.to_string(),
        reason: format!("extension value is neither valid DER UTF8String nor raw UTF-8: {e}"),
    })?;
    if s.is_empty() || s.bytes().any(|b| b < 0x20 || b == 0x7f) {
        return Err(SigstoreError::FulcioExtension {
            oid: oid.to_string(),
            reason: "raw extension string contains control characters or is empty".to_string(),
        });
    }
    Ok(s.to_string())
}

fn extract_and_verify_fulcio_oids(
    leaf_cert: &Certificate,
    policy: &VerificationPolicy,
) -> Result<VerifiedFulcioIdentity, SigstoreError> {
    let Some(exts) = &leaf_cert.tbs_certificate.extensions else {
        return Err(SigstoreError::FulcioExtension {
            oid: OID_FULCIO_ISSUER.to_string(),
            reason: "leaf certificate contains no X.509 v3 extensions".to_string(),
        });
    };

    let mut ext_map: BTreeMap<ObjectIdentifier, &[u8]> = BTreeMap::new();
    for ext in exts {
        if ext_map
            .insert(ext.extn_id, ext.extn_value.as_bytes())
            .is_some()
        {
            return Err(SigstoreError::FulcioExtension {
                oid: ext.extn_id.to_string(),
                reason: "duplicate X.509 extension OID is forbidden".to_string(),
            });
        }
    }

    let get_oid = |oid: ObjectIdentifier| -> Result<String, SigstoreError> {
        let Some(&raw) = ext_map.get(&oid) else {
            return Err(SigstoreError::FulcioExtension {
                oid: oid.to_string(),
                reason: "required Fulcio extension is missing".to_string(),
            });
        };
        decode_fulcio_ext_string(&oid, raw)
    };

    // 1. .1.8 (Issuer) == "https://token.actions.githubusercontent.com"
    let issuer = get_oid(OID_FULCIO_ISSUER)?;
    if issuer != GITHUB_ACTIONS_ISSUER {
        return Err(SigstoreError::FulcioExtension {
            oid: OID_FULCIO_ISSUER.to_string(),
            reason: format!("expected `{GITHUB_ACTIONS_ISSUER}`, got `{issuer}`"),
        });
    }

    // 2. .1.9 (BuildSignerURI) matches
    // `[https://github.com/]<slug>/<trusted_workflow_path>@<40-hex-sha>`
    let build_signer_uri = get_oid(OID_FULCIO_BUILD_SIGNER_URI)?;
    let expected_suffix_prefix = format!("{}/{}@", policy.repo_slug, policy.trusted_workflow_path);
    let expected_https_prefix = format!("https://github.com/{expected_suffix_prefix}");

    let job_workflow_sha = build_signer_uri
        .strip_prefix(&expected_https_prefix)
        .or_else(|| build_signer_uri.strip_prefix(&expected_suffix_prefix))
        .ok_or_else(|| SigstoreError::FulcioExtension {
            oid: OID_FULCIO_BUILD_SIGNER_URI.to_string(),
            reason: format!(
                "BuildSignerURI `{build_signer_uri}` does not match `{expected_https_prefix}<sha>`"
            ),
        })?
        .to_string();
    if !is_lower_hex(&job_workflow_sha, 40) {
        return Err(SigstoreError::FulcioExtension {
            oid: OID_FULCIO_BUILD_SIGNER_URI.to_string(),
            reason: format!(
                "BuildSignerURI ref `{job_workflow_sha}` must be a pinned 40-lowercase-hex commit SHA"
            ),
        });
    }

    // 3. .1.11 (RunnerEnvironment) == "github-hosted"
    let runner_environment = get_oid(OID_FULCIO_RUNNER_ENV)?;
    if runner_environment != GITHUB_HOSTED_RUNNER_ENV {
        return Err(SigstoreError::FulcioExtension {
            oid: OID_FULCIO_RUNNER_ENV.to_string(),
            reason: format!("expected `{GITHUB_HOSTED_RUNNER_ENV}`, got `{runner_environment}`"),
        });
    }

    // 4. .1.12 (SourceRepositoryURI) == "https://github.com/<slug>"
    let source_repository_uri = get_oid(OID_FULCIO_SOURCE_REPO_URI)?;
    let expected_repo_uri = format!("https://github.com/{}", policy.repo_slug);
    if source_repository_uri != expected_repo_uri {
        return Err(SigstoreError::FulcioExtension {
            oid: OID_FULCIO_SOURCE_REPO_URI.to_string(),
            reason: format!("expected `{expected_repo_uri}`, got `{source_repository_uri}`"),
        });
    }

    // 5. .1.13 (SourceRepositoryDigest) non-empty 40-hex commit SHA
    let source_repository_digest = get_oid(OID_FULCIO_SOURCE_REPO_DIGEST)?;
    if !is_lower_hex(&source_repository_digest, 40) {
        return Err(SigstoreError::FulcioExtension {
            oid: OID_FULCIO_SOURCE_REPO_DIGEST.to_string(),
            reason: format!(
                "expected 40 lowercase hex commit SHA, got `{source_repository_digest}`"
            ),
        });
    }

    // 6. .1.20 (BuildTrigger) in {"merge_group", "push"}
    let build_trigger = get_oid(OID_FULCIO_BUILD_TRIGGER)?;
    if build_trigger != "push" && build_trigger != "merge_group" {
        return Err(SigstoreError::FulcioExtension {
            oid: OID_FULCIO_BUILD_TRIGGER.to_string(),
            reason: format!(
                "expected `push` or `merge_group`, got `{build_trigger}`"
            ),
        });
    }

    // 7. .1.14 (SourceRepositoryRef) bound strictly to .1.20 (BuildTrigger)
    let source_repository_ref = get_oid(OID_FULCIO_SOURCE_REPO_REF)?;
    let push_ref = format!("refs/heads/{}", policy.default_branch);
    let mg_prefix = format!("refs/heads/gh-readonly-queue/{}/", policy.default_branch);

    match build_trigger.as_str() {
        "push" => {
            if source_repository_ref != push_ref {
                return Err(SigstoreError::FulcioExtension {
                    oid: OID_FULCIO_SOURCE_REPO_REF.to_string(),
                    reason: format!(
                        "for trigger `push`, expected `{push_ref}`, got `{source_repository_ref}`"
                    ),
                });
            }
        }
        "merge_group" => {
            let valid_mg = source_repository_ref
                .strip_prefix(&mg_prefix)
                .is_some_and(|suffix| !suffix.is_empty());
            if !valid_mg {
                return Err(SigstoreError::FulcioExtension {
                    oid: OID_FULCIO_SOURCE_REPO_REF.to_string(),
                    reason: format!(
                        "for trigger `merge_group`, expected prefix `{mg_prefix}<non-empty>`, got `{source_repository_ref}`"
                    ),
                });
            }
        }
        _ => unreachable!(),
    }

    // 8. .1.15 (SourceRepositoryId) == configured numeric repo.id
    let source_repository_id = get_oid(OID_FULCIO_SOURCE_REPO_ID)?;
    if source_repository_id != policy.repo_id {
        return Err(SigstoreError::FulcioExtension {
            oid: OID_FULCIO_SOURCE_REPO_ID.to_string(),
            reason: format!("expected `{}`, got `{source_repository_id}`", policy.repo_id),
        });
    }

    // 9. .1.16 (SourceRepositoryOwnerURI) == "https://github.com/<owner>"
    // (verified whenever present or when repo_owner_id is enforced)
    let expected_owner_uri = policy
        .repo_slug
        .split_once('/')
        .map(|(owner, _)| format!("https://github.com/{owner}"));
    let source_repository_owner_uri = if ext_map.contains_key(&OID_FULCIO_SOURCE_REPO_OWNER_URI)
        || policy.repo_owner_id.is_some()
    {
        let owner_uri = get_oid(OID_FULCIO_SOURCE_REPO_OWNER_URI)?;
        if let Some(expected) = &expected_owner_uri
            && &owner_uri != expected
        {
            return Err(SigstoreError::FulcioExtension {
                oid: OID_FULCIO_SOURCE_REPO_OWNER_URI.to_string(),
                reason: format!("expected `{expected}`, got `{owner_uri}`"),
            });
        }
        Some(owner_uri)
    } else {
        None
    };

    // 10. .1.17 (SourceRepositoryOwnerId) == configured numeric repo_owner_id
    // when enforced
    let source_repository_owner_id = if let Some(expected_owner_id) = &policy.repo_owner_id {
        let owner_id = get_oid(OID_FULCIO_SOURCE_REPO_OWNER_ID)?;
        if &owner_id != expected_owner_id {
            return Err(SigstoreError::FulcioExtension {
                oid: OID_FULCIO_SOURCE_REPO_OWNER_ID.to_string(),
                reason: format!("expected `{expected_owner_id}`, got `{owner_id}`"),
            });
        }
        Some(owner_id)
    } else if ext_map.contains_key(&OID_FULCIO_SOURCE_REPO_OWNER_ID) {
        Some(get_oid(OID_FULCIO_SOURCE_REPO_OWNER_ID)?)
    } else {
        None
    };

    Ok(VerifiedFulcioIdentity {
        issuer,
        build_signer_uri,
        job_workflow_sha,
        runner_environment,
        source_repository_uri,
        source_repository_digest,
        source_repository_ref,
        source_repository_id,
        source_repository_owner_uri,
        source_repository_owner_id,
        build_trigger,
    })
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use std::str::FromStr as _;
    use std::time::Duration;

    use anneal_ci_model::{ActionDigest, CheckOutcome, ClaimPayload, TargetArch};
    use der::asn1::{BitString, OctetString, UtcTime};
    use p256::ecdsa::SigningKey;
    use p256::ecdsa::signature::Signer as _;
    use x509_cert::Version;
    use x509_cert::ext::Extension;
    use x509_cert::name::Name;
    use x509_cert::serial_number::SerialNumber;
    use x509_cert::spki::{AlgorithmIdentifierOwned, SubjectPublicKeyInfoOwned};
    use x509_cert::time::{Time, Validity};
    use x509_cert::TbsCertificate;

    #[derive(Clone, Copy)]
    enum ExtEncoding {
        FulcioV2Utf8String,
        FulcioV1RawOctets,
    }

    struct TestPki {
        ca_key: SigningKey,
        ca_cert: Certificate,
        trust_root: TrustRoot,
    }

    impl TestPki {
        fn new(seed: u8, not_before: u64, not_after: u64) -> Self {
            let ca_key = SigningKey::from_bytes(&[seed; 32].into()).unwrap();
            let ca_name = Name::from_str("CN=Test Fulcio Root CA").unwrap();
            let bc = BasicConstraints {
                ca: true,
                path_len_constraint: Some(1),
            };
            let bc_ext = Extension {
                extn_id: OID_BASIC_CONSTRAINTS,
                critical: true,
                extn_value: OctetString::new(bc.to_der().unwrap()).unwrap(),
            };
            let ca_cert = sign_cert(
                1,
                &ca_name,
                &ca_name,
                not_before,
                not_after,
                &ca_key,
                &ca_key,
                vec![bc_ext],
            );
            let ca_der = ca_cert.to_der().unwrap();
            let trust_root = TrustRoot::from_der_certs(&[ca_der]).unwrap();
            Self {
                ca_key,
                ca_cert,
                trust_root,
            }
        }

        fn mint_leaf(
            &self,
            leaf_seed: u8,
            not_before: u64,
            not_after: u64,
            fulcio_exts: &[(ObjectIdentifier, String)],
            encoding: ExtEncoding,
        ) -> (SigningKey, Certificate) {
            let leaf_key = SigningKey::from_bytes(&[leaf_seed; 32].into()).unwrap();
            let leaf_name = Name::from_str("CN=GitHub Actions Leaf").unwrap();
            let mut exts = Vec::with_capacity(fulcio_exts.len());
            for (oid, val) in fulcio_exts {
                let bytes = match encoding {
                    ExtEncoding::FulcioV2Utf8String => {
                        Utf8StringRef::new(val).unwrap().to_der().unwrap()
                    }
                    ExtEncoding::FulcioV1RawOctets => val.as_bytes().to_vec(),
                };
                exts.push(Extension {
                    extn_id: *oid,
                    critical: false,
                    extn_value: OctetString::new(bytes).unwrap(),
                });
            }
            let cert = sign_cert(
                42,
                &self.ca_cert.tbs_certificate.subject,
                &leaf_name,
                not_before,
                not_after,
                &leaf_key,
                &self.ca_key,
                exts,
            );
            (leaf_key, cert)
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_cert(
        serial: u8,
        issuer: &Name,
        subject: &Name,
        not_before: u64,
        not_after: u64,
        subject_key: &SigningKey,
        issuer_key: &SigningKey,
        extensions: Vec<Extension>,
    ) -> Certificate {
        let verifying_key = subject_key.verifying_key();
        let pub_bytes = verifying_key.to_encoded_point(false);

        let spki = SubjectPublicKeyInfoOwned {
            algorithm: AlgorithmIdentifierOwned {
                oid: OID_EC_PUBLIC_KEY,
                parameters: Some(der::Any::encode_from(&OID_SECP256R1).unwrap()),
            },
            subject_public_key: BitString::from_bytes(pub_bytes.as_bytes()).unwrap(),
        };

        let sig_alg = AlgorithmIdentifierOwned {
            oid: OID_ECDSA_WITH_SHA256,
            parameters: None,
        };

        let tbs = TbsCertificate {
            version: Version::V3,
            serial_number: SerialNumber::new(&[serial]).unwrap(),
            signature: sig_alg.clone(),
            issuer: issuer.clone(),
            validity: Validity {
                not_before: Time::UtcTime(
                    UtcTime::from_unix_duration(Duration::from_secs(not_before)).unwrap(),
                ),
                not_after: Time::UtcTime(
                    UtcTime::from_unix_duration(Duration::from_secs(not_after)).unwrap(),
                ),
            },
            subject: subject.clone(),
            subject_public_key_info: spki,
            issuer_unique_id: None,
            subject_unique_id: None,
            extensions: Some(extensions),
        };

        let tbs_der = tbs.to_der().unwrap();
        let sig: DerSignature = issuer_key.sign(&tbs_der);

        Certificate {
            tbs_certificate: tbs,
            signature_algorithm: sig_alg,
            signature: BitString::from_bytes(sig.as_bytes()).unwrap(),
        }
    }

    fn default_policy() -> VerificationPolicy {
        VerificationPolicy {
            repo_slug: "google/anneal".to_string(),
            repo_id: "1470611610".to_string(),
            repo_owner_id: Some("1342004".to_string()),
            default_branch: "main".to_string(),
            trusted_workflow_path: ".github/workflows/_ci-trusted-impl.yml".to_string(),
            trusted_engine_shas: vec!["1111111111111111111111111111111111111111".to_string()],
            cas_epoch: 7,
        }
    }

    fn default_fulcio_exts(trigger: &str, git_ref: &str) -> Vec<(ObjectIdentifier, String)> {
        vec![
            (OID_FULCIO_ISSUER, GITHUB_ACTIONS_ISSUER.to_string()),
            (
                OID_FULCIO_BUILD_SIGNER_URI,
                "https://github.com/google/anneal/.github/workflows/_ci-trusted-impl.yml@1111111111111111111111111111111111111111".to_string(),
            ),
            (OID_FULCIO_RUNNER_ENV, GITHUB_HOSTED_RUNNER_ENV.to_string()),
            (
                OID_FULCIO_SOURCE_REPO_URI,
                "https://github.com/google/anneal".to_string(),
            ),
            (OID_FULCIO_SOURCE_REPO_DIGEST, "2".repeat(40)),
            (OID_FULCIO_SOURCE_REPO_REF, git_ref.to_string()),
            (OID_FULCIO_SOURCE_REPO_ID, "1470611610".to_string()),
            (
                OID_FULCIO_SOURCE_REPO_OWNER_URI,
                "https://github.com/google".to_string(),
            ),
            (OID_FULCIO_SOURCE_REPO_OWNER_ID, "1342004".to_string()),
            (OID_FULCIO_BUILD_TRIGGER, trigger.to_string()),
        ]
    }

    fn default_claim() -> Claim {
        Claim {
            schema_version: 2,
            cas_epoch: 7,
            job_workflow_sha: "1".repeat(40),
            commit_sha: "2".repeat(40),
            created_at_unix: 1_750_000_000,
            source_ref: None,
            event_name: None,
            payload: ClaimPayload::Check {
                check_id: "audit-pass1".to_string(),
                action_digest: ActionDigest::parse(format!("asha256-{}", "a".repeat(64))).unwrap(),
                outcome: CheckOutcome::Passed,
                arch: TargetArch::X86_64,
                shard: None,
            },
        }
    }

    fn make_bundle(leaf_key: &SigningKey, leaf_cert: &Certificate, claim: &Claim) -> Bundle0_3 {
        let payload_type = "application/vnd.anneal.ci.claim.v2+json";
        let payload_bytes = serde_json::to_vec(claim).unwrap();
        let pae = dsse_pae(payload_type, &payload_bytes);
        let sig: DerSignature = leaf_key.sign(&pae);
        Bundle0_3 {
            media_type: BUNDLE_V0_3_MEDIA_TYPE.to_string(),
            verification_material: VerificationMaterial {
                certificate: Some(X509CertMaterial {
                    raw_bytes: BASE64_STD.encode(leaf_cert.to_der().unwrap()),
                }),
                x509_certificate_chain: None,
                tlog_entries: Vec::new(),
            },
            dsse_envelope: DsseEnvelope {
                payload_type: payload_type.to_string(),
                payload: BASE64_STD.encode(&payload_bytes),
                signatures: vec![DsseSignature {
                    keyid: String::new(),
                    sig: BASE64_STD.encode(sig.as_bytes()),
                }],
            },
        }
    }

    #[test]
    fn verifies_valid_bundle_for_both_fulcio_v1_and_v2_and_both_triggers() {
        let now = 1_750_000_500i64;
        let pki = TestPki::new(0x11, 1_700_000_000, 1_900_000_000);
        let policy = default_policy();
        let claim = default_claim();

        // Test PEM round-trip for TrustRoot as well.
        let pem = pki.trust_root.to_pem_strings().unwrap().join("\n");
        let pem_root = TrustRoot::from_pem(&pem).unwrap();

        // Fulcio v2 (UTF8String) + merge_group
        let exts_mg = default_fulcio_exts(
            "merge_group",
            "refs/heads/gh-readonly-queue/main/pr-42-deadbeef",
        );
        let (k1, c1) = pki.mint_leaf(
            0x22,
            1_750_000_000,
            1_750_001_000,
            &exts_mg,
            ExtEncoding::FulcioV2Utf8String,
        );
        let b1 = make_bundle(&k1, &c1, &claim);
        let json1 = serde_json::to_string(&b1).unwrap();
        let verified1 = verify_bundle_json(&json1, &pem_root, &policy, now).unwrap();
        assert_eq!(verified1.claim, claim);
        assert_eq!(verified1.identity.build_trigger, "merge_group");

        // Fulcio v1 (raw OCTET STRING) + push on refs/heads/main
        let exts_push = default_fulcio_exts("push", "refs/heads/main");
        let (k2, c2) = pki.mint_leaf(
            0x33,
            1_750_000_000,
            1_750_001_000,
            &exts_push,
            ExtEncoding::FulcioV1RawOctets,
        );
        let b2 = make_bundle(&k2, &c2, &claim);
        let verified2 = verify_bundle(&b2, &pki.trust_root, &policy, now).unwrap();
        assert_eq!(verified2.identity.build_trigger, "push");
        assert_eq!(verified2.identity.source_repository_ref, "refs/heads/main");
    }

    #[test]
    fn rejects_wrong_trust_root_tampered_dsse_and_expired_cert() {
        let now = 1_750_000_500i64;
        let pki = TestPki::new(0x11, 1_700_000_000, 1_900_000_000);
        let other_pki = TestPki::new(0x99, 1_700_000_000, 1_900_000_000);
        let policy = default_policy();
        let claim = default_claim();

        let exts = default_fulcio_exts("push", "refs/heads/main");
        let (k, c) = pki.mint_leaf(
            0x22,
            1_750_000_000,
            1_750_001_000,
            &exts,
            ExtEncoding::FulcioV2Utf8String,
        );
        let bundle = make_bundle(&k, &c, &claim);

        // Wrong CA trust root -> fail closed
        assert!(matches!(
            verify_bundle(&bundle, &other_pki.trust_root, &policy, now),
            Err(SigstoreError::ChainVerification(_))
        ));

        // Expired leaf cert -> fail closed
        assert!(matches!(
            verify_bundle(&bundle, &pki.trust_root, &policy, 1_750_001_001),
            Err(SigstoreError::ValidityWindow(_))
        ));

        // Not yet valid leaf cert -> fail closed
        assert!(matches!(
            verify_bundle(&bundle, &pki.trust_root, &policy, 1_749_999_999),
            Err(SigstoreError::ValidityWindow(_))
        ));

        // Tampered DSSE payload -> fail closed
        let mut tampered = bundle;
        let mut bad_claim = claim;
        bad_claim.cas_epoch = 8;
        tampered.dsse_envelope.payload =
            BASE64_STD.encode(serde_json::to_vec(&bad_claim).unwrap());
        assert!(matches!(
            verify_bundle(&tampered, &pki.trust_root, &policy, now),
            Err(SigstoreError::DsseVerification(_))
        ));
    }

    #[test]
    fn rejects_every_single_fulcio_oid_violation_and_policy_mismatch() {
        let now = 1_750_000_500i64;
        let pki = TestPki::new(0x11, 1_700_000_000, 1_900_000_000);
        let policy = default_policy();
        let claim = default_claim();

        let mutations: Vec<(&str, ObjectIdentifier, &str)> = vec![
            ("bad issuer", OID_FULCIO_ISSUER, "https://evil.example.com"),
            (
                "bad workflow path",
                OID_FULCIO_BUILD_SIGNER_URI,
                "https://github.com/google/anneal/.github/workflows/ci-pr.yml@1111111111111111111111111111111111111111",
            ),
            (
                "unpinned workflow ref",
                OID_FULCIO_BUILD_SIGNER_URI,
                "https://github.com/google/anneal/.github/workflows/_ci-trusted-impl.yml@refs/heads/main",
            ),
            ("self-hosted runner", OID_FULCIO_RUNNER_ENV, "self-hosted"),
            (
                "wrong repo uri",
                OID_FULCIO_SOURCE_REPO_URI,
                "https://github.com/attacker/anneal",
            ),
            ("bad commit sha", OID_FULCIO_SOURCE_REPO_DIGEST, "not-a-sha"),
            (
                "wrong ref for push",
                OID_FULCIO_SOURCE_REPO_REF,
                "refs/heads/feature-branch",
            ),
            ("wrong repo id", OID_FULCIO_SOURCE_REPO_ID, "9999999999"),
            (
                "wrong owner uri",
                OID_FULCIO_SOURCE_REPO_OWNER_URI,
                "https://github.com/attacker",
            ),
            ("wrong owner id", OID_FULCIO_SOURCE_REPO_OWNER_ID, "9999999"),
            ("pull_request trigger", OID_FULCIO_BUILD_TRIGGER, "pull_request"),
        ];

        for (label, target_oid, bad_val) in mutations {
            let mut exts = default_fulcio_exts("push", "refs/heads/main");
            for (oid, val) in &mut exts {
                if *oid == target_oid {
                    *val = bad_val.to_string();
                }
            }
            let (k, c) = pki.mint_leaf(
                0x44,
                1_750_000_000,
                1_750_001_000,
                &exts,
                ExtEncoding::FulcioV2Utf8String,
            );
            let bundle = make_bundle(&k, &c, &claim);
            let res = verify_bundle(&bundle, &pki.trust_root, &policy, now);
            assert!(
                matches!(res, Err(SigstoreError::FulcioExtension { .. })),
                "expected FulcioExtension error for `{label}`, got {res:?}"
            );
        }

        // Cross-trigger mismatch: merge_group trigger with refs/heads/main
        let cross_exts = default_fulcio_exts("merge_group", "refs/heads/main");
        let (k, c) = pki.mint_leaf(
            0x45,
            1_750_000_000,
            1_750_001_000,
            &cross_exts,
            ExtEncoding::FulcioV2Utf8String,
        );
        assert!(matches!(
            verify_bundle(&make_bundle(&k, &c, &claim), &pki.trust_root, &policy, now),
            Err(SigstoreError::FulcioExtension { .. })
        ));

        // Untrusted job_workflow_sha
        let mut untrusted_policy = policy.clone();
        untrusted_policy.trusted_engine_shas = vec!["9".repeat(40)];
        let good_exts = default_fulcio_exts("push", "refs/heads/main");
        let (k_ok, c_ok) = pki.mint_leaf(
            0x46,
            1_750_000_000,
            1_750_001_000,
            &good_exts,
            ExtEncoding::FulcioV2Utf8String,
        );
        assert!(matches!(
            verify_bundle(
                &make_bundle(&k_ok, &c_ok, &claim),
                &pki.trust_root,
                &untrusted_policy,
                now
            ),
            Err(SigstoreError::ClaimPolicy(_))
        ));

        // Wrong cas_epoch
        let mut wrong_epoch_claim = claim.clone();
        wrong_epoch_claim.cas_epoch = 999;
        assert!(matches!(
            verify_bundle(
                &make_bundle(&k_ok, &c_ok, &wrong_epoch_claim),
                &pki.trust_root,
                &policy,
                now
            ),
            Err(SigstoreError::ClaimPolicy(_))
        ));

        // Wrong schema_version
        let mut wrong_schema_claim = claim;
        wrong_schema_claim.schema_version = 1;
        assert!(matches!(
            verify_bundle(
                &make_bundle(&k_ok, &c_ok, &wrong_schema_claim),
                &pki.trust_root,
                &policy,
                now
            ),
            Err(SigstoreError::ClaimPolicy(_))
        ));
    }

    #[test]
    fn rejects_duplicate_fulcio_oid_smuggling_and_accepts_intoto_predicate() {
        let now = 1_750_000_500i64;
        let pki = TestPki::new(0x11, 1_700_000_000, 1_900_000_000);
        let policy = default_policy();
        let claim = default_claim();

        // Duplicate OID .1.11 (one valid, one malicious) MUST fail closed!
        let mut dup_exts = default_fulcio_exts("push", "refs/heads/main");
        dup_exts.push((OID_FULCIO_RUNNER_ENV, "self-hosted".to_string()));
        let (k_dup, c_dup) = pki.mint_leaf(
            0x55,
            1_750_000_000,
            1_750_001_000,
            &dup_exts,
            ExtEncoding::FulcioV2Utf8String,
        );
        assert!(matches!(
            verify_bundle(&make_bundle(&k_dup, &c_dup, &claim), &pki.trust_root, &policy, now),
            Err(SigstoreError::FulcioExtension { .. })
        ));

        // in-toto v1 statement wrapper containing Claim in `predicate`
        // succeeds.
        let good_exts = default_fulcio_exts("push", "refs/heads/main");
        let (k_ok, c_ok) = pki.mint_leaf(
            0x56,
            1_750_000_000,
            1_750_001_000,
            &good_exts,
            ExtEncoding::FulcioV2Utf8String,
        );
        let stmt = serde_json::json!({
            "_type": "https://in-toto.io/Statement/v1",
            "predicateType": "https://anneal.dev/ci/claim/v2",
            "predicate": claim,
        });
        let payload_type = "application/vnd.in-toto+json";
        let payload_bytes = serde_json::to_vec(&stmt).unwrap();
        let pae = dsse_pae(payload_type, &payload_bytes);
        let sig: DerSignature = k_ok.sign(&pae);
        let intoto_bundle = Bundle0_3 {
            media_type: BUNDLE_V0_3_MEDIA_TYPE.to_string(),
            verification_material: VerificationMaterial {
                certificate: Some(X509CertMaterial {
                    raw_bytes: BASE64_STD.encode(c_ok.to_der().unwrap()),
                }),
                x509_certificate_chain: None,
                tlog_entries: Vec::new(),
            },
            dsse_envelope: DsseEnvelope {
                payload_type: payload_type.to_string(),
                payload: BASE64_STD.encode(&payload_bytes),
                signatures: vec![DsseSignature {
                    keyid: String::new(),
                    sig: BASE64_STD.encode(sig.as_bytes()),
                }],
            },
        };
        let verified = verify_bundle(&intoto_bundle, &pki.trust_root, &policy, now).unwrap();
        assert_eq!(verified.claim.cas_epoch, 7);
    }

    #[test]
    fn sign_claim_with_ephemeral_key_roundtrips_through_verify_bundle_json() {
        let now = 1_750_000_500i64;
        let pki = TestPki::new(0x71, 1_700_000_000, 1_900_000_000);
        let policy = default_policy();
        let claim = default_claim();
        let exts = default_fulcio_exts("push", "refs/heads/main");

        let eph_key = generate_ephemeral_p256_key().unwrap();
        let leaf_name = Name::from_str("CN=Ephemeral Leaf").unwrap();
        let x509_exts: Vec<Extension> = exts
            .iter()
            .map(|(oid, val)| Extension {
                extn_id: *oid,
                critical: false,
                extn_value: OctetString::new(Utf8StringRef::new(val).unwrap().to_der().unwrap())
                    .unwrap(),
            })
            .collect();
        let leaf_cert = sign_cert(
            77,
            &pki.ca_cert.tbs_certificate.subject,
            &leaf_name,
            1_750_000_000,
            1_750_001_000,
            &eph_key,
            &pki.ca_key,
            x509_exts,
        );
        let leaf_der = leaf_cert.to_der().unwrap();

        let bundle = sign_claim_with_ephemeral_key(&claim, &eph_key, &leaf_der, &[], None).unwrap();
        let json = serde_json::to_string(&bundle).unwrap();
        let verified = verify_bundle_json(&json, &pki.trust_root, &policy, now).unwrap();
        assert_eq!(verified.claim, claim);
        assert_eq!(verified.identity.build_trigger, "push");
    }

    #[test]
    fn sign_claim_with_oidc_mock_fulcio_roundtrips_through_verify_bundle_json() {
        use base64::engine::general_purpose::URL_SAFE_NO_PAD as BASE64_URL;
        use der::EncodePem as _;
        use std::io::{BufRead as _, BufReader, Read as _, Write as _};
        use std::net::TcpListener;

        let now = 1_750_000_500i64;
        let pki = TestPki::new(0x72, 1_700_000_000, 1_900_000_000);
        let policy = default_policy();
        let claim = default_claim();
        let exts = default_fulcio_exts(
            "merge_group",
            "refs/heads/gh-readonly-queue/main/pr-99-abcdef",
        );

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let ca_key_bytes = pki.ca_key.to_bytes();
        let ca_subject = pki.ca_cert.tbs_certificate.subject.clone();
        let exts_clone = exts.clone();

        let server = std::thread::spawn(move || {
            let ca_key = SigningKey::from_bytes(&ca_key_bytes).unwrap();
            for stream in listener.incoming().take(2).flatten() {
                let mut stream = stream;
                let mut reader = BufReader::new(stream.try_clone().unwrap());
                let mut req_line = String::new();
                reader.read_line(&mut req_line).unwrap();
                let mut content_len = 0usize;
                loop {
                    let mut line = String::new();
                    reader.read_line(&mut line).unwrap();
                    if line == "\r\n" || line == "\n" || line.is_empty() {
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
                    reader.read_exact(&mut body).unwrap();
                }

                if req_line.starts_with("GET /oidc") {
                    let jwt_hdr = BASE64_URL.encode(br#"{"alg":"RS256"}"#);
                    let jwt_pay = BASE64_URL.encode(br#"{"sub":"repo:google/anneal:ref:refs/heads/main"}"#);
                    let jwt = format!("{jwt_hdr}.{jwt_pay}.sig");
                    let resp_body = format!("{{\"value\":\"{jwt}\"}}");
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                        resp_body.len()
                    );
                    stream.write_all(resp.as_bytes()).unwrap();
                } else if req_line.starts_with("POST /api/v2/signingCert") {
                    let req_json: serde_json::Value = serde_json::from_slice(&body).unwrap();
                    let spki_pem = req_json
                        .pointer("/publicKeyRequest/publicKey/content")
                        .unwrap()
                        .as_str()
                        .unwrap();
                    let pop_b64 = req_json
                        .pointer("/publicKeyRequest/proofOfPossession")
                        .unwrap()
                        .as_str()
                        .unwrap();

                    // Verify caller's proof-of-possession signature over JWT
                    // `sub`!
                    let (_label, spki_der) = der::pem::decode_vec(spki_pem.as_bytes()).unwrap();
                    let spki = SubjectPublicKeyInfoOwned::from_der(&spki_der).unwrap();
                    let caller_vk =
                        VerifyingKey::from_sec1_bytes(spki.subject_public_key.raw_bytes()).unwrap();
                    let pop_der = BASE64_STD.decode(pop_b64).unwrap();
                    let pop_sig = Signature::from_der(&pop_der).unwrap();
                    caller_vk
                        .verify(b"repo:google/anneal:ref:refs/heads/main", &pop_sig)
                        .unwrap();

                    // Mint Fulcio leaf cert over caller's exact SPKI!
                    let sig_alg = AlgorithmIdentifierOwned {
                        oid: OID_ECDSA_WITH_SHA256,
                        parameters: None,
                    };
                    let x509_exts: Vec<Extension> = exts_clone
                        .iter()
                        .map(|(oid, val)| Extension {
                            extn_id: *oid,
                            critical: false,
                            extn_value: OctetString::new(
                                Utf8StringRef::new(val).unwrap().to_der().unwrap(),
                            )
                            .unwrap(),
                        })
                        .collect();
                    let tbs = TbsCertificate {
                        version: Version::V3,
                        serial_number: SerialNumber::new(&[88]).unwrap(),
                        signature: sig_alg.clone(),
                        issuer: ca_subject.clone(),
                        validity: Validity {
                            not_before: Time::UtcTime(
                                UtcTime::from_unix_duration(Duration::from_secs(1_750_000_000))
                                    .unwrap(),
                            ),
                            not_after: Time::UtcTime(
                                UtcTime::from_unix_duration(Duration::from_secs(1_750_001_000))
                                    .unwrap(),
                            ),
                        },
                        subject: Name::from_str("CN=Fulcio Mock Leaf").unwrap(),
                        subject_public_key_info: spki,
                        issuer_unique_id: None,
                        subject_unique_id: None,
                        extensions: Some(x509_exts),
                    };
                    let tbs_der = tbs.to_der().unwrap();
                    let cert_sig: DerSignature = ca_key.sign(&tbs_der);
                    let leaf_cert = Certificate {
                        tbs_certificate: tbs,
                        signature_algorithm: sig_alg,
                        signature: BitString::from_bytes(cert_sig.as_bytes()).unwrap(),
                    };
                    let leaf_pem = leaf_cert.to_pem(LineEnding::LF).unwrap();
                    let resp_body = serde_json::json!({
                        "signedCertificateEmbeddedSct": {
                            "chain": {
                                "certificates": [leaf_pem]
                            }
                        }
                    })
                    .to_string();
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                        resp_body.len()
                    );
                    stream.write_all(resp.as_bytes()).unwrap();
                }
            }
        });

        let cfg = OidcSignerConfig {
            oidc_request_url: format!("http://{addr}/oidc"),
            oidc_request_token: "test-oidc-bearer".to_string(),
            oidc_audience: "sigstore".to_string(),
            fulcio_url: format!("http://{addr}"),
            rekor_url: None,
            allow_rekor_fallback_on_outage: false,
            payload_type: DEFAULT_CLAIM_PAYLOAD_TYPE.to_string(),
            timeout: Duration::from_secs(10),
        };

        let bundle = sign_claim_with_oidc(&claim, &cfg).unwrap();
        server.join().unwrap();

        let json = serde_json::to_string(&bundle).unwrap();
        let verified = verify_bundle_json(&json, &pki.trust_root, &policy, now).unwrap();
        assert_eq!(verified.claim, claim);
        assert_eq!(verified.identity.build_trigger, "merge_group");
    }

    #[test]
    fn real_sigstore_public_good_intermediate_chains_to_embedded_root_via_p384_sha384() {
        const FULCIO_INTERMEDIATE_V1_PEM: &str = "\
-----BEGIN CERTIFICATE-----
MIICGjCCAaGgAwIBAgIUALnViVfnU0brJasmRkHrn/UnfaQwCgYIKoZIzj0EAwMw
KjEVMBMGA1UEChMMc2lnc3RvcmUuZGV2MREwDwYDVQQDEwhzaWdzdG9yZTAeFw0y
MjA0MTMyMDA2MTVaFw0zMTEwMDUxMzU2NThaMDcxFTATBgNVBAoTDHNpZ3N0b3Jl
LmRldjEeMBwGA1UEAxMVc2lnc3RvcmUtaW50ZXJtZWRpYXRlMHYwEAYHKoZIzj0C
AQYFK4EEACIDYgAE8RVS/ysH+NOvuDZyPIZtilgUF9NlarYpAd9HP1vBBH1U5CV7
7LSS7s0ZiH4nE7Hv7ptS6LvvR/STk798LVgMzLlJ4HeIfF3tHSaexLcYpSASr1kS
0N/RgBJz/9jWCiXno3sweTAOBgNVHQ8BAf8EBAMCAQYwEwYDVR0lBAwwCgYIKwYB
BQUHAwMwEgYDVR0TAQH/BAgwBgEB/wIBADAdBgNVHQ4EFgQU39Ppz1YkEZb5qNjp
KFWixi4YZD8wHwYDVR0jBBgwFoAUWMAeX5FFpWapesyQoZMi0CrFxfowCgYIKoZI
zj0EAwMDZwAwZAIwPCsQK4DYiZYDPIaDi5HFKnfxXx6ASSVmERfsynYBiX2X6SJR
nZU84/9DZdnFvvxmAjBOt6QpBlc4J/0DxvkTCqpclvziL6BCCPnjdlIB3Pu3BxsP
mygUY7Ii2zbdCdliiow=
-----END CERTIFICATE-----";

        let root = TrustRoot::sigstore_public_good();
        assert_eq!(root.len(), 1);
        assert_eq!(root.rekor_key_count(), 1);

        let inter = Certificate::from_pem(FULCIO_INTERMEDIATE_V1_PEM).unwrap();
        assert_eq!(inter.signature_algorithm.oid, OID_ECDSA_WITH_SHA384);
        assert!(is_ca_cert(&inter).unwrap());
        assert_eq!(
            inter.tbs_certificate.issuer,
            root.roots[0].tbs_certificate.subject
        );
        // Verify P-384 + SHA-384 cryptographic signature of real Fulcio
        // intermediate by real Fulcio root!
        verify_cert_signature(&inter, &root.roots[0]).unwrap();
        // Verify validity window within 2022..2031 (e.g. 2026-06-01).
        let probe_time = 1_780_272_000i64;
        check_validity_window(&root.roots[0], probe_time, "root CA").unwrap();
        check_validity_window(&inter, probe_time, "intermediate CA").unwrap();
    }

    #[test]
    fn rekor_set_allows_offline_verification_past_leaf_expiry_and_fails_closed_on_tampering() {
        use der::EncodePem as _;

        // Leaf certificate valid strictly for 10 minutes: [1_750_000_000,
        // 1_750_000_600].
        let integrated_time = 1_750_000_300i64;
        let days_later_now = 1_750_000_000i64 + 14 * 86_400; // 14 days past expiry!

        let mut pki = TestPki::new(0x81, 1_700_000_000, 1_900_000_000);
        let rekor_key = SigningKey::from_bytes(&[0x91u8; 32].into()).unwrap();
        let rekor_vk = rekor_key.verifying_key();
        let rekor_pub_bytes = rekor_vk.to_encoded_point(false);
        let rekor_spki = SubjectPublicKeyInfoOwned {
            algorithm: AlgorithmIdentifierOwned {
                oid: OID_EC_PUBLIC_KEY,
                parameters: Some(der::Any::encode_from(&OID_SECP256R1).unwrap()),
            },
            subject_public_key: BitString::from_bytes(rekor_pub_bytes.as_bytes()).unwrap(),
        };
        let rekor_spki_der = rekor_spki.to_der().unwrap();
        let rekor_pub_pem =
            der::pem::encode_string("PUBLIC KEY", LineEnding::LF, &rekor_spki_der).unwrap();
        pki.trust_root
            .with_rekor_public_key_pem(&rekor_pub_pem)
            .unwrap();
        let log_id_bytes = Sha256::digest(&rekor_spki_der);
        let log_id_hex = hex_encode(&log_id_bytes);
        let log_id_b64 = BASE64_STD.encode(log_id_bytes);

        let policy = default_policy();
        let claim = default_claim();
        let exts = default_fulcio_exts("push", "refs/heads/main");
        let (leaf_key, leaf_cert) = pki.mint_leaf(
            0x82,
            1_750_000_000,
            1_750_000_600,
            &exts,
            ExtEncoding::FulcioV2Utf8String,
        );
        let mut bundle = make_bundle(&leaf_key, &leaf_cert, &claim);

        // Without tlogEntries, verifying 14 days after expiry MUST fail closed!
        assert!(matches!(
            verify_bundle(&bundle, &pki.trust_root, &policy, days_later_now),
            Err(SigstoreError::ValidityWindow(_))
        ));

        // Construct authentic Rekor `dsse` v0.0.1 entry + ECDSA P-256 SET over
        // JCS bytes.
        let payload_bytes = BASE64_STD.decode(&bundle.dsse_envelope.payload).unwrap();
        let payload_sha256 = hex_encode(&Sha256::digest(&payload_bytes));
        let leaf_pem = leaf_cert.to_pem(LineEnding::LF).unwrap();
        let rekor_body_json = serde_json::json!({
            "apiVersion": "0.0.1",
            "kind": "dsse",
            "spec": {
                "payloadHash": {
                    "algorithm": "sha256",
                    "value": payload_sha256,
                },
                "signatures": [{
                    "signature": bundle.dsse_envelope.signatures[0].sig,
                    "verifier": BASE64_STD.encode(leaf_pem.as_bytes()),
                }],
            },
        });
        let canonicalized_body = BASE64_STD.encode(rekor_body_json.to_string().as_bytes());
        let log_index = 42_000i64;
        let set_payload = serde_json::json!({
            "body": canonicalized_body,
            "integratedTime": integrated_time,
            "logID": log_id_hex,
            "logIndex": log_index,
        });
        let set_jcs = to_jcs_bytes(&set_payload).unwrap();
        let set_sig: DerSignature = rekor_key.sign(&set_jcs);

        bundle.verification_material.tlog_entries.push(TlogEntry {
            log_index,
            log_id: TlogLogId { key_id: log_id_b64 },
            kind_version: TlogKindVersion {
                kind: "dsse".to_string(),
                version: "0.0.1".to_string(),
            },
            integrated_time,
            inclusion_promise: Some(TlogInclusionPromise {
                signed_entry_timestamp: BASE64_STD.encode(set_sig.as_bytes()),
            }),
            canonicalized_body,
        });

        // 1. Valid Rekor SET passes offline 14 days past leaf cert expiry (and
        // survives JSON roundtrip)!
        let bundle_json = serde_json::to_string(&bundle).unwrap();
        let verified = verify_bundle_json(&bundle_json, &pki.trust_root, &policy, days_later_now)
            .unwrap();
        assert_eq!(verified.claim, claim);

        // 2. Tampered `integratedTime` fails closed!
        let mut tampered_time = bundle.clone();
        tampered_time.verification_material.tlog_entries[0].integrated_time += 1;
        assert!(matches!(
            verify_bundle(&tampered_time, &pki.trust_root, &policy, days_later_now),
            Err(SigstoreError::TransparencyLog(_))
        ));

        // 3. Tampered `canonicalizedBody` fails closed!
        let mut tampered_body = bundle.clone();
        tampered_body.verification_material.tlog_entries[0].canonicalized_body =
            BASE64_STD.encode(b"{}");
        assert!(matches!(
            verify_bundle(&tampered_body, &pki.trust_root, &policy, days_later_now),
            Err(SigstoreError::TransparencyLog(_))
        ));

        // 4. Tampered SET signature fails closed!
        let mut tampered_set = bundle.clone();
        let mut bad_sig_bytes = set_sig.as_bytes().to_vec();
        let last_idx = bad_sig_bytes.len() - 1;
        bad_sig_bytes[last_idx] ^= 0xff;
        tampered_set.verification_material.tlog_entries[0].inclusion_promise =
            Some(TlogInclusionPromise {
                signed_entry_timestamp: BASE64_STD.encode(bad_sig_bytes),
            });
        assert!(matches!(
            verify_bundle(&tampered_set, &pki.trust_root, &policy, days_later_now),
            Err(SigstoreError::TransparencyLog(_))
        ));

        // 5. Future-dated `integratedTime` (> now_unix + 60) fails closed!
        assert!(matches!(
            verify_bundle(&bundle, &pki.trust_root, &policy, integrated_time - 61),
            Err(SigstoreError::TransparencyLog(_))
        ));
    }

    #[test]
    fn sign_claim_with_oidc_and_mock_rekor_verifies_offline_past_leaf_expiry() {
        use base64::engine::general_purpose::URL_SAFE_NO_PAD as BASE64_URL;
        use der::EncodePem as _;
        use std::io::{BufRead as _, BufReader, Read as _, Write as _};
        use std::net::TcpListener;

        let integrated_time = 1_750_000_300i64;
        let weeks_later_now = 1_750_000_000i64 + 21 * 86_400;
        let mut pki = TestPki::new(0x73, 1_700_000_000, 1_900_000_000);
        let rekor_key = SigningKey::from_bytes(&[0x92u8; 32].into()).unwrap();
        let rekor_spki = SubjectPublicKeyInfoOwned {
            algorithm: AlgorithmIdentifierOwned {
                oid: OID_EC_PUBLIC_KEY,
                parameters: Some(der::Any::encode_from(&OID_SECP256R1).unwrap()),
            },
            subject_public_key: BitString::from_bytes(
                rekor_key.verifying_key().to_encoded_point(false).as_bytes(),
            )
            .unwrap(),
        };
        let rekor_spki_der = rekor_spki.to_der().unwrap();
        let rekor_pub_pem =
            der::pem::encode_string("PUBLIC KEY", LineEnding::LF, &rekor_spki_der).unwrap();
        pki.trust_root
            .with_rekor_public_key_pem(&rekor_pub_pem)
            .unwrap();
        let log_id_hex = hex_encode(&Sha256::digest(&rekor_spki_der));

        let policy = default_policy();
        let claim = default_claim();
        let exts = default_fulcio_exts("push", "refs/heads/main");

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let ca_key_bytes = pki.ca_key.to_bytes();
        let ca_subject = pki.ca_cert.tbs_certificate.subject.clone();
        let rekor_key_bytes = rekor_key.to_bytes();
        let log_id_hex_srv = log_id_hex.clone();

        let server = std::thread::spawn(move || {
            let ca_key = SigningKey::from_bytes(&ca_key_bytes).unwrap();
            let rekor_sk = SigningKey::from_bytes(&rekor_key_bytes).unwrap();
            for stream in listener.incoming().take(3).flatten() {
                let mut stream = stream;
                let mut reader = BufReader::new(stream.try_clone().unwrap());
                let mut req_line = String::new();
                reader.read_line(&mut req_line).unwrap();
                let mut content_len = 0usize;
                loop {
                    let mut line = String::new();
                    reader.read_line(&mut line).unwrap();
                    if line == "\r\n" || line == "\n" || line.is_empty() {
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
                    reader.read_exact(&mut body).unwrap();
                }

                if req_line.starts_with("GET /oidc") {
                    let jwt_hdr = BASE64_URL.encode(br#"{"alg":"RS256"}"#);
                    let jwt_pay =
                        BASE64_URL.encode(br#"{"sub":"repo:google/anneal:ref:refs/heads/main"}"#);
                    let jwt = format!("{jwt_hdr}.{jwt_pay}.sig");
                    let resp_body = format!("{{\"value\":\"{jwt}\"}}");
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                        resp_body.len()
                    );
                    stream.write_all(resp.as_bytes()).unwrap();
                } else if req_line.starts_with("POST /api/v2/signingCert") {
                    let req_json: serde_json::Value = serde_json::from_slice(&body).unwrap();
                    let spki_pem = req_json
                        .pointer("/publicKeyRequest/publicKey/content")
                        .unwrap()
                        .as_str()
                        .unwrap();
                    let (_label, spki_der) = der::pem::decode_vec(spki_pem.as_bytes()).unwrap();
                    let spki = SubjectPublicKeyInfoOwned::from_der(&spki_der).unwrap();
                    let sig_alg = AlgorithmIdentifierOwned {
                        oid: OID_ECDSA_WITH_SHA256,
                        parameters: None,
                    };
                    let x509_exts: Vec<Extension> = exts
                        .iter()
                        .map(|(oid, val)| Extension {
                            extn_id: *oid,
                            critical: false,
                            extn_value: OctetString::new(
                                Utf8StringRef::new(val).unwrap().to_der().unwrap(),
                            )
                            .unwrap(),
                        })
                        .collect();
                    let tbs = TbsCertificate {
                        version: Version::V3,
                        serial_number: SerialNumber::new(&[99]).unwrap(),
                        signature: sig_alg.clone(),
                        issuer: ca_subject.clone(),
                        validity: Validity {
                            not_before: Time::UtcTime(
                                UtcTime::from_unix_duration(Duration::from_secs(1_750_000_000))
                                    .unwrap(),
                            ),
                            not_after: Time::UtcTime(
                                UtcTime::from_unix_duration(Duration::from_secs(1_750_000_600))
                                    .unwrap(),
                            ),
                        },
                        subject: Name::from_str("CN=Fulcio Mock Short-Lived Leaf").unwrap(),
                        subject_public_key_info: spki,
                        issuer_unique_id: None,
                        subject_unique_id: None,
                        extensions: Some(x509_exts),
                    };
                    let tbs_der = tbs.to_der().unwrap();
                    let cert_sig: DerSignature = ca_key.sign(&tbs_der);
                    let leaf_cert = Certificate {
                        tbs_certificate: tbs,
                        signature_algorithm: sig_alg,
                        signature: BitString::from_bytes(cert_sig.as_bytes()).unwrap(),
                    };
                    let leaf_pem = leaf_cert.to_pem(LineEnding::LF).unwrap();
                    let resp_body = serde_json::json!({
                        "signedCertificateEmbeddedSct": {
                            "chain": {
                                "certificates": [leaf_pem]
                            }
                        }
                    })
                    .to_string();
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                        resp_body.len()
                    );
                    stream.write_all(resp.as_bytes()).unwrap();
                } else if req_line.starts_with("POST /api/v1/log/entries") {
                    let req_json: serde_json::Value = serde_json::from_slice(&body).unwrap();
                    let env_str = req_json
                        .pointer("/spec/proposedContent/envelope")
                        .unwrap()
                        .as_str()
                        .unwrap();
                    let verifier_b64 = req_json
                        .pointer("/spec/proposedContent/verifiers/0")
                        .unwrap()
                        .as_str()
                        .unwrap();
                    let env_parsed: DsseEnvelope = serde_json::from_str(env_str).unwrap();
                    let raw_payload = BASE64_STD.decode(&env_parsed.payload).unwrap();
                    let payload_sha256 = hex_encode(&Sha256::digest(&raw_payload));
                    let canon_body_json = serde_json::json!({
                        "apiVersion": "0.0.1",
                        "kind": "dsse",
                        "spec": {
                            "payloadHash": {
                                "algorithm": "sha256",
                                "value": payload_sha256,
                            },
                            "signatures": [{
                                "signature": env_parsed.signatures[0].sig,
                                "verifier": verifier_b64,
                            }],
                        },
                    });
                    let body_b64 = BASE64_STD.encode(canon_body_json.to_string().as_bytes());
                    let log_index = 777_001i64;
                    let set_payload = serde_json::json!({
                        "body": body_b64,
                        "integratedTime": integrated_time,
                        "logID": log_id_hex_srv,
                        "logIndex": log_index,
                    });
                    let set_jcs = to_jcs_bytes(&set_payload).unwrap();
                    let set_sig: DerSignature = rekor_sk.sign(&set_jcs);
                    let resp_body = serde_json::json!({
                        "deadbeefuuid": {
                            "body": body_b64,
                            "integratedTime": integrated_time,
                            "logID": log_id_hex_srv,
                            "logIndex": log_index,
                            "verification": {
                                "signedEntryTimestamp": BASE64_STD.encode(set_sig.as_bytes()),
                            }
                        }
                    })
                    .to_string();
                    let resp = format!(
                        "HTTP/1.1 201 Created\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                        resp_body.len()
                    );
                    stream.write_all(resp.as_bytes()).unwrap();
                }
            }
        });

        let cfg = OidcSignerConfig {
            oidc_request_url: format!("http://{addr}/oidc"),
            oidc_request_token: "test-oidc-bearer".to_string(),
            oidc_audience: "sigstore".to_string(),
            fulcio_url: format!("http://{addr}"),
            rekor_url: Some(format!("http://{addr}")),
            allow_rekor_fallback_on_outage: false,
            payload_type: DEFAULT_CLAIM_PAYLOAD_TYPE.to_string(),
            timeout: Duration::from_secs(10),
        };
        let bundle = sign_claim_with_oidc(&claim, &cfg).unwrap();
        server.join().unwrap();

        assert_eq!(bundle.verification_material.tlog_entries.len(), 1);
        let json = serde_json::to_string(&bundle).unwrap();
        let verified =
            verify_bundle_json(&json, &pki.trust_root, &policy, weeks_later_now).unwrap();
        assert_eq!(verified.claim, claim);
    }

    #[test]
    fn oidc_session_reuses_single_fulcio_cert_and_retries_rekor_500() {
        use base64::engine::general_purpose::URL_SAFE_NO_PAD as BASE64_URL;
        use der::EncodePem as _;
        use std::io::{BufRead as _, BufReader, Read as _, Write as _};
        use std::net::TcpListener;
        use std::sync::Arc;
        use std::sync::atomic::{AtomicUsize, Ordering};

        let integrated_time = 1_750_000_300i64;
        let weeks_later_now = 1_750_000_000i64 + 21 * 86_400;
        let mut pki = TestPki::new(0x74, 1_700_000_000, 1_900_000_000);
        let rekor_key = SigningKey::from_bytes(&[0x93u8; 32].into()).unwrap();
        let rekor_spki = SubjectPublicKeyInfoOwned {
            algorithm: AlgorithmIdentifierOwned {
                oid: OID_EC_PUBLIC_KEY,
                parameters: Some(der::Any::encode_from(&OID_SECP256R1).unwrap()),
            },
            subject_public_key: BitString::from_bytes(
                rekor_key.verifying_key().to_encoded_point(false).as_bytes(),
            )
            .unwrap(),
        };
        let rekor_spki_der = rekor_spki.to_der().unwrap();
        let rekor_pub_pem =
            der::pem::encode_string("PUBLIC KEY", LineEnding::LF, &rekor_spki_der).unwrap();
        pki.trust_root
            .with_rekor_public_key_pem(&rekor_pub_pem)
            .unwrap();
        let log_id_hex = hex_encode(&Sha256::digest(&rekor_spki_der));

        let policy = default_policy();
        let claim1 = default_claim();
        let mut claim2 = default_claim();
        claim2.created_at_unix += 1;
        let exts = default_fulcio_exts("push", "refs/heads/main");

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let ca_key_bytes = pki.ca_key.to_bytes();
        let ca_subject = pki.ca_cert.tbs_certificate.subject.clone();
        let rekor_key_bytes = rekor_key.to_bytes();
        let log_id_hex_srv = log_id_hex.clone();
        let fulcio_hits = Arc::new(AtomicUsize::new(0));
        let fulcio_hits_srv = Arc::clone(&fulcio_hits);
        let rekor_hits = Arc::new(AtomicUsize::new(0));
        let rekor_hits_srv = Arc::clone(&rekor_hits);

        // Expect 1 OIDC + 1 Fulcio + 3 Rekor (first Rekor returns 500, retry
        // succeeds, second claim succeeds) = 5 requests.
        let server = std::thread::spawn(move || {
            let ca_key = SigningKey::from_bytes(&ca_key_bytes).unwrap();
            let rekor_sk = SigningKey::from_bytes(&rekor_key_bytes).unwrap();
            for stream in listener.incoming().take(5).flatten() {
                let mut stream = stream;
                let mut reader = BufReader::new(stream.try_clone().unwrap());
                let mut req_line = String::new();
                reader.read_line(&mut req_line).unwrap();
                let mut content_len = 0usize;
                loop {
                    let mut line = String::new();
                    reader.read_line(&mut line).unwrap();
                    if line == "\r\n" || line == "\n" || line.is_empty() {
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
                    reader.read_exact(&mut body).unwrap();
                }

                if req_line.starts_with("GET /oidc") {
                    let jwt_hdr = BASE64_URL.encode(br#"{"alg":"RS256"}"#);
                    let jwt_pay =
                        BASE64_URL.encode(br#"{"sub":"repo:google/anneal:ref:refs/heads/main"}"#);
                    let jwt = format!("{jwt_hdr}.{jwt_pay}.sig");
                    let resp_body = format!("{{\"value\":\"{jwt}\"}}");
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                        resp_body.len()
                    );
                    stream.write_all(resp.as_bytes()).unwrap();
                } else if req_line.starts_with("POST /api/v2/signingCert") {
                    fulcio_hits_srv.fetch_add(1, Ordering::SeqCst);
                    let req_json: serde_json::Value = serde_json::from_slice(&body).unwrap();
                    let spki_pem = req_json
                        .pointer("/publicKeyRequest/publicKey/content")
                        .unwrap()
                        .as_str()
                        .unwrap();
                    let (_label, spki_der) = der::pem::decode_vec(spki_pem.as_bytes()).unwrap();
                    let spki = SubjectPublicKeyInfoOwned::from_der(&spki_der).unwrap();
                    let sig_alg = AlgorithmIdentifierOwned {
                        oid: OID_ECDSA_WITH_SHA256,
                        parameters: None,
                    };
                    let x509_exts: Vec<Extension> = exts
                        .iter()
                        .map(|(oid, val)| Extension {
                            extn_id: *oid,
                            critical: false,
                            extn_value: OctetString::new(
                                Utf8StringRef::new(val).unwrap().to_der().unwrap(),
                            )
                            .unwrap(),
                        })
                        .collect();
                    let tbs = TbsCertificate {
                        version: Version::V3,
                        serial_number: SerialNumber::new(&[101]).unwrap(),
                        signature: sig_alg.clone(),
                        issuer: ca_subject.clone(),
                        validity: Validity {
                            not_before: Time::UtcTime(
                                UtcTime::from_unix_duration(Duration::from_secs(1_750_000_000))
                                    .unwrap(),
                            ),
                            not_after: Time::UtcTime(
                                UtcTime::from_unix_duration(Duration::from_secs(1_750_000_600))
                                    .unwrap(),
                            ),
                        },
                        subject: Name::from_str("CN=Fulcio Mock Session Leaf").unwrap(),
                        subject_public_key_info: spki,
                        issuer_unique_id: None,
                        subject_unique_id: None,
                        extensions: Some(x509_exts),
                    };
                    let tbs_der = tbs.to_der().unwrap();
                    let cert_sig: DerSignature = ca_key.sign(&tbs_der);
                    let leaf_cert = Certificate {
                        tbs_certificate: tbs,
                        signature_algorithm: sig_alg,
                        signature: BitString::from_bytes(cert_sig.as_bytes()).unwrap(),
                    };
                    let leaf_pem = leaf_cert.to_pem(LineEnding::LF).unwrap();
                    let resp_body = serde_json::json!({
                        "signedCertificateEmbeddedSct": {
                            "chain": { "certificates": [leaf_pem] }
                        }
                    })
                    .to_string();
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                        resp_body.len()
                    );
                    stream.write_all(resp.as_bytes()).unwrap();
                } else if req_line.starts_with("POST /api/v1/log/entries") {
                    let hit = rekor_hits_srv.fetch_add(1, Ordering::SeqCst);
                    if hit == 0 {
                        let err_body = r#"{"code":500,"message":"transient trillian timeout"}"#;
                        let resp = format!(
                            "HTTP/1.1 500 Internal Server Error\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{err_body}",
                            err_body.len()
                        );
                        stream.write_all(resp.as_bytes()).unwrap();
                        continue;
                    }
                    let req_val: serde_json::Value = serde_json::from_slice(&body).unwrap();
                    let env_str = req_val["spec"]["proposedContent"]["envelope"]
                        .as_str()
                        .unwrap();
                    let verifier_b64 = req_val["spec"]["proposedContent"]["verifiers"][0]
                        .as_str()
                        .unwrap();
                    let env_val: DsseEnvelope = serde_json::from_str(env_str).unwrap();
                    let payload_bytes = BASE64_STD.decode(&env_val.payload).unwrap();
                    let payload_hash_hex = hex_encode(&Sha256::digest(&payload_bytes));
                    let entry_body = serde_json::json!({
                        "apiVersion": "0.0.1",
                        "kind": "dsse",
                        "spec": {
                            "envelopeHash": {
                                "algorithm": "sha256",
                                "value": hex_encode(&Sha256::digest(env_str.as_bytes())),
                            },
                            "payloadHash": {
                                "algorithm": "sha256",
                                "value": payload_hash_hex,
                            },
                            "signatures": [{
                                "signature": env_val.signatures[0].sig,
                                "verifier": verifier_b64,
                            }]
                        }
                    });
                    let body_b64 = BASE64_STD.encode(serde_json::to_vec(&entry_body).unwrap());
                    let log_index = 200 + hit as i64;
                    let set_payload = serde_json::json!({
                        "body": body_b64,
                        "integratedTime": integrated_time,
                        "logID": log_id_hex_srv,
                        "logIndex": log_index,
                    });
                    let set_jcs = to_jcs_bytes(&set_payload).unwrap();
                    let set_sig: DerSignature = rekor_sk.sign(&set_jcs);
                    let resp_body = serde_json::json!({
                        "deadbeefuuid": {
                            "body": body_b64,
                            "integratedTime": integrated_time,
                            "logID": log_id_hex_srv,
                            "logIndex": log_index,
                            "verification": {
                                "signedEntryTimestamp": BASE64_STD.encode(set_sig.as_bytes()),
                            }
                        }
                    })
                    .to_string();
                    let resp = format!(
                        "HTTP/1.1 201 Created\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                        resp_body.len()
                    );
                    stream.write_all(resp.as_bytes()).unwrap();
                }
            }
        });

        let cfg = OidcSignerConfig {
            oidc_request_url: format!("http://{addr}/oidc"),
            oidc_request_token: "test-oidc-bearer".to_string(),
            oidc_audience: "sigstore".to_string(),
            fulcio_url: format!("http://{addr}"),
            rekor_url: Some(format!("http://{addr}")),
            allow_rekor_fallback_on_outage: false,
            payload_type: DEFAULT_CLAIM_PAYLOAD_TYPE.to_string(),
            timeout: Duration::from_secs(10),
        };
        let session = OidcSigningSession::acquire(&cfg).unwrap();
        let b1 = session.sign_claim(&claim1).unwrap();
        let b2 = session.sign_claim(&claim2).unwrap();
        server.join().unwrap();

        assert_eq!(fulcio_hits.load(Ordering::SeqCst), 1);
        assert_eq!(rekor_hits.load(Ordering::SeqCst), 3);
        let v1 = verify_bundle_json(
            &serde_json::to_string(&b1).unwrap(),
            &pki.trust_root,
            &policy,
            weeks_later_now,
        )
        .unwrap();
        let v2 = verify_bundle_json(
            &serde_json::to_string(&b2).unwrap(),
            &pki.trust_root,
            &policy,
            weeks_later_now,
        )
        .unwrap();
        assert_eq!(v1.claim, claim1);
        assert_eq!(v2.claim, claim2);
    }

    #[test]
    fn oidc_session_falls_back_to_short_lived_fulcio_on_rekor_500_outage_and_rejects_400() {
        use base64::engine::general_purpose::URL_SAFE_NO_PAD as BASE64_URL;
        use der::EncodePem as _;
        use std::io::{BufRead as _, BufReader, Read as _, Write as _};
        use std::net::TcpListener;
        use std::sync::Arc;
        use std::sync::atomic::{AtomicUsize, Ordering};

        let pki = TestPki::new(0x75, 1_700_000_000, 1_900_000_000);
        let policy = default_policy();
        let claim = default_claim();
        let exts = default_fulcio_exts("push", "refs/heads/main");

        // Sub-case 1: Persistent Rekor 500 -> falls back to valid 10m
        // Fulcio-only bundle and
        // latches degraded mode so the second claim does not re-hit Rekor.
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let ca_key_bytes = pki.ca_key.to_bytes();
        let ca_subject = pki.ca_cert.tbs_certificate.subject.clone();
        let rekor_hits = Arc::new(AtomicUsize::new(0));
        let rekor_hits_srv = Arc::clone(&rekor_hits);
        let exts_srv = exts.clone();

        // 1 OIDC + 1 Fulcio + 5 Rekor 500s = 7 requests total (second claim
        // skips Rekor).
        let server = std::thread::spawn(move || {
            let ca_key = SigningKey::from_bytes(&ca_key_bytes).unwrap();
            for stream in listener.incoming().take(7).flatten() {
                let mut stream = stream;
                let mut reader = BufReader::new(stream.try_clone().unwrap());
                let mut req_line = String::new();
                reader.read_line(&mut req_line).unwrap();
                let mut content_len = 0usize;
                loop {
                    let mut line = String::new();
                    reader.read_line(&mut line).unwrap();
                    if line == "\r\n" || line == "\n" || line.is_empty() {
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
                    reader.read_exact(&mut body).unwrap();
                }

                if req_line.starts_with("GET /oidc") {
                    let jwt_hdr = BASE64_URL.encode(br#"{"alg":"RS256"}"#);
                    let jwt_pay =
                        BASE64_URL.encode(br#"{"sub":"repo:google/anneal:ref:refs/heads/main"}"#);
                    let jwt = format!("{jwt_hdr}.{jwt_pay}.sig");
                    let resp_body = format!("{{\"value\":\"{jwt}\"}}");
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                        resp_body.len()
                    );
                    stream.write_all(resp.as_bytes()).unwrap();
                } else if req_line.starts_with("POST /api/v2/signingCert") {
                    let req_json: serde_json::Value = serde_json::from_slice(&body).unwrap();
                    let spki_pem = req_json
                        .pointer("/publicKeyRequest/publicKey/content")
                        .unwrap()
                        .as_str()
                        .unwrap();
                    let (_label, spki_der) = der::pem::decode_vec(spki_pem.as_bytes()).unwrap();
                    let spki = SubjectPublicKeyInfoOwned::from_der(&spki_der).unwrap();
                    let sig_alg = AlgorithmIdentifierOwned {
                        oid: OID_ECDSA_WITH_SHA256,
                        parameters: None,
                    };
                    let x509_exts: Vec<Extension> = exts_srv
                        .iter()
                        .map(|(oid, val)| Extension {
                            extn_id: *oid,
                            critical: false,
                            extn_value: OctetString::new(
                                Utf8StringRef::new(val).unwrap().to_der().unwrap(),
                            )
                            .unwrap(),
                        })
                        .collect();
                    let tbs = TbsCertificate {
                        version: Version::V3,
                        serial_number: SerialNumber::new(&[102]).unwrap(),
                        signature: sig_alg.clone(),
                        issuer: ca_subject.clone(),
                        validity: Validity {
                            not_before: Time::UtcTime(
                                UtcTime::from_unix_duration(Duration::from_secs(1_750_000_000))
                                    .unwrap(),
                            ),
                            not_after: Time::UtcTime(
                                UtcTime::from_unix_duration(Duration::from_secs(1_750_000_600))
                                    .unwrap(),
                            ),
                        },
                        subject: Name::from_str("CN=Fulcio Fallback Leaf").unwrap(),
                        subject_public_key_info: spki,
                        issuer_unique_id: None,
                        subject_unique_id: None,
                        extensions: Some(x509_exts),
                    };
                    let tbs_der = tbs.to_der().unwrap();
                    let cert_sig: DerSignature = ca_key.sign(&tbs_der);
                    let leaf_cert = Certificate {
                        tbs_certificate: tbs,
                        signature_algorithm: sig_alg,
                        signature: BitString::from_bytes(cert_sig.as_bytes()).unwrap(),
                    };
                    let leaf_pem = leaf_cert.to_pem(LineEnding::LF).unwrap();
                    let resp_body = serde_json::json!({
                        "signedCertificateEmbeddedSct": {
                            "chain": { "certificates": [leaf_pem] }
                        }
                    })
                    .to_string();
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                        resp_body.len()
                    );
                    stream.write_all(resp.as_bytes()).unwrap();
                } else if req_line.starts_with("POST /api/v1/log/entries") {
                    rekor_hits_srv.fetch_add(1, Ordering::SeqCst);
                    let err_body = r#"{"code":500,"message":"unexpected result from transparency log"}"#;
                    let resp = format!(
                        "HTTP/1.1 500 Internal Server Error\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{err_body}",
                        err_body.len()
                    );
                    stream.write_all(resp.as_bytes()).unwrap();
                }
            }
        });

        let cfg = OidcSignerConfig {
            oidc_request_url: format!("http://{addr}/oidc"),
            oidc_request_token: "test-oidc-bearer".to_string(),
            oidc_audience: "sigstore".to_string(),
            fulcio_url: format!("http://{addr}"),
            rekor_url: Some(format!("http://{addr}")),
            allow_rekor_fallback_on_outage: true,
            payload_type: DEFAULT_CLAIM_PAYLOAD_TYPE.to_string(),
            timeout: Duration::from_secs(10),
        };
        let session = OidcSigningSession::acquire(&cfg).unwrap();
        let b1 = session.sign_claim(&claim).unwrap();
        let b2 = session.sign_claim(&claim).unwrap();
        server.join().unwrap();

        assert_eq!(rekor_hits.load(Ordering::SeqCst), 5);
        assert!(b1.verification_material.tlog_entries.is_empty());
        assert!(b2.verification_material.tlog_entries.is_empty());
        let b1_json = serde_json::to_string(&b1).unwrap();
        // Valid inside the 10-minute Fulcio leaf cert validity window...
        assert_eq!(
            verify_bundle_json(&b1_json, &pki.trust_root, &policy, 1_750_000_120)
                .unwrap()
                .claim,
            claim
        );
        // ...and fails closed once the Fulcio leaf cert expires!
        assert!(verify_bundle_json(&b1_json, &pki.trust_root, &policy, 1_750_001_000).is_err());

        // Sub-case 2: Rekor 400 Bad Request must STILL fail closed even when
        // fallback is enabled.
        let listener400 = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr400 = listener400.local_addr().unwrap();
        let ca_key_bytes2 = pki.ca_key.to_bytes();
        let ca_subject2 = pki.ca_cert.tbs_certificate.subject.clone();
        let server400 = std::thread::spawn(move || {
            let ca_key = SigningKey::from_bytes(&ca_key_bytes2).unwrap();
            for stream in listener400.incoming().take(3).flatten() {
                let mut stream = stream;
                let mut reader = BufReader::new(stream.try_clone().unwrap());
                let mut req_line = String::new();
                reader.read_line(&mut req_line).unwrap();
                let mut content_len = 0usize;
                loop {
                    let mut line = String::new();
                    reader.read_line(&mut line).unwrap();
                    if line == "\r\n" || line == "\n" || line.is_empty() {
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
                    reader.read_exact(&mut body).unwrap();
                }
                if req_line.starts_with("GET /oidc") {
                    let jwt_hdr = BASE64_URL.encode(br#"{"alg":"RS256"}"#);
                    let jwt_pay =
                        BASE64_URL.encode(br#"{"sub":"repo:google/anneal:ref:refs/heads/main"}"#);
                    let jwt = format!("{jwt_hdr}.{jwt_pay}.sig");
                    let resp_body = format!("{{\"value\":\"{jwt}\"}}");
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                        resp_body.len()
                    );
                    stream.write_all(resp.as_bytes()).unwrap();
                } else if req_line.starts_with("POST /api/v2/signingCert") {
                    let req_json: serde_json::Value = serde_json::from_slice(&body).unwrap();
                    let spki_pem = req_json
                        .pointer("/publicKeyRequest/publicKey/content")
                        .unwrap()
                        .as_str()
                        .unwrap();
                    let (_label, spki_der) = der::pem::decode_vec(spki_pem.as_bytes()).unwrap();
                    let spki = SubjectPublicKeyInfoOwned::from_der(&spki_der).unwrap();
                    let sig_alg = AlgorithmIdentifierOwned {
                        oid: OID_ECDSA_WITH_SHA256,
                        parameters: None,
                    };
                    let x509_exts: Vec<Extension> = exts
                        .iter()
                        .map(|(oid, val)| Extension {
                            extn_id: *oid,
                            critical: false,
                            extn_value: OctetString::new(
                                Utf8StringRef::new(val).unwrap().to_der().unwrap(),
                            )
                            .unwrap(),
                        })
                        .collect();
                    let tbs = TbsCertificate {
                        version: Version::V3,
                        serial_number: SerialNumber::new(&[103]).unwrap(),
                        signature: sig_alg.clone(),
                        issuer: ca_subject2.clone(),
                        validity: Validity {
                            not_before: Time::UtcTime(
                                UtcTime::from_unix_duration(Duration::from_secs(1_750_000_000))
                                    .unwrap(),
                            ),
                            not_after: Time::UtcTime(
                                UtcTime::from_unix_duration(Duration::from_secs(1_750_000_600))
                                    .unwrap(),
                            ),
                        },
                        subject: Name::from_str("CN=Fulcio Reject 400 Leaf").unwrap(),
                        subject_public_key_info: spki,
                        issuer_unique_id: None,
                        subject_unique_id: None,
                        extensions: Some(x509_exts),
                    };
                    let tbs_der = tbs.to_der().unwrap();
                    let cert_sig: DerSignature = ca_key.sign(&tbs_der);
                    let leaf_cert = Certificate {
                        tbs_certificate: tbs,
                        signature_algorithm: sig_alg,
                        signature: BitString::from_bytes(cert_sig.as_bytes()).unwrap(),
                    };
                    let leaf_pem = leaf_cert.to_pem(LineEnding::LF).unwrap();
                    let resp_body = serde_json::json!({
                        "signedCertificateEmbeddedSct": {
                            "chain": { "certificates": [leaf_pem] }
                        }
                    })
                    .to_string();
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                        resp_body.len()
                    );
                    stream.write_all(resp.as_bytes()).unwrap();
                } else if req_line.starts_with("POST /api/v1/log/entries") {
                    let err_body = r#"{"code":400,"message":"invalid entry payload"}"#;
                    let resp = format!(
                        "HTTP/1.1 400 Bad Request\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{err_body}",
                        err_body.len()
                    );
                    stream.write_all(resp.as_bytes()).unwrap();
                }
            }
        });

        let cfg400 = OidcSignerConfig {
            oidc_request_url: format!("http://{addr400}/oidc"),
            oidc_request_token: "test-oidc-bearer".to_string(),
            oidc_audience: "sigstore".to_string(),
            fulcio_url: format!("http://{addr400}"),
            rekor_url: Some(format!("http://{addr400}")),
            allow_rekor_fallback_on_outage: true,
            payload_type: DEFAULT_CLAIM_PAYLOAD_TYPE.to_string(),
            timeout: Duration::from_secs(10),
        };
        let err = sign_claim_with_oidc(&claim, &cfg400).unwrap_err();
        server400.join().unwrap();
        assert!(err.to_string().contains("invalid entry payload"), "got: {err}");
    }
}
