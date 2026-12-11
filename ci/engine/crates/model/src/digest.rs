// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Typed SHA-256 content-addressed digests built over RFC 8785 canonical JSON.
//!
//! Every GHCR CAS tag uses a fixed 72-character grammar
//! (`<8-char-prefix><64-lower-hex>`):
//! - `msha256-<64hex>`: OCI environment retention anchor (`AnchorDigest`)
//! - `isha256-<64hex>`: Environment image claim (`EnvDigest`)
//! - `dsha256-<64hex>`: Decoupled read-only data blob claim (`DataBlobDigest`)
//! - `ksha256-<64hex>`: Build cache slot claim (`CacheKeyDigest`)
//! - `asha256-<64hex>`: Check verification receipt (`ActionDigest`)

use std::collections::BTreeMap;
use std::fmt;

use serde::{Deserialize, Deserializer, Serialize, Serializer};
use sha2::{Digest as _, Sha256};

use crate::ModelError;
use crate::jcs::to_jcs_bytes;
use crate::manifest::TargetArch;

/// Encode raw bytes as lowercase hexadecimal.
pub fn hex_encode(bytes: &[u8]) -> String {
    const LUT: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(LUT[(b >> 4) as usize] as char);
        out.push(LUT[(b & 0x0f) as usize] as char);
    }
    out
}

/// Returns true iff `s` has exact length `expected_len` and contains only
/// lowercase ASCII hex.
pub fn is_lower_hex(s: &str, expected_len: usize) -> bool {
    s.len() == expected_len
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Canonical input structure hashed to derive `EnvDigest`, `DataBlobDigest`,
/// `CacheKeyDigest`, and `ActionDigest`.
///
/// Binds every security-critical dimension required by `spec/SPEC.md`:
/// `schema_version`, `cas_epoch`, sorted file Merkle hashes, upstream digests,
/// canonical mount paths, argv, env vars, and target arch.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DigestInput {
    pub schema_version: u32,
    pub cas_epoch: u64,
    pub node_id: String,
    pub file_merkle_hashes: BTreeMap<String, String>,
    pub upstream_digests: BTreeMap<String, String>,
    pub mount_paths: BTreeMap<String, String>,
    pub argv: Vec<String>,
    pub env_vars: BTreeMap<String, String>,
    pub target_arch: TargetArch,
}

#[derive(Serialize)]
struct DomainBoundDigestInput<'a> {
    kind: &'static str,
    #[serde(flatten)]
    inner: &'a DigestInput,
}

fn compute_prefixed_digest(
    domain_kind: &'static str,
    prefix: &'static str,
    input: &DigestInput,
) -> Result<String, ModelError> {
    if input.schema_version != 2 {
        return Err(ModelError::InvalidSchemaVersion(input.schema_version));
    }
    if input.node_id.is_empty() {
        return Err(ModelError::InvalidDigest {
            value: String::new(),
            reason: "node_id must be non-empty".to_string(),
        });
    }
    for (selector, hash) in &input.file_merkle_hashes {
        if !is_lower_hex(hash, 64) {
            return Err(ModelError::InvalidDigest {
                value: hash.clone(),
                reason: format!("file_merkle_hashes[{selector}] must be 64 lowercase hex chars"),
            });
        }
    }
    let payload = DomainBoundDigestInput {
        kind: domain_kind,
        inner: input,
    };
    let canonical = to_jcs_bytes(&payload)?;
    let hash = Sha256::digest(&canonical);
    Ok(format!("{prefix}{}", hex_encode(&hash)))
}

fn validate_prefixed_digest(prefix: &'static str, value: &str) -> Result<(), ModelError> {
    let Some(hex_part) = value.strip_prefix(prefix) else {
        return Err(ModelError::InvalidDigest {
            value: value.to_string(),
            reason: format!("must start with `{prefix}`"),
        });
    };
    if !is_lower_hex(hex_part, 64) {
        return Err(ModelError::InvalidDigest {
            value: value.to_string(),
            reason: format!("suffix after `{prefix}` must be 64 lowercase hex chars"),
        });
    }
    Ok(())
}

macro_rules! define_digest_type {
    ($name:ident, $prefix:literal, $domain:literal, $doc:literal) => {
        #[doc = $doc]
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(String);

        impl $name {
            pub const PREFIX: &'static str = $prefix;

            /// Parse and validate an existing 72-character digest tag.
            pub fn parse(value: impl Into<String>) -> Result<Self, ModelError> {
                let s = value.into();
                validate_prefixed_digest(Self::PREFIX, &s)?;
                Ok(Self(s))
            }

            /// Compute this digest from a canonical `DigestInput` via RFC 8785
            /// + SHA-256.
            pub fn compute(input: &DigestInput) -> Result<Self, ModelError> {
                let s = compute_prefixed_digest($domain, Self::PREFIX, input)?;
                Ok(Self(s))
            }

            pub fn as_str(&self) -> &str {
                &self.0
            }

            pub fn hex_part(&self) -> &str {
                &self.0[Self::PREFIX.len()..]
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(&self.0)
            }
        }

        impl Serialize for $name {
            fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                serializer.serialize_str(&self.0)
            }
        }

        impl<'de> Deserialize<'de> for $name {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                let s = String::deserialize(deserializer)?;
                Self::parse(s).map_err(serde::de::Error::custom)
            }
        }
    };
}

define_digest_type!(
    AnchorDigest,
    "msha256-",
    "anchor",
    "72-character OCI environment retention anchor digest (`msha256-<64hex>`)."
);
define_digest_type!(
    EnvDigest,
    "isha256-",
    "env",
    "72-character environment image digest (`isha256-<64hex>`)."
);
define_digest_type!(
    DataBlobDigest,
    "dsha256-",
    "data_blob",
    "72-character decoupled read-only data blob digest (`dsha256-<64hex>`)."
);
define_digest_type!(
    CacheKeyDigest,
    "ksha256-",
    "cache",
    "72-character exact-input cache key digest (`ksha256-<64hex>`)."
);
define_digest_type!(
    ActionDigest,
    "asha256-",
    "action",
    "72-character check action receipt digest (`asha256-<64hex>`)."
);

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    fn sample_input() -> DigestInput {
        DigestInput {
            schema_version: 2,
            cas_epoch: 1,
            node_id: "lint-and-tools".to_string(),
            file_merkle_hashes: BTreeMap::from([("ci/".to_string(), "a".repeat(64))]),
            upstream_digests: BTreeMap::from([(
                "env:anneal-base".to_string(),
                format!("isha256-{}", "b".repeat(64)),
            )]),
            mount_paths: BTreeMap::from([("work".to_string(), "/work".to_string())]),
            argv: vec!["python3".to_string(), "-I".to_string()],
            env_vars: BTreeMap::from([("LANG".to_string(), "C.UTF-8".to_string())]),
            target_arch: TargetArch::X86_64,
        }
    }

    #[test]
    fn digests_are_72_chars_and_domain_separated() {
        let input = sample_input();
        let e = EnvDigest::compute(&input).unwrap();
        let d = DataBlobDigest::compute(&input).unwrap();
        let k = CacheKeyDigest::compute(&input).unwrap();
        let a = ActionDigest::compute(&input).unwrap();

        assert_eq!(e.as_str().len(), 72);
        assert_eq!(d.as_str().len(), 72);
        assert_eq!(k.as_str().len(), 72);
        assert_eq!(a.as_str().len(), 72);

        assert!(e.as_str().starts_with("isha256-"));
        assert!(d.as_str().starts_with("dsha256-"));
        assert!(k.as_str().starts_with("ksha256-"));
        assert!(a.as_str().starts_with("asha256-"));

        // Domain separation: identical DigestInput produces distinct SHA-256
        // hashes per kind.
        assert_ne!(e.hex_part(), d.hex_part());
        assert_ne!(e.hex_part(), k.hex_part());
        assert_ne!(e.hex_part(), a.hex_part());
        assert_ne!(d.hex_part(), a.hex_part());
    }

    #[test]
    fn digest_changes_on_every_bound_dimension() {
        let base = sample_input();
        let base_digest = ActionDigest::compute(&base).unwrap();

        let mut mod_epoch = base.clone();
        mod_epoch.cas_epoch = 2;
        assert_ne!(base_digest, ActionDigest::compute(&mod_epoch).unwrap());

        let mut mod_merkle = base.clone();
        mod_merkle
            .file_merkle_hashes
            .insert("ci/".to_string(), "c".repeat(64));
        assert_ne!(base_digest, ActionDigest::compute(&mod_merkle).unwrap());

        let mut mod_upstream = base.clone();
        mod_upstream
            .upstream_digests
            .insert("blob:zerocopy".to_string(), format!("dsha256-{}", "d".repeat(64)));
        assert_ne!(base_digest, ActionDigest::compute(&mod_upstream).unwrap());

        let mut mod_mount = base.clone();
        mod_mount
            .mount_paths
            .insert("work".to_string(), "/work2".to_string());
        assert_ne!(base_digest, ActionDigest::compute(&mod_mount).unwrap());

        let mut mod_argv = base.clone();
        mod_argv.argv.push("-B".to_string());
        assert_ne!(base_digest, ActionDigest::compute(&mod_argv).unwrap());

        let mut mod_env = base.clone();
        mod_env
            .env_vars
            .insert("RUSTFLAGS".to_string(), "-Dwarnings".to_string());
        assert_ne!(base_digest, ActionDigest::compute(&mod_env).unwrap());

        let mut mod_arch = base;
        mod_arch.target_arch = TargetArch::Aarch64;
        assert_ne!(base_digest, ActionDigest::compute(&mod_arch).unwrap());
    }

    #[test]
    fn digest_parse_rejects_malformed_inputs() {
        assert!(ActionDigest::parse(format!("isha256-{}", "a".repeat(64))).is_err());
        assert!(ActionDigest::parse(format!("asha256-{}", "A".repeat(64))).is_err());
        assert!(ActionDigest::parse(format!("asha256-{}", "a".repeat(63))).is_err());
        assert!(ActionDigest::parse(format!("asha256-{}", "g".repeat(64))).is_err());
        assert!(ActionDigest::parse(format!("asha256-{}", "a".repeat(64))).is_ok());
    }

    #[test]
    fn digest_rejects_non_v2_schema() {
        let mut input = sample_input();
        input.schema_version = 1;
        assert!(matches!(
            ActionDigest::compute(&input),
            Err(ModelError::InvalidSchemaVersion(1))
        ));
    }
}
