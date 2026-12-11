// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! 72-character GHCR CAS tag grammar (`<prefix><64-lower-hex>`).
//!
//! Fixed prefixes per `spec/SPEC.md` §2.1(6):
//! - `msha256-<64hex>`: OCI environment retention anchor
//! - `isha256-<64hex>`: Signed `Claim::Image`
//! - `dsha256-<64hex>`: Signed `Claim::DataBlob`
//! - `ksha256-<64hex>`: Signed `Claim::Cache`
//! - `asha256-<64hex>`: Signed `Claim::Check`

use std::fmt;

use anneal_ci_model::{
    ActionDigest, AnchorDigest, CacheKeyDigest, DataBlobDigest, EnvDigest, is_lower_hex,
};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::CasError;

/// Total byte length of every valid CAS tag (`8`-char prefix + `64`-char hex).
pub const CAS_TAG_LEN: usize = 72;

/// Category encoded by the 8-character prefix of a CAS tag.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CasTagKind {
    /// `msha256-`: OCI environment retention anchor.
    Anchor,
    /// `isha256-`: Signed `Claim::Image`.
    Image,
    /// `dsha256-`: Signed `Claim::DataBlob`.
    DataBlob,
    /// `ksha256-`: Signed `Claim::Cache`.
    Cache,
    /// `asha256-`: Signed `Claim::Check`.
    Check,
}

impl CasTagKind {
    pub const fn prefix(self) -> &'static str {
        match self {
            Self::Anchor => AnchorDigest::PREFIX,
            Self::Image => EnvDigest::PREFIX,
            Self::DataBlob => DataBlobDigest::PREFIX,
            Self::Cache => CacheKeyDigest::PREFIX,
            Self::Check => ActionDigest::PREFIX,
        }
    }

    pub fn from_prefix(tag: &str) -> Option<Self> {
        if tag.starts_with(AnchorDigest::PREFIX) {
            Some(Self::Anchor)
        } else if tag.starts_with(EnvDigest::PREFIX) {
            Some(Self::Image)
        } else if tag.starts_with(DataBlobDigest::PREFIX) {
            Some(Self::DataBlob)
        } else if tag.starts_with(CacheKeyDigest::PREFIX) {
            Some(Self::Cache)
        } else if tag.starts_with(ActionDigest::PREFIX) {
            Some(Self::Check)
        } else {
            None
        }
    }
}

/// Validated 72-character GHCR CAS tag.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CasTag {
    kind: CasTagKind,
    raw: String,
}

impl CasTag {
    /// Parse and strictly validate a 72-character GHCR CAS tag.
    pub fn parse(tag: impl Into<String>) -> Result<Self, CasError> {
        let raw = tag.into();
        let Some(kind) = CasTagKind::from_prefix(&raw) else {
            return Err(CasError::InvalidTag {
                tag: raw,
                reason: "must start with one of msha256-, isha256-, dsha256-, ksha256-, asha256-"
                    .to_string(),
            });
        };
        let hex = &raw[kind.prefix().len()..];
        if raw.len() != CAS_TAG_LEN || !is_lower_hex(hex, 64) {
            return Err(CasError::InvalidTag {
                tag: raw,
                reason: format!(
                    "must be exactly {CAS_TAG_LEN} chars with 64 lowercase hex digits after prefix"
                ),
            });
        }
        Ok(Self { kind, raw })
    }

    /// Build a validated tag from kind + 64 lowercase hex characters.
    pub fn from_kind_and_hex(kind: CasTagKind, hex: &str) -> Result<Self, CasError> {
        if !is_lower_hex(hex, 64) {
            return Err(CasError::InvalidTag {
                tag: format!("{}{hex}", kind.prefix()),
                reason: "digest hex must be 64 lowercase hex characters".to_string(),
            });
        }
        Ok(Self {
            kind,
            raw: format!("{}{hex}", kind.prefix()),
        })
    }

    /// Derive the `msha256-<hex>` retention anchor tag corresponding to an
    /// `EnvDigest`.
    pub fn anchor_for_env(env: &EnvDigest) -> Self {
        Self {
            kind: CasTagKind::Anchor,
            raw: format!("{}{}", CasTagKind::Anchor.prefix(), env.hex_part()),
        }
    }

    /// Derive the `msha256-<hex>` retention anchor tag corresponding to a
    /// `DataBlobDigest`.
    pub fn anchor_for_blob(blob: &DataBlobDigest) -> Self {
        Self {
            kind: CasTagKind::Anchor,
            raw: format!("{}{}", CasTagKind::Anchor.prefix(), blob.hex_part()),
        }
    }

    /// Derive the `msha256-<hex>` retention anchor tag corresponding to a
    /// `CacheKeyDigest`.
    pub fn anchor_for_cache(cache: &CacheKeyDigest) -> Self {
        Self {
            kind: CasTagKind::Anchor,
            raw: format!("{}{}", CasTagKind::Anchor.prefix(), cache.hex_part()),
        }
    }

    pub fn kind(&self) -> CasTagKind {
        self.kind
    }

    pub fn as_str(&self) -> &str {
        &self.raw
    }

    pub fn hex_part(&self) -> &str {
        &self.raw[self.kind.prefix().len()..]
    }
}

impl From<&AnchorDigest> for CasTag {
    fn from(d: &AnchorDigest) -> Self {
        Self {
            kind: CasTagKind::Anchor,
            raw: d.as_str().to_string(),
        }
    }
}

impl From<&EnvDigest> for CasTag {
    fn from(d: &EnvDigest) -> Self {
        Self {
            kind: CasTagKind::Image,
            raw: d.as_str().to_string(),
        }
    }
}

impl From<&DataBlobDigest> for CasTag {
    fn from(d: &DataBlobDigest) -> Self {
        Self {
            kind: CasTagKind::DataBlob,
            raw: d.as_str().to_string(),
        }
    }
}

impl From<&CacheKeyDigest> for CasTag {
    fn from(d: &CacheKeyDigest) -> Self {
        Self {
            kind: CasTagKind::Cache,
            raw: d.as_str().to_string(),
        }
    }
}

impl From<&ActionDigest> for CasTag {
    fn from(d: &ActionDigest) -> Self {
        Self {
            kind: CasTagKind::Check,
            raw: d.as_str().to_string(),
        }
    }
}

impl fmt::Display for CasTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.raw)
    }
}

impl Serialize for CasTag {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.raw)
    }
}

impl<'de> Deserialize<'de> for CasTag {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let s = String::deserialize(deserializer)?;
        Self::parse(s).map_err(serde::de::Error::custom)
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    #[test]
    fn parses_all_five_72_char_tag_prefixes() {
        let hex = "0123456789abcdef".repeat(4);
        let cases = [
            (CasTagKind::Anchor, format!("msha256-{hex}")),
            (CasTagKind::Image, format!("isha256-{hex}")),
            (CasTagKind::DataBlob, format!("dsha256-{hex}")),
            (CasTagKind::Cache, format!("ksha256-{hex}")),
            (CasTagKind::Check, format!("asha256-{hex}")),
        ];
        for (expected_kind, raw) in cases {
            let parsed = CasTag::parse(&raw).unwrap();
            assert_eq!(parsed.kind(), expected_kind);
            assert_eq!(parsed.as_str().len(), 72);
            assert_eq!(parsed.hex_part(), hex);
        }
    }

    #[test]
    fn rejects_invalid_prefix_uppercase_and_wrong_length() {
        let hex = "a".repeat(64);
        assert!(CasTag::parse(format!("xsha256-{hex}")).is_err());
        assert!(CasTag::parse(format!("sha256-{hex}")).is_err());
        assert!(CasTag::parse(format!("asha256-{}", "A".repeat(64))).is_err());
        assert!(CasTag::parse(format!("asha256-{}", "a".repeat(63))).is_err());
        assert!(CasTag::parse(format!("asha256-{}", "a".repeat(65))).is_err());
        assert!(CasTag::parse("latest").is_err());
    }

    #[test]
    fn derives_msha256_retention_anchors_for_env_blob_and_cache() {
        let hex = "deadbeef".repeat(8);
        let env = EnvDigest::parse(format!("isha256-{hex}")).unwrap();
        let blob = DataBlobDigest::parse(format!("dsha256-{hex}")).unwrap();
        let cache = CacheKeyDigest::parse(format!("ksha256-{hex}")).unwrap();

        let expected = format!("msha256-{hex}");
        assert_eq!(CasTag::anchor_for_env(&env).as_str(), expected);
        assert_eq!(CasTag::anchor_for_blob(&blob).as_str(), expected);
        assert_eq!(CasTag::anchor_for_cache(&cache).as_str(), expected);
        assert_eq!(CasTag::anchor_for_blob(&blob).kind(), CasTagKind::Anchor);
        assert_eq!(CasTag::anchor_for_cache(&cache).kind(), CasTagKind::Anchor);
    }
}
