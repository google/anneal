# Live Sigstore & GitHub Trusted-Root Curve Census, `const-oid` Non-Minimal OID Acceptance, Minimal Rust Crypto/Archive Footprints, and Heartbeat-Free C2SP Re-Witnessing

## Summary

- **Live Sigstore Public Good and GitHub Attestations `trusted_root.json` contain zero RSA keys, but verifying a late-2026 GitHub Actions Fulcio + Rekor v2 + TSA bundle offline requires all three curves (`P-256`, `P-384`, and `Ed25519`) plus `SHA-256`, `SHA-384`, and `SHA-512`:**
  - Every entry in live Sigstore Public Good `trusted_root.json` (`sigstore/root-signing@41971fc6`, TUF `targets.json` v14, `sha256:6494e21e...`, verified JSON-identical to live `gh attestation trusted-root` line 0 on `2026-12-12`) uses exclusively: **ECDSA P-384 / `ecdsa-with-SHA384`** for all 2 Fulcio CAs (3 certs, valid through `2031-10-05`) and the Sigstore RFC 3161 TSA (2 certs, valid through `2035-04-06`), **ECDSA P-256 / `SHA-256`** for both CT logs and Rekor v1 (`logId = SHA-256(SPKI)`), and **Ed25519 / `SHA-256`** for Rekor v2 (`log2025-1.rekor.sigstore.dev`, whose `logId` is **not** `SHA-256(SPKI)` but the full 32-byte C2SP signed-note key-ID preimage `SHA-256(origin || 0x0A || 0x01 || raw_ed25519_pubkey)`). Live GitHub Attestations `trusted_root.json` (`33,690` B, `sha256:6927a9db...`) contains 7 Fulcio CAs + 7 TSAs (42 certs total, rotating ~every 6 months) — **100% ECDSA P-384 / `ecdsa-with-SHA384`**, with 0 CT logs and 0 Rekor tlogs. Because Fulcio issues **P-256** ephemeral 10-minute leaf certificates signed by the **P-384** intermediate CA, offline verification of a Fulcio + Rekor v2 + TSA bundle requires **P-256 + P-384 + Ed25519** (zero RSA).
  - **Multi-year offline verification after leaf/intermediate/TSA expiry:** Both `sigstore/sigstore-go@93e81d79` (`pkg/root/certificate_authority.go:56-65`) and `sigstore/timestamp-authority@462298bc` (`pkg/verification/verify.go:339-340,441-472`) implement the Braun et al. (2013) hybrid model: X.509 validity for **both** the Fulcio leaf/intermediate/root chain and the RFC 3161 TSA leaf/intermediate/root chain is evaluated at `CurrentTime = observerTimestamp` (`ts.Time` or verified Rekor v1 SET `integratedTime`), not wall-clock `now`. Historical `trusted_root.json` entries (with `validFor.end`) must therefore be retained indefinitely.
  - **`const-oid` accepts non-minimal BER/DER OID arcs in both `0.9.6` and `0.10.3`:** Direct source audit of `RustCrypto/formats` (`const-oid/src/arcs.rs`) and live execution against `const-oid@0.9.6` (used by `der@0.7.10` / `x509-cert@0.2.5`) and `const-oid@0.10.3` prove that `ObjectIdentifier::from_bytes` accepts non-minimal leading-`0x80` Base-128 subidentifiers (violating ITU-T X.690 Section 8.19.2). Because `ObjectIdentifier` derives `PartialEq` over raw BER bytes, non-minimal OIDs parse as `Ok`, display identically, and yield identical `.arcs()`, yet return `false` on `oid == CANONICAL_OID` (creating policy-matcher / critical-extension split-brain).
- **Zero-dep hand-rolled Ed25519 + SHA-256 + C2SP + `.tar` fits cleanly in `425` code-only LOC (`#![forbid(unsafe_code)]`), whereas a `~1.8k–2.3k` LOC hand-rolled full Sigstore + packfile + `zstd` verifier is empirically falsified:**
  - Our compiled, vector-verified `#![forbid(unsafe_code)]` zero-dependency Rust probe (`support/zero_dep_ed25519_c2sp_tar.rs`, passing RFC 8032 Section 7.1 TEST 1–3, the official C2SP `signed-note.md` vector, RFC 8032 vs. ZIP-215 malleability tests, and POSIX ustar `.tar` negative controls) measures **`329` code-only LOC** for SHA-256 (`45`) + SHA-512 (`58`) + Ed25519 (`226`), plus **`63` LOC** for strict base64 + C2SP `signed-note` and **`33` LOC** for a canonical POSIX ustar `.tar` reader (**`425` code-only LOC total**; ~`710` LOC combined with RFC 6962 proofs and C2SP `cosignature/v1` from the sibling corpus verifier).
  - By contrast, a pure-Rust RFC 8878 **`zstd` decoder alone** (`ruzstd@0.8.3` decoder modules `decoding` + `fse` + `huff0` + `blocks`) measures **`5,430` code-only LOC (`7,205` total LOC; `10,863`–`12,241` crate total)**, and C `zstd-sys` adds **`82,288` C/H LOC** across `102` files (`168,003` `.rs` LOC including `libc`/`cc`). Adding P-256 + P-384 + strict DER/X.509/CMS + RFC 8259 JSON + `sha1dc` + Git packfile v2 + `zstd` pushes a realistic hand-rolled minimal implementation well past **`~6,000–9,000+` LOC** (falsifying `~1.8k–2.3k` LOC by 3–4x even before counting cryptographic and parser bug hazards).
  - Using stripped `default-features = false` RustCrypto crates with **`ed25519-dalek@2.2.0`** is **not** proc-macro-free: `ed25519-dalek` + `sha2` alone pulls **21 crates, 4 `build.rs`, 1 proc-macro (`curve25519-dalek-derive` -> `syn 2.0`), `130,168` `.rs` LOC, `305` `unsafe`** (vs. `ed25519-compact@2.6.1` + `sha2`: **10 crates, 1 `build.rs`, 0 proc-macros, `35,254` LOC, `121` `unsafe`**). A full pure-Rust Sigstore + packfile + `ruzstd` + `tar` stack reaches **60 crates, 10 `build.rs`, 2 proc-macros, `431,823` `.rs` LOC, `1,782` `unsafe`**. Replacing `zstd` + `tar` crate (`libc`, `140,519` LOC) with **uncompressed canonical POSIX ustar `.tar`** (`33` LOC, `0` crates) or `miniz_oxide@0.8.9` inflate (`2` crates, `0` `build.rs`, `0` proc-macros, `7,390` LOC total / `2,503` code LOC in `inflate`+`adler2`, `4` `unsafe`) eliminates the largest non-cryptographic TCB bloat.
- **Heartbeat-free periodic C2SP re-witnessing of unchanged checkpoints works out of the box across the C2SP spec and all three major witness implementations (`litewitness`, `omniwitness`, `sigsum-witness`), with one concrete Tessera `posix-oneshot` `mtime` pitfall:**
  - `C2SP/C2SP@03649646` (`tlog-witness.md:138-178`) **requires (`MUST`)** witnesses to accept `POST /add-checkpoint` with `old_size == new_size`, 0-line consistency proof, and matching root hash, returning HTTP `200` with freshly timestamped cosignatures.
  - Direct source inspection proves that **all three** witness implementations—`FiloSottile/torchwood@7ab3d248` (`litewitness`), `transparency-dev/witness@beb422d5` (`omniwitness`), and `sigsum/sigsum-go@99dfa61a` (`sigsum-witness`)—unconditionally mint a **fresh `time.Now().Unix()` cosignature** on every `old_size == new_size` request with **zero `(origin, size)` signature caching or deduplication**. `sigsum/log-go@bbb470b9` relies on this exact mechanism in production.
  - **Operational caveat for stateless CI cron re-witnessing (`max_witness_age = 24h` on 5–50 releases/year):** Do **not** blindly invoke `tessera`'s `posix-oneshot` with 0 entries after `git checkout`: `tessera/storage/posix/files.go:714-744` gates same-size republishing on `time.Since(stat("checkpoint").ModTime()) >= CheckpointRepublishInterval` (default `10m`), which fresh `git checkout` resets to `~0s`, silently skipping witnessing (`skipped_no_growth`). Instead, either post the unchanged signed checkpoint directly to `POST /add-checkpoint` with `old <N>` (handling `409 Conflict` size discovery, costing only `2–4` requests/day vs. Public Witness Network `qpd >= 24`) or preserve/override `checkpoint` `mtime` and `WithCheckpointRepublishInterval`.

## Applicability

These findings apply to offline TCB provenance verifiers, archive auditors, and low-volume C2SP transparency-log operators targeting Sigstore Public Good, GitHub Artifact Attestations, RustCrypto/formally verified Rust stacks, and public C2SP witnesses.

Relationship to sibling corpus reports (extended without duplicating settled baselines):
- Extends [`c2sp-tlog-witness-cosignature-v1-merkle-leaf-binding-and-live-witness-slas`](../c2sp-tlog-witness-cosignature-v1-merkle-leaf-binding-and-live-witness-slas/REPORT.md) by auditing exact `old_size == new_size` re-witnessing behavior, timestamp minting, caching, rate limits, and stateless-CI republishing pitfalls across C2SP, `litewitness`, `omniwitness`, `sigsum-go`, `sigsum/log-go`, and `tessera`, and by supplying a complete zero-dependency Ed25519 + SHA-512 + SHA-256 + C2SP + ustar verifier in Rust.
- Extends [`rekor-v2-tiles-github-immutable-releases-and-check-runs-tainting`](../rekor-v2-tiles-github-immutable-releases-and-check-runs-tainting/REPORT.md) with a complete live curve/key/expiry census of both Sigstore Public Good and GitHub Attestations `trusted_root.json`, exact Rekor v2 `logId` derivation, and multi-year offline expiry rules.
- Extends [`rust-nightly-retention-verified-crypto-footprints-and-git-sha1dc-bounds`](../rust-nightly-retention-verified-crypto-footprints-and-git-sha1dc-bounds/REPORT.md) by measuring `ed25519-dalek` vs. `ed25519-compact`, `const-oid` non-minimal DER OID acceptance, zero-dependency hand-rolled Ed25519 vs. full-Sigstore lower bounds, and archive decompression stacks (`zstd-sys`, `ruzstd`, `miniz_oxide`, `flate2`, `tar`, and zero-dep canonical ustar `.tar`).

All Cargo dependency measurements were taken on Linux `x86_64` (`--filter-platform x86_64-unknown-linux-gnu`) with `rustc`/`cargo` `1.102.0-nightly` (`3ef0c22cd`, `--edition=2024`), OpenSSL `3.6.5`, and Python `3.13` on `2026-12-12`.

## Findings

### 1. Live Sigstore Public Good & GitHub Attestations `trusted_root.json` Curve Census, `const-oid` Non-Minimal OID Behavior, and Multi-Year Offline Expiry

Basis: source (`sigstore/root-signing@41971fc6`, `sigstore/sigstore-go@93e81d79`, `sigstore/timestamp-authority@462298bc`, `RustCrypto/formats@b90098f2` and tag `const-oid/v0.9.6`) + execution (`gh attestation trusted-root`, `support/parse_sigstore_trusted_root.py`, live `const-oid` probe on `2026-12-12`) + normative (`ITU-T X.690` Section 8.19.2)

#### 1.1 Exact Live Trusted-Root & Signing-Config Hashes (`2026-12-12`)

- **Sigstore Public Good `trusted_root.json`** (`sigstore/root-signing@41971fc6` `targets/trusted_root.json`, TUF `metadata/targets.json` v14, expires `2036-05-09T09:00:52Z`): `6,787` B, `sha256:6494e21ea73fa7ee769f85f57d5a3e6a08725eae1e38c755fc3517c9e6bc0b66` (preserved verbatim in `support/fixtures/sigstore_public_good_trusted_root.json`). Programmatic comparison confirms 100% JSON equality (`==`) with line 0 returned live by `gh attestation trusted-root` (`5,747` B minified, `sha256:844a1c6d...`).
- **Sigstore Public Good `signing_config.v0.2.json`**: `1,034` B, `sha256:9711a6d5375706957a4859af31c5866a4474f81f0544f9f4b76c9c4f4c8a539c` (still lists only `rekor.sigstore.dev` v1 + `timestamp.sigstore.dev`).
- **Sigstore Public Good `signing_config_rekor_v2.v0.2.json`**: `1,230` B, `sha256:0f5f38554e29e770d4d5d6f0e1b51fcbf84f61dc6934530a09b7a901eaad5bee` (activates `log2025-1.rekor.sigstore.dev` v2 alongside v1 and `timestamp.sigstore.dev`).
- **GitHub Artifact Attestations `trusted_root.json`** (live `gh attestation trusted-root` line 1): `33,690` B raw (`sha256:6927a9dbde2d0e1023558eb3dde08a4acc84da862ee4ddb55a2f710ca9a17c60`; `33,691` B with trailing LF in `support/fixtures/github_attestations_trusted_root.json`, `sha256:e43c73ae...`).

#### 1.2 Authoritative Per-Entry Cryptographic Census: Sigstore Public Good (`trusted_root.json`)

Every single entry in Sigstore Public Good `trusted_root.json` (parsed via `support/parse_sigstore_trusted_root.py`):

| Section & Index | URI / Base URL | Status (`validFor`) | Key Algorithm & Curve | Cert Sig / Log Hash Alg | Chain Cert `notBefore` -> `notAfter` (GMT) | `logId` Derivation / Cert SHA-256 Prefix |
|---|---|---|---|---|---|---|
| `certificateAuthorities[0]` | `https://fulcio.sigstore.dev` | Historical (`2021-03-07` .. `2022-12-31`) | **ECDSA P-384** (`secp384r1`) | `ecdsa-with-SHA384` | Root (`CA:TRUE, pathlen:1`): `2021-03-07` -> `2031-02-23` | `03a38ffb1f450100` (`508` B) |
| `certificateAuthorities[1]` | `https://fulcio.sigstore.dev` | **Active** (`2022-04-13` .. open) | **ECDSA P-384** (`secp384r1`) | `ecdsa-with-SHA384` | Interm (`pathlen:0`): `2022-04-13` -> `2031-10-05`; Root (`CA:TRUE`): `2021-10-07` -> `2031-10-05` | `15d795348226b464` (`542` B) -> `3ba7b6cc4e95469d` (`507` B) |
| `ctlogs[0]` | `https://ctfe.sigstore.dev/test` | Historical (`2021-03-14` .. `2022-10-31`) | **ECDSA P-256** (`PKIX_ECDSA_P256_SHA_256`) | `SHA2_256` | SPKI (`91` B DER) | `086092f02852ff68` (`SHA-256(SPKI)`) |
| `ctlogs[1]` | `https://ctfe.sigstore.dev/2022` | **Active** (`2022-10-20` .. open) | **ECDSA P-256** (`PKIX_ECDSA_P256_SHA_256`) | `SHA2_256` | SPKI (`91` B DER) | `dd3d306ac6c71132` (`SHA-256(SPKI)`) |
| `tlogs[0]` | `https://rekor.sigstore.dev` (Rekor v1) | **Active** (`2021-01-12` .. open) | **ECDSA P-256** (`PKIX_ECDSA_P256_SHA_256`) | `SHA2_256` | SPKI (`91` B DER) | `c0d23d6ad406973f` (`SHA-256(SPKI)`) |
| `tlogs[1]` | `https://log2025-1.rekor.sigstore.dev` (Rekor v2) | **Active** (`2025-09-23` .. open) | **Ed25519** (`PKIX_ED25519`) | `SHA2_256` (tree) / `SHA-512` (RFC 8032) | SPKI (`44` B DER) | `cf1199155bddd051` (**`SHA-256(origin \|\| 0x0A \|\| 0x01 \|\| raw32)`**, NOT `SHA-256(SPKI)`!) |
| `timestampAuthorities[0]` | `https://timestamp.sigstore.dev/api/v1/timestamp` | **Active** (`2025-07-04` .. open) | **ECDSA P-384** (`secp384r1`) | `ecdsa-with-SHA384` | Leaf (`sigstore-tsa`): `2025-04-08` -> `2035-04-06`; Root (`pathlen:0`): `2025-04-08` -> `2035-04-06` | `85f927bc07ab62ca` (`532` B) -> `2aca8fea5d3ce48b` (`507` B) |

**Critical Rekor v2 `logId` implementation detail:** Unlike CT logs and Rekor v1 where `logId.keyId == SHA-256(DER_SPKI)`, Rekor v2 (`log2025-1.rekor.sigstore.dev`) sets `logId.keyId = SHA-256("log2025-1.rekor.sigstore.dev\n\x01" || raw_32B_ed25519_pubkey) = cf1199155bddd051268d1f16ac5c0c75c009f6fb5a63f4177f8e18d7051e3fa0` (whereas `SHA-256(SPKI) = b54813cb...`). This is the full 32-byte C2SP signed-note key-ID preimage hash (its first 4 bytes `cf119915` are the C2SP `key_id`). An offline verifier matching Rekor v2 bundles by `SHA-256(SPKI)` will fail to find the log key.

#### 1.3 Authoritative Census: GitHub Artifact Attestations (`trusted_root.json`)

Live GitHub Attestations `trusted_root.json` (`gh attestation trusted-root` line 1) contains **7 `certificateAuthorities`** (`fulcio.githubapp.com`, 6 historical + 1 active), **7 `timestampAuthorities`** (`timestamp.githubapp.com`, 6 historical + 1 active), **0 `ctlogs`**, and **0 `tlogs`**. Every single one of its **42 X.509 certificates** (14 chains of length 3) is **ECDSA P-384 (`secp384r1`) signed with `ecdsa-with-SHA384`** — zero RSA, zero P-256, zero Ed25519 inside the trusted root:

| Rotation Index | `validFor` Window (UTC) | `fulcio.githubapp.com` Chain (`l2` -> `l1` -> `Root`) `notAfter` | `timestamp.githubapp.com` Chain (`Leaf` -> `Interm` -> `Root`) `notAfter` | Curve / Sig Alg |
|---|---|---|---|---|
| `[0]` (historical) | `2023-10-27` .. `2024-05-25` | `2024-09-11` -> `2028-09-09` -> `2033-08-04` | `2024-08-30` -> `2028-08-05` -> `2033-08-04` | P-384 / SHA-384 |
| `[1]` (historical) | `2024-05-13` .. `2024-10-25` | `2025-05-13` -> `2028-09-09` -> `2033-08-04` | `2025-05-13` -> `2028-08-05` -> `2033-08-04` | P-384 / SHA-384 |
| `[2]` (historical) | `2024-10-07` .. `2025-06-19` | `2025-10-03` -> `2028-09-09` -> `2033-08-04` | `2025-10-04` -> `2028-08-05` -> `2033-08-04` | P-384 / SHA-384 |
| `[3]` (historical) | `2025-05-27` .. `2025-12-09` | `2026-05-27` -> `2028-09-09` -> `2033-08-04` | `2026-05-27` -> `2028-08-05` -> `2033-08-04` | P-384 / SHA-384 |
| `[4]` (historical) | `2025-11-13` .. `2026-07-13` | `2026-11-13` -> `2028-09-09` -> `2033-08-04` | `2026-11-13` -> `2028-08-05` -> `2033-08-04` | P-384 / SHA-384 |
| `[5]` (historical) | `2026-06-12` .. `2026-12-11` | `2027-06-12` -> `2028-09-09` -> `2033-08-04` | `2027-06-12` -> `2028-08-05` -> `2033-08-04` | P-384 / SHA-384 |
| `[6]` (**active**) | `2026-11-20` .. open | `2027-11-20` -> `2031-11-18` -> `2033-08-04` | `2027-11-20` -> `2031-11-18` -> `2033-08-04` | P-384 / SHA-384 |

#### 1.4 Required Algorithms for a Late-2026 GitHub Actions Fulcio + Rekor v2 + TSA Bundle

Inspecting live late-2026 bundles (`cosign` v3.1.6 with Fulcio + Sigstore TSA) confirms that the ephemeral 10-minute Fulcio leaf certificate carries an **ECDSA P-256 (`prime256v1`)** subject public key (signing the artifact/DSSE payload with `ECDSA-P256-SHA256`), while being signed by Fulcio's **P-384** intermediate CA (`ecdsa-with-SHA384`). Therefore, offline verification of a late-2026 GitHub Actions Fulcio + Rekor v2 + TSA bundle requires:

| Bundle Component | Required Curve / Asymmetric Alg | Required Hash Alg(s) | Optional / Absent |
|---|---|---|---|
| Ephemeral Fulcio leaf cert -> artifact/DSSE signature | **ECDSA P-256** (`prime256v1`) | `SHA-256` | RSA: **not used** in live roots or default `cosign`/`@sigstore/sign` |
| Fulcio leaf cert <- intermediate CA <- root CA | **ECDSA P-384** (`secp384r1`) | `SHA-384` | — |
| RFC 3161 TSA `TimeStampToken` (CMS `SignedData` + TSA cert chain) | **ECDSA P-384** (`secp384r1`) | `SHA-256` (imprint) + `SHA-384` (CMS sig & cert chain) | — |
| Rekor v2 C2SP checkpoint (`log2025-1.rekor.sigstore.dev`) + RFC 6962 inclusion proof | **Ed25519** (`RFC 8032`) | `SHA-512` (Ed25519 internal) + `SHA-256` (Merkle & `logId`) | — |
| Embedded CT log SCT (`ctfe.sigstore.dev/2022`) & legacy Rekor v1 (`rekor.sigstore.dev`) | **ECDSA P-256** (`prime256v1`) | `SHA-256` | Required if verifying SCTs or v1 bundles |

**Bottom line:** None of `P-256`, `P-384`, or `Ed25519` can be dropped for a full Sigstore v0.3 + Rekor v2 + TSA offline verifier, while **RSA is completely absent** from both live public roots.

#### 1.5 `const-oid` Non-Minimal OID Arc Encoding Bug (`0.9.6` and `0.10.3`)

ITU-T X.690 Section 8.19.2 mandates that each Base-128 OID subidentifier *"shall be encoded in the fewest possible octets, that is, the leading octet of the subidentifier shall not have the value `80₁₆`."* Direct source audit of `RustCrypto/formats` at both tag `const-oid/v0.9.6` (`const-oid/src/arcs.rs:64-99`, `lib.rs:80-86,140-170`) and `HEAD` `const-oid@0.10.3` (`b90098f2`, `const-oid/src/arcs.rs:65-101`, `lib.rs:65-66,295-311`) shows that `Arcs::try_next` accumulates `result = result * 0x80 + (byte & 0x7f)` without checking whether the first octet of a multi-byte arc is `0x80`, and `der@0.7.10` (`der/src/asn1/oid.rs:15-27`) delegates directly to `ObjectIdentifier::from_bytes`. Meanwhile, `ObjectIdentifier` derives `#[derive(Eq, Hash, PartialEq, PartialOrd, Ord)]` directly on the raw stored BER byte array.

Live execution against crates.io `const-oid@0.9.6` and `const-oid@0.10.3` (testing canonical `id-ecPublicKey` `[2a, 86, 48, ce, 3d, 02, 01]` vs. non-minimal `[2a, 80, 86, 48, ce, 3d, 02, 01]` and `[2a, 86, 48, ce, 3d, 02, 80, 01]`) yields identically for **both** versions:
- `from_bytes(non_minimal)` -> **`Ok(oid)` (ACCEPTED)**
- `oid.to_string()` -> **`"1.2.840.10045.2.1"`** (identical to canonical)
- `oid.arcs().eq(canonical.arcs())` -> **`true`**
- `oid == canonical` -> **`false`** (raw byte mismatch!)

**Security implication:** Any X.509/CMS verifier built on `der`/`const-oid`/`x509-cert` that compares OIDs via `==` (`PartialEq`) fails to recognize a non-minimal encoding of a critical X.509 extension (or Sigstore Fulcio policy OID `1.3.6.1.4.1.57264.1.*`) while a string/arc-based matcher or logger treats it as identical. Hardened offline verifiers must either reject `byte == 0x80` at the start of every Base-128 OID subidentifier in a pre-pass or enforce canonical DER re-encoding equality on every parsed certificate/CMS structure.

#### 1.6 Multi-Year Offline Verification After Leaf, Intermediate, and TSA Expiry

Inspecting `sigstore/sigstore-go@93e81d79` (`pkg/root/certificate_authority.go:37-66`, `pkg/root/timestamping_authority.go:46-75`) and `sigstore/timestamp-authority@462298bc` (`pkg/verification/verify.go:339-340,441-472`) establishes the exact offline expiry contract:

1. **Fulcio chain (10-minute leaf + 1-year GitHub or 10-year Sigstore intermediate):** `FulcioCertificateAuthority::Verify` sets `x509.VerifyOptions{CurrentTime: observerTimestamp, ...}` and additionally checks `ca.ValidityPeriodStart <= observerTimestamp <= ca.ValidityPeriodEnd`. Because the leaf expires 10 minutes after signing (and GitHub's `Fulcio Intermediate l2` rotates every ~6 months with 1-year `notAfter`), wall-clock verification fails within minutes; **every** verification uses the historical `observerTimestamp` (`ts.Time` from a verified RFC 3161 TSA or `integratedTime` from a verified Rekor v1 SET).
2. **RFC 3161 TSA chain (1-year GitHub or 10-year Sigstore TSA leaf):** `VerifyTimestampResponse` (`verify.go:339-340`) explicitly sets `if opts.CurrentTime.IsZero() { opts.CurrentTime = ts.Time }` before calling `signerCert.Verify(x509Opts)`, and `SigstoreTimestampingAuthority::Verify` (`L66-71`) checks `tsa.ValidityPeriodStart <= ts.Time <= tsa.ValidityPeriodEnd`. Thus a historical bundle verifies offline indefinitely **if and only if** the offline `trusted_root.json` retains the historical CA and TSA entries active at `ts.Time` (matching GitHub's pattern of retaining all 7 historical CA+TSA rotations in `trusted_root.json`).
3. **Post-expiry backdating caveat (derived):** Evaluating the TSA cert at its own claimed `ts.Time` prevents expiration breakage, but if a retired TSA signing key **and** a retired Fulcio CA key from the same historical window are ever compromised after expiry, an attacker can mint a backdated `(Fulcio leaf, TSA token)` pair for a **tlog-free** bundle (such as GitHub `release/v0.2` attestations, which have `tlogs: []`). Including a Rekor v2 entry (anchored in an append-only witnessed log) or pinning a Merkle root / C2SP witnessed checkpoint closes post-hoc backdating for retired CA/TSA keys.

---

### 2. Audit-Footprint & Security Shootout: Zero-Dep Hand-Rolled vs. Stripped RustCrypto vs. Verified Crypto vs. Archive Formats

Basis: execution (`cargo metadata --filter-platform x86_64-unknown-linux-gnu --format-version 1`, unpacked crates.io source scans excluding `tests/`/`benches/`/`examples/`/`fuzz/`, `rustc --edition=2024 -O -D warnings` on `support/zero_dep_ed25519_c2sp_tar.rs`) + source (sibling verified-crypto measurements at `cryspen/libcrux@76424788`, `mit-plv/fiat-crypto@67199286`) + derived

#### 2.1 Measured Stack Comparison (`x86_64-unknown-linux-gnu`, `2026-12-12`)

| Verification / Archive Stack | Crates | `build.rs` | Proc-Macros | `*-sys` / C Files | Total `.rs` LOC (Non-Blank) | C / H LOC | `unsafe` Tokens | Key Architectural / Security Notes |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| **(a) `0`-dep `#![forbid(unsafe_code)]` Ed25519 + SHA-256/512 + C2SP + ustar `.tar`** (`support/zero_dep_ed25519_c2sp_tar.rs`) | **0** | **0** | **0** | 0 / 0 | **441** (`425` code) | 0 | **0** | Crypto only: **`329` code LOC** (`45` SHA-256 + `58` SHA-512 + `226` Ed25519); C2SP note: `63`; ustar `.tar`: `33`. Adding RFC 6962 proofs + `cosignature/v1` + epoch monotonicity (~`349` LOC) yields **~`710` code LOC total**. Zero secret keys -> no constant-time requirement. |
| **(b) `ed25519-compact@2.6.1` + `sha2@0.10.9`** (`no-default`) | **10** | **1** (`generic-array`) | **0** | 0 / 0 | **35,254** (`31,639`) | 0 | **121** | True `0`-proc-macro minimal Ed25519+SHA-256 crate stack (`typenum` is `19,354` LOC; `ed25519-compact` embeds Fiat-Crypto `field25519.rs` with `1` `unsafe`). Dropping `sha2` for inline 45-LOC SHA-256 drops to **1 crate, 0 `build.rs`, `6,479` LOC, `1` `unsafe`**. |
| **(c) `ed25519-dalek@2.2.0` + `sha2@0.10.9`** (`no-default`) | **21** | **4** | **1** (`curve25519-dalek-derive`) | 0 / 0 | **130,168** (`120,746`) | 0 | **305** | **NOT `<=5` crates or `0` proc-macros:** `curve25519-dalek@4.1.3` unconditionally pulls `curve25519-dalek-derive` -> `syn@2.0.119` (`50,120` LOC), `proc-macro2`, `quote`, `rustc_version`, `semver`. |
| **(d1) Stripped RustCrypto Sigstore raw (`ed25519-compact`, no `x509-cert`)** *(sibling baseline)* | **28** | **1** | **0** | 0 / 0 | **101,474** | 0 | **154** | `p256` + `p384` + `ed25519-compact` + `der[oid]` + `sha2` (`no-default`). Requires hand-written DER X.509/CMS parser; inherits `const-oid@0.9.6` non-minimal OID bug. |
| **(d2) Stripped RustCrypto Sigstore raw (`ed25519-dalek`, no `x509-cert`)** | **37** | **4** | **1** (`curve25519-dalek-derive`) | 0 / 0 | **194,786** (`178,844`) | 0 | **336** | Same as (d1) with `ed25519-dalek@2.2.0` instead of `ed25519-compact`. |
| **(d3) RustCrypto Sigstore + `x509-cert@0.2.5` (`no-default`)** | **42** | **4** | **2** (`curve25519-dalek-derive`, `der_derive`) | 0 / 0 | **206,163** (`188,831`) | 0 | **344** | `x509-cert` unconditionally pulls `der_derive` even with `default-features = false`. Adding `cms@0.2.3` (RFC 3161): **44 crates, `209,653` LOC, `345` `unsafe`**. |
| **(e) Formally verified `libcrux` (`sha2`+`ed25519`+`ecdsa`) / `fiat-crypto@0.3.0`** *(sibling baseline, unchanged at `76424788` / `67199286`)* | **14** (`libcrux`) / **1** (`fiat`) | **2** / **0** | **1** (`libcrux-macros`) / **0** | 0 / 0 | **91,112** (`17,684` in `libcrux-*`) / **99,806** (`13,972` 64b) | 0 | **158** / **0** | **Hard P-384 ECDSA gap:** `libcrux-ecdsa` is P-256 only and `libcrux-p384` is ECDH-only. Covering Fulcio P-384 requires a RustCrypto `p384`+`der` hybrid (**40 crates, `182,739` LOC, `311` `unsafe`**). `libcrux-macros`+`traits` pull `syn 3.0` + `rand 0.10` (`80.6%` of LOC). |
| **(f1) Archive: `zstd@0.13.6` (C `zstd-sys@2.2.0+zstd.1.6.0`)** | **9** | **3** | **0** | **1** / **103** | **168,003** (`153,331`) | **82,303** | **1,163** | Pulls `libc@0.2.191` (`133,736` LOC), `cc@1.14.0`, and `82,288` C/H LOC of libzstd. |
| **(f2) Archive: `ruzstd@0.8.3` (`no-default`, pure-Rust RFC 8878)** | **1** | **0** | **0** | 0 / 0 | **10,863** (`9,679`) | 0 | **39** | Zero transitive deps, but `src/` total is `12,241` LOC (`9,227` code LOC; decoder-only `decoding`+`fse`+`huff0`+`blocks` = **`5,430` code LOC**). |
| **(f3) Archive: `miniz_oxide@0.8.9` (`no-default`, pure-Rust inflate)** | **2** | **0** | **0** | 0 / 0 | **7,390** (`6,561`) | 0 | **4** | `miniz_oxide` + `adler2`; `src/inflate` + `adler2` alone is **`2,503` code LOC** (`3,846` total). Wrapping via `flate2@1.1.11` (`rust_backend`): **6 crates, 1 `build.rs`, `20,180` LOC, `104` `unsafe`**. |
| **(f4) Archive: `tar@0.4.46` (`no-default`)** | **4** | **2** | **0** | 0 / 0 | **140,519** (`128,033`) | 0 | **845** | `tar/src` is `5,317` LOC (`3,512` code), but pulls `libc@0.2.191` (`133,736` LOC, `810` `unsafe`) + `filetime@0.2.30`. Replaced cleanly by **`33` code LOC** `0`-dep ustar reader in (a). |
| **(g) Full offline Sigstore + packfile + `ruzstd` + `tar` (`no-default` RustCrypto)** | **60** | **10** | **2** | 0 / 0 | **431,823** (`393,652`) | 0 | **1,782** | `sha2` + `p256` + `p384` + `ed25519-dalek` + `der` + `x509-cert` + `cms` + `serde_json` (`5` crates, `47,889` LOC) + `sha1-checked` + `flate2[rust_backend]` + `ruzstd` + `tar`. |

#### 2.2 Falsifying the `~1.8k–2.3k` LOC Claim for Hand-Rolled Full Sigstore + Packfile + `zstd`

Estimating a `0`-dependency hand-rolled verifier for **full Sigstore v0.3 + Git packfile v2 + `sha1dc` + `zstd`** at `~1.8k–2.3k` LOC is **empirically false by 3x–4x**. Grounding each mandatory component against real minimal pure-Rust implementations measured above establishes realistic code-only lower bounds:

| Mandatory Component | Measured Minimal Ecosystem Reference (Code-Only LOC) | Realistic Hand-Rolled `0`-Dep Floor (Code LOC) | Dominant Complexity & Bug Classes |
|---|---|---|---|
| **SHA-256 / SHA-384 / SHA-512** | `support/zero_dep_ed25519_c2sp_tar.rs`: `45` + `58` = `103` | `~120` | Low complexity (fixed-width FIPS 180-4; SHA-384 shares SHA-512 compression with different IV). |
| **Ed25519 verify (Rekor v2)** | `support/zero_dep_ed25519_c2sp_tar.rs`: `226` | `~225` | RFC 8032 vs. ZIP-215 malleability (non-canonical `y >= p`, `x=0` sign bit, small-order `A`/`R`, cofactored vs. cofactorless equation). |
| **ECDSA P-256 + P-384 verify** | `p256` (`2,444`) + `p384` (`13,745`, Fiat) + `ecdsa` (`2,353`) + `elliptic-curve` (`4,509`) | `~700–1,100` | Multi-limb Montgomery/Solinas reduction mod `p256`/`n256`/`p384`/`n384`, complete Jacobian/projective addition (point-at-infinity & doubling edge cases!), modular inversion, DER `(r, s)` strict canonicality + low-`S` checks. Historic source of silent carry/borrow bugs (cf. OpenSSL/Go/RustCrypto CVEs). |
| **Strict ASN.1 DER + X.509 v3 + RFC 3161 CMS `SignedData`** | `der` (`8,015`) + `const-oid` (`4,894`) + `x509-cert` (`2,572`) + `cms` (`1,425`) | `~1,100–1,600` | Non-minimal lengths/OIDs (`const-oid` bug above!), indefinite-length BER rejection, `UTCTime` vs. `GeneralizedTime` RFC 5280 cutoff (`2049`/`2050`), critical extension enforcement (Fulcio OIDs `.1.1`–`.1.24`), `BasicConstraints` `pathlen`, `EKU` (`codeSigning` / `timeStamping`), CMS `SignedAttributes` SET-OF DER re-sorting & tag `0xA0`->`0x31` swap. |
| **RFC 8259 JSON + Sigstore v0.3 / DSSE / Rekor v2 leaf canonicalization** | `serde_json` (`12,799`) | `~450–700` | Duplicate-key handling, UTF-16 surrogate pairs, strict number/escape rejection, PAE framing, Rekor v2 `hashedrekord/0.0.2` body reconstruction. |
| **`sha1dc` collision-detecting SHA-1** | `sha1-checked` (`2,098`) | `~900–1,400` | Stevens et al. 80-round disturbance-vector tables, reverse-step recomputation, and safe-hash dual-compression fallback; trivial to subtly break collision detection if simplified. |
| **Git packfile v2 + OFS/REF delta + RFC 1950/1951 `inflate`** | `miniz_oxide/src/inflate` + `adler2` (`2,503`) | `~1,100–1,800` | `inflate` Huffman/LZ77 decoder (`~700–1,200` LOC) + packfile varint header/delta reconstruction + anti-DoS depth/expansion caps (`max_depth=64`, `max_obj=64 MiB`). |
| **RFC 8878 `zstd` decoder** | `ruzstd` decoder modules (`5,430` code / `7,205` total); `zstd-sys` (`82,288` C/H) | **`~2,200–3,500` ALONE** | Frame header parsing, FSE (Finite State Entropy) distribution decoding & table building, Huff0 4-stream + 1-stream Huffman decoding, repeat-offset history (`rep[1..3]`), sliding window / ring-buffer bounds, xxHash64 content checksum. **Alone exceeds the entire `1.8k–2.3k` LOC claim.** |
| **Total Realistic Hand-Rolled Floor** | — | **`~6,800–10,400` LOC** | **3x–4.5x larger than `1.8k–2.3k`**, concentrating high-severity big-int, DER, and decompression memory/logic bug classes in bespoke unaudited code. |

#### 2.3 Archive-Layer Simplification Trade-Off

Replacing `.tar.zst` with an **uncompressed canonical POSIX ustar `.tar`** (or `.tar.gz` via `miniz_oxide` inflate) eliminates the single largest non-cryptographic TCB surface:
- **`.tar.zst` -> uncompressed canonical POSIX ustar `.tar`:** eliminates `9` crates / `82,303` C LOC (`zstd-sys`) or `10,863` `.rs` LOC (`ruzstd`) **plus** `4` crates / `140,519` `.rs` LOC (`tar` -> `libc`), replacing the entire archive layer with **`33` code-only LOC** of `#![forbid(unsafe_code)]` Rust (`support/zero_dep_ed25519_c2sp_tar.rs`) that rejects non-regular files, symlinks, absolute paths, and `..` traversal. (For compressed release assets where bandwidth matters, `miniz_oxide@0.8.9` `default-features = false` provides pure-Rust RFC 1950/1951 decompression in **2 crates, `0` `build.rs`, `0` proc-macros, `4` `unsafe`, `2,503` code LOC in `inflate`+`adler2`** — less than half the decoder complexity of `ruzstd` and already required if reading Git packfiles anyway.)

---

### 3. Live C2SP / Sigsum Periodic Re-Witnessing of Unchanged Checkpoints Without Heartbeat Leaves

Basis: normative (`C2SP/C2SP@03649646`: `tlog-witness.md`, `tlog-cosignature.md`) + source (`FiloSottile/torchwood@7ab3d248`, `transparency-dev/witness@beb422d5`, `sigsum/sigsum-go@99dfa61a`, `sigsum/log-go@bbb470b9`, `transparency-dev/tessera@722a65d0`, `transparency-dev/witness-network@ff8887b0`) + derived

#### 3.1 Normative C2SP Requirement (`old_size == new_size`)

In `C2SP/C2SP@03649646` (`tlog-witness.md:138-178` and `tlog-cosignature.md:102-125`), re-witnessing an unchanged checkpoint is **explicitly required (`MUST`)**, not merely allowed:
- `tlog-witness.md:138`: *"The old size MUST be equal to or lower than the checkpoint size. Otherwise, the witness MUST respond with a '400 Bad Request' HTTP status code."*
- `tlog-witness.md:164-166`: *"If the old size matches the checkpoint size, the witness MUST check that the root hashes are also identical. If they don't match, the witness MUST respond with a '422 Unprocessable Entity' HTTP status code."*
- `tlog-witness.md:172-177`: *"If all the checks above pass, the witness MUST update its record of the latest cosigned checkpoint and respond with a '200 Success' HTTP status code. The response body MUST be a sequence of one or more note signature lines... The signatures MUST be checkpoint cosignatures from the witness key(s), computed and formatted for the provided checkpoint."*
- `tlog-cosignature.md:102-103,121-122`: Each checkpoint cosignature carries *"the time at which the cosignature was generated, as a POSIX timestamp"*, and timestamps for a given cosigner MUST be monotonically non-decreasing.

#### 3.2 Implementation Matrix Across Live Witness & Log Codebases

| Implementation & Revision | Exact Source Location | `old_size == new_size` (0-line proof, equal root) Behavior | Fresh `time.Now()` Every Request? | Caching / Dedup per `(origin, size)`? | Built-In Rate Limiting / Error Codes |
|---|---|---|---|---|---|
| **`FiloSottile/torchwood` (`litewitness`)** `@7ab3d248` | `internal/witness/witness.go:276-301,317-365`; `cosignature.go:47,65` | Sets metric `progress="false"`; `tlog.CheckTree` accepts `oldSize == newSize`, empty proof, matching hash; SQLite `UPDATE log SET tree_size=?, tree_hash=? WHERE origin=? AND tree_size=?` (`changes == 1`); returns **`200 OK`**. | **Yes** — `note.Sign` calls `uint64(time.Now().Unix())` (`cosignature.go:47,65`) on every request. | **None.** | None in `litewitness` itself (relies on reverse proxy / bastion / log-list `qpd` budgets). `409` only if `oldSize != knownSize`; `422` if hash differs or non-empty proof. |
| **`transparency-dev/witness` (`omniwitness`)** `@beb422d5` | `witness/witness.go:289-334,347-398`; `omniwitness/omniwitness.go:148-160,233-242` | Explicitly comments (`L299-300`): *"This used to short-circuit here to save work. However, having the most recently witnessed timestamp available is beneficial to demonstrate freshness."* Calls `proof.VerifyConsistency` (passes on equal size/hash + empty proof), signs, stores, returns **`200 OK`**. | **Yes** — `w.signChkpt(nextNote)` invokes witness `note.Signer` directly on every request. | **None.** | Optional global token-bucket `--rate_limit` (`omniwitness/omniwitness.go:148-160`, default `0` = off; HTTP `429` if exceeded). No per-`(origin, size)` throttle. |
| **`sigsum/sigsum-go` (`cmd/sigsum-witness`)** `@99dfa61a` | `cmd/sigsum-witness/sigsum-witness.go:159-185,249-277`; `pkg/merkle/verify.go:20-32` | `merkle.VerifyConsistency` (`verify.go:22-31`) explicitly handles `old.Size == new.Size` (rejects non-empty proof or hash mismatch with `422`, else returns `nil`), atomically stores, returns **`200 OK`**. | **Yes** — `req.Checkpoint.Cosign(w.signer, uint64(time.Now().Unix()))` (`L176`) on every request. | **None.** | None in `sigsum-witness`. (Note: Sigsum production witnesses run `litewitness` over the same protocol.) |
| **`sigsum/log-go` (production Sigsum log)** `@bbb470b9` | `internal/state/single.go:122-176`; `internal/witness/witness.go:79-112` | Runs a periodic rotation loop every `interval`; even when no new leaves arrive (`nextTH == currentTH`), unconditionally calls `collector.GetCosignatures(ctx, &nextSTH)` sending `old <N>` with empty proof (handling one `409 Conflict` retry on cold start). | N/A (client — relies on witnesses minting fresh timestamps). | N/A | Bounded by rotation `interval`. |
| **`transparency-dev/tessera`** `@722a65d0` | `append_lifecycle.go:54-55`; `storage/posix/files.go:714-744`; `internal/witness/client.go:362-404`; `cmd/examples/posix-oneshot/main.go:85-168` | Long-running Tessera natively supports heartbeat-free republishing via `WithCheckpointRepublishInterval` (default **`10m`**). `witnessClient.update` (`L367-390`) handles `409 Conflict` by adopting `actualSize` and retrying with `old <actualSize>`. | N/A (client). | **Stateless-CI pitfall (`files.go:714-744`):** skips same-size publish (`skipped_no_growth`) whenever `time.Since(stat("checkpoint").ModTime()) < CheckpointRepublishInterval`! | `posix-oneshot` omits `WithCheckpointRepublishInterval` and exits immediately after `shutdown` when `filesToAdd` is empty. |

#### 3.3 Operational Implications for a Stateless CI Runner (`max_witness_age = 24h`, 5–50 Releases/Year)

1. **Zero heartbeat leaves are required:** Heartbeat-free periodic re-witnessing works natively across C2SP, `litewitness`, `omniwitness`, and Sigsum witnesses. A low-volume release log (5–50 releases/year) does **not** need dummy heartbeat leaves (which would bloat delta-leaf monotonicity scans and muddy release history).
2. **Quota budget is negligible:** On the Public Witness Network (`transparency-dev/witness-network@ff8887b0`), staging log lists (`lists/staging/log-list-10qps-4klogs.1` and `log-list-100qps-40klogs.1`) assign a minimum per-log budget of **`qpd 24`** (24 requests/day, up to `qpd 86400`). Re-witnessing every **6 hours** (`4` requests/day, or `8` with cold-start `409` size discovery — reducible to `4` by reading the current `old <N>` from the committed `checkpoint` file) uses only **16.7%** of the smallest `qpd 24` allocation while keeping witness timestamps `<= 6h` old (providing a 4x safety margin inside `max_witness_age = 24h` against single-run cron failures).
3. **Avoid the `tessera` `posix-oneshot` `git checkout` `mtime` trap:** Because `git checkout` sets every file's `mtime` to `now`, invoking `tessera`'s `posix-oneshot` with 0 entries in a fresh GitHub Actions container makes `publishedAge ≈ 0s < 10m` and triggers `skipped_no_growth` (`storage/posix/files.go:734-744`). For a stateless CI re-witness cron job, **do not run `posix-oneshot` with 0 entries**: instead, read the existing log-signed 3-line `checkpoint` (size `N`), strip old witness signature lines (keeping the log signature), `POST /add-checkpoint` with `old <N>\n\n<checkpoint>` directly to each configured witness (retrying once on `409 Conflict` if a witness is behind), verify the returned `cosignature/v1` signatures and quorum locally, and publish the updated `checkpoint` file. Because the log body `(origin, N, root)` is unchanged, the re-witnessing cron job does **not even need access to the log's private signing key**!

## Boundaries

- **Known not to apply:**
  - The zero-dependency Rust verifier (`support/zero_dep_ed25519_c2sp_tar.rs`) processes **public verification inputs only** (zero private keys). Its non-constant-time field/scalar operations are **known not to apply** to signing, key generation, or ECDH secret-key operations.
  - The `0` RSA finding applies strictly to the live `2026-12-12` Sigstore Public Good and GitHub Attestations `trusted_root.json` files and default `cosign` / `@sigstore/sign` Fulcio leaf issuance; private/enterprise Sigstore deployments or bring-your-own-key RSA signers can still emit RSA signatures or RSA TSA chains.
- **Not examined:**
  - Live HTTP probing of individual Public Witness Network staging operator reverse proxies (e.g., nginx/Cloudflare/bastion per-IP burst limits below a log's registered `qpd`) was not performed; witness rate-limiting findings reflect the witness server source (`litewitness`, `omniwitness`, `sigsum-witness`) and the published `witness-network` `qpd` registry.
  - Experimental ML-DSA-44 (`0x06`, `subtree/v1`) post-quantum witness cosignatures in `litewitness` / `omniwitness` were not benchmarked for Rust verification LOC (note that `cosignature/v1` Ed25519 remains supported by both `litewitness` and `omniwitness` alongside ML-DSA-44).
  - Pure-Rust `no_std` JSON parsers smaller than `serde_json` (such as `miniserde` or hand-written tokenizers) were not individually measured via Cargo; the hand-rolled lower bound in Section 2.2 reflects a minimal strict RFC 8259 parser.
- **Unknown:**
  - Whether a future `const-oid` patch release (`> 0.10.3`) will reject leading-`0x80` non-minimal OID subidentifiers; `RustCrypto/formats@b90098f2` (`2026-11-29`) still accepts them as of `2026-12-12`.
  - Whether future Sigstore Rekor v2 shard rotations (`log2026-*`) or post-quantum CAs will add ML-DSA keys to `trusted_root.json`.

## Evidence

All evidence was collected and verified on `2026-12-12` on Linux `x86_64` (`rustc`/`cargo` `1.102.0-nightly 3ef0c22cd`, OpenSSL `3.6.5`, Python `3.13`).

- **Live Sigstore & GitHub trusted roots and signing configs:**
  - `sigstore/root-signing@41971fc68506fe5a0aa2dd85d7f7346d518cc742`:
    - `targets/trusted_root.json` (`6,787` B, `sha256:6494e21ea73fa7ee769f85f57d5a3e6a08725eae1e38c755fc3517c9e6bc0b66`), preserved in `support/fixtures/sigstore_public_good_trusted_root.json`, verified JSON-equal to `gh attestation trusted-root` line 0 (`5,747` B, `sha256:844a1c6de3986c9f02070266b25e0d1a2fa99ceccc89f6b9ad90aae47b62a16e`).
    - `targets/signing_config.v0.2.json` (`1,034` B, `sha256:9711a6d5375706957a4859af31c5866a4474f81f0544f9f4b76c9c4f4c8a539c`), preserved in `support/fixtures/sigstore_signing_config.v0.2.json`.
    - `targets/signing_config_rekor_v2.v0.2.json` (`1,230` B, `sha256:0f5f38554e29e770d4d5d6f0e1b51fcbf84f61dc6934530a09b7a901eaad5bee`), preserved in `support/fixtures/sigstore_signing_config_rekor_v2.v0.2.json`.
    - `metadata/targets.json` (version `14`, expires `2036-05-09T09:00:52Z`) confirms all target SHA-256 digests and lengths.
  - `gh attestation trusted-root` line 1 (GitHub Artifact Attestations live root, `33,690` B raw, `sha256:6927a9dbde2d0e1023558eb3dde08a4acc84da862ee4ddb55a2f710ca9a17c60`), preserved (with trailing LF, `33,691` B, `sha256:e43c73aecf99adb7a6a00408b60ba12c61fb602474eb74c3aef3d7fa5a2b7339`) in `support/fixtures/github_attestations_trusted_root.json`.
  - Parsed via standalone `support/parse_sigstore_trusted_root.py`.
- **Offline expiry verification & `const-oid` non-minimal OID acceptance:**
  - `sigstore/sigstore-go@93e81d7978560c07687893c941ed993c7c2206fb`: `pkg/root/certificate_authority.go:37-66`, `pkg/root/timestamping_authority.go:46-75`.
  - `sigstore/timestamp-authority@462298bc8e97b693a9bc4ece06906daf2c9cb6b5`: `pkg/verification/verify.go:316-340,402-472`.
  - `RustCrypto/formats`: tag `const-oid/v0.9.6` (`const-oid/src/arcs.rs:51-101`, `const-oid/src/lib.rs:80-86,140-170`) and commit `b90098f2ce10c85386fd7420baa4b2e02f890222` (`const-oid@0.10.3`, `const-oid/src/arcs.rs:51-103`, `const-oid/src/lib.rs:65-66,295-311`; `der/src/asn1/oid.rs:12-28`), verified by compiling and running against crates.io `const-oid@0.9.6` and `const-oid@0.10.3`.
- **Zero-dependency Rust verifier & Cargo footprint measurements:**
  - Standalone verifier preserved at `support/zero_dep_ed25519_c2sp_tar.rs`; compiled with `rustc --edition=2024 -O -D warnings` (0 warnings, `#![forbid(unsafe_code)]`) and executed cleanly on all RFC 8032 Section 7.1, C2SP `signed-note.md`, malleability, and POSIX ustar `.tar` tests.
  - Cargo footprints measured via `cargo metadata --filter-platform x86_64-unknown-linux-gnu --format-version 1` + unpacked crates.io source scans (excluding `tests/`, `benches/`, `examples/`, `fuzz/`, `target/`).
- **C2SP periodic re-witnessing sources:**
  - `C2SP/C2SP@036496465e60816d209d67dbf550e5f3d7c79d81`: `tlog-witness.md:138-193`, `tlog-cosignature.md:102-125`.
  - `FiloSottile/torchwood@7ab3d248729f0251e1963f5b8fe916370588b87f`: `internal/witness/witness.go:271-365`, `cosignature.go:37-75`.
  - `transparency-dev/witness@beb422d5c80ebdba7ec03e206876e2b02ac3d320`: `witness/witness.go:289-398`, `omniwitness/omniwitness.go:148-162,233-242`.
  - `sigsum/sigsum-go@99dfa61aab9bc6d38efce2affc075d3cb098b262`: `cmd/sigsum-witness/sigsum-witness.go:159-185,249-277`, `pkg/merkle/verify.go:20-32`.
  - `sigsum/log-go@bbb470b993272abd119f2a01f3f42535d0705c3a`: `internal/state/single.go:122-176`, `internal/witness/witness.go:79-112`.
  - `transparency-dev/tessera@722a65d032beaa5b2e651bfaa0c5e5b8b718b9ed`: `append_lifecycle.go:52-55`, `storage/posix/files.go:681-764`, `internal/witness/client.go:362-404`, `cmd/examples/posix-oneshot/main.go:85-168`.
  - `transparency-dev/witness-network@ff8887b0788475758397aefea8b301badf4ee101`: `log-list-format.md`, `lists/staging/log-list-10qps-4klogs.1`, `lists/staging/log-list-100qps-40klogs.1`.

## Revalidation

1. **Re-check live Sigstore & GitHub trusted roots against preserved golden fixtures:**
   ```bash
   gh attestation trusted-root > /tmp/live_roots.jsonl
   python3 support/parse_sigstore_trusted_root.py \
     support/fixtures/sigstore_public_good_trusted_root.json \
     support/fixtures/github_attestations_trusted_root.json
   ```
   Diff `distinct_curves_or_key_types`, `distinct_cert_sig_algs`, and entry counts against newly fetched live roots to detect any new curve (e.g., ML-DSA or RSA), new Rekor v2 shard (`log2026-*`), or CA/TSA rotation.
2. **Re-verify the zero-dependency `#![forbid(unsafe_code)]` Ed25519 + SHA-256 + C2SP + ustar `.tar` verifier:**
   ```bash
   rustc --edition=2024 -O -D warnings support/zero_dep_ed25519_c2sp_tar.rs -o /tmp/ed25519_probe
   /tmp/ed25519_probe
   ```
3. **Re-check `const-oid` non-minimal OID arc handling on future releases:**
   Inspect `Arcs::try_next` in `RustCrypto/formats:const-oid/src/arcs.rs` for a leading-`0x80` check (`arc_bytes == 1 && byte == 0x80`), or run `ObjectIdentifier::from_bytes(&[0x2a, 0x80, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01])` against the target `const-oid` version.
4. **Re-check C2SP witness re-witnessing semantics:**
   Diff `FiloSottile/torchwood:internal/witness/witness.go` (`checkConsistency` / `processAddCheckpointRequest`), `transparency-dev/witness:witness/witness.go` (`next.Size == prevSize` branch), and `transparency-dev/tessera:storage/posix/files.go` (`publishCheckpoint`) against the pinned revisions in `REPORT.json`.
