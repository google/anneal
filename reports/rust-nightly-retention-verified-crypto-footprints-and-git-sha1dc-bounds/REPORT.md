# Rust Nightly Retention, Verified Crypto TCB Footprints, and Git SHA-1DC / Packfile Anti-DoS Bounds

## Summary

- **`static.rust-lang.org` retains full nightly `rustc`, `rustc-dev`, and `cargo` `.tar.xz` archives—plus `.sha256` and PGP `.asc` signatures—back to `2020-01-15` for both `x86_64` and `aarch64`, but `rustup` and `elan` toolchain files cannot pin hashes:**
  - Live `GET`/`HEAD` probes across 14 sampled nightly dates from `2020-01-15` through `2026-11-25` (2 dates/year across 2020–2026) return **294/294 HTTP 200** across `channel-rust-nightly.toml` (`.toml`, `.sha256`, `.asc`) and actual `rustc`, `rustc-dev`, and `cargo` `.tar.xz` (`.tar.xz`, `.sha256`, `.asc`) archives on both `x86_64-unknown-linux-gnu` and `aarch64-unknown-linux-gnu`. (`2019-01-15` predates `rustc-dev` manifest publication for both targets.)
  - In `rust-lang/rustup`, `ToolchainSection` (`src/config.rs:979-991`) has no hash/digest field and omits `#[serde(deny_unknown_fields)]`: adding `sha256 = "..."` to `rust-toolchain.toml` is **silently ignored (`rc=0`, zero warnings)**. In `leanprover/elan`, `ToolchainDesc::from_resolved_str` accepts only `origin:release`, local names, or absolute paths, and `DownloadCfg::download_and_check` performs HTTPS-only downloads with zero hash or signature checks.
  - **Consumer `cargo install` lockfile traps across versions:** Empirically bisecting Cargo `1.84.0`–`1.100.0` shows that **`cargo install` without `--locked` silently ignores a `.crate`'s bundled `Cargo.lock` and resolves newer transitive dependencies on all Cargo releases `<= 1.99.1`** (`1.84.0`, `1.89.0`, `1.93.0`, `1.93.1`, `1.94.0`, `1.96.0`, `1.99.0`, `1.99.1`). Starting in **Cargo `1.100.0`** (`rust-lang/cargo@8b65910b526a`, `fix(install): use lockfiles by default`), `cargo install` honors a bundled `Cargo.lock` by default—**however**, when a `.crate` omits `Cargo.lock`, **even `cargo +1.100.0 install --locked` exits `0`** with a warning only while resolving newer dependencies. Furthermore, `cargo package` rewrites `Cargo.toml` (preserving `Cargo.toml.orig`), rejects dirty trees unless `--allow-dirty` is passed (adding `"dirty": true`), and **neither `crates.io` nor `cargo install --locked` verifies `.cargo_vcs_info.json`** (a tampered `.crate` claiming a forged `git.sha1` installs cleanly with `rc=0`).
- **Offline Sigstore v0.3 vs. formally verified crypto vs. C2SP vs. sandboxed binary TCB footprints reveal a hard P-384 formal-verification gap:**
  - **(a) Stripped RustCrypto offline Sigstore v0.3 crypto bundle** (`p384`, `p256`, `ed25519-compact`, `der[oid]`, `sha2`, all `default-features = false`): **28 crates, 1 `build.rs` (`generic-array`), 0 proc-macros, 0 `*-sys`, 0 C/asm, 101,474 `.rs` LOC, 154 `unsafe` tokens**. Crucially, `p384@0.13.1` and `ed25519-compact@2.6.1` already embed Fiat-Crypto-synthesized field/scalar arithmetic. Adding `x509-cert 0.2.5` + `cms 0.2.3` (RFC 3161 CMS) pulls `der_derive` (`syn 2.0`, `quote`, `proc-macro2`), jumping to **39 crates, 3 `build.rs`, 1 proc-macro, 176,467 LOC, 249 `unsafe`**.
  - **(b) Formally verified crypto extractions (`libcrux`, Fiat-Crypto, HACL\*):** **Neither `libcrux` nor `HACL*` provides formally verified P-384 ECDSA verification** (required for Sigstore Fulcio P-384 roots/intermediates). `HACL*` (maintenance mode; C/asm extraction only, no Rust crates) implements SHA-2, Ed25519, and P-256 ECDSA (`7,944` C/H LOC across those core modules + KaRaMeL headers), with no P-384. `cryspen/libcrux` packages HACL\*-verified pure-Rust `libcrux-sha2` (`0.0.11`), `libcrux-ed25519` (`0.0.12`), and `libcrux-ecdsa` (`0.0.11`, **P-256 only**), totaling **14 crates, 2 `build.rs`, 1 proc-macro (`libcrux-macros` pulling `syn 3.0` + `rand 0.10`), 91,112 LOC, 158 `unsafe`** (of which the actual `libcrux-*` crypto crates are only **17,684 LOC / 33 `unsafe`**, while `syn`+`proc-macro2`+`quote`+`rand` account for 80.6% of LOC). `libcrux-p384@0.0.3` (`2 crates, 7,921 LOC`) implements **ECDH only (`derive_ecdh`)**, not ECDSA. `fiat-crypto@0.3.0` (`1 crate, 0 build.rs, 0 proc-macros, 0 unsafe, 99,806 LOC` total; `13,972 LOC` for 64-bit P-256 + P-384 + Curve25519 field+scalar modules) covers only modular field/scalar arithmetic, not curve/ECDSA verification. Covering Sigstore v0.3 with `libcrux` therefore requires a hybrid adding RustCrypto `p384` + `der` (**40 crates, 3 `build.rs`, 1 proc-macro, 182,739 LOC, 311 `unsafe`**).
  - **(c) Minimalist C2SP Signed Notes / Ed25519 + SHA-256:** Zero X.509/ASN.1/CMS/protobuf. With `ed25519-compact@2.6.1` + `sha2@0.10.9` (no-default): **10 crates, 1 `build.rs`, 0 proc-macros, 35,254 LOC, 121 `unsafe`**; pairing `ed25519-compact` with ~120 LOC zero-dep SHA-256 + ~200 LOC C2SP note/checkpoint parser drops to **1 crate, 0 `build.rs`, 0 proc-macros, ~6,800 LOC, 1 `unsafe`** (verified against the official C2SP `signed-note` test vector).
  - **(d) Delegated SHA-256-pinned binary in a networkless `seccomp` sandbox:** System `/usr/bin/openssl` (`3.6.5`, `debian-amd64`) is **1.06 MiB** (`1,115,624` B) with **6 dynamic libraries** (`11.42 MiB` total binary+`.so`), supports offline `pkeyutl -verify`, `dgst -verify`, `verify -no-CAfile -no-CApath -no-CAstore`, `cms`, and `ts`, and executes `pkeyutl -verify` (Ed25519) in **19 distinct syscalls** (`159` calls total, **0 network syscalls**). Upstream `sigstore/cosign v3.1.6` is a static Go binary (`CGO_ENABLED=0`) weighing **140.3 MiB** (`linux-amd64`) / **131.4 MiB** (`linux-arm64`) with native `--offline --bundle --trusted-root` Sigstore v0.3 verification.
- **Real SHAttered / Shambles `sha1dc` behavior in Git objects & empirically calibrated packfile anti-DoS bounds:**
  - Against the authentic 320-byte **SHAttered** prefix pair (`f92d74e3...`) and 640-byte **SHA-1-is-a-Shambles** chosen-prefix pair (`8ac60ba7...`), both `sha1-checked@0.10.0` (`10 crates, 0 proc-macros, 29,571 LOC, 360.3 MiB/s`) and `sha1collisiondetection@0.4.0` (`4 crates, 1 proc-macro, 32,139 LOC, 311.6 MiB/s`) achieve **100% deterministic collision rejection** and compute distinct safe-mitigated digests (vs. plain hardware-accelerated `sha1@0.10.7` at `1,499.0 MiB/s`—a `4.16x`–`4.81x` cost).
  - **Critical Git-wrapping subtlety:** Wrapping raw SHAttered/Shambles bytes directly as Git blobs (`"blob <len>\0" || payload`, whether unaligned or 64-byte padded) changes the SHA-1 chaining value `ihv` entering the precomputed collision blocks, **destroying the collision property** (producing distinct Git OIDs) so neither Git `2.56.1` (`git hash-object`, `git index-pack --strict`, `git unpack-objects --strict`) nor `sha1-checked` flags them. A valid SHA-1DC regression test for a Git reader must test the underlying `sha1dc` primitive directly on SHAttered/Shambles (as Git's own `t/t0013-sha1dc.sh` does via `test-tool sha1`) or use a collision constructed with the Git object header as its prefix.
  - **Empirically calibrated packfile v2 anti-DoS bounds across `310,868` real packed objects** (`google/zerocopy`, `google/anneal`, `google/anneal:reference`, and `fuchsia.googlesource.com/fuchsia`): real repositories legitimately reach **delta chain depth `50`** (`1,038` objects `> 25` in `anneal`, `1,026` in `fuchsia`), **single-object `target_size / compressed_delta` ratios of `42,942x`** (a 14.2 MiB blob with a 331-byte compressed delta), **small-blob zlib ratios of `240.94x`** (`113,000` B -> `469` B), and **cumulative pack expansion of `80.68x`** (`131.1 MiB` pack expanding to `5.99 GiB` across all historical revisions). Naive per-object delta-ratio caps (`<= 1,000x`), tight small-object zlib caps (`<= 128x`), or fixed `4 GiB` cumulative budgets **falsely reject real repositories**. Enforcing **`max_depth = 64`**, **`max_obj_bytes = 64 MiB`**, **`max_zlib_ratio = 256x` for streams `>= 1 MiB`**, and **`max_pack_expansion_ratio = 128x` (floor `512 MiB`, ceiling `16 GiB`)** yields **0 false rejections across all `310,868` real objects** while deterministically rejecting a 686-byte depth-20 `1 GiB` exponential delta bomb (`1,565,221x` amplification), a 1,022-byte depth-70 delta bomb, and a 61 KiB `60 MiB` (`1,028.7x`) zlib bomb.

## Applicability

This report extends three companion corpus reports without duplicating their settled baselines:
- `tcb-crypto-dependency-footprints-reproducible-multiarch-builds-and-revocation-lifecycle` (broad archive+crypto dependency stacks, cross-dir reproducibility, `cargo yank` revocation);
- `crates-io-trusted-publishing-github-environments-and-release-provenance-gates` (`crates.io` RFC 3691 OIDC mechanics, `trustpub_only` owner authority matrix, GitHub Deployment Environments);
- `git-256-auxiliary-cache-spoofing-config-injection-and-pure-rust-object-reading` (Git `2.56.1` auxiliary-cache spoofing, config precedence, pure-Rust packfile v2 reader benchmark).

All live network probes, Cargo builds, Rust `cargo metadata --filter-platform x86_64-unknown-linux-gnu` measurements, SHA-1DC benchmarks, OpenSSL `strace` profiles, and packfile scans were executed on `2026-12-11` on Linux `x86_64` with `rustc`/`cargo` `1.84.0`–`1.100.0` (`0ef1bc386`) and `nightly-2026-11-25` (`739adecd4`), Git `2.56.1`, OpenSSL `3.6.5` (`debian-amd64`), and CPython `3.13`.

Subject relationships:
- `static.rust-lang.org`, `rust-lang/rustup`, `leanprover/elan`, `rust-lang/cargo`, and `rust-lang/crates.io` jointly define the toolchain and crate bootstrap trust surface for Rust + Lean consumers.
- `RustCrypto/elliptic-curves` (`p256`/`p384`/`der`/`cms`/`x509-cert`/`sha2`/`ed25519-compact`), `cryspen/libcrux`, `mit-plv/fiat-crypto`, `hacl-star/hacl-star`, `C2SP/C2SP`, `OpenSSL 3.6.5`, and `sigstore/cosign v3.1.6` represent four architectural tiers for offline cryptographic signature and transparency-log verification.
- `cr-marcstevens/sha1collisiondetection` (`sha1dc` + Rust crates `sha1-checked`, `sha1collisiondetection`), `git/git`, and the public repositories `google/zerocopy`, `google/anneal`, and `fuchsia.googlesource.com/fuchsia` calibrate collision-detection and anti-DoS defenses for pure-Rust Git object and packfile v2 verifiers.

## Findings

### 1. Rust Nightly `rustc-dev` Historical Retention (2020–2026) and Consumer Bootstrap Traps

#### 1.1 `static.rust-lang.org` Live Retention Matrix (`2020-01-15` through `2026-11-25`)

Basis: execution (`support/probe_nightly_retention.py`, live HTTP `GET` on `channel-rust-nightly.toml` and `HEAD` on `.sha256`, `.asc`, and actual `rustc`, `rustc-dev`, `cargo` `.tar.xz` + `.sha256` + `.asc` URLs on `2026-12-11`).

Every sampled date across all seven years returned **HTTP 200** for the manifest (`.toml`, `.sha256`, `.asc`) and for **100% (`252/252`)** of actual `rustc`, `rustc-dev`, and `cargo` `.tar.xz` archives plus their `.sha256` and PGP `.asc` sidecars on both `x86_64-unknown-linux-gnu` and `aarch64-unknown-linux-gnu`:

| Nightly Date | `rustc` Version | Manifest `.toml`/`.sha256`/`.asc` | `rustc-dev` `x86_64` `.tar.xz` Size (MiB) | `rustc-dev` `aarch64` `.tar.xz` Size (MiB) | `rustc` `x86_64` / `aarch64` (MiB) | `cargo` `x86_64` / `aarch64` (MiB) | All `.tar.xz` + `.sha256` + `.asc` HTTP 200? |
|---|---|---|---:|---:|---:|---:|---|
| `2020-01-15` | `1.42.0-nightly (8a87b945b)` | `200 / 200 / 200` | `191.2` | `222.5` | `58.6 / 63.7` | `4.8 / 4.2` | **Yes (18/18)** |
| `2020-07-15` | `1.46.0-nightly (23744c84d)` | `200 / 200 / 200` | `73.7` | `103.0` | `49.3 / 58.0` | `5.0 / 4.4` | **Yes (18/18)** |
| `2021-01-15` | `1.51.0-nightly (e38fb306b)` | `200 / 200 / 200` | `103.9` | `128.2` | `50.5 / 77.0` | `6.0 / 5.3` | **Yes (18/18)** |
| `2021-07-15` | `1.55.0-nightly (2f391da2e)` | `200 / 200 / 200` | `99.3` | `131.0` | `50.9 / 98.6` | `6.1 / 5.4` | **Yes (18/18)** |
| `2022-01-15` | `1.60.0-nightly (ad46af247)` | `200 / 200 / 200` | `112.3` | `144.1` | `54.1 / 72.9` | `6.1 / 5.5` | **Yes (18/18)** |
| `2022-07-15` | `1.64.0-nightly (c2f428d2f)` | `200 / 200 / 200` | `133.2` | `166.0` | `55.5 / 78.1` | `6.6 / 6.1` | **Yes (18/18)** |
| `2023-01-15` | `1.68.0-nightly (afaf3e07a)` | `200 / 200 / 200` | `111.6` | `129.1` | `67.6 / 89.9` | `6.7 / 6.4` | **Yes (18/18)** |
| `2023-07-15` | `1.73.0-nightly (ad963232d)` | `200 / 200 / 200` | `87.2` | `104.7` | `63.6 / 74.9` | `7.9 / 7.6` | **Yes (18/18)** |
| `2024-01-15` | `1.77.0-nightly (30dfb9e04)` | `200 / 200 / 200` | `93.5` | `108.3` | `61.5 / 75.5` | `8.0 / 8.0` | **Yes (18/18)** |
| `2024-07-15` | `1.81.0-nightly (d9284afea)` | `200 / 200 / 200` | `100.6` | `116.4` | `67.6 / 81.0` | `8.3 / 8.4` | **Yes (18/18)** |
| `2025-01-15` | `1.86.0-nightly (8361aef0d)` | `200 / 200 / 200` | `106.7` | `90.8` | `69.2 / 47.7` | `8.8 / 7.9` | **Yes (18/18)** |
| `2025-07-15` | `1.90.0-nightly (a00149764)` | `200 / 200 / 200` | `116.3` | `102.8` | `78.3 / 58.2` | `9.7 / 9.2` | **Yes (18/18)** |
| `2026-01-15` | `1.94.0-nightly (86a49fd71)` | `200 / 200 / 200` | `114.6` | `102.2` | `74.8 / 58.7` | `10.5 / 9.9` | **Yes (18/18)** |
| `2026-11-25` | `1.102.0-nightly (739adecd4)` | `200 / 200 / 200` | `114.7` | `103.6` | `80.7 / 66.3` | `10.2 / 9.9` | **Yes (18/18)** |

Additional boundary probe (`2019-01-15`): `channel-rust-nightly.toml` exists (HTTP 200), but `[pkg.rustc-dev]` has neither `x86_64-unknown-linux-gnu` nor `aarch64-unknown-linux-gnu` entries (`available = null`). Historical nightly `rustc-dev` retention therefore spans at least **~7 continuous years (`2020-01-15`–`2026-11-25`)** with zero observed pruning of `.tar.xz`, `.sha256`, or `.asc` artifacts.

#### 1.2 Primary-Source `rustup` and `elan` Toolchain-File Pinning & Archive Verification

Basis: source (`rust-lang/rustup@94b41dce054c`, `leanprover/elan@a39a93da4593`) + execution (`support/probe_cargo_install_traps.py`).

1. **`rust-toolchain.toml` cannot pin a SHA-256 and silently ignores unknown fields:**
   In `rust-lang/rustup` (`src/config.rs:979-991`), `ToolchainSection` is deserialized with default `serde::Deserialize` (no `#[serde(deny_unknown_fields)]`) and contains only five fields:
   ```rust
   #[derive(Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
   pub(crate) struct ToolchainSection {
       channel: Option<String>,
       path: Option<PathBuf>,
       pub components: Option<Vec<String>>,
       pub targets: Option<Vec<String>>,
       profile: Option<String>,
   }
   ```
   Placing `sha256 = "0000...0000"` inside `[toolchain]` in `rust-toolchain.toml` and invoking `rustc --version` exited with **`rc=0` and empty stderr (zero warnings)**. During downloads, `DownloadCfg::download_hash` (`src/dist/download.rs`) fetches `channel-rust-*.toml.sha256` from the same `dist_root_url` over HTTPS and compares component `.tar.xz` files solely against hashes inside that same-origin manifest (`DownloadCfg::download` with `sha2::Sha256`); `.asc` signatures are ignored by `rustup` (GPG support was removed in `v1.26.0`), so pinning an archive digest requires an external bootstrapper (e.g., Nix fixed-output derivation, container `Dockerfile` `sha256sum -c`, or offline GPG verification of `.asc`).
2. **`lean-toolchain` cannot pin a SHA-256 and `elan` performs zero hash/signature checks:**
   In `leanprover/elan` (`src/elan-dist/src/dist.rs`), `ToolchainDesc::from_resolved_str` matches `lean-toolchain` contents strictly against:
   ```rust
   let pattern = r"^(?:([a-zA-Z0-9-_]+[/][a-zA-Z0-9-_]+)[:])?([a-zA-Z0-9-.]+)$";
   ```
   (or a leading `/` for local filesystem paths). Any extra digest syntax causes `InvalidToolchainName`. In `src/elan-dist/src/download.rs`, `DownloadCfg::download_and_check` invokes `utils::download_file_with_headers` directly with **no SHA-256 verification and no signature verification** (`gpg_key` in `src/elan/config.rs` is commented-out dead code inherited from `rustup`).

#### 1.3 Consumer `cargo install` Lockfile Traps, `.cargo_vcs_info.json`, and `crates.io` `trustpub_only` Status

Basis: source (`rust-lang/cargo@52e4c460a591`, commit `8b65910b526aec82e06d9c21e0f030d077505177`; `rust-lang/crates.io@cbbc11ac1474`) + execution (`support/probe_cargo_install_traps.py` across Cargo `1.84.0`–`1.100.0` and `nightly-2026-11-25`, plus live `crates.io` API).

| Scenario (Local Git-Index Registry: `demoapp 0.1.0` locked to `subdep 0.1.0`, while `subdep 0.1.1` exists) | Cargo `1.84.0`..`1.99.1` (8 toolchains tested) | Cargo `1.100.0` & `nightly-2026-11-25` | Operational Consequence |
|---|---|---|---|
| `cargo install demoapp --version =0.1.0` **(without `--locked`, `.crate` contains `Cargo.lock`)** | **TRAP (`rc=0`): installs `subdep 0.1.1`** (ignores bundled `Cargo.lock`) | **Honors `Cargo.lock` (`rc=0`): installs `subdep 0.1.0`** | Commit `8b65910b526a` (`2026-08-27`, shipped in Rust `1.100.0`) changed registry/path installs to honor `Cargo.lock` by default. Consumers on `<= 1.99.1` remain silently vulnerable to unpinned transitive upgrades without `--locked`. |
| `cargo install --locked demoapp --version =0.1.0` (`.crate` contains `Cargo.lock`) | Honors `Cargo.lock` (`rc=0`, `subdep 0.1.0`) | Honors `Cargo.lock` (`rc=0`, `subdep 0.1.0`) | Safe across all versions **provided** `Cargo.lock` is actually bundled in the `.crate`. |
| `cargo install --locked demoapp --version =0.1.1` **(published `.crate` omits `Cargo.lock`)** | **TRAP (`rc=0`): warning only, installs `subdep 0.1.1`!** | **TRAP (`rc=0`): warning only, installs `subdep 0.1.1`!** | Even with explicit `--locked`, Cargo only emits `warning: no Cargo.lock file published` and **does not fail closed** when a `.crate` lacks `Cargo.lock` (preserved intentionally in `8b65910b526a`). |
| `cargo install --locked demoapp --version =0.1.2` **(forged `.cargo_vcs_info.json`: `sha1 = "deadbeef..."`)** | **Accepted (`rc=0`, `subdep 0.1.0`)** | **Accepted (`rc=0`, `subdep 0.1.0`)** | Neither `cargo install` nor `crates.io` validates `.cargo_vcs_info.json` (`vcs_info.rs` reads `path_in_vcs` only). |

- **`cargo package` mutations and dirty-tree semantics:** `cargo package` rewrites `Cargo.toml` into a normalized manifest (`# THIS FILE IS AUTOMATICALLY GENERATED BY CARGO`, preserving the original as `Cargo.toml.orig`) so `.crate` source trees differ from Git trees even on clean checkouts. Packaging a dirty Git worktree fails closed (`rc=101`) unless `--allow-dirty` is passed, which succeeds (`rc=0`) and adds `"dirty": true` to `.cargo_vcs_info.json`—an unverified self-assertion that downstream consumers cannot trust without independently re-packing or comparing against a signed Git commit tree.
- **`crates.io` Trusted-Publishing-only enforcement status (as of `2026-12-11`):** Per-crate `trustpub_only = true` is live in `rust-lang/crates.io@cbbc11ac1474` and blocks all cookie, legacy API token, and scoped API token publishes (`AuthRejection::TrustpubRequired`), publicly visible on `GET /api/v1/crates/{name}` (e.g., `zerocopy 0.8.66` live response exposes `"trustpub_only": false` alongside version `trustpub_data: {"provider": "github", "repository": "google/zerocopy", "run_id": "...", "sha": "..."}`). However, two structural limits persist: (1) **initial `0.0.1` bootstrap still requires a manual user API token** (`publish-new` scope; Trusted Publishing tokens return `403 Forbidden` for nonexistent crates), and (2) **any single `OwnerKind::User` account can unilaterally toggle `trustpub_only` off** or register up to 5 GitHub configs (`crates-io-trusted-publishing-github-environments-and-release-provenance-gates` §1.3).

---

### 2. Offline Sigstore v0.3 & Transparency-Log Cryptographic Verification Footprint Comparison

Basis: execution (`cargo +1.100.0 metadata --filter-platform x86_64-unknown-linux-gnu --format-version 1`, unpacked crate source scans excluding `tests/`/`benches/`/`examples/`/`fuzz/`, `/usr/bin/openssl 3.6.5` `ldd` + `strace -c`) + source (`cryspen/libcrux@764247886d3f`, `mit-plv/fiat-crypto@671992864ebb`, `hacl-star/hacl-star@f557259007db`, `RustCrypto/elliptic-curves@42d76c29f266`, `C2SP/C2SP@036496465e60`, `sigstore/cosign@0958676c7dda` / `v3.1.6`).

Offline Sigstore v0.3 verification requires four cryptographic primitives plus container parsing: **Fulcio P-384** (X.509/ASN.1 DER root/intermediate/leaf chain), **Rekor v1 P-256** (ECDSA-SHA256), **Rekor v2 Ed25519** (C2SP checkpoint), and **RFC 3161 TSA** (CMS SignedData over P-384/P-256/RSA + SHA-256/384).

| Verification Tier & Concrete Stack (`x86_64-unknown-linux-gnu`) | Covers Full Sigstore v0.3? | Crates / Bins | `build.rs` | Proc-Macros | C / Asm Files | Source `.rs` (or C) LOC | `unsafe` Tokens | Auditability & Key Structural Caveats |
|---|---|---:|---:|---:|---:|---:|---:|---|
| **(a1) Stripped RustCrypto (raw `der`, 0 proc-macros):** `p384` (`ecdsa,sha384`) + `p256` (`ecdsa,sha256`) + `ed25519-compact` + `der` (`oid`) + `sha2` (all no-default) | **Yes** (with hand-written DER X.509/CMS parser) | **28** crates | **1** (`generic-array`) | **0** | 0 | **101,474** `.rs` | **154** | Pure Rust; **0 proc-macros**; `p384@0.13.1` & `ed25519-compact@2.6.1` already embed Fiat-Crypto field/scalar arithmetic (`p384_64.rs`, `p384_scalar_64.rs`, `field25519.rs`). `p256@0.13.2` uses hand-written `0`-`unsafe` field math (`3,368` LOC). |
| **(a2) Stripped RustCrypto + `x509-cert@0.2.5` + `cms@0.2.3`** (no-default) | **Yes** (native X.509 + RFC 3161 CMS types) | **39** crates | **3** | **1** (`der_derive`) | 0 | **176,467** `.rs` | **249** | Adding `x509-cert`/`cms` pulls `der_derive` -> `syn@2.0.119` (`50,120` LOC, `78` `unsafe`), `quote`, `proc-macro2`. |
| **(b1) `libcrux` verified pure-Rust subset:** `libcrux-sha2@0.0.11` + `libcrux-ed25519@0.0.12` + `libcrux-ecdsa@0.0.11` (all no-default) | **NO — missing P-384 ECDSA** (covers SHA-2, Ed25519, P-256 ECDSA only) | **14** crates | **2** (`proc-macro2`, `quote`) | **1** (`libcrux-macros`) | 0 | **91,112** `.rs` (`17,684` in `libcrux-*`) | **158** (`33` in `libcrux-*`) | HACL\*/F\*-extracted Rust (`0` `unsafe` in `libcrux-ecdsa`, `libcrux-ed25519`, `libcrux-p256`; `1` in `libcrux-sha2`). **Surprising bloat:** `libcrux-macros` + `libcrux-traits` unconditionally pull `syn@3.0.10` (`51,803` LOC) + `rand@0.10.5` (`10,546` LOC) = **80.6% of total LOC** even with `default-features = false`! All `libcrux` crates are pre-release `<0.1`. |
| **(b2) `libcrux` + RustCrypto `p384` + `der` hybrid** (fills Fulcio P-384 gap) | **Yes** (with raw `der` X.509/CMS parser) | **40** crates | **3** | **1** (`libcrux-macros`) | 0 | **182,739** `.rs` | **311** | Largest pure-Rust footprint of Tiers (a)–(c); combines `libcrux` (P-256/Ed25519/SHA-2) with RustCrypto `p384` (`14,184` LOC, Fiat-Crypto field math) because `libcrux-p384@0.0.3` (`2 crates, 7,921 LOC`) is **ECDH-only**. |
| **(b3) `fiat-crypto@0.3.0` (`default-features = false`)** | **NO — field/scalar arithmetic only** | **1** crate | **0** | **0** | 0 | **99,806** `.rs` (`13,972` for 64-bit P-256/P-384/25519) | **0** | Coq-synthesized modular arithmetic (`p256_64` `1,881`L, `p256_scalar_64` `2,085`L, `p384_64` `3,659`L, `p384_scalar_64` `3,713`L, `curve25519_64` `716`L, `curve25519_scalar_64` `1,918`L). Contains zero elliptic-curve point ops, zero ECDSA/Ed25519, zero SHA-2. |
| **(b4) `HACL*` C extraction (`dist/gcc-compatible`)** | **NO — missing P-384** (covers SHA-2, Ed25519, P-256 ECDSA) | C lib (no official Rust crate) | C toolchain (`cc`/`make`) | 0 | **10** core `.c`/`.h` + KaRaMeL headers | **7,944** C/H LOC (core subset) | C / FFI `unsafe` | F\*/Low\* -> KaRaMeL C (`Hacl_Hash_SHA2` `1,598`L, `Hacl_Ed25519` `1,893`L, `Hacl_P256` `2,329`L, `Hacl_Curve25519_51` `383`L, `Hacl_Bignum256` `1,741`L). Upstream `hacl-star` is in **maintenance mode** (frozen F\* toolchain; no new features; no `p384`). |
| **(c1) Minimalist C2SP Signed Notes (`ed25519-compact` + `sha2`, no-default)** | **No** (Ed25519 C2SP notes/checkpoints only) | **10** crates | **1** (`generic-array`) | **0** | 0 | **35,254** `.rs` | **121** | Zero X.509, ASN.1, CMS, or protobuf. `ed25519-compact@2.6.1` (`6,479`L, `1` `unsafe`) + `sha2@0.10.9` (`2,359`L + `typenum` `19,354`L). |
| **(c2) Ultra-minimal C2SP Signed Notes (`ed25519-compact` + inline SHA-256 + C2SP parser)** | **No** (Ed25519 C2SP notes/checkpoints only) | **1** crate | **0** | **0** | 0 | **~6,800** `.rs` (or ~1,000–1,500 zero-dep) | **1** (`0` if zero-dep) | Single-crate, zero-`build.rs`, zero-proc-macro verifier for `c2sp.org/signed-note` (`0x01`/`0x04`) and `c2sp.org/tlog-checkpoint` (verified against `C2SP/C2SP:signed-note.md` vector). |
| **(d1) Delegated SHA-256-pinned `/usr/bin/openssl` (`3.6.5`) in networkless `seccomp`** | **Partial/Yes** (raw sigs, X.509, CMS/RFC 3161; caller parses JSON/Merkle) | **1** ELF + **6** `.so` | Host pkg | N/A | Full OpenSSL C/asm | **1.06 MiB** bin (`11.42 MiB` w/ 6 `.so`) | C binary (isolated) | `libcrypto.so.3` (`6.49 MB`), `libssl.so.3` (`1.11 MB`), `libc.so.6` (`2.02 MB`), `libzstd.so.1` (`879 KB`), `libz.so.1` (`121 KB`), `ld-linux` (`230 KB`). `openssl pkeyutl -verify` (Ed25519) invokes **19 syscalls (`159` calls), 0 network syscalls**. Pinning a distro `.so` set across hosts is brittle unless shipped inside a static binary or pinned container. |
| **(d2) Delegated SHA-256-pinned `cosign` (`v3.1.6`) in networkless `seccomp`** | **Yes** (full native Sigstore v0.3) | **1** static ELF | None (Go `CGO_ENABLED=0`) | N/A | Go stdlib + Sigstore Go stack | **140.3 MiB** (`amd64`) / **131.4 MiB** (`arm64`) | Go runtime (isolated) | Single self-contained binary (`cosign-linux-amd64`, `147,143,814` B, `sha256:318a99ad...`); `--offline --bundle --trusted-root` verifies Fulcio + Rekor v1/v2 + RFC 3161 natively; large binary/audit surface (`441 KiB` SBOM) mitigated only by process/seccomp isolation. |

#### Key Verified-Crypto Architecture Takeaways

Basis: source (`cryspen/libcrux@764247886d3f`, `mit-plv/fiat-crypto@671992864ebb`, `hacl-star/hacl-star@f557259007db`, `RustCrypto/elliptic-curves@42d76c29f266`) + derived.

1. **P-384 ECDSA is the decisive bottleneck for end-to-end formally verified Sigstore verification in Rust today:** `libcrux-ecdsa@0.0.11` (`crates/algorithms/ecdsa/src/lib.rs`) explicitly states *"For now only P-256 is supported"*; `libcrux-p384@0.0.3` (`crates/algorithms/p384/src/lib.rs`) implements only `derive_ecdh` using Bas Spitters' fork of `fiat-crypto` and `AU-Curves`; and `hacl-star` has no P-384 at all. Meanwhile, RustCrypto's `p384@0.13.1` already uses Fiat-Crypto-synthesized P-384 field and scalar arithmetic (`0` `unsafe`), meaning **Tier (a1) already gets Coq-verified P-384 field/scalar math with zero proc-macros and 44% less LOC than Tier (b2)**.
2. **C2SP Signed Notes (`c2sp.org/signed-note` & `tlog-checkpoint`) eliminate ASN.1/X.509/CMS entirely:** A signed note is UTF-8 text terminated by `\n\n`, followed by `— <key_name> base64(key_id_be32 || sig)\n` where `key_id = SHA-256(key_name || 0x0A || sig_type || pubkey)[:4]` (`0x01` Ed25519, `0x04` timestamped Ed25519 checkpoint cosignature). A checkpoint body is strictly 3 lines (`origin`, ASCII decimal `tree_size`, canonical base64 RFC 6962 `root_hash`) plus optional extensions. Verifying this format requires ~200 LOC of parsing plus Ed25519 + SHA-256—avoiding both X.509/CMS parser complexity and the P-384 formal-verification gap.
3. **OpenSSL `seccomp` sandbox surface (`strace -c` on `openssl 3.6.5 pkeyutl -verify`):** Offline Ed25519 verification (`-pubin -inkey -rawin -in -sigfile`), P-384 ECDSA verification (`dgst -sha384 -verify`), and offline X.509 verification (`verify -no-CAfile -no-CApath -no-CAstore -CAfile`) all succeeded offline. The exact `strace -f -c` syscall set for `openssl pkeyutl -verify` comprised **19 syscalls** (`access`, `arch_prctl`, `brk`, `close`, `execve`, `fstat`, `futex`, `getrandom`, `lseek`, `mmap`, `mprotect`, `munmap`, `newfstatat`, `openat`, `pread64`, `prlimit64`, `read`, `rseq`, `rt_sigaction`, `set_robust_list`, `set_tid_address`, `write` — 22 including process startup, **0 socket/network syscalls**). Always pass `-no-CAfile -no-CApath -no-CAstore` (and `OPENSSL_CONF=/dev/null`) so OpenSSL cannot fall back to host trust stores or ambient config engines.

---

### 3. Real SHAttered / Shambles `sha1dc` Collision Detection in Git Objects and Real-Repo Packfile Anti-DoS Bounds

#### 3.1 SHAttered & SHA-1-is-a-Shambles Empirical Collision Detection and Throughput

Basis: execution (`support/probe_sha1dc_and_c2sp.py` on `rustc 1.100.0` release build and Git `2.56.1`) + source (`cr-marcstevens/sha1collisiondetection@a06f1adbe552`, `git/git@effcdde351a5:sha1dc_git.c`, `t/t0013-sha1dc.sh`).

| Test Vector & Encoding | Bytes | Standard SHA-1 (`sha1@0.10.7`) | `sha1-checked@0.10.0` (`safe_hash=true`) | `sha1collisiondetection@0.4.0` | Git `2.56.1` (`hash-object` / `index-pack --strict` / `unpack-objects --strict`) |
|---|---:|---|---|---|---|
| **Raw SHAttered prefix 1** (`shattered-1.pdf[:320]`) | 320 | **`f92d74e3874587aaf443d1db961d4e26dde13e9c`** *(COLLIDES)* | **COLLISION DETECTED** -> safe `7117b3cb9225aaf0d8ef1a40e493957b0bf8693d` | **COLLISION DETECTED** -> safe `7117b3cb...` | N/A (Git always prepends `<type> <len>\0`; Git tests raw via `test-tool sha1`) |
| **Raw SHAttered prefix 2** (`shattered-2.pdf[:320]`) | 320 | **`f92d74e3874587aaf443d1db961d4e26dde13e9c`** *(COLLIDES)* | **COLLISION DETECTED** -> safe `29f38ae9fd98e2931120fa0bf213e024250d3f6a` | **COLLISION DETECTED** -> safe `29f38ae9...` | N/A |
| **Raw Shambles vector 1** (`sha-mbles-1.bin`) | 640 | **`8ac60ba76f1999a1ab70223f225aefdc78d4ddc0`** *(COLLIDES)* | **COLLISION DETECTED** -> safe `4f3d9be4a472c4dae83c6314aa6c36a064c1fd14` | **COLLISION DETECTED** -> safe `4f3d9be4...` | N/A |
| **Raw Shambles vector 2** (`sha-mbles-2.bin`) | 640 | **`8ac60ba76f1999a1ab70223f225aefdc78d4ddc0`** *(COLLIDES)* | **COLLISION DETECTED** -> safe `9ed5d77a4f48be1dbf3e9e15650733eb850897f2` | **COLLISION DETECTED** -> safe `9ed5d77a...` | N/A |
| **Git blob wrapping SHAttered 1 / 2** (`"blob 320\0"` + prefix) | 329 | `ef380704...` vs `6e98aef8...` *(NO collision)* | `collision = false` (distinct digests) | `collision = false` (distinct digests) | `rc = 0` on all three commands (distinct OIDs) |
| **Git blob wrapping SHAttered 1 / 2, 64-byte aligned** (`"blob 375\0"` + `55*'A'` + prefix) | 384 | `90d154f0...` vs `c88473da...` *(NO collision)* | `collision = false` (distinct digests) | `collision = false` (distinct digests) | `rc = 0` on all three commands (distinct OIDs) |
| **Git blob wrapping Shambles 1 / 2** (`"blob 640\0"` + vector; unaligned & 64-byte aligned) | 649 / 704 | `5a7c30e9...` vs `fe391784...` (`71e26eea...` vs `7c26ab27...`) *(NO collision)* | `collision = false` (distinct digests) | `collision = false` (distinct digests) | `rc = 0` on all three commands (distinct OIDs) |

**Why Git-wrapped PDF/PGP vectors do not trigger `sha1dc`—and why `sha1dc` still protects Git objects:**
- Basis: source (`git/git@effcdde351a5:sha1dc_git.c`, `t/t0013-sha1dc.sh`) + execution + derived.
- SHA-1DC's unavoidable-bit-condition (UBC) and disturbance-vector detector inspects internal SHA-1 state registers `(A..E)` computed from the **live chaining value `ihv`** entering each 64-byte block. Prepending `"blob <len>\0"` (with or without padding) replaces the initial chaining value entering the precomputed SHAttered/Shambles blocks with an unrelated hash state, breaking their differential path so the wrapped blobs no longer collide and do not exhibit disturbance vectors. That is why Git's own test (`t/t0013-sha1dc.sh`) tests raw `test-tool sha1 < shattered-1.pdf` rather than `git hash-object`.
- Conversely, an attacker executing a **Git-native chosen-prefix Shambles attack** (starting from `SHA1_compress(IV, "blob <N>\0" || ...)` to forge two colliding Git blobs/commits/trees) *does* satisfy SHA-1DC's disturbance vectors on the colliding blocks regardless of the preceding chaining value, causing `git_SHA1DCFinal` (`sha1dc_git.c`) to abort with `fatal: SHA-1 appears to be part of a collision attack` and `sha1-checked` to return `CollisionResult::Collision` / `Mitigated`.
- **Rust crate footprint & throughput comparison (64 MiB single-threaded release build on Linux `x86_64`):**

| Crate (`default-features = false`) | Transitive Crates | `build.rs` | Proc-Macros | Total `.rs` LOC (Crate LOC) | Total `unsafe` (Crate `unsafe`) | 64 MiB Throughput | Relative Cost |
|---|---:|---:|---:|---:|---:|---:|---:|
| `sha1@0.10.7` *(no collision detection)* | 9 | 1 | **0** | 27,240 (`824`) | 95 (`4`) | **1,499.0 MiB/s** | `1.00x` |
| **`sha1-checked@0.10.0`** *(recommended)* | 10 | 1 | **0** | 29,571 (`2,331`) | 96 (`1`) | **360.3 MiB/s** | `4.16x` slower (`+1` crate, `0` proc-macros) |
| `sha1collisiondetection@0.4.0` | 4 | 2 | **1** (`rustversion`) | 32,139 (`6,559`) | 184 (`5`) | **311.6 MiB/s** | `4.81x` slower (pulls `rustversion` proc-macro) |

#### 3.2 Real-Repository Packfile v2 Delta-Chain, Size, and Expansion-Ratio Distributions

Basis: execution (`support/probe_packfile_bounds.py` across 13 real Git packfile v2 files totaling **`310,868` objects** and **`641.2 MiB`** of pack data).

| Public Repository & Pack Scope | Pack Count / Total Size | Total Objects (`OFS_DELTA` / `REF_DELTA`) | Delta Depth `p50 / p95 / p99 / p999 / max` (`>25` / `>50`) | Max Inflated Size (`commit` / `tree` / `blob`) | Max Zlib Ratio (Inflated / Comp) | Max Single-Step Delta Ratio (`target / raw` & `target / comp`) | Max Cumulative Pack Expansion (`sum(target) / pack_bytes`) |
|---|---|---|---|---|---|---|---|
| **`google/zerocopy`** (`491825bc...`, 5 packs `<400 MiB`) | 5 packs / `102.6 MiB` | `143,709` (`109,414` / `0`) | `3 / 10 / 14 / 19 / 26` (`1` / `0`) | `21.2 KB` / `140.3 KB` / **`9.39 MB`** | **`50.14x`** (`83.1 KB / 1.66 KB`) | **`31,746x`** raw / **`42,285x`** comp (`7.78 MB / 184 B`) | **`80.68x`** (`1.32 GB / 16.4 MB`) |
| **`google/anneal`** (`f0489d84...`, 5 packs `<400 MiB`) | 5 packs / `181.0 MiB` | `80,084` (`49,718` / **`113`**) | `3 / 16 / 38 / 49 /` **`50`** (`1,038` / `0`) | `22.4 KB` / `144.1 KB` / **`31.67 MB`** | **`46.48x`** (`296.8 KB / 6.39 KB`) | **`32,085x`** raw / **`42,942x`** comp (`14.21 MB / 331 B`) | **`45.67x`** (`5.99 GB / 131.1 MB`) |
| **`google/anneal` (`reference` branch)** (`00de711d...`, clean single-branch pack) | 1 pack / `259.6 MiB` | `37,446` (`13,219` / `0`) | `2 / 25 / 43 / 49 /` **`50`** (`635` / `0`) | `12.2 KB` / `144.1 KB` / **`30.82 MB`** | **`240.94x`** (`113.0 KB / 469 B`) | **`25,526x`** raw / **`31,666x`** comp (`4.97 MB / 157 B`) | **`16.52x`** (`4.50 GB / 272.2 MB`) |
| **`fuchsia.googlesource.com/fuchsia`** (`4799c98e...`, 2 packs `<400 MiB`) | 2 packs / `68.4 MiB` | `49,629` (`18,445` / **`7,575`**) | `1 / 22 / 38 / 44 /` **`48`** (`1,026` / `0`) | `17.6 KB` / `25.6 KB` / **`13.62 MB`** | **`64.32x`** (`13.62 MB / 211.7 KB`) | **`12,050x`** raw / **`11,802x`** comp (`944.1 KB / 80 B`) | **`8.39x`** (`598.9 MB / 71.4 MB`) |

*(Packfile counts above report per-pack maxima across the scanned packs; `p50..p999` values show the deepest pack in each repository.)*

#### 3.3 Empirically Calibrated Anti-DoS Bounds & Synthetic Bomb Rejection

Basis: execution (`support/probe_packfile_bounds.py --self-test` + full cap validation across all `310,868` real objects above) + derived.

Three empirical pitfalls break naive packfile anti-DoS limits:
1. **Per-object delta-expansion ratio caps (`target_size / compressed_delta <= 1,000x`) cause massive false rejections:** A single-line edit to a 14 MiB blob produces a 331-byte compressed `OBJ_OFS_DELTA` (`42,942x` ratio) because Git delta copy opcodes reference multi-MiB ranges in ~5 bytes. **Do not cap per-object `target_size / delta_size`.**
2. **Small-object zlib ratio caps (`<= 128x` for objects `>= 4 KiB`) falsely reject legitimate repetitive files:** `google/anneal:reference` contains a legitimate `113,000`-byte blob compressed to `469` bytes (`240.94x` zlib ratio). Apply zlib-ratio limits only above a meaningful byte floor (e.g., `inflated >= 1 MiB`) alongside streaming bounded decompression (`max_obj_bytes`).
3. **Low delta depth (`<= 25`) or fixed `4 GiB` cumulative-pack budgets falsely reject standard Git packs:** Git's default `pack.depth = 50` produces thousands of real chains at depths `26..50` (`1,038` in `anneal`, `1,026` in `fuchsia`, `635` in `anneal:reference`), and a single `131.1 MiB` pack in `google/anneal` has `5.99 GiB` cumulative materialized target bytes across all historical revisions.

**Calibrated Anti-DoS Profile (Verified: `0 / 310,868` false rejections on real packs; `3 / 3` synthetic bombs rejected):**

| Anti-DoS Cap | Recommended Default | Margin Over Observed Real Max | Synthetic Bomb Caught (`support/probe_packfile_bounds.py --self-test`) |
|---|---|---|---|
| **Max delta chain depth (`max_depth`)** | **`64`** *(or `256` if `git gc --aggressive` packs must be accepted)* | `1.28x` over Git default `50` (`0` objects `> 50` in `310,868` real objects) | **Depth-70 delta bomb** (`1,022` B pack) rejected at depth `65 > 64`. |
| **Max single inflated / delta-target object (`max_obj_bytes`)** | **`64 MiB`** global *(optional per-type: `commit <= 1 MiB`, `tree <= 16 MiB`, `blob <= 64 MiB`, `tag <= 1 MiB`)* | `2.02x` over max blob (`31.67 MiB`); `>110x` over max tree (`144 KiB`) | **Depth-20 exponential delta bomb** (`686` B pack -> `1 GiB` target, `1,565,221x` amplification) rejected before allocating target (`134,217,728 > 67,108,864`). |
| **Max zlib inflation ratio (`max_zlib_ratio`)** | **`256x`** applied when `inflated >= 1 MiB` *(with streaming hard cap `max_obj_bytes`)* | `3.98x` over max `>= 1 MiB` blob (`64.32x` in `fuchsia`); zero false rejections on `110 KiB / 240.9x` blob | **60 MiB all-zero zlib bomb** (`61,198` B pack, `61,161` B compressed, `1,028.7x` ratio, under `64 MiB` cap) rejected (`1028.7 > 256.0`). |
| **Max cumulative pack expansion (`max_pack_expansion_ratio`)** | **`min(16 GiB, max(512 MiB, 128 * pack_bytes))`** *(plus streaming eviction so peak RAM is bounded by `max_depth * max_obj_bytes` + reachable tree)* | `1.59x` over max observed pack expansion (`80.68x` in `zerocopy`) | Bounds wide-fanout delta bombs (e.g., 10,000 tiny deltas each copying a 10 MiB base from a ~1 MiB pack). |

## Boundaries

- **`static.rust-lang.org` nightly dates outside `2020-01-15`..`2026-11-25` (`not examined` exhaustively):** Retention was probed on 14 sampled dates (2 per year across 2020–2026) plus `2019-01-15`; individual daily nightlies that failed CI upstream may lack specific target components on isolated dates, and `static.rust-lang.org` publishes no formal SLA guaranteeing permanent retention of historical nightlies.
- **Packs larger than `400 MiB` (`not examined` in full):** Four multi-branch local packfiles exceeding `400 MiB` (`719 MiB`–`1.01 GiB`) were skipped in the multi-pack scan; `git gc --aggressive` repositories (which raise `pack.depth` from `50` to `250`) are `known not to apply` to `max_depth = 64` (requiring `max_depth = 256` if aggressive repacks are in scope).
- **Non-Linux targets (`not examined`):** Cargo dependency footprints were filtered strictly for `x86_64-unknown-linux-gnu`; Windows (`windows-sys`), macOS, and `aarch64` crate graphs and `cosign` runtime syscall profiles were `not examined` directly.
- **Actual Git-header chosen-prefix SHA-1 collision (`not examined` — computationally infeasible for a probe):** Constructing a genuine SHA-1 collision prefixed with `"blob <N>\0"` requires `~2^63.4` SHA-1 compressions (`~$45k` GPU cost per Leurent & Peyrin 2020) and was not executed; `sha1dc` detection on Git-prefixed collisions is `derived` from the empirical raw SHAttered/Shambles tests plus `sha1dc`'s chaining-value-independent disturbance-vector algorithm.
- **RFC 3161 TSA live timestamp verification under OpenSSL (`not examined` end-to-end against a live Sigstore bundle):** OpenSSL `ts` and `cms` subcommand presence and offline `pkeyutl`/`dgst`/`verify` execution were verified on `OpenSSL 3.6.5`, but full end-to-end Sigstore v0.3 JSON bundle + RFC 3161 CMS verification via shell glue around `openssl` was not built.
- **Stronger conclusions NOT established:**
  - `cargo install` honoring `Cargo.lock` by default in Rust `1.100.0` does **not** make `--locked` obsolete (consumers on `<= 1.99.1` still ignore `Cargo.lock` without `--locked`, and neither mode fails closed when a `.crate` omits `Cargo.lock`).
  - Adopting `libcrux` today does **not** eliminate unverified Rust crypto for Sigstore v0.3 because `libcrux` lacks P-384 ECDSA and pulls `syn 3.0` + `rand 0.10` via `libcrux-macros`/`libcrux-traits`.

## Evidence

All primary-source inspections and empirical probes were acquired on `2026-12-11`:

1. **Nightly retention probe:** [`support/probe_nightly_retention.py`](support/probe_nightly_retention.py) — live HTTP `GET`/`HEAD` verification of `294/294` URLs across 14 dates (`2020-01-15`..`2026-11-25`) on `https://static.rust-lang.org/dist/`, plus `2019-01-15` boundary check.
2. **Toolchain & Cargo bootstrap probes:**
   - [`support/probe_cargo_install_traps.py`](support/probe_cargo_install_traps.py) — ephemeral local Git-index Cargo registry tests across `1.84.0`, `1.89.0`, `1.93.0`, `1.93.1`, `1.94.0`, `1.96.0`, `1.99.0`, `1.99.1`, `1.100.0`, and `nightly-2026-11-25`, plus `.cargo_vcs_info.json` dirty/forged tests and `rust-toolchain.toml` unknown `sha256` field test.
   - `rust-lang/rustup@94b41dce054ce89dfdea06d639df6a33f0b5c01a`: `src/config.rs:979-991` (`ToolchainSection`), `src/dist/download.rs` (`DownloadCfg::download`, `download_hash`, `dl_v2_manifest`).
   - `leanprover/elan@a39a93da45933cf1244b1cda1a300b5804366a15`: `src/elan-dist/src/dist.rs` (`ToolchainDesc::from_resolved_str`), `src/elan-dist/src/download.rs` (`DownloadCfg::download_and_check`), `src/elan/config.rs`.
   - `rust-lang/cargo@52e4c460a591cc38e20b1cb3d59a764e8477954a` and commit `8b65910b526aec82e06d9c21e0f030d077505177` (`fix(install): use lockfiles by default`, `2026-08-27`).
   - `rust-lang/crates.io@cbbc11ac14747909a2ca3a390e192f80190e0f4c` (`svelte/src/routes/docs/trusted-publishing/+page.svelte`) and live `GET https://crates.io/api/v1/crates/zerocopy`.
3. **Crypto footprint & verified-crypto inspections:**
   - `cargo +1.100.0 metadata --filter-platform x86_64-unknown-linux-gnu --format-version 1` + unpacked `.rs`/C/asm/LOC/`unsafe` scans across 13 isolated Cargo configurations covering Tiers (a1), (a2), (b1), (b2), (b3), (c1), plus `sha1@0.10.7`, `sha1-checked@0.10.0`, and `sha1collisiondetection@0.4.0`.
   - `cryspen/libcrux@764247886d3fdd0868e9f3af5fc8120c2debfd94`: `Cargo.toml`, `Readme.md`, `crates/algorithms/{p384,ecdsa,p256,ed25519,sha2}/{Cargo.toml,src/lib.rs}`.
   - `mit-plv/fiat-crypto@671992864ebbda0be35224c69e03673c89092522`: `fiat-rust/{Cargo.toml,src/lib.rs}` (`fiat-crypto@0.3.0`).
   - `hacl-star/hacl-star@f557259007db9933442dde10aa995c1b00bd3446`: `README.md`, `code/`, `dist/gcc-compatible/Hacl_{Hash_SHA2,Ed25519,P256,Curve25519_51,Bignum256}.{c,h}`.
   - `RustCrypto/elliptic-curves@42d76c29f2663c334b344ed75310259d09223a96`: `p256/src/arithmetic/field/field64.rs`, `p384/src/arithmetic/field.rs`.
   - `C2SP/C2SP@036496465e60816d209d67dbf550e5f3d7c79d81`: `signed-note.md` (including official Ed25519 vector `example.com/foo+530d903a+AekyeRrm56hApGFkyQR4ZCbV54Id2LKaANYcrnKv3U2k`) and `tlog-checkpoint.md`.
   - `OpenSSL 3.6.5` (`debian-amd64`): `ldd /usr/bin/openssl`, offline `pkeyutl`/`dgst`/`verify` execution, and `strace -f -c` syscall profile; `sigstore/cosign@0958676c7dda55b65384b38942fa787780d22e15` (`v3.1.6` release assets and `.goreleaser.yml` / `cmd/cosign/cli/options/verify.go`).
4. **SHA-1DC collision vectors & packfile anti-DoS scans:**
   - [`support/probe_sha1dc_and_c2sp.py`](support/probe_sha1dc_and_c2sp.py) — embeds the authentic 320-byte SHAttered prefix pair and 640-byte SHA-1-is-a-Shambles pair from `cr-marcstevens/sha1collisiondetection@a06f1adbe5522f3c939cd6a3f13d5ec7f4c1a988:test/{shattered-1.pdf,shattered-2.pdf,sha-mbles-1.bin,sha-mbles-2.bin}` and verifies Git `2.56.1`, `sha1@0.10.7`, `sha1-checked@0.10.0`, `sha1collisiondetection@0.4.0`, 64 MiB throughput, and the C2SP `signed-note` Ed25519 vector.
   - `git/git@effcdde351a5f37d13f21ce6d2af9c61f156cfe6`: `sha1dc_git.c` (`git_SHA1DCFinal`) and `t/t0013-sha1dc.sh`.
   - [`support/probe_packfile_bounds.py`](support/probe_packfile_bounds.py) — scanned 13 packfiles (`310,868` real objects) across `google/zerocopy@491825bc`, `google/anneal@f0489d84`, `google/anneal@00de711d` (`reference`), and `fuchsia.googlesource.com/fuchsia@4799c98e`, plus synthetic bomb `--self-test`.

## Revalidation

1. **Re-check `static.rust-lang.org` nightly retention (2020–2026, `x86_64` & `aarch64`):**
   ```bash
   python3 -B reports/rust-nightly-retention-verified-crypto-footprints-and-git-sha1dc-bounds/support/probe_nightly_retention.py
   ```
   Expected: exits `0` with `294/294 HTTP 200` across all 14 sampled dates.
2. **Re-check `cargo install` lockfile behavior, `.cargo_vcs_info.json`, and `rust-toolchain.toml`:**
   ```bash
   python3 -B reports/rust-nightly-retention-verified-crypto-footprints-and-git-sha1dc-bounds/support/probe_cargo_install_traps.py --toolchain 1.100.0
   ```
   Expected: confirms `with_lock_unlocked.resolved == "RESOLVED=subdep-0.1.0"` on `>= 1.100.0` (vs `"RESOLVED=subdep-0.1.1"` if run with `--toolchain 1.99.1`), `no_lock_locked.rc == 0` with `missing_lock_warning == true`, `forged_vcs_locked.rc == 0`, and `rust_toolchain_toml_unknown_sha256_rc == 0`.
3. **Re-check SHAttered / Shambles `sha1dc` detection, throughput, and C2SP Signed Note verification:**
   ```bash
   python3 -B reports/rust-nightly-retention-verified-crypto-footprints-and-git-sha1dc-bounds/support/probe_sha1dc_and_c2sp.py
   ```
   Expected: `sha1_checked_collision == true` and `sha1dc_crate_collision == true` on all 4 raw SHAttered/Shambles vectors (with distinct safe hashes), `false` on Git-blob-wrapped PDF/PGP vectors, and `c2sp_note_verified == true`.
4. **Re-check packfile anti-DoS caps on synthetic bombs and any target Git repository:**
   ```bash
   python3 -B reports/rust-nightly-retention-verified-crypto-footprints-and-git-sha1dc-bounds/support/probe_packfile_bounds.py --self-test --repo /path/to/repo
   ```
   Expected: exits `0`, rejecting all 3 synthetic bombs (`exp_delta_bomb_depth20`, `depth70_delta_bomb`, `zlib_bomb_60mib`) while reporting per-pack distributions and cap acceptance for the target repository.
5. **Re-check verified-crypto P-384 ECDSA coverage:** Inspect `cryspen/libcrux:crates/algorithms/ecdsa/src/lib.rs` and `crates/algorithms/p384/src/lib.rs` (plus `libcrux-macros` dependencies) whenever evaluating a new `libcrux` release; if P-384 ECDSA is added or `libcrux-macros` drops `syn`, re-run `cargo metadata --filter-platform x86_64-unknown-linux-gnu` to update Tier (b) numbers.
