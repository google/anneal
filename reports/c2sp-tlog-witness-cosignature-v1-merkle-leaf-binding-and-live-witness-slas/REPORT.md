# C2SP `tlog-witness` & `cosignature/v1` Merkle Leaf Binding, Skipped-Epoch Un-Revocation Closure, and Live Public Witness Ecosystem Reality

## Summary

- **Checkpoint extension lines (Line 4+) are provably vulnerable to split-view forgery under standard C2SP witnesses, whereas RFC 6962 Merkle leaf binding closes the attack completely:**
  - In `C2SP/C2SP@03649646`, `tlog-checkpoint.md:62-65` explicitly marks Line 4+ extension lines **`NOT RECOMMENDED`** (*"neither auditable by log monitors, nor signed in all signature algorithms"*). Under ML-DSA-44 checkpoint cosignatures (`0x06`, `CosignedSubtree`), Line 4+ is **excluded from the signed payload altogether** (`tlog-checkpoint.md:89-92`).
  - Even under Ed25519 `cosignature/v1` (`0x04`), where extension lines appear in the Ed25519 message bytes, `tlog-cosignature.md:209-210` specifies that they are opaque with no witness semantics. Direct source inspection of **both** major C2SP witness implementations—`FiloSottile/torchwood@7ab3d248` (`internal/witness/witness.go:271-354`, `litewitness`) and `transparency-dev/witness@beb422d5` (`witness/witness.go:220-334` via `transparency-dev/formats@4a88a62d` `log/checkpoint.go:59-87`)—confirms that witnesses persist and check **only `(origin, tree_size, root_hash)`**, explicitly allowing a log to re-submit the exact same `(tree_size, root_hash)` (`old N`, empty proof) with **conflicting Line 4+ metadata** and obtain fresh valid `cosignature/v1` signatures on both views.
  - Encoding each release-epoch record (`epoch`, `git_commit`, `tcb_tree_sha256`, `oci_digests`, `min_valid_epoch`, `revoked_epochs`) as an **RFC 6962 Merkle leaf (`SHA-256(0x00 || canonical_leaf_bytes)`)** authenticated by an inclusion proof (`0x01 || left || right`) against the witness-cosigned `(tree_size, merkle_root)`—and rejecting all checkpoints carrying Line 4+ extensions—binds every byte of release metadata to the append-only Merkle root checked by every witness.
- **Exact byte-level C2SP wire binding and skipped-epoch un-revocation closure:**
  - Key ID derivation follows `SHA-256(key_name || 0x0A || sig_type || raw_pubkey)[:4]` with `sig_type = 0x01` for Ed25519 log signatures, `0x04` for Ed25519 `cosignature/v1` (signing `"cosignature/v1\ntime <u64>\n" || checkpoint_body`, emitting `key_id || be_u64(timestamp) || sig64`), and `0x06` for ML-DSA-44 `subtree/v1`. Strict RFC 4648 Section 3.5 canonical base64 decoding is mandatory (`signed-note.md:30-31`).
  - **Skipped-epoch un-revocation trap:** An RFC 6962 consistency proof guarantees append-only immutability of leaves `[0, N_old)` inside tree `N_new`, **not** application-level monotonicity across `[N_old, N_new)`. A verifier comparing only its cached leaf `N_old - 1` against the latest leaf `N_new - 1` is **fooled** when an intermediate skipped leaf `k ∈ [N_old, N_new - 1)` revokes an epoch (or raises `min_valid_epoch`) and leaf `N_new - 1` silently drops that revocation. Closing this requires verifying RFC 6962 consistency `(N_old, R_old) -> (N_new, R_new)` **and** authenticating every contiguous delta leaf `k ∈ [N_old, N_new)` against `R_new` while enforcing step-by-step monotonicity (`epoch[k] > epoch[k-1]`, `min_valid_epoch[k] >= min_valid_epoch[k-1]`, `revoked_epochs[k] ⊇ revoked_epochs[k-1]`).
  - Both our runnable Python probe (`support/c2sp_tlog_verifier_probe.py`, passing the official C2SP `signed-note.md` test vector plus 7 negative controls) and our zero-dependency `#![forbid(unsafe_code)]` pure-Rust verifier core (`support/c2sp_verifier_core.rs`) verify this end to end. The pure-Rust verifier core measures **438 non-blank lines (410 code-only lines: 61 for FIPS 180-4 SHA-256 + 349 for strict base64, RFC 6962 proofs, C2SP notes/`cosignature/v1`/freshness, and delta monotonicity)**, requiring only a ~5-line trait binding to a vetted RFC 8032 Ed25519 crate.
- **Live public C2SP witness ecosystem operational reality (`2026-12-11`):**
  - The community **Public Witness Network** (`transparency-dev/witness-network@ff8887b0`) currently lists **Production: `"Not available yet."`**, **6 active Staging witness operators** (GDB Security, Geomys, IPng Networks GmbH, Markovian Protocol, Mullvad VPN AB, TrustFabric) across two capacity-budgeted log lists (`10qps-4klogs.1` and `100qps-40klogs.1`), and **8 Testing witness operators**. Legacy `armored-witness*`, `distributor`, and `serverless-log` repos are formally sunsetting (archiving early 2027).
  - Separately, **Sigsum** operates a stable production policy (`sigsum-generic-2025-1`, Glasklar Teknik + Mullvad VPN) over the same C2SP witness wire protocol.
  - **Zero-server static-tile hosting is production-viable today:** `transparency-dev/tessera@722a65d0` (`cmd/examples/posix-oneshot`) natively integrates synchronous `POST /add-checkpoint` witnessing (`--witness_policy_file`, `--witness_fail_open=false`) over a static POSIX directory served via GitHub Pages / Git / CDN (as already deployed on `staging/log-list-100qps-40klogs.1` at `qpd 24`), requiring zero always-on log server.

## Applicability

These findings apply to offline and CI-integrated transparency verifiers, release-epoch anti-rollback anchors, and static C2SP tiled logs (`c2sp.org/tlog-tiles`, `c2sp.org/tlog-checkpoint`, `c2sp.org/tlog-cosignature`, `c2sp.org/tlog-witness`, `c2sp.org/signed-note`) targeting `M`-of-`N` public C2SP witnesses.

Relationship to sibling corpus reports:
- **Extends without duplicating** [`rekor-v2-tiles-github-immutable-releases-and-check-runs-tainting`](../rekor-v2-tiles-github-immutable-releases-and-check-runs-tainting/REPORT.md), which covers Rekor v2 `hashedrekord/0.0.2` wire emission, tile-scan costs, GitHub Immutable Releases deletion limits, and GitHub Check Runs vs. Commit Statuses tainting. This report drills into the exact cryptographic wire binding of C2SP `tlog-witness` / `cosignature/v1` + RFC 6962 release-epoch leaves, proves the Line-4 split-view and skipped-epoch un-revocation failure modes with runnable verifiers, and audits the live public witness network's operational readiness and SLAs.

Subject scope:
- Normative C2SP specifications at `C2SP/C2SP@036496465e60816d209d67dbf550e5f3d7c79d81` and IETF RFC 6962 Section 2.1.
- Live witness implementations (`transparency-dev/witness@beb422d5`, `FiloSottile/torchwood@7ab3d248`), public witness network registry (`transparency-dev/witness-network@ff8887b0`), tiled log library (`transparency-dev/tessera@722a65d0`), checkpoint parser (`transparency-dev/formats@4a88a62d`), Rekor v2 witnessing docs (`sigstore/rekor-tiles@aca2adee`), and Sigsum's `sigsum-generic-2025-1` policy, all observed on `2026-12-11`.

## Findings

### 1. Normative C2SP Wire Format: Key IDs, Signed Notes, Checkpoints, and `cosignature/v1`

Basis: normative (`C2SP/C2SP@03649646`: `signed-note.md`, `tlog-checkpoint.md`, `tlog-cosignature.md`, `tlog-witness.md`, `tlog-tiles.md`) + execution (`support/c2sp_tlog_verifier_probe.py`, `support/c2sp_verifier_core.rs`)

#### 1.1 Exact Byte Layouts and Key ID Formulas

| Construct | Exact Byte / Wire Format | Normative Source (`C2SP/C2SP@03649646`) |
|---|---|---|
| **Key ID (`uint32` big-endian)** | `SHA-256(key_name \|\| 0x0A \|\| sig_type \|\| raw_pubkey)[:4]` | `signed-note.md:106,159`; `tlog-checkpoint.md:95,125` |
| **Verifier key (`vkey`)** | `<key_name>+<hex(key_id)>+<b64(sig_type \|\| raw_pubkey)>` (no spaces or `+` in `<key_name>`, `<= 255` B) | `signed-note.md:64-65,163`; `tlog-cosignature.md:67-69` |
| **Signature type registry** | `0x01` = Ed25519 log/note sig; `0x02` = ECDSA (SPKI hash); `0x04` = Ed25519 `cosignature/v1`; `0x05` = RFC 6962 STH; `0x06` = ML-DSA-44 `subtree/v1` (1,312 B pubkey) | `signed-note.md:122-146` |
| **Signed note framing** | `<note_text ending in \n>\n` + 1+ lines `— <key_name> <b64(4B key_id \|\| sig_payload)>\n` (em dash `U+2014`, `0xE2 0x80 0x94`). Valid UTF-8; no ASCII control chars `< 0x20` except `0x0A`; strict canonical RFC 4648 Section 3.5 base64 required; duplicate `(key_name, key_id)` forbidden; verifiers MUST accept `>= 16` signatures. | `signed-note.md:29-31,52-75,79-87`; `tlog-checkpoint.md:72-74` |
| **3-line checkpoint body** | `<origin>\n<decimal tree_size, no leading zeros>\n<b64(32B RFC 6962 MTH)>\n` | `tlog-checkpoint.md:49-65` |
| **Ed25519 `cosignature/v1` (`0x04`)** | Signs `"cosignature/v1\ntime " \|\| ascii_decimal(ts) \|\| "\n" \|\| checkpoint_body` with RFC 8032 Ed25519. Wire `sig_payload` = `be_u64(ts) \|\| ed25519_sig(64B)` (`72` B after `4` B `key_id`, total `76` B before base64). | `tlog-cosignature.md:108-111,212-231` |
| **ML-DSA-44 cosignature (`0x06`)** | Signs FIPS 204 over binary `CosignedSubtree`: `"subtree/v1\n\0" \|\| len1(cosigner_name) \|\| u64(ts) \|\| len1(origin) \|\| u64(0) \|\| u64(tree_size) \|\| hash[32]`. **Ignores all Line 4+ extensions.** | `tlog-cosignature.md:170-199`; `tlog-checkpoint.md:89-92` |
| **Witness `POST /add-checkpoint`** | Body: `old <N>\n` + `0..63` base64 SHA-256 consistency hashes + `\n` + `<checkpoint>`. Responses: `200` (witness sig lines), `400` (`old > size` or malformed), `403` (missing/bad log sig), `404` (unknown origin), `409` (`old != known`, `Content-Type: text/x.tlog.size`, body `<known>\n`), `422` (bad consistency proof, non-empty proof for `old=0`, bad empty root for `size=0`, or same-size root hash mismatch). | `tlog-witness.md:89-200` |

Official test vector check (`signed-note.md:181-188`): both `support/c2sp_tlog_verifier_probe.py` and `support/c2sp_verifier_core.rs` parse `example.com/foo+530d903a+AekyeRrm56hApGFkyQR4ZCbV54Id2LKaANYcrnKv3U2k`, reproduce `key_id = 530d903a` via `SHA-256("example.com/foo\n\x01" || pubkey)[:4]`, and cryptographically verify the official signature over `"This is an example message.\n"`.

#### 1.2 Witness Timestamp Freshness Window Mechanics

- Each `cosignature/v1` signature embeds a witness-generated POSIX `uint64` timestamp (`be_u64(ts)`). Verifiers enforce:
  1. **Online / local-clock mode:** `ts <= auditor_now + max_skew_secs` (rejecting future-dated cosignatures per `tlog-cosignature.md:113`, e.g., `max_skew_secs = 300`) **and** `auditor_now - ts <= max_age_secs` (bounding freeze-attack duration to `max_age_secs`).
  2. **Airgapped / historical audit mode (RFC 3161 TSA cross-anchor):** When the auditor lacks a trusted real-time clock or audits a historical release bundle offline, bind an independent RFC 3161 TSA `TimeStampToken` over the cosigned checkpoint bytes and check that the `M`-of-`N` witness timestamps agree with the TSA's `genTime` within the configured freshness window.
  3. **Zero-entry freshness refresh:** Because `transparency-dev/witness@beb422d5` (`witness/witness.go:291-301`) intentionally does *not* short-circuit when `next.Size == prevSize && next.Hash == prevHash` (*"having the most recently witnessed timestamp available is beneficial to demonstrate freshness"*), a low-traffic release log can periodically resubmit its unchanged checkpoint (`old N`, empty proof) to refresh witness timestamps without appending dummy leaves.

---

### 2. Proof of Line-4 Split-View Forgery vs. RFC 6962 Merkle Leaf Binding

Basis: normative (`C2SP/C2SP@03649646`: `tlog-checkpoint.md:62-65,89-92`, `tlog-cosignature.md:206-210`, `tlog-witness.md:141-166`) + source (`FiloSottile/torchwood@7ab3d248`: `internal/witness/witness.go:48-65,271-354`; `transparency-dev/witness@beb422d5`: `witness/witness.go:220-334`; `transparency-dev/formats@4a88a62d`: `log/checkpoint.go:55-87`) + execution (`support/c2sp_tlog_verifier_probe.py` NC1 & NC7)

#### 2.1 Why Checkpoint Line 4+ Extensions Cannot Carry Release Metadata

Storing release-epoch metadata (`epoch`, `git_commit`, `tcb_tree_sha256`, `oci_digests`, `min_valid_epoch`, `revoked_epochs`) in checkpoint extension lines (Line 4+) fails against a compromised log signer under **both** C2SP cosignature algorithms:

1. **ML-DSA-44 (`0x06`, current C2SP `SHOULD` default):** `tlog-checkpoint.md:90-92` specifies that ML-DSA-44 cosignatures sign only lines 1–3 (`CosignedSubtree`); extension lines are **completely unsigned** by witnesses.
2. **Ed25519 `cosignature/v1` (`0x04`):** Although Ed25519 includes extension lines in the raw signature bytes, standard C2SP witnesses enforce consistency **solely over `(origin, tree_size, root_hash)`**:
   - `FiloSottile/torchwood@7ab3d248` (`internal/witness/witness.go:51-55,271-293,350-353`): SQLite schema stores only `(origin, tree_size, tree_hash)`. On `add-checkpoint`, `checkConsistency` verifies `oldSize == knownSize` and `tlog.CheckTree`, `persistTreeHead` executes `UPDATE log SET tree_size = ?, tree_hash = ? WHERE origin = ? AND tree_size = ?`, and `note.Sign(&note.Note{Text: n.Text}, ...)` cosigns whatever Line 4+ text was submitted.
   - `transparency-dev/witness@beb422d5` (`witness/witness.go:221,291-334`): `cp.Unmarshal` (`formats/log/checkpoint.go:59-87`) explicitly discards trailing Line 4+ bytes (`_`), checks `bytes.Equal(next.Hash, prevHash)` when `next.Size == prevSize`, and cosigns `nextNote`.
   - **Resulting split-view attack (demonstrated live in `support/c2sp_tlog_verifier_probe.py` NC1):** A compromised log key submits `(origin, N, root_N, "epoch=4 min_valid=2 revoked=1,2")` to witnesses `{W1, W2}` (receiving HTTP `200` + valid `cosignature/v1`), and one second later submits `(origin, N, root_N, "epoch=4 min_valid=1 revoked=none")` with `old N` and empty proof to the **exact same witnesses `{W1, W2}`**, receiving HTTP `200` + valid `cosignature/v1` on the conflicting view! Both checkpoints pass full `M`-of-`N` Ed25519 signature verification unless Line 4+ extensions are banned.

#### 2.2 Cryptographic Closure: RFC 6962 Leaf Encoding + Strict 3-Line Checkpoints

1. **Ban Line 4+ extensions:** Verifiers MUST reject any checkpoint whose note body has `len(lines) != 3` (verified in `c2sp_verifier_core.rs:288-290` and `c2sp_tlog_verifier_probe.py` NC1).
2. **Canonical RFC 6962 leaf encoding:** Encode each release-epoch record as canonical sorted-key UTF-8 JSON (or canonical CBOR) containing `schema`, `epoch`, `git_commit`, `tcb_tree_sha256`, `oci_digests`, `min_valid_epoch`, and sorted deduplicated `revoked_epochs`.
3. **Domain-separated RFC 6962 hashing:**
   - Leaf hash: `H_leaf(d) = SHA-256(0x00 || d)`
   - Interior node hash: `H_node(l, r) = SHA-256(0x01 || l || r)`
   - Empty tree root: `MTH([]) = SHA-256("") = e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
4. **Why witnesses block split-view on leaves (verified in NC7):** Altering even 1 byte of leaf `i` changes `H_leaf` and therefore changes `root_N` (modulo SHA-256 collision). Submitting an alternate `(N, root_N')` to any witness that already cosigned `(N, root_N)` triggers HTTP `422 Unprocessable Entity` (`ErrRootMismatch` / `errProof`).

---

### 3. Monotonic `min_valid_epoch` and Cumulative `revoked_epochs[]` Across Skipped Epochs

Basis: derived + execution (`support/c2sp_tlog_verifier_probe.py` NC2 & NC3; `support/c2sp_verifier_core.rs` unit test)

#### 3.1 The Skipped-Epoch Un-Revocation Attack

An RFC 6962 consistency proof `VerifyConsistency(N_old, R_old, N_new, R_new, proof)` proves **only** that leaves `[0, N_old)` inside tree `N_new` are bit-for-bit identical to tree `N_old`. It does **not** enforce application-level invariants on newly appended leaves `[N_old, N_new)`.

Suppose a verifier holds cached state at `N_old = 4` (`epoch = 4, min_valid_epoch = 2, revoked_epochs = {1, 2}`) and a compromised log key appends two leaves:
- **Leaf `4` (`epoch = 5`):** `min_valid_epoch = 2, revoked_epochs = [1, 2, 3]` (revokes epoch `3`, served to victim A).
- **Leaf `5` (`epoch = 6`):** `min_valid_epoch = 2, revoked_epochs = [1, 2]` (silently **drops** epoch `3` from `revoked_epochs`).

If victim B advances directly from `N_old = 4` to `N_new = 6` and checks only:
1. Consistency proof `(4, R_4) -> (6, R_6)` (passes!),
2. Inclusion proof for leaf `5` in `R_6` (passes!), and
3. Pairwise monotonicity between cached leaf `3` and new leaf `5` (`6 > 4`, `2 >= 2`, `{1, 2} ⊆ {1, 2}` — **passes!**),

victim B is **completely fooled** (`naive_pairwise_accepts == True` in `support/c2sp_tlog_verifier_probe.py` NC2) and silently accepts revoked epoch `3`! The identical attack applies to `min_valid_epoch` spikes in skipped intermediate leaves (NC3: leaf `4` raises `min_valid_epoch = 5`, leaf `5` drops it back to `2`).

#### 3.2 Exact Contiguous Delta-Range Enforcement Algorithm

To eliminate skipped-epoch un-revocation and `min_valid_epoch` rollback:
1. Persist `(tree_size = N_old, root_hash = R_old, max_epoch, min_valid_epoch, revoked_epochs)` (on cold start: `N_old = 0, R_old = EMPTY_TREE_HASH, max_epoch = 0, min_valid_epoch = 0, revoked_epochs = ∅`).
2. Verify the new checkpoint's log signature, strict 3-line format, `M`-of-`N` `cosignature/v1` quorum, and witness timestamp freshness window -> obtain `(N_new, R_new)`.
3. Verify RFC 6962 consistency proof `(N_old, R_old) -> (N_new, R_new)` (when `N_old == 0`, require empty proof and `R_old == EMPTY_TREE_HASH`; when `N_old == N_new`, require empty proof and `R_old == R_new`).
4. Fetch and authenticate **every contiguous leaf `k ∈ [N_old, N_new)`** (all delta leaves since the cached state, or all leaves `[0, N_new)` on cold start) with an RFC 6962 inclusion proof against `R_new` (or direct `tlog-tiles` entry bundle hash reconstruction). For a release-epoch log (~200–500 B/leaf), even `1,024` cumulative releases fit inside **4 static entry bundles (`<= 250 KiB` gzipped)**.
5. For each consecutive `k` in `[N_old, N_new)`, fail closed if ANY of the following fail:
   - `leaf[k].epoch > max_epoch` (strictly increasing epoch number)
   - `leaf[k].min_valid_epoch >= min_valid_epoch` (monotone floor)
   - `revoked_epochs ⊆ leaf[k].revoked_epochs` (cumulative revocation set; zero un-revocation)
6. Accept a target release at epoch `E` only if `E >= min_valid_epoch` **and** `E ∉ revoked_epochs` **and** its `git_commit`, `tcb_tree_sha256`, and `oci_digests` match the authenticated leaf for epoch `E`.

#### 3.3 Probe Verification Matrix & Pure-Rust Verifier LOC Measurement

Both runnable probes were executed on `2026-12-11` (Python `3.13.18` + `cryptography 49.0.0`; `rustc 1.102.0-nightly --edition=2024`):

| Probe / Test Case | Expected Behavior | Observed Result |
|---|---|---|
| Official `C2SP/C2SP@03649646` `signed-note.md` vector (`example.com/foo+530d903a+...`) | Parse vkey, match `key_id = 530d903a`, verify Ed25519 sig | **PASS** (Python & Rust) |
| Cold-start `0 -> 2` (3-of-3 quorum) + advance `2 -> 4` (2-of-3 quorum) | Consistency + inclusion + monotonic state update | **PASS** |
| **NC1:** Line-4 split-view forgery against standard C2SP witnesses | Standard witnesses return HTTP `200` on conflicting Line 4+ at same `(4, root4)`; strict verifier rejects Line 4+ | **PASS** (Python & Rust) |
| **NC2:** Skipped-epoch un-revocation (`leaf 4` revokes `3`, `leaf 5` drops `3`) | Naive pairwise check fooled (`True`); contiguous delta verifier rejects with `un-revocation ... [3]` | **PASS** (Python & Rust) |
| **NC3:** Skipped-epoch `min_valid_epoch` rollback (`2 -> 5 -> 2`) | Contiguous delta verifier rejects with `min_valid_epoch rollback` | **PASS** |
| **NC4:** Stale (`age > 3600s`) and future (`ts > now + 300s`) witness timestamps | Rejected with freshness/skew error | **PASS** |
| **NC5:** Insufficient quorum (`1 < 2`) and duplicate `(key_name, key_id)` replay | Rejected | **PASS** |
| **NC6:** Non-canonical RFC 4648 base64 trailing bits & tampered leaf bytes | Rejected | **PASS** |
| **NC7:** Alternate Merkle leaf at same `tree_size = 4` submitted to witness | Witness rejects with HTTP `422` | **PASS** |

**Measured pure-Rust verifier core footprint (`support/c2sp_verifier_core.rs`, `#![forbid(unsafe_code)]`, zero external crates):**
- **Total production lines (excluding `#[cfg(test)]`):** `467` total lines, **`438` non-blank lines**, **`410` code-only lines**:
  - `61` code-only lines: self-contained FIPS 180-4 SHA-256
  - **`349` code-only lines:** strict RFC 4648 base64, RFC 6962 inclusion & consistency proofs, C2SP `vkey` / `key_id` / signed-note / 3-line checkpoint / `cosignature/v1` + freshness window, and contiguous delta-range monotonicity/un-revocation enforcement.
- Binding a vetted RFC 8032 Ed25519 verifier crate (e.g., `ed25519-dalek` or `ed25519-compact`) via the `Ed25519Verifier` trait adds ~5 lines of glue without modifying any protocol code.

---

### 4. Live Public C2SP Witness Ecosystem Operational Reality (`2026-12-11`)

Basis: source (`transparency-dev/witness-network@ff8887b0`, `transparency-dev/witness@beb422d5`, `FiloSottile/torchwood@7ab3d248`, `transparency-dev/tessera@722a65d0`, `sigstore/rekor-tiles@aca2adee`) + documentation (Sigsum `sigsum-generic-2025-1`)

#### 4.1 Active Public Witnesses, Tiers, and Legacy Deprecations

| Network / Tier | Status (`2026-12-11`) | Active Operators & Configured Lists | SLA / Operational Reality |
|---|---|---|---|
| **`witness-network.org` Production** (`transparency-dev/witness-network@ff8887b0`) | **`Not available yet.`** (`site/content/witness-tables.md:3-5`) | None yet | Community maintainers (Al Cutter, Filippo Valsorda, Rasmus Dahlberg) explicitly defer Production until stability is proven in Staging. |
| **`witness-network.org` Staging** | **Active (`6` operators)** | **Geomys** (`witness.navigli.sunlight.geomys.org`), **Mullvad VPN AB** (`witness.stagemole.eu`), **TrustFabric** (`transparency.dev/witnesses`), **IPng Networks GmbH** (`ipng.ch/s/ct/#witness`), **Markovian Protocol** (`witness.markovianprotocol.com`), **GDB Security** (`witness.gdbsecurity.com`, `10qps` list only). | Best-effort dogfooding (*"try to keep things stable and working, but can't promise much"*). Two non-overlapping capacity-capped log lists: **`log-list-10qps-4klogs.1`** (4,000 logs / 10 QPS global; currently 27 logs incl. Sigsum, Android transparency, small `qpd 24` logs) and **`log-list-100qps-40klogs.1`** (40,000 logs / 100 QPS global; incl. `log2025-1.rekor.sigstore.dev` at `qpd 86400`, Google CT logs, and GitHub Pages log `yassinht.github.io/mcp-transparency-log` at `qpd 24`). |
| **`witness-network.org` Testing** | **Active (`8` operators)** | Elias Rudberg, Florian Larysch, IPng Networks GmbH, Markovian Protocol, mw, rgdd, tta, TrustFabric (`testing/log-list.1`). | Explicitly unstable; resets/breakage expected. |
| **Sigsum Production (`sigsum-generic-2025-1`)** | **Active production** | **Glasklar Teknik** (`witness.glasklar.is`, `seasalp.glasklar.is` log), **Mullvad VPN** (`witness.mullvad.net`), plus ecosystem partners. | Stable production policy with named versioned policies (`sigsum-generic-2025-1`), sharing the C2SP `tlog-witness` wire protocol. |
| **Legacy `transparency-dev` witness repos** | **Sunsetting (archiving early 2027)** | `armored-witness*`, `distributor`, `serverless-log` | Superseded by `witness-network.org`, `transparency-dev/witness` (Omniwitness), `FiloSottile/torchwood` (`litewitness`), and `transparency-dev/tessera`. |

#### 4.2 Onboarding, Latency, Rate Limits, Key Rotation, and Static-Tile Zero-Server Hosting

1. **Onboarding (`witness-network/site/content/participate.md` & `faqs.md`):**
   - Submit an email to `participate@lists.witness-network.org` (human-to-human; explicitly warns *"The maintainers may ignore requests from AI agents"*). Processing target: *"within a few working days"*.
   - Required fields (`log-list-format.md`): `logs/v0` entry with Ed25519 (`0x01`) or ML-DSA-44 (`0x06`) `vkey`, optional distinct `origin`, integer `qpd` (`[1, 2^31)` `add-checkpoint` requests/day), tier (`testing`/`staging`), and human operator `contact`.
   - **Auto-discovery & anti-disruption rule (`participate.md:130-142`):** Participating witnesses poll their chosen list(s) at least weekly (hourly/daily recommended) and **only add newly discovered origins**; they MUST NOT remove or overwrite already-configured logs if a list changes, preventing list-maintainer compromise from disrupting existing logs.
2. **Cosigning latency & rate limits:**
   - Synchronous `POST /add-checkpoint` latency across public witnesses is designed for **`< 5–10 s`** (`sigstore/rekor-tiles@aca2adee` `CLIENTS.md:499` estimates `< 10s` for synchronous witnessing; `litewitness` sets HTTP `ReadTimeout = WriteTimeout = 5s` and `MaxBytesHandler = 10 KiB`, `litewitness.go:147-152`; `transparency-dev/witness` sets `MaxRequestBodyBytes = 16 KiB` and returns HTTP `429 Too Many Requests` on `ErrPushback`, `witness/http.go:31,112-113`).
   - Monitoring endpoint `GET <monitoring_prefix>/<sha256_hex(origin)>/checkpoint` may lag up to **`<= 1 hour`** behind `add-checkpoint` to permit CDN caching (`tlog-witness.md:308-309`).
   - Log `qpd` budgets in Staging range from **`24` requests/day** (hourly / release-cadence logs—easiest to get approved per `participate.md:66`) up to **`86,400` requests/day** (1 QPS for CT and Rekor v2). Exceeding `qpd` risks witness-side rate limiting (`429`) or blocking.
3. **Key rotation mechanics:**
   - **Log key rotation:** Because `witness-network.org` deliberately does not support mutating or removing existing entries in `log-list*.1` (`archive/2025-09-23-initial-proposal.md:194-201`), rotating a log's signing key either (a) creates a **new temporal shard / origin** (the standard pattern used by CT logs `2026h1`/`2026h2` and Rekor v2 `log2025-1` -> `log2026-1`), or (b) requires out-of-band witness reconfiguration (`transparency-dev/witness` skips re-verifying stored checkpoints on read specifically to permit dual-key overlap, `witness/witness.go:261-263`; `litewitness` stores multiple log keys per origin in its SQLite `key` table, `internal/witness/witness.go:56-60`).
   - **Witness key rotation & PQ migration:** `litewitness` accepts multiple `-key` flags simultaneously (`litewitness.go:62-63`), allowing a witness to dual-sign checkpoints with both Ed25519 (`0x04`) and ML-DSA-44 (`0x06`) during transition. Clients pin versioned trust policies (following Sigsum's `sigsum-generic-2025-1` pattern) so historical proofs remain verifiable while new verifications require the rotated quorum.
4. **Zero-server static-tile log hosting feasibility:**
   - **Directly supported and live in Staging.** `transparency-dev/tessera@722a65d0` provides `cmd/examples/posix-oneshot/main.go`, which appends new leaves to a local POSIX directory in standard C2SP `tlog-tiles` layout (`/checkpoint`, `/tile/<L>/<N>[.p/<W>]`, `/tile/entries/<N>[.p/<W>]`), synchronously obtains witness cosignatures via `--witness_policy_file` (`--witness_fail_open=false` fail-closed default), writes the cosigned checkpoint, and exits.
   - Publishing that static directory to **GitHub Pages, a Git repository, or S3/GCS/CDN** yields a fully witnessed C2SP tiled log with **zero always-on log server**, as already demonstrated by `yassinht.github.io/mcp-transparency-log` (`qpd 24`) on `staging/log-list-100qps-40klogs.1`. Because release-epoch logs append only on releases (plus optional daily/hourly freshness re-submissions within `qpd 24`), a CI release job can serialize appends cleanly without running any stateful daemon.

## Boundaries

- **Live HTTP `POST /add-checkpoint` against public Staging witnesses (`not examined` dynamically):** Live network submissions to public witnesses (`witness.navigli.sunlight.geomys.org`, `witness.stagemole.eu`, TrustFabric) were not executed because registering a live log requires human mailing-list approval (`participate@lists.witness-network.org`). Witness protocol behavior, HTTP status codes, Line-4 handling, and rate-limit enforcement were established from normative specs (`C2SP/C2SP@03649646`), live witness source (`transparency-dev/witness@beb422d5`, `FiloSottile/torchwood@7ab3d248`), and live registry lists (`transparency-dev/witness-network@ff8887b0`).
- **ML-DSA-44 (`0x06`) cryptographic verification in runnable probes (`not examined` dynamically):** Both `support/c2sp_tlog_verifier_probe.py` and `support/c2sp_verifier_core.rs` execute Ed25519 (`0x01` / `0x04`) verification; ML-DSA-44 `CosignedSubtree` (`0x06`) exclusion of Line 4+ extensions is grounded directly in the normative C2SP specification (`tlog-checkpoint.md:89-92`, `tlog-cosignature.md:170-199`).
- **Pure-Rust Ed25519 primitive (`not included` in `support/c2sp_verifier_core.rs`):** `c2sp_verifier_core.rs` measures exact protocol/SHA-256/base64/RFC 6962/C2SP/monotonicity LOC (`438` non-blank / `410` code-only) while abstracting RFC 8032 Ed25519 signature verification behind `trait Ed25519Verifier`; full cryptographic Ed25519 verification is executed in `support/c2sp_tlog_verifier_probe.py` (`cryptography 49.0.0`).
- **Production SLA guarantee from `witness-network.org` (`known not to apply` as of `2026-12-11`):** Public `witness-network.org` witnesses are explicitly Staging/Testing only with no formal uptime SLA; deployments requiring production SLAs today must combine independent self-hosted or partner C2SP witnesses (or Sigsum's production witnesses) alongside Staging witnesses with fault-tolerant `M`-of-`N` thresholds (e.g., `2`-of-`4` or `3`-of-`5`).

## Evidence

All specifications, upstream repositories, and runnable verifier probes were inspected and executed on `2026-12-11` on Linux `7.1.6` (`x86_64`, Python `3.13.18`, `cryptography 49.0.0`, `rustc 1.102.0-nightly`):

- **Preserved runnable artifacts in `support/`:**
  - [`support/c2sp_tlog_verifier_probe.py`](support/c2sp_tlog_verifier_probe.py): End-to-end Python verifier + simulated standard C2SP witness (`StandardC2SPWitness`) executing the official C2SP `signed-note.md` vector, cold-start and incremental `2`-of-`3` `cosignature/v1` verification, RFC 6962 inclusion & consistency proofs, and all 7 negative controls (NC1–NC7: Line-4 split-view forgery, skipped-epoch un-revocation, `min_valid_epoch` rollback, stale/future witness timestamps, quorum/duplicate replay, non-canonical base64/tampered leaf, witness HTTP `422` Merkle split rejection). All checks returned `PASS`.
  - [`support/c2sp_verifier_core.rs`](support/c2sp_verifier_core.rs): Zero-dependency `#![forbid(unsafe_code)]` pure-Rust verifier core (`438` non-blank / `410` code-only production lines: `61` SHA-256 + `349` protocol/Merkle/C2SP/monotonicity). Compiled via `rustc --edition=2024 --test` and passed all 3 unit tests (`official_c2sp_vkey_and_empty_hash`, `merkle_inclusion_consistency_and_unrevocation_detection`, `line4_extension_rejected`) in `0.00 s`.
- **Pinned primary sources:**
  - `C2SP/C2SP@036496465e60816d209d67dbf550e5f3d7c79d81`: `signed-note.md`, `tlog-checkpoint.md`, `tlog-cosignature.md`, `tlog-witness.md`, `tlog-tiles.md`.
  - `transparency-dev/witness-network@ff8887b0788475758397aefea8b301badf4ee101`: `site/content/{_index,about,faqs,log-lists,participate,witness-tables}.md`, `log-list-format.md`, `lists/staging/{log-list-10qps-4klogs.1,log-list-100qps-40klogs.1}`, `lists/testing/log-list.1`, `archive/2025-09-23-initial-proposal.md`.
  - `FiloSottile/torchwood@7ab3d248729f0251e1963f5b8fe916370588b87f`: `cmd/litewitness/{litewitness.go,README.md}`, `internal/witness/witness.go`, `cmd/age-keyserver/witness_policy.txt`.
  - `transparency-dev/witness@beb422d5c80ebdba7ec03e206876e2b02ac3d320`: `witness/{witness.go,http.go}`, `config/public_witness_network.go`.
  - `transparency-dev/formats@4a88a62d5318533d9456deefd79a3b659dcd0c46`: `log/checkpoint.go`.
  - `transparency-dev/tessera@722a65d032beaa5b2e651bfaa0c5e5b8b718b9ed`: `witness.go`, `cmd/examples/posix-oneshot/{main.go,README.md}`, `README.md`.
  - `sigstore/rekor-tiles@aca2adee87034072a0cd25646fb5ef3bbd169284`: `CLIENTS.md` (lines 443–510).

## Revalidation

1. **Re-run verifier probes:**
   ```bash
   python3 support/c2sp_tlog_verifier_probe.py
   rustc --edition=2024 --test support/c2sp_verifier_core.rs -o /tmp/c2sp_verifier_core_test && /tmp/c2sp_verifier_core_test
   ```
   Confirm all positive tests and negative controls NC1–NC7 pass.
2. **Check public witness network production graduation:** Fetch `site/content/witness-tables.md` and `site/content/log-lists.md` from `transparency-dev/witness-network` `main` to check whether a Production witness tier and production log list have launched, and check `lists/staging/` or `lists/production/` for updated QPS profiles and operator about-page URLs.
3. **Check C2SP spec / witness Line-4 semantics:** Diff `C2SP/C2SP` `tlog-checkpoint.md`, `tlog-cosignature.md`, and `tlog-witness.md` against `036496465e60816d209d67dbf550e5f3d7c79d81`, and check `witness/witness.go` in `transparency-dev/witness` and `internal/witness/witness.go` in `FiloSottile/torchwood` if any future witness protocol revision rejects extension lines at `add-checkpoint`.
