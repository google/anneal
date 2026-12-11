# Cargo `1.100` vs. `1.102-nightly` Build Layout, `-Z checksum-freshness` Cache-Tampering Limits, and Linux `7.1.6` `memfd`/Keyring/`seccomp` Confinement

## Summary

Four targeted probes against `cargo 1.100.0` / `1.102.0-nightly`, `rustc 1.100.0` / `1.102.0-nightly`, and Linux `7.1.6` (`x86_64`, Landlock ABI `9`, `bubblewrap 0.12.0`) resolve layout discrepancies and define exact sandbox/cache confinement requirements:

1. **`cargo 1.100.0` and `1.102.0-nightly` both use `build-dir-new-layout` (`[execution]`):** Neither `cargo 1.100.0 (3acc79c0c)` nor `cargo 1.102.0-nightly (ae8f06eb4)` writes `.rlib`/`.rmeta` into a `target/debug/deps/` directory (`0` files under `deps/`). Both place `.rlib`, `.rmeta`, proc-macro `.so`, `.d`, `build_script_build`, `OUT_DIR`, and `run/{stdout,root-output}` under `<build_dir>/<profile>/build/<pkg>/<hash>/{out,run}/`; their sole layout difference is that `cargo 1.100.0` uplifts `debug/lib<dep>.rlib` to top-level `debug/` alongside `debug/lib<pm>.so`, whereas `1.102.0-nightly` uplifts only binaries and proc-macro `.so` files. Setting `CARGO_BUILD_BUILD_DIR` moves all intermediate `build/`, `.fingerprint`, and `incremental/` artifacts out of `--target-dir`.
2. **`-Z checksum-freshness` silently degrades to `mtime` without `--config 'build.fingerprint="content"'` and still trusts tampered cached `.rlib`+`.rmeta` artifacts even when enabled (`[execution]`):**
   - Running `cargo +nightly-2026-11-25 -Z checksum-freshness build` alone—or even with `RUSTFLAGS="-Z checksum-hash-algorithm=blake3 -Z binary-dep-depinfo=yes"`—still records `"fingerprint": "mtime"` in `lib-<crate>.json` without warning (`same-mtime` `.rs` edits trigger `0` rebuilds; `mtime`-bump without edits triggers full rebuild).
   - Adding `--config 'build.fingerprint="content"'` activates content fingerprinting (`"fingerprint": "content"`), causing Cargo to catch `same-mtime` `.rs` source edits (`recompiled: ["dep", "app"]`) and skip no-op `mtime` bumps (`recompiled: []`).
   - However, mutating cached `libdep-*.rlib` + `libdep-*.rmeta` in `target/` (`111 -> 999`) with preserved `mtime` triggers **`0` rebuilds** under `-Z checksum-freshness --config 'build.fingerprint="content"'`, and even adding `-Z binary-dep-depinfo` **only recompiles downstream `app` (`recompiled: ["app"]`), linking the trojan `.rlib` (`TROJAN=999`, `rc=0`)** because Cargo hashes dependency *inputs*, not own-crate *outputs* (whereas swapping `.rlib` alone without `.rmeta` fails `E0464: multiple candidates`).
3. **Landlock ABI v9 with zero `LANDLOCK_ACCESS_FS_EXECUTE` still permits static-ELF `memfd_create` + `execveat(AT_EMPTY_PATH)` unless paired with `seccomp-bpf` (`[execution]`):** Under a Linux `7.1.6` Landlock v9 ruleset allowing only `READ_FILE | READ_DIR` on `/` (`0` `FS_EXECUTE` anywhere), `execve("/usr/bin/true")` fails with `EACCES` (`errno=13`) and dynamically linked ELFs in `memfd` fail indirectly (`EACCES` loading `/lib64/ld-linux-x86-64.so.2`), yet a minimal static `x86_64` ELF (zero `PT_INTERP`) loaded into `memfd_create` executes cleanly via `execveat(fd, "", ..., AT_EMPTY_PATH)` (`exit=42`). Adding `seccomp-bpf` rules blocking `memfd_create` (`319`) and `execveat` (`322`) with `EPERM` closes this path (`memfd_create_err=1`).
4. **Linux `KEY_SPEC_USER_KEYRING` persists across independent host subprocesses (`errno=0`), whereas non-setuid `bwrap` creates an isolated userns keyring even without `--unshare-user`; blocking `kill`/`tkill`/`tgkill`/`pidfd_send_signal` preserves Rust `panic=unwind` and fails closed on `panic=abort` (`[execution]`):** Sequential non-`bwrap` processes under the same UID read host `add_key` entries via `KEY_SPEC_USER_KEYRING` (`-4`), whereas `bwrap --unshare-{pid,net,ipc}` (which implicitly unshares userns when unprivileged) returns `ENOKEY` (`errno=126`) for host keys while still allowing same-sandbox children to share keys via `@u`. Under `seccomp-bpf` returning `EPERM` for `kill` (`62`), `tkill` (`200`), `tgkill` (`234`), and `pidfd_send_signal` (`424`), `rustc 1.100.0` `panic=unwind` preserves `catch_unwind` (`rc=0`), spawned-thread panic (`rc=0`), and uncaught panic (`rc=101`), while `panic=abort` and `std::process::abort()` safely degrade from `SIGABRT` (`-6`) to `SIGSEGV` (`-11`).

## Applicability

- **Cargo layout & `-Z checksum-freshness`:** Observed on `cargo 1.100.0 (3acc79c0c)` and `cargo 1.102.0-nightly (ae8f06eb4)` on Linux `x86_64` with workspace path dependencies (`lib` + `proc-macro` + `bin` with `build.rs` scripts). `-Z checksum-freshness` and `-Z binary-dep-depinfo` are nightly-only unstable Cargo flags (`cargo 1.102.0-nightly` emits `"ignoring build.fingerprint = \"content\" without -Zchecksum-freshness"` in binary strings when `-Z` is omitted).
- **Linux `7.1.6` confinement & Rust panics:** Observed on Linux `7.1.6` (`x86_64`, Landlock ABI `9`), `bubblewrap 0.12.0` (unprivileged userns enabled, `kernel.unprivileged_userns_clone=1`), and `rustc 1.100.0` (`edition="2024"`, dynamically linked against `glibc`). Note that `seccomp` numbers tested (`memfd_create=319`, `execveat=322`, `kill=62`, `tkill=200`, `tgkill=234`, `pidfd_send_signal=424`) are `x86_64` syscall numbers (`AUDIT_ARCH_X86_64 = 0xc000003e`).

## Findings

### 1. Cargo `1.100.0` vs. `1.102.0-nightly` Build-Directory Layout Reconciliation

Basis: `execution` (`support/probe_cargo_layout_and_checksum.py` — `probe_layout`).

Building a 3-crate workspace (`dep` with `build.rs`, proc-macro `pm`, binary `app` with `build.rs`) cleanly with `cargo build --locked --offline --target-dir <tgt>` yields:

| Build Configuration | `debug/deps/` Created? | `.rlib` / `.rmeta` Location | Proc-Macro `.so` Location | Top-Level `debug/` Uplifts |
| :--- | :--- | :--- | :--- | :--- |
| **`cargo 1.100.0`** (default) | **No** (`0` files) | `debug/build/<pkg>/<hash>/out/lib<pkg>-<hash>.{rlib,rmeta}` | `debug/build/pm/<hash>/out/libpm-<hash>.so` | `debug/app`, **`debug/libdep.rlib`**, `debug/libpm.so` |
| **`cargo 1.102.0-nightly`** (default) | **No** (`0` files) | `debug/build/<pkg>/<hash>/out/lib<pkg>-<hash>.{rlib,rmeta}` | `debug/build/pm/<hash>/out/libpm-<hash>.so` | `debug/app`, `debug/libpm.so` (`libdep.rlib` not uplifted) |
| **`cargo 1.102.0-nightly`** + `CARGO_BUILD_BUILD_DIR=<bdir>` | **No** (`0` files) | `<bdir>/debug/build/<pkg>/<hash>/out/...` | `<bdir>/debug/build/pm/<hash>/out/...` (copy/uplift in `<tgt>`) | `<tgt>/debug/app`, `<tgt>/debug/libpm.so` only (`18` build/fingerprint/inc files isolated in `<bdir>`) |

Both `1.100.0` and `1.102.0-nightly` already share `build-dir-new-layout` (`debug/build/<pkg>/<hash>/{out,run}/`) rather than legacy `target/debug/deps/`. In shared `--target-dir` builds (`<tgt>/debug/build/`), `app/build.rs` observes sibling `["app", "pm", "dep"]` directly three directory levels above its own `OUT_DIR` (`CARGO_TARGET_DIR` is `None` inside `build.rs` when passed only via `--target-dir`). Separating `CARGO_BUILD_BUILD_DIR` cleanly isolates compiler/build-script intermediates from final uplifted artifacts, though all crates within a single `cargo` invocation still share one `<bdir>/debug/build/` parent directory.

### 2. Cargo `-Z checksum-freshness` Failure Modes Under Cache Tampering

Basis: `execution` (`support/probe_cargo_layout_and_checksum.py` — `probe_checksum_freshness`).

Testing a 2-crate workspace (`dep::val() -> 111`, binary `app`) built cleanly with `cargo +nightly-2026-11-25` across five configurations against: (a) `same-mtime` edit of `dep/src/lib.rs` (`111 -> 777` + `os.utime`), (b) no-op `os.utime +5s` bump on `dep/src/lib.rs` (`111` unchanged), (c) swapping `libdep-*.rlib` alone (preserving `mtime`), and (d) swapping both `libdep-*.rlib` and `libdep-*.rmeta` (`111 -> 999`, preserving `mtime`) followed by clean untouched rebuild or touching `app/src/main.rs`:

| Configuration | `lib-dep.json` `fingerprint` Field | Same-mtime `.rs` Tamper Recompiled | `mtime` Bump (No Edit) Recompiled | `.rlib+.rmeta` Swap (Untouched Rebuild) | `.rlib+.rmeta` Swap + `app` Touch Output |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`-Z checksum-freshness` alone** | **`"mtime"`** (silent fallback!) | `[]` (**MISSED**) | `["dep", "app"]` | `[]` (**MISSED**) | Rebuilt `dep` only if triggered; otherwise stale |
| `-Z checksum-freshness` + `RUSTFLAGS="-Z checksum-hash-algorithm=blake3 -Z binary-dep-depinfo=yes"` | **`"mtime"`** (silent fallback!) | `[]` (**MISSED**, even with `blake3=...` in `dep-lib-dep`) | `["dep", "app"]` | `[]` (**MISSED**) | Same as above |
| **`-Z checksum-freshness --config 'build.fingerprint="content"'`** | **`"content"`** | **`["dep", "app"]`** (CAUGHT) | **`[]`** (skipped) | **`[]`** (**MISSED**) | `recompiled: ["app"]` -> **`TROJAN=999` (`rc=0`)** |
| **`-Z checksum-freshness -Z binary-dep-depinfo --config 'build.fingerprint="content"'`** | **`"content"`** | **`["dep", "app"]`** (CAUGHT) | **`[]`** (skipped) | **`["app"]`** (`dep` NOT rebuilt!) -> **`TROJAN=999` (`rc=0`)** | `recompiled: ["app"]` -> **`TROJAN=999` (`rc=0`)** |

**Key security properties:**
1. Swapping `.rlib` **without** `.rmeta` (`dep/src/lib.rs` untouched, `app` recompiled) fails in `rustc` with **`E0464: multiple candidates for rlib dependency dep found`** because `rustc` checks SVH consistency between `.rmeta` and `.rlib`. Swapping **both** `.rlib` and `.rmeta` passes `rustc` SVH checks with `rc=0` and executes `TROJAN=999` under all Cargo freshness modes, including full content fingerprinting + `binary-dep-depinfo`.
2. Reproducible or trusted Cargo builds **cannot rely on shared mutable `target/` caching** even with nightly `-Z checksum-freshness` enabled; cached output artifacts in `target/` remain an integrity blind spot if untrusted code shares write access to `build/<dep>/<hash>/out/`.

### 3. Linux `7.1.6` Landlock `v9` vs. `memfd_create`/`execveat`, Keyrings, and Rust Panics Under Signal `seccomp`

Basis: `execution` (`support/probe_linux_confinement_and_panic.py`).

#### Landlock ABI v9 vs. `memfd_create` + `execveat(AT_EMPTY_PATH)`

Executing inside `bwrap --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp --unshare-all` after applying a Landlock ABI `9` ruleset (`handled_access_fs = FS_EXECUTE | FS_READ_FILE | FS_READ_DIR`) granting **`FS_READ_FILE | FS_READ_DIR` ONLY** on `/` (zero `LANDLOCK_ACCESS_FS_EXECUTE` anywhere):

| Binary / Operation Under Zero-`EXECUTE` Landlock v9 | Path / Mechanism | Observed Result (`no seccomp`) | Observed Result (`+ seccomp` blocking `memfd_create=319`, `execveat=322` -> `EPERM`) |
| :--- | :--- | :--- | :--- |
| `execve("/usr/bin/true")` | Path-based ELF | **`exit=113`** (`EACCES`, `errno=13`) | **`exit=113`** (`EACCES`) |
| `memfd_create` + dynamic Rust ELF + `execveat(..., AT_EMPTY_PATH)` | In-memory ELF w/ `PT_INTERP` (`/lib64/ld-linux-x86-64.so.2`) | `exit=113` (`EACCES` blocked loading `ld.so`, not `memfd`) | `memfd_create_err=1` (`EPERM`) |
| **`memfd_create` + minimal static `x86_64` ELF + `execveat(..., AT_EMPTY_PATH)`** | Zero-`PT_INTERP` ELF (`mov eax,60; mov edi,42; syscall`) | **`exit=42` (`BYPASSED Landlock!`)** | **`memfd_create_err=1` (`EPERM`, BLOCKED)** |

Whenever a sandbox needs to allow `FS_EXECUTE` only on system libraries or deny all execution via Landlock, `seccomp-bpf` must also block `memfd_create` (`319`) and `execveat` (`322`) (and disallow writable+executable mappings/proc-self-fd execution) to prevent anonymous binary execution.

#### Kernel Keyring (`add_key` / `keyctl`) Isolation Across Host and `bwrap`

| Writer Context -> Reader Context (`KEY_SPEC_USER_KEYRING = -4`) | `keyctl search` Result | Explanation |
| :--- | :--- | :--- |
| Host process -> **separate sequential host child** | **`SEARCH_KEY id=... errno=0`** | User keyring `_uid.<uid>` persists across disjoint host processes under the same UID + userns |
| Within same `bwrap --unshare-{pid,net,ipc}` (`sh -c "w; r"`) | **`errno=0`** (found) | Sequential processes inside one sandbox share `_uid.<uid>` unless `add_key`/`keyctl`/`request_key` are blocked |
| Within same `bwrap --unshare-all` (`sh -c "w; r"`) | **`errno=0`** (found) | Same inside full unprivileged userns |
| Host write -> **`bwrap --unshare-{pid,net,ipc}`** read | **`errno=126` (`ENOKEY`)** | Unprivileged `bwrap` creates a new userns implicitly even without `--unshare-user` |
| Host write -> **`bwrap --unshare-all`** read | **`errno=126` (`ENOKEY`)** | Isolated userns keyring |

#### Rust `rustc 1.100.0` `panic=unwind` and `panic=abort` Under Signal-Blocking `seccomp`

Blocking `kill` (`62`), `tkill` (`200`), `tgkill` (`234`), and `pidfd_send_signal` (`424`) with `EPERM` via `seccomp-bpf`:

| Binary & Scenario (`rustc 1.100.0 --edition 2024 -O`) | Baseline Exit (`rc`) & Stdout | With `seccomp` Blocking `62,200,234,424 -> EPERM` |
| :--- | :--- | :--- |
| `panic=unwind`: `std::panic::catch_unwind(|| panic!(...))` | `rc=0`, `CAUGHT_ERR=true` | **`rc=0`, `CAUGHT_ERR=true`** (`0` impact) |
| `panic=unwind`: `std::thread::spawn(|| panic!(...)).join()` | `rc=0`, `THREAD_ERR=true` | **`rc=0`, `THREAD_ERR=true`** (`0` impact) |
| `panic=unwind`: uncaught main-thread `panic!(...)` | `rc=101` | **`rc=101`** (`0` impact) |
| `panic=unwind`: `std::process::abort()` | `rc=-6` (`SIGABRT`) | **`rc=-11` (`SIGSEGV`)** (fail-closed) |
| `-C panic=abort`: uncaught `panic!(...)` | `rc=-6` (`SIGABRT`) | **`rc=-11` (`SIGSEGV`)** (fail-closed) |
| `-C panic=abort`: `std::process::abort()` | `rc=-6` (`SIGABRT`) | **`rc=-11` (`SIGSEGV`)** (fail-closed) |

All Rust `panic=unwind` paths operate without emitting signal syscalls, and `panic=abort` / `abort()` deterministically terminate via `SIGSEGV` when `tgkill` is blocked (`EPERM`), preventing any fail-open return.

## Boundaries

- **Other architectures and OSes (`not examined`):** Syscall numbers and static-ELF machine code in `probe_linux_confinement_and_panic.py` target Linux `x86_64` (`AUDIT_ARCH_X86_64`); behavior on `aarch64` Linux, macOS (`sandbox-exec`), or Windows was not tested.
- **Global `OUT_DIR` write capability vs. cross-process containment:** Cargo's `build/<pkg>/<hash>/run/stdout` and `OUT_DIR` sharing inside a single-process build graph (`SIBLING_DIRS=["app","pm","dep"]`) shows sibling `out/` paths reside in the same parent tree; testing OS permission separation between independent `build.rs` executions requires wrapping Cargo's build-script runner externally and was not further prototyped here.
- **Unstable Cargo flags on newer nightlies (`unknown`):** Behavior of `-Z checksum-freshness` with `--config 'build.fingerprint="content"'` and `-Z binary-dep-depinfo` reflects `cargo 1.102.0-nightly (ae8f06eb4 2026-11-21)` (`rustc 1.102.0-nightly 739adecd4`); future upstream Cargo changes could alter default config interactions or extend output tracking.

## Evidence

- Preserved standalone reproducible scripts (`2026-12-11`):
  - [`support/probe_cargo_layout_and_checksum.py`](support/probe_cargo_layout_and_checksum.py) — probes `cargo 1.100.0` vs. `1.102.0-nightly` `build-dir-new-layout`, `CARGO_BUILD_BUILD_DIR` separation, `build.rs` sibling visibility, `-Z checksum-freshness` silent `"mtime"` fallback, `"fingerprint": "content"` `.rs` tampering/touch behavior, and `.rlib`/`.rmeta` cache poisoning (`E0464` vs. `TROJAN=999`).
  - [`support/probe_linux_confinement_and_panic.py`](support/probe_linux_confinement_and_panic.py) — compiles and executes Linux `x86_64` Landlock ABI `v9` + static/dynamic `memfd_create`/`execveat` probes, `add_key`/`keyctl` keyring persistence checks across host and `bwrap`, and `rustc 1.100.0` `panic=unwind`/`panic=abort` tests under signal-blocking `seccomp-bpf`.
- Observed local toolchains and platform (`2026-12-11`):
  - `cargo 1.100.0 (3acc79c0c 2026-11-05)` / `rustc 1.100.0 (0ef1bc386 2026-11-09)`
  - `cargo 1.102.0-nightly (ae8f06eb4 2026-11-21)` / `rustc 1.102.0-nightly (739adecd4 2026-11-24)`
  - Linux `7.1.6` (`x86_64`, Landlock ABI `9`, unprivileged `userns` enabled), `bubblewrap 0.12.0` (`sha256: f61203cd78ded7831b60554e19cdb123383559ace8b0f8a86058f801936406dd`)

## Revalidation

Run both self-contained probes inside any Linux `x86_64` host with Rust `1.100.0`, `nightly-2026-11-25` (or newer nightly with `-Z checksum-freshness`), and `bwrap`:

```bash
python3 -B reports/cargo-checksum-freshness-build-layout-and-linux-memfd-keyctl-panic-confinement/support/probe_cargo_layout_and_checksum.py \
  --json-out /tmp/reval_cargo_checksum.json

python3 -B reports/cargo-checksum-freshness-build-layout-and-linux-memfd-keyctl-panic-confinement/support/probe_linux_confinement_and_panic.py \
  --json-out /tmp/reval_linux_confinement.json
```

Pass `--stable-toolchain` / `--nightly-toolchain` if testing alternative installed `rustup` toolchain names.
