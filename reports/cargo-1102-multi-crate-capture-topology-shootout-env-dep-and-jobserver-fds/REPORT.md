# Cargo 1.102 Multi-Crate Capture Topology Shootout, Stock `rustc --emit=dep-info` `# env-dep:` Split-Brain Channels, and `-j8` Jobserver FD Interaction with `close_range`

## Summary

1. **Multi-crate torture-workspace shootout across three capture topologies (`google/zerocopy` + `zerocopy-derive` + `links = "foo"` + C `.a` + C++ kindless `stdc++` + `metabuild` + `[profile.release] lto = true` + diamond dependency + `-j8`):**
   - **Topology A (Two-phase per-unit Linux Landlock ABI 9 + clean direct `rustc` replay):** **Passes `7/7` workspace units (`rc=0`)** (`8.86 s` Phase 1 Cargo capture, `2.82 s` Phase 2 direct `rustc` replay under real per-unit kernel Landlock with RO workspace/sysroot/Phase-1-target and RW only per-unit output + temp + `/dev/null`). Runtime stdout and `TypeId::of::<native_foo::FooMarker>()` (`0xda9724232912497fe6fe0582f2eca140`) match Cargo ground truth bit-for-bit.
   - **Topology B (Single-session neutral-CWD + `env_clear()` linker wrapper + side-channel `<OUT_DIR>/../run/stdout` `cargo::rustc-env` recovery):** **Passes `19/19` wrapped units in one session (`rc=0`, `9.04 s`)** with bit-identical stdout and `TypeId` (`0xda9724232912497fe6fe0582f2eca140`). Side-channel recovery accurately restored benign `MB_ENV`, `FOO_SAFE_ENV`, and `APP_DEP_FOO_TOKEN` while actively rejecting `COMPILER_PATH` emitted by `native_foo/build.rs`, and the `clearenv()` linker wrapper recorded `0/7` linker invocations seeing `COMPILER_PATH`.
   - **Topology C (Outer-gate direct `build.rs` + `cargo --unit-graph` direct `rustc` replay):** **Empirically disproved as a Cargo-free replay format.** On the `23`-unit `--unit-graph`, direct replay fails `8/23` units (`15/23` ok): `--unit-graph` omits `-C metadata` (required for `TypeId` / `StableCrateId` fidelity: omitting `-C metadata` changes `TypeId::of::<FooMarker>()` from `0x5366f0ab...` to `0x7acbe2b3...`), omits `-C extra-filename`, omits `--extern` artifact paths (`dependencies[]` carries only `{index, extern_crate_name, public, noprelude, nounused}`), omits `links` `DEP_*` metadata and `[target.<triple>.<links>]` override payloads (replacing `native_foo`'s `custom-build` compile unit with an orphan `run-custom-build` node having `deps: []`), and serializes `metabuild-mb_consumer` with `src_path: null` (making `metabuild` impossible to compile from `--unit-graph` alone).
2. **Stock `rustc 1.102 --emit=dep-info` `# env-dep:` eliminates the need to patch `rustc` for built-in env/file channels, while exposing exact split-brain blind spots:**
   - Without any compiler patches, stock `rustc 1.102.0-nightly --emit=dep-info` logs `option_env!("HOME")` **both when unset (`# env-dep:HOME`) and when set (`# env-dep:HOME=/tmp/probe_fake_home`)**, `env!("MY_REQ_VAR")` (`# env-dep:MY_REQ_VAR=req_value_42`), all four built-in file inclusion constructs (`include!`, `include_bytes!`, `include_str!`, `#[path = "..."]`), and nightly `proc_macro::tracked::env_var` (both set and unset) plus `proc_macro::tracked::path`.
   - Conversely, stock `--emit=dep-info` is **100% blind** to untracked `std::env::var` and `std::fs::read` calls executed directly inside a procedural macro or `build.rs` (zero entries in the `.d` file). Detecting or preventing split-brain divergence on those channels requires sandboxed/scrubbed execution plus either single-build artifact fidelity or post-expansion MIR attestation.
3. **Cargo `-j8` jobserver pipe FDs, `close_range(3, ~0, CLOSE_RANGE_CLOEXEC)`, and cross-unit token-drain DoS:**
   - On Linux (`cargo 1.102.0-nightly -j8`), Cargo creates an **anonymous pipe** jobserver (not a named FIFO) and propagates `CARGO_MAKEFLAGS="-j --jobserver-fds=3,5 --jobserver-auth=3,5"` plus open pipe FDs `3` and `5` into `RUSTC_WRAPPER` (compilation units only, not `-vV`/`___` probes), `build.rs`, and in-process procedural macros (where `rustc` duplicates the pipe across FDs `3,4,5,6` alongside incremental cache lock FDs `7,8`).
   - Calling `close_range(3, ~0U, CLOSE_RANGE_CLOEXEC)` in a `RUSTC_WRAPPER` or `build.rs` trampoline while leaving `CARGO_MAKEFLAGS` intact does **not** hang or fail (`rc=0`, even under `-D warnings`), but causes every `rustc` unit to emit `warning: failed to connect to jobserver ... Bad file descriptor (os error 9)` and causes GNU `make` to print `make: warning: jobserver unavailable: using -j1` and serialize to `-j1`. Scrubbing `CARGO_MAKEFLAGS` and `MAKEFLAGS` alongside `close_range` eliminates all warnings cleanly (`rc=0`, `0` warnings, `0.25 s`).
   - **Adversarial token-drain DoS confirmed:** An untrusted `build.rs` inheriting `--jobserver-auth=3,5` drained `6/7` tokens from FD `3` and held them for `2.0 s`, forcing independent sibling crates (`wave4 -> wave3 -> wave0 -> wave6 -> wave2`) to execute strictly sequentially `1`-at-a-time (`7–8 ms` gaps, zero overlap) until the exact millisecond the tokens were returned, at which point all `3` remaining siblings woke up simultaneously within `8 ms`.

## Applicability

- **Directly examined subjects (`2026-12-11`, Linux `x86_64`, `x86_64-unknown-linux-gnu`, kernel `7.1.6`, Landlock ABI 9, `gcc`/`g++ 15.2.0`, GNU `make`):**
  - `rust-lang/cargo@c07ac2c4d12237effc4b94f4543769b421790045` (`cargo 1.102.0-nightly`, `2026-11-06`).
  - `rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1` (`rustc 1.102.0-nightly`, `2026-11-11`).
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`zerocopy 0.8.66` + `zerocopy-derive 0.8.66`, offline vendored dependencies).
- **Platform and version scope:**
  - Topology A uses real Linux kernel Landlock (`SYS_landlock_create_ruleset`, `SYS_landlock_add_rule`, `SYS_landlock_restrict_self`); non-Linux platforms require platform-equivalent sandboxes.
  - Jobserver FD findings reflect Linux POSIX anonymous-pipe jobserver behavior (`--jobserver-auth=R,W`) and Linux `close_range(3, ~0U, CLOSE_RANGE_CLOEXEC)` (syscall `436` on `x86_64`, kernel `>=5.11`). Under GNU Make `4.4+` external FIFO jobservers (`--jobserver-auth=fifo:<path>`), `close_range` alone cannot prevent a child from opening the FIFO path unless `CARGO_MAKEFLAGS` is scrubbed and filesystem confinement blocks the FIFO path.
  - Under Cargo `1.102.0-nightly`'s default new `build-dir` layout, build-script stdout lives at `<OUT_DIR>/../run/stdout` and crate `.d` files live at `<target>/<profile>/build/<pkg>/<hash>/out/<crate>-<hash>.d` (rather than `<target>/<profile>/deps/`).

## Findings

### 1. Multi-Crate Torture-Workspace Shootout Across Three Capture Topologies

Basis: execution (`support/probe_topology_shootout.py`, `cargo 1.102.0-nightly`, `rustc 1.102.0-nightly`, `google/zerocopy@d633d6be`, Linux Landlock ABI 9).

All three topologies were run offline (`--offline`, vendored `zerocopy/vendor`) in `--release -j8` (`[profile.release] lto = true`) against a single multi-crate workspace containing:
- `google/zerocopy` (`0.8.66`) with `features = ["derive"]` (`zerocopy-derive`, `proc-macro2`, `quote`, `syn`, `unicode-ident`);
- `native_foo` (`links = "foo"`): compiles a C static archive (`libfooc.a` via `gcc`+`ar`), a C++ static archive (`libfoocpp.a` via `g++`+`ar`), emits kindless `cargo::rustc-link-lib=stdc++`, `cargo::metadata=TOKEN=from_foo_build_rs`, `cargo::rustc-cfg=foo_native_ok`, benign `cargo::rustc-env=FOO_SAFE_ENV=safe_ok`, and hostile `cargo::rustc-env=COMPILER_PATH=/nonexistent/from_build_rs`;
- `mb_driver` + `mb_consumer` (`cargo-features = ["metabuild"]`, `metabuild = ["mb_driver"]`);
- diamond dependency `diamond_core` (`feat_a`, `feat_b`) <- `branch_a` + `branch_b` <- `app` (verifying `TypeId` diamond unification and feature mask `3`);
- `app` binary (`build.rs` reading `DEP_FOO_TOKEN`, deriving `zerocopy::{FromBytes, IntoBytes, KnownLayout, Immutable}`, invoking C/C++ functions, and printing `TypeId::of::<native_foo::FooMarker>()`).

| Metric / Outcome | Topology A: Two-Phase Per-Unit Landlock + Direct `rustc` Replay | Topology B: Single-Session Neutral-CWD + `clearenv()` Linker + Side-Channel `rustc-env` | Topology C: Outer-Gate Direct `build.rs` + `--unit-graph` Direct `rustc` Replay |
| :--- | :--- | :--- | :--- |
| Build / Replay Result | **PASS: Phase 1 `rc=0` (`19` captured); Phase 2 `7/7` workspace units `rc=0`** | **PASS: Single session `rc=0` (`19/19` units wrapped, `7/7` links sterile)** | **FAIL: `15/23` ok, `8/23` failed** |
| Wall-Clock Time (`--release -j8`, `lto = true`) | `8.863 s` (Phase 1) + `2.816 s` (Phase 2) = `11.679 s` | `9.039 s` (single pass) | Partial fail (`src_path: null` + missing crate metadata) |
| Runtime Output Fidelity | Exact match (`zc_sum=3\|native=40\|diamond_eq=true\|mask=3\|dep_tok=from_foo_build_rs\|mb=metabuild_ok`) | Exact match (`zc_sum=3\|native=40\|diamond_eq=true\|mask=3\|dep_tok=from_foo_build_rs\|mb=metabuild_ok`) | Binary never produced (`app` failed) |
| `TypeId::of::<FooMarker>()` Fidelity | **`TypeId(0xda9724232912497fe6fe0582f2eca140)`** (matches Phase 1) | **`TypeId(0xda9724232912497fe6fe0582f2eca140)`** (bit-identical to Topology A) | **Structurally impossible without `-C metadata`** |
| Hostile `COMPILER_PATH` Containment | Stripped from Phase 2 sterile env | Actively rejected by side-channel wrapper (`rejected: ["COMPILER_PATH"]`); `0/7` linker calls saw `COMPILER_PATH` | N/A |
| `metabuild` Handling | Handled transparently by Cargo in Phase 1; `mb_consumer` replayed cleanly in Phase 2 | Handled transparently (`MB_ENV` recovered from `run/stdout`) | **Hard failure (`metabuild-mb_consumer` has `src_path: null` in `--unit-graph`)** |
| C `.a` + C++ kindless `stdc++` + `lto = true` | Passed cleanly under Landlock (`-C linker-plugin-lto` + `-l stdc++`) | Passed cleanly through `clearenv()` linker wrapper | Failed before linking `app` |

#### Exact `--unit-graph` Schema Gaps Disproving Cargo-Free Direct Replay (Topology C)

Inspecting the emitted `23`-unit JSON from `cargo build --release -p app -Z unstable-options --unit-graph` proves five structural omissions:

1. **No `-C metadata` or `-C extra-filename` (`ug_has_metadata_hash: false`):** Each unit carries only keys `["dependencies", "features", "mode", "pkg_id", "platform", "profile", "target"]`. Empirically compiling a minimal `foo` + `main` pair with `rustc 1.102.0-nightly` proves that `-C metadata` directly determines `std::any::TypeId`:
   - No `-C metadata`: `TypeId(0x7acbe2b3ad2cd18e754e1530184de405)`
   - `-C metadata=aaaa1111`: `TypeId(0x5366f0ab8cb0f0565d238104718e298b)`
   - `-C metadata=bbbb2222`: `TypeId(0xb75418cbab583c0455f012441cf82aa3)`
   Without Cargo's unit metadata hash, direct `--unit-graph` replay cannot reproduce Cargo's `TypeId` hashes or `StableCrateId` symbol disambiguation.
2. **No `--extern` artifact paths (`ug_has_extern_artifact_paths: false`):** Each dependency edge contains only `["extern_crate_name", "index", "noprelude", "nounused", "public"]`, forcing any direct executor to synthesize its own artifact directory layout and duplicate `.rlib`/`.rmeta` wiring.
3. **No `links` `DEP_<LINKS>_<KEY>` metadata or `[target.<triple>.<links>]` override payload (`ug_has_links_dep_overrides: false`):** When configured with `--config target.x86_64-unknown-linux-gnu.foo.TOKEN="from_links_override"`, `--unit-graph` deletes `native_foo`'s `custom-build` compile unit while leaving `index 11` (`mode: "run-custom-build"`, `deps: []`) with zero override key/value payload.
4. **`metabuild` has `src_path: null`:** Unit `index 7` (`name: "metabuild-mb_consumer"`, `kind: ["custom-build"]`, `edition: "2018"`) serializes `"src_path": null`, because Cargo generates `.metabuild/metabuild-mb_consumer-<hash>.rs` only during actual compilation. Meanwhile `cargo metadata --format-version=1` omits the `metabuild` target from `packages[].targets` entirely.
5. **No `rustflags` or `[env]`:** Config-level `rustflags`, `[env]`, and target overrides are absent from `--unit-graph`.

### 2. Stock `rustc 1.102 --emit=dep-info` `# env-dep:` vs. Split-Brain `build.rs` / Proc-Macro Channels

Basis: execution (`support/probe_depinfo_env_and_jobserver_fds.py`, `rustc 1.102.0-nightly` `3ef0c22cd`, `cargo 1.102.0-nightly` `c07ac2c4d`).

| Compile-Time Input Channel | Logged in Stock `rustc --emit=dep-info` `.d` File? | Exact Observed `.d` Entry | Split-Brain Risk Without Patching `rustc` |
| :--- | :--- | :--- | :--- |
| `option_env!("HOME")` when **unset** | **Yes** | `# env-dep:HOME` | **Detected by stock `.d`** — no `rustc` patch required |
| `option_env!("HOME")` when **set** | **Yes** | `# env-dep:HOME=/tmp/probe_fake_home` | **Detected by stock `.d`** — value recorded verbatim |
| `env!("MY_REQ_VAR")` | **Yes** | `# env-dep:MY_REQ_VAR=req_value_42` | **Detected by stock `.d`** |
| `include!("inc_code.rs")` | **Yes** | Listed in Make prerequisite list (`.../inc_code.rs`) | **Detected by stock `.d`** |
| `include_bytes!("inc_bytes.bin")` | **Yes** | Listed in Make prerequisite list (`.../inc_bytes.bin`) | **Detected by stock `.d`** |
| `include_str!("inc_str.txt")` | **Yes** | Listed in Make prerequisite list (`.../inc_str.txt`) | **Detected by stock `.d`** |
| `#[path = "attr_path_mod.rs"] mod attr_mod;` | **Yes** | Listed in Make prerequisite list (`.../attr_path_mod.rs`) | **Detected by stock `.d`** |
| `proc_macro::tracked::env_var("TRACKED_PM_SET")` | **Yes** | `# env-dep:TRACKED_PM_SET=tracked_val_99` | **Detected by stock `.d`** |
| `proc_macro::tracked::env_var("TRACKED_PM_UNSET")` | **Yes** | `# env-dep:TRACKED_PM_UNSET` | **Detected by stock `.d`** |
| `proc_macro::tracked::path("tracked_input.txt")` | **Yes** | Listed in Make prerequisite list (`.../tracked_input.txt`) | **Detected by stock `.d`** |
| **Untracked** `std::env::var("UNTRACKED_PM_VAR")` in proc-macro | **No (`false`)** | Zero trace in `.d` | **Blind spot** — requires env scrubbing + single-build fidelity or MIR attestation |
| **Untracked** `std::fs::read_to_string(secret)` in proc-macro | **No (`false`)** | Zero trace in `.d` | **Blind spot** — requires Landlock/sandbox + single-build fidelity or MIR attestation |
| **Untracked** `std::env::var("UNTRACKED_BS_VAR")` / `std::fs::read` in `build.rs` (no `rerun-if-*`) | **No (`false`)** | Zero trace in `.d` | **Blind spot** — `build.rs` effects only appear indirectly via emitted `cargo::rustc-cfg`/`rustc-env` |

**Design takeaway:** Parsing stock `rustc --emit=dep-info` `# env-dep:` lines (and file prerequisites) after compilation completely covers all `rustc`-mediated environment and file reads—including unset `option_env!()` probes—without patching or maintaining a custom `rustc` fork. Untracked OS calls inside `proc-macro` and `build.rs` remain invisible to `.d` files and must be addressed by confinement (env scrubbing + Landlock) and either single-build artifact emission or post-expansion MIR equivalence checking.

### 3. Cargo `-j8` Jobserver FDs, `close_range(3, ~0, CLOSE_RANGE_CLOEXEC)`, and Token-Drain DoS

Basis: execution (`support/probe_depinfo_env_and_jobserver_fds.py`, `cargo 1.102.0-nightly` `c07ac2c4d`, `rustc 1.102.0-nightly` `3ef0c22cd`, Linux `7.1.6`).

#### `/proc/self/fd` and `CARGO_MAKEFLAGS` Inspection Under `cargo build -j8`

| Process Role | `CARGO_MAKEFLAGS` | `MAKEFLAGS` | Non-Stdio Open FDs Observed (`/proc/self/fd`) |
| :--- | :--- | :--- | :--- |
| `RUSTC_WRAPPER` (`-vV` / `___` probes) | `<UNSET>` | `<UNSET>` | None (`0->/dev/null`, `1,2->pipe`) |
| `RUSTC_WRAPPER` (compile units) | `-j --jobserver-fds=3,5 --jobserver-auth=3,5` | `<UNSET>` | `3->pipe:[<inode>]`, `5->pipe:[<inode>]` (read + write ends of Cargo's anonymous jobserver pipe) |
| `build.rs` | `-j --jobserver-fds=3,5 --jobserver-auth=3,5` | `<UNSET>` | `3->pipe:[<inode>]`, `5->pipe:[<inode>]` (both ends directly readable/writable by untrusted `build.rs`) |
| In-process `proc-macro` (inside `rustc`) | `-j --jobserver-fds=3,5 --jobserver-auth=3,5` | `<UNSET>` | `3,4,5,6->pipe:[<inode>]` (`rustc` duped the jobserver pipe), plus `7->.../incremental/.../*.lock`, `8->.../dep-graph.part.bin` |

#### Effect of `close_range(3, ~0U, CLOSE_RANGE_CLOEXEC)` With vs. Without Scrubbing `CARGO_MAKEFLAGS` / `MAKEFLAGS`

| Child Tool & Scenario | `rc` | Wall Time (6-crate `-j8`, `cgu=8`) | Observed Diagnostic / Scheduling Behavior |
| :--- | ---: | ---: | :--- |
| Cargo `-j8` baseline (untouched FDs + `CARGO_MAKEFLAGS`) | `0` | `0.25 s` (Cargo reported) | `0` warnings; normal jobserver-coordinated CGU parallelism |
| Cargo `-j8` + `RUSTC_WRAPPER` calling `close_range(3, ~0U, CLOSE_RANGE_CLOEXEC)`, **keeping** `CARGO_MAKEFLAGS` | `0` | `0.26 s` | **Does not hang or fail**, but **every `rustc` unit emits `warning: failed to connect to jobserver from environment variable CARGO_MAKEFLAGS="...": cannot open file descriptor 3 ... Bad file descriptor (os error 9)`**; falls back to uncoordinated CGU parallelism |
| Direct `rustc -D warnings -C codegen-units=4` + `close_range`, **keeping** `CARGO_MAKEFLAGS` | `0` | N/A | Still emits the `warning:` diagnostic, but exits `0` (diagnostic is a session warning, not a lint upgraded by `-D warnings`) |
| Cargo `-j8` + `RUSTC_WRAPPER` calling `close_range(3, ~0U, CLOSE_RANGE_CLOEXEC)` **AND scrubbing `CARGO_MAKEFLAGS` + `MAKEFLAGS`** | `0` | `0.25 s` | **`0` warnings**, clean execution (note: without jobserver tokens, each `rustc` runs up to its own `codegen-units` threads independently, so outer parallelism should be bounded via `-j` / cgroup CPU limits) |
| GNU `make` + `close_range`, **keeping** `MAKEFLAGS` | `0` | N/A | Emits `make: warning: jobserver unavailable: using -j1. Add '+' to parent make rule.` and **serializes sub-make to `-j1`** |
| GNU `make` + `close_range` **AND scrubbing `MAKEFLAGS` + `CARGO_MAKEFLAGS`** | `0` | N/A | **`0` warnings**, clean execution |

#### Adversarial Jobserver Token-Drain DoS (`cargo build -j8`)

In a workspace where `attacker/build.rs` shares Cargo's `-j8` jobserver pipe (`--jobserver-auth=3,5`) with `8` independent sibling crates (`wave0..wave7`, each sleeping `150 ms` in `build.rs` after a shared `gate` build-dep):
- `attacker/build.rs` set `O_NONBLOCK` on FD `3`, continuously drained **`6` of the `7` pipe tokens**, and held them for `2009 ms` (`1797028944997`–`1797028947006`).
- With `6/7` tokens drained (plus `attacker` holding `1` slot), Cargo was reduced to **1 effective worker slot**: five sibling build scripts (`wave4 -> wave3 -> wave0 -> wave6 -> wave2`) executed strictly sequentially (`150 ms` each, `7–8 ms` inter-task gaps, zero concurrency).
- Immediately upon `attacker` writing the `6` bytes back to FD `5` (`1797028947006`), all `3` remaining siblings (`wave7`, `wave5`, `wave1`) woke up and launched simultaneously within `8 ms` (`1797028947014`–`1797028947015`).
- **Implication:** Any sandbox wrapping `build.rs` (or untrusted `RUSTC_WRAPPER` children) MUST run `close_range(3, ~0U, CLOSE_RANGE_CLOEXEC)` **paired with** unsetting `CARGO_MAKEFLAGS` and `MAKEFLAGS`—closing FDs prevents token-drain DoS (and FD leaks into untrusted code), while scrubbing the env vars prevents `rustc` `EBADF` warning spam and GNU `make` `-j1` serialization warnings.

## Boundaries

- **Not examined:**
  - Named-FIFO external jobserver (`--jobserver-auth=fifo:<path>`, used when Cargo is invoked inside GNU Make `4.4+` with `--jobserver-style=fifo`): in that mode `close_range` alone does not block access to the FIFO path unless `CARGO_MAKEFLAGS` is scrubbed and Landlock/mount-namespace confinement blocks the FIFO directory.
  - Windows jobserver named semaphores (`--jobserver-auth=semaphore:...`) and macOS `close_range` equivalents.
  - Multi-target cross-compilation (e.g., `riscv64gc-unknown-none-elf`) or `-Z build-std` inside the 3-topology shootout (though `google/zerocopy` host `x86_64-unknown-linux-gnu` `--release` with `lto = true` was exercised end-to-end).
  - Non-default `build.warnings = "deny"` interaction with `rustc`'s jobserver `EBADF` warning (only `rustc -D warnings` was executed).
- **Known not to apply:**
  - Topology C's failure is not merely a bug in one minimal script: `--unit-graph` structurally omits `-C metadata`, `--extern` artifact paths, `links` override payloads, and `metabuild` synthetic source paths (`src_path: null`), so no pure `--unit-graph` executor can achieve `TypeId`-faithful or `metabuild`-complete replay without reimplementing Cargo's internal unit-hash, config, and metabuild synthesis logic.
  - Stock `rustc --emit=dep-info` `# env-dep:` cannot detect untracked `std::env::var` or `std::fs::read` inside proc-macros or `build.rs`.

## Evidence

- Preserved standalone probe scripts in `support/` (`2026-12-11`, Linux `x86_64`, kernel `7.1.6`, Landlock ABI 9, `gcc`/`g++ 15.2.0`, `cargo 1.102.0-nightly` `c07ac2c4d`, `rustc 1.102.0-nightly` `3ef0c22cd`, `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`):
  - [`support/probe_topology_shootout.py`](support/probe_topology_shootout.py): builds the offline multi-crate torture workspace (`zerocopy` + `zerocopy-derive` + `links = "foo"` + C `.a` + C++ `.a` + kindless `stdc++` + `metabuild` + `lto = true` + diamond + `-j8`), compiles real C Landlock ABI 9 and `clearenv()` linker helpers, runs Topologies A, B, and C, verifies `TypeId` sensitivity to `-C metadata`, and asserts exact bit-identical stdout/`TypeId` between A and B plus all `--unit-graph` schema omissions in C.
  - [`support/probe_depinfo_env_and_jobserver_fds.py`](support/probe_depinfo_env_and_jobserver_fds.py): reproduces stock `rustc --emit=dep-info` `# env-dep:` on unset/set `option_env!("HOME")`, `env!()`, `include*!`, `#[path]`, `proc_macro::tracked::{env_var,path}` vs. untracked proc-macro/`build.rs` reads; inspects `/proc/self/fd` and `CARGO_MAKEFLAGS` across `RUSTC_WRAPPER`, `build.rs`, and proc-macro under `cargo -j8`; runs the `close_range(3, ~0U, CLOSE_RANGE_CLOEXEC)` matrix on Cargo/`rustc`/GNU `make` with and without scrubbing `CARGO_MAKEFLAGS`; and reproduces the `6/7`-token jobserver drain serialization DoS.

## Revalidation

Run both self-contained probes on any Linux `x86_64` host (kernel `>=5.13` with Landlock enabled, `gcc`, `g++`, `ar`, `make`, nightly `cargo`/`rustc`, and a local offline `google/zerocopy` checkout with vendored dependencies for the shootout):

```bash
python3 -B reports/cargo-1102-multi-crate-capture-topology-shootout-env-dep-and-jobserver-fds/support/probe_topology_shootout.py \
  --zerocopy-dir /path/to/zerocopy

python3 -B reports/cargo-1102-multi-crate-capture-topology-shootout-env-dep-and-jobserver-fds/support/probe_depinfo_env_and_jobserver_fds.py
```

Both scripts run inside temporary directories, emit full JSON receipts, and exit `0` only if all assertions hold (Topology A `7/7` Landlock replay and Topology B single-session neutral-CWD match bit-for-bit including `TypeId`; Topology C fails on `metabuild` `src_path: null` and missing `--unit-graph` fields; stock `--emit=dep-info` logs unset/set `# env-dep:` and tracked proc-macro accesses while missing untracked reads; `close_range` without scrubbing triggers `EBADF` jobserver warnings and scrubbing silences them; token draining serializes sibling jobs).
