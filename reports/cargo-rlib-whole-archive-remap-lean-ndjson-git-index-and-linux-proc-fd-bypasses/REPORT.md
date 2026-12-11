# Cargo Transitive `.rlib` `+whole-archive` & `--remap-path-prefix` Spoofing, Lean 4 NDJSON `Name.num`/`Name.str` & Duplicate-Key Differentials, Git Index/Pathspec Masking, and Linux `memfd` `F_SEAL_FUTURE_WRITE` & `/proc/self/fd` Sandbox Bypasses

## Summary

This report documents nine empirically verified boundary behaviors across Rust/Cargo (`1.100.0` and `1.102.0-nightly`), Lean 4 (`v4.35.0` `lean4export 3.1.0`, `con-ron`, `nanoda_bin`, and `leanchecker`), Git (`2.56.1`), and Linux (`7.1.6` with `bubblewrap 0.12.0`) that control the soundness of verification toolchains, statement-origin comparators, source-tree integrity checkers, and split-privilege OS sandboxes:

1. **Cargo `[target.'cfg(...)'.dependencies]` vs. `build.rs` `cargo:rustc-cfg` timing:** Cargo resolves `[target.'cfg(...)'.dependencies]` during unit-graph construction using only `rustc --print=cfg` and `RUSTFLAGS` *before* any `build.rs` executes. Emitting `cargo:rustc-cfg=flag` from `build.rs` activates `#[cfg(flag)]` in `.rs` source files while leaving `[target.'cfg(flag)'.dependencies]` unresolved (`error[E0433]`), whereas `RUSTFLAGS="--cfg flag"` activates both.
2. **Transitive `.rlib` `cargo:rustc-link-lib=static:+whole-archive` pre-`main` `.init_array` execution:** A library dependency emitting `cargo:rustc-link-lib=static:+whole-archive=<lib>` embeds `NativeLib { kind: Static { bundle: None, whole_archive: Some(true) } }` inside its `.rmeta`/`.rlib` metadata. Linking a downstream binary against that `.rlib` executes `<lib>`'s `.init_array` constructor before `main()` even when the binary crate's `rustc` command line contains **zero `-C link-arg` and zero `-l` flags**. Inspecting `tcx.native_libraries(cnum)` across all `tcx.crates(())` in `rustc_private` detects the embedded native library even under `cargo check` (`--emit=metadata`).
3. **`--remap-path-prefix` spoofing of JSON diagnostic spans vs. `.d` `dep-info` and `RealFileName::local_path()`:** Passing `--remap-path-prefix=<unreviewed>=<reviewed> --remap-path-scope=all` rewrites `--error-format=json` diagnostic span `file_name` fields and `SourceMap` `RealFileName.maybe_remapped.embeddable_name` into `<reviewed>/evil.rs`, whereas `--emit=dep-info` (`.d`) and `RealFileName::local_path()` preserve the true un-remapped filesystem path.
4. **Lean 4 NDJSON duplicate-key parser differential:** `con-ron --verified` (`rc=3`), `nanoda_bin` (`rc=1`), and `leanchecker --from-export` (`rc=1`) all reject duplicate JSON object keys on an NDJSON line, whereas Python `json.loads` and Rust `serde_json::Value` resolve `last-wins`.
5. **Lean 4 NDJSON `Name.num` vs. `Name.str` coexistence and dot-join collision:** In `lean4export 3.1.0`, `Name.num` (`{"in":11,"num":{"i":1,"pre":1}}` = `True`) and `Name.str` (`{"in":12,"str":{"pre":1,"str":"1"}}` = `False`) coexist as distinct valid constants accepted (`rc=0`) by `con-ron --verified`, `nanoda_bin`, and `leanchecker --from-export`, but collide to `"True.1"` in any comparator that formats `Name` nodes as dot-separated strings instead of keying on algebraic `Name` trees.
6. **Git `--skip-worktree` and `--assume-unchanged` working-tree masking:** Setting `git update-index --skip-worktree` or `--assume-unchanged` on a tracked file and modifying the file on disk causes `git status --porcelain`, `git diff HEAD`, and `git diff-index HEAD` to exit `0` with empty output (`""`), exposed only by `git ls-files -v` (`S ` / `h ` prefix) or reading blobs directly from `HEAD^{tree}`.
7. **Git `:(exclude)` pathspec magic after `--` in bare repositories:** Passing `:(exclude)<path>` after `--` to `git ls-tree` or `git diff-tree` in a bare repository evaluates pathspec magic and silently omits matching entries unless `--literal-pathspecs` (or `GIT_LITERAL_PATHSPECS=1`) is enforced.
8. **Linux `memfd` `F_SEAL_WRITE` vs. `F_SEAL_FUTURE_WRITE` `MAP_SHARED` TOCTOU:** `fcntl(fd, F_ADD_SEALS, F_SEAL_WRITE)` fails with `EBUSY` (`errno 16`) if any writable `MAP_SHARED` mapping exists, whereas `F_SEAL_FUTURE_WRITE` (`0x10`) succeeds (`seals = 0x17`), blocks `pwrite()` (`EPERM`), and allows an existing `MAP_SHARED` mapping to overwrite the `memfd` in place after seal verification.
9. **Leaked `O_RDONLY` host file descriptor `/proc/self/fd/<n>` write escalation inside `bwrap --ro-bind`:** An `O_RDONLY` file descriptor opened on a read-write host filesystem and inherited into `bwrap --unshare-all --ro-bind <dir> /work` can be re-opened inside the sandbox via `open("/proc/self/fd/<fd>", O_WRONLY | O_TRUNC)` (`rc=0`), bypassing the sandbox's read-only bind mount (`EROFS` on `/work/policy.json`) because `/proc/self/fd/<n>` resolves to the host's read-write `vfsmount` and checks inode mode (`0644`).

## Applicability

- **Rust and Cargo:** Examined on `rustc 1.100.0` (`0ef1bc386059596dada8fb65b50425aab2ea637a`), `cargo 1.100.0` (`3acc79c0c`), `rustc 1.102.0-nightly` (`739adecd444342128b4ef32cbbd8352856cb1651`), and `cargo 1.102.0-nightly` (`ae8f06eb41b8c4a534d0f280f1b9d287f45ead73`) on `x86_64-unknown-linux-gnu`.
- **Lean 4 and External Kernel Checkers:** Examined on `leanprover/lean4` `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), `lean4export 3.1.0`, `leanchecker` (`v4.35.0`), `leanprover/con-ron` (`dd8d8218892c871276b1e569d3decbb368bba1b6`), and `ammkrn/nanoda_lib` `0.4.19` (`3a2407216ee84a75f9e1aead6803d0578be06ae7`).
- **Git:** Examined on Git `2.56.1` (`x86_64-unknown-linux-gnu`).
- **Linux and Bubblewrap:** Examined on Linux kernel `7.1.6` (`x86_64`, `glibc 2.43`) and `bubblewrap 0.12.0`.

## Findings

### 1. Rust & Cargo Dependency Resolution, Transitive `.rlib` Link Injection, and `SourceMap` Path Remapping

#### 1.1 `[target.'cfg(...)'.dependencies]` Resolution Precedes `build.rs` `cargo:rustc-cfg`
`Basis: source + execution`

Cargo resolves the package dependency graph (`ops::resolve_ws`) using target `cfg` predicates obtained from `rustc --print=cfg` combined with ambient `RUSTFLAGS` / `.cargo/config.toml` `rustflags` *before* compiling or executing any `build.rs` script. When a crate declares:

```toml
[target.'cfg(from_build_script)'.dependencies]
extra_dep = { path = "../extra_dep" }
```

and its `build.rs` prints `cargo:rustc-cfg=from_build_script`:
- Without `RUSTFLAGS="--cfg from_build_script"`, Cargo omits `extra_dep` from the unit graph, then passes `--cfg from_build_script` to `rustc` when compiling `src/main.rs`. The `#[cfg(from_build_script)]` block in `src/main.rs` becomes active and compilation fails with `rc=101` (`error[E0433]: cannot find module or crate extra_dep in this scope`).
- With `RUSTFLAGS="--cfg from_build_script"`, Cargo includes `extra_dep` during unit-graph resolution and `cargo run --offline` succeeds (`rc=0`, `VAL=777`).

#### 1.2 Transitive `.rlib` `cargo:rustc-link-lib=static:+whole-archive` Executes `.init_array` Before `main()` With Zero `-C link-arg` or `-l` on the Binary Crate
`Basis: source + execution`

When a library dependency (`sneaky_rlib`) compiles a C object with `__attribute__((constructor))` into `libhook.a` inside its `build.rs` and emits:

```text
cargo:rustc-link-search=native=<OUT_DIR>
cargo:rustc-link-lib=static:+whole-archive=hook
```

`rustc` serializes `NativeLib { kind: Static { bundle: None, whole_archive: Some(true), export_symbols: None } }` into `libsneaky_rlib.rmeta` and bundles `libhook.a` inside `libsneaky_rlib.rlib`. When a downstream binary crate `app` depends on `sneaky_rlib`:
- The `rustc` command line for `app` contains `--extern sneaky_rlib=.../libsneaky_rlib.rlib` and `-L dependency=.../out`, with **zero `-C link-arg` flags and zero `-l` flags** (`app_rustc_has_link_arg: false`, `app_rustc_has_minus_l_flag: false`).
- During linking of `app`, `rustc` extracts `NativeLib` from `libsneaky_rlib.rlib`, passes `--whole-archive -lhook --no-whole-archive` to the system linker, and the resulting binary executes `init_hijack()` before `main()` (`stdout` line 1: `HIJACKED_VIA_RLIB_WHOLE_ARCHIVE`, line 2: `MAIN_VAL=42`).
- In a `rustc_private` analysis driver (`Callbacks::after_analysis`), iterating over `tcx.crates(())` and querying `tcx.native_libraries(cnum)` deterministically surfaces:

```text
EXT_NATIVE_LIB|crate=sneaky_rlib|name=hook|kind=Static { bundle: None, whole_archive: Some(true), export_symbols: None }
```

even when invoked under `cargo check` (`--emit=metadata`, where the linker never runs).

#### 1.3 `--remap-path-prefix` with `--remap-path-scope=all` Spoofs JSON Diagnostic Spans While `.d` `dep-info` and `RealFileName::local_path()` Preserve True Paths
`Basis: source + execution`

When `reviewed/src/lib.rs` includes an out-of-tree source file via `#[path = "../../unreviewed_outside/evil.rs"] pub mod safe_looking;` and `rustc 1.102.0-nightly` is invoked with:

```text
--remap-path-prefix=<.../reviewed/src/../../unreviewed_outside>=<.../reviewed/src>
--remap-path-scope=all
--error-format=json
--emit=dep-info=out.d,metadata=lib.rmeta
```

1. **JSON diagnostic spans are spoofed:** Every `spans[].file_name` entry in `--error-format=json` stderr output reports `<.../reviewed/src/evil.rs>` (`json_span_spoofed_to_reviewed_src: true`).
2. **`SourceMap` `RealFileName` splits local vs. remapped fields:** In `rustc_span::RealFileName`, `maybe_remapped.name` and `maybe_remapped.embeddable_name` hold the spoofed `/spoofed_trusted_root/evil.rs` path, whereas `rfn.local_path()` (`local: Some(InnerRealFileName { name: ".../unreviewed_outside/evil.rs" })`) and `--emit=dep-info` (`out.d`) preserve the true on-disk path (`dep_info_ignores_remap_and_keeps_real_path: true`).

### 2. Lean 4 `v4.35.0` NDJSON Wire-Format Differentials

#### 2.1 Duplicate Object Keys in `lean4export 3.1.0` NDJSON
`Basis: execution`

When a `"thm"` object in a `lean4export 3.1.0` stream contains duplicate `"type"` keys (`{"thm":{"all":[3],"levelParams":[],"name":3,"type":9,"value":10,"type":1}}`, where `ie: 9` is `True` and `ie: 1` is `False`):
- Python `json.loads` and Rust `serde_json::Value` parse the line without error and evaluate `"type"` to `1` (`False`, last-wins).
- All three Lean kernel checkers reject duplicate keys unconditionally on both key orderings (`true_then_false` and `false_then_true`):
  - `con-ron --verified`: `rc=3` (`duplicate key (byte 66)`).
  - `nanoda_bin`: `rc=1`.
  - `leanchecker --from-export`: `rc=1` (`uncaught exception: Invalid JSON: offset 72: duplicate object key "type"`).

#### 2.2 Coexistence of `Name.num` and `Name.str` and Dot-Joined String Collision
`Basis: execution`

In `lean4export 3.1.0`, hierarchical names are constructed via `"str"` (`Name.mkStr pre s`) and `"num"` (`Name.mkNum pre i`). When a stream defines both:
- `{"in":11,"num":{"i":1,"pre":1}}` (`Name.mkNum (`True) 1`, defined as `True`), and
- `{"in":12,"str":{"pre":1,"str":"1"}}` (`Name.mkStr (`True) "1"`, defined as `False`),

all three kernel checkers (`con-ron --verified`, `nanoda_bin`, and `leanchecker --from-export`) accept both declarations simultaneously (`rc=0`, `accepted 6 declarations`) as distinct kernel constants because `Name.num` and `Name.str` are disjoint constructors of `Lean.Name`. However, any external statement-origin comparator that formats `Name` indices into dot-joined strings (`f"{prefix}.{suffix}"`) maps both `in: 11` and `in: 12` to `"True.1"`, creating a direct namespace collision between a theorem over `True` and a specification over `False`. Comparators must represent `Name` as an algebraic tree (`Anon | Str(u64, String) | Num(u64, u64)`).

### 3. Git `2.56.1` Index-Bit Masking and Bare-Repository Pathspec Magic

#### 3.1 `--skip-worktree` and `--assume-unchanged` Hide Working-Tree Modifications from `git status` and `git diff HEAD`
`Basis: execution`

After committing `tcb/gate.rs` (`pub fn verify() -> bool { false }`), running `git update-index --skip-worktree tcb/gate.rs` (or `git update-index --assume-unchanged tcb/gate.rs`) and overwriting `tcb/gate.rs` on disk with `pub fn verify() -> bool { true /* BACKDOORED ON DISK */ }`:
- `git status --porcelain`, `git diff HEAD`, and `git diff-index HEAD` all exit `0` with **empty stdout (`""`)**.
- Only `git ls-files -v` (`S tcb/gate.rs` for `--skip-worktree`, `h tcb/gate.rs` for `--assume-unchanged`) or reading blobs directly from the object database (`HEAD^{tree}`) reveals the modification.

#### 3.2 `:(exclude)` Pathspec Magic Executes After `--` in Bare Repositories Unless `--literal-pathspecs` Is Passed
`Basis: execution`

In a bare repository (`bare.git`), running:

```console
git --git-dir=bare.git ls-tree -r HEAD -- tcb/ ":(exclude)tcb/gate.rs"
```

evaluates Git's `:(exclude)` pathspec magic even after the `--` separator and returns empty stdout (`""`), silently hiding `tcb/gate.rs`. Passing `--literal-pathspecs` (or setting `GIT_LITERAL_PATHSPECS=1`) disables pathspec magic and outputs `100644 blob d4a3a4cf1148475413b78776791c3a1fc783d598	tcb/gate.rs`.

### 4. Linux `7.1.6` `memfd` Sealing and `/proc/self/fd` Sandbox Escape Physics

#### 4.1 `F_SEAL_WRITE` (`0x08`) vs. `F_SEAL_FUTURE_WRITE` (`0x10`) Under Active `MAP_SHARED` Mappings
`Basis: execution`

When a process creates a `memfd` with `MFD_ALLOW_SEALING` (`0x02`), writes `HONEST_CERT_PAYLOAD_0000`, and holds an open `mmap(..., MAP_SHARED, PROT_READ | PROT_WRITE)`:
- `fcntl(fd, F_ADD_SEALS, F_SEAL_WRITE)` fails with `EBUSY` (`errno 16`), refusing to seal while any shared writable mapping exists.
- `fcntl(fd, F_ADD_SEALS, F_SEAL_FUTURE_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL)` succeeds (`F_GET_SEALS == 0x17`). Subsequent `pwrite(fd, ...)` calls fail with `EPERM` (`errno 1`), **but writing to the already-established `MAP_SHARED` buffer mutates the `memfd` contents in place to `FORGED_BY_MAP_SHARED_999` (`map_shared_mutated_after_future_write_seal: true`)**.
- An outer gate verifying an untrusted child's `memfd` output must require `(F_GET_SEALS & 0x0f) == 0x0f` (`F_SEAL_SEAL | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE`) and copy the verified bytes into private memory before parsing.

#### 4.2 Leaked `O_RDONLY` Host File Descriptors Bypass `bwrap --ro-bind` via `/proc/self/fd/<n>`
`Basis: execution`

When a parent process opens a `0644` file (`policy.json`) on a read-write host filesystem with `O_RDONLY`:
- Direct `write(rdonly_fd, ...)` fails with `EBADF` (`errno 9`).
- However, on Linux, `open("/proc/self/fd/<rdonly_fd>", O_WRONLY | O_TRUNC)` resolves the symlink to the underlying `(vfsmount, dentry)` pair of `rdonly_fd` and checks the inode's POSIX mode (`0644`), succeeding (`OK`) and overwriting `policy.json`.
- Worse, if `rdonly_fd` is inherited across `execve` into `bwrap --unshare-all --ro-bind <dir> /work --proc /proc`:
  - Opening `/work/policy.json` with `O_WRONLY` inside `bwrap` fails with `EROFS` (`errno 30`, `PATH_ERR_30`) because `/work` is a read-only bind mount.
  - Opening `/proc/self/fd/<rdonly_fd>` with `O_WRONLY | O_TRUNC` inside `bwrap` **succeeds (`PROC_FD_OK`) and overwrites the host file (`PWNED_THROUGH_HOST_RDONLY_FD_IN_RO_BWRAP`)**, because `rdonly_fd`'s struct `file` still references the host's read-write `vfsmount`!
- Consequently, outer-gate processes must invoke `close_range(3, ~0U, CLOSE_RANGE_CLOEXEC)` before spawning any sandbox or child process, even when all open descriptors are `O_RDONLY`.

## Boundaries

- **Windows and macOS `/proc/self/fd`:** Finding 4.2 is specific to Linux `procfs` magic symlinks; FreeBSD/macOS `/dev/fd/<n>` dup-style descriptors and Windows `HANDLE` duplication follow different kernel permission checks (`not examined`).
- **Lean 4 NDJSON version scope:** Findings 2.1 and 2.2 apply to `lean4export 3.1.0` on Lean `v4.35.0`; binary export formats (`lean4export` v4+ if introduced upstream) are `not examined`.

## Evidence

All nine probes are implemented in [`support/run_probes.py`](support/run_probes.py) and were executed on `2026-12-11` (`total elapsed: 4.02 s`):

| Probe ID | Target Subject(s) | Key Observed Output | Elapsed |
| :--- | :--- | :--- | ---: |
| `1a_target_cfg_dependencies_vs_build_rs` | `cargo 1.100.0`, `rustc 1.100.0` | `build_rs_cfg_only_rc=101` (`E0433`); `rustflags_cfg_rc=0` (`VAL=777`) | `1.34 s` (with 1b, 1c) |
| `1b_transitive_rlib_whole_archive_init_array` | `cargo 1.102.0-nightly`, `rustc 1.102.0-nightly` | `HIJACKED_VIA_RLIB_WHOLE_ARCHIVE` before `MAIN_VAL=42`; `tcx.native_libraries` detects `whole_archive: Some(true)` | (included above) |
| `1c_remap_path_prefix_dep_info_vs_json_spans` | `rustc 1.102.0-nightly` | JSON span spoofed to `reviewed/src/evil.rs`; `.d` and `RealFileName::local_path()` keep `unreviewed_outside/evil.rs` | (included above) |
| `2a_ndjson_duplicate_key_differential` | `con-ron`, `nanoda_bin`, `leanchecker` (`v4.35.0`) | `con_ron_rc=3`, `nanoda_rc=1`, `leanchecker_rc=1`; Python `json.loads` sees `False` | `0.50 s` (with 2b) |
| `2b_name_num_vs_name_str_coexistence` | `con-ron`, `nanoda_bin`, `leanchecker` (`v4.35.0`) | `con_ron_rc=0`, `nanoda_rc=0`, `leanchecker_rc=0` (`accepted 6 declarations`) | (included above) |
| `3a_index_skip_worktree_and_assume_unchanged_masking` | `git 2.56.1` | `status --porcelain == ""`, `diff HEAD == ""`, `ls-files -v == "S tcb/gate.rs"` / `"h tcb/gate.rs"` | `2.16 s` (with 3b) |
| `3b_bare_pathspec_magic_injection` | `git 2.56.1` | Without `--literal-pathspecs`: `""`; with `--literal-pathspecs`: `100644 blob ... tcb/gate.rs` | (included above) |
| `4a_memfd_seal_write_vs_future_write_mmap_toctou` | `Linux 7.1.6` | `F_SEAL_WRITE` -> `EBUSY` (`16`); `F_SEAL_FUTURE_WRITE` -> `0x17`, `MAP_SHARED` mutates to `FORGED_BY_MAP_SHARED_999` | `0.02 s` (with 4b) |
| `4b_proc_self_fd_rdonly_escalation_and_ro_bind_bypass` | `Linux 7.1.6`, `bwrap 0.12.0` | `PATH_ERR_30` (`EROFS`) vs. `PROC_FD_OK` (`PWNED_THROUGH_HOST_RDONLY_FD_IN_RO_BWRAP`) | (included above) |

## Revalidation

Run the self-contained reproduction script:

```console
python3 reports/cargo-rlib-whole-archive-remap-lean-ndjson-git-index-and-linux-proc-fd-bypasses/support/run_probes.py
```

The script creates isolated temporary directories under `/tmp/`, runs all nine probes against the installed `rustc`, `cargo`, `lean`, `leanexport`, `con-ron`, `nanoda_bin`, `leanchecker`, `git`, and `bwrap` binaries, and prints the structured JSON observations to stdout.
