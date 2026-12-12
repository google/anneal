# Linux `bwrap --unshare-all` Session Keyring Inheritance, `request_key` Traversal, and Closure

## Summary

Checking only `KEYCTL_SEARCH` on `KEY_SPEC_USER_KEYRING` (`-4`) creates the false impression that `bwrap --unshare-all` isolates kernel keyrings across sandboxes. Live execution on Linux `7.1.6` (`x86_64`) with `bubblewrap 0.12.0` (`sha256: f61203cd78ded7831b60554e19cdb123383559ace8b0f8a86058f801936406dd`) shows that while an unprivileged user namespace allocates a fresh `KEY_SPEC_USER_KEYRING` (`-4`) where `KEYCTL_SEARCH(-4)` returns `ENOKEY` (`126`), `bwrap --unshare-all` inherits the outer process's **`KEY_SPEC_SESSION_KEYRING` (`-3`) identically** (`139717294` in both outer parent and sandboxed children).

Because `-3` is shared across `CLONE_NEWUSER` without `bwrap` joining a fresh session keyring, sandboxed processes gain three cross-boundary capabilities unless explicitly closed:
1. Read parent secrets in `-3` via both `KEYCTL_SEARCH(-3)` and `request_key()`.
2. Read parent secrets in `-4` via `request_key()` (which resolves `PARENT_USER_SECRET` from parent user keyring `821879646` inside a `bwrap` child whose own `-4` is `616001577`).
3. Write keys into `-3` readable both by the outer parent and by subsequent disjoint `bwrap --unshare-all` invocations.

Both `keyctl(KEYCTL_JOIN_SESSION_KEYRING, NULL)` (`ENOKEY = 126` on prior session and cross-sandbox keys) and a `seccomp-bpf` filter returning `EPERM` (`1`) on `add_key`, `request_key`, and `keyctl` close these channels cleanly.

## Applicability

- Examined on Linux `7.1.6` (`x86_64`) with unprivileged user namespaces enabled and `bubblewrap 0.12.0`.
- Applies to `bwrap --unshare-all --die-with-parent` invocations launched from a parent holding an active session keyring (`KEY_SPEC_SESSION_KEYRING = -3`), or sequential sandboxes sharing a common session keyring ancestor.
- Multi-architecture syscall numbers in [`support/probe_bwrap_session_keyring_and_seccomp.py`](support/probe_bwrap_session_keyring_and_seccomp.py) are encoded for both `x86_64` and `aarch64`, though execution was observed only on `x86_64`.

## Findings

### 1. User keyring isolation coexists with session keyring sharing and `request_key` lookup

Basis: execution.

Running `bwrap --tmpfs /tmp --ro-bind /usr/... --unshare-all --die-with-parent` inside a parent with `KEY_SPEC_SESSION_KEYRING = 139717294` and `KEY_SPEC_USER_KEYRING = 821879646` yielded the following behavior in the sandboxed child:

| Operation / Probe Check | Parent Result | `bwrap --unshare-all` Child Result | Security Effect |
| :--- | :--- | :--- | :--- |
| `keyctl(KEYCTL_GET_KEYRING_ID, -3, 0)` | `139717294` (`errno=0`) | **`139717294`** (`errno=0`) | Exact same session keyring ID across `CLONE_NEWUSER` |
| `keyctl(KEYCTL_GET_KEYRING_ID, -4, 0)` | `821879646` (`errno=0`) | **`616001577`** (`errno=0`) | User keyring ID differs per `user_ns` |
| `keyctl(KEYCTL_SEARCH, -4, "user", "probe_user_key", 0)` | key `493111643` | **`-1`, `errno=126` (`ENOKEY`)** | Direct `-4` search fails in child `user_ns` |
| `keyctl(KEYCTL_SEARCH, -3, "user", "probe_sess_key", 0)` | key `650140187` | **`650140187`, `errno=0` (`"PARENT_SESS_SECRET"`)** | Child reads parent session key |
| `request_key("user", "probe_sess_key", NULL, 0)` | key `650140187` | **`650140187`, `errno=0` (`"PARENT_SESS_SECRET"`)** | Child resolves parent session key via `request_key` |
| `request_key("user", "probe_user_key", NULL, 0)` | key `493111643` | **`493111643`, `errno=0` (`"PARENT_USER_SECRET"`)** | Child reads parent `-4` key despite separate `-4` ID and `KEYCTL_SEARCH(-4) == ENOKEY` |
| Child `add_key("user", "probe_child_to_parent", ..., -3)` | Parent reads `695618255` (`"CHILD_WRITE_SESS"`, `errno=0`) | **`695618255`, `errno=0`** | Upward child-to-parent injection via shared `-3` |

### 2. Consecutive disjoint `bwrap --unshare-all` sandboxes share a persistent covert channel

Basis: execution.

Two sequential, completely disjoint `bwrap --unshare-all` processes spawned from the same parent both resolved `KEY_SPEC_SESSION_KEYRING (-3)` to `139717294`:
- Sandbox 1 added `"probe_cross_sandbox"` (`"CROSS_SANDBOX_DATA"`) to `-3`, returning key `321489069`, `errno=0`.
- After Sandbox 1 exited, Sandbox 2 called `keyctl(KEYCTL_SEARCH, -3, "user", "probe_cross_sandbox", 0)` and recovered key `321489069` with payload `"CROSS_SANDBOX_DATA"` (`errno=0`).

### 3. Effective closures: fresh session keyring vs. `seccomp-bpf` syscall denial

Basis: execution.

Two complementary mechanisms eliminate the leak in `bwrap` confinements:
1. **Fresh anonymous session keyring (`KEYCTL_JOIN_SESSION_KEYRING`, NULL):** Inside `bwrap --unshare-all`, calling `keyctl(1, NULL)` allocated session keyring `979197860` (`errno=0`), detached from `139717294`; subsequent `KEYCTL_SEARCH(-3)` calls for both `"probe_sess_key"` and `"probe_cross_sandbox"` returned `[-1, 126]` (`ENOKEY`).
2. **`seccomp-bpf` (`EPERM` on `add_key`, `request_key`, `keyctl`):** Installing a BPF filter after `PR_SET_NO_NEW_PRIVS` blocking syscalls `248`, `249`, and `250` on `x86_64` (`AUDIT_ARCH_X86_64 = 0xC000003E`) caused `add_key`, `request_key`, `keyctl(KEYCTL_SEARCH)`, and `keyctl(KEYCTL_GET_KEYRING_ID)` to return `[-1, 1]` (`EPERM`). Unlike keyring-join alone, `seccomp-bpf` also blocks children from writing to any persistent UID keyring (`_uid.<uid>`) or inspecting inherited key IDs across processes spawned inside the same sandbox.

## Boundaries

- **not examined:** Behavior under `keyctl(KEYCTL_SET_REQKEY_KEYRING, ...)` when combined with `KEYCTL_JOIN_SESSION_KEYRING`, thread keyrings (`KEY_SPEC_THREAD_KEYRING`), process keyrings (`KEY_SPEC_PROCESS_KEYRING`), non-`user` key types (`logon`, `big_key`, `keyring`), and Linux kernels prior to `7.1.6` or running on `aarch64` hardware.
- **unknown:** Whether `bubblewrap` versions newer than `0.12.0` add a CLI flag or default to allocate a fresh session keyring automatically, and whether root-owned `setuid` `bwrap` differs from unprivileged user-namespace execution.
- **known not to apply:** Keyring confinement via `bwrap --unshare-all` alone does not fail if `seccomp-bpf` independently denies `add_key`, `request_key`, and `keyctl` (or when sandboxes run under a parent that first executed `keyctl(KEYCTL_JOIN_SESSION_KEYRING, NULL)` with a fresh empty keyring and no residual user-keyring secrets reachable by `request_key`).

## Evidence

- Primary reproducible script: [`support/probe_bwrap_session_keyring_and_seccomp.py`](support/probe_bwrap_session_keyring_and_seccomp.py)
- Live execution observed on `2026-12-12` on Linux `7.1.6` (`x86_64`) with `bwrap 0.12.0` (`sha256: f61203cd78ded7831b60554e19cdb123383559ace8b0f8a86058f801936406dd`):
  - Parent `-3` / `-4`: `139717294` / `821879646`; parent keys `"probe_sess_key"` (`650140187`), `"probe_user_key"` (`493111643`).
  - Inside `bwrap --unshare-all`: `ring_id_session = [139717294, 0]`, `ring_id_user = [616001577, 0]`, `session_search = [650140187, 0, "PARENT_SESS_SECRET"]`, `user_search = [-1, 126, null]`, `session_request_key = [650140187, 0, "PARENT_SESS_SECRET"]`, `user_request_key = [493111643, 0, "PARENT_USER_SECRET"]`, `child_add_session = [695618255, 0]`, outer parent readback `[695618255, 0, "CHILD_WRITE_SESS"]`.
  - Disjoint cross-sandbox write/read: writer `ring_id_session = 139717294`, `add_key = [321489069, 0]`; reader `ring_id_session = 139717294`, `search_key = [321489069, 0, "CROSS_SANDBOX_DATA"]`.
  - Closures: `join_session_keyring` allocated `979197860`, returning `[-1, 126]` on both prior `-3` keys; `seccomp_closure` returned `[-1, 1]` on all four keyring calls.

## Revalidation

Run [`support/probe_bwrap_session_keyring_and_seccomp.py`](support/probe_bwrap_session_keyring_and_seccomp.py) on any target Linux host (`x86_64` or `aarch64`) where unprivileged `bwrap` is permitted:

```console
python3 support/probe_bwrap_session_keyring_and_seccomp.py
```

Expected signal if a kernel or `bwrap` version closes session-keyring inheritance by default: `bwrap_inspect_and_write.ring_id_session[0]` differs from `parent.ring_id_session`, `session_search` and `user_request_key` return `[-1, 126, null]`, and `bwrap_cross_sandbox.reader.search_key` fails with `errno = 126`. A passing run of `closure_seccomp_eperm` confirms `seccomp-bpf` denies all three keyring syscalls with `EPERM (1)` on the tested architecture.
