/*
 * Per-unit OUT_DIR-only Landlock + seccomp-bpf build-script trampoline.
 *
 * Installed at <out>/build_script_<name> by a RUSTC_WRAPPER while moving the
 * compiled Cargo build script to <out>/build_script_<name>.real.
 *
 * Before execv()ing <self>.real, this trampoline installs:
 *   1. prctl(PR_SET_NO_NEW_PRIVS, 1)
 *   2. An incremental nested Landlock ruleset (ABI-aware up to ABI v9):
 *        - RW (+execute/truncate/refer/make/remove) strictly on:
 *            * $OUT_DIR (this unit's Cargo build-script out/ directory)
 *            * A private ephemeral per-invocation temp dir ($TMPDIR)
 *        - READ_FILE | WRITE_FILE on /dev/null
 *        - READ_FILE | READ_DIR | EXECUTE (strictly read-only, no write,
 *          no make/remove/truncate/refer/resolve_unix) on /
 *        - handled_access_net = BIND_TCP | CONNECT_TCP (with zero net rules)
 *        - scoped = ABSTRACT_UNIX_SOCKET | SIGNAL (ABI >= 6)
 *      Because Landlock domains compose monotonically by intersection, any
 *      outer Phase-1 Landlock restrictions remain fully enforced while every
 *      path inside shared CARGO_TARGET_DIR outside this unit's $OUT_DIR is
 *      downgraded to strictly read-only.
 *   3. A seccomp-bpf filter returning EPERM on SYS_connect (blocking AF_UNIX
 *      recorder socket spoofing as well as IP/netlink connect()).
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/landlock.h>
#include <linux/seccomp.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#ifndef SYS_landlock_create_ruleset
#define SYS_landlock_create_ruleset 444
#endif
#ifndef SYS_landlock_add_rule
#define SYS_landlock_add_rule 445
#endif
#ifndef SYS_landlock_restrict_self
#define SYS_landlock_restrict_self 446
#endif

#ifndef LANDLOCK_ACCESS_FS_REFER
#define LANDLOCK_ACCESS_FS_REFER (1ULL << 13)
#endif
#ifndef LANDLOCK_ACCESS_FS_TRUNCATE
#define LANDLOCK_ACCESS_FS_TRUNCATE (1ULL << 14)
#endif
#ifndef LANDLOCK_ACCESS_FS_IOCTL_DEV
#define LANDLOCK_ACCESS_FS_IOCTL_DEV (1ULL << 15)
#endif
#ifndef LANDLOCK_ACCESS_FS_RESOLVE_UNIX
#define LANDLOCK_ACCESS_FS_RESOLVE_UNIX (1ULL << 16)
#endif

#ifndef LANDLOCK_ACCESS_NET_BIND_TCP
#define LANDLOCK_ACCESS_NET_BIND_TCP (1ULL << 0)
#endif
#ifndef LANDLOCK_ACCESS_NET_CONNECT_TCP
#define LANDLOCK_ACCESS_NET_CONNECT_TCP (1ULL << 1)
#endif

#ifndef LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET
#define LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET (1ULL << 0)
#endif
#ifndef LANDLOCK_SCOPE_SIGNAL
#define LANDLOCK_SCOPE_SIGNAL (1ULL << 1)
#endif

static void die(const char *msg) {
    fprintf(stderr, "build_script_trampoline: %s: %s (errno=%d)\n",
            msg, strerror(errno), errno);
    _exit(126);
}

static int add_path_rule(int ruleset_fd, const char *path, uint64_t access) {
    int fd = open(path, O_PATH | O_CLOEXEC);
    if (fd < 0) {
        return -1;
    }
    struct landlock_path_beneath_attr attr = {
        .allowed_access = access,
        .parent_fd = fd,
    };
    long ret = syscall(SYS_landlock_add_rule, ruleset_fd,
                       LANDLOCK_RULE_PATH_BENEATH, &attr, 0);
    int saved = errno;
    close(fd);
    errno = saved;
    return (int)ret;
}

static void install_landlock(const char *out_dir, const char *priv_tmp) {
    long abi = syscall(SYS_landlock_create_ruleset, NULL, 0,
                       LANDLOCK_CREATE_RULESET_VERSION);
    if (abi < 1) {
        die("landlock ABI unavailable");
    }

    uint64_t fs_all =
        LANDLOCK_ACCESS_FS_EXECUTE |
        LANDLOCK_ACCESS_FS_WRITE_FILE |
        LANDLOCK_ACCESS_FS_READ_FILE |
        LANDLOCK_ACCESS_FS_READ_DIR |
        LANDLOCK_ACCESS_FS_REMOVE_DIR |
        LANDLOCK_ACCESS_FS_REMOVE_FILE |
        LANDLOCK_ACCESS_FS_MAKE_CHAR |
        LANDLOCK_ACCESS_FS_MAKE_DIR |
        LANDLOCK_ACCESS_FS_MAKE_REG |
        LANDLOCK_ACCESS_FS_MAKE_SOCK |
        LANDLOCK_ACCESS_FS_MAKE_FIFO |
        LANDLOCK_ACCESS_FS_MAKE_BLOCK |
        LANDLOCK_ACCESS_FS_MAKE_SYM;
    if (abi >= 2) fs_all |= LANDLOCK_ACCESS_FS_REFER;
    if (abi >= 3) fs_all |= LANDLOCK_ACCESS_FS_TRUNCATE;
    if (abi >= 5) fs_all |= LANDLOCK_ACCESS_FS_IOCTL_DEV;
    if (abi >= 9) fs_all |= LANDLOCK_ACCESS_FS_RESOLVE_UNIX;

    uint64_t fs_ro_exec =
        LANDLOCK_ACCESS_FS_EXECUTE |
        LANDLOCK_ACCESS_FS_READ_FILE |
        LANDLOCK_ACCESS_FS_READ_DIR;

    /* Allow full regular-file/dir/symlink RW inside OUT_DIR and priv_tmp,
     * excluding device-node creation, sockets, ioctl_dev, and resolve_unix. */
    uint64_t fs_rw =
        fs_ro_exec |
        LANDLOCK_ACCESS_FS_WRITE_FILE |
        LANDLOCK_ACCESS_FS_REMOVE_DIR |
        LANDLOCK_ACCESS_FS_REMOVE_FILE |
        LANDLOCK_ACCESS_FS_MAKE_DIR |
        LANDLOCK_ACCESS_FS_MAKE_REG |
        LANDLOCK_ACCESS_FS_MAKE_FIFO |
        LANDLOCK_ACCESS_FS_MAKE_SYM;
    if (abi >= 2) fs_rw |= LANDLOCK_ACCESS_FS_REFER;
    if (abi >= 3) fs_rw |= LANDLOCK_ACCESS_FS_TRUNCATE;
    fs_rw &= fs_all;

    struct landlock_ruleset_attr attr;
    memset(&attr, 0, sizeof(attr));
    attr.handled_access_fs = fs_all;
    if (abi >= 4) {
        attr.handled_access_net =
            LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP;
    }
    if (abi >= 6) {
        attr.scoped =
            LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET | LANDLOCK_SCOPE_SIGNAL;
    }

    size_t attr_size = sizeof(attr);
    if (abi < 4) {
        attr_size = offsetof(struct landlock_ruleset_attr, handled_access_net);
    } else if (abi < 6) {
        attr_size = offsetof(struct landlock_ruleset_attr, scoped);
    }

    int ruleset_fd = (int)syscall(SYS_landlock_create_ruleset, &attr, attr_size, 0);
    if (ruleset_fd < 0) {
        die("landlock_create_ruleset");
    }

    if (add_path_rule(ruleset_fd, "/", fs_ro_exec) < 0) {
        die("landlock_add_rule(/)");
    }
    if (add_path_rule(ruleset_fd, out_dir, fs_rw) < 0) {
        die("landlock_add_rule(OUT_DIR)");
    }
    if (add_path_rule(ruleset_fd, priv_tmp, fs_rw) < 0) {
        die("landlock_add_rule(priv_tmp)");
    }
    /* Allow writes to /dev/null (common in rustc/cc feature probes). */
    (void)add_path_rule(ruleset_fd, "/dev/null",
                        LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_WRITE_FILE);

    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) < 0) {
        die("prctl(PR_SET_NO_NEW_PRIVS)");
    }
    if (syscall(SYS_landlock_restrict_self, ruleset_fd, 0) < 0) {
        die("landlock_restrict_self");
    }
    close(ruleset_fd);
}

static void install_seccomp_block_connect(void) {
#if defined(__x86_64__)
    const uint32_t expected_arch = AUDIT_ARCH_X86_64;
#elif defined(__aarch64__)
    const uint32_t expected_arch = AUDIT_ARCH_AARCH64;
#else
#error "Unsupported architecture for seccomp-bpf trampoline"
#endif
    struct sock_filter filter[] = {
        /* Validate architecture */
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, arch)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, expected_arch, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
        /* Load syscall number */
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr)),
        /* Block connect(2) with EPERM */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_connect, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA)),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
    };
    struct sock_fprog prog = {
        .len = (unsigned short)(sizeof(filter) / sizeof(filter[0])),
        .filter = filter,
    };
    if (prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &prog) < 0) {
        die("prctl(PR_SET_SECCOMP)");
    }
}

int main(int argc, char **argv) {
    (void)argc;
    const char *out_dir = getenv("OUT_DIR");
    if (!out_dir || out_dir[0] != '/') {
        errno = EINVAL;
        die("OUT_DIR missing or non-absolute");
    }

    char self_path[4096];
    ssize_t len = readlink("/proc/self/exe", self_path, sizeof(self_path) - 6);
    if (len < 0) {
        die("readlink(/proc/self/exe)");
    }
    self_path[len] = '\0';

    char real_path[4104];
    int n = snprintf(real_path, sizeof(real_path), "%s.real", self_path);
    if (n < 0 || (size_t)n >= sizeof(real_path)) {
        errno = ENAMETOOLONG;
        die("real_path overflow");
    }

    const char *tmp_base = getenv("BS_TRAMPOLINE_TMP_BASE");
    if (!tmp_base || tmp_base[0] != '/') {
        tmp_base = "/tmp";
    }
    char tmp_tmpl[4096];
    n = snprintf(tmp_tmpl, sizeof(tmp_tmpl), "%s/bs-%d-XXXXXX",
                 tmp_base, (int)getpid());
    if (n < 0 || (size_t)n >= sizeof(tmp_tmpl)) {
        errno = ENAMETOOLONG;
        die("tmp_tmpl overflow");
    }
    if (!mkdtemp(tmp_tmpl)) {
        die("mkdtemp");
    }
    if (setenv("TMPDIR", tmp_tmpl, 1) < 0 ||
        setenv("TEMP", tmp_tmpl, 1) < 0 ||
        setenv("TMP", tmp_tmpl, 1) < 0) {
        die("setenv(TMPDIR)");
    }

    install_landlock(out_dir, tmp_tmpl);

    const char *skip_seccomp = getenv("BS_TRAMPOLINE_NO_SECCOMP");
    if (!skip_seccomp || strcmp(skip_seccomp, "1") != 0) {
        install_seccomp_block_connect();
    }

    argv[0] = real_path;
    execv(real_path, argv);
    die("execv(.real)");
    return 126;
}
