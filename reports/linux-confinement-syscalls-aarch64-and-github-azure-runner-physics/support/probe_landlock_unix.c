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
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>

#ifndef LANDLOCK_ACCESS_FS_RESOLVE_UNIX
#define LANDLOCK_ACCESS_FS_RESOLVE_UNIX (1ULL << 16)
#endif
#ifndef LANDLOCK_CREATE_RULESET_VERSION
#define LANDLOCK_CREATE_RULESET_VERSION (1U << 0)
#endif
#ifndef LANDLOCK_CREATE_RULESET_ERRATA
#define LANDLOCK_CREATE_RULESET_ERRATA (1U << 1)
#endif

static int ll_create_ruleset(const struct landlock_ruleset_attr *attr, size_t size, uint32_t flags) {
    return (int)syscall(SYS_landlock_create_ruleset, attr, size, flags);
}

static int ll_add_rule(int fd, enum landlock_rule_type type, const void *attr, uint32_t flags) {
    return (int)syscall(SYS_landlock_add_rule, fd, type, attr, flags);
}

static int ll_restrict_self(int fd, uint32_t flags) {
    return (int)syscall(SYS_landlock_restrict_self, fd, flags);
}

static const uint64_t FS_ABI5_ALL =
    LANDLOCK_ACCESS_FS_EXECUTE | LANDLOCK_ACCESS_FS_WRITE_FILE |
    LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR |
    LANDLOCK_ACCESS_FS_REMOVE_DIR | LANDLOCK_ACCESS_FS_REMOVE_FILE |
    LANDLOCK_ACCESS_FS_MAKE_CHAR | LANDLOCK_ACCESS_FS_MAKE_DIR |
    LANDLOCK_ACCESS_FS_MAKE_REG | LANDLOCK_ACCESS_FS_MAKE_SOCK |
    LANDLOCK_ACCESS_FS_MAKE_FIFO | LANDLOCK_ACCESS_FS_MAKE_BLOCK |
    LANDLOCK_ACCESS_FS_MAKE_SYM | LANDLOCK_ACCESS_FS_REFER |
    LANDLOCK_ACCESS_FS_TRUNCATE | LANDLOCK_ACCESS_FS_IOCTL_DEV;

static const uint64_t FS_ABI9_ALL =
    FS_ABI5_ALL | LANDLOCK_ACCESS_FS_RESOLVE_UNIX;

static const uint64_t FS_FILE_ONLY_ABI9 =
    LANDLOCK_ACCESS_FS_EXECUTE | LANDLOCK_ACCESS_FS_WRITE_FILE |
    LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_TRUNCATE |
    LANDLOCK_ACCESS_FS_IOCTL_DEV | LANDLOCK_ACCESS_FS_RESOLVE_UNIX;

static int add_path_rule(int ruleset_fd, const char *path, uint64_t access) {
    int fd = open(path, O_PATH | O_CLOEXEC);
    if (fd < 0) return -1;
    struct stat st;
    if (fstat(fd, &st) == 0 && !S_ISDIR(st.st_mode)) {
        access &= FS_FILE_ONLY_ABI9;
    }
    struct landlock_path_beneath_attr pb = {
        .allowed_access = access,
        .parent_fd = fd,
    };
    int rc = ll_add_rule(ruleset_fd, LANDLOCK_RULE_PATH_BENEATH, &pb, 0);
    int saved = errno;
    close(fd);
    errno = saved;
    return rc;
}

static int install_seccomp_socketpair_only(void) {
#if defined(__x86_64__)
    const uint32_t expected_arch = AUDIT_ARCH_X86_64;
    const int check_x32 = 1;
#elif defined(__aarch64__)
    const uint32_t expected_arch = AUDIT_ARCH_AARCH64;
    const int check_x32 = 0;
#else
#error "Unsupported architecture"
#endif
    struct sock_filter filter[] = {
        /* arch check */
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, arch)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, expected_arch, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
        /* nr load + x32 guard on x86_64 */
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr)),
        BPF_JUMP(BPF_JMP | BPF_JGE | BPF_K, check_x32 ? 0x40000000u : 0xffffffffu, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        /* SYS_socket -> EPERM */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_socket, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        /* SYS_socketpair: allow only AF_UNIX (1) with hi32 == 0 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_socketpair, 0, 5),
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, args[0])),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AF_UNIX, 0, 2),
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)(offsetof(struct seccomp_data, args[0]) + 4)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, 0, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
    };
    struct sock_fprog prog = {
        .len = (unsigned short)(sizeof(filter) / sizeof(filter[0])),
        .filter = filter,
    };
    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) return -1;
    return (int)syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog);
}

static int init_unix_path_addr(struct sockaddr_un *addr, const char *path, socklen_t *out_len) {
    memset(addr, 0, sizeof(*addr));
    addr->sun_family = AF_UNIX;
    int n = snprintf(addr->sun_path, sizeof(addr->sun_path), "%s", path);
    if (n < 0 || (size_t)n >= sizeof(addr->sun_path)) return -1;
    *out_len = (socklen_t)(offsetof(struct sockaddr_un, sun_path) + (size_t)n + 1);
    return 0;
}

static int probe_stream_connect(const char *path, int abstract, int *out_errno) {
    int s = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (s < 0) {
        *out_errno = errno;
        return -2;
    }
    struct sockaddr_un addr;
    socklen_t len = 0;
    if (abstract) {
        memset(&addr, 0, sizeof(addr));
        addr.sun_family = AF_UNIX;
        size_t n = strlen(path);
        addr.sun_path[0] = '\0';
        memcpy(addr.sun_path + 1, path, n);
        len = (socklen_t)(offsetof(struct sockaddr_un, sun_path) + 1 + n);
    } else if (init_unix_path_addr(&addr, path, &len) != 0) {
        close(s);
        *out_errno = ENAMETOOLONG;
        return -1;
    }
    int rc = connect(s, (struct sockaddr *)&addr, len);
    *out_errno = rc < 0 ? errno : 0;
    close(s);
    return rc;
}

static int probe_dgram_sendmsg(const char *path, int *out_errno) {
    int s = socket(AF_UNIX, SOCK_DGRAM | SOCK_CLOEXEC, 0);
    if (s < 0) {
        *out_errno = errno;
        return -2;
    }
    struct sockaddr_un addr;
    socklen_t len = 0;
    if (init_unix_path_addr(&addr, path, &len) != 0) {
        close(s);
        *out_errno = ENAMETOOLONG;
        return -1;
    }
    char msg_buf[4] = "hi";
    struct iovec iov = { .iov_base = msg_buf, .iov_len = 2 };
    struct msghdr mh;
    memset(&mh, 0, sizeof(mh));
    mh.msg_name = &addr;
    mh.msg_namelen = len;
    mh.msg_iov = &iov;
    mh.msg_iovlen = 1;
    ssize_t rc = sendmsg(s, &mh, 0);
    *out_errno = rc < 0 ? errno : 0;
    close(s);
    return rc < 0 ? -1 : 0;
}

static const char *fmt_res(int rc, int err, char *buf, size_t n) {
    if (rc == 0) snprintf(buf, n, "OK");
    else if (rc == -2) snprintf(buf, n, "SOCKET_ERR(%d:%s)", err, strerror(err));
    else snprintf(buf, n, "ERR(%d:%s)", err, strerror(err));
    return buf;
}

static void run_case(
    const char *label,
    int mode,
    const char *stream_sock,
    const char *dgram_sock,
    const char *abs_name,
    const char *sock_dir,
    const char *inner_dir
) {
    pid_t pid = fork();
    if (pid == 0) {
        if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) _exit(90);

        if (mode >= 1 && mode <= 5) {
            struct landlock_ruleset_attr attr;
            memset(&attr, 0, sizeof(attr));
            if (mode == 1) {
                attr.handled_access_fs = FS_ABI5_ALL;
                attr.handled_access_net = LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP;
                attr.scoped = 0;
            } else if (mode == 2) {
                attr.handled_access_fs = FS_ABI5_ALL;
                attr.handled_access_net = LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP;
                attr.scoped = LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET | LANDLOCK_SCOPE_SIGNAL;
            } else {
                attr.handled_access_fs = FS_ABI9_ALL;
                attr.handled_access_net = LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP;
                attr.scoped = LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET | LANDLOCK_SCOPE_SIGNAL;
            }
            int rs = ll_create_ruleset(&attr, sizeof(attr), 0);
            if (rs < 0) {
                printf("%-36s | create_ruleset FAILED: %d (%s)\n", label, errno, strerror(errno));
                _exit(0);
            }
            if (add_path_rule(rs, inner_dir, FS_ABI5_ALL) != 0) {
                printf("%-36s | add_path_rule(inner) FAILED: %d (%s)\n", label, errno, strerror(errno));
                _exit(0);
            }
            if (mode == 4 && add_path_rule(rs, sock_dir, LANDLOCK_ACCESS_FS_RESOLVE_UNIX) != 0) {
                printf("%-36s | add_path_rule(sock_dir) FAILED: %d (%s)\n", label, errno, strerror(errno));
                _exit(0);
            }
            if (mode == 5 && add_path_rule(rs, stream_sock, LANDLOCK_ACCESS_FS_RESOLVE_UNIX) != 0) {
                printf("%-36s | add_path_rule(stream_sock) FAILED: %d (%s)\n", label, errno, strerror(errno));
                _exit(0);
            }
            if (ll_restrict_self(rs, 0) != 0) {
                printf("%-36s | restrict_self FAILED: %d (%s)\n", label, errno, strerror(errno));
                _exit(0);
            }
            close(rs);
        } else if (mode == 6) {
            if (install_seccomp_socketpair_only() != 0) {
                printf("%-36s | seccomp FAILED: %d (%s)\n", label, errno, strerror(errno));
                _exit(0);
            }
        }

        int e_stream = 0, e_dgram = 0, e_abs = 0, e_sp = 0, e_inner = 0;
        int r_stream = probe_stream_connect(stream_sock, 0, &e_stream);
        int r_dgram = probe_dgram_sendmsg(dgram_sock, &e_dgram);
        int r_abs = probe_stream_connect(abs_name, 1, &e_abs);

        int sp[2] = {-1, -1};
        int r_sp = socketpair(AF_UNIX, SOCK_SEQPACKET | SOCK_CLOEXEC, 0, sp);
        e_sp = r_sp < 0 ? errno : 0;
        if (r_sp == 0) { close(sp[0]); close(sp[1]); }

        char inner_sock[104];
        snprintf(inner_sock, sizeof(inner_sock), "%s/in_%d.sock", inner_dir, mode);
        unlink(inner_sock);
        int srv = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
        int r_inner = -2;
        if (srv < 0) {
            e_inner = errno;
        } else {
            struct sockaddr_un ia;
            socklen_t ialen = 0;
            if (init_unix_path_addr(&ia, inner_sock, &ialen) == 0 &&
                bind(srv, (struct sockaddr *)&ia, ialen) == 0 &&
                listen(srv, 2) == 0) {
                r_inner = probe_stream_connect(inner_sock, 0, &e_inner);
            } else {
                r_inner = -1;
                e_inner = errno;
            }
            close(srv);
            unlink(inner_sock);
        }

        char b1[48], b2[48], b3[48], b4[48], b5[48];
        printf("%-36s | stream=%-22s | dgram=%-22s | abs=%-22s | inner=%-22s | sp=%s\n",
               label,
               fmt_res(r_stream, e_stream, b1, sizeof(b1)),
               fmt_res(r_dgram, e_dgram, b2, sizeof(b2)),
               fmt_res(r_abs, e_abs, b3, sizeof(b3)),
               fmt_res(r_inner, e_inner, b4, sizeof(b4)),
               fmt_res(r_sp, e_sp, b5, sizeof(b5)));
        _exit(0);
    }
    int status = 0;
    waitpid(pid, &status, 0);
}

static int exec_landlock_helper(int argc, char **argv) {
    struct landlock_ruleset_attr attr;
    memset(&attr, 0, sizeof(attr));
    int abi = ll_create_ruleset(NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
    attr.handled_access_fs = (abi >= 9) ? FS_ABI9_ALL : FS_ABI5_ALL;
    if (abi >= 4) attr.handled_access_net = LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP;
    if (abi >= 6) attr.scoped = LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET | LANDLOCK_SCOPE_SIGNAL;
    int rs = ll_create_ruleset(&attr, sizeof(attr), 0);
    if (rs < 0) { perror("landlock_create_ruleset"); return 2; }

    const uint64_t RO_ACCESS = LANDLOCK_ACCESS_FS_EXECUTE | LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR;
    const uint64_t RW_ACCESS = (abi >= 9) ? FS_ABI9_ALL : FS_ABI5_ALL;

    int do_sp_only = 0;
    int cmd_idx = -1;
    for (int i = 2; i < argc; i++) {
        if (strcmp(argv[i], "--") == 0) {
            cmd_idx = i + 1;
            break;
        } else if (strcmp(argv[i], "--ro") == 0 && i + 1 < argc) {
            const char *p = argv[++i];
            if (access(p, F_OK) == 0 && add_path_rule(rs, p, RO_ACCESS) != 0) {
                fprintf(stderr, "add_path_rule(--ro %s): %s\n", p, strerror(errno));
                return 2;
            }
        } else if (strcmp(argv[i], "--rw") == 0 && i + 1 < argc) {
            const char *p = argv[++i];
            if (access(p, F_OK) == 0 && add_path_rule(rs, p, RW_ACCESS) != 0) {
                fprintf(stderr, "add_path_rule(--rw %s): %s\n", p, strerror(errno));
                return 2;
            }
        } else if (strcmp(argv[i], "--socketpair-only") == 0) {
            do_sp_only = 1;
        }
    }
    if (cmd_idx < 0 || cmd_idx >= argc) {
        fprintf(stderr, "missing command after --\n");
        return 2;
    }
    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) { perror("PR_SET_NO_NEW_PRIVS"); return 2; }
    if (ll_restrict_self(rs, 0) != 0) { perror("landlock_restrict_self"); return 2; }
    close(rs);
    if (do_sp_only && install_seccomp_socketpair_only() != 0) {
        perror("install_seccomp_socketpair_only");
        return 2;
    }
    execvp(argv[cmd_idx], &argv[cmd_idx]);
    perror("execvp");
    return 127;
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    if (argc >= 2 && strcmp(argv[1], "--exec-landlock") == 0) {
        return exec_landlock_helper(argc, argv);
    }

    int abi = ll_create_ruleset(NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
    int errata = ll_create_ruleset(NULL, 0, LANDLOCK_CREATE_RULESET_ERRATA);
    printf("host_landlock_abi=%d host_landlock_errata=0x%x RESOLVE_UNIX=0x%llx\n",
           abi, errata, (unsigned long long)LANDLOCK_ACCESS_FS_RESOLVE_UNIX);

    char tmpdir[] = "/tmp/ll_unix_XXXXXX";
    if (!mkdtemp(tmpdir)) { perror("mkdtemp"); return 1; }
    char sock_dir[64], inner_dir[64], stream_sock[96], dgram_sock[96], abs_name[64];
    snprintf(sock_dir, sizeof(sock_dir), "%s/out", tmpdir);
    snprintf(inner_dir, sizeof(inner_dir), "%s/in", tmpdir);
    mkdir(sock_dir, 0700);
    mkdir(inner_dir, 0700);
    snprintf(stream_sock, sizeof(stream_sock), "%s/srv_stream.sock", sock_dir);
    snprintf(dgram_sock, sizeof(dgram_sock), "%s/srv_dgram.sock", sock_dir);
    snprintf(abs_name, sizeof(abs_name), "ll_unix_abs_%d", getpid());

    int srv_stream = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
    struct sockaddr_un sa;
    socklen_t salen = 0;
    if (init_unix_path_addr(&sa, stream_sock, &salen) != 0 ||
        bind(srv_stream, (struct sockaddr *)&sa, salen) != 0 ||
        listen(srv_stream, 16) != 0) {
        perror("bind/listen stream"); return 1;
    }

    int srv_dgram = socket(AF_UNIX, SOCK_DGRAM | SOCK_CLOEXEC, 0);
    if (init_unix_path_addr(&sa, dgram_sock, &salen) != 0 ||
        bind(srv_dgram, (struct sockaddr *)&sa, salen) != 0) {
        perror("bind dgram"); return 1;
    }

    int srv_abs = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
    memset(&sa, 0, sizeof(sa));
    sa.sun_family = AF_UNIX;
    sa.sun_path[0] = '\0';
    memcpy(sa.sun_path + 1, abs_name, strlen(abs_name));
    socklen_t abs_len = (socklen_t)(offsetof(struct sockaddr_un, sun_path) + 1 + strlen(abs_name));
    if (bind(srv_abs, (struct sockaddr *)&sa, abs_len) != 0 || listen(srv_abs, 16) != 0) {
        perror("bind/listen abs"); return 1;
    }

    run_case("0:unconfined", 0, stream_sock, dgram_sock, abs_name, sock_dir, inner_dir);
    run_case("1:landlock_abi4_5 (no scope/unix)", 1, stream_sock, dgram_sock, abs_name, sock_dir, inner_dir);
    run_case("2:landlock_abi6_8 (scope, no unix)", 2, stream_sock, dgram_sock, abs_name, sock_dir, inner_dir);
    run_case("3:landlock_abi9 (no sock rule)", 3, stream_sock, dgram_sock, abs_name, sock_dir, inner_dir);
    run_case("4:landlock_abi9 (RESOLVE dir)", 4, stream_sock, dgram_sock, abs_name, sock_dir, inner_dir);
    run_case("5:landlock_abi9 (RESOLVE file)", 5, stream_sock, dgram_sock, abs_name, sock_dir, inner_dir);
    run_case("6:seccomp --socketpair-only", 6, stream_sock, dgram_sock, abs_name, sock_dir, inner_dir);

    close(srv_stream);
    close(srv_dgram);
    close(srv_abs);
    unlink(stream_sock);
    unlink(dgram_sock);
    rmdir(sock_dir);
    rmdir(inner_dir);
    rmdir(tmpdir);
    return 0;
}
