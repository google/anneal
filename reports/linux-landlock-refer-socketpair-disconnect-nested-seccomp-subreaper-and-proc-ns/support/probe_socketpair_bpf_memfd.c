#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/landlock.h>
#include <linux/seccomp.h>
#include <poll.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>

#ifndef F_SEAL_FUTURE_WRITE
#define F_SEAL_FUTURE_WRITE 0x0010
#endif
#ifndef LANDLOCK_ACCESS_FS_RESOLVE_UNIX
#define LANDLOCK_ACCESS_FS_RESOLVE_UNIX (1ULL << 16)
#endif
#ifndef __X32_SYSCALL_BIT
#define __X32_SYSCALL_BIT 0x40000000
#endif

static const char *errname(int e) {
    switch (e) {
        case 0: return "OK";
        case EPERM: return "EPERM";
        case EACCES: return "EACCES";
        case EISCONN: return "EISCONN";
        case EOPNOTSUPP: return "EOPNOTSUPP";
        case EINVAL: return "EINVAL";
        case EBUSY: return "EBUSY";
        case EMSGSIZE: return "EMSGSIZE";
        case EAGAIN: return "EAGAIN";
        case EPIPE: return "EPIPE";
        case ECONNRESET: return "ECONNRESET";
        case ENOTCONN: return "ENOTCONN";
        default: return strerror(e);
    }
}

static void apply_landlock(int abi, const char *allow_rw_dir) {
    struct landlock_ruleset_attr attr = {
        .handled_access_fs = (abi >= 9) ? 0x1FFFFULL : 0xFFFFULL,
        .handled_access_net = LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP,
        .scoped = LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET | LANDLOCK_SCOPE_SIGNAL,
    };
    int rs = (int)syscall(__NR_landlock_create_ruleset, &attr, sizeof(attr), 0);
    if (rs < 0) { perror("landlock_create_ruleset"); _exit(90); }
    if (allow_rw_dir) {
        int fd = open(allow_rw_dir, O_PATH | O_CLOEXEC);
        if (fd >= 0) {
            struct landlock_path_beneath_attr pb = {
                .allowed_access = attr.handled_access_fs & ~LANDLOCK_ACCESS_FS_RESOLVE_UNIX,
                .parent_fd = fd,
            };
            syscall(__NR_landlock_add_rule, rs, LANDLOCK_RULE_PATH_BENEATH, &pb, 0);
            close(fd);
        }
    }
    prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
    if (syscall(__NR_landlock_restrict_self, rs, 0) != 0) {
        perror("landlock_restrict_self");
        _exit(91);
    }
    close(rs);
}

/* Install seccomp-bpf:
 * mode 0 ("naive_no_mask"): denies socketpair/socket ONLY when arg1 == SOCK_DGRAM (BUG: misses | SOCK_CLOEXEC)
 * mode 1 ("mask_no_dgram"): blocks SOCK_DGRAM (and any non-STREAM/SEQPACKET on AF_UNIX) using arg1 & 0xFF on both socket & socketpair; blocks non-AF_UNIX socket/socketpair
 * mode 2 ("socketpair_only_no_dgram"): blocks SYS_socket unconditionally (EPERM); allows SYS_socketpair ONLY for AF_UNIX + (arg1 & 0xFF) in {SOCK_STREAM, SOCK_SEQPACKET}
 */
static int install_socket_bpf(int mode) {
    prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);

    if (mode == 0) {
        struct sock_filter f[] = {
            /* arch check */
            BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, arch)),
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AUDIT_ARCH_X86_64, 1, 0),
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
            /* nr load */
            BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr)),
            BPF_JUMP(BPF_JMP | BPF_JGE | BPF_K, __X32_SYSCALL_BIT, 5, 0),
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_socket, 1, 0),
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_socketpair, 0, 4),
            /* BUG: unmasked comparison against SOCK_DGRAM */
            BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, args[1])),
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SOCK_DGRAM, 1, 0),
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
        };
        struct sock_fprog prog = { .len = (unsigned short)(sizeof(f)/sizeof(f[0])), .filter = f };
        return (int)syscall(__NR_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog);
    } else if (mode == 1) {
        /* Exact BPF masking arg1 & 0xFF on BOTH socket and socketpair:
         * - Rejects SOCK_DGRAM (and anything other than SOCK_STREAM | SOCK_SEQPACKET)
         * - Only allows AF_UNIX for socket and socketpair
         */
        struct sock_filter f[] = {
            /* 0: arch == AUDIT_ARCH_X86_64 */
            BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, arch)),
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AUDIT_ARCH_X86_64, 1, 0),
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
            /* 3: x32 check (4 + 1 + 10 = 15 -> DENY) */
            BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr)),
            BPF_JUMP(BPF_JMP | BPF_JGE | BPF_K, __X32_SYSCALL_BIT, 10, 0),
            /* 5: match socket or socketpair */
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_socket, 1, 0),
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_socketpair, 0, 9),
            /* 7: check arg0 (domain) == AF_UNIX (1), low 32 bits + high 32 bits == 0 */
            BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, args[0]) + 4),
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 6),
            BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, args[0])),
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AF_UNIX, 0, 4),
            /* 11: load arg1 (type | flags) low 32 bits, mask & 0xFF (strips SOCK_CLOEXEC|SOCK_NONBLOCK) */
            BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, args[1])),
            BPF_STMT(BPF_ALU | BPF_AND | BPF_K, 0xFF),
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SOCK_STREAM, 2, 0),
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SOCK_SEQPACKET, 1, 0),
            /* 15: deny EPERM */
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
            /* 16: allow */
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
        };
        struct sock_fprog prog = { .len = (unsigned short)(sizeof(f)/sizeof(f[0])), .filter = f };
        return (int)syscall(__NR_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog);
    } else {
        /* mode 2: strict socketpair-only + arg1 & 0xFF in {SOCK_STREAM, SOCK_SEQPACKET} */
        struct sock_filter f[] = {
            /* 0: arch check */
            BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, arch)),
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AUDIT_ARCH_X86_64, 1, 0),
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
            /* 3: x32 check (4 + 1 + 10 = 15 -> DENY) */
            BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr)),
            BPF_JUMP(BPF_JMP | BPF_JGE | BPF_K, __X32_SYSCALL_BIT, 10, 0),
            /* 5: socket -> EPERM unconditionally */
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_socket, 9, 0),
            /* 6: socketpair -> check AF_UNIX and (arg1 & 0xFF) in {SOCK_STREAM, SOCK_SEQPACKET} */
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_socketpair, 0, 9),
            BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, args[0]) + 4),
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 6),
            BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, args[0])),
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AF_UNIX, 0, 4),
            BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, args[1])),
            BPF_STMT(BPF_ALU | BPF_AND | BPF_K, 0xFF),
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SOCK_STREAM, 2, 0),
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SOCK_SEQPACKET, 1, 0),
            /* 15: deny */
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
            /* 16: allow */
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
        };
        struct sock_fprog prog = { .len = (unsigned short)(sizeof(f)/sizeof(f[0])), .filter = f };
        return (int)syscall(__NR_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog);
    }
}

static int make_unix_server(const char *path, int type) {
    unlink(path);
    int fd = socket(AF_UNIX, type | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
    if (fd < 0) { perror("server socket"); exit(1); }
    struct sockaddr_un sa;
    memset(&sa, 0, sizeof(sa));
    sa.sun_family = AF_UNIX;
    strncpy(sa.sun_path, path, sizeof(sa.sun_path) - 1);
    if (bind(fd, (struct sockaddr *)&sa, sizeof(sa)) != 0) {
        perror("bind"); exit(1);
    }
    if (type == SOCK_STREAM || type == SOCK_SEQPACKET) {
        if (listen(fd, 8) != 0) { perror("listen"); exit(1); }
    }
    return fd;
}

static void drain_server(int srv_fd, int type, char *out, size_t outsz) {
    out[0] = '\0';
    if (type == SOCK_DGRAM) {
        char buf[128];
        ssize_t n;
        while ((n = recv(srv_fd, buf, sizeof(buf) - 1, MSG_DONTWAIT)) > 0) {
            buf[n] = '\0';
            if (strlen(out) + (size_t)n + 2 < outsz) {
                if (out[0]) strcat(out, ",");
                strcat(out, buf);
            }
        }
    } else {
        int cfd;
        while ((cfd = accept4(srv_fd, NULL, NULL, SOCK_NONBLOCK | SOCK_CLOEXEC)) >= 0) {
            char buf[128];
            usleep(5000);
            ssize_t n = recv(cfd, buf, sizeof(buf) - 1, MSG_DONTWAIT);
            if (n > 0) {
                buf[n] = '\0';
                if (strlen(out) + (size_t)n + 2 < outsz) {
                    if (out[0]) strcat(out, ",");
                    strcat(out, buf);
                }
            } else {
                if (out[0]) strcat(out, ",");
                strcat(out, "<accepted_empty>");
            }
            close(cfd);
        }
    }
}

static void test_part_a_escape(const char *dir) {
    printf("=== PART A: socketpair(AF_UNIX, DGRAM|STREAM|SEQPACKET) AF_UNSPEC disconnect & sendto escape ===\n");
    char p_dgram[256], p_stream[256], p_seq[256];
    snprintf(p_dgram, sizeof(p_dgram), "%s/out_dgram.sock", dir);
    snprintf(p_stream, sizeof(p_stream), "%s/out_stream.sock", dir);
    snprintf(p_seq, sizeof(p_seq), "%s/out_seq.sock", dir);

    int srv_dgram = make_unix_server(p_dgram, SOCK_DGRAM);
    int srv_stream = make_unix_server(p_stream, SOCK_STREAM);
    int srv_seq = make_unix_server(p_seq, SOCK_SEQPACKET);

    int types[3] = { SOCK_DGRAM, SOCK_STREAM, SOCK_SEQPACKET };
    const char *tnames[3] = { "SOCK_DGRAM", "SOCK_STREAM", "SOCK_SEQPACKET" };
    const char *paths[3] = { p_dgram, p_stream, p_seq };
    int srvs[3] = { srv_dgram, srv_stream, srv_seq };

    for (int abi = 8; abi <= 9; abi++) {
        printf("\n--- Landlock ABI %d (outside socket dir unmentioned) ---\n", abi);
        for (int i = 0; i < 3; i++) {
            int sp[2];
            if (socketpair(AF_UNIX, types[i] | SOCK_CLOEXEC, 0, sp) != 0) {
                perror("socketpair"); exit(1);
            }
            pid_t c = fork();
            if (c == 0) {
                close(srv_dgram); close(srv_stream); close(srv_seq);
                apply_landlock(abi, NULL);

                struct sockaddr_un target;
                memset(&target, 0, sizeof(target));
                target.sun_family = AF_UNIX;
                strncpy(target.sun_path, paths[i], sizeof(target.sun_path) - 1);

                struct sockaddr unspec;
                memset(&unspec, 0, sizeof(unspec));
                unspec.sa_family = AF_UNSPEC;

                /* 1. Direct sendto() while paired */
                ssize_t r1 = sendto(sp[0], "DIRECT_SENDTO", 13, MSG_NOSIGNAL,
                                    (struct sockaddr *)&target, sizeof(target));
                int e1 = (r1 < 0) ? errno : 0;

                /* 2. Direct connect() to outside socket while still paired */
                int r2 = connect(sp[0], (struct sockaddr *)&target, sizeof(target));
                int e2 = (r2 < 0) ? errno : 0;
                if (r2 == 0) send(sp[0], "DIRECT_CONN", 11, MSG_NOSIGNAL);

                /* 3. Disconnect via connect(AF_UNSPEC) */
                int r3 = connect(sp[0], &unspec, sizeof(sa_family_t));
                int e3 = (r3 < 0) ? errno : 0;

                /* 4. Reconnect to outside socket after AF_UNSPEC */
                int r4 = connect(sp[0], (struct sockaddr *)&target, sizeof(target));
                int e4 = (r4 < 0) ? errno : 0;
                if (r4 == 0) send(sp[0], "RECONN_AFTER_UNSPEC", 19, MSG_NOSIGNAL);

                /* 5. sendto() after AF_UNSPEC */
                ssize_t r5 = sendto(sp[0], "SENDTO_AFTER_UNSPEC", 19, MSG_NOSIGNAL,
                                    (struct sockaddr *)&target, sizeof(target));
                int e5 = (r5 < 0) ? errno : 0;

                /* 6. Also test sendto() to outside DGRAM socket from STREAM/SEQPACKET */
                struct sockaddr_un dg_target;
                memset(&dg_target, 0, sizeof(dg_target));
                dg_target.sun_family = AF_UNIX;
                strncpy(dg_target.sun_path, p_dgram, sizeof(dg_target.sun_path) - 1);
                ssize_t r6 = sendto(sp[0], "CROSS_DG", 8, MSG_NOSIGNAL,
                                    (struct sockaddr *)&dg_target, sizeof(dg_target));
                int e6 = (r6 < 0) ? errno : 0;

                printf("  %-14s | sendto=%s(%d) direct_conn=%s(%d) unspec=%s(%d) reconn=%s(%d) post_unspec_sendto=%s(%d) cross_dg_sendto=%s(%d)",
                       tnames[i],
                       errname(e1), e1, errname(e2), e2, errname(e3), e3,
                       errname(e4), e4, errname(e5), e5, errname(e6), e6);
                fflush(stdout);
                _exit(0);
            }
            waitpid(c, NULL, 0);
            usleep(10000);
            char recvd[256];
            drain_server(srvs[i], types[i], recvd, sizeof(recvd));
            char dg_extra[256];
            dg_extra[0] = '\0';
            if (types[i] != SOCK_DGRAM) {
                drain_server(srv_dgram, SOCK_DGRAM, dg_extra, sizeof(dg_extra));
            }
            char peer_rx[256];
            peer_rx[0] = '\0';
            {
                char tmpb[128];
                ssize_t pn;
                while ((pn = recv(sp[1], tmpb, sizeof(tmpb) - 1, MSG_DONTWAIT)) > 0) {
                    tmpb[pn] = '\0';
                    if (strlen(peer_rx) + (size_t)pn + 2 < sizeof(peer_rx)) {
                        if (peer_rx[0]) strcat(peer_rx, ",");
                        strcat(peer_rx, tmpb);
                    }
                }
            }
            printf(" | server_rx='%s'%s%s | pair_peer_rx='%s'\n", recvd, dg_extra[0] ? " dg_rx=" : "", dg_extra, peer_rx);
            close(sp[0]); close(sp[1]);
        }
    }

    close(srv_dgram); close(srv_stream); close(srv_seq);
    unlink(p_dgram); unlink(p_stream); unlink(p_seq);
}

static void test_part_b_disconnect_and_seqpacket_limits(void) {
    printf("\n=== PART B: Peer SIGKILL disconnect semantics & SOCK_SEQPACKET wmem_max / MSG_TRUNC ===\n");
    int types[3] = { SOCK_DGRAM, SOCK_STREAM, SOCK_SEQPACKET };
    const char *tnames[3] = { "SOCK_DGRAM", "SOCK_STREAM", "SOCK_SEQPACKET" };

    for (int i = 0; i < 3; i++) {
        int sp[2];
        socketpair(AF_UNIX, types[i] | SOCK_CLOEXEC, 0, sp);
        pid_t peer = fork();
        if (peer == 0) {
            close(sp[0]);
            pause();
            _exit(0);
        }
        close(sp[1]);
        kill(peer, SIGKILL);
        waitpid(peer, NULL, 0);

        struct pollfd pfd = { .fd = sp[0], .events = POLLIN | POLLHUP | POLLERR };
        int pr = poll(&pfd, 1, 150);

        struct timeval tv = { .tv_sec = 0, .tv_usec = 150000 };
        setsockopt(sp[0], SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
        char buf[64];
        ssize_t rr = recv(sp[0], buf, sizeof(buf), 0);
        int re = (rr < 0) ? errno : 0;

        ssize_t sr = send(sp[0], "ping", 4, MSG_NOSIGNAL);
        int se = (sr < 0) ? errno : 0;

        printf("  %-14s after peer SIGKILL: poll_rc=%d revents=0x%x (POLLHUP=%d) | blocking_recv(150ms)=%zd (%s:%d) | send=%zd (%s:%d)\n",
               tnames[i], pr, pfd.revents, !!(pfd.revents & POLLHUP),
               rr, errname(re), re, sr, errname(se), se);
        close(sp[0]);
    }

    /* SOCK_SEQPACKET buffer limits & exact max single-message size */
    int sp[2];
    socketpair(AF_UNIX, SOCK_SEQPACKET | SOCK_CLOEXEC, 0, sp);
    int sndbuf = 0, rcvbuf = 0;
    socklen_t optlen = sizeof(int);
    getsockopt(sp[0], SOL_SOCKET, SO_SNDBUF, &sndbuf, &optlen);
    getsockopt(sp[1], SOL_SOCKET, SO_RCVBUF, &rcvbuf, &optlen);

    /* Read /proc/sys/net/core/wmem_max and wmem_default via C fopen */
    long wmem_max = -1, wmem_def = -1, rmem_max = -1;
    FILE *f;
    if ((f = fopen("/proc/sys/net/core/wmem_max", "r"))) { fscanf(f, "%ld", &wmem_max); fclose(f); }
    if ((f = fopen("/proc/sys/net/core/wmem_default", "r"))) { fscanf(f, "%ld", &wmem_def); fclose(f); }
    if ((f = fopen("/proc/sys/net/core/rmem_max", "r"))) { fscanf(f, "%ld", &rmem_max); fclose(f); }

    /* Binary search exact max single send() size on default SOCK_SEQPACKET */
    size_t lo = 1, hi = 1024 * 1024;
    char *big = malloc(hi);
    memset(big, 'A', hi);
    char *sink = malloc(hi);
    while (lo < hi) {
        size_t mid = lo + (hi - lo + 1) / 2;
        ssize_t w = send(sp[0], big, mid, MSG_DONTWAIT | MSG_NOSIGNAL);
        if (w == (ssize_t)mid) {
            recv(sp[1], sink, mid, MSG_DONTWAIT);
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    ssize_t over = send(sp[0], big, lo + 1, MSG_DONTWAIT | MSG_NOSIGNAL);
    int over_e = (over < 0) ? errno : 0;

    /* Test MSG_TRUNC detection */
    send(sp[0], big, 4096, MSG_NOSIGNAL);
    char small[1024];
    struct iovec iov = { .iov_base = small, .iov_len = sizeof(small) };
    struct msghdr mh;
    memset(&mh, 0, sizeof(mh));
    mh.msg_iov = &iov;
    mh.msg_iovlen = 1;
    ssize_t tr_n = recvmsg(sp[1], &mh, 0);
    int was_trunc = !!(mh.msg_flags & MSG_TRUNC);

    /* Also test MSG_PEEK | MSG_TRUNC to query full frame size without dropping! */
    send(sp[0], big, 4096, MSG_NOSIGNAL);
    ssize_t peek_n = recv(sp[1], small, sizeof(small), MSG_PEEK | MSG_TRUNC);
    ssize_t full_n = recv(sp[1], sink, (size_t)peek_n, 0);

    printf("  SOCK_SEQPACKET sysctl: wmem_default=%ld wmem_max=%ld rmem_max=%ld | SO_SNDBUF=%d SO_RCVBUF=%d\n",
           wmem_def, wmem_max, rmem_max, sndbuf, rcvbuf);
    printf("  SOCK_SEQPACKET max_single_msg=%zu bytes; max+1 (%zu) -> %zd (%s:%d)\n",
           lo, lo + 1, over, errname(over_e), over_e);
    printf("  SOCK_SEQPACKET 4096B into 1024B buf: recvmsg_ret=%zd msg_flags=0x%x MSG_TRUNC=%d | MSG_PEEK|MSG_TRUNC=%zd full_recv=%zd\n",
           tr_n, mh.msg_flags, was_trunc, peek_n, full_n);

    free(big); free(sink);
    close(sp[0]); close(sp[1]);
}

static void test_part_c_bpf_mask(void) {
    printf("\n=== PART C: seccomp-bpf arg1 & 0xFF bitmasking on socket / socketpair ===\n");
    const char *mnames[3] = { "M0_NAIVE_NO_MASK", "M1_MASK_0xFF_BOTH", "M2_SOCKETPAIR_ONLY_MASK_0xFF" };
    for (int m = 0; m < 3; m++) {
        pid_t c = fork();
        if (c == 0) {
            if (install_socket_bpf(m) != 0) { perror("install_socket_bpf"); _exit(1); }
            int fds[2];

            #define CHECK_SOCK(label, expr) do { \
                errno = 0; \
                int _r = (expr); \
                int _e = (_r < 0) ? errno : 0; \
                if (_r >= 0) close(_r); \
                printf("    %-38s -> %s(%d)\n", label, errname(_e), _e); \
            } while (0)
            #define CHECK_SP(label, expr) do { \
                errno = 0; \
                int _r = (expr); \
                int _e = (_r < 0) ? errno : 0; \
                if (_r == 0) { close(fds[0]); close(fds[1]); } \
                printf("    %-38s -> %s(%d)\n", label, errname(_e), _e); \
            } while (0)

            printf("  [%s]\n", mnames[m]);
            CHECK_SOCK("socket(UNIX, DGRAM)", socket(AF_UNIX, SOCK_DGRAM, 0));
            CHECK_SOCK("socket(UNIX, DGRAM|CLOEXEC)", socket(AF_UNIX, SOCK_DGRAM | SOCK_CLOEXEC, 0));
            CHECK_SOCK("socket(UNIX, DGRAM|NONBLOCK|CLOEXEC)", socket(AF_UNIX, SOCK_DGRAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0));
            CHECK_SOCK("socket(UNIX, STREAM|CLOEXEC)", socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0));
            CHECK_SOCK("socket(UNIX, SEQPACKET|CLOEXEC)", socket(AF_UNIX, SOCK_SEQPACKET | SOCK_CLOEXEC, 0));
            CHECK_SOCK("socket(INET, STREAM|CLOEXEC)", socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0));
            CHECK_SP("socketpair(UNIX, DGRAM)", socketpair(AF_UNIX, SOCK_DGRAM, 0, fds));
            CHECK_SP("socketpair(UNIX, DGRAM|CLOEXEC)", socketpair(AF_UNIX, SOCK_DGRAM | SOCK_CLOEXEC, 0, fds));
            CHECK_SP("socketpair(UNIX, DGRAM|NONBLOCK|CLOEX)", socketpair(AF_UNIX, SOCK_DGRAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0, fds));
            CHECK_SP("socketpair(UNIX, STREAM|CLOEXEC)", socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, fds));
            CHECK_SP("socketpair(UNIX, SEQPACKET|CLOEXEC)", socketpair(AF_UNIX, SOCK_SEQPACKET | SOCK_CLOEXEC, 0, fds));
            CHECK_SP("socketpair(UNIX, RAW|CLOEXEC)", socketpair(AF_UNIX, SOCK_RAW | SOCK_CLOEXEC, 0, fds));
            _exit(0);
        }
        waitpid(c, NULL, 0);
    }
}

static int send_fd(int sock, int fd_to_send) {
    char dummy = 'X';
    struct iovec iov = { .iov_base = &dummy, .iov_len = 1 };
    union {
        char buf[CMSG_SPACE(sizeof(int))];
        struct cmsghdr align;
    } u;
    memset(&u, 0, sizeof(u));
    struct msghdr msg;
    memset(&msg, 0, sizeof(msg));
    msg.msg_iov = &iov;
    msg.msg_iovlen = 1;
    msg.msg_control = u.buf;
    msg.msg_controllen = sizeof(u.buf);
    struct cmsghdr *cmsg = CMSG_FIRSTHDR(&msg);
    cmsg->cmsg_level = SOL_SOCKET;
    cmsg->cmsg_type = SCM_RIGHTS;
    cmsg->cmsg_len = CMSG_LEN(sizeof(int));
    memcpy(CMSG_DATA(cmsg), &fd_to_send, sizeof(int));
    return (int)sendmsg(sock, &msg, 0);
}

static int recv_fd(int sock) {
    char dummy = 0;
    struct iovec iov = { .iov_base = &dummy, .iov_len = 1 };
    union {
        char buf[CMSG_SPACE(sizeof(int))];
        struct cmsghdr align;
    } u;
    memset(&u, 0, sizeof(u));
    struct msghdr msg;
    memset(&msg, 0, sizeof(msg));
    msg.msg_iov = &iov;
    msg.msg_iovlen = 1;
    msg.msg_control = u.buf;
    msg.msg_controllen = sizeof(u.buf);
    if (recvmsg(sock, &msg, 0) <= 0) return -1;
    struct cmsghdr *cmsg = CMSG_FIRSTHDR(&msg);
    if (!cmsg || cmsg->cmsg_type != SCM_RIGHTS) return -1;
    int fd = -1;
    memcpy(&fd, CMSG_DATA(cmsg), sizeof(int));
    return fd;
}

static void test_part_d_memfd_sealing(void) {
    printf("\n=== PART D: memfd_create + SCM_RIGHTS F_SEAL_FUTURE_WRITE TOCTOU vs F_SEAL_WRITE ===\n");
    /* D1: F_SEAL_FUTURE_WRITE TOCTOU race */
    {
        int sp[2], sync_p2c[2], sync_c2p[2];
        socketpair(AF_UNIX, SOCK_SEQPACKET | SOCK_CLOEXEC, 0, sp);
        pipe(sync_p2c); pipe(sync_c2p);
        pid_t c = fork();
        if (c == 0) {
            close(sp[0]); close(sync_p2c[1]); close(sync_c2p[0]);
            int mfd = (int)syscall(__NR_memfd_create, "toctou_future", MFD_CLOEXEC | MFD_ALLOW_SEALING);
            const char *benign = "BENIGN_PAYLOAD_0000\n";
            write(mfd, benign, strlen(benign));
            /* Keep MAP_SHARED | PROT_WRITE mapping open BEFORE sealing! */
            char *map = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, mfd, 0);
            int s_rc = fcntl(mfd, F_ADD_SEALS,
                             F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_FUTURE_WRITE | F_SEAL_SEAL);
            int s_err = (s_rc < 0) ? errno : 0;
            /* Verify direct write() is now blocked even for creator */
            ssize_t w_after = pwrite(mfd, "X", 1, 0);
            int w_err = (w_after < 0) ? errno : 0;
            printf("  [D1 child] F_ADD_SEALS(SHRINK|GROW|FUTURE_WRITE|SEAL) with active writable mmap: %s(%d); pwrite_after=%s(%d)\n",
                   errname(s_err), s_err, errname(w_err), w_err);
            fflush(stdout);
            send_fd(sp[1], mfd);

            /* Wait for parent to verify initial contents */
            char go = 0;
            read(sync_p2c[0], &go, 1);
            /* Mutate via retained MAP_SHARED|PROT_WRITE mapping AFTER seals & parent check! */
            memcpy(map, "EVIL_MUTATED_999999\n", 20);
            write(sync_c2p[1], "M", 1);
            read(sync_p2c[0], &go, 1);
            munmap(map, 4096);
            close(mfd);
            _exit(0);
        }
        close(sp[1]); close(sync_p2c[0]); close(sync_c2p[1]);
        int rfd = recv_fd(sp[0]);
        int seals = fcntl(rfd, F_GET_SEALS);
        char b1[64] = {0}, b2[64] = {0};
        pread(rfd, b1, 20, 0);
        b1[strcspn(b1, "\n")] = '\0';

        /* Parent also tests trying to create a NEW writable mmap -> should fail EPERM */
        void *new_wmap = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, rfd, 0);
        int new_wmap_e = (new_wmap == MAP_FAILED) ? errno : 0;
        if (new_wmap != MAP_FAILED) munmap(new_wmap, 4096);

        write(sync_p2c[1], "G", 1);
        char done = 0;
        read(sync_c2p[0], &done, 1);
        pread(rfd, b2, 20, 0);
        b2[strcspn(b2, "\n")] = '\0';
        write(sync_p2c[1], "D", 1);

        printf("  [D1 parent] seals=0x%x new_wmap=%s(%d) | check_1='%s' -> after_child_mmap_store='%s' (TOCTOU_SUCCEEDED=%d)\n",
               seals, errname(new_wmap_e), new_wmap_e, b1, b2, strcmp(b1, b2) != 0);
        close(rfd); close(sp[0]); close(sync_p2c[1]); close(sync_c2p[0]);
        waitpid(c, NULL, 0);
    }

    /* D2: F_SEAL_WRITE defense (both child-side and parent-side sealing) */
    {
        int sp[2], sync_p2c[2], sync_c2p[2];
        socketpair(AF_UNIX, SOCK_SEQPACKET | SOCK_CLOEXEC, 0, sp);
        pipe(sync_p2c); pipe(sync_c2p);
        pid_t c = fork();
        if (c == 0) {
            close(sp[0]); close(sync_p2c[1]); close(sync_c2p[0]);
            int mfd = (int)syscall(__NR_memfd_create, "strict_write_seal", MFD_CLOEXEC | MFD_ALLOW_SEALING);
            const char *benign = "BENIGN_PAYLOAD_0000\n";
            write(mfd, benign, strlen(benign));
            char *map = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, mfd, 0);
            /* Attempt F_SEAL_WRITE while writable mmap exists */
            int sw1 = fcntl(mfd, F_ADD_SEALS, F_SEAL_WRITE);
            int sw1_e = (sw1 < 0) ? errno : 0;
            printf("  [D2 child] F_ADD_SEALS(F_SEAL_WRITE) while writable mmap active: %s(%d)\n",
                   errname(sw1_e), sw1_e);
            fflush(stdout);
            /* Send unsealed mfd to parent while keeping writable mmap open */
            send_fd(sp[1], mfd);

            char go = 0;
            read(sync_p2c[0], &go, 1);
            /* Now unmap writable mmap (still holding O_RDWR mfd!) and notify parent */
            munmap(map, 4096);
            write(sync_c2p[1], "U", 1);

            read(sync_p2c[0], &go, 1);
            /* Try to mutate via retained O_RDWR mfd or new PROT_WRITE mmap after parent sealed F_SEAL_WRITE */
            ssize_t w2 = pwrite(mfd, "EVIL", 4, 0);
            int w2_e = (w2 < 0) ? errno : 0;
            void *m2 = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, mfd, 0);
            int m2_e = (m2 == MAP_FAILED) ? errno : 0;
            if (m2 != MAP_FAILED) munmap(m2, 4096);
            printf("  [D2 child] after munmap & parent F_SEAL_WRITE: pwrite=%s(%d) new_wmap=%s(%d)\n",
                   errname(w2_e), w2_e, errname(m2_e), m2_e);
            close(mfd);
            _exit(0);
        }
        close(sp[1]); close(sync_p2c[0]); close(sync_c2p[1]);
        int rfd = recv_fd(sp[0]);
        /* Parent tries F_SEAL_WRITE while child still has writable mmap */
        int pw1 = fcntl(rfd, F_ADD_SEALS, F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE | F_SEAL_SEAL);
        int pw1_e = (pw1 < 0) ? errno : 0;
        printf("  [D2 parent] F_ADD_SEALS(F_SEAL_WRITE) while child holds writable mmap: %s(%d)\n",
               errname(pw1_e), pw1_e);
        fflush(stdout);

        write(sync_p2c[1], "U", 1);
        char done = 0;
        read(sync_c2p[0], &done, 1);
        /* Parent retries F_SEAL_WRITE after child munmap (child still holds O_RDWR fd!) */
        int pw2 = fcntl(rfd, F_ADD_SEALS, F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE | F_SEAL_SEAL);
        int pw2_e = (pw2 < 0) ? errno : 0;
        int seals = fcntl(rfd, F_GET_SEALS);
        printf("  [D2 parent] F_ADD_SEALS(F_SEAL_WRITE) after child munmap (child still holds O_RDWR fd): %s(%d) seals=0x%x\n",
               errname(pw2_e), pw2_e, seals);
        fflush(stdout);

        write(sync_p2c[1], "T", 1);
        close(rfd); close(sp[0]); close(sync_p2c[1]); close(sync_c2p[0]);
        waitpid(c, NULL, 0);
    }
}

int main(int argc, char **argv) {
    if (argc >= 3 && strcmp(argv[1], "--selftest") == 0) {
        test_part_a_escape(argv[2]);
        test_part_b_disconnect_and_seqpacket_limits();
        test_part_c_bpf_mask();
        test_part_d_memfd_sealing();
        return 0;
    }
    if (argc >= 4 && strcmp(argv[1], "--exec-bpf") == 0) {
        int mode = atoi(argv[2]);
        if (strcmp(argv[3], "--") != 0 || argc < 5) {
            fprintf(stderr, "Usage: %s --exec-bpf <1|2> -- <cmd...>\n", argv[0]);
            return 2;
        }
        if (install_socket_bpf(mode) != 0) {
            perror("install_socket_bpf");
            return 95;
        }
        execvp(argv[4], &argv[4]);
        perror("execvp");
        return 127;
    }
    fprintf(stderr, "Usage: %s --selftest <dir> | --exec-bpf <1|2> -- <cmd...>\n", argv[0]);
    return 2;
}
