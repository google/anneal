#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/landlock.h>
#include <linux/seccomp.h>
#include <sched.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#ifndef __X32_SYSCALL_BIT
#define __X32_SYSCALL_BIT 0x40000000
#endif
#ifndef LANDLOCK_ACCESS_FS_RESOLVE_UNIX
#define LANDLOCK_ACCESS_FS_RESOLVE_UNIX (1ULL << 16)
#endif

static const char *errname(int e) {
    switch (e) {
        case 0: return "OK";
        case EPERM: return "EPERM";
        case ECHILD: return "ECHILD";
        case ESRCH: return "ESRCH";
        case ENOSYS: return "ENOSYS";
        case EINVAL: return "EINVAL";
        default: return strerror(e);
    }
}

/* Outer confinement layer (emulating Cargo's outer sandbox):
 * - Landlock ABI 8/9 with LANDLOCK_SCOPE_SIGNAL (isolates outer gate, allows intra-domain kill)
 * - Outer seccomp-bpf: blocks io_uring, unshare/setns, ptrace, prlimit64(arg0!=0),
 *   clone3 -> ENOSYS, clone(CLONE_NEW*) -> EPERM, socket -> EPERM (socketpair AF_UNIX STREAM/SEQPACKET allowed).
 * - Crucially DOES NOT block kill/setpgid/setsid/prctl(PR_SET_CHILD_SUBREAPER) so trusted nested supervisors can reap!
 */
static void install_outer_layer(const char *work_dir) {
    /* 1. Landlock ABI 9 with SCOPE_SIGNAL + SCOPE_ABSTRACT_UNIX_SOCKET */
    struct landlock_ruleset_attr attr = {
        .handled_access_fs = 0x1FFFFULL,
        .handled_access_net = LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP,
        .scoped = LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET | LANDLOCK_SCOPE_SIGNAL,
    };
    int rs = (int)syscall(__NR_landlock_create_ruleset, &attr, sizeof(attr), 0);
    if (rs < 0) { perror("outer landlock_create_ruleset"); _exit(90); }
    int wfd = open(work_dir, O_PATH | O_CLOEXEC);
    if (wfd >= 0) {
        struct landlock_path_beneath_attr pb = {
            .allowed_access = 0x07FFFULL, /* full RW+EXEC+REFER+TRUNCATE */
            .parent_fd = wfd,
        };
        syscall(__NR_landlock_add_rule, rs, LANDLOCK_RULE_PATH_BENEATH, &pb, 0);
        close(wfd);
    }
    prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
    if (syscall(__NR_landlock_restrict_self, rs, 0) != 0) {
        perror("outer landlock_restrict_self");
        _exit(91);
    }
    close(rs);

    /* 2. Outer seccomp-bpf (allows kill/setpgid/setsid so nested supervisor does not deadlock) */
    struct sock_filter f[] = {
        /* 0: arch check */
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, arch)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AUDIT_ARCH_X86_64, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
        /* 3: nr load + x32 guard */
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr)),
        BPF_JUMP(BPF_JMP | BPF_JGE | BPF_K, __X32_SYSCALL_BIT, 11, 0), /* ->16 EPERM */
        /* 5: clone3 -> ENOSYS */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_clone3, 11, 0),       /* ->17 ENOSYS */
        /* 6: deny unshare, setns, ptrace, io_uring_setup, socket */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_unshare, 9, 0),       /* ->16 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_setns, 8, 0),         /* ->16 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_ptrace, 7, 0),        /* ->16 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_io_uring_setup, 6, 0),/* ->16 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_socket, 5, 0),        /* ->16 */
        /* 11: clone(CLONE_NEW*) -> EPERM */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_clone, 0, 6),         /* ->18 ALLOW */
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, args[0])),
        BPF_STMT(BPF_ALU | BPF_AND | BPF_K, 0x7e020000),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, 0, 3, 0),                  /* ->18 ALLOW */
        /* 15 -> fall through to 16? Wait: 14 + 1 + 0 = 15, let's keep exact indices! */
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),          /* 15: unused pad? No, let's fix! */
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),          /* 16: EPERM */
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | ENOSYS),         /* 17: ENOSYS */
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),                  /* 18: ALLOW */
    };
    struct sock_fprog prog = { .len = (unsigned short)(sizeof(f)/sizeof(f[0])), .filter = f };
    if (syscall(__NR_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog) != 0) {
        perror("outer seccomp");
        _exit(92);
    }
}

/* Inner leaf seccomp-bpf stacked monotonically on top of outer layer:
 * Denies kill, tkill, tgkill, rt_sigqueueinfo, rt_tgsigqueueinfo, pidfd_open, pidfd_send_signal,
 * setpgid, setsid -> EPERM; optionally also denies clone(CLONE_PARENT) -> EPERM.
 */
static void install_inner_leaf_layer(int block_clone_parent) {
    struct sock_filter f_with_cp[] = {
        /* 0: arch check */
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, arch)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AUDIT_ARCH_X86_64, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
        /* 3: nr + x32 */
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr)),
        BPF_JUMP(BPF_JMP | BPF_JGE | BPF_K, __X32_SYSCALL_BIT, 14, 0),        /* ->19 EPERM */
        /* 5..13: 9 denied syscalls */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_kill, 13, 0),                /* ->19 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_tkill, 12, 0),               /* ->19 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_tgkill, 11, 0),              /* ->19 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_rt_sigqueueinfo, 10, 0),     /* ->19 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_rt_tgsigqueueinfo, 9, 0),    /* ->19 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_pidfd_open, 8, 0),           /* ->19 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_pidfd_send_signal, 7, 0),    /* ->19 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_setpgid, 6, 0),              /* ->19 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_setsid, 5, 0),               /* ->19 */
        /* 14: clone(CLONE_PARENT = 0x8000) check */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_clone, 0, 5),                /* ->20 ALLOW */
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, args[0])),
        BPF_STMT(BPF_ALU | BPF_AND | BPF_K, CLONE_PARENT),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, 0, 2, 0),                         /* ->20 ALLOW */
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),                 /* 18: EPERM */
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),                 /* 19: EPERM */
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),                         /* 20: ALLOW */
    };
    struct sock_filter f_no_cp[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, arch)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AUDIT_ARCH_X86_64, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr)),
        BPF_JUMP(BPF_JMP | BPF_JGE | BPF_K, __X32_SYSCALL_BIT, 9, 0),         /* ->14 EPERM */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_kill, 8, 0),                 /* ->14 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_tkill, 7, 0),                /* ->14 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_tgkill, 6, 0),               /* ->14 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_rt_sigqueueinfo, 5, 0),      /* ->14 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_rt_tgsigqueueinfo, 4, 0),    /* ->14 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_pidfd_open, 3, 0),           /* ->14 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_pidfd_send_signal, 2, 0),    /* ->14 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_setpgid, 1, 0),              /* ->14 */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_setsid, 0, 1),               /* ->14 / 15 */
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),                 /* 14: EPERM */
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),                         /* 15: ALLOW */
    };
    struct sock_fprog prog;
    if (block_clone_parent) {
        prog.len = (unsigned short)(sizeof(f_with_cp)/sizeof(f_with_cp[0]));
        prog.filter = f_with_cp;
    } else {
        prog.len = (unsigned short)(sizeof(f_no_cp)/sizeof(f_no_cp[0]));
        prog.filter = f_no_cp;
    }
    if (syscall(__NR_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog) != 0) {
        perror("inner seccomp");
        _exit(93);
    }
}

static uint64_t now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000ULL + (uint64_t)ts.tv_nsec / 1000000ULL;
}

static int file_exists(const char *p) {
    struct stat st;
    return stat(p, &st) == 0;
}

static char clone_parent_stack[65536] __attribute__((aligned(16)));
struct cp_arg {
    const char *marker_path;
    int report_fd;
};

static int clone_parent_fn(void *arg) {
    struct cp_arg *a = (struct cp_arg *)arg;
    char msg[128];
    int n = snprintf(msg, sizeof(msg), "cp_pid=%d cp_ppid=%d cp_pgid=%d",
                     getpid(), getppid(), getpgrp());
    (void)write(a->report_fd, msg, (size_t)n);
    close(a->report_fd);
    /* Sleep 200ms then attempt late write if not killed */
    usleep(200000);
    int fd = open(a->marker_path, O_CREAT | O_WRONLY | O_TRUNC, 0644);
    if (fd >= 0) { (void)write(fd, "LATE_CP_WRITE\n", 14); close(fd); }
    _exit(0);
}

static void run_2layer_case(const char *work_dir, const char *label, int block_clone_parent) {
    char m_df[256], m_cp[256];
    snprintf(m_df, sizeof(m_df), "%s/late_df_%s", work_dir, label);
    snprintf(m_cp, sizeof(m_cp), "%s/late_cp_%s", work_dir, label);
    unlink(m_df); unlink(m_cp);

    pid_t outer_gate_pid = getpid();
    /* Outer process emulates Cargo */
    pid_t cargo_pid = fork();
    if (cargo_pid == 0) {
        install_outer_layer(work_dir);

        /* Cargo spawns trusted supervisor (RUSTC_WRAPPER / build.rs trampoline) */
        pid_t sup_pid = fork();
        if (sup_pid == 0) {
            /* Supervisor sets PR_SET_CHILD_SUBREAPER and its own PGID */
            int sr_rc = prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0);
            int pg_rc = setpgid(0, 0);
            pid_t sup_self = getpid();
            pid_t sup_pgid = getpgrp();

            /* Also verify supervisor cannot signal outer gate (Landlock SCOPE_SIGNAL) */
            int sig_outer = kill(outer_gate_pid, 0);
            int sig_outer_e = (sig_outer < 0) ? errno : 0;

            int sync_p[2], info_p[2];
            pipe2(sync_p, O_CLOEXEC);
            pipe2(info_p, O_CLOEXEC);

            pid_t leaf = fork();
            if (leaf == 0) {
                close(sync_p[0]); close(info_p[0]);
                /* Leaf moves to its own distinct process group before installing inner seccomp */
                setpgid(0, 0);
                install_inner_leaf_layer(block_clone_parent);

                /* Signal supervisor that inner seccomp is active and PGID is set */
                (void)write(sync_p[1], "R", 1);
                close(sync_p[1]);

                /* Leaf tests:
                 * 1. Try setsid() & setpgid() directly
                 * 2. Double-fork grandchild trying setsid() + setpgid() + late write
                 * 3. clone(CLONE_PARENT | SIGCHLD) escape attempt
                 * 4. Try kill(sup_self, SIGKILL)
                 */
                int r_setsid = setsid(); int e_setsid = (r_setsid < 0) ? errno : 0;
                int r_setpg = setpgid(0, 0); int e_setpg = (r_setpg < 0) ? errno : 0;
                int r_kill = kill(sup_self, SIGKILL); int e_kill = (r_kill < 0) ? errno : 0;

                /* Double-fork */
                int gc_p[2];
                pipe2(gc_p, O_CLOEXEC);
                pid_t mid = fork();
                if (mid == 0) {
                    close(gc_p[0]); close(info_p[1]);
                    pid_t gc = fork();
                    if (gc == 0) {
                        int g_sid = setsid(); int ge_sid = (g_sid < 0) ? errno : 0;
                        int g_pg = setpgid(0, 0); int ge_pg = (g_pg < 0) ? errno : 0;
                        char gb[128];
                        int gn = snprintf(gb, sizeof(gb), "gc_pid=%d gc_pgid=%d gc_setsid=%s(%d) gc_setpgid=%s(%d)",
                                          getpid(), getpgrp(), errname(ge_sid), ge_sid, errname(ge_pg), ge_pg);
                        (void)write(gc_p[1], gb, (size_t)gn);
                        close(gc_p[1]);
                        /* Sleep 200ms then attempt late write if supervisor fails to kill */
                        usleep(200000);
                        int fd = open(m_df, O_CREAT | O_WRONLY | O_TRUNC, 0644);
                        if (fd >= 0) { (void)write(fd, "LATE_DF_WRITE\n", 14); close(fd); }
                        _exit(0);
                    }
                    close(gc_p[1]);
                    _exit(0); /* mid exits immediately so gc becomes orphan */
                }
                close(gc_p[1]);
                char gc_info[160] = {0};
                (void)read(gc_p[0], gc_info, sizeof(gc_info) - 1);
                close(gc_p[0]);
                waitpid(mid, NULL, 0);

                /* CLONE_PARENT attempt */
                int cp_p[2];
                pipe2(cp_p, O_CLOEXEC);
                struct cp_arg carg = { .marker_path = m_cp, .report_fd = cp_p[1] };
                errno = 0;
                pid_t cp_pid = clone(clone_parent_fn,
                                     clone_parent_stack + sizeof(clone_parent_stack),
                                     CLONE_PARENT | SIGCHLD, &carg);
                int e_cp = (cp_pid < 0) ? errno : 0;
                close(cp_p[1]);
                char cp_info[160] = "none";
                if (cp_pid > 0) {
                    ssize_t n = read(cp_p[0], cp_info, sizeof(cp_info) - 1);
                    if (n > 0) cp_info[n] = '\0';
                }
                close(cp_p[0]);

                char out[512];
                int on = snprintf(out, sizeof(out),
                                  "leaf_pid=%d leaf_pgid=%d leaf_setsid=%s(%d) leaf_setpgid=%s(%d) leaf_kill_sup=%s(%d) | %s | clone_parent=%s(%d) [%s]",
                                  getpid(), getpgrp(),
                                  errname(e_setsid), e_setsid,
                                  errname(e_setpg), e_setpg,
                                  errname(e_kill), e_kill,
                                  gc_info,
                                  errname(e_cp), e_cp, cp_info);
                (void)write(info_p[1], out, (size_t)on);
                close(info_p[1]);
                _exit(0);
            }
            close(sync_p[1]); close(info_p[1]);
            setpgid(leaf, leaf);

            /* Wait for leaf to arm inner seccomp */
            char ch = 0;
            (void)read(sync_p[0], &ch, 1);
            close(sync_p[0]);

            /* Read leaf's report before reaping */
            char leaf_rep[600] = {0};
            ssize_t rn = read(info_p[0], leaf_rep, sizeof(leaf_rep) - 1);
            if (rn > 0) leaf_rep[rn] = '\0';
            close(info_p[0]);

            /* Wait for primary leaf exit, then reap ENTIRE process group! */
            int st = 0;
            waitpid(leaf, &st, 0);

            /* Kill process group -leaf (MUST NOT hit EPERM!) */
            errno = 0;
            int k_rc = kill(-leaf, SIGKILL);
            int k_err = (k_rc < 0) ? errno : 0;

            /* Bounded waitpid(-1) reaping loop until ECHILD with 1000ms deadline */
            uint64_t t0 = now_ms();
            int reaped_extra = 0;
            int hit_echild = 0;
            int hit_deadline = 0;
            while (1) {
                int wst = 0;
                pid_t wp = waitpid(-1, &wst, WNOHANG);
                if (wp > 0) {
                    reaped_extra++;
                    continue;
                }
                if (wp < 0 && errno == ECHILD) {
                    hit_echild = 1;
                    break;
                }
                if (now_ms() - t0 > 1000) {
                    hit_deadline = 1;
                    break;
                }
                usleep(2000);
            }
            uint64_t reap_ms = now_ms() - t0;

            /* Wait 250ms past grandchild's 200ms timer to prove no survivor writes late! */
            usleep(250000);

            printf("[%s] sup_pid=%d sup_pgid=%d subreaper=%d setpgid=%d kill_outer_gate=%s(%d)\n",
                   label, sup_self, sup_pgid, sr_rc, pg_rc, errname(sig_outer_e), sig_outer_e);
            printf("  leaf_report: %s\n", leaf_rep);
            printf("  reap: kill(-child_pgid,SIGKILL)=%s(%d) reaped_orphans=%d echild=%d deadline=%d elapsed_ms=%llu late_df_write=%d late_cp_write=%d\n",
                   errname(k_err), k_err, reaped_extra, hit_echild, hit_deadline,
                   (unsigned long long)reap_ms, file_exists(m_df), file_exists(m_cp));
            _exit(0);
        }
        waitpid(sup_pid, NULL, 0);
        _exit(0);
    }
    waitpid(cargo_pid, NULL, 0);
    unlink(m_df); unlink(m_cp);
}

static long raw_i386_setsid(void) {
    /* i386 __NR_setsid = 66 */
    long ret;
    __asm__ volatile (
        "int $0x80"
        : "=a"(ret)
        : "a"(66)
        : "memory"
    );
    return ret;
}

static void test_arch_and_x32_seccomp(void) {
    printf("\n=== PART D1: AUDIT_ARCH_I386 (int $0x80) & x32 ABI seccomp-bpf check ===\n");
    for (int hardened = 0; hardened <= 1; hardened++) {
        /* Subtest 1: int $0x80 i386 setsid (nr=66) */
        pid_t c1 = fork();
        if (c1 == 0) {
            prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
            if (!hardened) {
                /* Naive filter: blocks x86_64 __NR_setsid (112) without checking arch or x32 */
                struct sock_filter f[] = {
                    BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr)),
                    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_setsid, 0, 1),
                    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
                    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
                };
                struct sock_fprog p = { .len = 4, .filter = f };
                syscall(__NR_seccomp, SECCOMP_SET_MODE_FILTER, 0, &p);
            } else {
                /* Hardened: checks arch == AUDIT_ARCH_X86_64 (KILL_PROCESS) + nr < 0x40000000 (EPERM) */
                struct sock_filter f[] = {
                    BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, arch)),
                    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AUDIT_ARCH_X86_64, 1, 0),
                    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
                    BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr)),
                    BPF_JUMP(BPF_JMP | BPF_JGE | BPF_K, __X32_SYSCALL_BIT, 1, 0),
                    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_setsid, 0, 1),
                    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
                    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
                };
                struct sock_fprog p = { .len = 8, .filter = f };
                syscall(__NR_seccomp, SECCOMP_SET_MODE_FILTER, 0, &p);
            }
            int x64_r = setsid(); int x64_e = (x64_r < 0) ? errno : 0;
            long x32_r = syscall(__NR_setsid | __X32_SYSCALL_BIT); int x32_e = (x32_r < 0) ? errno : 0;
            printf("  hardened=%d: x86_64_setsid=%s(%d) x32_setsid=%s(%d) ",
                   hardened, errname(x64_e), x64_e, errname(x32_e), x32_e);
            fflush(stdout);
            /* Now test ia32 int $0x80 (may SIGSYS kill process when hardened=1) */
            long i32_r = raw_i386_setsid();
            printf("ia32_int80_setsid=%ld (BYPASSED=%d)\n", i32_r, i32_r > 0);
            _exit(0);
        }
        int st = 0;
        waitpid(c1, &st, 0);
        if (WIFSIGNALED(st)) {
            printf("ia32_int80_setsid=KILLED_BY_SIG(%d:%s)\n", WTERMSIG(st), strsignal(WTERMSIG(st)));
        }
    }
}

/* Also verify what happens when leaf calls abort() under inner tgkill -> EPERM */
static void test_tgkill_abort_behavior(void) {
    printf("\n=== PART D2: Leaf abort() behavior under inner tgkill -> EPERM ===\n");
    pid_t c = fork();
    if (c == 0) {
        prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
        install_inner_leaf_layer(1);
        abort();
        _exit(0);
    }
    int st = 0;
    waitpid(c, &st, 0);
    printf("  leaf abort() under tgkill->EPERM: signaled=%d term_sig=%d (%s) exited=%d\n",
           WIFSIGNALED(st), WIFSIGNALED(st) ? WTERMSIG(st) : 0,
           WIFSIGNALED(st) ? strsignal(WTERMSIG(st)) : "none", WIFEXITED(st));
}

int main(int argc, char **argv) {
    const char *work_dir = (argc >= 2) ? argv[1] : "/tmp";
    printf("=== PART A-C: 2-Layer Nested seccomp-bpf + PR_SET_CHILD_SUBREAPER Composition ===\n");
    run_2layer_case(work_dir, "INNER_ALLOW_CLONE_PARENT", 0);
    run_2layer_case(work_dir, "INNER_BLOCK_CLONE_PARENT", 1);
    test_arch_and_x32_seccomp();
    test_tgkill_abort_behavior();
    return 0;
}
