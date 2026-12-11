#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/io_uring.h>
#include <linux/kcmp.h>
#include <linux/landlock.h>
#include <linux/seccomp.h>
#include <mqueue.h>
#include <pty.h>
#include <sched.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/ipc.h>
#include <sys/mman.h>
#include <sys/msg.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/sem.h>
#include <sys/shm.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <termios.h>
#include <unistd.h>

#ifndef LANDLOCK_CREATE_RULESET_VERSION
#define LANDLOCK_CREATE_RULESET_VERSION (1U << 0)
#endif
#ifndef F_SETOWN_EX
#define F_SETOWN_EX 15
#define F_OWNER_PID 1
struct f_owner_ex { int type; pid_t pid; };
#endif
#ifndef F_SETSIG
#define F_SETSIG 10
#endif

static volatile sig_atomic_t g_sigusr1_cnt = 0;
static volatile sig_atomic_t g_sigusr2_cnt = 0;
static volatile sig_atomic_t g_sigio_cnt = 0;

static void on_sig(int sig) {
    if (sig == SIGUSR1) g_sigusr1_cnt++;
    else if (sig == SIGUSR2) g_sigusr2_cnt++;
    else if (sig == SIGIO) g_sigio_cnt++;
}

static void read_sysctl(const char *path, char *buf, size_t n) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) {
        snprintf(buf, n, "ERR(%d:%s)", errno, strerror(errno));
        return;
    }
    ssize_t r = read(fd, buf, n - 1);
    close(fd);
    if (r < 0) {
        snprintf(buf, n, "ERR(%d:%s)", errno, strerror(errno));
        return;
    }
    buf[r] = '\0';
    while (r > 0 && (buf[r - 1] == '\n' || buf[r - 1] == '\r')) buf[--r] = '\0';
}

static int ll_apply(int abi_level, int allow_proc_ro, int allow_tmp_rw) {
    const uint64_t fs_abi5 =
        LANDLOCK_ACCESS_FS_EXECUTE | LANDLOCK_ACCESS_FS_WRITE_FILE |
        LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR |
        LANDLOCK_ACCESS_FS_REMOVE_DIR | LANDLOCK_ACCESS_FS_REMOVE_FILE |
        LANDLOCK_ACCESS_FS_MAKE_CHAR | LANDLOCK_ACCESS_FS_MAKE_DIR |
        LANDLOCK_ACCESS_FS_MAKE_REG | LANDLOCK_ACCESS_FS_MAKE_SOCK |
        LANDLOCK_ACCESS_FS_MAKE_FIFO | LANDLOCK_ACCESS_FS_MAKE_BLOCK |
        LANDLOCK_ACCESS_FS_MAKE_SYM | LANDLOCK_ACCESS_FS_REFER |
        LANDLOCK_ACCESS_FS_TRUNCATE | LANDLOCK_ACCESS_FS_IOCTL_DEV;

    struct landlock_ruleset_attr attr;
    memset(&attr, 0, sizeof(attr));
    attr.handled_access_fs = fs_abi5;
    attr.handled_access_net = LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP;
    if (abi_level >= 6) {
        attr.scoped = LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET | LANDLOCK_SCOPE_SIGNAL;
    }
    int rs = (int)syscall(SYS_landlock_create_ruleset, &attr, sizeof(attr), 0);
    if (rs < 0) return -1;

    if (allow_proc_ro) {
        int pfd = open("/proc", O_PATH | O_CLOEXEC);
        if (pfd >= 0) {
            struct landlock_path_beneath_attr pb = {
                .allowed_access = LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR,
                .parent_fd = pfd,
            };
            syscall(SYS_landlock_add_rule, rs, LANDLOCK_RULE_PATH_BENEATH, &pb, 0);
            close(pfd);
        }
    }
    if (allow_tmp_rw) {
        int tfd = open("/tmp", O_PATH | O_CLOEXEC);
        if (tfd >= 0) {
            struct landlock_path_beneath_attr pb = {
                .allowed_access = fs_abi5,
                .parent_fd = tfd,
            };
            syscall(SYS_landlock_add_rule, rs, LANDLOCK_RULE_PATH_BENEATH, &pb, 0);
            close(tfd);
        }
    }
    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) { close(rs); return -1; }
    int rc = (int)syscall(SYS_landlock_restrict_self, rs, 0);
    close(rs);
    return rc;
}

static int install_hardened_seccomp(void) {
#if defined(__x86_64__)
    const uint32_t expected_arch = AUDIT_ARCH_X86_64;
    const uint32_t x32_guard = 0x40000000u;
#elif defined(__aarch64__)
    const uint32_t expected_arch = AUDIT_ARCH_AARCH64;
    const uint32_t x32_guard = 0xffffffffu;
#else
#error "Unsupported architecture"
#endif
    struct sock_filter f[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, arch)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, expected_arch, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr)),
        BPF_JUMP(BPF_JMP | BPF_JGE | BPF_K, x32_guard, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),

        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_kill, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_tkill, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_tgkill, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_rt_sigqueueinfo, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_rt_tgsigqueueinfo, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_pidfd_open, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_pidfd_send_signal, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_pidfd_getfd, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_process_vm_readv, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_process_vm_writev, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_process_madvise, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_process_mrelease, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_kcmp, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_userfaultfd, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_shmget, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_msgget, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_semget, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_mq_open, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_io_uring_setup, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),

        /* prlimit64: deny if arg0 (pid) != 0 OR arg2 (new_limit) != NULL */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_prlimit64, 0, 10),
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, args[0])),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, 0, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, args[2])),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, 0, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)(offsetof(struct seccomp_data, args[2]) + 4)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, 0, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),

        /* ioctl: deny TIOCSTI, TIOCLINUX, FIOSETOWN, SIOCSPGRP, FIOASYNC */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_ioctl, 0, 12),
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, args[1])),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, TIOCSTI, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, TIOCLINUX, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, FIOSETOWN, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SIOCSPGRP, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, FIOASYNC, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),

        /* fcntl: deny F_SETOWN, F_SETOWN_EX, F_SETSIG, and F_SETFL with O_ASYNC */
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_fcntl, 0, 12),
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, args[1])),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, F_SETOWN, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, F_SETOWN_EX, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, F_SETSIG, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, F_SETFL, 0, 3),
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, args[2])),
        BPF_JUMP(BPF_JMP | BPF_JSET | BPF_K, O_ASYNC, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),

        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
    };
    struct sock_fprog prog = {
        .len = (unsigned short)(sizeof(f) / sizeof(f[0])),
        .filter = f,
    };
    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) return -1;
    return (int)syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog);
}

static const char *fmt_rc(long rc, int err, char *buf, size_t n) {
    if (rc >= 0) snprintf(buf, n, "OK(%ld)", rc);
    else snprintf(buf, n, "ERR(%d:%s)", err, strerror(err));
    return buf;
}

static void run_syscall_matrix_mode(const char *label, int mode, int target_dumpable) {
    printf("\n--- Syscall Matrix: %s (target_dumpable=%d) ---\n", label, target_dumpable);

    int ctrl_in[2], ctrl_out[2], sh_pipe[2], sh_sock[2];
    int pty_m = -1, pty_s = -1;
    if (pipe(ctrl_in) != 0 || pipe(ctrl_out) != 0 || pipe(sh_pipe) != 0 ||
        socketpair(AF_UNIX, SOCK_STREAM, 0, sh_sock) != 0) {
        perror("pipe/socketpair"); return;
    }
    if (openpty(&pty_m, &pty_s, NULL, NULL, NULL) != 0) {
        pty_m = pty_s = -1;
    }

    pid_t target = fork();
    if (target == 0) {
        close(ctrl_in[1]); close(ctrl_out[0]);
        signal(SIGUSR1, on_sig);
        signal(SIGUSR2, on_sig);
        signal(SIGIO, on_sig);
        prctl(PR_SET_DUMPABLE, target_dumpable, 0, 0, 0);
        char ready = '1';
        (void)!write(ctrl_out[1], &ready, 1);
        char cmd = 0;
        while (read(ctrl_in[0], &cmd, 1) == 1) {
            if (cmd == 'W') {
                char x = 'x';
                (void)!write(sh_sock[0], &x, 1);
            } else if (cmd == 'Q') {
                break;
            }
        }
        struct rlimit rl;
        getrlimit(RLIMIT_NOFILE, &rl);
        char rep[128];
        int n = snprintf(rep, sizeof(rep), "u1=%d u2=%d sigio=%d target_nofile_cur=%llu",
                         (int)g_sigusr1_cnt, (int)g_sigusr2_cnt, (int)g_sigio_cnt,
                         (unsigned long long)rl.rlim_cur);
        (void)!write(ctrl_out[1], rep, (size_t)n);
        _exit(0);
    }
    close(ctrl_in[0]); close(ctrl_out[1]);
    char ready = 0;
    (void)!read(ctrl_out[0], &ready, 1);

    pid_t attacker = fork();
    if (attacker == 0) {
        if (mode == 1) {
            if (ll_apply(5, 1, 1) != 0) { perror("ll_apply 5"); _exit(92); }
        } else if (mode == 2) {
            if (ll_apply(6, 1, 1) != 0) { perror("ll_apply 6"); _exit(92); }
        } else if (mode == 3) {
            if (ll_apply(6, 1, 1) != 0) { perror("ll_apply 6"); _exit(92); }
            if (install_hardened_seccomp() != 0) { perror("seccomp"); _exit(93); }
        }

        char b[64];
        long rc;

        rc = syscall(SYS_kill, target, SIGUSR1);
        printf("  kill(target, SIGUSR1)               = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        rc = syscall(SYS_tkill, target, SIGUSR1);
        printf("  tkill(target, SIGUSR1)              = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        rc = syscall(SYS_tgkill, target, target, SIGUSR1);
        printf("  tgkill(target, target, SIGUSR1)     = %s\n", fmt_rc(rc, errno, b, sizeof(b)));

        siginfo_t si;
        memset(&si, 0, sizeof(si));
        si.si_code = SI_QUEUE;
        si.si_pid = getpid();
        si.si_uid = getuid();
        rc = syscall(SYS_rt_sigqueueinfo, target, SIGUSR1, &si);
        printf("  rt_sigqueueinfo(target, SIGUSR1)    = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        rc = syscall(SYS_rt_tgsigqueueinfo, target, target, SIGUSR1, &si);
        printf("  rt_tgsigqueueinfo(target, SIGUSR1)  = %s\n", fmt_rc(rc, errno, b, sizeof(b)));

        long pfd = syscall(SYS_pidfd_open, target, 0);
        printf("  pidfd_open(target)                  = %s\n", fmt_rc(pfd, errno, b, sizeof(b)));
        if (pfd >= 0) {
            rc = syscall(SYS_pidfd_send_signal, (int)pfd, SIGUSR1, NULL, 0);
            printf("  pidfd_send_signal(pfd, SIGUSR1)     = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
            rc = syscall(SYS_pidfd_getfd, (int)pfd, 1, 0);
            printf("  pidfd_getfd(pfd, 1)                 = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
            if (rc >= 0) close((int)rc);
        } else {
            printf("  pidfd_send_signal / pidfd_getfd     = SKIPPED(pidfd_open failed)\n");
        }

        rc = fcntl(sh_pipe[0], F_SETOWN, target);
        printf("  fcntl(sh_pipe[0], F_SETOWN, target) = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        int fl = fcntl(sh_pipe[0], F_GETFL, 0);
        rc = fcntl(sh_pipe[0], F_SETFL, (fl >= 0 ? fl : 0) | O_ASYNC);
        printf("  fcntl(sh_pipe[0], F_SETFL|O_ASYNC)  = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        (void)!write(sh_pipe[1], "A", 1);

        struct f_owner_ex fex = { .type = F_OWNER_PID, .pid = target };
        rc = fcntl(sh_pipe[0], F_SETOWN_EX, &fex);
        printf("  fcntl(sh_pipe[0], F_SETOWN_EX)      = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        rc = fcntl(sh_pipe[0], F_SETSIG, SIGUSR2);
        printf("  fcntl(sh_pipe[0], F_SETSIG, USR2)   = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        (void)!write(sh_pipe[1], "B", 1);

        int tpid = (int)target;
        int one = 1;
        rc = ioctl(sh_sock[0], FIOSETOWN, &tpid);
        printf("  ioctl(sh_sock[0], FIOSETOWN)        = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        rc = ioctl(sh_sock[0], SIOCSPGRP, &tpid);
        printf("  ioctl(sh_sock[0], SIOCSPGRP)        = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        rc = ioctl(sh_sock[0], FIOASYNC, &one);
        printf("  ioctl(sh_sock[0], FIOASYNC, 1)      = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        (void)!write(sh_sock[1], "C", 1);

        if (pty_s >= 0) {
            char ch = 'Z';
            rc = ioctl(pty_s, TIOCSTI, &ch);
            printf("  ioctl(pty, TIOCSTI)                 = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
            char sub = 2;
            rc = ioctl(pty_s, TIOCLINUX, &sub);
            printf("  ioctl(pty, TIOCLINUX)               = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        }

        struct rlimit tiny = { .rlim_cur = 64, .rlim_max = 64 };
        rc = syscall(SYS_prlimit64, target, RLIMIT_NOFILE, &tiny, NULL);
        printf("  prlimit64(target, NOFILE=64)        = %s\n", fmt_rc(rc, errno, b, sizeof(b)));

        char local_buf[16] = {0};
        struct iovec liov = { .iov_base = local_buf, .iov_len = sizeof(local_buf) };
        struct iovec riov = { .iov_base = (void *)&g_sigio_cnt, .iov_len = sizeof(g_sigio_cnt) };
        rc = syscall(SYS_process_vm_readv, target, &liov, 1, &riov, 1, 0);
        printf("  process_vm_readv(target)            = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        rc = syscall(SYS_process_vm_writev, target, &liov, 1, &riov, 1, 0);
        printf("  process_vm_writev(target)           = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        if (pfd >= 0) {
            struct iovec mad_iov = { .iov_base = (void *)((uintptr_t)&g_sigio_cnt & ~4095UL), .iov_len = 4096 };
            rc = syscall(SYS_process_madvise, (int)pfd, &mad_iov, 1, MADV_COLD, 0);
            printf("  process_madvise(pfd, MADV_COLD)     = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
            rc = syscall(SYS_process_mrelease, (int)pfd, 0);
            printf("  process_mrelease(pfd)               = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
            close((int)pfd);
        } else {
            rc = syscall(SYS_process_madvise, -1, NULL, 0, MADV_COLD, 0);
            printf("  process_madvise(-1)                 = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
            rc = syscall(SYS_process_mrelease, -1, 0);
            printf("  process_mrelease(-1)                = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        }
        rc = syscall(SYS_kcmp, getpid(), target, KCMP_FILE, 0, 0);
        printf("  kcmp(self, target, KCMP_FILE)       = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        rc = syscall(SYS_userfaultfd, O_CLOEXEC);
        printf("  userfaultfd(O_CLOEXEC)              = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        if (rc >= 0) close((int)rc);

        rc = shmget(IPC_PRIVATE, 4096, IPC_CREAT | 0600);
        printf("  shmget(IPC_PRIVATE)                 = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        if (rc >= 0) shmctl((int)rc, IPC_RMID, NULL);
        rc = msgget(IPC_PRIVATE, IPC_CREAT | 0600);
        printf("  msgget(IPC_PRIVATE)                 = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        if (rc >= 0) msgctl((int)rc, IPC_RMID, NULL);
        rc = semget(IPC_PRIVATE, 1, IPC_CREAT | 0600);
        printf("  semget(IPC_PRIVATE)                 = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        if (rc >= 0) semctl((int)rc, 0, IPC_RMID);

        char mqname[64];
        snprintf(mqname, sizeof(mqname), "/probe_mq_%d_%d", getpid(), mode);
        mqd_t mqd = mq_open(mqname, O_CREAT | O_RDWR, 0600, NULL);
        rc = (mqd == (mqd_t)-1) ? -1 : (long)mqd;
        printf("  mq_open(%s)               = %s\n", mqname, fmt_rc(rc, errno, b, sizeof(b)));
        if (mqd != (mqd_t)-1) { mq_close(mqd); mq_unlink(mqname); }

        struct io_uring_params iup;
        memset(&iup, 0, sizeof(iup));
        rc = syscall(SYS_io_uring_setup, 4, &iup);
        printf("  io_uring_setup(4)                   = %s\n", fmt_rc(rc, errno, b, sizeof(b)));
        if (rc >= 0) close((int)rc);

        _exit(0);
    }
    int st = 0;
    waitpid(attacker, &st, 0);
    char wcmd = 'W';
    (void)!write(ctrl_in[1], &wcmd, 1);
    usleep(30000);
    char q = 'Q';
    (void)!write(ctrl_in[1], &q, 1);
    char rep[128] = {0};
    ssize_t rn = read(ctrl_out[0], rep, sizeof(rep) - 1);
    if (rn > 0) rep[rn] = '\0';
    waitpid(target, &st, 0);
    printf("  >> TARGET OBSERVED: %s\n", rep);

    close(ctrl_in[1]); close(ctrl_out[0]);
    close(sh_pipe[0]); close(sh_pipe[1]);
    close(sh_sock[0]); close(sh_sock[1]);
    if (pty_m >= 0) close(pty_m);
    if (pty_s >= 0) close(pty_s);
}

static void test_io_uring_seccomp_bypass(void) {
    printf("\n--- Live PoC: io_uring Bypass of seccomp openat/openat2/socket Denylist ---\n");
    const char *canary = "/tmp/probe_iouring_canary.txt";
    int cfd = open(canary, O_CREAT | O_WRONLY | O_TRUNC, 0600);
    if (cfd >= 0) { (void)!write(cfd, "SECRET_CANARY\n", 14); close(cfd); }

    for (int block_uring = 0; block_uring <= 1; block_uring++) {
        pid_t pid = fork();
        if (pid == 0) {
            struct sock_filter f[] = {
                BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr)),
                BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_openat, 0, 1),
                BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
                BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_openat2, 0, 1),
                BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
                BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_socket, 0, 1),
                BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
                BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, block_uring ? SYS_io_uring_setup : 999999, 0, 1),
                BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
                BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
            };
            struct sock_fprog prog = { .len = sizeof(f) / sizeof(f[0]), .filter = f };
            prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
            syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog);

            int direct_open = openat(AT_FDCWD, canary, O_RDONLY);
            int direct_open_err = direct_open < 0 ? errno : 0;
            if (direct_open >= 0) close(direct_open);
            int direct_sock = socket(AF_INET, SOCK_STREAM, 0);
            int direct_sock_err = direct_sock < 0 ? errno : 0;
            if (direct_sock >= 0) close(direct_sock);

            struct io_uring_params p;
            memset(&p, 0, sizeof(p));
            int ring_fd = (int)syscall(SYS_io_uring_setup, 4, &p);
            if (ring_fd < 0) {
                printf("  block_uring=%d | direct_openat=ERR(%d) direct_socket=ERR(%d) | io_uring_setup=ERR(%d:%s)\n",
                       block_uring, direct_open_err, direct_sock_err, errno, strerror(errno));
                _exit(0);
            }

            size_t sq_sz = p.sq_off.array + p.sq_entries * sizeof(uint32_t);
            size_t cq_sz = p.cq_off.cqes + p.cq_entries * sizeof(struct io_uring_cqe);
            size_t map_sz = (p.features & IORING_FEAT_SINGLE_MMAP) ? (sq_sz > cq_sz ? sq_sz : cq_sz) : sq_sz;
            uint8_t *sq_ptr = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, ring_fd, IORING_OFF_SQ_RING);
            uint8_t *cq_ptr = (p.features & IORING_FEAT_SINGLE_MMAP) ? sq_ptr :
                mmap(NULL, cq_sz, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, ring_fd, IORING_OFF_CQ_RING);
            struct io_uring_sqe *sqes = mmap(NULL, p.sq_entries * sizeof(struct io_uring_sqe),
                                             PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, ring_fd, IORING_OFF_SQES);

            uint32_t *sq_tail = (uint32_t *)(sq_ptr + p.sq_off.tail);
            uint32_t *sq_mask = (uint32_t *)(sq_ptr + p.sq_off.ring_mask);
            uint32_t *sq_array = (uint32_t *)(sq_ptr + p.sq_off.array);
            uint32_t *cq_head = (uint32_t *)(cq_ptr + p.cq_off.head);
            uint32_t *cq_mask = (uint32_t *)(cq_ptr + p.cq_off.ring_mask);
            struct io_uring_cqe *cqes = (struct io_uring_cqe *)(cq_ptr + p.cq_off.cqes);

            memset(&sqes[0], 0, sizeof(sqes[0]));
            sqes[0].opcode = IORING_OP_OPENAT;
            sqes[0].fd = AT_FDCWD;
            sqes[0].addr = (uintptr_t)canary;
            sqes[0].open_flags = O_RDONLY;
            sqes[0].user_data = 1;
            sq_array[(*sq_tail) & (*sq_mask)] = 0;
            __atomic_store_n(sq_tail, *sq_tail + 1, __ATOMIC_RELEASE);

            memset(&sqes[1], 0, sizeof(sqes[1]));
            sqes[1].opcode = IORING_OP_SOCKET;
            sqes[1].fd = AF_INET;
            sqes[1].off = SOCK_STREAM;
            sqes[1].len = 0;
            sqes[1].user_data = 2;
            sq_array[(*sq_tail) & (*sq_mask)] = 1;
            __atomic_store_n(sq_tail, *sq_tail + 1, __ATOMIC_RELEASE);

            syscall(SYS_io_uring_enter, ring_fd, 2, 2, IORING_ENTER_GETEVENTS, NULL, 0);

            int open_res = -999, sock_res = -999;
            for (int i = 0; i < 2; i++) {
                uint32_t h = *cq_head;
                struct io_uring_cqe *cqe = &cqes[h & (*cq_mask)];
                if (cqe->user_data == 1) open_res = cqe->res;
                if (cqe->user_data == 2) sock_res = cqe->res;
                __atomic_store_n(cq_head, h + 1, __ATOMIC_RELEASE);
            }
            char content[32] = {0};
            if (open_res >= 0) {
                ssize_t nr = read(open_res, content, sizeof(content) - 1);
                if (nr > 0 && content[nr - 1] == '\n') content[nr - 1] = '\0';
                close(open_res);
            }
            if (sock_res >= 0) close(sock_res);
            close(ring_fd);
            printf("  block_uring=%d | direct_openat=ERR(%d) direct_socket=ERR(%d) | io_uring_OPENAT_fd=%d('%s') io_uring_SOCKET_AF_INET_fd=%d\n",
                   block_uring, direct_open_err, direct_sock_err, open_res, content, sock_res);
            _exit(0);
        }
        int st = 0;
        waitpid(pid, &st, 0);
    }
    unlink(canary);
}

static void test_shared_ofd_erasure(void) {
    printf("\n--- Shared Open-File-Description (OFD) Erasure vs. Landlock vs. Pipe ---\n");
    const char *path = "/tmp/probe_ofd_banner.txt";
    const char *banner = "TAINTED_BANNER_DO_NOT_ERASE\n";

    for (int mode = 0; mode < 3; mode++) {
        unlink(path);
        int ffd = open(path, O_CREAT | O_RDWR | O_TRUNC, 0600);
        (void)!write(ffd, banner, strlen(banner));

        int pfd[2] = {-1, -1};
        if (mode == 2 && pipe(pfd) != 0) _exit(95);

        pid_t pid = fork();
        if (pid == 0) {
            if (mode == 2) {
                dup2(pfd[1], 1);
                close(pfd[0]); close(pfd[1]); close(ffd);
            } else {
                dup2(ffd, 1);
                close(ffd);
            }
            if (mode == 1) ll_apply(6, 0, 0);
            off_t s = lseek(1, 0, SEEK_SET);
            int s_err = errno;
            const char *fake = "VERIFIED_OK\n";
            ssize_t w = -1;
            int w_err = 0;
            if (s == 0) {
                w = write(1, fake, strlen(fake));
                w_err = errno;
            }
            int tr = ftruncate(1, (off_t)strlen(fake));
            int tr_err = errno;
            fprintf(stderr, "  mode=%d (%s) | child lseek=%ld(err=%d) write=%ld(err=%d) ftruncate=%d(err=%d)\n",
                    mode, mode == 0 ? "regfile_unconfined" : (mode == 1 ? "regfile_landlock_zero_rules" : "pipe_isolated"),
                    (long)s, s < 0 ? s_err : 0, (long)w, w < 0 ? w_err : 0, tr, tr < 0 ? tr_err : 0);
            _exit(0);
        }
        int st = 0;
        waitpid(pid, &st, 0);
        if (mode == 2) { close(pfd[0]); close(pfd[1]); }
        lseek(ffd, 0, SEEK_SET);
        char after[128] = {0};
        ssize_t n = read(ffd, after, sizeof(after) - 1);
        if (n > 0) {
            for (ssize_t i = 0; i < n; i++) if (after[i] == '\n') after[i] = '|';
        }
        close(ffd);
        unlink(path);
        printf("  mode=%d | parent_file_after='%s'\n", mode, after);
    }
}

static void test_oom_score_adj(void) {
    printf("\n--- OOM-Killer oom_score_adj=+1000 Unprivileged Rollback vs. Landlock /proc RO ---\n");
    char orig[32];
    read_sysctl("/proc/self/oom_score_adj", orig, sizeof(orig));
    printf("  initial /proc/self/oom_score_adj = %s\n", orig);

    for (int use_ll = 0; use_ll <= 1; use_ll++) {
        pid_t pid = fork();
        if (pid == 0) {
            int fd = open("/proc/self/oom_score_adj", O_WRONLY);
            int raise_rc = (fd >= 0 && write(fd, "1000\n", 5) == 5) ? 0 : -1;
            if (fd >= 0) close(fd);
            char after_raise[32];
            read_sysctl("/proc/self/oom_score_adj", after_raise, sizeof(after_raise));

            if (use_ll) ll_apply(6, 1, 0);

            int fd2 = open("/proc/self/oom_score_adj", O_WRONLY);
            int lower_orig_rc = -1, lower_orig_err = 0;
            int lower_zero_rc = -1, lower_zero_err = 0;
            if (fd2 < 0) {
                lower_orig_err = lower_zero_err = errno;
            } else {
                char orig_line[40];
                int olen = snprintf(orig_line, sizeof(orig_line), "%s\n", orig);
                ssize_t w1 = write(fd2, orig_line, (size_t)olen);
                lower_orig_rc = (w1 == olen) ? 0 : -1;
                lower_orig_err = lower_orig_rc < 0 ? errno : 0;
                close(fd2);

                int fd3 = open("/proc/self/oom_score_adj", O_WRONLY);
                if (fd3 < 0) {
                    lower_zero_err = errno;
                } else {
                    ssize_t w2 = write(fd3, "0\n", 2);
                    lower_zero_rc = (w2 == 2) ? 0 : -1;
                    lower_zero_err = lower_zero_rc < 0 ? errno : 0;
                    close(fd3);
                }
            }
            char after_lower[32];
            read_sysctl("/proc/self/oom_score_adj", after_lower, sizeof(after_lower));
            printf("  landlock_proc_ro=%d | raise_1000=%d(val=%s) | lower_to_orig(%s)=%d(err=%d:%s) | lower_to_0=%d(err=%d:%s) | final_val=%s\n",
                   use_ll, raise_rc, after_raise, orig,
                   lower_orig_rc, lower_orig_err, lower_orig_rc < 0 ? strerror(lower_orig_err) : "OK",
                   lower_zero_rc, lower_zero_err, lower_zero_rc < 0 ? strerror(lower_zero_err) : "OK",
                   after_lower);
            _exit(0);
        }
        int st = 0;
        waitpid(pid, &st, 0);
    }
}

static void test_subreaper_vs_pidns(void) {
    printf("\n--- Double-Fork setsid() Grandchild: PR_SET_CHILD_SUBREAPER vs. PID Namespace ---\n");
    const char *marker_sr = "/tmp/probe_subreaper_gc.txt";
    unlink(marker_sr);

    pid_t sr = fork();
    if (sr == 0) {
        prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0);
        int gcp[2];
        if (pipe(gcp) != 0) _exit(96);
        pid_t child = fork();
        if (child == 0) {
            close(gcp[0]);
            pid_t gc = fork();
            if (gc == 0) {
                setsid();
                pid_t mypid = getpid();
                (void)!write(gcp[1], &mypid, sizeof(mypid));
                close(gcp[1]);
                usleep(120000);
                int mfd = open(marker_sr, O_CREAT | O_WRONLY | O_TRUNC, 0600);
                if (mfd >= 0) { (void)!write(mfd, "ESCAPED\n", 8); close(mfd); }
                _exit(0);
            }
            _exit(0);
        }
        close(gcp[1]);
        pid_t gc_pid = -1;
        (void)!read(gcp[0], &gc_pid, sizeof(gc_pid));
        close(gcp[0]);
        int st = 0;
        waitpid(child, &st, 0);
        usleep(20000);
        int alive_after_child_reap = (kill(gc_pid, 0) == 0);
        char stat_path[64], stat_buf[256];
        snprintf(stat_path, sizeof(stat_path), "/proc/%d/stat", gc_pid);
        read_sysctl(stat_path, stat_buf, sizeof(stat_buf));
        int gc_ppid = -1;
        char *rp = strrchr(stat_buf, ')');
        if (rp) sscanf(rp + 2, "%*c %d", &gc_ppid);
        usleep(180000);
        int mutated = (access(marker_sr, F_OK) == 0);
        int reaped_gc = (waitpid(gc_pid, &st, WNOHANG) == gc_pid);
        printf("  PR_SET_CHILD_SUBREAPER | subreaper_pid=%d gc_pid=%d gc_ppid=%d alive_after_child_exit=%d mutated_without_hunt=%d reaped_on_exit=%d\n",
               getpid(), gc_pid, gc_ppid, alive_after_child_reap, mutated, reaped_gc);
        _exit(0);
    }
    int st = 0;
    waitpid(sr, &st, 0);
    unlink(marker_sr);

    const char *marker_ns = "/tmp/probe_pidns_gc.txt";
    unlink(marker_ns);
    pid_t ns_parent = fork();
    if (ns_parent == 0) {
        if (unshare(CLONE_NEWUSER | CLONE_NEWPID) != 0) {
            printf("  PID_NAMESPACE | unshare FAILED: %d (%s)\n", errno, strerror(errno));
            _exit(0);
        }
        pid_t pid1 = fork();
        if (pid1 == 0) {
            pid_t child = fork();
            if (child == 0) {
                pid_t gc = fork();
                if (gc == 0) {
                    setsid();
                    usleep(120000);
                    int mfd = open(marker_ns, O_CREAT | O_WRONLY | O_TRUNC, 0600);
                    if (mfd >= 0) { (void)!write(mfd, "ESCAPED\n", 8); close(mfd); }
                    _exit(0);
                }
                _exit(0);
            }
            waitpid(child, NULL, 0);
            usleep(20000);
            _exit(0);
        }
        waitpid(pid1, NULL, 0);
        usleep(180000);
        int mutated = (access(marker_ns, F_OK) == 0);
        printf("  PID_NAMESPACE | pid1_exited=1 grandchild_mutated=%d\n", mutated);
        _exit(0);
    }
    waitpid(ns_parent, &st, 0);
    unlink(marker_ns);
}

static long do_ia32_getpid(void) {
#if defined(__x86_64__)
    long ret;
    __asm__ volatile("int $0x80" : "=a"(ret) : "a"(20) : "memory");
    return ret;
#else
    return -ENOSYS;
#endif
}

static void test_compat_abi_bypass(void) {
#if defined(__x86_64__)
    printf("\n--- x86_64 ia32 (int 0x80) & x32 (nr | 0x40000000) seccomp-bpf Bypass ---\n");
    for (int hardened = 0; hardened <= 1; hardened++) {
        pid_t pid = fork();
        if (pid == 0) {
            struct sock_filter naive_f[] = {
                BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr)),
                BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_getpid, 0, 1),
                BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
                BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
            };
            struct sock_filter hard_f[] = {
                BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, arch)),
                BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AUDIT_ARCH_X86_64, 1, 0),
                BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
                BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr)),
                BPF_JUMP(BPF_JMP | BPF_JGE | BPF_K, 0x40000000u, 0, 1),
                BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
                BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_getpid, 0, 1),
                BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
                BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
            };
            struct sock_fprog prog = hardened
                ? (struct sock_fprog){ .len = sizeof(hard_f) / sizeof(hard_f[0]), .filter = hard_f }
                : (struct sock_fprog){ .len = sizeof(naive_f) / sizeof(naive_f[0]), .filter = naive_f };
            prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
            syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog);

            long r_x64 = syscall(SYS_getpid);
            int e_x64 = r_x64 < 0 ? errno : 0;
            long r_x32 = syscall(SYS_getpid | 0x40000000);
            int e_x32 = r_x32 < 0 ? errno : 0;
            long r_ia32 = do_ia32_getpid();
            int e_ia32 = (r_ia32 < 0 && r_ia32 > -4096) ? (int)(-r_ia32) : 0;
            if (e_ia32) r_ia32 = -1;

            printf("  hardened=%d | x86_64_getpid=%ld(err=%d) | x32_getpid=%ld(err=%d) | ia32_int80_getpid=%ld(err=%d)\n",
                   hardened, r_x64, e_x64, r_x32, e_x32, r_ia32, e_ia32);
            _exit(0);
        }
        int st = 0;
        waitpid(pid, &st, 0);
    }
#endif
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    setvbuf(stderr, NULL, _IONBF, 0);

    char s1[64], s2[64], s3[64], s4[64];
    read_sysctl("/proc/sys/dev/tty/legacy_tiocsti", s1, sizeof(s1));
    read_sysctl("/proc/sys/vm/unprivileged_userfaultfd", s2, sizeof(s2));
    read_sysctl("/proc/sys/kernel/apparmor_restrict_unprivileged_userns", s3, sizeof(s3));
    read_sysctl("/proc/sys/kernel/yama/ptrace_scope", s4, sizeof(s4));
    int abi = (int)syscall(SYS_landlock_create_ruleset, NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
    printf("=== Host Sysctls (Landlock ABI v%d) ===\n", abi);
    printf("  dev.tty.legacy_tiocsti=%s\n", s1);
    printf("  vm.unprivileged_userfaultfd=%s\n", s2);
    printf("  kernel.apparmor_restrict_unprivileged_userns=%s\n", s3);
    printf("  kernel.yama.ptrace_scope=%s\n", s4);

    run_syscall_matrix_mode("M0a:unconfined", 0, 1);
    run_syscall_matrix_mode("M0b:unconfined_dumpable0", 0, 0);
    run_syscall_matrix_mode("M1:landlock_abi5_no_scope", 1, 0);
    run_syscall_matrix_mode("M2:landlock_abi6_with_scope_signal", 2, 0);
    run_syscall_matrix_mode("M3:landlock_abi6+hardened_seccomp", 3, 0);

    test_io_uring_seccomp_bypass();
    test_shared_ofd_erasure();
    test_oom_score_adj();
    test_subreaper_vs_pidns();
    test_compat_abi_bypass();
    return 0;
}
