#define _GNU_SOURCE
#include <errno.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

/* x86_64 Linux syscall numbers */
#ifndef __NR_kill
#define __NR_kill 62
#endif
#ifndef __NR_setpgid
#define __NR_setpgid 109
#endif
#ifndef __NR_setsid
#define __NR_setsid 112
#endif
#ifndef __NR_tkill
#define __NR_tkill 200
#endif
#ifndef __NR_tgkill
#define __NR_tgkill 234
#endif
#ifndef __NR_pidfd_send_signal
#define __NR_pidfd_send_signal 424
#endif

static int install_seccomp(int block_setsid, int block_signals) {
    struct sock_filter filter[32];
    size_t n = 0;

    /* Validate architecture == AUDIT_ARCH_X86_64 */
    filter[n++] = (struct sock_filter)BPF_STMT(BPF_LD | BPF_W | BPF_ABS,
                                               offsetof(struct seccomp_data, arch));
    filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K,
                                               AUDIT_ARCH_X86_64, 1, 0);
    filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS);

    /* Load syscall number */
    filter[n++] = (struct sock_filter)BPF_STMT(BPF_LD | BPF_W | BPF_ABS,
                                               offsetof(struct seccomp_data, nr));

    /* Block x32 ABI syscalls */
    filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JGE | BPF_K,
                                               0x40000000U, 0, 1);
    filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K,
                                               SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA));

    if (block_setsid) {
        filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K,
                                                   __NR_setsid, 0, 1);
        filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K,
                                                   SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA));
        filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K,
                                                   __NR_setpgid, 0, 1);
        filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K,
                                                   SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA));
    }

    if (block_signals) {
        int sig_nrs[4] = {__NR_kill, __NR_tkill, __NR_tgkill, __NR_pidfd_send_signal};
        for (int i = 0; i < 4; i++) {
            filter[n++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K,
                                                       (uint32_t)sig_nrs[i], 0, 1);
            filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K,
                                                       SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA));
        }
    }

    filter[n++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW);

    struct sock_fprog prog = {
        .len = (unsigned short)n,
        .filter = filter,
    };

    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) {
        perror("prctl(PR_SET_NO_NEW_PRIVS)");
        return -1;
    }
    if (syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog) != 0) {
        perror("seccomp(SECCOMP_SET_MODE_FILTER)");
        return -1;
    }
    return 0;
}

static int run_orphan_test(int block_setsid, const char *marker_path) {
    unlink(marker_path);
    pid_t child = fork();
    if (child < 0) {
        perror("fork");
        return 2;
    }
    if (child == 0) {
        /* Place child in its own process group before installing seccomp. */
        if (setpgid(0, 0) != 0) {
            perror("child setpgid");
            _exit(2);
        }
        if (block_setsid && install_seccomp(1, 0) != 0) {
            _exit(3);
        }
        pid_t grand = fork();
        if (grand == 0) {
            int r_setsid = (int)setsid();
            int e_setsid = errno;
            int r_setpgid = setpgid(0, 0);
            int e_setpgid = errno;
            fprintf(stderr, "grandchild: setsid=%d(errno=%d) setpgid=%d(errno=%d) pgid=%d\n",
                    r_setsid, e_setsid, r_setpgid, e_setpgid, (int)getpgrp());
            fflush(stderr);
            usleep(250000);
            FILE *f = fopen(marker_path, "w");
            if (f) {
                fprintf(f, "ORPHAN_SURVIVED\n");
                fclose(f);
            }
            _exit(0);
        }
        usleep(500000);
        _exit(0);
    }

    usleep(80000);
    kill(-child, SIGKILL);
    int st = 0;
    waitpid(child, &st, 0);
    usleep(300000);
    int mutated = (access(marker_path, F_OK) == 0);
    printf("block_setsid=%d orphan_mutated=%s\n", block_setsid, mutated ? "true" : "false");
    unlink(marker_path);
    return 0;
}

int main(int argc, char **argv) {
    int block_setsid = 0;
    int block_signals = 0;
    int dumpable_zero = 0;
    int test_orphan = 0;
    const char *marker_path = "/tmp/orphan_marker.txt";
    int i = 1;

    while (i < argc) {
        if (strcmp(argv[i], "--block-setsid") == 0) {
            block_setsid = 1;
            i++;
        } else if (strcmp(argv[i], "--block-signals") == 0) {
            block_signals = 1;
            i++;
        } else if (strcmp(argv[i], "--dumpable-zero") == 0) {
            dumpable_zero = 1;
            i++;
        } else if (strcmp(argv[i], "--test-orphan") == 0) {
            test_orphan = 1;
            i++;
            if (i < argc && argv[i][0] != '-') {
                marker_path = argv[i++];
            }
        } else if (strcmp(argv[i], "--") == 0) {
            i++;
            break;
        } else {
            break;
        }
    }

    if (test_orphan) {
        return run_orphan_test(block_setsid, marker_path);
    }

    if (i >= argc) {
        fprintf(stderr, "Usage: %s [--block-setsid] [--block-signals] [--dumpable-zero] -- <cmd> [args...]\n", argv[0]);
        return 2;
    }

    if (dumpable_zero && prctl(PR_SET_DUMPABLE, 0, 0, 0, 0) != 0) {
        perror("prctl(PR_SET_DUMPABLE, 0)");
        return 2;
    }

    if ((block_setsid || block_signals) && install_seccomp(block_setsid, block_signals) != 0) {
        return 2;
    }

    execvp(argv[i], &argv[i]);
    perror("execvp");
    return 127;
}
