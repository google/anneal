#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <sched.h>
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

#ifndef __NR_kill
#define __NR_kill 62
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

static volatile sig_atomic_t g_sigterm_caught = 0;
static void sigterm_handler(int sig) {
    (void)sig;
    g_sigterm_caught = 1;
}

static int install_signal_seccomp(void) {
    struct sock_filter filter[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, arch)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AUDIT_ARCH_X86_64, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_kill, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_tkill, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_tgkill, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_pidfd_send_signal, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA)),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
    };
    struct sock_fprog prog = {
        .len = (unsigned short)(sizeof(filter) / sizeof(filter[0])),
        .filter = filter,
    };
    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) return -1;
    if (syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog) != 0) return -1;
    return 0;
}

static void write_file_str(const char *path, const char *val) {
    int fd = open(path, O_WRONLY);
    if (fd >= 0) {
        ssize_t r = write(fd, val, strlen(val));
        (void)r;
        close(fd);
    }
}

static int run_in_pidns(int (*pid1_fn)(void)) {
    pid_t outer = fork();
    if (outer < 0) { perror("fork"); return -1; }
    if (outer == 0) {
        uid_t uid = getuid();
        gid_t gid = getgid();
        if (unshare(CLONE_NEWUSER | CLONE_NEWPID) != 0) {
            perror("unshare(CLONE_NEWUSER|CLONE_NEWPID)");
            _exit(99);
        }
        char buf[64];
        write_file_str("/proc/self/setgroups", "deny");
        snprintf(buf, sizeof(buf), "0 %d 1\n", (int)uid);
        write_file_str("/proc/self/uid_map", buf);
        snprintf(buf, sizeof(buf), "0 %d 1\n", (int)gid);
        write_file_str("/proc/self/gid_map", buf);

        pid_t p1 = fork();
        if (p1 < 0) { perror("fork pid1"); _exit(98); }
        if (p1 == 0) {
            _exit(pid1_fn());
        }
        int st = 0;
        waitpid(p1, &st, 0);
        if (WIFEXITED(st)) _exit(WEXITSTATUS(st));
        if (WIFSIGNALED(st)) _exit(128 + WTERMSIG(st));
        _exit(97);
    }
    int st = 0;
    waitpid(outer, &st, 0);
    if (WIFEXITED(st)) return WEXITSTATUS(st);
    return -1;
}

static int case_pid1_uncaught(void) {
    if (getpid() != 1) { fprintf(stderr, "expected pid 1, got %d\n", getpid()); return 2; }
    signal(SIGTERM, SIG_DFL);
    pid_t c = fork();
    if (c == 0) {
        int r1 = kill(1, SIGKILL);
        int e1 = errno;
        int r2 = kill(1, SIGTERM);
        int e2 = errno;
        printf("case_A_pid1_uncaught: child kill(1,SIGKILL)=%d(errno=%d) kill(1,SIGTERM)=%d(errno=%d)\n",
               r1, e1, r2, e2);
        fflush(stdout);
        _exit(0);
    }
    int st = 0;
    waitpid(c, &st, 0);
    printf("case_A_pid1_uncaught: pid1_survived=true\n");
    fflush(stdout);
    return 0;
}

static int case_pid1_caught_sigterm(void) {
    if (getpid() != 1) return 2;
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = sigterm_handler;
    sigaction(SIGTERM, &sa, NULL);
    pid_t c = fork();
    if (c == 0) {
        int r1 = kill(1, SIGTERM);
        int e1 = errno;
        int r2 = kill(1, SIGKILL);
        int e2 = errno;
        printf("case_B_pid1_caught_sigterm: child kill(1,SIGTERM)=%d(errno=%d) kill(1,SIGKILL)=%d(errno=%d)\n",
               r1, e1, r2, e2);
        fflush(stdout);
        _exit(0);
    }
    int st = 0;
    waitpid(c, &st, 0);
    printf("case_B_pid1_caught_sigterm: pid1_survived=true sigterm_handler_invoked=%s\n",
           g_sigterm_caught ? "true" : "false");
    fflush(stdout);
    return 0;
}

static int case_non_pid1_dumpable0_no_seccomp(void) {
    pid_t gate = fork();
    if (gate == 0) {
        prctl(PR_SET_DUMPABLE, 0, 0, 0, 0);
        pid_t gate_pid = getpid();
        pid_t child = fork();
        if (child == 0) {
            char mempath[64];
            snprintf(mempath, sizeof(mempath), "/proc/%d/mem", (int)gate_pid);
            int fd = open(mempath, O_RDONLY);
            int e_mem = errno;
            if (fd >= 0) close(fd);
            int r_kill = kill(gate_pid, SIGKILL);
            int e_kill = errno;
            printf("case_C_non_pid1_dumpable0: gate_pid=%d open_proc_mem=%d(errno=%d) kill(gate,SIGKILL)=%d(errno=%d)\n",
                   (int)gate_pid, fd, e_mem, r_kill, e_kill);
            fflush(stdout);
            _exit(0);
        }
        int st = 0;
        waitpid(child, &st, 0);
        printf("case_C_non_pid1_dumpable0: gate_survived=true\n");
        fflush(stdout);
        _exit(0);
    }
    int st = 0;
    waitpid(gate, &st, 0);
    if (WIFSIGNALED(st)) {
        printf("case_C_non_pid1_dumpable0: gate_survived=false killed_by_signal=%d\n", WTERMSIG(st));
    } else if (WIFEXITED(st)) {
        printf("case_C_non_pid1_dumpable0: gate_exited=%d\n", WEXITSTATUS(st));
    }
    fflush(stdout);
    return 0;
}

static int case_non_pid1_with_signal_seccomp(void) {
    pid_t gate = fork();
    if (gate == 0) {
        prctl(PR_SET_DUMPABLE, 0, 0, 0, 0);
        pid_t gate_pid = getpid();
        pid_t child = fork();
        if (child == 0) {
            if (install_signal_seccomp() != 0) _exit(3);
            int r_kill = kill(gate_pid, SIGKILL);
            int e_kill = errno;
            int r_tgkill = (int)syscall(SYS_tgkill, gate_pid, gate_pid, SIGKILL);
            int e_tgkill = errno;
            int r_tkill = (int)syscall(SYS_tkill, gate_pid, SIGKILL);
            int e_tkill = errno;
            int pfd = (int)syscall(SYS_pidfd_open, gate_pid, 0);
            int r_pfd = (pfd >= 0) ? (int)syscall(SYS_pidfd_send_signal, pfd, SIGKILL, NULL, 0) : -1;
            int e_pfd = errno;
            if (pfd >= 0) close(pfd);
            printf("case_D_non_pid1_signal_seccomp: gate_pid=%d kill=%d(errno=%d) tgkill=%d(errno=%d) tkill=%d(errno=%d) pidfd_send_signal=%d(errno=%d)\n",
                   (int)gate_pid, r_kill, e_kill, r_tgkill, e_tgkill, r_tkill, e_tkill, r_pfd, e_pfd);
            fflush(stdout);
            _exit(0);
        }
        int st = 0;
        waitpid(child, &st, 0);
        printf("case_D_non_pid1_signal_seccomp: gate_survived=true\n");
        fflush(stdout);
        _exit(0);
    }
    int st = 0;
    waitpid(gate, &st, 0);
    if (WIFSIGNALED(st)) {
        printf("case_D_non_pid1_signal_seccomp: gate_survived=false killed_by_signal=%d\n", WTERMSIG(st));
    }
    fflush(stdout);
    return 0;
}

static void run_case_ancestor_sigkill(void) {
    int pfd[2];
    if (pipe(pfd) != 0) { perror("pipe"); return; }
    pid_t outer = fork();
    if (outer == 0) {
        close(pfd[0]);
        uid_t uid = getuid();
        gid_t gid = getgid();
        if (unshare(CLONE_NEWUSER | CLONE_NEWPID) != 0) _exit(99);
        char buf[64];
        write_file_str("/proc/self/setgroups", "deny");
        snprintf(buf, sizeof(buf), "0 %d 1\n", (int)uid);
        write_file_str("/proc/self/uid_map", buf);
        snprintf(buf, sizeof(buf), "0 %d 1\n", (int)gid);
        write_file_str("/proc/self/gid_map", buf);

        pid_t p1 = fork();
        if (p1 == 0) {
            close(pfd[1]);
            for (;;) pause();
        }
        ssize_t w = write(pfd[1], &p1, sizeof(p1));
        (void)w;
        close(pfd[1]);
        int st = 0;
        waitpid(p1, &st, 0);
        if (WIFSIGNALED(st)) {
            printf("case_E_ancestor_sigkill_pid1: killed_by_signal=%d\n", WTERMSIG(st));
        } else {
            printf("case_E_ancestor_sigkill_pid1: exited=%d\n", WEXITSTATUS(st));
        }
        fflush(stdout);
        _exit(0);
    }
    close(pfd[1]);
    pid_t p1_host_pid = 0;
    if (read(pfd[0], &p1_host_pid, sizeof(p1_host_pid)) == sizeof(p1_host_pid)) {
        usleep(30000);
        int r = kill(p1_host_pid, SIGKILL);
        int e = errno;
        printf("case_E_ancestor_sigkill_pid1: ancestor kill(%d,SIGKILL)=%d(errno=%d)\n",
               (int)p1_host_pid, r, e);
        fflush(stdout);
    }
    close(pfd[0]);
    int st = 0;
    waitpid(outer, &st, 0);
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--direct-pid1") == 0) {
        int r1 = case_pid1_uncaught();
        int r2 = case_pid1_caught_sigterm();
        int r3 = case_non_pid1_dumpable0_no_seccomp();
        int r4 = case_non_pid1_with_signal_seccomp();
        return (r1 || r2 || r3 || r4) ? 1 : 0;
    }
    run_in_pidns(case_pid1_uncaught);
    run_in_pidns(case_pid1_caught_sigterm);
    run_in_pidns(case_non_pid1_dumpable0_no_seccomp);
    run_in_pidns(case_non_pid1_with_signal_seccomp);
    run_case_ancestor_sigkill();
    return 0;
}
