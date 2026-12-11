#define _GNU_SOURCE
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

static void die(const char *msg) {
    fprintf(stderr, "FATAL %s: %s (%d)\n", msg, strerror(errno), errno);
    _exit(99);
}

static void write_file_str(const char *path, const char *s) {
    int fd = open(path, O_WRONLY);
    if (fd < 0) die(path);
    if (write(fd, s, strlen(s)) != (ssize_t)strlen(s)) die(path);
    close(fd);
}

static void mkdir_p(const char *path) {
    char tmp[PATH_MAX];
    snprintf(tmp, sizeof(tmp), "%s", path);
    for (char *p = tmp + 1; *p; p++) {
        if (*p == '/') {
            *p = '\0';
            mkdir(tmp, 0755);
            *p = '/';
        }
    }
    mkdir(tmp, 0755);
}

static unsigned long preserve_vfs_flags(const char *path) {
    struct statvfs sv;
    if (statvfs(path, &sv) != 0) return 0;
    unsigned long f = 0;
    if (sv.f_flag & ST_NOSUID) f |= MS_NOSUID;
    if (sv.f_flag & ST_NODEV) f |= MS_NODEV;
    if (sv.f_flag & ST_NOEXEC) f |= MS_NOEXEC;
    if (sv.f_flag & ST_NOATIME) f |= MS_NOATIME;
    if (sv.f_flag & ST_NODIRATIME) f |= MS_NODIRATIME;
    if (sv.f_flag & ST_RELATIME) f |= MS_RELATIME;
    return f;
}

static void bind_mount(const char *src, const char *dst, int ro) {
    struct stat st;
    if (lstat(src, &st) != 0) {
        fprintf(stderr, "WARN: bind src missing: %s\n", src);
        return;
    }
    if (S_ISLNK(st.st_mode)) {
        char target[PATH_MAX];
        ssize_t n = readlink(src, target, sizeof(target) - 1);
        if (n < 0) die("readlink");
        target[n] = '\0';
        char parent[PATH_MAX];
        snprintf(parent, sizeof(parent), "%s", dst);
        char *slash = strrchr(parent, '/');
        if (slash && slash != parent) { *slash = '\0'; mkdir_p(parent); }
        unlink(dst);
        if (symlink(target, dst) != 0) die("symlink");
        return;
    }
    if (S_ISDIR(st.st_mode)) {
        mkdir_p(dst);
    } else {
        char parent[PATH_MAX];
        snprintf(parent, sizeof(parent), "%s", dst);
        char *slash = strrchr(parent, '/');
        if (slash && slash != parent) { *slash = '\0'; mkdir_p(parent); }
        int fd = open(dst, O_CREAT | O_WRONLY, 0644);
        if (fd >= 0) close(fd);
    }

    if (mount(src, dst, NULL, MS_BIND | MS_REC, NULL) != 0) {
        fprintf(stderr, "FATAL mount(--bind %s -> %s): %s (%d)\n", src, dst, strerror(errno), errno);
        _exit(98);
    }
    if (ro) {
        unsigned long flags = MS_BIND | MS_REMOUNT | MS_RDONLY | preserve_vfs_flags(src);
        if (mount(NULL, dst, NULL, flags, NULL) != 0) {
            fprintf(stderr, "FATAL remount-ro(%s, flags=0x%lx): %s (%d)\n",
                    dst, flags, strerror(errno), errno);
            _exit(97);
        }
    }
}

/* Reproduces kernel fs_fully_visible() / MNT_LOCKED denial when a parent mount namespace
 * overmounts a /proc entry (e.g. /proc/kcore or /proc/uptime) and a nested userns+pidns+mntns
 * then attempts mount("proc", ...).
 */
static int test_mnt_locked_proc_overmount(const char *stage_dir) {
    printf("=== TEST: Kernel fs_fully_visible() / MNT_LOCKED /proc overmount simulation ===\n");
    uid_t orig_uid = getuid();
    gid_t orig_gid = getgid();

    for (int overmount = 0; overmount <= 1; overmount++) {
        pid_t p = fork();
        if (p == 0) {
            /* Outer container-like user+mnt namespace */
            if (unshare(CLONE_NEWUSER | CLONE_NEWNS) != 0) die("outer unshare");
            write_file_str("/proc/self/setgroups", "deny");
            char m[64];
            snprintf(m, sizeof(m), "0 %u 1\n", orig_uid);
            write_file_str("/proc/self/uid_map", m);
            snprintf(m, sizeof(m), "0 %u 1\n", orig_gid);
            write_file_str("/proc/self/gid_map", m);
            if (mount(NULL, "/", NULL, MS_REC | MS_PRIVATE, NULL) != 0) die("outer private");

            if (overmount) {
                /* Simulate container runtime masking /proc/uptime (same mechanism as /proc/kcore) */
                if (mount("/dev/null", "/proc/uptime", NULL, MS_BIND, NULL) != 0) {
                    fprintf(stderr, "outer overmount /proc/uptime failed: %s\n", strerror(errno));
                    _exit(90);
                }
            }

            /* Now enter nested user+pid+mnt namespace (as an inner sandbox inside a container) */
            if (unshare(CLONE_NEWUSER | CLONE_NEWPID | CLONE_NEWNS) != 0) {
                printf("  overmount=%d: nested unshare FAILED: %s(%d)\n", overmount, strerror(errno), errno);
                _exit(0);
            }
            write_file_str("/proc/self/setgroups", "deny");
            write_file_str("/proc/self/uid_map", "0 0 1\n");
            write_file_str("/proc/self/gid_map", "0 0 1\n");

            pid_t inner = fork();
            if (inner == 0) {
                char mp[PATH_MAX];
                snprintf(mp, sizeof(mp), "%s/mnt_proc_%d", stage_dir, overmount);
                mkdir_p(mp);
                errno = 0;
                int rc = mount("proc", mp, "proc", MS_NOSUID | MS_NODEV | MS_NOEXEC, NULL);
                int e = (rc < 0) ? errno : 0;
                printf("  overmount=%d: nested mount(\"proc\") -> %s(%d)\n",
                       overmount, e == 0 ? "OK" : (e == EPERM ? "EPERM" : strerror(e)), e);
                fflush(stdout);
                if (rc == 0) umount2(mp, MNT_DETACH);
                _exit(0);
            }
            waitpid(inner, NULL, 0);
            _exit(0);
        }
        waitpid(p, NULL, 0);
    }
    return 0;
}

typedef struct {
    const char *src;
    const char *dst;
    int ro;
} MountEntry;

int main(int argc, char **argv) {
    if (argc >= 3 && strcmp(argv[1], "--test-mnt-locked") == 0) {
        return test_mnt_locked_proc_overmount(argv[2]);
    }

    /* Usage:
     * probe_ns_proc_launcher --stage <dir> [--ro-bind <src> <dst>]... [--rw-bind <src> <dst>]... [--check-proc] -- <cmd...>
     */
    const char *stage_dir = NULL;
    int check_proc = 0;
    int exec_as_pid1 = 0;
    MountEntry mounts[128];
    int nmounts = 0;
    int cmd_idx = -1;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--") == 0) {
            cmd_idx = i + 1;
            break;
        } else if (strcmp(argv[i], "--stage") == 0 && i + 1 < argc) {
            stage_dir = argv[++i];
        } else if (strcmp(argv[i], "--check-proc") == 0) {
            check_proc = 1;
        } else if (strcmp(argv[i], "--exec-as-pid1") == 0) {
            exec_as_pid1 = 1;
        } else if (strcmp(argv[i], "--ro-bind") == 0 && i + 2 < argc) {
            mounts[nmounts++] = (MountEntry){ argv[i+1], argv[i+2], 1 };
            i += 2;
        } else if (strcmp(argv[i], "--rw-bind") == 0 && i + 2 < argc) {
            mounts[nmounts++] = (MountEntry){ argv[i+1], argv[i+2], 0 };
            i += 2;
        } else {
            fprintf(stderr, "Unknown arg: %s\n", argv[i]);
            return 2;
        }
    }
    if (!stage_dir || (!check_proc && (cmd_idx < 0 || cmd_idx >= argc))) {
        fprintf(stderr, "Usage: %s --stage <dir> [--ro-bind s d] [--rw-bind s d] [--check-proc] -- <cmd...>\n", argv[0]);
        return 2;
    }

    uid_t orig_uid = getuid();
    gid_t orig_gid = getgid();

    if (unshare(CLONE_NEWUSER | CLONE_NEWPID | CLONE_NEWNET | CLONE_NEWNS) != 0) {
        die("unshare(USER|PID|NET|NS)");
    }

    /* Map uid/gid to same numeric ID (or 0 -> orig_uid? Keep orig_uid so tools see non-root uid,
     * while our current process retains full caps inside the userns until execve!). */
    write_file_str("/proc/self/setgroups", "deny");
    char mapbuf[64];
    snprintf(mapbuf, sizeof(mapbuf), "%u %u 1\n", orig_uid, orig_uid);
    write_file_str("/proc/self/uid_map", mapbuf);
    snprintf(mapbuf, sizeof(mapbuf), "%u %u 1\n", orig_gid, orig_gid);
    write_file_str("/proc/self/gid_map", mapbuf);

    /* Fork so child becomes PID 1 inside the new PID namespace */
    pid_t pid1 = fork();
    if (pid1 < 0) die("fork pid1");
    if (pid1 > 0) {
        int st = 0;
        waitpid(pid1, &st, 0);
        if (WIFEXITED(st)) return WEXITSTATUS(st);
        if (WIFSIGNALED(st)) return 128 + WTERMSIG(st);
        return 1;
    }

    /* Inside PID 1 of the new PID/USER/NET/MNT namespace */
    if (mount(NULL, "/", NULL, MS_REC | MS_PRIVATE, NULL) != 0) die("mount MS_PRIVATE");

    char newroot[PATH_MAX];
    snprintf(newroot, sizeof(newroot), "%s/newroot", stage_dir);
    mkdir_p(newroot);
    if (mount("tmpfs", newroot, "tmpfs", MS_NOSUID | MS_NODEV, "size=64m") != 0) {
        die("mount tmpfs newroot");
    }

    /* Minimal system bind mounts (NO bwrap):
     * /usr (RO), /bin /lib /lib64 (symlink or RO), /etc/ld.so.cache (RO), minimal /dev, fresh /proc, /tmp (tmpfs)
     */
    const char *sys_ro[] = { "/usr", "/bin", "/lib", "/lib64", "/etc/ld.so.cache", "/etc/localtime", NULL };
    for (int i = 0; sys_ro[i]; i++) {
        struct stat st;
        if (lstat(sys_ro[i], &st) == 0) {
            char dst[PATH_MAX];
            snprintf(dst, sizeof(dst), "%s%s", newroot, sys_ro[i]);
            bind_mount(sys_ro[i], dst, 1);
        }
    }

    /* Minimal /dev inside newroot */
    char devdir[PATH_MAX];
    snprintf(devdir, sizeof(devdir), "%s/dev", newroot);
    mkdir_p(devdir);
    const char *devs[] = { "/dev/null", "/dev/zero", "/dev/urandom", "/dev/random", NULL };
    for (int i = 0; devs[i]; i++) {
        char dst[PATH_MAX];
        snprintf(dst, sizeof(dst), "%s%s", newroot, devs[i]);
        bind_mount(devs[i], dst, 0);
    }
    char sym[PATH_MAX];
    snprintf(sym, sizeof(sym), "%s/dev/fd", newroot); symlink("/proc/self/fd", sym);
    snprintf(sym, sizeof(sym), "%s/dev/stdin", newroot); symlink("/proc/self/fd/0", sym);
    snprintf(sym, sizeof(sym), "%s/dev/stdout", newroot); symlink("/proc/self/fd/1", sym);
    snprintf(sym, sizeof(sym), "%s/dev/stderr", newroot); symlink("/proc/self/fd/2", sym);

    /* Fresh /tmp tmpfs */
    char tmpdir[PATH_MAX];
    snprintf(tmpdir, sizeof(tmpdir), "%s/tmp", newroot);
    mkdir_p(tmpdir);
    if (mount("tmpfs", tmpdir, "tmpfs", MS_NOSUID | MS_NODEV, "size=256m") != 0) die("mount /tmp");

    /* Custom caller bind mounts */
    for (int i = 0; i < nmounts; i++) {
        char dst[PATH_MAX];
        snprintf(dst, sizeof(dst), "%s%s", newroot, mounts[i].dst);
        bind_mount(mounts[i].src, dst, mounts[i].ro);
    }

    /* Fresh /proc bound to the NEW PID namespace */
    char procdir[PATH_MAX];
    snprintf(procdir, sizeof(procdir), "%s/proc", newroot);
    mkdir_p(procdir);
    if (mount("proc", procdir, "proc", MS_NOSUID | MS_NODEV | MS_NOEXEC, NULL) != 0) {
        die("mount fresh /proc");
    }

    /* pivot_root into newroot and detach oldroot */
    char oldroot[PATH_MAX];
    snprintf(oldroot, sizeof(oldroot), "%s/.oldroot", newroot);
    mkdir_p(oldroot);
    if (syscall(__NR_pivot_root, newroot, oldroot) != 0) die("pivot_root");
    if (chdir("/") != 0) die("chdir /");
    if (umount2("/.oldroot", MNT_DETACH) != 0) die("umount2 oldroot");
    rmdir("/.oldroot");

    if (check_proc) {
        char self_exe[PATH_MAX] = {0}, pid1_exe[PATH_MAX] = {0};
        ssize_t n1 = readlink("/proc/self/exe", self_exe, sizeof(self_exe) - 1);
        int e1 = (n1 < 0) ? errno : 0;
        ssize_t n2 = readlink("/proc/1/exe", pid1_exe, sizeof(pid1_exe) - 1);
        int e2 = (n2 < 0) ? errno : 0;

        /* Count visible PIDs in /proc */
        int pid_count = 0;
        DIR *d = opendir("/proc");
        if (d) {
            struct dirent *ent;
            while ((ent = readdir(d))) {
                if (ent->d_name[0] >= '1' && ent->d_name[0] <= '9') pid_count++;
            }
            closedir(d);
        }

        /* Read /proc/net/dev to verify isolated netns (only lo) */
        int net_ifaces = 0;
        char net_names[256] = {0};
        FILE *nf = fopen("/proc/net/dev", "r");
        if (nf) {
            char line[256];
            int ln = 0;
            while (fgets(line, sizeof(line), nf)) {
                ln++;
                if (ln <= 2) continue;
                char *colon = strchr(line, ':');
                if (colon) {
                    *colon = '\0';
                    char *s = line;
                    while (*s == ' ') s++;
                    if (net_names[0]) strcat(net_names, ",");
                    strcat(net_names, s);
                    net_ifaces++;
                }
            }
            fclose(nf);
        }

        printf("NS_CHECK: pid=%d uid=%u visible_pids=%d net_ifaces=%d(%s) | /proc/self/exe=%s(err=%d) | /proc/1/exe=%s(err=%d)\n",
               getpid(), getuid(), pid_count, net_ifaces, net_names,
               n1 > 0 ? self_exe : "<err>", e1, n2 > 0 ? pid1_exe : "<err>", e2);
        fflush(stdout);
        if (cmd_idx < 0 || cmd_idx >= argc) return 0;
    }

    if (exec_as_pid1) {
        execvp(argv[cmd_idx], &argv[cmd_idx]);
        fprintf(stderr, "execvp(%s): %s\n", argv[cmd_idx], strerror(errno));
        _exit(127);
    }

    /* Fork PID 2 to run the target command so PID 1 stays a proper signal-reaping init! */
    pid_t child = fork();
    if (child < 0) die("fork child");
    if (child == 0) {
        execvp(argv[cmd_idx], &argv[cmd_idx]);
        fprintf(stderr, "execvp(%s): %s\n", argv[cmd_idx], strerror(errno));
        _exit(127);
    }
    int st = 0;
    while (waitpid(child, &st, 0) < 0 && errno == EINTR) {}
    if (WIFEXITED(st)) _exit(WEXITSTATUS(st));
    if (WIFSIGNALED(st)) _exit(128 + WTERMSIG(st));
    _exit(1);
}
