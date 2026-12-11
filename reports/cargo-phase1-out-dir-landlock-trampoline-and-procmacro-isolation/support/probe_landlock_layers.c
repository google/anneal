/*
 * Standalone probe verifying:
 *   1. Monotonic intersection of stacked Landlock domains (outer Phase-1 domain
 *      denying secret/ + allowing target/ RW, composed with inner trampoline
 *      domain granting RO on / and RW strictly on target/out/).
 *   2. Kernel LANDLOCK_MAX_NUM_LAYERS = 16 limit (layers 1..16 succeed, layer
 *      17 returns -E2BIG).
 *
 * Build & run:
 *   gcc -O2 -Wall -Wextra -o /tmp/probe_landlock_layers probe_landlock_layers.c
 *   /tmp/probe_landlock_layers
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/landlock.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#ifndef SYS_landlock_create_ruleset
#define SYS_landlock_create_ruleset 444
#define SYS_landlock_add_rule 445
#define SYS_landlock_restrict_self 446
#endif

static int add_rule(int fd, const char *p, uint64_t access) {
    int pfd = open(p, O_PATH | O_CLOEXEC);
    if (pfd < 0) return -1;
    struct landlock_path_beneath_attr a = { .allowed_access = access, .parent_fd = pfd };
    int r = (int)syscall(SYS_landlock_add_rule, fd, LANDLOCK_RULE_PATH_BENEATH, &a, 0);
    int e = errno;
    close(pfd);
    errno = e;
    return r;
}

static int restrict_layer(const char *rw_path, const char *ro_path) {
    uint64_t handled = LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_WRITE_FILE |
                       LANDLOCK_ACCESS_FS_READ_DIR | LANDLOCK_ACCESS_FS_MAKE_REG |
                       LANDLOCK_ACCESS_FS_REMOVE_FILE | LANDLOCK_ACCESS_FS_TRUNCATE;
    struct landlock_ruleset_attr attr;
    memset(&attr, 0, sizeof(attr));
    attr.handled_access_fs = handled;
    int rfd = (int)syscall(SYS_landlock_create_ruleset, &attr,
                           offsetof(struct landlock_ruleset_attr, handled_access_net), 0);
    if (rfd < 0) return -errno;
    if (ro_path) {
        if (add_rule(rfd, ro_path, LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR) < 0) {
            int e = errno; close(rfd); return -e;
        }
    }
    if (rw_path) {
        if (add_rule(rfd, rw_path, handled) < 0) {
            int e = errno; close(rfd); return -e;
        }
    }
    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) < 0) {
        int e = errno; close(rfd); return -e;
    }
    int ret = (int)syscall(SYS_landlock_restrict_self, rfd, 0);
    int e = errno;
    close(rfd);
    return ret == 0 ? 0 : -e;
}

int main(void) {
    long abi = syscall(SYS_landlock_create_ruleset, NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
    printf("landlock_abi=%ld\n", abi);

    char base[] = "/tmp/ll_layers_probe_XXXXXX";
    if (!mkdtemp(base)) {
        perror("mkdtemp");
        return 1;
    }

    char secret_dir[256], secret_file[256], target_dir[256], out_dir[256], sib_file[256], ok_file[256];
    snprintf(secret_dir, sizeof(secret_dir), "%s/secret", base);
    snprintf(secret_file, sizeof(secret_file), "%s/secret/token.txt", base);
    snprintf(target_dir, sizeof(target_dir), "%s/target", base);
    snprintf(out_dir, sizeof(out_dir), "%s/target/out", base);
    snprintf(sib_file, sizeof(sib_file), "%s/target/sibling.txt", base);
    snprintf(ok_file, sizeof(ok_file), "%s/target/out/allowed.txt", base);
    mkdir(secret_dir, 0755);
    mkdir(target_dir, 0755);
    mkdir(out_dir, 0755);

    int fd = open(secret_file, O_CREAT | O_WRONLY | O_TRUNC, 0644);
    if (fd >= 0) { (void)write(fd, "TOPSECRET\n", 10); close(fd); }
    fd = open(sib_file, O_CREAT | O_WRONLY | O_TRUNC, 0644);
    if (fd >= 0) { (void)write(fd, "SIBLING\n", 8); close(fd); }

    pid_t pid = fork();
    if (pid == 0) {
        int r1 = restrict_layer(target_dir, NULL);
        int o_sec = open(secret_file, O_RDONLY);
        int o_sec_err = o_sec < 0 ? errno : 0;
        if (o_sec >= 0) close(o_sec);
        int o_sib = open(sib_file, O_WRONLY | O_APPEND);
        int o_sib_err = o_sib < 0 ? errno : 0;
        if (o_sib >= 0) close(o_sib);

        int r2 = restrict_layer(out_dir, "/");
        int i_sec = open(secret_file, O_RDONLY);
        int i_sec_err = i_sec < 0 ? errno : 0;
        if (i_sec >= 0) close(i_sec);
        int i_sib = open(sib_file, O_WRONLY | O_APPEND);
        int i_sib_err = i_sib < 0 ? errno : 0;
        if (i_sib >= 0) close(i_sib);
        int i_sib_ro = open(sib_file, O_RDONLY);
        int i_sib_ro_err = i_sib_ro < 0 ? errno : 0;
        if (i_sib_ro >= 0) close(i_sib_ro);
        int i_out = open(ok_file, O_CREAT | O_WRONLY | O_TRUNC, 0644);
        int i_out_err = i_out < 0 ? errno : 0;
        if (i_out >= 0) { (void)write(i_out, "OK\n", 3); close(i_out); }

        printf("compose outer_rc=%d inner_rc=%d | outer(secret_ro=%d sib_wr=%d) | inner(secret_ro=%d sib_wr=%d sib_ro=%d out_wr=%d)\n",
               r1, r2, o_sec_err, o_sib_err, i_sec_err, i_sib_err, i_sib_ro_err, i_out_err);
        _exit(0);
    }
    int status = 0;
    waitpid(pid, &status, 0);

    /* Clean up temp dir before stacking layers (which restricts FS access). */
    unlink(ok_file);
    unlink(sib_file);
    unlink(secret_file);
    rmdir(out_dir);
    rmdir(target_dir);
    rmdir(secret_dir);
    rmdir(base);

    for (int layer = 1; layer <= 17; layer++) {
        int r = restrict_layer(NULL, "/");
        printf("layer_%02d=%d%s\n", layer, r, (r == -E2BIG) ? " (E2BIG)" : "");
    }
    return 0;
}
