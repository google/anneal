#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/landlock.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#ifndef LANDLOCK_ACCESS_FS_IOCTL_DEV
#define LANDLOCK_ACCESS_FS_IOCTL_DEV (1ULL << 15)
#endif
#ifndef LANDLOCK_ACCESS_FS_RESOLVE_UNIX
#define LANDLOCK_ACCESS_FS_RESOLVE_UNIX (1ULL << 16)
#endif
#ifndef LANDLOCK_RESTRICT_SELF_LOG_SAME_EXEC_OFF
#define LANDLOCK_RESTRICT_SELF_LOG_SAME_EXEC_OFF (1U << 0)
#endif
#ifndef LANDLOCK_RESTRICT_SELF_LOG_NEW_EXEC_ON
#define LANDLOCK_RESTRICT_SELF_LOG_NEW_EXEC_ON (1U << 1)
#endif
#ifndef LANDLOCK_RESTRICT_SELF_LOG_SUBDOMAINS_OFF
#define LANDLOCK_RESTRICT_SELF_LOG_SUBDOMAINS_OFF (1U << 2)
#endif
#ifndef LANDLOCK_RESTRICT_SELF_TSYNC
#define LANDLOCK_RESTRICT_SELF_TSYNC (1U << 3)
#endif

static int ll_create_ruleset(const struct landlock_ruleset_attr *attr, size_t size, __u32 flags) {
    return (int)syscall(__NR_landlock_create_ruleset, attr, size, flags);
}

static int ll_add_rule(int ruleset_fd, enum landlock_rule_type type, const void *attr, __u32 flags) {
    return (int)syscall(__NR_landlock_add_rule, ruleset_fd, type, attr, flags);
}

static int ll_restrict_self(int ruleset_fd, __u32 flags) {
    return (int)syscall(__NR_landlock_restrict_self, ruleset_fd, flags);
}

/* Rights bitmasks */
#define LL_FS_ALL_ABI6_8  ((1ULL << 16) - 1ULL) /* 0x0FFFF (bits 0..15) */
#define LL_FS_ALL_ABI9    ((1ULL << 17) - 1ULL) /* 0x1FFFF (bits 0..16) */
#define LL_NET_ALL        (LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP)
#define LL_SCOPE_ALL      (LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET | LANDLOCK_SCOPE_SIGNAL)

#define LL_RO_DIR_DATA    (LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR)
#define LL_RO_DIR_EXEC    (LL_RO_DIR_DATA | LANDLOCK_ACCESS_FS_EXECUTE)
#define LL_RW_BASE        (LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR | \
                           LANDLOCK_ACCESS_FS_WRITE_FILE | LANDLOCK_ACCESS_FS_TRUNCATE | \
                           LANDLOCK_ACCESS_FS_REMOVE_FILE | LANDLOCK_ACCESS_FS_REMOVE_DIR | \
                           LANDLOCK_ACCESS_FS_MAKE_REG | LANDLOCK_ACCESS_FS_MAKE_DIR | \
                           LANDLOCK_ACCESS_FS_MAKE_SYM)
#define LL_RW_EXEC        (LL_RW_BASE | LANDLOCK_ACCESS_FS_EXECUTE)
#define LL_DEV_RW         (LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_WRITE_FILE | LANDLOCK_ACCESS_FS_TRUNCATE)

static void add_path_rule(int rs, const char *path, uint64_t access, uint64_t handled_fs) {
    int fd = open(path, O_PATH | O_CLOEXEC);
    if (fd < 0) {
        if (errno == ENOENT) return;
        fprintf(stderr, "open(%s): %s\n", path, strerror(errno));
        exit(97);
    }
    struct stat st;
    if (fstat(fd, &st) != 0) {
        perror("fstat");
        exit(97);
    }
    uint64_t eff = access & handled_fs;
    /* File-only rules cannot carry directory-only rights */
    if (!S_ISDIR(st.st_mode)) {
        uint64_t file_only = LANDLOCK_ACCESS_FS_EXECUTE | LANDLOCK_ACCESS_FS_WRITE_FILE |
                             LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_TRUNCATE |
                             LANDLOCK_ACCESS_FS_IOCTL_DEV | LANDLOCK_ACCESS_FS_RESOLVE_UNIX;
        eff &= file_only;
    }
    struct landlock_path_beneath_attr attr = {
        .allowed_access = eff,
        .parent_fd = fd,
    };
    if (ll_add_rule(rs, LANDLOCK_RULE_PATH_BENEATH, &attr, 0) != 0) {
        fprintf(stderr, "landlock_add_rule(%s, 0x%llx): %s\n",
                path, (unsigned long long)eff, strerror(errno));
        close(fd);
        exit(98);
    }
    close(fd);
}

static void create_file(const char *path, const char *content) {
    int fd = open(path, O_CREAT | O_WRONLY | O_TRUNC, 0644);
    if (fd < 0) { perror(path); exit(99); }
    if (write(fd, content, strlen(content)) < 0) { perror("write"); exit(99); }
    close(fd);
}

static const char *errname(int e) {
    switch (e) {
        case 0: return "OK";
        case EACCES: return "EACCES";
        case EXDEV: return "EXDEV";
        case EPERM: return "EPERM";
        case ENOENT: return "ENOENT";
        case EINVAL: return "EINVAL";
        case EOPNOTSUPP: return "EOPNOTSUPP";
        default: return strerror(e);
    }
}

static void *tsync_worker(void *arg) {
    volatile int *flag = (volatile int *)arg;
    while (*flag == 0) usleep(1000);
    /* Try opening /etc/hostname after TSYNC restricted us */
    int fd = open("/etc/hostname", O_RDONLY);
    int e = (fd < 0) ? errno : 0;
    if (fd >= 0) close(fd);
    return (void *)(intptr_t)e;
}

static int run_selftest(const char *base_dir) {
    int abi = ll_create_ruleset(NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
    int errata = ll_create_ruleset(NULL, 0, LANDLOCK_CREATE_RULESET_ERRATA);
    printf("HOST_LANDLOCK_ABI=%d ERRATA=0x%x\n", abi, errata);

    /* Test ABI 7 log flags and ABI 8 TSYNC across threads */
    pid_t p = fork();
    if (p == 0) {
        struct landlock_ruleset_attr attr = {
            .handled_access_fs = LL_FS_ALL_ABI6_8,
            .handled_access_net = LL_NET_ALL,
            .scoped = LL_SCOPE_ALL,
        };
        int rs = ll_create_ruleset(&attr, sizeof(attr), 0);
        if (rs < 0) { printf("ABI7_8_CREATE=ERR(%d)\n", errno); _exit(1); }
        volatile int flag = 0;
        pthread_t th;
        pthread_create(&th, NULL, tsync_worker, (void *)&flag);
        prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
        int rc = ll_restrict_self(rs, LANDLOCK_RESTRICT_SELF_LOG_NEW_EXEC_ON |
                                      LANDLOCK_RESTRICT_SELF_LOG_SUBDOMAINS_OFF |
                                      LANDLOCK_RESTRICT_SELF_TSYNC);
        int e = (rc < 0) ? errno : 0;
        flag = 1;
        void *res = NULL;
        pthread_join(th, &res);
        int th_err = (int)(intptr_t)res;
        printf("ABI7_LOG_AND_ABI8_TSYNC restrict=%s(%d) sibling_thread_open_etc_hostname=%s(%d)\n",
               errname(e), e, errname(th_err), th_err);
        close(rs);
        _exit(0);
    }
    waitpid(p, NULL, 0);

    /* Create test directory tree under base_dir */
    char src_ro[512], src_ro_ref[512], target_dir[512], target_sub[512], out_dir[512];
    char tmp_rw_exec[512], tmp_rw_noexec[512], sib_rw_noref[512], unmentioned[512];
    snprintf(src_ro, sizeof(src_ro), "%s/src_ro", base_dir);
    snprintf(src_ro_ref, sizeof(src_ro_ref), "%s/src_ro_ref", base_dir);
    snprintf(target_dir, sizeof(target_dir), "%s/target", base_dir);
    snprintf(target_sub, sizeof(target_sub), "%s/target/sub", base_dir);
    snprintf(out_dir, sizeof(out_dir), "%s/out_dir", base_dir);
    snprintf(tmp_rw_exec, sizeof(tmp_rw_exec), "%s/tmp_exec", base_dir);
    snprintf(tmp_rw_noexec, sizeof(tmp_rw_noexec), "%s/tmp_noexec", base_dir);
    snprintf(sib_rw_noref, sizeof(sib_rw_noref), "%s/sib_noref", base_dir);
    snprintf(unmentioned, sizeof(unmentioned), "%s/unmentioned", base_dir);

    mkdir(src_ro, 0755); mkdir(src_ro_ref, 0755);
    mkdir(target_dir, 0755); mkdir(target_sub, 0755);
    mkdir(out_dir, 0755); mkdir(tmp_rw_exec, 0755);
    mkdir(tmp_rw_noexec, 0755); mkdir(sib_rw_noref, 0755);
    mkdir(unmentioned, 0755);

    /* Test 3 modes:
     * Mode 0: REFER omitted from handled_access_fs (ABI-1 legacy default-deny behavior)
     * Mode 1: REFER handled in handled_access_fs, NOT granted on any dir
     * Mode 2: REFER handled in handled_access_fs, granted ONLY on target, out_dir, tmp_exec, tmp_noexec (and src_ro_ref for escalation test)
     */
    const char *mode_names[3] = {
        "M0_REFER_UNHANDLED",
        "M1_REFER_HANDLED_NOT_GRANTED",
        "M2_REFER_GRANTED_WRITABLE_ONLY"
    };

    for (int mode = 0; mode < 3; mode++) {
        /* Fresh files per mode */
        char f1[512], f2[512], f3[512], f4[512], f5[512], f6[512], f7[512], f8[512], f9[512], f10[512], f11[512];
        snprintf(f1, sizeof(f1), "%s/same_src_%d", target_dir, mode);
        snprintf(f2, sizeof(f2), "%s/cross_in_target_%d", target_dir, mode);
        snprintf(f3, sizeof(f3), "%s/from_tmp_exec_%d", tmp_rw_exec, mode);
        snprintf(f4, sizeof(f4), "%s/from_tmp_noexec_%d", tmp_rw_noexec, mode);
        snprintf(f5, sizeof(f5), "%s/from_out_%d", out_dir, mode);
        snprintf(f6, sizeof(f6), "%s/secret_%d", src_ro, mode);
        snprintf(f7, sizeof(f7), "%s/secret_ref_%d", src_ro_ref, mode);
        snprintf(f8, sizeof(f8), "%s/payload_%d", target_dir, mode);
        snprintf(f9, sizeof(f9), "%s/from_sib_%d", sib_rw_noref, mode);
        snprintf(f10, sizeof(f10), "%s/to_sib_%d", target_dir, mode);
        snprintf(f11, sizeof(f11), "%s/unm_%d", unmentioned, mode);

        create_file(f1, "a"); create_file(f2, "b"); create_file(f3, "c");
        create_file(f4, "d"); create_file(f5, "e"); create_file(f6, "s1");
        create_file(f7, "s2"); create_file(f8, "p"); create_file(f9, "sib");
        create_file(f10, "tsib"); create_file(f11, "u");

        pid_t c = fork();
        if (c == 0) {
            uint64_t handled_fs = LL_FS_ALL_ABI9;
            if (mode == 0) handled_fs &= ~LANDLOCK_ACCESS_FS_REFER;

            struct landlock_ruleset_attr attr = {
                .handled_access_fs = handled_fs,
                .handled_access_net = LL_NET_ALL,
                .scoped = LL_SCOPE_ALL,
            };
            int rs = ll_create_ruleset(&attr, sizeof(attr), 0);
            if (rs < 0) { perror("ll_create_ruleset"); _exit(1); }

            uint64_t ref = (mode == 2) ? LANDLOCK_ACCESS_FS_REFER : 0;

            add_path_rule(rs, src_ro, LL_RO_DIR_DATA, handled_fs);
            add_path_rule(rs, src_ro_ref, LL_RO_DIR_DATA | ref, handled_fs);
            add_path_rule(rs, target_dir, LL_RW_EXEC | ref, handled_fs);
            add_path_rule(rs, out_dir, LL_RW_EXEC | ref, handled_fs);
            add_path_rule(rs, tmp_rw_exec, LL_RW_EXEC | ref, handled_fs);
            add_path_rule(rs, tmp_rw_noexec, LL_RW_BASE | ref, handled_fs); /* NO EXECUTE! */
            add_path_rule(rs, sib_rw_noref, LL_RW_EXEC, handled_fs); /* NO REFER! */
            /* unmentioned has NO rule at all */

            prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
            if (ll_restrict_self(rs, 0) != 0) { perror("ll_restrict_self"); _exit(2); }
            close(rs);

            printf("\n=== %s (handled_fs=0x%llx) ===\n", mode_names[mode], (unsigned long long)handled_fs);
            char dst[512];
            int rc, e;

            /* 1. Same-dir rename inside target/ */
            snprintf(dst, sizeof(dst), "%s/same_dst_%d", target_dir, mode);
            rc = rename(f1, dst); e = rc < 0 ? errno : 0;
            printf("  same_dir_rename(target->target)             : %s(%d)\n", errname(e), e);

            /* 2. Cross-dir rename inside target/ -> target/sub/ */
            snprintf(dst, sizeof(dst), "%s/cross_in_target_%d", target_sub, mode);
            rc = rename(f2, dst); e = rc < 0 ? errno : 0;
            printf("  cross_dir_rename(target->target/sub)        : %s(%d)\n", errname(e), e);

            /* 3. Cross-dir rename tmp_exec (RW+EXEC+REFER) -> target (RW+EXEC+REFER) */
            snprintf(dst, sizeof(dst), "%s/from_tmp_exec_%d", target_dir, mode);
            rc = rename(f3, dst); e = rc < 0 ? errno : 0;
            printf("  cross_dir_rename(tmp_exec->target)          : %s(%d)\n", errname(e), e);

            /* 4. Cross-dir rename tmp_noexec (RW+REFER, NO EXEC) -> target (RW+EXEC+REFER) [privilege gain!] */
            snprintf(dst, sizeof(dst), "%s/from_tmp_noexec_%d", target_dir, mode);
            rc = rename(f4, dst); e = rc < 0 ? errno : 0;
            printf("  cross_dir_rename(tmp_noexec->target_exec)   : %s(%d)\n", errname(e), e);

            /* 5. Cross-dir rename target_exec -> tmp_noexec [privilege DROP: allowed with REFER?] */
            snprintf(dst, sizeof(dst), "%s/from_out_to_noexec_%d", tmp_rw_noexec, mode);
            rc = rename(f5, dst); e = rc < 0 ? errno : 0;
            printf("  cross_dir_rename(out_exec->tmp_noexec)      : %s(%d)\n", errname(e), e);

            /* 6. NEG: rename RO src_ro -> target */
            snprintf(dst, sizeof(dst), "%s/stolen_rename_%d", target_dir, mode);
            rc = rename(f6, dst); e = rc < 0 ? errno : 0;
            printf("  NEG_rename(src_ro->target)                  : %s(%d)\n", errname(e), e);

            /* 7. NEG: hardlink RO src_ro (no REFER) -> target (RW+REFER) */
            snprintf(dst, sizeof(dst), "%s/stolen_link_%d", target_dir, mode);
            rc = link(f6, dst); e = rc < 0 ? errno : 0;
            printf("  NEG_link(src_ro_noref->target)              : %s(%d)\n", errname(e), e);

            /* 8. NEG: hardlink RO src_ro_ref (HAS REFER, RO) -> target (RW+REFER) [privilege gain!] */
            snprintf(dst, sizeof(dst), "%s/escalated_link_%d", target_dir, mode);
            rc = link(f7, dst); e = rc < 0 ? errno : 0;
            printf("  NEG_link(src_ro_with_ref->target_rw)        : %s(%d)\n", errname(e), e);

            /* 9. NEG: rename target -> src_ro */
            snprintf(dst, sizeof(dst), "%s/injected_%d", src_ro, mode);
            rc = rename(f8, dst); e = rc < 0 ? errno : 0;
            printf("  NEG_rename(target->src_ro)                  : %s(%d)\n", errname(e), e);

            /* 10. NEG: rename sibling_rw_noref -> target */
            snprintf(dst, sizeof(dst), "%s/from_sib_%d", target_dir, mode);
            rc = rename(f9, dst); e = rc < 0 ? errno : 0;
            printf("  NEG_rename(sib_rw_noref->target)            : %s(%d)\n", errname(e), e);

            /* 11. NEG: rename target -> sibling_rw_noref */
            snprintf(dst, sizeof(dst), "%s/to_sib_%d", sib_rw_noref, mode);
            rc = rename(f10, dst); e = rc < 0 ? errno : 0;
            printf("  NEG_rename(target->sib_rw_noref)            : %s(%d)\n", errname(e), e);

            /* 12. NEG: rename unmentioned -> target */
            snprintf(dst, sizeof(dst), "%s/from_unm_%d", target_dir, mode);
            rc = rename(f11, dst); e = rc < 0 ? errno : 0;
            printf("  NEG_rename(unmentioned->target)             : %s(%d)\n", errname(e), e);

            /* 13. NEG: link target -> unmentioned */
            snprintf(dst, sizeof(dst), "%s/to_unm_%d", unmentioned, mode);
            rc = link(f8, dst); e = rc < 0 ? errno : 0;
            printf("  NEG_link(target->unmentioned)               : %s(%d)\n", errname(e), e);

            _exit(0);
        }
        waitpid(c, NULL, 0);
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 3 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest(argv[2]);
    }

    /* Generic Landlock launcher:
     * --abi 6|7|8|9
     * --refer-handled 0|1 (default 1)
     * --ro-data <path>
     * --ro-exec <path>
     * --rw <path>
     * --rw-exec <path>
     * --rw-refer <path>
     * --rw-exec-refer <path>
     * --dev-rw <path>
     * --dev-ro <path>
     * -- <cmd...>
     */
    int abi = 9;
    int refer_handled = 1;
    uint32_t restrict_flags = 0;

    typedef struct { const char *path; uint64_t rights; } RuleSpec;
    RuleSpec rules[256];
    int nrules = 0;
    int cmd_idx = -1;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--") == 0) {
            cmd_idx = i + 1;
            break;
        } else if (strcmp(argv[i], "--abi") == 0 && i + 1 < argc) {
            abi = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--refer-handled") == 0 && i + 1 < argc) {
            refer_handled = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--tsync") == 0) {
            restrict_flags |= LANDLOCK_RESTRICT_SELF_TSYNC;
        } else if (strcmp(argv[i], "--log-new-exec") == 0) {
            restrict_flags |= LANDLOCK_RESTRICT_SELF_LOG_NEW_EXEC_ON;
        } else if (strcmp(argv[i], "--ro-data") == 0 && i + 1 < argc) {
            rules[nrules++] = (RuleSpec){ argv[++i], LL_RO_DIR_DATA };
        } else if (strcmp(argv[i], "--ro-exec") == 0 && i + 1 < argc) {
            rules[nrules++] = (RuleSpec){ argv[++i], LL_RO_DIR_EXEC };
        } else if (strcmp(argv[i], "--rw") == 0 && i + 1 < argc) {
            rules[nrules++] = (RuleSpec){ argv[++i], LL_RW_BASE };
        } else if (strcmp(argv[i], "--rw-exec") == 0 && i + 1 < argc) {
            rules[nrules++] = (RuleSpec){ argv[++i], LL_RW_EXEC };
        } else if (strcmp(argv[i], "--rw-refer") == 0 && i + 1 < argc) {
            rules[nrules++] = (RuleSpec){ argv[++i], LL_RW_BASE | LANDLOCK_ACCESS_FS_REFER };
        } else if (strcmp(argv[i], "--rw-exec-refer") == 0 && i + 1 < argc) {
            rules[nrules++] = (RuleSpec){ argv[++i], LL_RW_EXEC | LANDLOCK_ACCESS_FS_REFER };
        } else if (strcmp(argv[i], "--dev-rw") == 0 && i + 1 < argc) {
            rules[nrules++] = (RuleSpec){ argv[++i], LL_DEV_RW };
        } else if (strcmp(argv[i], "--dev-ro") == 0 && i + 1 < argc) {
            rules[nrules++] = (RuleSpec){ argv[++i], LANDLOCK_ACCESS_FS_READ_FILE };
        } else if (strcmp(argv[i], "--custom") == 0 && i + 2 < argc) {
            const char *p = argv[++i];
            uint64_t m = strtoull(argv[++i], NULL, 0);
            rules[nrules++] = (RuleSpec){ p, m };
        } else {
            fprintf(stderr, "Unknown arg: %s\n", argv[i]);
            return 2;
        }
    }

    if (cmd_idx < 0 || cmd_idx >= argc) {
        fprintf(stderr, "Usage: %s --selftest <dir> | [options] -- <cmd...>\n", argv[0]);
        return 2;
    }

    uint64_t handled_fs = (abi >= 9) ? LL_FS_ALL_ABI9 : LL_FS_ALL_ABI6_8;
    if (!refer_handled) handled_fs &= ~LANDLOCK_ACCESS_FS_REFER;

    struct landlock_ruleset_attr attr = {
        .handled_access_fs = handled_fs,
        .handled_access_net = LL_NET_ALL,
        .scoped = LL_SCOPE_ALL,
    };
    int rs = ll_create_ruleset(&attr, sizeof(attr), 0);
    if (rs < 0) {
        perror("landlock_create_ruleset");
        return 96;
    }

    for (int i = 0; i < nrules; i++) {
        add_path_rule(rs, rules[i].path, rules[i].rights, handled_fs);
    }

    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) {
        perror("prctl(NO_NEW_PRIVS)");
        return 95;
    }
    if (ll_restrict_self(rs, restrict_flags) != 0) {
        perror("landlock_restrict_self");
        return 94;
    }
    close(rs);

    execvp(argv[cmd_idx], &argv[cmd_idx]);
    fprintf(stderr, "execvp(%s): %s\n", argv[cmd_idx], strerror(errno));
    return 127;
}
