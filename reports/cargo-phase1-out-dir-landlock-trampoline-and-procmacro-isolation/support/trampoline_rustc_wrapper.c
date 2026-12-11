/*
 * Minimal C RUSTC_WRAPPER that wraps Cargo build_script_* binaries with
 * build_script_trampoline (moving the compiled binary to <bin>.real and
 * installing the trampoline at <bin>).
 *
 * Environment:
 *   BS_TRAMPOLINE_BIN  - path to compiled build_script_trampoline executable
 *   BS_TRAMPOLINE_LOG  - optional path to append wrapped binary paths
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

static int copy_file(const char *src, const char *dst) {
    int in_fd = open(src, O_RDONLY);
    if (in_fd < 0) return -1;
    int out_fd = open(dst, O_CREAT | O_WRONLY | O_TRUNC, 0755);
    if (out_fd < 0) {
        int e = errno;
        close(in_fd);
        errno = e;
        return -1;
    }
    char buf[16384];
    ssize_t n;
    while ((n = read(in_fd, buf, sizeof(buf))) > 0) {
        ssize_t off = 0;
        while (off < n) {
            ssize_t w = write(out_fd, buf + off, (size_t)(n - off));
            if (w < 0) {
                int e = errno;
                close(in_fd);
                close(out_fd);
                errno = e;
                return -1;
            }
            off += w;
        }
    }
    int e = (n < 0) ? errno : 0;
    close(in_fd);
    close(out_fd);
    if (e != 0) {
        errno = e;
        return -1;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "trampoline_rustc_wrapper: missing rustc argv\n");
        return 2;
    }

    const char *crate_name = NULL;
    const char *out_dir = NULL;
    const char *extra_filename = "";
    const char *output_file = NULL;
    bool is_bin = false;

    for (int i = 2; i < argc; i++) {
        const char *a = argv[i];
        if (strcmp(a, "--crate-name") == 0 && i + 1 < argc) {
            crate_name = argv[++i];
        } else if (strncmp(a, "--crate-name=", 13) == 0) {
            crate_name = a + 13;
        } else if (strcmp(a, "--crate-type") == 0 && i + 1 < argc) {
            if (strcmp(argv[++i], "bin") == 0) is_bin = true;
        } else if (strncmp(a, "--crate-type=", 13) == 0) {
            if (strcmp(a + 13, "bin") == 0) is_bin = true;
        } else if (strcmp(a, "--out-dir") == 0 && i + 1 < argc) {
            out_dir = argv[++i];
        } else if (strncmp(a, "--out-dir=", 10) == 0) {
            out_dir = a + 10;
        } else if (strcmp(a, "-o") == 0 && i + 1 < argc) {
            output_file = argv[++i];
        } else if (strcmp(a, "-C") == 0 && i + 1 < argc) {
            const char *v = argv[++i];
            if (strncmp(v, "extra-filename=", 15) == 0) {
                extra_filename = v + 15;
            }
        } else if (strncmp(a, "-Cextra-filename=", 17) == 0) {
            extra_filename = a + 17;
        }
    }

    /* Fast path: non-build-script crates exec rustc directly with zero fork overhead. */
    if (!crate_name || strncmp(crate_name, "build_script_", 13) != 0 || !is_bin) {
        execvp(argv[1], &argv[1]);
        perror("trampoline_rustc_wrapper: execvp");
        return 127;
    }

    pid_t pid = fork();
    if (pid < 0) {
        perror("trampoline_rustc_wrapper: fork");
        return 126;
    }
    if (pid == 0) {
        execvp(argv[1], &argv[1]);
        perror("trampoline_rustc_wrapper: execvp");
        _exit(127);
    }

    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) {
            perror("trampoline_rustc_wrapper: waitpid");
            return 126;
        }
    }
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        return WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);
    }

    char target_bin[4096];
    if (output_file) {
        snprintf(target_bin, sizeof(target_bin), "%s", output_file);
    } else if (out_dir) {
        snprintf(target_bin, sizeof(target_bin), "%s/%s%s", out_dir, crate_name, extra_filename);
    } else {
        return 0;
    }

    struct stat st;
    if (stat(target_bin, &st) != 0) {
        return 0;
    }

    const char *tramp = getenv("BS_TRAMPOLINE_BIN");
    if (!tramp || !tramp[0]) {
        fprintf(stderr, "trampoline_rustc_wrapper: BS_TRAMPOLINE_BIN unset\n");
        return 126;
    }

    char real_bin[4104];
    snprintf(real_bin, sizeof(real_bin), "%s.real", target_bin);
    if (rename(target_bin, real_bin) < 0) {
        perror("trampoline_rustc_wrapper: rename");
        return 126;
    }
    if (link(tramp, target_bin) < 0) {
        if (copy_file(tramp, target_bin) < 0) {
            perror("trampoline_rustc_wrapper: install trampoline");
            return 126;
        }
    }

    const char *log_path = getenv("BS_TRAMPOLINE_LOG");
    if (log_path && log_path[0]) {
        FILE *f = fopen(log_path, "a");
        if (f) {
            fprintf(f, "%s\n", target_bin);
            fclose(f);
        }
    }
    return 0;
}
