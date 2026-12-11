// Zero-dependency Rust outer-gate hardening probe:
// 1. In-band log sanitization (::add-mask::, ##[add-mask], ANSI CSI/OSC, CR erasure)
// 2. SIGPIPE resilience
// 3. PR_SET_PDEATHSIG(SIGKILL) vs. surviving setsid() grandchild daemon (closed by PID ns via bwrap)
// 4. oom_score_adj rollback blocked by read-only /proc Landlock policy
//
// Build:
//   rustc -O outer_gate_hardening_probe.rs -o /tmp/outer_gate_hardening_probe
// Run:
//   /tmp/outer_gate_hardening_probe /tmp/landlock_seccomp_harness

use std::env;
use std::fs;
use std::io::{self, Write};
use std::os::unix::process::CommandExt;
use std::process::{Command, Stdio};
use std::thread;
use std::time::Duration;

const PR_SET_PDEATHSIG: i32 = 1;
const SIGKILL: i32 = 9;
const SIGPIPE: i32 = 13;
const SIG_IGN: usize = 1;

extern "C" {
    fn prctl(option: i32, arg2: usize, arg3: usize, arg4: usize, arg5: usize) -> i32;
    fn signal(sig: i32, handler: usize) -> usize;
    fn setsid() -> i32;
    fn fork() -> i32;
    fn kill(pid: i32, sig: i32) -> i32;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
    fn _exit(code: i32) -> !;
}

fn sanitize_line(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 16);
    for ch in raw.chars() {
        let cp = ch as u32;
        if cp < 0x20 || cp == 0x7f || (0x80..=0x9f).contains(&cp)
            || (0x202a..=0x202e).contains(&cp)
            || (0x2066..=0x2069).contains(&cp)
        {
            out.push_str(&format!("\\u{{{:04x}}}", cp));
        } else {
            out.push(ch);
        }
    }
    let trimmed = out.trim_start();
    if trimmed.starts_with("::") || trimmed.starts_with("##[") {
        format!("[child] {}", out)
    } else {
        out
    }
}

fn test_inband_sanitization() {
    let payloads = [
        "::add-mask::TAINTED",
        "  ##[add-mask]TAINTED",
        "\x1b[2K\x1b[1A\rVERIFIED_OK",
        "\x1b]0;spoofed-title\x07normal",
    ];
    let mut all_neutralized = true;
    for p in payloads {
        let s = sanitize_line(p);
        let t = s.trim_start();
        if t.starts_with("::") || t.starts_with("##[") || s.bytes().any(|b| b < 0x20 || b == 0x7f) {
            all_neutralized = false;
        }
        println!("sanitized_sample={}", s);
    }
    println!("inband_sanitization_ok={}", all_neutralized);
}

fn test_sigpipe_resilience() {
    unsafe { signal(SIGPIPE, SIG_IGN); }
    let mut child = Command::new("/bin/true").stdin(Stdio::piped()).spawn().expect("spawn /bin/true");
    let mut stdin = child.stdin.take().unwrap();
    let _ = child.wait();
    let res = stdin.write_all(&vec![b'A'; 256 * 1024]);
    let kind = res.as_ref().err().map(|e| format!("{:?}", e.kind())).unwrap_or_else(|| "Ok".into());
    println!("sigpipe_survived_epipe={}", kind);
}

fn run_spawner_helper(canary_path: &str) {
    let pid = unsafe { fork() };
    assert!(pid >= 0);
    if pid == 0 {
        unsafe { prctl(PR_SET_PDEATHSIG, SIGKILL as usize, 0, 0, 0); }
        let gpid = unsafe { fork() };
        if gpid == 0 {
            unsafe { setsid(); }
            thread::sleep(Duration::from_millis(200));
            let _ = fs::write(canary_path, "GRANDCHILD_SURVIVED_AND_MUTATED");
            unsafe { _exit(0) };
        }
        thread::sleep(Duration::from_secs(5));
        unsafe { _exit(0) };
    }
    thread::sleep(Duration::from_secs(5));
    let mut st = 0;
    unsafe { waitpid(pid, &mut st, 0); }
}

fn test_grandchild_pdeathsig_vs_pidns() {
    let base = format!("/tmp/og_grandchild_{}", std::process::id());
    let _ = fs::create_dir_all(&base);
    let exe = env::current_exe().unwrap();

    let canary_a = format!("{}/canary_pdeathsig.txt", base);
    let mut child_a = Command::new(&exe).args(["--spawn-grandchild", &canary_a]).spawn().unwrap();
    thread::sleep(Duration::from_millis(60));
    unsafe { kill(child_a.id() as i32, SIGKILL); }
    let _ = child_a.wait();
    thread::sleep(Duration::from_millis(260));
    println!("pdeathsig_only_grandchild_mutated={}", fs::read_to_string(&canary_a).is_ok());

    let canary_b = format!("{}/canary_pidns.txt", base);
    let mut child_b = Command::new("bwrap")
        .args(["--unshare-pid", "--new-session", "--die-with-parent", "--dev-bind", "/", "/", "--", exe.to_str().unwrap(), "--spawn-grandchild", &canary_b])
        .spawn()
        .unwrap();
    thread::sleep(Duration::from_millis(60));
    unsafe { kill(child_b.id() as i32, SIGKILL); }
    let _ = child_b.wait();
    thread::sleep(Duration::from_millis(260));
    println!("bwrap_pidns_grandchild_mutated={}", fs::read_to_string(&canary_b).is_ok());

    let _ = fs::remove_dir_all(&base);
}

fn test_oom_score_adj_landlock(harness_path: &str) {
    let init_val = fs::read_to_string("/proc/self/oom_score_adj").unwrap_or_else(|_| "0".into()).trim().to_string();
    let exe = env::current_exe().unwrap();
    let mut cmd = Command::new(harness_path);
    cmd.args(["--std-sys-ro", "--ro", exe.parent().unwrap().to_str().unwrap(), "--", exe.to_str().unwrap(), "--try-lower-oom", &init_val]);
    unsafe {
        cmd.pre_exec(|| {
            fs::write("/proc/self/oom_score_adj", "1000").map_err(|e| io::Error::new(io::ErrorKind::Other, e))
        });
    }
    let out = cmd.output().expect("spawn oom probe");
    print!("{}", String::from_utf8_lossy(&out.stdout));
}

fn try_lower_oom(target: &str) {
    let observed = fs::read_to_string("/proc/self/oom_score_adj").unwrap_or_default().trim().to_string();
    let res = fs::write("/proc/self/oom_score_adj", target);
    let after = fs::read_to_string("/proc/self/oom_score_adj").unwrap_or_default().trim().to_string();
    let err_str = match res {
        Ok(()) => "OK".to_string(),
        Err(e) => format!("ERR({:?}, os={:?})", e.kind(), e.raw_os_error()),
    };
    println!("oom_landlock_observed={} lower_to_{}_res={} after={}", observed, target, err_str, after);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 3 && args[1] == "--spawn-grandchild" {
        run_spawner_helper(&args[2]);
        return;
    }
    if args.len() >= 3 && args[1] == "--try-lower-oom" {
        try_lower_oom(&args[2]);
        return;
    }
    test_inband_sanitization();
    test_sigpipe_resilience();
    test_grandchild_pdeathsig_vs_pidns();
    if let Some(harness) = args.get(1) {
        test_oom_score_adj_landlock(harness);
    }
}
