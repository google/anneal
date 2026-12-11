#![feature(rustc_private)]

//! Standalone `rustc_private` 1.102 driver installing `VerifyingFileLoader` plus
//! optional zero-dependency Linux Landlock ABI v3 confinement (`REFER | TRUNCATE`).
//!
//! Environment variables:
//!   VFL_ALLOWED_DIRS  - colon-separated canonical directory prefixes allowed by VerifyingFileLoader
//!   VFL_EXISTS_MODE   - "deny" (default: file_exists returns false for denied paths) or "pass"
//!   VFL_LANDLOCK_DIRS - colon-separated directories granted Landlock read/exec access
//!   VFL_LANDLOCK_RW   - colon-separated directories granted Landlock read+write+refer+truncate access

extern crate rustc_driver;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;

use std::ffi::CString;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::path::{Component, Path, PathBuf};
use std::sync::{Arc, Mutex};

use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface::Compiler;
use rustc_middle::ty::TyCtxt;
use rustc_span::source_map::{FileLoader, RealFileLoader};

// Raw Linux x86_64 Landlock syscall numbers (ABI v3+, Linux >= 6.2).
const SYS_LANDLOCK_CREATE_RULESET: i64 = 444;
const SYS_LANDLOCK_ADD_RULE: i64 = 445;
const SYS_LANDLOCK_RESTRICT_SELF: i64 = 446;

const LANDLOCK_RULE_PATH_BENEATH: u32 = 1;
const PR_SET_NO_NEW_PRIVS: i32 = 38;

const LANDLOCK_ACCESS_FS_EXECUTE: u64 = 1 << 0;
const LANDLOCK_ACCESS_FS_WRITE_FILE: u64 = 1 << 1;
const LANDLOCK_ACCESS_FS_READ_FILE: u64 = 1 << 2;
const LANDLOCK_ACCESS_FS_READ_DIR: u64 = 1 << 3;
const LANDLOCK_ACCESS_FS_REMOVE_DIR: u64 = 1 << 4;
const LANDLOCK_ACCESS_FS_REMOVE_FILE: u64 = 1 << 5;
const LANDLOCK_ACCESS_FS_MAKE_CHAR: u64 = 1 << 6;
const LANDLOCK_ACCESS_FS_MAKE_DIR: u64 = 1 << 7;
const LANDLOCK_ACCESS_FS_MAKE_REG: u64 = 1 << 8;
const LANDLOCK_ACCESS_FS_MAKE_SOCK: u64 = 1 << 9;
const LANDLOCK_ACCESS_FS_MAKE_FIFO: u64 = 1 << 10;
const LANDLOCK_ACCESS_FS_MAKE_BLOCK: u64 = 1 << 11;
const LANDLOCK_ACCESS_FS_MAKE_SYM: u64 = 1 << 12;
const LANDLOCK_ACCESS_FS_REFER: u64 = 1 << 13;
const LANDLOCK_ACCESS_FS_TRUNCATE: u64 = 1 << 14;

const FS_RO: u64 =
    LANDLOCK_ACCESS_FS_EXECUTE | LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR;
const FS_RW: u64 = FS_RO
    | LANDLOCK_ACCESS_FS_WRITE_FILE
    | LANDLOCK_ACCESS_FS_REMOVE_DIR
    | LANDLOCK_ACCESS_FS_REMOVE_FILE
    | LANDLOCK_ACCESS_FS_MAKE_DIR
    | LANDLOCK_ACCESS_FS_MAKE_REG
    | LANDLOCK_ACCESS_FS_MAKE_SYM
    | LANDLOCK_ACCESS_FS_REFER
    | LANDLOCK_ACCESS_FS_TRUNCATE;
const FS_HANDLED_V3: u64 = FS_RW
    | LANDLOCK_ACCESS_FS_MAKE_CHAR
    | LANDLOCK_ACCESS_FS_MAKE_SOCK
    | LANDLOCK_ACCESS_FS_MAKE_FIFO
    | LANDLOCK_ACCESS_FS_MAKE_BLOCK;

#[repr(C)]
struct LandlockRulesetAttr {
    handled_access_fs: u64,
}

#[repr(C, packed)]
struct LandlockPathBeneathAttr {
    allowed_access: u64,
    parent_fd: i32,
}

unsafe extern "C" {
    fn syscall(num: i64, ...) -> i64;
    fn prctl(option: i32, arg2: u64, arg3: u64, arg4: u64, arg5: u64) -> i32;
    fn open(pathname: *const i8, flags: i32, ...) -> i32;
    fn close(fd: i32) -> i32;
}

const O_PATH: i32 = 0o10000000;
const O_CLOEXEC: i32 = 0o2000000;

fn apply_landlock(ro_dirs: &[PathBuf], rw_dirs: &[PathBuf]) -> io::Result<()> {
    let attr = LandlockRulesetAttr {
        handled_access_fs: FS_HANDLED_V3,
    };
    let ruleset_fd = unsafe {
        syscall(
            SYS_LANDLOCK_CREATE_RULESET,
            &attr as *const LandlockRulesetAttr,
            std::mem::size_of::<LandlockRulesetAttr>(),
            0u32,
        )
    };
    if ruleset_fd < 0 {
        return Err(io::Error::last_os_error());
    }
    let ruleset_fd = ruleset_fd as i32;

    let add_dir = |p: &Path, access: u64| -> io::Result<()> {
        if !p.exists() {
            return Ok(());
        }
        let cstr = CString::new(p.as_os_str().as_bytes())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "nul in path"))?;
        let fd = unsafe { open(cstr.as_ptr(), O_PATH | O_CLOEXEC) };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        let rule = LandlockPathBeneathAttr {
            allowed_access: access,
            parent_fd: fd,
        };
        let rc = unsafe {
            syscall(
                SYS_LANDLOCK_ADD_RULE,
                ruleset_fd,
                LANDLOCK_RULE_PATH_BENEATH,
                &rule as *const LandlockPathBeneathAttr,
                0u32,
            )
        };
        let err = io::Error::last_os_error();
        unsafe { close(fd) };
        if rc < 0 {
            return Err(err);
        }
        Ok(())
    };

    for d in ro_dirs {
        add_dir(d, FS_RO)?;
    }
    for d in rw_dirs {
        add_dir(d, FS_RW)?;
    }

    let rc = unsafe { prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) };
    if rc != 0 {
        let err = io::Error::last_os_error();
        unsafe { close(ruleset_fd) };
        return Err(err);
    }
    let rc = unsafe { syscall(SYS_LANDLOCK_RESTRICT_SELF, ruleset_fd, 0u32) };
    let err = io::Error::last_os_error();
    unsafe { close(ruleset_fd) };
    if rc < 0 {
        return Err(err);
    }
    Ok(())
}

fn normalize_lexical(path: &Path) -> PathBuf {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().unwrap_or_default().join(path)
    };
    let mut out = PathBuf::new();
    for comp in abs.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

struct VerifyingFileLoader {
    allowed_dirs: Vec<PathBuf>,
    exists_mode: String,
    log: Arc<Mutex<Vec<String>>>,
    inner: RealFileLoader,
}

impl VerifyingFileLoader {
    fn is_allowed(&self, path: &Path) -> (bool, PathBuf) {
        let lex = normalize_lexical(path);
        if !self.allowed_dirs.iter().any(|root| lex.starts_with(root)) {
            return (false, lex);
        }
        let target = std::fs::canonicalize(path).unwrap_or(lex);
        let ok = self.allowed_dirs.iter().any(|root| target.starts_with(root));
        (ok, target)
    }
}

impl FileLoader for VerifyingFileLoader {
    fn current_directory(&self) -> io::Result<PathBuf> {
        self.inner.current_directory()
    }

    fn file_exists(&self, path: &Path) -> bool {
        let (ok, resolved) = self.is_allowed(path);
        self.log.lock().unwrap().push(format!(
            "EXISTS path={} resolved={} allowed={}",
            path.display(),
            resolved.display(),
            ok
        ));
        if !ok && self.exists_mode == "deny" {
            return false;
        }
        self.inner.file_exists(path)
    }

    fn read_file(&self, path: &Path) -> io::Result<String> {
        let (ok, resolved) = self.is_allowed(path);
        self.log.lock().unwrap().push(format!(
            "READ_FILE path={} resolved={} allowed={}",
            path.display(),
            resolved.display(),
            ok
        ));
        if !ok {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                format!("VerifyingFileLoader denied {}", path.display()),
            ));
        }
        self.inner.read_file(path)
    }

    fn read_binary_file(&self, path: &Path) -> io::Result<Arc<[u8]>> {
        let (ok, resolved) = self.is_allowed(path);
        self.log.lock().unwrap().push(format!(
            "READ_BIN path={} resolved={} allowed={}",
            path.display(),
            resolved.display(),
            ok
        ));
        if !ok {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                format!("VerifyingFileLoader denied binary {}", path.display()),
            ));
        }
        self.inner.read_binary_file(path)
    }
}

struct ProbeCb {
    allowed_dirs: Vec<PathBuf>,
    exists_mode: String,
    log: Arc<Mutex<Vec<String>>>,
}

impl Callbacks for ProbeCb {
    fn config(&mut self, config: &mut rustc_interface::Config) {
        config.file_loader = Some(Box::new(VerifyingFileLoader {
            allowed_dirs: self.allowed_dirs.clone(),
            exists_mode: self.exists_mode.clone(),
            log: self.log.clone(),
            inner: RealFileLoader,
        }));
    }

    fn after_analysis<'tcx>(&mut self, _compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        eprintln!("VFL_AFTER_ANALYSIS mir_keys={}", tcx.mir_keys(()).len());
        Compilation::Continue
    }
}

fn parse_colon_paths(var: &str) -> Vec<PathBuf> {
    std::env::var(var)
        .unwrap_or_default()
        .split(':')
        .filter(|s| !s.is_empty())
        .map(|s| std::fs::canonicalize(s).unwrap_or_else(|_| PathBuf::from(s)))
        .collect()
}

fn main() -> std::process::ExitCode {
    if let Ok(ll_ro_raw) = std::env::var("VFL_LANDLOCK_DIRS") {
        if !ll_ro_raw.is_empty() {
            let mut ro_dirs = parse_colon_paths("VFL_LANDLOCK_DIRS");
            for sys in ["/usr", "/lib", "/lib64", "/etc", "/proc", "/dev"] {
                ro_dirs.push(PathBuf::from(sys));
            }
            let rw_dirs = parse_colon_paths("VFL_LANDLOCK_RW");
            if let Err(e) = apply_landlock(&ro_dirs, &rw_dirs) {
                eprintln!("VFL_LANDLOCK_ERROR: {e}");
                return std::process::ExitCode::from(99);
            }
            eprintln!("VFL_LANDLOCK_APPLIED ro={} rw={}", ro_dirs.len(), rw_dirs.len());
        }
    }

    let allowed_dirs = parse_colon_paths("VFL_ALLOWED_DIRS");
    let exists_mode = std::env::var("VFL_EXISTS_MODE").unwrap_or_else(|_| "deny".to_string());
    let log = Arc::new(Mutex::new(Vec::new()));

    let mut args: Vec<String> = std::env::args().collect();
    if args.len() >= 2 && (args[1].ends_with("rustc") || args[1].contains("/rustc")) {
        args.remove(1);
    }

    let mut cb = ProbeCb {
        allowed_dirs,
        exists_mode,
        log: log.clone(),
    };
    let code = rustc_driver::catch_with_exit_code(|| {
        rustc_driver::compiler_entrypoint(&args, &mut cb);
    });
    for line in log.lock().unwrap().iter() {
        eprintln!("VFL_LOG: {line}");
    }
    code
}
