// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Axis 3: per-ISA instruction-cache coherency and remote-core context
//! synchronization (`IcacheSyncProtocol`).

use std::sync::atomic::{self, Ordering};

use crate::RuntimeError;

/// Observed synchronization mechanisms executed by [`sync_slab_icache`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IcacheSyncReceipt {
    /// True iff `MEMBARRIER_CMD_PRIVATE_EXPEDITED_SYNC_CORE` executed cleanly.
    pub used_sync_core_ipi: bool,
    /// True iff `MEMBARRIER_CMD_PRIVATE_EXPEDITED` executed cleanly.
    pub used_expedited_ipi: bool,
}

/// Decode AArch64 `CTR_EL0` cache-line geometry and coherency bits per ARM DDI
/// 0487 (`IminLine` in `[3:0]`, `DminLine` in `[19:16]`, `IDC` in bit `28`,
/// `DIC` in bit `29`): returns `(dline_bytes, iline_bytes, idc, dic)`.
pub const fn ctr_el0_info(ctr: u64) -> (usize, usize, bool, bool) {
    let imin = (ctr & 0xf) as u32;
    let dmin = ((ctr >> 16) & 0xf) as u32;
    let dline = 4usize << dmin;
    let iline = 4usize << imin;
    let idc = ((ctr >> 28) & 1) != 0;
    let dic = ((ctr >> 29) & 1) != 0;
    (dline, iline, idc, dic)
}

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "riscv64",
        target_arch = "riscv32",
    )
))]
#[derive(Debug, Clone, Copy, Default)]
struct MembarrierCaps {
    private_expedited: bool,
    sync_core: bool,
}

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "riscv64",
        target_arch = "riscv32",
    )
))]
mod linux_sys {
    use super::MembarrierCaps;
    use std::io;
    use std::sync::OnceLock;

    const MEMBARRIER_CMD_QUERY: i32 = 0;
    const MEMBARRIER_CMD_PRIVATE_EXPEDITED: i32 = 1 << 3;
    const MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED: i32 = 1 << 4;
    const MEMBARRIER_CMD_PRIVATE_EXPEDITED_SYNC_CORE: i32 = 1 << 5;
    const MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED_SYNC_CORE: i32 = 1 << 6;

    #[cfg(target_arch = "x86_64")]
    const SYS_MEMBARRIER: isize = 324;
    #[cfg(target_arch = "x86")]
    const SYS_MEMBARRIER: isize = 375;
    #[cfg(any(target_arch = "aarch64", target_arch = "riscv64", target_arch = "riscv32"))]
    const SYS_MEMBARRIER: isize = 283;
    #[cfg(target_arch = "arm")]
    const SYS_MEMBARRIER: isize = 389;

    extern "C" {
        fn syscall(num: isize, ...) -> isize;
    }

    fn raw_membarrier(cmd: i32) -> Result<i32, i32> {
        // SAFETY: `SYS_MEMBARRIER` takes scalar `(cmd, flags, cpu_id)` args
        // with no pointer arguments.
        let rc = unsafe { syscall(SYS_MEMBARRIER, cmd as isize, 0isize, 0isize) };
        if rc < 0 {
            Err(io::Error::last_os_error().raw_os_error().unwrap_or(0))
        } else {
            Ok(rc as i32)
        }
    }

    pub fn caps() -> MembarrierCaps {
        static CAPS: OnceLock<MembarrierCaps> = OnceLock::new();
        *CAPS.get_or_init(|| {
            let Ok(mask) = raw_membarrier(MEMBARRIER_CMD_QUERY) else {
                return MembarrierCaps::default();
            };
            let mut c = MembarrierCaps::default();
            if (mask & MEMBARRIER_CMD_PRIVATE_EXPEDITED) != 0
                && raw_membarrier(MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED).is_ok()
            {
                c.private_expedited = true;
            }
            if (mask & MEMBARRIER_CMD_PRIVATE_EXPEDITED_SYNC_CORE) != 0
                && raw_membarrier(MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED_SYNC_CORE).is_ok()
            {
                c.sync_core = true;
            }
            c
        })
    }

    pub fn invoke_private_expedited() -> Result<bool, i32> {
        if !caps().private_expedited {
            return Ok(false);
        }
        raw_membarrier(MEMBARRIER_CMD_PRIVATE_EXPEDITED).map(|_| true)
    }

    pub fn invoke_sync_core() -> Result<bool, i32> {
        if !caps().sync_core {
            return Ok(false);
        }
        raw_membarrier(MEMBARRIER_CMD_PRIVATE_EXPEDITED_SYNC_CORE).map(|_| true)
    }

    #[cfg(target_arch = "arm")]
    pub fn arm_cacheflush(start: usize, end: usize) -> Result<(), i32> {
        const ARM_NR_CACHEFLUSH: isize = 0xf_0002;
        // SAFETY: Kernel `__ARM_NR_cacheflush(start, end, 0)` flushes the
        // validated mapped instruction range `[start .. end)`.
        let rc = unsafe { syscall(ARM_NR_CACHEFLUSH, start as isize, end as isize, 0isize) };
        if rc < 0 {
            Err(io::Error::last_os_error().raw_os_error().unwrap_or(0))
        } else {
            Ok(())
        }
    }

    #[cfg(any(target_arch = "riscv64", target_arch = "riscv32"))]
    pub fn riscv_flush_icache(start: usize, end: usize) -> Result<(), i32> {
        const NR_RISCV_FLUSH_ICACHE: isize = 259;
        // SAFETY: Kernel `riscv_flush_icache(start, end, 0)` broadcasts SBI
        // `REMOTE_FENCE_I` across all harts for mapped range `[start .. end)`.
        let rc = unsafe { syscall(NR_RISCV_FLUSH_ICACHE, start as isize, end as isize, 0isize) };
        if rc < 0 {
            Err(io::Error::last_os_error().raw_os_error().unwrap_or(0))
        } else {
            Ok(())
        }
    }
}

/// Returns true iff Linux `MEMBARRIER_CMD_PRIVATE_EXPEDITED` is registered on
/// this process (so readers can use a compiler fence rather than a full
/// `SeqCst` hardware fence on epoch entry).
pub fn has_expedited_membarrier() -> bool {
    #[cfg(all(
        target_os = "linux",
        any(
            target_arch = "x86_64",
            target_arch = "x86",
            target_arch = "aarch64",
            target_arch = "arm",
            target_arch = "riscv64",
            target_arch = "riscv32",
        )
    ))]
    {
        linux_sys::caps().private_expedited
    }
    #[cfg(not(all(
        target_os = "linux",
        any(
            target_arch = "x86_64",
            target_arch = "x86",
            target_arch = "aarch64",
            target_arch = "arm",
            target_arch = "riscv64",
            target_arch = "riscv32",
        )
    )))]
    {
        false
    }
}

/// Execute a process-wide expedited memory barrier when registered, or a local
/// `SeqCst` hardware fence when not registered.
///
/// Fails closed if [`has_expedited_membarrier`] is `true` (so readers rely on
/// `compiler_fence(SeqCst)`) and the kernel `membarrier` syscall fails at
/// runtime. Returns `Ok(true)` iff the kernel expedited IPI barrier executed.
pub fn expedited_barrier() -> Result<bool, RuntimeError> {
    #[cfg(all(
        target_os = "linux",
        any(
            target_arch = "x86_64",
            target_arch = "x86",
            target_arch = "aarch64",
            target_arch = "arm",
            target_arch = "riscv64",
            target_arch = "riscv32",
        )
    ))]
    {
        match linux_sys::invoke_private_expedited() {
            Ok(true) => return Ok(true),
            Ok(false) => {}
            Err(errno) => return Err(RuntimeError::SyscallFailed("membarrier", errno)),
        }
    }
    atomic::fence(Ordering::SeqCst);
    Ok(false)
}

/// Flush local instruction caches (where architecturally required) and perform
/// cross-core context synchronization for a freshly sealed executable slab
/// `[code_ptr .. code_ptr + code_len)`.
///
/// Fails closed with [`RuntimeError::UnsupportedPlatform`] if local
/// instruction-cache maintenance is not implemented for the current OS/arch.
/// Multi-threaded callers on non-RISC-V targets whose platform requires
/// cross-core context-synchronizing IPIs should inspect [`IcacheSyncReceipt`]
/// before publishing the slab.
///
/// # Safety
/// Callers must pass a live, readable/executable mapping covering
/// `[code_ptr .. code_ptr + code_len)` with `code_len > 0` that remains mapped
/// for the entire duration of this call.
pub unsafe fn sync_slab_icache(
    code_ptr: *const u8,
    code_len: usize,
) -> Result<IcacheSyncReceipt, RuntimeError> {
    if code_ptr.is_null() || code_len == 0 {
        return Err(RuntimeError::InvalidLayout);
    }
    let start = code_ptr as usize;
    let end = start.checked_add(code_len).ok_or(RuntimeError::InvalidLayout)?;

    #[cfg(not(all(
        target_os = "linux",
        any(
            target_arch = "x86_64",
            target_arch = "x86",
            target_arch = "aarch64",
            target_arch = "arm",
            target_arch = "riscv64",
            target_arch = "riscv32",
        )
    )))]
    {
        let _ = (start, end);
        Err(RuntimeError::UnsupportedPlatform)
    }

    #[cfg(all(
        target_os = "linux",
        any(
            target_arch = "x86_64",
            target_arch = "x86",
            target_arch = "aarch64",
            target_arch = "arm",
            target_arch = "riscv64",
            target_arch = "riscv32",
        )
    ))]
    {
        // Local architectural I/D cache maintenance.
        #[cfg(any(target_arch = "x86_64", target_arch = "x86"))]
        {
            let _ = (start, end);
            atomic::fence(Ordering::Release);
        }

        #[cfg(target_arch = "aarch64")]
        {
            let ctr: u64;
            // SAFETY: `CTR_EL0` is readable from EL0 on Linux/AArch64.
            unsafe {
                core::arch::asm!(
                    "mrs {}, ctr_el0",
                    out(reg) ctr,
                    options(nomem, nostack, preserves_flags)
                );
            }
            let (dline, iline, idc, dic) = ctr_el0_info(ctr);
            if !idc {
                let mut p = start & !(dline - 1);
                while p < end {
                    // SAFETY: Caller guarantees `[start .. end)` is a live
                    // mapped range; `dc cvau` cleans data cache to PoU.
                    unsafe {
                        core::arch::asm!(
                            "dc cvau, {}",
                            in(reg) p,
                            options(nostack, preserves_flags)
                        );
                    }
                    match p.checked_add(dline) {
                        Some(next) => p = next,
                        None => break,
                    }
                }
            }
            // SAFETY: ARM DDI 0487 requires `dsb ish` after data writes/cleans
            // and before `ic ivau` (`DIC == 0`) or `isb` (`DIC == 1`), even
            // when `CTR_EL0.IDC == 1`.
            unsafe {
                core::arch::asm!("dsb ish", options(nostack, preserves_flags));
            }
            if !dic {
                let mut p = start & !(iline - 1);
                while p < end {
                    // SAFETY: Caller guarantees `[start .. end)` is a live
                    // mapped range; `ic ivau` invalidates instruction cache.
                    unsafe {
                        core::arch::asm!(
                            "ic ivau, {}",
                            in(reg) p,
                            options(nostack, preserves_flags)
                        );
                    }
                    match p.checked_add(iline) {
                        Some(next) => p = next,
                        None => break,
                    }
                }
                // SAFETY: Ensure all `ic ivau` operations complete across ISH.
                unsafe {
                    core::arch::asm!("dsb ish", options(nostack, preserves_flags));
                }
            }
            // SAFETY: Synchronize local instruction pipeline.
            unsafe {
                core::arch::asm!("isb", options(nostack, preserves_flags));
            }
        }

        #[cfg(target_arch = "arm")]
        {
            linux_sys::arm_cacheflush(start, end)
                .map_err(|e| RuntimeError::SyscallFailed("arm_cacheflush", e))?;
        }

        #[cfg(any(target_arch = "riscv64", target_arch = "riscv32"))]
        {
            linux_sys::riscv_flush_icache(start, end)
                .map_err(|e| RuntimeError::SyscallFailed("riscv_flush_icache", e))?;
        }

        // Remote-core context synchronization.
        match linux_sys::invoke_sync_core() {
            Ok(true) => {
                return Ok(IcacheSyncReceipt {
                    used_sync_core_ipi: true,
                    used_expedited_ipi: false,
                });
            }
            Ok(false) => {}
            Err(errno) => {
                return Err(RuntimeError::SyscallFailed("membarrier(sync_core)", errno));
            }
        }
        match linux_sys::invoke_private_expedited() {
            Ok(true) => {
                return Ok(IcacheSyncReceipt {
                    used_sync_core_ipi: false,
                    used_expedited_ipi: true,
                });
            }
            Ok(false) => {}
            Err(errno) => {
                return Err(RuntimeError::SyscallFailed("membarrier(expedited)", errno));
            }
        }

        atomic::fence(Ordering::SeqCst);
        Ok(IcacheSyncReceipt {
            used_sync_core_ipi: false,
            used_expedited_ipi: false,
        })
    }
}
