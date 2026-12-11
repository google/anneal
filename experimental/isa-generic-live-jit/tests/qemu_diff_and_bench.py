#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Cross-ISA live QEMU differential parity harness and native runtime benchmarks.

Compiles the isolated `isa-generic-live-jit` gate and runtime crates offline via
`rustc`, emits verified instantiated `zc_validate_pow2` machine code across all
eight target configurations (`x86_64`, `x86_32`, `aarch64`, `arm32`, `thumb2`,
`rv64`, `rv64c`, `rv32`), wraps each instantiated stencil in a strict `W^X`
(`PF_R|PF_X` + `PF_R|PF_W`) static Linux ELF binary, executes every stencil live
under native `x86_64` and QEMU user-mode emulators, asserts 100% bit-exact
parity (including unmodified `out_count` sentinel on invalid inputs), and runs
native runtime/gate microbenchmarks.
"""

from __future__ import annotations

import argparse
import os
import pathlib
import platform
import shutil
import struct
import subprocess
import sys
import tempfile

SLUG_ROOT = pathlib.Path(__file__).resolve().parent.parent

# Fixed virtual addresses for our strict W^X two-segment static ELF layout:
#   Segment 0 (PF_R | PF_X): 0x400000 .. 0x402000 (ELF hdr + _start + stencil)
#   Segment 1 (PF_R | PF_W): 0x402000 .. 0x405000 (inputs, outputs, scratch, sp)
CODE_BASE = 0x400000
HARNESS_OFF = 0x1000
STENCIL_OFF = 0x1800
HARNESS_VA = CODE_BASE + HARNESS_OFF
STENCIL_VA = CODE_BASE + STENCIL_OFF

DATA_BASE = 0x402000
INPUT_VA = DATA_BASE + 0x0000
OUTPUT_VA = DATA_BASE + 0x1000
SCRATCH_VA = DATA_BASE + 0x2000
STACK_TOP_VA = DATA_BASE + 0x2F00
DATA_SIZE = 0x3000

SENTINEL_64 = 0xDEAD_BEEF_CAFE_BABE
SENTINEL_32 = 0xDEAD_BEEF

TEST_ADDRS = (0, 1, 2, 4, 7, 8, 16, 31, 32, 64, 128, 256, 1024, 4096)
TEST_LENS = (0, 1, 2, 3, 8, 15, 16, 32, 64, 128, 256, 1024)
TEST_CASES = tuple((a, l) for a in TEST_ADDRS for l in TEST_LENS)

EM_386 = 3
EM_ARM = 40
EM_X86_64 = 62
EM_AARCH64 = 183
EM_RISCV = 243

# ARM EABI5 flags (`EF_ARM_EABI_VER5 = 0x05000000`).
EF_ARM_EABI_VER5 = 0x05000000
EF_RISCV_RVC = 0x0001


def _ref_zc_validate_pow2(
    addr: int, length: int, align: int, elem: int, sentinel: int
) -> tuple[int, int]:
    if (addr & (align - 1)) != 0 or (length & (elem - 1)) != 0:
        return (0, sentinel)
    shift = (elem.bit_length() - 1)
    return (1, length >> shift)


def _assemble(triple: str, asm: str, mattr: str = "") -> bytes:
    with tempfile.TemporaryDirectory(prefix="isa-jit-mc-") as td:
        obj = os.path.join(td, "h.o")
        raw = os.path.join(td, "h.bin")
        cmd = ["llvm-mc-19", f"--triple={triple}", "-filetype=obj", "-o", obj]
        if mattr:
            cmd.append(f"--mattr={mattr}")
        subprocess.run(cmd, input=asm.encode("utf-8"), check=True)
        subprocess.run(
            ["llvm-objcopy-19", "-O", "binary", "-j", ".text", obj, raw],
            check=True,
        )
        return pathlib.Path(raw).read_bytes()


def _build_elf64_wx(
    e_machine: int,
    e_flags: int,
    harness: bytes,
    stencil: bytes,
    data_init: bytes,
) -> bytes:
    assert len(harness) <= STENCIL_OFF - HARNESS_OFF
    assert len(stencil) <= 0x800
    assert len(data_init) <= DATA_SIZE
    ehdr_size = 64
    phdr_size = 56
    code_seg_size = 0x2000
    data_file_off = 0x2000
    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        b"\x7fELF\x02\x01\x01" + b"\x00" * 9,
        2,
        e_machine,
        1,
        HARNESS_VA,
        ehdr_size,
        0,
        e_flags,
        ehdr_size,
        phdr_size,
        2,
        0,
        0,
        0,
    )
    # Segment 0: PF_R | PF_X (5)
    ph_rx = struct.pack(
        "<IIQQQQQQ",
        1,
        5,
        0,
        CODE_BASE,
        CODE_BASE,
        code_seg_size,
        code_seg_size,
        0x1000,
    )
    # Segment 1: PF_R | PF_W (6)
    ph_rw = struct.pack(
        "<IIQQQQQQ",
        1,
        6,
        data_file_off,
        DATA_BASE,
        DATA_BASE,
        len(data_init),
        DATA_SIZE,
        0x1000,
    )
    buf = bytearray(data_file_off + len(data_init))
    buf[0 : len(ehdr)] = ehdr
    buf[ehdr_size : ehdr_size + phdr_size] = ph_rx
    buf[ehdr_size + phdr_size : ehdr_size + 2 * phdr_size] = ph_rw
    buf[HARNESS_OFF : HARNESS_OFF + len(harness)] = harness
    buf[STENCIL_OFF : STENCIL_OFF + len(stencil)] = stencil
    buf[data_file_off : data_file_off + len(data_init)] = data_init
    return bytes(buf)


def _build_elf32_wx(
    e_machine: int,
    e_flags: int,
    harness: bytes,
    stencil: bytes,
    data_init: bytes,
) -> bytes:
    assert len(harness) <= STENCIL_OFF - HARNESS_OFF
    assert len(stencil) <= 0x800
    assert len(data_init) <= DATA_SIZE
    ehdr_size = 52
    phdr_size = 32
    code_seg_size = 0x2000
    data_file_off = 0x2000
    ehdr = struct.pack(
        "<16sHHIIIIIHHHHHH",
        b"\x7fELF\x01\x01\x01" + b"\x00" * 9,
        2,
        e_machine,
        1,
        HARNESS_VA,
        ehdr_size,
        0,
        e_flags,
        ehdr_size,
        phdr_size,
        2,
        0,
        0,
        0,
    )
    # Segment 0: PF_R | PF_X (5)
    ph_rx = struct.pack(
        "<IIIIIIII",
        1,
        0,
        CODE_BASE,
        CODE_BASE,
        code_seg_size,
        code_seg_size,
        5,
        0x1000,
    )
    # Segment 1: PF_R | PF_W (6)
    ph_rw = struct.pack(
        "<IIIIIIII",
        1,
        data_file_off,
        DATA_BASE,
        DATA_BASE,
        len(data_init),
        DATA_SIZE,
        6,
        0x1000,
    )
    buf = bytearray(data_file_off + len(data_init))
    buf[0 : len(ehdr)] = ehdr
    buf[ehdr_size : ehdr_size + phdr_size] = ph_rx
    buf[ehdr_size + phdr_size : ehdr_size + 2 * phdr_size] = ph_rw
    buf[HARNESS_OFF : HARNESS_OFF + len(harness)] = harness
    buf[STENCIL_OFF : STENCIL_OFF + len(stencil)] = stencil
    buf[data_file_off : data_file_off + len(data_init)] = data_init
    return bytes(buf)


def _harness_x86_64(n_cases: int) -> bytes:
    out_bytes = n_cases * 16
    asm = f"""
.text
  movabsq ${STACK_TOP_VA}, %rsp
  movabsq ${INPUT_VA}, %r12
  movabsq ${OUTPUT_VA}, %r13
  movabsq ${SCRATCH_VA}, %r14
  movabsq ${STENCIL_VA}, %r15
  movl ${n_cases}, %ebx
1:
  movabsq ${SENTINEL_64}, %rax
  movq %rax, (%r14)
  movq 0(%r12), %rdi
  movq 8(%r12), %rsi
  movq %r14, %rdx
  callq *%r15
  movzbl %al, %eax
  movq %rax, 0(%r13)
  movq (%r14), %rcx
  movq %rcx, 8(%r13)
  addq $16, %r12
  addq $16, %r13
  decl %ebx
  jnz 1b
  movl $1, %eax
  movl $1, %edi
  movabsq ${OUTPUT_VA}, %rsi
  movl ${out_bytes}, %edx
  syscall
  movl $231, %eax
  xorl %edi, %edi
  syscall
"""
    return _assemble("x86_64-unknown-linux-gnu", asm)


def _harness_x86_32(n_cases: int) -> bytes:
    out_bytes = n_cases * 8
    # Matches clang-19 -mregparm=3 ABI: (eax=addr, edx=len, ecx=out_ptr).
    asm = f"""
.text
  movl ${STACK_TOP_VA}, %esp
  movl ${INPUT_VA}, %ebx
  movl ${OUTPUT_VA}, %edi
  movl ${n_cases}, %ebp
1:
  movl ${SENTINEL_32}, {SCRATCH_VA}
  movl 0(%ebx), %eax
  movl 4(%ebx), %edx
  movl ${SCRATCH_VA}, %ecx
  movl ${STENCIL_VA}, %esi
  calll *%esi
  movzbl %al, %eax
  movl %eax, 0(%edi)
  movl {SCRATCH_VA}, %ecx
  movl %ecx, 4(%edi)
  addl $8, %ebx
  addl $8, %edi
  decl %ebp
  jnz 1b
  movl $4, %eax
  movl $1, %ebx
  movl ${OUTPUT_VA}, %ecx
  movl ${out_bytes}, %edx
  int $0x80
  movl $252, %eax
  xorl %ebx, %ebx
  int $0x80
"""
    return _assemble("i386-unknown-linux-gnu", asm)


def _harness_aarch64(n_cases: int) -> bytes:
    out_bytes = n_cases * 16
    asm = f"""
.text
  ldr x19, = {STACK_TOP_VA}
  mov sp, x19
  ldr x19, = {INPUT_VA}
  ldr x20, = {OUTPUT_VA}
  ldr x21, = {SCRATCH_VA}
  ldr x22, = {STENCIL_VA}
  ldr x23, = {SENTINEL_64}
  mov w24, #{n_cases}
1:
  str x23, [x21]
  ldr x0, [x19, #0]
  ldr x1, [x19, #8]
  mov x2, x21
  blr x22
  and x0, x0, #0xff
  str x0, [x20, #0]
  ldr x3, [x21]
  str x3, [x20, #8]
  add x19, x19, #16
  add x20, x20, #16
  subs w24, w24, #1
  b.ne 1b
  mov x0, #1
  ldr x1, = {OUTPUT_VA}
  ldr x2, = {out_bytes}
  mov x8, #64
  svc #0
  mov x0, #0
  mov x8, #94
  svc #0
"""
    return _assemble("aarch64-unknown-linux-gnu", asm)


def _harness_arm32(n_cases: int, thumb_bit: int) -> bytes:
    out_bytes = n_cases * 8
    target = STENCIL_VA | thumb_bit
    asm = f"""
.text
.arm
  ldr sp, ={STACK_TOP_VA}
  ldr r4, ={INPUT_VA}
  ldr r5, ={OUTPUT_VA}
  ldr r6, ={SCRATCH_VA}
  ldr r8, ={target}
  ldr r9, ={SENTINEL_32}
  ldr r10, ={n_cases}
1:
  str r9, [r6]
  ldr r0, [r4, #0]
  ldr r1, [r4, #4]
  mov r2, r6
  blx r8
  and r0, r0, #0xff
  str r0, [r5, #0]
  ldr r3, [r6]
  str r3, [r5, #4]
  add r4, r4, #8
  add r5, r5, #8
  subs r10, r10, #1
  bne 1b
  mov r0, #1
  ldr r1, ={OUTPUT_VA}
  ldr r2, ={out_bytes}
  mov r7, #4
  svc #0
  mov r0, #0
  mov r7, #248
  svc #0
"""
    return _assemble("armv7-unknown-linux-gnueabihf", asm)


def _harness_riscv64(n_cases: int) -> bytes:
    out_bytes = n_cases * 16
    asm = f"""
.text
  li sp, {STACK_TOP_VA}
  li s0, {INPUT_VA}
  li s1, {OUTPUT_VA}
  li s2, {SCRATCH_VA}
  li s3, {STENCIL_VA}
  li s4, {SENTINEL_64}
  li s5, {n_cases}
1:
  sd s4, 0(s2)
  ld a0, 0(s0)
  ld a1, 8(s0)
  mv a2, s2
  jalr ra, s3, 0
  andi a0, a0, 0xff
  sd a0, 0(s1)
  ld t0, 0(s2)
  sd t0, 8(s1)
  addi s0, s0, 16
  addi s1, s1, 16
  addi s5, s5, -1
  bnez s5, 1b
  li a0, 1
  li a1, {OUTPUT_VA}
  li a2, {out_bytes}
  li a7, 64
  ecall
  li a0, 0
  li a7, 94
  ecall
"""
    return _assemble("riscv64-unknown-linux-gnu", asm)


def _harness_riscv32(n_cases: int) -> bytes:
    out_bytes = n_cases * 8
    asm = f"""
.text
  li sp, {STACK_TOP_VA}
  li s0, {INPUT_VA}
  li s1, {OUTPUT_VA}
  li s2, {SCRATCH_VA}
  li s3, {STENCIL_VA}
  li s4, {SENTINEL_32}
  li s5, {n_cases}
1:
  sw s4, 0(s2)
  lw a0, 0(s0)
  lw a1, 4(s0)
  mv a2, s2
  jalr ra, s3, 0
  andi a0, a0, 0xff
  sw a0, 0(s1)
  lw t0, 0(s2)
  sw t0, 4(s1)
  addi s0, s0, 8
  addi s1, s1, 8
  addi s5, s5, -1
  bnez s5, 1b
  li a0, 1
  li a1, {OUTPUT_VA}
  li a2, {out_bytes}
  li a7, 64
  ecall
  li a0, 0
  li a7, 94
  ecall
"""
    return _assemble("riscv32-unknown-linux-gnu", asm, mattr="-c")


def _compile_bench_and_emit(out_dir: pathlib.Path) -> pathlib.Path:
    gate_rlib = out_dir / "libisa_generic_live_jit.rlib"
    rt_rlib = out_dir / "libisa_generic_live_jit_runtime.rlib"
    exe = out_dir / "bench_and_emit"
    subprocess.run(
        [
            "rustc",
            "--edition",
            "2021",
            "--crate-type",
            "rlib",
            "--crate-name",
            "isa_generic_live_jit",
            "-C",
            "opt-level=3",
            "-C",
            "codegen-units=1",
            str(SLUG_ROOT / "rust" / "src" / "lib.rs"),
            "-o",
            str(gate_rlib),
        ],
        check=True,
    )
    subprocess.run(
        [
            "rustc",
            "--edition",
            "2021",
            "--crate-type",
            "rlib",
            "--crate-name",
            "isa_generic_live_jit_runtime",
            "-C",
            "opt-level=3",
            "-C",
            "codegen-units=1",
            "--extern",
            f"isa_generic_live_jit={gate_rlib}",
            str(SLUG_ROOT / "runtime" / "src" / "lib.rs"),
            "-o",
            str(rt_rlib),
        ],
        check=True,
    )
    subprocess.run(
        [
            "rustc",
            "--edition",
            "2021",
            "-C",
            "opt-level=3",
            "-C",
            "codegen-units=1",
            "--extern",
            f"isa_generic_live_jit={gate_rlib}",
            "--extern",
            f"isa_generic_live_jit_runtime={rt_rlib}",
            str(SLUG_ROOT / "runtime" / "examples" / "bench_and_emit.rs"),
            "-o",
            str(exe),
        ],
        check=True,
    )
    return exe


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--require-all",
        action="store_true",
        help="Fail if any QEMU emulator or llvm-mc-19/llvm-objcopy-19 is absent",
    )
    parser.add_argument(
        "--skip-bench",
        action="store_true",
        help="Run only cross-ISA QEMU differential parity, skipping benchmarks",
    )
    args = parser.parse_args(argv)

    for tool in ("rustc", "llvm-mc-19", "llvm-objcopy-19"):
        if not shutil.which(tool):
            msg = f"missing required tool: {tool}"
            if args.require_all:
                print(f"FAIL: {msg}", file=sys.stderr)
                return 1
            print(f"QEMU_DIFF=SKIPPED ({msg})")
            return 0

    n_cases = len(TEST_CASES)
    input_64 = b"".join(struct.pack("<QQ", a, l) for a, l in TEST_CASES)
    input_32 = b"".join(struct.pack("<II", a, l) for a, l in TEST_CASES)

    x86_64_runner = (
        []
        if (sys.platform == "linux" and platform.machine() == "x86_64")
        else ["qemu-x86_64"]
    )
    target_runners: dict[str, tuple[list[str], int, int, int, bytes, bool]] = {
        # name -> (runner_cmd, e_machine, e_flags, bits, harness_bytes, is_64)
        "x86_64": (x86_64_runner, EM_X86_64, 0, 64, _harness_x86_64(n_cases), True),
        "x86_32": (["qemu-i386"], EM_386, 0, 32, _harness_x86_32(n_cases), False),
        "aarch64": (["qemu-aarch64"], EM_AARCH64, 0, 64, _harness_aarch64(n_cases), True),
        "arm32": (["qemu-arm"], EM_ARM, EF_ARM_EABI_VER5, 32, _harness_arm32(n_cases, 0), False),
        "thumb2": (["qemu-arm"], EM_ARM, EF_ARM_EABI_VER5, 32, _harness_arm32(n_cases, 1), False),
        "rv64": (["qemu-riscv64"], EM_RISCV, 0, 64, _harness_riscv64(n_cases), True),
        "rv64c": (["qemu-riscv64"], EM_RISCV, EF_RISCV_RVC, 64, _harness_riscv64(n_cases), True),
        "rv32": (["qemu-riscv32"], EM_RISCV, 0, 32, _harness_riscv32(n_cases), False),
    }

    with tempfile.TemporaryDirectory(prefix="isa-jit-qemu-diff-") as td:
        tmp_path = pathlib.Path(td)
        exe = _compile_bench_and_emit(tmp_path)
        emitted = subprocess.check_output(
            [str(exe), "--emit-stencils"], text=True
        ).splitlines()

        by_target: dict[str, list[tuple[int, int, int, bytes]]] = {}
        for line in emitted:
            name, align_s, elem_s, thumb_s, hx = line.split()
            by_target.setdefault(name, []).append(
                (int(align_s), int(elem_s), int(thumb_s), bytes.fromhex(hx))
            )

        ran_targets = 0
        skipped_targets = 0
        total_stencils = 0
        total_calls = 0

        for name, (runner, e_machine, e_flags, bits, harness, is_64) in target_runners.items():
            if runner and not shutil.which(runner[0]):
                if args.require_all:
                    print(f"FAIL: missing emulator {runner[0]} for {name}", file=sys.stderr)
                    return 1
                print(f"[qemu-diff] {name:8s} SKIPPED (missing {runner[0]})")
                skipped_targets += 1
                continue

            entries = by_target.get(name, [])
            if not entries:
                print(f"FAIL: no emitted stencils for {name}", file=sys.stderr)
                return 1

            target_calls = 0
            sentinel = SENTINEL_64 if is_64 else SENTINEL_32
            rec_fmt = "<QQ" if is_64 else "<II"
            rec_sz = struct.calcsize(rec_fmt)
            data_init = input_64 if is_64 else input_32

            for align, elem, thumb_bit, stencil in entries:
                if name == "thumb2":
                    assert thumb_bit == 1
                else:
                    assert thumb_bit == 0
                if is_64:
                    elf = _build_elf64_wx(e_machine, e_flags, harness, stencil, data_init)
                else:
                    elf = _build_elf32_wx(e_machine, e_flags, harness, stencil, data_init)
                elf_path = tmp_path / f"{name}_{align}_{elem}.elf"
                elf_path.write_bytes(elf)
                elf_path.chmod(0o755)
                cmd = [*runner, str(elf_path)]
                proc = subprocess.run(cmd, capture_output=True, check=True)
                if len(proc.stdout) != n_cases * rec_sz:
                    print(
                        f"FAIL: {name} ({align},{elem}) stdout len {len(proc.stdout)} != {n_cases * rec_sz}",
                        file=sys.stderr,
                    )
                    return 1
                for idx, (addr, length) in enumerate(TEST_CASES):
                    got_ok, got_cnt = struct.unpack_from(rec_fmt, proc.stdout, idx * rec_sz)
                    exp_ok, exp_cnt = _ref_zc_validate_pow2(addr, length, align, elem, sentinel)
                    if (got_ok, got_cnt) != (exp_ok, exp_cnt):
                        print(
                            f"FAIL: {name} align={align} elem={elem} addr={addr} len={length}: "
                            f"got=({got_ok}, {got_cnt:#x}) exp=({exp_ok}, {exp_cnt:#x})",
                            file=sys.stderr,
                        )
                        return 1
                    target_calls += 1
                total_stencils += 1

            total_calls += target_calls
            ran_targets += 1
            mode = runner[0] if runner else "native"
            print(
                f"[qemu-diff] {name:8s} PASS ({mode:12s}, {len(entries):2d} stencils, "
                f"{target_calls:5d} live calls, 0 mismatches)"
            )

        print(
            f"QEMU_DIFF_PARITY=OK (targets={ran_targets}/{len(target_runners)}, "
            f"skipped={skipped_targets}, stencils={total_stencils}, live_calls={total_calls})"
        )

        if not args.skip_bench:
            bench_out = subprocess.check_output([str(exe), "--bench"], text=True).strip()
            print(bench_out)

    return 0


if __name__ == "__main__":
    sys.exit(main())
