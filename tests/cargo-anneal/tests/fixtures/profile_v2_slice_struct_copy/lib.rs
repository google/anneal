// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Copying a `BackendRepr::Memory` struct element out of a `&[Struct]` slice
//! at a runtime index (`(*s)[idx]`).

#[derive(Copy, Clone)]
pub struct Insn {
    pub code: u8,
    pub regs: u8,
    pub off: i16,
    pub imm: i32,
}

pub fn load_imm(code: &[Insn], idx: usize) -> i32 {
    if idx < code.len() {
        let insn = code[idx];
        insn.imm
    } else {
        0
    }
}
