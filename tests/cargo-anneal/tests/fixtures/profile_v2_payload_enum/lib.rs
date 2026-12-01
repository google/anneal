// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

pub enum E {
    Zero,
    TooBig(u32),
}

pub fn checked(x: u32) -> Result<u32, E> {
    if x == 0 {
        return Err(E::Zero);
    }
    if x > 100 {
        return Err(E::TooBig(x));
    }
    Ok(x + 1)
}

pub fn payload(r: Result<u32, E>) -> u32 {
    match r {
        Ok(v) => v,
        Err(E::TooBig(v)) => v,
        Err(_) => 0,
    }
}
