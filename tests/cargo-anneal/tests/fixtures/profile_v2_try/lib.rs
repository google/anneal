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

pub fn res(x: Result<u32, E>) -> Result<u32, E> {
    let v = x?;
    Ok(v)
}

pub fn opt(x: Option<u32>) -> Option<u32> {
    let v = x?;
    Some(v)
}
