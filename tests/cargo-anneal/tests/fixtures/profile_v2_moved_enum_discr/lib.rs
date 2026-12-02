// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

pub fn opt_box_unwrap() -> u32 {
    let o: Option<Box<u32>> = Some(Box::new(42));
    match o {
        Some(b) => *b,
        None => 0,
    }
}

pub fn res_box_try() -> Result<u32, u8> {
    let r: Result<Box<u32>, u8> = Ok(Box::new(7));
    let b = r?;
    Ok(*b)
}
