// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

#[repr(u8)]
pub enum Status {
    Good = 3,
    Bad = 7,
}

pub enum Single {
    Only,
}

pub fn make_bad() -> Status {
    Status::Bad
}

pub fn make_only() -> Single {
    Single::Only
}
