// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

pub enum TagPayload {
    Empty,
    Value(u32),
}

pub fn eval_packet(n: u32, flag: bool, r: &u32, opt: Option<u32>, tag: TagPayload) -> u32 {
    let base = if flag { *r } else { n };
    let extra = match opt {
        Some(v) => v,
        None => 0,
    };
    let bonus = match tag {
        TagPayload::Empty => 0,
        TagPayload::Value(v) => v,
    };
    base.wrapping_add(extra).wrapping_add(bonus)
}

pub fn pass_vec_and_box(v: Vec<u8>, b: Box<u32>) -> (Vec<u8>, Box<u32>) {
    (v, b)
}

pub fn new_empty_vec() -> Vec<u8> {
    Vec::new()
}

pub fn slice_len(s: &[u8]) -> usize {
    s.len()
}

pub fn pass_raw_ptr(p: *const u32) -> *const u32 {
    p
}
