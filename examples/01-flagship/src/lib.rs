// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

/// Subtracts `rhs` from `lhs` without checking for underflow.
///
/// # Safety
///
/// The caller must ensure `rhs <= lhs`.
pub unsafe fn unchecked_sub_u64(lhs: u64, rhs: u64) -> u64 {
    // SAFETY: Caller guarantees `rhs <= lhs`.
    unsafe { lhs.unchecked_sub(rhs) }
}
