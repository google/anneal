// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == n)))]
pub fn count_up(n: u64) -> u64 {
    anneal::snapshot!(orig = n);
    let mut i: u64 = 0;
    while i < n {
        anneal::loop_invariant!(i <= n && orig == n, decreases: n - i);
        anneal::proof_assert!(i < n, by {
            anneal::snapshot!(step = i);
            anneal::proof_assert!(step == i);
        });
        i += 1;
    }
    i
}
