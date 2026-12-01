// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Const-qualified fields, parameters, implicit `this`, non-static locals, and
// lifetime-extended materialized temporaries alongside non-const counterparts.
struct Box {
  const int tag;
  int val;

  int read_with(const int bias, int delta) const {
    const int base = tag + bias;
    int acc = val + delta;
    const int &r_const = 5;
    int &&r_mut = 6;
    return base + acc + r_const + r_mut;
  }
};

int cxx_const_temp(const Box &b, const int k) {
  return b.read_with(k, 2);
}
