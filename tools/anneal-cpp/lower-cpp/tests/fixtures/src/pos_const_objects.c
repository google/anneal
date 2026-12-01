// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Const-qualified fields (including const arrays), parameters, non-static
// locals, and compound literals alongside non-const counterparts.
struct ConstMixed {
  const int ro;
  int rw;
  const int ro_arr[2];
};

int pos_const_objects(const struct ConstMixed *p, const int c_arg, int m_arg) {
  const int c_loc = c_arg + p->ro;
  int m_loc = m_arg + p->rw + p->ro_arr[0];
  const int *cl_ro = (const int[1]){c_loc};
  int *cl_rw = (int[1]){m_loc};
  return *cl_ro + *cl_rw;
}
