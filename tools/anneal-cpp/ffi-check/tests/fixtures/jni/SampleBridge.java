// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

package com.example;

public final class SampleBridge {
  public long handle;

  public static native int version();

  public native boolean checkFlag(int code);

  public native long compute(int x);

  public native long compute(long x, String label);

  public void reset() {}
}
