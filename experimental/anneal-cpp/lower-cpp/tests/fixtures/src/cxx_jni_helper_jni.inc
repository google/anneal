// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Included `*_jni.inc` helper exercising `anneal-clang-dump`'s `*_jni.inc`
// presumed-file default-root inclusion and LazyGet helper recognition.

static inline jint helper_from_jni_inc(JNIEnv *env, jclass cls, jobject obj,
                                       jint v) {
  jmethodID mid =
      LazyGetMethodID(env, cls, "compute", "(I)I", &kComputeMethodSlot);
  return env->CallIntMethod(obj, mid, v);
}
