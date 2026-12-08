// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Real Clang C++ fixture covering C++ `env->Method(...)` inline wrappers,
// direct `env->functions->...` vtable calls with C++ `string_lit`, variadic
// `CallIntMethod`, `LazyGetMethodID`, `const JNINativeMethod` table +
// `RegisterNatives`, incomplete `struct _jmethodID*`, and `*_jni.inc`
// inclusion.

typedef int jint;
class _jobject {};
typedef _jobject *jobject;
class _jclass : public _jobject {};
typedef _jclass *jclass;
struct _jmethodID;
typedef struct _jmethodID *jmethodID;

struct JNINativeMethod {
  const char *name;
  const char *signature;
  void *fnPtr;
};

struct JNIEnv_;
struct JNINativeInterface_ {
  jclass (*FindClass)(JNIEnv_ *env, const char *name);
  jint (*CallIntMethod)(JNIEnv_ *env, jobject obj, jmethodID methodID, ...);
  jint (*RegisterNatives)(JNIEnv_ *env, jclass clazz,
                          const JNINativeMethod *methods, jint nMethods);
};

struct JNIEnv_ {
  const JNINativeInterface_ *functions;
  jclass FindClass(const char *name) { return functions->FindClass(this, name); }
  jint CallIntMethod(jobject obj, jmethodID methodID, jint a0) {
    return functions->CallIntMethod(this, obj, methodID, a0);
  }
};
typedef JNIEnv_ JNIEnv;

extern "C" jmethodID LazyGetMethodID(JNIEnv *env, jclass clazz,
                                     const char *name, const char *sig,
                                     void *atomic_slot);

static void *kComputeMethodSlot = nullptr;

extern "C" jint native_cxx_cb(JNIEnv *env, jobject self, jint v) {
  (void)env;
  (void)self;
  return v;
}

static const JNINativeMethod kCxxMethods[1] = {
    {"cb", "(I)I", reinterpret_cast<void *>(&native_cxx_cb)},
};

#include "cxx_jni_helper_jni.inc"

extern "C" jint jni_cxx_dispatch(JNIEnv *env, jobject obj, const char *cls_name,
                                 jint v) {
  jclass cls0 = env->FindClass(cls_name);
  jclass cls = env->functions->FindClass(env, "com/example/CxxWidget");
  (void)cls0;
  jint rc = env->functions->RegisterNatives(env, cls, kCxxMethods, 1);
  jint res = helper_from_jni_inc(env, cls, obj, v);
  return res + rc;
}
