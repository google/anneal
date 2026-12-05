// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Real Clang fixture covering C JNIEnv vtable lifting, variadic CallIntMethod,
// incomplete `struct _jobject*`, const `JNINativeMethod` table +
// `RegisterNatives`, and a generic ops-struct vtable slot.

#include <stdint.h>

typedef int32_t jint;
struct _jobject;
typedef struct _jobject *jobject;
typedef jobject jclass;
struct _jmethodID;
typedef struct _jmethodID *jmethodID;

typedef struct {
  const char *name;
  const char *signature;
  void *fnPtr;
} JNINativeMethod;

struct JNINativeInterface_;
typedef const struct JNINativeInterface_ *JNIEnv;

struct JNINativeInterface_ {
  jclass (*FindClass)(JNIEnv *env, const char *name);
  jmethodID (*GetMethodID)(JNIEnv *env, jclass clazz, const char *name,
                           const char *sig);
  jint (*CallIntMethod)(JNIEnv *env, jobject obj, jmethodID methodID, ...);
  jint (*RegisterNatives)(JNIEnv *env, jclass clazz,
                          const JNINativeMethod *methods, jint nMethods);
};

typedef struct OpsTable {
  jint (*compute)(const struct OpsTable *ops, jint x);
} OpsTable;

jint native_add(JNIEnv *env, jobject self, jint a, jint b) {
  (void)env;
  (void)self;
  return a + b;
}

static const JNINativeMethod kMethods[1] = {
    {"add", "(II)I", (void *)&native_add},
};

jint jni_c_dispatch(JNIEnv *env, jobject obj, const OpsTable *ops, jint x) {
  jclass cls = (*env)->FindClass(env, "com/example/Widget");
  jmethodID mid = (*env)->GetMethodID(env, cls, "step", "(I)I");
  jint r = (*env)->CallIntMethod(env, obj, mid, x);
  jint rc = (*env)->RegisterNatives(env, cls, kMethods, 1);
  jint y = ops->compute(ops, r);
  return y + rc;
}
