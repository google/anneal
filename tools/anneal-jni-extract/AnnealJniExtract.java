// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

import java.io.IOException;
import java.io.InputStream;
import java.lang.classfile.Annotation;
import java.lang.classfile.AnnotationElement;
import java.lang.classfile.AnnotationValue;
import java.lang.classfile.Attributes;
import java.lang.classfile.ClassFile;
import java.lang.classfile.ClassModel;
import java.lang.classfile.FieldModel;
import java.lang.classfile.MethodModel;
import java.lang.classfile.TypeAnnotation;
import java.lang.classfile.attribute.RuntimeInvisibleAnnotationsAttribute;
import java.lang.classfile.attribute.RuntimeInvisibleParameterAnnotationsAttribute;
import java.lang.classfile.attribute.RuntimeInvisibleTypeAnnotationsAttribute;
import java.lang.classfile.attribute.RuntimeVisibleAnnotationsAttribute;
import java.lang.classfile.attribute.RuntimeVisibleParameterAnnotationsAttribute;
import java.lang.classfile.attribute.RuntimeVisibleTypeAnnotationsAttribute;
import java.lang.constant.ClassDesc;
import java.lang.constant.MethodTypeDesc;
import java.lang.reflect.AccessFlag;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.Enumeration;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.jar.JarEntry;
import java.util.jar.JarFile;
import java.util.zip.ZipFile;

/**
 * Out-of-TCB pre-D8 JVM bytecode extractor using JDK 24+ {@code java.lang.classfile}
 * (JEP 484).
 *
 * <p>Reads {@code .class} and {@code .jar} inputs and emits deterministic
 * {@code jni_manifest.json} (schema v1) consumed by {@code anneal-ffi-check --jni}.
 *
 * <p>Usage: {@code java AnnealJniExtract.java [--output OUT.json] [--release N]
 * <input.class|input.jar>...}
 */
public final class AnnealJniExtract {
  private static final Set<String> PARAM_NONNULL_ANNOTATIONS =
      Set.of(
          "Lorg/jetbrains/annotations/NotNull;",
          "Landroidx/annotation/NonNull;",
          "Landroid/annotation/NonNull;",
          "Ljavax/annotation/Nonnull;");

  private static final Set<String> TYPE_USE_NONNULL_ANNOTATIONS =
      Set.of(
          "Lorg/jetbrains/annotations/NotNull;",
          "Landroidx/annotation/NonNull;",
          "Landroid/annotation/NonNull;",
          "Ljspecify/annotations/NonNull;",
          "Lorg/jspecify/annotations/NonNull;");

  private AnnealJniExtract() {}

  public static void main(String[] args) {
    try {
      int code = run(args);
      System.exit(code);
    } catch (Exception e) {
      System.err.println("anneal-jni-extract: " + e.getMessage());
      System.exit(1);
    }
  }

  private static int run(String[] args) throws IOException {
    Path outputPath = null;
    Runtime.Version releaseVersion = null;
    List<Path> inputs = new ArrayList<>();
    for (int i = 0; i < args.length; i++) {
      String arg = args[i];
      if ("--output".equals(arg) || "-o".equals(arg)) {
        if (i + 1 >= args.length) {
          System.err.println("anneal-jni-extract: missing value for " + arg);
          return 1;
        }
        outputPath = Path.of(args[++i]);
      } else if ("--release".equals(arg)) {
        if (i + 1 >= args.length) {
          System.err.println("anneal-jni-extract: missing value for --release");
          return 1;
        }
        try {
          releaseVersion = Runtime.Version.parse(args[++i]);
        } catch (IllegalArgumentException e) {
          System.err.println("anneal-jni-extract: invalid --release version: " + e.getMessage());
          return 1;
        }
      } else if ("--help".equals(arg) || "-h".equals(arg)) {
        System.out.println(
            "usage: java AnnealJniExtract.java [--output OUT.json] [--release N] "
                + "<input.class|input.jar>...");
        return 0;
      } else if (arg.startsWith("-")) {
        System.err.println("anneal-jni-extract: unknown option: " + arg);
        return 1;
      } else {
        inputs.add(Path.of(arg));
      }
    }
    if (inputs.isEmpty()) {
      System.err.println("anneal-jni-extract: provide at least one .class or .jar input");
      return 1;
    }

    Map<String, ClassRecord> classesByName = new TreeMap<>();
    for (Path input : inputs) {
      if (!Files.isRegularFile(input)) {
        throw new IOException("input is not a regular file: " + input);
      }
      String name = input.getFileName().toString();
      if (name.endsWith(".class")) {
        parseClassBytes(Files.readAllBytes(input), classesByName);
      } else if (name.endsWith(".jar")) {
        parseJar(input, releaseVersion, classesByName);
      } else {
        throw new IOException("unsupported input extension (expected .class or .jar): " + input);
      }
    }

    List<NativeMethodRecord> nativeMethods = new ArrayList<>();
    for (ClassRecord cls : classesByName.values()) {
      Map<String, Integer> nativeNameCounts = new LinkedHashMap<>();
      for (MethodRecord m : cls.methods) {
        if (m.isNative) {
          nativeNameCounts.merge(m.name, 1, Integer::sum);
        }
      }
      for (MethodRecord m : cls.methods) {
        if (!m.isNative) {
          continue;
        }
        boolean isOverloaded = nativeNameCounts.getOrDefault(m.name, 0) > 1;
        String shortSym = jniShortSymbol(cls.internalName, m.name);
        String longSym = jniLongSymbol(cls.internalName, m.name, m.descriptor);
        Set<String> keeps = new TreeSet<>(cls.keepAnnotations);
        keeps.addAll(m.keepAnnotations);
        nativeMethods.add(
            new NativeMethodRecord(
                cls.internalName,
                m.name,
                m.descriptor,
                m.isStatic,
                isOverloaded,
                shortSym,
                longSym,
                new ArrayList<>(keeps),
                m.nonNullParamIndices));
      }
    }
    nativeMethods.sort(
        Comparator.comparing((NativeMethodRecord r) -> r.classInternalName)
            .thenComparing(r -> r.methodName)
            .thenComparing(r -> r.jvmDescriptor));

    String json = renderJson(classesByName, nativeMethods);
    byte[] utf8 = json.getBytes(StandardCharsets.UTF_8);
    if (outputPath == null) {
      System.out.write(utf8);
      System.out.flush();
    } else {
      Files.write(outputPath, utf8);
    }
    return 0;
  }

  private static void parseJar(
      Path jarPath, Runtime.Version releaseVersion, Map<String, ClassRecord> out)
      throws IOException {
    // First probe for Multi-Release JAR metadata or `META-INF/versions/*.class`
    // entries; fail closed unless the caller explicitly pinned `--release <N>`.
    boolean hasVersionedClasses = false;
    boolean isMultiRelease;
    try (JarFile probe = new JarFile(jarPath.toFile())) {
      isMultiRelease = probe.isMultiRelease();
      Enumeration<JarEntry> entries = probe.entries();
      while (entries.hasMoreElements()) {
        String name = entries.nextElement().getName();
        if (name.startsWith("META-INF/versions/") && name.endsWith(".class")) {
          hasVersionedClasses = true;
          break;
        }
      }
    }
    if (hasVersionedClasses && !isMultiRelease) {
      throw new IOException(
          "JAR contains META-INF/versions/*.class entries without `Multi-Release: true` "
              + "in META-INF/MANIFEST.MF: "
              + jarPath);
    }
    if (isMultiRelease && releaseVersion == null) {
      throw new IOException(
          "multi-release JAR requires explicit --release <N> version: " + jarPath);
    }

    Runtime.Version effectiveVersion =
        releaseVersion != null ? releaseVersion : JarFile.baseVersion();
    try (JarFile jar = new JarFile(jarPath.toFile(), true, ZipFile.OPEN_READ, effectiveVersion)) {
      List<JarEntry> classEntries =
          jar.versionedStream()
              .filter(
                  entry -> {
                    String n = entry.getName();
                    return !entry.isDirectory()
                        && n.endsWith(".class")
                        && !n.startsWith("META-INF/")
                        && !"module-info.class".equals(n)
                        && !n.endsWith("/module-info.class");
                  })
              .sorted(Comparator.comparing(JarEntry::getName))
              .toList();
      for (JarEntry entry : classEntries) {
        try (InputStream in = jar.getInputStream(entry)) {
          parseClassBytes(in.readAllBytes(), out);
        }
      }
    }
  }

  private static void parseClassBytes(byte[] bytes, Map<String, ClassRecord> out)
      throws IOException {
    ClassModel model;
    try {
      model = ClassFile.of().parse(bytes);
    } catch (IllegalArgumentException e) {
      throw new IOException("malformed JVM classfile: " + e.getMessage(), e);
    }
    String internalName = model.thisClass().asInternalName();
    if (out.containsKey(internalName)) {
      throw new IOException("duplicate class entry in inputs: " + internalName);
    }

    Set<String> classKeeps = new TreeSet<>();
    boolean hasKotlinMeta = false;
    for (String ann :
        collectAnnotations(
            model.findAttribute(Attributes.runtimeVisibleAnnotations()).orElse(null),
            model.findAttribute(Attributes.runtimeInvisibleAnnotations()).orElse(null))) {
      if ("Lkotlin/Metadata;".equals(ann)) {
        hasKotlinMeta = true;
      }
      if (isKeepAnnotation(ann)) {
        classKeeps.add(ann);
      }
    }

    List<MethodRecord> methods = new ArrayList<>();
    Set<String> seenMethods = new HashSet<>();
    for (MethodModel m : model.methods()) {
      String mName = m.methodName().stringValue();
      String mDesc = m.methodType().stringValue();
      if (!seenMethods.add(mName + "\0" + mDesc)) {
        throw new IOException(
            "duplicate method in class " + internalName + ": " + mName + mDesc);
      }
      boolean isStatic = m.flags().has(AccessFlag.STATIC);
      boolean isNative = m.flags().has(AccessFlag.NATIVE);
      Set<String> mKeeps = new TreeSet<>();
      for (String ann :
          collectAnnotations(
              m.findAttribute(Attributes.runtimeVisibleAnnotations()).orElse(null),
              m.findAttribute(Attributes.runtimeInvisibleAnnotations()).orElse(null))) {
        if (isKeepAnnotation(ann)) {
          mKeeps.add(ann);
        }
      }
      List<Integer> nonNullParams =
          collectNonNullParams(
              m.findAttribute(Attributes.runtimeVisibleParameterAnnotations()).orElse(null),
              m.findAttribute(Attributes.runtimeInvisibleParameterAnnotations()).orElse(null),
              m.findAttribute(Attributes.runtimeVisibleTypeAnnotations()).orElse(null),
              m.findAttribute(Attributes.runtimeInvisibleTypeAnnotations()).orElse(null));
      methods.add(
          new MethodRecord(
              mName, mDesc, isStatic, isNative, new ArrayList<>(mKeeps), nonNullParams));
    }
    methods.sort(
        Comparator.comparing((MethodRecord m) -> m.name).thenComparing(m -> m.descriptor));

    List<FieldRecord> fields = new ArrayList<>();
    Set<String> seenFields = new HashSet<>();
    for (FieldModel f : model.fields()) {
      String fName = f.fieldName().stringValue();
      String fDesc = f.fieldType().stringValue();
      if (!seenFields.add(fName + "\0" + fDesc)) {
        throw new IOException(
            "duplicate field in class " + internalName + ": " + fName + ":" + fDesc);
      }
      fields.add(new FieldRecord(fName, fDesc, f.flags().has(AccessFlag.STATIC)));
    }
    fields.sort(Comparator.comparing((FieldRecord f) -> f.name).thenComparing(f -> f.descriptor));

    String superName =
        model.superclass().map(c -> c.asInternalName()).orElse(null);
    List<String> interfaces = new ArrayList<>();
    for (var iface : model.interfaces()) {
      interfaces.add(iface.asInternalName());
    }
    interfaces.sort(null);

    out.put(
        internalName,
        new ClassRecord(
            internalName,
            superName,
            interfaces,
            new ArrayList<>(classKeeps),
            hasKotlinMeta,
            methods,
            fields));
  }

  private static List<String> collectAnnotations(
      RuntimeVisibleAnnotationsAttribute vis, RuntimeInvisibleAnnotationsAttribute invis) {
    List<String> res = new ArrayList<>();
    if (vis != null) {
      for (Annotation a : vis.annotations()) {
        res.add(a.className().stringValue());
      }
    }
    if (invis != null) {
      for (Annotation a : invis.annotations()) {
        res.add(a.className().stringValue());
      }
    }
    return res;
  }

  private static boolean isEffectiveParamNonNull(Annotation ann) {
    String cls = ann.className().stringValue();
    if (!PARAM_NONNULL_ANNOTATIONS.contains(cls)) {
      return false;
    }
    // `javax.annotation.Nonnull(when = When.MAYBE|UNKNOWN|NEVER)` is NOT
    // non-null; accept only when `when` is omitted or `ALWAYS`.
    if ("Ljavax/annotation/Nonnull;".equals(cls)) {
      for (AnnotationElement elem : ann.elements()) {
        if ("when".equals(elem.name().stringValue())) {
          if (elem.value() instanceof AnnotationValue.OfEnum enumVal) {
            return "ALWAYS".equals(enumVal.constantName().stringValue());
          }
          return false;
        }
      }
    }
    return true;
  }

  private static List<Integer> collectNonNullParams(
      RuntimeVisibleParameterAnnotationsAttribute vis,
      RuntimeInvisibleParameterAnnotationsAttribute invis,
      RuntimeVisibleTypeAnnotationsAttribute visType,
      RuntimeInvisibleTypeAnnotationsAttribute invisType) {
    Set<Integer> indices = new TreeSet<>();
    if (vis != null) {
      List<List<Annotation>> params = vis.parameterAnnotations();
      for (int i = 0; i < params.size(); i++) {
        for (Annotation a : params.get(i)) {
          if (isEffectiveParamNonNull(a)) {
            indices.add(i);
          }
        }
      }
    }
    if (invis != null) {
      List<List<Annotation>> params = invis.parameterAnnotations();
      for (int i = 0; i < params.size(); i++) {
        for (Annotation a : params.get(i)) {
          if (isEffectiveParamNonNull(a)) {
            indices.add(i);
          }
        }
      }
    }
    // Collect `@Target(TYPE_USE)` non-null annotations (such as JSpecify
    // `@NonNull`) applied directly to a formal parameter type (empty
    // `targetPath`).
    collectTypeUseParamNonNull(visType != null ? visType.annotations() : List.of(), indices);
    collectTypeUseParamNonNull(invisType != null ? invisType.annotations() : List.of(), indices);
    return new ArrayList<>(indices);
  }

  private static void collectTypeUseParamNonNull(
      List<TypeAnnotation> anns, Set<Integer> outIndices) {
    for (TypeAnnotation ta : anns) {
      if (ta.targetInfo() instanceof TypeAnnotation.FormalParameterTarget fpt
          && ta.targetPath().isEmpty()
          && TYPE_USE_NONNULL_ANNOTATIONS.contains(ta.annotation().className().stringValue())) {
        outIndices.add(fpt.formalParameterIndex());
      }
    }
  }

  private static boolean isKeepAnnotation(String descriptor) {
    return descriptor.endsWith("/Keep;")
        || descriptor.endsWith("/UsedByNative;")
        || descriptor.endsWith("/CalledByNative;")
        || descriptor.endsWith("/AccessedByNative;");
  }

  /**
   * Escapes one component per JNI Specification §2 using UTF-16 code units.
   *
   * <p>Always emits the canonical mangled symbol without aborting on HotSpot's
   * underscore-digit ({@code 0}-{@code 3}) static-binding ambiguity so
   * {@code RegisterNatives}-bound and ART-targeted classes still extract
   * cleanly; {@code anneal-ffi-check --jni} fails closed on static
   * {@code Java_*} bindings whose symbols trigger that ambiguity.
   */
  static String jniMangleComponent(String s) {
    StringBuilder out = new StringBuilder(s.length() + 8);
    for (int i = 0; i < s.length(); i++) {
      char c = s.charAt(i);
      if (c == '_') {
        out.append("_1");
      } else if (c == ';') {
        out.append("_2");
      } else if (c == '[') {
        out.append("_3");
      } else if (c == '/') {
        out.append('_');
      } else if ((c >= '0' && c <= '9') || (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z')) {
        out.append(c);
      } else {
        out.append(String.format("_0%04x", (int) c));
      }
    }
    return out.toString();
  }

  static String jniShortSymbol(String classInternalName, String methodName) {
    return "Java_"
        + jniMangleComponent(classInternalName)
        + "_"
        + jniMangleComponent(methodName);
  }

  static String jniLongSymbol(String classInternalName, String methodName, String descriptor) {
    MethodTypeDesc mtd = MethodTypeDesc.ofDescriptor(descriptor);
    StringBuilder paramSlice = new StringBuilder();
    for (ClassDesc p : mtd.parameterList()) {
      paramSlice.append(p.descriptorString());
    }
    return jniShortSymbol(classInternalName, methodName)
        + "__"
        + jniMangleComponent(paramSlice.toString());
  }

  private static String renderJson(
      Map<String, ClassRecord> classesByName, List<NativeMethodRecord> nativeMethods)
      throws IOException {
    StringBuilder sb = new StringBuilder();
    sb.append("{\n");
    sb.append("  \"schema_version\": 1,\n");
    sb.append("  \"classes\": [");
    if (!classesByName.isEmpty()) {
      sb.append('\n');
    }
    int cIdx = 0;
    for (ClassRecord cls : classesByName.values()) {
      sb.append("    {\n");
      sb.append("      \"internal_name\": ").append(jsonStr(cls.internalName)).append(",\n");
      sb.append("      \"super_name\": ")
          .append(cls.superName == null ? "null" : jsonStr(cls.superName))
          .append(",\n");
      sb.append("      \"interfaces\": ").append(jsonStrList(cls.interfaces)).append(",\n");
      sb.append("      \"keep_annotations\": ").append(jsonStrList(cls.keepAnnotations)).append(",\n");
      sb.append("      \"has_kotlin_metadata\": ").append(cls.hasKotlinMetadata).append(",\n");
      sb.append("      \"methods\": [");
      if (!cls.methods.isEmpty()) {
        sb.append('\n');
        for (int i = 0; i < cls.methods.size(); i++) {
          MethodRecord m = cls.methods.get(i);
          sb.append("        { \"name\": ")
              .append(jsonStr(m.name))
              .append(", \"descriptor\": ")
              .append(jsonStr(m.descriptor))
              .append(", \"is_static\": ")
              .append(m.isStatic)
              .append(", \"is_native\": ")
              .append(m.isNative)
              .append(" }");
          if (i + 1 < cls.methods.size()) {
            sb.append(',');
          }
          sb.append('\n');
        }
        sb.append("      ");
      }
      sb.append("],\n");
      sb.append("      \"fields\": [");
      if (!cls.fields.isEmpty()) {
        sb.append('\n');
        for (int i = 0; i < cls.fields.size(); i++) {
          FieldRecord f = cls.fields.get(i);
          sb.append("        { \"name\": ")
              .append(jsonStr(f.name))
              .append(", \"descriptor\": ")
              .append(jsonStr(f.descriptor))
              .append(", \"is_static\": ")
              .append(f.isStatic)
              .append(" }");
          if (i + 1 < cls.fields.size()) {
            sb.append(',');
          }
          sb.append('\n');
        }
        sb.append("      ");
      }
      sb.append("]\n");
      sb.append("    }");
      if (++cIdx < classesByName.size()) {
        sb.append(',');
      }
      sb.append('\n');
    }
    sb.append(classesByName.isEmpty() ? "],\n" : "  ],\n");

    sb.append("  \"native_methods\": [");
    if (!nativeMethods.isEmpty()) {
      sb.append('\n');
    }
    for (int i = 0; i < nativeMethods.size(); i++) {
      NativeMethodRecord nm = nativeMethods.get(i);
      sb.append("    {\n");
      sb.append("      \"class_internal_name\": ").append(jsonStr(nm.classInternalName)).append(",\n");
      sb.append("      \"method_name\": ").append(jsonStr(nm.methodName)).append(",\n");
      sb.append("      \"jvm_descriptor\": ").append(jsonStr(nm.jvmDescriptor)).append(",\n");
      sb.append("      \"is_static\": ").append(nm.isStatic).append(",\n");
      sb.append("      \"is_overloaded\": ").append(nm.isOverloaded).append(",\n");
      sb.append("      \"jni_short_symbol\": ").append(jsonStr(nm.jniShortSymbol)).append(",\n");
      sb.append("      \"jni_long_symbol\": ").append(jsonStr(nm.jniLongSymbol)).append(",\n");
      sb.append("      \"keep_annotations\": ").append(jsonStrList(nm.keepAnnotations)).append(",\n");
      sb.append("      \"kotlin_nonnull_hints\": ").append(jsonIntList(nm.kotlinNonNullHints)).append('\n');
      sb.append("    }");
      if (i + 1 < nativeMethods.size()) {
        sb.append(',');
      }
      sb.append('\n');
    }
    sb.append(nativeMethods.isEmpty() ? "]\n" : "  ]\n");
    sb.append("}\n");
    return sb.toString();
  }

  /**
   * Encodes a JSON string using ASCII-safe four-digit hex escapes for non-ASCII
   * characters and fails closed on unpaired UTF-16 surrogates.
   */
  private static String jsonStr(String s) throws IOException {
    StringBuilder sb = new StringBuilder(s.length() + 2);
    sb.append('"');
    for (int i = 0; i < s.length(); i++) {
      char c = s.charAt(i);
      if (Character.isHighSurrogate(c)) {
        if (i + 1 >= s.length() || !Character.isLowSurrogate(s.charAt(i + 1))) {
          throw new IOException("unpaired high UTF-16 surrogate in JVM identifier");
        }
        char low = s.charAt(++i);
        sb.append(String.format("\\u%04x\\u%04x", (int) c, (int) low));
        continue;
      }
      if (Character.isLowSurrogate(c)) {
        throw new IOException("unpaired low UTF-16 surrogate in JVM identifier");
      }
      switch (c) {
        case '"' -> sb.append("\\\"");
        case '\\' -> sb.append("\\\\");
        case '\b' -> sb.append("\\b");
        case '\f' -> sb.append("\\f");
        case '\n' -> sb.append("\\n");
        case '\r' -> sb.append("\\r");
        case '\t' -> sb.append("\\t");
        default -> {
          if (c < 0x20 || c >= 0x7f) {
            sb.append(String.format("\\u%04x", (int) c));
          } else {
            sb.append(c);
          }
        }
      }
    }
    sb.append('"');
    return sb.toString();
  }

  private static String jsonStrList(List<String> items) throws IOException {
    StringBuilder sb = new StringBuilder("[");
    for (int i = 0; i < items.size(); i++) {
      if (i > 0) {
        sb.append(", ");
      }
      sb.append(jsonStr(items.get(i)));
    }
    sb.append(']');
    return sb.toString();
  }

  private static String jsonIntList(List<Integer> items) {
    StringBuilder sb = new StringBuilder("[");
    for (int i = 0; i < items.size(); i++) {
      if (i > 0) {
        sb.append(", ");
      }
      sb.append(items.get(i));
    }
    sb.append(']');
    return sb.toString();
  }

  private record FieldRecord(String name, String descriptor, boolean isStatic) {}

  private record MethodRecord(
      String name,
      String descriptor,
      boolean isStatic,
      boolean isNative,
      List<String> keepAnnotations,
      List<Integer> nonNullParamIndices) {}

  private record ClassRecord(
      String internalName,
      String superName,
      List<String> interfaces,
      List<String> keepAnnotations,
      boolean hasKotlinMetadata,
      List<MethodRecord> methods,
      List<FieldRecord> fields) {}

  private record NativeMethodRecord(
      String classInternalName,
      String methodName,
      String jvmDescriptor,
      boolean isStatic,
      boolean isOverloaded,
      String jniShortSymbol,
      String jniLongSymbol,
      List<String> keepAnnotations,
      List<Integer> kotlinNonNullHints) {}
}
