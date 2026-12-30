/*
 * Copyright (c) 2026, Xerxes Rånby. All rights reserved.
 * DO NOT ALTER OR REMOVE COPYRIGHT NOTICES OR THIS FILE HEADER.
 *
 * This code is free software; you can redistribute it and/or modify it
 * under the terms of the GNU General Public License version 2 only, as
 * published by the Free Software Foundation.
 *
 * This code is distributed in the hope that it will be useful, but WITHOUT
 * ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or
 * FITNESS FOR A PARTICULAR PURPOSE.  See the GNU General Public License
 * version 2 for more details (a copy is included in the LICENSE file that
 * accompanied this code).
 */

// Build with -DFTLC_EMBEDDED and -DFTLC_LIBRARY='"path"', of libftlcjit.so: see make/ftlc/build.sh.
#include "ftlc/ftlcCompiler.hpp"
#include "ftlc/ftlcLibrary.hpp"
#include "jvm_io.h"
#include "logging/log.hpp"

#if defined(FTLC_EMBEDDED) && INCLUDE_FTLC

#include <dlfcn.h>
#include <errno.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <unistd.h>

alignas(16) static const unsigned char library[] = {
#embed FTLC_LIBRARY
};

typedef int (*CompileFunction)(const FtlcJitIns*, long, int, int, FtlcJitCode*);
typedef void (*FreeFunction)(FtlcJitCode*);
typedef int (*InterfaceFunction)();

static CompileFunction _compile = nullptr;
static FreeFunction _free = nullptr;

bool FtlcLibrary::is_loaded() { return _compile != nullptr; }

bool FtlcLibrary::load() {
  const int fd = (int)::syscall(SYS_memfd_create, "libftlcjit.so", 1u);  // closed in what the VM starts
  if (fd < 0) return false;
  for (size_t at = 0; at < sizeof library;) {
    const ssize_t n = ::write(fd, library + at, sizeof library - at);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) {
      ::close(fd);
      return false;
    }
    at += (size_t)n;
  }
  char path[32];
  jio_snprintf(path, sizeof path, "/proc/self/fd/%d", fd);
  void* const handle = ::dlopen(path, RTLD_NOW | RTLD_LOCAL);
  ::close(fd);
  if (handle == nullptr) {
    log_warning(jit)("ftlc: %s", ::dlerror());
    return false;
  }
  InterfaceFunction interface = (InterfaceFunction)::dlsym(handle, "ftlc_jit_interface");
  CompileFunction compile = (CompileFunction)::dlsym(handle, "ftlc_jit_compile");
  _free = (FreeFunction)::dlsym(handle, "ftlc_jit_free");
  if (interface == nullptr || compile == nullptr || _free == nullptr || interface() != ftlc_jit_version) {
    log_warning(jit)("ftlc: a library for another version of the VM");
    return false;
  }
  _compile = compile;
  return true;
}

bool FtlcLibrary::compile(const FtlcJitIns* ins, long count, bool avx2, int level, FtlcJitCode* code) {
  return _compile(ins, count, avx2, level, code) != 0;
}
void FtlcLibrary::free(FtlcJitCode* code) { _free(code); }

#else // FTLC_EMBEDDED

bool FtlcLibrary::load() { return false; }
bool FtlcLibrary::is_loaded() { return false; }
bool FtlcLibrary::compile(const FtlcJitIns*, long, bool, int, FtlcJitCode*) { return false; }
void FtlcLibrary::free(FtlcJitCode*) {}

#endif // FTLC_EMBEDDED
