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

#ifndef SHARE_FTLC_FTLCLIBRARY_HPP
#define SHARE_FTLC_FTLCLIBRARY_HPP

#include "ftlc/ftlcJit.h"
#include "memory/allStatic.hpp"
#include "utilities/globalDefinitions.hpp"

// ftlc's optimizer and code generator: a shared library that the VM has in it, and loads from memory. Apart from the VM
// so that the names in the two, of which many are the same, do not meet.
class FtlcLibrary : AllStatic {
 public:
  static bool load();
  static bool is_loaded();
  // From any thread. If it fails, code has the reason. To be freed either way.
  static bool compile(const FtlcJitIns* ins, long count, bool avx2, int level, FtlcJitCode* code);
  static void free(FtlcJitCode* code);
};

#endif // SHARE_FTLC_FTLCLIBRARY_HPP
