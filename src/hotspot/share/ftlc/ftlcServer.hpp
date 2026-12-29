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

#ifndef SHARE_FTLC_FTLCSERVER_HPP
#define SHARE_FTLC_FTLCSERVER_HPP

#include "memory/allStatic.hpp"
#include "utilities/globalDefinitions.hpp"

// Runs the ftlc compiler, which the VM has in it as an executable, from memory. A process forked from the
// VM when it starts does that, once for each compilation: it stays small however large the heap grows, and
// whatever happens to the compiler does not happen to the VM.
class FtlcServer : AllStatic {
 private:
  static const unsigned char* embedded(size_t* size);  // the executable
  static void serve(int socket);
 public:
  static bool start();
  static bool is_running();
  // Compiles C to an ELF shared library in memory. On success *out is to be freed with os::free. On
  // failure it is null, or ftlc's messages.
  static bool compile(const char* source, size_t length, char** out, size_t* out_length);
};

#endif // SHARE_FTLC_FTLCSERVER_HPP
