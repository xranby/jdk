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

#ifndef SHARE_FTLC_FTLCCOMPILER_HPP
#define SHARE_FTLC_FTLCCOMPILER_HPP

#include "memory/allStatic.hpp"
#include "utilities/globalDefinitions.hpp"

// Where the VM may have ftlc: it is made for this, and stands in for C1.
#if defined(LINUX) && defined(AMD64) && defined(COMPILER1)
#define INCLUDE_FTLC 1
#else
#define INCLUDE_FTLC 0
#endif

class ciEnv;
class ciMethod;

// Compiles methods that compute, by translating their bytecodes to instructions for ftlc's optimizer and code generator:
// see ftlcJit.h.
//
// The code runs like that of a native method: the wrapper HotSpot makes for one passes its arguments,
// has the frame on record for stack walks and forwards exceptions. While it runs the thread is in the
// VM, so no garbage collection moves an object under it but where it asks: at the end of each loop,
// when it allocates, and when it calls through the VM. Around that its references are where the collector finds and
// changes them: see ftlcFrames.hpp.
//
// What it does not translate is left to C1.
class FtlcCompiler : AllStatic {
 public:
  static void initialize();
  // True if the method was compiled and its code installed.
  static bool compile(ciEnv* env, ciMethod* method);
  // Whether the collector works beside the program and moves what it uses: ZGC and Shenandoah. Then references are loaded
  // with its help, and a returned one is in a handle while it looks at the caller's frame.
  static bool frames_are_watched();
};

#endif // SHARE_FTLC_FTLCCOMPILER_HPP
