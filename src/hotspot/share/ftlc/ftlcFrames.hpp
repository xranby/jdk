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

#ifndef SHARE_FTLC_FTLCFRAMES_HPP
#define SHARE_FTLC_FTLCFRAMES_HPP

#include "memory/allStatic.hpp"
#include "utilities/globalDefinitions.hpp"

class frame;
class JavaThread;
class Method;
class OopClosure;

// What the code ftlc makes of Java methods keeps on the stack. It writes these itself: see FtlcTranslator.

// Where a method is that is inlined in the code: null for the caller of the method itself.
struct FtlcScope {
  Method* method;
  int bci;            // of the call in the caller
  FtlcScope* caller;
};

// The references of one function, while objects may move.
struct FtlcReferences {
  FtlcReferences* previous;
  intptr_t count;
  void* references[1];
};

// One call of a function made by ftlc. One without a scope marks where a wrapper called the first.
struct FtlcActivation {
  FtlcActivation* previous;
  FtlcReferences* references;
  FtlcScope* scope;   // where it last called into the VM
  intptr_t bci;
};

// Where the interpreter goes on for code that has no instructions for what comes.
struct FtlcResume {
  Method* method;
  int bci, locals, operands;  // slots of both
};

class FtlcFrames : AllStatic {
 public:
  // The scope of a function while the interpreter does the rest of its method, and so has the frame of it.
  static FtlcScope left;
  // Whether that is so for all that the wrapper with this frame called.
  static bool all_left(const JavaThread* thread, const frame& fr);
  static void oops_do(JavaThread* thread, OopClosure* f);
  // The innermost of those the wrapper with this frame called, and then who called that.
  static const FtlcActivation* activation(const JavaThread* thread, const frame& fr);
  static const FtlcActivation* caller(const FtlcActivation* a);
};

#endif // SHARE_FTLC_FTLCFRAMES_HPP
