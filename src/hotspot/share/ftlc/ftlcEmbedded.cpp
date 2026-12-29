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

// The ftlc compiler itself, a static executable, as data of the VM. Build with -DFTLC_EMBEDDED and
// -DFTLC_EXECUTABLE='"path"': see make/ftlc/build-libjvm.sh.
#include "ftlc/ftlcServer.hpp"

#if defined(FTLC_EMBEDDED)

alignas(16) static const unsigned char executable[] = {
#embed FTLC_EXECUTABLE
};

const unsigned char* FtlcServer::embedded(size_t* size) {
  *size = sizeof executable;
  return executable;
}

#endif // FTLC_EMBEDDED
