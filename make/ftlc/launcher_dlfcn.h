/* The java launcher is a static program, but for these: with them it is one the system's loader starts,
   which can load libjvm.so. */
#include <dlfcn.h>
#define FROM_LIBC(n) __attribute__((import_module("libc.so.6"), import_name(#n)))
FROM_LIBC(dlopen) void* libc_dlopen(const char*, int);
#define dlopen libc_dlopen
