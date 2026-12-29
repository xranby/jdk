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

#include "ftlc/ftlcServer.hpp"
#include "runtime/globals.hpp"
#include "runtime/os.hpp"

#if defined(FTLC_EMBEDDED) && defined(LINUX)

#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

static int _socket = -1;

static bool read_all(int fd, void* to, size_t n) {
  for (char* p = (char*)to; n > 0;) {
    ssize_t r = ::read(fd, p, n);
    if (r < 0 && errno == EINTR) continue;
    if (r <= 0) return false;
    p += r, n -= (size_t)r;
  }
  return true;
}

static bool send_all(int fd, const void* from, size_t n) {
  for (const char* p = (const char*)from; n > 0;) {
    ssize_t r = ::send(fd, p, n, MSG_NOSIGNAL);
    if (r < 0 && errno == EINTR) continue;
    if (r <= 0) return false;
    p += r, n -= (size_t)r;
  }
  return true;
}

static int memory_file(const char* name) {
  return (int)::syscall(SYS_memfd_create, name, 0u);
}

// In the process for one compilation: standard input is the source, 3 the output, 4 the compiler.
static void run_ftlc() {
  static const char* const args[] = {"ftlc", "-O3", "-w", "-xc", "-shared", "-nostartfiles", "-ffp-contract=off",
                                     "-fno-strict-aliasing", "-o", "/proc/self/fd/3", "-", nullptr};
  static const char* const env[] = {"PATH=/usr/bin:/bin", "FTLC_CACHE=0", nullptr};
  ::alarm(30);
  ::execve("/proc/self/fd/4", (char* const*)args, (char* const*)env);
  ::_exit(127);
}

static bool send_file(int to, int fd, bool ok) {
  struct stat st;
  uint64_t head[2] = {ok, 0};
  if (::fstat(fd, &st) == 0) head[1] = (uint64_t)st.st_size;
  if (!send_all(to, head, sizeof head)) return false;
  if (head[1] == 0) return true;
  void* p = ::mmap(nullptr, head[1], PROT_READ, MAP_PRIVATE, fd, 0);
  bool sent = p != MAP_FAILED && send_all(to, p, head[1]);
  if (p != MAP_FAILED) ::munmap(p, head[1]);
  return sent;
}

void FtlcServer::serve(int socket) {
  // Nothing of the VM's: not its files, which would stay open, nor its signal handlers.
  int keep = ::dup2(socket, 3);
  for (int fd = 4; fd < 4096; fd++) ::close(fd);
  for (int s = 1; s < 32; s++)
    if (s != SIGKILL && s != SIGSTOP) ::signal(s, s == SIGINT || s == SIGHUP || s == SIGTSTP ? SIG_IGN : SIG_DFL);
  sigset_t none;
  sigemptyset(&none);
  ::sigprocmask(SIG_SETMASK, &none, nullptr);
  ::prctl(PR_SET_NAME, "ftlc", 0, 0, 0);
  int devnull = ::open("/dev/null", O_RDWR);
  ::dup2(devnull, 0), ::dup2(devnull, 1), ::dup2(devnull, 2), ::close(devnull);
  size_t size;
  const unsigned char* executable = embedded(&size);
  int compiler = memory_file("ftlc");
  for (size_t at = 0; at < size;) {
    ssize_t n = ::write(compiler, executable + at, size - at);
    if (n <= 0) ::_exit(1);
    at += (size_t)n;
  }
  // Its end of the socket closes with the VM.
  for (uint64_t length; read_all(keep, &length, sizeof length);) {
    int source = memory_file("source"), object = memory_file("object"), messages = memory_file("messages");
    char buffer[4096];
    for (uint64_t left = length; left > 0;) {
      size_t n = (size_t)MIN2(left, (uint64_t)sizeof buffer);
      if (!read_all(keep, buffer, n) || ::write(source, buffer, n) != (ssize_t)n) ::_exit(1);
      left -= n;
    }
    ::lseek(source, 0, SEEK_SET);
    pid_t child = ::fork();
    if (child == 0) {
      ::dup2(source, 0), ::dup2(messages, 1), ::dup2(messages, 2);
      // 3 and 4 may be in use for others of these.
      int o = ::fcntl(object, F_DUPFD, 16), c = ::fcntl(compiler, F_DUPFD, 16);
      ::dup2(o, 3), ::dup2(c, 4);
      for (int fd = 5; fd < 64; fd++) ::close(fd);
      run_ftlc();
    }
    int status = -1;
    while (child > 0 && ::waitpid(child, &status, 0) < 0 && errno == EINTR) {}
    bool ok = child > 0 && status == 0;
    bool sent = send_file(keep, ok ? object : messages, ok);
    ::close(source), ::close(object), ::close(messages);
    if (!sent) break;
  }
  ::_exit(0);
}

bool FtlcServer::is_running() { return _socket >= 0; }

bool FtlcServer::start() {
  int ends[2];
  if (::socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, ends) != 0) return false;
  pid_t pid = ::fork();
  if (pid == 0) serve(ends[1]);
  ::close(ends[1]);
  if (pid < 0) {
    ::close(ends[0]);
    return false;
  }
  _socket = ends[0];
  return true;
}

bool FtlcServer::compile(const char* source, size_t length, char** out, size_t* out_length) {
  *out = nullptr, *out_length = 0;
  uint64_t n = length, head[2] = {0, 0};
  if (_socket < 0) return false;
  if (!send_all(_socket, &n, sizeof n) || !send_all(_socket, source, length) || !read_all(_socket, head, sizeof head)) {
    ::close(_socket);
    _socket = -1;
    return false;
  }
  char* p = (char*)os::malloc(head[1] + 1, mtCompiler);
  if (p == nullptr || !read_all(_socket, p, head[1])) {
    os::free(p);
    ::close(_socket);
    _socket = -1;
    return false;
  }
  p[head[1]] = '\0';
  *out = p, *out_length = head[1];
  return head[0] != 0;
}

#else // FTLC_EMBEDDED

bool FtlcServer::start() { return false; }
bool FtlcServer::is_running() { return false; }
bool FtlcServer::compile(const char*, size_t, char** out, size_t* out_length) {
  *out = nullptr, *out_length = 0;
  return false;
}

#endif // FTLC_EMBEDDED
