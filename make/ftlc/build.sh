#!/bin/bash
#
# Builds all of OpenJDK with ftlc (https://github.com/xranby/ftlc) as its C and C++ compiler, and puts ftlc into the
# VM, which uses it as a JIT compiler: see src/hotspot/share/ftlc.
#
#   make/ftlc/build.sh [-o DIR] [--no-jit] [-- arguments for configure]
#
#   FTLC      the ftlc to use, an executable for x86-64 Linux         (default: ftlc in the PATH)
#   FTLC_JIT  its library libftlcjit.so, for the VM: see ftlc's docs/build.md   (default: beside FTLC)
#   BOOT_JDK  a JDK of version 24 or 25, whose javac compiles the classes       (default: that of the javac in the PATH)
#   JOBS      how much to do at once                                  (default: 2; linking the VM takes 3 GB of memory)
#
# This is OpenJDK's own build, with "make images", where make/ftlc/cc stands in for gcc. The result is DIR/jdk (default:
# build/ftlc/jdk). The VM has the C1 compiler and all collectors. It has no class data archive, as making one copies the
# vtables of C++ objects, and those of ftlc have none. It needs what OpenJDK's configure asks for, but no gcc.

set -e
top=$(cd "$(dirname "$(readlink -f "$0")")/../.." && pwd)
out=$top/build/ftlc jit=1
while [ $# -gt 0 ]; do
  case $1 in
    -o) out=$2; shift ;;
    --no-jit) jit= ;;
    --) shift; break ;;
    *) sed -n '3,18s/^# \{0,1\}//p' "$0"; exit 1 ;;
  esac
  shift
done
ftlc=$(command -v "${FTLC:-ftlc}") || { echo "error: no ftlc: set FTLC to it"; exit 1; }
export FTLC=$(readlink -f "$ftlc")
if [ -z "$BOOT_JDK" ]; then
  javac=$(command -v javac) || { echo "error: no JDK: set BOOT_JDK to one"; exit 1; }
  BOOT_JDK=$(dirname "$(dirname "$(readlink -f "$javac")")")
fi
[ "$(uname -sm)" = "Linux x86_64" ] || { echo "error: this builds for x86-64 Linux, there"; exit 1; }
mkdir -p "$out/toolchain"; out=$(cd "$out" && pwd)
for name in gcc g++; do ln -sf "$top/make/ftlc/cc" "$out/toolchain/$name"; done
flags=
if [ -n "$jit" ]; then
  library=$(readlink -f "${FTLC_JIT:-$(dirname "$FTLC")/libftlcjit.so}")
  [ -f "$library" ] || { echo "error: no libftlcjit.so: set FTLC_JIT to it, or give --no-jit"; exit 1; }
  flags="-DFTLC_EMBEDDED -DFTLC_LIBRARY='\"$library\"'"
fi
echo "OpenJDK, with $("$FTLC" --version 2>&1 | head -1), into $out/jdk"

run() { # run <log> <command...>
  local log=$out/$1.log; shift
  "$@" > "$log" 2>&1 || { echo "error: see $log"; grep -m5 -A3 'error' "$log" || tail -5 "$log"; exit 1; }
}
cd "$top"
conf=ftlc
# Again if anything it depends on is another.
asked=$(printf '%s\n' "$BOOT_JDK" "$out" "$flags" "$@")
if [ ! -f "build/$conf/spec.gmk" ] || [ "$asked" != "$(cat "$out/configured" 2>/dev/null)" ]; then
  echo "configure"
  run configure bash configure --with-conf-name=$conf --with-boot-jdk="$BOOT_JDK" --with-toolchain-path="$out/toolchain" \
    --with-jvm-variants=custom \
    --with-jvm-features=compiler1,serialgc,parallelgc,g1gc,zgc,shenandoahgc,epsilongc,jvmti,services,management,jni-check,cds \
    --disable-cds-archive --disable-generate-classlist --disable-precompiled-headers --with-native-debug-symbols=none --disable-warnings-as-errors \
    --with-version-pre= --with-version-opt=ftlc --with-extra-cxxflags="$flags" "$@"
  printf '%s\n' "$asked" > "$out/configured"
fi
# make does not know the compiler as something that what it makes depends on.
if [ -d "build/$conf/hotspot" ] && [ -n "$(find "$FTLC" ${library:+"$library"} -newer "$out/configured" 2>/dev/null)" ]; then
  echo "another ftlc: what it compiled is compiled again"
  run clean make CONF=$conf clean-hotspot clean-libs clean-launchers
fi
touch "$out/configured"
echo "make images: classes, libraries, launchers"
run images make CONF=$conf JOBS="${JOBS:-2}" images
rm -rf "$out/jdk"
cp -a "build/$conf/images/jdk" "$out/jdk"
# Where programs that have Java in them look for the VM.
ln -s custom "$out/jdk/lib/server"
"$out/jdk/bin/java" -version
echo "$out/jdk"
