#!/bin/bash
#
# Builds OpenJDK's VM and core libraries with ftlc (https://github.com/xranby/ftlc), and puts ftlc into the
# VM, which uses it as a JIT compiler: see src/hotspot/share/ftlc.
#
#   make/ftlc/build.sh [-o DIR] [-O LEVEL] [--no-jit]
#
#   FTLC      the ftlc to use, a static executable for x86-64 Linux   (default: ftlc in the PATH)
#   FTLC_JIT  its library libftlcjit.so, for the VM: see ftlc's docs/build.md   (default: beside FTLC)
#   BOOT_JDK  a JDK of this version, whose classes and other libraries the result has
#   JOBS      how many libraries to compile at once                   (default: 2)
#
# The result is DIR/jdk (default: build/ftlc/jdk), a JDK whose bin/java, lib/server/libjvm.so and lib/lib{java,
# jimage,net,nio,verify,zip}.so are ftlc's. The VM has the C1 compiler and all collectors. It has no class data
# archive, as making one copies the vtables of C++ objects, and those of ftlc have none: -Xshare:dump crashes.
# Needs what OpenJDK's configure does, but for the libraries of java.desktop, and python3.

set -e
top=$(cd "$(dirname "$(readlink -f "$0")")/../.." && pwd)
out=$top/build/ftlc level=-O3 jit=1
while [ $# -gt 0 ]; do
  case $1 in
    -o) out=$2; shift ;;
    -O) level=-O$2; shift ;;
    --no-jit) jit= ;;
    *) sed -n '3,19s/^# \{0,1\}//p' "$0"; exit 1 ;;
  esac
  shift
done
ftlc=$(command -v "${FTLC:-ftlc}") || { echo "error: no ftlc: set FTLC to it"; exit 1; }
ftlc=$(readlink -f "$ftlc")
if [ -n "$jit" ]; then
  library=$(readlink -f "${FTLC_JIT:-$(dirname "$ftlc")/libftlcjit.so}")
  [ -f "$library" ] || { echo "error: no libftlcjit.so: set FTLC_JIT to it, or give --no-jit"; exit 1; }
fi
if [ -z "$BOOT_JDK" ]; then
  javac=$(command -v javac) || { echo "error: no JDK: set BOOT_JDK to one"; exit 1; }
  BOOT_JDK=$(dirname "$(dirname "$(readlink -f "$javac")")")
fi
. "$top/make/conf/version-numbers.conf"
version=$("$BOOT_JDK/bin/java" -XshowSettings:properties -version 2>&1 | sed -n 's/^ *java.vm.version = //p')
case $version in
  $DEFAULT_VERSION_FEATURE.*) ;;
  *) echo "error: $BOOT_JDK is version $version, and this is the source of $DEFAULT_VERSION_FEATURE"; exit 1 ;;
esac
[ "$(uname -sm)" = "Linux x86_64" ] || { echo "error: this builds for x86-64 Linux, there"; exit 1; }
mkdir -p "$out"; out=$(cd "$out" && pwd); logs=$out/log; mkdir -p "$logs" "$out/lib"
echo "OpenJDK $version, with $("$ftlc" --version 2>&1 | head -1) into $out/jdk"

run() { # run <log> <command...>
  local log=$logs/$1.log; shift
  "$@" > "$log" 2>&1 || { echo "error: see $log"; grep -m5 -A3 'error' "$log" || tail -5 "$log"; exit 1; }
}

# OpenJDK's own build for what it generates, and for the flags it compiles HotSpot with. Its configure asks for the
# headers of libraries only java.desktop needs, which is not built here.
fake=$out/no-desktop
mkdir -p "$fake/cups" "$fake/fontconfig"
for h in cups/cups cups/ppd fontconfig/fontconfig; do echo "/* only for configure */" > "$fake/$h.h"; done
IFS=+ read -r numbers build <<< "$version"
opt=${build#*-}; [ "$opt" = "$build" ] && opt=
conf=for-ftlc-gcs
cd "$top"
if [ ! -f "build/$conf/spec.gmk" ]; then
  echo "configure"
  run configure bash configure --with-conf-name=$conf --with-boot-jdk="$BOOT_JDK" --enable-headless-only \
    --with-cups-include="$fake" --with-fontconfig-include="$fake" --with-jvm-variants=custom \
    --with-jvm-features=compiler1,serialgc,parallelgc,g1gc,zgc,shenandoahgc,epsilongc,jvmti,services,management,jni-check,cds --with-native-debug-symbols=none \
    --disable-warnings-as-errors --with-version-build="${build%%-*}" --with-version-pre= --with-version-opt="$opt"
fi
echo "generated sources"
run gensrc make CONF=$conf JOBS="${JOBS:-2}" hotspot-custom-gensrc java.base-java compile-commands-hotspot

python3 - "$top/build/$conf/compile_commands.json" "$out" <<'P'
import json, shlex, sys
flags, files = {}, []
for c in json.load(open(sys.argv[1])):
    if 'libjvm' not in c['command'] or not c['file'].endswith(('.cpp', '.S')): continue
    # ftlc has its own way with this one: HotSpot's portable SafeFetch
    if 'safefetch_linux' in c['file']: continue
    files.append(c['file'])
    if c['file'].endswith('.cpp'):
        for a in shlex.split(c['command']):
            if a[:2] in ('-D', '-I') and 'precompiled' not in a and 'THIS_FILE' not in a: flags[a] = 1
quote = lambda a: "'" + a.replace("'", "'\\''") + "'"
open(sys.argv[2] + '/hotspot.rsp', 'w').write('\n'.join(quote(a) for a in list(flags) + sorted(files)) + '\n')
P

if [ -n "$jit" ]; then
  embed=(-DFTLC_EMBEDDED "-DFTLC_LIBRARY=\"$library\"")
fi
origin='-Wl,-rpath,$ORIGIN'
java=$top/src/java.base
includes=(-I"$top/build/$conf/support/headers/java.base" -I"$java/share/native/include" -I"$java/unix/native/include"
          -I"$java/share/native/libzip/zlib" -I"$top/src/hotspot/share/include" -I"$top/src/hotspot/os/posix/include")
for l in libjava libjimage libzip libnet libnio libnio/ch libnio/fs libjli launcher; do
  for p in share unix linux; do
    [ -d "$java/$p/native/$l" ] && includes+=(-I"$java/$p/native/$l")
  done
done
includes+=(-I"$top/build/$conf/support/modules_include/java.base" -I"$top/build/$conf/support/modules_include/java.base/linux")
IFS=. read -r feature interim update patch _ <<< "$numbers.0.0.0"
defines=(-DLINUX -D_GNU_SOURCE -D_LARGEFILE64_SOURCE -DNDEBUG -D_LP64=1 -D_LITTLE_ENDIAN=1 -D_REENTRANT -Damd64
         '-DARCHPROPNAME="amd64"' '-DARCH="amd64"' -DHAVE_ZLIB_H -DVERSION_FEATURE="$feature" -DVERSION_INTERIM="$interim"
         -DVERSION_UPDATE="$update" -DVERSION_PATCH="$patch" "-DVERSION_NUMBER=\"$numbers\"" "-DVERSION_STRING=\"$version\""
         '-DVERSION_PRE=""' "-DVERSION_BUILD=\"${build%%-*}\"" "-DVERSION_OPT=\"$opt\"" "-DVERSION_SHORT=\"$numbers\""
         "-DVERSION_SPECIFICATION=\"$feature\"" '-DVERSION_DATE="'"$DEFAULT_VERSION_DATE"'"' '-DVENDOR="N/A"'
         "-DVERSION_CLASSFILE_MAJOR=$DEFAULT_VERSION_CLASSFILE_MAJOR" "-DVERSION_CLASSFILE_MINOR=$DEFAULT_VERSION_CLASSFILE_MINOR"
         '-DVENDOR_URL="https://github.com/xranby/jdk"' '-DVENDOR_URL_BUG="https://github.com/xranby/jdk/issues"'
         '-DVENDOR_URL_VM_BUG="https://github.com/xranby/jdk/issues"' '-DLAUNCHER_NAME="openjdk"' '-DPROGNAME="java"'
         -DENABLE_ARG_FILES -DEXPAND_CLASSPATH_WILDCARDS)

echo "libjvm.so"
run libjvm "$ftlc" -shared -Wl,-soname,libjvm.so $level -w -std=c++14 -fno-exceptions -fno-rtti "${embed[@]}" \
  @"$out/hotspot.rsp" -o "$out/lib/libjvm.so"

sources() { # the C files of a library
  local p
  for p in share unix linux; do ls "$java/$p/native/$1"/*.c "$java/$p/native/$1"/*.cpp 2>/dev/null || true; done
}
library() { # library <name> <libraries it needs> [more sources]
  local name=$1 needs=$2; shift 2
  run "lib$name" "$ftlc" -shared "$origin" -O2 -w "${defines[@]}" "${includes[@]}" $(sources "lib$name") "$@" \
    -L"$out/lib" $needs -o "$out/lib/lib$name.so"
}
echo "libjava.so libjimage.so libverify.so libzip.so libnet.so libnio.so"
library java -ljvm
library jimage -ljvm &
library verify "-ljvm -ljava" &
library net "-ljvm -ljava" & jobs=($(jobs -p))
for j in "${jobs[@]}"; do wait $j; done
library zip "-ljvm -ljava" $(ls "$java"/share/native/libzip/zlib/*.c | grep -v /gz) &
library nio "-ljvm -ljava -lnet" $(sources libnio/ch) $(sources libnio/fs) & jobs=($(jobs -p))
for j in "${jobs[@]}"; do wait $j; done

echo "java"
z=$java/share/native/libzip/zlib
run java "$ftlc" -O2 -w -include "$top/make/ftlc/launcher_dlfcn.h" "${defines[@]}" "${includes[@]}" \
  "$java/share/native/launcher/main.c" $(sources libjli) "$z"/{zadler32,zcrc32,inflate,inffast,inftrees,zutil}.c -o "$out/java"

echo "jdk"
rm -rf "$out/jdk"
mkdir "$out/jdk"
# With what links lead to, but for those that lead nowhere: a system's JDK has some to what is not installed.
for d in bin conf lib release; do
  (cd "$BOOT_JDK" && find -L "$d" \( -path lib/server -o -path lib/src.zip \) -prune -o -type f -print0) |
    tar -C "$BOOT_JDK" -ch --null -T - -f - | tar -C "$out/jdk" -xf -
done
mkdir "$out/jdk/lib/server"
cp "$out/lib/libjvm.so" "$out/jdk/lib/server/"
cp "$out"/lib/lib{java,jimage,net,nio,verify,zip}.so "$out/jdk/lib/"
cp "$out/java" "$out/jdk/bin/java"
"$out/jdk/bin/java" -version
echo "$out/jdk"
