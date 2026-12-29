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

#include "ci/ciConstant.hpp"
#include "ci/ciEnv.hpp"
#include "ci/ciField.hpp"
#include "ci/ciInstanceKlass.hpp"
#include "ci/ciMethod.hpp"
#include "ci/ciStreams.hpp"
#include "ci/ciTypeArrayKlass.hpp"
#include "ci/ciUtilities.inline.hpp"
#include "classfile/vmClasses.hpp"
#include "classfile/vmSymbols.hpp"
#include "compiler/compileBroker.hpp"
#include "compiler/compileTask.hpp"
#include "ftlc/ftlcCompiler.hpp"
#include "ftlc/ftlcFrames.hpp"
#include "ftlc/ftlcServer.hpp"
#include "gc/shared/barrierSet.hpp"
#include "gc/shared/cardTable.hpp"
#include "gc/shared/cardTableBarrierSet.hpp"
#include "interpreter/linkResolver.hpp"
#include "logging/log.hpp"
#include "memory/oopFactory.hpp"
#include "memory/resourceArea.hpp"
#include "oops/compressedOops.hpp"
#include "oops/instanceKlass.inline.hpp"
#include "oops/klassVtable.hpp"
#include "oops/objArrayOop.inline.hpp"
#include "oops/oop.inline.hpp"
#include "runtime/frame.inline.hpp"
#include "runtime/handles.inline.hpp"
#include "runtime/interfaceSupport.inline.hpp"
#include "runtime/javaCalls.hpp"
#include "runtime/javaThread.inline.hpp"
#include "runtime/jniHandles.hpp"
#include "runtime/mutexLocker.hpp"
#include "runtime/safepointMechanism.hpp"
#include "runtime/sharedRuntime.hpp"
#include "runtime/signature.hpp"
#include "runtime/stubRoutines.hpp"
#include "utilities/exceptions.hpp"
#include "utilities/growableArray.hpp"
#include "utilities/ostream.hpp"
#if defined(LINUX) && defined(_LP64)
#include <elf.h>
#include <sys/mman.h>

// ---------------------------------------------------------------------------------------------------
// What the compiled code calls. T is the JavaThread.

enum FtlcThrow { throw_null, throw_index, throw_div, throw_stack };

// The code for one method, and how it does. It is never freed, as its nmethod is not told apart from others when it is.
struct FtlcCode : public CHeapObj<mtCompiler> {
  Method* method;
  volatile int calls;      // through the VM, of what was not inlined
  FtlcCode* next;
};

// A call that goes through the VM.
struct FtlcCall : public CHeapObj<mtCompiler> {
  FtlcCode* code;
  Method* method;          // as resolved
  bool is_static, is_exact;
};

class FtlcRuntime : AllStatic {
  // Methods whose code was given up, as too many of its calls went through the VM: once, and it is compiled anew,
  // for the classes there are then; twice, and it is C1's.
  static const int too_many_calls = 5000;
  static FtlcCode* _given_up;

  static void at(JavaThread* T, FtlcScope* scope, int bci) {
    FtlcActivation* a = T->ftlc_activations();
    a->scope = scope, a->bci = bci;
  }
 public:
  static int times_given_up(Method* m) {
    MutexLocker ml(Ftlc_lock, Mutex::_no_safepoint_check_flag);
    int n = 0;
    for (FtlcCode* c = _given_up; c != nullptr; c = c->next) n += c->method == m;
    return n;
  }
  static void give_up(JavaThread* T, FtlcCode* code) {
    {
      MutexLocker ml(Ftlc_lock, Mutex::_no_safepoint_check_flag);
      code->next = _given_up;
      _given_up = code;
    }
    nmethod* nm = code->method->code();
    if (nm != nullptr && nm->is_ftlc_method()) nm->make_not_entrant(nmethod::InvalidationReason::UNCOMMON_TRAP);
    if (PrintFtlc) {
      ResourceMark rm(T);
      ttyLocker ttyl;
      tty->print_cr("ftlc give up  %s", code->method->external_name());
    }
  }

  static void enter(JavaThread* T, FtlcActivation* a) {
    ThreadStateTransition::transition_from_native(T, _thread_in_vm);
    T->last_handle_mark()->push();
    a->previous = T->ftlc_activations();
    a->references = nullptr;
    a->scope = nullptr;
    T->set_ftlc_activations(a);
  }
  static void leave(JavaThread* T) {
    T->set_ftlc_activations(T->ftlc_activations()->previous);
    T->last_handle_mark()->pop_and_restore();
    ThreadStateTransition::transition_from_vm(T, _thread_in_native);
  }
  // A returned object, for the wrapper to resolve.
  static jobject local(JavaThread* T, oopDesc* o) { return JNIHandles::make_local(T, cast_to_oop(o)); }
  static void poll(JavaThread* T, FtlcScope* scope, int bci) {
    at(T, scope, bci);
    ThreadBlockInVM blocked(T);
  }
  // Calls what is not inlined. The arguments are 8 bytes each, as is the result.
  static jlong call(JavaThread* THREAD, FtlcScope* scope, int bci, FtlcCall* c, jlong* a) {
    at(THREAD, scope, bci);
    if (Atomic::add(&c->code->calls, 1) == too_many_calls) give_up(THREAD, c->code);
    HandleMark hm(THREAD);
    methodHandle m(THREAD, c->method);
    JavaCallArguments arguments(m->size_of_parameters());
    int n = 0;
    Handle receiver;
    if (!c->is_static) {
      receiver = Handle(THREAD, cast_to_oop((void*)a[n++]));
      arguments.push_oop(receiver);
    }
    for (SignatureStream ss(m->signature()); !ss.at_return_type(); ss.next()) {
      const jlong v = a[n++];
      switch (ss.type()) {
        case T_LONG: arguments.push_long(v); break;
        case T_DOUBLE: arguments.push_double(jdouble_cast(v)); break;
        case T_FLOAT: arguments.push_float(jfloat_cast((jint)v)); break;
        case T_OBJECT: case T_ARRAY: arguments.push_oop(Handle(THREAD, cast_to_oop((void*)v))); break;
        default: arguments.push_int((jint)v);
      }
    }
    JavaValue result(m->result_type());
    if (!c->is_static && !c->is_exact) {
      Klass* k = receiver->klass();
      Method* selected = nullptr;
      if (m->method_holder()->is_interface()) {
        bool found = false;
        if (k->is_instance_klass() && m->has_itable_index())
          selected = InstanceKlass::cast(k)->method_at_itable_or_null(m->method_holder(), m->itable_index(), found);
      } else if (m->has_vtable_index()) {
        selected = k->method_at_vtable(m->vtable_index());
      } else {
        selected = m();
      }
      if (selected == nullptr || selected->is_abstract() || (m->method_holder()->is_interface() && !selected->is_public())) {
        // With all the checks and errors there are.
        CallInfo info;
        LinkInfo link(m->method_holder(), m->name(), m->signature());
        if (m->method_holder()->is_interface()) {
          LinkResolver::resolve_interface_call(info, receiver, k, link, true, CHECK_0);
        } else {
          LinkResolver::resolve_virtual_call(info, receiver, k, link, true, CHECK_0);
        }
        m = methodHandle(THREAD, info.selected_method());
      } else {
        m = methodHandle(THREAD, selected);
      }
    }
    JavaCalls::call(&result, m, &arguments, CHECK_0);
    switch (result.get_type()) {
      case T_LONG: return result.get_jlong();
      case T_DOUBLE: return jlong_cast(result.get_jdouble());
      case T_FLOAT: return jint_cast(result.get_jfloat());
      case T_OBJECT: case T_ARRAY: return (jlong)cast_from_oop<void*>(result.get_oop());
      case T_VOID: return 0;
      default: return result.get_jint();
    }
  }
  // Where it is was written down by the code.
  static void raise(JavaThread* THREAD, int what, int a, int b) {
    ResourceMark rm(THREAD);
    switch (what) {
      case throw_null:
        THROW(vmSymbols::java_lang_NullPointerException());
      case throw_index: {
        stringStream ss;
        ss.print("Index %d out of bounds for length %d", a, b);
        THROW_MSG(vmSymbols::java_lang_ArrayIndexOutOfBoundsException(), ss.as_string());
      }
      case throw_div:
        THROW_MSG(vmSymbols::java_lang_ArithmeticException(), "/ by zero");
      case throw_stack:
        Exceptions::throw_stack_overflow_exception(THREAD, __FILE__, __LINE__, methodHandle());
        return;
    }
  }
  static oopDesc* new_type_array(JavaThread* THREAD, int type, int length) {
    return oopFactory::new_typeArray((BasicType)type, length, THREAD);
  }
  static oopDesc* new_object_array(JavaThread* THREAD, Klass* element, int length) {
    return oopFactory::new_objArray(element, length, THREAD);
  }
  static oopDesc* new_object(JavaThread* THREAD, InstanceKlass* klass) {
    return klass->allocate_instance(THREAD);
  }
  static void store_element(JavaThread* THREAD, oopDesc* array, int index, oopDesc* value) {
    objArrayOop a = objArrayOop(cast_to_oop(array));
    oop v = cast_to_oop(value);
    Klass* element = ObjArrayKlass::cast(a->klass())->element_klass();
    if (v == nullptr || v->klass()->is_subtype_of(element)) {
      a->obj_at_put(index, v);
      return;
    }
    ResourceMark rm(THREAD);
    stringStream ss;
    ss.print("%s", v->klass()->external_name());
    THROW_MSG(vmSymbols::java_lang_ArrayStoreException(), ss.as_string());
  }
  static void cast(JavaThread* THREAD, oopDesc* object, Klass* klass) {
    Klass* k = cast_to_oop(object)->klass();
    if (k->is_subtype_of(klass)) return;
    ResourceMark rm(THREAD);
    THROW_MSG(vmSymbols::java_lang_ClassCastException(), SharedRuntime::generate_class_cast_message(k, klass));
  }
  static void store_field(oopDesc* object, int offset, oopDesc* value) {
    cast_to_oop(object)->obj_field_put(offset, cast_to_oop(value));
  }
  static int instance_of(oopDesc* object, Klass* klass) { return cast_to_oop(object)->klass()->is_subtype_of(klass); }
};

FtlcCode* FtlcRuntime::_given_up = nullptr;

void FtlcFrames::oops_do(JavaThread* thread, OopClosure* f) {
  for (FtlcActivation* a = thread->ftlc_activations(); a != nullptr; a = a->previous)
    for (FtlcReferences* r = a->references; r != nullptr; r = r->previous)
      for (intptr_t i = 0; i < r->count; i++) f->do_oop((oop*)&r->references[i]);
}

const FtlcActivation* FtlcFrames::activation(const JavaThread* thread, const frame& fr) {
  // The wrapper calls the code, so of what is further in than the wrapper it is the outermost.
  const FtlcActivation* found = nullptr;
  if (thread != nullptr)
    for (const FtlcActivation* a = thread->ftlc_activations(); a != nullptr && (intptr_t*)a < fr.sp(); a = a->previous) found = a;
  return found;
}

// ---------------------------------------------------------------------------------------------------
// Bytecodes to C

static const char* const c_prelude =
  "#include <setjmp.h>\n"
  "typedef signed char jb; typedef unsigned short jc; typedef short js; typedef int ji; typedef long jl;\n"
  "typedef float jf; typedef double jd; typedef char* ja; typedef unsigned ju; typedef unsigned long jul;\n"
  "#define AT(t,o,k) (*(t*)((o)+(k)))\n"
  "static ji d2i(jd x){return x!=x?0:x>=2147483647.0?2147483647:x<=-2147483648.0?(-2147483647-1):(ji)x;}\n"
  "static jl d2l(jd x){return x!=x?0:x>=9223372036854775807.0?0x7fffffffffffffffL:x<=-9223372036854775808.0?(-0x7fffffffffffffffL-1):(jl)x;}\n"
  "static ji cmpl(jd a,jd b){return a>b?1:a==b?0:-1;}\n"
  "static ji cmpg(jd a,jd b){return a<b?-1:a==b?0:1;}\n"
  "static ji lcmp(jl a,jl b){return (a>b)-(a<b);}\n"
;

// What all the functions made for one method share.
struct FtlcUnit : public StackObj {
  ciEnv* env;
  FtlcCode* code;
  stringStream declarations, bodies;
  int functions = 0;
  int bytecodes = 0;
  bool loops = false, recurses = false;
  ciMethod* refused = nullptr;     // the last that could not be inlined, and why
  const char* reason = nullptr;
  FtlcUnit(ciEnv* env, FtlcCode* code) : env(env), code(code), declarations(4 * K), bodies(16 * K) {}
};

// Makes a C function of a method: the one to compile, or one that is inlined in it at one place.
class FtlcTranslator : public ResourceObj {
  FtlcUnit* const _unit;
  FtlcTranslator* const _caller;
  FtlcScope* const _scope;
  const bool _in_loop;     // the call is
  const char* _failure;

  // What it may do, for its caller to be ready for.
  bool _throws, _moves;    // moves objects: a safepoint
  bool _stores;            // references into objects
  bool _recursive;

  // A call, and what it may turn out to be of.
  struct Target {
    FtlcTranslator* function;
    bool by_vtable;        // or by class
    Klass* classes[4];
    int count;
    Method* method;
    // Whether the class K is such.
    void print(stringStream* o, int vtable_offset) const {
      if (by_vtable) o->print("AT(jul,(ja)K,%d)==%luUL", vtable_offset, (unsigned long)p2i(method));
      for (int j = 0; j < count; j++) o->print("%sK==%luUL", j > 0 ? "||" : "", (unsigned long)p2i(classes[j]));
    }
  };
  struct Site : public ResourceObj {
    int bci;
    bool exact;            // of the first target, whatever the receiver
    bool through_vm;       // if of none of them
    int vtable_offset;
    GrowableArray<Target>* targets;
    FtlcCall* call;
  };
  GrowableArray<Site*> _sites;
  bool* _resumes;          // per bci: the fast version of a loop may go on here

  // For the function being translated
  ciMethod* _method;
  const int _number;
  stringStream* _s;
  char** _stacks;          // per bci: the types on the operand stack, or null if not reached
  bool* _targets;          // per bci: something jumps there
  char _stack[256];
  int _depth;
  int _bci;
  GrowableArray<int>* _work;
  bool _used[400][5];      // which variables there are: by variable(), and type
  bool _emitting;
  bool _ends;              // the instruction does not go on to the next

  // for (; i < limit; i++) with nothing in it that loops or may move objects. It is there twice: first the turns
  // that need no check of an index that is i, in blocks between safepoints, as a loop ftlc can use vectors for;
  // then as any other, for the rest, and for what is to throw.
  struct Loop {
    int header, body, step, back;  // bcis: the test, what follows it, i++, and the jump to the test
    int var;
    int limit, limit_local;        // a constant, if the local is -1
    bool limit_is_length, inclusive;
  };
  GrowableArray<Loop> _loops;
  const Loop* _fast;               // while its first version is written
  bool _fast_fails;
  bool _stored[200];               // the locals it assigns
  bool _checked[200 + 8];          // the arrays whose length bounds it
  bool _masked[200 + 8];         // and of these, the ones of bytes or booleans that it writes
  // A reference that is the same all through the loop: a row of an array of arrays, or a field. It is loaded ahead
  // of each block, and may bound it as the arrays in locals do.
  struct Ahead {
    int object;                    // the local, or -1 for a static field
    int index;                     // the local that is the index, or -1 for a field
    int offset;
    char base[48];
  };
  GrowableArray<Ahead> _ahead;
  bool _references_change;         // the loop stores references

  int _origin[256];                // per operand: the local it was loaded from, or -1
  bool _not_null[256];             // per operand
  bool _local_not_null[200];
  bool _keeps_this;                // local 0 is the receiver all the time
  bool _needs[200];                // the locals that are not to be null in the fast version
  // In the fast version, a receiver that is the same all through, of the class expected.
  struct Known { int local; Site* site; };
  GrowableArray<Known> _known;
  GrowableArray<int> _saved;       // the references save() saved, for reload()

  // Where paths meet.
  void forget() {
    for (int i = 0; i < 256; i++) _origin[i] = -1, _not_null[i] = false;
    memset(_local_not_null, 0, sizeof _local_not_null);
  }
  void stored(int l, bool not_null) {
    for (int i = 0; i < 256; i++)
      if (_origin[i] == l) _origin[i] = -1;
    if (l < max_locals) _local_not_null[l] = not_null;
  }

  static int type_index(char t) { return t == 'i' ? 0 : t == 'j' ? 1 : t == 'f' ? 2 : t == 'd' ? 3 : 4; }
  static const char* c_type(char t) { return t == 'i' ? "ji" : t == 'j' ? "jl" : t == 'f' ? "jf" : t == 'd' ? "jd" : "ja"; }
  static char kind_of(BasicType t) {
    switch (t) {
      case T_BOOLEAN: case T_BYTE: case T_CHAR: case T_SHORT: case T_INT: return 'i';
      case T_LONG: return 'j';
      case T_FLOAT: return 'f';
      case T_DOUBLE: return 'd';
      case T_VOID: return 'v';
      default: return 'a';
    }
  }
  static const char* memory_type(BasicType t) {
    switch (t) {
      case T_BOOLEAN: return "unsigned char";
      case T_BYTE: return "jb";
      case T_CHAR: return "jc";
      case T_SHORT: return "js";
      case T_INT: return "ji";
      case T_LONG: return "jl";
      case T_FLOAT: return "jf";
      default: return "jd";
    }
  }

  bool fail(const char* why) {
    if (_failure == nullptr) _failure = why;
    return false;
  }

  // Variables: s3i is the int at depth 3 of the operand stack, v7a the reference in local 7. A reference
  // has a handle too, which every assignment goes to.
  static const int max_stack = 200, max_locals = 200;
  int variable(bool local, int n, char t) {
    const int k = (local ? max_stack : 0) + n;
    _used[k][type_index(t)] = true;
    return k;
  }
  void name(char* to, bool local, int n, char t) {
    variable(local, n, t);
    jio_snprintf(to, 16, "%c%d%c", local ? 'v' : 's', n, t);
  }
  struct Name { char text[16]; };

  Name push(char t) {
    Name r;
    if (_depth >= max_stack) {
      fail("operand stack too deep");
      r.text[0] = 0;
      return r;
    }
    name(r.text, false, _depth, t);
    _origin[_depth] = -1, _not_null[_depth] = false;
    _stack[_depth++] = t;
    return r;
  }
  Name pop(char t) {
    Name r;
    r.text[0] = 0;
    if (_depth == 0 || _stack[_depth - 1] != t) {
      fail("unexpected type on the operand stack");
      return r;
    }
    name(r.text, false, --_depth, t);
    return r;
  }
  Name local(int n, char t) {
    Name r;
    r.text[0] = 0;
    if (n >= max_locals) {
      fail("too many locals");
      return r;
    }
    name(r.text, true, n, t);
    return r;
  }
  unsigned long scope() const { return (unsigned long)p2i(_scope); }
  void out(const char* format, ...) ATTRIBUTE_PRINTF(2, 3) {
    if (!_emitting) return;
    va_list ap;
    va_start(ap, format);
    _s->vprint(format, ap);
    va_end(ap);
  }
  // After an assignment to a reference: the length too, if it is an array. Of another object the same word is read,
  // which every object has, and not used. It is what a null reference has none of, so one comparison tells both that
  // and an index out of bounds.
  void keep(const Name& r, bool is_null = false) {
    if (is_null) out("%sn=0;", r.text);
    else out("%sn=%s?AT(ji,%s,%d):0;", r.text, r.text, r.text, arrayOopDesc::length_offset_in_bytes());
  }
  void copy_reference(const Name& to, const Name& from) {
    out("%s=%s;%sn=%sn;", to.text, from.text, to.text, from.text);
  }
  // Around what may move objects. The references still used go to where the collector finds them, and come back. The
  // others become null, so none is ever left behind.
  void save(int bci) {
    _moves = true;
    if (!_emitting) return;
    bool live[max_locals];
    {
      ResourceMark rm;
      MethodLivenessResult l = _method->liveness_at_bci(bci);
      for (int i = 0; i < max_locals; i++) live[i] = i < _method->max_locals() && (!l.is_valid() || l.at(i));
    }
    _saved.clear();
    for (int k = 0; k < max_stack + max_locals; k++)
      if (_used[k][4] && (k < max_stack ? k < _depth && _stack[k] == 'a' : live[k - max_stack])) _saved.append(k);
    if (_saved.length() == 0) return;
    out("F.n=%d;", _saved.length());
    for (int n = 0; n < _saved.length(); n++) out("F.r[%d]=%s;", n, reference(_saved.at(n)).text);
    out("F.previous=ACTIVE(T)->references;ACTIVE(T)->references=&F;");
  }
  void save() {
    _fast_fails = true;
    save(_bci);
  }
  void reload() {
    if (!_emitting) return;
    if (_saved.length() > 0) out("ACTIVE(T)->references=F.previous;");
    for (int k = 0, n = 0; k < max_stack + max_locals; k++) {
      if (!_used[k][4]) continue;
      if (n < _saved.length() && _saved.at(n) == k) out("%s=F.r[%d];", reference(k).text, n), n++;
      else out("%s=0;", reference(k).text);
    }
  }
  static Name reference(int k) {
    Name r;
    jio_snprintf(r.text, sizeof r.text, "%c%da", k < max_stack ? 's' : 'v', k < max_stack ? k : k - max_stack);
    return r;
  }
  void safepoint(int bci) {
    save(bci);
    out("SAFEPOINT(T,%luUL,%d);", scope(), _bci);
    reload();
  }
  void raise(const char* condition, int what, const char* a = "0", const char* b = "0") {
    _throws = true;
    out("if(__builtin_expect(%s,0)){AT_BCI(T,%luUL,%d);RAISE(T,%d,%s,%s);goto threw;}", condition, scope(), _bci, what, a, b);
  }
  // Of an operand.
  void null_check(const Name& o) {
    const int n = atoi(o.text + 1), from = _origin[n];
    if (_not_null[n]) return;
    _not_null[n] = true;
    if (from >= 0 && from < max_locals) {
      _local_not_null[from] = true;
      if (_fast != nullptr && unchanged(from)) {
        _needs[from] = true;
        return;
      }
    }
    char c[40];
    jio_snprintf(c, sizeof c, "!%s", o.text);
    raise(c, throw_null);
  }
  // Of the array and the index just popped. True if the fast version of a loop has seen to it, and r is what to use.
  bool in_bounds(int* array) {
    if (_fast == nullptr) return false;
    const int a = _origin[_depth], i = _origin[_depth + 1];
    if (a < 0 || i != _fast->var || (a < max_locals && _stored[a])) return false;
    _checked[*array = a] = true;
    return true;
  }
  // By number as in _origin: a local, or max_locals and up for one loaded ahead.
  static Name array_name(int a) {
    Name r;
    jio_snprintf(r.text, sizeof r.text, a < max_locals ? "v%da" : "h%da", a < max_locals ? a : a - max_locals);
    return r;
  }
  // Has a reference loaded ahead of the loop, if it can be, and pushes it.
  bool push_ahead(int object, int index, int offset, const char* base) {
    if (_fast == nullptr || _references_change) return false;
    int n = 0;
    while (n < _ahead.length() && !(_ahead.at(n).object == object && _ahead.at(n).index == index && _ahead.at(n).offset == offset
                                    && strcmp(_ahead.at(n).base, base) == 0)) n++;
    if (n == 8) return false;
    if (n == _ahead.length()) {
      Ahead a;
      a.object = object, a.index = index, a.offset = offset;
      jio_snprintf(a.base, sizeof a.base, "%s", base);
      _ahead.append(a);
    }
    Name r = push('a');
    // Null here is for the ordinary loop to find.
    out("%s=h%da;%sn=h%dan;", r.text, n, r.text, n);
    _origin[_depth - 1] = max_locals + n;
    return true;
  }
  bool unchanged(int l) const { return l >= 0 && l < max_locals && !_stored[l]; }
  void bounds_check(const Name& a, const Name& i) {
    _throws = true;
    out("if(__builtin_expect((ju)%s>=(ju)%sn,0)){AT_BCI(T,%luUL,%d);RAISE(T,%s?%d:%d,%s,%sn);goto threw;}", i.text, a.text,
        scope(), _bci, a.text, throw_index, throw_null, i.text, a.text);
  }
  // Loads a reference from memory.
  void load_reference(const Name& to, const char* object, int offset, const char* index = nullptr) {
    char at[96];
    if (index == nullptr) jio_snprintf(at, sizeof at, "%d", offset);
    else jio_snprintf(at, sizeof at, "%d+%dL*%s", offset, heapOopSize, index);
    if (UseCompressedOops)
      out("{ju n=AT(ju,%s,%s);%s=n?(ja)(%luUL+((jul)n<<%d)):0;}", object, at, to.text,
          (unsigned long)p2i(CompressedOops::base()), CompressedOops::shift());
    else
      out("%s=AT(ja,%s,%s);", to.text, object, at);
    keep(to);
  }

  static unsigned narrow(ciKlass* k) {
    Klass* klass = (Klass*)k->constant_encoding();
    // An interface or an abstract class is never what an object has.
    return UseCompressedClassPointers && !klass->is_abstract() && !klass->is_interface() ? CompressedKlassPointers::encode(klass) : 0;
  }

  bool go_to(int bci) {
    if (bci < 0 || bci >= _method->code_size()) return fail("jump out of the method");
    _targets[bci] = true;
    if (_stacks[bci] == nullptr) {
      char* s = NEW_RESOURCE_ARRAY(char, _depth + 1);
      memcpy(s, _stack, _depth);
      s[_depth] = 0;
      _stacks[bci] = s;
      _work->push(bci);
    } else if ((int)strlen(_stacks[bci]) != _depth || memcmp(_stacks[bci], _stack, _depth) != 0) {
      return fail("operand stacks differ where paths meet");
    }
    return true;
  }
  void jump(int bci) {
    go_to(bci);
    if (_fast != nullptr && bci >= _fast->header && bci <= _fast->back) {
      if (bci <= _bci) _fast_fails = true;
      if (bci == _fast->step) out("goto F%dn;", _fast->header);
      else out("goto F%d_%d;", _fast->header, bci);
      return;
    }
    if (bci <= _bci) {
      _moves = true, _unit->loops = true;
      out("if(__builtin_expect(POLL(T),0)){");
      safepoint(_bci);
      out("}");
    }
    const Loop* l = loop_at(bci);
    out("goto %c%d;", l != nullptr && _bci == l->back ? 'N' : 'B', bci);
  }
  const Loop* loop_at(int header) {
    for (int i = 0; i < _loops.length(); i++)
      if (_loops.at(i).header == header) return _loops.adr_at(i);
    return nullptr;
  }
  void branch(const char* condition, int bci) {
    out("if(%s){", condition);
    jump(bci);
    out("}");
  }

  void binary(char t, const char* format) {
    Name b = pop(t), a = pop(t), r = push(t);
    out(format, r.text, a.text, b.text);
  }
  void convert(char from, char to, const char* format) {
    Name a = pop(from), r = push(to);
    out(format, r.text, a.text);
  }
  void constant(char t, const char* format, ...) ATTRIBUTE_PRINTF(3, 4) {
    Name r = push(t);
    char v[64];
    va_list ap;
    va_start(ap, format);
    os::vsnprintf(v, sizeof v, format, ap);
    va_end(ap);
    out("%s=%s;", r.text, v);
  }
  void constant_float(jfloat f) {
    Name r = push('f');
    out("{union{ju u;jf f;}c;c.u=0x%xu;%s=c.f;}", (unsigned)jint_cast(f), r.text);
  }
  void constant_double(jdouble d) {
    Name r = push('d');
    out("{union{jul u;jd f;}c;c.u=0x%lxUL;%s=c.f;}", (unsigned long)jlong_cast(d), r.text);
  }

  void array_load(BasicType t) {
    Name i = pop('i'), a = pop('a');
    int array;
    const bool fast = in_bounds(&array);
    if (_fast != nullptr && t == T_OBJECT && !fast && unchanged(_origin[_depth]) && unchanged(_origin[_depth + 1])
        && _origin[_depth + 1] != _fast->var
        && push_ahead(_origin[_depth], _origin[_depth + 1], arrayOopDesc::base_offset_in_bytes(T_OBJECT), "")) return;
    if (!fast) bounds_check(a, i);
    Name r = push(kind_of(t));
    if (fast) {
      if (t == T_OBJECT) {
        load_reference(r, array_name(array).text, arrayOopDesc::base_offset_in_bytes(T_OBJECT), "k");
      } else {
        out("%s=((%s*)(%s+%d))[k];", r.text, memory_type(t), array_name(array).text, arrayOopDesc::base_offset_in_bytes(t));
      }
      return;
    }
    if (t == T_OBJECT) {
      load_reference(r, a.text, arrayOopDesc::base_offset_in_bytes(T_OBJECT), i.text);
      return;
    }
    out("%s=AT(%s,%s,%d+%dL*%s);", r.text, memory_type(t), a.text, arrayOopDesc::base_offset_in_bytes(t), type2aelembytes(t), i.text);
  }
  void array_store(BasicType t) {
    Name v = pop(kind_of(t)), i = pop('i'), a = pop('a');
    int array;
    if (t != T_OBJECT && in_bounds(&array)) {
      out("((%s*)(%s+%d))[k]=%s;", memory_type(t), array_name(array).text, arrayOopDesc::base_offset_in_bytes(t), v.text);
      return;
    }
    bounds_check(a, i);
    if (t == T_OBJECT) {
      _throws = _stores = true;
      out("AT_BCI(T,%luUL,%d);STORE_ELEMENT(T,%s,%s,%s);if(PENDING(T))goto threw;", scope(), _bci, a.text, i.text, v.text);
    }
    else out("AT(%s,%s,%d+%dL*%s)=%s;", memory_type(t), a.text, arrayOopDesc::base_offset_in_bytes(t), type2aelembytes(t), i.text, v.text);
  }

  void field(ciBytecodeStream& str, bool is_static, bool is_put) {
    bool will_link;
    ciField* f = str.get_field(will_link);
    if (!will_link || f->is_volatile()) return (void)fail("a volatile or unresolved field");
    if (is_static && !f->holder()->is_initialized()) return (void)fail("a static field of an uninitialized class");
    if (f->is_static() != is_static) return (void)fail("a field that changed kind");
    // A constructor may, as long as nobody else sees the object: x86-64 stores in order.
    if (is_put && f->is_final() && !(_method->is_object_initializer() && !is_static)) return (void)fail("a store to a final field");
    const BasicType t = f->layout_type();
    const char k = kind_of(t);
    if (is_static && !is_put && f->is_static_constant() && k != 'a') {
      ciConstant c = f->constant_value();
      switch (k) {
        case 'i': return constant('i', "(ji)0x%x", (unsigned)c.as_int());
        case 'j': return constant('j', "(jl)0x%lxUL", (unsigned long)c.as_long());
        case 'f': return constant_float(c.as_float());
        default: return constant_double(c.as_double());
      }
    }
    Name v;
    if (is_put) v = pop(k);
    char object[48];
    int from = -1;
    if (is_static) {
      Klass* holder = (Klass*)f->holder()->constant_encoding();
      jio_snprintf(object, sizeof object, "(*(ja*)%luUL)", (unsigned long)p2i(holder->java_mirror_handle().ptr_raw()));
    } else {
      Name o = pop('a');
      from = _origin[_depth];
      if (!is_put && k == 'a' && unchanged(from) && push_ahead(from, -1, f->offset_in_bytes(), "")) return;
      null_check(o);
      jio_snprintf(object, sizeof object, "%s", o.text);
    }
    const int offset = f->offset_in_bytes();
    if (!is_put) {
      if (is_static && k == 'a' && push_ahead(-1, -1, offset, object)) return;
      Name r = push(k);
      if (k == 'a') load_reference(r, object, offset);
      else out("%s=AT(%s,%s,%d);", r.text, memory_type(t), object, offset);
    } else if (k == 'a') {
      _stores = true;
      out("put(T,%s,%d,%s);", object, offset, v.text);
    } else if (t == T_BOOLEAN) {
      out("AT(unsigned char,%s,%d)=%s&1;", object, offset, v.text);
    } else {
      out("AT(%s,%s,%d)=%s;", memory_type(t), object, offset, v.text);
    }
  }

  bool intrinsic(ciMethod* m) {
    address stub = nullptr;
    switch (m->intrinsic_id()) {
      case vmIntrinsics::_dabs: convert('d', 'd', "%s=__builtin_fabs(%s);"); return true;
      case vmIntrinsics::_fabs: convert('f', 'f', "%s=__builtin_fabsf(%s);"); return true;
      case vmIntrinsics::_dsqrt:
      case vmIntrinsics::_dsqrt_strict: convert('d', 'd', "%s=__builtin_sqrt(%s);"); return true;
      case vmIntrinsics::_dsin: stub = StubRoutines::dsin(); break;
      case vmIntrinsics::_dcos: stub = StubRoutines::dcos(); break;
      case vmIntrinsics::_dtan: stub = StubRoutines::dtan(); break;
      case vmIntrinsics::_dexp: stub = StubRoutines::dexp(); break;
      case vmIntrinsics::_dlog: stub = StubRoutines::dlog(); break;
      case vmIntrinsics::_dlog10: stub = StubRoutines::dlog10(); break;
      case vmIntrinsics::_dpow: {
        stub = StubRoutines::dpow();
        if (stub == nullptr) return false;
        Name b = pop('d'), a = pop('d'), r = push('d');
        out("%s=((jd(*)(jd,jd))%luUL)(%s,%s);", r.text, (unsigned long)p2i(stub), a.text, b.text);
        return true;
      }
      default: return false;
    }
    if (stub == nullptr) return false;
    Name a = pop('d'), r = push('d');
    out("%s=((jd(*)(jd))%luUL)(%s);", r.text, (unsigned long)p2i(stub), a.text);
    return true;
  }

  // ---- Calls

  FtlcTranslator* inlined(ciMethod* m, bool in_loop) {
    if (m->is_native() || m->is_abstract() || m->is_synchronized() || m->has_exception_handlers() || !m->can_be_compiled()
        || !m->holder()->is_linked() || (m->is_static() && !m->holder()->is_initialized()) || m->code_size() > 300) {
      _unit->refused = m, _unit->reason = m->has_exception_handlers() ? "it handles exceptions" : m->is_native() ? "it is native" : "of its kind or size";
      return nullptr;
    }
    int depth = 0;
    for (FtlcTranslator* c = this; c != nullptr; c = c->_caller, depth++)
      if (c->_method == m) {
        // Itself again. Only its stack is watched, as what it throws would not tell how deep it was.
        c->_recursive = true, _unit->recurses = true;
        return c;
      }
    _unit->bytecodes += m->code_size();
    if (depth > 8 || _unit->functions >= 100 || _unit->bytecodes > 6000) return nullptr;
    FtlcTranslator* f = new FtlcTranslator(_unit, this, m, _bci, in_loop);
    if (f->translate()) return f;
    if (_unit->refused == nullptr) _unit->refused = m, _unit->reason = f->_failure;
    return nullptr;
  }

  bool in_loop(ciBytecodeStream&) const {
    if (_in_loop) return true;
    for (int i = 0; i + 1 < _backward.length(); i += 2)
      if (_bci >= _backward.at(i) && _bci <= _backward.at(i + 1)) return true;
    return false;
  }

  // The loaded classes a receiver may be of, and the methods that makes it. False if there are too many.
  bool find_targets(ciMethod* m, ciInstanceKlass* declared, Site* site, bool in_loop) {
    GrowableArray<Klass*> klasses;
    const bool interface = declared->is_interface();
    {
      VM_ENTRY_MARK;
      InstanceKlass* holder = InstanceKlass::cast((Klass*)declared->constant_encoding());
      ClassLoaderData* mine = _method->get_Method()->method_holder()->class_loader_data();
      MutexLocker ml(THREAD, Compile_lock);
      for (ClassHierarchyIterator it(interface ? vmClasses::Object_klass() : holder); !it.done(); it.next()) {
        Klass* k = it.klass();
        if (!k->is_instance_klass() || k->is_abstract() || k->is_interface() || !InstanceKlass::cast(k)->is_initialized()) continue;
        if (interface && !k->is_subtype_of(holder)) continue;
        // One that may be unloaded could leave its address to another.
        if (k->class_loader_data() != mine && !k->class_loader_data()->is_builtin_class_loader_data()) continue;
        if (klasses.length() == (interface ? 4 : 64)) return false;
        klasses.append(k);
      }
      if (m->get_Method()->has_vtable_index() && !interface)
        site->vtable_offset = in_bytes(Klass::vtable_start_offset() + vtableEntry::method_offset())
            + m->get_Method()->vtable_index() * (int)sizeof(vtableEntry);
    }
    for (int i = 0; i < klasses.length(); i++) {
      ciKlass* k;
      {
        VM_ENTRY_MARK;
        k = _unit->env->loaded_klass(klasses.at(i));
      }
      ciMethod* t = m->resolve_invoke(_method->holder(), k);
      if (t == nullptr) return false;
      int j = 0;
      while (j < site->targets->length() && site->targets->at(j).method != t->get_Method()) j++;
      if (j == site->targets->length()) {
        if (j == 3) return false;
        Target target;
        memset(&target, 0, sizeof target);
        target.method = t->get_Method();
        target.by_vtable = !interface && site->vtable_offset > 0;
        target.function = inlined(t, in_loop);
        if (target.function == nullptr) return false;
        site->targets->append(target);
      }
      Target* target = site->targets->adr_at(j);
      if (!target->by_vtable) {
        if (target->count == 4) return false;
        target->classes[target->count++] = klasses.at(i);
      }
    }
    return true;
  }

  Site* site(ciBytecodeStream& str, ciMethod* m, Bytecodes::Code bc) {
    for (int i = 0; i < _sites.length(); i++)
      if (_sites.at(i)->bci == _bci) return _sites.at(i);
    Site* s = new Site();
    s->bci = _bci, s->vtable_offset = 0, s->call = nullptr;
    s->targets = new GrowableArray<Target>(2);
    s->exact = bc == Bytecodes::_invokestatic || bc == Bytecodes::_invokespecial || m->can_be_statically_bound();
    const bool looping = in_loop(str);
    bool all = true;
    if (s->exact) {
      Target t;
      memset(&t, 0, sizeof t);
      t.function = inlined(m, looping);
      if (t.function != nullptr) s->targets->append(t);
      else all = false;
    } else {
      ciKlass* declared = str.get_declared_method_holder();
      all = declared->is_instance_klass() && find_targets(m, declared->is_interface() || m->holder()->is_interface() ? m->holder() : declared->as_instance_klass(), s, looping);
    }
    s->through_vm = !s->exact || !all;
    if (!all) s->targets->clear();
    // Through the VM is slow: C1 does better, unless it is seldom.
    if (!all && (looping || _caller != nullptr)) fail("a call that cannot be inlined");
    if (s->through_vm && !s->exact) _resumes[_bci] = true;
    if (s->through_vm && _failure == nullptr) {
      FtlcCall* c = new FtlcCall();
      c->code = _unit->code, c->method = m->get_Method(), c->is_static = m->is_static(), c->is_exact = s->exact;
      s->call = c;
    }
    _sites.append(s);
    return s;
  }

  void invoke(ciBytecodeStream& str, Bytecodes::Code bc) {
    bool will_link;
    ciSignature* signature = nullptr;
    ciMethod* m = str.get_method(will_link, &signature);
    if (!will_link || !m->is_loaded() || !m->holder()->is_linked()) return (void)fail("an unresolved method");
    if (m->is_method_handle_intrinsic() || str.has_appendix()) return (void)fail("a method handle");
    if (bc == Bytecodes::_invokestatic && !m->holder()->is_initialized()) return (void)fail("a method of an uninitialized class");
    if (m->is_static() != (bc == Bytecodes::_invokestatic)) return (void)fail("a method that changed kind");
    if (bc == Bytecodes::_invokespecial && m->intrinsic_id() == vmIntrinsics::_Object_init) return null_check(pop('a'));
    if (m->is_static() && intrinsic(m)) return;
    Site* const s = site(str, m, bc);
    if (_failure != nullptr) return;

    ciSignature* sig = m->signature();
    GrowableArray<Name> args;       // the last first
    GrowableArray<char> types;
    for (int i = sig->count() - 1; i >= 0; i--) {
      const char t = kind_of(sig->type_at(i)->basic_type());
      args.push(pop(t)), types.push(t);
    }
    if (!m->is_static()) {
      Name o = pop('a');
      args.push(o), types.push('a');
      null_check(o);
    }
    const char k = kind_of(sig->return_type()->basic_type());
    const int receiver = m->is_static() ? -1 : _origin[_depth];
    Name result;
    result.text[0] = 0;
    if (k != 'v') result = push(k);

    auto direct = [&](const Target& t) {
      const FtlcTranslator* f = t.function;
      if (f->_stores) _stores = true;
      // Of itself that is not known yet.
      const bool itself = f->_recursive, moves = f->_moves || itself, throws = f->_throws && !itself;
      if (moves) save();
      if (throws) _throws = true;
      if (throws) out("{ji x=0;");
      if (k == 'a') out("{ja r=");
      else if (k != 'v') out("%s=", result.text);
      out("f%d(T%s", f->_number, throws ? ",&x" : "");
      for (int i = args.length() - 1; i >= 0; i--) out(",%s", args.at(i).text);
      out(");");
      if (moves) reload();
      if (k == 'a') out("%s=r;}", result.text);
      if (throws) out("if(__builtin_expect(x,0))goto threw;}");
      if (k == 'a') keep(result);
    };
    if (s->exact && !s->through_vm) return direct(s->targets->at(0));

    // Of an object that is the same all through a loop, its class is looked at once.
    if (_fast != nullptr && s->targets->length() == 1) {
      const int from = receiver;
      if (unchanged(from)) {
        _needs[from] = true;
        _known.append({from, s});
        return direct(s->targets->at(0));
      }
    }
    // By the receiver's class, or by what it has for this method.
    if (!s->exact && s->targets->length() > 0) {
      const char* o = args.at(args.length() - 1).text;
      out("{jul K=KLASS_OF(%s);", o);
      for (int i = 0; i < s->targets->length(); i++) {
        const Target& t = s->targets->at(i);
        out(i > 0 ? "else if(" : "if(");
        stringStream is;
        t.print(&is, s->vtable_offset);
        out("%s", is.as_string());
        out("){");
        direct(t);
        out("}");
      }
      out("else ");
    }
    // An object of a class that was not there. The ordinary version of the loop does it.
    if (_fast != nullptr) {
      if (s->exact || s->targets->length() == 0) _fast_fails = true;
      out("goto B%d;}", _bci);
      return;
    }
    _throws = true;
    out("{");
    save();
    out("jl A[%d];", MAX2(args.length(), 1));
    for (int i = args.length() - 1, n = 0; i >= 0; i--, n++) {
      const char t = types.at(i);
      if (t == 'd') out("{union{jd d;jl l;}c;c.d=%s;A[%d]=c.l;}", args.at(i).text, n);
      else if (t == 'f') out("{union{jf f;ju l;}c;c.f=%s;A[%d]=c.l;}", args.at(i).text, n);
      else out("A[%d]=(jl)%s;", n, args.at(i).text);
    }
    out("jl r=CALL(T,%luUL,%d,%luUL,A);", scope(), _bci, (unsigned long)p2i(s->call));
    reload();
    if (k == 'd') out("{union{jd d;jl l;}c;c.l=r;%s=c.d;}", result.text);
    else if (k == 'f') out("{union{jf f;ju l;}c;c.l=(ju)r;%s=c.f;}", result.text);
    else if (k == 'a') out("%s=(ja)r;", result.text);
    else if (k != 'v') out("%s=(%s)r;", result.text, c_type(k));
    out("if(PENDING(T))goto threw;");
    if (k == 'a') keep(result);
    out("}");
    if (!s->exact && s->targets->length() > 0) out("}");
  }

  void do_switch(ciBytecodeStream& str, Bytecodes::Code bc) {
    Name v = pop('i');
    if (bc == Bytecodes::_tableswitch) {
      Bytecode_tableswitch sw(&str);
      out("switch(%s){", v.text);
      for (int i = 0; i < sw.length(); i++) {
        out("case %d:", (int)(sw.low_key() + i));
        jump(_bci + sw.dest_offset_at(i));
      }
      out("default:");
      jump(_bci + sw.default_offset());
    } else {
      Bytecode_lookupswitch sw(&str);
      out("switch(%s){", v.text);
      for (int i = 0; i < sw.number_of_pairs(); i++) {
        LookupswitchPair pair = sw.pair_at(i);
        if (pair.match() == min_jint) out("case -2147483647-1:");
        else out("case %d:", pair.match());
        jump(_bci + pair.offset());
      }
      out("default:");
      jump(_bci + sw.default_offset());
    }
    out("}");
    _ends = true;
  }

  void compare(const char* op, bool with_zero, int dest) {
    char c[64];
    if (with_zero) {
      Name a = pop('i');
      jio_snprintf(c, sizeof c, "%s%s0", a.text, op);
    } else {
      Name b = pop('i'), a = pop('i');
      jio_snprintf(c, sizeof c, "%s%s%s", a.text, op, b.text);
    }
    branch(c, dest);
  }

  void copy(int from, int to) {
    char t = _stack[from];
    Name a, b;
    name(a.text, false, from, t), name(b.text, false, to, t);
    _origin[to] = _origin[from], _not_null[to] = _not_null[from];
    if (t == 'a') copy_reference(b, a);
    else out("%s=%s;", b.text, a.text);
  }
  // dup, dup_x1, ...: the top n values, of which each takes the slots its type does, inserted below the m under them.
  void dup(int slots, int below) {
    // Longs and doubles are one entry here, but two slots to these bytecodes.
    auto entries = [&](int from, int want) {
      int n = 0;
      for (int left = want; left > 0; n++) {
        const int at = from - n - 1;
        if (at < 0) return -1;
        left -= _stack[at] == 'j' || _stack[at] == 'd' ? 2 : 1;
        if (left < 0) return -1;
      }
      return n;
    };
    const int n = entries(_depth, slots);
    const int m = n < 0 ? -1 : below == 0 ? 0 : entries(_depth - n, below);
    if (m < 0 || _depth + n > max_stack) return (void)fail("an uneven dup");
    for (int i = 0; i < n + m; i++) {
      const int from = _depth - 1 - i;
      _stack[from + n] = _stack[from];
      copy(from, from + n);
    }
    for (int i = 0; i < n; i++) {
      const int to = _depth - n - m + i, from = _depth + i;
      _stack[to] = _stack[from];
      copy(from, to);
    }
    _depth += n;
  }

  GrowableArray<int> _backward;    // jumps back: where to, and where from
  void find_loops();
  void write_fast(const Loop& l, stringStream* to);
  void instruction(ciBytecodeStream& str);
  void leave_with(char t);

 public:
  FtlcTranslator(FtlcUnit* unit, FtlcTranslator* caller, ciMethod* method, int bci, bool in_loop)
    : _unit(unit), _caller(caller), _scope(NEW_C_HEAP_OBJ(FtlcScope, mtCompiler)), _in_loop(in_loop), _failure(nullptr),
      _throws(false), _moves(false), _stores(false), _recursive(false), _method(method), _number(unit->functions++), _fast(nullptr) {
    _scope->method = method->get_Method(), _scope->bci = bci, _scope->caller = caller != nullptr ? caller->_scope : nullptr;
  }
  const char* failure() const { return _failure; }
  bool translate();
  bool run(stringStream* to);
};

void FtlcTranslator::leave_with(char t) {
  if (t != 'v') {
    Name r = pop(t);
    BasicType bt = _method->return_type()->basic_type();
    if (bt == T_BOOLEAN) out("R=%s&1;", r.text);
    else if (bt == T_BYTE || bt == T_CHAR || bt == T_SHORT) out("R=(%s)%s;", memory_type(bt), r.text);
    else out("R=%s;", r.text);
  }
  out("goto out;");
  _ends = true;
}

void FtlcTranslator::instruction(ciBytecodeStream& str) {
  const Bytecodes::Code bc = str.cur_bc();
  _ends = false;
  switch (bc) {
    case Bytecodes::_nop: break;
    case Bytecodes::_aconst_null: { Name r = push('a'); out("%s=0;", r.text); keep(r, true); break; }
    case Bytecodes::_iconst_m1: case Bytecodes::_iconst_0: case Bytecodes::_iconst_1: case Bytecodes::_iconst_2:
    case Bytecodes::_iconst_3: case Bytecodes::_iconst_4: case Bytecodes::_iconst_5:
      constant('i', "%d", bc - Bytecodes::_iconst_0); break;
    case Bytecodes::_lconst_0: case Bytecodes::_lconst_1: constant('j', "%d", bc - Bytecodes::_lconst_0); break;
    case Bytecodes::_fconst_0: case Bytecodes::_fconst_1: case Bytecodes::_fconst_2:
      constant('f', "%d", bc - Bytecodes::_fconst_0); break;
    case Bytecodes::_dconst_0: case Bytecodes::_dconst_1: constant('d', "%d", bc - Bytecodes::_dconst_0); break;
    case Bytecodes::_bipush: constant('i', "%d", str.get_constant_u1()); break;
    case Bytecodes::_sipush: constant('i', "%d", str.get_constant_u2()); break;
    case Bytecodes::_ldc: case Bytecodes::_ldc_w: case Bytecodes::_ldc2_w: {
      ciConstant c = str.get_constant();
      switch (c.basic_type()) {
        case T_INT: constant('i', "(ji)0x%x", (unsigned)c.as_int()); break;
        case T_LONG: constant('j', "(jl)0x%lxUL", (unsigned long)c.as_long()); break;
        case T_FLOAT: constant_float(c.as_float()); break;
        case T_DOUBLE: constant_double(c.as_double()); break;
        default: fail("a constant object");
      }
      break;
    }

#define LOADS(l, t)                                                                                          \
    case Bytecodes::_##l##load: { const int n = str.get_index(); Name a = local(n, t), r = push(t);          \
      _origin[_depth - 1] = n, _not_null[_depth - 1] = t == 'a' && (_local_not_null[n] || (n == 0 && _keeps_this));   \
      if (t == 'a') copy_reference(r, a); else out("%s=%s;", r.text, a.text); break; }                                         \
    case Bytecodes::_##l##load_0: case Bytecodes::_##l##load_1: case Bytecodes::_##l##load_2:                \
    case Bytecodes::_##l##load_3: { const int n = bc - Bytecodes::_##l##load_0; Name a = local(n, t), r = push(t); \
      _origin[_depth - 1] = n, _not_null[_depth - 1] = t == 'a' && (_local_not_null[n] || (n == 0 && _keeps_this));   \
      if (t == 'a') copy_reference(r, a); else out("%s=%s;", r.text, a.text); break; }                                         \
    case Bytecodes::_##l##store: { Name a = pop(t), r = local(str.get_index(), t);                           \
      stored(str.get_index(), t == 'a' && _not_null[_depth]);                                                 \
      if (t == 'a') copy_reference(r, a); else out("%s=%s;", r.text, a.text); break; }                                         \
    case Bytecodes::_##l##store_0: case Bytecodes::_##l##store_1: case Bytecodes::_##l##store_2:             \
    case Bytecodes::_##l##store_3: { Name a = pop(t), r = local(bc - Bytecodes::_##l##store_0, t);           \
      stored(bc - Bytecodes::_##l##store_0, t == 'a' && _not_null[_depth]);                                   \
      if (t == 'a') copy_reference(r, a); else out("%s=%s;", r.text, a.text); break; }
    LOADS(i, 'i') LOADS(l, 'j') LOADS(f, 'f') LOADS(d, 'd') LOADS(a, 'a')
#undef LOADS

    case Bytecodes::_iaload: array_load(T_INT); break;
    case Bytecodes::_laload: array_load(T_LONG); break;
    case Bytecodes::_faload: array_load(T_FLOAT); break;
    case Bytecodes::_daload: array_load(T_DOUBLE); break;
    case Bytecodes::_aaload: array_load(T_OBJECT); break;
    case Bytecodes::_baload: array_load(T_BYTE); break;
    case Bytecodes::_caload: array_load(T_CHAR); break;
    case Bytecodes::_saload: array_load(T_SHORT); break;
    case Bytecodes::_iastore: array_store(T_INT); break;
    case Bytecodes::_lastore: array_store(T_LONG); break;
    case Bytecodes::_fastore: array_store(T_FLOAT); break;
    case Bytecodes::_dastore: array_store(T_DOUBLE); break;
    case Bytecodes::_aastore: array_store(T_OBJECT); break;
    case Bytecodes::_castore: array_store(T_CHAR); break;
    case Bytecodes::_sastore: array_store(T_SHORT); break;
    // An array of booleans keeps only the lowest bit, and only the object tells which it is.
    case Bytecodes::_bastore: {
      Name v = pop('i'), i = pop('i'), a = pop('a');
      int array;
      if (in_bounds(&array)) {

        out("((jb*)(%s+%d))[k]=(jb)(%s&%sm);", array_name(array).text, arrayOopDesc::base_offset_in_bytes(T_BYTE), v.text,
            array_name(array).text);
        _masked[array] = true;
        break;
      }
      bounds_check(a, i);
      out("AT(jb,%s,%d+(long)%s)=IS_BOOLEANS(%s)?%s&1:%s;", a.text, arrayOopDesc::base_offset_in_bytes(T_BYTE), i.text, a.text, v.text, v.text);
      break;
    }

    case Bytecodes::_pop: if (_depth > 0) _depth--; else fail("an empty stack"); break;
    case Bytecodes::_pop2:
      if (_depth > 0 && (_stack[_depth - 1] == 'j' || _stack[_depth - 1] == 'd')) _depth--;
      else if (_depth > 1) _depth -= 2;
      else fail("an empty stack");
      break;
    case Bytecodes::_dup: dup(1, 0); break;
    case Bytecodes::_dup_x1: dup(1, 1); break;
    case Bytecodes::_dup_x2: dup(1, 2); break;
    case Bytecodes::_dup2: dup(2, 0); break;
    case Bytecodes::_dup2_x1: dup(2, 1); break;
    case Bytecodes::_dup2_x2: dup(2, 2); break;
    case Bytecodes::_swap: fail("swap"); break;

    case Bytecodes::_iadd: binary('i', "%s=(ji)((ju)%s+(ju)%s);"); break;
    case Bytecodes::_isub: binary('i', "%s=(ji)((ju)%s-(ju)%s);"); break;
    case Bytecodes::_imul: binary('i', "%s=(ji)((ju)%s*(ju)%s);"); break;
    case Bytecodes::_ladd: binary('j', "%s=(jl)((jul)%s+(jul)%s);"); break;
    case Bytecodes::_lsub: binary('j', "%s=(jl)((jul)%s-(jul)%s);"); break;
    case Bytecodes::_lmul: binary('j', "%s=(jl)((jul)%s*(jul)%s);"); break;
    case Bytecodes::_fadd: binary('f', "%s=%s+%s;"); break;
    case Bytecodes::_fsub: binary('f', "%s=%s-%s;"); break;
    case Bytecodes::_fmul: binary('f', "%s=%s*%s;"); break;
    case Bytecodes::_fdiv: binary('f', "%s=%s/%s;"); break;
    case Bytecodes::_dadd: binary('d', "%s=%s+%s;"); break;
    case Bytecodes::_dsub: binary('d', "%s=%s-%s;"); break;
    case Bytecodes::_dmul: binary('d', "%s=%s*%s;"); break;
    case Bytecodes::_ddiv: binary('d', "%s=%s/%s;"); break;
    case Bytecodes::_drem: binary('d', "%s=DREM(%s,%s);"); break;
    case Bytecodes::_frem: binary('f', "%s=(jf)DREM((jd)%s,(jd)%s);"); break;
    case Bytecodes::_idiv: case Bytecodes::_irem: case Bytecodes::_ldiv: case Bytecodes::_lrem: {
      const char t = bc == Bytecodes::_idiv || bc == Bytecodes::_irem ? 'i' : 'j';
      const bool rem = bc == Bytecodes::_irem || bc == Bytecodes::_lrem;
      Name b = pop(t), a = pop(t), r;
      char c[32];
      jio_snprintf(c, sizeof c, "!%s", b.text);
      raise(c, throw_div);
      r = push(t);
      if (rem) out("%s=%s==-1?0:%s%%%s;", r.text, b.text, a.text, b.text);
      else out("%s=%s==-1?(%s)(0-(%s)%s):%s/%s;", r.text, b.text, c_type(t), t == 'i' ? "ju" : "jul", a.text, a.text, b.text);
      break;
    }
    case Bytecodes::_ineg: convert('i', 'i', "%s=(ji)(0u-(ju)%s);"); break;
    case Bytecodes::_lneg: convert('j', 'j', "%s=(jl)(0ul-(jul)%s);"); break;
    case Bytecodes::_fneg: convert('f', 'f', "%s=-%s;"); break;
    case Bytecodes::_dneg: convert('d', 'd', "%s=-%s;"); break;
    case Bytecodes::_ishl: binary('i', "%s=(ji)((ju)%s<<(%s&31));"); break;
    case Bytecodes::_ishr: binary('i', "%s=%s>>(%s&31);"); break;
    case Bytecodes::_iushr: binary('i', "%s=(ji)((ju)%s>>(%s&31));"); break;
    case Bytecodes::_lshl: { Name b = pop('i'), a = pop('j'), r = push('j'); out("%s=(jl)((jul)%s<<(%s&63));", r.text, a.text, b.text); break; }
    case Bytecodes::_lshr: { Name b = pop('i'), a = pop('j'), r = push('j'); out("%s=%s>>(%s&63);", r.text, a.text, b.text); break; }
    case Bytecodes::_lushr: { Name b = pop('i'), a = pop('j'), r = push('j'); out("%s=(jl)((jul)%s>>(%s&63));", r.text, a.text, b.text); break; }
    case Bytecodes::_iand: binary('i', "%s=%s&%s;"); break;
    case Bytecodes::_ior: binary('i', "%s=%s|%s;"); break;
    case Bytecodes::_ixor: binary('i', "%s=%s^%s;"); break;
    case Bytecodes::_land: binary('j', "%s=%s&%s;"); break;
    case Bytecodes::_lor: binary('j', "%s=%s|%s;"); break;
    case Bytecodes::_lxor: binary('j', "%s=%s^%s;"); break;
    case Bytecodes::_iinc: { Name v = local(str.get_index(), 'i'); out("%s=(ji)((ju)%s+(ju)%d);", v.text, v.text, str.get_iinc_con()); break; }

    case Bytecodes::_i2l: convert('i', 'j', "%s=%s;"); break;
    case Bytecodes::_i2f: convert('i', 'f', "%s=(jf)%s;"); break;
    case Bytecodes::_i2d: convert('i', 'd', "%s=%s;"); break;
    case Bytecodes::_l2i: convert('j', 'i', "%s=(ji)%s;"); break;
    case Bytecodes::_l2f: convert('j', 'f', "%s=(jf)%s;"); break;
    case Bytecodes::_l2d: convert('j', 'd', "%s=(jd)%s;"); break;
    case Bytecodes::_f2i: convert('f', 'i', "%s=d2i(%s);"); break;
    case Bytecodes::_f2l: convert('f', 'j', "%s=d2l(%s);"); break;
    case Bytecodes::_f2d: convert('f', 'd', "%s=%s;"); break;
    case Bytecodes::_d2i: convert('d', 'i', "%s=d2i(%s);"); break;
    case Bytecodes::_d2l: convert('d', 'j', "%s=d2l(%s);"); break;
    case Bytecodes::_d2f: convert('d', 'f', "%s=(jf)%s;"); break;
    case Bytecodes::_i2b: convert('i', 'i', "%s=(jb)%s;"); break;
    case Bytecodes::_i2c: convert('i', 'i', "%s=(jc)%s;"); break;
    case Bytecodes::_i2s: convert('i', 'i', "%s=(js)%s;"); break;

#define COMPARES(name, t, f) \
    case Bytecodes::_##name: { Name b = pop(t), a = pop(t), r = push('i'); out("%s=" f "(%s,%s);", r.text, a.text, b.text); break; }
    COMPARES(lcmp, 'j', "lcmp") COMPARES(fcmpl, 'f', "cmpl") COMPARES(fcmpg, 'f', "cmpg")
    COMPARES(dcmpl, 'd', "cmpl") COMPARES(dcmpg, 'd', "cmpg")
#undef COMPARES

    case Bytecodes::_ifeq: compare("==", true, str.get_dest()); break;
    case Bytecodes::_ifne: compare("!=", true, str.get_dest()); break;
    case Bytecodes::_iflt: compare("<", true, str.get_dest()); break;
    case Bytecodes::_ifge: compare(">=", true, str.get_dest()); break;
    case Bytecodes::_ifgt: compare(">", true, str.get_dest()); break;
    case Bytecodes::_ifle: compare("<=", true, str.get_dest()); break;
    case Bytecodes::_if_icmpeq: compare("==", false, str.get_dest()); break;
    case Bytecodes::_if_icmpne: compare("!=", false, str.get_dest()); break;
    case Bytecodes::_if_icmplt: compare("<", false, str.get_dest()); break;
    case Bytecodes::_if_icmpge: compare(">=", false, str.get_dest()); break;
    case Bytecodes::_if_icmpgt: compare(">", false, str.get_dest()); break;
    case Bytecodes::_if_icmple: compare("<=", false, str.get_dest()); break;
    case Bytecodes::_if_acmpeq: case Bytecodes::_if_acmpne: {
      Name b = pop('a'), a = pop('a');
      char c[48];
      jio_snprintf(c, sizeof c, "%s%s%s", a.text, bc == Bytecodes::_if_acmpeq ? "==" : "!=", b.text);
      branch(c, str.get_dest());
      break;
    }
    case Bytecodes::_ifnull: case Bytecodes::_ifnonnull: {
      Name a = pop('a');
      char c[32];
      jio_snprintf(c, sizeof c, "%s%s", bc == Bytecodes::_ifnull ? "!" : "", a.text);
      branch(c, str.get_dest());
      break;
    }
    case Bytecodes::_goto: jump(str.get_dest()); _ends = true; break;
    case Bytecodes::_goto_w: jump(str.get_far_dest()); _ends = true; break;
    case Bytecodes::_tableswitch: case Bytecodes::_lookupswitch: do_switch(str, bc); break;

    case Bytecodes::_ireturn: leave_with('i'); break;
    case Bytecodes::_lreturn: leave_with('j'); break;
    case Bytecodes::_freturn: leave_with('f'); break;
    case Bytecodes::_dreturn: leave_with('d'); break;
    case Bytecodes::_areturn: leave_with('a'); break;
    case Bytecodes::_return: leave_with('v'); break;

    case Bytecodes::_getstatic: field(str, true, false); break;
    case Bytecodes::_putstatic: field(str, true, true); break;
    case Bytecodes::_getfield: field(str, false, false); break;
    case Bytecodes::_putfield: field(str, false, true); break;

    case Bytecodes::_invokestatic: case Bytecodes::_invokespecial: case Bytecodes::_invokevirtual:
    case Bytecodes::_invokeinterface:
      invoke(str, bc); break;

    case Bytecodes::_arraylength: {
      Name a = pop('a');
      null_check(a);
      Name r = push('i');
      out("%s=AT(ji,%s,%d);", r.text, a.text, arrayOopDesc::length_offset_in_bytes());
      break;
    }
    case Bytecodes::_newarray: {
      Name n = pop('i'), r = push('a');
      save();
      out("AT_BCI(T,%luUL,%d);{ja n=NEW_TYPE_ARRAY(T,%d,%s);", scope(), _bci, str.get_index(), n.text);
      reload();
      _throws = true;
      out("%s=n;}if(PENDING(T))goto threw;", r.text);
      keep(r);
      break;
    }
    case Bytecodes::_anewarray: {
      bool will_link;
      ciKlass* k = str.get_klass(will_link);
      if (!will_link) { fail("an unresolved class"); break; }
      Name n = pop('i'), r = push('a');
      save();
      out("AT_BCI(T,%luUL,%d);{ja n=NEW_OBJECT_ARRAY(T,%luUL,%s);", scope(), _bci, (unsigned long)p2i(k->constant_encoding()), n.text);
      reload();
      _throws = true;
      out("%s=n;}if(PENDING(T))goto threw;", r.text);
      keep(r);
      break;
    }
    case Bytecodes::_new: {
      bool will_link;
      ciKlass* k = str.get_klass(will_link);
      if (!will_link || !k->is_instance_klass() || !k->as_instance_klass()->is_initialized() || k->as_instance_klass()->is_abstract()
          || k->as_instance_klass()->is_interface() || k->as_instance_klass()->has_finalizer()) {
        fail("an object of this class");
        break;
      }
      Name r = push('a');
      const jint layout = k->as_instance_klass()->layout_helper();
      const int size = Klass::layout_helper_needs_slow_path(layout) ? 0 : Klass::layout_helper_size_in_bytes(layout);
      out("{ja n;");
      if (size > 0 && size <= 128) {
        // From the thread's own piece of the heap, as long as that lasts.
        out("n=TLAB_TOP(T);if(__builtin_expect((jul)TLAB_END(T)-(jul)n>=%dUL,1)){TLAB_TOP(T)=n+%d;AT(jul,n,%d)=%luUL;", size, size,
            oopDesc::mark_offset_in_bytes(), (unsigned long)markWord::prototype().value());
        int at = oopDesc::klass_offset_in_bytes();
        if (UseCompressedClassPointers) {
          out("AT(ju,n,%d)=%uu;AT(ju,n,%d)=0;", at, narrow(k), at + 4);
        } else {
          out("AT(jul,n,%d)=%luUL;", at, (unsigned long)p2i(k->constant_encoding()));
        }
        for (at += 8; at < size; at += 8) out("AT(jul,n,%d)=0;", at);
        out("}else");
      }
      out("{");
      save();
      out("AT_BCI(T,%luUL,%d);n=NEW_OBJECT(T,%luUL);", scope(), _bci, (unsigned long)p2i(k->constant_encoding()));
      reload();
      _throws = true;
      out("if(PENDING(T))goto threw;}%s=n;}", r.text);
      _not_null[_depth - 1] = true;
      keep(r);
      break;
    }
    case Bytecodes::_instanceof: {
      bool will_link;
      ciKlass* k = str.get_klass(will_link);
      if (!will_link) { fail("an unresolved class"); break; }
      Name a = pop('a'), r = push('i');
      out("%s=%s?INSTANCE_OF(%s,%luUL):0;", r.text, a.text, a.text, (unsigned long)p2i(k->constant_encoding()));
      break;
    }
    case Bytecodes::_checkcast: {
      bool will_link;
      ciKlass* k = str.get_klass(will_link);
      if (!will_link) { fail("an unresolved class"); break; }
      Name a = pop('a');
      push('a');
      // Most often it is of exactly that class.
      out("if(%s&&!IS_KLASS(%s,%luUL,%uu)){AT_BCI(T,%luUL,%d);CAST(T,%s,%luUL);if(PENDING(T))goto threw;}", a.text, a.text,
          (unsigned long)p2i(k->constant_encoding()), narrow(k), scope(), _bci, a.text, (unsigned long)p2i(k->constant_encoding()));
      _throws = true;
      break;
    }
    default:
      fail(Bytecodes::name(bc));
  }
}

// Finds the loops that are what javac makes of for (; i < limit; i++).
void FtlcTranslator::find_loops() {
  _loops.clear();
  ciBytecodeStream str(_method);
  int last = -1, last_var = -1, last_step = 0;  // the instruction before, if it is an iinc
  while (str.next() != ciBytecodeStream::EOBC()) {
    const int bci = str.cur_bci();
    const Bytecodes::Code bc = str.cur_bc();
    if (bc == Bytecodes::_goto && str.get_dest() < bci && last_var >= 0 && last_step == 1 && !_targets[bci] && _stacks[bci] != nullptr) {
      Loop l;
      l.header = str.get_dest(), l.step = last, l.back = bci, l.var = last_var;
      l.limit = 0, l.limit_local = -1, l.limit_is_length = false;
      auto loads = [](ciBytecodeStream& s, Bytecodes::Code general, Bytecodes::Code first) {
        const Bytecodes::Code c = s.cur_bc();
        return c == general ? s.get_index() : c >= first && c < first + 4 ? c - first : -1;
      };
      ciBytecodeStream h(_method);
      h.reset_to_bci(l.header);
      h.next();
      bool ok = loads(h, Bytecodes::_iload, Bytecodes::_iload_0) == l.var && _stacks[l.header][0] == 0;
      h.next();
      const Bytecodes::Code c = h.cur_bc();
      if (c >= Bytecodes::_iconst_m1 && c <= Bytecodes::_iconst_5) l.limit = c - Bytecodes::_iconst_0;
      else if (c == Bytecodes::_bipush) l.limit = h.get_constant_u1();
      else if (c == Bytecodes::_sipush) l.limit = h.get_constant_u2();
      else if ((c == Bytecodes::_ldc || c == Bytecodes::_ldc_w) && h.get_constant().basic_type() == T_INT) l.limit = h.get_constant().as_int();
      else if ((l.limit_local = loads(h, Bytecodes::_iload, Bytecodes::_iload_0)) >= 0) {}
      else if ((l.limit_local = loads(h, Bytecodes::_aload, Bytecodes::_aload_0)) >= 0) {
        h.next();
        l.limit_is_length = true;
        ok = ok && h.cur_bc() == Bytecodes::_arraylength;
      } else ok = false;
      h.next();
      l.inclusive = h.cur_bc() == Bytecodes::_if_icmpgt;
      ok = ok && (l.inclusive || h.cur_bc() == Bytecodes::_if_icmpge) && h.get_dest() > bci;
      l.body = h.next_bci();
      if (ok && l.body <= l.step && l.limit_local < max_locals && l.var < max_locals) _loops.append(l);
    }
    last = bci;
    last_var = bc == Bytecodes::_iinc ? str.get_index() : -1;
    last_step = bc == Bytecodes::_iinc ? str.get_iinc_con() : 0;
  }
}

void FtlcTranslator::write_fast(const Loop& l, stringStream* to) {
  stringStream body(4 * K);
  stringStream* const s = _s;
  const int bci = _bci, depth = _depth;
  memset(_stored, 0, sizeof _stored);
  memset(_checked, 0, sizeof _checked);
  memset(_masked, 0, sizeof _masked);
  memset(_needs, 0, sizeof _needs);
  _fast_fails = false, _references_change = false;
  _ahead.clear();
  _known.clear();
  forget();
  ciBytecodeStream str(_method);
  for (str.reset_to_bci(l.body); str.next() != ciBytecodeStream::EOBC() && str.cur_bci() < l.step;) {
    const Bytecodes::Code c = str.cur_bc();
    int n = -1;
    if ((c >= Bytecodes::_istore && c <= Bytecodes::_astore) || c == Bytecodes::_iinc) n = str.get_index();
    else if (c >= Bytecodes::_istore_0 && c <= Bytecodes::_astore_3) n = (c - Bytecodes::_istore_0) % 4;
    if (n >= max_locals) return;
    if (n >= 0) _stored[n] = true;
    if (c == Bytecodes::_aastore || c == Bytecodes::_putfield || c == Bytecodes::_putstatic) _references_change = true;
    for (int i = 0; i < _sites.length(); i++)
      if (_sites.at(i)->bci == str.cur_bci())
        for (int j = 0; j < _sites.at(i)->targets->length(); j++)
          if (_sites.at(i)->targets->at(j).function->_stores) _references_change = true;
  }
  if (_stored[l.var] || (l.limit_local >= 0 && _stored[l.limit_local])) return;
  _fast = &l, _s = &body;
  for (str.reset_to_bci(l.body); str.next() != ciBytecodeStream::EOBC() && str.cur_bci() < l.step && _failure == nullptr;) {
    _bci = str.cur_bci();
    if (_stacks[_bci] == nullptr) continue;
    if (_targets[_bci]) {
      body.print("F%d_%d:;", l.header, _bci);
      forget();
    }
    _depth = (int)strlen(_stacks[_bci]);
    memcpy(_stack, _stacks[_bci], _depth);
    instruction(str);
  }
  _fast = nullptr, _s = s, _bci = bci, _depth = depth;
  forget();
  memcpy(_stack, _stacks[bci], depth);
  if (_fast_fails || _failure != nullptr) return;
  if (l.limit_local < 0) to->print("{jl e=%d;", l.limit);
  else if (l.limit_is_length) to->print("{jl e=v%dan;", l.limit_local);
  else to->print("{jl e=v%di;", l.limit_local);
  if (l.inclusive) to->print("e++;");
  to->print("if(v%di>=0&&e-v%di>=8){jl k=v%di;do{jl b=e;", l.var, l.var, l.var);
  // Null, or of another class, is for the ordinary loop to find.
  for (int i = 0; i < max_locals; i++)
    if (_needs[i]) to->print("if(!v%da)break;", i);
  for (int i = 0; i < _known.length(); i++) {
    to->print("{jul K=KLASS_OF(v%da);if(!(", _known.at(i).local);
    _known.at(i).site->targets->at(0).print(to, _known.at(i).site->vtable_offset);
    to->print("))break;}");
  }
  for (int n = 0; n < _ahead.length(); n++) {
    const Ahead& a = _ahead.at(n);
    char object[48], at[48], valid[64];
    if (a.object >= 0) jio_snprintf(object, sizeof object, "v%da", a.object);
    else jio_snprintf(object, sizeof object, "%s", a.base);
    if (a.index >= 0) {
      jio_snprintf(at, sizeof at, "%d+%dL*v%di", a.offset, heapOopSize, a.index);
      jio_snprintf(valid, sizeof valid, "(ju)v%di<(ju)v%dan", a.index, a.object);
    } else {
      jio_snprintf(at, sizeof at, "%d", a.offset);
      jio_snprintf(valid, sizeof valid, "%s", object);
    }
    to->print("ja h%da=0;ji h%dan=0;if(%s){", n, n, valid);
    if (UseCompressedOops)
      to->print("ju n=AT(ju,%s,%s);h%da=n?(ja)(%luUL+((jul)n<<%d)):0;", object, at, n, (unsigned long)p2i(CompressedOops::base()), CompressedOops::shift());
    else
      to->print("h%da=AT(ja,%s,%s);", n, object, at);
    // Without it there is no such block at all.
    to->print("}if(!h%da)break;h%dan=AT(ji,h%da,%d);", n, n, n, arrayOopDesc::length_offset_in_bytes());
  }
  for (int a = 0; a < max_locals + _ahead.length(); a++) {
    const Name array = array_name(a);
    const char* v = array.text;
    if (_checked[a]) to->print("if(%sn<b)b=%sn;", v, v);
    if (_masked[a]) to->print("ji %sm=%s&&IS_BOOLEANS(%s)?1:-1;", v, v, v);
  }
  to->print("if(b<=k)break;if(b-k>4096)b=k+4096;for(;k<b;k++){v%di=(ji)k;\n", l.var);
  to->print_raw(body.as_string());  // print() cuts what is long
  to->print("F%dn:;}if(POLL(T)){v%di=(ji)k;", l.header, l.var);
  _bci = l.back;
  safepoint(l.header);
  _bci = bci;
  to->print("}}while(k<e);v%di=(ji)k;}}\n", l.var);
}

bool FtlcTranslator::translate() {
  const int size = _method->code_size();
  if (size > 4000) return fail("a large method");
  if (_method->max_locals() > max_locals) return fail("too many locals");
  _stacks = NEW_RESOURCE_ARRAY(char*, size);
  _targets = NEW_RESOURCE_ARRAY(bool, size);
  memset(_stacks, 0, size * sizeof(char*));
  memset(_targets, 0, size);
  _resumes = NEW_RESOURCE_ARRAY(bool, size);
  memset(_resumes, 0, size);
  _keeps_this = !_method->is_static();
  forget();
  {
    ciBytecodeStream b(_method);
    while (b.next() != ciBytecodeStream::EOBC()) {
      const Bytecodes::Code c = b.cur_bc();
      if (c == Bytecodes::_astore_0 || (c == Bytecodes::_astore && b.get_index() == 0)) _keeps_this = false;
      if ((c >= Bytecodes::_ifeq && c <= Bytecodes::_goto) || c == Bytecodes::_ifnull || c == Bytecodes::_ifnonnull)
        if (b.get_dest() <= b.cur_bci()) _backward.append(b.get_dest()), _backward.append(b.cur_bci());
    }
  }
  memset(_used, 0, sizeof _used);
  GrowableArray<int> work;
  _work = &work;
  _s = nullptr;
  stringStream body(8 * K);
  // First what is on the stack where, along every path; then the code, in order.
  _emitting = false;
  _depth = 0;
  go_to(0);
  ciBytecodeStream str(_method);
  while (work.is_nonempty() && _failure == nullptr) {
    int bci = work.pop();
    _depth = (int)strlen(_stacks[bci]);
    memcpy(_stack, _stacks[bci], _depth);
    str.reset_to_bci(bci);
    for (;;) {
      if (str.next() == ciBytecodeStream::EOBC()) return fail("the code runs out");
      _bci = str.cur_bci();
      if (_bci != bci && _stacks[_bci] != nullptr) {
        go_to(_bci);
        break;
      }
      if (_bci != bci) {
        char* s = NEW_RESOURCE_ARRAY(char, _depth + 1);
        memcpy(s, _stack, _depth);
        s[_depth] = 0;
        _stacks[_bci] = s;
      }
      instruction(str);
      if (_failure != nullptr) return false;
      if (_ends) break;
    }
  }
  if (_failure != nullptr) return false;
  find_loops();
  _emitting = true;
  _throws = _moves = false;        // now it is known what is not null
  forget();
  _s = &body;
  str.reset_to_bci(0);
  while (str.next() != ciBytecodeStream::EOBC()) {
    _bci = str.cur_bci();
    if (_stacks[_bci] == nullptr) continue;  // never reached
    if (_targets[_bci] || _resumes[_bci]) {
      body.print("B%d:;", _bci);
      forget();
    }
    _depth = (int)strlen(_stacks[_bci]);
    memcpy(_stack, _stacks[_bci], _depth);
    if (const Loop* l = loop_at(_bci)) {
      write_fast(*l, &body);
      if (_failure != nullptr) return false;
      body.print("N%d:;", _bci);
    }
    instruction(str);
    if (_failure != nullptr) return false;
    body.cr();
  }

  // The function around it.
  ciSignature* sig = _method->signature();
  const char ret = kind_of(sig->return_type()->basic_type());
  static const char types[] = "ijfda";
  int references = 0;
  for (int k = 0; k < max_stack + max_locals; k++) references += _used[k][4];
  stringStream& o = _unit->bodies;
  stringStream head;
  head.print("static %s f%d(ja T%s", ret == 'v' ? "void" : c_type(ret), _number, _throws ? ",ji*X" : "");
  int slot = 0;
  stringStream copies;
  auto parameter = [&](char t) {
    head.print(",%s p%d", c_type(t), slot);
    if (_used[max_stack + slot][type_index(t)]) {
      copies.print("v%d%c=p%d;", slot, t, slot);
      if (t == 'a') copies.print("v%dan=p%d?AT(ji,p%d,%d):0;", slot, slot, slot, arrayOopDesc::length_offset_in_bytes());
    }
    slot += t == 'j' || t == 'd' ? 2 : 1;
  };
  if (!_method->is_static()) parameter('a');
  for (int i = 0; i < sig->count(); i++) parameter(kind_of(sig->type_at(i)->basic_type()));
  head.print(")");
  _unit->declarations.print_raw(head.as_string());
  _unit->declarations.print_raw(";\n");
  o.cr();
  o.print_raw(head.as_string());
  o.print("{\n");
  if (ret != 'v') o.print("%s R=0;", c_type(ret));
  for (int k = 0; k < max_stack + max_locals; k++)
    for (int t = 0; t < 5; t++)
      if (_used[k][t]) o.print("%s %c%d%c=0;", c_type(types[t]), k < max_stack ? 's' : 'v', k < max_stack ? k : k - max_stack, types[t]);
  for (int k = 0; k < max_stack + max_locals; k++)
    if (_used[k][4]) o.print("ji %c%dan=0;", k < max_stack ? 's' : 'v', k < max_stack ? k : k - max_stack);
  if (references > 0) o.print("struct{struct references*previous;jl n;ja r[%d];}F;", references);
  o.cr();
  o.print_raw(copies.as_string());
  o.cr();
  if (_recursive)
    o.print("{char m;if(__builtin_expect(&m<LIMIT(T),0)){AT_BCI(T,%luUL,0);RAISE(T,%d,0,0);longjmp(**(jmp_buf**)(T+%d),1);}}\n", scope(),
            throw_stack, in_bytes(JavaThread::ftlc_jump_offset()));
  if (_recursive && _throws) return fail("recursion that may throw");
  o.print_raw(body.as_string());
  o.print("out:%s;", ret == 'v' ? "return" : "return R");
  if (_throws) o.print("threw:*X=1;%s;", ret == 'v' ? "return" : "return R");
  o.print("}\n");
  return _failure == nullptr;
}

bool FtlcTranslator::run(stringStream* to) {
  ciMethod* const root = _method;
  if (!translate()) return false;
  // If it neither loops nor calls itself, going there and back costs more than it does.
  if (!_unit->loops && !_unit->recurses) return fail("no loop");

  stringStream& o = *to;
  o.print_raw(c_prelude);
  auto runtime = [&](const char* name, const char* type, address at) {
    o.print("#define %s ((%s)%luUL)\n", name, type, (unsigned long)p2i(at));
  };
  runtime("RAISE", "void(*)(ja,ji,ji,ji)", CAST_FROM_FN_PTR(address, FtlcRuntime::raise));
  runtime("SAFEPOINT", "void(*)(ja,jul,ji)", CAST_FROM_FN_PTR(address, FtlcRuntime::poll));
  runtime("CALL", "jl(*)(ja,jul,ji,jul,jl*)", CAST_FROM_FN_PTR(address, FtlcRuntime::call));
  runtime("ENTER", "void(*)(ja,struct activation*)", CAST_FROM_FN_PTR(address, FtlcRuntime::enter));
  runtime("LEAVE", "void(*)(ja)", CAST_FROM_FN_PTR(address, FtlcRuntime::leave));
  runtime("LOCAL", "ja(*)(ja,ja)", CAST_FROM_FN_PTR(address, FtlcRuntime::local));
  runtime("NEW_TYPE_ARRAY", "ja(*)(ja,ji,ji)", CAST_FROM_FN_PTR(address, FtlcRuntime::new_type_array));
  runtime("NEW_OBJECT_ARRAY", "ja(*)(ja,jul,ji)", CAST_FROM_FN_PTR(address, FtlcRuntime::new_object_array));
  runtime("NEW_OBJECT", "ja(*)(ja,jul)", CAST_FROM_FN_PTR(address, FtlcRuntime::new_object));
  runtime("STORE_ELEMENT", "void(*)(ja,ja,ji,ja)", CAST_FROM_FN_PTR(address, FtlcRuntime::store_element));
  runtime("STORE_FIELD", "void(*)(ja,ji,ja)", CAST_FROM_FN_PTR(address, FtlcRuntime::store_field));
  runtime("INSTANCE_OF", "ji(*)(ja,jul)", CAST_FROM_FN_PTR(address, FtlcRuntime::instance_of));
  runtime("CAST", "void(*)(ja,ja,jul)", CAST_FROM_FN_PTR(address, FtlcRuntime::cast));
  runtime("DREM", "jd(*)(jd,jd)", CAST_FROM_FN_PTR(address, SharedRuntime::drem));
  o.print("#define PENDING(T) (*(void*volatile*)((T)+%d))\n", in_bytes(Thread::pending_exception_offset()));
  o.print("#define POLL(T) (*(volatile jul*)((T)+%d)&%d)\n", in_bytes(JavaThread::polling_word_offset()), (int)SafepointMechanism::poll_bit());
  o.print("#define LIMIT(T) (*(ja*)((T)+%d))\n", in_bytes(JavaThread::shadow_zone_safe_limit()));
  o.print("struct references{struct references*previous;};struct activation{struct activation*previous;struct references*references;jul scope;jl bci;};\n");
  o.print("#define ACTIVE(T) (*(struct activation**)((T)+%d))\n", in_bytes(JavaThread::ftlc_activations_offset()));
  o.print("#define AT_BCI(T,s,b) (ACTIVE(T)->scope=(s),ACTIVE(T)->bci=(b))\n");
  if (UseCompactObjectHeaders) return fail("compact object headers");
  Klass* booleans = Universe::boolArrayKlass();
  if (UseCompressedClassPointers)
    o.print("#define IS_BOOLEANS(a) (AT(ju,a,%d)==%uu)\n", oopDesc::klass_offset_in_bytes(), CompressedKlassPointers::encode(booleans));
  else
    o.print("#define IS_BOOLEANS(a) (AT(jul,a,%d)==%luUL)\n", oopDesc::klass_offset_in_bytes(), (unsigned long)p2i(booleans));

  if (UseCompressedClassPointers)
    o.print("#define KLASS_OF(a) (%luUL+((jul)AT(ju,a,%d)<<%d))\n", (unsigned long)p2i(CompressedKlassPointers::base()),
            oopDesc::klass_offset_in_bytes(), CompressedKlassPointers::shift());
  else
    o.print("#define KLASS_OF(a) AT(jul,a,%d)\n", oopDesc::klass_offset_in_bytes());
  o.print("#define TLAB_TOP(T) (*(ja*)((T)+%d))\n#define TLAB_END(T) (*(ja*)((T)+%d))\n", in_bytes(Thread::tlab_top_offset()),
          in_bytes(Thread::tlab_end_offset()));
  // A reference into an object, with what the collector wants to know of it.
  if (UseCompressedOops)
    o.print("#define PUT(o,at,v) (AT(ju,o,at)=(v)?(ju)(((jul)(v)-%luUL)>>%d):0u)\n", (unsigned long)p2i(CompressedOops::base()), CompressedOops::shift());
  else
    o.print("#define PUT(o,at,v) (AT(ja,o,at)=(v))\n");
  BarrierSet* const barriers = BarrierSet::barrier_set();
  if (barriers->kind() == BarrierSet::CardTableBarrierSet && !UseCondCardMark) {
    const CardTable* cards = barrier_set_cast<CardTableBarrierSet>(barriers)->card_table();
    o.print("static inline void put(ja T,ja o,ji at,ja v){PUT(o,at,v);*(unsigned char*)(%luUL+((jul)o>>%u))=%d;}\n",
            (unsigned long)p2i(cards->byte_map_base()), CardTable::card_shift(), (int)CardTable::dirty_card_val());
  } else {
    o.print("static inline void put(ja T,ja o,ji at,ja v){STORE_FIELD(o,at,v);}\n");
  }
  if (UseCompressedClassPointers) o.print("#define IS_KLASS(a,k,n) (AT(ju,a,%d)==n)\n", oopDesc::klass_offset_in_bytes());
  else o.print("#define IS_KLASS(a,k,n) (AT(jul,a,%d)==k)\n", oopDesc::klass_offset_in_bytes());

  o.print_raw(_unit->declarations.as_string());
  o.print_raw(_unit->bodies.as_string());

  // What the wrapper calls, as it would a native method.
  ciSignature* sig = root->signature();
  const char ret = kind_of(sig->return_type()->basic_type());
  o.print("%s java_method(ja E,ja*c", ret == 'v' ? "void" : c_type(ret));
  for (int i = 0; i < sig->count(); i++) {
    const char t = kind_of(sig->type_at(i)->basic_type());
    o.print(",%s a%d", t == 'a' ? "ja*" : c_type(t), i);
  }
  o.print("){ja T=E-%d;ji x;struct activation a;ENTER(T,&a);", in_bytes(JavaThread::jni_environment_offset()));
  if (ret != 'v') o.print("%s r=0;", c_type(ret));
  // A stack overflow in a method it calls comes back here.
  const bool jumps = _unit->recurses;
  if (jumps) o.print("jmp_buf J;*(void**)(T+%d)=&J;if(!setjmp(J)){", in_bytes(JavaThread::ftlc_jump_offset()));
  if (ret != 'v') o.print("r=");
  o.print("f0(T%s", _throws ? ",&x" : "");
  if (!root->is_static()) o.print(",*c");
  for (int i = 0; i < sig->count(); i++)
    o.print(kind_of(sig->type_at(i)->basic_type()) == 'a' ? ",a%d?*a%d:0" : ",a%d", i, i);
  o.print(");");
  if (jumps) o.print("}else a.references=0;");
  if (ret == 'a') o.print("r=r&&!PENDING(T)?LOCAL(T,r):0;");
  o.print("LEAVE(T);%s}\n", ret == 'v' ? "" : "return r;");
  return _failure == nullptr;
}

// ---------------------------------------------------------------------------------------------------
// The code ftlc made: a shared library that needs nothing but to be mapped and moved.

static address load(const char* image, size_t size, char** memory, size_t* memory_size) {
  const Elf64_Ehdr* eh = (const Elf64_Ehdr*)image;
  if (size < sizeof *eh || memcmp(eh->e_ident, ELFMAG, SELFMAG) != 0) return nullptr;
  const Elf64_Phdr* ph = (const Elf64_Phdr*)(image + eh->e_phoff);
  size_t end = 0;
  for (int i = 0; i < eh->e_phnum; i++)
    if (ph[i].p_type == PT_LOAD) end = MAX2(end, (size_t)(ph[i].p_vaddr + ph[i].p_memsz));
  end = align_up(end, os::vm_page_size());
  // Near enough to nothing: what it calls, it calls by its full address.
  char* base = os::reserve_memory(end, mtCode, true);
  if (base == nullptr) return nullptr;
  if (!os::commit_memory(base, end, true)) {
    os::release_memory(base, end);
    return nullptr;
  }
  const Elf64_Dyn* dynamic = nullptr;
  for (int i = 0; i < eh->e_phnum; i++) {
    if (ph[i].p_type == PT_LOAD) memcpy(base + ph[i].p_vaddr, image + ph[i].p_offset, ph[i].p_filesz);
    if (ph[i].p_type == PT_DYNAMIC) dynamic = (const Elf64_Dyn*)(base + ph[i].p_vaddr);
  }
  const Elf64_Sym* symbols = nullptr;
  const char* strings = nullptr;
  const Elf64_Rela* moves = nullptr;
  size_t moves_size = 0;
  const unsigned* hash = nullptr;
  for (const Elf64_Dyn* d = dynamic; d != nullptr && d->d_tag != DT_NULL; d++) {
    char* at = base + d->d_un.d_ptr;
    if (d->d_tag == DT_SYMTAB) symbols = (const Elf64_Sym*)at;
    else if (d->d_tag == DT_STRTAB) strings = at;
    else if (d->d_tag == DT_RELA) moves = (const Elf64_Rela*)at;
    else if (d->d_tag == DT_RELASZ) moves_size = d->d_un.d_val;
    else if (d->d_tag == DT_HASH) hash = (const unsigned*)at;
  }
  address entry = nullptr;
  const unsigned relative = 8;  // R_X86_64_RELATIVE
  for (size_t i = 0; moves != nullptr && i < moves_size / sizeof *moves; i++)
    if (ELF64_R_TYPE(moves[i].r_info) == relative) *(char**)(base + moves[i].r_offset) = base + moves[i].r_addend;
  for (unsigned i = 1; symbols != nullptr && strings != nullptr && hash != nullptr && i < hash[1]; i++)
    if (symbols[i].st_shndx != 0 && strcmp(strings + symbols[i].st_name, "java_method") == 0)
      entry = (address)(base + symbols[i].st_value);
  if (entry == nullptr) os::release_memory(base, end);
  else *memory = base, *memory_size = end;
  return entry;
}

void FtlcCompiler::initialize() {
  if (!UseFtlc || FtlcServer::is_running()) return;
  // The code reads references as they are. Collectors that work beside the program want to be told.
  if (BarrierSet::barrier_set()->kind() != BarrierSet::CardTableBarrierSet) {
    UseFtlc = false;
    return;
  }
  if (!FtlcServer::start()) UseFtlc = false;
}

bool FtlcCompiler::compile(ciEnv* env, ciMethod* method) {
  if (!UseFtlc || !FtlcServer::is_running()) return false;
  if (method->is_native() || method->is_synchronized() || method->has_exception_handlers() || method->is_static_initializer()) return false;
  // Whoever debugs expects to find locals in frames.
  if (env->should_retain_local_variables()) return false;
  ResourceMark rm;
  stringStream source(32 * K);
  Method* const m = method->get_Method();
  if (FtlcRuntime::times_given_up(m) >= 2) return false;
  FtlcCode* const code = new FtlcCode();
  code->method = m, code->calls = 0, code->next = nullptr;
  FtlcUnit unit(env, code);
  FtlcTranslator& translator = *new FtlcTranslator(&unit, nullptr, method, 0, false);
  if (!translator.run(&source)) {
    if (PrintFtlc) {
      ttyLocker ttyl;
      tty->print("ftlc  -     ");
      method->print_short_name(tty);
      tty->print("  %s", translator.failure());
      if (unit.refused != nullptr) {
        tty->print(": ");
        unit.refused->print_short_name(tty);
        tty->print(", %s", unit.reason);
      }
      tty->cr();
    }
    return false;
  }
  char* object = nullptr;
  size_t object_size = 0;
  elapsedTimer timer;
  timer.start();
  bool ok;
  {
    // One at a time goes to the compiler's process.
    MutexLocker ml(Ftlc_lock, Mutex::_no_safepoint_check_flag);
    ok = FtlcServer::compile(source.as_string(), source.size(), &object, &object_size);
  }
  timer.stop();
  if (PrintFtlcSource) {
    ttyLocker ttyl;
    tty->print_raw(source.as_string());
  }
  if (!ok) {
    if (PrintFtlc) {
      ttyLocker ttyl;
      tty->print("ftlc  FAIL  ");
      method->print_short_name(tty);
      tty->cr();
      if (object != nullptr) tty->print_raw(object);
    }
    os::free(object);
    return false;
  }
  char* memory = nullptr;
  size_t memory_size = 0;
  address entry = load(object, object_size, &memory, &memory_size);
  os::free(object);
  if (entry == nullptr) return false;
  bool installed;
  {
    VM_ENTRY_MARK;
    methodHandle h(THREAD, method->get_Method());
    installed = AdapterHandlerLibrary::create_ftlc_wrapper(h, entry, env->task()->compile_id());
  }
  if (!installed) {
    os::release_memory(memory, memory_size);
    return false;
  }
  env->task()->mark_success();
  if (PrintFtlc) {
    ttyLocker ttyl;
    tty->print("ftlc %4d ms ", (int)timer.milliseconds());
    method->print_short_name(tty);
    tty->print_cr("  %d bytes", (int)memory_size);
  }
  return true;
}

#else // LINUX && _LP64

void FtlcFrames::oops_do(JavaThread*, OopClosure*) {}
const FtlcActivation* FtlcFrames::activation(const JavaThread*, const frame&) { return nullptr; }
void FtlcCompiler::initialize() {}
bool FtlcCompiler::compile(ciEnv*, ciMethod*) { return false; }

#endif // LINUX && _LP64
