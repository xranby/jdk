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
#include "ftlc/ftlcLibrary.hpp"
#include "gc/shared/barrierSet.hpp"
#include "gc/shared/cardTable.hpp"
#include "gc/shared/cardTableBarrierSet.hpp"
#include "gc/shared/gc_globals.hpp"
#include "interpreter/linkResolver.hpp"
#include "interpreter/oopMapCache.hpp"
#include "logging/log.hpp"
#include "memory/oopFactory.hpp"
#include "memory/resourceArea.hpp"
#include "oops/access.inline.hpp"
#include "oops/compressedOops.hpp"
#include "oops/constantPool.inline.hpp"
#include "oops/instanceKlass.inline.hpp"
#include "oops/klassVtable.hpp"
#include "oops/objArrayOop.inline.hpp"
#include "oops/oop.inline.hpp"
#include "oops/resolvedIndyEntry.hpp"
#include "prims/jvmtiExport.hpp"
#include "runtime/frame.inline.hpp"
#include "runtime/handles.inline.hpp"
#include "runtime/interfaceSupport.inline.hpp"
#include "runtime/javaCalls.hpp"
#include "runtime/javaThread.inline.hpp"
#include "runtime/jniHandles.inline.hpp"
#include "runtime/mutexLocker.hpp"
#include "runtime/safepointMechanism.hpp"
#include "runtime/sharedRuntime.hpp"
#include "runtime/signature.hpp"
#include "runtime/stubRoutines.hpp"
#include "utilities/exceptions.hpp"
#include "utilities/growableArray.hpp"
#include "utilities/ostream.hpp"
#if INCLUDE_G1GC
#include "gc/g1/g1HeapRegion.hpp"
#include "gc/g1/g1ThreadLocalData.hpp"
#endif
#if INCLUDE_SHENANDOAHGC
#include "gc/shenandoah/shenandoahHeap.hpp"
#include "gc/shenandoah/shenandoahThreadLocalData.hpp"
#endif
#if INCLUDE_ZGC
#include "gc/z/zAddress.hpp"
#include "gc/z/zThreadLocalData.hpp"
#endif
#if INCLUDE_FTLC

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
  bool is_static, is_exact, is_slow;
  BasicType result;        // as the call stub wants it
  int slots;
};

// One on a path that ends in a throw, or that had never been made when the code was. It is looked up by its place in the
// constant pool each time.
struct FtlcSeldomCall : public CHeapObj<mtCompiler> {
  Method* caller;
  int index;
  Bytecodes::Code bytecode;
  int count;               // of arguments, with the receiver
  u1 types[256];           // of each a BasicType
  FtlcCode* code;          // to count it for, or null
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
  static void push(JavaThread* T, JavaCallArguments* to, BasicType t, jlong v) {
    switch (t) {
      case T_LONG: to->push_long(v); break;
      case T_DOUBLE: to->push_double(jdouble_cast(v)); break;
      case T_FLOAT: to->push_float(jfloat_cast((jint)v)); break;
      case T_OBJECT: case T_ARRAY: to->push_oop(Handle(T, cast_to_oop((void*)v))); break;
      default: to->push_int((jint)v);
    }
  }
  static jlong returned(const JavaValue& result) {
    switch (result.get_type()) {
      case T_LONG: return result.get_jlong();
      case T_DOUBLE: return jlong_cast(result.get_jdouble());
      case T_FLOAT: return jint_cast(result.get_jfloat());
      case T_OBJECT: case T_ARRAY: return (jlong)cast_from_oop<void*>(result.get_oop());
      case T_VOID: return 0;
      default: return result.get_jint();
    }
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

  static void poll(JavaThread* T, FtlcScope* scope, int bci) {
    HandleMark hm(T);
    at(T, scope, bci);
    ThreadBlockInVM blocked(T);
  }
  // Something the code does the long way, which is for what is seldom.
  static void count(JavaThread* T, FtlcCode* code) {
    if (code != nullptr && Atomic::add(&code->calls, 1) == too_many_calls) give_up(T, code);
  }
  // Calls what is not inlined. The arguments are 8 bytes each, as is the result.
  // The method a call is of, or null if that takes checks and maybe errors.
  static Method* select(FtlcCall* c, oop receiver) {
    Method* m = c->method;
    if (c->is_static || c->is_exact) return m;
    Klass* k = receiver->klass();
    Method* selected = nullptr;
    if (m->method_holder()->is_interface()) {
      bool found = false;
      if (k->is_instance_klass() && m->has_itable_index())
        selected = InstanceKlass::cast(k)->method_at_itable_or_null(m->method_holder(), m->itable_index(), found);
    } else if (m->has_vtable_index()) {
      selected = k->method_at_vtable(m->vtable_index());
    } else {
      selected = m;
    }
    return selected == nullptr || selected->is_abstract() || (m->method_holder()->is_interface() && !selected->is_public()) ? nullptr : selected;
  }
  // a: the arguments as the call stub has them, in slots as on the interpreter's stack.
  static jlong call(JavaThread* THREAD, FtlcScope* scope, int bci, FtlcCall* c, jlong* a) {
    if (scope != nullptr) at(THREAD, scope, bci);
    count(THREAD, c->code);
    const oop receiver = c->is_static ? (oop)nullptr : cast_to_oop((void*)a[0]);
    Method* const m = select(c, receiver);
    // Most often there is nothing to do but to go there: no safepoint, so the references stay as they are, and no lack of stack.
    if (m != nullptr && !SafepointMechanism::local_poll_armed(THREAD) && !c->is_slow && THREAD->stack_overflow_state()->stack_guards_enabled()
        && os::current_stack_pointer() > THREAD->stack_overflow_state()->shadow_zone_safe_limit()) {
      jlong value = 0;
      JavaValue result(c->result);
      {
        JavaCallWrapper link(THREAD, m, receiver, &result);
        StubRoutines::call_stub()((address)&link, (intptr_t*)&value, c->result, m, m->from_interpreted_entry(), (intptr_t*)a, c->slots, THREAD);
      }
      return c->result == T_INT ? (jlong)*(jint*)&value : value;
    }
    return call_slowly(THREAD, c, a);
  }
  static jlong call_slowly(JavaThread* THREAD, FtlcCall* c, jlong* a) {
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
      const BasicType t = ss.type();
      n += type2size[t];
      push(THREAD, &arguments, t, a[n - 1]);
    }
    JavaValue result(m->result_type());
    Method* const selected = select(c, receiver());
    if (selected != nullptr) {
      m = methodHandle(THREAD, selected);
    } else {
      // With all the checks and errors there are.
      Klass* k = receiver->klass();
      CallInfo info;
      LinkInfo link(m->method_holder(), m->name(), m->signature());
      if (m->method_holder()->is_interface()) {
        LinkResolver::resolve_interface_call(info, receiver, k, link, true, CHECK_0);
      } else {
        LinkResolver::resolve_virtual_call(info, receiver, k, link, true, CHECK_0);
      }
      m = methodHandle(THREAD, info.selected_method());
    }
    JavaCalls::call(&result, m, &arguments, CHECK_0);
    return returned(result);
  }
  // The same, for the stub: the method for an object, or null, and what else to do.
  static Method* select_for(JavaThread* THREAD, FtlcCall* c, oopDesc* receiver) {
    count(THREAD, c->code);
    return select(c, receiver);
  }
  static jlong call_slowly_j(JavaThread* THREAD, FtlcCall* c, jlong* a) { return call_slowly(THREAD, c, a); }
  static double call_slowly_d(JavaThread* THREAD, FtlcCall* c, jlong* a) { return jdouble_cast(call_slowly(THREAD, c, a)); }
  static float call_slowly_f(JavaThread* THREAD, FtlcCall* c, jlong* a) { return jfloat_cast((jint)call_slowly(THREAD, c, a)); }
  static address call_stub, resume_stub;
  static void resumes(JavaThread* THREAD, FtlcCode* code) { count(THREAD, code); }
  static jlong call_seldom(JavaThread* THREAD, FtlcScope* scope, int bci, FtlcSeldomCall* c, jlong* a) {
    at(THREAD, scope, bci);
    count(THREAD, c->code);
    HandleMark hm(THREAD);
    constantPoolHandle pool(THREAD, c->caller->constants());
    // First of all into handles: to look the method up may run Java code.
    JavaCallArguments arguments(c->count * 2 + 1);
    Handle receiver;
    if (c->bytecode != Bytecodes::_invokedynamic && c->bytecode != Bytecodes::_invokestatic) receiver = Handle(THREAD, cast_to_oop((void*)a[0]));
    for (int i = 0; i < c->count; i++) push(THREAD, &arguments, (BasicType)c->types[i], a[i]);
    methodHandle m;
    if (c->bytecode == Bytecodes::_invokedynamic) {
      ResolvedIndyEntry* entry = pool->resolved_indy_entry_at(c->index);
      if (!entry->is_resolved()) {
        CallInfo info;
        LinkResolver::resolve_invoke(info, receiver, pool, c->index, c->bytecode, CHECK_0);
        pool->cache()->set_dynamic_call(info, c->index);
      }
      m = methodHandle(THREAD, entry->method());
      if (entry->has_appendix()) arguments.push_oop(Handle(THREAD, pool->resolved_reference_from_indy(c->index)));
    } else {
      CallInfo info;
      LinkResolver::resolve_invoke(info, receiver, pool, c->index, c->bytecode, CHECK_0);
      m = methodHandle(THREAD, info.selected_method());
    }
    JavaValue result(m->result_type());
    JavaCalls::call(&result, m, &arguments, CHECK_0);
    return returned(result);
  }
  static oopDesc* new_seldom(JavaThread* THREAD, Method* method, int index, FtlcCode* code) {
    HandleMark hm(THREAD);
    count(THREAD, code);
    Klass* k = method->constants()->klass_at(index, CHECK_NULL);
    k->check_valid_for_instantiation(true, CHECK_NULL);
    InstanceKlass::cast(k)->initialize(CHECK_NULL);
    return InstanceKlass::cast(k)->allocate_instance(THREAD);
  }
  static oopDesc* constant_seldom(JavaThread* THREAD, Method* method, int index, FtlcCode* code) {
    HandleMark hm(THREAD);
    count(THREAD, code);
    constantPoolHandle pool(THREAD, method->constants());
    return pool->resolve_possibly_cached_constant_at(index, THREAD);
  }
  static void throw_object(JavaThread* THREAD, oopDesc* o) {
    THREAD->set_pending_exception(cast_to_oop(o), __FILE__, __LINE__);
  }
  // Of the method's handlers the one for the exception under way, or -1. As the interpreter does it.
  static int find_handler(JavaThread* THREAD, Method* method, int bci) {
    HandleMark hm(THREAD);
    methodHandle m(THREAD, method);
    Handle exception(THREAD, THREAD->pending_exception());
    THREAD->clear_pending_exception();
    int handler;
    for (;;) {
      handler = Method::fast_exception_handler_bci_for(m, exception->klass(), bci, THREAD);
      if (!HAS_PENDING_EXCEPTION) break;
      exception = Handle(THREAD, PENDING_EXCEPTION);
      CLEAR_PENDING_EXCEPTION;
      if (handler < 0) break;
      bci = handler;
    }
    if (handler >= 0) THREAD->stack_overflow_state()->reguard_stack_if_needed();
    THREAD->set_pending_exception(exception(), __FILE__, __LINE__);
    return handler;
  }
  static oopDesc* take_exception(JavaThread* THREAD) {
    const oop e = THREAD->pending_exception();
    THREAD->clear_pending_exception();
    return e;
  }
  // Where it is was written down by the code.
  static void raise(JavaThread* THREAD, int what, int a, int b) {
    HandleMark hm(THREAD);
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
    HandleMark hm(THREAD);
    return oopFactory::new_typeArray((BasicType)type, length, THREAD);
  }
  static oopDesc* new_object_array(JavaThread* THREAD, Klass* element, int length) {
    HandleMark hm(THREAD);
    return oopFactory::new_objArray(element, length, THREAD);
  }
  static oopDesc* new_object(JavaThread* THREAD, InstanceKlass* klass) {
    HandleMark hm(THREAD);
    return klass->allocate_instance(THREAD);
  }
  static void store_element(JavaThread* THREAD, oopDesc* array, int index, oopDesc* value) {
    HandleMark hm(THREAD);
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
    HandleMark hm(THREAD);
    ResourceMark rm(THREAD);
    THROW_MSG(vmSymbols::java_lang_ClassCastException(), SharedRuntime::generate_class_cast_message(k, klass));
  }
  // For collectors that have a barrier for loads.
  static oopDesc* load_field(void* at) {
    oop o;
    if (UseCompressedOops) o = HeapAccess<>::oop_load((narrowOop*)at);
    else o = HeapAccess<>::oop_load((oop*)at);
    return o;
  }
  static oopDesc* load_root(oop* at) {
    const oop o = NativeAccess<>::oop_load(at);
    return o;
  }
  // A returned object, for the wrapper to resolve.
  static jobject local(JavaThread* T, oopDesc* o) { return JNIHandles::make_local(T, cast_to_oop(o)); }
  static void store_field(oopDesc* object, int offset, oopDesc* value) {
    cast_to_oop(object)->obj_field_put(offset, cast_to_oop(value));
  }
  // System.arraycopy if nothing is wrong with it, else 0. Then the method itself is called, which throws what it should.
  static int copy_array(JavaThread* THREAD, oopDesc* from, int at, oopDesc* to, int to_at, int length) {
    if (from == nullptr || to == nullptr) return 0;
    const oop f = cast_to_oop(from), t = cast_to_oop(to);
    Klass* const k = f->klass();
    if (k != t->klass() || !k->is_array_klass() || at < 0 || to_at < 0 || length < 0) return 0;
    if ((juint)at + (juint)length > (juint)arrayOop(f)->length() || (juint)to_at + (juint)length > (juint)arrayOop(t)->length()) return 0;
    k->copy_array(arrayOop(f), at, arrayOop(t), to_at, length, THREAD);
    return 1;
  }
  // A copy of an array, or null if it is none.
  static oopDesc* clone_array(JavaThread* THREAD, oopDesc* o) {
    HandleMark hm(THREAD);
    if (!cast_to_oop(o)->is_array()) return nullptr;
    arrayHandle from(THREAD, arrayOop(cast_to_oop(o)));
    Klass* const k = from->klass();
    const int length = from->length();
    arrayOop to;
    if (k->is_typeArray_klass()) {
      to = TypeArrayKlass::cast(k)->allocate_common(length, false, CHECK_NULL);
    } else {
      to = ObjArrayKlass::cast(k)->allocate(length, CHECK_NULL);
    }
    k->copy_array(from(), 0, to, 0, length, THREAD);
    return to;
  }
  // Array.newArray(Class, int), or null if something is wrong with that.
  static oopDesc* new_array_of(JavaThread* THREAD, oopDesc* mirror, int length) {
    HandleMark hm(THREAD);
    if (mirror == nullptr || length < 0) return nullptr;
    const oop m = cast_to_oop(mirror);
    if (java_lang_Class::is_primitive(m)) return nullptr;
    Klass* const k = java_lang_Class::as_Klass(m);
    if (k->is_array_klass() && ArrayKlass::cast(k)->dimension() >= 254) return nullptr;
    return oopFactory::new_objArray(k, length, THREAD);
  }
  // For a class that was not resolved when the code was made. The object is not null.
  static int instance_of_seldom(JavaThread* THREAD, oopDesc* object, Method* method, int index, FtlcCode* code, int is_cast) {
    count(THREAD, code);
    HandleMark hm(THREAD);
    Handle o(THREAD, cast_to_oop(object));
    Klass* const k = method->constants()->klass_at(index, CHECK_0);
    if (o->klass()->is_subtype_of(k)) return 1;
    if (is_cast) cast(THREAD, o(), k);
    return 0;
  }
  static int instance_of(oopDesc* object, Klass* klass) { return cast_to_oop(object)->klass()->is_subtype_of(klass); }
};

FtlcCode* FtlcRuntime::_given_up = nullptr;

void FtlcFrames::oops_do(JavaThread* thread, OopClosure* f) {
  for (FtlcActivation* a = thread->ftlc_activations(); a != nullptr; a = a->previous)
    for (FtlcReferences* r = a->references; r != nullptr; r = r->previous)
      for (intptr_t i = 0; i < r->count; i++) f->do_oop((oop*)&r->references[i]);
}

FtlcScope FtlcFrames::left = {nullptr, 0, nullptr};

static const FtlcActivation* innermost_of(const JavaThread* thread, const frame& fr) {
  // The wrapper calls the code, which has one record without a scope, and then one for each function that runs. So of
  // what is further in than the wrapper they are the outermost, up to where another wrapper's begin.
  const FtlcActivation* first = nullptr;
  if (thread != nullptr)
    for (const FtlcActivation *a = thread->ftlc_activations(), *next = a; a != nullptr && (intptr_t*)a < fr.sp(); a = a->previous)
      if (a->scope == nullptr) first = next == a ? nullptr : next, next = a->previous;
  return first;
}

const FtlcActivation* FtlcFrames::caller(const FtlcActivation* a) {
  do a = a->previous; while (a != nullptr && a->scope == &left);
  return a != nullptr && a->scope != nullptr ? a : nullptr;
}

const FtlcActivation* FtlcFrames::activation(const JavaThread* thread, const frame& fr) {
  const FtlcActivation* a = innermost_of(thread, fr);
  return a != nullptr && a->scope == &left ? caller(a) : a;
}

bool FtlcFrames::all_left(const JavaThread* thread, const frame& fr) {
  const FtlcActivation* a = innermost_of(thread, fr);
  return a != nullptr && a->scope == &left && caller(a) == nullptr;
}

// ---------------------------------------------------------------------------------------------------
// Bytecodes to ftlc's instructions: see ftlcJit.h

address FtlcRuntime::call_stub = nullptr;
address FtlcRuntime::resume_stub = nullptr;

class FtlcTranslator;

// What all the functions made for one method share. ftlc sees them together, and inlines among them as it sees fit.
struct FtlcUnit : public StackObj {
  ciEnv* env;
  FtlcCode* code;
  GrowableArray<FtlcJitIns> ins;
  int functions = 0;
  int bytecodes = 0;
  struct Call {
    FtlcTranslator *from, *to;
    bool often;                    // in a loop
  };
  GrowableArray<Call> calls;       // from one function to another
  GrowableArray<FtlcTranslator*> made;   // the functions, the method to compile first; more turn up on the way
  ciMethod* refused = nullptr;     // the last that could not be inlined, and why
  const char* reason = nullptr;
  FtlcUnit(ciEnv* env, FtlcCode* code) : env(env), code(code) {}
};

// In the instructions of one method, for what becomes of them where they are inlined: see FtlcTranslator::inline_here.
enum FtlcMark {
  mark_save = ftlc_op_count,   // objects may move from here on: whoever has references is to save them
  mark_restore,
  mark_save_handled,           // the same, but it ends in a throw: only if the thrower's caller goes on after that
  mark_restore_handled,
  mark_threw                   // goes to where the exception under way is handled
};

// Makes instructions of a method: the one to compile, or one that is inlined in it at one place.
class FtlcTranslator : public ResourceObj {
  FtlcUnit* const _unit;
  FtlcTranslator* const _caller;
  FtlcScope* const _scope;
  const bool _in_loop;     // the call is
  const char* _failure;

  // What it may do, for its caller to be ready for.
  bool _throws, _moves;    // moves objects: a safepoint
  bool _stores;            // references into objects
  bool _through_vm;        // not translated: the function calls the method
  bool is_function() const { return _caller == nullptr; }

  // A call, and what it may turn out to be of.
  // To compare with each takes less than C1 does for any such call, which it looks up.
  static const int most_targets = 6, most_classes = 8;
  static const int most_instructions = 8000;
  struct Target {
    FtlcTranslator* function;
    bool by_vtable;        // or by class
    Klass* classes[most_classes];
    int count;
    Method* method;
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
  bool* _seldom;           // per bci: whatever way it goes on from here, it ends in a throw
  bool* _dispatches;       // per bci: may throw where the method has a handler
  bool* _entered;          // per bci: the fast version being written jumps here

  // For the function being translated
  ciMethod* _method;
  const int _number;
  GrowableArray<FtlcJitIns> _code;
  int _labels, _temporaries, _areas;
  int _references;         // how many variables are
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
    const void* base;              // where the object is, if static
  };
  GrowableArray<Ahead> _ahead;
  bool _references_change;         // the loop stores references

  // The operand pushed last, until it is set. What it has till then may be from long ago: not for the collector to see.
  int _unset;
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

  // Variables: the operand stack, the locals, and what is loaded ahead of a loop, by place and type. A reference has
  // two more: the length, if it is an array, and in a loop the mask of an array of booleans.
  static const int max_stack = 200, max_locals = 200, max_ahead = 8, per_place = 8;
  struct Name {
    int k;
    char t;
    int variable() const { return k * per_place + type_index(t); }
  };
  static Name name(int k, char t) {
    Name r = {k, t};
    return r;
  }
  Name push(char t) {
    if (_depth >= max_stack) {
      fail("operand stack too deep");
      return name(0, t);
    }
    _used[_depth][type_index(t)] = true;
    _origin[_depth] = -1, _not_null[_depth] = false;
    _unset = _depth;
    _stack[_depth++] = t;
    return name(_depth - 1, t);
  }
  Name pop(char t) {
    if (_depth == 0 || _stack[_depth - 1] != t) {
      fail("unexpected type on the operand stack");
      return name(0, t);
    }
    _used[--_depth][type_index(t)] = true;
    return name(_depth, t);
  }
  Name local(int n, char t) {
    if (n >= max_locals) {
      fail("too many locals");
      return name(max_stack, t);
    }
    _used[max_stack + n][type_index(t)] = true;
    return name(max_stack + n, t);
  }

  // ---- Instructions. A value is the number of the one that made it.
  typedef int V;
  static int type_of(char t) {
    return t == 'i' ? ftlc_i32 : t == 'f' ? ftlc_f32 : t == 'd' ? ftlc_f64 : t == 'v' ? ftlc_none : ftlc_i64;
  }
  V ins(int op, int type, int size, int flag, int a, int b = 0, int c = 0, jlong imm = 0) {
    if (!_emitting) return 0;
    FtlcJitIns i;
    i.op = (unsigned char)op, i.type = (unsigned char)type, i.size = (unsigned char)size, i.flag = (unsigned char)flag;
    i.a = a, i.b = b, i.c = c, i.imm = imm;
    _code.append(i);
    return _code.length() - 1;
  }
  V op(int o, V a, V b = 0, V c = 0) { return ins(o, 0, 0, 0, a, b, c); }
  V constant(char t, jlong v) { return ins(ftlc_const, type_of(t), 0, 0, 0, 0, 0, v); }
  V pointer(const void* p) { return constant('j', (jlong)p2i(p)); }
  V plus(V a, jlong n) { return n == 0 ? a : op(ftlc_add, a, constant('j', n)); }
  V get(int variable, char t) { return ins(ftlc_get, type_of(t), 0, 0, variable); }
  void set(int variable, V v) { ins(ftlc_set, 0, 0, 0, variable, v); }
  V get(const Name& n) { return get(n.variable(), n.t); }
  void set(const Name& n, V v) {
    if (n.k == _unset) _unset = -1;
    set(n.variable(), v);
  }
  V length(const Name& n) { return get(n.k * per_place + 5, 'i'); }
  void set_length(const Name& n, V v) { set(n.k * per_place + 5, v); }
  V load(char t, V at, jlong offset) { return ins(ftlc_load, type_of(t), t == 'i' || t == 'f' ? 4 : 8, 1, at, 0, 0, offset); }
  V load_u4(V at, jlong offset) { return op(ftlc_zext, ins(ftlc_load, ftlc_i32, 4, 0, at, 0, 0, offset)); }
  void store(V at, jlong offset, V v, int size) { ins(ftlc_store, 0, size, 0, at, v, 0, offset); }
  V load(BasicType t, V at, jlong offset) {
    return ins(ftlc_load, type_of(kind_of(t)), type2aelembytes(t), t != T_BOOLEAN && t != T_CHAR, at, 0, 0, offset);
  }
  V area(int number, int size) { return ins(ftlc_area, 0, 0, 0, number, 0, 0, size); }
  int new_label() { return _labels++; }
  int new_variable() { return _temporaries++; }
  void label(int l, bool seldom = false) { ins(ftlc_label, 0, 0, seldom, l); }
  void jump_to(int l) { ins(ftlc_jump, 0, 0, 0, l); }
  void branch_if(V c, int l) { ins(ftlc_branch, 0, 0, 0, c, l); }
  V is_null(V a) { return op(ftlc_eq, a, constant('j', 0)); }
  // What is seldom done.
  template <class F> void seldom(V condition, F body) {
    const int yes = new_label(), no = new_label();
    branch_if(condition, yes);
    jump_to(no);
    label(yes, true);
    body();
    jump_to(no);
    label(no);
  }
  // Calls a function of the VM.
  template <class... A> V call(address f, char ret, A... args) {
    const V v[] = {args...};
    const int n = (int)(sizeof v / sizeof *v);
    for (int i = 0; i < n; i++) ins(ftlc_arg, 0, 0, 0, v[i]);
    return ins(ftlc_call, type_of(ret), 0, 0, 0, n, 0, (jlong)p2i(f));
  }
#define FTLC_VM(f) CAST_FROM_FN_PTR(address, FtlcRuntime::f)
  V _thread;
  // The record of the function, whatever is inlined in it.
  V active() { return area(1, sizeof(FtlcActivation)); }
  void at(int bci) {
    const V a = active();
    store(a, offset_of(FtlcActivation, scope), pointer(_scope), 8);
    store(a, offset_of(FtlcActivation, bci), constant('j', bci), 8);
  }
  V pending() { return op(ftlc_ne, load('j', _thread, in_bytes(Thread::pending_exception_offset())), constant('j', 0)); }
  // The labels of the code: at a bytecode; the ordinary version of a loop; in the fast one, and at the end of its turn.
  int size() const { return _method->code_size(); }
  int label_at(int bci) const { return bci; }
  int label_ordinary(int bci) const { return size() + bci; }
  int label_fast(int bci) const { return 2 * size() + bci; }
  int label_next(int header) const { return 3 * size() + header; }
  int label_dispatch(int bci) const { return 4 * size() + bci; }
  int label_threw() const { return 5 * size(); }
  // Where to go with an exception under way.
  int thrown() {
    if (handled(_bci)) {
      _dispatches[_bci] = true;
      return label_dispatch(_bci);
    }
    _throws = true;
    return label_threw();
  }
  bool handled(int bci) const {
    if (!_method->has_exception_handlers()) return false;
    ciExceptionHandlerStream h(_method, bci);
    return !h.is_done() && !h.handler()->is_rethrow();
  }
  template <class F> void each_handler(int bci, F f) const {
    if (!_method->has_exception_handlers()) return;
    for (ciExceptionHandlerStream h(_method, bci); !h.is_done(); h.next())
      if (!h.handler()->is_rethrow()) f(h.handler()->handler_bci());
  }
  void check_pending() { seldom(pending(), [&] { jump_to(thrown()); }); }
  int _parameters;

  // After an assignment to a reference: the length too, if it is an array. Of another object the same word is read,
  // which every object has, and not used. It is what a null reference has none of, so one comparison tells both that
  // and an index out of bounds.
  void keep(const Name& r, bool may_be_array = true) {
    if (!may_be_array) return set_length(r, constant('i', 0));
    const int l = new_variable(), done = new_label();
    const V a = get(r);
    set(l, constant('i', 0));
    branch_if(is_null(a), done);
    set(l, load('i', a, arrayOopDesc::length_offset_in_bytes()));
    label(done);
    set_length(r, get(l, 'i'));
  }
  static bool may_be_array(ciType* t) {
    if (!t->is_klass() || !t->is_loaded()) return true;
    return t->is_array_klass() || t->as_klass()->is_java_lang_Object() || (t->is_instance_klass() && t->as_instance_klass()->is_interface());
  }
  void copy_reference(const Name& to, const Name& from) {
    set(to, get(from));
    set_length(to, length(from));
  }
  // Around what may move objects. The references still used go to where the collector finds them, and come back. The
  // others become null, so none is ever left behind.
  // It ends with a mark, for the callers to do the same.
  void save(int bci) {
    // On the way to a throw it does not come back.
    if (!_seldom[_bci]) _moves = true;
    if (!_emitting) return;
    save_references(bci);
    ins(mark_save, 0, 0, 0, 0);
  }
  void save_references(int bci) {
    bool live[max_locals];
    {
      ResourceMark rm;
      MethodLivenessResult l = _method->liveness_at_bci(bci);
      for (int i = 0; i < max_locals; i++) live[i] = i < _method->max_locals() && (!l.is_valid() || l.at(i));
      // And what a handler wants, if this is where it throws.
      each_handler(_bci, [&](int h) {
        MethodLivenessResult l = _method->liveness_at_bci(h);
        for (int i = 0; i < _method->max_locals(); i++) live[i] |= !l.is_valid() || l.at(i);
      });
    }
    _saved.clear();
    for (int k = 0; k < max_stack + max_locals; k++)
      if (_used[k][4] && (k < max_stack ? k < _depth && k != _unset && _stack[k] == 'a' : live[k - max_stack])) _saved.append(k);
    if (_saved.length() == 0) return;
    const V f = area(0, (int)offset_of(FtlcReferences, references) + _references * wordSize), a = active();
    store(f, offset_of(FtlcReferences, count), constant('j', _saved.length()), 8);
    for (int n = 0; n < _saved.length(); n++) store(f, offset_of(FtlcReferences, references) + n * wordSize, get(name(_saved.at(n), 'a')), 8);
    store(f, offset_of(FtlcReferences, previous), load('j', a, offset_of(FtlcActivation, references)), 8);
    store(a, offset_of(FtlcActivation, references), f, 8);
  }
  void save() {
    _fast_fails = true;
    save(_bci);
  }
  void reload() {
    if (!_emitting) return;
    ins(mark_restore, 0, 0, 0, 0);
    const V f = _saved.length() > 0 ? area(0, (int)offset_of(FtlcReferences, references) + _references * wordSize) : 0;
    if (_saved.length() > 0) store(active(), offset_of(FtlcActivation, references), load('j', f, offset_of(FtlcReferences, previous)), 8);
    for (int k = 0, n = 0; k < max_stack + max_locals; k++) {
      if (!_used[k][4]) continue;
      if (n < _saved.length() && _saved.at(n) == k) set(name(k, 'a'), load('j', f, offset_of(FtlcReferences, references) + n++ * wordSize));
      else set(name(k, 'a'), constant('j', 0));
    }
  }
  void safepoint(int bci) {
    save(bci);
    call(FTLC_VM(poll), 'v', _thread, pointer(_scope), constant('i', _bci));
    reload();
  }
  // Whether the VM wants this thread to stop.
  V poll() {
    const V word = ins(ftlc_load_volatile, ftlc_i64, 8, 0, _thread, 0, 0, in_bytes(JavaThread::polling_word_offset()));
    return op(ftlc_ne, op(ftlc_and, word, constant('j', (jlong)SafepointMechanism::poll_bit())), constant('j', 0));
  }
  // What makes an exception may move objects, which matters only if this or a caller goes on after it.
  void save_if_handled() {
    if (handled(_bci)) save(_bci);
    else ins(mark_save_handled, 0, 0, 0, 0);
  }
  void reload_if_handled() {
    if (handled(_bci)) reload();
    else ins(mark_restore_handled, 0, 0, 0, 0);
  }
  void raise(V condition, V what, V a, V b) {
    seldom(condition, [&] {
      at(_bci);
      save_if_handled();
      call(FTLC_VM(raise), 'v', _thread, what, a, b);
      reload_if_handled();
      jump_to(thrown());
    });
  }
  // Of an operand.
  void null_check(const Name& o) {
    const int n = o.k, from = _origin[n];
    if (_not_null[n]) return;
    _not_null[n] = true;
    if (from >= 0 && from < max_locals) {
      _local_not_null[from] = true;
      if (_fast != nullptr && unchanged(from)) {
        _needs[from] = true;
        return;
      }
    }
    const V none = constant('i', 0);
    raise(is_null(get(o)), constant('i', throw_null), none, none);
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
  static Name array_name(int a) { return name(max_stack + a, 'a'); }
  int mask_of(int a) const { return (max_stack + a) * per_place + 6; }
  // Has a reference loaded ahead of the loop, if it can be, and pushes it.
  bool push_ahead(int object, int index, int offset, const void* base) {
    if (_fast == nullptr || _references_change) return false;
    int n = 0;
    while (n < _ahead.length() && !(_ahead.at(n).object == object && _ahead.at(n).index == index && _ahead.at(n).offset == offset
                                    && _ahead.at(n).base == base)) n++;
    if (n == max_ahead) return false;
    if (n == _ahead.length()) {
      Ahead a;
      a.object = object, a.index = index, a.offset = offset, a.base = base;
      _ahead.append(a);
    }
    Name r = push('a');
    // Null here is for the ordinary loop to find.
    copy_reference(r, array_name(max_locals + n));
    _origin[_depth - 1] = max_locals + n;
    return true;
  }
  bool unchanged(int l) const { return l >= 0 && l < max_locals && !_stored[l]; }
  void bounds_check(const Name& a, const Name& i) {
    const V n = length(a), at = get(i);
    raise(op(ftlc_uge, at, n), op(ftlc_select, is_null(get(a)), constant('i', throw_null), constant('i', throw_index)), at, n);
  }
  // A reference in memory.
  V load_reference(V at, jlong offset) {
    if (FtlcCompiler::frames_are_watched()) return load_watched(at, offset);
    return load_reference_plain(at, offset);
  }
  V load_reference_plain(V at, jlong offset) {
    if (!UseCompressedOops) return load('a', at, offset);
    const V n = load_u4(at, offset);
    const V whole = CompressedOops::shift() == 0 ? n : op(ftlc_shl, n, constant('j', CompressedOops::shift()));
    if (CompressedOops::base() == nullptr) return whole;
    return op(ftlc_select, is_null(n), constant('j', 0), op(ftlc_add, whole, pointer(CompressedOops::base())));
  }
  // With a look at whether the collector has something to do with it, which is seldom.
  V load_watched(V at, jlong offset, bool in_heap = true) {
    const int o = new_variable(), by_the_way = new_label(), done = new_label();
#if INCLUDE_ZGC
    if (UseZGC) {
      // It has colors in its lowest bits. How many changes, but only at safepoints.
      const V colored = load('j', at, offset);
      const V bad = op(ftlc_and, colored, load('j', _thread, in_bytes(ZThreadLocalData::load_bad_mask_offset())));
      branch_if(op(ftlc_ne, bad, constant('j', 0)), by_the_way);
      set(o, op(ftlc_shr, colored, load('j', pointer(&ZPointerLoadShift), 0)));
    }
#endif
#if INCLUDE_SHENANDOAHGC
    if (UseShenandoahGC) {
      const V state = ins(ftlc_load, ftlc_i32, 1, 0, _thread, 0, 0, in_bytes(ShenandoahThreadLocalData::gc_state_offset()));
      const V matters = in_heap ? op(ftlc_and, state, constant('i', ShenandoahHeap::HAS_FORWARDED)) : state;
      branch_if(op(ftlc_ne, matters, constant('i', 0)), by_the_way);
      set(o, in_heap ? load_reference_plain(at, offset) : load('a', at, offset));
    }
#endif
    jump_to(done);
    label(by_the_way, true);
    set(o, in_heap ? call(FTLC_VM(load_field), 'a', plus(at, offset)) : call(FTLC_VM(load_root), 'a', plus(at, offset)));
    label(done);
    return get(o, 'a');
  }
  // One that the VM keeps outside the heap.
  V load_root(V at) {
    return FtlcCompiler::frames_are_watched() ? load_watched(at, 0, false) : load('a', at, 0);
  }
  // With what the collector wants to know of it.
  void store_reference(V object, int offset, V v) {
    _stores = true;
    const BarrierSet::Name kind = BarrierSet::barrier_set()->kind();
#if INCLUDE_G1GC
    if (kind == BarrierSet::G1BarrierSet) {
      // Nothing, while it is not marking, of what stays in its region.
      const int by_the_way = new_label(), done = new_label();
      const V active = ins(ftlc_load, ftlc_i32, 1, 0, _thread, 0, 0, in_bytes(G1ThreadLocalData::satb_mark_queue_active_offset()));
      branch_if(op(ftlc_ne, active, constant('i', 0)), by_the_way);
      const V apart = op(ftlc_shr, op(ftlc_xor, object, v), constant('j', G1HeapRegion::LogOfHRGrainBytes));
      branch_if(op(ftlc_and, op(ftlc_ne, v, constant('j', 0)), op(ftlc_ne, apart, constant('j', 0))), by_the_way);
      store_plain(object, offset, v);
      jump_to(done);
      label(by_the_way);
      call(FTLC_VM(store_field), 'v', object, constant('i', offset), v);
      label(done);
      return;
    }
#endif
#if INCLUDE_SHENANDOAHGC
    if (kind == BarrierSet::ShenandoahBarrierSet && strcmp(ShenandoahGCMode, "generational") != 0) {
      const int by_the_way = new_label(), done = new_label();
      const V state = ins(ftlc_load, ftlc_i32, 1, 0, _thread, 0, 0, in_bytes(ShenandoahThreadLocalData::gc_state_offset()));
      branch_if(op(ftlc_ne, state, constant('i', 0)), by_the_way);
      store_plain(object, offset, v);
      jump_to(done);
      label(by_the_way, true);
      call(FTLC_VM(store_field), 'v', object, constant('i', offset), v);
      label(done);
      return;
    }
#endif
    if (kind != BarrierSet::CardTableBarrierSet || UseCondCardMark) {
      call(FTLC_VM(store_field), 'v', object, constant('i', offset), v);
      return;
    }
    store_plain(object, offset, v);
    const CardTable* cards = barrier_set_cast<CardTableBarrierSet>(BarrierSet::barrier_set())->card_table();
    store(op(ftlc_shr, object, constant('j', CardTable::card_shift())), (jlong)p2i(cards->byte_map_base()),
          constant('i', CardTable::dirty_card_val()), 1);
  }
  void store_plain(V object, int offset, V v) {
    if (UseCompressedOops) {
      V n = CompressedOops::base() == nullptr ? v
          : op(ftlc_select, is_null(v), constant('j', 0), op(ftlc_sub, v, pointer(CompressedOops::base())));
      if (CompressedOops::shift() != 0) n = op(ftlc_shr, n, constant('j', CompressedOops::shift()));
      store(object, offset, op(ftlc_trunc, n), 4);
    } else {
      store(object, offset, v, 8);
    }
  }
  V klass_of(V o) {
    if (!UseCompressedClassPointers) return load('j', o, oopDesc::klass_offset_in_bytes());
    const V n = load_u4(o, oopDesc::klass_offset_in_bytes());
    return plus(CompressedKlassPointers::shift() == 0 ? n : op(ftlc_shl, n, constant('j', CompressedKlassPointers::shift())),
                (jlong)p2i(CompressedKlassPointers::base()));
  }
  // An i32, not 0 if the object is of exactly this class.
  // Whether what is not null is of the class. It has the classes above it in a table, but for interfaces and the like, for
  // which there is only the last that was asked for: if it is not that, slowly tells.
  template <class F> V is_a(V o, Klass* k, F slowly) {
    const int at = (int)k->super_check_offset();
    const V there = op(ftlc_eq, load('j', klass_of(o), at), pointer(k));
    if (at != in_bytes(Klass::secondary_super_cache_offset())) return there;
    const int yes = new_variable(), done = new_label();
    set(yes, there);
    branch_if(there, done);
    label(new_label(), true);
    set(yes, slowly());
    label(done);
    return get(yes, 'i');
  }
  // A new array in r, from the thread's own piece of the heap if it is small, or by slowly.
  template <class F> void new_array(const Name& r, V n, Klass* klass, BasicType t, F slowly) {
    const int a = new_variable(), at = new_variable(), slow = new_label(), done = new_label(), more = new_label(), cleared = new_label();
    const int most = 256, header = arrayOopDesc::base_offset_in_bytes(t), length = arrayOopDesc::length_offset_in_bytes();
    if (klass != nullptr && !UseCompactObjectHeaders) {
      branch_if(op(ftlc_ult, constant('i', most), n), slow);
      const V top = load('j', _thread, in_bytes(Thread::tlab_top_offset())), end = load('j', _thread, in_bytes(Thread::tlab_end_offset()));
      const V bytes = op(ftlc_shl, op(ftlc_sext, n), constant('j', exact_log2(type2aelembytes(t))));
      const V size = op(ftlc_and, plus(bytes, header + MinObjAlignmentInBytesMask), constant('j', ~(jlong)MinObjAlignmentInBytesMask));
      branch_if(op(ftlc_ult, op(ftlc_sub, end, top), size), slow);
      const V next = op(ftlc_add, top, size);
      store(_thread, in_bytes(Thread::tlab_top_offset()), next, 8);
      store(top, oopDesc::mark_offset_in_bytes(), constant('j', (jlong)markWord::prototype().value()), 8);
      if (UseCompressedClassPointers) store(top, oopDesc::klass_offset_in_bytes(), constant('i', (jint)CompressedKlassPointers::encode(klass)), 4);
      else store(top, oopDesc::klass_offset_in_bytes(), pointer(klass), 8);
      store(top, length, n, 4);
      // From behind the length, which may not be at a multiple of 8.
      int from = length + 4;
      for (; from % 8 != 0; from += 4) store(top, from, constant('i', 0), 4);
      set(at, plus(top, from));
      label(more);
      branch_if(op(ftlc_uge, get(at, 'j'), next), cleared);
      store(get(at, 'j'), 0, constant('j', 0), 8);
      set(at, plus(get(at, 'j'), 8));
      jump_to(more);
      label(cleared);
      set(a, top);
      jump_to(done);
      label(slow, true);
    }
    save();
    this->at(_bci);
    set(a, slowly());
    reload();
    check_pending();
    label(done);
    set(r, get(a, 'a'));
  }
  V is_exactly(V o, Klass* k) {
    if (!UseCompressedClassPointers) return op(ftlc_eq, klass_of(o), pointer(k));
    // An interface or an abstract class is never what an object has.
    const jint n = k->is_abstract() || k->is_interface() ? 0 : (jint)CompressedKlassPointers::encode(k);
    return op(ftlc_eq, load('i', o, oopDesc::klass_offset_in_bytes()), constant('i', n));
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
      if (_seldom[bci]) return jump_to(label_at(bci));
      if (bci <= _bci) _fast_fails = true;
      _entered[bci] = true;
      jump_to(bci == _fast->step ? label_next(_fast->header) : label_fast(bci));
      return;
    }
    if (bci <= _bci) {
      _moves = true;
      seldom(poll(), [&] { safepoint(_bci); });
    }
    const Loop* l = loop_at(bci);
    jump_to(l != nullptr && _bci == l->back ? label_ordinary(bci) : label_at(bci));
  }
  const Loop* loop_at(int header) {
    for (int i = 0; i < _loops.length(); i++)
      if (_loops.at(i).header == header) return _loops.adr_at(i);
    return nullptr;
  }
  void branch(V condition, int bci) {
    const int yes = new_label(), no = new_label();
    branch_if(condition, yes);
    jump_to(no);
    label(yes);
    jump(bci);
    label(no);
  }

  void push_value(char t, V v) { set(push(t), v); }
  void binary(char t, int o) {
    const V b = get(pop(t)), a = get(pop(t));
    push_value(t, op(o, a, b));
  }
  // The number of bits is an int, and only the lowest count.
  void shift(char t, int o) {
    const V b = op(ftlc_and, get(pop('i')), constant('i', t == 'i' ? 31 : 63)), a = get(pop(t));
    push_value(t, op(o, a, b));
  }
  void unary(char from, char to, int o) {
    const V a = get(pop(from));
    push_value(to, ins(o, type_of(to), 0, 0, a));
  }
  void push_constant(char t, jlong v) { push_value(t, constant(t, v)); }
  // What does not fit becomes the nearest there is, and what is no number 0.
  void to_integer(char from, char to) {
    V a = get(pop(from));
    if (from == 'f') a = ins(ftlc_ftof, ftlc_f64, 0, 0, a);
    const V most = constant('d', jlong_cast(to == 'i' ? 2147483647.0 : 9223372036854775807.0));
    const V least = constant('d', jlong_cast(to == 'i' ? -2147483648.0 : -9223372036854775808.0));
    const V n = op(ftlc_select, op(ftlc_eq, a, a), ins(ftlc_ftoi, type_of(to), 0, 0, a), constant(to, 0));
    const V n1 = op(ftlc_select, op(ftlc_le, a, least), constant(to, to == 'i' ? (jlong)min_jint : min_jlong), n);
    push_value(to, op(ftlc_select, op(ftlc_ge, a, most), constant(to, to == 'i' ? (jlong)max_jint : max_jlong), n1));
  }
  // Of what is no number: unordered.
  void three_way(char t, int unordered) {
    const V b = get(pop(t)), a = get(pop(t));
    _compared.a = a, _compared.b = b, _compared.unordered = unordered, _compared.next = _bci + 1;
    if (t == 'j') return push_value('i', op(ftlc_sub, op(ftlc_gt, a, b), op(ftlc_lt, a, b)));
    const V equal = op(ftlc_select, op(ftlc_eq, a, b), constant('i', 0), constant('i', unordered));
    push_value('i', op(ftlc_select, op(unordered < 0 ? ftlc_gt : ftlc_lt, a, b), constant('i', -unordered), equal));
  }
  void divide(char t, bool rest) {
    const V b = get(pop(t)), a = get(pop(t));
    const V none = constant('i', 0);
    raise(op(ftlc_eq, b, constant(t, 0)), constant('i', throw_div), none, none);
    // The least number by -1 traps.
    const int r = new_variable(), special = new_label(), done = new_label();
    branch_if(op(ftlc_eq, b, constant(t, -1)), special);
    set(r, op(rest ? ftlc_rem : ftlc_div, a, b));
    jump_to(done);
    label(special, true);
    set(r, rest ? constant(t, 0) : op(ftlc_sub, constant(t, 0), a));
    label(done);
    push_value(t, get(r, t));
  }

  // The address of an element, but for the offset of the first.
  V element(V array, V index, BasicType t) {
    const int n = t == T_OBJECT ? heapOopSize : type2aelembytes(t);
    return op(ftlc_add, array, n == 1 ? index : op(ftlc_mul, index, constant('j', n)));
  }
  V counter() { return get(_counter, 'j'); }
  void array_load(BasicType t) {
    const Name i = pop('i'), a = pop('a');
    int array;
    const bool fast = in_bounds(&array);
    if (_fast != nullptr && t == T_OBJECT && !fast && unchanged(_origin[_depth]) && unchanged(_origin[_depth + 1])
        && _origin[_depth + 1] != _fast->var
        && push_ahead(_origin[_depth], _origin[_depth + 1], arrayOopDesc::base_offset_in_bytes(T_OBJECT), nullptr)) return;
    V at;
    if (fast) {
      at = element(get(array_name(array)), counter(), t);
    } else {
      bounds_check(a, i);
      at = element(get(a), op(ftlc_sext, get(i)), t);
    }
    const int offset = arrayOopDesc::base_offset_in_bytes(t);
    const V v = t == T_OBJECT ? load_reference(at, offset) : load(t, at, offset);
    const Name r = push(kind_of(t));
    set(r, v);
    if (t == T_OBJECT) keep(r);
  }
  void array_store(BasicType t) {
    const Name v = pop(kind_of(t)), i = pop('i'), a = pop('a');
    int array;
    const int offset = arrayOopDesc::base_offset_in_bytes(t);
    // An array of booleans keeps only the lowest bit, and only the object tells which it is.
    if (t != T_OBJECT && in_bounds(&array)) {
      V value = get(v);
      if (t == T_BYTE) value = op(ftlc_and, value, get(mask_of(array), 'i')), _masked[array] = true;
      store(element(get(array_name(array)), counter(), t), offset, value, type2aelembytes(t));
      return;
    }
    bounds_check(a, i);
    if (t == T_OBJECT) {
      _stores = true;
      at(_bci);
      save_if_handled();
      call(FTLC_VM(store_element), 'v', _thread, get(a), get(i), get(v));
      reload_if_handled();
      check_pending();
      return;
    }
    V value = get(v);
    if (t == T_BYTE)
      value = op(ftlc_and, value, op(ftlc_select, is_exactly(get(a), Universe::boolArrayKlass()), constant('i', 1), constant('i', -1)));
    store(element(get(a), op(ftlc_sext, get(i)), t), offset, value, type2aelembytes(t));
  }

  // Leaves the rest of the method to the interpreter, which has what it needs for everything. Of what it was inlined in the
  // code goes on with what that returns.
  void resume() {
    not_yet();
    _ends = true;
    if (_fast != nullptr) return;
    _throws = _stores = true;
    save();
    if (!_emitting) return;
    // The interpreter's own view of which locals there are.
    InterpreterOopMap map;
    {
      VM_ENTRY_MARK;
      methodHandle m(THREAD, _method->get_Method());
      OopMapCache::compute_one_oop_map(m, _bci, &map);
    }
    MethodLivenessResult live = _method->liveness_at_bci(_bci);
    FtlcResume* to = NEW_C_HEAP_OBJ(FtlcResume, mtCompiler);
    to->method = _method->get_Method(), to->bci = _bci, to->locals = _method->max_locals(), to->operands = 0;
    for (int i = 0; i < _depth; i++) to->operands += _stack[i] == 'j' || _stack[i] == 'd' ? 2 : 1;
    const int before = sizeof(JavaCallWrapper);
    const V values = area(1 + 256, before + (to->locals + to->operands + 1) * wordSize), none = constant('j', 0);
    for (int i = 0; i < to->locals; i++) {
      char t = 0;
      if (map.is_oop(i)) t = 'a';
      else if (!map.is_dead(i) && (!live.is_valid() || live.at(i)))
        for (const char* o = "ijfd"; *o != 0; o++)
          if (_used[max_stack + i][type_index(*o)]) {
            if (t != 0) return (void)fail("a local that may have different types");
            t = *o;
          }
      if (t == 0 || (t == 'a' && !_used[max_stack + i][type_index('a')])) store(values, before + i * wordSize, none, 8);
      else put_slot(values, before, i, name(max_stack + i, t));
      if (t == 'j' || t == 'd') i++;
    }
    for (int i = 0, slot = to->locals; i < _depth; i++) slot += put_slot(values, before, slot, name(i, _stack[i]));
    store(values, in_bytes(JavaCallWrapper::receiver_offset()), none, 8);
    if (!_seldom[_bci]) call(FTLC_VM(resumes), 'v', _thread, pointer(_unit->code));
    // Now the interpreter has its frame, and what called it is here.
    const V a = active();
    store(a, offset_of(FtlcActivation, scope), pointer(is_function() ? &FtlcFrames::left : _scope->caller), 8);
    store(a, offset_of(FtlcActivation, bci), constant('j', _scope->bci), 8);
    const char k = kind_of(_method->return_type()->basic_type());
    const V v = call(FtlcRuntime::resume_stub, k, _thread, pointer(to), values);
    reload();
    // Its handlers had their chance.
    seldom(pending(), [&] { jump_to(label_threw()); });
    ins(ftlc_ret, 0, 0, 0, k == 'v' ? -1 : v);
  }
  // One value into a slot, or the second of two. How many it takes.
  int put_slot(V values, int before, int slot, const Name& n) {
    const bool two = n.t == 'j' || n.t == 'd';
    if (two) store(values, before + slot * wordSize, constant('j', 0), 8);
    const V v = get(n);
    store(values, before + (slot + two) * wordSize, n.t == 'i' ? op(ftlc_sext, v) : v, n.t == 'f' ? 4 : 8);
    return two ? 2 : 1;
  }
  // Whether an invokedynamic has not been executed yet.
  bool never_done(ciBytecodeStream& str) {
    VM_ENTRY_MARK;
    return !_method->get_Method()->constants()->resolved_indy_entry_at(str.get_index_u4())->is_resolved();
  }
  // What there are no instructions for. never: it has not been done yet, so it is seldom, or will soon be known.
  void cannot(const char* why, bool never = false) {
    if (FtlcRuntime::resume_stub != nullptr && (never || _seldom[_bci]) && !_method->is_synchronized() && UseInterpreter
        && !JvmtiExport::can_post_interpreter_events()) return resume();
    fail(why);
  }

  void field(ciBytecodeStream& str, bool is_static, bool is_put) {
    bool will_link;
    ciField* f = str.get_field(will_link);
    if (!will_link) return cannot("an unresolved field", true);
    if (f->is_volatile()) return cannot("a volatile field");
    if (is_static && !f->holder()->is_initialized()) return cannot("a static field of an uninitialized class", true);
    if (f->is_static() != is_static) return cannot("a field that changed kind", true);
    // A constructor may, as long as nobody else sees the object: x86-64 stores in order.
    if (is_put && f->is_final() && !(_method->is_object_initializer() && !is_static)) return cannot("a store to a final field");
    // What a reference object refers to, a collector may want to know of.
    if ((f->layout_type() == T_OBJECT && strcmp(f->holder()->name()->as_utf8(), "java/lang/ref/Reference") == 0)) return cannot("a field of a reference object");
    const BasicType t = f->layout_type();
    const char k = kind_of(t);
    if (is_static && !is_put && f->is_static_constant() && k != 'a') {
      return push_constant(f->constant_value());
    }
    V v = 0;
    if (is_put) v = get(pop(k));
    V object;
    int from = -1;
    const int offset = f->offset_in_bytes();
    if (is_static) {
      const void* mirror = ((Klass*)f->holder()->constant_encoding())->java_mirror_handle().ptr_raw();
      if (!is_put && k == 'a' && push_ahead(-1, -1, offset, mirror)) return;
      object = load_root(pointer(mirror));
    } else {
      const Name o = pop('a');
      from = _origin[_depth];
      if (!is_put && k == 'a' && unchanged(from) && push_ahead(from, -1, offset, nullptr)) return;
      null_check(o);
      object = get(o);
    }
    if (is_put) {
      if (k == 'a') store_reference(object, offset, v);
      else store(object, offset, t == T_BOOLEAN ? op(ftlc_and, v, constant('i', 1)) : v, type2aelembytes(t));
    } else if (k == 'a') {
      v = load_reference(object, offset);
      const Name r = push('a');
      set(r, v);
      keep(r, may_be_array(f->type()));
    } else {
      push_value(k, load(t, object, offset));
    }
  }
  FtlcCode* counted() const { return _seldom[_bci] ? nullptr : _unit->code; }
  // Something not resolved: it has not happened yet, or it would be. The ordinary version of a loop does it.
  void not_yet() {
    _resumes[_bci] = true;
    if (_fast != nullptr) jump_to(label_at(_bci));
  }
  // Of an object that is not null.
  V is_of_unresolved(ciBytecodeStream& str, const Name& a, bool is_cast) {
    not_yet();
    save(_bci);
    at(_bci);
    const V is = call(FTLC_VM(instance_of_seldom), 'i', _thread, get(a), pointer(_method->get_Method()), constant('i', str.get_klass_index()),
                      pointer(counted()), constant('i', is_cast));
    reload();
    check_pending();
    return is;
  }
  // The address of a reference that stays as long as the method's class does.
  const void* keep_object(ciObject* o) {
    if (!_emitting) return nullptr;
    VM_ENTRY_MARK;
    Handle h(THREAD, JNIHandles::resolve_non_null(o->constant_encoding()));
    return _method->get_Method()->method_holder()->class_loader_data()->add_handle(h).ptr_raw();
  }
  // A string or a class.
  void push_object(ciBytecodeStream& str) {
    ciConstant c = str.get_constant();
    if (c.basic_type() != T_OBJECT) return push_constant(c);
    V v;
    Name r;
    if (c.as_object()->is_loaded() && !c.as_object()->is_null_object()) {
      v = load_root(pointer(keep_object(c.as_object())));
      r = push('a');
      set(r, v);
    } else {
      not_yet();
      r = push('a');
      save(_bci);
      at(_bci);
      v = call(FTLC_VM(constant_seldom), 'a', _thread, pointer(_method->get_Method()), constant('i', str.get_constant_pool_index()), pointer(counted()));
      reload();
      set(r, v);
      check_pending();
    }
    _not_null[_depth - 1] = true;
    keep(r);
  }
  void push_constant(ciConstant c) {
    switch (c.basic_type()) {
      case T_BOOLEAN: case T_BYTE: case T_CHAR: case T_SHORT: case T_INT: push_constant('i', c.as_int()); break;
      case T_LONG: push_constant('j', c.as_long()); break;
      case T_FLOAT: push_constant('f', jint_cast(c.as_float())); break;
      case T_DOUBLE: push_constant('d', jlong_cast(c.as_double())); break;
      default: fail("a constant object");
    }
  }

  bool intrinsic(ciMethod* m) {
    address stub = nullptr;
    switch (m->intrinsic_id()) {
      case vmIntrinsics::_dabs: unary('d', 'd', ftlc_abs); return true;
      case vmIntrinsics::_fabs: unary('f', 'f', ftlc_abs); return true;
      case vmIntrinsics::_dsqrt:
      case vmIntrinsics::_dsqrt_strict: unary('d', 'd', ftlc_sqrt); return true;
      case vmIntrinsics::_dsin: stub = StubRoutines::dsin(); break;
      case vmIntrinsics::_dcos: stub = StubRoutines::dcos(); break;
      case vmIntrinsics::_dtan: stub = StubRoutines::dtan(); break;
      case vmIntrinsics::_dexp: stub = StubRoutines::dexp(); break;
      case vmIntrinsics::_dlog: stub = StubRoutines::dlog(); break;
      case vmIntrinsics::_dlog10: stub = StubRoutines::dlog10(); break;
      case vmIntrinsics::_dpow: {
        stub = StubRoutines::dpow();
        if (stub == nullptr) return false;
        const V b = get(pop('d')), a = get(pop('d'));
        push_value('d', call(stub, 'd', a, b));
        return true;
      }
      default: return false;
    }
    if (stub == nullptr) return false;
    const V a = get(pop('d'));
    push_value('d', call(stub, 'd', a));
    return true;
  }

  // Of Unsafe: at an address, or in an object. What is not an instruction or two is left out, as is what is volatile.
  bool unsafe(ciMethod* m) {
    BasicType t;
    bool put = false;
    switch (m->intrinsic_id()) {
#define FTLC_UNSAFE(name, type) \
      case vmIntrinsics::_get##name: t = type; break; \
      case vmIntrinsics::_put##name: t = type, put = true; break;
      FTLC_UNSAFE(Boolean, T_BOOLEAN) FTLC_UNSAFE(Byte, T_BYTE) FTLC_UNSAFE(Short, T_SHORT) FTLC_UNSAFE(Char, T_CHAR)
      FTLC_UNSAFE(Int, T_INT) FTLC_UNSAFE(Long, T_LONG) FTLC_UNSAFE(Float, T_FLOAT) FTLC_UNSAFE(Double, T_DOUBLE)
      // Which x86-64 does as any other.
      FTLC_UNSAFE(ShortUnaligned, T_SHORT) FTLC_UNSAFE(CharUnaligned, T_CHAR) FTLC_UNSAFE(IntUnaligned, T_INT) FTLC_UNSAFE(LongUnaligned, T_LONG)
#undef FTLC_UNSAFE
      default: return false;
    }
    const V v = put ? get(pop(kind_of(t))) : 0, offset = get(pop('j')), object = get(pop('a'));
    null_check(pop('a'));
    const V at = op(ftlc_add, object, offset);
    if (put) store(at, 0, t == T_BOOLEAN ? op(ftlc_and, v, constant('i', 1)) : v, type2aelembytes(t));
    else if (t == T_BOOLEAN) push_value('i', op(ftlc_ne, load(t, at, 0), constant('i', 0)));
    else push_value(kind_of(t), load(t, at, 0));
    return true;
  }
  // Methods that are native, and seen to here.
  bool native_intrinsic(ciBytecodeStream& str, ciMethod* m, Bytecodes::Code bc) {
    if (m->intrinsic_id() == vmIntrinsics::_currentThread) {
      const V thread = load_root(load('j', _thread, in_bytes(JavaThread::vthread_offset())));
      const Name r = push('a');
      set(r, thread);
      _not_null[_depth - 1] = true;
      keep(r, false);
      return true;
    }
    const bool clone = m->intrinsic_id() == vmIntrinsics::_clone;
    if (clone || m->intrinsic_id() == vmIntrinsics::_newArray) {
      const int depth = _depth, made = new_variable(), done = new_label();
      const V length = clone ? 0 : get(pop('i'));
      const Name o = pop('a');
      if (clone) null_check(o);
      const Name r = push('a');
      _unset = -1;                  // the operand
      save();
      at(_bci);
      const V a = clone ? call(FTLC_VM(clone_array), 'a', _thread, get(o)) : call(FTLC_VM(new_array_of), 'a', _thread, get(o), length);
      set(made, a);
      // The operands stay for the method itself, which sees to what is not as it should be.
      reload();
      check_pending();
      seldom(is_null(get(made, 'a')), [&] {
        _depth = depth;
        invoke_seldom(str, bc, m, m->signature());
        set(made, get(name(_depth - 1, 'a')));
      });
      _depth = depth - (clone ? 0 : 1);
      set(r, get(made, 'a'));
      keep(r);
      return true;
    }
    if (m->intrinsic_id() != vmIntrinsics::_arraycopy) return unsafe(m);
    // What is not as it should be is for the method itself.
    const int depth = _depth;
    const V length = get(pop('i')), to_at = get(pop('i')), to = get(pop('a')), at = get(pop('i')), from = get(pop('a'));
    const int done = new_label();
    _stores = true;
    branch_if(call(FTLC_VM(copy_array), 'i', _thread, from, at, to, to_at, length), done);
    label(new_label(), true);
    _depth = depth;
    not_yet();
    if (_fast == nullptr) invoke_seldom(str, bc, m, m->signature());
    _depth = depth - 5;
    label(done);
    return true;
  }

  // ---- Calls

  // The function for a method, which is translated later.
  FtlcTranslator* function_of(ciMethod* m, bool often) {
    FtlcTranslator* const f = function_of(m);
    FtlcTranslator* from = this;
    while (from->_caller != nullptr) from = from->_caller;
    FtlcUnit::Call c;
    c.from = from, c.to = f, c.often = often;
    _unit->calls.append(c);
    return f;
  }
  // Whether one that has to go through the VM, which takes long, is called in a loop or by what is, or by what calls itself.
  bool slow_and_often() const {
    GrowableArray<FtlcTranslator*> often;
    for (int i = 0; i < _unit->calls.length(); i++) {
      const FtlcUnit::Call& c = _unit->calls.at(i);
      if (c.often || c.from == c.to) often.append_if_missing(c.to);
    }
    for (int i = 0; i < often.length(); i++) {
      if (often.at(i)->_through_vm) return true;
      for (int j = 0; j < _unit->calls.length(); j++)
        if (_unit->calls.at(j).from == often.at(i)) often.append_if_missing(_unit->calls.at(j).to);
    }
    return false;
  }
  FtlcTranslator* function_of(ciMethod* m) {
    for (int i = 0; i < _unit->made.length(); i++)
      if (_unit->made.at(i)->_method == m) return _unit->made.at(i);
    FtlcTranslator* f = new FtlcTranslator(_unit, nullptr, m, 0, false);
    _unit->made.append(f);
    return f;
  }
  // What to do for a call of it: put its instructions here, if they are few, or call a function of its own. Null if there
  // is no way but through the VM.
  FtlcTranslator* inlined(ciMethod* m, bool in_loop) {
    if (m->is_native() || m->is_abstract() || m->is_synchronized() || !m->can_be_compiled()
        || !m->holder()->is_linked() || (m->is_static() && !m->holder()->is_initialized())) {
      _unit->refused = m, _unit->reason = m->is_synchronized() ? "it is synchronized" : m->is_native() ? "it is native" : "of its kind";
      return nullptr;
    }
    const int few = 300, most_bytecodes = 6000, most_functions = 100, deepest = 8;
    int depth = 0;
    bool again = false;
    for (FtlcTranslator* c = this; c != nullptr; c = c->_caller, depth++) again |= c->_method == m;
    if (again || m->code_size() > few || depth > deepest || _unit->functions >= most_functions
        || _unit->bytecodes + m->code_size() > most_bytecodes) return function_of(m, in_loop);
    _unit->bytecodes += m->code_size();
    FtlcTranslator* f = new FtlcTranslator(_unit, this, m, _bci, in_loop);
    if (f->translate()) return f->_code.length() <= most_instructions / 2 ? f : function_of(m, in_loop);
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
        if (klasses.length() == (interface ? most_classes : 64)) return false;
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
        if (j == most_targets) return false;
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
        if (target->count == most_classes) return false;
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
    // To leave the code and come back takes some 10 ns more than C1's calls: it does better, unless this is seldom.
    if (!all && (looping || !is_function() || (_unit->made.at(0) == this && _backward.is_empty()))) fail("a call that cannot be inlined");
    if (s->through_vm && !s->exact) _resumes[_bci] = true;
    if (s->through_vm && _failure == nullptr) {
      FtlcCall* c = vm_call(m, s->exact);
      // Counted if it had better been inlined: another class turned up.
      if (!all) c->code = nullptr;
      s->call = c;
    }
    _sites.append(s);
    return s;
  }

  // Arguments, each in 8 bytes, the last first in args. In slots a long or a double has two, and is in the second.
  V in_memory(const GrowableArray<V>& args, const GrowableArray<char>& types, bool slots = false, int before = 0) {
    const V a = slots ? area(2 + 128 + args.length(), MAX2(args.length() * 2, 1) * wordSize + before)
                      : area(2 + args.length(), MAX2(args.length(), 1) * wordSize);
    for (int i = args.length() - 1, n = 0; i >= 0; i--, n++) {
      const char t = types.at(i);
      if (slots && (t == 'j' || t == 'd')) n++;
      store(a, before + n * wordSize, t == 'i' ? op(ftlc_sext, args.at(i)) : args.at(i), t == 'f' ? 4 : 8);
    }
    return a;
  }
  // Calls the method itself, if it can. args: the last first. What it returns, or -1 if that is set already.
  V call_method(FtlcCall* c, V scope, int bci, const GrowableArray<V>& args, const GrowableArray<char>& types, char k, const Name& result) {
    if (c->is_slow || FtlcRuntime::call_stub == nullptr) {
      const V a = in_memory(args, types, true);
      set_returned(result, k, call(FTLC_VM(call), 'j', _thread, scope, constant('i', bci), pointer(c), a), a);
      return -1;
    }
    const V wrapper = in_memory(args, types, true, sizeof(JavaCallWrapper));
    const V receiver = c->is_static ? constant('j', 0) : args.at(args.length() - 1);
    store(wrapper, in_bytes(JavaCallWrapper::receiver_offset()), receiver, 8);
    Method* const m = c->method;
    V method;
    if (c->is_static || c->is_exact) method = pointer(m);
    else if (c->code != nullptr || m->method_holder()->is_interface() || !m->has_vtable_index()) method = call(FTLC_VM(select_for), 'j', _thread, pointer(c), receiver);
    else method = load('j', klass_of(receiver), in_bytes(Klass::vtable_start_offset() + vtableEntry::method_offset()) + m->vtable_index() * (int)sizeof(vtableEntry));
    const address slowly = k == 'd' ? (address)FTLC_VM(call_slowly_d) : k == 'f' ? (address)FTLC_VM(call_slowly_f) : (address)FTLC_VM(call_slowly_j);
    return call(FtlcRuntime::call_stub, k == 'v' ? 'v' : k, _thread, method, wrapper, constant('i', c->slots), pointer(c), pointer(slowly));
  }
  void set_returned(const Name& result, char k, V r, V memory) {
    if (k == 'i') {
      set(result, op(ftlc_trunc, r));
    } else if (k == 'f' || k == 'd') {
      // The same bits.
      store(memory, 0, r, 8);
      set(result, load(k, memory, 0));
    } else if (k != 'v') {
      set(result, r);
    }
  }
  void invoke_seldom(ciBytecodeStream& str, Bytecodes::Code bc, ciMethod* m, ciSignature* sig) {
    const bool dynamic = bc == Bytecodes::_invokedynamic;
    if (!dynamic) {
      const char* holder = m->holder()->name()->as_utf8();
      if (m->is_method_handle_intrinsic() || str.has_appendix() || strcmp(holder, "java/lang/invoke/MethodHandle") == 0
          || strcmp(holder, "java/lang/invoke/VarHandle") == 0) return cannot("a method handle");
    }
    not_yet();
    GrowableArray<V> args;
    GrowableArray<char> types;
    for (int i = sig->count() - 1; i >= 0; i--) {
      const char t = kind_of(sig->type_at(i)->basic_type());
      args.push(get(pop(t))), types.push(t);
    }
    if (!dynamic && bc != Bytecodes::_invokestatic) {
      const Name o = pop('a');
      null_check(o);
      args.push(get(o)), types.push('a');
    }
    const char k = kind_of(sig->return_type()->basic_type());
    Name result = name(0, 'i');
    if (k != 'v') result = push(k);
    FtlcSeldomCall* c = nullptr;
    if (_emitting) {
      c = new FtlcSeldomCall();
      c->caller = _method->get_Method(), c->index = dynamic ? str.get_index_u4() : str.get_index_u2();
      c->bytecode = bc, c->count = args.length();
      c->code = _seldom[_bci] ? nullptr : _unit->code;
      int n = 0;
      if (!dynamic && bc != Bytecodes::_invokestatic) c->types[n++] = T_OBJECT;
      for (int i = 0; i < sig->count(); i++) c->types[n++] = (u1)sig->type_at(i)->basic_type();
    }
    save(_bci);
    const V a = in_memory(args, types);
    const V r = call(FTLC_VM(call_seldom), 'j', _thread, pointer(_scope), constant('i', _bci), pointer(c), a);
    reload();
    set_returned(result, k, r, a);
    check_pending();
    if (k == 'a') keep(result, may_be_array(sig->return_type()));
  }

  void invoke(ciBytecodeStream& str, Bytecodes::Code bc) {
    bool will_link;
    ciSignature* signature = nullptr;
    ciMethod* m = str.get_method(will_link, &signature);
    // Not often, or once at most: then it costs nothing much to do it the long way.
    const bool resolved = will_link && m->is_loaded() && m->holder()->is_linked()
        && (bc != Bytecodes::_invokestatic || m->holder()->is_initialized());
    if ((_seldom[_bci] || (!resolved && bc != Bytecodes::_invokedynamic) || (bc == Bytecodes::_invokedynamic && _caller == nullptr && !in_loop(str)))
        && !(will_link && bc == Bytecodes::_invokespecial && m->intrinsic_id() == vmIntrinsics::_Object_init))
      return invoke_seldom(str, bc, m, signature);
    if (bc == Bytecodes::_invokedynamic) return cannot("invokedynamic", never_done(str));
    if (!will_link || !m->is_loaded() || !m->holder()->is_linked()) return cannot("an unresolved method", true);
    if (m->is_method_handle_intrinsic() || str.has_appendix()) return cannot("a method handle");
    if (bc == Bytecodes::_invokestatic && !m->holder()->is_initialized()) return cannot("a method of an uninitialized class", true);
    if (m->is_static() != (bc == Bytecodes::_invokestatic)) return cannot("a method that changed kind", true);
    if (bc == Bytecodes::_invokespecial && m->intrinsic_id() == vmIntrinsics::_Object_init) return null_check(pop('a'));
    if (m->is_static() && intrinsic(m)) return;
    if (native_intrinsic(str, m, bc)) return;
    if (m->intrinsic_id() == vmIntrinsics::_getClass) {
      const Name o = pop('a');
      null_check(o);
      const V mirror = load_root(load('j', klass_of(get(o)), in_bytes(Klass::java_mirror_offset())));
      const Name c = push('a');
      set(c, mirror);
      _not_null[_depth - 1] = true;
      return keep(c, false);
    }
    Site* const s = site(str, m, bc);
    if (_failure != nullptr) return;

    ciSignature* sig = m->signature();
    GrowableArray<V> args;          // the last first
    GrowableArray<char> types;
    for (int i = sig->count() - 1; i >= 0; i--) {
      const char t = kind_of(sig->type_at(i)->basic_type());
      args.push(get(pop(t))), types.push(t);
    }
    if (!m->is_static()) {
      const Name o = pop('a');
      null_check(o);
      args.push(get(o)), types.push('a');
    }
    const char k = kind_of(sig->return_type()->basic_type());
    const int receiver = m->is_static() ? -1 : _origin[_depth];
    Name result = name(0, 'i');
    if (k != 'v') result = push(k);
    const bool array = k != 'a' || may_be_array(sig->return_type());

    auto direct = [&](const Target& t) {
      FtlcTranslator* f = t.function;
      if (k != 'v') _unset = result.k;
      if (!f->is_function()) {
        if (f->_stores) _stores = true;
        if (f->_moves) _fast_fails = _moves = true;
        if (f->_throws) thrown();
        const V v = inline_here(f, args, k);
        if (k != 'v') set(result, v);
        if (k == 'a') keep(result, array);
        return;
      }
      // It may do anything.
      _stores = true;
      at(_bci);
      save();
      ins(ftlc_arg, 0, 0, 0, _thread);
      for (int i = args.length() - 1; i >= 0; i--) ins(ftlc_arg, 0, 0, 0, args.at(i));
      const V r = ins(ftlc_call_own, type_of(k), 0, 0, f->_number, args.length() + 1);
      reload();
      if (k != 'v') set(result, r);
      check_pending();
      if (k == 'a') keep(result, array);
    };
    if (s->exact && !s->through_vm) return direct(s->targets->at(0));

    // Of an object that is the same all through a loop, its class is looked at once.
    if (_fast != nullptr && s->targets->length() == 1 && unchanged(receiver)) {
      _needs[receiver] = true;
      _known.append({receiver, s});
      return direct(s->targets->at(0));
    }
    // By the receiver's class, or by what it has for this method.
    const int done = new_label();
    if (!s->exact && s->targets->length() > 0) {
      const V klass = klass_of(args.at(args.length() - 1));
      for (int i = 0; i < s->targets->length(); i++) {
        const int yes = new_label(), no = new_label();
        test_class(s->targets->at(i), klass, s->vtable_offset, yes);
        jump_to(no);
        label(yes);
        direct(s->targets->at(i));
        jump_to(done);
        label(no, i == s->targets->length() - 1);
      }
    }
    // An object of a class that was not there. The ordinary version of the loop does it.
    if (_fast != nullptr) {
      if (s->exact || s->targets->length() == 0) _fast_fails = true;
      jump_to(label_at(_bci));
      label(done);
      return;
    }
    if (k != 'v') _unset = result.k;
    save();
    at(_bci);
    const V r = call_method(s->call, pointer(_scope), _bci, args, types, k, result);
    reload();
    if (k != 'v' && r >= 0) set(result, r);
    check_pending();
    if (k == 'a') keep(result, array);
    label(done);
  }
  // The instructions of a method, in place of a call. args: the last first.
  V inline_here(FtlcTranslator* f, const GrowableArray<V>& args, char k) {
    if (!_emitting) return 0;
    const int n = f->_code.length();
    int* const values = NEW_RESOURCE_ARRAY(int, n);
    int* const variables = NEW_RESOURCE_ARRAY(int, f->_temporaries);
    int* const areas = NEW_RESOURCE_ARRAY(int, f->_areas);
    for (int i = 0; i < f->_temporaries; i++) variables[i] = -1;
    for (int i = 0; i < f->_areas; i++) areas[i] = -1;
    const int labels = _labels, end = labels + f->_labels, result = new_variable();
    _labels = end + 1;
    auto variable = [&](int v) { return variables[v] >= 0 ? variables[v] : variables[v] = new_variable(); };
    for (int i = 0; i < n; i++) {
      FtlcJitIns x = f->_code.at(i);
      values[i] = 0;
      switch (x.op) {
        case ftlc_function: continue;
        case ftlc_param: values[i] = x.imm == 0 ? _thread : args.at(args.length() - (int)x.imm); continue;
        case ftlc_ret:
          if (k != 'v') set(result, values[x.a]);
          jump_to(end);
          continue;
        case mark_save: save(_bci); continue;
        case mark_restore: reload(); continue;
        case mark_save_handled: save_if_handled(); continue;
        case mark_restore_handled: reload_if_handled(); continue;
        case mark_threw: jump_to(thrown()); continue;
        case ftlc_get: x.a = variable(x.a); break;
        case ftlc_set: x.a = variable(x.a), x.b = values[x.b]; break;
        case ftlc_area:
          if (x.a == 1) break;   // the record
          if (areas[x.a] < 0) areas[x.a] = _areas++;
          x.a = areas[x.a];
          break;
        case ftlc_label: case ftlc_jump: case ftlc_case: x.a += labels; break;
        case ftlc_branch: case ftlc_switch: x.a = values[x.a], x.b += labels; break;
        case ftlc_const: case ftlc_call: case ftlc_call_own: break;
        case ftlc_select: x.a = values[x.a], x.b = values[x.b], x.c = values[x.c]; break;
        case ftlc_store: case ftlc_add: case ftlc_sub: case ftlc_mul: case ftlc_div: case ftlc_rem: case ftlc_and: case ftlc_or:
        case ftlc_xor: case ftlc_shl: case ftlc_sar: case ftlc_shr: case ftlc_eq: case ftlc_ne: case ftlc_lt: case ftlc_le:
        case ftlc_gt: case ftlc_ge: case ftlc_ult: case ftlc_uge:
          x.a = values[x.a], x.b = values[x.b];
          break;
        default: x.a = values[x.a];   // of one value
      }
      values[i] = _code.append(x);
    }
    label(end);
    return k == 'v' ? 0 : get(result, k);
  }
  // As a function of its own.
  void finish_function() {
    GrowableArray<FtlcJitIns>& to = _unit->ins;
    const int start = to.length(), n = _code.length();
    int* const values = NEW_RESOURCE_ARRAY(int, n);
    auto add = [&](int op, int type, int size, int flag, int a, int b, jlong imm) {
      FtlcJitIns q = {};
      q.op = (unsigned char)op, q.type = (unsigned char)type, q.size = (unsigned char)size, q.flag = (unsigned char)flag;
      q.a = a, q.b = b, q.imm = imm;
      return to.append(q) - start;
    };
    auto leave = [&] {
      if (_through_vm) return;
      const int record = add(ftlc_area, 0, 0, 0, 1, 0, sizeof(FtlcActivation));
      const int previous = add(ftlc_load, ftlc_i64, 8, 0, record, 0, offset_of(FtlcActivation, previous));
      add(ftlc_store, 0, 8, 0, values[_thread], previous, in_bytes(JavaThread::ftlc_activations_offset()));
    };
    for (int i = 0; i < n; i++) {
      FtlcJitIns x = _code.at(i);
      if (x.op == ftlc_ret) leave();
      values[i] = to.length() - start;
      if (x.op == ftlc_label && x.a == label_threw()) continue;
      switch (x.op) {
        case mark_save: case mark_restore: case mark_save_handled: case mark_restore_handled: continue;
        case mark_threw: x.op = ftlc_jump, x.a = label_threw(); break;
        case ftlc_function: case ftlc_param: case ftlc_get: case ftlc_area: case ftlc_const: case ftlc_label: case ftlc_jump:
        case ftlc_case: case ftlc_call: case ftlc_call_own: break;
        case ftlc_set: x.b = values[x.b]; break;
        case ftlc_select: x.c = values[x.c];
        case ftlc_store: case ftlc_add: case ftlc_sub: case ftlc_mul: case ftlc_div: case ftlc_rem: case ftlc_and: case ftlc_or:
        case ftlc_xor: case ftlc_shl: case ftlc_sar: case ftlc_shr: case ftlc_eq: case ftlc_ne: case ftlc_lt: case ftlc_le:
        case ftlc_gt: case ftlc_ge: case ftlc_ult: case ftlc_uge:
          x.b = values[x.b];
        default:
          if (x.op != ftlc_ret || x.a >= 0) x.a = values[x.a];
      }
      to.append(x);
    }
    if (!_throws || _through_vm) return;
    // The exception is under way: whoever called looks.
    const char t = kind_of(_method->return_type()->basic_type());
    add(ftlc_label, 0, 0, 1, label_threw(), 0, 0);
    leave();
    add(ftlc_ret, 0, 0, 0, t == 'v' ? -1 : add(ftlc_const, type_of(t), 0, 0, 0, 0, 0), 0, 0);
  }
  // A function that calls the method, as it cannot be translated.
  void call_through_vm() {
    _code.clear();
    _emitting = _through_vm = true;
    _labels = _temporaries = 0, _areas = 2 + 256;
    ciSignature* sig = _method->signature();
    const char k = kind_of(sig->return_type()->basic_type());
    ins(ftlc_function, type_of(k), 0, 0, _number);
    int parameters = 0;
    _thread = ins(ftlc_param, ftlc_i64, 0, 0, 0, 0, 0, parameters++);
    GrowableArray<V> in, args;
    GrowableArray<char> kinds, types;
    if (!_method->is_static()) kinds.append('a');
    for (int i = 0; i < sig->count(); i++) kinds.append(kind_of(sig->type_at(i)->basic_type()));
    for (int i = 0; i < kinds.length(); i++) in.append(ins(ftlc_param, type_of(kinds.at(i)), 0, 0, 0, 0, 0, parameters++));
    for (int i = kinds.length() - 1; i >= 0; i--) args.append(in.at(i)), types.append(kinds.at(i));
    FtlcCall* c = vm_call(_method, true);
    c->code = nullptr;
    // Where it is called from is written down already.
    const Name result = name(0, k == 'v' ? 'i' : k);
    _temporaries = per_place;
    const V v = call_method(c, pointer(nullptr), 0, args, types, k, result);
    if (k != 'v' && v >= 0) set(result, v);
    ins(ftlc_ret, 0, 0, 0, k == 'v' ? -1 : get(result));
    finish_function();
  }
  FtlcCall* vm_call(ciMethod* m, bool is_exact) {
    FtlcCall* c = new FtlcCall();
    c->code = _unit->code, c->method = m->get_Method(), c->is_static = m->is_static(), c->is_exact = is_exact;
    c->is_slow = !UseInterpreter || JvmtiExport::can_post_interpreter_events();
    const BasicType t = m->return_type()->basic_type();
    c->result = is_reference_type(t) ? T_OBJECT : is_subword_type(t) ? T_INT : t;
    c->slots = m->get_Method()->size_of_parameters();
    return c;
  }
  void test_class(const Target& t, V klass, int vtable_offset, int yes) {
    if (t.by_vtable) branch_if(op(ftlc_eq, load('j', klass, vtable_offset), pointer(t.method)), yes);
    for (int i = 0; i < t.count; i++) branch_if(op(ftlc_eq, klass, pointer(t.classes[i])), yes);
  }

  void do_switch(ciBytecodeStream& str, Bytecodes::Code bc) {
    const V v = get(pop('i'));
    const int otherwise = new_label();
    ins(ftlc_switch, 0, 0, 0, v, otherwise);
    const int first = _labels;
    GrowableArray<int> to;
    if (bc == Bytecodes::_tableswitch) {
      Bytecode_tableswitch sw(&str);
      for (int i = 0; i < sw.length(); i++) {
        ins(ftlc_case, 0, 0, 0, new_label(), 0, 0, (jint)((juint)sw.low_key() + (juint)i));
        to.append(sw.dest_offset_at(i));
      }
      to.append(sw.default_offset());
    } else {
      Bytecode_lookupswitch sw(&str);
      for (int i = 0; i < sw.number_of_pairs(); i++) {
        LookupswitchPair pair = sw.pair_at(i);
        ins(ftlc_case, 0, 0, 0, new_label(), 0, 0, pair.match());
        to.append(pair.offset());
      }
      to.append(sw.default_offset());
    }
    for (int i = 0; i < to.length(); i++) {
      label(i == to.length() - 1 ? otherwise : first + i);
      jump(_bci + to.at(i));
    }
    _ends = true;
  }

  // What three_way compared last, as an if most often follows, which can do it itself.
  struct { V a, b; int unordered, next; } _compared;
  V condition(int o) {
    const V a = _compared.a, b = _compared.b;
    const int u = _compared.unordered;
    // What is no number is as if less, or as if greater: some are to be asked the other way round.
    const bool other = (u < 0 && (o == ftlc_lt || o == ftlc_le)) || (u > 0 && (o == ftlc_gt || o == ftlc_ge));
    if (!other) return op(o, a, b);
    return op(ftlc_eq, op(o == ftlc_lt ? ftlc_ge : o == ftlc_le ? ftlc_gt : o == ftlc_gt ? ftlc_le : ftlc_lt, a, b), constant('i', 0));
  }
  void compare(int o, bool with_zero, int dest) {
    if (with_zero && _compared.next == _bci && !_targets[_bci]) {
      pop('i');
      return branch(condition(o), dest);
    }
    const V b = with_zero ? constant('i', 0) : get(pop('i')), a = get(pop('i'));
    branch(op(o, a, b), dest);
  }

  void copy(int from, int to) {
    const char t = _stack[from];
    const Name a = name(from, t), b = name(to, t);
    _used[to][type_index(t)] = true;
    _origin[to] = _origin[from], _not_null[to] = _not_null[from];
    if (t == 'a') copy_reference(b, a);
    else set(b, get(a));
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
  void find_seldom();
  void write_fast(const Loop& l);
  int _counter;                    // in the fast version, the variable that counts
  void instruction(ciBytecodeStream& str);
  void leave_with(char t);

 public:
  FtlcTranslator(FtlcUnit* unit, FtlcTranslator* caller, ciMethod* method, int bci, bool in_loop)
    : _unit(unit), _caller(caller), _scope(NEW_C_HEAP_OBJ(FtlcScope, mtCompiler)), _in_loop(in_loop), _failure(nullptr),
      _throws(false), _moves(false), _stores(false), _through_vm(false), _method(method), _number(unit->functions++), _fast(nullptr) {
    _scope->method = method->get_Method(), _scope->bci = bci, _scope->caller = caller != nullptr ? caller->_scope : nullptr;
  }
  const char* failure() const { return _failure; }
  bool translate();
  bool run();
 private:
  bool translate_method();
};

void FtlcTranslator::leave_with(char t) {
  V v = -1;
  if (t != 'v') {
    v = get(pop(t));
    switch (_method->return_type()->basic_type()) {
      case T_BOOLEAN: v = op(ftlc_and, v, constant('i', 1)); break;
      case T_BYTE: v = op(ftlc_sext8, v); break;
      case T_CHAR: v = op(ftlc_zext16, v); break;
      case T_SHORT: v = op(ftlc_sext16, v); break;
      default: break;
    }
  }
  ins(ftlc_ret, 0, 0, 0, v);
  _ends = true;
}

void FtlcTranslator::instruction(ciBytecodeStream& str) {
  const Bytecodes::Code bc = str.cur_bc();
  _ends = false;
  _unset = -1;
  switch (bc) {
    case Bytecodes::_nop: break;
    case Bytecodes::_aconst_null: { const Name r = push('a'); set(r, constant('j', 0)); keep(r, false); break; }
    case Bytecodes::_iconst_m1: case Bytecodes::_iconst_0: case Bytecodes::_iconst_1: case Bytecodes::_iconst_2:
    case Bytecodes::_iconst_3: case Bytecodes::_iconst_4: case Bytecodes::_iconst_5:
      push_constant('i', bc - Bytecodes::_iconst_0); break;
    case Bytecodes::_lconst_0: case Bytecodes::_lconst_1: push_constant('j', bc - Bytecodes::_lconst_0); break;
    case Bytecodes::_fconst_0: case Bytecodes::_fconst_1: case Bytecodes::_fconst_2:
      push_constant('f', jint_cast((jfloat)(bc - Bytecodes::_fconst_0))); break;
    case Bytecodes::_dconst_0: case Bytecodes::_dconst_1: push_constant('d', jlong_cast((jdouble)(bc - Bytecodes::_dconst_0))); break;
    case Bytecodes::_bipush: push_constant('i', str.get_constant_u1()); break;
    case Bytecodes::_sipush: push_constant('i', str.get_constant_u2()); break;
    case Bytecodes::_ldc: case Bytecodes::_ldc_w: case Bytecodes::_ldc2_w: push_object(str); break;

#define LOADS(l, t)                                                                                          \
    case Bytecodes::_##l##load: { const int n = str.get_index(); Name a = local(n, t), r = push(t);          \
      _origin[_depth - 1] = n, _not_null[_depth - 1] = t == 'a' && (_local_not_null[n] || (n == 0 && _keeps_this));   \
      if (t == 'a') copy_reference(r, a); else set(r, get(a)); break; }                                         \
    case Bytecodes::_##l##load_0: case Bytecodes::_##l##load_1: case Bytecodes::_##l##load_2:                \
    case Bytecodes::_##l##load_3: { const int n = bc - Bytecodes::_##l##load_0; Name a = local(n, t), r = push(t); \
      _origin[_depth - 1] = n, _not_null[_depth - 1] = t == 'a' && (_local_not_null[n] || (n == 0 && _keeps_this));   \
      if (t == 'a') copy_reference(r, a); else set(r, get(a)); break; }                                         \
    case Bytecodes::_##l##store: { Name a = pop(t), r = local(str.get_index(), t);                           \
      stored(str.get_index(), t == 'a' && _not_null[_depth]);                                                 \
      if (t == 'a') copy_reference(r, a); else set(r, get(a)); break; }                                         \
    case Bytecodes::_##l##store_0: case Bytecodes::_##l##store_1: case Bytecodes::_##l##store_2:             \
    case Bytecodes::_##l##store_3: { Name a = pop(t), r = local(bc - Bytecodes::_##l##store_0, t);           \
      stored(bc - Bytecodes::_##l##store_0, t == 'a' && _not_null[_depth]);                                   \
      if (t == 'a') copy_reference(r, a); else set(r, get(a)); break; }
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
    case Bytecodes::_bastore: array_store(T_BYTE); break;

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

    case Bytecodes::_iadd: binary('i', ftlc_add); break;
    case Bytecodes::_isub: binary('i', ftlc_sub); break;
    case Bytecodes::_imul: binary('i', ftlc_mul); break;
    case Bytecodes::_ladd: binary('j', ftlc_add); break;
    case Bytecodes::_lsub: binary('j', ftlc_sub); break;
    case Bytecodes::_lmul: binary('j', ftlc_mul); break;
    case Bytecodes::_fadd: binary('f', ftlc_add); break;
    case Bytecodes::_fsub: binary('f', ftlc_sub); break;
    case Bytecodes::_fmul: binary('f', ftlc_mul); break;
    case Bytecodes::_dadd: binary('d', ftlc_add); break;
    case Bytecodes::_dsub: binary('d', ftlc_sub); break;
    case Bytecodes::_dmul: binary('d', ftlc_mul); break;
    case Bytecodes::_fdiv: binary('f', ftlc_div); break;
    case Bytecodes::_ddiv: binary('d', ftlc_div); break;
    case Bytecodes::_drem: case Bytecodes::_frem: {
      const char t = bc == Bytecodes::_drem ? 'd' : 'f';
      V b = get(pop(t)), a = get(pop(t));
      if (t == 'f') b = ins(ftlc_ftof, ftlc_f64, 0, 0, b), a = ins(ftlc_ftof, ftlc_f64, 0, 0, a);
      V r = call(CAST_FROM_FN_PTR(address, SharedRuntime::drem), 'd', a, b);
      if (t == 'f') r = ins(ftlc_ftof, ftlc_f32, 0, 0, r);
      push_value(t, r);
      break;
    }
    case Bytecodes::_idiv: divide('i', false); break;
    case Bytecodes::_irem: divide('i', true); break;
    case Bytecodes::_ldiv: divide('j', false); break;
    case Bytecodes::_lrem: divide('j', true); break;
    case Bytecodes::_ineg: { const V a = get(pop('i')); push_value('i', op(ftlc_sub, constant('i', 0), a)); break; }
    case Bytecodes::_lneg: { const V a = get(pop('j')); push_value('j', op(ftlc_sub, constant('j', 0), a)); break; }
    case Bytecodes::_fneg: unary('f', 'f', ftlc_neg); break;
    case Bytecodes::_dneg: unary('d', 'd', ftlc_neg); break;
    case Bytecodes::_ishl: shift('i', ftlc_shl); break;
    case Bytecodes::_ishr: shift('i', ftlc_sar); break;
    case Bytecodes::_iushr: shift('i', ftlc_shr); break;
    case Bytecodes::_iand: binary('i', ftlc_and); break;
    case Bytecodes::_ior: binary('i', ftlc_or); break;
    case Bytecodes::_ixor: binary('i', ftlc_xor); break;
    case Bytecodes::_lshl: shift('j', ftlc_shl); break;
    case Bytecodes::_lshr: shift('j', ftlc_sar); break;
    case Bytecodes::_lushr: shift('j', ftlc_shr); break;
    case Bytecodes::_land: binary('j', ftlc_and); break;
    case Bytecodes::_lor: binary('j', ftlc_or); break;
    case Bytecodes::_lxor: binary('j', ftlc_xor); break;
    case Bytecodes::_iinc: {
      const Name v = local(str.get_index(), 'i');
      set(v, op(ftlc_add, get(v), constant('i', str.get_iinc_con())));
      break;
    }
    case Bytecodes::_i2l: unary('i', 'j', ftlc_sext); break;
    case Bytecodes::_i2f: unary('i', 'f', ftlc_itof); break;
    case Bytecodes::_i2d: unary('i', 'd', ftlc_itof); break;
    case Bytecodes::_l2i: unary('j', 'i', ftlc_trunc); break;
    case Bytecodes::_l2f: unary('j', 'f', ftlc_itof); break;
    case Bytecodes::_l2d: unary('j', 'd', ftlc_itof); break;
    case Bytecodes::_f2d: unary('f', 'd', ftlc_ftof); break;
    case Bytecodes::_d2f: unary('d', 'f', ftlc_ftof); break;
    case Bytecodes::_f2i: to_integer('f', 'i'); break;
    case Bytecodes::_f2l: to_integer('f', 'j'); break;
    case Bytecodes::_d2i: to_integer('d', 'i'); break;
    case Bytecodes::_d2l: to_integer('d', 'j'); break;
    case Bytecodes::_i2b: unary('i', 'i', ftlc_sext8); break;
    case Bytecodes::_i2c: unary('i', 'i', ftlc_zext16); break;
    case Bytecodes::_i2s: unary('i', 'i', ftlc_sext16); break;
    case Bytecodes::_lcmp: three_way('j', 0); break;
    case Bytecodes::_fcmpl: three_way('f', -1); break;
    case Bytecodes::_fcmpg: three_way('f', 1); break;
    case Bytecodes::_dcmpl: three_way('d', -1); break;
    case Bytecodes::_dcmpg: three_way('d', 1); break;

    case Bytecodes::_ifeq: compare(ftlc_eq, true, str.get_dest()); break;
    case Bytecodes::_ifne: compare(ftlc_ne, true, str.get_dest()); break;
    case Bytecodes::_iflt: compare(ftlc_lt, true, str.get_dest()); break;
    case Bytecodes::_ifge: compare(ftlc_ge, true, str.get_dest()); break;
    case Bytecodes::_ifgt: compare(ftlc_gt, true, str.get_dest()); break;
    case Bytecodes::_ifle: compare(ftlc_le, true, str.get_dest()); break;
    case Bytecodes::_if_icmpeq: compare(ftlc_eq, false, str.get_dest()); break;
    case Bytecodes::_if_icmpne: compare(ftlc_ne, false, str.get_dest()); break;
    case Bytecodes::_if_icmplt: compare(ftlc_lt, false, str.get_dest()); break;
    case Bytecodes::_if_icmpge: compare(ftlc_ge, false, str.get_dest()); break;
    case Bytecodes::_if_icmpgt: compare(ftlc_gt, false, str.get_dest()); break;
    case Bytecodes::_if_icmple: compare(ftlc_le, false, str.get_dest()); break;
    case Bytecodes::_if_acmpeq: case Bytecodes::_if_acmpne: {
      const V b = get(pop('a')), a = get(pop('a'));
      branch(op(bc == Bytecodes::_if_acmpeq ? ftlc_eq : ftlc_ne, a, b), str.get_dest());
      break;
    }
    case Bytecodes::_ifnull: case Bytecodes::_ifnonnull: {
      const V a = get(pop('a'));
      branch(op(bc == Bytecodes::_ifnull ? ftlc_eq : ftlc_ne, a, constant('j', 0)), str.get_dest());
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
    case Bytecodes::_invokeinterface: case Bytecodes::_invokedynamic:
      invoke(str, bc); break;
    case Bytecodes::_athrow: {
      const Name a = pop('a');
      null_check(a);
      at(_bci);
      call(FTLC_VM(throw_object), 'v', _thread, get(a));
      jump_to(thrown());
      _ends = true;
      break;
    }

    case Bytecodes::_arraylength: {
      Name a = pop('a');
      null_check(a);
      push_value('i', load('i', get(a), arrayOopDesc::length_offset_in_bytes()));
      break;
    }
    case Bytecodes::_newarray: {
      const V n = get(pop('i'));
      const Name r = push('a');
      const BasicType t = (BasicType)str.get_index();
      new_array(r, n, Universe::typeArrayKlass(t), t, [&] { return call(FTLC_VM(new_type_array), 'a', _thread, constant('i', t), n); });
      keep(r);
      break;
    }
    case Bytecodes::_anewarray: {
      bool will_link;
      ciKlass* k = str.get_klass(will_link);
      if (!will_link) { cannot("an unresolved class", true); break; }
      const V n = get(pop('i'));
      const Name r = push('a');
      ciObjArrayKlass* const array = ciObjArrayKlass::make(k);
      new_array(r, n, array->is_loaded() ? (Klass*)array->constant_encoding() : nullptr, T_OBJECT,
                [&] { return call(FTLC_VM(new_object_array), 'a', _thread, pointer(k->constant_encoding()), n); });
      keep(r);
      break;
    }
    case Bytecodes::_new: {
      bool will_link;
      ciKlass* k = str.get_klass(will_link);
      if (_seldom[_bci] || !will_link || (k->is_instance_klass() && !k->as_instance_klass()->is_initialized())) {
        not_yet();
        const Name r = push('a');
        save(_bci);
        at(_bci);
        const V v = call(FTLC_VM(new_seldom), 'a', _thread, pointer(_method->get_Method()), constant('i', str.get_klass_index()), pointer(counted()));
        reload();
        set(r, v);
        check_pending();
        _not_null[_depth - 1] = true;
        keep(r, false);
        break;
      }
      if (!will_link || !k->is_instance_klass() || !k->as_instance_klass()->is_initialized() || k->as_instance_klass()->is_abstract()
          || k->as_instance_klass()->is_interface() || k->as_instance_klass()->has_finalizer()) {
        fail("an object of this class");
        break;
      }
      Name r = push('a');
      const jint layout = k->as_instance_klass()->layout_helper();
      const int size = Klass::layout_helper_needs_slow_path(layout) ? 0 : Klass::layout_helper_size_in_bytes(layout);
      const int n = new_variable(), slow = new_label(), done = new_label();
      if (size > 0 && size <= 128) {
        // From the thread's own piece of the heap, as long as that lasts.
        const V top = load('j', _thread, in_bytes(Thread::tlab_top_offset())), end = load('j', _thread, in_bytes(Thread::tlab_end_offset()));
        branch_if(op(ftlc_ult, op(ftlc_sub, end, top), constant('j', size)), slow);
        store(_thread, in_bytes(Thread::tlab_top_offset()), plus(top, size), 8);
        store(top, oopDesc::mark_offset_in_bytes(), constant('j', (jlong)markWord::prototype().value()), 8);
        int at = oopDesc::klass_offset_in_bytes();
        Klass* const klass = (Klass*)k->constant_encoding();
        if (UseCompressedClassPointers) {
          store(top, at, constant('i', (jint)CompressedKlassPointers::encode(klass)), 4);
          store(top, at + 4, constant('i', 0), 4);
        } else {
          store(top, at, pointer(klass), 8);
        }
        for (at += 8; at < size; at += 8) store(top, at, constant('j', 0), 8);
        set(n, top);
        jump_to(done);
      }
      label(slow, true);
      save();
      at(_bci);
      set(n, call(FTLC_VM(new_object), 'a', _thread, pointer(k->constant_encoding())));
      reload();
      check_pending();
      label(done);
      set(r, get(n, 'a'));
      _not_null[_depth - 1] = true;
      keep(r, false);
      break;
    }
    case Bytecodes::_instanceof: {
      bool will_link;
      ciKlass* k = str.get_klass(will_link);
      if (!will_link) {
        const Name a = pop('a');
        const int r = new_variable(), done = new_label();
        set(r, constant('i', 0));
        branch_if(is_null(get(a)), done);
        set(r, is_of_unresolved(str, a, false));
        label(done);
        push_value('i', get(r, 'i'));
        break;
      }
      const V a = get(pop('a'));
      const int r = new_variable(), done = new_label();
      set(r, constant('i', 0));
      branch_if(is_null(a), done);
      set(r, is_a(a, (Klass*)k->constant_encoding(), [&] { return call(FTLC_VM(instance_of), 'i', a, pointer(k->constant_encoding())); }));
      label(done);
      push_value('i', get(r, 'i'));
      break;
    }
    case Bytecodes::_checkcast: {
      bool will_link;
      ciKlass* k = str.get_klass(will_link);
      if (!will_link) {
        const Name a = pop('a');
        push('a');
        _unset = -1;
        const int done = new_label();
        branch_if(is_null(get(a)), done);
        is_of_unresolved(str, a, true);
        label(done);
        break;
      }
      const bool not_null = _depth > 0 && _not_null[_depth - 1];
      const int from = _depth > 0 ? _origin[_depth - 1] : -1;
      const Name a = pop('a');
      push('a');
      _unset = -1;
      _not_null[_depth - 1] = not_null, _origin[_depth - 1] = from;
      // Most often it is of exactly that class.
      const V o = get(a);
      const int done = new_label();
      branch_if(is_null(o), done);
      Klass* const klass = (Klass*)k->constant_encoding();
      branch_if(is_exactly(o, klass), done);
      branch_if(op(ftlc_eq, load('j', klass_of(o), (int)klass->super_check_offset()), pointer(klass)), done);
      label(new_label(), true);
      at(_bci);
      save_if_handled();
      call(FTLC_VM(cast), 'v', _thread, o, pointer(k->constant_encoding()));
      reload_if_handled();
      check_pending();
      label(done);
      break;
    }
    default:
      cannot(Bytecodes::name(bc));
  }
}

void FtlcTranslator::find_seldom() {
  GrowableArray<int> bcis;
  ciBytecodeStream str(_method);
  while (str.next() != ciBytecodeStream::EOBC()) bcis.append(str.cur_bci());
  bcis.append(size());
  // Backwards, until nothing changes.
  for (bool changed = true; changed;) {
    changed = false;
    for (int i = bcis.length() - 2; i >= 0; i--) {
      const int bci = bcis.at(i), next = bcis.at(i + 1);
      if (_seldom[bci]) continue;
      str.reset_to_bci(bci);
      str.next();
      const Bytecodes::Code c = str.cur_bc();
      const bool goes_on = next < size() && _seldom[next];
      bool is;
      if (c == Bytecodes::_athrow) {
        is = true;
      } else if (c == Bytecodes::_goto) {
        is = _seldom[str.get_dest()];
      } else if ((c >= Bytecodes::_ifeq && c < Bytecodes::_goto) || c == Bytecodes::_ifnull || c == Bytecodes::_ifnonnull) {
        is = goes_on && _seldom[str.get_dest()];
      } else if (c == Bytecodes::_goto_w || c == Bytecodes::_tableswitch || c == Bytecodes::_lookupswitch
                 || (c >= Bytecodes::_ireturn && c <= Bytecodes::_return)) {
        is = false;
      } else {
        is = goes_on;
      }
      if (is) _seldom[bci] = changed = true;
    }
  }
  for (int i = 0; i + 1 < bcis.length(); i++)
    if (_seldom[bcis.at(i)] && (i == 0 || !_seldom[bcis.at(i - 1)])) _resumes[bcis.at(i)] = true;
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

void FtlcTranslator::write_fast(const Loop& l) {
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
    if (_seldom[str.cur_bci()]) continue;  // done in the ordinary version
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
  auto write_body = [&] {
    _fast = &l;
    forget();
    memset(_entered, 0, size());
    bool goes_on = true;
    ciBytecodeStream b(_method);
    for (b.reset_to_bci(l.body); b.next() != ciBytecodeStream::EOBC() && b.cur_bci() < l.step && _failure == nullptr;) {
      _bci = b.cur_bci();
      if (_stacks[_bci] == nullptr) continue;
      if (_seldom[_bci]) {
        if (goes_on) jump_to(label_at(_bci));
        goes_on = false;
        continue;
      }
      if (_entered[_bci]) {
        label(label_fast(_bci));
        forget();
        goes_on = true;
      }
      if (!goes_on) continue;              // such as a handler
      _depth = (int)strlen(_stacks[_bci]);
      memcpy(_stack, _stacks[_bci], _depth);
      instruction(b);
      goes_on = !_ends;
    }
    _fast = nullptr, _bci = bci, _depth = depth;
    forget();
    memcpy(_stack, _stacks[bci], depth);
  };
  // Once to see whether it can be, and what it needs ahead.
  _emitting = false;
  write_body();
  _emitting = true;
  if (_fast_fails || _failure != nullptr) return;

  const Name var = name(max_stack + l.var, 'i');
  const int ordinary = new_label(), block = new_label(), out = new_label(), end = new_variable(), bound = new_variable();
  _counter = new_variable();
  V e = l.limit_local < 0 ? constant('i', l.limit) : l.limit_is_length ? length(name(max_stack + l.limit_local, 'a'))
      : get(name(max_stack + l.limit_local, 'i'));
  e = op(ftlc_sext, e);
  if (l.inclusive) e = plus(e, 1);
  set(end, e);
  const V i = get(var), wide = op(ftlc_sext, i);
  branch_if(op(ftlc_lt, i, constant('i', 0)), ordinary);
  branch_if(op(ftlc_lt, op(ftlc_sub, e, wide), constant('j', 8)), ordinary);
  set(_counter, wide);
  label(block);
  set(bound, get(end, 'j'));
  // Null, or of another class, is for the ordinary loop to find: without what it needs there is no such block at all.
  for (int k = 0; k < max_locals; k++)
    if (_needs[k]) branch_if(is_null(get(name(max_stack + k, 'a'))), out);
  for (int k = 0; k < _known.length(); k++) {
    const int yes = new_label();
    test_class(_known.at(k).site->targets->at(0), klass_of(get(name(max_stack + _known.at(k).local, 'a'))),
               _known.at(k).site->vtable_offset, yes);
    jump_to(out);
    label(yes);
  }
  const int aheads = _ahead.length();
  for (int n = 0; n < aheads; n++) {
    const Ahead& a = _ahead.at(n);
    V at;
    if (a.object < 0) {
      at = load_root(pointer(a.base));
    } else {
      const Name object = name(max_stack + a.object, 'a');
      if (a.index >= 0) {
        const V index = get(name(max_stack + a.index, 'i'));
        branch_if(op(ftlc_uge, index, length(object)), out);
        at = element(get(object), op(ftlc_sext, index), T_OBJECT);
      } else {
        at = get(object);
        branch_if(is_null(at), out);
      }
    }
    const V h = load_reference(at, a.offset);
    branch_if(is_null(h), out);
    set(array_name(max_locals + n), h);
    set_length(array_name(max_locals + n), load('i', h, arrayOopDesc::length_offset_in_bytes()));
  }
  auto at_most = [&](V n) {
    const V b = get(bound, 'j');
    set(bound, op(ftlc_select, op(ftlc_lt, n, b), n, b));
  };
  for (int a = 0; a < max_locals + aheads; a++) {
    if (_checked[a]) at_most(op(ftlc_sext, length(array_name(a))));
    if (_masked[a]) {
      const int no = new_label();
      const V o = get(array_name(a));
      set(mask_of(a), constant('i', -1));
      branch_if(is_null(o), no);
      set(mask_of(a), op(ftlc_select, is_exactly(o, Universe::boolArrayKlass()), constant('i', 1), constant('i', -1)));
      label(no);
    }
  }
  branch_if(op(ftlc_le, get(bound, 'j'), get(_counter, 'j')), out);
  at_most(plus(get(_counter, 'j'), 4096));
  // At least one turn, and the test after it.
  const int turn = new_label();
  label(turn);
  set(var, op(ftlc_trunc, get(_counter, 'j')));
  write_body();
  label(label_next(l.header));
  set(_counter, plus(get(_counter, 'j'), 1));
  branch_if(op(ftlc_lt, get(_counter, 'j'), get(bound, 'j')), turn);
  seldom(poll(), [&] {
    set(var, op(ftlc_trunc, get(_counter, 'j')));
    _bci = l.back;
    safepoint(l.header);
    _bci = bci;
  });
  branch_if(op(ftlc_lt, get(_counter, 'j'), get(end, 'j')), block);
  label(out);
  set(var, op(ftlc_trunc, get(_counter, 'j')));
  label(ordinary);
}

bool FtlcTranslator::translate() {
  const int before = _unit->ins.length();
  if (translate_method()) {
    if (is_function()) finish_function();
    return true;
  }
  // With what it inlined, which may have called it.
  _unit->ins.trunc_to(before);
  return false;
}

bool FtlcTranslator::translate_method() {
  const int size = _method->code_size();
  if (size > 4000) return fail("a large method");
  if (_method->max_locals() > max_locals) return fail("too many locals");
  _stacks = NEW_RESOURCE_ARRAY(char*, size);
  _targets = NEW_RESOURCE_ARRAY(bool, size);
  memset(_stacks, 0, size * sizeof(char*));
  memset(_targets, 0, size);
  _resumes = NEW_RESOURCE_ARRAY(bool, size);
  memset(_resumes, 0, size);
  _seldom = NEW_RESOURCE_ARRAY(bool, size);
  _dispatches = NEW_RESOURCE_ARRAY(bool, size);
  _entered = NEW_RESOURCE_ARRAY(bool, size);
  memset(_seldom, 0, size), memset(_dispatches, 0, size);
  find_seldom();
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
  _compared.next = -1;
  _thread = 0, _parameters = 0, _areas = 2 + 256, _labels = 5 * size + 1, _temporaries = (max_stack + max_locals + max_ahead) * per_place;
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
      // Its handlers find nothing but the exception.
      if (_method->has_exception_handlers()) {
        const int depth = _depth;
        const char bottom = _stack[0];
        _depth = 1, _stack[0] = 'a';
        each_handler(_bci, [&](int h) { go_to(h); });
        _depth = depth, _stack[0] = bottom;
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
  _references = 0;
  for (int k = 0; k < max_stack + max_locals; k++) _references += _used[k][4];
  _code.clear();
  ciSignature* sig = _method->signature();
  ins(ftlc_function, type_of(kind_of(sig->return_type()->basic_type())), 0, 0, _number);
  _parameters = 0;
  _thread = ins(ftlc_param, ftlc_i64, 0, 0, 0, 0, 0, _parameters++);
  int slot = 0;
  if (is_function()) {
    const V a = active(), none = constant('j', 0);
    const int innermost = in_bytes(JavaThread::ftlc_activations_offset());
    store(a, offset_of(FtlcActivation, previous), load('j', _thread, innermost), 8);
    store(a, offset_of(FtlcActivation, references), none, 8);
    store(a, offset_of(FtlcActivation, scope), pointer(_scope), 8);
    store(a, offset_of(FtlcActivation, bci), none, 8);
    store(_thread, innermost, a, 8);
  }
  auto parameter = [&](char t, bool array) {
    const V v = ins(ftlc_param, type_of(t), 0, 0, 0, 0, 0, _parameters++);
    if (_used[max_stack + slot][type_index(t)]) {
      set(name(max_stack + slot, t), v);
      if (t == 'a') keep(name(max_stack + slot, t), array);
    }
    slot += t == 'j' || t == 'd' ? 2 : 1;
  };
  if (!_method->is_static()) parameter('a', false);
  for (int i = 0; i < sig->count(); i++) {
    const char t = kind_of(sig->type_at(i)->basic_type());
    parameter(t, t == 'a' && may_be_array(sig->type_at(i)));
  }
  if (is_function()) {
    // Its caller handles that, not itself.
    const V none = constant('i', 0);
    _throws = true;
    seldom(op(ftlc_ult, active(), load('j', _thread, in_bytes(JavaThread::shadow_zone_safe_limit()))), [&] {
      call(FTLC_VM(raise), 'v', _thread, constant('i', throw_stack), none, none);
      jump_to(label_threw());
    });
  }
  str.reset_to_bci(0);
  while (str.next() != ciBytecodeStream::EOBC()) {
    _bci = str.cur_bci();
    if (_stacks[_bci] == nullptr) continue;  // never reached
    if (_targets[_bci] || _resumes[_bci]) {
      label(label_at(_bci));
      forget();
    }
    _depth = (int)strlen(_stacks[_bci]);
    memcpy(_stack, _stacks[_bci], _depth);
    if (const Loop* l = loop_at(_bci)) {
      write_fast(*l);
      if (_failure != nullptr) return false;
      label(label_ordinary(_bci));
    }
    instruction(str);
    if (_failure != nullptr) return false;
  }

  // To the handlers: the VM knows which, and may load a class to tell.
  for (int b = 0; b < size; b++) {
    if (!_dispatches[b]) continue;
    _bci = b, _depth = 0;
    label(label_dispatch(b), true);
    _unset = -1;
    save(b);
    _moves = true;
    const V h = call(FTLC_VM(find_handler), 'i', _thread, pointer(_method->get_Method()), constant('i', b));
    reload();
    GrowableArray<int> to;
    each_handler(b, [&](int h) { to.append_if_missing(h); });
    const int first = _labels;
    for (int i = 0; i < to.length(); i++) branch_if(op(ftlc_eq, h, constant('i', to.at(i))), new_label());
    // No handler for it.
    _throws = true;
    jump_to(label_threw());
    for (int i = 0; i < to.length(); i++) {
      label(first + i);
      _depth = 0;
      const Name e = push('a');
      set(e, call(FTLC_VM(take_exception), 'a', _thread));
      keep(e, false);
      jump(to.at(i));
    }
  }
  if (_failure != nullptr) return false;

  if (_throws) {
    label(label_threw(), true);
    ins(mark_threw, 0, 0, 0, 0);
  }
  return _failure == nullptr;
}

bool FtlcTranslator::run() {
  if (UseCompactObjectHeaders) return fail("compact object headers");
  _unit->made.append(this);
  for (int i = 0; i < _unit->made.length(); i++) {
    FtlcTranslator* const f = _unit->made.at(i);
    const int before = _unit->ins.length();
    if (before <= most_instructions && f->translate() && (i == 0 || _unit->ins.length() <= 2 * most_instructions)) continue;
    if (i == 0) return false;
    _unit->ins.trunc_to(before);
    f->call_through_vm();
    if (_unit->refused == nullptr) _unit->refused = f->_method, _unit->reason = f->_failure;
  }
  if (slow_and_often()) return fail("a call in a loop that cannot be translated");
  // Then the compiler would be busy for long, and the others wait.
  if (_unit->ins.length() > 2 * most_instructions) return fail("too much code");

  // What the wrapper calls, as it would a native method.
  ciSignature* sig = _method->signature();
  const char ret = kind_of(sig->return_type()->basic_type());
  _code.clear();
  _emitting = true;
  _labels = 0, _temporaries = 0;
  ins(ftlc_function, type_of(ret), 0, 1, _unit->functions++);
  int parameters = 0;
  auto parameter = [&](char t) { return ins(ftlc_param, type_of(t), 0, 0, 0, 0, 0, parameters++); };
  const V env = parameter('j'), receiver = parameter('j');
  GrowableArray<V> args;
  for (int i = 0; i < sig->count(); i++) args.append(parameter(kind_of(sig->type_at(i)->basic_type())));
  _thread = plus(env, -in_bytes(JavaThread::jni_environment_offset()));
  const V activation = area(0, sizeof(FtlcActivation)), none = constant('j', 0);
  const int innermost = in_bytes(JavaThread::ftlc_activations_offset());
  store(activation, offset_of(FtlcActivation, previous), load('j', _thread, innermost), 8);
  store(activation, offset_of(FtlcActivation, references), none, 8);
  store(activation, offset_of(FtlcActivation, scope), none, 8);
  store(_thread, innermost, activation, 8);
  // References come in handles, null as none.
  for (int i = 0; i < args.length(); i++)
    if (kind_of(sig->type_at(i)->basic_type()) == 'a') {
      const int v = new_variable(), done = new_label();
      set(v, constant('j', 0));
      branch_if(is_null(args.at(i)), done);
      set(v, load('j', args.at(i), 0));
      label(done);
      args.at_put(i, get(v, 'j'));
    }
  const V object = _method->is_static() ? 0 : load('j', receiver, 0);
  ins(ftlc_arg, 0, 0, 0, _thread);
  if (!_method->is_static()) ins(ftlc_arg, 0, 0, 0, object);
  for (int i = 0; i < args.length(); i++) ins(ftlc_arg, 0, 0, 0, args.at(i));
  V r = ins(ftlc_call_own, type_of(ret), 0, 0, _number, 1 + !_method->is_static() + args.length());
  store(_thread, innermost, load('j', activation, offset_of(FtlcActivation, previous)), 8);
  if (ret == 'a' && FtlcCompiler::frames_are_watched()) {
    const int v = new_variable(), done = new_label();
    set(v, constant('j', 0));
    branch_if(is_null(r), done);
    branch_if(pending(), done);
    set(v, call(FTLC_VM(local), 'j', _thread, r));
    label(done);
    r = get(v, 'j');
  }
  ins(ftlc_ret, 0, 0, 0, ret == 'v' ? -1 : r);
  for (int i = 0; i < _code.length(); i++) _unit->ins.append(_code.at(i));
  return true;
}

// ---------------------------------------------------------------------------------------------------
// Memory for the code, which is never given back: a method that is given up may still be running.

static address place(const FtlcJitCode& code) {
  static char* at = nullptr;
  static char* end = nullptr;
  const size_t region = M, align = 64, size = align_up(code.size, align);
  char* p;
  {
    MutexLocker ml(Ftlc_lock, Mutex::_no_safepoint_check_flag);
    if (at == nullptr || (size_t)(end - at) < size) {
      const size_t n = MAX2(region, align_up(size, os::vm_page_size()));
      char* base = os::reserve_memory(n, mtCode, true);
      if (base == nullptr) return nullptr;
      if (!os::commit_memory(base, n, true)) {
        os::release_memory(base, n);
        return nullptr;
      }
      at = base, end = base + n;
    }
    p = at;
    at += size;
  }
  memcpy(p, code.code, code.size);
  for (size_t i = 0; i < code.move_count; i++) *(char**)(p + code.moves[i]) += (intptr_t)p;
  return (address)p + code.entry;
}

static void print_instructions(outputStream* o, const GrowableArray<FtlcJitIns>& ins) {
  static const char* const names[] = {"function", "param", "get", "set", "area", "const", "load", "load volatile", "store", "add", "sub",
    "mul", "div", "rem", "and", "or", "xor", "shl", "sar", "shr", "neg", "abs", "sqrt", "eq", "ne", "lt", "le", "gt", "ge", "ult", "uge",
    "sext", "zext", "trunc", "sext8", "zext8", "sext16", "zext16", "itof", "ftoi", "ftof", "select", "arg", "call", "call own", "label",
    "jump", "branch", "switch", "case", "ret"};
  static_assert(sizeof names / sizeof *names == ftlc_op_count, "a name for each");
  static const char* const types[] = {"", ":i32", ":i64", ":f32", ":f64"};
  for (int i = 0, first = 0; i < ins.length(); i++) {
    const FtlcJitIns& x = ins.at(i);
    if (x.op == ftlc_function) first = i;
    o->print_cr("%5d %s%s %d %d %d size %d flag %d " JLONG_FORMAT, i - first, names[x.op], types[x.type], x.a, x.b, x.c, x.size, x.flag, (jlong)x.imm);
  }
}

bool FtlcCompiler::frames_are_watched() {
  return UseZGC || UseShenandoahGC;
}

void FtlcCompiler::initialize() {
  if (!UseFtlc || FtlcLibrary::is_loaded()) return;
  if (!FtlcLibrary::load()) UseFtlc = false;
  else FtlcRuntime::call_stub = SharedRuntime::generate_ftlc_call_stub(FtlcRuntime::resume_stub);
}

// Whether it is worth looking at. Going into the code costs a little, so it is to stay there for a while: loop, and by
// what the interpreter counted more than a few times, or call itself.
static bool may_compute(ciMethod* method) {
  bool loops = false;
  ciBytecodeStream str(method);
  while (str.next() != ciBytecodeStream::EOBC()) {
    const Bytecodes::Code c = str.cur_bc();
    if ((c >= Bytecodes::_ifeq && c <= Bytecodes::_goto) || c == Bytecodes::_ifnull || c == Bytecodes::_ifnonnull) {
      loops |= str.get_dest() <= str.cur_bci();
    } else if (c == Bytecodes::_invokestatic || c == Bytecodes::_invokespecial || c == Bytecodes::_invokevirtual) {
      bool will_link;
      ciSignature* signature;
      if (str.get_method(will_link, &signature) == method) return true;
    }
  }
  if (!loops) return false;
  const int least_turns = 8;
  VM_ENTRY_MARK;
  Method* const m = method->get_Method();
  const int calls = m->invocation_count(), turns = m->backedge_count();
  return calls <= 0 || turns / calls >= least_turns;
}

bool FtlcCompiler::compile(ciEnv* env, ciMethod* method) {
  if (!UseFtlc || !FtlcLibrary::is_loaded()) return false;
  if (method->is_native() || method->is_synchronized() || method->is_static_initializer()) return false;
  // Whoever debugs expects to find locals in frames.
  if (env->should_retain_local_variables() || env->jvmti_can_post_on_exceptions()) return false;
  ResourceMark rm;
  if (!may_compute(method)) return false;
  Method* const m = method->get_Method();
  if (FtlcRuntime::times_given_up(m) >= 2) return false;
  FtlcCode* const code = new FtlcCode();
  code->method = m, code->calls = 0, code->next = nullptr;
  FtlcUnit unit(env, code);
  FtlcTranslator& translator = *new FtlcTranslator(&unit, nullptr, method, 0, false);
  elapsedTimer translating;
  translating.start();
  const bool translated = translator.run();
  translating.stop();
  if (!translated) {
    if (PrintFtlc) {
      ttyLocker ttyl;
      tty->print("ftlc  -  %5.2f ms ", translating.seconds() * 1000);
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
  if (PrintFtlcSource) {
    ttyLocker ttyl;
    method->print_short_name(tty);
    tty->cr();
    print_instructions(tty, unit.ins);
  }
  elapsedTimer timer;
  timer.start();
  FtlcJitCode made;
  const bool ok = FtlcLibrary::compile(unit.ins.adr_at(0), unit.ins.length(), UseAVX >= 2, (int)FtlcLevel, &made);
  timer.stop();
  if (!ok) {
    if (PrintFtlc) {
      ttyLocker ttyl;
      tty->print("ftlc  FAIL  ");
      method->print_short_name(tty);
      tty->print_cr("  %s", made.error != nullptr ? made.error : "");
    }
    FtlcLibrary::free(&made);
    return false;
  }
  const size_t size = made.size;
  if (PrintFtlcSource) {
    // For objdump -b binary -m i386:x86-64 -D.
    ttyLocker ttyl;
    tty->print("code, from %lu: ", made.entry);
    for (size_t i = 0; i < size; i++) tty->print("%02x", made.code[i]);
    tty->cr();
  }
  const address entry = place(made);
  FtlcLibrary::free(&made);
  if (entry == nullptr) return false;
  bool installed;
  {
    VM_ENTRY_MARK;
    methodHandle h(THREAD, method->get_Method());
    installed = AdapterHandlerLibrary::create_ftlc_wrapper(h, entry, env->task()->compile_id());
  }
  if (!installed) return false;
  env->task()->mark_success();
  if (PrintFtlc) {
    ttyLocker ttyl;
    tty->print("ftlc %5.2f + %.2f ms ", timer.seconds() * 1000, translating.seconds() * 1000);
    method->print_short_name(tty);
    tty->print_cr("  %d bytes from %d instructions", (int)size, unit.ins.length());
  }
  return true;
}

#else // INCLUDE_FTLC

void FtlcFrames::oops_do(JavaThread*, OopClosure*) {}
const FtlcActivation* FtlcFrames::activation(const JavaThread*, const frame&) { return nullptr; }
const FtlcActivation* FtlcFrames::caller(const FtlcActivation*) { return nullptr; }
bool FtlcFrames::all_left(const JavaThread*, const frame&) { return false; }
bool FtlcCompiler::frames_are_watched() { return false; }
void FtlcCompiler::initialize() {}
bool FtlcCompiler::compile(ciEnv*, ciMethod*) { return false; }

#endif // INCLUDE_FTLC
