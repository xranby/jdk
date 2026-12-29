// From ftlc, where it is src/jit/jit.h, under the MIT license.
// Copyright (c) 2026 Rysana, Inc.

// FTLC's optimizer and code generator as a library for a program that makes code while it runs: libftlcjit.so. It is
// given instructions, not C, and gives back machine code for x86-64 that runs wherever it is copied to. This header is
// all the two share, and is plain C.
#pragma once

#ifdef __cplusplus
extern "C" {
#endif

enum { ftlc_jit_version = 2 };

// What values and variables are. An address is an i64.
enum FtlcJitType { ftlc_none, ftlc_i32, ftlc_i64, ftlc_f32, ftlc_f64 };

// A function is an ftlc_function and what follows it, up to the next. The value an instruction makes is known by the
// instruction's place counted from its ftlc_function, which is 0. What follows a jump, a return or a switch without a
// label is left out. Integers wrap; a division is not to be by zero, nor to overflow.
enum FtlcJitOp {
    ftlc_function,     // a: its number, type: what it returns, flag: 1 if it is what the caller gets
    ftlc_param,        // type, imm: which: 0 and up
    ftlc_get,          // a: variable, type. Variables have numbers from 0 and are 0 at first
    ftlc_set,          // a: variable, b: value
    ftlc_area,         // a: number, imm: bytes. Memory of the function's own; the value is its address
    ftlc_const,        // type, imm: the value, or its bits
    ftlc_load,         // type, a: address, imm: offset, size: 1, 2, 4 or 8, flag: 1 to extend the sign
    ftlc_load_volatile,// a: address, imm: offset; 8 bytes
    ftlc_store,        // a: address, b: value, imm: offset, size
    ftlc_add, ftlc_sub, ftlc_mul, ftlc_div,   // a, b: of one type, as is the result
    ftlc_rem, ftlc_and, ftlc_or, ftlc_xor,    // of integers
    ftlc_shl, ftlc_sar, ftlc_shr,             // a by b, below the bits a has
    ftlc_neg, ftlc_abs, ftlc_sqrt,            // a, of a float
    ftlc_eq, ftlc_ne, ftlc_lt, ftlc_le, ftlc_gt, ftlc_ge, ftlc_ult, ftlc_uge,  // a, b: gives an i32, 0 or 1
    ftlc_sext, ftlc_zext, ftlc_trunc,         // a: i32 to i64, and back
    ftlc_sext8, ftlc_zext8, ftlc_sext16, ftlc_zext16,  // a: the low bits of an i32
    ftlc_itof, ftlc_ftoi,                     // a, type: what to. Out of range there is no telling
    ftlc_ftof,                                // a: f32 to f64, or back
    ftlc_select,       // a: condition, an i32, b: if it is not 0, c: if it is
    ftlc_arg,          // a: value, for the next call
    ftlc_call,         // imm: address, b: how many ftlc_args came before, type: what it returns. The system's convention
    ftlc_call_own,     // a: the number of a function here, b, type
    ftlc_label,        // a: number, flag: 1 if it is seldom reached
    ftlc_jump,         // a: label
    ftlc_branch,       // a: condition, b: label to go to if it is not 0
    ftlc_switch,       // a: value, an i32, b: label if it is none of the ftlc_cases that follow
    ftlc_case,         // imm: value, a: label
    ftlc_ret,          // a: value, or -1
    ftlc_op_count
};

struct FtlcJitIns {
    unsigned char op, type, size, flag;
    int a, b, c;
    long long imm;
};

struct FtlcJitCode {
    unsigned char* code;        // code and constants: to be copied to where it runs, at a multiple of 64
    unsigned long size, entry;  // entry: where in it the function with flag 1 starts
    unsigned* moves;            // where in it are addresses of 8 bytes that its own is to be added to
    unsigned long move_count;
    char* error;                // or null
};

// Returns 1, or 0 with nothing but an error. May be called from many threads at once, and needs 256 KB of stack.
// avx2: whether the code may use what processors have since 2013. level: 0 to have code soon, 1 for good code within a
// function, 3 for the best, with calls inlined. Keeps no memory of what it did but what it reuses.
int ftlc_jit_compile(const struct FtlcJitIns* ins, long count, int avx2, int level, struct FtlcJitCode* out);
void ftlc_jit_free(struct FtlcJitCode* out);
// For the caller to compare with its own ftlc_jit_version before anything else.
int ftlc_jit_interface(void);

#ifdef __cplusplus
}
#endif
