#!/usr/bin/env python3
# Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
"""Random loop programs: every derived loop bound is compared with executions.

    fuzz_bounds.py TOOL INCLUDE [--checker CHECKER] [--seed S] [--files N] [--functions M]
                   [--keep DIR] [-- clang flags...]

Each generated file holds M functions over `int` (or `unsigned`) parameters with small
declared ranges; their loops are drawn from shapes the analysis is meant to bound
(counters, steps, halving, doubling, reset of an inner counter, early exits) and from
arbitrary combinations of tests and updates, most of which have no bound or do not
terminate. The same file is

- analysed by the tool (report: a bound per loop, counted in executions of the body per
  entry of the loop), and
- compiled with -DRUN, which instruments every loop with a counter and runs every
  function on all the inputs of its ranges (or a sample with the corners).

A loop whose observed count exceeds its derived bound is a **violation** (exit status 1).
Runs are cut after a number of iterations (a count above the cut is still a valid
observation of a prefix). In the `int` functions the run uses 64-bit variables and a run
in which a value leaves the range of `int` is discarded: the analysis assumes that signed
overflow does not happen. In the `unsigned` functions the run uses 32-bit unsigned
variables, whose wrap-around the analysis must account for. With --narrow, every function is over one of
`signed char`, `unsigned char`, `short`, `unsigned short` instead, run with that type (its conversions wrap).
With --updates, expressions contain updates (`v = w++`, `while (v--)`). With --memory, tests read values that change
while the loop runs (an array, a volatile variable, a call): the error of version 1.0 found on 2026-12-30.

With --checker, the certificates of the file are also emitted and checked: a rejected
certificate is reported (a generator defect, not an unsound bound) and fails the test.
The invariants and variants that the report exports for ACSL (scripts/acsl_export.py)
are compiled into the run as checks at the start of every loop body: a false invariant, a
negative variant or one that does not decrease fails the test.
The mini-C export of each certified function (`--opt=minic`, the trusted part of a
validated certificate) is tested too: an interpreter of mini-C, written here from the Lean
definition, must count the same loop iterations as the compiled C on the same inputs.
"""
import argparse
import json
import os
import random
import re
import subprocess
import sys
import tempfile

HEADER = r"""
#include <crosscheck/attributes.hpp>
#ifdef RUN
#include <csetjmp>
#include <cstdio>
static std::jmp_buf env;
static long cnt[64], mx[64], steps;
#define CAP 3000
#define ENTER(k) cnt[k] = 0;
static long ccfail[64][2], ccrun[64][2];
static long long ccprev[64];
#include CHECKS
#define BODY(k) if (++cnt[k] > mx[k]) mx[k] = cnt[k]; if (cnt[k] > CAP || ++steps > 200000) std::longjmp(env, 1); CINV_##k CVAR_##k
// a loop whose test has an update: its invariants hold before the test, not at the start of the body
#define HEAD(k) ({ CINV_##k 1; }) &&
#define BODYU(k) if (++cnt[k] > mx[k]) mx[k] = cnt[k]; if (cnt[k] > CAP || ++steps > 200000) std::longjmp(env, 1);
#define CHK(v) if ((v) > 2147483647LL || (v) < -2147483648LL) std::longjmp(env, 2);
typedef long long I;
#else
#define ENTER(k)
#define BODY(k)
#define HEAD(k)
#define BODYU(k)
#define CHK(v)
typedef int I;
#endif
typedef unsigned U;
// a call that a test may skip (--jumps): its cost is counted
CROSSCHECK_COST(50) int tick();
#ifdef RUN
static long tk, worst[8];
static unsigned tseed;
int tick() { ++tk; tseed = tseed * 1103515245u + 12345u; return (int)((tseed >> 16) & 7); }
#endif
// memory that changes while a loop runs (--memory)
#define MEMORY(T, N) extern T mem_##N[4]; extern volatile T reg_##N; T get_##N();
MEMORY(I, I) MEMORY(U, U) MEMORY(signed char, signed_char) MEMORY(unsigned char, unsigned_char)
MEMORY(short, short) MEMORY(unsigned short, unsigned_short)
#ifdef RUN
static unsigned ticks_;
#define MEMDEF(T, N) T mem_##N[4] = {3, 7, 0, 12}; volatile T reg_##N = 5; \
  T get_##N() { ticks_ = ticks_ * 1103515245u + 12345u; reg_##N = (T)((ticks_ >> 20) & 63); return (T)((ticks_ >> 16) & 63); }
MEMDEF(I, I) MEMDEF(U, U) MEMDEF(signed char, signed_char) MEMDEF(unsigned char, unsigned_char)
MEMDEF(short, short) MEMDEF(unsigned short, unsigned_short)
#endif
"""


class Gen:
    def __init__(self, rng, narrow=False, updates=False, memory=False, jumps=False):
        self.jumps = jumps
        self.rng = rng
        self.memory = memory
        self.updates = updates
        self.narrow = narrow
        self.lines = []
        self.loops = []  # (function, loop id within the function, line)
        self.funcs = []  # (name, [(lo, hi)], nloops, signed)

    def emit(self, text):
        self.lines.append(text)
        return len(self.lines) + HEADER.count("\n")

    # --- one function -------------------------------------------------------------
    def function(self, idx):
        r = self.rng
        self.signed = r.random() < 0.75
        # Nearly half of the signed functions stay inside the mini-C fragment (no
        # disequality, few inputs), so that the export is compared with the C.
        self.plain = self.signed and r.random() < 0.45
        self.T = "I" if self.signed else "U"
        self.shifts = not self.signed
        if self.narrow:  # the run has the type itself: no value is discarded
            self.T = r.choice(["signed char", "unsigned char", "unsigned char", "short", "unsigned short"])
            self.signed, self.shifts = False, self.T.startswith("unsigned")
        self.name = f"f{idx}"
        np = r.randint(1, 2) if self.plain else r.randint(1, 3)
        self.ranges = []
        params = []
        for i in range(np):
            lo = r.choice([0, 0, 1, 1, 2, -3]) if self.signed or (self.narrow and not self.shifts) else r.choice([0, 0, 1, 2])
            hi = lo + (r.choice([3, 8, 20, 40]) if self.plain else r.choice([3, 8, 20, 40, 100, 1000]))
            if self.narrow and "char" in self.T:
                hi = min(hi, 100)
            self.ranges.append((lo, hi))
            params.append(f"CROSSCHECK_RANGE({lo}, {hi}) {self.T} p{i}")
        self.vars = [f"p{i}" for i in range(np)]
        self.nloops = 0
        self.emit(f"CROSSCHECK_REALTIME {self.T} {self.name}({', '.join(params)}) {{")
        nl = r.randint(1, 3)
        for i in range(nl):
            init = r.choice([str(r.randint(0, 3)), r.choice(self.vars)])
            self.emit(f"  {self.T} l{i} = {init};")
        self.vars += [f"l{i}" for i in range(nl)]
        self.emit(f"  {self.T} acc = 0;")
        for _ in range(r.randint(1, 2)):
            self.loop(1, "  ")
        self.emit("  return acc;")
        self.emit("}")
        self.funcs.append((self.name, self.ranges, self.nloops, self.signed))

    def const(self):
        return self.rng.choice([0, 1, 1, 2, 3, 5, 10, 16, 50])

    def cell(self):
        """A value read again at every evaluation (--memory): an element of a global array that the
        loops write, a volatile variable, or the result of a call; each may change between two
        tests of a loop."""
        r = self.rng
        i = r.choice([str(r.randint(0, 3)), f"({r.choice(self.vars)} & 3)"])
        t = self.T.replace(" ", "_")
        return r.choice([f"mem_{t}[{i}]", f"mem_{t}[{i}]", f"reg_{t}", f"get_{t}()"])

    def operand(self):
        if self.memory and self.rng.random() < 0.35:
            return self.cell()
        return self.rng.choice(self.vars) if self.rng.random() < 0.6 else str(self.const())

    def inside(self, not_in=()):
        """An update used as a value, of a variable outside `not_in` (no other unsequenced use of
        it: the C must be defined), and that variable; None if there is none."""
        r = self.rng
        vs = [v for v in self.vars if v not in not_in]
        if not vs:
            return None
        v = r.choice(vs)
        k = r.random()
        if k < 0.6:
            return r.choice([f"{v}++", f"{v}--", f"++{v}", f"--{v}"]), v
        ws = [w for w in self.vars if w not in not_in and w != v]
        e = f"{r.choice(ws)} {r.choice(['+', '-'])} {r.choice([1, 2])}" if ws else str(self.const())
        return (f"({v} = {e})" if k < 0.85 else f"({v} {r.choice(['+=', '-='])} {r.choice([1, 2])})"), v

    def update_inside(self):
        """A statement with updates inside its expression (--updates): moved before it, or behind a
        condition (`minic::movableUpdates`)."""
        r = self.rng
        v = r.choice(self.vars)
        i = self.inside((v,))
        if not i:
            return None
        e, w = i
        chk = f" CHK({v}) CHK({w})" if self.signed else ""
        k = r.random()
        if k < 0.3:
            return f"{v} = {e} {r.choice(['+', '-'])} {r.choice([0, 1, 2])};{chk}"
        if k < 0.5:    # read again by the branches, after the update
            return f"{v} = {e} {r.choice(['<', '>', '<=', '>='])} {self.const()} ? {w} : {r.choice([w, str(self.const())])};{chk}"
        if k < 0.7:    # may not run
            return f"{v} = {v} {r.choice(['<', '>'])} {self.const()} ? {e} : {r.choice([w, str(self.const())])};{chk}"
        if k < 0.85:
            return f"if ({v} {r.choice(['<', '>'])} {self.const()} {r.choice(['&&', '||'])} {e} > {self.const()}) {{ {self.update()} }} else {{ {self.update()} }}{chk}"
        return f"if ({e} {r.choice(['<', '>', '<=', '>='])} {r.choice([v, str(self.const())])} {r.choice(['', '&& ' + w + ' > 0 '])}) {{ {self.update()} }}{chk}"

    def cond(self):
        r = self.rng
        if self.updates and r.random() < 0.3 and (i := self.inside()):
            e, w = i
            o = r.choice([x for x in self.vars if x != w and not e.startswith("(")] + [str(self.const())])
            c = r.choice([f"{e} {r.choice(['<', '<=', '>', '>='])} {o}"] * 3 + [e])
            if r.random() < 0.2:
                c = f"{r.choice(self.vars)} {r.choice(['<', '>'])} {self.const()} {r.choice(['&&', '&&', '||'])} {c}"
            return c
        ops = ['<', '<=', '>', '>=', '<', '>'] + ([] if self.plain else ['!='])
        c = f"{r.choice(self.vars)} {r.choice(ops)} {self.operand()}"
        if r.random() < 0.2:
            c += f" && {r.choice(self.vars)} {r.choice(['<', '>', '<=', '>='])} {self.operand()}"
        return c

    def update(self, v=None):
        r = self.rng
        if self.memory and v is None and r.random() < 0.3:
            t = self.T.replace(" ", "_")
            c = r.choice([f"mem_{t}[{r.randint(0, 3)}]", f"mem_{t}[({r.choice(self.vars)} & 3)]"])
            # (within the type: the run computes signed values in a wider one)
            return f"{c} = ({c} {r.choice(['+', '-'])} {r.choice([1, 1, 2])}) & 63;" if r.random() < 0.7 else f"{c} = {r.choice(self.vars)} & 63;"
        if self.updates and v is None and r.random() < 0.4 and (u := self.update_inside()):
            return u
        v = v or r.choice(self.vars)
        k = r.random()
        chk = f" CHK({v})" if self.signed else ""
        if self.plain and 0.55 <= k < 0.62:
            k = 0.5  # (a signed shift is written as a division below anyway)
        if k < 0.25:
            return f"{v} += {r.choice([1, 1, 1, 2, 3])};{chk}"
        if k < 0.45:
            return f"{v} -= {r.choice([1, 1, 1, 2, 3])};{chk}"
        if k < 0.55:
            return f"{v} = {v} / {r.choice([2, 2, 3, 4, 10])};"
        if k < 0.62:
            return f"{v} >>= {r.choice([1, 1, 2])};" if self.shifts else f"{v} = {v} / 2;"
        if k < 0.72:
            return f"{v} = {v} * {r.choice([2, 2, 3])};{chk}"
        if k < 0.78:
            return f"{v} <<= 1;{chk}" if self.shifts else f"{v} = {v} * 2;{chk}"
        if k < 0.88:
            return f"{v} = {self.operand()};"
        w = r.choice(self.vars)
        return f"{v} = {w} {r.choice(['+', '-'])} {r.choice([1, 1, 2])};{chk}"

    def body(self, depth, ind, v=None):
        r = self.rng
        for _ in range(r.randint(0, 2)):
            k = r.random()
            if self.jumps and r.random() < 0.4:
                if r.random() < 0.4:
                    self.emit(f"{ind}if ({self.cond()}) continue;")
                else:   # a call behind `&&` or `||`, with an `else`
                    a, b = f"{r.choice(self.vars)} {r.choice(['<', '>'])} {self.const()}", f"tick() {r.choice(['<', '>'])} {r.choice(['2', '5', 'tick()'])}"
                    c = r.choice([f"{a} && {b}", f"{a} || {b}", f"!({a} && {b})", f"({a} || {b}) && {r.choice(self.vars)} > 1", f"{a} && ({r.choice(self.vars)} > 2 || {b})"])
                    self.emit(f"{ind}if ({c}) {{ {self.update()} }} else {{ {self.update()} }}")
            elif k < 0.45:
                self.emit(f"{ind}{self.update()}")
            elif k < 0.8:
                self.emit(f"{ind}if ({self.cond()}) {{ {self.update()} }} else {{ {self.update()} }}")
            elif k < 0.9:
                # also in the plain functions: the export writes `break` with a flag
                self.emit(f"{ind}if ({self.cond()}) break;")
            elif depth < 2 and self.nloops < 7:
                self.loop(depth + 1, ind)
        self.emit(f"{ind}acc += 1;")

    def loop(self, depth, ind):
        r = self.rng
        k = self.nloops
        self.nloops += 1
        v = r.choice(self.vars)
        w = r.choice([x for x in self.vars if x != v] or [v])
        chk = f" CHK({v})" if self.signed else ""
        shape = r.random()
        moved = None
        if self.memory and r.random() < 0.3:
            # a counter compared with a value that moves while the loop runs, and may step past it
            c = self.cell().replace(v, "3")
            if c.startswith("mem_"):
                moved = f"{c} = ({c} {r.choice(['-', '-', '+'])} {r.choice([1, 1, 2, 3])}) & 63;"
            up = r.random() < 0.7
            head = f"for ({v} = {r.choice(['0', '0', '1']) if up else r.choice(['60', '100'])}; {v} {r.choice(['!=', '!=', '<' if up else '>'])} {c}; {v} {'+=' if up else '-='} 1)"
            tail = None
        elif shape < 0.18:    # counter up to a limit
            head = f"for ({v} = {r.choice(['0', '1', w])}; {v} {r.choice(['<', '<='] if self.plain else ['<', '<=', '!='])} {self.operand()}; {v} += {r.choice([1, 1, 2, 3])})"
            tail = None
        elif shape < 0.32:  # counter down
            head = f"while ({v} {r.choice(['>', '>='] if self.plain else ['>', '>=', '!='])} {r.choice(['0', '1', w])})"
            tail = f"{v} -= {r.choice([1, 1, 2, 3])};{chk}"
        elif shape < 0.44:  # halving
            head = f"while ({v} {r.choice(['>', '>='])} {r.choice(['0', '1', '2'])})"
            tail = f"{v} = {v} / {r.choice([2, 2, 3, 4, 10])};" if r.random() < 0.6 or not self.shifts else f"{v} >>= {r.choice([1, 2])};"
        elif shape < 0.54:  # doubling
            head = f"for ({v} = {r.choice(['1', '1', '0', '2'])}; {v} {r.choice(['<', '<='])} {w}; {v} = {v} * {r.choice([2, 2, 3])})"
            tail = None
        elif shape < 0.66:  # inner counter reset
            head = f"while ({v} {r.choice(['<', '>'])} {self.operand()})"
            up = r.choice([f"{w} += 1;", f"{w} -= 1;"])
            adv = r.choice([f"{v} += 1;", f"{v} -= 1;", f"{v} = {v} / 2;"])
            tail = f"if ({w} {r.choice(['<', '>'])} {self.operand()}) {{ {up} }} else {{ {w} = {self.operand()}; {adv} }}"
        else:               # arbitrary
            head = f"while ({self.cond()})"
            tail = self.update()
        g, body = self.fid_base() + k, "BODY"
        if head.startswith("while") and re.search(r"\+\+|--|[^<>=!]=[^=]", head):
            head, body = f"while (HEAD({g}) ({head[len('while ('):-1]}))", "BODYU"
        end = "}"
        if self.jumps and head.startswith("while") and body == "BODY" and r.random() < 0.6:
            # a `do` loop, its test sometimes with an update (the invariants are not checked: they
            # are those of the test)
            c = f"{r.choice(['--', '++', '--'])}{v} {r.choice(['>', '>', '<'])} {w if w != v else '0'}" if r.random() < 0.3 else head[len("while ("):-1]
            head, body, end = "do", "BODYU", f"}} while ({c});"
        line = self.emit(f"{ind}ENTER({g}) {head} {{ {body}({g})")
        self.loops.append((self.name, k, line))
        if moved:
            self.emit(f"{ind}  {moved}")
        self.body(depth, ind + "  ", v)
        if tail:
            self.emit(f"{ind}  {tail}")
        self.emit(f"{ind}{end}")

    def fid_base(self):
        return 8 * len(self.funcs)

    # --- the file -----------------------------------------------------------------
    def source(self):
        main = ["#ifdef RUN", "int main() {"]
        for fi, (name, ranges, nloops, signed) in enumerate(self.funcs):
            total = 1
            for lo, hi in ranges:
                total *= hi - lo + 1
            T = "I" if signed else "U"
            args = ", ".join(f"({T})a{i}" for i in range(len(ranges)))
            main.append("  {")
            main.append("    long best[8] = {0}; long over = 0, cut = 0, runs = 0;")
            if total <= 4000:
                for i, (lo, hi) in enumerate(ranges):
                    main.append(f"    for (long a{i} = {lo}; a{i} <= {hi}; ++a{i})")
                main.append("    {")
            else:
                main.append("    unsigned long long seed = 88172645463325252ULL;")
                main.append("    for (int t = 0; t < 4000; ++t) {")
                for i, (lo, hi) in enumerate(ranges):
                    span = hi - lo + 1
                    main.append("      seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;")
                    main.append(f"      long a{i} = (t % 16 < 4) ? ((t >> {i}) & 1 ? {hi} : {lo}) : {lo} + (long)(seed % {span});")
            main.append(f"      for (int k = 0; k < 8; ++k) mx[{8 * fi} + k] = ccrun[{8 * fi} + k][0] = ccrun[{8 * fi} + k][1] = 0;")
            main.append("      steps = 0; tk = 0; ++runs;")
            main.append("      int why = setjmp(env);")
            main.append(f"      if (why == 0) {name}({args});")
            main.append("      if (why == 2) { ++over; continue; }")
            main.append("      if (why == 1) ++cut;")
            main.append(f"      if (50 * tk + steps > worst[{fi}]) worst[{fi}] = 50 * tk + steps;")
            main.append(f"      for (int k = 0; k < 8; ++k) if (mx[{8 * fi} + k] > best[k]) best[k] = mx[{8 * fi} + k];")
            main.append(f"      for (int k = 0; k < 8; ++k) {{ ccfail[{8 * fi} + k][0] += ccrun[{8 * fi} + k][0]; ccfail[{8 * fi} + k][1] += ccrun[{8 * fi} + k][1]; }}")
            main.append("    }")
            main.append(f'    std::printf("{name} %ld %ld %ld", runs, over, cut);')
            main.append(f'    for (int k = 0; k < {nloops}; ++k) std::printf(" %ld", best[k]);')
            main.append('    std::printf("\\n");')
            main.append(f'    std::printf("#{name} %ld\\n", worst[{fi}]);')
            main.append(f'    std::printf("@{name}");')
            main.append(f'    for (int k = 0; k < {nloops}; ++k) std::printf(" %ld %ld", ccfail[{8 * fi} + k][0], ccfail[{8 * fi} + k][1]);')
            main.append('    std::printf("\\n");')
            main.append("  }")
        main += ["  return 0;", "}", "#endif"]
        return HEADER + "\n".join(self.lines) + "\n" + "\n".join(main) + "\n"


# --- mini-C: an interpreter of the exported source (formalization/.../MiniCCore.lean) -----

class Unknown(Exception):
    """The run met a value or a test that mini-C does not model (`other`)."""


class Cut(Exception):
    pass


class Overflow(Exception):
    pass


class MiniC:
    CAP, STEPS = 3000, 200000  # as in HEADER

    def __init__(self, source):
        self.src = source
        self.order = []
        self.number(source)

    def number(self, s):
        k = s["s"]
        if k in ("while", "for"):
            s["_id"] = len(self.order)
            self.order.append(s)
        for key in ("init", "a", "b", "body", "inc"):
            if isinstance(s.get(key), dict) and "s" in s[key]:
                self.number(s[key])
        for c in s.get("ss", []):
            self.number(c)

    def exp(self, e, st):
        k = e["e"]
        if k == "var":
            return st.get(e["x"], 0)
        if k == "lit":
            return e["k"]
        if k == "neg":
            return -self.exp(e["a"], st)
        if k == "other":
            raise Unknown()
        a, b = self.exp(e["a"], st), self.exp(e["b"], st)
        return a + b if k == "add" else a - b if k == "sub" else a * b

    def cond(self, c, st):
        k = c["c"]
        if k == "other":
            raise Unknown()
        if k == "not":
            return not self.cond(c["a"], st)
        if k == "and":
            return self.cond(c["a"], st) and self.cond(c["b"], st)
        if k == "or":
            return self.cond(c["a"], st) or self.cond(c["b"], st)
        a, b = self.exp(c["a"], st), self.exp(c["b"], st)
        return {"<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b}[c["op"]]

    def run(self, st):
        """Largest number of body executions per entry of each loop, in source order."""
        self.mx = [0] * len(self.order)
        self.steps = 0
        try:
            self.stmt(self.src, st)
        except Cut:
            pass
        return self.mx

    def stmt(self, s, st):
        k = s["s"]
        if k == "skip" or k == "cost":
            return
        if k == "assign":
            v = self.exp(s["e"], st)
            if v > 2**31 - 1 or v < -2**31:
                raise Overflow()
            st[s["x"]] = v
        elif k == "assignU":
            # In range: the value; otherwise C wraps and mini-C says nothing.
            v = self.exp(s["e"], st)
            if not s.get("lo", 0) <= v <= s["hi"]:
                raise Unknown()
            st[s["x"]] = v
        elif k == "div":
            # The C value is one of the values mini-C allows (`divFacts`) when y >= 0;
            # for a negative y mini-C says nothing of a quotient or a remainder.
            y, c = self.exp(s["y"], st), s["c"]
            if y < 0 and s["op"] not in ("sdiv", "srem"):
                raise Unknown()
            if "old" in s:
                st[s["old"]] = y
            q = abs(y) // c * (1 if y >= 0 else -1)  # towards zero, as C
            st[s["x"]] = q if s["op"] in ("div", "sdiv") else y - c * q if s["op"] in ("rem", "srem") else y & c
        elif k == "seq":
            for c in s["ss"]:
                self.stmt(c, st)
        elif k == "if":
            self.stmt(s["a"] if self.cond(s["c"], st) else s["b"], st)
        elif k in ("while", "for"):
            if k == "for":
                self.stmt(s["init"], st)
            n = 0
            while all(self.cond(c, st) for c in s["cs"]):
                n += 1
                if n > self.mx[s["_id"]]:
                    self.mx[s["_id"]] = n
                self.steps += 1 if n <= self.CAP else 0
                if n > self.CAP or self.steps > self.STEPS:
                    raise Cut()
                self.stmt(s["body"], st)
                if k == "for":
                    self.stmt(s["inc"], st)
        else:
            raise Unknown()


class MiniCJ(MiniC):
    """The direct meaning of mini-C with jumps (`MiniC.JExec` in MiniCJump.lean):
    `break`, `continue` and `return` end the statement with that outcome; a loop stops at
    a `break` of its body, runs its increment after a normal end or a `continue`. A
    `switch` enters an unknown group: Unknown."""

    def number(self, s):
        k = s.get("j")
        if k is None:
            return MiniC.number(self, s)
        if k in ("loop", "do"):
            s["_id"] = len(self.order)
            self.order.append(s)
        for key in ("a", "b", "body"):
            if isinstance(s.get(key), dict):
                self.number(s[key])
        for c in s.get("js", []):
            self.number(c)

    def stmt(self, s, st):
        k = s.get("j")
        if k is None:
            MiniC.stmt(self, s, st)
            return "normal"
        if k == "basic":
            MiniC.stmt(self, s["s"], st)
            return "normal"
        if k == "seq":
            for c in s["js"]:
                o = self.stmt(c, st)
                if o != "normal":
                    return o
            return "normal"
        if k == "if":
            return self.stmt(s["a"] if self.cond(s["c"], st) else s["b"], st)
        if k == "break":
            # weight 0: the part of a loop's test that the export writes in its body (`splitTest`)
            return "brk" if s.get("w", 0) else "test"
        if k == "continue":
            return "cont"
        if k == "return":
            MiniC.stmt(self, s["s"], st)
            return "ret"
        if k == "loop":
            n = 0
            while all(self.cond(c, st) for c in s["cs"]):
                n += 1
                before = self.mx[s["_id"]]
                if n > self.mx[s["_id"]]:
                    self.mx[s["_id"]] = n
                self.steps += 1 if n <= self.CAP else 0
                if n > self.CAP or self.steps > self.STEPS:
                    raise Cut()
                o = self.stmt(s["body"], st)
                if o == "test":  # not an iteration of the C loop
                    self.mx[s["_id"]] = before
                    break
                if o == "brk":
                    break
                if o == "ret":
                    return "ret"
                if "inc" in s:
                    MiniC.stmt(self, s["inc"], st)
            return "normal"
        if k == "do":
            n = 0
            while True:
                n += 1
                if n > self.mx[s["_id"]]:
                    self.mx[s["_id"]] = n
                self.steps += 1 if n <= self.CAP else 0
                if n > self.CAP or self.steps > self.STEPS:
                    raise Cut()
                o = self.stmt(s["body"], st)
                if o == "brk":
                    break
                if o == "ret":
                    return "ret"
                if not all(self.cond(c, st) for c in s["cs"]):
                    break
            return "normal"
        raise Unknown()


def minic_counts(fn, variables, ranges, seconds=3.0):
    """Counts of the mini-C source over all inputs of the ranges, as the C harness computes
    them; None if the source has unknowns on some run or the time is over."""
    import itertools
    import time
    name = fn["name"]
    try:
        # (a name may be there twice: once for each kind of certificate)
        params = [[x for x, v in enumerate(variables) if v == f"{name}::p{i}"] for i in range(len(ranges))]
        m = MiniCJ(fn["jsource"]["body"]) if "jsource" in fn else MiniC(fn["source"])
    except (KeyError, TypeError):
        return None
    best = [0] * len(m.order)
    end = time.monotonic() + seconds
    for vals in itertools.product(*[range(lo, hi + 1) for lo, hi in ranges]):
        if time.monotonic() > end:
            return None
        st = {x: v for xs, v in zip(params, vals) for x in xs}
        try:
            mx = m.run(st)
        except Unknown:
            return None
        except Overflow:
            continue
        best = [max(a, b) for a, b in zip(best, mx)]
    return best


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def main():
    argv = sys.argv[1:]
    flags = []
    if "--" in argv:
        i = argv.index("--")
        argv, flags = argv[:i], argv[i + 1:]
    ap = argparse.ArgumentParser()
    ap.add_argument("tool")
    ap.add_argument("include")
    ap.add_argument("--checker")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--files", type=int, default=5)
    ap.add_argument("--functions", type=int, default=8)
    ap.add_argument("--cxx", default="g++")
    ap.add_argument("--updates", action="store_true", help="updates inside expressions (`v = w++`, `while (v--)`)")
    ap.add_argument("--memory", action="store_true", help="loop tests that read memory, a volatile variable or a call")
    ap.add_argument("--narrow", action="store_true", help="functions over types narrower than int")
    ap.add_argument("--jumps", action="store_true",
                    help="do loops with break, continue and updates in their tests, calls that a test may skip; graph certificates")
    ap.add_argument("--keep", help="directory for the generated files (default: temporary)")
    a = ap.parse_args(argv)
    tmp = a.keep or tempfile.mkdtemp(prefix="fuzz-bounds-")
    os.makedirs(tmp, exist_ok=True)
    stats = dict(functions=0, loops=0, bounded=0, compared=0, tight=0, violations=0,
                 runs=0, discarded=0, certificates=0, rejected=0, timeouts=0,
                 minic_sources=0, minic_compared=0, minic_mismatches=0,
                 invariants=0, variants=0, annotation_failures=0, costs=0)
    if a.jumps:
        stats.update(graph_certificates=0, graph_numbers=0, graph_compared=0, graph_dos=0)
    failures = []
    for n in range(a.files):
        g = Gen(random.Random(a.seed * 100003 + n), a.narrow, a.updates, a.memory, a.jumps)
        for i in range(a.functions):
            g.function(i)
        src = os.path.join(tmp, f"fuzz_{a.seed}_{n}.cpp")
        with open(src, "w") as f:
            f.write(g.source())
        report = src[:-4] + ".report.json"
        certs = src[:-4] + ".cert.json"
        cmd = [a.tool, f"--report={report}"]
        if a.checker:
            cmd += [f"--opt=certificates={certs}", "--opt=minic"]
        graphs = src[:-4] + ".graph.json"
        if a.checker and a.jumps:
            cmd += [f"--opt=graph-certificates={graphs}", f"--opt=pot-certificates={src[:-4]}.pot.json"]
        try:
            r = run(cmd + [src, "--", "-std=c++20", f"-I{a.include}"] + flags, timeout=600)
        except subprocess.TimeoutExpired:
            stats["timeouts"] += 1
            continue
        if r.returncode > 1 or not os.path.exists(report):
            failures.append(f"{src}: the tool failed (status {r.returncode})")
            continue
        rep = json.load(open(report))
        bounds = {}  # (function, line) -> bound
        for fn in rep["functions"]:
            for lp in fn.get("loops", []):
                if lp.get("verified") and lp.get("bound") is not None:
                    bounds[(fn["name"], lp["line"])] = lp["bound"]
        # The exported ACSL annotations (invariants at the loop head, variant), executed:
        # each invariant must hold whenever a body starts, the variant must be
        # non-negative there and smaller than at the previous start.
        import re
        annot = {}
        for fn in rep["functions"]:
            for lp in fn.get("loops", []):
                annot[(fn["name"], lp["line"])] = (lp.get("invariants", []), lp.get("variant", ""))
        wide = lambda e: re.sub(r"\b[A-Za-z_]\w*\b", lambda m: f"((long long)({m.group(0)}))", e)
        gid = {}
        fbase = {name: 8 * i for i, (name, _, _, _) in enumerate(g.funcs)}
        defs = {k: ("", "") for k in range(64)}
        for name, k, line in g.loops:
            gid[(name, k)] = fbase[name] + k
            invs, var = annot.get((name, line), ([], ""))
            # a value read during the test has no name in the source: not checked
            known = lambda e: all(re.fullmatch(r"p\d|l\d|acc", x) for x in re.findall(r"[A-Za-z_]\w*", e))
            invs, var = [i for i in invs if known(i)], var if known(var) else ""
            head = body = ""
            if invs:
                stats["invariants"] += len(invs)
                head = f"if (!({' && '.join('(' + wide(i) + ')' for i in invs)})) ccrun[{fbase[name] + k}][0]++; "
            if var:
                stats["variants"] += 1
                g_ = fbase[name] + k
                body += (f"{{ long long v_ = {wide(var)}; if (v_ < 0 || (cnt[{g_}] > 1 && v_ >= ccprev[{g_}])) "
                         f"ccrun[{g_}][1]++; ccprev[{g_}] = v_; }}")
            defs[fbase[name] + k] = (head, body)
        checks = src[:-4] + ".checks.h"
        with open(checks, "w") as f:
            for k in range(64):
                f.write(f"#define CINV_{k} {defs[k][0]}\n#define CVAR_{k} {defs[k][1]}\n")
        exe = src[:-4] + ".run"
        c = run([a.cxx, "-O1", "-w", "-DRUN", f'-DCHECKS="{checks}"', f"-I{a.include}", "-std=c++20", "-o", exe, src])
        if c.returncode != 0:
            failures.append(f"{src}: does not compile: {c.stderr[:300]}")
            continue
        try:
            out = run([exe], timeout=600).stdout
        except subprocess.TimeoutExpired:
            stats["timeouts"] += 1
            continue
        observed, worst = {}, {}
        for line in out.splitlines():
            w = line.split()
            if w[0].startswith("#"):
                worst[w[0][1:]] = int(w[1])
                continue
            if w[0].startswith("@"):
                fails = [int(x) for x in w[1:]]
                for k in range(len(fails) // 2):
                    if fails[2 * k]:
                        stats["annotation_failures"] += 1
                        failures.append(f"{src}: {w[0][1:]} loop {k}: an exported invariant is false at a loop head ({fails[2 * k]} times)")
                    if fails[2 * k + 1]:
                        stats["annotation_failures"] += 1
                        failures.append(f"{src}: {w[0][1:]} loop {k}: the exported variant is negative or does not decrease ({fails[2 * k + 1]} times)")
                continue
            observed[w[0]] = [int(x) for x in w[1:]]
        for name, k, line in g.loops:
            stats["loops"] += 1
            if name not in observed:
                continue
            obs = observed[name][3 + k]
            b = bounds.get((name, line))
            if b is None:
                continue
            stats["bounded"] += 1
            stats["compared"] += 1
            if obs == b:
                stats["tight"] += 1
            if obs > b:
                stats["violations"] += 1
                failures.append(f"{src}:{line}: {name} loop {k}: bound {b}, observed {obs}")
        for name in observed:
            stats["functions"] += 1
            stats["runs"] += observed[name][0]
            stats["discarded"] += observed[name][1]
        for fn in rep["functions"]:  # the cost bound of a bounded function likewise
            if fn.get("wcet") is not None and fn["name"] in worst:
                stats["costs"] += 1
                if worst[fn["name"]] > fn["wcet"]:
                    stats["violations"] += 1
                    failures.append(f"{src}: {fn['name']}: cost bound {fn['wcet']}, a run costs {worst[fn['name']]}")
        if a.checker and os.path.exists(certs):
            # The mini-C export, interpreted, against the compiled C: same loop counts on
            # the same inputs (functions whose inputs the harness enumerates in full).
            doc = json.load(open(certs))
            ranges = {name: rg for name, rg, _, signed in g.funcs}
            for prog in doc.get("programs", []):
                for fn in prog["functions"]:
                    if ("source" not in fn and "jsource" not in fn) or fn["name"] not in ranges or fn["name"] not in observed:
                        continue
                    stats["minic_sources"] += 1
                    rg = ranges[fn["name"]]
                    total = 1
                    for lo, hi in rg:
                        total *= hi - lo + 1
                    # Not when a C run was discarded for an overflow: it may be in a variable
                    # that mini-C does not track, and the two sets of runs would differ.
                    if total > 4000 or observed[fn["name"]][1] > 0:
                        continue
                    got = minic_counts(fn, prog["variables"], rg)
                    if got is None:
                        continue
                    stats["minic_compared"] += 1
                    want = observed[fn["name"]][3:]
                    if got != want:
                        stats["minic_mismatches"] += 1
                        failures.append(f"{src}: {fn['name']}: mini-C loop counts {got}, compiled C {want}")
            ck = run([a.checker, certs]).stdout
            if a.jumps and os.path.exists(graphs):
                # Graph certificates: their sources likewise, and their numbers against the cost of the
                # runs (the calls at their cost, each body at 1: less than the cost model counts).
                ck += run([a.checker, graphs]).stdout
                for c in json.load(open(graphs))["certificates"]:
                    name, rg = c["function"], ranges.get(c["function"])
                    if rg is None or name not in observed:
                        continue
                    stats["graph_certificates"] += 1
                    if "numeric" in c:
                        stats["graph_numbers"] += 1
                        if worst[name] > c["numeric"]["bound"]:
                            stats["violations"] += 1
                            failures.append(f"{src}: {name}: graph bound {c['numeric']['bound']}, a run costs {worst[name]}")
                    total = 1
                    for lo, hi in rg:
                        total *= hi - lo + 1
                    if total > 4000 or observed[name][1] > 0:
                        continue
                    stats["graph_dos"] += '"do"' in json.dumps(c["jsource"])
                    got = minic_counts({"name": name, "jsource": c["jsource"]}, c["variables"], rg)
                    if got is None:
                        continue
                    stats["graph_compared"] += 1
                    if got != observed[name][3:]:
                        stats["minic_mismatches"] += 1
                        failures.append(f"{src}: {name}: graph source loop counts {got}, compiled C {observed[name][3:]}")
            for line in ck.splitlines():
                if line.startswith("ACCEPTED"):
                    stats["certificates"] += 1
                elif line.startswith("NOT VALIDATED"):
                    stats["rejected"] += 1
                    failures.append(f"{src}: {line}")
                elif line.startswith("REJECTED"):
                    stats["rejected"] += 1
                    failures.append(f"{src}: certificate rejected: {line}")
    print(json.dumps(stats))
    for f in failures:
        print("FAILURE", f)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
