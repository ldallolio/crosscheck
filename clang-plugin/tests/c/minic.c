/* Mini-C export (--opt=minic): functions named ok_* must be VALIDATED by the checker
   (their certificate's program is the lowering of their source); for the functions
   named no_* the exporter must not claim an exact translation (it refuses them or
   models the construct as an unknown value), so they must not be VALIDATED. */
#include <crosscheck/attributes.hpp>

int ok_sum(void) {
  int s = 0;
  for (int i = 0; i < 10; i++) s += i;
  return s;
}

int ok_nested(void) {
  int c = 0;
  for (int i = 0; i < 8; ++i)
    for (int j = i; j < 8; j++) c = c + 1;
  return c;
}

void ok_memory(int *a, int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 64);
  for (int i = 0; i < n; i++) a[i] = i * 2;
}

int ok_branches(int x) {
  CROSSCHECK_REQUIRE(x >= 0 && x <= 100);
  int k = 0;
  if (x > 3) k = 8; else k = 5;
  while (k > 0 && x >= 0) k -= 2;
  return k;
}

int ok_dead(void) {
  int i = 0;
  if (i > 5) { i = 9; while (i > 0) i--; }
  return i;
}

int ok_down(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 1000);
  int steps = 0;
  while (!(n <= 0)) { n = n - 3; steps++; }
  return steps;
}

/* unsigned counters: each store keeps its value only if it is in the variable's range
   (mini-C `assignU`); the checker proves the wrapping branches dead */
unsigned ok_unsigned(void) {
  unsigned s = 0;
  for (unsigned i = 0; i < 10u; i++) s = s + i;
  return s;
}
unsigned ok_unsigned_down(unsigned n) {
  CROSSCHECK_REQUIRE(n <= 1000u);
  unsigned k = 0;
  while (n > 0u) { n -= 1u; k++; }
  return k;
}
unsigned ok_unsigned_halve(unsigned n) {
  CROSSCHECK_REQUIRE(n <= 4096u);
  unsigned k = 0;
  while (n > 1u) { n >>= 1; k++; }
  return k;
}

/* types narrower than int: a store converts the value to the type, which keeps it when it lies within
   the type's limits and otherwise gives some value of the type (Lean StoreTy.within) */
int ok_unsigned_char(void) {
  int k = 0;
  for (unsigned char c = 0; c < 10; c++) k++;
  return k;
}

int ok_char(void) {
  int k = 0;
  for (signed char c = 0; c < 100; c++) k++;
  return k;
}

int ok_narrow_params(unsigned char n, short m) {
  int k = 0;
  for (unsigned short i = 0; i < n; i++) k++;
  while (m > 0) { m -= 3; k++; }
  return k;
}

int ok_narrow_call(int n) {
  return ok_narrow_params(n, n + 1) + ok_narrow_params(7, -1);
}

int ok_narrow_mask(unsigned short v) {
  unsigned char low = v & 0x0F, high = v >> 8;
  int k = 0;
  while (low > 0) { low--; k++; }
  while (high > 0) { high--; k++; }
  return k;
}

/* the value stored does not fit: some value of the type, at most 255 */
int ok_narrow_wraps(int n) {
  unsigned char c = n;
  int k = 0;
  while (c > 0) { c--; k++; }
  return k;
}

/* the address of the counter is taken: writes through p are not seen */
int no_alias(int *out) {
  int i;
  int *p = &i;
  for (i = 0; i < 10; i++) *out = *p;
  return i;
}

/* early exits: break, continue and return inside while and for loops are written with
   the flag variables of the certificate (?break<depth>, ?continue<depth>, ?return): a
   jump stores 1 into its flag, the loop test also requires the break and return flags to
   be 0, the increment of a for loop runs only if they are, and what follows a loop that
   may return runs only if it did not */
int ok_return_in_loop(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 50);
  for (int i = 0; i < n; i++)
    if (i > 20) return i;
  return 0;
}
int ok_break(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 100);
  int k = 0;
  for (int i = 0; i < n; i++) {
    if (i >= 40) break;
    k++;
  }
  return k;
}
int ok_break_while(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 100);
  int k = 0;
  while (n > 0) {
    n--;
    if (k >= 7) break;
    k++;
  }
  return k;
}
int ok_continue(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 30);
  int k = 0;
  for (int i = 0; i < n; i++) {
    if (i < 3) continue;
    k++;
  }
  return k;
}
/* a break of the inner loop only, then statements of the outer body */
int ok_break_nested(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 10);
  int s = 0;
  for (int i = 0; i < n; i++) {
    for (int j = 0; j < 8; j++) {
      if (j > i) break;
      s++;
    }
    s++;
  }
  return s;
}
/* a return in an inner loop leaves both loops; statements follow each loop */
int ok_return_nested(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 10);
  int s = 0;
  for (int i = 0; i < n; i++) {
    for (int j = 0; j < 4; j++) {
      if (s > 20) return s;
      s++;
    }
    s++;
  }
  s = s + 1;
  return s;
}
/* two loops of the same depth, one after the other: the same flag, cleared by each */
int ok_break_twice(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 20);
  int k = 0;
  for (int i = 0; i < n; i++) { if (i == 5) break; k++; }
  for (int i = 0; i < n; i++) { if (i == 9) break; k++; }
  return k;
}
/* break, continue and return in one loop */
int ok_all_exits(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 40);
  int k = 0;
  for (int i = 0; i < n; i++) {
    if (i == 2) continue;
    if (i == 30) break;
    if (k > 25) return -1;
    k++;
  }
  return k;
}
/* a loop without a test, left by break: not in the fragment (a certificate uses another
   kind of loop for a flag alone) */
int no_loop_without_test(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 20);
  int k = 0;
  for (int i = 0;; i++) {
    if (i >= n) break;
    k++;
  }
  return k;
}
/* do loops are not in the fragment */
int no_do_break(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 20);
  int k = 0;
  do {
    if (k >= n) break;
    k++;
  } while (k < 20);
  return k;
}
/* switch: the cost of the test, then each case group under an unknown test (the value is
   not compared with the labels); break ends its group; fall-through is the next group */
int ok_switch(int x) {
  CROSSCHECK_REQUIRE(x >= 0 && x <= 9);
  int k = 0;
  switch (x) {
    case 0: k = 1; break;
    case 1:
    case 2: k = 2;
    case 3: k = k + 3; break;
    default: k = 7;
  }
  return k;
}
/* in a loop: continue is the loop's, break the switch's; statements follow the switch */
int ok_switch_in_loop(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 20);
  int k = 0;
  for (int i = 0; i < n; i++) {
    switch (i) {
      case 1: k += 2; break;
      case 2: continue;
      default: k++;
    }
    k++;
  }
  return k;
}
/* return inside a switch, and a loop inside a case */
int ok_switch_return(int x) {
  CROSSCHECK_REQUIRE(x >= 0 && x <= 9);
  int k = 0;
  switch (x) {
    case 0: return 5;
    case 1: for (int i = 0; i < 4; i++) { if (i == x) break; k++; } break;
    default: if (x > 5) return 6; k = 3;
  }
  k = k + 1;
  return k;
}
/* a case label inside a nested statement (Duff's device): refused */
int no_switch_nested_label(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 3);
  int k = 0;
  switch (n) {
    case 0: if (k == 0) { case 1: k++; }
    default: k++;
  }
  return k;
}

/* returns in conditionals outside loops: the rest of the body goes into the branches */
int ok_early(int x) {
  CROSSCHECK_REQUIRE(x >= 0 && x <= 100);
  int k = 0;
  if (x < 10) return 1;
  for (int i = 0; i < 5; i++) k++;
  if (x > 50) { k = k + 2; return k; }
  return k + 1;
}

/* a division stored in its operand: mini-C `div` with a scratch variable for the old value */
int ok_halve(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 1000);
  int k = 0;
  while (n > 0) { n = n / 2; k++; }
  return k;
}

/* compound forms: n /= 10 and n >>= 1 (a shift is the quotient by 2^k) */
int ok_digits(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 99999);
  int d = 0;
  while (n > 0) { n /= 10; d++; }
  return d;
}
int ok_shift(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 4096);
  int k = 0;
  while (n > 1) { n >>= 1; k++; }
  return k;
}

/* quotient, remainder and mask of another variable, as loop limits */
int ok_quarter(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 400);
  int q = n / 4, s = 0;
  for (int i = 0; i < q; i++) s++;
  return s;
}
int ok_remainder_mask(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 1000);
  int r = n % 8, m = n & 15, s = 0;
  for (int i = 0; i < r; i++) s++;
  for (int j = 0; j < m; j++) s++;
  return s;
}

/* fields read through a pointer parameter that the function neither writes nor moves */
struct state { short level; int count; };
int ok_fields(const struct state *p) {
  CROSSCHECK_REQUIRE(p->count >= 0 && p->count <= 40);
  int d = p->level >> 2, k = 0;
  if (d > 0) k = 1;
  for (int i = 0; i < p->count; i++) k++;
  return k;
}

/* updates inside expressions, run before them (movableUpdates) */
int ok_star_inc(const int *p, int *q) {
  int s = 0;
  for (int i = 0; i < 10; i++) { *q++ = *p++; s = *p++; }
  return *p++;
}
int ok_if_star(const unsigned char *t, int v) {
  int i;
  for (i = 0; i < 15; i++)
    if (v < *t++) break;
  return i;
}
int ok_index_inc(const int *a) {
  int k = 0, x = a[k++], y = k++;
  while (y < 9) { y++; x = a[k++]; }
  return x;
}
int ok_narrow_dec(void) {
  short k = 9;
  int s = 0;
  while (s < 5 && k > 0) { s = s + 1; k--; if (k-- == 2) s = 5; }
  return s;
}
/* a nested assignment read by the branches, which run after it (the saturated sum of GSM) */
int ok_saturate(const short *p) {
  int t, s = 0;
  for (int i = 0; i < 8; i++) s = (t = s + *p++) > 32767 ? 32767 : t < -32768 ? -32768 : t;
  return s;
}
static int next(int c) {
  CROSSCHECK_REQUIRE(c >= 0 && c <= 9);
  return c + 1;
}
int ok_assign_call(void) {
  int c, k = 0;
  if ((c = next(3)) != 0 && c < 5) k = 1;
  while (k > 0) k--;
  return k;
}
/* not moved, any value: the update may not run, or its variable is read elsewhere */
int ok_inc_behind_and(const int *p, int n) {
  int k = 0;
  for (int i = 0; i < 9; i++) if (n > 0 && p[k++] > 0) n = 0;
  return k;
}
int ok_assign_in_branch(int n) {
  int t = 0, s = 0;
  for (int i = 0; i < 9; i++) s = n > i ? (t = i) : t;
  return s + t;
}
int ok_inc_read_twice(const int *p) {
  int k = 0;
  for (int i = 0; i < 9; i++) if (k > 5 || k++ > 2) k = 0;
  return k;
}

/* a call inside an assignment that may not run: refused */
int no_call_in_branch(int n) {
  int t = 0, s = 0, k = 0;
  for (int i = 0; i < 9; i++) s = n > i ? (t = next(1)) : 0;
  if (t > 5) k = 3;
  while (k > 0) k--;
  return s + k;
}

/* fields of an enumeration type are any value, on both sides */
enum mode { OFF, ON, TEST };
struct unit { unsigned char number; enum mode now, next; };
int ok_enum_fields(const struct unit *p) {
  int k = 0;
  if (p->now == ON && p->number != 0) k = 1;
  else if (p->now == p->next) k = 2;
  while (k > 0) k--;
  return k;
}

/* a callee defined after its caller */
static int later(int n);
int ok_call_later(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 50);
  return later(n) + 1;
}
static int later(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 50);
  int k = 0;
  while (n > 0) { n--; k++; }
  return k;
}

/* a shift by a variable: any value */
int ok_shift_unknown(int n, int m) {
  CROSSCHECK_REQUIRE(m >= 0 && m <= 8);
  int r = n >> m, s = 0;
  n >>= m;
  while (r > 0 && s < 10) { r--; s++; }
  return s;
}

/* the result of n % 8u is unsigned: storing it into an int is a conversion, any value, and the loop has
   no bound in the certificate */
int no_unsigned_remainder(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 1000);
  int r = n % 8u, s = 0;
  for (int i = 0; i < r; i++) s++;
  return s;
}

/* a counter doubled up to a limit (whileGrow); x << 1 is 2 * x in mini-C (signed) */
int ok_doubling(int n) {
  CROSSCHECK_REQUIRE(n >= 1 && n <= 1000);
  int s = 0;
  for (int len = 1; len < n; len <<= 1) s++;
  return s;
}

/* a loop test with a disequality: mini-C has no meaning for it, the exporter refuses
   (found by tests/fuzz_bounds.py: a source was written and then not validated) */
int no_loop_test_ne(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 20);
  int i = 0, k = 0;
  while (i != n && i <= n) { i++; k++; }
  return k;
}

/* calls: the arguments are stored into the callee's parameter variables, then the callee
   of the certificate file runs (mini-C `call`); the value of the call is unknown */
int ok_callee(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 100);
  int s = 0;
  for (int i = 0; i < n; i++) s++;
  return s;
}
int ok_call(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 50);
  int a = ok_callee(n);
  ok_callee(n + 1);
  a = a + ok_callee(2 * n);
  return a;
}
int ok_call_in_loop(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 10);
  int s = 0;
  for (int i = 0; i < n; i++) s += ok_callee(i);
  return s;
}
/* a call in a loop test is not in the fragment */
int no_call_in_test(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 10);
  int s = 0;
  while (ok_callee(n) > 200) s++;
  return s;
}

/* a call in the returned value */
int ok_call_in_return(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 50);
  return ok_callee(n) + 1;
}

/* Tracked globals: variables of the program certificate. */
int g_limit;
int ok_global(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 50);
  int s = 0;
  g_limit = n;
  for (int i = 0; i < g_limit; i++) s++;
  return s;
}
void ok_set_limit(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 20);
  g_limit = n;
}
/* A static local: its initialisation runs once, before the first call, so its
   declaration does nothing at a call and its value on entry is unknown (a global
   visible in one function). */
int ok_static_local(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 20);
  static int calls = 0;
  calls = n;
  int s = 0;
  for (int i = 0; i < calls; i++) s++;
  return s;
}
/* A static local whose address escapes is written through a pointer: not tracked, so
   the loop that it bounds has no exact translation (no bound, no certificate). */
int no_static_escaped(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 20);
  static int calls = 0;
  int *p = &calls;
  *p = n;
  int s = 0;
  for (int i = 0; i < calls; i++) s++;
  return s;
}

/* do loops: the body, then the loop (Lean JStmt.doLoop, desugared). */
int ok_do(int n) {
  CROSSCHECK_REQUIRE(n >= 1 && n <= 50);
  int i = 0;
  do {
    i++;
  } while (i < n);
  return i;
}

/* for (;;) left by an `if (c) break;` at its end: `do { b } while (!c)` (minic::breakAtEndLoop),
   the test of the `if` paid as the loop's; the body's own loop keeps its flags' numbers. */
int ok_break_at_end(int h) {
  CROSSCHECK_REQUIRE(h >= -5 && h <= 50);
  int c = 0;
  for (int y = h;;) {
    --y;
    for (int x = 0; x < 4; x++) {
      if (x == c) break;
      c++;
    }
    if (y <= 0) break;
  }
  return c;
}

/* the test of the last `if` writes a variable: not a do loop, the loop with its break flag */
int ok_break_at_end_effect(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 50);
  int c = 0;
  for (;;) {
    c++;
    if (n-- <= 0) break;
  }
  return c;
}

/* A division plus a constant (minic::divisionPlus): `j = (j + 1) / 2 - 1` stored as
   `j = (j + 1) / 2` (old value in a scratch variable), then `j = j + -1`. */
int ok_div_plus(int n) {
  CROSSCHECK_REQUIRE(n >= 1 && n <= 100);
  int c = 0;
  for (int j = n; j > 0;) {
    j = (j + 1) / 2 - 1;
    c++;
  }
  return c;
}

/* The sum converted to a narrower type (`signed char`, 300 does not fit): not the form, the
   stored value is some value of the type. */
int ok_div_plus_narrow(int y) {
  CROSSCHECK_REQUIRE(y >= 0 && y <= 400);
  signed char c = (y >> 1) + 100;
  int n = 0;
  while (n < c) n++;
  return n;
}

/* A trusted assumption: the statement `assume`, printed by the checker as ASSUMED. */
int ok_assume(int n) {
  int c = 0;
  CROSSCHECK_ASSUME(0 <= n && n <= 20);
  for (int i = 0; i < n; i++) c++;
  return c;
}

/* an assumption inside a loop, an equality and a negated comparison */
int ok_assume_in_loop(int n, int m) {
  int c = 0;
  CROSSCHECK_ASSUME(n == m && !(m > 20));
  for (int i = 0; i < n; i++) {
    int k = c - i;
    CROSSCHECK_ASSUME(k <= 3);
    while (k > 0) k--;
    c++;
  }
  return c;
}

/* an assumption that is not a conjunction of affine comparisons: refused, not dropped */
int no_assume_or(int n) {
  int c = 0;
  CROSSCHECK_ASSUME(n <= 20 && (n > 5 || c > n));
  for (int i = 0; i < n; i++) c++;
  return c;
}
int no_assume_product(int n) {
  int c = 0;
  CROSSCHECK_ASSUME(n <= 20 && n * n <= 100);
  for (int i = 0; i < n; i++) c++;
  return c;
}

/* a conditional expression stored into a signed variable: if (c) x = a; else x = b; */
int ok_cond_store(int x) {
  CROSSCHECK_REQUIRE(x >= 0 && x <= 100);
  int len = (x < 8) ? x : 8;
  int c = 0;
  for (int i = 0; i < len; i++) c++;
  len = x > 50 ? 3 : len;
  while (len > 0) len--;
  return c;
}

/* the conditional's value is converted to a narrower type above the operator: not an
   exact store; the generator and the exporter both give k an unknown value */
int ok_cond_narrow(int x, long long big) {
  CROSSCHECK_REQUIRE(x >= 0 && x <= 100);
  CROSSCHECK_REQUIRE(big >= 0 && big <= 100);
  int k = (x < 8) ? big : 5;
  int i = 0;
  while (k > 0 && i < 10) { k--; i++; }
  return k;
}

/* an arm of the conditional that the fragment does not model (an explicit conversion of
   an unsigned value, which may wrap): the whole store is an unknown value, on both sides */
int ok_cond_unsigned_arm(int x, unsigned u) {
  CROSSCHECK_REQUIRE(x >= 0 && x <= 100);
  CROSSCHECK_REQUIRE(u <= 10u);
  int k = (x < 8) ? (int)(u - 1u) : 5;
  int i = 0;
  while (k > 0 && i < 10) { k--; i++; }
  return k;
}

/* conjunctions and equalities in the test of a conditional (Lean `MCond.and`, lowered to
   nested tests): the loop needs `m > 0` from the test */
int ok_if_and(int m, int n) {
  CROSSCHECK_REQUIRE(m >= -100 && m <= 100 && n >= -100 && n <= 100);
  int i = 0;
  if (m > 0 && n > m) {
    i = n;
    while (i > 0) i = i - m;
  } else {
    i = 1;
  }
  return i;
}

int ok_if_eq(int x, int a, int b) {
  CROSSCHECK_REQUIRE(x >= -100 && x <= 100 && a >= -100 && a <= 100 && b >= -100 && b <= 100);
  if (a == b && x < 50) {
    while (x >= 0) x = x + a - b - 1;
  }
  return x;
}

/* a disjunction: the else branch knows m >= 1 and n > m, which the loop needs */
int ok_if_or(int m, int n) {
  CROSSCHECK_REQUIRE(m >= -100 && m <= 100 && n >= -100 && n <= 100);
  int i = 0;
  if (m < 1 || n <= m) {
    i = 1;
  } else {
    i = n;
    while (i > 0) i = i - m;
  }
  return i;
}

/* a conjunction with a part the fragment does not model (a product): an unknown boolean
   for it, and the branch keeps m >= 1, which the loop needs */
int ok_if_and_ne(int m, int n) {
  CROSSCHECK_REQUIRE(m >= -100 && m <= 100 && n >= -100 && n <= 100);
  int i = 0;
  if (m > 0 && n * m != 3) {
    i = n;
    while (i > 0) i = i - m;
  }
  return i;
}

/* a negated disjunction: the branches exchanged; the then branch knows m >= 1 and n > m */
int ok_if_not_or(int m, int n) {
  CROSSCHECK_REQUIRE(m >= -100 && m <= 100 && n >= -100 && n <= 100);
  int i = 0;
  if (!(m < 1 || n <= m)) {
    i = n;
    while (i > 0) i = i - m;
  }
  return i;
}

/* `&&` and `||` mixed, with a part the fragment does not model (a product) */
int ok_if_mixed(int m, int n) {
  CROSSCHECK_REQUIRE(m >= -100 && m <= 100 && n >= -100 && n <= 100);
  int i = 0;
  if ((m > 0 && n * m != 3) || (m > 1 && n > 5)) i = 10;
  while (i > 0) i = i - 1;
  return i;
}

/* a disjunction with an equality: an unknown test on both sides */
int ok_if_or_eq(int x, int a, int b) {
  CROSSCHECK_REQUIRE(x >= -100 && x <= 100 && a >= -100 && a <= 100 && b >= -100 && b <= 100);
  if (a == b || x > 50) x = 0;
  while (x > 0) x = x - 1;
  return x;
}

/* a disequality, `!(a == b)`: the else branch knows a = b, which the loop needs */
int ok_if_ne(int x, int a, int b) {
  CROSSCHECK_REQUIRE(x >= -100 && x <= 100 && a >= -100 && a <= 100 && b >= -100 && b <= 100);
  if (a != b) x = 0;
  else while (x >= 0) x = x + a - b - 1;
  return x;
}

/* an integer as a test, `!(v == 0)`: the else branch knows v = 0 */
int ok_if_int(int x, int v) {
  CROSSCHECK_REQUIRE(x >= -100 && x <= 100 && v >= -100 && v <= 100);
  if (v) x = 0;
  else while (x >= 0) x = x - 1 + v;
  return x;
}

/* an integer the fragment does not model as a test (an array element), and a disequality
   with such a side: each one unknown test (one choice), not two unknown comparisons */
int ok_if_unknown_int(const int *a, int x) {
  CROSSCHECK_REQUIRE(x >= -100 && x <= 100);
  if (a[0]) x = 0;
  else if (a[1] != x) x = 1;
  else if (!a[2]) x = 2;
  while (x > 0) x = x - 1;
  return x;
}

/* equalities in a disjunction (TACLeBench ndes_ks): each equality is one node `iteEq`, the
   then branch copied at each one (jumping code of `||`), the else branch, a loop, once */
int ok_or_equalities(int n) {
  int g = 0;
  if (n == 1 || n == 2 || n == 9 || n == 16) g = 1;
  else for (int i = 1; i <= 2; i++) g = g + 2;
  return g;
}

/* a chain of equalities (TACLeBench statemate), in conjunctions and negated: each one node
   `iteEq`, whose else branch (the rest of the chain) is written once */
int ok_eq_chain(int s, int e) {
  CROSSCHECK_REQUIRE(s >= 0 && s <= 20);
  int r = 0;
  if (s == 1) r = 1;
  else if (s == 2 && e == 3) r = 2;
  else if (s != 4) r = 3;
  else if (!(e == s)) r = 5;
  else r = 4;
  while (r > 0) r = r - 1;
  return r;
}

/* a callee certified for every input with a constant only (a cubic nest), called with a
   small argument: the caller's certificate inlines its certified body, which the checker
   accepts for the call (mini-C `vmatch`) */
int ok_cube(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 20);
  int s = 0;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++)
      for (int k = 0; k < n; k++) s = s + 1;
  return s;
}

int ok_cube_small(void) {
  int r = ok_cube(2);
  return r;
}

/* a loop bounded once per case of its entry: `if (fwd > 0) L1 else L2`, the test of
   weight 0 dropped by the normal form */
int ok_entry_cases(int i, int n, int fwd) {
  CROSSCHECK_REQUIRE(i >= -100 && i <= 100 && n >= -100 && n <= 100 && fwd >= -100 && fwd <= 100);
  while (0 < i && i < n) {
    if (fwd > 0) ++i;
    else --i;
  }
  return i;
}

static int positive(int v) { return v > 0; }

/* a call in a disjunction: the exporter refuses the test */
int no_if_or_call(int m, int n) {
  CROSSCHECK_REQUIRE(m >= -100 && m <= 100 && n >= -100 && n <= 100);
  int i = 0;
  if (m > 0 || positive(n)) i = 1;
  return i;
}

/* a call in the second part of a conjunction, without an else branch: C runs it only when
   the first part holds, `if (m > 0) { positive(n); if (?) i = 1; }` */
int ok_if_and_call(int m, int n) {
  CROSSCHECK_REQUIRE(m >= -100 && m <= 100 && n >= -100 && n <= 100);
  int i = 0;
  if (m > 0 && positive(n)) i = 1;
  return i;
}

/* the same with an else branch, or with the call behind a second `&&`: the exporter refuses
   the test */
int no_if_and_call_else(int m, int n) {
  CROSSCHECK_REQUIRE(m >= -100 && m <= 100 && n >= -100 && n <= 100);
  int i = 0;
  if (m > 0 && positive(n)) i = 1; else i = 2;
  return i;
}

int no_if_and_and_call(int m, int n) {
  CROSSCHECK_REQUIRE(m >= -100 && m <= 100 && n >= -100 && n <= 100);
  int i = 0;
  if (m > 0 && (n > 0 && positive(n))) i = 1;
  return i;
}

/* a call that C always runs, in the test of a conditional: the call first, then the test of an
   unknown value (both outcomes) */
int ok_if_int_call(int m, int n) {
  CROSSCHECK_REQUIRE(m >= -100 && m <= 100 && n >= -100 && n <= 100);
  int i = 0;
  if (positive(n)) i = m;
  return i;
}

int ok_if_cmp_call(int m, int n) {
  CROSSCHECK_REQUIRE(m >= -100 && m <= 100 && n >= -100 && n <= 100);
  int i = 0;
  if (positive(n) > 0) i = m;
  else i = n;
  return i;
}

/* a call behind `?:`, which C may skip: the exporter refuses the test */
int no_if_cond_call(int m, int n) {
  CROSSCHECK_REQUIRE(m >= -100 && m <= 100 && n >= -100 && n <= 100);
  int i = 0;
  if (m > 0 ? positive(n) : n) i = 1;
  return i;
}

/* a loop without a test, left by a break (TPDB speed_pldi09_fig1): the checker tests the
   loop on its break flag alone (Lean `tr`, since 2026-12-04) */
void ok_forever_break(int n) {
  CROSSCHECK_REQUIRE(n >= -100 && n <= 100);
  int x = 0, y = 0;
  for (;;) {
    if (x < n) { y = y + 1; x = x + 1; }
    else if (y > 0) y = y - 1;
    else break;
  }
}

/* a label that no goto names: the statement it labels, as if it were not there */
int ok_unused_label(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 100);
  int s = 0;
start:
  for (int i = 0; i < n; i++) s++;
  return s;
}

/* a label that a goto names: refused */
int no_used_label(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 100);
  int s = 0;
  if (n > 50) goto done;
  for (int i = 0; i < n; i++) s++;
done:
  return s;
}

/* chained stores between variables of one signed type: the inner store, then the copy
   (`b = n; a = b`, `++b; c = b`) */
int ok_chained(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 100);
  int a, b, c, s = 0;
  a = b = n;
  c = ++b;
  for (int i = 0; i < a + c; i++) s++;
  return s;
}

/* a chain between variables of different types: the inner store first, then its value */
int ok_chained_types(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 100);
  long a;
  int b, s = 0;
  a = b = n;
  for (int i = 0; i < b; i++) s++;
  return s + (int)a;
}

/* an increment in the test of a conditional: the update, then the comparison of the value
   that C compares (`j++ > 5`: `j = j + 1; if (j - 1 > 5)`; `++k > 3`: `k = k + 1; if (k > 3)`) */
int ok_if_increment(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 100);
  int j = 0, k = 0, s = 0;
  for (int i = 0; i < n; i++) {
    if (j++ > 5) s++; else s += 2;
    if (++k > 3) k = 0;
  }
  return s;
}

/* the variable also on the other side of the comparison: any value from there on */
int ok_if_increment_both_sides(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 100);
  int j = 0, s = 0;
  for (int i = 0; i < n; i++)
    if (j++ > j - 2) s++;
  return s;
}

/* elements of an array the function only reads (a parameter pointing to `const` integers of the
   variable's type): mini-C `read`, an unknown value for the ordinary checker; an element of another
   type, or through a pointer to non-`const` integers, is an unknown value in the source too */
int ok_read(const int *row, const short *narrow, int *out, int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 50);
  int s = 0;
  for (int i = 0; i < n; i++) {
    int lo = row[i];
    int hi = row[i + 1];
    int w = narrow[i];
    int v = out[i];
    if (lo < hi) s++;
    if (w > v) s += 2;
  }
  return s;
}

/* Pointers to objects, as addresses: p + k moves by k elements, comparisons of addresses. */
int ok_pointer_walk(const int *a, int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 64);
  int s = 0;
  for (const int *p = a; p < a + n; p++) s += *p;
  return s;
}

int ok_pointers_meet(char *a, int n) {
  CROSSCHECK_REQUIRE(n >= 1 && n <= 64);
  char *pi = a, *pj = a + n;
  int k = 0;
  while (pi < pj) { pi++; pj--; k++; }
  return k;
}

int ok_pointer_step(const int *a, int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 64);
  int k = 0;
  for (const int *p = a; p < a + n; p += 2) k++;
  return k;
}

/* The difference of two pointers to ints is a quotient by the element's size: refused. */
int no_pointer_wide_difference(const int *p, const int *q) {
  CROSSCHECK_REQUIRE(q - p >= 0 && q - p <= 10);
  int k = 0;
  for (long i = 0; i < q - p; i++) k++;
  return k;
}
