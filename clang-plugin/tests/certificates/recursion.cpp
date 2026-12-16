// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// Recursive functions in certificates with potentials (Lean `recGroupOk`, theorem
// `MiniC.recValidated_sound`): a call of the function itself is a call of its own summary,
// whose bound the certificate proves; a parameter (the rank) falls at every such call. Checked
// in check_certificates.sh with the options `symbolic` and `minic`.
#include <crosscheck/attributes.hpp>
int calls;

// the factorial of TACLeBench (kernel `fac`), with the precondition under which it stops
CROSSCHECK_REALTIME int fac(int n) {
  CROSSCHECK_REQUIRE(n >= 0);
  calls++;
  if (n == 0) return 1;
  return n * fac(n - 1);
}

// a loop in every activation
CROSSCHECK_REALTIME int sumto(int n) {
  if (n <= 0) return 0;
  int s = 0;
  for (int i = 0; i < 10; i++) s += i;
  return s + sumto(n - 1);
}

// the second parameter is the rank; the first grows
CROSSCHECK_REALTIME int walk(int a, int b) {
  if (b <= 0) return a;
  return walk(a + 1, b - 2);
}

// a call of a function with a trusted cost in every activation
CROSSCHECK_COST(20) int sensor(int channel);
CROSSCHECK_REALTIME int poll(int n) {
  if (n <= 0) return 0;
  return sensor(n) + poll(n - 1);
}

// Refused by the mini-C exporter, so no certificate: the arguments are stored one after the
// other, and the second reads the parameter the first has overwritten
CROSSCHECK_REALTIME int swapdown(int a, int b) {
  if (a <= 0) return b;
  return swapdown(b - 1, a);
}

// Refused by the mini-C exporter: a recursive call in a function with `break` (the checker's
// flags of jumps cannot be forgotten after the call)
CROSSCHECK_REALTIME int breakrec(int n) {
  if (n <= 0) return 0;
  int s = 0;
  for (int i = 0; i < 4; i++) {
    if (i == n) break;
    s += i;
  }
  return s + breakrec(n - 1);
}

// Functions that call each other: one group, a summary and a rank each
int odd(int n);
CROSSCHECK_REALTIME int even(int n) {
  if (n <= 0) return 1;
  return odd(n - 1);
}
CROSSCHECK_REALTIME int odd(int n) {
  if (n <= 0) return 0;
  return even(n - 1);
}

// A group whose ranks need numbers other than the parameters themselves: `ping` goes down
// by 2 and `pong` back up by 1 (ranks 2m - 3 and 2k)
int pong(int k);
CROSSCHECK_REALTIME int ping(int m) {
  if (m <= 1) return 0;
  int s = 0;
  for (int i = 0; i < 5; i++) s += i;
  return s + pong(m - 2);
}
CROSSCHECK_REALTIME int pong(int k) {
  if (k <= 0) return 0;
  return ping(k + 1);
}

// A function that uses its own variables after a call of itself: `n` and `p` are put back after
// the first call (Lean `PCmd.frame`, as in C each run has its own locals), so the second call's
// argument `n - 1 - p` is known; the two calls together cover `n - 1`
CROSSCHECK_REALTIME int split(int n, int k) {
  if (n <= 0) return 0;
  int p = k;
  if (p < 0) p = 0;
  if (p > n - 1) p = n - 1;
  int a = split(p, k);
  int b = split(n - 1 - p, k);
  return a + b + 1;
}

// A bound with a square: a loop of n steps (as quicksort's partition), then two calls of itself
// on parts that add up to n - 1 (the products of two terms are paid as polynomial terms)
CROSSCHECK_REALTIME int sorter(int n, int k) {
  if (n <= 0) return 0;
  int s = 0;
  for (int i = 0; i < n; i++) s += i;
  int p = k;
  if (p < 0) p = 0;
  if (p > n - 1) p = n - 1;
  int a = sorter(p, k);
  int b = sorter(n - 1 - p, k);
  return a + b + s;
}

// A range lo..hi: a loop over the range, then a call of itself on the range without its first
// element (a bound in hi - lo, a value the summary defines from its parameters)
CROSSCHECK_REALTIME int rangeDown(int lo, int hi) {
  if (lo >= hi) return 0;
  int s = 0;
  for (int i = lo; i < hi; i++) s += i;
  return s + rangeDown(lo + 1, hi);
}

// Quicksort's shape on a range: a loop over the range, then a call on each side of a split point
// (a bound in the square of hi - lo: the two parts together are one shorter than the range)
CROSSCHECK_REALTIME int rangeSort(int lo, int hi, int k) {
  if (lo >= hi) return 0;
  int s = 0;
  for (int i = lo; i < hi; i++) s += i;
  int p = k;
  if (p < lo) p = lo;
  if (p > hi - 1) p = hi - 1;
  int a = rangeSort(lo, p, k);
  int b = rangeSort(p + 1, hi, k);
  return a + b + s;
}

// Quicksort's loop: a call of itself on one part of the range, the loop goes on with the other
// (a call of itself inside a loop)
CROSSCHECK_REALTIME void splitLoop(long n, long k) {
  while (n > 1) {
    long j = k;
    if (j < 0) j = 0;
    if (j > n - 1) j = n - 1;
    n = n - j - 1;
    if (j >= n) {
      splitLoop(j, k);
    } else {
      splitLoop(n, k);
      n = j;
    }
  }
}

// A loop whose one round leaves nothing (`n = n - j - 1` with `j = n - 1`): the graph certificate
// needs `n = 0` after it, from the equality of `j = n - 1` carried through the assignment
CROSSCHECK_REALTIME void lastRound(long n, long k) {
  while (n > 1) {
    long j = n - 1;
    n = n - j - 1;
    lastRound(j, k);
  }
}

// A loop counted by a 64-bit unsigned size: the certificate states es <= 2^62 (proved at each
// call), so that the counter is stored without wrap-around (quicksort's swap of two elements)
CROSSCHECK_REALTIME void copyBytes(char *a, const char *b, unsigned long es) {
  for (unsigned long i = 0; i < es; i++) a[i] = b[i];
}

// Two calls of copyBytes: its summary has extra logical variables (-x, x - y) that its bound does
// not use, so it is called with its parameters only (a shorter summary)
CROSSCHECK_REALTIME void copyTwice(char *a, const char *b, unsigned long es) {
  copyBytes(a, b, es);
  copyBytes(a, b, es);
}

// A do loop whose test calls a function that C skips when i >= n (quicksort's partition): written
// as `body; while (test) body`, the test split in the body
CROSSCHECK_COST(5) int verdict(int i);
CROSSCHECK_REALTIME int scanDo(int n) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 100);
  int i = 0;
  do i++; while (i < n && verdict(i) < 0);
  return i;
}

// A call of itself on n / 2: the argument is first stored into a scratch variable, with the facts
// 2 t <= n <= 2 t + 1 (mini-C `div`), so that n falls at each call (a linear bound for now)
CROSSCHECK_REALTIME int bits(int n) {
  if (n <= 0) return 0;
  return 1 + bits(n / 2);
}
