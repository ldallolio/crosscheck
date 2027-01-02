// C constructs that only graph certificates take (`minic::Inputs::forGraph`): a `do` loop with a
// `break` or a `continue` of its own, a call that a test may skip (behind `||`, or behind `&&` with an
// `else`), an update in the test of a `do` loop.
#include <crosscheck/attributes.hpp>

CROSSCHECK_COST(1) int ask();

void doBreak(int n) {
  int k = 0;
  do {
    if (k >= n) break;
    k++;
  } while (k < 20);
}

// the `continue` goes to the test, which ends the loop: not to the start of the body
void doContinue(int n) {
  int k = 0;
  do {
    k++;
    if (ask()) continue;
    k++;
  } while (k < n);
}

void skippedOr(int n) {
  for (int i = 0; i < n; i++) {
    int j = 0;
    if (i == 3 || ask() < ask())
      j = 2;
    else
      j = 1;
    while (j > 0) j--;
  }
}

void skippedElse(int max, int min) {
  int count = 0;
  for (int i = 0; i <= max; i++) {
    if (++count < 10 && ask()) {
    } else {
      if (count < min) {
        do {
        } while (--count > 0);
      }
      count = 0;
    }
  }
}

void countsDown(int n) {
  while (n > 0) {
    int m = n < 64 ? n : 64;
    int c = m;
    do {
    } while (--c > 0);
    n -= m;
  }
}

// a signed quotient of a negative number is at most 0 (Lean `DivOp.sdiv`), its remainder too
void halfOf(int n) {
  int h = n / 2, r = n % 3;
  while (h > 0) h--;
  while (r > 0) r--;
}

// none in n: computed in an unsigned type, the half of a negative number is large
void rejectedUnsignedHalf(int n) {
  int h = (int)((unsigned)n / 2u);
  while (h > 0) h--;
}

// no bound: the update is in the test, but goes the wrong way
void rejectedUp(int n) {
  int c = n;
  do {
  } while (++c > 0);
}

// no bound: the `continue` skips the only step
void rejectedContinue(int n) {
  int k = 0;
  do {
    if (ask()) continue;
    k++;
  } while (k < n);
}
