# Wrong loop bounds for some `!=` tests in version 1.0 (corrected in 1.0.1)

**The error.** The analyser of version 1.0 can report a bound for a loop that may never end. It happens when the
loop's test is `a != b`, `a` is an 8- or 16-bit integer, and `b` is read again at each test and may change: memory
(`*q`, `buf[i]`), a `volatile` variable or a hardware register, the result of a call, a local variable whose address
is taken.

```c
for (uint8_t p = 0; p != *q; p++) { ... }   /* version 1.0: at most 255 iterations; it may never end */
```

`*q` may change between two tests, so `p` may step past it and wrap around. The analysis used "`p` never passes `*q`",
proved for one read of `*q`, with the value of the next read.

**Who is affected.** Users of version 1.0 who rely on the analyser's bound of such a loop, or on the cost of a
function that has one. In our tests, 32-bit counters and comparisons with a constant or an unchanged parameter gave
no wrong bound. The Lean theorems and the certificate checker do not use this part of the analyser.

**How to check your code.** Look for loops whose test compares an 8- or 16-bit counter by `!=` with such a value, and
analyse them again with version 1.0.1, which reports them as not bounded.

**How it was found.** By random testing of the project's analyser, on 2026-12-30. The loop bounds and benchmark
results of the papers were computed again after the correction and did not change.
