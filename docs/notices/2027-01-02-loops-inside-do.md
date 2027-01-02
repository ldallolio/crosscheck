# Loop bounds too low inside some `do` loops (versions 1.0 and 1.0.1)

**The error.** The analyser can report too low a number of iterations for a loop inside a `do` loop. It analyses such
a loop twice, for the first round of the `do` loop and for the later rounds, and the report kept the second result only.

```c
do {
  while (p > 0) { a++; p--; }   /* p <= 20: reported at most 0 iterations; the first round makes up to 20 */
  i++;
} while (i < 5);
```

The same could happen to a loop inside a loop that the analyser treats by cases on the values at its entry.

**What is not affected.** The cost bound of the function counts both rounds (it is right in the example). Certificates
and the Lean checker do not use the reported number.

**Who is affected.** Users who take the number of iterations of a single loop from the report: in the flow facts for
WCET tools, the exported annotations, or the time budgets checked on a binary.

**Our benchmarks.** Old and new versions were compared on the project's benchmark files (4,784 loops): no figure of an
accepted function changes.

**How it was found.** By random testing of the analyser, on 2027-01-02. The correction keeps the largest number.
