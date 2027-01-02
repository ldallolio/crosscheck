# CrossCheck

[![Lean 4 CI](https://github.com/ldallolio/crosscheck/actions/workflows/lean_build.yml/badge.svg)](https://github.com/ldallolio/crosscheck/actions/workflows/lean_build.yml)
[![Clang plugin CI](https://github.com/ldallolio/crosscheck/actions/workflows/plugin_build.yml/badge.svg)](https://github.com/ldallolio/crosscheck/actions/workflows/plugin_build.yml)
[![Paper I arXiv](https://img.shields.io/badge/arXiv-2611.31430-b31b1b.svg)](https://arxiv.org/abs/2611.31430)
[![Paper II arXiv](https://img.shields.io/badge/arXiv-2611.31449-b31b1b.svg)](https://arxiv.org/abs/2611.31449)

CrossCheck enforces time and cost constraints on programs: it finds an upper bound on what a
function can cost, and lets a small checker, proved sound in Lean 4, accept or reject the
bound. A constraint can be a cost, checked when the program is compiled, or a time in cycles
or microseconds, checked on the machine code for a supported processor. It consists of:

- a **theory** with its **Lean 4 formalization**: execution traces and computation trees
  ordered by composition, loops and recursion as constrained optimization problems, a cost
  logic with procedures and assumed contracts, and a checker of cost certificates whose
  soundness is a Lean theorem (Paper I);
- a **Clang 18 plugin** (research prototype) that bounds the loops and recursion of C and C++
  functions without annotations where it can, enforces a real-time profile, and emits the
  certificates, flow facts for WCET tools and SARIF; evaluated on TACLeBench, TPDB and
  CMSIS-DSP and compared with other tools (Paper II);
- **cycle bounds of Cortex-M0 machine code** certified by the same checker, including loop
  bounds proved on the instructions themselves where a certificate is found (Paper III).

What is and is not proved, and what is trusted, is stated in each paper and in
`formalization/formalization.yaml`. The analyser itself is unverified. The cost bounds of
Papers I and II are in abstract units; Paper III turns loop bounds into processor cycles.

> **If you use version 1.0:** its analyser could report a bound for a loop that may never end. Version 1.0.1 and `main`
> have the correction: see [the notice](docs/notices/2026-12-30-disequality.md).
>
> **If you use version 1.0 or 1.0.1:** the reported number of iterations of a loop inside a `do` loop could be too low
> (the cost of the function was right). `main` has the correction: see
> [the notice](docs/notices/2027-01-02-loops-inside-do.md).

## Papers

| | Source | Content | Preprint |
|---|---|---|---|
| I | `paper/theory/crosscheck-theory.tex` | theory, cost logic, certificate checker, Lean formalization | [arXiv:2611.31430](https://arxiv.org/abs/2611.31430) |
| II | `paper/tool/crosscheck-tool.tex` | the Clang plugin, certificate generation, evaluation | [arXiv:2611.31449](https://arxiv.org/abs/2611.31449) |
| III | `paper/binary/crosscheck-binary.tex` | certified cycle bounds of machine code, loop bounds included | not published |

Build Paper I first (Papers II and III refer to its numbered results), then II, then III;
`python3 paper/make_arxiv.py theory tool binary` makes self-contained source bundles.
How AI assistance was used is recorded in [`AI_USAGE.md`](AI_USAGE.md), following the AGMAI
recommendations on the release of AI-assisted mathematics.

## Repository

```text
crosscheck/
├── paper/                 # Papers I-III (LaTeX), shared bibliography, make_arxiv.py
├── formalization/         # Lean 4 + mathlib: 42 modules, no sorry, Lean's three standard axioms only
│   ├── ImperativeOptimization/   # traces, trees, loops, recursion, cost logic, checker,
│   │                             # mini-C validation, concurrency, stack, Cortex-M0 (Thumb*)
│   ├── CheckerMain.lean   # the checker program crosscheck-check
│   └── formalization.yaml # paper statement <-> Lean theorem map
├── clang-plugin/          # the Clang plugin and standalone tool (see its README)
├── frontends/rust/        # Rust front-end on rustc's MIR (translated to C)
├── benchmarks/            # example programs; tacle/, tpdb/, cmsis/ (Paper II);
│                          # cycles/ and hardware/ (Paper III)
├── docs/                  # guide, slides, certificate format, contracts, release record, qualification skeleton
└── AI_USAGE.md
```

## Building

Lean 4 (toolchain `leanprover/lean4:v4.36.0`, mathlib `v4.36.0`, revisions locked in `lake-manifest.json`; the archived `v1.0` used `v4.16.0`). The Lake package is at the root of the repository, its sources in `formalization/`:

```bash
lake exe cache get
lake build
lake build crosscheck-check
```

Clang plugin (LLVM/Clang 18 development libraries, Z3, CMake, Ninja, GoogleTest, C++20):

```bash
cd clang-plugin
cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release
ninja -C build
ctest --test-dir build --output-on-failure
```

See [`clang-plugin/README.md`](clang-plugin/README.md) for dependencies (including a
conda-based setup), options, the cost model and the limitations.

## Example: a time limit

`fir_peak` ([`docs/slides/demo/fir.c`](docs/slides/demo/fir.c)) must finish within 500
microseconds:

```c
#include <crosscheck/attributes.hpp>

#define TAPS 8
int coeff[TAPS];
int window[64];

__attribute__((noinline)) int dot(int start) {
  int acc = 0;
  for (int k = 0; k < TAPS; k++)
    acc += coeff[k] * window[start + k];
  return acc;
}

CROSSCHECK_DEADLINE_US(500)
int fir_peak(CROSSCHECK_RANGE(1, 56) int n) {
  int peak = 0;
  for (int i = 0; i < n; i++) {
    int y = dot(i);
    if (y > peak) peak = y;
  }
  return peak;
}
```

Three steps check it, here for a Cortex-M0 at 48 MHz: bound the loops of the source
(Paper II), compile, and bound the cycles of the machine code, with a certificate accepted
by the checker (Papers I and III):

```console
$ crosscheck-tool --all --report=fir.json fir.c -- -Iclang-plugin/include --target=thumbv6m-none-eabi
$ clang --target=thumbv6m-none-eabi -mcpu=cortex-m0 -O1 -g -fno-unroll-loops -ffreestanding -Iclang-plugin/include -c fir.c -o fir.o
$ python3 clang-plugin/scripts/crosscheck_link.py --report fir.json --source fir.c --binary fir.o \
    --clock-mhz 48 --certify --checker .lake/build/bin/crosscheck-check
ok    fir_peak: bound 23571 cycles = 491.062 us, budget 500 us
```

With a limit of 400 microseconds the last step prints `FAIL` and exits with status 1, so it
can stop a build.

The time is as good as the model of the processor, and each processor has to be integrated.
The Cortex-M0 model was compared with simulators, not with a board, and assumes memory
without wait states and no interrupt while the function runs. Cortex-M4 and Cortex-M7 limits
use OTAWA's models, which were not checked against executions here. The script prints what
each result relies on; see
[Time budgets](clang-plugin/README.md#time-budgets-checked-after-compilation).

## Example: a cost limit

A limit in abstract cost units needs no processor and is checked by the compiler plugin,
which rejects the build if the bound exceeds it:

```cpp
#include <crosscheck/attributes.hpp>

CROSSCHECK_DEADLINE(500)   // limit in abstract cost units
int sum(const int* a, CROSSCHECK_RANGE(0, 64) int n) {
    int s = 0;
    for (int i = 0; i < n; ++i) s += a[i];   // bound 64 derived from the range
    return s;
}
```

```console
$ clang++ -std=c++20 -fplugin=clang-plugin/build/libCrossCheckPlugin.so -Iclang-plugin/include -c sum.cpp
sum.cpp:4:5: remark: crosscheck: 'sum': worst-case cost bound 453 units (deadline 500), under 1 assumption(s)
```

Worked examples (FIR filter, PID controller, CAN decoder, UART interrupt handler, CRC,
stepper ramp, recursive divide-and-conquer) are in [`benchmarks/`](benchmarks/README.md).

## Status and license

Research work. The Lean formalization is machine-checked; the Clang plugin, the
certificate generators and the binary analyses are research prototypes. Released under the
MIT license (`LICENSE`). Release v1.0.1 (v1.0 with a correction of the analyser) is archived at Zenodo
([doi:10.5281/zenodo.25810572](https://doi.org/10.5281/zenodo.25810572)), release v1.0 at Zenodo
([doi:10.5281/zenodo.24425070](https://doi.org/10.5281/zenodo.24425070); all versions: [doi:10.5281/zenodo.24425069](https://doi.org/10.5281/zenodo.24425069)) and at
Software Heritage (`swh:1:rel:70c77563037e6db2a55b48b3ad4963c86a67773f`). To cite, see [`CITATION.cff`](CITATION.cff).
