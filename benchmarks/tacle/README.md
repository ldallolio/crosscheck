# TACLeBench kernels

[TACLeBench](https://github.com/RTSYork/tacle-bench) (Falk et al., *TACLeBench: A
Benchmark Collection to Support Worst-Case Execution Time Research*, WCET 2016,
OASIcs 55, [doi:10.4230/OASIcs.WCET.2016.2](https://doi.org/10.4230/OASIcs.WCET.2016.2))
is a benchmark collection for WCET research, gathered from several earlier suites, among
them the Mälardalen WCET benchmarks (Gustafsson et al., WCET 2010). Its programs are self-contained C, and
every loop carries a flow fact `#pragma loopbound min X max Y`.

`run_tacle.py` fetches a pinned revision (`4e4fbf7`, 2020-10-15) into `.cache/`
(gitignored; the benchmark files carry various licences and are not copied here),
runs `crosscheck-tool --all` on each of the 29 kernel programs **without adding any
annotation**, and compares each loop bound the tool proves with the pragma's maximum.

```bash
# from the repository root, after building the plugin
python3 benchmarks/tacle/run_tacle.py --markdown=out.md --latex=out.tex --json=out.json
# on the author's machine (conda Clang), add:
#   --extra-arg=--gcc-install-dir=/usr/lib/gcc/x86_64-linux-gnu/13
```

The whole run takes about four minutes. The same script runs in CI
(`.github/workflows/plugin_build.yml`), which uploads the JSON as a build artifact.

## Results (2026-11-15, with calling contexts, globals, fields, tables, C tests)

Two bounds are reported for a loop (see the plugin's README, "Calls"):

- **for every call**: the bound holds for every call of the loop's function that meets
  its preconditions (columns "Derived" to "No bound");
- **in context**: the bound holds in the calling contexts through which the program's
  `main` reaches the function (`--opt=entry=main`; last two columns). This is the one
  comparable with the flow facts, which describe the program on its fixed input.

Columns: loops with a `loopbound` pragma; loops for which the tool proves a bound for
every call; of these, bound equal to / larger than / smaller than the pragma's maximum;
loops with no such bound; cost bound of the kernel's entry function `<kernel>_main`
(abstract units, unit weights), or "—" if any loop or call it reaches is unbounded;
loops bounded in context, and how many of those bounds equal the pragma's maximum
(in context, 16 bounds are larger and 3 smaller). Since 2026-11-15 the analysis tracks
globals and `static` variables, fields read through pointer parameters, constant tables
and C integer tests (`while (--j)`): `isqrt` gains a loop (a global counter), its entry
function a bound, and one more loop is bounded in context.

| Kernel | Loops | Derived | = max | > max | < max | No bound | Not reached | `_main` bound | In context: derived | = max | > max | < max |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| binarysearch | 2 | 2 | 1 | 1 | 0 | 0 | 0 | 386 | 2 | 1 | 1 | 0 |
| bitcount | 4 | 2 | 1 | 1 | 0 | 2 | 0 | — | 2 | 1 | 1 | 0 |
| bitonic | 3 | 2 | 2 | 0 | 0 | 1 | 0 | — | 2 | 2 | 0 | 0 |
| bsort | 4 | 4 | 4 | 0 | 0 | 0 | 0 | 240 702 | 4 | 4 | 0 | 0 |
| complex_updates | 4 | 4 | 4 | 0 | 0 | 0 | 0 | 871 | 4 | 4 | 0 | 0 |
| cosf | 3 | 1 | 1 | 0 | 0 | 2 | 0 | — | 0 | 0 | 0 | 0 |
| countnegative | 4 | 4 | 4 | 0 | 0 | 0 | 0 | 5 752 | 4 | 4 | 0 | 0 |
| cubic | 6 | 1 | 1 | 0 | 0 | 5 | 0 | — | 1 | 1 | 0 | 0 |
| deg2rad | 1 | 0 | 0 | 0 | 0 | 1 | 0 | — | 0 | 0 | 0 | 0 |
| fac | 1 | 0 | 0 | 0 | 0 | 1 | 0 | — | 0 | 0 | 0 | 0 |
| fft | 12 | 11 | 8 | 3 | 0 | 1 | 0 | 271 351 277 | 11 | 8 | 3 | 0 |
| filterbank | 14 | 11 | 11 | 0 | 0 | 3 | 0 | — | 11 | 11 | 0 | 0 |
| fir2dim | 17 | 9 | 9 | 0 | 0 | 8 | 0 | — | 9 | 9 | 0 | 0 |
| iir | 6 | 6 | 6 | 0 | 0 | 0 | 0 | 210 | 6 | 6 | 0 | 0 |
| insertsort | 4 | 2 | 2 | 0 | 0 | 2 | 0 | — | 2 | 2 | 0 | 0 |
| isqrt | 5 | 3 | 3 | 0 | 0 | 2 | 0 | 861 860 | 3 | 3 | 0 | 0 |
| jfdctint | 4 | 4 | 4 | 0 | 0 | 0 | 0 | 2 699 | 4 | 4 | 0 | 0 |
| lms | 7 | 4 | 4 | 0 | 0 | 3 | 0 | 115 950 | 7 | 7 | 0 | 0 |
| ludcmp | 12 | 12 | 3 | 9 | 0 | 0 | 0 | 4 903 | 12 | 12 | 0 | 0 |
| matrix1 | 7 | 7 | 7 | 0 | 0 | 0 | 0 | 15 496 | 7 | 7 | 0 | 0 |
| md5 | 9 | 2 | 2 | 0 | 0 | 7 | 0 | — | 5 | 5 | 0 | 0 |
| minver | 21 | 17 | 8 | 9 | 0 | 4 | 0 | — | 20 | 20 | 0 | 0 |
| pm | 30 | 5 | 5 | 0 | 0 | 25 | 0 | — | 5 | 5 | 0 | 0 |
| prime | 1 | 0 | 0 | 0 | 0 | 1 | 0 | — | 0 | 0 | 0 | 0 |
| quicksort | 16 | 5 | 4 | 0 | 1 | 11 | 0 | — | 14 | 5 | 7 | 2 |
| rad2deg | 1 | 0 | 0 | 0 | 0 | 1 | 0 | — | 0 | 0 | 0 | 0 |
| recursion | 0 | 0 | 0 | 0 | 0 | 0 | 0 | — | 0 | 0 | 0 | 0 |
| sha | 17 | 10 | 6 | 4 | 0 | 7 | 0 | — | 11 | 6 | 4 | 1 |
| st | 5 | 5 | 5 | 0 | 0 | 0 | 0 | 65 074 | 5 | 5 | 0 | 0 |
| **Total** | **220** | **133** | **105** | **27** | **1** | **87** | **0** | **12 kernels** | **151** | **132** | **16** | **3** |

## Certificates

With `--certificates=DIR` the script also emits a cost certificate for every function in
the certificate fragment (see `docs/certificate-format.md`), and with
`--checker=.lake/build/bin/crosscheck-check` it runs the verified Lean
checker on them and fails if one is rejected.

**164 of the 165 bounded functions** get a certificate, **all accepted by the checker**
(2026-12-28, GitHub Actions run), including the entry functions `<kernel>_main` of 12 kernels. 143 certified
bounds equal the plugin's bound and 18 are lower (15 before 2026-12-01: since the checker's
Farkas test rounds over the integers, `binarysearch_binary_search` is certified with 202
units instead of 384, its callers with it): forward assertions show that an expensive
branch cannot follow an earlier test (`__kernel_cosf` and its callers, in four kernels),
the iteration that leaves `bsort`'s loop by `break` is counted without the increment, and
the triangular nests of `ludcmp_main` are amortised (Paper I `prop:amortised-loop`: 3,674
instead of 4,903, and `main` 4,843 instead of 6,072; until 2026-12-28, with the node `whileUp`, 3,474 and 4,643;
graph certificates: 2,088 and 3,257), and `ludcmp_test` (a nest three deep
over a parameter: a constant bound for all its inputs, 11,810,869, as a bound in the
parameters would be cubic); 3 are larger: `pm_init_data` (a `?:` that calls a function in
each arm), and `fft_bit_reduct` with its caller `fft_main` (a doubling loop: a linear bound in the program
certificate since the node `whileGeo` was retired on 2026-12-28, 25,231,899,151 against 271,351,275; graph
certificate 10,377,331). Not certified: an assignment inside an expression (`bitcount_bit_shifter`).
`ludcmp_main` calls `ludcmp_test` with 5: the generator inlines a callee whose certified
bound is a constant above the analyser's bound of the call in its context, and keeps the
lower (before 2026-11-30 it used the constant summary, 11,713,853).
`fft_bit_reduct` and `fft_main` (161 before, 2026-11-29) are certified since the generator's
second attempt at a function takes the facts of a loop's entry as candidate invariants;
the attempt makes the run of `fft` 14 s longer and that of `ludcmp` 30 s longer.
The script prints the reason for each function that is not certified. 186 calls are checked
against the callee's own certificate (a summary) instead of being inlined (counted once per
copy that the lowering of tests makes, outside dead branches); no kernel
function has a summary that depends on its parameters, since the kernels' loops have
constant bounds. The analyser's own bounds (the tables) do not amortise.

## Validation against the source

With `--minic` as well, every certified function is also exported as mini-C (option
`--opt=minic`, `clang-plugin/src/analysis/MiniC.cpp`) and the checker validates the
certificate's program against it (`MiniC.validated_sound`, Paper I `thm:validated`); the
script prints the counts and the exporter's reasons for refusing the others.

```bash
python3 benchmarks/tacle/run_tacle.py --extra-arg=--gcc-install-dir=/usr/lib/gcc/x86_64-linux-gnu/13 \
    --certificates=DIR --checker=.lake/build/bin/crosscheck-check --minic
```

The run with certificates and validation takes about two and a half minutes.

Kernels (164 certified): **161 certificates validated, none failing** (2026-12-30, GitHub
Actions run; 159 until 2026-12-28, 156 on 2026-12-01, before calls in tests were exported) (jumps,
`switch` and `do` are exported as they are and eliminated by the checker, `MiniC.elim`);
on 2026-12-01, 148 were validated together with every function they call; 42 contain loops (87 of the
96 loops of the certified programs, 2026-12-25), 11 are entry functions `<kernel>_main`
(`binarysearch`, `bsort`, `complex_updates`, `countnegative`, `fft`, `iir`, `isqrt`,
`jfdctint`, `ludcmp`, `matrix1`, `st`; all but `isqrt` with all their callees); many of the others are small (initialisations, `*_return`). Refused by the exporter:
calls of functions without an entry in the certificate file (3).
`isqrt_main` and `ludcmp_main` are validated **with calls inlined** (since 2026-12-01; before,
not validated): the generator inlined a callee while the source has a call (`isqrt_main`,
whose second call `isqrt_usqrt(isqrt_l, ...)` has an argument, a global, without a bound,
so that the callee's summary could not be used, and `ludcmp_main`, whose callee's summary is
the constant bound above); the inlined code uses the callee's own variables, so it is the
callee's certified body, which the checker accepts for the call (`MiniC.vmatch_equiv`).

Sequential and application programs, 2026-12-30 (GitHub Actions run): 222 of 263 certified, all accepted (202
equal to the analyser's bound, 12 lower), **219 validated, none failing**, 3 not exported (calls of functions without
an entry 2, a table read 1); on 2026-12-28, before stores into types narrower than `int`, fields read through a
parameter and undescribed divisions were exported and functions certified callees first: 194.
Eight functions certified on 2026-12-07 no longer are (`adpcm_enc` 2, `g723_enc` 5, `mpeg2` 1): since pointers are
tracked as addresses (2026-12-10), `*p++` inside an expression is an assignment to a tracked variable, which the
generator refuses there (open, `docs/plan/README.md`). The figures of 2026-12-01 to 2026-12-04:

Sequential and application programs (`--category sequential --category app`, 2026-12-01):
tables unchanged; 230 of 263 certified, all accepted (228 on 2026-11-30, with the size limit
and before the equality node below); 206 certified bounds equal to the analyser's, 14 lower,
among them `susan_median`, a sort of 8 values in a triangular nest, 1,047 → 648 with the
amortised loop rule, validated against its source; **197 validated, none failing** (2026-12-04;
194 on 2026-12-01, before calls in tests were exported),
including `adpcm_dec_main`, `adpcm_enc_main`, `petrinet_main` and
`powerwindow_controlexclusion_main`; 189 with all their callees. Refused (36): divisions or
shifts outside the modelled forms (12), calls of functions without an entry in the
certificate file (11), variables of narrow types (9), a table read (1); 36 on 2026-12-01,
with calls in tests (3).
`ndes_ks` was not validated from 2026-11-29 to 2026-11-30: a loop copied by the lowering of
`n == 1 || n == 2 || ...` into a path that cannot be taken was lowered as `skip` in its dead
node; such loops now keep their code (`minic.c` `ok_or_equalities`).
One function is not certified for a limit of the generator, its work budget
(`mpeg2_dpframe_estimate`; option `cert-budget`). From 2026-11-30 to 2026-12-01 two
functions of `statemate` were not certified either: the lowering of `a == b` as `a <= b`
then `a >= b` copied the else branch, so `statemate`'s chains of tests gave a certificate of
600,000 nodes, 200 MB, that the checker did not read in hours (hence the size limit, option
`cert-max-nodes`, 50,000 nodes); an equality is now one checker node, `iteEq`, its else
branch written once, and `statemate`'s certificates total 35 MB. On GitHub's machines the checker reads
each certificate file in under a minute (`run_tacle.py` checks one file at a time and names
a file it does not finish in `CROSSCHECK_CHECKER_TIMEOUT` seconds).
The run takes 23 to 32 minutes (2026-11-17 and
2026-11-21) with the solver cache and the search budget, which is exhausted in 4 functions
(`mpeg2_dpframe_estimate`, `cjpeg_transupp_do_transverse`, `epic_build_pyr`,
`h264_dec_decode_one_macroblock`; the loop table is the same as without the budget). Set
`CROSSCHECK_TACLE_TIMEOUT` above the default 1,800 s on a loaded machine.

## Sequential and application programs

```bash
python3 benchmarks/tacle/run_tacle.py --category sequential --category app \
    --extra-arg=--gcc-install-dir=/usr/lib/gcc/x86_64-linux-gnu/13 \
    --certificates=DIR --checker=.lake/build/bin/crosscheck-check
```

The 23 *sequential* and 2 *app* programs of TACLeBench (larger: up to 10,000 lines after
concatenation), without annotations, 572 loops with a flow fact:

| | Derived | = flow fact | > flow fact | < flow fact | No bound | Not reached |
|---|---|---|---|---|---|---|
| for every call | 275 | 258 | 8 | 9 | 287 | 10 |
| in context | 333 | 306 | 17 | 10 | | |

(2026-11-28: 330 / 304 / 16 in context before the size bounds of the analyser, which bound
one more loop of `adpcm_dec`, of `adpcm_enc` (both equal to the flow fact) and of
`ammunition` (above it); the bounds for every call are unchanged. The two categories took
699 s instead of 556 s on a 40-core machine, four runs at a time; `cjpeg_transupp` 278 s
instead of 197 s.)

- **Below the flow fact (10 in context), none a counter-example.** Besides the five
  below, a loop of `lift` (`for (lift_level = 1; lift_level < 14; ++lift_level)`, 13
  iterations; flow fact 14) and four more loops of `h264_dec` under `if (smb)`, where
  `smb` is set to 0 and never changed (bound 0: the C test `if (smb)` is now a fact).
  The five of 2026-11-14: `h264_dec`: two loops
  `for (i = 0; i < sizeof(a); ++i)` over `signed char [65][65][2]` and
  `short [2][45][45]` run 8,450 and 8,100 times, the bounds derived; the flow facts say
  33,800 and 16,200. Two loops of `h264_dec_decode_one_macroblock` are in a branch that
  cannot run (`pred_dir = -1` just before `if (pred_dir != 2)`): bound 0. In
  `cjpeg_wrbmp`, the grayscale branch of `write_colormap` is not taken by the program's
  two calls (`cMap = 1`): bound 0 in context. Observed counts were not measured for these
  programs (`measure_loops.py` covers the kernels).
- **No bound** (297 loops for every call): mostly loops over data read from memory,
  global or `struct` counters, pointers and floating-point values, which the analysis
  does not track.
- **Entry functions** bounded without annotation: `adpcm_dec`, `adpcm_enc`, `petrinet`,
  `statemate`.
- **Certificates: 230 of 263 bounded functions, all 230 accepted by the checker**
  (2026-12-01); 206 equal to the plugin's bound, 14 smaller; 167 calls are checked against
  the callee's certificate. Not certified: assignments inside expressions (17), loop tests
  or conditions with a call or an assignment (10), calls with a trusted cost (5), and the
  generator's work budget (1, above). Assignments inside expressions are mostly in `gsm_dec` and
  `gsm_enc` (the macros of the GSM code, e.g. `STEP`, use `*LARc++` inside an expression);
  the calls with a trusted cost are library functions (`susan`: `sqrtf`, `atanf`, `cosf`, …).

## Industrial programs: the `parallel` category (2026-11-17)

```bash
python3 benchmarks/tacle/run_tacle.py --category parallel --extra-arg=... \
    --certificates=DIR --checker=.lake/build/bin/crosscheck-check --minic
```

TACLeBench's `parallel` directory holds three programs derived from industrial systems.
The script builds them as program units (`parallel_units`), with fixes applied to the
copy in the work directory only:

- **ROSACE** (ONERA's flight-controller case study: aircraft dynamics, filters, altitude
  and vertical-speed control laws), five threads, each a program; their own `random` and
  `srandom` clash with the C library's declarations and are renamed in their text.
- **DEBIE** (the DPU software of the DEBIE-1 instrument flown on ESA's PROBA-1; the
  benchmark of the WCET Tool Challenge), with its test harness and the host port
  (`arch/x86`): `void #pragma entrypoint InitHealthMonitoring(void)` is not C (the
  pragma text is removed), and the include guard of `msg_ctrl.h` defines `MSR_CTRL_H`
  instead of `MSG_CTRL_H` (fixed in the copy, so that the files can be concatenated).
- **PapaBench** (Paparazzi UAV autopilot) is left out: it does not compile as
  distributed (`math_papabench.h` is missing, and the fly-by-wire code uses AVR interrupt
  macros); its `Loops_Bounds.txt` would have been a useful reference.

| Program | Functions | Bounded | Certified | Loops with a flow fact | Bounded | = max |
|---|---|---|---|---|---|---|
| ROSACE, each of the 5 threads | 86 | 73 | 73 | 23 | 7 | 1 |
| DEBIE | 187 | 111 | 110 | 76 | 30 | 26 |

All 481 certificates of the run are accepted by the checker (all 476 bounded functions;
DEBIE's `InitData_RAM` since 2026-11-29, when the generator's second attempt learned to fall
back to size facts when the body does not prove the invariant), and **480 are validated against their source, none
failing** (2026-12-30; 335 until 2026-12-28, before stores into types narrower than `int` were described: DEBIE
declares most of its variables `unsigned char`). `Switch_SU_State` was not validated until then: the generator
followed a field read through a pointer as a variable, the exporter did not. The five ROSACE threads share most of their
functions (the filters, the control laws and the single-precision `libm`), so the
functions are counted five times.

What is bounded and what is not:
- In ROSACE every task of the control loop is bounded and certified (filters `*_filter_*`,
  `altitude_hold_*`, `Vz_control`, `Va_control`, `elevator`, `engine`) except
  `aircraft_dynamics`, which calls `cosf`/`sinf` of the bundled `libm`: their argument
  reduction has loops without a bound for an arbitrary `float` (the flow facts give them
  `max 0`: never run on the program's inputs). The scheduler loop of each thread calls
  the tasks through function pointers (`CALL(...)`), which the plugin does not follow.
  Of the 23 loops with a flow fact, 22 are in `libm` (`max 0`); the 7 bounded are
  `libm` loops, bounded for every input (above the flow fact, as expected).
- In DEBIE 30 of the 76 loops with a flow fact are bounded, 26 equal to it; 2 are
  below it: both run `sizeof(telemetry_data)` times, and the structure has 120 bytes on
  the host (x86-64) and 124 in the target build the flow facts were measured on, so the
  bounds hold for the code analysed. Of the 46 loops without a bound (2 not reached by
  the analysis), 29 are in the
  test harness (`*_Tests`, `Send_Patch_*`), 1 in `main`, and 14 in the instrument
  software itself (`HandleHitTrigger` 3, and one each in `RoughLogarithm`, `Check_RAM`,
  `CalculateChecksum`, `Convert_AD`, `PatchCode`, `FindMinQualityRecord`, `ClearEvents`
  and the four tasks); why each is not bounded was not analysed.
- No function hits the search budget.

## Flow facts compared with oRange's (2026-11-14)

```bash
python3 benchmarks/tacle/run_tacle.py --extra-arg=... --flow-facts=DIR   # FFX, in context
python3 benchmarks/tacle/compare_ffx.py DIR                             # vs results/orange/
```

Both FFX files are read the same way (every `<loop>` with `source`, `line` and a numeric
`maxcount`; for oRange the maximum over its calling contexts). On the 29 kernels:
**116 loops bounded in both files, 115 equal** (the loop of `binarysearch`: 29 against
oRange's 5); 30 only in CrossCheck's, 16 only in oRange's. (These are all loops of the files; `tab:tools` counts the 220 loops that have a
flow fact, 114 of them bounded by both.)

## Reading the results

- **Flow facts are a reference, not ground truth.** They describe each program on its
  fixed built-in input, and some are not tight. The one bound *below* a pragma is
  `quicksort_init`, `for (j = 0; j < 20 - 1; j++)`: at most 19 iterations, while the
  pragma says 20. The tool's bound is the correct one.
- **Larger than the pragma (27 loops for every call, 16 in context).** A bound for
  every call covers every admissible argument (`ludcmp`: 99 instead of 5; `minver`: 500
  instead of 3, from its test `side > 500`); in context both become exact, and the bound
  of `ludcmp_main` drops from 22 961 019 to 4 903. What remains in context: three `fft`
  loops (a halving and a doubling loop with the logarithmic bound 11 where the flow fact
  says 10, a loop of step 2 bounded by 1023 where it says 512), the loop of
  `binarysearch`, four `sha` loops and one `bitcount` loop whose flow facts hold for the
  built-in input only, and seven loops of `quicksort` (since 2026-12-11, pointers moved
  in steps of the element size `es`, and recursion inside a loop): the outer loop of
  `quicksort_str` (10 where the flow fact says 8) and the partition loops, bounded by
  the size of the range that the call sorts (341 and 681 in `quicksort_str`, 501 and
  1,000 in `quicksort_vec`) where one pass runs 23 to 250 times on the built-in input.
- **Smaller than the pragma in context (3 loops).** `quicksort_init` (above), the outer
  loop of `quicksort_vec` (10 where the flow fact says 15; the run observes 6) and a
  `sha` loop bounded by 8 where the flow fact says 16; the run observes 8.
- **No bound (87 loops for every call, 69 in context).** `classify_unbounded.py` reads
  the reports of the last run and classifies these loops by the cause that the analyser
  states in its diagnostic (a hint computed where the loop starts, not a proof that no
  bound exists); `--list` prints every loop:
  - **61: a variable of the test has no known range where the loop starts**: a parameter
    with no range known at the call either, a global, a struct field, a value read
    from memory, or a pointer whose range is not known (the partition steps and the string
    comparison of `quicksort`, a pointer comparison in `pm`) (most of `pm`, `md5`, `sha`; the loops of `lms`, `minver` and part of
    `md5` are bounded in context); annotations (`CROSSCHECK_RANGE` /
    `CROSSCHECK_REQUIRE`) would supply these ranges. The guard `i * i <= n` of `prime`
    and the bit normalisation of the soft-float library (`(ix & 0x00800000) == 0`) are
    in this class too, although a range would not be enough for them;
  - **21: the test does not depend on a tracked variable**. By reading the
    sources: 17 have a floating-point or `volatile` counter (`fir2dim` declares its
    counters `register float`; `cosf`, `cubic`, `deg2rad`, `rad2deg`, one loop of `pm`,
    one of `insertsort`), which the analyser does not model; 4 are `while (1)` loops left by `break`
    (two in `quicksort`, one in `md5`, one in `minver`);
  - **5: the variables of the test are bounded but no potential is found**: a limit held
    in a `volatile` global (`fac`) or in a `float` (`fft_exp2f`), a test combined with
    `&` (`filterbank`, 2 loops), insertion sort.
- **Recursion.** `recursion` (Fibonacci) and `fac` are rejected because the recursive
  argument has no range; `recursion` has no loops, so it does not appear in the totals.
- The 9 kernels with a `_main` bound are bounded with **no annotation and no
  assumption**. No timing is implied (see the plugin's README, "Limitations").

## Comparison with other tools (2026-11-13)

`compare_tools.py` compares CrossCheck with five existing analysers on the same 29
kernels (the same concatenated sources, no annotations):

| Tool | Version | What it computes | How it was run |
|---|---|---|---|
| LLVM ScalarEvolution | LLVM 18 | constant maximum trip count of each loop, intraprocedural | live, by `llvm_scev.py` (unoptimised IR + `mem2reg`) |
| KoAT2 | v2.1.0 Docker image | runtime-complexity bound of a function (callees inlined), on an integer program translated from C by llvm2kittel | `koat_in_container.sh`, 60 s per function, container without network |
| CoFloCo | Docker image `afloresmontoya/cofloco` (2021-09-25, digest `sha256:5f9d1664…`) | upper bound on the cost of a cost-equation system (Flores-Montoya & Hähnle, APLAS 2014); one unit per transition | on the **same** llvm2kittel integer programs as KoAT2 (`its_in_container.sh`), converted by CoFloCo's own `interfaces/C2ces`; `cofloco_in_container.sh`, 60 s per step, container without network |
| Infer cost analysis | v1.3.0 | symbolic execution cost of each function, interprocedural | `infer --cost-only`, in a container without network |
| oRange (OTAWA) | source repository `statinf-otawa/orange` at `b2b889f` (2022-11-21), FrontC from IRIT's repository at `635942a` (2023-11-17), OCaml 4.14 | loop bounds of the whole program from `main` (abstract interpretation; de Michiel et al., RTCSA 2008) | `orange_in_container.sh`, 600 s per kernel, container without network; the `loopbound` pragmas are blanked first, since oRange reads them |
| (measurement) | — | largest body-execution count per loop entry, on the built-in input | live, by `measure_loops.py` (instrumented IR, linked with `cc`) |

The answers of KoAT2, CoFloCo, Infer and oRange are stored in `results/` (`koat2/*.tsv`,
`cofloco/*.tsv`, `infer/*.json`, `orange/*.xml`); `results/comparison.json` is the script's output. The cost **units
differ** (CrossCheck: source operations; KoAT2: transitions of the translated
program; Infer: its own instruction count), so the function-level comparison is
only on *whether* a finite bound is found, not on its value.

**Loops** (220 loops with a flow fact; a ScalarEvolution bound of 2^24 or more is
counted as "type range only": it comes from the range of the integer type, which
CrossCheck never uses as a bound; 10 of the 220 loops are in static functions that
are never called, which Clang does not emit, so ScalarEvolution never sees them):

| | CrossCheck, every call | CrossCheck, in context | ScalarEvolution | oRange |
|---|---:|---:|---:|---:|
| bounded | 133 | 151 | 113 (+46 type range only) | 131 |
| equal to the flow fact | 105 | 132 | 108 | 127 |
| larger | 27 | 16 | 5 | 3 |
| smaller | 1 (loose flow fact) | 3 (loose flow facts) | 0 | 1 (wrong bound, see below) |

CrossCheck's bounds for every call and ScalarEvolution's are both obtained from one
function at a time. 104 loops are bounded by both; there the bounds agree on 99,
CrossCheck's is smaller on 4 (loops left by `break`, which must be counted once more
from LLVM's backedge-taken count) and ScalarEvolution's is smaller by one on the doubling
loop of `fft` (10, exact, against the logarithmic bound 11). 29 loops are bounded only by CrossCheck (one more since 2026-11-16: the loop of `binarysearch`): 18 in
`ludcmp` and `minver` (where ScalarEvolution has only the type range, or nothing), two
whose guard combines the counter with another condition (`x && i < 64`,
`m >= 2 && j >= m`), two in `sha`, one in `isqrt`, one empty loop, and four bounded since exact unsigned
division (2026-11-15: in `cosf`, `cubic`, `isqrt`, `quicksort`). 9 are bounded only by ScalarEvolution: the 9 loops with
floating-point counters, which it evaluates exhaustively because start, step and
limit are constants.

**Against executions.** `measure_loops.py` instruments the unoptimised LLVM IR of
each kernel (the loop's preheader resets a counter local to the function activation,
the loop's `for.body` / `while.body` / `do.body` block increments it) and runs the
kernel on its built-in input. This gives, for every loop, the largest number of
body executions in one entry of the loop. 208 of the 220 loops are reached (the
others are in code the input does not execute, e.g. 6 loops of `pm`).
`test_measure_loops.py` runs the instrumentation on a program whose 13 counts are known
by construction (`do` loops, `break`, `continue`, a loop entered several times, nested
loops, recursion, a body that never runs, `while (n-- > 0)`); it is run in CI.

| loops reached (208) | CrossCheck, every call | CrossCheck, in context | ScalarEvolution | oRange | flow fact |
|---|---:|---:|---:|---:|---:|
| bounded | 131 | 151 | 113 | 131 | 208 |
| below the observed count | **0** | **0** | **0** | 1 | 2 |
| equal to it | 103 | 133 | 107 | 127 | 198 |
| above it | 28 | 18 | 6 | 3 | 8 |
| bound / observed: median, geometric mean, max | 1.00, 1.85, 166.7 | 1.00, 1.15, 37.0 | 1.00, 1.02, 3.5 | 1.00, 1.00, 1.2 | 1.00, 1.01, 2.5 |

(Ratios are over the loops with a nonzero count.)

- No bound of CrossCheck (for every call or in context) or of ScalarEvolution is below
  an observed count; `compare_tools.py --check` fails otherwise. One of
  oRange's is: `filterbank` line 94, `while ( filterbank_numiters-- > 0 )` with
  `filterbank_numiters = 2` (set in `filterbank_init`), runs twice; oRange reports
  `maxcount="1"`.
- The two flow facts below the count (`md5` line 562: 256 vs 257, `quicksort` line
  745: 169 vs 170) are `while (1)` loops left by `break`; the flow facts are
  consistent with counting only the iterations that return to the loop head, not
  the last pass that leaves by `break`.
- The flow facts agree with the measurement on 198 loops, which is also a check of
  the instrumentation. Where they are above it (8 loops), the input does not reach
  the documented maximum, e.g. `quicksort_init`'s inner loop: 13 observed, flow fact
  20, CrossCheck 19 (the `for` guard; the `break` on `'\0'` comes earlier on this
  input).
- The observed counts are for one input, so a bound above them is not necessarily
  loose. For the bounds valid for every call, the large ratios are the distance between
  all admissible calls and the calls the program makes: `minver_minver` tests
  `side <= 500` and is called with `side = 3` (500 / 3); `ludcmp` likewise (99 / 5).
  In context these are exact; what remains is `fft`, a linear potential on a
  logarithmic loop (1023 / 10).

**oRange** analyses the whole program from `main`, propagating the values of the
built-in input: its bounds are bounds for the program as given, like the flow facts,
and it agrees with them on 127 of its 131 loops. The comparable CrossCheck bounds are
those in context. Compared loop by loop: 115 loops are bounded by both, with
**identical bounds on 114** (the exception: `binarysearch`, oRange 5, CrossCheck 29, the flow
fact 4) (against CrossCheck's bounds for every call: 87
identical, oRange tighter on 18, in `ludcmp` and `minver`). 16 loops are bounded only
by oRange: 12 with floating-point counters (`cosf`, `deg2rad`, `rad2deg`, `pm`, 8 in
`fir2dim`), loops on a global or `volatile` counter (`insertsort`, and the
wrong `filterbank` bound), and `fft`, `insertsort` (data-dependent or
halving). 36 are bounded only by CrossCheck: 19 in kernels where oRange gives no
result (14 in `quicksort`), 6 with a guard `i < sizeof( a )` (`fir2dim`, `iir`), 4 in `fft`, 5 in `sha`,
1 in `isqrt` and 1 in `md5` (oRange reports `NOCOMP`). oRange gave no result on 5 kernels: `bitonic`, `quicksort` and
`recursion` are rejected ("complex recursivity"), `bitcount` raises an internal
error (`Failure("frontc/iftofor.ml : list_string_of_paire")`), and `cubic` did not
finish in 600 s. It took 251 s on `pm` and at most 7 s on the others.

**Functions** (entry function `<kernel>_main` of the 29 kernels; all 267 functions):

| | CrossCheck | KoAT2 | CoFloCo | Infer |
|---|---:|---:|---:|---:|
| entry functions with a numeric bound | 12 | 5 | 8 | 14 |
| entry functions with a symbolic bound | 0 | 5 | 0 | 2 |
| functions with a numeric / symbolic bound | 165 / 0 | 119 / 23 | 128 / 11 | 190 / 14 |

Reading this table:

- **Infer** bounds the most functions, mainly because it is interprocedural: a
  callee whose loop bound is a parameter (e.g. in `lms`) gets the
  bound from its call site. CrossCheck does the same through calling contexts (it now
  bounds `lms_main`), but the function-level counts here are its bounds for every call.
  But its results are not upper bounds in every case: its documentation
  (https://fbinfer.com/docs/checker-cost, section "Limitations", read 2026-11-16)
  says "We do not handle recursion", and it reports constant costs for the
  recursive `recursion_fib` (13) and `fac_fac` (10), so its result for the
  `recursion` kernel is wrong. It also relies on array accesses being in bounds
  (e.g. the inner loop of `insertsort`).
- **KoAT2** translates C through llvm2kittel (with the Clang 3.4 of the image), which
  keeps only integer variables: values in memory become unknown inputs, hence the
  symbolic bounds in variables `Arg_i` (e.g. `matrix1_main`: `4*Arg_0+2656`). 65
  functions could not be translated or timed out in the translation, and for 23
  KoAT2 timed out or failed. It bounds `prime`, whose guard `i * i <= n` is not affine, which
  neither CrossCheck nor ScalarEvolution does.
- **CoFloCo** analyses the same 202 integer programs as KoAT2, in the same unit
  (transitions), so the values can be compared: of the 117 functions both bound by a
  number, the bounds are equal on 97 and CoFloCo's is smaller on 20 (e.g. `bsort_main`
  40 798 vs 59 900), never larger. It has fewer symbolic answers (11 vs 23). Its 8
  entry-function bounds are CrossCheck's 9 kernels without `st` (timeout).
  Where the two disagree on finiteness, "Infinity" means no bound was found, not
  non-termination: `md5_R_RandomInit`'s program counts down from 16 to 0, CoFloCo
  gives 36, KoAT2 "Infinity".
- **No contradiction.** No function that CrossCheck bounds is reported unbounded
  ("Infinity") by KoAT2 or CoFloCo (where they give no bound, llvm2kittel failed or
  they timed out). Infer finds no bound for one of them,
  `bitcount_bit_shifter`, whose loop guard `i < sizeof(long) * 8` gives CrossCheck's
  bound of 64 (the flow fact says 31: it holds for the benchmark's fixed input).

What this comparison does not show: the tools were not designed for the same
question (WCET-style constant bounds vs. asymptotic complexity vs. cost regression
detection), the kernels are small, and no tool was given annotations or tuned.

## With minimal annotations (2026-11-16)

`run_annotated.py` gives `CROSSCHECK_LOOP_BOUND(n)` (a trusted annotation, listed in the
report's assumptions, no certificate) to the loops that the analyser reports as unbounded
in the functions reached from `main`, with `n` the maximum of the loop's `loopbound`
pragma, until `main` is bounded; then compares every annotated value with the loop counts
observed on the built-in input (`measure_loops.py`).

```bash
python3 benchmarks/tacle/run_annotated.py --clang=$E/clang --opt=$E/opt \
    --extra-arg=--gcc-install-dir=/usr/lib/gcc/x86_64-linux-gnu/13 --json annotated.json
```

| | |
|---|---:|
| `main` bounded without annotations | 10 of 29 kernels |
| with annotations | 23 of 29 (84 annotations in 18 kernels) |
| not bounded: recursion | `bitcount`, `bitonic`, `fac`, `quicksort`, `recursion` |
| not bounded: loops without a flow fact | `lms` (2 loops) |
| annotated values below an observed count | 2: `md5` line 562 (256 < 257), `quicksort` line 745 (169 < 170), the `while (1)` flow facts above |

## History

- 2026-11-21: re-run of every figure above; DEBIE's `Switch_SU_State` found exported and
  not validated (it was not reported before).
- 2026-11-17: solver cache and search budget (the larger programs 88 → 23 minutes;
  `cjpeg_transupp` 2,833 s → 376 s); quadratic bounds in certificates; static locals
  exported (validated: kernels unchanged, larger programs 193 → 194, DEBIE/ROSACE 189 →
  309); the initialisers of static locals no longer charged at every call (5 certified
  bounds 1 to 3 units lower, e.g. `g723_enc_pack_output` 22 → 19).
- 2026-11-16: repeated search for a potential with more candidate invariants (kernels:
  161 of 165 certified instead of 158 of 162, `binarysearch` bounded, the twelfth bounded
  entry function; run time 2.5 → 4 minutes); amortised nests `j < i` (node `whileUp`:
  `ludcmp_main` 3,674 → 3,474); jumps proved in Lean and tracked globals exported
  (kernels validated 147 → 152; larger programs 170 → 178 → 193); the exporter folds
  constants first (`gsm_enc_Weighting_filter`, `8192 >> 1`).
- 2026-11-15: logarithmic potentials and growing logarithmic loops, exact unsigned
  division (certified 158 of 160, then 158 of 162; `fft_main` the eleventh bounded entry
  function); validation against mini-C (kernels 93 validated, larger programs 113);
  amortised loop rule (`ludcmp_main` 4,907 → 3,674, `susan_median` 1,047 → 648).
- 2026-11-14: early exits, `switch`, `&&` tests and unsigned variables in certificates
  (142 → 156 of 158 certified); program certificates (calls checked against summaries);
  globals, fields, tables and C integer tests in the analyser (larger programs: 263 / 252 /
  7 / 4 → 275 / 258 / 8 / 9 for every call, 317 / 297 / 15 / 5 → 330 / 304 / 16 / 10 in
  context).
- 2026-11-28: size bounds in the analyser (a variable changed by at most a constant per
  iteration of a bounded loop): kernels and the parallel category unchanged; larger
  programs 330 / 304 / 16 / 10 → 333 / 306 / 17 / 10 in context.

