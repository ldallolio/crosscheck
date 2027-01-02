#!/bin/sh
# Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
# Released under the MIT license as described in the file LICENSE.
# Emits the certificates of the example programs and runs the verified Lean
# checker on them. Usage: check_certificates.sh TOOL CHECKER DIRS INCLUDE [clang flags...]
# (DIRS: directories of .cpp files, separated by ':').
# Also writes the certificates with potentials (`pot-certificates`) of every file.
# Fails if the checker rejects a certificate or if fewer than MIN are emitted.
set -eu
tool=$1; checker=$2; dirs=$3; inc=$4; shift 4
out=$(mktemp -d)
trap 'kill $(jobs -p) 2>/dev/null || true; rm -rf "$out"' EXIT
IFS_OLD=$IFS; IFS=:
for d in $dirs; do
  IFS=$IFS_OLD
  for f in "$d"/*.cpp; do
    status=0
    "$tool" --opt=certificates="$out/$(basename "$f" .cpp).json" \
      --opt=pot-certificates="$out/$(basename "$f" .cpp).pot.json" "$f" -- -std=c++20 -I"$inc" "$@" \
      >/dev/null 2>&1 || status=$?
    # 1 = a function was rejected (expected for the rejected_* examples); a signal is a bug.
    if [ "$status" -gt 1 ]; then echo "the tool failed ($status) on $f"; exit 1; fi
  done
done
IFS=$IFS_OLD
"$checker" "$out"/*.json | tee "$out/result.txt"
# The runs that also make graph certificates take most of the time: started here, in parallel, and
# waited for where their output is checked (`graph_done NAME`). `graph_run NAME SOURCE [options]` writes
# $out/gp_NAME.json and $out/g_NAME.json.
certs=$(dirname "$0")/certificates
graph_pids=""
graph_run() {
  name=$1; src=$2; opts=$3; shift 3
  "$tool" --all $opts --opt=minic --opt=pot-certificates="$out/gp_$name.json" \
    --opt=graph-certificates="$out/g_$name.json" "$certs/$src.cpp" -- -std=c++20 -I"$inc" "$@" >/dev/null 2>&1 &
  graph_pids="$graph_pids $name:$!"
}
graph_done() {
  for np in $graph_pids; do
    if [ "${np%%:*}" = "$1" ]; then wait "${np#*:}" || true; fi
  done
}
for f in graph jumps loop_tests triangular; do graph_run "$f" "$f" --opt=symbolic "$@"; done
graph_run log logarithmic "" "$@"
graph_run rng input_ranges "" "$@"
graph_run str strides "" "$@"
graph_run mx maxima "" "$@"
graph_run nlg logproducts "" "$@"
graph_run ms measures "" "$@"
graph_run arr arrays "" "$@"
graph_run ct ctests --opt=symbolic "$@"
graph_run rec recursion --opt=symbolic "$@"
accepted=$(grep -c '^ACCEPTED' "$out/result.txt" || true)
if grep -q '^REJECTED\|^PROGRAM.*REJECTED' "$out/result.txt"; then echo "a certificate was rejected"; exit 1; fi
if [ "$accepted" -lt "${MIN_CERTIFICATES:-15}" ]; then echo "only $accepted certificates"; exit 1; fi
# The amortised nest: at most 1604 for a, b <= 100, below the product bound (41204).
grep -qF -e 'ACCEPTED nest: potential max(0, 12*nest::a + 4*nest::b + 4)' \
  -e 'ACCEPTED nest: potential 4 + max(0, 12*nest::a) + max(0, 4*nest::b)' "$out/result.txt" || { grep nest "$out/result.txt"; echo "amortised nest not certified"; exit 1; }
# A call whose cost depends on its argument, paid by the potential (Lean `PCmd.call`): the
# caller's certificate with potentials is accepted and its program is the lowering of its source.
"$tool" --opt=minic --opt=pot-certificates="$out/calls.pot.json" "$(dirname "$0")/certificates/calls.cpp" \
  -- -std=c++20 -I"$inc" "$@" >/dev/null 2>&1 || true
"$checker" "$out/calls.pot.json" > "$out/calls.txt" || true
grep -qF 'ACCEPTED count_twice: potential 16 + max(0, 12*count_twice::m)' "$out/calls.txt" &&
  grep -q '^VALIDATED count_twice' "$out/calls.txt" || { cat "$out/calls.txt"; echo "call by argument not certified"; exit 1; }
# Calls of functions with only a certificate with potentials, through the summaries their
# certificates give (the callee before its caller in the file, and after it); a lower potential
# of the caller is refused.
for f in zeros4 ones4; do
  grep -qF "ACCEPTED $f: potential 30, at most 30" "$out/calls.txt" && grep -q "^VALIDATED $f" "$out/calls.txt" ||
    { cat "$out/calls.txt"; echo "$f: a call through a summary not certified"; exit 1; }
done
python3 - "$out/calls.pot.json" "$out/w.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
d["certificates"] = [c for c in d["certificates"] if c["function"] == "zeros4"]
assert len(d["certificates"]) == 1 and d["certificates"][0]["potential"]["k"] == 30
d["certificates"][0]["potential"]["k"] = 29
json.dump(d, open(sys.argv[2], "w"))
PY
if "$checker" "$out/w.json" | grep -q '^ACCEPTED zeros4'; then echo "zeros4 with a lower potential was accepted"; exit 1; fi
# With `minic`, the checker compares it with its source (Lean `potValidated_sound`), and
# refuses a source with another weight.
for d in $(printf '%s' "$dirs" | tr ':' ' '); do
  [ -f "$d/amortised.cpp" ] || continue
  "$tool" --opt=minic --opt=pot-certificates="$out/v.json" "$d/amortised.cpp" -- -std=c++20 -I"$inc" "$@" >/dev/null 2>&1 || \
    [ $? -eq 1 ]  # 1: the analysis alone does not bound nest_call
  "$checker" "$out/v.json" | grep -q '^VALIDATED nest' || { echo "amortised nest not validated"; exit 1; }
  "$checker" "$out/v.json" | grep -q '^ACCEPTED nest_call: .*relative to the assumed contracts' || { echo "nest_call not accepted"; exit 1; }
  python3 - "$out/v.json" "$out/w.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
def bump(o):
    if isinstance(o, dict):
        if isinstance(o.get("w"), int):
            o["w"] += 1
            return True
        return any(bump(v) for v in o.values())
    return isinstance(o, list) and any(bump(v) for v in o)
assert bump(d["certificates"][0]["jsource"]["body"])
json.dump(d, open(sys.argv[2], "w"))
PY
  if "$checker" "$out/w.json" >/dev/null; then echo "a changed source was accepted"; exit 1; fi
done
# Nor are they reported as symbolic; a function with a proof is, with a warning (no error).
# Functions that may run forever get none.
"$tool" --all --opt=symbolic --opt=pot-certificates="$out/none.json" --report="$out/none.r" "$(dirname "$0")/pot_rejected.cpp" \
  -- -std=c++20 -I"$inc" "$@" >/dev/null 2>&1 || true
for f in skips_zero grows refills both_ways asks either past_zero; do
  grep -q "\"$f\"" "$out/none.r" || { echo "$f was not analysed"; exit 1; }
done
if grep -q '"symbolic": true' "$out/none.r"; then echo "a function that may run forever is not an error"; exit 1; fi
cat > "$out/swaps.cpp" <<'CPP'
#include <crosscheck/attributes.hpp>
CROSSCHECK_REALTIME int swaps(int x, int y) {
  int t = 0; while (x > 0) { x = x - 1; t = x; x = y; y = t; }
  return 0;
}
CPP
"$tool" --summary --opt=symbolic --opt=minic --opt=pot-certificates="$out/swaps.json" "$out/swaps.cpp" \
  -- -std=c++20 -I"$inc" "$@" >"$out/swaps.txt" 2>&1 || [ $? -eq 1 ]  # 1: no numeric bound
grep -q '^SYMB swaps: no numeric bound; potential' "$out/swaps.txt" && grep -q 'warning: .*crosscheck-check' "$out/swaps.txt" || { cat "$out/swaps.txt"; exit 1; }
if grep -q 'error:' "$out/swaps.txt"; then cat "$out/swaps.txt"; exit 1; fi
"$checker" "$out/swaps.json" | grep -q '^VALIDATED swaps' || { echo "swaps not validated"; exit 1; }
# A number from the potential (TPDB Nested: the analysis finds no bound; Lean
# `checkPot_num_le`): within the deadline 120 a warning, the deadline 119 stays an error.
cat > "$out/nested.cpp" <<'CPP'
#include <crosscheck/attributes.hpp>
#define NESTED(name, d) CROSSCHECK_REALTIME CROSSCHECK_DEADLINE(d) int name(int i, int j) { \
  i = 0; j = 3; while (i < 10) { while (j < 12) { j = j - 1; j = j + 2; } i = i + 1; } return 0; }
NESTED(nested, 120)
NESTED(late, 119)
CPP
"$tool" --summary --opt=symbolic --opt=minic --opt=pot-certificates="$out/nested.json" "$out/nested.cpp" \
  -- -std=c++20 -I"$inc" "$@" >"$out/nested.txt" 2>&1 || [ $? -eq 1 ]
grep -q "warning: .*'nested' .*at most 120 units (deadline 120)" "$out/nested.txt" || { cat "$out/nested.txt"; exit 1; }
grep -q "error: .*late" "$out/nested.txt" || { cat "$out/nested.txt"; exit 1; }
if grep -q "error: .*'nested'" "$out/nested.txt"; then cat "$out/nested.txt"; exit 1; fi
"$checker" "$out/nested.json" >"$out/nested.chk" || true
grep -q '^ACCEPTED nested: potential .*, at most 120$' "$out/nested.chk" && grep -q '^VALIDATED nested' "$out/nested.chk" \
  || { cat "$out/nested.chk"; exit 1; }
# A triangular nest (TPDB PastaA1): the inner loop runs up to the outer counter, so the
# potential is a product of two loop terms, about x*x/2 inner rounds (2 x x with 4 per round),
# not x*x (`refit`'s `pairs`; Lean `polyCheck`).
cat > "$out/tri.cpp" <<'CPP'
#include <crosscheck/attributes.hpp>
int tri(CROSSCHECK_RANGE(0, 100) int x) {
  int y = 0;
  while (x > 0) {
    y = 0;
    while (y < x) y = y + 1;
    x = x - 1;
  }
  return y;
}
CPP
"$tool" --all --opt=symbolic --opt=minic --opt=pot-certificates="$out/tri.json" "$out/tri.cpp" \
  -- -std=c++20 -I"$inc" "$@" >/dev/null 2>&1 || true
"$checker" "$out/tri.json" >"$out/tri.chk" || true
grep -qF 'ACCEPTED tri: potential 4 + max(0, 9*tri::x) + 2 * max(0, tri::x) * max(0, tri::x), at most 20904' "$out/tri.chk" &&
  grep -q '^VALIDATED tri' "$out/tri.chk" || { cat "$out/tri.chk"; echo "triangular nest not certified as a triangle"; exit 1; }
# A certificate with a divisor (Lean `MiniC.scaledValidated_sound`): the bubble sort of
# triangular.cpp needs the halves of a triangle; checked with every cost times 4, it proves the
# bound of the amortised loop rule (94845). Changing the divisor or the number is rejected.
"$tool" --opt=symbolic --opt=minic --opt=pot-certificates="$out/tri_div.json" \
  "$(dirname "$0")/certificates/triangular.cpp" -- -std=c++20 -I"$inc" "$@" >/dev/null 2>&1 || true
"$checker" "$out/tri_div.json" >"$out/tri_div.chk" || true
grep -q '^ACCEPTED bubble: potential (.*) / 4, at most 94845$' "$out/tri_div.chk" &&
  grep -q '^VALIDATED bubble' "$out/tri_div.chk" || { cat "$out/tri_div.chk"; echo "bubble not certified with a divisor"; exit 1; }
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
d = json.load(open(f"{out}/tri_div.json"))
b = next(c for c in d["certificates"] if c["function"] == "bubble")
for name, change in (("five", lambda c: c.update(scale=5)), ("three", lambda c: c.update(scale=3)),
                     ("none", lambda c: c.pop("scale")),
                     ("lower", lambda c: c["numeric"].update(bound=c["numeric"]["bound"] - 1))):
    c = json.loads(json.dumps(b))
    change(c)
    json.dump({**d, "certificates": [c]}, open(f"{out}/tri_div_{name}.json", "w"))
PY
for m in five three none lower; do
  if "$checker" "$out/tri_div_$m.json" | grep -q '^ACCEPTED'; then echo "divisor mutation $m accepted"; exit 1; fi
done
# Recursive functions (Lean `recGroupOk`, `MiniC.recValidated_sound`): each certified with a
# summary of its own and a rank that falls at its calls of itself. Must be rejected: a rank that
# does not fall (a constant), a rank other than the group's, and a smaller bound (constant or
# coefficient).
"$tool" --opt=symbolic --opt=minic --opt=pot-certificates="$out/rec.json" \
  "$(dirname "$0")/certificates/recursion.cpp" -- -std=c++20 -I"$inc" "$@" >/dev/null 2>&1 || true
"$checker" "$out/rec.json" >"$out/rec.chk" || true
for e in 'ACCEPTED fac: potential 5 + max(0, 8*fac::n) (recursive group of 1 function(s))' \
         'ACCEPTED sumto: potential 68 + max(0, 70*sumto::n) (recursive group of 1 function(s))' \
         'ACCEPTED walk: potential 3 + max(0, 6*walk::b) (recursive group of 1 function(s))' \
         'ACCEPTED poll: potential 22 + max(0, 27*poll::n) (recursive group of 1 function(s), relative to the assumed contracts)' \
         'ACCEPTED split: potential 3 + max(0, 23*split::n) (recursive group of 1 function(s))' \
         'ACCEPTED sorter: potential 3 + max(0, 3*sorter::n) + 30 * max(0, sorter::n) * max(0, sorter::n) (recursive group of 1 function(s))' \
         'ACCEPTED rangeDown: potential 6 + max(0, -8*rangeDown::lo + 8*rangeDown::hi) + 8 * max(0, γ3) * max(0, -rangeDown::lo + rangeDown::hi) (recursive group of 1 function(s))'; do
  grep -qF "$e" "$out/rec.chk" || { cat "$out/rec.chk"; echo "recursive function not certified: $e"; exit 1; }
done
if grep -q '^REJECTED\|^NOT VALIDATED' "$out/rec.chk"; then cat "$out/rec.chk"; echo "a recursive certificate was rejected"; exit 1; fi
# no certificate where mini-C cannot describe the call exactly
if grep -q 'swapdown\|breakrec' "$out/rec.chk"; then cat "$out/rec.chk"; echo "a refused recursive call was certified"; exit 1; fi
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
d = json.load(open(f"{out}/rec.json"))
f = next(c for c in d["certificates"] if c["function"] == "poll")
k = f["recursive"]["index"]
def const_rank(c):
    r = {"sv": [], "lv": [], "c": 1}
    c["recursive"]["rank"] = r
    c["recursive"]["group"][0]["rank"] = r
def other_rank(c):
    c["recursive"]["rank"] = {"sv": [], "lv": [2], "c": 0}
def lower_c(c):
    c["contracts"][k]["bound"]["c"] -= 1
def lower_co(c):
    c["contracts"][k]["bound"]["co"][0] -= 1
for name, change in (("rank_const", const_rank), ("rank_other", other_rank), ("bound_c", lower_c),
                     ("bound_co", lower_co)):
    c = json.loads(json.dumps(f))
    change(c)
    json.dump({**d, "certificates": [c]}, open(f"{out}/rec_{name}.json", "w"))
PY
# rangeDown: its summary's bound is in hi - lo, a value the summary defines from its parameters
# (Lean `FunCert.defs`). Must be rejected: the definition removed, the square's coefficient lowered.
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
d = json.load(open(f"{out}/rec.json"))
f = next(c for c in d["certificates"] if c["function"] == "rangeDown")
k = f["recursive"]["index"]
def no_defs(c):
    del c["contracts"][k]["defs"]
def lower_sq(c):
    c["contracts"][k]["bound"]["q"][0][0] -= 1
for name, change in (("no_defs", no_defs), ("lower_sq", lower_sq)):
    c = json.loads(json.dumps(f))
    change(c)
    json.dump({**d, "certificates": [c]}, open(f"{out}/range_{name}.json", "w"))
PY
for m in no_defs lower_sq; do
  if "$checker" "$out/range_$m.json" | grep -q '^ACCEPTED'; then echo "range mutation $m accepted"; exit 1; fi
done
grep -q '^VALIDATED rangeDown' "$out/rec.chk" || { cat "$out/rec.chk"; echo "rangeDown not validated"; exit 1; }
# rangeSort: quicksort's shape, two calls on the parts of the range, a bound with the square of
# hi - lo. Must be rejected: the square's coefficient lowered, the definition of hi - lo removed.
grep -q '^ACCEPTED rangeSort: .*\* max(0, -rangeSort::lo + rangeSort::hi) \* max(0, -rangeSort::lo + rangeSort::hi) (recursive group of 1 function(s))' "$out/rec.chk" &&
  grep -q '^VALIDATED rangeSort' "$out/rec.chk" || { cat "$out/rec.chk"; echo "rangeSort not certified with a square"; exit 1; }
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
d = json.load(open(f"{out}/rec.json"))
f = next(c for c in d["certificates"] if c["function"] == "rangeSort")
k = f["recursive"]["index"]
def lower_sq(c):
    c["contracts"][k]["bound"]["q"][0][0] -= 1
def no_defs(c):
    del c["contracts"][k]["defs"]
for name, change in (("lower_sq", lower_sq), ("no_defs", no_defs)):
    c = json.loads(json.dumps(f))
    change(c)
    json.dump({**d, "certificates": [c]}, open(f"{out}/sort_{name}.json", "w"))
PY
for m in lower_sq no_defs; do
  if "$checker" "$out/sort_$m.json" | grep -q '^ACCEPTED'; then echo "rangeSort mutation $m accepted"; exit 1; fi
done
# copyBytes: a loop up to a 64-bit unsigned size, certified with es <= 2^62 in its precondition.
grep -q '^ACCEPTED copyBytes: potential' "$out/rec.chk" && grep -q '^VALIDATED copyBytes' "$out/rec.chk" ||
  { cat "$out/rec.chk"; echo "copyBytes not certified"; exit 1; }
grep -q '^ACCEPTED copyTwice: potential' "$out/rec.chk" && grep -q '^VALIDATED copyTwice' "$out/rec.chk" ||
  { cat "$out/rec.chk"; echo "copyTwice not certified"; exit 1; }
grep -q '^ACCEPTED scanDo: potential' "$out/rec.chk" && grep -q '^VALIDATED scanDo' "$out/rec.chk" ||
  { cat "$out/rec.chk"; echo "scanDo not certified"; exit 1; }
# splitLoop: quicksort's loop, a call of itself inside a loop on one part of the range. Must be
# rejected: the coefficient of the summary's bound lowered.
grep -q '^ACCEPTED splitLoop: potential .*(recursive group of 1 function(s))' "$out/rec.chk" &&
  grep -q '^VALIDATED splitLoop' "$out/rec.chk" || { cat "$out/rec.chk"; echo "splitLoop not certified"; exit 1; }
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
d = json.load(open(f"{out}/rec.json"))
f = next(c for c in d["certificates"] if c["function"] == "splitLoop")
k = f["recursive"]["index"]
b = f["contracts"][k]["bound"]
if isinstance(b, dict):
    b["co"] = [max(0, x - 1) if x else x for x in b["co"]]
json.dump({**d, "certificates": [f]}, open(f"{out}/split_lower.json", "w"))
PY
if "$checker" "$out/split_lower.json" | grep -q '^ACCEPTED'; then echo "splitLoop mutation lower accepted"; exit 1; fi
# bits: a call of itself on n / 2, bound 3 + 6 log2 max(1, 2 n) (Lean `FunCert.lgb`, `FnRule`).
# Must be rejected: the logarithm's coefficient or the constant lowered, the logarithm removed,
# the value 2 n defined as n (the last call, on 0, no longer frees a unit), a rule `lgDown` (which
# frees a unit) replaced by `lgUp` with no shift.
grep -qF 'ACCEPTED bits: potential 3 + 6 * log2(max(1, 2*bits::n))' "$out/rec.chk" &&
  grep -q '^VALIDATED bits' "$out/rec.chk" || { cat "$out/rec.chk"; echo "bits not certified with a logarithm"; exit 1; }
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
d = json.load(open(f"{out}/rec.json"))
f = next(c for c in d["certificates"] if c["function"] == "bits")
k = f["recursive"]["index"]
def lower_lg(c):
    c["contracts"][k]["lgb"][0][0] -= 1
def lower_c(c):
    b = c["contracts"][k]["bound"]
    if isinstance(b, int): c["contracts"][k]["bound"] = b - 1
    else: b["c"] -= 1
def no_lgb(c):
    del c["contracts"][k]["lgb"]
def def_n(c):
    for e in c["contracts"][k]["defs"]:
        e["lv"] = [x // 2 for x in e["lv"]]
def half_same(c):
    def walk(x):
        if isinstance(x, dict):
            if x.get("rule") == "lgDown":
                x["rule"] = "lgUp"
                x["k"] = 0
                return True
            return any(walk(v) for v in x.values())
        if isinstance(x, list):
            return any(walk(v) for v in x)
        return False
    assert walk({k2: v for k2, v in c.items() if k2 != "contracts"})
for name, change in (("lower_lg", lower_lg), ("lower_c", lower_c), ("no_lgb", no_lgb), ("def_n", def_n),
                     ("half_same", half_same)):
    c = json.loads(json.dumps(f))
    change(c)
    json.dump({**d, "certificates": [c]}, open(f"{out}/bits_{name}.json", "w"))
PY
for m in lower_lg lower_c no_lgb def_n half_same; do
  if "$checker" "$out/bits_$m.json" | grep -q '^ACCEPTED'; then echo "bits mutation $m accepted"; exit 1; fi
done
for m in rank_const rank_other bound_c bound_co; do
  if "$checker" "$out/rec_$m.json" | grep -q '^VALIDATED' && "$checker" "$out/rec_$m.json" | grep -q '^ACCEPTED'; then
    echo "recursion mutation $m accepted"; exit 1
  fi
done
# Groups of functions that call each other: both functions of each group accepted together;
# rejected when the file lacks the certificate of one of them, or when a rank does not fall at
# the call from one to the other.
for f in even odd ping pong; do
  grep -q "^ACCEPTED $f: .*(recursive group of 2 function(s))" "$out/rec.chk" &&
    grep -q "^VALIDATED $f" "$out/rec.chk" || { cat "$out/rec.chk"; echo "group function $f not certified"; exit 1; }
done
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
d = json.load(open(f"{out}/rec.json"))
ping = next(c for c in d["certificates"] if c["function"] == "ping")
pong = next(c for c in d["certificates"] if c["function"] == "pong")
json.dump({**d, "certificates": [ping]}, open(f"{out}/grp_alone.json", "w"))
p2, q2 = json.loads(json.dumps(ping)), json.loads(json.dumps(pong))
for c in (p2, q2):  # pong's rank 2k - 1 everywhere: pong(k) -> ping(k + 1) no longer falls
    for g in c["recursive"]["group"]:
        if g["index"] == pong["recursive"]["index"]:
            g["rank"] = {"sv": [], "lv": [2], "c": -1}
q2["recursive"]["rank"] = {"sv": [], "lv": [2], "c": -1}
json.dump({**d, "certificates": [p2, q2]}, open(f"{out}/grp_rank.json", "w"))
PY
for m in alone rank; do
  if "$checker" "$out/grp_$m.json" | grep -q '^ACCEPTED'; then echo "group mutation $m accepted"; exit 1; fi
done
# The frame (Lean `PCmd.frame`): not validated when the source's call has no frame; rejected
# when the part of the potential kept across the call is changed.
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
d = json.load(open(f"{out}/rec.json"))
f = next(c for c in d["certificates"] if c["function"] == "split")
def unframe(j):
    if isinstance(j, dict):
        if j.get("s") == "frame":
            return unframe(j["body"])
        return {k: unframe(v) for k, v in j.items()}
    if isinstance(j, list):
        return [unframe(v) for v in j]
    return j
def kept(j):
    if isinstance(j, dict):
        if j.get("node") == "frame":
            j["kept"]["k"] += 1
            return True
        return any(kept(v) for v in j.values())
    if isinstance(j, list):
        return any(kept(v) for v in j)
    return False
a = json.loads(json.dumps(f)); a["jsource"] = unframe(a["jsource"])
assert a["jsource"] != f["jsource"]
b = json.loads(json.dumps(f)); assert kept(b["program"])
json.dump({**d, "certificates": [a]}, open(f"{out}/frame_source.json", "w"))
json.dump({**d, "certificates": [b]}, open(f"{out}/frame_kept.json", "w"))
PY
if "$checker" "$out/frame_source.json" | grep -q '^VALIDATED'; then echo "a source without its frame validated"; exit 1; fi
if "$checker" "$out/frame_kept.json" | grep -q '^ACCEPTED'; then echo "a frame with a changed kept part accepted"; exit 1; fi
# A bound with a square: rejected with its square's coefficient one smaller.
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
d = json.load(open(f"{out}/rec.json"))
f = next(c for c in d["certificates"] if c["function"] == "sorter")
k = f["recursive"]["index"]
f["contracts"][k]["bound"]["q"][0][0] -= 1
json.dump({**d, "certificates": [f]}, open(f"{out}/square_lower.json", "w"))
PY
if "$checker" "$out/square_lower.json" | grep -q '^ACCEPTED'; then echo "a smaller square accepted"; exit 1; fi
# TPDB Loopus2014_ex1 (a call behind `&&` in a test, run only when the first part holds) and
# DivMinus2 (a loop left when `ytmp != 0` fails: `ytmp = 0` once its exit flag is set), and
# amir2's `while (x5-- > 0)` (`while (x5 > 0) { x5--; ... } x5--`, a bound x1 + x5*x2).
cat > "$out/gap.cpp" <<'CPP'
#include <crosscheck/attributes.hpp>
CROSSCHECK_COST(1) int nondet();
void loopus(CROSSCHECK_RANGE(-1000, 1000) int n) {
  int a = n, b = 0;
  while (a > 0) { a--; b++;
    while (b > 0) { b--;
      for (int i = n - 1; i > 0; i--) if (a > 0 && nondet() > 0) { a--; b++; } } }
}
int divminus(CROSSCHECK_RANGE(-1000, 1000) int x, CROSSCHECK_RANGE(-1000, 1000) int y) {
  int ytmp = 0, res = 0;
  while (x >= y && y > 0) {
    ytmp = y;
    while (ytmp != 0) { if (ytmp > 0) { ytmp = ytmp - 1; x = x - 1; } else { ytmp = ytmp + 1; x = x + 1; } }
    res = res + 1;
  }
  return res;
}
void grows(CROSSCHECK_RANGE(-1000, 1000) int x5, CROSSCHECK_RANGE(-1000, 1000) int x1,
           CROSSCHECK_RANGE(-1000, 1000) int x2) {
  while (x5-- > 0) x1 = x1 + x2;
  while (x1 > 0) x1--;
}
CPP
"$tool" --all --opt=symbolic --opt=minic --opt=pot-certificates="$out/gap.json" "$out/gap.cpp" \
  -- -std=c++20 -I"$inc" "$@" >/dev/null 2>&1 || [ $? -eq 1 ]
"$checker" "$out/gap.json" >"$out/gap.chk" || true
for f in loopus divminus grows; do
  grep -q "^ACCEPTED $f: potential .*, at most" "$out/gap.chk" && grep -q "^VALIDATED $f" "$out/gap.chk" \
    || { cat "$out/gap.chk"; echo "$f not certified"; exit 1; }
done
# Ordinary certificates in symbolic mode of loops left by `break` or `return` (TPDB
# speedSingleSingle2, t62, cBench_noiseTickSize): the potential not negative as a candidate invariant, the entry's facts weakened by
# the exit flag, decrease 1 for the product bound. Bounds in the parameters, checked.
cat > "$out/brk.cpp" <<'CPP'
#include <crosscheck/attributes.hpp>
CROSSCHECK_COST(1) int nondet();
int single(int n, int m) {
  int x, y;
  if (n < 0 || m < 0) return 0;
  x = 0; y = 0;
  while (nondet() > 0) {
    if (x < n) { x++; y++; }
    else if (y < m) { x++; y++; }
    else break;
  }
  return 0;
}
void meet(int l, int h) {
  if (l >= h) return;
  for (;;) {
    do { l++; } while (l < h && nondet() > 0);
    do { h--; } while (l < h && nondet() > 0);
    if (l >= h) break;
  }
}
// A `do` loop left by `return` (TPDB cBench_noiseTickSize): its first iteration lowered
// before the loop, which then starts from `i < d`, as the elimination of jumps writes it.
void ticks(int d) {
  int i, j;
  i = j = 0;
  do {
    if (nondet()) { i++; j = 0; }
    if (j++ > 10000) return;
  } while (i < d);
}
// A potential shown positive, or bounded, only once the test has passed (TPDB heapsort,
// Loopus2011_ex3): the loop once per side of a comparison of its test, `if (g) L else L`,
// the copy where the loop is not entered a dead body.
int heap(int size) {
  int i = 1, l, max;
  while (size > 0 && i >= 1) {
    l = 2 * i;
    if (l <= size) {
      if (nondet() > 0) max = l; else max = i;
    } else max = i;
    if (i != max) {
      if (max < 1 || max > size) return 0;
      i = max;
    } else return 0;
  }
  return 0;
}
void band(int x, int b) {
  while (0 < x && x < 255) {
    if (b) x = x + 1;
    else x = x - 1;
  }
}
// A direction fixed on entry (TPDB speed_pldi09_fig4_5): a potential per case of `dir`, its
// bound `n - m` found by the projection that substitutes the equalities first.
void walk(int n, int m, int dir) {
  if (0 >= m) return;
  if (m >= n) return;
  int i = m;
  while (0 < i && i < n) {
    if (dir == 1) i++;
    else i--;
  }
}
CPP
"$tool" --all --opt=symbolic --opt=minic --opt=certificates="$out/brk.json" "$out/brk.cpp" \
  -- -std=c++20 -I"$inc" "$@" >/dev/null 2>&1 || [ $? -eq 1 ]
"$checker" "$out/brk.json" >"$out/brk.chk" || true
for f in single meet ticks heap band walk; do
  grep -q "^ACCEPTED $f: bound .*max(0," "$out/brk.chk" || { cat "$out/brk.chk"; echo "$f not certified"; exit 1; }
done
for f in ticks heap band walk; do
  grep -q "^VALIDATED $f" "$out/brk.chk" || { cat "$out/brk.chk"; echo "$f not validated"; exit 1; }
done
# An exponential term (Lean `Fac.pow`, Paper I `prop:pot-exp`): a value doubled n times, then
# counted down, costs 2^n x; TPDB amir6 (a Fibonacci-like recurrence).
cat > "$out/exp.cpp" <<'CPP'
#include <crosscheck/attributes.hpp>
CROSSCHECK_COST(1) int nondet();
void doubles(int n, int x) {
  while (n > 0) { n = n - 1; x = 2 * x; }
  while (x > 0) x--;
}
void small(CROSSCHECK_RANGE(0, 5) int n, CROSSCHECK_RANGE(0, 10) int x) {
  while (n > 0) { n = n - 1; x = 2 * x; }
  while (x > 0) x--;
}
void fib(int x4, int x1, int x2, int x3) {
  while (x4-- > 0) { if (nondet()) { x2 = x1 + x2 + x3; } else { x1 = x2; x2 = x3; } }
  while (x2 > 0) x2--;
}
CPP
"$tool" --all --opt=symbolic --opt=minic --opt=pot-certificates="$out/exp.json" "$out/exp.cpp" \
  -- -std=c++20 -I"$inc" "$@" >/dev/null 2>&1 || [ $? -eq 1 ]
"$checker" "$out/exp.json" >"$out/exp.chk" || true
for f in doubles fib; do
  grep -q "^ACCEPTED $f: potential .*2^max(0, " "$out/exp.chk" && grep -q "^VALIDATED $f" "$out/exp.chk" \
    || { cat "$out/exp.chk"; echo "$f not certified with an exponential term"; exit 1; }
done
# with small ranges, a number (Lean `checkPot_num_le`, the term at most b^E p)
grep -q "^ACCEPTED small: potential .*2^max(0, .*, at most [0-9]*" "$out/exp.chk" && grep -q "^VALIDATED small" "$out/exp.chk" \
  || { cat "$out/exp.chk"; echo "small: no number from its exponential term"; exit 1; }
if grep -q '"function"' "$out/none.json"; then echo "a bound for a function that may run forever"; exit 1; fi
# The loop tests split in the body.
for f in call_second call_first either_one after before up; do
  grep -q "^VALIDATED $f:" "$out/result.txt" && grep -q "^ACCEPTED $f: potential" "$out/result.txt" || { echo "$f not certified"; exit 1; }
done
# Arrays (Lean `checkPotA_sound`, `MiniC.potValidatedA_sound`): a loop whose length is read from an
# array (compressed sparse rows), bounded by `n + nnz`, not `n * nnz`, given the properties of
# `CROSSCHECK_FORALL`. Must be rejected: the term of the array removed from the potential, the
# property `rowStart[j] <= nnz` removed, a cell moved to another element.
"$tool" --opt=symbolic --opt=minic --opt=pot-certificates="$out/arr.json" \
  "$(dirname "$0")/certificates/arrays.cpp" -- -std=c++20 -I"$inc" "$@" >/dev/null 2>&1 || true
"$checker" "$out/arr.json" >"$out/arr.chk" || true
grep -qF 'ACCEPTED spmv: potential 18 + max(0, 15*spmv::n) + max(0, -10*rowStart[0] + 10*γ2)' "$out/arr.chk" &&
  grep -q '^VALIDATED spmv' "$out/arr.chk" || { cat "$out/arr.chk"; echo "spmv not certified"; exit 1; }
grep -qF 'ACCEPTED rows: potential 15 + max(0, 15*rows::n) + max(0, -7*rowStart[0] + 7*γ2)' "$out/arr.chk" &&
  grep -q '^VALIDATED rows' "$out/arr.chk" || { cat "$out/arr.chk"; echo "rows not certified"; exit 1; }
grep -qF 'ACCEPTED clearRows: potential 13 + max(0, 12*clearRows::n) + max(0, -6*rowStart[0] + 6*γ2)' "$out/arr.chk" &&
  grep -q '^VALIDATED clearRows' "$out/arr.chk" || { cat "$out/arr.chk"; echo "clearRows not certified"; exit 1; }
grep -q '^ASSUMED  array property of spmv' "$out/arr.chk" || { cat "$out/arr.chk"; echo "spmv: properties not shown"; exit 1; }
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
d = json.load(open(f"{out}/arr.json"))
f = next(c for c in d["certificates"] if c["function"] == "spmv")
def no_term(c):
    c["potential"]["es"] = [e for e in c["potential"]["es"] if not any(e["lv"])]
def no_bound(c):
    c["arrays"]["properties"] = [p for p in c["arrays"]["properties"] if not any(p["fact"]["lv"])]
def moved(c):
    c["arrays"]["cells"][0]["idx"]["c"] += 1
for name, change in (("no_term", no_term), ("no_bound", no_bound), ("moved", moved)):
    c = json.loads(json.dumps(f))
    change(c)
    json.dump({**d, "certificates": [c]}, open(f"{out}/arr_{name}.json", "w"))
PY
for m in no_term no_bound moved; do
  if "$checker" "$out/arr_$m.json" | grep -q '^ACCEPTED'; then echo "array mutation $m accepted"; exit 1; fi
done
# Trusted assumptions in the source (`CROSSCHECK_ASSUME`, Lean `MStmt.assume`): validated, printed as
# ASSUMED, the bounds relative to them, in the three formats. Must be rejected: the assumption
# removed from the source or weakened, in each format.
"$tool" --all --opt=minic --opt=certificates="$out/as_c.json" --opt=pot-certificates="$out/as_p.json" \
  --opt=graph-certificates="$out/as_g.json" "$(dirname "$0")/certificates/assume.cpp" -- -std=c++20 -I"$inc" "$@" \
  >/dev/null 2>&1 || true
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
def walk(x, f):
    if isinstance(x, dict):
        if x.get("s") == "assume": f(x)
        for v in x.values(): walk(v, f)
    elif isinstance(x, list):
        for v in x: walk(v, f)
def drop(a): a["cs"] = []
def weaken(a):
    for c in a["cs"]: c["b"] = {"e": "add", "a": c["b"], "b": {"e": "lit", "k": 1}}
for kind in "cpg":
    for name, change in (("drop", drop), ("weaken", weaken)):
        d = json.load(open(f"{out}/as_{kind}.json"))
        fns = [f for p in d["programs"] for f in p["functions"]] if kind == "c" else d["certificates"]
        for f in fns:
            for k in ("source", "jsource"):
                if k in f: walk(f[k], change)
        json.dump(d, open(f"{out}/as_{kind}_{name}.json", "w"))
PY
for k in c p g; do
  "$checker" "$out/as_$k.json" >"$out/as_$k.chk" || { cat "$out/as_$k.chk"; echo "assumptions: refused ($k)"; exit 1; }
  for f in count_input $([ "$k" = g ] && echo refill); do  # (refill: by the graph engine only)
    grep -q "^ASSUMED  condition in $f (CROSSCHECK_ASSUME): " "$out/as_$k.chk" &&
      grep -q "^ACCEPTED $f: .*(relative to the assumed .*conditions)" "$out/as_$k.chk" ||
      { cat "$out/as_$k.chk"; echo "$f: assumption not shown ($k)"; exit 1; }
    [ "$k" = g ] || grep -q "^VALIDATED $f:" "$out/as_$k.chk" || { cat "$out/as_$k.chk"; echo "$f not validated ($k)"; exit 1; }
    for m in drop weaken; do
      [ "$k" = g ] && verdict=ACCEPTED || verdict=VALIDATED
      if { "$checker" "$out/as_${k}_$m.json" || true; } | grep -q "^$verdict $f:"; then
        echo "$f: accepted with its assumption changed in the source ($k, $m)"; exit 1
      fi
    done
  done
done
# Certificates on the graph (option graph-certificates; Lean `MiniC.graphValidated_sound`): every
# function of graph.cpp, jumps.cpp and loop_tests.cpp accepted; the subtractive gcd and the minimum
# by copies split on the sign of x - y; meet with a divisor (2); doublingNest with a linear bound
# (no product: the term 2n - lim of the doubled limit); halvingInLoop (a logarithm in a loop); twoNests
# (two nests one after the other, searched by parts); bsearch (a fact
# rounded once); callShift (an unsigned parameter without a range in the precondition). Must be rejected: the bound of `sum`
# or of `minimum`
# lowered by one (as `GraphExamples.sum_low_rejected`), a split removed from a case tree, a copy's
# source node changed, a case tree dropped, a fact added to a copy's invariant, the source changed,
# the divisor of meet doubled or 0.
for f in graph jumps loop_tests triangular; do
  graph_done "$f"
  "$checker" "$out/g_$f.json" >"$out/g_$f.chk" || { cat "$out/g_$f.chk"; echo "a graph certificate of $f rejected"; exit 1; }
done
for f in dirloop flagged sum seqLoops gcd siftAll minimum halvingInLoop unevenSteps bitReverse twoNests bsearch shiftOnly callShift stepNest; do
  grep -q "^ACCEPTED $f: graph certificate" "$out/g_graph.chk" || { cat "$out/g_graph.chk"; echo "$f: no graph certificate"; exit 1; }
done
grep -q "^ACCEPTED growingStep: graph certificate of [0-9]* node copies, bound [0-9]* + max(0, [0-9]*\*growingStep::x)\( (.*\)\?$" "$out/g_graph.chk" ||
  { grep growingStep "$out/g_graph.chk"; echo "growingStep: not one term"; exit 1; }
# a callee in its calling context (`ctxCallee@1`, n = 5) used as the caller's contract
grep -q "^ACCEPTED ctxCallee@1: graph certificate" "$out/g_graph.chk" &&
  grep "^ACCEPTED ctxCaller: graph certificate" "$out/g_graph.chk" | grep -q "at most [0-9]\{1,3\} " ||
  { grep ctx "$out/g_graph.chk"; echo "ctxCaller: not certified with its callee in context"; exit 1; }
# callees called with the bound of their graph certificate, lower than their summary: a number
# (geoSum) and a bound in the parameter without a product (catchUp)
grep "^ACCEPTED geoSumCaller: graph certificate" "$out/g_graph.chk" | grep -q "at most 1[0-9]\{4\} " &&
  grep "^ACCEPTED catchUpCaller: graph certificate" "$out/g_graph.chk" | grep -qv ') \* max' ||
  { grep "geoSum\|catchUp" "$out/g_graph.chk"; echo "geoSumCaller, catchUpCaller: not the callees' graph bounds"; exit 1; }
grep "^ACCEPTED twoWays: graph certificate" "$out/g_graph.chk" | grep -qv ') \* max' ||
  { grep twoWays "$out/g_graph.chk"; echo "twoWays: no linear graph certificate"; exit 1; }
grep "^ACCEPTED meet: graph certificate" "$out/g_graph.chk" | grep -q "at most [1-4][0-9][0-9][0-9]\$" ||
  { grep meet "$out/g_graph.chk"; echo "meet: not below 5000"; exit 1; }
grep -q "^ACCEPTED bitReverse: graph certificate.*at most 1926\$" "$out/g_graph.chk" ||
  { grep bitReverse "$out/g_graph.chk"; echo "bitReverse: i += 2 paid twice"; exit 1; }
# insertion sort (triangular.cpp): the triangle of products of two terms, its coefficients snapped
# to fractions fine enough for a comparison with no slack (the linear search pays a rectangle)
grep -q "^ACCEPTED insertion: graph certificate.*at most 90296\$" "$out/g_triangular.chk" ||
  { grep insertion "$out/g_triangular.chk"; echo "insertion: not the triangle"; exit 1; }
# bubble (triangular.cpp): 9.5 per square kept with its divisor, not rounded up to 10 (99,805)
grep -q "^ACCEPTED bubble: graph certificate.*at most 94855\$" "$out/g_triangular.chk" ||
  { grep bubble "$out/g_triangular.chk"; echo "bubble: the coefficients rounded up"; exit 1; }
# three (triangular.cpp): a nest of three loops, the inner counts following the outer counters;
# the products of summed loop counts give its cubic cost (16,076 with products of two terms)
grep -q "^ACCEPTED three: graph certificate.*at most 12393\$" "$out/g_triangular.chk" ||
  { grep three "$out/g_triangular.chk"; echo "three: not the cubic sum"; exit 1; }
# guarded (triangular.cpp): the same with `if (i != 0)` around the innermost loop, not a counter
grep -q "^ACCEPTED guarded: graph certificate.*at most 10309[0-9][0-9]\$" "$out/g_triangular.chk" ||
  { grep guarded "$out/g_triangular.chk"; echo "guarded: a test in the body taken as a counter"; exit 1; }
grep -q "^ACCEPTED twoCounts: graph certificate.*at most 430\$" "$out/g_graph.chk" ||
  { grep twoCounts "$out/g_graph.chk"; echo "twoCounts: the fractions not kept"; exit 1; }
grep -q "^ACCEPTED mixGrow: graph certificate.*at most 786501\$" "$out/g_graph.chk" ||
  { grep mixGrow "$out/g_graph.chk"; echo "mixGrow: the denominator not kept as the divisor"; exit 1; }
grep -q "^ACCEPTED twoPhases: graph certificate.*max(0, 8\*twoPhases::x + 8)" "$out/g_graph.chk" ||
  { grep twoPhases "$out/g_graph.chk"; echo "twoPhases: x not paid once"; exit 1; }
grep "^ACCEPTED onePhase: graph certificate" "$out/g_graph.chk" | grep -qv ') \* max' ||
  { grep onePhase "$out/g_graph.chk"; echo "onePhase: no linear graph certificate"; exit 1; }
grep "^ACCEPTED rectNest: graph certificate" "$out/g_graph.chk" | grep -qv ') \* max([^)]*) \* max' ||
  { grep rectNest "$out/g_graph.chk"; echo "rectNest: not a product of two"; exit 1; }
grep "^ACCEPTED doublingNest: graph certificate" "$out/g_graph.chk" | grep -qv ') \* max' ||
  { grep doublingNest "$out/g_graph.chk"; echo "doublingNest: no linear graph certificate"; exit 1; }
grep -q "^ACCEPTED halvingInLoop: graph certificate.*at most 2654$" "$out/g_graph.chk" ||
  { grep halvingInLoop "$out/g_graph.chk"; echo "halvingInLoop: not 50 rounds of i += 2"; exit 1; }
grep -q "^ACCEPTED unevenSteps: graph certificate.*at most 80$" "$out/g_graph.chk" ||
  { grep unevenSteps "$out/g_graph.chk"; echo "unevenSteps: not 3 rounds of 3"; exit 1; }
grep -q "^ACCEPTED halvesByTest: graph certificate.*bound [0-9]* + 9 \* log2(max(1, halvesByTest::last))" "$out/g_graph.chk" ||
  { grep halvesByTest "$out/g_graph.chk"; echo "halvesByTest: no logarithm"; exit 1; }
for f in brk cont find both sw nested fallthrough cont_while clip; do
  grep -q "^ACCEPTED $f: graph certificate" "$out/g_jumps.chk" || { cat "$out/g_jumps.chk"; echo "$f: no graph certificate"; exit 1; }
done
grep -q "^ACCEPTED either_one: graph certificate" "$out/g_loop_tests.chk" || { echo "either_one: no graph certificate"; exit 1; }
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
d = json.load(open(f"{out}/g_graph.json"))
cert = {c["function"]: c for c in d["certificates"]}
def low(c):
    c["bound"]["k"] -= 1
def unsplit(c):
    for k in c["copies"]:
        if "split" in k["tree"]:
            k["tree"] = k["tree"]["then"]
            return
    raise SystemExit("no split in the gcd certificate")
def src(c):
    c["nodes"][1]["src"] += 1
def drop(c):
    c["copies"].pop()
def fact(c):
    c["nodes"][1]["inv"].append({"sv": [], "lv": [], "c": 0} | {"c": 1})
def source(c):
    s = json.dumps(c["jsource"]).replace('"k": 1}', '"k": 2}', 1)
    if s == json.dumps(c["jsource"]):
        raise SystemExit("no literal 1 in the source")
    c["jsource"] = json.loads(s)
def scale2(c):
    if c.get("scale", 1) < 2:
        raise SystemExit("meet: no divisor")
    c["scale"] *= 2
def scale0(c):
    c["scale"] = 0
for fn, name, change in (("sum", "low", low), ("gcd", "unsplit", unsplit), ("dirloop", "src", src),
                         ("sum", "drop", drop), ("sum", "fact", fact), ("sum", "source", source),
                         ("meet", "scale2", scale2), ("meet", "scale0", scale0), ("minimum", "minlow", low)):
    c = json.loads(json.dumps(cert[fn]))
    change(c)
    json.dump({**d, "certificates": [c]}, open(f"{out}/gm_{name}.json", "w"))
PY
for m in low unsplit src drop fact source scale2 scale0 minlow; do
  if "$checker" "$out/gm_$m.json" | grep -q '^ACCEPTED'; then echo "graph mutation $m accepted"; exit 1; fi
done

# Logarithmic terms in graph certificates (Lean `FnRule`: `lgUp`, `lgDown`, `lgUb`): halvings, digits
# and stages of logarithmic.cpp accepted with a logarithm (stages: a number below 100), doubling with
# the logarithm of a quotient. Must be rejected: a shift `k` of `lgDown` one larger (frees more than the
# division gives), the `k` of `lgUb` one smaller (the number below the logarithm's largest value), the
# shift of a `down` over denominators one larger, the denominators removed.
graph_done log
"$checker" "$out/g_log.json" >"$out/g_log.chk" || { cat "$out/g_log.chk"; echo "a graph certificate of logarithmic.cpp rejected"; exit 1; }
grep -q "^ACCEPTED halvings: graph certificate.*log2(" "$out/g_log.chk" ||
  { cat "$out/g_log.chk"; echo "halvings: no logarithmic graph certificate"; exit 1; }
# digits: a division by 10, counted in base 10 (39 in base 2); tripling: `len *= 3`, in base 3
for f in "digits 35" "tripling 47"; do
  grep -q "^ACCEPTED ${f% *}: graph certificate.*at most ${f#* }\$" "$out/g_log.chk" ||
    { cat "$out/g_log.chk"; echo "${f% *}: not at most ${f#* }"; exit 1; }
done
# doubling: `len <<= 1` up to n - 1, a logarithm of a quotient, log2((2n - 2) / len) (Lean `Fac.lg`):
# a number below 100 (a linear potential gives 11993)
grep -Eq "^ACCEPTED doubling: graph certificate of [0-9]+ node copies, bound [0-9]{1,2}," "$out/g_log.chk" ||
  { cat "$out/g_log.chk"; echo "doubling: no logarithmic graph certificate"; exit 1; }
# stages: `len >>= 2` from 1024, a number below 100 (a linear potential gives 6144)
grep -Eq "^ACCEPTED stages: graph certificate of [0-9]+ node copies, bound [0-9]{1,2}," "$out/g_log.chk" ||
  { cat "$out/g_log.chk"; echo "stages: no logarithmic graph certificate"; exit 1; }
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
d = json.load(open(f"{out}/g_log.json"))
cert = {c["function"]: c for c in d["certificates"]}
def bump(key, field, by):
    def change(c):
        found = []
        def walk(x):
            if isinstance(x, dict):
                if x.get("rule") == key and not found:
                    x[field] += by
                    found.append(1)
                for v in x.values(): walk(v)
            elif isinstance(x, list):
                for v in x: walk(v)
        walk(c)
        if not found: raise SystemExit(f"no rule {key}")
    return change
def bumpQuot(c):  # the shift of a `down` rule over denominators, one larger
    found = []
    def walk(x):
        if isinstance(x, dict):
            if x.get("rule") == "lgDown" and "d" in x and not found:
                x["k"] += 1
                found.append(1)
            for v in x.values(): walk(v)
        elif isinstance(x, list):
            for v in x: walk(v)
    walk(c)
    if not found: raise SystemExit("no down rule over denominators")
def dropDen(c):  # the logarithms of the numerators alone (`len` no longer divides)
    found = []
    def walk(x):
        if isinstance(x, dict):
            if "log" in x and "d" in x:
                del x["d"]
                found.append(1)
            for v in x.values(): walk(v)
        elif isinstance(x, list):
            for v in x: walk(v)
    walk(c)
    if not found: raise SystemExit("no logarithm of a quotient")
def setBase(b):  # every logarithm in another base
    def change(c):
        found = []
        def walk(x):
            if isinstance(x, dict):
                if x.get("log", 2) != 2:
                    x["log"] = b
                    found.append(1)
                for v in x.values(): walk(v)
            elif isinstance(x, list):
                for v in x: walk(v)
        walk(c)
        if not found: raise SystemExit("no logarithm of another base")
    return change
for fn, name, change in (("tripling", "base4", setBase(4)), ("tripling", "base1", setBase(1)), ("halvings", "down", bump("lgDown", "k", 1)), ("digits", "bound", bump("lgUb", "k", -1)),
                         ("doubling", "quot", bumpQuot), ("doubling", "noden", dropDen)):
    c = json.loads(json.dumps(cert[fn]))
    change(c)
    json.dump({**d, "certificates": [c]}, open(f"{out}/glm_{name}.json", "w"))
PY
for m in down bound quot noden base4 base1; do
  if "$checker" "$out/glm_$m.json" | grep -q '^ACCEPTED'; then echo "logarithm mutation $m accepted"; exit 1; fi
done

# Inputs with ranges (input_ranges.cpp): bounds over the inputs with their numbers under the ranges.
# Must be rejected: the number lowered, the ranges taken out of the precondition.
graph_done rng
"$checker" "$out/g_rng.json" >"$out/g_rng.chk" || { cat "$out/g_rng.chk"; echo "a graph certificate of input_ranges.cpp rejected"; exit 1; }
python3 - "$out" <<'PY'
import copy, json, re, sys
out = sys.argv[1]
chk = open(f"{out}/g_rng.chk").read()
for f, limit in (("advance", 25000), ("toward", 7100), ("grid", 16100000), ("upBy", 2010000),
                 ("divisors", 2010000), ("fourDeep", 700000000000), ("largeSteps", 250)):
    m = re.search(rf"^ACCEPTED {f}: graph certificate .*at most (\d+)", chk, re.M)
    if not m or int(m.group(1)) > limit:
        sys.exit(f"{f}: no graph certificate at most {limit}:\n{chk}")
# of two bounds with the same number, the lower formula: `5 + 2009 n`, not the constant 2,009,005
m = re.search(r"^ACCEPTED upBy: graph certificate .*bound (.*), at most", chk, re.M)
if not m or "upBy::n" not in m.group(1):
    sys.exit(f"upBy: the bound does not depend on n:\n{chk}")
d = json.load(open(f"{out}/g_rng.json"))
c0 = next(c for c in d["certificates"] if c["function"] == "advance")
low, free = copy.deepcopy(c0), copy.deepcopy(c0)
low["numeric"]["bound"] = int(low["numeric"]["bound"]) - 1
free["pre"] = [e for e in free["pre"] if abs(int(e.get("c", 0))) < 1000]
assert len(free["pre"]) < len(c0["pre"])
for name, c in (("low", low), ("free", free)):
    json.dump({**d, "certificates": [c]}, open(f"{out}/g_rng_{name}.json", "w"))
PY
for m in low free; do
  if "$checker" "$out/g_rng_$m.json" | grep -q '^ACCEPTED'; then echo "input range mutation $m accepted"; exit 1; fi
done

# Maxima of two loop terms (Lean `facVal`, `Poly.exMax_checks`): one factor with two forms, no sum of the
# two inputs. Refused: a lower weight, a form left out, a form lowered by one.
graph_done mx
"$checker" "$out/g_mx.json" >"$out/g_mx.chk" || { cat "$out/g_mx.chk"; echo "a graph certificate of maxima.cpp rejected"; exit 1; }
grep -qF 'ACCEPTED either: graph certificate of' "$out/g_mx.chk" && grep -qF 'bound 7 + 8 * max(0, either::n, either::m)' "$out/g_mx.chk" &&
  grep -qF 'bound 4 + 4 * max(0, -goesOn::x + goesOn::n, -goesOn::x + goesOn::m)' "$out/g_mx.chk" ||
  { cat "$out/g_mx.chk"; echo "a maximum of loop terms is missing"; exit 1; }
for m in weight form lower; do
  python3 - "$out/g_mx.json" "$out/g_mx_$m.json" "$m" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
n = 0
for c in d["certificates"]:
    for t in c["bound"].get("po", []):
        for i, f in enumerate(t["fs"]):
            if not isinstance(f, list): continue
            n += 1
            if sys.argv[3] == "weight": t["q"] -= 1
            elif sys.argv[3] == "form": t["fs"][i] = f[0]
            else: f[1]["c"] -= 1
assert n == 2, n
json.dump(d, open(sys.argv[2], "w"))
PY
  if "$checker" "$out/g_mx_$m.json" | grep -q '^ACCEPTED'; then echo "maxima.cpp with another $m was accepted"; exit 1; fi
done

# A logarithm times a loop term (Lean `nlog_checks`): the three nests of logproducts.cpp in n log n. Refused:
# the product's weight lowered, its logarithm in base 4, the logarithm's place taken by a constant.
graph_done nlg
"$checker" "$out/g_nlg.json" >"$out/g_nlg.chk" || { cat "$out/g_nlg.chk"; echo "a graph certificate of logproducts.cpp rejected"; exit 1; }
for f in levels searches passes; do
  grep -Eq "^ACCEPTED $f: graph certificate .* bound .* log2\\(max\\(1, [^)]*\\)\\) \\* max\\(0, " "$out/g_nlg.chk" &&
    ! grep "^ACCEPTED $f:" "$out/g_nlg.chk" | grep -Eq "max\\(0, [^)]*\\) \\* max\\(0, " ||
    { cat "$out/g_nlg.chk"; echo "$f: no bound in n log n"; exit 1; }
done
for m in weight base gone; do
  python3 - "$out/g_nlg.json" "$out/g_nlg_$m.json" "$m" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
n = 0
for c in d["certificates"]:
    for t in c["bound"].get("po", []):
        if len(t["fs"]) < 2 or not any(isinstance(f, dict) and "log" in f for f in t["fs"]): continue
        n += 1
        if sys.argv[3] == "weight": t["q"] -= 1
        else:
            for i, f in enumerate(t["fs"]):
                if "log" in f:
                    if sys.argv[3] == "base": f["log"] = 4
                    else: t["fs"][i] = {"sv": [], "lv": [], "c": 1}
assert n >= 3, n
json.dump(d, open(sys.argv[2], "w"))
PY
  if "$checker" "$out/g_nlg_$m.json" | grep -q '^ACCEPTED'; then echo "logproducts.cpp with another $m was accepted"; exit 1; fi
done

# The loops' measures as terms, and the number as the search's objective: measures.cpp.
graph_done ms
"$checker" "$out/g_ms.json" >"$out/g_ms.chk" || { cat "$out/g_ms.chk"; echo "a graph certificate of measures.cpp rejected"; exit 1; }
for f in "speeds 100" "parts 420000"; do
  n=$(sed -n "s/^ACCEPTED ${f% *}: graph certificate.*at most \\([0-9]*\\).*/\\1/p" "$out/g_ms.chk")
  { [ -n "$n" ] && [ "$n" -le "${f#* }" ]; } || { cat "$out/g_ms.chk"; echo "${f% *}: not at most ${f#* }"; exit 1; }
done

# A fact that holds after both branches of `x < 8 ? x : 8` and that neither has: `blocks`.
grep -q '^ACCEPTED blocks: graph certificate' "$out/g_ms.chk" || { cat "$out/g_ms.chk"; echo "blocks: no graph certificate"; exit 1; }
# An inner loop that moves the outer loop's counter (the search loop by loop): `movesOuter`.
grep -q '^ACCEPTED movesOuter: graph certificate' "$out/g_ms.chk" || { cat "$out/g_ms.chk"; echo "movesOuter: no graph certificate"; exit 1; }
# What limits a counter reaches it through assignments (`kFlowVars`), a variable without a fact where
# its loop starts: `addsUp`, `gaps`.
for f in addsUp gaps; do
  grep -q "^ACCEPTED $f: graph certificate" "$out/g_ms.chk" || { cat "$out/g_ms.chk"; echo "$f: no graph certificate"; exit 1; }
done

# C that only graph certificates take (`minic::Inputs::forGraph`): ctests.cpp. Must have none: the
# loops whose test or `continue` goes the wrong way. Must be rejected: the `break` or the `continue`
# of the source exchanged for the other, a skipped call's cost left out of the bound.
graph_done ct
"$checker" "$out/g_ct.json" >"$out/g_ct.chk" || { cat "$out/g_ct.chk"; echo "a graph certificate of ctests.cpp rejected"; exit 1; }
for f in doBreak doContinue skippedOr skippedElse countsDown halfOf; do
  grep -q "^ACCEPTED $f: graph certificate" "$out/g_ct.chk" || { cat "$out/g_ct.chk"; echo "$f: no graph certificate"; exit 1; }
done
if grep -q '^ACCEPTED rejected' "$out/g_ct.chk"; then cat "$out/g_ct.chk"; echo "a loop without a bound in ctests.cpp got one"; exit 1; fi
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
def exchange(x, a, b):
    if isinstance(x, dict):
        if x.get("j") == a: x["j"] = b
        for v in x.values(): exchange(v, a, b)
    elif isinstance(x, list):
        for v in x: exchange(v, a, b)
def lower(c):
    c["bound"]["es"][0]["sv" if any(c["bound"]["es"][0].get("sv", [])) else "lv"] = [
        v - 1 if v > 0 else v for v in c["bound"]["es"][0]["sv" if any(c["bound"]["es"][0].get("sv", [])) else "lv"]]
for name, f, change in (("break", "doBreak", lambda c: exchange(c["jsource"], "break", "continue")),
                        ("continue", "doContinue", lambda c: exchange(c["jsource"], "continue", "break")),
                        ("call", "skippedOr", lower)):
    d = json.load(open(f"{out}/g_ct.json"))
    d["certificates"] = [c for c in d["certificates"] if c["function"] == f]
    assert len(d["certificates"]) == 1, f
    before = json.dumps(d)
    change(d["certificates"][0])
    assert json.dumps(d) != before, name
    json.dump(d, open(f"{out}/g_ct_{name}.json", "w"))
PY
for m in break continue call; do
  if "$checker" "$out/g_ct_$m.json" | grep -q '^ACCEPTED'; then echo "ctests.cpp with another $m was accepted"; exit 1; fi
done

# Quotients by a variable (Lean `Cell.den`, `QuotRule`, `quotFacts`): the functions of strides.cpp,
# far below what a constant step gives. Must be rejected: the bound lowered, the rule of one step
# claiming one more iteration, a quotient's denominator or numerator changed, the quotients taken for
# elements of an array, the facts removed.
graph_done str
"$checker" "$out/g_str.json" >"$out/g_str.chk" || { cat "$out/g_str.chk"; echo "a graph certificate of strides.cpp rejected"; exit 1; }
python3 - "$out" <<'PY'
import json, re, sys
out = sys.argv[1]
chk = open(f"{out}/g_str.chk").read()
for f, limit in (("round1", 40000), ("marks", 250000), ("butterflies", 250000)):
    m = re.search(rf"^ACCEPTED {f}: graph certificate .*at most (\d+)", chk, re.M)
    if not m or int(m.group(1)) > limit:
        sys.exit(f"{f}: no graph certificate at most {limit}:\n{chk}")
d = json.load(open(f"{out}/g_str.json"))
c0 = next(c for c in d["certificates"] if c["function"] == "round1")
def rules(x, kind=None):
    if isinstance(x, dict):
        if x.get("node") == "quotFact":
            for r in x["rules"]:
                if kind is None or r["rule"] == kind: yield r
        for v in x.values(): yield from rules(v, kind)
    elif isinstance(x, list):
        for v in x: yield from rules(v, kind)
def low(c): c["numeric"]["bound"] -= 200
def step(c): next(r for r in rules(c, "le") if r["k"] == 1)["k"] = 2
def den(c): c["arrays"]["cells"][0]["den"]["c"] += 1
def num(c): c["arrays"]["cells"][0]["idx"]["c"] += 1
def array(c):
    for x in c["arrays"]["cells"]: x.pop("den", None); x["arr"] = 0
def nofacts(c):
    def go(x):
        if isinstance(x, dict):
            if x.get("node") == "quotFact": x["rules"] = []
            for v in x.values(): go(v)
        elif isinstance(x, list):
            for v in x: go(v)
    go(c)
for name, change in (("low", low), ("step", step), ("den", den), ("num", num), ("array", array), ("nofacts", nofacts)):
    c = json.loads(json.dumps(c0)); change(c)
    json.dump({**d, "certificates": [c]}, open(f"{out}/g_str_{name}.json", "w"))
PY
for m in low step den num array nofacts; do
  if { "$checker" "$out/g_str_$m.json" || true; } | grep -q '^ACCEPTED'; then echo "quotient mutation $m accepted"; exit 1; fi
done

# Arrays in graph certificates (Lean `GraphCert.arrays`, `checkPotR` with the cells, theorem
# `MiniC.graphValidated_sound`): spmv, rows and clearRows of arrays.cpp accepted. Must be rejected:
# a property of the arrays removed (the bound needs `rowStart[j] <= nnz`), the arrays removed, a
# cell moved to another index.
graph_done arr
"$checker" "$out/g_arr.json" >"$out/g_arr.chk" || { cat "$out/g_arr.chk"; echo "a graph certificate of arrays.cpp rejected"; exit 1; }
for f in spmv rows clearRows; do
  grep -q "^ACCEPTED $f: graph certificate" "$out/g_arr.chk" || { cat "$out/g_arr.chk"; echo "$f: no graph certificate"; exit 1; }
done
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
d = json.load(open(f"{out}/g_arr.json"))
c0 = next(c for c in d["certificates"] if c["function"] == "rows")
def no_prop(c):
    c["arrays"]["properties"] = [p for p in c["arrays"]["properties"] if p["fact"]["lv"] == []]
def no_arrays(c):
    del c["arrays"]
def move_cell(c):
    c["arrays"]["cells"][0]["idx"]["c"] += 1
for name, change in (("no_prop", no_prop), ("no_arrays", no_arrays), ("move_cell", move_cell)):
    c = json.loads(json.dumps(c0))
    change(c)
    json.dump({**d, "certificates": [c]}, open(f"{out}/gam_{name}.json", "w"))
PY
for m in no_prop no_arrays move_cell; do
  if "$checker" "$out/gam_$m.json" | grep -q '^ACCEPTED'; then echo "graph arrays mutation $m accepted"; exit 1; fi
done

# Recursion in graph certificates (Lean `recGraphOk`, `recGraphGroupOk`, theorem
# `MiniC.recGraph_sound`): each function of a group checked on its graph with the group's summaries
# and ranks, its bound at most its summary's. Must be rejected: a rank that does not fall (a
# constant), a lower summary bound, a group with a member missing (odd without even), a graph
# bound above the summary's, and rangeSort's divisor (2: its bound is twice its summary's) changed
# to 1 or 3.
graph_done rec
"$checker" "$out/g_rec.json" >"$out/g_rec.chk" || { cat "$out/g_rec.chk"; echo "a graph certificate of recursion.cpp rejected"; exit 1; }
for f in fac sumto walk poll even odd ping pong split sorter rangeDown rangeSort splitLoop lastRound bits; do
  grep -q "^ACCEPTED $f: graph certificate.*(recursive group of" "$out/g_rec.chk" || { cat "$out/g_rec.chk"; echo "$f: no recursive graph certificate"; exit 1; }
done
python3 - "$out" <<'PY'
import json, sys
out = sys.argv[1]
d = json.load(open(f"{out}/g_rec.json"))
cert = {c["function"]: c for c in d["certificates"]}
def const_rank(cs):
    c = cs[0]
    r = {"sv": [], "lv": [], "c": 1}
    c["recursive"]["rank"] = r
    c["recursive"]["group"][0]["rank"] = r
def lower_c(cs):
    c = cs[0]
    c["contracts"][c["recursive"]["index"]]["bound"]["c"] -= 1
def high_bound(cs):
    cs[0]["bound"]["k"] = cs[0]["bound"]["k"] + 1000
def scale_to(k):
    def f(cs):
        assert cs[0].get("scale", 1) == 2, cs[0].get("scale", 1)
        cs[0]["scale"] = k
    return f
for name, fns, change in (("rank_const", ["fac"], const_rank), ("lower_c", ["poll"], lower_c),
                          ("no_partner", ["odd"], lambda cs: None), ("high_bound", ["fac"], high_bound),
                          ("scale_one", ["rangeSort"], scale_to(1)), ("scale_three", ["rangeSort"], scale_to(3))):
    cs = [json.loads(json.dumps(cert[f])) for f in fns]
    change(cs)
    json.dump({**d, "certificates": cs}, open(f"{out}/grm_{name}.json", "w"))
PY
for m in rank_const lower_c no_partner high_bound scale_one scale_three; do
  if "$checker" "$out/grm_$m.json" | grep -q '^ACCEPTED'; then echo "graph recursion mutation $m accepted"; exit 1; fi
done
