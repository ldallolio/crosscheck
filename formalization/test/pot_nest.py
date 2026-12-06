#!/usr/bin/env python3
# Copyright (c) 2026 Luca Dall'Olio. MIT license.
"""The amortised nest of Lean `PotChecker.nestCert` as a certificate file with potentials
(format `crosscheck-potential-certificates`), and must-be-rejected mutations: written to
the directory given as argument, then checked by `crosscheck-check` if a path to it is given.

    while (a > 0) { a = a - 1; b = b + 1; while (b > 0) b = b - 1; }   from a, b >= 0

The checker must accept the potential 5a + 2b + 1 and reject 4a + 2b + 1, and reject the
certificate when the inner loop's exit potential is raised (it would leave more than it has).
"""
import copy, json, pathlib, subprocess, sys

# (variables 0 and 1 are reserved by the comparison with the source: a = x2, b = x3)
def lin(sv, c, lv=()): return {"sv": [0, 0, *sv] if sv else [], "lv": list(lv), "c": c}
def pexp(sv, c): return {"sv": [0, 0, *sv], "c": c}
def fk(mu, lam): return {"mu": mu, "lam": list(lam)}
# A comparison of potentials is a tree of cases (Lean `CaseTree`, `potLeT`), as in Lean
# `PotChecker.nestCert`: `fix` a sign proved by a certificate, then a `leaf` certificate; a
# certificate is `n * f + r = sum c * product of facts` (`cs`: weight, fact indices).
def hc(cs): return {"n": 1, "r": 0, "cs": [{"c": c, "f": list(f)} for c, f in cs]}
def L(sv, c): return {"sv": [0, 0, *sv] if sv else [], "lv": [], "c": c}
def fix(sv, c, cs, t): return {"fix": {"e": L(sv, c), "s": 1, "c": hc(cs), "t": t}}
def leaf(cs): return {"leaf": hc(cs)}
def qc(t): return {"poly": t}
INV = [lin([-1, 0], 0), lin([0, -1], 0)]
def pot(e): return {"k": 0, "es": [e]}
def P(c): return pot(lin([5, 2], c))

def var(x): return {"e": "var", "x": x}
def lit(k): return {"e": "lit", "k": k}
def assign(w, x, op): return {"j": "basic", "s": {"s": "assign", "w": w, "x": x, "e": {"e": op, "a": var(x), "b": lit(1)}}}
def loop(x, js): return {"j": "loop", "w": 1, "cs": [{"c": "cmp", "op": ">", "a": var(x), "b": lit(0)}],
                         "body": {"j": "seq", "js": js}}
SOURCE = {"ret": 9, "body": {"j": "seq", "js": [
    loop(2, [assign(1, 2, "sub"), assign(0, 3, "add"), loop(3, [assign(1, 3, "sub")])])]}}

inner = {"node": "while", "w": 1, "g": pexp([0, -1], 1), "Ab": P(1),
         "certTest": qc(fix([5, 2], 1, [(2, [0]), (5, [1]), (3, [])], fix([5, 2], 2, [(1, [3]), (1, [])], leaf([(1, [6])])))),
         "certExit": qc(fix([5, 2], 1, [(5, [1]), (2, [2]), (1, [])], fix([5, 2], 2, [(1, [3]), (1, [])], leaf([(1, [6])])))),
         "body": {"node": "weaken", "pre": [lin([-1, 0], 0), lin([0, -1], 1)], "pot": P(1),
                  "post": INV, "potAfter": P(2),
                  "certsPre": [fk(1, [0, 1, 0]), fk(1, [1, 0, 0])],
                  "certPot": qc(fix([5, 2], 1, [(2, [0]), (5, [1]), (3, [])], leaf([(1, [5])]))),
                  "certsPost": [fk(1, [1, 0]), fk(1, [0, 1])],
                  "certPotAfter": qc(fix([5, 2], 2, [(5, [0]), (2, [1]), (2, [])], leaf([(1, [4])]))),
                  "c": {"node": "assign", "w": 1, "x": 3, "a": pexp([0, 1], -1),
                        "cert": qc(fix([5, 2], 0, [(5, [0]), (2, [1]), (2, [])], fix([5, 2], 1, [(1, [2]), (1, [])], leaf([(1, [5])]))))}}}
outer = {"node": "while", "w": 1, "g": pexp([-1, 0], 1), "Ab": P(0),
         "certTest": qc(fix([5, 2], 0, [(5, [0]), (2, [2]), (5, [])], fix([5, 2], 1, [(1, [3]), (1, [])], leaf([(1, [6])])))),
         "certExit": qc(fix([], 0, [], fix([5, 2], 1, [(5, [1]), (2, [2]), (1, [])], leaf([(1, [6]), (5, [1]), (2, [2])])))),
         "body": {"node": "seq",
                  "c1": {"node": "assign", "w": 1, "x": 2, "a": pexp([1], -1),
                         "cert": qc(fix([5, 2], -1, [(5, [0]), (2, [2]), (4, [])], fix([5, 2], 0, [(1, [3]), (1, [])], leaf([(1, [6])]))))},
                  "mid": [lin([-1, 0], 0), lin([-1, 0], -1), lin([0, -1], 0)], "midPot": P(4),
                  "c2": {"node": "seq",
                         "c1": {"node": "assign", "w": 0, "x": 3, "a": pexp([0, 1], 1),
                                "cert": qc(fix([5, 2], 4, [(5, [0]), (2, [2]), (4, [])], leaf([(1, [5])])))},
                         "mid": [lin([-1, 0], 0), lin([-1, 0], -1), lin([0, -1], 1)],
                         "midPot": P(2),
                         "c2": {"node": "weaken", "pre": INV, "pot": P(2),
                                "post": [lin([0, 1], 0)] + INV, "potAfter": P(1),
                                "certsPre": [fk(1, [1, 0, 0]), fk(1, [0, 0, 1])],
                                "certPot": qc(fix([5, 2], 2, [(5, [0]), (2, [2]), (4, [])], leaf([(1, [5])]))),
                                "certsPost": [fk(1, [0, 1, 0]), fk(1, [0, 0, 1])],
                                "certPotAfter": qc(fix([5, 2], 1, [(5, [1]), (2, [2]), (1, [])], leaf([(1, [5])]))),
                                "c": inner}}}}
cert = {"function": "nest", "variables": ["?choice", "?cost", "a", "b"], "pre": INV, "potential": P(1),
        "post": [lin([1, 0], 0)] + INV, "potential_after": {"k": 0, "es": []}, "program": outer,
        "jsource": SOURCE}

def file(c): return {"format": "crosscheck-potential-certificates", "version": 2, "certificates": [c]}

def main():
    out = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".")
    out.mkdir(parents=True, exist_ok=True)
    small = copy.deepcopy(cert); small["potential"] = pot(lin([4, 2], 1))
    leak = copy.deepcopy(cert)
    leak["program"]["body"]["c2"]["c2"]["potAfter"] = P(3)
    # a weight changed, a product left out, in the outer loop's test
    weight = copy.deepcopy(cert); weight["program"]["certTest"]["poly"]["fix"]["c"]["cs"][0]["c"] = 4
    missing = copy.deepcopy(cert); missing["program"]["certTest"]["poly"]["fix"]["c"]["cs"].pop(0)
    nosource = copy.deepcopy(cert); del nosource["jsource"]
    other = copy.deepcopy(cert); other["jsource"]["body"]["js"][0]["cs"][0]["op"] = ">="
    cases = {"pot_nest_nosource.json": (nosource, 1), "pot_nest_other.json": (other, 1),
             "pot_nest_weight.json": (weight, 1), "pot_nest_missing.json": (missing, 1),
             "pot_nest_ok.json": (cert, 0), "pot_nest_small.json": (small, 1),
             "pot_nest_leak.json": (leak, 1)}
    for name, (c, _) in cases.items():
        (out / name).write_text(json.dumps(file(c), indent=1) + "\n")
    if len(sys.argv) > 2:
        bad = 0
        for name, (_, want) in cases.items():
            r = subprocess.run([sys.argv[2], str(out / name)], capture_output=True, text=True)
            print(name, r.returncode, r.stdout.strip())
            if r.returncode != want:
                bad += 1
        sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
