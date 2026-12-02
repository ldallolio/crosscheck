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

def lin(sv, c, lv=()): return {"sv": list(sv), "lv": list(lv), "c": c}
def pexp(sv, c): return {"sv": list(sv), "c": c}
def fk(mu, lam): return {"mu": mu, "lam": list(lam)}
def pc(le, fl): return [{"n": 1, "m": [1], "f": fk(*fl)}, {"n": 1, "m": [1], "f": fk(*le)}]
INV = [lin([-1, 0], 0), lin([0, -1], 0)]
def pot(e): return {"k": 0, "es": [e]}
def P(c): return pot(lin([5, 2], c))

inner = {"node": "while", "w": 1, "g": pexp([0, -1], 1), "Ab": P(1),
         "certTest": pc((1, [0, 0, 0]), (1, [0, 5, 2])),
         "certExit": pc((1, [0, 0, 0]), (1, [0, 5, 2])),
         "body": {"node": "weaken", "pre": [lin([-1, 0], 0), lin([0, -1], 1)], "pot": P(1),
                  "post": INV, "potAfter": P(2),
                  "certsPre": [fk(1, [0, 1, 0]), fk(1, [1, 0, 0])],
                  "certPot": pc((1, [0, 0, 0]), (1, [0, 5, 2])),
                  "certsPost": [fk(1, [1, 0]), fk(1, [0, 1])],
                  "certPotAfter": pc((1, [0, 0]), (1, [5, 2])),
                  "c": {"node": "assign", "w": 1, "x": 1, "a": pexp([0, 1], -1),
                        "cert": pc((1, [0, 0]), (1, [5, 2]))}}}
outer = {"node": "while", "w": 1, "g": pexp([-1, 0], 1), "Ab": P(0),
         "certTest": pc((1, [0, 0, 0]), (1, [0, 5, 2])),
         "certExit": pc((1, [0, 5, 2]), (1, [0, 5, 2])),
         "body": {"node": "seq",
                  "c1": {"node": "assign", "w": 1, "x": 0, "a": pexp([1], -1),
                         "cert": pc((1, [0, 0, 0]), (1, [5, 0, 2]))},
                  "mid": [lin([-1, 0], 0), lin([-1, 0], -1), lin([0, -1], 0)], "midPot": P(4),
                  "c2": {"node": "seq",
                         "c1": {"node": "assign", "w": 0, "x": 1, "a": pexp([0, 1], 1),
                                "cert": pc((1, [0, 0, 0]), (1, [5, 0, 2]))},
                         "mid": [lin([-1, 0], 0), lin([-1, 0], -1), lin([0, -1], 1)],
                         "midPot": P(2),
                         "c2": {"node": "weaken", "pre": INV, "pot": P(2),
                                "post": [lin([0, 1], 0)] + INV, "potAfter": P(1),
                                "certsPre": [fk(1, [1, 0, 0]), fk(1, [0, 0, 1])],
                                "certPot": pc((1, [0, 0, 0]), (1, [5, 0, 2])),
                                "certsPost": [fk(1, [0, 1, 0]), fk(1, [0, 0, 1])],
                                "certPotAfter": pc((1, [0, 0, 0]), (1, [0, 5, 2])),
                                "c": inner}}}}
cert = {"function": "nest", "variables": ["a", "b"], "pre": INV, "potential": P(1),
        "post": [lin([1, 0], 0)] + INV, "potential_after": {"k": 0, "es": []}, "program": outer}

def file(c): return {"format": "crosscheck-potential-certificates", "version": 1, "certificates": [c]}

def main():
    out = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".")
    out.mkdir(parents=True, exist_ok=True)
    small = copy.deepcopy(cert); small["potential"] = pot(lin([4, 2], 1))
    leak = copy.deepcopy(cert)
    leak["program"]["body"]["c2"]["c2"]["c"]["certExit"] = pc((1, [0, 0, 0]), (1, [0, 5, 2]))
    leak["program"]["body"]["c2"]["c2"]["potAfter"] = P(3)
    weight = copy.deepcopy(cert); weight["program"]["certTest"][1]["m"] = [2]
    missing = copy.deepcopy(cert); missing["program"]["certTest"].pop()
    cases = {"pot_nest_weight.json": (weight, 1), "pot_nest_missing.json": (missing, 1),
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
