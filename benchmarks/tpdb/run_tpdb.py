#!/usr/bin/env python3
# Copyright (c) 2026 Luca Dall'Olio. MIT licence (see the repository's LICENSE).
"""CrossCheck on the C programs of the complexity category of the Termination
Problem Database (TPDB, directory Complexity_C_Integer), the benchmark set on which
complexity analysers such as KoAT2 and CoFloCo are evaluated in the Termination
Competition. Compared with KoAT2 and CoFloCo, whose answers are read from results/
(produced by tools_in_containers.sh).

TPDB is not copied into this repository; a pinned revision is fetched (sparse) into
.cache/ (gitignored).

The programs are functions with integer parameters and nondeterministic values
(__VERIFIER_nondet_int), and their costs are symbolic (e.g. O(n)). CrossCheck derives
numeric bounds only, so it is run in two modes:

  as-is    the file unchanged (compiled as C), like the other tools;
  bounded  a minimal harness, compiled as C++ for the annotation macros: every `int`
           parameter gets CROSSCHECK_RANGE(-K, K), every value assigned from
           __VERIFIER_nondet_int() gets CROSSCHECK_ASSUME(-K <= v && v <= K), and
           __VERIFIER_nondet_int gets CROSSCHECK_COST(1). A bound found in this mode
           means CrossCheck bounds the loops for inputs in [-K, K]; it is not an
           asymptotic bound, and it is compared with the other tools only on
           whether a bound is found.

The entry function of a file is the defined function that no other function of the
file calls (the last one if there are several).
"""

import argparse
import collections
import concurrent.futures
import hashlib
import json
import pathlib
import re
import shutil
import subprocess
import sys
import time

REPO = "https://github.com/TermCOMP/TPDB"
REV = "bf19a3c906ac76a49251779e41c3adf144caa16c"  # master, 2025-08-19
SUBDIR = "Complexity_C_Integer"
HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
K = 1000

FUNC_DEF = re.compile(r"^((?:[A-Za-z_][\w \t\*]*?)?)\b([A-Za-z_]\w*)\s*\(([^()]*)\)[ \t]*(\{|$)", re.M)
CALL = re.compile(r"\b([A-Za-z_]\w*)\s*\(")
PROTO = re.compile(r"^\s*(?:extern\s+)?(?:int|unsigned|unsigned\s+int|long|_Bool|bool)\s+([A-Za-z_]\w*)\s*\([^()]*\)\s*;", re.M)
KEYWORDS = {"if", "while", "for", "switch", "return", "sizeof", "else"}


def fetch(cache: pathlib.Path) -> pathlib.Path:
    src = cache / "TPDB"
    if not (src / ".git").exists():
        src.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "init", "-q"], cwd=src, check=True)
        subprocess.run(["git", "sparse-checkout", "set", "--no-cone", f"/{SUBDIR}/"], cwd=src, check=True)
    head = subprocess.run(["git", "rev-parse", "-q", "--verify", "HEAD"], cwd=src,
                          capture_output=True, text=True).stdout.strip()
    if head != REV:
        subprocess.run(["git", "fetch", "-q", "--depth", "1", "--filter=blob:none", REPO, REV], cwd=src, check=True)
        subprocess.run(["git", "checkout", "-q", "--detach", REV], cwd=src, check=True)
    return src / SUBDIR


def strip_comments(text):
    text = re.sub(r"/\*.*?\*/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    return re.sub(r"//[^\n]*", "", text)


def definitions(text):
    """Names of the functions defined in the file, in order."""
    out = []
    for m in FUNC_DEF.finditer(text):
        name = m.group(2)
        if name in KEYWORDS or m.group(1).strip() in ("return", "else"):
            continue
        rest = text[m.end(3):]
        if re.match(r"\)\s*\{", rest) or re.match(r"\)\s*\n\s*\{", rest):
            out.append(name)
    return out


def entry_function(text):
    text = strip_comments(text)
    defs = definitions(text)
    # a definition's own header also matches CALL: a function called nowhere else occurs once
    counts = collections.Counter(m.group(1) for m in CALL.finditer(text))
    roots = [d for d in defs if counts[d] <= 1]
    return (roots or defs or [None])[-1]


def inputs_as_parameters(text, externs):
    """The `symbolic` mode: in the entry function, a value read from an undefined function
    (a nondeterministic input) before the first loop becomes a parameter, `x = nondet();`
    being replaced by `x = in_k;`. The competition's tools treat these values as inputs
    of the program too; a certified bound can only mention parameters. Values read inside
    or after a loop are left as they are. `main` is renamed `main_` (it gets parameters)."""
    entry = entry_function(text)
    if not externs or entry is None:
        return text
    for m in FUNC_DEF.finditer(text):
        if m.group(2) == entry and m.group(4) == "{":
            break
    else:
        return text
    loop = re.compile(r"\b(while|for|do)\b").search(text, m.end())
    end = loop.start() if loop else len(text)
    k = [0]
    def sub(a):
        k[0] += 1
        return f"{a.group(1)}in_{k[0]};"
    head = re.sub(r"(=\s*)(?:%s)\s*\(\s*\)\s*;" % "|".join(map(re.escape, externs)), sub, text[m.end():end])
    if not k[0]:
        return text
    old = m.group(3).strip()
    ps = ([] if old in ("", "void") else [old]) + [f"int in_{i}" for i in range(1, k[0] + 1)]
    name = "main_" if entry == "main" else entry
    return text[:m.start()] + f"{m.group(1)}{name}({', '.join(ps)}){m.group(4)}" + head + text[end:]


def harness(text, ranges=True):
    """The `bounded` mode: ranges on int parameters and nondeterministic values. Without
    `ranges` (the `symbolic` mode): only the unit cost of the undefined functions."""
    text = strip_comments(text)
    defs = set(definitions(text))
    externs = [n for n in PROTO.findall(text) if n not in defs]
    def params(m):
        ps = []
        for p in m.group(3).split(","):
            q = p.strip()
            if ranges and re.fullmatch(r"(?:signed\s+)?int\s+[A-Za-z_]\w*", q):
                q = f"CROSSCHECK_RANGE(-{K}, {K}) {q}"
            ps.append(q)
        return f"{m.group(1)}{m.group(2)}({', '.join(ps)}){m.group(4)}"
    if not ranges:
        text = inputs_as_parameters(text, externs)
    out = FUNC_DEF.sub(lambda m: params(m) if m.group(2) not in KEYWORDS else m.group(0), text)
    # functions declared but not defined (nondeterministic values): unit cost, and a
    # range on every variable assigned from one of them
    out = PROTO.sub(lambda m: "CROSSCHECK_COST(1) " + m.group(0).lstrip() if m.group(1) in externs else m.group(0), out)
    if externs and ranges:
        assign = re.compile(r"(\b(?:int\s+)?([A-Za-z_]\w*)\s*=\s*(?:%s)\s*\(\s*\)\s*;)" % "|".join(map(re.escape, externs)))
        out = assign.sub(lambda m: f"{m.group(1)} CROSSCHECK_ASSUME(-{K} <= {m.group(2)} && {m.group(2)} <= {K});", out)
    return "#include <crosscheck/attributes.hpp>\n" + out


# --- result cache ------------------------------------------------------------------
# A run's outputs (report, certificates) are stored under .cache/results/<key>, the key
# being a hash of everything the run depends on: the tool binary, the annotation header,
# the command line (without the output paths) and the analysed source. A rerun with the same tool redoes only the
# programs whose source changed; a rebuilt tool redoes them all. The analysis is
# deterministic (work limits, not time; `solver_timeouts` is 0 on every run measured), so a
# cached result is the one the run would give. `--no-cache` disables it.
CACHE = {"dir": None, "tool": None}
TOOL_OPTS = []  # --opt: options of the tool (e.g. --opt=cert-budget=N)
TIME_LIMIT = 7200  # seconds: a backstop only (results are limited by work, not time; graph certificates
# included, CPU2006_analyse_other takes about 1,600 s of CPU)


def file_hash(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def cached_run(cmd, src, outputs):
    """Run `cmd` (or take its outputs from the cache). False if the backstop stopped it."""
    key = None
    if CACHE["dir"]:
        h = hashlib.sha256()
        h.update(CACHE["tool"].encode())
        h.update(file_hash(ROOT / "clang-plugin/include/crosscheck/attributes.hpp").encode())
        # the command without where its outputs go: the same run written elsewhere
        def anon(x):
            for i, o in enumerate(outputs):
                x = x.replace(str(o), f"<out{i}>")
            return x
        h.update("\0".join(map(anon, cmd)).encode())
        h.update(pathlib.Path(src).read_bytes())
        key = h.hexdigest()
        d = pathlib.Path(CACHE["dir"]) / key
        if (d / "done").exists():
            for i, o in enumerate(outputs):
                o.unlink(missing_ok=True)
                if (d / str(i)).exists():
                    o.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(d / str(i), o)
            return True
    for o in outputs:  # no stale output of an earlier run
        o.unlink(missing_ok=True)
    try:
        subprocess.run(cmd, capture_output=True, text=True, timeout=TIME_LIMIT)
    except subprocess.TimeoutExpired:
        return False
    if key:
        d = pathlib.Path(CACHE["dir"]) / key
        d.mkdir(parents=True, exist_ok=True)
        for i, o in enumerate(outputs):
            if o.exists():
                shutil.copyfile(o, d / str(i))
        (d / "done").write_text("")
    return True


def run_crosscheck(tool, path, mode, work, extra, stem, certdir=None, minic=False, pots=False, graphs=False):
    work.mkdir(parents=True, exist_ok=True)
    report = work / f"{stem}.{mode}.json"
    if mode == "as-is":
        src, args = path, ["-x", "c", "-std=gnu11", "-w"]
    else:
        src = work / f"{stem}.{mode}.cpp"
        src.write_text(harness(path.read_text(errors="replace"), ranges=(mode in ("bounded", "potentials"))))
        args = ["-x", "c++", "-std=c++20", "-w", f"-I{ROOT / 'clang-plugin/include'}"]
    certs = [f"--opt=certificates={certdir / (stem + '.json')}"] if certdir and mode == "bounded" else []
    if mode == "symbolic":  # no ranges: potentials only, and a bound in the parameters for the checker
        certs = ["--opt=symbolic", f"--opt=certificates={certdir / 'symbolic' / (stem + '.json')}"]
    if certs and minic:  # mini-C sources, validated by the checker
        certs.append("--opt=minic")
    # certificates with potentials (Lean `checkPot_sound`): without ranges a bound in the
    # parameters; with ranges (mode `potentials`: the ranges of `bounded` with the option
    # `symbolic`) also a number (Lean `checkPot_num_le`)
    if pots and mode in ("symbolic", "potentials"):
        (certdir / f"pot-{mode}").mkdir(parents=True, exist_ok=True)
        if mode == "potentials":
            certs = ["--opt=symbolic", "--opt=minic"]
        certs.append(f"--opt=pot-certificates={certdir / f'pot-{mode}' / (stem + '.json')}")
        if graphs:  # certificates on the control-flow graph (Lean `MiniC.graphValidated_sound`)
            (certdir / f"graph-{mode}").mkdir(parents=True, exist_ok=True)
            certs += ["--opt=minic"] if "--opt=minic" not in certs else []
            certs.append(f"--opt=graph-certificates={certdir / f'graph-{mode}' / (stem + '.json')}")
    cmd = [str(tool), "--all", f"--report={report}", *certs, *TOOL_OPTS, str(src), "--", *args, *extra]
    outputs = [report] + [pathlib.Path(c.split("=", 2)[2]) for c in certs
                          if c.startswith(("--opt=certificates=", "--opt=pot-certificates=", "--opt=graph-certificates="))]
    t0 = time.monotonic()
    if not cached_run(cmd, src, outputs):
        return {"__timeout__": True}
    elapsed = time.monotonic() - t0
    if not report.exists():
        return {}
    out = {f["name"]: bool(f["ok"]) for f in json.loads(report.read_text())["functions"]}
    out["__symbolic__"] = {f["name"] for f in json.loads(report.read_text())["functions"] if f.get("symbolic")}
    # certificates: per function, "symbolic" (a summary in the parameters), "constant" or absent,
    # and the degree of the certified bound in the parameters
    funcs = [f for f in json.loads(report.read_text())["functions"] if f.get("certificate") == "emitted"]
    out["__certs__"] = {f["name"]: ("symbolic" if "max(" in (f.get("certificate_summary") or "") else "constant")
                        for f in funcs}
    out["__degree__"] = {f["name"]: summary_degree(f.get("certificate_summary") or "") for f in funcs}
    # why a function has no certificate (the generator's reason), for the diagnosis
    out["__why__"] = {f["name"]: f.get("certificate") for f in json.loads(report.read_text())["functions"]
                      if f.get("certificate") not in (None, "emitted")}
    # certificates with potentials: the potential (or why none) and the number from the ranges
    out["__pot__"] = {f["name"]: [f.get("pot_certificate"), f.get("pot_bound")]
                      for f in json.loads(report.read_text())["functions"]}
    # work of the whole run (every function): analysis and certificate generator; and the
    # seconds of this run (about 0 for a result taken from the cache)
    fs = json.loads(report.read_text())["functions"]
    out["__work__"] = dict(solver=sum(f.get("solver_work", 0) for f in fs),
                           certificate=sum(f.get("certificate_work", 0) for f in fs),
                           cert_budget_spent=any(f.get("certificate_budget_spent") for f in fs),
                           seconds=round(elapsed, 1))
    if mode == "symbolic" and "main_" in out:  # renamed by inputs_as_parameters
        out["main"] = out["main_"]
        for k in ("__certs__", "__degree__", "__pot__"):
            if "main_" in out[k]:
                out[k]["main"] = out[k]["main_"]
        if "main_" in out["__symbolic__"]:
            out["__symbolic__"].add("main")
    return out


def pot_degree(text):
    """Degree in the parameters of a potential as the plugin prints it, `4 + max(0, 7*x) +
    max(0, n) * max(0, 8*i) + 2^max(0, n) * (max(0, x))`: a `max(0, e)` counts 1 if `e` has a
    variable, a product adds the degrees of its factors."""
    def terms(t):  # split at the top-level " + "
        out, depth, cur = [], 0, ""
        for i, ch in enumerate(t):
            depth += ch == "("
            depth -= ch == ")"
            if depth == 0 and t.startswith(" + ", i):
                out.append(cur)
                cur = ""
                continue
            if depth == 0 and cur == "" and t.startswith("+ ", i):
                continue
            cur += ch
        return [x.strip() for x in out + [cur] if x.strip()]
    def factors(t):  # split at the top-level " * "
        out, depth, cur = [], 0, ""
        for i, ch in enumerate(t):
            depth += ch == "("
            depth -= ch == ")"
            if depth == 0 and t.startswith(" * ", i):
                out.append(cur)
                cur = ""
                continue
            if depth == 0 and cur == "" and t.startswith("* ", i):
                continue
            cur += ch
        return [x.strip() for x in out + [cur] if x.strip()]
    def deg(t):
        t = t.strip()
        fs = factors(t)
        if len(fs) > 1 and not any(f.startswith("(") for f in fs):
            return sum(deg(f) for f in fs)  # a polynomial term `q * max(0, a) * max(0, b)`
        if " * (" in t and t.endswith(")"):
            left, _, right = t.partition(" * (")
            return deg(left) + max((deg(x) for x in terms(right[:-1])), default=0)
        if t.startswith("("):
            return max((deg(x) for x in terms(t[1:-1])), default=0)
        if re.match(r"\d+\^max\(", t):  # an exponential term `b^max(0, e)`: above every degree
            return 99 if re.search(r"[^\W\d]", t.partition("^max(")[2]) else 0
        return 1 if t.startswith("max(") and re.search(r"[^\W\d]", t[4:]) else 0
    return max((deg(x) for x in terms(text)), default=0)


def check_pot(checker, path, entry):
    """The checker's verdict on the certificate with potentials of `entry` in `path`:
    (accepted and validated, the number it accepted or None)."""
    if not path.exists():
        return False, None
    out = subprocess.run([checker, str(path)], capture_output=True, text=True).stdout
    names = [entry, "main_"] if entry == "main" else [entry]
    for n in names:
        a = re.search(r"^ACCEPTED %s: potential .*?(?:, at most (\d+))?(?: \(relative.*)?$" % re.escape(n), out, re.M)
        if a and re.search(r"^VALIDATED %s:" % re.escape(n), out, re.M):
            return True, int(a.group(1)) if a.group(1) else None
    return False, None


def check_graph(checker, path, entry):
    """The same of the certificate on the graph: accepted (always against the function's source),
    the number (a bound without parameters is one), the bound as printed."""
    if not path.exists():
        return False, None, None
    out = subprocess.run([checker, str(path)], capture_output=True, text=True).stdout
    for n in ([entry, "main_"] if entry == "main" else [entry]):
        a = re.search(r"^ACCEPTED %s: graph certificate of \d+ node copies, bound (.*?)(?:, at most (\d+))?(?: \((?:relative|recursive).*)?$"
                      % re.escape(n), out, re.M)
        if a:
            c = re.fullmatch(r"(\d+)(?: / (\d+))?", a.group(1))
            number = int(a.group(2)) if a.group(2) else int(c.group(1)) // int(c.group(2) or 1) if c else None
            return True, number, a.group(1)
    return False, None, None


def summary_degree(summary):
    """Degree of a certified bound `c + a*max(0,x) + b*max(0,x)*max(0,y) + ...` in the
    parameters: the largest number of `max(` factors in one term (0 for a constant)."""
    return max((t.count("max(") for t in summary.split(" + ")), default=0)


def degree_of(answer):
    """Degree of a complexity class `O(1)`, `O(n)`, `O(n^k)`; `None` for `O(EXP)` or none."""
    if answer == "O(1)":
        return 0
    if answer == "O(n)":
        return 1
    m = re.fullmatch(r"O\(n\^(\d+)\)", answer or "")
    return int(m.group(1)) if m else None


def koat_answer(tsv, fn):
    if not tsv.exists():
        return None
    for line in tsv.read_text().splitlines():
        name, _, ans = line.partition("\t")
        if name == fn:
            ans = ans.strip()
            if not ans or ans.startswith("!") or "Infinity" in ans or ans.startswith("inf"):
                return "none"
            m = re.search(r"\{O\(([^)]*)\)\}", ans)
            return "O(" + m.group(1) + ")" if m else "bound"
    return "none"


def cofloco_answer(tsv, fn):
    if not tsv.exists():
        return None
    for line in tsv.read_text().splitlines():
        parts = [p.strip() for p in line.split("\t")]
        if parts[0] == fn:
            if len(parts) < 3 or parts[1].startswith("!") or parts[2] in ("infinity", "unknown"):
                return "none"
            return {"constant": "O(1)"}.get(parts[2], "O(" + parts[2] + ")")
    return "none"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--tool", default=str(ROOT / "clang-plugin/build/crosscheck-tool"))
    ap.add_argument("--cache", default=str(HERE / ".cache"))
    ap.add_argument("--extra-arg", action="append", default=[])
    ap.add_argument("--results", default=str(HERE / "results"))
    ap.add_argument("--json")
    ap.add_argument("--jobs", type=int, default=1, help="programs analysed in parallel")
    ap.add_argument("--list", action="store_true", help="only print the files and their entry functions")
    ap.add_argument("--opt", action="append", default=[], help="an option of the tool (--opt=NAME=VALUE), "
                                                               "passed as --opt=NAME=VALUE")
    ap.add_argument("--shard", help="K/N: only every N-th program from the K-th (0 <= K < N), for runs "
                                    "split over machines; --merge combines their --json files")
    ap.add_argument("--merge", nargs="+", metavar="JSON",
                    help="analyse nothing: report on the rows of these --json files (of the shards of one run), "
                         "with --certificates the directory that holds all their certificates")
    ap.add_argument("--no-cache", action="store_true", help="run every program again (no result cache)")
    ap.add_argument("--subset", help="only the programs listed in this file (one path relative to "
                                     f"{SUBDIR} per line, # comments), e.g. subset.txt")
    ap.add_argument("--certificates", help="emit certificates (inputs-in-range mode) into this directory")
    ap.add_argument("--checker", help="crosscheck-check executable: check them (needs --certificates)")
    ap.add_argument("--minic", action="store_true", help="also export mini-C sources and validate the certificates")
    ap.add_argument("--only-symbolic", action="store_true", help="with --symbolic: skip the two other modes")
    ap.add_argument("--potentials", action="store_true",
                    help="also certificates with potentials (needs --certificates and --minic): in the symbolic "
                         "mode, and in a fourth mode, the ranges of `bounded` with the option `symbolic`, where "
                         "the potential gives a number; with --checker they are checked")
    ap.add_argument("--graphs", action="store_true",
                    help="with --potentials: also certificates on the control-flow graph, in the same runs")
    ap.add_argument("--symbolic", action="store_true",
                    help="a third mode, without input ranges: option `symbolic` of the tool, and certificates "
                         "with a bound in the parameters (needs --certificates; with --checker they are checked)")
    a = ap.parse_args()
    base = fetch(pathlib.Path(a.cache))
    files = sorted(base.rglob("*.c"))
    if a.subset:
        want = {l.split("#")[0].strip() for l in pathlib.Path(a.subset).read_text().splitlines()} - {""}
        missing = want - {str(f.relative_to(base)) for f in files}
        if missing:
            sys.exit(f"--subset: not in TPDB: {sorted(missing)}")
        files = [f for f in files if str(f.relative_to(base)) in want]
    if a.shard:
        k, n = (int(x) for x in a.shard.split("/"))
        if not 0 <= k < n:
            sys.exit("--shard K/N needs 0 <= K < N")
        files = files[k::n]
    TOOL_OPTS.extend(f"--opt={o}" for o in a.opt)
    if not a.no_cache and not a.merge:
        CACHE["dir"] = str(pathlib.Path(a.cache) / "results")
        CACHE["tool"] = file_hash(a.tool)
    if a.list:
        for f in files:
            print(f"{f.relative_to(base)}\t{entry_function(f.read_text(errors='replace'))}")
        return
    res = pathlib.Path(a.results)

    if a.merge:
        rows = []
        for m in a.merge:
            rows += json.loads(pathlib.Path(m).read_text())
        rows.sort(key=lambda r: r["file"])
        if len({r["file"] for r in rows}) != len(rows):
            sys.exit("--merge: a program occurs in two shards")
    else:
        def one(f):
            rel = f.relative_to(base)
            text = f.read_text(errors="replace")
            entry = entry_function(text)
            key = str(rel).replace("/", "__")[:-2]
            row = dict(file=str(rel), family=rel.parts[0], entry=entry)
            certdir = pathlib.Path(a.certificates) if a.certificates else None
            if certdir:
                certdir.mkdir(parents=True, exist_ok=True)
            for mode in ("as-is", "bounded"):
                if a.only_symbolic:
                    row[f"crosscheck_{mode}"] = "none"
                    continue
                r = run_crosscheck(a.tool, f, mode, pathlib.Path(a.cache) / "work", a.extra_arg, key, certdir, a.minic)
                row[f"crosscheck_{mode}"] = "timeout" if "__timeout__" in r else (
                    "bound" if r.get(entry) else "none")
                row[f"work_{mode}"] = r.get("__work__")
                if mode == "bounded" and certdir:
                    row["certificate"] = r.get("__certs__", {}).get(entry)
                    if r.get("__why__", {}).get(entry):
                        row["certificate_why"] = r["__why__"][entry]
            if a.symbolic and certdir:
                (certdir / "symbolic").mkdir(parents=True, exist_ok=True)
                r = run_crosscheck(a.tool, f, "symbolic", pathlib.Path(a.cache) / "work", a.extra_arg, key, certdir,
                                   pots=a.potentials, graphs=a.graphs)
                cert = r.get("__certs__", {}).get(entry)
                row["work_symbolic"] = r.get("__work__")
                if r.get("__why__", {}).get(entry):
                    row["certificate_why_symbolic"] = r["__why__"][entry]
                # certified for all inputs: a constant bound, or a summary in the parameters
                row["crosscheck_symbolic"] = ("timeout" if "__timeout__" in r else cert if cert else
                                              "potentials only" if entry in r.get("__symbolic__", ()) else "none")
                if cert:
                    row["crosscheck_symbolic_degree"] = r.get("__degree__", {}).get(entry)
                if a.potentials:
                    row["pot_symbolic"] = (r.get("__pot__", {}).get(entry) or [None])[0]
            if a.potentials and certdir and not a.only_symbolic:
                r = run_crosscheck(a.tool, f, "potentials", pathlib.Path(a.cache) / "work", a.extra_arg, key, certdir,
                                   True, True, a.graphs)
                row["work_potentials"] = r.get("__work__")
                row["pot_number"] = (r.get("__pot__", {}).get(entry) or [None, None])[1]
            row["koat"] = koat_answer(res / "koat2" / f"{key}.tsv", entry)
            row["cofloco"] = cofloco_answer(res / "cofloco" / f"{key}.tsv", entry)
            print(f"{rel}\t{entry}\t{row['crosscheck_as-is']}\t{row['crosscheck_bounded']}\t{row['koat']}\t{row['cofloco']}",
                  file=sys.stderr)
            return row

        # programs in parallel (each run is its own process; the rows keep the order of the files)
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, a.jobs)) as pool:
            rows = list(pool.map(one, files))
    fams = sorted({r["family"] for r in rows})
    tools = ("crosscheck_as-is", "crosscheck_bounded", "koat", "cofloco")
    print("| Family | Programs | CrossCheck as is | CrossCheck, inputs in [-%d, %d] | KoAT2 | CoFloCo |" % (K, K))
    print("|---|---:|---:|---:|---:|---:|")
    for fam in fams + ["Total"]:
        rs = [r for r in rows if fam == "Total" or r["family"] == fam]
        cells = [str(sum(1 for r in rs if r[t] not in (None, "none", "timeout"))) for t in tools]
        print(f"| {fam} | {len(rs)} | " + " | ".join(cells) + " |")
    both = collections.Counter((r["crosscheck_bounded"] == "bound",
                                r["koat"] not in (None, "none") or r["cofloco"] not in (None, "none")) for r in rows)
    print("\nbounded-mode CrossCheck vs (KoAT2 or CoFloCo):", dict(both))
    if a.symbolic and a.certificates:
        c = collections.Counter(r.get("crosscheck_symbolic") for r in rows)
        print(f"\nwithout input ranges (option symbolic), entry functions: {c.get('symbolic', 0)} with a "
              f"certificate whose bound is in the parameters, {c.get('constant', 0)} with a constant "
              f"certified bound, {c.get('potentials only', 0)} with potentials for every loop but no "
              f"certificate, {c.get('none', 0)} without, {c.get('timeout', 0)} timeouts")
        byfam = collections.Counter(r["family"] for r in rows if r.get("crosscheck_symbolic") in ("symbolic", "constant"))
        print("  by family:", dict(sorted(byfam.items())))
        other = collections.Counter((r.get("crosscheck_symbolic") in ("symbolic", "constant"),
                                     r["koat"] not in (None, "none") or r["cofloco"] not in (None, "none")) for r in rows)
        print("  certified without ranges vs (KoAT2 or CoFloCo):", dict(other))
        lin = collections.Counter((r["koat"] or "none") for r in rows if r.get("crosscheck_symbolic") == "symbolic")
        print("  KoAT2's answers on those with a summary in the parameters:", dict(lin.most_common()))
        # Bounds valid for all inputs, by degree: CrossCheck's certified bounds and the tools' answers.
        def cls(d):
            return {0: "O(1)", 1: "O(n)", 2: "O(n^2)"}.get(d, "higher") if d is not None else "higher"
        cc = collections.Counter(cls(r.get("crosscheck_symbolic_degree")) for r in rows
                                 if r.get("crosscheck_symbolic") in ("symbolic", "constant"))
        ko = collections.Counter(cls(degree_of(r["koat"])) for r in rows if r["koat"] not in (None, "none"))
        co = collections.Counter(cls(degree_of(r["cofloco"])) for r in rows if r["cofloco"] not in (None, "none"))
        print("\n| Bounds for all inputs | CrossCheck (certified) | KoAT2 | CoFloCo |")
        print("|---|---:|---:|---:|")
        for k in ("O(1)", "O(n)", "O(n^2)", "higher"):
            print(f"| {k} | {cc.get(k, 0)} | {ko.get(k, 0)} | {co.get(k, 0)} |")
        print(f"| total | {sum(cc.values())} | {sum(ko.values())} | {sum(co.values())} |")
        # On the programs that CrossCheck certifies: its degree against the best of the two tools.
        cmp_ = collections.Counter()
        for r in rows:
            if r.get("crosscheck_symbolic") not in ("symbolic", "constant"):
                continue
            mine = r.get("crosscheck_symbolic_degree")
            theirs = [d for d in (degree_of(r["koat"]), degree_of(r["cofloco"])) if d is not None]
            if not theirs:
                cmp_["no polynomial bound from either tool"] += 1
            else:
                best = min(theirs)
                cmp_["same degree" if mine == best else "higher degree" if mine > best else "lower degree"] += 1
        print("  CrossCheck's certified degree against the lower of KoAT2's and CoFloCo's:", dict(cmp_.most_common()))
        if a.checker:
            sfiles = sorted(str(p) for p in (pathlib.Path(a.certificates) / "symbolic").glob("*.json"))
            proc = subprocess.run([a.checker, *sfiles], capture_output=True, text=True)
            lines = proc.stdout.splitlines()
            print(f"  checker: {sum(l.startswith('ACCEPTED') for l in lines)} functions accepted, "
                  f"{sum(l.startswith('REJECTED') or (l.startswith('PROGRAM') and 'REJECTED' in l) for l in lines)} "
                  f"rejected (exit {proc.returncode})")
    if a.certificates:
        c = collections.Counter(r.get("certificate") for r in rows if r["crosscheck_bounded"] == "bound")
        print(f"certificates of bounded entry functions: {c.get('symbolic', 0)} with a summary in the "
              f"parameters, {c.get('constant', 0)} constant, {c.get(None, 0)} none")
        lin = sum(1 for r in rows if r.get("certificate") == "symbolic" and (r["koat"] or "").startswith("O(n")
                  and (r["koat"] or "") in ("O(n)", "O(n^1)"))
        print(f"  of the symbolic ones, KoAT2 also gives a linear bound for {lin}")
        if a.checker:
            files = sorted(str(p) for p in pathlib.Path(a.certificates).glob("*.json"))
            proc = subprocess.run([a.checker, *files], capture_output=True, text=True)
            lines = proc.stdout.splitlines()
            acc = sum(l.startswith("ACCEPTED") for l in lines)
            rej = sum(l.startswith("REJECTED") or (l.startswith("PROGRAM") and "REJECTED" in l) for l in lines)
            print(f"checker: {acc} functions accepted, {rej} rejected (exit {proc.returncode})")
            if a.minic:
                val = sum(l.startswith("VALIDATED") for l in lines)
                notval = sum(l.startswith("NOT VALIDATED") for l in lines)
                refused = collections.Counter()
                for f in files:
                    for prog in json.loads(pathlib.Path(f).read_text())["programs"]:
                        for fn in prog["functions"]:
                            if "body" in fn and "source" not in fn and "jsource" not in fn:
                                refused[fn.get("source_refused", "?")] += 1
                print(f"mini-C: {val} validated, {notval} not validated, {sum(refused.values())} not exported")
                for why, n in refused.most_common():
                    print(f"  {n:4d} not exported: {why}")
    if a.potentials and a.certificates and a.checker:
        cd = pathlib.Path(a.certificates)
        for r in rows:
            key = r["file"].replace("/", "__")[:-2]
            ok, _ = check_pot(a.checker, cd / "pot-symbolic" / f"{key}.json", r["entry"])
            r["pot_symbolic_checked"] = ok and (r.get("pot_symbolic") or "").startswith("potential")
            ok, n = check_pot(a.checker, cd / "pot-potentials" / f"{key}.json", r["entry"])
            r["pot_number_checked"] = ok and n is not None and n == r.get("pot_number")
        certd = lambda r: r.get("crosscheck_symbolic") in ("symbolic", "constant")
        potd = lambda r: r.get("pot_symbolic_checked")
        print(f"\nwith potentials, without input ranges: {sum(map(potd, rows))} entry functions with a certificate "
              f"with potentials accepted and validated by the checker; {sum(1 for r in rows if potd(r) and not certd(r))} "
              f"of them without a certificate; certified either way: {sum(1 for r in rows if potd(r) or certd(r))}")
        def cls(d):
            return {0: "O(1)", 1: "O(n)", 2: "O(n^2)"}.get(d, "higher")
        both = collections.Counter()
        for r in rows:
            ds = ([r.get("crosscheck_symbolic_degree")] if certd(r) else []) + \
                 ([pot_degree(re.sub(r"(, at most \d+)?(, assuming the contracts.*)?( \(a search.*\))?$", "",
                                    r["pot_symbolic"][len("potential "):]))] if potd(r) else [])
            ds = [d for d in ds if d is not None]
            if ds:
                both[cls(min(ds))] += 1
        print("| Bounds for all inputs | CrossCheck (certificate or potentials) |")
        print("|---|---:|")
        for k in ("O(1)", "O(n)", "O(n^2)", "higher"):
            print(f"| {k} | {both.get(k, 0)} |")
        print(f"| total | {sum(both.values())} |")
        other = collections.Counter(((certd(r) or potd(r)),
                                     r["koat"] not in (None, "none") or r["cofloco"] not in (None, "none")) for r in rows)
        print("  certified either way vs (KoAT2 or CoFloCo):", dict(other))
        bnd = lambda r: r["crosscheck_bounded"] == "bound"
        num = lambda r: r.get("pot_number_checked")
        print(f"\nwith potentials, inputs in [-{K}, {K}]: {sum(1 for r in rows if num(r) and not bnd(r))} entry "
              f"functions without a numeric bound from the analysis get a number from the potential, accepted and "
              f"validated by the checker; bounded either way: {sum(1 for r in rows if num(r) or bnd(r))}")
        for r in rows:  # (rows of a run without --graphs: none)
            key = r["file"].replace("/", "__")[:-2]
            r["graph_symbolic_checked"], _, r["graph_symbolic"] = check_graph(a.checker, cd / "graph-symbolic" / f"{key}.json", r["entry"])
            r["graph_number_checked"], r["graph_number"], _ = check_graph(a.checker, cd / "graph-potentials" / f"{key}.json", r["entry"])
        cert = lambda r: r.get("certificate") in ("symbolic", "constant")
        gnum = lambda r: r["graph_number"] is not None
        anyc = lambda r: cert(r) or num(r) or gnum(r)
        print(f"  certified in some format: {sum(map(anyc, rows))} (by a program certificate {sum(map(cert, rows))}, by a "
              f"number of the potential {sum(1 for r in rows if num(r))}, by a number of a graph certificate "
              f"{sum(map(gnum, rows))}); of the {sum(map(bnd, rows))} bounded by the analysis: "
              f"{sum(1 for r in rows if bnd(r) and anyc(r))}")
        print(f"  bounded in some way: {sum(1 for r in rows if bnd(r) or anyc(r))}; without input ranges, certified in some "
              f"format: {sum(1 for r in rows if certd(r) or potd(r) or r['graph_symbolic_checked'])} (graph certificates "
              f"{sum(1 for r in rows if r['graph_symbolic_checked'])})")
        print("  bounded by the analysis, certified in no format:", [r["file"] for r in rows if bnd(r) and not anyc(r)])
        miss = [r["file"] for r in rows if r.get("pot_number") is not None and not num(r)]
        print(f"  numbers not accepted: {len(miss)}", miss[:10])
        other = collections.Counter(((bnd(r) or num(r)),
                                     r["koat"] not in (None, "none") or r["cofloco"] not in (None, "none")) for r in rows)
        print("  bounded either way vs (KoAT2 or CoFloCo):", dict(other))
    if a.json:
        pathlib.Path(a.json).write_text(json.dumps(rows, indent=2) + "\n")


if __name__ == "__main__":
    main()
