#!/usr/bin/env python3
# Copyright (c) 2026 Luca Dall'Olio. MIT licence (see the repository's LICENSE).
"""Run crosscheck-tool on the kernel programs of TACLeBench and compare the loop
bounds it derives with the `#pragma loopbound min X max Y` flow facts that ship
with the benchmarks.

TACLeBench (Falk et al., WCET 2016) is not copied into this repository (its files
carry various licences); a pinned revision is fetched into a cache directory.

Usage (from the repository root, after building the plugin):

    python3 benchmarks/tacle/run_tacle.py [--extra-arg=--gcc-install-dir=...]
        [--markdown=out.md] [--latex=out.tex] [--json=out.json]

No annotation is added to the benchmark sources: every function is analysed
(`--all`) as written. For each kernel, its .c files are concatenated into one
translation unit so that helper functions in other files have a definition.

What is compared: for every loop that carries a loopbound pragma, the bound the
tool proves (if any) against the pragma's maximum. TACLeBench's flow facts
describe each program on its fixed built-in input; they are a reference, not an
independent proof of the worst case, and some are not tight.
"""

import argparse
import collections
import json
import os
import pathlib
import re
import shutil
import signal
import subprocess
import sys
import time

REPO = "https://github.com/RTSYork/tacle-bench"
REV = "4e4fbf7710e5d6a089f0bba86c8f425b9c71bf7e"  # master, 2020-10-15

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
LOOP_RE = re.compile(r"\s*(for|while|do)\b")
PRAGMA_RE = re.compile(r"loopbound\s+min\s+(\d+)\s+max\s+(\d+)")
DIAG_RE = re.compile(r":(\d+):\d+: error: crosscheck: (.*)$")


def fetch(cache: pathlib.Path, rev: str) -> pathlib.Path:
    src = cache / "tacle-bench"
    if not (src / ".git").exists():
        src.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "init", "-q"], cwd=src, check=True)
        subprocess.run(["git", "remote", "add", "origin", REPO], cwd=src, check=True)
    head = subprocess.run(["git", "rev-parse", "-q", "--verify", "HEAD"], cwd=src,
                          capture_output=True, text=True).stdout.strip()
    if head != rev:
        subprocess.run(["git", "fetch", "-q", "--depth", "1", "origin", rev], cwd=src, check=True)
        subprocess.run(["git", "checkout", "-q", "--detach", rev], cwd=src, check=True)
    return src


def pragmas(lines):
    """Map the line of each loop to the max of the loopbound pragma above it."""
    out = {}
    for i, text in enumerate(lines, 1):
        m = PRAGMA_RE.search(text)
        if not m:
            continue
        j = i + 1
        while j <= len(lines) and not LOOP_RE.match(lines[j - 1]):
            j += 1
        out[j] = int(m.group(2))
    return out


class Unit:
    """A program: its .c files (concatenated into one translation unit), include
    directories, preprocessor definitions, textual fixes applied to the copy in the work
    directory (never to the cache), and the name of its entry function."""

    def __init__(self, name, files, incs, defs=(), patches=(), main=None):
        self.name, self.files, self.incs = name, list(files), list(incs)
        self.defs, self.patches = list(defs), list(patches)
        self.main = main or f"{name}_main"


def parallel_units(src: pathlib.Path, work: pathlib.Path):
    """The programs of TACLeBench's `parallel` category that compile as distributed, with
    the fixes they need (see README.md): the five ROSACE threads (their own `random` and
    `srandom` clash with the C library's declarations, so they are renamed in their text) and DEBIE
    (a `#pragma entrypoint` inside a function header, an include guard with a typo;
    host port `arch/x86`). PapaBench does not compile as distributed (a missing header,
    `math_papabench.h`, and AVR interrupt macros) and is left out."""
    par = src / "bench" / "parallel"
    units = []
    for i in range(1, 6):
        d = par / "rosace" / f"thread{i}"
        units.append(Unit(f"rosace_th{i}", sorted(d.glob("*.c")), [d],
                          patches=[(re.compile(r"\bsrandom\b"), "rosace_srandom"),
                                   (re.compile(r"\brandom\b"), "rosace_random")],
                          main=f"ros_th{i}_main"))
    code = work / "debie_src"
    if code.exists():
        shutil.rmtree(code)
    shutil.copytree(par / "DEBIE" / "code", code)
    guard = code / "msg_ctrl.h"
    guard.write_text(guard.read_text(errors="replace").replace("#define MSR_CTRL_H", "#define MSG_CTRL_H"))
    units.append(Unit("debie", sorted(code.glob("*.c")) + [code / "harness" / "harness.c"],
                      [code, code / "harness", code / "arch" / "x86"],
                      patches=[("#pragma entrypoint ", "")], main="main"))
    return units


def crash_backtrace(cmd, status):
    """After a crash of the tool (a fault, not a kill), the same command once more under gdb, for
    its backtrace; the run still fails. A rerun that does not crash says so (an intermittent
    fault)."""
    if status not in (-signal.SIGSEGV, -signal.SIGBUS, -signal.SIGABRT, -signal.SIGILL, -signal.SIGFPE) \
            or not shutil.which("gdb"):
        return ""
    try:
        out = subprocess.run(["gdb", "-batch", "-nx", "-ex", "run", "-ex", "bt 40", "--args", *map(str, cmd)],
                             capture_output=True, text=True, timeout=3600).stdout
    except subprocess.TimeoutExpired:
        return "\n(rerun under gdb: timed out)"
    frames = [l for l in out.splitlines() if l.startswith("#") or "received signal" in l]
    return ("\nrerun under gdb:\n" + "\n".join(frames[:41])) if frames else \
        "\n(rerun under gdb: no crash, the fault is intermittent)"


def run_kernel(tool, kdir, work: pathlib.Path, extra, certdir=None, ffxdir=None, minic=False,
               tool_opts=()):
    u = kdir if isinstance(kdir, Unit) else Unit(kdir.name, sorted(kdir.glob("*.c")), [kdir])
    name = u.name
    unit = work / f"{name}.c"
    text = "".join(f.read_text(errors="replace") for f in u.files)
    for old, new in u.patches:
        text = old.sub(new, text) if isinstance(old, re.Pattern) else text.replace(old, new)
    unit.write_text(text)
    report = work / f"{name}.json"
    report.unlink(missing_ok=True)
    certs = [f"--opt=certificates={certdir / (name + '.json')}"] if certdir else []
    if certdir and minic:  # mini-C sources, validated by the checker against the certificates
        certs.append("--opt=minic")
    if ffxdir:  # in-context loop bounds, FFX (OTAWA), for compare_ffx.py
        certs += [f"--opt=flowfacts={ffxdir / (name + '.ffx')}", "--opt=flowfacts-context=program"]
    cmd = [str(tool), "--all", "--opt=entry=main", *certs, *(f"--opt={o}" for o in tool_opts), f"--report={report}", str(unit), "--",
           "-x", "c", "-std=gnu99", *(f"-I{d}" for d in u.incs), *u.defs, "-w", "-ferror-limit=0",
           # some programs call printf etc. without a declaration (an error since Clang 16)
           "-Wno-error=implicit-function-declaration", *extra]
    t0 = time.monotonic()
    # CROSSCHECK_TACLE_TIMEOUT: seconds per program (default 1800; the largest programs of
    # the sequential category need more on a loaded machine).
    proc = subprocess.run(cmd, capture_output=True, text=True,
                          timeout=int(os.environ.get("CROSSCHECK_TACLE_TIMEOUT", "1800")))
    seconds = time.monotonic() - t0
    if not report.exists():
        # a negative status is the signal that killed the tool (e.g. -9: out of memory)
        sys.exit(f"{name}: no report written (exit status {proc.returncode})\n{proc.stderr[-2000:]}"
                 + crash_backtrace(cmd, proc.returncode))
    rep = json.loads(report.read_text())

    error_lines = {int(m.group(1)) for m in map(DIAG_RE.search, proc.stderr.splitlines()) if m}
    derived, in_ctx, main, program = {}, {}, None, None
    assumptions = timeouts = 0
    bounded_fns = certified = cert_equal = cert_lower = 0
    uncertified, functions = [], []
    for f in rep["functions"]:
        # Per function in the JSON output, for comparing two runs.
        functions.append({k: f.get(k) for k in ("name", "ok", "wcet", "certificate", "certificate_bound")})
        if f.get("ok"):
            bounded_fns += 1
            if f.get("certificate") == "emitted":
                certified += 1
                cert_equal += f.get("certificate_bound") == f.get("wcet")
                cert_lower += (f.get("certificate_bound") or 0) < (f.get("wcet") or 0)
            elif f.get("certificate"):
                uncertified.append(f"{f['name']}: {f['certificate']}")
        assumptions += len(f.get("assumptions") or [])
        timeouts += f.get("solver_timeouts") or 0
        if f["name"] == u.main:
            main = f
        if f["name"] == "main":
            program = f
        for lp in f.get("loops") or []:
            if lp.get("verified") and lp.get("bound") is not None:
                derived[lp["line"]] = min(derived.get(lp["line"], lp["bound"]), lp["bound"])
            # In the calling contexts reached from the C `main` (see README.md).
            if lp.get("in_context") is not None:
                in_ctx[lp["line"]] = max(in_ctx.get(lp["line"], 0), lp["in_context"])

    row = dict(kernel=name, loops=0, derived=0, equal=0, looser=0, tighter=0,
               no_bound=0, not_reached=0, main_ok=bool(main and main["ok"]),
               main_bound=main["wcet"] if main and main["ok"] else None,
               ctx_derived=0, ctx_equal=0, ctx_looser=0, ctx_tighter=0,
               program_ok=bool(program and program["ok"]),
               bounded_functions=bounded_fns, certified=certified, certified_equal=cert_equal,
               certified_lower=cert_lower, uncertified=uncertified,
               main_certified=bool(main and main.get("certificate") == "emitted"), functions=functions,
               assumptions=assumptions, seconds=round(seconds, 1), details=[], ctx_details=[],
               solver_timeouts=timeouts)  # Z3 queries stopped by the wall-clock backstop
    for line, mx in sorted(pragmas(unit.read_text(errors="replace").splitlines()).items()):
        row["loops"] += 1
        c = in_ctx.get(line)
        if c is not None:
            row["ctx_derived"] += 1
            key = "ctx_equal" if c == mx else "ctx_looser" if c > mx else "ctx_tighter"
            row[key] += 1
            if key != "ctx_equal":
                row["ctx_details"].append(dict(line=line, bound=c, pragma_max=mx))
        b = derived.get(line)
        if b is None:
            row["no_bound" if line in error_lines else "not_reached"] += 1
            continue
        row["derived"] += 1
        key = "equal" if b == mx else "looser" if b > mx else "tighter"
        row[key] += 1
        if key != "equal":
            row["details"].append(dict(line=line, bound=b, pragma_max=mx))
    return row


COLS = ["loops", "derived", "equal", "looser", "tighter", "no_bound", "not_reached"]
CTX = ["ctx_derived", "ctx_equal", "ctx_looser", "ctx_tighter"]


def markdown(rows, total):
    head = ("| Kernel | Loops | Derived | = max | > max | < max | No bound | Not reached | `_main` bound "
            "| In context: derived | = max | > max | < max |")
    out = [head, "|" + "---|" * 13]
    for r in rows + [total]:
        mb = f"{r['main_bound']:,}".replace(",", " ") if r.get("main_bound") is not None else (
            f"{r['main_ok']} kernels" if r is total else "—")
        out.append(f"| {r['kernel']} | " + " | ".join(str(r[c]) for c in COLS) + f" | {mb} | "
                   + " | ".join(str(r[c]) for c in CTX) + " |")
    return "\n".join(out) + "\n"


def latex(rows, total):
    out = []
    for r in rows + [total]:
        k = r["kernel"].replace("_", r"\_")
        if r is total:
            out.append(r"\midrule")
            mb = f"{r['main_ok']} of {len(rows)}"
        else:
            mb = "--" if r["main_bound"] is None else f"{r['main_bound']:,}".replace(",", r"\,")
        cols = [c for c in COLS if c != "not_reached"]  # always 0 so far; kept in JSON/Markdown
        out.append(f"{k} & " + " & ".join(str(r[c]) for c in cols) + f" & {mb} & "
                   + " & ".join(str(r[c]) for c in CTX[:2]) + " \\\\")
    return "\n".join(out) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--tool", default=str(ROOT / "clang-plugin/build/crosscheck-tool"))
    ap.add_argument("--cache", default=str(HERE / ".cache"))
    ap.add_argument("--rev", default=REV)
    ap.add_argument("--extra-arg", action="append", default=[],
                    help="extra Clang flag, e.g. --extra-arg=--gcc-install-dir=/usr/lib/gcc/x86_64-linux-gnu/13")
    ap.add_argument("--only", action="append", help="run only these kernels")
    ap.add_argument("--tool-opt", action="append", default=[],
                    help="extra tool option, e.g. budget=0 (passed as --opt=...)")
    ap.add_argument("--category", action="append",
                    help="TACLeBench categories to run (kernel, sequential, app; default: kernel)")
    ap.add_argument("--markdown"); ap.add_argument("--latex"); ap.add_argument("--json")
    ap.add_argument("--certificates", help="emit cost certificates into this directory")
    ap.add_argument("--flow-facts", help="write each program's in-context loop bounds as FFX into this directory")
    ap.add_argument("--checker", help="crosscheck-check executable: check the certificates (needs --certificates)")
    ap.add_argument("--minic", action="store_true",
                    help="export each certified function as mini-C; the checker validates it against the certificate")
    a = ap.parse_args()

    cache = pathlib.Path(a.cache)
    src = fetch(cache, a.rev)
    work = cache / "work"
    work.mkdir(parents=True, exist_ok=True)
    cats = a.category or ["kernel"]
    kernels = sorted((p for c in cats if c != "parallel" for p in (src / "bench" / c).iterdir()
                      if p.is_dir()), key=lambda p: p.name)
    if "parallel" in cats:
        kernels += parallel_units(src, work)
    if a.only:
        kernels = [k for k in kernels if k.name in a.only]
    # (a Unit has a `name` too)

    certdir = pathlib.Path(a.certificates) if a.certificates else None
    ffxdir = pathlib.Path(a.flow_facts) if a.flow_facts else None
    if ffxdir:
        ffxdir.mkdir(parents=True, exist_ok=True)
    if certdir:
        certdir.mkdir(parents=True, exist_ok=True)
    rows = []
    for k in kernels:
        r = run_kernel(a.tool, k, work, a.extra_arg, certdir, ffxdir, a.minic, a.tool_opt)
        rows.append(r)
        print(f"{r['kernel']:16s} " + " ".join(f"{c}={r[c]}" for c in COLS)
              + f" main={'ok' if r['main_ok'] else 'no'} {r['seconds']}s"
              + (f" solver_timeouts={r['solver_timeouts']} (results may depend on the machine)"
                 if r['solver_timeouts'] else ""), file=sys.stderr)
    total = {c: sum(r[c] for r in rows) for c in COLS + CTX}
    for c in ("bounded_functions", "certified", "certified_equal", "certified_lower", "main_certified",
              "solver_timeouts"):
        total[c] = sum(r.get(c, 0) for r in rows)
    if certdir:
        print(f"certificates: {total['certified']} of {total['bounded_functions']} bounded functions "
              f"({total['certified_equal']} with the same bound, {total['certified_lower']} lower), "
              f"{total['main_certified']} entry functions",
              file=sys.stderr)
    if certdir and a.checker:
        files = sorted(str(p) for p in certdir.glob("*.json"))
        # One file at a time, so that a file the checker takes too long on is named
        # (CROSSCHECK_CHECKER_TIMEOUT seconds per file, default 1800: a backstop, counted as
        # rejected).
        lines, status, stuck = [], 0, []
        limit = int(os.environ.get("CROSSCHECK_CHECKER_TIMEOUT", "1800"))
        for f in files:
            t0 = time.time()
            try:
                p = subprocess.run([a.checker, f], capture_output=True, text=True, timeout=limit)
            except subprocess.TimeoutExpired:
                stuck.append(f)
                lines.append(f"REJECTED {f}: the checker did not finish in {limit} s")
                status = status or 1
                continue
            lines += p.stdout.splitlines()
            status = status or p.returncode
            if time.time() - t0 > 60:
                print(f"checker: {pathlib.Path(f).name} took {time.time() - t0:.0f} s", file=sys.stderr)
        proc = subprocess.CompletedProcess([a.checker], status, "\n".join(lines) + "\n", "")
        acc = sum(l.startswith("ACCEPTED") for l in lines)  # functions (PROGRAM lines are verdicts per file)
        rej = sum(l.startswith("REJECTED") or (l.startswith("PROGRAM") and "REJECTED" in l) for l in lines)
        total["checker_accepted"], total["checker_rejected"] = acc, rej
        for r in rows:
            for u in r.get("uncertified", []):
                print(f"  not certified: {r['kernel']}: {u}", file=sys.stderr)
        print(f"checker: {acc} accepted, {rej} rejected (exit {proc.returncode})", file=sys.stderr)
        for f in stuck:
            print(f"  checker stopped after {limit} s: {pathlib.Path(f).name}", file=sys.stderr)
        if a.minic:
            val = sum(l.startswith("VALIDATED") for l in lines)
            notval = sum(l.startswith("NOT VALIDATED") for l in lines)
            refused = collections.Counter()
            for f in files:
                for prog in json.loads(pathlib.Path(f).read_text())["programs"]:
                    for fn in prog["functions"]:
                        if "body" in fn and "source" not in fn and "jsource" not in fn:
                            refused[fn.get("source_refused", "?")] += 1
            total["validated"], total["not_validated"] = val, notval
            total["source_refused"] = sum(refused.values())
            print(f"mini-C: {val} validated, {notval} not validated, {sum(refused.values())} not exported",
                  file=sys.stderr)
            for why, n in refused.most_common():
                print(f"  {n:4d} not exported: {why}", file=sys.stderr)
        if rej:
            sys.stderr.write(proc.stdout + proc.stderr)
            sys.exit("a certificate was rejected by the checker")
    total.update(kernel="Total", main_ok=sum(r["main_ok"] for r in rows), main_bound=None,
                 program_ok=sum(r["program_ok"] for r in rows),
                 assumptions=sum(r["assumptions"] for r in rows),
                 seconds=round(sum(r["seconds"] for r in rows), 1))

    md = markdown(rows, total)
    sys.stdout.write(md)
    if a.markdown:
        pathlib.Path(a.markdown).write_text(md)
    if a.latex:
        pathlib.Path(a.latex).write_text(latex(rows, total))
    if a.json:
        pathlib.Path(a.json).write_text(json.dumps(dict(revision=a.rev, kernels=rows, total=total), indent=2) + "\n")


if __name__ == "__main__":
    main()
