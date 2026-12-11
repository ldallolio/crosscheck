#!/usr/bin/env python3
# Copyright (c) 2026 Luca Dall'Olio. MIT license.
"""Check certificate files against the JSON schema of the current format
(docs/certificate-format.schema.json, format crosscheck-certificates version 2;
docs/graph-certificate.schema.json, format crosscheck-graph-certificates version 1).

    check_schema.py [FILE...]     (default: formalization/test/certificates/*.json)

The schema describes the shape of a file only; whether its certificates hold is decided
by the verified checker (crosscheck-check). Exit status 1 if a file does not match.
Needs the Python package jsonschema (Debian/Ubuntu: python3-jsonschema)."""
import glob, json, pathlib, sys, threading

import jsonschema

ROOT = pathlib.Path(__file__).resolve().parents[2]


def main() -> int:
    schema = json.loads((ROOT / "docs/certificate-format.schema.json").read_text())
    jsonschema.Draft202012Validator.check_schema(schema)
    validator = jsonschema.Draft202012Validator(schema)
    # graph certificates: their own schema, which refers to the main one for mini-C
    gschema = json.loads((ROOT / "docs/graph-certificate.schema.json").read_text())
    jsonschema.Draft202012Validator.check_schema(gschema)
    registry = None
    try:
        from referencing import Registry, Resource
        registry = Registry().with_resources([(schema["$id"], Resource.from_contents(schema))])
    except ImportError:
        pass
    gvalidator = (jsonschema.Draft202012Validator(gschema, registry=registry) if registry
                  else jsonschema.Draft202012Validator(gschema, resolver=jsonschema.RefResolver.from_schema(
                      gschema, store={schema["$id"]: schema})))
    files = sys.argv[1:] or sorted(glob.glob(str(ROOT / "formalization/test/certificates/*.json")))
    bad = checked = 0
    for f in files:
        doc = json.loads(pathlib.Path(f).read_text())
        fmt = doc.get("format") if isinstance(doc, dict) else None
        if fmt not in ("crosscheck-certificates", "crosscheck-graph-certificates"):
            continue  # another format (responses, cycles, binary cycles, potentials)
        checked += 1
        v = validator if fmt == "crosscheck-certificates" else gvalidator
        errs = sorted(v.iter_errors(doc), key=lambda e: len(list(e.absolute_path)))
        if errs:
            bad += 1
            e = errs[0]
            where = "/".join(map(str, e.absolute_path))
            print(f"DOES NOT MATCH {f}: at /{where}: {e.message[:300]}")
    print(f"schema: {checked} certificate files checked, {bad} do not match")
    return 1 if bad or not checked else 0


if __name__ == "__main__":
    # certificates nest deeply (long sequences): a large recursion limit, in a thread with a
    # large stack so that the interpreter does not run out of C stack
    sys.setrecursionlimit(1_000_000)
    threading.stack_size(1 << 30)
    result = []
    t = threading.Thread(target=lambda: result.append(main()))
    t.start()
    t.join()
    sys.exit(result[0] if result else 2)
