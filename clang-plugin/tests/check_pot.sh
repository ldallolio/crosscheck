#!/bin/sh
# Certificates with potentials written by the plugin's structures (core_test PotCert.NestJson)
# are accepted by the Lean checker (crosscheck-check).
# usage: check_pot.sh CORE_TEST CHECKER
set -e
out=$(mktemp "${TMPDIR:-/tmp}/crosscheck-pot.XXXXXX.json")
CROSSCHECK_POT_OUT="$out" "$1" --gtest_filter=PotCert.NestJson >/dev/null
"$2" "$out" | tee /dev/stderr | grep -q '^ACCEPTED nest: potential max(0, 5\*a + 2\*b + 1)'
rm -f "$out"
