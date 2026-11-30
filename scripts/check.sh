#!/usr/bin/env bash
# Repository check: build, sorry scan of the build log and the sources, axiom audit of the
# headline theorems and of every declaration in the library, and the results summary
# (Results.lean, the statements of RESULTS.md).
# Exits non-zero if any step fails. Run from anywhere inside the repo.
set -euo pipefail

cd "$(git rev-parse --show-toplevel)"

fail=0

echo "== 1/5 lake build"
build_log=$(mktemp)
trap 'rm -f "$build_log"' EXIT
if ! lake build 2>&1 | tee "$build_log"; then
  echo "FAIL: lake build failed."
  exit 1
fi
# Lean reports a `sorry` as a warning, not an error, so look for it in the build output.
if grep -nE "declaration uses .?sorry" "$build_log"; then
  echo "FAIL: the build output reports a declaration that uses sorry (lines above)."
  fail=1
fi

echo "== 2/5 scanning every tracked .lean file for forbidden tokens"
files=$(git ls-files '*.lean')
if grep -nwE 'sorry|admit|native_decide' $files; then
  echo "FAIL: found sorry, admit or native_decide (lines above)."
  fail=1
fi
if grep -nE '^[[:space:]]*(@\[[^]]*\][[:space:]]*)?((private|protected|noncomputable|unsafe|partial)[[:space:]]+)*axiom[[:space:]]' $files; then
  echo "FAIL: found an axiom declaration (lines above)."
  fail=1
fi

echo "== 3/5 axiom audit of the headline theorems (AxiomAudit.lean)"
if ! audit_out=$(lake env lean AxiomAudit.lean 2>&1); then
  echo "$audit_out"
  echo "FAIL: AxiomAudit.lean did not compile."
  exit 1
fi
echo "$audit_out"
allowed=" propext Classical.choice Quot.sound "
# Collapse line wrapping, then pull out every axiom list Lean printed.
lists=$(printf '%s' "$audit_out" | tr '\n' ' ' | grep -oE 'depends on axioms: \[[^]]*\]' || true)
expected=$(grep -cE '^#print axioms ' AxiomAudit.lean || true)
printed=$(printf '%s' "$audit_out" | tr '\n' ' ' | grep -oE "(depends on axioms: \[|does not depend on any axioms)" | wc -l | tr -d ' ')
if [ "$expected" -eq 0 ] || [ "$printed" -ne "$expected" ]; then
  echo "FAIL: AxiomAudit.lean has $expected '#print axioms' lines but Lean reported on $printed."
  fail=1
fi
used=$(printf '%s\n' "$lists" | sed -E 's/.*\[(.*)\]/\1/' | tr ',' '\n' | tr -d ' ' | grep -v '^$' | sort -u || true)
for ax in $used; do
  case "$allowed" in
    *" $ax "*) ;;
    *) echo "FAIL: non-standard axiom in the audit: $ax"; fail=1 ;;
  esac
done

echo "== 4/5 axiom audit of every declaration (AxiomAuditAll.lean)"
if ! lake env lean AxiomAuditAll.lean; then
  echo "FAIL: a declaration depends on a non-standard axiom, or AxiomAuditAll.lean did not compile."
  fail=1
fi

echo "== 5/5 the results summary (Results.lean, the statements of RESULTS.md)"
if ! results_out=$(lake env lean Results.lean 2>&1); then
  echo "$results_out"
  echo "FAIL: Results.lean did not compile."
  exit 1
fi
echo "$results_out"
r_expected=$(grep -cE '^#print axioms ' Results.lean || true)
r_printed=$(printf '%s' "$results_out" | tr '\n' ' ' | grep -oE "(depends on axioms: \[|does not depend on any axioms)" | wc -l | tr -d ' ')
if [ "$r_expected" -eq 0 ] || [ "$r_printed" -ne "$r_expected" ]; then
  echo "FAIL: Results.lean has $r_expected '#print axioms' lines but Lean reported on $r_printed."
  fail=1
fi
r_used=$(printf '%s' "$results_out" | tr '\n' ' ' | grep -oE 'depends on axioms: \[[^]]*\]' \
  | sed -E 's/.*\[(.*)\]/\1/' | tr ',' '\n' | tr -d ' ' | grep -v '^$' | sort -u || true)
for ax in $r_used; do
  case "$allowed" in
    *" $ax "*) ;;
    *) echo "FAIL: non-standard axiom in Results.lean: $ax"; fail=1 ;;
  esac
done

if [ "$fail" -ne 0 ]; then
  echo "check.sh: FAILED"
  exit 1
fi
echo "check.sh: all checks passed"
