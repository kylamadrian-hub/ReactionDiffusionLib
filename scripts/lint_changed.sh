#!/usr/bin/env bash
# Lint every .lean file changed against a base ref with the project's linter settings.
# Fails if Lean prints any warning or error for a changed file. Usage (repository root):
#
#     scripts/lint_changed.sh [BASE_REF]      # default: origin/main
#
# Lake's own notices (lines starting with "warning: <package>: repository has local changes"
# and the file list after them) are ignored; everything Lean prints for the file is not.
set -uo pipefail
cd "$(dirname "$0")/.."
base="${1:-origin/main}"
fail=0
files=$(git diff --name-only --diff-filter=AM "$base" HEAD -- '*.lean' | grep -v '^lakefile' || true)
[ -z "$files" ] && { echo "no changed .lean files"; exit 0; }
for f in $files; do
  out=$(lake env lean -DmaxSynthPendingDepth=3 -Dlinter.flexible=true \
        -Dlinter.mathlibStandardSet=true -DautoImplicit=false -Dlinter.style.longFile=1500 \
        "$f" 2>&1 | grep -v -E '^warning: [^ ]+: repository has local changes|^  ' || true)
  if [ -n "$out" ]; then echo "== $f"; echo "$out"; fail=1; else echo "ok  $f"; fi
done
exit $fail
