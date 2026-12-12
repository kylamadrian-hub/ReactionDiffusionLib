#!/usr/bin/env bash
# Fails if a Lean source file of the library contains `sorry`, `admit`, `native_decide` or an
# `axiom` declaration. Run from the repository root:
#
#     scripts/forbidden_tokens.sh
#
# The axiom audit (`scripts/axiom_audit.py`) is the authoritative check; this grep is a fast
# first line of defence.
set -euo pipefail
cd "$(dirname "$0")/.."
pattern='\b(sorry|admit|native_decide)\b|^[[:space:]]*(@\[[^]]*\][[:space:]]*)?((private|protected|noncomputable|unsafe)[[:space:]]+)*axiom[[:space:]]'
if grep -rnE --include='*.lean' "$pattern" ReactionDiffusionLib; then
  echo "forbidden tokens found" >&2
  exit 1
fi
echo "no sorry, admit, native_decide or axiom declarations in ReactionDiffusionLib/"
