#!/usr/bin/env bash
# Project check. Exit code 0 = every check passed.
#   1. Frozen anchors: bytes, hashes, markers, DRAFT_SORRY quarantine, no stray sorry/axiom;
#      then the guard's self-test (scripts/test_guard.py).
#   2. Every .lean file is a module (and within the size limit).
#   3. Build of the frozen modules (and their imports); `lake build` builds the whole
#      library.
#   4. Elaborated terms of the frozen declarations match the manifest ABI hashes.
#   5. Library pins: the closure of PaperLib/TauCeti constants used by the frozen
#      declarations, and the hashes of their elaborated types and values, match the manifest.
#      The PaperLib commit (vendored copy, vendor/PaperLib/README.md) is reported for
#      information only.
set -uo pipefail
cd "$(dirname "$0")/.."
fail=0
echo "== 1. Frozen anchors ==";  python3 scripts/check_frozen_anchors.py --root . --manifest frozen-manifest.json || fail=1
python3 scripts/test_guard.py > "${TMPDIR:-/tmp}/test_guard.out" \
  && tail -n 1 "${TMPDIR:-/tmp}/test_guard.out" \
  || { cat "${TMPDIR:-/tmp}/test_guard.out"; fail=1; }
echo "== 2. Modules ==";         python3 scripts/check_lean_modules.py --root . || fail=1
echo "== 3. Build (frozen modules) =="
frozen_modules=$(python3 -c 'import json, pathlib
for a in json.load(open("frozen-manifest.json"))["anchors"]:
    print(".".join(pathlib.Path(a["path"]).with_suffix("").parts))')
# shellcheck disable=SC2086
lake build $frozen_modules || fail=1
echo "== 4. ABI hashes =="
python3 scripts/abi_dump.py frozen > "${TMPDIR:-/tmp}/abi_now.json" && python3 - <<'PY' || fail=1
import json, os
now = json.load(open(os.path.join(os.environ.get("TMPDIR", "/tmp"), "abi_now.json")))
man = {a["export"]: a["abi_sha256"] for a in json.load(open("frozen-manifest.json"))["anchors"]}
bad = [n for n in man if now.get(n) != man[n]]
print("ok: all", len(man), "ABI hashes match" if not bad else f"FAIL: ABI drift {bad}")
raise SystemExit(1 if bad else 0)
PY
echo "== 5. Library pins =="
python3 scripts/abi_dump.py lib > "${TMPDIR:-/tmp}/lib_now.json" && python3 - <<'PY' || fail=1
import json, os
now = json.load(open(os.path.join(os.environ.get("TMPDIR", "/tmp"), "lib_now.json")))
pins = json.load(open("frozen-manifest.json"))["library_pins"]
man = {c["name"]: {"type_sha256": c["type_sha256"], "value_sha256": c["value_sha256"]}
       for c in pins["constants"]}
missing = sorted(set(now) - set(man))
extra = sorted(set(man) - set(now))
drift = sorted(n for n in set(now) & set(man) if now[n] != man[n])
# PaperLib is vendored (vendor/PaperLib, copied unchanged except a documented rename): its README
# records the upstream commit.
readme = os.path.join("vendor", pins["library"], "README.md")
head = next((line.split(":", 1)[1].strip() for line in open(readme, encoding="utf-8")
             if line.startswith("Upstream commit:")), "") if os.path.isfile(readme) else ""
head = head or "unknown"
same = "same as" if head == pins["commit_at_pinning"] else "differs from"
print(f"info: {pins['library']} at {head} ({same} commit at pinning {pins['commit_at_pinning']})")
for label, names in (("unpinned constant in closure", missing),
                     ("pinned constant no longer in closure", extra),
                     ("type/value hash drift", drift)):
    if names:
        print(f"FAIL: {label}: {names}")
ok = not (missing or extra or drift)
if ok:
    print("ok: all", len(man), "library pins match (types and values)")
raise SystemExit(0 if ok else 1)
PY
[[ $fail -eq 0 ]] && echo "ALL CHECKS PASSED" || echo "SOME CHECKS FAILED"
exit $fail
