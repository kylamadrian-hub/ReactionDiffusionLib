#!/usr/bin/env python3
"""Elaborated-ABI hashes of the frozen declarations (or of any module's declarations).

For each name, Lean prints the constant's universe parameters, `repr` of its type and, for a
definition, `repr` of its value. Two normalizations make the text independent of the module
split: auxiliary proof constants `ReactionDiffusionLib.X._proof_k` become `AUTO_PROOF` (they are
theorems, i.e. proofs, deduplicated per module), and hygienic binder names `inst.«_@».<module> …`
lose the module name. The ABI hash of a declaration is the sha256 of its normalized block.
The frozen declarations are the `export`s of `frozen-manifest.json`, imported from its `path`s.

Library pins (`lib` mode): starting from the types of the frozen declarations (and the values of
the frozen definitions), Lean computes the closure of the constants of the dependency PaperLib
(constants whose defining module lies under one of the manifest's `library_pins.module_roots`,
`PaperLib` and `TauCeti`): every library constant named by a frozen declaration, and every library
constant named by the type or the value of a library definition already in the closure. For each one it prints the universe
parameters and `repr` of the elaborated type, and `repr` of the elaborated value (`NONE` for a
constant that is not a definition). `type_sha256` is the sha256 of the normalized
"universe parameters + type" text, `value_sha256` that of the normalized value text (`null` for a
constant that is not a definition, e.g. an auxiliary `_proof_k` theorem: proofs are irrelevant).

Usage:
  python3 scripts/abi_dump.py frozen               # hashes of the frozen files (JSON on stdout)
  python3 scripts/abi_dump.py file DRAFT.lean      # hashes of the declarations of a draft file
  python3 scripts/abi_dump.py lib                  # library pins of the frozen files (JSON)
Run from the repository root; uses `lake env lean`. Writes temporary files only under $TMPDIR.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

MANIFEST = Path("frozen-manifest.json")
DECL = re.compile(r"(?m)^(?:noncomputable )?(?:def|theorem) (\S+)")
TIMEOUT = 900  # seconds; a Lean run that takes longer is killed (it would hold the machine lock)

# Shared-DAG serialization of an `Expr`: every distinct subterm is printed once, as a line
# `id: node child-ids`, memoised in a hash map.  `repr` prints the tree and is exponential in
# the sharing depth of large elaborated statements (instance terms), so it is not used.
SER = """
open Lean in
private partial def abiSerGo (e : Expr) : StateM (Std.HashMap Expr Nat × Array String) Nat := do
  if let some i := (← get).1.get? e then return i
  let line ← match e with
    | .bvar i => pure s!"bvar {i}"
    | .fvar f => pure s!"fvar {f.name}"
    | .mvar m => pure s!"mvar {m.name}"
    | .sort u => pure s!"sort {u}"
    | .const n us => pure s!"const {n} {us}"
    | .app f a => do pure s!"app {← abiSerGo f} {← abiSerGo a}"
    | .lam n ty b bi => do pure s!"lam {n} {repr bi} {← abiSerGo ty} {← abiSerGo b}"
    | .forallE n ty b bi => do pure s!"pi {n} {repr bi} {← abiSerGo ty} {← abiSerGo b}"
    | .letE n ty v b nd => do
      pure s!"let {n} {nd} {← abiSerGo ty} {← abiSerGo v} {← abiSerGo b}"
    | .lit (.natVal k) => pure s!"nat {k}"
    | .lit (.strVal s) => pure s!"str {repr s}"
    | .mdata _ b => do pure s!"mdata {← abiSerGo b}"
    | .proj s k b => do pure s!"proj {s} {k} {← abiSerGo b}"
  let (m, a) ← get
  set (m.insert e a.size, a.push line)
  return a.size

open Lean in
private def abiSer (e : Expr) : String :=
  let (root, (_, lines)) := (abiSerGo e).run ({}, #[])
  let body := (lines.mapIdx fun i l => s!"{i}: {l}").toList
  "\\n".intercalate (body ++ [s!"root {root}"])
"""


def dump_code(names: list[str]) -> str:
    lst = ", ".join("`" + n for n in names)
    return SER + f"""
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [{lst}] do
    match env.find? n with
    | none => IO.println s!"@@ {{n}} MISSING"
    | some ci =>
      let v := match ci with
        | .defnInfo d => abiSer d.value
        | _ => ""
      IO.println s!"@@ {{n}}\\n{{ci.levelParams}}\\n{{abiSer ci.type}}\\n{{v}}"
"""


def lib_code(names: list[str]) -> str:
    lst = ", ".join("`" + n for n in names)
    roots = json.loads(MANIFEST.read_text(encoding="utf-8"))["library_pins"]["module_roots"]
    libs = ", ".join("`" + r for r in roots)
    return SER + f"""
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let libs : List Name := [{libs}]
  let inLib (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => libs.any (·.isPrefixOf (env.header.moduleNames[idx]!))
    | none => false
  let refs (ci : ConstantInfo) : Array Name :=
    match ci with
    | .defnInfo d => ci.type.getUsedConstants ++ d.value.getUsedConstants
    | _ => ci.type.getUsedConstants
  let mut seen : NameSet := {{}}
  let mut work : Array Name := #[]
  let mut i := 0
  for r in [{lst}] do
    let some ci := env.find? r | throwError "missing frozen constant {{r}}"
    for n in refs ci do
      if inLib n && !seen.contains n then
        seen := seen.insert n
        work := work.push n
  while i < work.size do
    let some ci := env.find? work[i]! | throwError "missing library constant {{work[i]!}}"
    for n in refs ci do
      if inLib n && !seen.contains n then
        seen := seen.insert n
        work := work.push n
    i := i + 1
  for n in work do
    let some ci := env.find? n | throwError "missing library constant {{n}}"
    let v := match ci with
      | .defnInfo d => abiSer d.value
      | _ => "NONE"
    IO.println s!"@@T {{n}}\n{{ci.levelParams}}\n{{abiSer ci.type}}"
    IO.println s!"@@V {{n}}\n{{v}}"
"""


def normalize(text: str) -> str:
    text = re.sub(r"ReactionDiffusionLib(?:\.[A-Za-z0-9_]+)+\._proof_[0-9]+", "AUTO_PROOF", text)
    text = re.sub(r"_@\.[A-Za-z0-9_.]+?\._hyg\.", "_@.MODULE._hyg.", text)
    return text


def lean_output(source: str) -> str:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False,
                                     dir=os.environ.get("TMPDIR")) as f:
        f.write(source)
        path = f.name
    try:
        proc = subprocess.run(["lake", "env", "lean", path], capture_output=True, text=True,
                              timeout=TIMEOUT)
    finally:
        os.unlink(path)
    if proc.returncode != 0:
        raise SystemExit(f"lean failed:\n{proc.stdout}{proc.stderr}")
    return normalize(proc.stdout)


def run(source: str) -> dict[str, str]:
    out = lean_output(source)
    blocks: dict[str, str] = {}
    for chunk in out.split("@@ ")[1:]:
        name = chunk.split("\n", 1)[0].strip()
        if name.endswith("MISSING"):
            raise SystemExit(f"missing constant: {name}")
        blocks[name] = hashlib.sha256(chunk.encode()).hexdigest()
    return blocks


def run_lib(source: str) -> dict[str, dict[str, str]]:
    parts = re.split(r"(?m)^@@([TV]) (\S+)\n", lean_output(source))
    pins: dict[str, dict[str, str]] = {}
    for k in range(1, len(parts), 3):
        key = {"T": "type_sha256", "V": "value_sha256"}[parts[k]]
        text = parts[k + 2]
        digest = None if text == "NONE\n" else hashlib.sha256(text.encode()).hexdigest()
        pins.setdefault(parts[k + 1], {})[key] = digest
    if not pins or any(set(v) != {"type_sha256", "value_sha256"} for v in pins.values()):
        raise SystemExit("library pins: incomplete Lean output")
    return dict(sorted(pins.items()))


def frozen_source(code) -> str:
    anchors = json.loads(MANIFEST.read_text(encoding="utf-8"))["anchors"]
    only = os.environ.get("ABI_ONLY")  # timing aid: restrict to one export
    anchors = [a for a in anchors if only in (None, a["export"])]
    names = [a["export"] for a in anchors]
    mods = [".".join(Path(a["path"]).with_suffix("").parts) for a in anchors]
    return "".join(f"import {m}\n" for m in mods) + code(names)


def main() -> int:
    if sys.argv[1] == "lib":
        json.dump(run_lib(frozen_source(lib_code)), sys.stdout, indent=1, ensure_ascii=False)
        print()
        return 0
    if sys.argv[1] == "frozen":
        source = frozen_source(dump_code)
    else:
        text = Path(sys.argv[2]).read_text(encoding="utf-8")
        namespace = re.search(r"(?m)^namespace (\S+)", text)
        names = [(namespace.group(1) + "." if namespace else "") + n for n in DECL.findall(text)]
        text = re.sub(r"(?m)^module$", "", text)
        text = re.sub(r"(?m)^public import ", "import ", text)
        text = re.sub(r"(?m)^@\[expose\] public section$", "section", text)
        source = text + dump_code(names)
    json.dump(run(source), sys.stdout, indent=1, ensure_ascii=False)
    print()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
