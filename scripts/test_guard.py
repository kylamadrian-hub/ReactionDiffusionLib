#!/usr/bin/env python3
"""Self-test of `scripts/check_frozen_anchors.py`: seal bodies, the `library_pins` schema, the
DRAFT_SORRY quarantine and the tracked/untracked file scopes.

Run from anywhere: `python3 scripts/test_guard.py`.  Reads the frozen files; writes nothing in the
repository (the end-to-end cases work on a copy under $TMPDIR, made a git checkout of its own).
"""
from __future__ import annotations

import copy
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "scripts"))
import check_frozen_anchors as guard  # noqa: E402

def _pick_draft_anchor():
    """Pick a theorem anchor from the manifest to exercise the guard with.

    The tests need an anchor in state DRAFT_SORRY (for the quarantine cases) whose one-line seal
    fits in 100 columns.  The first such DRAFT_SORRY anchor in manifest order is used.  If there
    is none (for instance once every anchor is sealed), the first SEALED theorem anchor with a
    short one-line seal that no other tracked file imports (nor its provider) is used instead,
    and the end-to-end cases turn it back into a DRAFT_SORRY anchor (body `by sorry`, state
    DRAFT_SORRY) in their temporary copy only.
    """
    manifest = json.loads((ROOT / "frozen-manifest.json").read_text(encoding="utf-8"))
    tracked = [ROOT / p for p in subprocess.run(
        ["git", "ls-files", "-z", "*.lean"], cwd=ROOT, capture_output=True,
        check=True).stdout.decode("utf-8").split("\0") if p]

    def imported_elsewhere(module: str, allowed: set[Path]) -> bool:
        pattern = re.compile(r"^\s*(?:public\s+)?import\s+" + re.escape(module) + r"\s*$", re.M)
        return any(f not in allowed and f.is_file()
                   and pattern.search(f.read_text(encoding="utf-8")) for f in tracked)

    for wanted in ("DRAFT_SORRY", "SEALED"):
        for a in manifest["anchors"]:
            if a.get("kind") != "theorem" or a.get("state") != wanted:
                continue
            path = ROOT / a["path"]
            text = path.read_text(encoding="utf-8")
            marker = text.index("FROZEN_ANCHOR_PROOF_BEGIN")
            prefix = text[:text.index("\n", marker) + 1]
            binders = " ".join(guard.explicit_binders(prefix))
            export = a["implementation"]["export"]
            if len(f"  by exact {export} {binders}") <= 100 and len(binders.split()) >= 2:
                module = a["path"].removesuffix(".lean").replace("/", ".")
                provider = a["implementation"]["module"]
                provider_file = ROOT / (provider.replace(".", "/") + ".lean")
                # A sealed anchor can only be turned back into a draft if nothing else imports
                # it or its provider (otherwise the quarantine would rightly fire).
                if wanted == "SEALED" and (imported_elsewhere(module, {path})
                                           or imported_elsewhere(provider, {path, provider_file})):
                    continue
                return (path, module, a["implementation"]["module"], export, binders,
                        a["export"], guard.enclosing_namespace(prefix), wanted == "SEALED")
    raise SystemExit("test_guard: no theorem anchor with a short seal line")


(FILE, ANCHOR, PROVIDER, EXPORT, BINDERS, ANCHOR_EXPORT, ANCHOR_NS,
 WAS_SEALED) = _pick_draft_anchor()
SHORT = EXPORT.rsplit(".", 1)[1]
MISSING = " ".join(BINDERS.split()[1:])
HEADER = "module\n\n"

failures: list[str] = []


def expect(label: str, got: bool, want: bool) -> None:
    status = "ok  " if got == want else "FAIL"
    print(f"{status} {label}: {'passes' if got else 'fails'} (expected {'pass' if want else 'fail'})")
    if got != want:
        failures.append(label)


def prefix_of(text: str) -> str:
    marker = text.index("FROZEN_ANCHOR_PROOF_BEGIN")
    return text[:text.index("\n", marker) + 1]


def seal_cases() -> None:
    prefix = prefix_of(FILE.read_text(encoding="utf-8"))
    namespace = guard.enclosing_namespace(prefix)
    expect("enclosing namespace is the anchor's namespace",
           namespace == ANCHOR_NS and ANCHOR_EXPORT.startswith(ANCHOR_NS + "."), True)
    expect("explicit binders parsed", guard.explicit_binders(prefix) == BINDERS.split(), True)
    reversed_binders = " ".join(reversed(BINDERS.split()))
    cases = [
        ("full name", f"  by exact {EXPORT} {BINDERS}\n", True),
        ("different full name", f"  by exact ReactionDiffusionLib.Proof.other {BINDERS}\n", False),
        ("name relative to another namespace", f"  by exact Proof.{SHORT} {BINDERS}\n",
         False),
        ("bare short name", f"  by exact {SHORT} {BINDERS}\n", False),
        ("root-qualified name", f"  by exact _root_.{EXPORT} {BINDERS}\n", False),
        ("reversed binder order", f"  by exact {EXPORT} {reversed_binders}\n", False),
        ("missing binder", f"  by exact {EXPORT} {MISSING}\n", False),
        ("simpa using", f"  by simpa using {EXPORT} {BINDERS}\n", False),
        ("two-line body, binders left of `exact`", f"  by exact {EXPORT}\n    {BINDERS}\n",
         False),
        ("two-line body, binders at the column of `exact`",
         f"  by exact {EXPORT}\n     {BINDERS}\n", False),
        ("two-line body, binders past `exact`", f"  by exact {EXPORT}\n      {BINDERS}\n", True),
        ("two-line body, reversed binders", f"  by exact {EXPORT}\n      {reversed_binders}\n",
         False),
        ("two-line body, missing binder", f"  by exact {EXPORT}\n      {MISSING}\n", False),
        ("two-line body, tab indent", f"  by exact {EXPORT}\n\t\t{BINDERS}\n", False),
        ("two-line body, blank line between", f"  by exact {EXPORT}\n\n      {BINDERS}\n",
         False),
        ("wrapped binders past `exact`",
         f"  by exact {EXPORT}\n      {BINDERS.split()[0]}\n      {MISSING}\n", True),
        ("wrapped binders, second line at the column of `exact`",
         f"  by exact {EXPORT}\n      {BINDERS.split()[0]}\n     {MISSING}\n", False),
        ("wrapped binders, blank line between",
         f"  by exact {EXPORT}\n      {BINDERS.split()[0]}\n\n      {MISSING}\n", False),
        ("wrapped binders, tab indent",
         f"  by exact {EXPORT}\n      {BINDERS.split()[0]}\n\t\t{MISSING}\n", False),
        ("wrapped binders, reversed",
         f"  by exact {EXPORT}\n      {MISSING}\n      {BINDERS.split()[0]}\n", False),
        ("wrapped binders, tactic after",
         f"  by exact {EXPORT}\n      {BINDERS}\n  rfl\n", False),
        ("two-line simpa using", f"  by simpa using {EXPORT}\n      {BINDERS}\n", False),
        ("two-line, different full name",
         f"  by exact ReactionDiffusionLib.Proof.other\n      {BINDERS}\n", False),
        ("sorry", "  by sorry\n", False),
    ]
    for label, body, want in cases:
        expect(f"seal: {label}", guard.seal_body_ok(prefix, body, EXPORT, namespace), want)


def run_guard(root: Path, manifest: dict) -> list[str]:
    checker = guard.Guard(root)
    checker.check(copy.deepcopy(manifest))
    return checker.errors


def git(root: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)


def make_copy(tmp: Path, manifest: dict) -> Path:
    """Copy the tracked files, the frozen files and their providers into a fresh git checkout
    (untracked work in progress of the repository is not copied)."""
    root = tmp / "repo"
    root.mkdir()
    listed = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, capture_output=True,
                            check=True).stdout.decode("utf-8").split("\0")
    paths = {p for p in listed if p} | {a["path"] for a in manifest["anchors"]}
    paths |= {a["implementation"]["module"].replace(".", "/") + ".lean"
              for a in manifest["anchors"] if "implementation" in a}
    for rel in paths:
        if (ROOT / rel).is_file():
            (root / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / rel, root / rel)
    git(root, "init", "-q")
    git(root, "add", "-A")
    return root


def end_to_end_cases() -> None:
    manifest = json.loads((ROOT / "frozen-manifest.json").read_text(encoding="utf-8"))
    expect("guard on the repository", run_guard(ROOT, manifest) == [], True)
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as tmp:
        root = make_copy(Path(tmp), manifest)
        expect("guard on the git copy", run_guard(root, manifest) == [], True)
        target = root / FILE.relative_to(ROOT)
        if WAS_SEALED:
            # In the copy only: turn the chosen sealed anchor back into a DRAFT_SORRY anchor.
            manifest = copy.deepcopy(manifest)
            entry = next(a for a in manifest["anchors"] if a["export"] == ANCHOR_EXPORT)
            entry["state"] = "DRAFT_SORRY"
            target.write_text(
                re.sub(r"(-- FROZEN_ANCHOR_PROOF_BEGIN\n).*?(-- FROZEN_ANCHOR_PROOF_END)",
                       lambda m: m.group(1) + "  by sorry\n" + m.group(2),
                       target.read_text(encoding="utf-8"), flags=re.S),
                encoding="utf-8")
            git(root, "add", "-A")
            expect("guard on the git copy, anchor back to DRAFT_SORRY",
                   run_guard(root, manifest) == [], True)
        original = target.read_text(encoding="utf-8")
        sealed = copy.deepcopy(manifest)
        entry = next(a for a in sealed["anchors"] if a["path"].endswith(FILE.name))
        entry["state"] = "SEALED"
        for label, body, want in [
            ("full name", f"  by exact {EXPORT} {BINDERS}\n", True),
            ("different name", f"  by exact ReactionDiffusionLib.Proof.other_name {BINDERS}\n",
             False),
            ("simpa using", f"  by simpa using {EXPORT} {BINDERS}\n", False),
            ("two-line, binders past `exact`", f"  by exact {EXPORT}\n      {BINDERS}\n", True),
            ("two-line, binders at the column of `exact`",
             f"  by exact {EXPORT}\n     {BINDERS}\n", False),
        ]:
            mutated = re.sub(r"(-- FROZEN_ANCHOR_PROOF_BEGIN\n).*?(-- FROZEN_ANCHOR_PROOF_END)",
                             lambda m: m.group(1) + body + m.group(2), original, flags=re.S)
            target.write_text(mutated, encoding="utf-8")
            errors = [e for e in run_guard(root, sealed) if "SEALED body" in e]
            expect(f"guard, sealed copy: {label}", errors == [], want)
        # Frozen bytes.
        target.write_text(original.replace("theorem ", "theorem  ", 1), encoding="utf-8")
        expect("guard: frozen prefix byte change", run_guard(root, manifest) == [], False)
        target.write_text(original.replace("  by sorry\n", "  by\n  simp\n  sorry\n"), encoding="utf-8")
        expect("guard: DRAFT_SORRY body other than `by sorry`", run_guard(root, manifest) == [], False)
        target.write_text(original, encoding="utf-8")
        definition = root / manifest["anchors"][0]["path"]
        saved = definition.read_bytes()
        definition.write_bytes(saved + b"\n")
        expect("guard: frozen definition byte change", run_guard(root, manifest) == [], False)
        definition.write_bytes(saved)
        expect("guard: restored copy", run_guard(root, manifest) == [], True)
        # Scope: tracked files are scanned for placeholders and axioms; every non-ignored file
        # for the DRAFT_SORRY quarantine; ignored files not at all.
        work = root / "ReactionDiffusionLib/ObliqueProblem/Internal/Work.lean"
        work.parent.mkdir(parents=True, exist_ok=True)
        files = [
            ("untracked sorry (work in progress) tolerated",
             "theorem t : True := by sorry\n", False, True),
            ("tracked sorry", "theorem t : True := by sorry\n", True, False),
            ("tracked admit", "theorem t : True := by admit\n", True, False),
            ("tracked axiom", "axiom a : False\n", True, False),
            ("untracked import of a DRAFT_SORRY anchor", f"import {ANCHOR}\n", False, False),
            ("tracked import of a DRAFT_SORRY anchor", f"import {ANCHOR}\n", True, False),
            ("untracked import of a registered provider", f"import {PROVIDER}\n", False, False),
            ("tracked use of a provider export", f"example := @{EXPORT}\n", True, False),
            ("tracked use of a DRAFT_SORRY export",
             f"example := @{ANCHOR_EXPORT}\n", True, False),
            ("tracked import of the frozen definition",
             "import ReactionDiffusionLib.GilbargTrudinger.Ch06_Schauder.IsC2AlphaBoundaryPortion\n",
             True, True),
        ]
        for label, body, tracked, want in files:
            work.write_text(HEADER + body, encoding="utf-8")
            if tracked:
                git(root, "add", str(work.relative_to(root)))
            expect(f"guard, scope: {label}", run_guard(root, manifest) == [], want)
            if tracked:
                git(root, "rm", "-q", "--cached", str(work.relative_to(root)))
            work.unlink()
        (root / ".gitignore").write_text("private/\n", encoding="utf-8")
        ignored = root / "private/Probe.lean"
        ignored.parent.mkdir()
        ignored.write_text(HEADER + f"import {ANCHOR}\ntheorem t : True := by sorry\n",
                           encoding="utf-8")
        expect("guard, scope: ignored private/ draft", run_guard(root, manifest) == [], True)
        for label, change in [
            ("library_pins missing", lambda m: m.pop("library_pins")),
            ("library_pins extra field", lambda m: m["library_pins"].update(extra="x")),
            ("library_pins no module roots", lambda m: m["library_pins"].update(module_roots=[])),
            ("library_pins bad hash",
             lambda m: m["library_pins"]["constants"][0].update(type_sha256="00")),
            ("library_pins commit not information-only",
             lambda m: m["library_pins"].update(commit_role="BINDING")),
            ("abi hash malformed", lambda m: m["anchors"][1].update(abi_sha256="00")),
            ("provider module missing",
             lambda m: m["anchors"][1]["implementation"].update(
                 module="ReactionDiffusionLib.Proof.Missing")),
            ("definition marked DRAFT_SORRY",
             lambda m: m["anchors"][0].update(state="DRAFT_SORRY")),
            ("hash_moves malformed", lambda m: m.update(hash_moves=[{"date": "x"}])),
        ]:
            bad = copy.deepcopy(manifest)
            change(bad)
            expect(f"guard, manifest: {label}", run_guard(root, bad) == [], False)


def main() -> int:
    seal_cases()
    end_to_end_cases()
    print("ALL GUARD TESTS PASSED" if not failures else f"GUARD TESTS FAILED: {failures}")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
