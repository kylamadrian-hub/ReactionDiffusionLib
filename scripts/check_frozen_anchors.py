#!/usr/bin/env python3
"""Fail-closed local checker for an author-approved frozen-anchor manifest.

This tool verifies supplied baselines only.  It deliberately has no update,
accept, or rebaseline command: an author-approved successor is external work.

Release copy for ReactionDiffusionLib.  The manifest is a derived file restricted to the shipped
anchors; it carries no approval references (`approval_ref`, `ruling_ref`) and no record of
hash moves (both optional here).  Which `.lean` files are scanned (in a git checkout; outside one, every file outside `.git`/`.lake`):

* DRAFT_SORRY quarantine (imports of a DRAFT_SORRY anchor or of a registered provider, and uses
  of their export names): every file git does not ignore, tracked or untracked, so that work in
  progress (e.g. untracked `ObliqueProblem/Internal/**`) cannot reach a draft either.
* stray `sorry`/`admit` and project-owned `axiom`/`constant` commands: tracked files (index, so
  staged files count), plus the manifest's frozen files and existing provider modules.  Untracked
  work in progress is tolerated until it is staged.
* The gitignored `private/` tree is never scanned.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

HEX = re.compile(r"^[0-9a-f]{64}$")
FQ = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+$")
MARKERS = ("FROZEN_ANCHOR_PREFIX_BEGIN", "FROZEN_ANCHOR_PROOF_BEGIN",
           "FROZEN_ANCHOR_PROOF_END", "FROZEN_ANCHOR_SUFFIX_BEGIN",
           "FROZEN_ANCHOR_SUFFIX_END")
# Module-system imports: `public`, `meta` and `all` qualifiers are accepted.
IMPORT = re.compile(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.]*)\s*$")
DECL = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*"
    r"((?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec|meta)\s+)*)"
    r"(theorem|lemma|def|abbrev|opaque|structure|class|inductive|axiom|constant|instance|example)\b"
    r"(?:\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*))?"
)
NAMESPACE = re.compile(r"^[ \t]*namespace\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)\b")
SECTION = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*((?:(?:public|private|noncomputable)\s+)*)"
    r"section(?:\s+[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)?[ \t]*$")
END = re.compile(r"^[ \t]*end(?:\s+[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)?[ \t]*$")
PLACEHOLDER = re.compile(r"\b(?:sorry|admit)\b")
MODULE_KEYWORD = re.compile(r"module(?![\w'.!?])")


def has_module_header(text: str) -> bool:
    """True when `module` is the first token after `--` and (nested) `/- -/` comments.

    A doc comment `/-- -/` or module doc `/-! -/` is a command: it cannot
    precede `module`.
    """
    index, size = 0, len(text)
    while index < size:
        if text[index].isspace() or text[index] == "\ufeff":
            index += 1
        elif text.startswith("--", index):
            newline = text.find("\n", index)
            index = size if newline < 0 else newline + 1
        elif text.startswith("/-", index) and not text.startswith(("/--", "/-!"), index):
            depth, index = 1, index + 2
            while index < size and depth:
                if text.startswith("/-", index):
                    depth, index = depth + 1, index + 2
                elif text.startswith("-/", index):
                    depth, index = depth - 1, index + 2
                else:
                    index += 1
        else:
            return MODULE_KEYWORD.match(text, index) is not None
    return False


def explicit_binders(prefix: str) -> list[str] | None:
    """Explicit binder names, in order, of the one theorem header that ends the frozen prefix."""
    prefix = re.sub(r"(?s)/-.*?-/", " ", prefix)
    prefix = re.sub(r"--[^\n]*", " ", prefix)
    starts = list(re.finditer(r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:protected|private|public|"
                              r"noncomputable|nonrec)[ \t]+)*(?:theorem|lemma)[ \t]+[^\s({\[:]+", prefix))
    if len(starts) != 1:
        return None
    names: list[str] = []
    closing = {"(": ")", "{": "}", "[": "]", "\u2983": "\u2984"}
    stack: list[str] = []
    opened = 0
    for k in range(starts[0].end(), len(prefix)):
        ch = prefix[k]
        if not stack and ch == ":":
            return names
        if ch in closing:
            if not stack:
                opened = k + 1
                kind = ch
            stack.append(closing[ch])
        elif stack and ch == stack[-1]:
            stack.pop()
            if not stack and kind == "(":
                head, colon, _ = prefix[opened:k].partition(":")
                group = head.split()
                if not colon or not group or not all(re.fullmatch(r"[^\W\d][\w']*", n) for n in group):
                    return None
                names += group
                if len(set(names)) != len(names):
                    return None  # shadowed binders: an argument would not refer to the intended one
        elif not stack and not ch.isspace():
            return None
    return None


def enclosing_namespace(prefix: str) -> str:
    """The namespace open at the end of the frozen prefix (`""` at the root), from its
    `namespace`/`section`/`end` commands, comments and strings blanked."""
    namespaces: list[str] = []
    blocks: list[int] = []
    for line in Guard.code_mask(prefix).splitlines():
        namespace = NAMESPACE.match(line)
        if namespace:
            parts = namespace.group(1).split(".")
            namespaces.extend(parts)
            blocks.append(len(parts))
        elif SECTION.match(line):
            blocks.append(0)
        elif END.match(line) and blocks:
            count = blocks.pop()
            if count:
                del namespaces[-count:]
    return ".".join(namespaces)


def seal_body_ok(prefix: str, body: str, export: object, namespace: str = "") -> bool:
    """`by exact EXPORT`, or `by exact EXPORT x y z` where `x y z` are exactly the explicit binders of
    the frozen theorem, in order, with distinct names, on one line (a binder that is also a tactic
    name on a new line would run as a tactic).  The bare export cannot close a theorem with explicit
    binders before the colon.  `simpa using` is refused: it may bridge to a different statement.

    EXPORT may also be written relative to `namespace`, the namespace that the frozen prefix leaves
    open (author, 2026-12-11): inside `namespace N`, `N.Proof.x` may be written `Proof.x`.  Only
    that exact prefix may be stripped.  Lean resolves an identifier in the innermost open namespace
    first (`N.Proof.x` before a root `Proof.x` or an `open`ed one), so the relative name denotes
    the export whenever the export exists, which the build checks.

    The applied form may be split (for a seal line over 100 columns): `by exact EXPORT` on the
    first line (no blank line before it) and exactly the explicit binders, in order, on one or more
    continuation lines, each indented with spaces strictly past the column of `exact` (author,
    2026-12-14: the binder list may wrap).  Lean then parses every continuation line as arguments
    of EXPORT; at or left of that column a binder would start a new tactic or end the `by` block.
    Tabs and blank lines are refused in this form."""
    if not isinstance(export, str):
        return False
    names = [export]
    if namespace and export.startswith(namespace + ".") and len(export) > len(namespace) + 1:
        names.append(export[len(namespace) + 1:])
    for candidate in names:
        name = re.escape(candidate)
        if re.fullmatch(r"[ \t\n]*by[ \t]+exact[ \t]+" + name + r"[ \t\n]*", body):
            return True
        applied = re.fullmatch(
            r"[ \t\n]*by[ \t]+exact[ \t]+" + name + r"((?:[ \t]+[^\W\d][\w']*)+)[ \t\n]*", body)
        if applied is not None and applied.group(1).split() == explicit_binders(prefix):
            return True
        split = re.fullmatch(
            r"( *)by +(exact) +" + name
            + r" *\n((?: +[^\W\d][\w']*(?: +[^\W\d][\w']*)* *\n)+)",
            body)
        if split is not None:
            continuation = split.group(3).split("\n")[:-1]
            if (all(len(line) - len(line.lstrip(" ")) > split.start(2) for line in continuation)
                    and " ".join(continuation).split() == explicit_binders(prefix)):
                return True
    return False


class Guard:
    def __init__(self, root: Path, allow_non_module: bool = False) -> None:
        self.root = root.resolve()
        self.allow_non_module = allow_non_module
        self.errors: list[str] = []
        self.allowed_sorry: dict[Path, set[tuple[int, int]]] = {}
        self.scanned_extra: list[Path] = []

    def fail(self, message: str) -> None:
        self.errors.append(message)

    @staticmethod
    def digest(data: str | bytes) -> str:
        raw = data.encode("utf-8") if isinstance(data, str) else data
        return hashlib.sha256(raw).hexdigest()

    @staticmethod
    def read_utf8(path: Path) -> str:
        """Decode UTF-8 without universal-newline normalization."""
        return path.read_bytes().decode("utf-8")

    @staticmethod
    def code_mask(text: str) -> str:
        """Blank comments and strings while retaining offsets/newlines.

        This is deliberately a lexer-sized defense, not a Lean parser.  It
        handles nested block comments, line comments, ordinary/triple strings,
        escapes, and ordinary character literals well enough for quarantine
        token checks without treating prose as executable Lean.
        """
        out = list(text)

        def blank(start: int, end: int) -> None:
            for index in range(start, end):
                if out[index] != "\n":
                    out[index] = " "

        index, size = 0, len(text)
        while index < size:
            if text.startswith("--", index):
                end = text.find("\n", index)
                end = size if end == -1 else end
                blank(index, end)
                index = end
            elif text.startswith("/-", index):
                start, depth = index, 1
                index += 2
                while index < size and depth:
                    if text.startswith("/-", index):
                        depth, index = depth + 1, index + 2
                    elif text.startswith("-/", index):
                        depth, index = depth - 1, index + 2
                    else:
                        index += 1
                blank(start, index)
            elif text.startswith('"""', index):
                start = index
                end = text.find('"""', index + 3)
                index = size if end == -1 else end + 3
                blank(start, index)
            elif text[index] == '"':
                start, index = index, index + 1
                while index < size:
                    if text[index] == "\\":
                        index += 2
                    elif text[index] == '"':
                        index += 1
                        break
                    else:
                        index += 1
                blank(start, min(index, size))
            elif text[index] == "'" and (index == 0 or not (text[index - 1].isalnum() or text[index - 1] in "_'")):
                start, index = index, index + 1
                while index < size:
                    if text[index] == "\\":
                        index += 2
                    elif text[index] == "'":
                        index += 1
                        break
                    else:
                        index += 1
                blank(start, min(index, size))
            else:
                index += 1
        return "".join(out)

    def git_files(self, *flags: str) -> list[Path] | None:
        """`.lean` files listed by `git ls-files FLAGS` under the root (None outside a checkout)."""
        try:
            listed = subprocess.run(["git", "ls-files", "-z", *flags, "--", "*.lean"],
                                    cwd=self.root, capture_output=True, check=True)
            inside = subprocess.run(["git", "rev-parse", "--show-toplevel"], cwd=self.root,
                                    capture_output=True, text=True, check=True)
        except (OSError, subprocess.CalledProcessError):
            return None
        if Path(inside.stdout.strip()).resolve() != self.root:
            return None  # the root is not the top of its own checkout: scan the tree instead
        names = [name for name in listed.stdout.decode("utf-8").split("\0") if name]
        return [self.root / name for name in names if (self.root / name).is_file()]

    def all_files(self) -> list[Path]:
        return [path for path in self.root.rglob("*.lean")
                if ".lake" not in path.parts and ".git" not in path.parts]

    def project_files(self) -> list[Path]:
        """Files for the import graph and the DRAFT_SORRY quarantine: everything not ignored."""
        found = self.git_files("--cached", "--others", "--exclude-standard")
        return self.all_files() if found is None else found

    def tracked_files(self) -> list[Path]:
        """Files for the stray-placeholder and axiom checks: tracked (or staged) files, the frozen
        files of the manifest and their existing provider modules."""
        found = self.git_files("--cached")
        if found is None:
            return self.all_files()
        seen = {path.resolve(): path for path in found}
        for path in self.scanned_extra:
            seen.setdefault(path.resolve(), path)
        return list(seen.values())

    def declarations(self, text: str) -> list[tuple[str | None, str, str | None, str | None]]:
        """Lexically resolve common declaration commands under simple namespaces.

        In a module a declaration is private unless it is marked `public` or
        lies in a `public section`; such a declaration is reported as
        `private`. `_root_.X` names X.
        """
        module = has_module_header(text)
        namespaces: list[str] = []
        blocks: list[tuple[str, int, str | None]] = []
        found: list[tuple[str | None, str, str | None, str | None]] = []
        for line in self.code_mask(text).splitlines():
            namespace = NAMESPACE.match(line)
            if namespace:
                parts = namespace.group(1).split(".")
                namespaces.extend(parts)
                blocks.append(("namespace", len(parts), None))
                continue
            section = SECTION.match(line)
            if section:
                words = section.group(1).split()
                visibility = "public" if "public" in words else "private" if "private" in words else None
                blocks.append(("section", 0, visibility))
                continue
            if END.match(line):
                if blocks:
                    block, count, _visibility = blocks.pop()
                    if block == "namespace" and count:
                        del namespaces[-count:]
                continue
            for declaration in DECL.finditer(line):
                modifiers, kind, name = declaration.groups()
                words = modifiers.split()
                default = next((visibility for _block, _count, visibility in reversed(blocks)
                                if visibility is not None), "private" if module else "public")
                private = "private" in words or ("public" not in words and default == "private")
                modifier = "private" if private else "protected" if "protected" in words else None
                if name is None:
                    fq_name = None
                elif name.startswith("_root_."):
                    fq_name = name[len("_root_."):]
                else:
                    fq_name = ".".join([*namespaces, *name.split(".")])
                found.append((modifier, kind, name, fq_name))
        return found

    def path(self, value: Any, label: str) -> Path | None:
        if not isinstance(value, str) or not value.endswith(".lean"):
            self.fail(f"{label}: must be a relative .lean path")
            return None
        candidate = (self.root / value).resolve()
        if self.root not in candidate.parents or candidate == self.root:
            self.fail(f"{label}: path escapes --root")
            return None
        if not candidate.is_file():
            self.fail(f"{label}: missing file {value}")
            return None
        return candidate

    def hash(self, value: Any, label: str) -> bool:
        if not isinstance(value, str) or not HEX.fullmatch(value):
            self.fail(f"{label}: expected 64 lowercase hexadecimal characters")
            return False
        return True

    def check(self, data: Any) -> None:
        if not isinstance(data, dict):
            self.fail("manifest: expected JSON object")
            return
        required = {"schema_version", "manifest_state", "seal_limits", "library_pins", "anchors"}
        if not required <= set(data) <= required | {"hash_moves"}:
            self.fail("manifest: schema has missing or unauthorized top-level fields")
        self.check_library_pins(data.get("library_pins"))
        self.check_hash_moves(data.get("hash_moves", []))
        if data.get("schema_version") != 1:
            self.fail("manifest: unsupported or missing schema_version (only 1 is authorized)")
        if data.get("manifest_state") != "AUTHOR_APPROVED":
            self.fail("manifest: state must be AUTHOR_APPROVED")
        limits = data.get("seal_limits")
        if (not isinstance(limits, dict) or set(limits) != {"max_body_lines", "max_body_bytes"}
                or not isinstance(limits.get("max_body_lines"), int)
                or not isinstance(limits.get("max_body_bytes"), int)
                or limits["max_body_lines"] < 1 or limits["max_body_bytes"] < 1):
            self.fail("manifest: seal_limits must have positive max_body_lines and max_body_bytes")
            limits = {"max_body_lines": 1, "max_body_bytes": 1}
        anchors = data.get("anchors")
        if not isinstance(anchors, list) or not anchors:
            self.fail("manifest: anchors must be a nonempty array")
            return
        paths: set[str] = set()
        exports: set[str] = set()
        ids: set[str] = set()
        modules: dict[str, Path] = {}
        parsed: list[tuple[dict[str, Any], Path, Path | None]] = []
        for number, item in enumerate(anchors):
            if not isinstance(item, dict):
                self.fail(f"anchor[{number}]: expected object")
                continue
            path = self.check_entry(item, number, paths, exports, ids, limits)
            if path is None:
                continue
            modules[self.module_name(path)] = path
            self.scanned_extra.append(path)
            implementation = None
            if item.get("kind") == "theorem":
                implementation = self.implementation_path(item, number)
                if implementation is not None:
                    modules[item["implementation"]["module"]] = implementation
                    self.scanned_extra.append(implementation)
            parsed.append((item, path, implementation))
        self.check_split_groups(anchors)
        self.check_import_graph(modules, parsed)
        self.check_draft_quarantine(parsed)
        self.check_all_sorries()
        self.check_forbidden_axioms_constants()

    def check_hash_moves(self, moves: Any) -> None:
        """Record of author-approved hash moves (semantics-neutral byte changes of frozen files, e.g.
        docstrings): each entry has a date, a reason, the approval, `abi_unchanged: true`, and the
        old and new sha256 of every frozen file it touched.  The current hashes are checked against
        the anchors as usual; this record is the audit trail of why they changed."""
        label = "manifest.hash_moves"
        if not isinstance(moves, list):
            self.fail(f"{label}: expected an array")
            return
        for number, move in enumerate(moves):
            where = f"{label}[{number}]"
            if not isinstance(move, dict) or set(move) != {"date", "reason", "approval",
                                                           "abi_unchanged", "files"}:
                self.fail(f"{where}: expected exactly date, reason, approval, abi_unchanged, files")
                continue
            for key in ("date", "reason", "approval"):
                if not isinstance(move[key], str) or not move[key]:
                    self.fail(f"{where}.{key}: required nonempty string")
            if move["abi_unchanged"] is not True:
                self.fail(f"{where}.abi_unchanged: a hash move must leave every ABI hash unchanged")
            files = move["files"]
            if not isinstance(files, list) or not files:
                self.fail(f"{where}.files: required nonempty array")
                continue
            for index, entry in enumerate(files):
                at = f"{where}.files[{index}]"
                if not isinstance(entry, dict) or set(entry) != {"path", "old_sha256", "new_sha256"}:
                    self.fail(f"{at}: expected exactly path, old_sha256, new_sha256")
                    continue
                if not isinstance(entry["path"], str) or not entry["path"]:
                    self.fail(f"{at}.path: required nonempty string")
                self.hash(entry["old_sha256"], f"{at}.old_sha256")
                self.hash(entry["new_sha256"], f"{at}.new_sha256")

    def check_library_pins(self, pins: Any) -> None:
        """Schema of `library_pins`: the sha256 of the elaborated type and value of every constant
        of the dependency (constants defined in a module under one of `module_roots`, e.g.
        `PaperLib` and `TauCeti`) in the closure of the frozen declarations.  The hashes themselves
        are recomputed from Lean and compared by `scripts/check.sh` (step "library pins");
        `commit_at_pinning` is information only (a new commit with matching hashes passes)."""
        label = "manifest.library_pins"
        keys = {"library", "module_roots", "dependency_path", "commit_at_pinning", "commit_role",
                "pinned_at", "constants"}
        if not isinstance(pins, dict) or set(pins) != keys:
            self.fail(f"{label}: required object with exactly the fields {sorted(keys)}")
            return
        for key in keys - {"constants", "module_roots"}:
            if not isinstance(pins[key], str) or not pins[key]:
                self.fail(f"{label}.{key}: required nonempty string")
        library = pins["library"]
        if not isinstance(library, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", library):
            self.fail(f"{label}.library: expected a package name")
            return
        roots = pins["module_roots"]
        if (not isinstance(roots, list) or not roots or len(set(map(str, roots))) != len(roots)
                or not all(isinstance(root, str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", root)
                           for root in roots)):
            self.fail(f"{label}.module_roots: expected a nonempty array of distinct root module names")
        if not isinstance(pins["commit_at_pinning"], str) or not re.fullmatch(r"[0-9a-f]{40}", pins["commit_at_pinning"]):
            self.fail(f"{label}.commit_at_pinning: expected a 40-character git commit hash")
        if pins["commit_role"] != "INFORMATION_ONLY":
            self.fail(f"{label}.commit_role: must be INFORMATION_ONLY")
        constants = pins["constants"]
        if not isinstance(constants, list) or not constants:
            self.fail(f"{label}.constants: must be a nonempty array")
            return
        seen: set[str] = set()
        for number, item in enumerate(constants):
            where = f"{label}.constants[{number}]"
            if not isinstance(item, dict) or set(item) != {"name", "type_sha256", "value_sha256"}:
                self.fail(f"{where}: expected exactly name, type_sha256, value_sha256")
                continue
            name = item["name"]
            # Private constants are named `_private.<module>.0.<name>`: numeric components allowed.
            if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z_][\w']*(?:\.[\w']+)+", name):
                self.fail(f"{where}.name: expected a fully-qualified constant name")
            elif name in seen:
                self.fail(f"{where}.name: duplicate {name}")
            else:
                seen.add(name)
            self.hash(item["type_sha256"], f"{where}.type_sha256")
            if item["value_sha256"] is not None:
                self.hash(item["value_sha256"], f"{where}.value_sha256")

    def check_entry(self, anchor: dict[str, Any], number: int, paths: set[str],
                    exports: set[str], ids: set[str], limits: dict[str, int]) -> Path | None:
        label, kind, state = f"anchor[{number}]", anchor.get("kind"), anchor.get("state")
        if not isinstance(anchor.get("id"), str) or not anchor["id"]:
            self.fail(f"{label}.id: required nonempty string")
        elif anchor["id"] in ids:
            self.fail(f"{label}.id: duplicate anchor ID {anchor['id']}")
        else:
            ids.add(anchor["id"])
        if kind not in ("theorem", "definition"):
            self.fail(f"{label}.kind: must be theorem or definition")
        if state not in ("DRAFT_SORRY", "SEALED"):
            self.fail(f"{label}.state: must be DRAFT_SORRY or SEALED")
        common = {"id", "kind", "author_approval", "source", "contract", "path", "export",
                  "abi_sha256", "definition_closure", "state", "split_policy"}
        expected = (common | {"implementation", "prefix_sha256", "suffix_sha256", "draft_allowlist"}
                    if kind == "theorem" else common | {"full_file_sha256"})
        if set(anchor) != expected:
            self.fail(f"{label}: schema has missing or unauthorized fields")
        if kind == "definition" and state != "SEALED":
            self.fail(f"{label}: definition anchors must be SEALED whole-file anchors")
        for group, keys in (("author_approval", ("approved_by", "approved_at", "approval_version")),
                            ("source", ("revision", "range")), ("contract", ("id", "version"))):
            value = anchor.get(group)
            if (not isinstance(value, dict) or set(value) != set(keys)
                    or any(not isinstance(value.get(key), str) or not value[key] for key in keys)):
                self.fail(f"{label}.{group}: missing or unauthorized approval/provenance fields")
        path_value, export = anchor.get("path"), anchor.get("export")
        if isinstance(path_value, str) and path_value in paths:
            self.fail(f"{label}.path: duplicate {path_value}")
        elif isinstance(path_value, str):
            paths.add(path_value)
        if not isinstance(export, str) or not FQ.fullmatch(export):
            self.fail(f"{label}.export: expected fully-qualified export")
        elif export in exports:
            self.fail(f"{label}.export: duplicate {export}")
        else:
            exports.add(export)
        self.hash(anchor.get("abi_sha256"), f"{label}.abi_sha256")
        self.check_split_policy(anchor.get("split_policy"), f"{label}.split_policy")
        self.check_definition_closure(anchor, label)
        path = self.path(path_value, f"{label}.path")
        if path is None:
            return None
        raw = path.read_bytes()
        text = raw.decode("utf-8")
        if not self.allow_non_module and not has_module_header(text):
            self.fail(f"{label}: frozen file is not a module (the first token after comments must be `module`)")
        if kind == "definition":
            self.hash(anchor.get("full_file_sha256"), f"{label}.full_file_sha256")
            if self.digest(raw) != anchor.get("full_file_sha256"):
                self.fail(f"{label}: whole-file definition anchor hash drift")
            self.check_declaration(anchor, label, text, "definition")
            return path
        self.check_allowlist(anchor, label)
        bounds = self.check_theorem_region(anchor, label, text, limits)
        self.check_declaration(anchor, label, text, "theorem")
        implementation = anchor.get("implementation")
        if bounds is not None and isinstance(implementation, dict) and isinstance(implementation.get("module"), str):
            prefix = text[:bounds[0]]
            if implementation["module"] not in self.imports_text(prefix):
                self.fail(f"{label}: frozen prefix does not import declared implementation.module")
        return path

    def check_split_policy(self, policy: Any, label: str) -> None:
        keys = {"source_group", "mode"}
        if not isinstance(policy, dict) or set(policy) != keys:
            self.fail(f"{label}: require exactly source_group and mode")
            return
        if not isinstance(policy.get("source_group"), str) or not policy["source_group"]:
            self.fail(f"{label}.source_group: required nonempty string")
        if policy.get("mode") not in {"NOT_SPLIT", "INDEPENDENT_BY_AUTHOR"}:
            self.fail(f"{label}.mode: must be NOT_SPLIT or INDEPENDENT_BY_AUTHOR")

    def check_split_groups(self, anchors: list[Any]) -> None:
        groups: dict[str, list[dict[str, Any]]] = {}
        for anchor in anchors:
            if not isinstance(anchor, dict) or not isinstance(anchor.get("split_policy"), dict):
                continue
            policy = anchor["split_policy"]
            group = policy.get("source_group")
            if isinstance(group, str) and group:
                groups.setdefault(group, []).append(policy)
        for group, policies in groups.items():
            mode_values = [policy.get("mode") for policy in policies]
            if not all(isinstance(mode, str) for mode in mode_values):
                self.fail(f"split_policy source_group {group}: every mode must be a string")
                continue
            modes = set(mode_values)
            if len(modes) != 1:
                self.fail(f"split_policy source_group {group}: all entries must use the same mode")
                continue
            mode = next(iter(modes))
            if mode == "INDEPENDENT_BY_AUTHOR" and len(policies) < 2:
                self.fail(f"split_policy source_group {group}: INDEPENDENT_BY_AUTHOR requires at least two entries")
            if mode == "NOT_SPLIT" and len(policies) != 1:
                self.fail(f"split_policy source_group {group}: NOT_SPLIT requires one joint constitutional anchor")

    def check_definition_closure(self, anchor: dict[str, Any], label: str) -> None:
        closure = anchor.get("definition_closure")
        if not isinstance(closure, list):
            self.fail(f"{label}.definition_closure: expected array")
            return
        paths: set[str] = set()
        for index, entry in enumerate(closure):
            entry_label = f"{label}.definition_closure[{index}]"
            if not isinstance(entry, dict) or set(entry) != {"path", "sha256"} or not isinstance(entry.get("path"), str):
                self.fail(f"{entry_label}: expected exactly path and sha256")
                continue
            if entry["path"] in paths:
                self.fail(f"{entry_label}: duplicate path")
            paths.add(entry["path"])
            path = self.path(entry["path"], f"{entry_label}.path")
            if self.hash(entry.get("sha256"), f"{entry_label}.sha256") and path:
                if self.digest(path.read_bytes()) != entry["sha256"]:
                    self.fail(f"{entry_label}: semantic definition hash drift")

    def check_allowlist(self, anchor: dict[str, Any], label: str) -> None:
        allow = anchor.get("draft_allowlist")
        if not isinstance(allow, dict) or set(allow) != {"frozen_paths", "audit_paths"}:
            self.fail(f"{label}.draft_allowlist: require exactly frozen_paths and audit_paths")
            return
        for field, markers in (("frozen_paths", ("Statements", "Defs")), ("audit_paths", ("Audit",))):
            values = allow[field]
            if (not isinstance(values, list) or not all(isinstance(value, str) for value in values)
                    or len(values) != len(set(values))):
                self.fail(f"{label}.draft_allowlist.{field}: expected unique path array")
                continue
            for value in values:
                path = self.path(value, f"{label}.draft_allowlist.{field}")
                if path and not any(marker in path.parts for marker in markers):
                    self.fail(f"{label}.draft_allowlist.{field}: {value} is not an explicit "
                              f"{'/'.join(markers)} location")

    def check_theorem_region(self, anchor: dict[str, Any], label: str, text: str,
                             limits: dict[str, int]) -> tuple[int, int] | None:
        positions = []
        for marker in MARKERS:
            found = [match.start() for match in re.finditer(re.escape(marker), text)]
            if len(found) != 1:
                self.fail(f"{label}: marker {marker} must occur exactly once")
                return None
            positions.append(found[0])
        if positions != sorted(positions):
            self.fail(f"{label}: proof-region markers are out of order")
            return None
        body_start = text.index("\n", positions[1]) + 1
        body_end = text.rfind("\n", 0, positions[2]) + 1
        # These two regions cover every byte except the mutable proof body.
        prefix, suffix, body = text[:body_start], text[body_end:], text[body_start:body_end]
        if self.hash(anchor.get("prefix_sha256"), f"{label}.prefix_sha256") and self.digest(prefix) != anchor["prefix_sha256"]:
            self.fail(f"{label}: frozen prefix hash drift (all bytes before proof body changed)")
        if self.hash(anchor.get("suffix_sha256"), f"{label}.suffix_sha256") and self.digest(suffix) != anchor["suffix_sha256"]:
            self.fail(f"{label}: frozen suffix hash drift (all bytes after proof body changed)")
        if anchor.get("state") == "DRAFT_SORRY":
            match = re.fullmatch(r"\s*by\s+(?P<sorry>sorry)\s*", body)
            if match is None:
                self.fail(f"{label}: DRAFT_SORRY body must be exactly the single authorized `by sorry`")
            else:
                path_value = anchor.get("path")
                if isinstance(path_value, str):
                    self.allowed_sorry.setdefault((self.root / path_value).resolve(), set()).add(
                        (body_start + match.start("sorry"), body_start + match.end("sorry")))
        else:
            implementation = anchor.get("implementation")
            export = implementation.get("export") if isinstance(implementation, dict) else None
            if not seal_body_ok(prefix, body, export, enclosing_namespace(prefix)):
                self.fail(f"{label}: SEALED body must be trivial assembly of exactly implementation.export "
                          "(`by exact EXPORT`, optionally applied to the explicit binders in order; "
                          "EXPORT may be relative to the enclosing namespace)")
            lines = 0 if not body.strip() else body.strip().count("\n") + 1
            if lines > limits["max_body_lines"] or len(body.encode("utf-8")) > limits["max_body_bytes"]:
                self.fail(f"{label}: SEALED body exceeds configured short assembly limits")
        return body_start, body_end

    def check_declaration(self, anchor: dict[str, Any], label: str, text: str, kind: str) -> None:
        declarations = self.declarations(text)
        expected_export = anchor.get("export", "")
        expected_kind = "def" if kind == "definition" else None
        if len(declarations) != 1:
            self.fail(f"{label}: frozen file must contain exactly one top-level declaration total")
            return
        modifier, actual_kind, actual_name, actual_export = declarations[0]
        if modifier == "private":
            self.fail(f"{label}: frozen declaration cannot be private "
                      "(in a module, declare it in a `public section` or mark it `public`)")
        if actual_name is None:
            self.fail(f"{label}: frozen declaration must have a named export")
            return
        if actual_export != expected_export:
            self.fail(f"{label}: lexically resolved declaration name does not match fully qualified export")
        # `abbrev` is a reducible `def`; a source's data types (labels, constant packages)
        # are structures.
        if expected_kind and actual_kind not in {"def", "abbrev", "structure"}:
            self.fail(f"{label}: definition anchor must use literal `def`, `abbrev` or `structure`")
        if kind == "theorem" and actual_kind not in {"theorem", "lemma"}:
            self.fail(f"{label}: theorem anchor must declare theorem or lemma")

    def implementation_path(self, anchor: dict[str, Any], number: int) -> Path | None:
        label, value = f"anchor[{number}].implementation", anchor.get("implementation")
        if not isinstance(value, dict) or set(value) != {"module", "export"}:
            self.fail(f"{label}: require exactly module and export")
            return None
        module, export = value["module"], value["export"]
        if not isinstance(module, str) or not FQ.fullmatch(module):
            self.fail(f"{label}.module: expected fully-qualified module")
            return None
        if not isinstance(export, str) or not FQ.fullmatch(export):
            self.fail(f"{label}.export: expected fully-qualified export")
        path = self.path(module.replace(".", "/") + ".lean", f"{label}.module")
        if path is not None and anchor.get("state") == "SEALED" and isinstance(export, str):
            declarations = self.declarations(self.read_utf8(path))
            matches = [declaration for declaration in declarations
                       if declaration[0] != "private" and declaration[3] == export]
            if len(matches) != 1:
                self.fail(f"{label}.export: SEALED implementation export is not declared exactly once in implementation.module")
        return path

    def module_name(self, path: Path) -> str:
        return ".".join(path.relative_to(self.root).with_suffix("").parts)

    def imports_text(self, text: str) -> set[str]:
        return set(IMPORT.findall(self.code_mask(text)))

    def imports(self, path: Path) -> set[str]:
        return self.imports_text(self.read_utf8(path))

    def project_module_graph(self) -> tuple[dict[str, Path], dict[str, set[str]]]:
        modules = {self.module_name(path): path for path in self.project_files()}
        return modules, {module: {imp for imp in self.imports(path) if imp in modules}
                         for module, path in modules.items()}

    def check_import_graph(self, modules: dict[str, Path], parsed: list[tuple[dict[str, Any], Path, Path | None]]) -> None:
        project_modules, graph = self.project_module_graph()
        modules = {**project_modules, **modules}
        definition_paths = {str(path.relative_to(self.root)) for anchor, path, _ in parsed
                            if anchor.get("kind") == "definition"}
        for anchor, frozen, implementation in parsed:
            if anchor.get("kind") == "theorem" and implementation is not None:
                target, start = self.module_name(frozen), anchor["implementation"]["module"]
                todo, seen = [start], set()
                while todo:
                    current = todo.pop()
                    if current in seen:
                        continue
                    seen.add(current)
                    if current == target:
                        self.fail(f"{anchor['id']}: implementation module reverse-imports frozen anchor")
                        break
                    todo.extend(graph.get(current, ()))
            for entry in anchor.get("definition_closure", []):
                if isinstance(entry, dict) and entry.get("path") not in definition_paths:
                    self.fail(f"{anchor['id']}: definition_closure path is not a manifest definition anchor")

    def check_draft_quarantine(self, parsed: list[tuple[dict[str, Any], Path, Path | None]]) -> None:
        files = self.project_files()
        modules, graph = self.project_module_graph()
        for anchor, frozen, implementation in parsed:
            if anchor.get("kind") != "theorem" or anchor.get("state") != "DRAFT_SORRY":
                continue
            allow, approved = anchor.get("draft_allowlist", {}), {frozen.resolve()}
            if isinstance(allow, dict):
                for values in allow.values():
                    if isinstance(values, list):
                        approved.update((self.root / value).resolve() for value in values if isinstance(value, str))
            module, export = self.module_name(frozen), anchor.get("export", "")
            token = re.compile(r"(?<![A-Za-z0-9_.])" + re.escape(export) + r"(?![A-Za-z0-9_.])")
            # A malformed implementation was already reported by implementation_path; never let it
            # crash this pass or turn an empty export into a pattern that matches every file.
            implementation_data = anchor.get("implementation")
            if not isinstance(implementation_data, dict):
                implementation_data = {}
            provider_module = implementation_data.get("module")
            provider_export = implementation_data.get("export")
            if not isinstance(provider_module, str) or not provider_module:
                provider_module = None
            provider_token = (re.compile(r"(?<![A-Za-z0-9_.])" + re.escape(provider_export) + r"(?![A-Za-z0-9_.])")
                              if isinstance(provider_export, str) and provider_export else None)
            provider_approved = {frozen.resolve()}
            if implementation is not None:
                provider_approved.add(implementation.resolve())
            for path in files:
                resolved = path.resolve()
                code = self.code_mask(self.read_utf8(path))
                reachable: set[str] = set()
                todo = [self.module_name(path)]
                while todo:
                    current = todo.pop()
                    if current in reachable:
                        continue
                    reachable.add(current)
                    todo.extend(graph.get(current, ()))
                if resolved not in approved:
                    if module in reachable:
                        self.fail(f"{anchor['id']}: DRAFT_SORRY imported directly or transitively outside explicit frozen/audit allowlist: {path.relative_to(self.root)}")
                    if token.search(code):
                        self.fail(f"{anchor['id']}: DRAFT_SORRY used outside explicit frozen/audit allowlist: {path.relative_to(self.root)}")
                if resolved not in provider_approved:
                    if provider_module is not None and provider_module in reachable:
                        self.fail(f"{anchor['id']}: DRAFT provider imported directly or transitively outside its provider and frozen anchor: {path.relative_to(self.root)}")
                    if provider_token is not None and provider_token.search(code):
                        self.fail(f"{anchor['id']}: DRAFT provider export used outside its provider and frozen anchor: {path.relative_to(self.root)}")

    def comparator_challenges(self) -> set[Path]:
        """The Challenge file named by the `challenge_module` of each tracked `comparator.json`.

        A Comparator Challenge states its theorems with `sorry` by design; the comparator judges
        the Solution. The Challenge must differ from the `solution_module`, and no project module
        may import it, so its placeholders cannot flow into any proof.
        """
        found: set[Path] = set()
        configs = sorted(path for path in self.root.rglob("comparator.json")
                         if ".lake" not in path.parts and ".git" not in path.parts)
        if not configs:
            return found
        modules, graph = self.project_module_graph()
        for config in configs:
            label = str(config.relative_to(self.root))
            try:
                data = json.loads(config.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
                self.fail(f"{label}: cannot read: {exc}")
                continue
            module = data.get("challenge_module") if isinstance(data, dict) else None
            if not isinstance(module, str) or not module or module == data.get("solution_module"):
                self.fail(f"{label}: challenge_module must be a module name other than solution_module")
                continue
            path = self.path(module.replace(".", "/") + ".lean", f"{label}: challenge_module")
            if path is None:
                continue
            importers = sorted(name for name, imports in graph.items() if module in imports)
            if importers:
                self.fail(f"{label}: Challenge module {module} is imported by {', '.join(importers)}")
                continue
            found.add(path)
        return found

    def check_all_sorries(self) -> None:
        challenges = self.comparator_challenges()
        for path in self.tracked_files():
            code = self.code_mask(self.read_utf8(path))
            allowed = self.allowed_sorry.get(path.resolve(), set())
            for match in PLACEHOLDER.finditer(code):
                authorized = match.group() == "sorry" and (
                    (match.start(), match.end()) in allowed or path.resolve() in challenges)
                if not authorized:
                    self.fail(f"unauthorized `{match.group()}` outside manifest-listed DRAFT proof region: {path.relative_to(self.root)}")

    def check_forbidden_axioms_constants(self) -> None:
        for path in self.tracked_files():
            for _modifier, kind, name, _export in self.declarations(self.read_utf8(path)):
                if kind in {"axiom", "constant"}:
                    label = name or "<anonymous>"
                    self.fail(f"project-owned `{kind}` command is forbidden: {path.relative_to(self.root)}:{label}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(allow_abbrev=False, description=__doc__)
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--manifest", required=True, type=Path)
    parser.add_argument("--allow-non-module", action="store_true",
                        help="accept non-module frozen files; only for a legacy repository awaiting its module port")
    args = parser.parse_args(argv)
    try:
        data = json.loads(args.manifest.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        print(f"FROZEN-ANCHOR GUARD FAILED: cannot read manifest: {exc}", file=sys.stderr)
        return 2
    guard = Guard(args.root, allow_non_module=args.allow_non_module)
    guard.check(data)
    if guard.errors:
        print("FROZEN-ANCHOR GUARD FAILED:", file=sys.stderr)
        for error in guard.errors:
            print(f"- {error}", file=sys.stderr)
        return 1
    print("FROZEN-ANCHOR GUARD OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
