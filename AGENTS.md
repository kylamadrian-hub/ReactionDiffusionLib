# Instructions for AI coding agents working on ReactionDiffusionLib

You are helping a contributor add Lean 4 results to ReactionDiffusionLib. Follow these rules
exactly; CI rejects work that breaks them, and the maintainer rejects work that changes approved
statements. If a rule blocks you, stop and tell your user; do not work around it.

## Setup
- Lean `v4.36.0` (see `lean-toolchain`), Mathlib at the commit pinned in `lake-manifest.json`,
  plus PaperLib and Tau Ceti. Run `lake exe cache get` before the first build.
- Never run `lake update`; never change `lean-toolchain`, `lake-manifest.json` or `lakefile.toml`.

## How results enter the library (frozen statements)
1. **Statements first.** Every theorem and definition that the README or a docs index presents
   is a *frozen statement*: one public declaration per file, registered in `frozen-manifest.json`
   with hashes. A new statement is proposed by your user to the maintainer (exact source:
   book/paper, theorem number, page) and must be **approved by the maintainer before any proof
   work**. Draft the exact Lean declaration for approval; do not commit it as a frozen file
   yourself.
2. **Never edit a frozen file** (any file listed in `frozen-manifest.json`), never edit
   `frozen-manifest.json`, and never weaken a statement, add a hypothesis or change a
   definition to make a proof go through. If a frozen statement looks wrong, stop and report.
3. **Proofs go below the statements.** The provider of a frozen theorem `ReactionDiffusionLib.X.foo`
   is the module named in its manifest entry under `ReactionDiffusionLib/Proof/`, exporting
   `ReactionDiffusionLib.Proof.foo` with exactly the frozen type. Supporting lemmas go in an
   `Internal/` folder of the topic (e.g. `ReactionDiffusionLib/Krylov/Internal/…`). Never import
   a frozen theorem that is still unproved (`DRAFT_SORRY` in the manifest), nor another
   statement's provider directly.
4. **Sealing is done by the maintainer** (the frozen body becomes `by exact
   ReactionDiffusionLib.Proof.foo <explicit binders>` after an independent audit). Do not seal.

## Lean code rules (all new code)
- Every `.lean` file is a Lean **module**: copyright header, `module`, `public import` for what
  the interface needs and plain `import` for proof-only dependencies, a module docstring, then
  `public section`. Source-facing definitions are `@[expose]`.
- No `sorry`, `admit`, `native_decide`, `axiom` declarations, `set_option maxHeartbeats` or other
  `set_option`. Only the axioms `propext`, `Classical.choice`, `Quot.sound` may appear in
  `#print axioms` (do not leave `#print` commands in files).
- Files at most 1500 lines; lines at most 100 characters.
- Lint must be silent. Check each file you touch with
  `lake env lean -DmaxSynthPendingDepth=3 -Dlinter.flexible=true -Dlinter.mathlibStandardSet=true -DautoImplicit=false -Dlinter.style.longFile=1500 path/to/File.lean`
  (no output other than lake's own notices).
- Search before you write: Mathlib, Tau Ceti and PaperLib (under `.lake/packages/`) and this
  repository may already have the lemma. Reuse it; do not duplicate.
- Mathlib naming conventions; names describe the statement (do not name classical results after a
  textbook author). Pair `deriv` with differentiability; beware junk values (`x / 0 = 0`,
  `Real.log` of nonpositive numbers, `sSup`/`sInf` of empty or unbounded sets).
- Docstrings: the module docstring has a `## References` section; theorem docstrings quote the
  source statement and its location. Do not describe errors or gaps in cited works in
  docstrings (differences from a source are recorded in `docs/ERRATA-AND-DEVIATIONS.md` by the
  maintainer).

## Workflow skills
The maintainer's own agents work with the following skills from Scott Armstrong's
LeanAutoformalizationSkills (https://github.com/scottnarmstrong/LeanAutoformalizationSkills,
CC BY 4.0), which work with both Claude Code and Codex. Install them from there and use them.
Where they and this file differ, the rules in this file take precedence for this repository.
- `lean-project-architecture`: choosing and freezing statements, one declaration per file,
  module boundaries, reusable APIs.
- `lean-statement-audit`: checking a Lean statement or definition against its source (binders,
  quantifier order, carriers, junk values, non-vacuity) before approval and before sealing.
- `lean-orchestrator`: the frozen-statement workflow as a whole: providers below statements,
  independent reviews, seals, safe landings.
- `build-proof-dependency-graph`: the source-level dependency graph from the frozen statements to
  the proof steps.
- `lean-workflow`: repository conventions, focused builds, axiom checks.
- `lean-search-discovery`: finding existing Mathlib (and Tau Ceti, PaperLib) declarations before
  writing a lemma.
- `lean-proof-patterns`: translating the mathematical argument into maintainable Lean proofs.
- `lean-naming-style`: Mathlib naming, file organisation, docstrings.
- `lean-learnings`: recurring Lean and Mathlib lessons for analysis (carriers, elaboration cost,
  constant dependencies).
- `lean-elaboration`: diagnosing slow elaboration and heartbeat problems without
  `set_option maxHeartbeats`.

## Checks to run before handing back
- `scripts/forbidden_tokens.sh`
- `python3 scripts/check_lean_modules.py --root .`
- `lake build` (or the modules you changed and their dependents)
- the lint command above on every changed file
- `scripts/check.sh` (frozen statements, hashes, library pins; must end with ALL CHECKS PASSED)
- `python3 scripts/axiom_audit.py`

## Credit and commits
- The mathematics belongs to the cited authors and to your user. Say that the Lean code was
  produced with AI assistance under your user's supervision; never describe proofs as written by
  an AI, and never list an AI system as an author or co-author (no `Co-Authored-By` trailers for
  AI tools).
- Commit only what your user asks for; open a pull request against `main` and let CI run.
