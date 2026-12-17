# Contributing to ReactionDiffusionLib

Thank you for your interest. This library follows a *frozen-statement* workflow: every theorem
and definition presented to readers is fixed, exactly as Lean code, before its proof is written,
and is never changed afterwards. That is what makes the statements trustworthy.

## Proposing a result
1. Open an issue (or write to the maintainer) with the exact source: book or paper, theorem
   number, page, and the statement as printed.
2. Draft the exact Lean declaration, following the conventions of the existing files in the
   same topic. The maintainer checks it against the source and approves it, or asks for changes.
3. The maintainer adds the approved statement as a frozen file, registered in
   `frozen-manifest.json`.

## Proving it
- Write the proof in the provider module named for the statement under
  `ReactionDiffusionLib/Proof/`, with supporting lemmas in the topic's `Internal/` folder.
  Do not edit frozen files or the manifest.
- Open a pull request against `main`. CI checks forbidden tokens (`sorry`, `axiom`, …), that
  every file is a Lean module, the frozen-statement guard and hashes, the full build and the
  axiom audit. Please also run the lint command in `AGENTS.md` on the files you changed.
- After an independent review the maintainer seals the statement (its body becomes a one-line
  call to your proof).

If you use an AI coding assistant, point it to `AGENTS.md` (Claude Code reads `CLAUDE.md`, which
points there). The maintainer's agents use Scott Armstrong's LeanAutoformalizationSkills
(https://github.com/scottnarmstrong/LeanAutoformalizationSkills, CC BY 4.0: statement audit,
project architecture, proof patterns, Mathlib search and naming, …); `AGENTS.md` lists the ones
used here and the repository-specific rules that take precedence over them. AI assistance must
be disclosed in the pull request; AI systems are not listed as authors.

## Development model and licence
The public repository is generated from the maintainer's development repository. Accepted pull
requests are ported there and appear here with the next synchronisation; your authorship is kept
in the commit history and in file headers. Contributions are licensed under Apache-2.0 (see
`LICENSE`).
