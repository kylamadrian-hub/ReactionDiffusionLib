# ReactionDiffusionLib

[![CI](https://github.com/kylamadrian-hub/ReactionDiffusionLib/actions/workflows/ci.yml/badge.svg)](https://github.com/kylamadrian-hub/ReactionDiffusionLib/actions/workflows/ci.yml)

A Lean 4 library of proved results on reaction–diffusion equations: classical foundations
(comparison principles, heat-kernel and Duhamel calculus, the Cauchy problem, maximum
principles, regularity and compactness, ODE tools) and published results on travelling waves,
forced waves, front tails and Liouville theorems, each in a folder named after its subject.
Everything here is proved in Lean from Mathlib; nothing is assumed.

**Status:** 162 Lean files, 37,657 lines; no `sorry`, and every declaration depends only on
the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

## Layout

All folders are under `ReactionDiffusionLib/`. Each folder has its own README giving the exact
source (paper, theorem) and saying whether the full result or only the case used is proved.

| Folder | Content | Source |
| --- | --- | --- |
| `Foundations/` (`ComPrinSuperSub/`, `HeatKernelDuhamel/`, `CauchyProblemRegularity/`, `StrongMaxPrinCoopSys/`, `LinearODETools/`, `SharedDefs/`) | comparison principles and generalized super/subsolutions; heat kernel and Duhamel formula; Cauchy theory; maximum principles for cooperative systems; regularity and compactness; ODE tools; shared definitions | textbook material |
| `HeatExpTailAheadOfFront/` | exponential tails ahead of the front, for the linear equation `ψ_t − ψ_xx = (1 − a)ψ` and for the logistic equation `w_t − w_xx = w(1 − a − w)` | Bouin–Lam–Wu, Lemmas B.1 and B.2(i) (arXiv:2610.26702); the proof of B.2(i) uses Lam–Wu, Prop. 3.1 (arXiv:2509.11521) |
| `BerestyckiFangForcedWaves/` | forced waves of speed `2` in a shifting environment: the ordered continuum of forced profiles | Berestycki–Fang (2018), Theorems 1.1 and 1.4, case `c = 2` |
| `HalfLineOscillatorSpectralGap/` | a spectral gap for the half-line harmonic oscillator with inverse-square potential (constant `1/80` for `𝔞 = 0`; not sharp) | own proof; sharp constant: Teschl (2014), Thm 8.5 |
| `KPPTravelingWaves/` | KPP travelling waves: existence at critical and supercritical speed, shape, uniqueness up to translation | Kolmogorov–Petrovsky–Piskunov (1937); Fisher (1937); Aronson–Weinberger (1978) |
| `LVTravelingWaves/` | travelling waves of the Lotka–Volterra competition system: waves at faster speeds, strict monotonicity, tail asymptotics, a corrector | Volpert–Volpert–Volpert (1994); Kan-on (1995); Morita–Tachibana (2009); Girardin–Lam (2019) |
| `LiouvilleKPPAndLV/` | logistic bounds for entire scalar sub/supersolutions; entire Lotka–Volterra solutions with positive infima are constant | Girardin–Lam (2019); Liu–Liu–Lam (2020) |

There is no umbrella module; `lake build` builds every module of the library.

## Deviations from the sources

[`docs/DEVIATIONS.md`](docs/DEVIATIONS.md) records where the Lean
statements differ from the cited sources: 8 deviations (one per source, two for
Lam–Wu). The main ones:

* **Spectral gap.** `halfLineForm_spectralGap` gives the half-line oscillator some positive
  gap constant `γ` (the proof uses `γ = 1/(16(4p+1))`); the case `𝔞 = 0`
  (`halfLineForm_spectralGap_zero`) is stated with the explicit constant `1/80`. The sharp
  constant `1` is not formalized.
* **Forced waves.** Berestycki–Fang, Theorems 1.1 and 1.4, are proved for speed `2`, reaction
  term `u(g(x) − u)` and a `C¹` environment.
* **Lotka–Volterra waves.** The faster-wave theorem, the tail asymptotics and the corrector are
  stated for strictly monotone waves; the last two also assume exponential bounds on `U`.
* **Logistic tail.** The library states Bouin–Lam–Wu, Lemma B.2(i)
  (`logistic_rightTail_asymptotics`), whose proof combines Lam–Wu, Proposition 3.1 (here for
  `f(w) = w(1 − a − w)`), with Lemma B.1; the statements (3.1)–(3.3) of Proposition 3.1 are not
  formalized as such, and Lam–Wu, Lemma 3.3, is replaced by an analogue with different
  hypotheses.

All solutions are classical (or, for the Cauchy problem, mild and strong solutions in explicit
classes); see the record for the conventions.

## Building

Lean `v4.36.0` (`lean-toolchain`) and Mathlib `v4.36.0` (pinned in `lake-manifest.json`; the only
dependency). With [elan](https://github.com/leanprover/elan) installed:

```sh
git clone https://github.com/kylamadrian-hub/ReactionDiffusionLib.git
cd ReactionDiffusionLib
lake exe cache get   # download the compiled Mathlib
lake build
```

## Checking

* **Build.** `lake build` checks every proof.
* **Axiom audit.** After `lake build`, run `python3 scripts/axiom_audit.py`. It generates a
  Lean file under `.lake/axiom_audit/` that imports every module, checks that every declaration
  of the library depends only on `propext`, `Classical.choice` and `Quot.sound` (a `sorry`
  would show up as the axiom `sorryAx`), checks that every declaration named in the folder
  READMEs exists, and prints its axioms. It exits with status 0 if the audit passes.
* **Forbidden tokens.** `scripts/forbidden_tokens.sh` greps the sources for `sorry`, `admit`,
  `native_decide` and `axiom` declarations.
* **Kernel replay.** Lean's `leanchecker` re-checks the declarations of a compiled module in the
  kernel, on top of the module's imports. Replay the modules one at a time, for example

  ```sh
  lake env leanchecker ReactionDiffusionLib.KPPTravelingWaves.WaveUniqueUpToTranslation
  ```

  or all of them in turn:

  ```sh
  find ReactionDiffusionLib -name '*.lean' | sed 's/\.lean$//; s|/|.|g' | sort |
    while read -r m; do echo "$m"; lake env leanchecker "$m" || exit 1; done
  ```

  Do not pass a folder or package name (such as `ReactionDiffusionLib`): `leanchecker` then
  replays every module with that prefix in parallel, which needs far more memory.

Continuous integration (`.github/workflows/ci.yml`) runs the build, the axiom audit and the
forbidden-token check on every push and pull request to `main`.

## How this was made

The mathematics comes from the sources cited in each file and in this README. Claude (Anthropic)
wrote the Lean formalization under the supervision of Adrian Lam, who chose and approved every
formal statement. Lean checks every proof. Where a formal proof follows a different route from
its source, this is recorded in docs/DEVIATIONS.md.

## Citation

To cite the library:

```bibtex
@software{ReactionDiffusionLib,
  author = {Lam, King-Yeung},
  title  = {{ReactionDiffusionLib}: a {Lean} 4 library on reaction--diffusion equations},
  url    = {https://github.com/kylamadrian-hub/ReactionDiffusionLib},
  year   = {2026}
}
```

The results of `HeatExpTailAheadOfFront` formalize Lemmas B.1 and B.2(i) of the first paper
below; the proof of Lemma B.2(i) uses Proposition 3.1 of the second:

* É. Bouin, K.-Y. Lam, C.-H. Wu, *Logarithmic corrections and interacting fronts in shifting
  environments and competition systems*, arXiv:2610.26702 (Lemmas B.1 and B.2(i));
* K.-Y. Lam, C.-H. Wu, *On the logarithmic correction of transition fronts in shifting
  environments*, Indiana Univ. Math. J. (to appear), arXiv:2509.11521 (Proposition 3.1).

The folder READMEs give the references for the other folders.

## License

Apache 2.0; see `LICENSE`.
