# LVTravelingWaves

Travelling waves of the Lotka–Volterra competition system

    U'' + cU' + U(1 − U − aV) = 0,   dV'' + cV' + rV(1 − V − bU) = 0   on ℝ,
    (U, V)(−∞) = (u⋆, v⋆),   (U, V)(+∞) = (0, 1),

with `d, r > 0`, `0 < a < 1`, `b > 0`, `b ≠ 1`, where `(u⋆, v⋆) = (1, 0)` if `b > 1` and
`(u⋆, v⋆)` is the coexistence state if `b < 1` (`IsLVTravelingWave d r a b c U V`, classical
`C²` solutions; no sign or monotonicity is assumed in the definition). Namespace
`ReactionDiffusionLib.LV` (the definitions are in the root namespace `ReactionDiffusionLib`).

The folder proves:

* **Faster waves.** From one strictly monotone wave at speed `c₀`, for every `c > c₀` and every
  competition coefficient `β` in an interval `[b, β₀]`, `β₀ > b`, there is a monotone wave at
  speed `c` with `U ≍ e^{−λξ}` at `+∞` (`λ` the smaller root of `s² − cs + (1 − a) = 0`).
* **Strict monotonicity.** A wave with `U` nonincreasing and `V` nondecreasing is strictly
  monotone (strong minimum principle).
* **Tail asymptotics** of such waves at `+∞`: `U = a₀e^{−λξ} + O(e^{−(λ+ε)ξ})`, two-sided bounds
  of `V'` and `1 − V` by an explicit weight, and comparisons of `U, U', U''`, `1 − V, V', V''`.
* **A corrector.** For such a wave, a `C²` pair `(P, Q)` solving the linearised system with
  right-hand side `(U', V')`, with sign conditions and weighted bounds; it plays the role of the
  derivative of the wave in the speed, without assuming that the wave depends differentiably on
  `c`.

These are classical facts about Lotka–Volterra waves, usually obtained from the general theory
of travelling waves of monotone systems (A. I. Volpert, V. A. Volpert, V. A. Volpert, *Traveling
Wave Solutions of Parabolic Systems*, Translations of Mathematical Monographs 140, AMS,
Providence, RI, 1994) and from Y. Kan-on, *Parameter dependence of propagation speed of
travelling waves for competition-diffusion equations*, SIAM J. Math. Anal. 26 (1995), 340–363;
Morita–Tachibana (2009); L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors:
spreading properties of monostable two-species competition-diffusion systems*, Proc. Lond.
Math. Soc. 119 (2019), 1279–1335.
The proofs here are written for this library in place of that general theory: explicit
sub/supersolutions and monotone iteration for existence, a factorisation of the linear operators
for the tails, and a contraction argument on a half-line for the corrector. Everything is proved
from Mathlib and the `Foundations` folders, with no assumed results.

**Extra hypothesis.** The faster-wave theorem, the tail asymptotics and the corrector assume that
the given wave is strictly monotone (`U' < 0 < V'`); this is not derived here for an arbitrary
wave. The waves produced by `exists_fasterWave` are monotone, hence strictly monotone by
`lvWave_deriv_strict_of_monotone`, so the hypothesis holds for them. The tail asymptotics and the
corrector also assume `κe^{−λξ} ≤ U ≤ Ce^{−λξ}` on a right half-line, which the waves of
`exists_fasterWave` satisfy. On the other hand, the tail asymptotics (`lvWave_tail_asymptotics`)
and the corrector (`exists_lvCorrector`) hold for `0 ≤ a < 1` and any competition coefficient
`β > 0` (including `β = 1`), which is more general than the standing assumptions above.

## Main results

| Result | Declaration(s) | Module |
| --- | --- | --- |
| Definitions: `(u⋆, v⋆)`, LV travelling waves, entire LV solutions | `lvUStar`, `lvVStar`, `IsLVTravelingWave`, `IsLVEntire` | `LvUStar`, `LvVStar`, `IsLVTravelingWave`, `IsLVEntire` (one definition per file), `LVWaveEntireDefs` (imports and re-exports them) |
| The wave system as a cooperative system; hypotheses (H1)–(H5) | `lvH`, `lvEMinus`, `lvDiffusion`, `lvH_equilibria` … `lvH_strictMono_near_zero` | `LVAsCoopSys` |
| A given wave: bounds, `c₀ ≥ 2√(1 − a)`, right and left tail bounds | `lvWave_bounds`, `lvWave_two_sqrt_le_speed`, `lvWave_right_riccati_decay`, `lvWave_left_riccati` | `LVWaveSpeedTailBounds` |
| Waves at every faster speed, for `β ∈ [b, β₀]` | `exists_fasterWave` (conclusion `HasMonotoneLVWave`) | `FasterWaveExistence` |
| Monotone waves are strictly monotone | `lvWave_deriv_strict_of_monotone` | `StrictMonoOfMonotoneWave` |
| Tail asymptotics of the faster wave | `lvWave_tail_asymptotics` | `WaveTailAsymptotics` |
| The corrector `(P, Q)` with right-hand side `(U', V')` | `exists_lvCorrector` | `CorrectorWithoutSpeedDeriv` |

## Modules

| Module | Content |
| --- | --- |
| `LvUStar`, `LvVStar`, `IsLVTravelingWave`, `IsLVEntire`, `LVWaveEntireDefs` | definitions |
| `LVAsCoopSys` | the wave system in the cooperative variables `(U, 1 − V)` |
| `LVWaveRiccatiDecay`, `LVWaveSpeedTailBounds` | Riccati bounds and decay of a given wave |
| `FasterWaveSubsolution`, `FasterWaveSuperRightBlock`, `FasterWaveSuperBGtOne`, `FasterWaveSuperBGtOneConsts`, `FasterWaveSuperBLtOne`, `FasterWaveSuperBLtOneConsts` | sub- and supersolutions for the faster wave |
| `FasterWaveAssemblyLemmas`, `FasterWaveFromSuper`, `FasterWaveExistence` | monotone iteration and the faster wave |
| `TailRateBootstrapW`, `TailAsympU`, `TailFactorizationW`, `TailBoundsV`, `WaveTailAsymptotics` | tail asymptotics |
| `HalfLineConvOperators`, `CorrectorSolutionOperators`, `LinearSysExtensionToLine` | operators and extension for linear systems |
| `CorrectorWeightedBounds`, `CorrectorPointwiseEstimates`, `CorrectorRightHandSides`, `CorrectorContraction`, `CorrectorHalfLine` | the corrector on a half-line (fixed point) |
| `WaveC3TranslationMode`, `CorrectorCoeffAlongWave`, `CorrectorAlongWave`, `CorrectorWithoutSpeedDeriv` | the corrector along a wave, on `ℝ` |
| `StrictMonoOfMonotoneWave` | strong minimum principle, strict monotonicity |
