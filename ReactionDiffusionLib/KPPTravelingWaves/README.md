# KPPTravelingWaves

Travelling waves of the KPP equation `u_t = u_xx + u(ν − u)`, `ν > 0`: classical (`C²`)
solutions `Φ` of

    cΦ' + Φ'' + Φ(ν − Φ) = 0 on ℝ,   Φ(−∞) = ν,   Φ(+∞) = 0

(`IsKPPTravelingWave ν c Φ`; no sign or monotonicity is assumed). Namespace
`ReactionDiffusionLib.KPP` (the definitions are in the root namespace `ReactionDiffusionLib`).

For every speed `c ≥ 2√ν` a wave exists, it is unique up to translation, strictly decreasing with
values in `(0, ν)`, and it has the classical tails: `≍ e^{−λξ}` for `c > 2√ν` (`λ` the smaller
root of `m² − cm + ν = 0`) and `≍ (1 + ξ)e^{−√ν ξ}` for `c = 2√ν`. These are classical results
(A. N. Kolmogorov, I. G. Petrovsky, N. S. Piskunov, *Étude de l'équation de la diffusion avec
croissance de la quantité de matière et son application à un problème biologique*, Bull. Univ.
Moscou, Sér. Internat., Sect. A 1 (1937), 1–25; R. A. Fisher, *The wave of advance of
advantageous genes*, Ann. Eugenics 7 (1937), 355–369; see also Aronson–Weinberger 1978); the proofs
are written for this library: existence by monotone iteration between explicit kink
sub/supersolutions, shape by phase-plane arguments, uniqueness by a phase-plane comparison of two
waves (no tail asymptotics needed). Everything is proved from Mathlib and the `Foundations`
folders, with no assumed results.

## Main results

| Result | Declaration(s) | Module |
| --- | --- | --- |
| Definitions: the speed `c_λ = λ + (1 − a)/λ`, KPP travelling waves | `cLam`, `IsKPPTravelingWave` | `TravelingWaveDefs` |
| A strictly decreasing wave between ordered kink sub/supersolutions | `kpp_wave_of_bounds` | `WaveFromKinkSuperSub` |
| Any wave with `c ≥ 2√ν` lies in `(0, ν)`, is strictly decreasing, `Φ' → 0` at `−∞` | `wave_shape` | `WaveShapeMonotonePositive` |
| Existence at the critical speed `c = 2√ν`, tails `≍ (1 + ξ)e^{−√ν ξ}` | `kpp_wave_critical` | `CriticalSpeedWave` |
| Existence at supercritical speeds `c > 2√ν`, tails `≍ e^{−λξ}` | `kpp_wave_supercritical` | `SupercriticalSpeedWave` |
| Uniqueness up to translation; the normalised wave `Φ(0) = ν/2`; tails of every wave | `kpp_wave_unique`, `kpp_wave_existsUnique_half`, `wave_tail_supercritical`, `wave_tail_critical` | `WaveUniqueUpToTranslation` |
