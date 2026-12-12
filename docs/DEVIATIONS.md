# Deviations from the sources

This record lists where the Lean statements of this library differ from the results they are
taken from. Each entry is a deliberate difference of scope, convention or formulation. Sources are cited by the versions given in the table (journal version or
arXiv identifier, book edition); locations are theorem, lemma and proposition numbers of those
versions. Each entry is one deviation; repeated occurrences of the same choice are grouped. All
results of the library are proved in Lean from Mathlib, and every declaration depends only on
the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Source | Deviations |
| --- | --- |
| Bouin–Lam–Wu, arXiv:2610.26702 | 1 |
| Lam–Wu, arXiv:2509.11521 | 2 |
| Berestycki–Fang, J. Differential Equations 264 (2018) | 1 |
| Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed. (2014) | 1 |
| Lotka–Volterra travelling waves (Volpert–Volpert–Volpert 1994; Kan-on 1995; Morita–Tachibana 2009; Girardin–Lam 2019) | 1 |
| Liouville theorem for entire Lotka–Volterra solutions (Girardin–Lam 2019; Liu–Liu–Lam 2020) | 1 |
| KPP travelling waves (Kolmogorov–Petrovsky–Piskunov 1937; Fisher 1937; Aronson–Weinberger 1978) | 1 |
| **Total** | **8** |

## Bouin–Lam–Wu, arXiv:2610.26702

É. Bouin, K.-Y. Lam, C.-H. Wu, *Logarithmic corrections and interacting fronts in shifting
environments and competition systems*, arXiv:2610.26702.

1. **Lemma B.1.** *Convention.* The solution `ψ` of `ψ_t − ψ_xx = (1 − a)ψ` with bounded data
   `ψ₀` is taken in its explicit form `ψ(t, x) = e^{(1−a)t} ∫ G(t, x − z) ψ₀(z) dz`, with `G` the
   heat kernel (hypothesis `hψ`). The conclusions (uniform right-tail asymptotics on
   `x ≥ (2λ + δ)t` and two-sided bounds) are as in the lemma. The core statement
   `heatConv_rightTail_asymptotics` lists only the hypotheses its proof uses;
   `linearHeat_rightTail_asymptotics` carries the full list of the lemma. See
   [`LinearRightTailRepresentation.lean`](../ReactionDiffusionLib/HeatExpTailAheadOfFront/LinearRightTailRepresentation.lean)
   and
   [`HeatRightTailAsymp.lean`](../ReactionDiffusionLib/HeatExpTailAheadOfFront/HeatRightTailAsymp.lean).

## Lam–Wu, arXiv:2509.11521

K.-Y. Lam, C.-H. Wu, *On the logarithmic correction of transition fronts in shifting
environments*, Indiana Univ. Math. J. (to appear), arXiv:2509.11521.

1. **Proposition 3.1.** *Special case, used through Bouin–Lam–Wu, Lemma B.2(i).*
   Proposition 3.1 (arXiv v2, pp. 14–15) concerns `w_t − w_xx = f(w)` for a general `f`
   satisfying (F), any `R > 0` and `λ ∈ (0, √R]`, with `ψ` the solution of the linear equation
   with the same datum. It states the ratio bound (3.1)
   `1 − Ce^{−δ₁t} ≤ w(t, z + m(t))/ψ(t, z + m(t)) ≤ 1` for `z ≥ 2δt`, `t ≥ T`, the limit (3.2)
   along curves `x = X(t)` with `(c_λ + k)t ≤ X(t) ≤ (c_λ + 1/k)t`, and the two-sided bound
   (3.3); the remainder `E = ψ − w` and its Duhamel formula (3.5) appear in its proof. The
   library treats only the case `f(w) = w(1 − a − w)`, `R = 1 − a ∈ (0, 1)`, and does not
   formalize (3.1)–(3.3) as such. Its theorem `logistic_rightTail_asymptotics` states: for
   `0 < a < 1`, `λ ∈ (0, √(1 − a)]`, bounded measurable data `ψ₀ ≥ 0` with a positive lower
   bound near `−∞` and `ψ₀(x) = x^q e^{−λx}` for `x ≥ x₀ ≥ 1`, and each `δ > 0`,
   `sup_{x ≥ (c_λ + δ)t} |(x − 2λt)^{−q} e^{λ(x − c_λ t)} w(t, x) − 1| → 0` as `t → ∞`. This is
   Lemma B.2(i) of Bouin–Lam–Wu (arXiv:2610.26702), whose proof combines Proposition 3.1 with
   Lemma B.1. The identity `w = ψ − I`, `I ≥ 0` (the formula (3.5) in this case, with `I = E`),
   is stated separately (`logistic_eq_linearHeat_sub_remainder`). The solution `w` is taken in
   the class `IsShiftSolution` (measurable, nonnegative, bounded, satisfying the Duhamel formula)
   with the constant environment `1 − a`. See
   [`LamWuLogisticTail.lean`](../ReactionDiffusionLib/HeatExpTailAheadOfFront/LamWuLogisticTail.lean).
2. **Lemma 3.3.** *Analogue with different hypotheses.* Lemma 3.3 bounds the remainder by
   `0 ≤ E(t, z + m(t)) ≤ Ce^{−(1+σ)λz}` for `z ≥ 2δt`, `t ≥ T`; it is not formalized. The proof
   of `logistic_rightTail_asymptotics` uses in its place the estimate `logisticRemainder_le`,
   which assumes a given exponential bound `u(τ, z) ≤ C₀e^{(R + μ²)τ − μz}` (and `0 ≤ u ≤ N`)
   and concludes `I(t, x) ≤ K t e^{ρt − (1+σ)μx}`. No effect on the stated theorems. See
   [`LamWuLogisticTail.lean`](../ReactionDiffusionLib/HeatExpTailAheadOfFront/LamWuLogisticTail.lean).

## Berestycki–Fang (2018)

H. Berestycki, J. Fang, *Forced waves of the Fisher–KPP equation in a shifting environment*,
J. Differential Equations 264 (2018), 2157–2183.

1. **Theorems 1.1 and 1.4 (with Lemma 5.2(i)).** *Specialized statement.* The ordered continuum of
   forced profiles (`forcedProfile_orderedContinuum`) is proved for the case used: speed `c = 2`,
   reaction term `u(g(x) − u)`, and an environment `g` with `0 < a < 1`, `g` nondecreasing,
   `g(−∞) = 1 − a`, `g(+∞) = 1` and `g ∈ C¹` (the proof uses only the continuity of `g`).
   Forced profiles are positive bounded solutions of `U'' + 2U' + U(g − U) = 0`, stated in
   integral form for `U'`. Other speeds and reaction terms are not formalized. See
   [`BerestyckiFangProfiles.lean`](../ReactionDiffusionLib/BerestyckiFangForcedWaves/BerestyckiFangProfiles.lean).

## Teschl (2014)

G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger
Operators*, 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society,
Providence, RI, 2014 (MR3243083).

1. **Theorem 8.5 (spectrum of the harmonic oscillator).** *Weaker constant.* For the half-line
   operator `𝓜_𝔞 = −∂_zz + z²/16 + 𝔞/z² − (2p+1)/4`, the library proves the spectral gap
   inequality with some constant `γ > 0` (`halfLineForm_spectralGap`; the proof uses
   `γ = 1/(16(4p+1))`); the case `𝔞 = 0` (`halfLineForm_spectralGap_zero`) is stated with the
   explicit constant `γ = 1/80`. For `𝔞 = 0` the sharp constant,
   from the spectrum `{0, 1, 2, …}` of the harmonic oscillator, is `1`; it is not formalized.
   The proof uses ground-state factorisation and a weighted Poincaré inequality instead of
   spectral theory. See
   [`WeightedPoincareSpectralGap.lean`](../ReactionDiffusionLib/HalfLineOscillatorSpectralGap/WeightedPoincareSpectralGap.lean).

## Lotka–Volterra travelling waves

A. I. Volpert, V. A. Volpert, V. A. Volpert, *Traveling Wave Solutions of Parabolic Systems*,
Translations of Mathematical Monographs 140, AMS, Providence, RI, 1994; Y. Kan-on, *Parameter
dependence of propagation speed of travelling waves for competition-diffusion equations*, SIAM
J. Math. Anal. 26 (1995), 340–363; Y. Morita, K. Tachibana (2009); L. Girardin, K.-Y. Lam,
*Invasion of open space by two competitors: spreading properties of monostable two-species
competition-diffusion systems*, Proc. Lond. Math. Soc. 119 (2019), 1279–1335.

1. **Faster waves, tail asymptotics, corrector.** *Additional hypotheses.* The faster-wave
   theorem (`exists_fasterWave`), the tail asymptotics (`lvWave_tail_asymptotics`) and the
   corrector (`exists_lvCorrector`) are stated for a given wave that is strictly monotone
   (`U' < 0 < V'`); the tail asymptotics and the corrector also assume
   `κe^{−λξ} ≤ U ≤ Ce^{−λξ}` on a right half-line. Strict monotonicity is not derived for an
   arbitrary wave; a monotone wave is strictly monotone (`lvWave_deriv_strict_of_monotone`), and
   the waves produced by `exists_fasterWave` satisfy both hypotheses. The faster waves are
   obtained for competition coefficients `β` in an interval `[b, β₀]`, `β₀ > b`. Waves are
   classical `C²` solutions. See the
   [folder README](../ReactionDiffusionLib/LVTravelingWaves/README.md).

## Liouville theorem for entire Lotka–Volterra solutions

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors: spreading properties of
monostable two-species competition-diffusion systems*, Proc. Lond. Math. Soc. 119 (2019),
1279–1335; Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple
fronts I: A geometric optics approach*, Discrete Contin. Dyn. Syst. 40 (2020), 3683–3714.

1. **Entire solutions with positive infima.** *Scope and convention.* The statement
   `eq_lvUStar_lvVStar_of_entire` concerns bounded nonnegative entire classical (`C^{2,1}`)
   solutions with `inf u > 0` (and `inf v > 0` when `b < 1`), for `0 < a < 1`, `b > 0`,
   `b ≠ 1`; it covers `b < 1` as well as `b > 1`. See
   [`LVEntirePositiveInfConstant.lean`](../ReactionDiffusionLib/LiouvilleKPPAndLV/LVEntirePositiveInfConstant.lean).

## KPP travelling waves

A. N. Kolmogorov, I. G. Petrovsky, N. S. Piskunov, *Étude de l'équation de la diffusion avec
croissance de la quantité de matière et son application à un problème biologique*, Bull. Univ.
Moscou, Sér. Internat., Sect. A 1 (1937), 1–25; R. A. Fisher, *The wave of advance of
advantageous genes*, Ann. Eugenics 7 (1937), 355–369; D. G. Aronson, H. F. Weinberger (1978).

1. **Definition of a travelling wave.** *Convention.* A KPP travelling wave
   (`IsKPPTravelingWave ν c Φ`) is a classical `C²` solution of `cΦ' + Φ'' + Φ(ν − Φ) = 0` on `ℝ`
   with `Φ(−∞) = ν`, `Φ(+∞) = 0`; no sign or monotonicity is assumed, and positivity, strict
   monotonicity and uniqueness up to translation are proved (`wave_shape`, `kpp_wave_unique`).
   Spreading results are not formalized. See the
   [folder README](../ReactionDiffusionLib/KPPTravelingWaves/README.md).

## Proof routes

The proofs are written for this library and do not follow the cited sources line by line:
monotone iteration between explicit sub- and supersolutions (KPP and Lotka–Volterra waves,
forced waves), phase-plane arguments (shape and uniqueness of KPP waves), Green's kernels and
a Dirichlet problem on a half-line (forced waves), a factorisation of the linear operators
(Lotka–Volterra tails), a contraction on a half-line (corrector), comparison with spatially
homogeneous solutions and a sup/inf iteration (Liouville theorem), completing the square and
exact Gaussian moments (Lemma B.1), and ground-state factorisation with a weighted Poincaré
inequality (spectral gap). The general theory of travelling waves of monotone systems is not
formalized; the specific facts needed are proved directly.

## Outside scope

Spreading results for the KPP equation, the sharp spectral gap constant, forced waves at speeds
other than `2`, and strict monotonicity of arbitrary Lotka–Volterra waves.

## References only

The textbooks cited in the `Foundations` folder READMEs (Friedman; Lam–Lou;
Ladyzhenskaya–Solonnikov–Ural'tseva; Protter–Weinberger; Smith) are references for classical
material; the library proves its own versions and records no deviations from them.
