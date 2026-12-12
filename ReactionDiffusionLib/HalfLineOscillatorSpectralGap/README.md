# HalfLineOscillatorSpectralGap

A spectral gap for the half-line operator

    𝓜_𝔞 = −∂_zz + z²/16 + 𝔞/z² − (2p+1)/4,   p = (1 + √(1+4𝔞))/2,   𝔞 ≥ 0,

on `(0, ∞)`, in quadratic-form language: form `Q_𝔞(w) = ∫₀^∞ (w'² + (z²/16 + 𝔞/z² − (2p+1)/4) w²)`
on the form domain `{w ∈ H¹₀(0,∞) : zw ∈ L²(0,∞)}` (`IsFormDomain`), ground state
`e₀(z) = z^p e^{−z²/8}`. For `𝔞 = 0` this is `𝓜 = −∂_zz + z²/16 − 3/4`, the odd part of a
rescaled harmonic oscillator, with ground state `z e^{−z²/8}`. Namespace
`ReactionDiffusionLib.SpectralGap`.

**Scope.** What is proved is a *positive* gap constant: `halfLineForm_spectralGap` states that
there is some `γ > 0` with `Q_𝔞(w) ≥ γ ‖w − ⟨w, e₀⟩e₀/‖e₀‖²‖²` (the proof uses
`γ = 1/(16(4p+1))`); the case `𝔞 = 0`, `halfLineForm_spectralGap_zero`, is stated with the
explicit constant `γ = 1/80`. This is not the sharp constant: for
`𝔞 = 0` the spectrum of `𝓜` is `{0, 1, 2, …}` (expansion of the harmonic oscillator in Hermite
functions; G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to
Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, AMS, Providence, RI, 2014,
Theorem 8.5, MR3243083), so the sharp gap is `1`. The proof here uses no spectral theory
(ground-state factorisation and a weighted Poincaré inequality). A positive constant is all
that the applications need, so `1/80` suffices for them.

Everything is proved from Mathlib, with no assumed results.

## Main results

| Result | Declaration(s) | Module |
| --- | --- | --- |
| Definitions: exponent `p`, potential, ground state and its derivative, form domain, form, projection coefficient | `inverseSquareExponent`, `blowupPotential`, `groundState`, `groundStateDeriv`, `IsFormDomain`, `halfLineForm`, `groundCoeff` | `HalfLineOscillatorFormDefs` |
| Integration by parts in integral form; the ground state is in the form domain and `Q(e₀) = 0` | `integral_deriv_mul_eq_sub_of_integralForm`, `integral_deriv_mul_sq_eq_sub_of_integralForm`, `isFormDomain_groundState_and_form_eq_zero` | `FormDomainGroundState` |
| Ground-state factorisation `Q_𝔞(w) = ∫₀^∞ (w' − φw)²`, `φ = p/z − z/4` | `halfLineForm_eq_integral_sq` | `GroundStateFactorisation` |
| Weighted Poincaré inequality `∫ v² ≤ 16(4p+1) ∫ (v' − φv)²` for `v(√(4p+1)) = 0` | `weightedPoincare_Ioi` | `WeightedPoincareSpectralGap` |
| Spectral gap with some `γ > 0` (the proof uses `γ = 1/(16(4p+1))`) | `halfLineForm_spectralGap` | `WeightedPoincareSpectralGap` |
| The case `𝔞 = 0` written out: `Q(w) ≥ (1/80) ‖w^⊥‖²` | `halfLineForm_spectralGap_zero` | `WeightedPoincareSpectralGap` |
