/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A half-line harmonic oscillator with inverse-square potential: definitions

For `𝔞 ≥ 0` let `p = (1 + √(1+4𝔞))/2` and consider on `(0, ∞)` the operator

  `𝓜_𝔞 = −∂_zz + z²/16 + 𝔞/z² − (2p+1)/4`

with quadratic form `Q_𝔞(w) = ∫₀^∞ (|w_z|² + (z²/16 + 𝔞/z² − (2p+1)/4) w²) dz` on the form
domain `{w ∈ H¹₀(0,∞) : zw ∈ L²(0,∞)}`. For `𝔞 = 0` (`p = 1`) this is
`𝓜 = −∂_zz + z²/16 − 3/4`, the odd part of a rescaled harmonic oscillator, with ground state
`e₀(z) = z e^{−z²/8}`.

* `IsFormDomain w w'`: `w(z) = ∫₀^z w'` for `z ≥ 0` (so `w(0) = 0`), and `w'`, `w`, `zw`, `w/z`
  are in `L²(0,∞)` (the last by Hardy's inequality; included so that `halfLineForm` is a sum of
  finite integrals).
* `groundState 𝔞 z = z^p e^{−z²/8}` (not normalised); `groundCoeff 𝔞 w = ⟨w, e₀⟩/‖e₀‖²`, so
  `w^⊥ = w − groundCoeff 𝔞 w · e₀`.
-/

@[expose] public section

namespace ReactionDiffusionLib.SpectralGap

open Set Filter Topology MeasureTheory

/-- The exponent `p = (1 + √(1 + 4𝔞))/2` (`p = 1` for `𝔞 = 0`). -/
noncomputable def inverseSquareExponent (a : ℝ) : ℝ := (1 + Real.sqrt (1 + 4 * a)) / 2

/-- The potential `z²/16 + 𝔞/z² − (2p+1)/4` (`z²/16 − 3/4` for `𝔞 = 0`). -/
noncomputable def blowupPotential (𝔞 z : ℝ) : ℝ :=
  z ^ 2 / 16 + 𝔞 / z ^ 2 - (2 * inverseSquareExponent 𝔞 + 1) / 4

/-- The ground state `z^p e^{−z²/8}` (`z e^{−z²/8}` for `𝔞 = 0`). -/
noncomputable def groundState (𝔞 z : ℝ) : ℝ :=
  z ^ inverseSquareExponent 𝔞 * Real.exp (-(z ^ 2) / 8)

/-- The derivative of `groundState 𝔞` on `[0, ∞)`: `(p z^{p−1} − z^{p+1}/4) e^{−z²/8}`. -/
noncomputable def groundStateDeriv (𝔞 z : ℝ) : ℝ :=
  (inverseSquareExponent 𝔞 * z ^ (inverseSquareExponent 𝔞 - 1) -
      z ^ (inverseSquareExponent 𝔞 + 1) / 4) * Real.exp (-(z ^ 2) / 8)

/-- The form domain `{w ∈ H¹₀(0,∞) : zw ∈ L²(0,∞)}`, with weak derivative `w'` (and the
Hardy consequence `w/z ∈ L²`). -/
structure IsFormDomain (w w' : ℝ → ℝ) : Prop where
  /-- `w'` is integrable on every `[0, z]`. -/
  intervalIntegrable : ∀ z, 0 ≤ z → IntervalIntegrable w' volume 0 z
  /-- `w(z) = ∫₀^z w'` for `z ≥ 0`. -/
  eq_integral : ∀ z, 0 ≤ z → w z = ∫ s in (0 : ℝ)..z, w' s
  /-- `w' ∈ L²(0, ∞)`. -/
  sq_deriv : IntegrableOn (fun z => w' z ^ 2) (Ioi 0)
  /-- `w ∈ L²(0, ∞)`. -/
  sq : IntegrableOn (fun z => w z ^ 2) (Ioi 0)
  /-- `z w ∈ L²(0, ∞)`. -/
  sq_mul : IntegrableOn (fun z => z ^ 2 * w z ^ 2) (Ioi 0)
  /-- `w/z ∈ L²(0, ∞)`. -/
  sq_div : IntegrableOn (fun z => w z ^ 2 / z ^ 2) (Ioi 0)

/-- The quadratic form `Q_𝔞(w) = ∫₀^∞ (w'² + V_𝔞 w²)`. -/
noncomputable def halfLineForm (𝔞 : ℝ) (w w' : ℝ → ℝ) : ℝ :=
  ∫ z in Ioi 0, (w' z ^ 2 + blowupPotential 𝔞 z * w z ^ 2)

/-- The coefficient `⟨w, e₀⟩/‖e₀‖²` of the orthogonal projection on the ground state. -/
noncomputable def groundCoeff (𝔞 : ℝ) (w : ℝ → ℝ) : ℝ :=
  (∫ z in Ioi 0, w z * groundState 𝔞 z) / ∫ z in Ioi 0, groundState 𝔞 z ^ 2

end ReactionDiffusionLib.SpectralGap
