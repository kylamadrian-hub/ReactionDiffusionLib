/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.Gronwall

/-!
# A Gronwall bound for the second-order linear ODE of the drift problem

For `Z₁' = Z₂`, `Z₂' = −(a Z₂ + b(t) Z₁)/d + r(t)` in `(0, L)` with `|a| + |b| ≤ A` and
`|r| ≤ ε`, and `Z₁, Z₂` continuous on `[0, L]`:
`|Z₁|, |Z₂| ≤ max(|Z₁(0)|, |Z₂(0)|) e^{KL} + (ε/K)(e^{KL} − 1)`, `K = 1 + A/d`.
Applied to an eigenfunction (with `r = 0`) it bounds `ψ, ψ'` by `ψ(0)`; applied to the difference
of two eigenfunctions normalized at `0` it bounds the difference by the change of the parameters.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.linear_ode_bound`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.ParamDependence

open Filter Set Topology

/-- **Gronwall bound for `Z₁' = Z₂`, `Z₂' = −(aZ₂ + bZ₁)/d + r`** on `[0, L]`, derivatives in
`(0, L)`. -/
theorem linear_ode_bound {L d A ε a : ℝ} (hd : 0 < d) (hA : 0 ≤ A) (hε : 0 ≤ ε)
    {b r Z₁ Z₂ : ℝ → ℝ} (hZ₁ : ContinuousOn Z₁ (Icc 0 L)) (hZ₂ : ContinuousOn Z₂ (Icc 0 L))
    (hder : ∀ t ∈ Ioo 0 L, HasDerivAt Z₁ (Z₂ t) t ∧
      HasDerivAt Z₂ (-(a * Z₂ t + b t * Z₁ t) / d + r t) t)
    (hab : ∀ t ∈ Ioo 0 L, |a| + |b t| ≤ A) (hr : ∀ t ∈ Ioo 0 L, |r t| ≤ ε) :
    ∀ t ∈ Icc 0 L,
      |Z₁ t| ≤ max |Z₁ 0| |Z₂ 0| * Real.exp ((1 + A / d) * L) +
          ε / (1 + A / d) * (Real.exp ((1 + A / d) * L) - 1) ∧
      |Z₂ t| ≤ max |Z₁ 0| |Z₂ 0| * Real.exp ((1 + A / d) * L) +
          ε / (1 + A / d) * (Real.exp ((1 + A / d) * L) - 1) := by
  set K := 1 + A / d with hKdef
  have hAd : 0 ≤ A / d := div_nonneg hA hd.le
  have hK : 0 < K := by positivity
  set Y : ℝ → ℝ × ℝ := fun t => (Z₁ t, Z₂ t)
  set Y' : ℝ → ℝ × ℝ := fun t => (Z₂ t, -(a * Z₂ t + b t * Z₁ t) / d + r t)
  have hnorm : ∀ t, ‖Y t‖ = max |Z₁ t| |Z₂ t| := fun t => by
    simp [Y, Prod.norm_def, Real.norm_eq_abs]
  have hYc : ContinuousOn Y (Icc 0 L) := hZ₁.prodMk hZ₂
  have hYd : ∀ t ∈ Ioo 0 L, HasDerivAt Y (Y' t) t := fun t ht =>
    (hder t ht).1.prodMk (hder t ht).2
  have hb : ∀ t ∈ Ioo 0 L, ‖Y' t‖ ≤ K * ‖Y t‖ + ε := by
    intro t ht
    rw [hnorm]
    have h1 : |Z₁ t| ≤ max |Z₁ t| |Z₂ t| := le_max_left _ _
    have h2 : |Z₂ t| ≤ max |Z₁ t| |Z₂ t| := le_max_right _ _
    have hm : 0 ≤ max |Z₁ t| |Z₂ t| := (abs_nonneg _).trans h1
    have hab' := hab t ht
    have hrt := hr t ht
    have e1 : |Z₂ t| ≤ K * max |Z₁ t| |Z₂ t| + ε := by
      have : max |Z₁ t| |Z₂ t| ≤ K * max |Z₁ t| |Z₂ t| :=
        le_mul_of_one_le_left hm (by linarith)
      linarith
    have e2 : |-(a * Z₂ t + b t * Z₁ t) / d + r t| ≤ K * max |Z₁ t| |Z₂ t| + ε := by
      have hq : |-(a * Z₂ t + b t * Z₁ t) / d| ≤ A / d * max |Z₁ t| |Z₂ t| := by
        rw [abs_div, abs_neg, abs_of_pos hd, div_le_iff₀ hd]
        calc |a * Z₂ t + b t * Z₁ t| ≤ |a| * |Z₂ t| + |b t| * |Z₁ t| := by
              rw [← abs_mul, ← abs_mul]
              exact abs_add_le _ _
          _ ≤ |a| * max |Z₁ t| |Z₂ t| + |b t| * max |Z₁ t| |Z₂ t| := by gcongr
          _ = (|a| + |b t|) * max |Z₁ t| |Z₂ t| := by ring
          _ ≤ A * max |Z₁ t| |Z₂ t| := by gcongr
          _ = A / d * max |Z₁ t| |Z₂ t| * d := by field_simp
      have hK' : A / d * max |Z₁ t| |Z₂ t| ≤ K * max |Z₁ t| |Z₂ t| :=
        mul_le_mul_of_nonneg_right (by linarith) hm
      calc |-(a * Z₂ t + b t * Z₁ t) / d + r t|
          ≤ |-(a * Z₂ t + b t * Z₁ t) / d| + |r t| := abs_add_le _ _
        _ ≤ K * max |Z₁ t| |Z₂ t| + ε := by linarith
    simpa [Y', Prod.norm_def, Real.norm_eq_abs] using max_le e1 e2
  have hG := norm_le_of_norm_deriv_le_Ioo hK hε hYc hYd hb
  intro t ht
  have := hG t ht
  rw [hnorm, hnorm] at this
  exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩

end ReactionDiffusionLib.LamLou.Internal.ParamDependence

end
