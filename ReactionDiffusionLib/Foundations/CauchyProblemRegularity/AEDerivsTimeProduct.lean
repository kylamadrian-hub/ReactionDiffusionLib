/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.AEDerivsCalculus

/-!
# `HasAEDerivs` of `β(t) v(t, y)`

`hasAEDerivs_timeMul`: if `v` has weak derivatives `(vt, vy, vyy)` on the quadrant and
`β ∈ C¹(ℝ)` (`β' = dβ/dt` continuous), then `β(t) v(t, y)` has weak derivatives
`(β' v + β vt, β vy, β vyy)`. The time FTC is the integration by parts for absolutely continuous
functions (`v(·, y)` is an indefinite integral of `vt(·, y)`).
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set MeasureTheory

/-- **Product rule** for `HasAEDerivs` with a `C¹` time factor. -/
theorem hasAEDerivs_timeMul {v vt vy vyy : ℝ × ℝ → ℝ} {t₀ : ℝ} {β β' : ℝ → ℝ}
    (hv : HasAEDerivs v vt vy vyy t₀) (hβ : ∀ t, HasDerivAt β (β' t) t)
    (hβ' : Continuous β') :
    HasAEDerivs (fun q => β q.1 * v q) (fun q => β' q.1 * v q + β q.1 * vt q)
      (fun q => β q.1 * vy q) (fun q => β q.1 * vyy q) t₀ := by
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun t => (hβ t).continuousAt
  refine hasAEDerivs_of_ftc ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hβc.comp continuous_fst).continuousOn.mul hv.continuousOn
  · intro t y ht hy
    exact (hv.hasDerivAt_y t y ht hy).const_mul (β t)
  · intro y t₁ t₂ hy ht₁ ht₂
    have hS : uIcc t₁ t₂ ⊆ Ioi t₀ := uIcc_subset_Ioi_of_pos ht₁ ht₂
    have hint := hv.intervalIntegrable_t y t₁ t₂ hy ht₁ ht₂
    have heq : ∀ x ∈ Ioi t₀, v (x, y) = v (t₁, y) + ∫ z in t₁..x, vt (z, y) := fun x hx => by
      have := hv.eq_integral_t y t₁ x hy ht₁ hx
      linarith
    have hac : AbsolutelyContinuousOnInterval (fun s => v (s, y)) t₁ t₂ :=
      ac_of_eq_intervalIntegral hint fun x hx => heq x (hS hx)
    have hae := ae_hasDerivAt_of_eq_integral isOpen_Ioi hS hint heq
    have hβac : AbsolutelyContinuousOnInterval β t₁ t₂ :=
      ac_of_hasDerivAt_of_continuousOn (fun x _ => hβ x) hβ'.continuousOn
    have hprod := ae_hasDerivAt_mul (I := uIcc t₁ t₂)
      (Filter.Eventually.of_forall fun x _ => hβ x) hae
    exact ftc_of_ac_ae (hβac.fun_mul hac) hprod
  · intro t y₁ y₂ ht hy₁ hy₂
    refine ⟨(hv.intervalIntegrable_yy t y₁ y₂ ht hy₁ hy₂).const_mul (β t), ?_⟩
    change β t * vy (t, y₂) - β t * vy (t, y₁) = ∫ z in y₁..y₂, β t * vyy (t, z)
    rw [intervalIntegral.integral_const_mul, ← hv.eq_integral_yy t y₁ y₂ ht hy₁ hy₂]
    ring
  · have h1 : AEMeasurable (fun q : ℝ × ℝ => β' q.1) (volume.restrict (quadrant t₀)) :=
      (hβ'.comp continuous_fst).aemeasurable
    have h2 : AEMeasurable (fun q : ℝ × ℝ => β q.1) (volume.restrict (quadrant t₀)) :=
      (hβc.comp continuous_fst).aemeasurable
    have h3 : AEMeasurable v (volume.restrict (quadrant t₀)) :=
      aemeasurable_of_continuousOn_quadrant
        (hv.continuousOn.mono (quadrant_subset_closed t₀))
    exact (h1.mul h3).add (h2.mul hv.aemeasurable_t)
  · exact ((hβc.comp continuous_fst).aemeasurable).mul hv.aemeasurable_yy
  · intro K hK hKq
    obtain ⟨M, hM⟩ := hv.bddOnCompact K hK hKq
    obtain ⟨A, hA⟩ := exists_abs_le_of_continuousOn hK (subset_univ _)
      (hβc.comp continuous_fst).continuousOn
    obtain ⟨A', hA'⟩ := exists_abs_le_of_continuousOn hK (subset_univ _)
      (hβ'.comp continuous_fst).continuousOn
    obtain ⟨V, hV⟩ := exists_abs_le_of_continuousOn hK
      (hKq.trans (quadrant_subset_closed t₀)) hv.continuousOn
    refine ⟨max (A' * V + A * M) (A * M), fun q hq => ⟨?_, ?_⟩⟩
    · refine le_trans ?_ (le_max_left _ _)
      calc |β' q.1 * v q + β q.1 * vt q| ≤ |β' q.1| * |v q| + |β q.1| * |vt q| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ A' * V + A * M := add_le_add
            (mul_le_mul (hA' q hq) (hV q hq) (abs_nonneg _) ((abs_nonneg _).trans (hA' q hq)))
            (mul_le_mul (hA q hq) (hM q hq).1 (abs_nonneg _) ((abs_nonneg _).trans (hA q hq)))
    · refine le_trans ?_ (le_max_right _ _)
      rw [abs_mul]
      exact mul_le_mul (hA q hq) (hM q hq).2 (abs_nonneg _) ((abs_nonneg _).trans (hA q hq))

end ReactionDiffusionLib.Cauchy
