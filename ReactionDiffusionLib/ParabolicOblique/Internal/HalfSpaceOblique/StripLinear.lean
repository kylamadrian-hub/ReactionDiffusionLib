/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.SymWitnessGen

/-!
# Linearity of the averaged boundary condition; `σ_k` as an oblique reflection

Our own lemmas (Step 2 (b) of the oblique model).
* `linX_obliqueRefl_single`: `R_{e_k} = σ_k`, so `tendsto_strip_dir_of_invariant` and
  `tendsto_strip_tan_of_odd` apply to functions even / odd in `x^k` (`reflZ`).
* `tendsto_strip_add`: the averaged boundary condition of `integral_adjOp_eq_zero_of_strip` is
  stable under linear combinations of functions in `L_p(Q)`, `p ≥ 1`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal

variable {d : ℕ}

/-- `R_{e_k} = σ_k`. -/
theorem linX_obliqueRefl_single (k : Fin d) (z : ℝ × (Fin d → ℝ)) :
    linX (obliqueRefl k (Pi.single k 1)) z = reflZ k z := by
  ext i
  · rfl
  · by_cases h : i = k
    · subst h
      simp [linX, reflZ, Matrix.mulVec, dotProduct, obliqueRefl_apply, sub_mul,
        Finset.sum_sub_distrib, ite_mul]
      ring
    · simp [linX, reflZ, reflK_apply_of_ne h, Matrix.mulVec, dotProduct, obliqueRefl_apply,
        ite_mul, h]

/-- **Linearity of the averaged boundary condition.** -/
theorem tendsto_strip_add {p : ℝ≥0∞} (hp : 1 ≤ p) (k : Fin d)
    {g₁ g₂ : ℝ × (Fin d → ℝ) → ℂ} (h₁ : MemLp g₁ p (volume.restrict {x | 0 < x.2 k}))
    (h₂ : MemLp g₂ p (volume.restrict {x | 0 < x.2 k}))
    (K : Set (ℝ × (Fin d → ℝ))) (hK : IsCompact K)
    (t₁ : Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in {x | 0 < x.2 k} ∩ (K ∩ {x | x.2 k ≤ 2 * δ}),
      ‖g₁ x‖) (𝓝[>] 0) (𝓝 0))
    (t₂ : Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in {x | 0 < x.2 k} ∩ (K ∩ {x | x.2 k ≤ 2 * δ}),
      ‖g₂ x‖) (𝓝[>] 0) (𝓝 0)) (a b : ℂ) :
    Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in {x | 0 < x.2 k} ∩ (K ∩ {x | x.2 k ≤ 2 * δ}),
      ‖a * g₁ x + b * g₂ x‖) (𝓝[>] 0) (𝓝 0) := by
  set Q : Set (ℝ × (Fin d → ℝ)) := {x | 0 < x.2 k}
  have hQm : MeasurableSet Q :=
    measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_snd)
  have hint : ∀ {g : ℝ × (Fin d → ℝ) → ℂ}, MemLp g p (volume.restrict Q) → ∀ δ : ℝ,
      IntegrableOn (fun x => ‖g x‖) (Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ})) := fun {g} hg δ => by
    have hl := (hg.locallyIntegrable hp).integrableOn_isCompact hK
    rw [IntegrableOn, Measure.restrict_restrict hK.isClosed.measurableSet] at hl
    have hs : Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}) ⊆ K ∩ Q := fun x hx => ⟨hx.2.1, hx.1⟩
    exact ((show IntegrableOn g (K ∩ Q) volume from hl).mono_set hs).norm
  have hle : ∀ δ : ℝ, 0 < δ → δ⁻¹ * ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}),
      ‖a * g₁ x + b * g₂ x‖ ≤
      ‖a‖ * (δ⁻¹ * ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖g₁ x‖) +
        ‖b‖ * (δ⁻¹ * ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖g₂ x‖) := fun δ hδ => by
    have hi := ((hint h₁ δ).const_mul ‖a‖).add ((hint h₂ δ).const_mul ‖b‖)
    have hm : ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖a * g₁ x + b * g₂ x‖ ≤
        ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), (‖a‖ * ‖g₁ x‖ + ‖b‖ * ‖g₂ x‖) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi
        (Eventually.of_forall fun x => (norm_add_le _ _).trans (by simp))
    rw [integral_add ((hint h₁ δ).const_mul _) ((hint h₂ δ).const_mul _), integral_const_mul,
      integral_const_mul] at hm
    have := mul_le_mul_of_nonneg_left hm (inv_nonneg.2 hδ.le)
    linarith
  have hR : Tendsto (fun δ : ℝ =>
      ‖a‖ * (δ⁻¹ * ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖g₁ x‖) +
        ‖b‖ * (δ⁻¹ * ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖g₂ x‖)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (t₁.const_mul ‖a‖).add (t₂.const_mul ‖b‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR ?_ ?_
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ =>
      mul_nonneg (inv_nonneg.2 (le_of_lt hδ)) (integral_nonneg fun _ => norm_nonneg _)
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => hle δ hδ

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
