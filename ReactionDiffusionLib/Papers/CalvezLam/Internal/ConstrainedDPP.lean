/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ConstrainedValue
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.DPP

/-!
# Dynamic programming for the Lipschitz-constrained value function

For the value `V_R` of (1.4) restricted to `R`-Lipschitz curves (`constrainedValue`):

* `lipschitzWith_glue`, `integral_glue`: gluing two `R`-Lipschitz curves at a common point gives
  an `R`-Lipschitz curve whose action integral is the sum of the two;
* `constrainedValue_restrict`: the restriction of a minimising curve to `[0, s]` is minimising;
* `constrainedValue_le_add_integral_const`: `V_R(t, y) ≤ V_R(s, y) + ∫ₛᵗ L(I(r), y, 0) dr`
  (stay at `y` during `[s, t]`).

These are steps of the standard method for the existence of minimising curves for (1.4), on
which Section 2 of Calvez–Lam (arXiv:1809.05317v1, p. 7) works ("any minimizing curve `γ` in
(1.4)").
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {L : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {g : 𝔼 → ℝ} {T s t : ℝ} {R : ℝ≥0} {η γ : ℝ → 𝔼}

/-- Gluing two `R`-Lipschitz curves that agree at the junction. -/
theorem lipschitzWith_glue (hη : LipschitzWith R η) (hγ : LipschitzWith R γ) (hjoin : η s = γ s) :
    LipschitzWith R (glue s η γ) := by
  have key : ∀ a b : ℝ, a ≤ b → dist (glue s η γ a) (glue s η γ b) ≤ R * dist a b := by
    intro a b hab
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    rcases le_or_gt b s with hb | hb
    · rw [glue_of_le (hab.trans hb), glue_of_le hb]
      have := hη.dist_le_mul a b
      rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at this
    · rcases le_or_gt a s with ha | ha
      · rw [glue_of_le ha, glue_of_lt hb]
        have h1 := hη.dist_le_mul a s
        have h2 := hγ.dist_le_mul s b
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha)] at h1
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hb.le)] at h2
        have h3 := dist_triangle (η a) (η s) (γ b)
        rw [hjoin] at h3 h1
        nlinarith [R.coe_nonneg]
      · rw [glue_of_lt ha, glue_of_lt hb]
        have := hγ.dist_le_mul a b
        rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at this
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rcases le_total a b with hab | hab
  · exact key a b hab
  · rw [dist_comm, dist_comm a b]
    exact key b a hab

/-- The action integral of a glued curve. -/
theorem integral_glue (hs : 0 ≤ s) (hst : s ≤ t)
    (hηint : IntervalIntegrable (fun r ↦ L (I r) (η r) (deriv η r)) volume 0 s)
    (hγint : IntervalIntegrable (fun r ↦ L (I r) (γ r) (deriv γ r)) volume s t) :
    (∫ r in (0 : ℝ)..t, L (I r) (glue s η γ r) (deriv (glue s η γ) r)) =
      (∫ r in (0 : ℝ)..s, L (I r) (η r) (deriv η r)) + ∫ r in s..t, L (I r) (γ r) (deriv γ r) := by
  have e1 : EqOn (fun r ↦ L (I r) (η r) (deriv η r))
      (fun r ↦ L (I r) (glue s η γ r) (deriv (glue s η γ) r)) (uIoo 0 s) := fun r hr ↦ by
    rw [uIoo_of_le hs] at hr
    simp only [glue_of_le hr.2.le, deriv_glue_of_lt hr.2]
  have e2 : EqOn (fun r ↦ L (I r) (γ r) (deriv γ r))
      (fun r ↦ L (I r) (glue s η γ r) (deriv (glue s η γ) r)) (uIoo s t) := fun r hr ↦ by
    rw [uIoo_of_le hst] at hr
    simp only [glue_of_lt hr.1, deriv_glue_of_gt hr.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hηint.congr_uIoo e1)
    (hγint.congr_uIoo e2), intervalIntegral.integral_congr_uIoo e1,
    intervalIntegral.integral_congr_uIoo e2]

section Existence

variable (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2)) {p : ℝ → 𝔼 → 𝔼 → 𝔼}
  (hp : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ p z.1 z.2.1 z.2.2))
  (hsub : ∀ i y v v', L i y v + ⟪p i y v, v' - v⟫_ℝ ≤ L i y v') (hg : Continuous g)
  (hI : BoundedVariationOn I (Ioo 0 T))

include hL hp hsub hg hI

/-- The restriction of a constrained minimiser to `[0, s]` is a constrained minimiser. -/
theorem constrainedValue_restrict (ht : t ∈ Ico 0 T) (hs : 0 ≤ s) (hst : s ≤ t)
    (hγ : LipschitzWith R γ)
    (hval : (∫ r in (0 : ℝ)..t, L (I r) (γ r) (deriv γ r)) + g (γ 0) =
      constrainedValue L I g R t (γ t)) :
    (∫ r in (0 : ℝ)..s, L (I r) (γ r) (deriv γ r)) + g (γ 0) =
      constrainedValue L I g R s (γ s) := by
  have hs' : s ∈ Ico 0 T := ⟨hs, hst.trans_lt ht.2⟩
  refine le_antisymm ?_ (constrainedValue_le hL hp hsub hg hI hs' hγ rfl)
  obtain ⟨η, hη, hηs, hηval⟩ := exists_constrainedValue_eq hL hp hsub hg hI hs' R (γ s)
  have hmem : s ∈ uIcc 0 t := by rw [uIcc_of_le (hs.trans hst)]; exact ⟨hs, hst⟩
  have hγint := intervalIntegrable_action_of_lipschitzWith hL hI ht hγ
  have hηint := intervalIntegrable_action_of_lipschitzWith hL hI hs' hη
  have hγ2 := hγint.mono_set (uIcc_subset_uIcc hmem right_mem_uIcc)
  have h1 := constrainedValue_le (g := g) hL hp hsub hg hI ht (lipschitzWith_glue hη hγ hηs)
    (show glue s η γ t = γ t by
      rcases hst.eq_or_lt with rfl | h
      · rw [glue_of_le le_rfl, hηs]
      · exact glue_of_lt h)
  rw [integral_glue hs hst hηint hγ2, glue_of_le hs, ← hval,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hγint.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem)) hγ2] at h1
  rw [← hηval]
  linarith

/-- `V_R(t, y) ≤ V_R(s, y) + ∫ₛᵗ L(I(r), y, 0) dr` for `0 ≤ s ≤ t < T`. -/
theorem constrainedValue_le_add_integral_const (ht : t ∈ Ico 0 T) (hs : 0 ≤ s) (hst : s ≤ t)
    (R : ℝ≥0) (y : 𝔼) :
    constrainedValue L I g R t y ≤
      constrainedValue L I g R s y + ∫ r in s..t, L (I r) y 0 := by
  have hs' : s ∈ Ico 0 T := ⟨hs, hst.trans_lt ht.2⟩
  obtain ⟨η, hη, hηs, hηval⟩ := exists_constrainedValue_eq hL hp hsub hg hI hs' R y
  have hmem : s ∈ uIcc 0 t := by rw [uIcc_of_le (hs.trans hst)]; exact ⟨hs, hst⟩
  have hc : LipschitzWith R (fun _ : ℝ ↦ y) := (LipschitzWith.const y).weaken bot_le
  have hcint := (intervalIntegrable_action_of_lipschitzWith hL hI ht hc).mono_set
    (uIcc_subset_uIcc hmem right_mem_uIcc)
  have hηint := intervalIntegrable_action_of_lipschitzWith hL hI hs' hη
  have h1 := constrainedValue_le (g := g) hL hp hsub hg hI ht (lipschitzWith_glue hη hc hηs)
    (show glue s η (fun _ ↦ y) t = y by
      rcases hst.eq_or_lt with rfl | h
      · rw [glue_of_le le_rfl, hηs]
      · exact glue_of_lt h)
  rw [integral_glue hs hst hηint hcint, glue_of_le hs] at h1
  simp only [deriv_const'] at h1
  rw [← hηval]
  linarith

end Existence

end CalvezLam.Internal
