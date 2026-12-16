/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Defs
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Shape
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Finitely many obliqueness ratios

Lemma 6.28 gives a constant `C(θ)` for each exact ratio `θ = bₙ/|b|`. Freezing the boundary
vector `β(x₀')` produces all ratios in
`[κ/Λ', 1]`. We replace `β₀ = β(x₀')` by a vector `b` with the same normal component, a ratio
from a finite list, and `C(θ) |b - β₀| ≤ ε₁`: the tangential part of `β₀` is rescaled so that
`|b'|/bₙ` is the centre `t` of one of finitely many intervals `(t - ε₁/(C(θ(t)) Λ'), …)`
covering `[0, Λ'/κ]` (compactness), where `θ(t) = 1/√(1+t²)`. The difference `b - β₀` is then
absorbed together with the error of freezing.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.exists_grid`
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric

variable {m : ℕ}

theorem norm_sq_flatEmbed_add (w : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    ‖Lemma627.flatEmbed m w + EuclideanSpace.single (Fin.last m) c‖ ^ 2 = ‖w‖ ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Fin.sum_univ_castSucc]
  simp [Lemma627.flatEmbed, (Fin.castSucc_lt_last _).ne]

theorem eq_flatEmbed_add_single (x : EuclideanSpace ℝ (Fin (m + 1))) :
    x = Lemma627.flatEmbed m (Lemma627.tangential x) +
      EuclideanSpace.single (Fin.last m) (x (Fin.last m)) := by
  rw [← Lemma627.sub_flatEmbed_tangential x]
  abel

theorem flatEmbed_sub (x y : EuclideanSpace ℝ (Fin m)) :
    Lemma627.flatEmbed m x - Lemma627.flatEmbed m y = Lemma627.flatEmbed m (x - y) := by
  ext i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

theorem norm_flatEmbed (x : EuclideanSpace ℝ (Fin m)) : ‖Lemma627.flatEmbed m x‖ = ‖x‖ := by
  have h0 : Lemma627.flatEmbed m 0 = 0 := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  rw [← dist_zero_right, ← dist_zero_right x, ← dist_flatEmbed x 0, h0]

/-- **Finitely many ratios.** -/
theorem exists_grid {P : ℝ → ℝ → Prop} (hP : ∀ θ : ℝ, ∃ C : ℝ, 0 < C ∧ P θ C) {κ Λ' ε₁ : ℝ}
    (hκ : 0 < κ) (hΛ' : 0 < Λ') (hε₁ : 0 < ε₁) :
    ∃ Cmax : ℝ, 0 < Cmax ∧ ∀ β₀ : EuclideanSpace ℝ (Fin (m + 1)), κ ≤ β₀ (Fin.last m) →
      ‖β₀‖ ≤ Λ' → ∃ b : EuclideanSpace ℝ (Fin (m + 1)), ∃ C : ℝ, 0 < C ∧ C ≤ Cmax ∧
        P (b (Fin.last m) / ‖b‖) C ∧ b (Fin.last m) = β₀ (Fin.last m) ∧
        C * ‖b - β₀‖ ≤ ε₁ := by
  choose Cf hCf hPf using hP
  set θf : ℝ → ℝ := fun t ↦ 1 / √(1 + t ^ 2) with hθf
  set rad : ℝ → ℝ := fun t ↦ ε₁ / (Cf (θf t) * Λ') with hrad
  have hrad0 : ∀ t, 0 < rad t := fun t ↦ div_pos hε₁ (mul_pos (hCf _) hΛ')
  obtain ⟨s, hsK, hcov⟩ := (isCompact_Icc (a := rad 0) (b := Λ' / κ)).elim_nhds_subcover
    (fun t ↦ ball t (rad t)) (fun t _ ↦ ball_mem_nhds t (hrad0 t))
  refine ⟨Cf (θf 0) + ∑ t ∈ s, Cf (θf t), by
    have := hCf (θf 0)
    have : 0 ≤ ∑ t ∈ s, Cf (θf t) := Finset.sum_nonneg fun t _ ↦ (hCf _).le
    linarith, ?_⟩
  intro β₀ hβκ hβΛ
  set q := Lemma627.tangential β₀ with hq
  set c := β₀ (Fin.last m) with hc
  have hc0 : 0 < c := lt_of_lt_of_le hκ hβκ
  have hβ := eq_flatEmbed_add_single β₀
  have hnorm : ∀ w : EuclideanSpace ℝ (Fin m),
      ‖Lemma627.flatEmbed m w + EuclideanSpace.single (Fin.last m) c‖ =
        c * √(1 + (‖w‖ / c) ^ 2) := by
    intro w
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_flatEmbed_add,
      show c * √(1 + (‖w‖ / c) ^ 2) = √(c ^ 2 * (1 + (‖w‖ / c) ^ 2)) by
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc0.le]]
    congr 1
    field_simp
    ring
  have hlast : ∀ w : EuclideanSpace ℝ (Fin m),
      (Lemma627.flatEmbed m w + EuclideanSpace.single (Fin.last m) c) (Fin.last m) = c := by
    intro w
    simp
  have hratio : ∀ w : EuclideanSpace ℝ (Fin m),
      (Lemma627.flatEmbed m w + EuclideanSpace.single (Fin.last m) c) (Fin.last m) /
        ‖Lemma627.flatEmbed m w + EuclideanSpace.single (Fin.last m) c‖ = θf (‖w‖ / c) := by
    intro w
    rw [hlast, hnorm, hθf]
    have : 0 < √(1 + (‖w‖ / c) ^ 2) := Real.sqrt_pos.2 (by positivity)
    field_simp
  have hdiff : ∀ w : EuclideanSpace ℝ (Fin m),
      ‖(Lemma627.flatEmbed m w + EuclideanSpace.single (Fin.last m) c) - β₀‖ = ‖w - q‖ := by
    intro w
    conv_lhs => rw [hβ]
    rw [add_sub_add_right_eq_sub, flatEmbed_sub, norm_flatEmbed]
  have hqΛ : ‖q‖ ≤ Λ' := by
    have h := norm_sq_flatEmbed_add q c
    rw [← hβ] at h
    have : ‖q‖ ^ 2 ≤ Λ' ^ 2 := by nlinarith [norm_nonneg β₀]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hΛ'.le two_ne_zero).1 this
  set t₀ := ‖q‖ / c with ht₀
  have ht₀0 : 0 ≤ t₀ := by positivity
  have ht₀T : t₀ ≤ Λ' / κ := by
    rw [ht₀]
    exact div_le_div₀ hΛ'.le hqΛ hκ hβκ
  by_cases hsmall : t₀ < rad 0
  · -- keep only the normal component
    refine ⟨Lemma627.flatEmbed m 0 + EuclideanSpace.single (Fin.last m) c, Cf (θf 0), hCf _,
      by have : 0 ≤ ∑ t ∈ s, Cf (θf t) := Finset.sum_nonneg fun t _ ↦ (hCf _).le
         linarith, ?_, hlast 0, ?_⟩
    · rw [hratio, norm_zero, zero_div]
      exact hPf _
    · rw [hdiff, zero_sub, norm_neg]
      have h1 : ‖q‖ = t₀ * c := by rw [ht₀]; field_simp
      have h2 : ‖q‖ ≤ rad 0 * Λ' := by
        rw [h1]
        have hc' : c ≤ Λ' := by
          have := PiLp.norm_apply_le β₀ (Fin.last m)
          rw [Real.norm_eq_abs, abs_of_pos hc0] at this
          linarith
        nlinarith [hrad0 0]
      calc Cf (θf 0) * ‖q‖ ≤ Cf (θf 0) * (rad 0 * Λ') :=
            mul_le_mul_of_nonneg_left h2 (hCf _).le
        _ = ε₁ := by rw [hrad]; field_simp [(hCf (θf 0)).ne', hΛ'.ne']
  · push Not at hsmall
    obtain ⟨t, hts, htmem⟩ := mem_iUnion₂.1 (hcov ⟨hsmall, ht₀T⟩)
    have htK := hsK t hts
    have ht0 : 0 < t := lt_of_lt_of_le (hrad0 0) htK.1
    have ht₀pos : 0 < t₀ := lt_of_lt_of_le (hrad0 0) hsmall
    have hqpos : 0 < ‖q‖ := by
      rw [ht₀] at ht₀pos
      exact (div_pos_iff_of_pos_right hc0).1 ht₀pos
    set w := (t / t₀) • q with hw
    have hwn : ‖w‖ / c = t := by
      rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht0 ht₀pos), ht₀]
      field_simp
    refine ⟨Lemma627.flatEmbed m w + EuclideanSpace.single (Fin.last m) c, Cf (θf t), hCf _,
      ?_, ?_, hlast w, ?_⟩
    · have := Finset.single_le_sum (f := fun t ↦ Cf (θf t)) (fun t _ ↦ (hCf _).le) hts
      have := hCf (θf 0)
      linarith
    · rw [hratio, hwn]
      exact hPf _
    · rw [hdiff, hw, show (t / t₀) • q - q = (t / t₀ - 1) • q by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs]
      have hc' : c ≤ Λ' := by
        have := PiLp.norm_apply_le β₀ (Fin.last m)
        rw [Real.norm_eq_abs, abs_of_pos hc0] at this
        linarith
      have e : |t / t₀ - 1| * ‖q‖ = |t - t₀| * c := by
        rw [show t / t₀ - 1 = (t - t₀) / t₀ by field_simp, abs_div, abs_of_pos ht₀pos, ht₀]
        field_simp
      rw [e]
      have hd : |t - t₀| < rad t := by
        rw [mem_ball, Real.dist_eq, abs_sub_comm] at htmem
        exact htmem
      calc Cf (θf t) * (|t - t₀| * c) ≤ Cf (θf t) * (rad t * Λ') := by
            refine mul_le_mul_of_nonneg_left ?_ (hCf _).le
            exact mul_le_mul hd.le hc' hc0.le (hrad0 t).le
        _ = ε₁ := by rw [hrad]; field_simp [(hCf (θf t)).ne', hΛ'.ne']

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
