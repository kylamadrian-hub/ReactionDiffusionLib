/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma628.Lift
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Scaling, diameter and obliqueness for the lifted problem

For `G`, `V` as in `Lemma628.Adapted`:

* the pair `(s⁻¹ G, s V)` is again adapted, and its lifted domain with radius `s ρ` is
  `s • Ω̃` (`Adapted.smul`, `liftDomain_smul`); this makes `diam Ω̃` take a prescribed value;
* `0 < diam Ω̃ ≤ w diam Ω + 2 ρ` (`Adapted.diam_liftDomain_pos`, `Adapted.diam_liftDomain_le`);
* for `b` with `bₙ > 0` and any `θ₀ ∈ (0, bₙ/(c |V b|)]` there is `b̃` with `G b̃ = b`,
  `b̃_{m+3} > 0` and `b̃_{m+3}/|b̃| = θ₀` exactly (`Adapted.exists_oblique`): add a multiple of the
  dummy direction `e₀` to `V b`;
* `‖Γ z‖ ≤ g ‖z‖` for the tangential map `Γ` (`Adapted.norm_tangMap_le`).
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma628

open Set Metric
open scoped Pointwise
open ReactionDiffusionLib.ObliqueProblem.Thm626 (flatEmb flatProj)

variable {m : ℕ}
  {G : EuclideanSpace ℝ (Fin (m + 2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
  {V : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2 + 1))} {c g w ρ : ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}

theorem Adapted.smul (h : Adapted G V c g w) {s : ℝ} (hs : 0 < s) :
    Adapted (s⁻¹ • G) (s • V) (s⁻¹ * c) (s⁻¹ * g) (s * w) where
  gv x := by simp [h.gv, smul_smul, mul_inv_cancel₀ hs.ne']
  last y := by simp [h.last]; ring
  zero := by simp [h.zero]
  v0 x := by simp [h.v0]
  c_pos := mul_pos (inv_pos.2 hs) h.c_pos
  g_pos := mul_pos (inv_pos.2 hs) h.g_pos
  w_nonneg := mul_nonneg hs.le h.w_nonneg
  normG y := by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.2 hs).le,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.normG y) (inv_pos.2 hs).le
  normV x := by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg hs.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.normV x) hs.le

theorem liftDomain_smul {s : ℝ} (hs : 0 < s) :
    liftDomain (s⁻¹ • G) (s • V) (s * ρ) Ω = s • liftDomain G V ρ Ω := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem₀ hs.ne']
  simp only [liftDomain, mem_ofPred_eq, smul_apply, map_smul]
  rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_lt_iff₀ hs]

theorem Adapted.diam_liftDomain_le (h : Adapted G V c g w) (hρ : 0 ≤ ρ)
    (hb : Bornology.IsBounded Ω) : diam (liftDomain G V ρ Ω) ≤ w * diam Ω + 2 * ρ := by
  have hw := h.w_nonneg
  refine diam_le_of_forall_dist_le (by have := diam_nonneg (s := Ω); positivity)
    fun y hy y' hy' ↦ ?_
  have hsplit : y - y' = ((y - V (G y)) - (y' - V (G y'))) + V (G y - G y') := by
    rw [map_sub]; abel
  rw [dist_eq_norm, hsplit]
  calc ‖((y - V (G y)) - (y' - V (G y'))) + V (G y - G y')‖
      ≤ (‖y - V (G y)‖ + ‖y' - V (G y')‖) + w * ‖G y - G y'‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (h.normV _))
    _ ≤ (ρ + ρ) + w * diam Ω := by
        refine add_le_add (add_le_add hy.2.le hy'.2.le) (mul_le_mul_of_nonneg_left ?_ hw)
        rw [← dist_eq_norm]; exact dist_le_diam_of_mem hb hy.1 hy'.1
    _ = w * diam Ω + 2 * ρ := by ring

theorem Adapted.diam_liftDomain_pos (h : Adapted G V c g w) (hρ : 0 < ρ)
    (hb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) :
    0 < diam (liftDomain G V ρ Ω) := by
  set e₀ : EuclideanSpace ℝ (Fin (m + 2 + 1)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hmem : ∀ t, 0 ≤ t → t < ρ → V x + t • e₀ ∈ liftDomain G V ρ Ω := fun t ht0 htρ ↦ by
    have hG : G (V x + t • e₀) = x := by simp [e₀, h.zero, h.gv]
    refine ⟨by rw [hG]; exact hx, ?_⟩
    rw [hG, add_sub_cancel_left, norm_smul, he₀, mul_one, Real.norm_of_nonneg ht0]
    exact htρ
  have hd := dist_le_diam_of_mem (h.isBounded_liftDomain (ρ := ρ) hb) (hmem 0 le_rfl hρ)
    (hmem (ρ / 2) (by positivity) (by linarith))
  rw [dist_eq_norm, zero_smul, add_zero, sub_add_cancel_left, norm_neg, norm_smul, he₀,
    mul_one, Real.norm_of_nonneg (by positivity)] at hd
  linarith

theorem Adapted.exists_oblique (h : Adapted G V c g w) {b : EuclideanSpace ℝ (Fin (m + 1))}
    (hbn : 0 < b (Fin.last m)) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hθ₀' : θ₀ * c * ‖V b‖ ≤ b (Fin.last m)) :
    ∃ b' : EuclideanSpace ℝ (Fin (m + 2 + 1)), G b' = b ∧ 0 < b' (Fin.last (m + 2)) ∧
      b' (Fin.last (m + 2)) / ‖b'‖ = θ₀ := by
  have hc := h.c_pos
  set β := b (Fin.last m) / c with hβ
  have hVb : V b (Fin.last (m + 2)) = β := by
    have := h.last (V b)
    rw [h.gv] at this
    rw [hβ, this]; field_simp
  set R := β / θ₀ with hR
  have hβ0 : 0 < β := div_pos hbn hc
  have hR0 : 0 < R := div_pos hβ0 hθ₀
  have hVR : ‖V b‖ ≤ R := by
    rw [hR, hβ, le_div_iff₀ hθ₀, le_div_iff₀ hc]; linarith
  set t := √(R ^ 2 - ‖V b‖ ^ 2)
  have ht : t ^ 2 = R ^ 2 - ‖V b‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg (V b)])
  set e₀ : EuclideanSpace ℝ (Fin (m + 2 + 1)) := EuclideanSpace.single 0 1
  have hlast : (Fin.last (m + 2)) ≠ 0 := Fin.last_pos.ne'
  have hb'n : (V b + t • e₀) (Fin.last (m + 2)) = β := by
    simp [e₀, hVb, hlast]
  have hnorm : ‖V b + t • e₀‖ ^ 2 = R ^ 2 := by
    have h1 : ‖V b + t • e₀‖ ^ 2 = ‖V b‖ ^ 2 + t ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp [e₀, h.v0, Fin.succ_ne_zero]
      ring
    rw [h1, ht]; ring
  have hnorm' : ‖V b + t • e₀‖ = R := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm, Real.sqrt_sq hR0.le]
  refine ⟨V b + t • e₀, by simp [e₀, h.gv, h.zero], by rw [hb'n]; exact hβ0, ?_⟩
  rw [hb'n, hnorm', hR]
  field_simp

/-- `‖Γ z‖ ≤ g ‖z‖`. -/
theorem Adapted.norm_tangMap_le (h : Adapted G V c g w) (z : EuclideanSpace ℝ (Fin (m + 2))) :
    ‖tangMap G z‖ ≤ g * ‖z‖ := by
  have hproj : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), ‖flatProj m x‖ ≤ ‖x‖ := fun x ↦ by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Thm626.flatProj_apply]
    exact le_add_of_nonneg_right (sq_nonneg _)
  calc ‖tangMap G z‖ ≤ ‖G (flatEmb (m + 2) z)‖ := hproj _
    _ ≤ g * ‖flatEmb (m + 2) z‖ := h.normG _
    _ = g * ‖z‖ := by rw [Thm626.norm_flatEmb]

end ReactionDiffusionLib.ObliqueProblem.Lemma628

end
