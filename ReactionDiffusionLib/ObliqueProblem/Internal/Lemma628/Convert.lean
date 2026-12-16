/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma628.Lift
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma628.Calc

/-!
# From the lifted estimate back to `Ω`

Let `G`, `V` be as in `Lemma628.Adapted`, `Ω̃` the lifted domain and `ũ = u ∘ G`. The weighted
interior estimates of GT (4.29) for `ũ` on `Ω̃ ∪ T̃` (with constant `K`) give those for `u` on
`Ω ∪ T` with constant `P³ K`, `P = (m + 3) (1 + κ₁ w)`, `κ₁ = g + diam Ω (1 + w g)/ρ`: for
`x ∈ Ω` put `y = V x ∈ Ω̃`; then `Du(x) eᵢ = Dũ(y) (V eᵢ)`, `D²u(x)[eᵢ, eⱼ] = D²ũ(y)[V eᵢ, V eⱼ]`,
`|(V eᵢ)ₖ| ≤ w`, `|V x - V x'| ≤ w |x - x'|`, and `d_x ≤ κ₁ d̃_y`
(`Lemma628.Adapted.infDist_le_mul_infDist_lift`).
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma628

open Set Metric
open scoped NNReal
open ReactionDiffusionLib.ObliqueProblem.Thm626 (flatEmb)

variable {m : ℕ}
  {G : EuclideanSpace ℝ (Fin (m + 2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
  {V : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2 + 1))} {c g w ρ : ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}

/-- **The estimates on `Ω` from those on `Ω̃`.** -/
theorem Adapted.estimates_of_lift (h : Adapted G V c g w) (hρ : 0 < ρ) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {α : ℝ≥0} (hα1 : α ≤ 1)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) {K : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ k, ∀ y ∈ liftDomain G V ρ Ω,
      infDist y (frontier (liftDomain G V ρ Ω) \ flatEmb (m + 2) '' liftPortion G V ρ T) *
        |fderiv ℝ (u ∘ G) y (EuclideanSpace.single k 1)| ≤ K)
    (h2 : ∀ k l,
      (∀ y ∈ liftDomain G V ρ Ω,
        infDist y (frontier (liftDomain G V ρ Ω) \ flatEmb (m + 2) '' liftPortion G V ρ T) ^ 2 *
          |iteratedFDeriv ℝ 2 (u ∘ G) y
            ![EuclideanSpace.single k 1, EuclideanSpace.single l 1]| ≤ K) ∧
      ∀ y ∈ liftDomain G V ρ Ω, ∀ y' ∈ liftDomain G V ρ Ω,
        min (infDist y (frontier (liftDomain G V ρ Ω) \ flatEmb (m + 2) '' liftPortion G V ρ T))
          (infDist y' (frontier (liftDomain G V ρ Ω) \ flatEmb (m + 2) '' liftPortion G V ρ T))
            ^ (2 + (α : ℝ)) *
          |iteratedFDeriv ℝ 2 (u ∘ G) y ![EuclideanSpace.single k 1, EuclideanSpace.single l 1]
            - iteratedFDeriv ℝ 2 (u ∘ G) y'
              ![EuclideanSpace.single k 1, EuclideanSpace.single l 1]| ≤
          K * dist y y' ^ (α : ℝ)) :
    (∀ i, ∀ x ∈ Ω, infDist x (frontier Ω \ flatEmb m '' T) *
        |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤
        ((m + 3) * (1 + (g + diam Ω * (1 + w * g) / ρ) * w)) ^ 3 * K) ∧
      ∀ i j,
        (∀ x ∈ Ω, infDist x (frontier Ω \ flatEmb m '' T) ^ 2 *
          |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
            ((m + 3) * (1 + (g + diam Ω * (1 + w * g) / ρ) * w)) ^ 3 * K) ∧
        ∀ x ∈ Ω, ∀ x' ∈ Ω,
          min (infDist x (frontier Ω \ flatEmb m '' T))
              (infDist x' (frontier Ω \ flatEmb m '' T)) ^ (2 + (α : ℝ)) *
            |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
              - iteratedFDeriv ℝ 2 u x' ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
            ((m + 3) * (1 + (g + diam Ω * (1 + w * g) / ρ) * w)) ^ 3 * K *
              dist x x' ^ (α : ℝ) := by
  set κ := g + diam Ω * (1 + w * g) / ρ with hκ_def
  set δ := fun x ↦ infDist x (frontier Ω \ flatEmb m '' T) with hδ_def
  set δ' := fun y ↦
    infDist y (frontier (liftDomain G V ρ Ω) \ flatEmb (m + 2) '' liftPortion G V ρ T)
    with hδ'_def
  set P := ((m : ℝ) + 3) * (1 + κ * w) with hP_def
  have hg := h.g_pos
  have hw := h.w_nonneg
  have hκ : 0 ≤ κ := by have : 0 ≤ diam Ω := diam_nonneg; positivity
  have hκw : 0 ≤ κ * w := mul_nonneg hκ hw
  have hm3 : (1 : ℝ) ≤ m + 3 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hP1 : 1 ≤ P := by nlinarith
  have hP3 : P ≤ P ^ 3 := le_self_pow₀ hP1 (by norm_num)
  have hP23 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have hδ : ∀ x ∈ Ω, δ x ≤ κ * δ' (V x) := fun x hx ↦ h.infDist_le_mul_infDist_lift hρ hΩ hb hx
  have hδ0 : ∀ x, 0 ≤ δ x := fun _ ↦ infDist_nonneg
  have hδ'0 : ∀ y, 0 ≤ δ' y := fun _ ↦ infDist_nonneg
  have hmem : ∀ x ∈ Ω, V x ∈ liftDomain G V ρ Ω := fun x hx ↦ h.V_mem_liftDomain hρ hx
  have hcoef : ∀ i k, |V (EuclideanSpace.single i 1) k| ≤ w := fun i k ↦ by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ k).trans ((h.normV _).trans (by simp))
  -- The derivatives of `u` in terms of those of `u ∘ G`.
  have hD1 : ∀ x ∈ Ω, ∀ i, fderiv ℝ u x (EuclideanSpace.single i 1) =
      ∑ k, V (EuclideanSpace.single i 1) k *
        fderiv ℝ (u ∘ G) (V x) (EuclideanSpace.single k 1) := fun x hx i ↦ by
    have hy : G (V x) ∈ Ω := by rw [h.gv]; exact hx
    have hv : V (EuclideanSpace.single i 1) =
        ∑ k, V (EuclideanSpace.single i 1) k • EuclideanSpace.single k (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    calc fderiv ℝ u x (EuclideanSpace.single i 1)
        = ((fderiv ℝ u (G (V x))).comp G) (V (EuclideanSpace.single i 1)) := by
          rw [h.gv x, ContinuousLinearMap.comp_apply, h.gv]
      _ = fderiv ℝ (u ∘ G) (V x) (V (EuclideanSpace.single i 1)) := by
          rw [fderiv_comp_clm G hu hΩ hy]
      _ = _ := by
          conv_lhs => rw [hv]
          simp only [map_sum, map_smul, smul_eq_mul]
  have hD2 : ∀ x ∈ Ω, ∀ i j,
      iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      ∑ k, ∑ l, V (EuclideanSpace.single i 1) k * V (EuclideanSpace.single j 1) l *
        iteratedFDeriv ℝ 2 (u ∘ G) (V x)
          ![EuclideanSpace.single k 1, EuclideanSpace.single l 1] := fun x hx i j ↦ by
    have hy : G (V x) ∈ Ω := by rw [h.gv]; exact hx
    rw [← iteratedFDeriv_two_expand, iteratedFDeriv_two_comp_clm G hu hΩ hy, h.gv, h.gv, h.gv]
  refine ⟨fun i x hx ↦ ?_, fun i j ↦ ⟨fun x hx ↦ ?_, fun x hx x' hx' ↦ ?_⟩⟩
  · -- First derivatives.
    rw [hD1 x hx i]
    calc δ x * |∑ k, V (EuclideanSpace.single i 1) k *
          fderiv ℝ (u ∘ G) (V x) (EuclideanSpace.single k 1)|
        ≤ (κ * δ' (V x)) * ∑ k, w * |fderiv ℝ (u ∘ G) (V x) (EuclideanSpace.single k 1)| := by
          refine mul_le_mul (hδ x hx) ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ ?_)) (abs_nonneg _) (mul_nonneg hκ (hδ'0 _))
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hcoef i k) (abs_nonneg _)
      _ = ∑ k, κ * w * (δ' (V x) * |fderiv ℝ (u ∘ G) (V x) (EuclideanSpace.single k 1)|) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ _k : Fin (m + 2 + 1), κ * w * K :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h1 k _ (hmem x hx)) hκw
      _ = (m + 3) * (κ * w) * K := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ P ^ 3 * K := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hP3) hK
          rw [hP_def]; nlinarith
  · -- Second derivatives.
    rw [hD2 x hx i j]
    calc δ x ^ 2 * |∑ k, ∑ l, V (EuclideanSpace.single i 1) k *
          V (EuclideanSpace.single j 1) l * iteratedFDeriv ℝ 2 (u ∘ G) (V x)
            ![EuclideanSpace.single k 1, EuclideanSpace.single l 1]|
        ≤ (κ * δ' (V x)) ^ 2 * ∑ k, ∑ l, w * w * |iteratedFDeriv ℝ 2 (u ∘ G) (V x)
            ![EuclideanSpace.single k 1, EuclideanSpace.single l 1]| := by
          refine mul_le_mul (pow_le_pow_left₀ (hδ0 x) (hδ x hx) 2)
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)))
            (abs_nonneg _) (pow_nonneg (mul_nonneg hκ (hδ'0 _)) 2)
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hcoef i k) (hcoef j l) (abs_nonneg _) hw)
            (abs_nonneg _)
      _ = ∑ k, ∑ l, (κ * w) ^ 2 * (δ' (V x) ^ 2 * |iteratedFDeriv ℝ 2 (u ∘ G) (V x)
            ![EuclideanSpace.single k 1, EuclideanSpace.single l 1]|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ _k : Fin (m + 2 + 1), ∑ _l : Fin (m + 2 + 1), (κ * w) ^ 2 * K :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left ((h2 k l).1 _ (hmem x hx)) (by positivity)
      _ = ((m + 3) * (κ * w)) ^ 2 * K := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ P ^ 3 * K := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hP23) hK
          exact pow_le_pow_left₀ (by positivity) (by rw [hP_def]; nlinarith) 2
  · -- Hölder quotients.
    rw [hD2 x hx i j, hD2 x' hx' i j, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    set y := V x
    set y' := V x'
    have hmin : min (δ x) (δ x') ≤ κ * min (δ' y) (δ' y') := by
      rw [mul_min_of_nonneg _ _ hκ]
      exact min_le_min (hδ x hx) (hδ x' hx')
    have hα0 : (0 : ℝ) ≤ α := α.coe_nonneg
    have hpow : min (δ x) (δ x') ^ (2 + (α : ℝ)) ≤
        κ ^ (2 + (α : ℝ)) * min (δ' y) (δ' y') ^ (2 + (α : ℝ)) := by
      rw [← Real.mul_rpow hκ (le_min (hδ'0 _) (hδ'0 _))]
      exact Real.rpow_le_rpow (le_min (hδ0 _) (hδ0 _)) hmin (by positivity)
    have hdist : dist y y' ^ (α : ℝ) ≤ w ^ (α : ℝ) * dist x x' ^ (α : ℝ) := by
      rw [← Real.mul_rpow hw dist_nonneg]
      refine Real.rpow_le_rpow dist_nonneg ?_ hα0
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact h.normV _
    have hkey : w ^ 2 * κ ^ (2 + (α : ℝ)) * w ^ (α : ℝ) ≤ (1 + κ * w) ^ 3 := by
      rw [Real.rpow_add' hκ (by positivity), Real.rpow_two]
      have h1 : (κ * w) ^ (α : ℝ) ≤ 1 + κ * w := rpow_le_one_add hκw (by exact_mod_cast hα1)
      rw [Real.mul_rpow hκ hw] at h1
      calc w ^ 2 * (κ ^ 2 * κ ^ (α : ℝ)) * w ^ (α : ℝ) = (κ * w) ^ 2 *
            (κ ^ (α : ℝ) * w ^ (α : ℝ)) := by ring
        _ ≤ (κ * w) ^ 2 * (1 + κ * w) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (1 + κ * w) ^ 3 := by nlinarith
    have hm3' : ((m : ℝ) + 3) ^ 2 ≤ ((m : ℝ) + 3) ^ 3 := by nlinarith
    calc min (δ x) (δ x') ^ (2 + (α : ℝ)) * |∑ k, ∑ l, V (EuclideanSpace.single i 1) k *
          V (EuclideanSpace.single j 1) l *
            (iteratedFDeriv ℝ 2 (u ∘ G) y ![EuclideanSpace.single k 1, EuclideanSpace.single l 1]
            - iteratedFDeriv ℝ 2 (u ∘ G) y'
              ![EuclideanSpace.single k 1, EuclideanSpace.single l 1])|
        ≤ (κ ^ (2 + (α : ℝ)) * min (δ' y) (δ' y') ^ (2 + (α : ℝ))) *
          ∑ k, ∑ l, w * w *
            |iteratedFDeriv ℝ 2 (u ∘ G) y ![EuclideanSpace.single k 1, EuclideanSpace.single l 1]
            - iteratedFDeriv ℝ 2 (u ∘ G) y'
              ![EuclideanSpace.single k 1, EuclideanSpace.single l 1]| := by
          refine mul_le_mul hpow
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)))
            (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg hκ _)
              (Real.rpow_nonneg (le_min (hδ'0 _) (hδ'0 _)) _))
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hcoef i k) (hcoef j l) (abs_nonneg _) hw)
            (abs_nonneg _)
      _ = ∑ k, ∑ l, w ^ 2 * κ ^ (2 + (α : ℝ)) * (min (δ' y) (δ' y') ^ (2 + (α : ℝ)) *
            |iteratedFDeriv ℝ 2 (u ∘ G) y ![EuclideanSpace.single k 1, EuclideanSpace.single l 1]
            - iteratedFDeriv ℝ 2 (u ∘ G) y'
              ![EuclideanSpace.single k 1, EuclideanSpace.single l 1]|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ _k : Fin (m + 2 + 1), ∑ _l : Fin (m + 2 + 1),
            w ^ 2 * κ ^ (2 + (α : ℝ)) * (K * (w ^ (α : ℝ) * dist x x' ^ (α : ℝ))) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left (((h2 k l).2 _ (hmem x hx) _ (hmem x' hx')).trans
              (mul_le_mul_of_nonneg_left hdist hK)) (by positivity)
      _ = ((m : ℝ) + 3) ^ 2 * (w ^ 2 * κ ^ (2 + (α : ℝ)) * w ^ (α : ℝ)) * K *
            dist x x' ^ (α : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ ((m : ℝ) + 3) ^ 3 * (1 + κ * w) ^ 3 * K * dist x x' ^ (α : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hm3' hkey (by positivity) (by positivity)) hK) (by positivity)
      _ = P ^ 3 * K * dist x x' ^ (α : ℝ) := by rw [hP_def]; ring

end ReactionDiffusionLib.ObliqueProblem.Lemma628

end
