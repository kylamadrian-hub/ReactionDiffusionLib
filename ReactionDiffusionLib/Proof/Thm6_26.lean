/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
import ReactionDiffusionLib.ObliqueProblem.Internal.Thm626.Regularity

/-!
# Provider of Gilbarg–Trudinger, Theorem 6.26

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_26`; it exports
`ReactionDiffusionLib.Proof.gt_thm_6_26` with exactly the type of that statement.

The proof assembles the internal results of `ReactionDiffusionLib.ObliqueProblem.Thm626`:
the weighted estimate on `B_R(x₀)⁺` for a general `b`
(`exists_weighted_estimate_of_pos`, operator norms) and the regularity statement
(`exists_holderOnWith_iteratedFDeriv_two`). The coordinate bounds on `Dφ` of the statement give
operator-norm bounds with a factor `m`, and the coordinate derivatives of `u` in the conclusion
are bounded by the operator norms.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Metric ReactionDiffusionLib.ObliqueProblem.Thm626
open scoped NNReal

/-- A coordinate second derivative is bounded by the operator norm. -/
private theorem abs_apply_single_single_le {m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ)
    (i j : Fin (m + 1)) :
    |A ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ ‖A‖ := by
  have h := A.le_opNorm ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  simpa [Fin.prod_univ_two] using h

/-- A coordinate derivative is bounded by the operator norm. -/
private theorem abs_apply_single_le {m : ℕ} (L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (i : Fin (m + 1)) : |L (EuclideanSpace.single i 1)| ≤ ‖L‖ := by
  have h := L.le_opNorm (EuclideanSpace.single i 1)
  simpa using h

/-- **Gilbarg–Trudinger, Theorem 6.26** (provider). -/
theorem gt_thm_6_26
    {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {θ : ℝ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R a : ℝ} {b : EuclideanSpace ℝ (Fin (m + 1))}
        {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
        {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ},
        let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
          fun x' ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)
        let B₁ : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
          Metric.ball x₀ R ∩ {x | 0 < x (Fin.last m)}
        let B₂ : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
          Metric.ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}
        let T : Set (EuclideanSpace ℝ (Fin m)) := ι ⁻¹' Metric.ball x₀ (2 * R)
        0 ≤ x₀ (Fin.last m) → 0 < R →
        a ≤ 0 → 0 < b (Fin.last m) → b (Fin.last m) / ‖b‖ = θ →
        ContDiffOn ℝ 2 u B₂ → ContinuousOn u (B₂ ∪ ι '' T) →
        ContinuousOn Du (B₂ ∪ ι '' T) → EqOn Du (fderiv ℝ u) B₂ →
        (∀ x ∈ B₂, ∑ i, iteratedFDeriv ℝ 2 u x
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = f x) →
        (∃ K : ℝ≥0, HolderOnWith K α f B₂) →
        ContDiffOn ℝ 1 φ T →
        (∀ K ⊆ T, IsCompact K → ∃ K_φ : ℝ≥0, HolderOnWith K_φ α (fderiv ℝ φ) K) →
        (∀ x' ∈ T, a * u (ι x') + Du (ι x') b = φ x') →
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) B₁) ∧
          ∀ M₀ Mφ Mf : ℝ, 0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
            (∀ x ∈ B₂, |u x| ≤ M₀) →
            (∀ x' ∈ T, |φ x'| ≤ Mφ) →
            (∀ j, (∀ x' ∈ T, R * |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
              ∀ x' ∈ T, ∀ y' ∈ T,
                R ^ (1 + (α : ℝ)) * |fderiv ℝ φ x' (EuclideanSpace.single j 1)
                    - fderiv ℝ φ y' (EuclideanSpace.single j 1)| ≤
                  Mφ * dist x' y' ^ (α : ℝ)) →
            (∀ x ∈ B₂, |f x| ≤ Mf) →
            (∀ x ∈ B₂, ∀ y ∈ B₂, R ^ (α : ℝ) * |f x - f y| ≤ Mf * dist x y ^ (α : ℝ)) →
            (∀ i, ∀ x ∈ B₁, R * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤
                C * (M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf)) ∧
              ∀ i j,
                (∀ x ∈ B₁, R ^ 2 * |iteratedFDeriv ℝ 2 u x
                    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                  C * (M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf)) ∧
                ∀ x ∈ B₁, ∀ y ∈ B₁,
                  R ^ (2 + (α : ℝ)) *
                      |iteratedFDeriv ℝ 2 u x
                          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
                        - iteratedFDeriv ℝ 2 u y
                          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                    C * (M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf) * dist x y ^ (α : ℝ) := by
  by_cases hθ : 0 < θ
  swap
  · -- `θ = bₙ / |b| > 0` whenever `bₙ > 0`, so the hypotheses are inconsistent.
    refine ⟨1, one_pos, ?_⟩
    intro x₀ R a b u f φ Du ι B₁ B₂ T hx₀ hR ha hbn hθb
    exfalso
    have hb : 0 < ‖b‖ := (abs_pos.2 hbn.ne').trans_le (by
      simpa using PiLp.norm_apply_le b (Fin.last m))
    exact hθ (hθb ▸ div_pos hbn hb)
  obtain ⟨C, hC, hW⟩ := exists_weighted_estimate_of_pos m hα hα1 hθ
  refine ⟨(m + 1) * C + 1, by positivity, ?_⟩
  intro x₀ R a b u f φ Du ι B₁ B₂ T hx₀ hR ha hbn hθb hu hucont hDucont hDu hΔ hfH hφ hφH hbc
  have hκb : θ ≤ b (Fin.last m) / ‖b‖ := hθb.ge
  have hsub : ball x₀ (2 * R) ∩ {x | 0 ≤ x (Fin.last m)} ⊆ B₂ ∪ ι '' T := by
    intro x hx
    rcases (show (0 : ℝ) ≤ x (Fin.last m) from hx.2).lt_or_eq with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · refine Or.inr ⟨flatProj m x, ?_, flatEmb_flatProj h.symm⟩
      change flatEmb m (flatProj m x) ∈ ball x₀ (2 * R)
      rw [flatEmb_flatProj h.symm]
      exact hx.1
  have hucont' := hucont.mono hsub
  have hDucont' := hDucont.mono hsub
  have hφ' : ContDiffOn ℝ 1 φ (flatEmb m ⁻¹' ball x₀ (2 * R)) := hφ
  have hφH' : ∀ K ⊆ flatEmb m ⁻¹' ball x₀ (2 * R), IsCompact K →
      ∃ K_φ : ℝ≥0, HolderOnWith K_φ α (fderiv ℝ φ) K := hφH
  have hbc' : ∀ x' ∈ flatEmb m ⁻¹' ball x₀ (2 * R),
      a * u (flatEmb m x') + Du (flatEmb m x') b = φ x' := hbc
  refine ⟨exists_holderOnWith_iteratedFDeriv_two m hα hα1 hθ hR ha hbn hκb hu hucont' hDucont'
    hDu hΔ hfH hφ' hφH' hbc', ?_⟩
  intro M₀ Mφ Mf hM₀ hMφ hMf hu0 hφ0 hφ1 hf0 hfα
  -- Operator-norm bounds for `Dφ` from the coordinate bounds.
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hφ0' : ∀ x' ∈ flatEmb m ⁻¹' ball x₀ (2 * R), |φ x'| ≤ (m + 1) * Mφ := fun x' hx' ↦
    (hφ0 x' hx').trans (by nlinarith)
  have hφ1' : ∀ x' ∈ flatEmb m ⁻¹' ball x₀ (2 * R), R * ‖fderiv ℝ φ x'‖ ≤ (m + 1) * Mφ := by
    intro x' hx'
    calc R * ‖fderiv ℝ φ x'‖
        ≤ R * ∑ j, |fderiv ℝ φ x' (EuclideanSpace.single j 1)| :=
          mul_le_mul_of_nonneg_left (norm_le_sum_abs_apply_single _) hR.le
      _ = ∑ j, R * |fderiv ℝ φ x' (EuclideanSpace.single j 1)| := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin m, Mφ := Finset.sum_le_sum fun j _ ↦ (hφ1 j).1 x' hx'
      _ = m * Mφ := by simp
      _ ≤ (m + 1) * Mφ := by nlinarith
  have hφα' : ∀ x' ∈ flatEmb m ⁻¹' ball x₀ (2 * R), ∀ y' ∈ flatEmb m ⁻¹' ball x₀ (2 * R),
      R ^ (1 + (α : ℝ)) * ‖fderiv ℝ φ x' - fderiv ℝ φ y'‖ ≤
        (m + 1) * Mφ * dist x' y' ^ (α : ℝ) := by
    intro x' hx' y' hy'
    have hd : 0 ≤ dist x' y' ^ (α : ℝ) := by positivity
    calc R ^ (1 + (α : ℝ)) * ‖fderiv ℝ φ x' - fderiv ℝ φ y'‖
        ≤ R ^ (1 + (α : ℝ)) * ∑ j, |(fderiv ℝ φ x' - fderiv ℝ φ y')
            (EuclideanSpace.single j 1)| :=
          mul_le_mul_of_nonneg_left (norm_le_sum_abs_apply_single _)
            (Real.rpow_nonneg hR.le _)
      _ = ∑ j, R ^ (1 + (α : ℝ)) * |fderiv ℝ φ x' (EuclideanSpace.single j 1)
            - fderiv ℝ φ y' (EuclideanSpace.single j 1)| := by
          rw [Finset.mul_sum]; rfl
      _ ≤ ∑ _j : Fin m, Mφ * dist x' y' ^ (α : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ (hφ1 j).2 x' hx' y' hy'
      _ = m * (Mφ * dist x' y' ^ (α : ℝ)) := by simp
      _ ≤ (m + 1) * Mφ * dist x' y' ^ (α : ℝ) := by nlinarith [mul_nonneg hMφ hd]
  obtain ⟨hW1, hW2⟩ := hW (Mφ := (m + 1) * Mφ) hR ha hbn hκb hM₀ (by positivity) hMf hu
    hucont' hDucont' hDu hΔ hu0 hf0 hfα hφ' hφ0' hφ1' hφα' hbc'
  -- Comparison of the right-hand sides.
  set Λ := M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hΛ' : M₀ + R * ((m + 1) * Mφ) / ‖b‖ + R ^ 2 * Mf ≤ (m + 1) * Λ := by
    have e : R * ((m + 1) * Mφ) / ‖b‖ = (m + 1) * (R * Mφ / ‖b‖) := by ring
    rw [e, hΛ]
    have h1 : 0 ≤ R * Mφ / ‖b‖ := by positivity
    nlinarith [mul_nonneg hm hM₀, mul_nonneg hm (mul_nonneg (sq_nonneg R) hMf)]
  have hCΛ : C * (M₀ + R * ((m + 1) * Mφ) / ‖b‖ + R ^ 2 * Mf) ≤ ((m + 1) * C + 1) * Λ := by
    calc C * (M₀ + R * ((m + 1) * Mφ) / ‖b‖ + R ^ 2 * Mf) ≤ C * ((m + 1) * Λ) :=
          mul_le_mul_of_nonneg_left hΛ' hC
      _ ≤ ((m + 1) * C + 1) * Λ := by nlinarith
  refine ⟨fun i x hx ↦ ?_, fun i j ↦ ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left (abs_apply_single_le _ i) hR.le).trans
      ((hW1 x hx).1.trans hCΛ)
  · exact (mul_le_mul_of_nonneg_left (abs_apply_single_single_le _ i j) (by positivity)).trans
      ((hW1 x hx).2.trans hCΛ)
  · have hd : 0 ≤ dist x y ^ (α : ℝ) := by positivity
    rw [← sub_apply (iteratedFDeriv ℝ 2 u x)]
    exact (mul_le_mul_of_nonneg_left (abs_apply_single_single_le _ i j)
      (Real.rpow_nonneg hR.le _)).trans ((hW2 x hx y hy).trans
        (mul_le_mul_of_nonneg_right hCΛ hd))

end ReactionDiffusionLib.Proof
