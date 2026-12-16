/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors: `holderOnWith_iteratedFDeriv_two_comp'`
is adapted from PaperLib (PaperLib/Analysis/EllipticPDE/BoundaryFlattening.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.EllipticPDE.DomainInterpolation
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Hölder bound for the second derivative of a composition between different spaces

For `g : F → ℝ` and `f : E → F`, the second derivative of `g ∘ f` is
`D²g(f x)(Df ·, Df ·) + Dg(f x)(D²f ·)` (`TauCeti.fderiv_fderiv_comp_apply`), and its
`α`-Hölder constant on a set is controlled by the bounds and Hölder constants of the first two
derivatives of `g` along `f` and of `f` (`holderOnWith_iteratedFDeriv_two_comp'`). This is
`ReactionDiffusionLib.ObliqueProblem.Thm630.holderOnWith_iteratedFDeriv_two_comp` with the
target space of `f` no longer equal to its source.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.NormalLift

open Set Metric TauCeti.PDE
open scoped NNReal

/-- `α`-Hölder bound for `iteratedFDeriv ℝ 2 (g ∘ f)`, `f : E → F`, from pointwise and `α`-Hölder
controls on the first and second derivatives of `g` and `f`. -/
theorem holderOnWith_iteratedFDeriv_two_comp' {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → ℝ} {f : E → F}
    {s : Set E} {t : Set F} {α : ℝ≥0}
    {Mg1 Mg2 Kg1 Kg2 Mf1 Mf2 Kf1 Kf2 : ℝ}
    (hMg1 : 0 ≤ Mg1) (hMg2 : 0 ≤ Mg2) (hKg1 : 0 ≤ Kg1) (hKg2 : 0 ≤ Kg2)
    (hMf1 : 0 ≤ Mf1) (hMf2 : 0 ≤ Mf2) (hKf1 : 0 ≤ Kf1) (hKf2 : 0 ≤ Kf2)
    (hst : MapsTo f s t)
    (hcd : ∀ x ∈ s, ContDiffAt ℝ 2 g (f x) ∧ ContDiffAt ℝ 2 f x)
    (hg_b : ∀ y ∈ t, ‖fderiv ℝ g y‖ ≤ Mg1 ∧ ‖iteratedFDeriv ℝ 2 g y‖ ≤ Mg2)
    (hg1_h : HolderOnWith Kg1.toNNReal α (fun x => fderiv ℝ g (f x)) s)
    (hg2_h : HolderOnWith Kg2.toNNReal α (fun x => iteratedFDeriv ℝ 2 g (f x)) s)
    (hf_b : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ Mf1 ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ Mf2)
    (hf1_h : HolderOnWith Kf1.toNNReal α (fderiv ℝ f) s)
    (hf2_h : HolderOnWith Kf2.toNNReal α (iteratedFDeriv ℝ 2 f) s) :
    HolderOnWith
      (Kg2 * Mf1 ^ 2 + 2 * Mg2 * Mf1 * Kf1 + Kg1 * Mf2 + Mg1 * Kf2).toNNReal
      α (iteratedFDeriv ℝ 2 (g ∘ f)) s := by
  let Ctot : ℝ := Kg2 * Mf1 ^ 2 + 2 * Mg2 * Mf1 * Kf1 + Kg1 * Mf2 + Mg1 * Kf2
  refine HolderOnWith.of_dist_le fun x₁ hx₁ x₂ hx₂ => ?_
  rw [dist_eq_norm, ← TauCeti.norm_fderiv_fderiv_sub, Real.coe_toNNReal _ (by positivity)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u₁ => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u₂ => ?_
  rw [sub_apply, sub_apply, TauCeti.fderiv_fderiv_comp_apply (hcd x₁ hx₁).1 (hcd x₁ hx₁).2,
    TauCeti.fderiv_fderiv_comp_apply (hcd x₂ hx₂).1 (hcd x₂ hx₂).2, Real.norm_eq_abs]
  have hd_g1 : ‖fderiv ℝ g (f x₁) - fderiv ℝ g (f x₂)‖ ≤ Kg1 * dist x₁ x₂ ^ (α : ℝ) := by
    simpa [dist_eq_norm, Real.coe_toNNReal _ hKg1] using hg1_h.dist_le hx₁ hx₂
  have hd_g2 : ‖fderiv ℝ (fderiv ℝ g) (f x₁) - fderiv ℝ (fderiv ℝ g) (f x₂)‖ ≤
      Kg2 * dist x₁ x₂ ^ (α : ℝ) := by
    have h := hg2_h.dist_le hx₁ hx₂
    rw [dist_eq_norm, ← TauCeti.norm_fderiv_fderiv_sub, Real.coe_toNNReal _ hKg2] at h
    exact h
  have hd_f1 : ‖fderiv ℝ f x₁ - fderiv ℝ f x₂‖ ≤ Kf1 * dist x₁ x₂ ^ (α : ℝ) := by
    simpa [dist_eq_norm, Real.coe_toNNReal _ hKf1] using hf1_h.dist_le hx₁ hx₂
  have hd_f2 : ‖fderiv ℝ (fderiv ℝ f) x₁ - fderiv ℝ (fderiv ℝ f) x₂‖ ≤
      Kf2 * dist x₁ x₂ ^ (α : ℝ) := by
    have h := hf2_h.dist_le hx₁ hx₂
    rw [dist_eq_norm, ← TauCeti.norm_fderiv_fderiv_sub, Real.coe_toNNReal _ hKf2] at h
    exact h
  have hbilin : ∀ (B : F →L[ℝ] F →L[ℝ] ℝ) (a b : F), |B a b| ≤ ‖B‖ * ‖a‖ * ‖b‖ := fun B a b => by
    have h1 := (B a).le_opNorm b
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (B.le_opNorm a) (norm_nonneg b))
  have hbilinE : ∀ (B : E →L[ℝ] E →L[ℝ] F) (a b : E), ‖B a b‖ ≤ ‖B‖ * ‖a‖ * ‖b‖ := fun B a b =>
    ((B a).le_opNorm b).trans (mul_le_mul_of_nonneg_right (B.le_opNorm a) (norm_nonneg b))
  have hsplit1 :
      fderiv ℝ (fderiv ℝ g) (f x₁) (fderiv ℝ f x₁ u₁) (fderiv ℝ f x₁ u₂) -
      fderiv ℝ (fderiv ℝ g) (f x₂) (fderiv ℝ f x₂ u₁) (fderiv ℝ f x₂ u₂) =
      (fderiv ℝ (fderiv ℝ g) (f x₁) - fderiv ℝ (fderiv ℝ g) (f x₂))
        (fderiv ℝ f x₁ u₁) (fderiv ℝ f x₁ u₂) +
      fderiv ℝ (fderiv ℝ g) (f x₂) ((fderiv ℝ f x₁ - fderiv ℝ f x₂) u₁) (fderiv ℝ f x₁ u₂) +
      fderiv ℝ (fderiv ℝ g) (f x₂) (fderiv ℝ f x₂ u₁) ((fderiv ℝ f x₁ - fderiv ℝ f x₂) u₂) := by
    simp only [sub_apply, map_sub]
    ring
  have hsplit2 :
      fderiv ℝ g (f x₁) (fderiv ℝ (fderiv ℝ f) x₁ u₁ u₂) -
      fderiv ℝ g (f x₂) (fderiv ℝ (fderiv ℝ f) x₂ u₁ u₂) =
      (fderiv ℝ g (f x₁) - fderiv ℝ g (f x₂)) (fderiv ℝ (fderiv ℝ f) x₁ u₁ u₂) +
      fderiv ℝ g (f x₂) ((fderiv ℝ (fderiv ℝ f) x₁ - fderiv ℝ (fderiv ℝ f) x₂) u₁ u₂) := by
    simp only [sub_apply, map_sub]
    ring
  have hbf1x1 : ‖fderiv ℝ f x₁ u₁‖ ≤ Mf1 * ‖u₁‖ :=
    ((fderiv ℝ f x₁).le_opNorm u₁).trans
      (mul_le_mul_of_nonneg_right (hf_b x₁ hx₁).1 (norm_nonneg _))
  have hbf1x1' : ‖fderiv ℝ f x₁ u₂‖ ≤ Mf1 * ‖u₂‖ :=
    ((fderiv ℝ f x₁).le_opNorm u₂).trans
      (mul_le_mul_of_nonneg_right (hf_b x₁ hx₁).1 (norm_nonneg _))
  have hbf1x2 : ‖fderiv ℝ f x₂ u₁‖ ≤ Mf1 * ‖u₁‖ :=
    ((fderiv ℝ f x₂).le_opNorm u₁).trans
      (mul_le_mul_of_nonneg_right (hf_b x₂ hx₂).1 (norm_nonneg _))
  have hdg2x2 : ‖fderiv ℝ (fderiv ℝ g) (f x₂)‖ ≤ Mg2 := by
    rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]
    exact (hg_b (f x₂) (hst hx₂)).2
  have hdf1u1 : ‖(fderiv ℝ f x₁ - fderiv ℝ f x₂) u₁‖ ≤ Kf1 * dist x₁ x₂ ^ (α : ℝ) * ‖u₁‖ :=
    ((fderiv ℝ f x₁ - fderiv ℝ f x₂).le_opNorm u₁).trans
      (mul_le_mul_of_nonneg_right hd_f1 (norm_nonneg _))
  have hdf1u2 : ‖(fderiv ℝ f x₁ - fderiv ℝ f x₂) u₂‖ ≤ Kf1 * dist x₁ x₂ ^ (α : ℝ) * ‖u₂‖ :=
    ((fderiv ℝ f x₁ - fderiv ℝ f x₂).le_opNorm u₂).trans
      (mul_le_mul_of_nonneg_right hd_f1 (norm_nonneg _))
  have hA1 : |(fderiv ℝ (fderiv ℝ g) (f x₁) - fderiv ℝ (fderiv ℝ g) (f x₂))
      (fderiv ℝ f x₁ u₁) (fderiv ℝ f x₁ u₂)| ≤
      Kg2 * Mf1 ^ 2 * dist x₁ x₂ ^ (α : ℝ) * ‖u₁‖ * ‖u₂‖ :=
    (hbilin _ _ _).trans <|
      (mul_le_mul (mul_le_mul hd_g2 hbf1x1 (norm_nonneg _) (by positivity))
        hbf1x1' (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hA2 : |fderiv ℝ (fderiv ℝ g) (f x₂) ((fderiv ℝ f x₁ - fderiv ℝ f x₂) u₁)
      (fderiv ℝ f x₁ u₂)| ≤ Mg2 * Mf1 * Kf1 * dist x₁ x₂ ^ (α : ℝ) * ‖u₁‖ * ‖u₂‖ :=
    (hbilin _ _ _).trans <|
      (mul_le_mul (mul_le_mul hdg2x2 hdf1u1 (norm_nonneg _) hMg2)
        hbf1x1' (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hA3 : |fderiv ℝ (fderiv ℝ g) (f x₂) (fderiv ℝ f x₂ u₁)
      ((fderiv ℝ f x₁ - fderiv ℝ f x₂) u₂)| ≤
      Mg2 * Mf1 * Kf1 * dist x₁ x₂ ^ (α : ℝ) * ‖u₁‖ * ‖u₂‖ :=
    (hbilin _ _ _).trans <|
      (mul_le_mul (mul_le_mul hdg2x2 hbf1x2 (norm_nonneg _) hMg2)
        hdf1u2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hB1 : |(fderiv ℝ g (f x₁) - fderiv ℝ g (f x₂)) (fderiv ℝ (fderiv ℝ f) x₁ u₁ u₂)| ≤
      Kg1 * Mf2 * dist x₁ x₂ ^ (α : ℝ) * ‖u₁‖ * ‖u₂‖ := by
    have h1 := (fderiv ℝ g (f x₁) - fderiv ℝ g (f x₂)).le_opNorm (fderiv ℝ (fderiv ℝ f) x₁ u₁ u₂)
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖fderiv ℝ (fderiv ℝ f) x₁ u₁ u₂‖ ≤ Mf2 * ‖u₁‖ * ‖u₂‖ :=
      (hbilinE _ _ _).trans <| by
        rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]
        have := (hf_b x₁ hx₁).2
        gcongr
    exact (h1.trans (mul_le_mul hd_g1 h2 (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hB2 : |fderiv ℝ g (f x₂) ((fderiv ℝ (fderiv ℝ f) x₁ - fderiv ℝ (fderiv ℝ f) x₂) u₁ u₂)| ≤
      Mg1 * Kf2 * dist x₁ x₂ ^ (α : ℝ) * ‖u₁‖ * ‖u₂‖ := by
    have h1 := (fderiv ℝ g (f x₂)).le_opNorm
      ((fderiv ℝ (fderiv ℝ f) x₁ - fderiv ℝ (fderiv ℝ f) x₂) u₁ u₂)
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖(fderiv ℝ (fderiv ℝ f) x₁ - fderiv ℝ (fderiv ℝ f) x₂) u₁ u₂‖ ≤
        Kf2 * dist x₁ x₂ ^ (α : ℝ) * ‖u₁‖ * ‖u₂‖ :=
      (hbilinE _ _ _).trans (by gcongr)
    exact (h1.trans (mul_le_mul (hg_b (f x₂) (hst hx₂)).1 h2 (norm_nonneg _) hMg1)).trans_eq
      (by ring)
  have htot :
      fderiv ℝ (fderiv ℝ g) (f x₁) (fderiv ℝ f x₁ u₁) (fderiv ℝ f x₁ u₂) +
        fderiv ℝ g (f x₁) (fderiv ℝ (fderiv ℝ f) x₁ u₁ u₂) -
      (fderiv ℝ (fderiv ℝ g) (f x₂) (fderiv ℝ f x₂ u₁) (fderiv ℝ f x₂ u₂) +
        fderiv ℝ g (f x₂) (fderiv ℝ (fderiv ℝ f) x₂ u₁ u₂)) =
      (fderiv ℝ (fderiv ℝ g) (f x₁) (fderiv ℝ f x₁ u₁) (fderiv ℝ f x₁ u₂) -
        fderiv ℝ (fderiv ℝ g) (f x₂) (fderiv ℝ f x₂ u₁) (fderiv ℝ f x₂ u₂)) +
      (fderiv ℝ g (f x₁) (fderiv ℝ (fderiv ℝ f) x₁ u₁ u₂) -
        fderiv ℝ g (f x₂) (fderiv ℝ (fderiv ℝ f) x₂ u₁ u₂)) := by ring
  rw [htot]
  calc |(fderiv ℝ (fderiv ℝ g) (f x₁) (fderiv ℝ f x₁ u₁) (fderiv ℝ f x₁ u₂) -
          fderiv ℝ (fderiv ℝ g) (f x₂) (fderiv ℝ f x₂ u₁) (fderiv ℝ f x₂ u₂)) +
        (fderiv ℝ g (f x₁) (fderiv ℝ (fderiv ℝ f) x₁ u₁ u₂) -
          fderiv ℝ g (f x₂) (fderiv ℝ (fderiv ℝ f) x₂ u₁ u₂))|
      ≤ |fderiv ℝ (fderiv ℝ g) (f x₁) (fderiv ℝ f x₁ u₁) (fderiv ℝ f x₁ u₂) -
          fderiv ℝ (fderiv ℝ g) (f x₂) (fderiv ℝ f x₂ u₁) (fderiv ℝ f x₂ u₂)| +
        |fderiv ℝ g (f x₁) (fderiv ℝ (fderiv ℝ f) x₁ u₁ u₂) -
          fderiv ℝ g (f x₂) (fderiv ℝ (fderiv ℝ f) x₂ u₁ u₂)| := abs_add_le _ _
    _ ≤ (Kg2 * Mf1 ^ 2 * dist x₁ x₂ ^ (α : ℝ) * ‖u₁‖ * ‖u₂‖ +
          Mg2 * Mf1 * Kf1 * dist x₁ x₂ ^ (α : ℝ) * ‖u₁‖ * ‖u₂‖ +
          Mg2 * Mf1 * Kf1 * dist x₁ x₂ ^ (α : ℝ) * ‖u₁‖ * ‖u₂‖) +
        (Kg1 * Mf2 * dist x₁ x₂ ^ (α : ℝ) * ‖u₁‖ * ‖u₂‖ +
          Mg1 * Kf2 * dist x₁ x₂ ^ (α : ℝ) * ‖u₁‖ * ‖u₂‖) := by
        rw [hsplit1, hsplit2]
        refine add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add hA1 hA2)) hA3)) ((abs_add_le _ _).trans (add_le_add hB1 hB2))
    _ = Ctot * dist x₁ x₂ ^ (α : ℝ) * ‖u₁‖ * ‖u₂‖ := by dsimp [Ctot]; ring


end ReactionDiffusionLib.ObliqueProblem.NormalLift

end
