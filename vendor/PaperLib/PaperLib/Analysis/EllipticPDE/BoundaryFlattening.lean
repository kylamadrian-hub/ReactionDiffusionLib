/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.DomainInterpolation
public import PaperLib.Analysis.EllipticPDE.HalfSpaceSchauder
public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Topology.MetricSpace.Holder

/-!
# Boundary flattening pullback and finite boundary Schauder cover

This file pulls back a uniformly elliptic non-divergence operator `nonDivergenceOp a b c` under
centered `C^{2,α}` boundary-flattening charts (`DomainInterpolation`), applies the flat half-ball
variable-coefficient Schauder estimate (`HalfSpaceSchauder`), pushes the `C^{2,α}` Hessian bound
back to the original domain, and produces a finite open cover of `frontier Ω` with uniform
boundary Schauder estimates (`exists_finite_boundary_cover_schauder`).
-/

public section

noncomputable section

open Metric Set Filter Topology InnerProductSpace
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace TauCeti.PDE

/-! ### Private `C^{2,α}` composition and matrix pullback helpers -/

/-- `α`-Hölder bound for `iteratedFDeriv ℝ 2 (g ∘ f)` from pointwise and `α`-Hölder controls on
the first and second derivatives of `g` and `f`. -/
private theorem holderOnWith_iteratedFDeriv_two_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {f : E → E} {s t : Set E} {α : ℝ≥0}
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
  have hbilin : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (a b : E), |B a b| ≤ ‖B‖ * ‖a‖ * ‖b‖ := fun B a b => by
    have h1 := (B a).le_opNorm b
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (B.le_opNorm a) (norm_nonneg b))
  have hbilinE : ∀ (B : E →L[ℝ] E →L[ℝ] E) (a b : E), ‖B a b‖ ≤ ‖B‖ * ‖a‖ * ‖b‖ := fun B a b =>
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

/-- Uniform ellipticity, sup bound, and `α`-Hölder control for the pulled-back principal matrix
`ã y k l = ∑ i j, a (Ψ y) i j * (DΦ (Ψ y) eᵢ)_k * (DΦ (Ψ y) eⱼ)_l` on `HBR`. -/
private theorem pullback_matrix_props {m : ℕ} {α : ℝ≥0}
    {Ω W HBR : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {Φ Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam Lam M_coeff M_c dΦ_hol : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M_coeff) (hMc1 : 1 ≤ M_c)
    (hdΦ_nonneg : 0 ≤ dΦ_hol)
    (hΨ_maps_Ω : MapsTo Ψ HBR Ω) (hΨ_maps_W : MapsTo Ψ HBR W)
    (hΦ_b : ∀ x ∈ W, ‖fderiv ℝ Φ x‖ ≤ M_c)
    (hΨ_b : ∀ y ∈ HBR, ‖fderiv ℝ Ψ y‖ ≤ M_c)
    (hinv_d : ∀ y ∈ HBR, (fderiv ℝ Φ (Ψ y)).comp (fderiv ℝ Ψ y) = ContinuousLinearMap.id ℝ _)
    (hΨ_lip : LipschitzOnWith M_c.toNNReal Ψ HBR)
    (hDΦΨ_hol : HolderOnWith dΦ_hol.toNNReal α (fun y => fderiv ℝ Φ (Ψ y)) HBR)
    (hEll : UniformlyEllipticOn Ω a lam Lam)
    (ha : ∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal α (fun x => a x i j) Ω) :
    let aTilde : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      fun y k l => ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a (Ψ y) i j * (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single i 1)) k *
          (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single j 1)) l
    let Mα : ℝ := M_c ^ (α : ℝ)
    let L_entry : ℝ := M_coeff * dΦ_hol + M_coeff * Mα * M_c
    let L_pair : ℝ := M_coeff * M_c * dΦ_hol + L_entry * M_c
    let L' : ℝ := ((m : ℝ) + 1) ^ 2 * max (M_coeff * M_c ^ 2) L_pair
    UniformlyEllipticOn HBR aTilde (lam / M_c ^ 2) (Lam * M_c ^ 2) ∧
      ∀ k l, (∀ y ∈ HBR, |aTilde y k l| ≤ L') ∧
        HolderOnWith L'.toNNReal α (fun y => aTilde y k l) HBR := by
  intro aTilde Mα L_entry L_pair L'
  have hMc_pos : 0 < M_c := by linarith
  have hMc2 : 1 ≤ M_c ^ 2 := by nlinarith
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  have hlam'_pos : 0 < lam / M_c ^ 2 := by positivity
  have hlam'Lam' : lam / M_c ^ 2 ≤ Lam * M_c ^ 2 :=
    (div_le_self hlam.le hMc2).trans (hlamLam.trans (le_mul_of_one_le_right hLam_pos.le hMc2))
  have hMα_pos : 0 < Mα := by positivity
  have hL'_nonneg : 0 ≤ L' := by positivity
  refine ⟨uniformlyEllipticOn_iff.2 ⟨hlam'_pos, hlam'Lam', fun y hy => ?_⟩, fun k l => ?_⟩
  · let DΦy := fderiv ℝ Φ (Ψ y)
    let DΨy := fderiv ℝ Ψ y
    have hη_coord : ∀ (ξ : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)),
        (DΦy.adjoint ξ) i = ∑ k : Fin (m + 1), (DΦy (EuclideanSpace.single i 1)) k * ξ k :=
      fun ξ i => by
        have h1 : (DΦy.adjoint ξ) i = ⟪EuclideanSpace.single i 1, DΦy.adjoint ξ⟫_ℝ := by
          simp [EuclideanSpace.inner_single_left]
        rw [h1, ContinuousLinearMap.adjoint_inner_right]
        simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    have hbilin : ∀ ζ ξ : EuclideanSpace ℝ (Fin (m + 1)),
        ζ.ofLp ⬝ᵥ (aTilde y).mulVec ξ.ofLp =
          (DΦy.adjoint ζ).ofLp ⬝ᵥ (a (Ψ y)).mulVec (DΦy.adjoint ξ).ofLp := fun ζ ξ => by
      have h2 : ζ.ofLp ⬝ᵥ (aTilde y).mulVec ξ.ofLp =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (DΦy.adjoint ζ) i * (a (Ψ y) i j * (DΦy.adjoint ξ) j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, aTilde, Finset.sum_mul, hη_coord]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
      simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum] using h2
    have hη_le : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), ‖DΦy.adjoint ξ‖ ≤ M_c * ‖ξ‖ := fun ξ => by
      have h1 : ‖DΦy.adjoint‖ = ‖DΦy‖ :=
        LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint DΦy
      calc ‖DΦy.adjoint ξ‖ ≤ ‖DΦy.adjoint‖ * ‖ξ‖ := DΦy.adjoint.le_opNorm ξ
        _ = ‖DΦy‖ * ‖ξ‖ := by rw [h1]
        _ ≤ M_c * ‖ξ‖ := mul_le_mul_of_nonneg_right (hΦ_b (Ψ y) (hΨ_maps_W hy)) (norm_nonneg _)
    have hξ_le : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), ‖ξ‖ ≤ M_c * ‖DΦy.adjoint ξ‖ := fun ξ => by
      have hinv_adj : DΨy.adjoint (DΦy.adjoint ξ) = ξ := by
        refine ext_inner_right ℝ fun z => ?_
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.comp_apply, hinv_d y hy, ContinuousLinearMap.id_apply]
      have h1 : ‖DΨy.adjoint‖ = ‖DΨy‖ :=
        LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint DΨy
      calc ‖ξ‖ = ‖DΨy.adjoint (DΦy.adjoint ξ)‖ := by rw [hinv_adj]
        _ ≤ ‖DΨy.adjoint‖ * ‖DΦy.adjoint ξ‖ := DΨy.adjoint.le_opNorm _
        _ = ‖DΨy‖ * ‖DΦy.adjoint ξ‖ := by rw [h1]
        _ ≤ M_c * ‖DΦy.adjoint ξ‖ := mul_le_mul_of_nonneg_right (hΨ_b y hy) (norm_nonneg _)
    refine ⟨fun ξ => ?_, fun ζ ξ => ?_⟩
    · rw [Matrix.toQuadraticForm'_apply, hbilin ξ ξ, ← Matrix.toQuadraticForm'_apply]
      have hsq : ‖ξ‖ ^ 2 ≤ M_c ^ 2 * ‖DΦy.adjoint ξ‖ ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) (hξ_le ξ) 2
        rwa [mul_pow] at h
      have hdiv : ‖ξ‖ ^ 2 / M_c ^ 2 ≤ ‖DΦy.adjoint ξ‖ ^ 2 :=
        (div_le_iff₀ (by positivity)).2 (by linarith)
      calc lam / M_c ^ 2 * ‖ξ‖ ^ 2 = lam * (‖ξ‖ ^ 2 / M_c ^ 2) := by ring
        _ ≤ lam * ‖DΦy.adjoint ξ‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hlam.le
        _ ≤ (a (Ψ y)).toQuadraticForm' (DΦy.adjoint ξ) := hEll.lower_bound (hΨ_maps_Ω hy) _
    · rw [hbilin ζ ξ]
      calc |(DΦy.adjoint ζ).ofLp ⬝ᵥ (a (Ψ y)).mulVec (DΦy.adjoint ξ).ofLp|
          ≤ Lam * ‖DΦy.adjoint ζ‖ * ‖DΦy.adjoint ξ‖ := hEll.upper_bound (hΨ_maps_Ω hy) _ _
        _ ≤ Lam * (M_c * ‖ζ‖) * (M_c * ‖ξ‖) := by
            have h1 := hη_le ζ; have h2 := hη_le ξ; gcongr
        _ = Lam * M_c ^ 2 * ‖ζ‖ * ‖ξ‖ := by ring
  · have hcoord_b : ∀ i k', ∀ y ∈ HBR,
        |(fderiv ℝ Φ (Ψ y) (EuclideanSpace.single i 1)) k'| ≤ M_c := fun i k' y hy => by
      have h1 : |(fderiv ℝ Φ (Ψ y) (EuclideanSpace.single i 1)) k'| ≤
          ‖fderiv ℝ Φ (Ψ y) (EuclideanSpace.single i 1)‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single i 1)) k'
      have h2 := (fderiv ℝ Φ (Ψ y)).le_opNorm (EuclideanSpace.single i 1)
      simpa using h1.trans (h2.trans (by simpa using hΦ_b (Ψ y) (hΨ_maps_W hy)))
    have hcoord_h : ∀ i k',
        HolderOnWith dΦ_hol.toNNReal α
          (fun y => (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single i 1)) k') HBR := fun i k' => by
      refine HolderOnWith.of_dist_le fun y₁ hy₁ y₂ hy₂ => ?_
      rw [Real.dist_eq, Real.coe_toNNReal _ hdΦ_nonneg]
      have h1 : |(fderiv ℝ Φ (Ψ y₁) (EuclideanSpace.single i 1)) k' -
          (fderiv ℝ Φ (Ψ y₂) (EuclideanSpace.single i 1)) k'| ≤
          ‖fderiv ℝ Φ (Ψ y₁) - fderiv ℝ Φ (Ψ y₂)‖ := by
        have ha1 : |((fderiv ℝ Φ (Ψ y₁) - fderiv ℝ Φ (Ψ y₂)) (EuclideanSpace.single i 1)) k'| ≤
            ‖(fderiv ℝ Φ (Ψ y₁) - fderiv ℝ Φ (Ψ y₂)) (EuclideanSpace.single i 1)‖ := by
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le ((fderiv ℝ Φ (Ψ y₁) - fderiv ℝ Φ (Ψ y₂))
              (EuclideanSpace.single i 1)) k'
        have ha2 := (fderiv ℝ Φ (Ψ y₁) - fderiv ℝ Φ (Ψ y₂)).le_opNorm (EuclideanSpace.single i 1)
        simpa using ha1.trans ha2
      have h2 := hDΦΨ_hol.dist_le hy₁ hy₂
      rw [dist_eq_norm, Real.coe_toNNReal _ hdΦ_nonneg] at h2
      exact h1.trans h2
    have haΨ_h : ∀ i j, HolderOnWith (M_coeff * Mα).toNNReal α (fun y => a (Ψ y) i j) HBR :=
      fun i j => by
        have h := holderOnWith_comp_lipschitzOnWith (ha i j).2 hΨ_lip hΨ_maps_Ω
        refine h.mono_const ?_
        rw [← NNReal.coe_le_coe]
        push_cast
        rw [Real.coe_toNNReal _ hM, Real.coe_toNNReal _ hMc_pos.le,
          Real.coe_toNNReal _ (by positivity)]
    refine ⟨fun y hy => ?_, ?_⟩
    · calc |aTilde y k l|
          ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              |a (Ψ y) i j| * |(fderiv ℝ Φ (Ψ y) (EuclideanSpace.single i 1)) k| *
                |(fderiv ℝ Φ (Ψ y) (EuclideanSpace.single j 1)) l| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs
              (fun j => a (Ψ y) i j * (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single i 1)) k *
                (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single j 1)) l) Finset.univ
        _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), M_coeff * M_c * M_c := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul (mul_le_mul ((ha i j).1 _ (hΨ_maps_Ω hy)) (hcoord_b i k y hy)
              (abs_nonneg _) hM) (hcoord_b j l y hy) (abs_nonneg _) (by positivity)
        _ = ((m : ℝ) + 1) ^ 2 * (M_coeff * M_c ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
        _ ≤ L' := by dsimp [L']; gcongr; exact le_max_left _ _
    · have hterm_h : ∀ i j : Fin (m + 1), HolderOnWith L_pair.toNNReal α
          (fun y => a (Ψ y) i j * (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single i 1)) k *
            (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single j 1)) l) HBR := fun i j => by
        have h1 := holderOnWith_mul_of_le hM (by positivity) hMc_pos.le hdΦ_nonneg
          (fun y hy => (ha i j).1 _ (hΨ_maps_Ω hy)) (haΨ_h i j) (hcoord_b i k) (hcoord_h i k)
        have h1_b : ∀ y ∈ HBR,
            |a (Ψ y) i j * (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single i 1)) k| ≤ M_coeff * M_c :=
          fun y hy => by
            rw [abs_mul]
            exact mul_le_mul ((ha i j).1 _ (hΨ_maps_Ω hy)) (hcoord_b i k y hy) (abs_nonneg _) hM
        have h2 := holderOnWith_mul_of_le (by positivity) (by positivity) hMc_pos.le hdΦ_nonneg
          h1_b h1 (hcoord_b j l) (hcoord_h j l)
        exact h2
      have hsum_h := holderOnWith_sum_of_le (s := Finset.univ)
        (C := fun _ : Fin (m + 1) => ((m : ℝ) + 1) * L_pair) (fun _ _ => by positivity)
        fun i _ => by
          have hinner := holderOnWith_sum_of_le (s := Finset.univ)
            (C := fun _ : Fin (m + 1) => L_pair) (fun _ _ => by positivity) fun j _ => hterm_h i j
          refine hinner.mono_const ?_
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
            Real.coe_toNNReal _ (by positivity)]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; linarith
      refine hsum_h.mono_const ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ hL'_nonneg]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hle : ((m : ℝ) + 1) * (((m : ℝ) + 1) * L_pair) = ((m : ℝ) + 1) ^ 2 * L_pair := by ring
      rw [hle]
      dsimp only [L']
      gcongr
      exact le_max_right _ _

/-! ### Part C: Pullback PDE bounds, single-chart estimate, and finite boundary cover -/

/-- Expresses the pulled-back principal operator `∑ k l, ã_{kl} ∂_{kl}(w ∘ Ψ)` on
`halfSpace m ∩ ball 0 R` as `ℒw ∘ Ψ - lower` and bounds its sup norm and `α`-Hölder seminorm
by `C_rhs * (Mf + N)`. -/
private theorem pullback_pde_bounds
    {m : ℕ} {α : ℝ≥0} {Ω U W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {Φ Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {R M_c M_coeff Mf N : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M_coeff) (hMc1 : 1 ≤ M_c) (hMf : 0 ≤ Mf) (hN : 0 ≤ N)
    (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U) (hΨW : MapsTo Ψ (ball 0 R) W)
    (hL : ∀ ⦃x⦄, x ∈ W → Ψ (Φ x) = x) (hR_inv : ∀ ⦃y⦄, y ∈ ball 0 R → Φ (Ψ y) = y)
    (hΦcd : ContDiffOn ℝ 2 Φ U) (hΩ_iff : ∀ y ∈ ball 0 R, Ψ y ∈ Ω ↔ y ∈ halfSpace m)
    (hΦ_b : ∀ x ∈ W, ‖fderiv ℝ Φ x‖ ≤ M_c ∧ ‖iteratedFDeriv ℝ 2 Φ x‖ ≤ M_c)
    (hΨ_lip : LipschitzOnWith M_c.toNNReal Ψ (ball 0 R))
    (hΦ2_hol : HolderOnWith M_c.toNNReal α (iteratedFDeriv ℝ 2 Φ) W)
    (hDΦΨ_hol : HolderOnWith (M_c ^ 2 * (2 * R) ^ (1 - (α : ℝ))).toNNReal α
      (fun y => fderiv ℝ Φ (Ψ y)) (halfSpace m ∩ ball 0 R))
    (ha : ∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal α (fun x => a x i j) Ω)
    (hb : (∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω)
    (hc : (∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω)
    (hLw_b : ∀ x ∈ Ω, |nonDivergenceOp a b c w x| ≤ Mf)
    (hLw_hol : HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c w) Ω)
    (hv_cd : ContDiffOn ℝ 2 (w ∘ Ψ) (halfSpace m ∩ ball 0 R))
    (hv_b : ∀ y ∈ halfSpace m ∩ ball 0 R, |(w ∘ Ψ) y| ≤ 2 * M_c ^ 2 * N ∧
      ‖fderiv ℝ (w ∘ Ψ) y‖ ≤ 2 * M_c ^ 2 * N ∧
      ‖iteratedFDeriv ℝ 2 (w ∘ Ψ) y‖ ≤ 2 * M_c ^ 2 * N)
    (hv_hol0 : HolderOnWith (2 * M_c ^ 2 * N * (2 * R) ^ (1 - (α : ℝ))).toNNReal α
      (w ∘ Ψ) (halfSpace m ∩ ball 0 R))
    (hv_hol1 : HolderOnWith (2 * M_c ^ 2 * N * (2 * R) ^ (1 - (α : ℝ))).toNNReal α
      (fderiv ℝ (w ∘ Ψ)) (halfSpace m ∩ ball 0 R)) :
    let HBR : Set (EuclideanSpace ℝ (Fin (m + 1))) := halfSpace m ∩ ball 0 R
    let aTilde : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      fun y k l => ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a (Ψ y) i j * (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single i 1)) k *
          (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single j 1)) l
    let dR : ℝ := (2 * R) ^ (1 - (α : ℝ))
    let Mα : ℝ := M_c ^ (α : ℝ)
    let dΦ_hol : ℝ := M_c ^ 2 * dR
    let C_v : ℝ := 2 * M_c ^ 2
    let C_lo_sup : ℝ := ((m : ℝ) + 1) ^ 2 * M_coeff * (C_v * M_c) + C_v * (M_c * M_coeff) +
      M_coeff * C_v
    let C_lo_hol : ℝ :=
      ((m : ℝ) + 1) ^ 2 * (M_coeff * (C_v * (M_c * Mα) + (C_v * dR) * M_c) +
        (M_coeff * Mα) * (C_v * M_c)) +
      (C_v * (M_c * (M_coeff * Mα) + dΦ_hol * M_coeff) + (C_v * dR) * (M_c * M_coeff)) +
      (M_coeff * (C_v * dR) + (M_coeff * Mα) * C_v)
    let C_rhs : ℝ := max (1 + Mα) (C_lo_sup + C_lo_hol + C_v)
    (∀ y ∈ HBR,
      |∑ k : Fin (m + 1), ∑ l : Fin (m + 1), aTilde y k l *
        fderiv ℝ (fderiv ℝ (w ∘ Ψ)) y (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)| ≤
      C_rhs * (Mf + N)) ∧
    HolderOnWith (C_rhs * (Mf + N)).toNNReal α
      (fun y => ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), aTilde y k l *
        fderiv ℝ (fderiv ℝ (w ∘ Ψ)) y (EuclideanSpace.single k 1)
          (EuclideanSpace.single l 1)) HBR := by
  intro HBR aTilde dR Mα dΦ_hol C_v C_lo_sup C_lo_hol C_rhs
  have hMc_pos : 0 < M_c := by linarith
  have hdR_nonneg : 0 ≤ dR := by positivity
  have hMα_pos : 0 < Mα := by positivity
  have hCrhs_pos : 0 < C_rhs := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hHBR_open : IsOpen HBR := (isOpen_halfSpace m).inter isOpen_ball
  have hΨ_maps_Ω : MapsTo Ψ HBR Ω := fun y hy => (hΩ_iff y hy.2).2 hy.1
  have hΨ_maps_W : MapsTo Ψ HBR W := fun y hy => hΨW hy.2
  let v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := w ∘ Ψ
  let lower : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y =>
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a (Ψ y) i j *
      fderiv ℝ v y (fderiv ℝ (fderiv ℝ Φ) (Ψ y) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1))) +
    fderiv ℝ v y (fderiv ℝ Φ (Ψ y) (b (Ψ y))) +
    c (Ψ y) * v y
  have hLv_eq : ∀ y ∈ HBR,
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), aTilde y k l *
        fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) =
        nonDivergenceOp a b c w (Ψ y) - lower y := by
    intro y hy
    have hΨyW : Ψ y ∈ W := hΨ_maps_W hy
    have hev : w =ᶠ[𝓝 (Ψ y)] v ∘ Φ :=
      Filter.eventually_of_mem (hW.mem_nhds hΨyW) fun x hx => by
        simp only [Function.comp_apply, v, hL hx]
    have hcdv := hv_cd.contDiffAt (hHBR_open.mem_nhds hy)
    have hcdΦ := hΦcd.contDiffAt (hU.mem_nhds (hWU hΨyW))
    have hΦΨ : Φ (Ψ y) = y := hR_inv hy.2
    have hDw : fderiv ℝ w (Ψ y) = (fderiv ℝ v y).comp (fderiv ℝ Φ (Ψ y)) := by
      rw [hev.fderiv_eq]
      have h := fderiv_comp (Ψ y) (by rw [hΦΨ]; exact hcdv.differentiableAt (by norm_num))
        (hcdΦ.differentiableAt (by norm_num))
      simpa [hΦΨ] using h
    have hD2w : ∀ i j : Fin (m + 1),
        fderiv ℝ (fderiv ℝ w) (Ψ y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          (∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
            (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single i 1)) k *
              (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single j 1)) l *
              fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)) +
          fderiv ℝ v y (fderiv ℝ (fderiv ℝ Φ) (Ψ y) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) := fun i j => by
      have hgrad_ev : fderiv ℝ w =ᶠ[𝓝 (Ψ y)] fderiv ℝ (v ∘ Φ) :=
        hev.eventuallyEq_nhds.mono fun x hx => hx.fderiv_eq
      rw [hgrad_ev.fderiv_eq, TauCeti.fderiv_fderiv_comp_apply (by rwa [hΦΨ]) hcdΦ, hΦΨ]
      congr 1
      let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
      have hexp : ∀ p : EuclideanSpace ℝ (Fin (m + 1)),
          p = ∑ k : Fin (m + 1), p k • EuclideanSpace.single k 1 := fun p => by
        simpa [b0, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using
          (b0.sum_repr' p).symm
      conv_lhs =>
        rw [hexp (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single i 1)),
          hexp (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single j 1))]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hmain : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a (Ψ y) i j *
        fderiv ℝ (fderiv ℝ w) (Ψ y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (∑ k : Fin (m + 1), ∑ l : Fin (m + 1), aTilde y k l *
          fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)) +
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a (Ψ y) i j *
          fderiv ℝ v y (fderiv ℝ (fderiv ℝ Φ) (Ψ y) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) := by
      simp_rw [hD2w, mul_add, Finset.sum_add_distrib]
      congr 1
      simp only [aTilde, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [nonDivergenceOp_apply, hmain, hDw]
    simp only [lower, v, Function.comp_apply, ContinuousLinearMap.comp_apply]
    ring
  have haΨ_h : ∀ i j, HolderOnWith (M_coeff * Mα).toNNReal α (fun y => a (Ψ y) i j) HBR :=
    fun i j => by
      have h := holderOnWith_comp_lipschitzOnWith (ha i j).2 (hΨ_lip.mono inter_subset_right)
        hΨ_maps_Ω
      refine h.mono_const ?_
      rw [← NNReal.coe_le_coe]; push_cast
      rw [Real.coe_toNNReal _ hM, Real.coe_toNNReal _ hMc_pos.le,
        Real.coe_toNNReal _ (by positivity)]
  have hbΨ_h : HolderOnWith (M_coeff * Mα).toNNReal α (fun y => b (Ψ y)) HBR := by
    have h := holderOnWith_comp_lipschitzOnWith hb.2 (hΨ_lip.mono inter_subset_right) hΨ_maps_Ω
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe]; push_cast
    rw [Real.coe_toNNReal _ hM, Real.coe_toNNReal _ hMc_pos.le,
      Real.coe_toNNReal _ (by positivity)]
  have hcΨ_h : HolderOnWith (M_coeff * Mα).toNNReal α (fun y => c (Ψ y)) HBR := by
    have h := holderOnWith_comp_lipschitzOnWith hc.2 (hΨ_lip.mono inter_subset_right) hΨ_maps_Ω
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe]; push_cast
    rw [Real.coe_toNNReal _ hM, Real.coe_toNNReal _ hMc_pos.le,
      Real.coe_toNNReal _ (by positivity)]
  have hD2ΦΨ_h : HolderOnWith (M_c * Mα).toNNReal α
      (fun y => fderiv ℝ (fderiv ℝ Φ) (Ψ y)) HBR := by
    have h := holderOnWith_comp_lipschitzOnWith
      ((TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two Φ).2 hΦ2_hol)
      (hΨ_lip.mono inter_subset_right) hΨ_maps_W
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe]; push_cast
    rw [Real.coe_toNNReal _ hMc_pos.le, Real.coe_toNNReal _ (by positivity)]
  have hPhi2_vec_b : ∀ i j : Fin (m + 1), ∀ y ∈ HBR,
      ‖fderiv ℝ (fderiv ℝ Φ) (Ψ y) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)‖ ≤ M_c := fun i j y hy => by
    have h1 := ((fderiv ℝ (fderiv ℝ Φ) (Ψ y) (EuclideanSpace.single i 1)).le_opNorm
      (EuclideanSpace.single j 1)).trans (mul_le_mul_of_nonneg_right
        ((fderiv ℝ (fderiv ℝ Φ) (Ψ y)).le_opNorm (EuclideanSpace.single i 1)) (norm_nonneg _))
    rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two] at h1
    simpa using h1.trans (by simpa using (hΦ_b (Ψ y) (hΨ_maps_W hy)).2)
  have hPhi2_vec_h : ∀ i j : Fin (m + 1), HolderOnWith (M_c * Mα).toNNReal α
      (fun y => fderiv ℝ (fderiv ℝ Φ) (Ψ y) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) HBR := fun i j => by
    refine HolderOnWith.of_dist_le fun y₁ hy₁ y₂ hy₂ => ?_
    rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    have h1 : ‖fderiv ℝ (fderiv ℝ Φ) (Ψ y₁) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) -
        fderiv ℝ (fderiv ℝ Φ) (Ψ y₂) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)‖ ≤
        ‖fderiv ℝ (fderiv ℝ Φ) (Ψ y₁) - fderiv ℝ (fderiv ℝ Φ) (Ψ y₂)‖ := by
      have ha1 := (((fderiv ℝ (fderiv ℝ Φ) (Ψ y₁) - fderiv ℝ (fderiv ℝ Φ) (Ψ y₂))
        (EuclideanSpace.single i 1)).le_opNorm (EuclideanSpace.single j 1)).trans
          (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ Φ) (Ψ y₁) -
            fderiv ℝ (fderiv ℝ Φ) (Ψ y₂)).le_opNorm (EuclideanSpace.single i 1)) (norm_nonneg _))
      simpa [sub_apply] using ha1
    have h2 := hD2ΦΨ_h.dist_le hy₁ hy₂
    rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h2
    exact h1.trans h2
  have hDΦb_b : ∀ y ∈ HBR, ‖fderiv ℝ Φ (Ψ y) (b (Ψ y))‖ ≤ M_c * M_coeff := fun y hy =>
    ((fderiv ℝ Φ (Ψ y)).le_opNorm _).trans
      (mul_le_mul (hΦ_b (Ψ y) (hΨ_maps_W hy)).1 (hb.1 _ (hΨ_maps_Ω hy)) (norm_nonneg _) hMc_pos.le)
  have hDΦb_h : HolderOnWith (M_c * (M_coeff * Mα) + dΦ_hol * M_coeff).toNNReal α
      (fun y => fderiv ℝ Φ (Ψ y) (b (Ψ y))) HBR :=
    holderOnWith_clm_apply_of_le hMc_pos.le (by positivity) hM (by positivity)
      (fun y hy => (hΦ_b (Ψ y) (hΨ_maps_W hy)).1) hDΦΨ_hol
      (fun y hy => hb.1 _ (hΨ_maps_Ω hy)) hbΨ_h
  have hlo_sup : ∀ y ∈ HBR, |lower y| ≤ C_lo_sup * N := fun y hy => by
    have hT1 : |∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a (Ψ y) i j *
        fderiv ℝ v y (fderiv ℝ (fderiv ℝ Φ) (Ψ y) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1))| ≤
        ((m : ℝ) + 1) ^ 2 * M_coeff * (C_v * M_c) * N := by
      calc _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              |a (Ψ y) i j| * |fderiv ℝ v y (fderiv ℝ (fderiv ℝ Φ) (Ψ y)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs
              (fun j => a (Ψ y) i j * fderiv ℝ v y (fderiv ℝ (fderiv ℝ Φ) (Ψ y)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) Finset.univ
        _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), M_coeff * (C_v * N * M_c) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hvij : |fderiv ℝ v y (fderiv ℝ (fderiv ℝ Φ) (Ψ y) (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1))| ≤ C_v * N * M_c := by
              have h1 := (fderiv ℝ v y).le_opNorm
                (fderiv ℝ (fderiv ℝ Φ) (Ψ y) (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1))
              rw [Real.norm_eq_abs] at h1
              exact h1.trans (mul_le_mul (hv_b y hy).2.1 (hPhi2_vec_b i j y hy)
                (norm_nonneg _) (by positivity))
            exact mul_le_mul ((ha i j).1 _ (hΨ_maps_Ω hy)) hvij (abs_nonneg _) hM
        _ = ((m : ℝ) + 1) ^ 2 * M_coeff * (C_v * M_c) * N := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have hT2 : |fderiv ℝ v y (fderiv ℝ Φ (Ψ y) (b (Ψ y)))| ≤ C_v * (M_c * M_coeff) * N := by
      have h1 := (fderiv ℝ v y).le_opNorm (fderiv ℝ Φ (Ψ y) (b (Ψ y)))
      rw [Real.norm_eq_abs] at h1
      exact (h1.trans (mul_le_mul (hv_b y hy).2.1 (hDΦb_b y hy) (norm_nonneg _)
        (by positivity))).trans_eq (by ring)
    have hT3 : |c (Ψ y) * v y| ≤ M_coeff * C_v * N := by
      rw [abs_mul]
      exact (mul_le_mul (hc.1 _ (hΨ_maps_Ω hy)) (hv_b y hy).1 (abs_nonneg _) hM).trans_eq (by ring)
    have hadd := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hT1 hT2)) hT3)
    exact hadd.trans_eq (by dsimp [C_lo_sup]; ring)
  have hlo_hol : HolderOnWith (C_lo_hol * N).toNNReal α lower HBR := by
    let C1_ij : ℝ := (M_coeff * (C_v * (M_c * Mα) + (C_v * dR) * M_c) +
      (M_coeff * Mα) * (C_v * M_c)) * N
    have hT1_ij : ∀ i j : Fin (m + 1), HolderOnWith C1_ij.toNNReal α
        (fun y => a (Ψ y) i j * fderiv ℝ v y (fderiv ℝ (fderiv ℝ Φ) (Ψ y)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) HBR := fun i j => by
      have hg_h := holderOnWith_clm_apply_of_le (by positivity) (by positivity) hMc_pos.le
        (by positivity) (fun y hy => (hv_b y hy).2.1) hv_hol1 (hPhi2_vec_b i j) (hPhi2_vec_h i j)
      have hg_b : ∀ y ∈ HBR, |fderiv ℝ v y (fderiv ℝ (fderiv ℝ Φ) (Ψ y)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤
          C_v * N * M_c := fun y hy => by
        have h1 := (fderiv ℝ v y).le_opNorm
          (fderiv ℝ (fderiv ℝ Φ) (Ψ y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (mul_le_mul (hv_b y hy).2.1 (hPhi2_vec_b i j y hy) (norm_nonneg _)
          (by positivity))
      have hm := holderOnWith_mul_of_le hM (by positivity) (by positivity) (by positivity)
        (fun y hy => (ha i j).1 _ (hΨ_maps_Ω hy)) (haΨ_h i j) hg_b hg_h
      exact hm.mono_const (Real.toNNReal_mono (le_of_eq (by dsimp only [C1_ij]; ring)))
    have hT1_h : HolderOnWith (((m : ℝ) + 1) ^ 2 * C1_ij).toNNReal α
        (fun y => ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a (Ψ y) i j *
          fderiv ℝ v y (fderiv ℝ (fderiv ℝ Φ) (Ψ y) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))) HBR := by
      have hs := holderOnWith_sum_of_le (s := Finset.univ)
        (C := fun _ : Fin (m + 1) => ((m : ℝ) + 1) * C1_ij) (fun _ _ => by positivity)
        fun i _ => by
          have hi := holderOnWith_sum_of_le (s := Finset.univ)
            (C := fun _ : Fin (m + 1) => C1_ij) (fun _ _ => by positivity) fun j _ => hT1_ij i j
          refine hi.mono_const (Real.toNNReal_mono ?_)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; exact le_of_eq (by ring)
      refine hs.mono_const (Real.toNNReal_mono ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; exact le_of_eq (by ring)
    have hT2_h : HolderOnWith
        ((C_v * (M_c * (M_coeff * Mα) + dΦ_hol * M_coeff) +
          (C_v * dR) * (M_c * M_coeff)) * N).toNNReal α
        (fun y => fderiv ℝ v y (fderiv ℝ Φ (Ψ y) (b (Ψ y)))) HBR :=
      (holderOnWith_clm_apply_of_le (by positivity) (by positivity) (by positivity) (by positivity)
        (fun y hy => (hv_b y hy).2.1) hv_hol1 hDΦb_b hDΦb_h).mono_const
        (Real.toNNReal_mono (le_of_eq (by ring)))
    have hT3_h : HolderOnWith ((M_coeff * (C_v * dR) + (M_coeff * Mα) * C_v) * N).toNNReal α
        (fun y => c (Ψ y) * v y) HBR :=
      (holderOnWith_mul_of_le hM (by positivity) (by positivity) (by positivity)
        (fun y hy => hc.1 _ (hΨ_maps_Ω hy)) hcΨ_h (fun y hy => (hv_b y hy).1) hv_hol0).mono_const
        (Real.toNNReal_mono (le_of_eq (by ring)))
    refine HolderOnWith.of_dist_le fun y₁ hy₁ y₂ hy₂ => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have h1 : |(∑ i, ∑ j, a (Ψ y₁) i j * fderiv ℝ v y₁ (fderiv ℝ (fderiv ℝ Φ) (Ψ y₁)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) -
        (∑ i, ∑ j, a (Ψ y₂) i j * fderiv ℝ v y₂ (fderiv ℝ (fderiv ℝ Φ) (Ψ y₂)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))| ≤
        ((m : ℝ) + 1) ^ 2 * C1_ij * dist y₁ y₂ ^ (α : ℝ) := by
      have h := hT1_h.dist_le hy₁ hy₂
      rwa [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
    have h2 : |fderiv ℝ v y₁ (fderiv ℝ Φ (Ψ y₁) (b (Ψ y₁))) -
        fderiv ℝ v y₂ (fderiv ℝ Φ (Ψ y₂) (b (Ψ y₂)))| ≤
        (C_v * (M_c * (M_coeff * Mα) + dΦ_hol * M_coeff) +
          (C_v * dR) * (M_c * M_coeff)) * N * dist y₁ y₂ ^ (α : ℝ) := by
      have h := hT2_h.dist_le hy₁ hy₂
      rwa [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
    have h3 : |c (Ψ y₁) * v y₁ - c (Ψ y₂) * v y₂| ≤
        (M_coeff * (C_v * dR) + (M_coeff * Mα) * C_v) * N * dist y₁ y₂ ^ (α : ℝ) := by
      have h := hT3_h.dist_le hy₁ hy₂
      rwa [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
    have hsplit : lower y₁ - lower y₂ =
        ((∑ i, ∑ j, a (Ψ y₁) i j * fderiv ℝ v y₁ (fderiv ℝ (fderiv ℝ Φ) (Ψ y₁)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) -
          (∑ i, ∑ j, a (Ψ y₂) i j * fderiv ℝ v y₂ (fderiv ℝ (fderiv ℝ Φ) (Ψ y₂)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) +
        (fderiv ℝ v y₁ (fderiv ℝ Φ (Ψ y₁) (b (Ψ y₁))) -
          fderiv ℝ v y₂ (fderiv ℝ Φ (Ψ y₂) (b (Ψ y₂)))) +
        (c (Ψ y₁) * v y₁ - c (Ψ y₂) * v y₂) := by dsimp [lower]; ring
    rw [hsplit]
    calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add h1 h2)) h3)
      _ = C_lo_hol * N * dist y₁ y₂ ^ (α : ℝ) := by dsimp [C_lo_hol, C1_ij]; ring
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [hLv_eq y hy]
    have h1 := hLw_b (Ψ y) (hΨ_maps_Ω hy)
    have h2 := hlo_sup y hy
    have hc1 : 1 ≤ C_rhs := le_trans (by linarith) (le_max_left _ _)
    have hle : C_lo_sup ≤ C_lo_sup + C_lo_hol + C_v := by
      have : 0 ≤ C_lo_hol := by positivity
      have : 0 ≤ C_v := by positivity
      linarith
    have hc2' : C_lo_sup ≤ C_rhs := hle.trans (le_max_right _ _)
    calc |nonDivergenceOp a b c w (Ψ y) - lower y|
        ≤ |nonDivergenceOp a b c w (Ψ y)| + |lower y| := abs_sub _ _
      _ ≤ Mf + C_lo_sup * N := add_le_add h1 h2
      _ ≤ C_rhs * Mf + C_rhs * N := add_le_add
            (by simpa [one_mul] using mul_le_mul_of_nonneg_right hc1 hMf)
            (mul_le_mul_of_nonneg_right hc2' hN)
      _ = C_rhs * (Mf + N) := by ring
  · have hLwΨ_h : HolderOnWith (Mf * Mα).toNNReal α
        (fun y => nonDivergenceOp a b c w (Ψ y)) HBR := by
      have h := holderOnWith_comp_lipschitzOnWith hLw_hol (hΨ_lip.mono inter_subset_right) hΨ_maps_Ω
      refine h.mono_const ?_
      rw [← NNReal.coe_le_coe]; push_cast
      rw [Real.coe_toNNReal _ hMf, Real.coe_toNNReal _ hMc_pos.le,
        Real.coe_toNNReal _ (by positivity)]
    refine HolderOnWith.of_dist_le fun y₁ hy₁ y₂ hy₂ => ?_
    rw [Real.dist_eq, hLv_eq y₁ hy₁, hLv_eq y₂ hy₂, Real.coe_toNNReal _ (by positivity)]
    have h1 : |nonDivergenceOp a b c w (Ψ y₁) - nonDivergenceOp a b c w (Ψ y₂)| ≤
        Mf * Mα * dist y₁ y₂ ^ (α : ℝ) := by
      have h := hLwΨ_h.dist_le hy₁ hy₂
      rwa [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
    have h2 : |lower y₁ - lower y₂| ≤ C_lo_hol * N * dist y₁ y₂ ^ (α : ℝ) := by
      have h := hlo_hol.dist_le hy₁ hy₂
      rwa [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
    have hc1 : Mα ≤ C_rhs := le_trans (by linarith) (le_max_left _ _)
    have hc2 : C_lo_hol ≤ C_rhs := by
      have : C_lo_hol ≤ C_lo_sup + C_lo_hol + C_v := by
        have : 0 ≤ C_lo_sup := by positivity
        have : 0 ≤ C_v := by positivity
        linarith
      exact this.trans (le_max_right _ _)
    have hsplit : (nonDivergenceOp a b c w (Ψ y₁) - lower y₁) -
        (nonDivergenceOp a b c w (Ψ y₂) - lower y₂) =
        (nonDivergenceOp a b c w (Ψ y₁) - nonDivergenceOp a b c w (Ψ y₂)) -
        (lower y₁ - lower y₂) := by ring
    rw [hsplit]
    calc _ ≤ |nonDivergenceOp a b c w (Ψ y₁) - nonDivergenceOp a b c w (Ψ y₂)| +
            |lower y₁ - lower y₂| := abs_sub _ _
      _ ≤ (Mf * Mα + C_lo_hol * N) * dist y₁ y₂ ^ (α : ℝ) := by linarith
      _ ≤ C_rhs * (Mf + N) * dist y₁ y₂ ^ (α : ℝ) := by
          gcongr
          calc Mf * Mα + C_lo_hol * N ≤ Mf * C_rhs + C_rhs * N :=
                add_le_add (mul_le_mul_of_nonneg_left hc1 hMf) (mul_le_mul_of_nonneg_right hc2 hN)
            _ = C_rhs * (Mf + N) := by ring

/-- Single-chart boundary Schauder estimate around a boundary point `x₀ ∈ frontier Ω`: produces an
open neighborhood `W_r ∋ x₀` and `C > 0` independent of `(a, b, c, w)` such that any `C^{2,α}`
solution vanishing on `frontier Ω` satisfies `[D²w]_{α; W_r ∩ Ω} ≤ C (Mf + N)`. -/
private theorem exists_chart_boundary_schauder
    {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {lam Lam M_coeff : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M_coeff)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (W_r : Set (EuclideanSpace ℝ (Fin (m + 1)))) (C : ℝ),
      IsOpen W_r ∧ x₀ ∈ W_r ∧ 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
        {c w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mf N : ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (fun x => a x i j) Ω) →
        ((∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω) →
        ((∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω) →
        0 ≤ Mf → 0 ≤ N →
        ContinuousOn w (closure Ω) → ContDiffOn ℝ 2 w Ω →
        (∃ K_w : ℝ≥0, HolderOnWith K_w α (iteratedFDeriv ℝ 2 w) Ω) →
        (∀ x ∈ Ω, |w x| ≤ N ∧ ‖fderiv ℝ w x‖ ≤ N ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ N) →
        (∀ z ∈ frontier Ω, w z = 0) →
        (∀ x ∈ Ω, |nonDivergenceOp a b c w x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c w) Ω →
        HolderOnWith (C * (Mf + N)).toNNReal α (iteratedFDeriv ℝ 2 w) (W_r ∩ Ω) := by
  obtain ⟨U, V, W, Φ, Ψ, R, M_c, -, hR, hMc1, -, hU, hV, hW, hx₀W, hΦx₀, hWU, hclR,
    hΦW, hΨW, hL, hR_inv, hΦcd, hΨcd, hΩ_iff, hcl_iff, hfr_iff, hΦ_b, hΨ_b, hinv_d,
    hΦ_lip, hΦ1_lip, hΨ_lip, hΨ1_lip, hΦ2_hol, hΨ2_hol, -⟩ :=
    exists_centered_c2alpha_chart hΩ hx₀
  have hMc_pos : 0 < M_c := by linarith
  have hMc2 : 1 ≤ M_c ^ 2 := by nlinarith
  have hMc_le2 : M_c ≤ M_c ^ 2 := by nlinarith
  let lam' : ℝ := lam / M_c ^ 2
  let Lam' : ℝ := Lam * M_c ^ 2
  have hlam'_pos : 0 < lam' := by positivity
  have hlam'Lam' : lam' ≤ Lam' :=
    (div_le_self hlam.le hMc2).trans
      (hlamLam.trans (le_mul_of_one_le_right (hlam.trans_le hlamLam).le hMc2))
  let dR : ℝ := (2 * R) ^ (1 - (α : ℝ))
  let Mα : ℝ := M_c ^ (α : ℝ)
  have hdR_nonneg : 0 ≤ dR := by positivity
  have hMα_pos : 0 < Mα := by positivity
  -- Uniform sup & Hölder constant `L'` for the pulled-back matrix `ã` on `HBR`.
  let dΦ_hol : ℝ := M_c ^ 2 * dR
  let L_entry : ℝ := M_coeff * dΦ_hol + M_coeff * Mα * M_c
  let L_pair : ℝ := M_coeff * M_c * dΦ_hol + L_entry * M_c
  let L' : ℝ := ((m : ℝ) + 1) ^ 2 * max (M_coeff * M_c ^ 2) L_pair
  have hL'_nonneg : 0 ≤ L' := by positivity
  obtain ⟨r, C_hs, hr_pos, hr_lt, hC_hs_pos, hhs⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_halfBall_of_sum_smul (n := m) hα hα1
      hlam'_pos hlam'Lam' hL'_nonneg hR
  let W_r : Set (EuclideanSpace ℝ (Fin (m + 1))) := W ∩ Φ ⁻¹' ball 0 r
  have hWr_open : IsOpen W_r :=
    (hΦcd.continuousOn.mono hWU).isOpen_inter_preimage hW isOpen_ball
  have hx₀Wr : x₀ ∈ W_r := ⟨hx₀W, by rw [mem_preimage, hΦx₀]; exact mem_ball_self hr_pos⟩
  have hWr_sub_W : W_r ⊆ W := inter_subset_left
  -- Explicit chart-dependent factors (independent of `a, b, c, w`).
  let C_v : ℝ := 2 * M_c ^ 2
  let C_lo_sup : ℝ := ((m : ℝ) + 1) ^ 2 * M_coeff * (C_v * M_c) + C_v * (M_c * M_coeff) +
    M_coeff * C_v
  let C_lo_hol : ℝ :=
    ((m : ℝ) + 1) ^ 2 * (M_coeff * (C_v * (M_c * Mα) + (C_v * dR) * M_c) +
      (M_coeff * Mα) * (C_v * M_c)) +
    (C_v * (M_c * (M_coeff * Mα) + dΦ_hol * M_coeff) + (C_v * dR) * (M_c * M_coeff)) +
    (M_coeff * (C_v * dR) + (M_coeff * Mα) * C_v)
  let C_rhs : ℝ := max (1 + Mα) (C_lo_sup + C_lo_hol + C_v)
  have hCrhs_pos : 0 < C_rhs := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let H_v_fac : ℝ := C_hs * (C_rhs + C_v)
  let dΦW_hol : ℝ := M_c * (2 * M_c * R) ^ (1 - (α : ℝ))
  let C_push : ℝ :=
    H_v_fac * Mα * M_c ^ 2 + 2 * C_v * M_c * dΦW_hol + C_v * dR * Mα * M_c + C_v * M_c
  have hCpush_pos : 0 < C_push := by positivity
  refine ⟨W_r, C_push, hWr_open, hx₀Wr, hCpush_pos,
    fun {a b c w Mf N} hEll ha hb hc hMf hN hw_cont hw_cd ⟨K_w, hw_hol⟩ hw_b hw_bdry hLw_b
      hLw_hol => ?_⟩
  let HBR : Set (EuclideanSpace ℝ (Fin (m + 1))) := halfSpace m ∩ ball 0 R
  have hHBR_open : IsOpen HBR := (isOpen_halfSpace m).inter isOpen_ball
  have hHBR_conv : Convex ℝ HBR := (convex_halfSpace m).inter (convex_ball 0 R)
  have hHBR_diam : ∀ x ∈ HBR, ∀ y ∈ HBR, dist x y ≤ 2 * R := fun x hx y hy => by
    calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
      _ ≤ R + R := add_le_add (mem_ball.1 hx.2).le (mem_ball.1 hy.2).le
      _ = 2 * R := by ring
  have hΨ_maps_Ω : MapsTo Ψ HBR Ω := fun y hy => (hΩ_iff y hy.2).2 hy.1
  have hΨ_maps_W : MapsTo Ψ HBR W := fun y hy => hΨW hy.2
  have hDΦΨ_lip : LipschitzOnWith (M_c ^ 2).toNNReal (fun y => fderiv ℝ Φ (Ψ y)) HBR := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have h1 := hΦ1_lip.dist_le_mul (Ψ y₁) (hΨ_maps_W hy₁) (Ψ y₂) (hΨ_maps_W hy₂)
    have h2 := hΨ_lip.dist_le_mul y₁ hy₁.2 y₂ hy₂.2
    rw [Real.coe_toNNReal _ hMc_pos.le] at h1 h2
    calc dist (fderiv ℝ Φ (Ψ y₁)) (fderiv ℝ Φ (Ψ y₂))
        ≤ M_c * dist (Ψ y₁) (Ψ y₂) := h1
      _ ≤ M_c * (M_c * dist y₁ y₂) := mul_le_mul_of_nonneg_left h2 hMc_pos.le
      _ = M_c ^ 2 * dist y₁ y₂ := by ring
  have hDΦΨ_hol : HolderOnWith dΦ_hol.toNNReal α (fun y => fderiv ℝ Φ (Ψ y)) HBR := by
    have h := holderOnWith_of_lipschitzOnWith_of_diam hDΦΨ_lip (by positivity) hHBR_diam hα1.le
    rw [Real.coe_toNNReal _ (by positivity)] at h
    exact h
  -- Steps 1 & 2: Ellipticity, sup, and Hölder bounds for the pulled-back principal matrix `aTilde`.
  let aTilde : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun y k l => ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      a (Ψ y) i j * (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single i 1)) k *
        (fderiv ℝ Φ (Ψ y) (EuclideanSpace.single j 1)) l
  obtain ⟨haTilde_ell, haTilde_b⟩ := pullback_matrix_props hlam hlamLam hM hMc1 (by positivity)
    hΨ_maps_Ω hΨ_maps_W (fun x hx => (hΦ_b x hx).1) (fun y hy => (hΨ_b y hy.2).1)
    (fun y hy => (hinv_d y hy.2).2) (hΨ_lip.mono inter_subset_right) hDΦΨ_hol hEll ha
  -- Step 3: Pull back `v = w ∘ Ψ` onto `HBR` and verify hypotheses of `HalfSpaceSchauder`.
  let v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := w ∘ Ψ
  have hv_cd : ContDiffOn ℝ 2 v HBR :=
    hw_cd.comp (hΨcd.mono (inter_subset_right.trans (ball_subset_closedBall.trans hclR))) hΨ_maps_Ω
  have hv_cont : ContinuousOn v (closure (halfSpace m) ∩ ball 0 R) :=
    hw_cont.comp (hΨcd.continuousOn.mono
      (inter_subset_right.trans (ball_subset_closedBall.trans hclR)))
      (fun y hy => (hcl_iff y hy.2).2 hy.1)
  have hv_bdry : ∀ y ∈ frontier (halfSpace m) ∩ ball 0 R, v y = 0 := fun y hy =>
    hw_bdry (Ψ y) ((hfr_iff y hy.2).2 hy.1)
  have hv_b : ∀ y ∈ HBR, |v y| ≤ C_v * N ∧ ‖fderiv ℝ v y‖ ≤ C_v * N ∧
      ‖iteratedFDeriv ℝ 2 v y‖ ≤ C_v * N := by
    intro y hy
    have hwy := hw_b (Ψ y) (hΨ_maps_Ω hy)
    have hcdw := hw_cd.contDiffAt (hΩ.isOpen.mem_nhds (hΨ_maps_Ω hy))
    have hcdΨ := hΨcd.contDiffAt (hV.mem_nhds (hclR (ball_subset_closedBall hy.2)))
    refine ⟨?_, ?_, ?_⟩
    · calc |w (Ψ y)| ≤ N := hwy.1
        _ ≤ C_v * N := by
            have h1Cv : 1 ≤ C_v := by dsimp only [C_v]; linarith
            simpa [one_mul] using mul_le_mul_of_nonneg_right h1Cv hN
    · have hf1 : fderiv ℝ v y = (fderiv ℝ w (Ψ y)).comp (fderiv ℝ Ψ y) :=
        fderiv_comp y (hcdw.differentiableAt (by norm_num)) (hcdΨ.differentiableAt (by norm_num))
      rw [hf1]
      calc ‖(fderiv ℝ w (Ψ y)).comp (fderiv ℝ Ψ y)‖
          ≤ ‖fderiv ℝ w (Ψ y)‖ * ‖fderiv ℝ Ψ y‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ N * M_c := mul_le_mul hwy.2.1 (hΨ_b y hy.2).1 (norm_nonneg _) hN
        _ = M_c * N := mul_comm _ _
        _ ≤ C_v * N := mul_le_mul_of_nonneg_right (by dsimp only [C_v]; linarith) hN
    · rw [← norm_fderiv_fderiv_eq_iteratedFDeriv_two]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u₁ => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u₂ => ?_
      rw [TauCeti.fderiv_fderiv_comp_apply hcdw hcdΨ u₁ u₂, Real.norm_eq_abs]
      have h1 : |fderiv ℝ (fderiv ℝ w) (Ψ y) (fderiv ℝ Ψ y u₁) (fderiv ℝ Ψ y u₂)| ≤
          N * M_c ^ 2 * ‖u₁‖ * ‖u₂‖ := by
        have ha1 := ((fderiv ℝ (fderiv ℝ w) (Ψ y) (fderiv ℝ Ψ y u₁)).le_opNorm
          (fderiv ℝ Ψ y u₂)).trans (mul_le_mul_of_nonneg_right
            ((fderiv ℝ (fderiv ℝ w) (Ψ y)).le_opNorm (fderiv ℝ Ψ y u₁)) (norm_nonneg _))
        rw [Real.norm_eq_abs, norm_fderiv_fderiv_eq_iteratedFDeriv_two] at ha1
        have hu1 := ((fderiv ℝ Ψ y).le_opNorm u₁).trans
          (mul_le_mul_of_nonneg_right (hΨ_b y hy.2).1 (norm_nonneg u₁))
        have hu2 := ((fderiv ℝ Ψ y).le_opNorm u₂).trans
          (mul_le_mul_of_nonneg_right (hΨ_b y hy.2).1 (norm_nonneg u₂))
        calc |fderiv ℝ (fderiv ℝ w) (Ψ y) (fderiv ℝ Ψ y u₁) (fderiv ℝ Ψ y u₂)|
            ≤ ‖iteratedFDeriv ℝ 2 w (Ψ y)‖ * ‖fderiv ℝ Ψ y u₁‖ * ‖fderiv ℝ Ψ y u₂‖ := ha1
          _ ≤ N * (M_c * ‖u₁‖) * (M_c * ‖u₂‖) := by gcongr; exact hwy.2.2
          _ = N * M_c ^ 2 * ‖u₁‖ * ‖u₂‖ := by ring
      have h2 : |fderiv ℝ w (Ψ y) (fderiv ℝ (fderiv ℝ Ψ) y u₁ u₂)| ≤ N * M_c * ‖u₁‖ * ‖u₂‖ := by
        have ha1 := (fderiv ℝ w (Ψ y)).le_opNorm (fderiv ℝ (fderiv ℝ Ψ) y u₁ u₂)
        have ha2 := ((fderiv ℝ (fderiv ℝ Ψ) y u₁).le_opNorm u₂).trans
          (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ Ψ) y).le_opNorm u₁) (norm_nonneg u₂))
        rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two] at ha2
        rw [Real.norm_eq_abs] at ha1
        calc |fderiv ℝ w (Ψ y) (fderiv ℝ (fderiv ℝ Ψ) y u₁ u₂)|
            ≤ ‖fderiv ℝ w (Ψ y)‖ * ‖fderiv ℝ (fderiv ℝ Ψ) y u₁ u₂‖ := ha1
          _ ≤ N * (M_c * ‖u₁‖ * ‖u₂‖) := by
              refine mul_le_mul hwy.2.1 (ha2.trans ?_) (norm_nonneg _) hN
              gcongr; exact (hΨ_b y hy.2).2
          _ = N * M_c * ‖u₁‖ * ‖u₂‖ := by ring
      refine (abs_add_le _ _).trans ?_
      have hle : N * M_c ^ 2 * ‖u₁‖ * ‖u₂‖ + N * M_c * ‖u₁‖ * ‖u₂‖ ≤ C_v * N * ‖u₁‖ * ‖u₂‖ := by
        calc N * M_c ^ 2 * ‖u₁‖ * ‖u₂‖ + N * M_c * ‖u₁‖ * ‖u₂‖
            = (M_c ^ 2 + M_c) * (N * ‖u₁‖ * ‖u₂‖) := by ring
          _ ≤ C_v * (N * ‖u₁‖ * ‖u₂‖) :=
              mul_le_mul_of_nonneg_right (by dsimp only [C_v]; linarith) (by positivity)
          _ = C_v * N * ‖u₁‖ * ‖u₂‖ := by ring
      linarith
  have hv_lip0 : LipschitzOnWith (C_v * N).toNNReal v HBR :=
    hHBR_conv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy => (hv_cd.contDiffAt (hHBR_open.mem_nhds hy)).differentiableAt (by norm_num))
      fun y hy => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
        exact (hv_b y hy).2.1
  have hv_lip1 : LipschitzOnWith (C_v * N).toNNReal (fderiv ℝ v) HBR :=
    hHBR_conv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy => ((hv_cd.contDiffAt (hHBR_open.mem_nhds hy)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero)
      fun y hy => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
          norm_fderiv_fderiv_eq_iteratedFDeriv_two]
        exact (hv_b y hy).2.2
  have hv_hol0 : HolderOnWith (C_v * N * dR).toNNReal α v HBR := by
    have h := holderOnWith_of_lipschitzOnWith_of_diam hv_lip0 (by positivity) hHBR_diam hα1.le
    rw [Real.coe_toNNReal _ (by positivity)] at h
    exact h
  have hv_hol1 : HolderOnWith (C_v * N * dR).toNNReal α (fderiv ℝ v) HBR := by
    have h := holderOnWith_of_lipschitzOnWith_of_diam hv_lip1 (by positivity) hHBR_diam hα1.le
    rw [Real.coe_toNNReal _ (by positivity)] at h
    exact h
  -- Qualitative `α`-Hölder regularity of `D²v` on `HBR` via `holderOnWith_iteratedFDeriv_two_comp`.
  have hv_has_hol : ∃ K_v : ℝ≥0, HolderOnWith K_v α (iteratedFDeriv ℝ 2 v) HBR := by
    let L_w1_lip : ℝ := C_v * N * M_c + C_v * N * M_c ^ 2
    have hD1wΨ_lip : LipschitzOnWith L_w1_lip.toNNReal (fun y => fderiv ℝ w (Ψ y)) HBR := by
      refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      have hrew : ∀ y ∈ HBR, fderiv ℝ w (Ψ y) = (fderiv ℝ v y).comp (fderiv ℝ Φ (Ψ y)) := by
        intro y hy
        have hcdw := hw_cd.contDiffAt (hΩ.isOpen.mem_nhds (hΨ_maps_Ω hy))
        have hcdΨ := hΨcd.contDiffAt (hV.mem_nhds (hclR (ball_subset_closedBall hy.2)))
        have hf1 : fderiv ℝ v y = (fderiv ℝ w (Ψ y)).comp (fderiv ℝ Ψ y) :=
          fderiv_comp y (hcdw.differentiableAt (by norm_num)) (hcdΨ.differentiableAt (by norm_num))
        rw [hf1, ContinuousLinearMap.comp_assoc, (hinv_d y hy.2).1, ContinuousLinearMap.comp_id]
      rw [hrew y₁ hy₁, hrew y₂ hy₂, dist_eq_norm]
      have hsplit : (fderiv ℝ v y₁).comp (fderiv ℝ Φ (Ψ y₁)) -
          (fderiv ℝ v y₂).comp (fderiv ℝ Φ (Ψ y₂)) =
          (fderiv ℝ v y₁ - fderiv ℝ v y₂).comp (fderiv ℝ Φ (Ψ y₁)) +
          (fderiv ℝ v y₂).comp (fderiv ℝ Φ (Ψ y₁) - fderiv ℝ Φ (Ψ y₂)) := by
        refine ContinuousLinearMap.ext fun z => ?_
        simp [sub_apply]
      rw [hsplit]
      have h1 := hv_lip1.dist_le_mul y₁ hy₁ y₂ hy₂
      have h2 := hDΦΨ_lip.dist_le_mul y₁ hy₁ y₂ hy₂
      rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h1 h2
      calc ‖(fderiv ℝ v y₁ - fderiv ℝ v y₂).comp (fderiv ℝ Φ (Ψ y₁)) +
            (fderiv ℝ v y₂).comp (fderiv ℝ Φ (Ψ y₁) - fderiv ℝ Φ (Ψ y₂))‖
          ≤ ‖(fderiv ℝ v y₁ - fderiv ℝ v y₂).comp (fderiv ℝ Φ (Ψ y₁))‖ +
            ‖(fderiv ℝ v y₂).comp (fderiv ℝ Φ (Ψ y₁) - fderiv ℝ Φ (Ψ y₂))‖ := norm_add_le _ _
        _ ≤ (C_v * N * dist y₁ y₂) * M_c + (C_v * N) * (M_c ^ 2 * dist y₁ y₂) :=
            add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul h1 (hΦ_b (Ψ y₁) (hΨ_maps_W hy₁)).1 (norm_nonneg _) (by positivity)))
              ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul (hv_b y₂ hy₂).2.1 h2 (norm_nonneg _) (by positivity)))
        _ = L_w1_lip * dist y₁ y₂ := by dsimp [L_w1_lip]; ring
    have hD1wΨ_hol : HolderOnWith (L_w1_lip * dR).toNNReal α (fun y => fderiv ℝ w (Ψ y)) HBR := by
      have h := holderOnWith_of_lipschitzOnWith_of_diam hD1wΨ_lip (by positivity) hHBR_diam hα1.le
      rw [Real.coe_toNNReal _ (by positivity)] at h
      exact h
    have hD2wΨ_hol : HolderOnWith ((K_w : ℝ) * Mα).toNNReal α
        (fun y => iteratedFDeriv ℝ 2 w (Ψ y)) HBR := by
      have h := holderOnWith_comp_lipschitzOnWith hw_hol (hΨ_lip.mono inter_subset_right) hΨ_maps_Ω
      refine h.mono_const ?_
      rw [← NNReal.coe_le_coe]; push_cast
      rw [Real.coe_toNNReal _ hMc_pos.le, Real.coe_toNNReal _ (by positivity)]
    have hD1Ψ_hol : HolderOnWith (M_c * dR).toNNReal α (fderiv ℝ Ψ) HBR := by
      have h := holderOnWith_of_lipschitzOnWith_of_diam (hΨ1_lip.mono inter_subset_right)
        (by positivity) hHBR_diam hα1.le
      rw [Real.coe_toNNReal _ hMc_pos.le] at h
      exact h
    refine ⟨_, holderOnWith_iteratedFDeriv_two_comp hN hN (by positivity) (by positivity)
      hMc_pos.le hMc_pos.le (by positivity) hMc_pos.le hΨ_maps_Ω
      (fun y hy => ⟨hw_cd.contDiffAt (hΩ.isOpen.mem_nhds (hΨ_maps_Ω hy)),
        hΨcd.contDiffAt (hV.mem_nhds (hclR (ball_subset_closedBall hy.2)))⟩)
      (fun x hx => ⟨(hw_b x hx).2.1, (hw_b x hx).2.2⟩) hD1wΨ_hol hD2wΨ_hol
      (fun y hy => hΨ_b y hy.2) hD1Ψ_hol (hΨ2_hol.mono inter_subset_right)⟩
  -- Steps 4 & 5: Bound the pulled-back principal operator on `HBR` and apply `HalfSpaceSchauder`.
  obtain ⟨hLv_sup, hLv_hol⟩ := pullback_pde_bounds hR hM hMc1 hMf hN hU hW hWU hΨW hL hR_inv hΦcd
    hΩ_iff hΦ_b hΨ_lip hΦ2_hol hDΦΨ_hol ha hb hc hLw_b hLw_hol hv_cd hv_b hv_hol0 hv_hol1
  have hv_schauder : HolderOnWith (H_v_fac * (Mf + N)).toNNReal α
      (iteratedFDeriv ℝ 2 v) (halfSpace m ∩ ball 0 r) := by
    have h := hhs haTilde_ell haTilde_b (by positivity) (by positivity) hv_cd hv_cont hv_bdry
      hv_b hv_has_hol hLv_sup hLv_hol
    refine h.mono_const (Real.toNNReal_mono ?_)
    dsimp only [H_v_fac]
    have hCvMf : 0 ≤ C_v * Mf := by positivity
    have : C_rhs * (Mf + N) + C_v * N ≤ (C_rhs + C_v) * (Mf + N) := by linarith
    exact (mul_le_mul_of_nonneg_left this hC_hs_pos.le).trans_eq (by ring)
  -- Step 6: Push `D²v` bound on `halfSpace m ∩ ball 0 r` back to `D²w` on `W_r ∩ Ω` via `v ∘ Φ`.
  have hΦ_maps_HBr : MapsTo Φ (W_r ∩ Ω) (halfSpace m ∩ ball 0 r) := fun x ⟨hxWr, hxΩ⟩ => by
    have hxW : x ∈ W := hWr_sub_W hxWr
    have hΦxR : Φ x ∈ ball 0 R := hΦW hxW
    have hmemH : Φ x ∈ halfSpace m := (hΩ_iff (Φ x) hΦxR).1 (by rwa [hL hxW])
    exact ⟨hmemH, hxWr.2⟩
  have hWr_diam : ∀ x₁ ∈ W_r ∩ Ω, ∀ x₂ ∈ W_r ∩ Ω, dist x₁ x₂ ≤ 2 * M_c * R :=
    fun x₁ hx₁ x₂ hx₂ => by
      have hx₁W := hWr_sub_W hx₁.1
      have hx₂W := hWr_sub_W hx₂.1
      have h1 := hΨ_lip.dist_le_mul (Φ x₁) (hΦW hx₁W) (Φ x₂) (hΦW hx₂W)
      rw [hL hx₁W, hL hx₂W, Real.coe_toNNReal _ hMc_pos.le] at h1
      have h2 : dist (Φ x₁) (Φ x₂) ≤ 2 * R := by
        calc dist (Φ x₁) (Φ x₂) ≤ dist (Φ x₁) 0 + dist 0 (Φ x₂) := dist_triangle _ 0 _
          _ = dist (Φ x₁) 0 + dist (Φ x₂) 0 := by rw [dist_comm 0]
          _ ≤ R + R := add_le_add (mem_ball.1 (hΦW hx₁W)).le (mem_ball.1 (hΦW hx₂W)).le
          _ = 2 * R := by ring
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 hMc_pos.le)).trans_eq (by ring)
  have hD1Φ_Wr_hol : HolderOnWith dΦW_hol.toNNReal α (fderiv ℝ Φ) (W_r ∩ Ω) := by
    have h := holderOnWith_of_lipschitzOnWith_of_diam
      (hΦ1_lip.mono (inter_subset_left.trans hWr_sub_W)) (by positivity) hWr_diam hα1.le
    rw [Real.coe_toNNReal _ hMc_pos.le] at h
    exact h
  have hDvΦ_hol : HolderOnWith (C_v * N * dR * Mα).toNNReal α (fun x => fderiv ℝ v (Φ x))
      (W_r ∩ Ω) := by
    have h := holderOnWith_comp_lipschitzOnWith hv_hol1
      (hΦ_lip.mono (inter_subset_left.trans hWr_sub_W))
      (fun x hx => ⟨(hΦ_maps_HBr hx).1, ball_subset_ball hr_lt.le (hΦ_maps_HBr hx).2⟩)
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe]; push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hMc_pos.le,
      Real.coe_toNNReal _ (by positivity)]
  have hD2vΦ_hol : HolderOnWith (H_v_fac * (Mf + N) * Mα).toNNReal α
      (fun x => iteratedFDeriv ℝ 2 v (Φ x)) (W_r ∩ Ω) := by
    have h := holderOnWith_comp_lipschitzOnWith hv_schauder
      (hΦ_lip.mono (inter_subset_left.trans hWr_sub_W)) hΦ_maps_HBr
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe]; push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hMc_pos.le,
      Real.coe_toNNReal _ (by positivity)]
  have hvΦ_hol : HolderOnWith (C_push * (Mf + N)).toNNReal α
      (iteratedFDeriv ℝ 2 (v ∘ Φ)) (W_r ∩ Ω) := by
    have h := holderOnWith_iteratedFDeriv_two_comp (by positivity) (by positivity)
      (by positivity) (by positivity) hMc_pos.le hMc_pos.le (by positivity) hMc_pos.le
      hΦ_maps_HBr
      (fun x hx => ⟨hv_cd.contDiffAt (hHBR_open.mem_nhds
          ⟨(hΦ_maps_HBr hx).1, ball_subset_ball hr_lt.le (hΦ_maps_HBr hx).2⟩),
        hΦcd.contDiffAt (hU.mem_nhds (hWU (hWr_sub_W hx.1)))⟩)
      (fun y hy => ⟨(hv_b y ⟨hy.1, ball_subset_ball hr_lt.le hy.2⟩).2.1,
        (hv_b y ⟨hy.1, ball_subset_ball hr_lt.le hy.2⟩).2.2⟩)
      hDvΦ_hol hD2vΦ_hol
      (fun x hx => hΦ_b x (hWr_sub_W hx.1)) hD1Φ_Wr_hol
      (hΦ2_hol.mono (inter_subset_left.trans hWr_sub_W))
    refine h.mono_const (Real.toNNReal_mono ?_)
    dsimp only [C_push]
    have hN_le : N ≤ Mf + N := le_add_of_nonneg_left hMf
    have h1 : 2 * (C_v * N) * M_c * dΦW_hol ≤ 2 * C_v * M_c * dΦW_hol * (Mf + N) := by
      calc 2 * (C_v * N) * M_c * dΦW_hol = (2 * C_v * M_c * dΦW_hol) * N := by ring
        _ ≤ (2 * C_v * M_c * dΦW_hol) * (Mf + N) := mul_le_mul_of_nonneg_left hN_le (by positivity)
    have h2 : C_v * N * dR * Mα * M_c ≤ C_v * dR * Mα * M_c * (Mf + N) := by
      calc C_v * N * dR * Mα * M_c = (C_v * dR * Mα * M_c) * N := by ring
        _ ≤ (C_v * dR * Mα * M_c) * (Mf + N) := mul_le_mul_of_nonneg_left hN_le (by positivity)
    have h3 : C_v * N * M_c ≤ C_v * M_c * (Mf + N) := by
      calc C_v * N * M_c = (C_v * M_c) * N := by ring
        _ ≤ (C_v * M_c) * (Mf + N) := mul_le_mul_of_nonneg_left hN_le (by positivity)
    linarith
  -- Transfer from `v ∘ Φ` to `w` since `w = v ∘ Φ` on the open neighborhood `W_r ⊆ W`.
  have heq_on : ∀ x ∈ W_r ∩ Ω, iteratedFDeriv ℝ 2 w x = iteratedFDeriv ℝ 2 (v ∘ Φ) x := by
    intro x hx
    have hev : w =ᶠ[𝓝 x] v ∘ Φ :=
      Filter.eventually_of_mem (hW.mem_nhds (hWr_sub_W hx.1)) fun z hz => by
        simp only [Function.comp_apply, v, hL hz]
    exact (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev 2).eq_of_nhds
  refine HolderOnWith.of_dist_le fun x₁ hx₁ x₂ hx₂ => ?_
  rw [heq_on x₁ hx₁, heq_on x₂ hx₂]
  exact hvΦ_hol.dist_le hx₁ hx₂

/-- **Finite boundary Schauder cover on a bounded `C^{2,α}` domain.** Produces a finite open cover
`{W i}` of `frontier Ω` and a uniform constant `C > 0` (independent of `a, b, c, w`) bounding
`[D²w]_{α; W i ∩ Ω}` by `C * (Mf + N)` whenever `w = 0` on `frontier Ω`. -/
theorem exists_finite_boundary_cover_schauder
    {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {lam Lam M_coeff : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M_coeff) :
    ∃ (ι : Type) (_ : Fintype ι) (W : ι → Set (EuclideanSpace ℝ (Fin (m + 1)))) (C : ℝ),
      0 < C ∧ (∀ i, IsOpen (W i)) ∧ frontier Ω ⊆ ⋃ i, W i ∧
      ∀ {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
        {c w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mf N : ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (fun x => a x i j) Ω) →
        ((∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω) →
        ((∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω) →
        0 ≤ Mf → 0 ≤ N →
        ContinuousOn w (closure Ω) → ContDiffOn ℝ 2 w Ω →
        (∃ K_w : ℝ≥0, HolderOnWith K_w α (iteratedFDeriv ℝ 2 w) Ω) →
        (∀ x ∈ Ω, |w x| ≤ N ∧ ‖fderiv ℝ w x‖ ≤ N ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ N) →
        (∀ z ∈ frontier Ω, w z = 0) →
        (∀ x ∈ Ω, |nonDivergenceOp a b c w x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c w) Ω →
        ∀ i, HolderOnWith (C * (Mf + N)).toNNReal α (iteratedFDeriv ℝ 2 w) (W i ∩ Ω) := by
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose W C hW_open hW_mem hC_pos hW_est using fun p : frontier Ω =>
    exists_chart_boundary_schauder hα hα1 hΩ hlam hlamLam hM p.2
  obtain ⟨s, hs⟩ := hfr_comp.elim_finite_subcover W hW_open
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hW_mem ⟨x, hx⟩⟩)
  let C_tot : ℝ := 1 + ∑ i ∈ s, C i
  have hCtot_pos : 0 < C_tot := by
    have : 0 ≤ ∑ i ∈ s, C i := Finset.sum_nonneg fun i _ => (hC_pos i).le
    linarith
  refine ⟨s, inferInstance, fun i => W i.1, C_tot, hCtot_pos, fun i => hW_open i.1, ?_,
    fun hEll ha hb hc hMf hN hw_cont hw_cd hw_hol hw_b hw_bdry hLw_b hLw_hol i => ?_⟩
  · intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion.2 ⟨⟨j, hj⟩, hxj⟩
  · have hCi_le : C i.1 ≤ C_tot := by
      have h1 : C i.1 ≤ ∑ j ∈ s, C j := Finset.single_le_sum (fun j _ => (hC_pos j).le) i.2
      linarith
    exact (hW_est i.1 hEll ha hb hc hMf hN hw_cont hw_cd hw_hol hw_b hw_bdry hLw_b hLw_hol
      ).mono_const (Real.toNNReal_mono (mul_le_mul_of_nonneg_right hCi_le (add_nonneg hMf hN)))

end TauCeti.PDE
