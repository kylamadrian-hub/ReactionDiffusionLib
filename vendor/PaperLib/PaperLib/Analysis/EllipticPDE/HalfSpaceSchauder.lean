/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.HalfSpaceReflection
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import PaperLib.Analysis.EllipticPDE.DomainInterpolation
import PaperLib.Analysis.PDE.HalfSpaceLaplacian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.MetricSpace.HolderNorm
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.VariableCoefficient
import TauCeti.Topology.MetricSpace.Holder

/-!
# Half-space Schauder estimates for non-divergence-form elliptic operators

This file proves the global constant-coefficient half-space `C^{2,α}` Schauder estimate by linear
change of variables reducing to `HalfSpaceLaplacian`, and derives the localized variable-coefficient
half-ball Schauder estimate `exists_holderOnWith_iteratedFDeriv_two_halfBall_of_sum_smul` by
freezing coefficients at the origin and absorbing the perturbation on a small half-ball.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace InnerProductSpace Laplacian
open scoped NNReal ENNReal ContDiff Gradient InnerProductSpace

namespace TauCeti.PDE

/-! ### Part D: Global homogeneous half-space Schauder estimate for constant coefficients -/

/-- Factoring an elliptic matrix `A` through a linear automorphism `e` preserving the upper
half-space `{y 0 > 0}` and transforming `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ` into `Δ`. -/
private theorem exists_halfSpace_equiv_laplacian_comp_eq {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) :
    ∃ e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      (∀ y, e y ∈ halfSpace n ↔ y ∈ halfSpace n) ∧
      (∀ x, ‖e.symm x‖ ≤ (√lam)⁻¹ * ‖x‖) ∧
      (∀ y, ‖e y‖ ≤ √Lam * ‖y‖) ∧
      ∀ (w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))),
        ContDiffAt ℝ 2 w (e y) →
        Δ (w ∘ e) y = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          A i j * fderiv ℝ (fderiv ℝ w) (e y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let Aclm : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (n + 1))) A
  let S : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (2⁻¹ : ℝ) • (Aclm + Aclm.adjoint)
  have hS_symm : (S : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] _).IsSymmetric := by
    intro x y
    change ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ
    simp only [S, smul_apply, add_apply,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_left, inner_add_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    ring
  have hA_inner : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)),
      ⟪Aclm ξ, ξ⟫_ℝ = A.toQuadraticForm' ξ := fun ξ => by
    simp only [Aclm, PiLp.inner_apply, Matrix.toEuclideanCLM_apply_apply,
      Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, RCLike.inner_apply, conj_trivial,
      Finset.mul_sum]
  have hS_quad : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), ⟪S ξ, ξ⟫_ℝ = A.toQuadraticForm' ξ :=
    fun ξ => by
      simp only [S, smul_apply, add_apply,
        inner_smul_left, RCLike.conj_to_real, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left, hA_inner]
      rw [real_inner_comm (Aclm ξ) ξ, hA_inner]
      ring
  obtain ⟨e, heS, ⟨c, hc_pos, he_adj0⟩, he_symm⟩ :=
    ContinuousLinearMap.exists_continuousLinearEquiv_comp_adjoint_eq_of_isSymmetric
      (ν := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
      S hS_symm hlam (fun ξ => by rw [hS_quad]; exact hA ξ)
  have he_adj_norm : ∀ ξ, ‖e.toContinuousLinearMap.adjoint ξ‖ ≤ √Lam * ‖ξ‖ := fun ξ => by
    have hsq : ‖e.toContinuousLinearMap.adjoint ξ‖ ^ 2 ≤ (√Lam * ‖ξ‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply, heS, hS_quad, mul_pow,
        Real.sq_sqrt (hlam.le.trans (by
          simpa using (hA (EuclideanSpace.single 0 1)).trans (hA' _)))]
      exact hA' ξ
    exact le_of_sq_le_sq hsq (by positivity)
  have he_norm : ∀ y, ‖e y‖ ≤ √Lam * ‖y‖ := fun y => by
    have hop_adj : ‖e.toContinuousLinearMap.adjoint‖ ≤ √Lam :=
      ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) he_adj_norm
    have hop : ‖e.toContinuousLinearMap‖ ≤ √Lam := by
      simpa using hop_adj
    exact (e.toContinuousLinearMap.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg y))
  have he_half : ∀ y, e y ∈ halfSpace n ↔ y ∈ halfSpace n := fun y => by
    have h0 : e y 0 = c * y 0 := by
      have h1 : e y 0 = ⟪e.toContinuousLinearMap y, EuclideanSpace.single 0 1⟫_ℝ := by
        simp [EuclideanSpace.inner_single_right]
      rw [h1, ← ContinuousLinearMap.adjoint_inner_right, he_adj0, inner_smul_right,
        EuclideanSpace.inner_single_right]
      simp
    rw [mem_halfSpace, mem_halfSpace, h0, mul_pos_iff_of_pos_left hc_pos]
  refine ⟨e, he_half, he_symm, he_norm, fun w y hw => ?_⟩
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  rw [laplacian_comp_continuousLinearEquiv_right_apply e b w y]
  have hexp : ∀ k : Fin (n + 1), e (b k) = ∑ i : Fin (n + 1),
      ⟪e (b k), EuclideanSpace.single i 1⟫_ℝ • EuclideanSpace.single i 1 := fun k => by
    simpa [b, EuclideanSpace.basisFun_apply, real_inner_comm] using (b.sum_repr' (e (b k))).symm
  have hsymm := hw.isSymmSndFDerivAt (by simp)
  have hS_entry : ∀ i j : Fin (n + 1),
      ⟪S (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        2⁻¹ * (A j i + A i j) := fun i j => by
    simp only [S, Aclm, smul_apply, add_apply,
      inner_smul_left, RCLike.conj_to_real, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
      Matrix.toEuclideanCLM_apply_apply]
    simp
  have hinner_sum : ∀ i j : Fin (n + 1),
      ∑ k : Fin (n + 1),
        ⟪e (b k), EuclideanSpace.single i 1⟫_ℝ * ⟪e (b k), EuclideanSpace.single j 1⟫_ℝ =
        2⁻¹ * (A j i + A i j) := fun i j => by
    have h1 : ∀ k, ⟪e (b k), EuclideanSpace.single i 1⟫_ℝ *
        ⟪e (b k), EuclideanSpace.single j 1⟫_ℝ =
        ⟪b k, e.toContinuousLinearMap.adjoint (EuclideanSpace.single i 1)⟫_ℝ *
        ⟪e.toContinuousLinearMap.adjoint (EuclideanSpace.single j 1), b k⟫_ℝ := fun k => by
      congr 1
      · exact (ContinuousLinearMap.adjoint_inner_right e.toContinuousLinearMap (b k)
          (EuclideanSpace.single i 1)).symm
      · rw [real_inner_comm]
        exact (ContinuousLinearMap.adjoint_inner_left e.toContinuousLinearMap
          (b k) (EuclideanSpace.single j 1)).symm
    simp_rw [h1]
    have hparse := b.sum_inner_mul_inner
      (e.toContinuousLinearMap.adjoint (EuclideanSpace.single j 1))
      (e.toContinuousLinearMap.adjoint (EuclideanSpace.single i 1))
    rw [Finset.sum_congr rfl fun k _ => mul_comm _ _, hparse,
      ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, heS,
      real_inner_comm, hS_entry]
  set H := fderiv ℝ (fderiv ℝ w) (e y)
  calc ∑ k : Fin (n + 1), iteratedFDeriv ℝ 2 w (e y) ![e (b k), e (b k)]
      = ∑ k : Fin (n + 1), H (e (b k)) (e (b k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [H, iteratedFDeriv_two_apply]
    _ = ∑ k : Fin (n + 1), ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (⟪e (b k), EuclideanSpace.single i 1⟫_ℝ * ⟪e (b k), EuclideanSpace.single j 1⟫_ℝ) *
            H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        conv_lhs => rw [hexp k]
        simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hsymm (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
        ring
    _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (∑ k : Fin (n + 1),
            ⟪e (b k), EuclideanSpace.single i 1⟫_ℝ * ⟪e (b k), EuclideanSpace.single j 1⟫_ℝ) *
            H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (2⁻¹ * (A j i + A i j)) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hinner_sum]
    _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          A i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        simp only [mul_add, add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j =>
          2⁻¹ * A j i * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsymm (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
        ring

/-- Global homogeneous half-space Schauder `C^{2,α}` estimate for constant-coefficient
uniformly elliptic operators. -/
private theorem exists_holderOnWith_iteratedFDeriv_two_halfSpace_of_const_matrix
    {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam : ℝ} (hlam : 0 < lam)
    (hlamLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {R₀ B : ℝ} {K : ℝ≥0},
      0 < R₀ → 0 ≤ B →
      (∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      (∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
      ContDiffOn ℝ 2 w (halfSpace n) → ContinuousOn w (closure (halfSpace n)) →
      (∀ x ∈ frontier (halfSpace n), w x = 0) →
      (∀ x ∈ closure (halfSpace n), x ∉ closedBall 0 R₀ → w x = 0) →
      (∀ x ∈ halfSpace n, |w x| ≤ B ∧ ‖fderiv ℝ w x‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ B) →
      HolderOnWith K α (fun x => ∑ i, ∑ j, A i j *
        fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (halfSpace n) →
      HolderOnWith (C * (K : ℝ)).toNNReal α (iteratedFDeriv ℝ 2 w) (halfSpace n) := by
  obtain ⟨C_lap, hC_lap, hlap⟩ :=
    PaperLib.PDE.exists_holderOnWith_iteratedFDeriv_two_halfSpace_of_laplacian (n := n) hα hα1
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  let C : ℝ := C_lap * Lam ^ ((α : ℝ) / 2) * lam⁻¹ * lam ^ (-((α : ℝ) / 2))
  refine ⟨C, by positivity, fun {A w R₀ B K} hR₀ hB hA hA' hw hcont hbdry hsupp hbound hK => ?_⟩
  obtain ⟨e, he_half, he_symm, he_norm, hΔ⟩ :=
    exists_halfSpace_equiv_laplacian_comp_eq hlam hA hA'
  have he_pre : e ⁻¹' halfSpace n = halfSpace n := Set.ext he_half
  have he_maps : MapsTo e (halfSpace n) (halfSpace n) := fun y hy => (he_half y).2 hy
  have he_cl : e ⁻¹' closure (halfSpace n) = closure (halfSpace n) := by
    change e.toHomeomorph ⁻¹' closure (halfSpace n) = closure (halfSpace n)
    rw [e.toHomeomorph.preimage_closure]
    change closure (e ⁻¹' halfSpace n) = closure (halfSpace n)
    rw [he_pre]
  have he_fr : e ⁻¹' frontier (halfSpace n) = frontier (halfSpace n) := by
    change e.toHomeomorph ⁻¹' frontier (halfSpace n) = frontier (halfSpace n)
    rw [e.toHomeomorph.preimage_frontier]
    change frontier (e ⁻¹' halfSpace n) = frontier (halfSpace n)
    rw [he_pre]
  have he_maps_cl : MapsTo e (closure (halfSpace n)) (closure (halfSpace n)) := fun y hy => by
    rwa [← he_cl] at hy
  let v := w ∘ e
  have hv_cd : ContDiffOn ℝ 2 v (halfSpace n) := hw.comp e.contDiff.contDiffOn he_maps
  have hv_cont : ContinuousOn v (closure (halfSpace n)) :=
    hcont.comp e.continuous.continuousOn he_maps_cl
  have hv_bdry : ∀ y ∈ frontier (halfSpace n), v y = 0 := fun y hy => by
    apply hbdry (e y)
    rwa [← he_fr] at hy
  let R₀' : ℝ := R₀ / √lam + 1
  have hv_supp : ∀ y ∈ closure (halfSpace n), y ∉ closedBall 0 R₀' → v y = 0 := by
    intro y hy hball
    apply hsupp (e y) (he_maps_cl hy)
    intro hle
    have hny : ‖y‖ ≤ (√lam)⁻¹ * ‖e y‖ := by simpa using he_symm (e y)
    have hne : ‖e y‖ ≤ R₀ := mem_closedBall_zero_iff.1 hle
    have hle' : ‖y‖ ≤ R₀' := by
      have h1 : ‖e y‖ / √lam ≤ R₀ / √lam := div_le_div_of_nonneg_right hne (Real.sqrt_nonneg _)
      rw [inv_mul_eq_div] at hny
      dsimp only [R₀']
      linarith
    exact hball (mem_closedBall_zero_iff.2 hle')
  have he_op : ‖e.toContinuousLinearMap‖ ≤ √Lam :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) he_norm
  have he_symm_op : ‖e.symm.toContinuousLinearMap‖ ≤ (√lam)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) he_symm
  let B' : ℝ := B * max 1 (max (√Lam) Lam)
  have hv_bound : ∀ y ∈ halfSpace n,
      |v y| ≤ B' ∧ ‖fderiv ℝ v y‖ ≤ B' ∧ ‖iteratedFDeriv ℝ 2 v y‖ ≤ B' := by
    intro y hy
    have hwy := hbound (e y) (he_maps hy)
    have hcdw := hw.contDiffAt ((isOpen_halfSpace n).mem_nhds (he_maps hy))
    refine ⟨?_, ?_, ?_⟩
    · calc |w (e y)| ≤ B := hwy.1
        _ = B * 1 := (mul_one B).symm
        _ ≤ B' := mul_le_mul_of_nonneg_left (le_max_left _ _) hB
    · have hf1 : fderiv ℝ v y = (fderiv ℝ w (e y)).comp e.toContinuousLinearMap :=
        ((hcdw.differentiableAt (by norm_num)).hasFDerivAt.comp y
          e.toContinuousLinearMap.hasFDerivAt).fderiv
      rw [hf1]
      calc ‖(fderiv ℝ w (e y)).comp e.toContinuousLinearMap‖
          ≤ ‖fderiv ℝ w (e y)‖ * ‖e.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ B * √Lam := mul_le_mul hwy.2.1 he_op (norm_nonneg _) hB
        _ ≤ B' := mul_le_mul_of_nonneg_left
            ((le_max_left _ _).trans (le_max_right _ _)) hB
    · have hf2 := e.iteratedFDerivWithin_comp_right w uniqueDiffOn_univ (x := y) (mem_univ _) 2
      rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hf2
      rw [hf2]
      calc ‖(iteratedFDeriv ℝ 2 w (e y)).compContinuousLinearMap
              fun _ => e.toContinuousLinearMap‖
          ≤ ‖iteratedFDeriv ℝ 2 w (e y)‖ * ∏ _i : Fin 2, ‖e.toContinuousLinearMap‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ = ‖iteratedFDeriv ℝ 2 w (e y)‖ * ‖e.toContinuousLinearMap‖ ^ 2 := by simp [sq]
        _ ≤ B * (√Lam) ^ 2 := mul_le_mul hwy.2.2 (pow_le_pow_left₀ (norm_nonneg _) he_op 2)
            (sq_nonneg _) hB
        _ = B * Lam := by rw [Real.sq_sqrt hLam.le]
        _ ≤ B' := mul_le_mul_of_nonneg_left
            ((le_max_right _ _).trans (le_max_right _ _)) hB
  have hlip : LipschitzWith (√Lam).toNNReal e := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm, ← map_sub]
    exact he_norm _
  have hv_Δ : HolderOnWith (K * (Lam ^ ((α : ℝ) / 2)).toNNReal) α (Δ v) (halfSpace n) := by
    refine HolderOnWith.of_dist_le fun y hy y' hy' => ?_
    rw [hΔ w y (hw.contDiffAt ((isOpen_halfSpace n).mem_nhds (he_maps hy))),
      hΔ w y' (hw.contDiffAt ((isOpen_halfSpace n).mem_nhds (he_maps hy')))]
    have hc : K * (√Lam).toNNReal ^ (α : ℝ) = K * (Lam ^ ((α : ℝ) / 2)).toNNReal := by
      congr 1
      refine NNReal.eq ?_
      rw [NNReal.coe_rpow, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
        Real.coe_toNNReal _ (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hLam.le]
      ring_nf
    have hcomp := hK.comp (hlip.holderWith.holderOnWith (halfSpace n)) he_maps
    rw [mul_one, hc] at hcomp
    exact hcomp.dist_le hy hy'
  have hv_hol := hlap (by positivity : 0 < R₀') (by positivity : 0 ≤ B') hv_cd hv_cont hv_bdry
    hv_supp hv_bound hv_Δ
  have hu_hol := e.holderOnWith_iteratedFDeriv_of_comp_right (by rwa [he_pre])
  refine hu_hol.mono_const ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  have hes2 : ‖e.symm.toContinuousLinearMap‖ ^ 2 ≤ lam⁻¹ :=
    (pow_le_pow_left₀ (norm_nonneg _) he_symm_op 2).trans_eq
      (by rw [inv_pow, Real.sq_sqrt hlam.le])
  have hesα : ‖e.symm.toContinuousLinearMap‖ ^ (α : ℝ) ≤ lam ^ (-((α : ℝ) / 2)) :=
    (Real.rpow_le_rpow (norm_nonneg _) he_symm_op α.coe_nonneg).trans_eq (by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hlam.le, ← Real.rpow_mul hlam.le]
      ring_nf)
  calc C_lap * ((K : ℝ) * Lam ^ ((α : ℝ) / 2)) *
        ‖e.symm.toContinuousLinearMap‖ ^ 2 * ‖e.symm.toContinuousLinearMap‖ ^ (α : ℝ)
      ≤ C_lap * ((K : ℝ) * Lam ^ ((α : ℝ) / 2)) * lam⁻¹ * lam ^ (-((α : ℝ) / 2)) := by gcongr
    _ = C * (K : ℝ) := by dsimp only [C]; ring

/-! ### Part E: Localized variable-coefficient half-ball Schauder estimate -/

private theorem abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ A₁ A₂ B₁ B₂ : ℝ}
    (h1 : |a₁| ≤ A₁) (h2 : |b₂| ≤ B₂) (h3 : |a₁ - a₂| ≤ A₂) (h4 : |b₁ - b₂| ≤ B₁)
    (hA1 : 0 ≤ A₁) :
    |a₁ * b₁ - a₂ * b₂| ≤ A₁ * B₁ + A₂ * B₂ := by
  have heq : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul h1 h4 (abs_nonneg _) hA1)
    (mul_le_mul h3 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h3))

private theorem abs_fderiv_fderiv_apply_le {n : ℕ}
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (y u₁ u₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    |fderiv ℝ (fderiv ℝ f) y u₁ u₂| ≤ ‖iteratedFDeriv ℝ 2 f y‖ * ‖u₁‖ * ‖u₂‖ := by
  rw [← norm_fderiv_fderiv_eq_iteratedFDeriv_two f y, ← Real.norm_eq_abs]
  exact ((fderiv ℝ (fderiv ℝ f) y u₁).le_opNorm u₂).trans
    (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) y).le_opNorm u₁) (norm_nonneg u₂))

private theorem abs_fderiv_fderiv_sub_apply_le {n : ℕ}
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x y u₁ u₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    |fderiv ℝ (fderiv ℝ f) x u₁ u₂ - fderiv ℝ (fderiv ℝ f) y u₁ u₂| ≤
      ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ * ‖u₁‖ * ‖u₂‖ := by
  rw [← norm_fderiv_fderiv_sub, ← Real.norm_eq_abs]
  have h := (((fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) u₁).le_opNorm u₂).trans
    (mul_le_mul_of_nonneg_right
      ((fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y).le_opNorm u₁) (norm_nonneg u₂))
  simpa [sub_apply] using h

private theorem dist_ge_of_mem_tsupport_notMem_ball {n : ℕ}
    {ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {r₁ : ℝ}
    (hζ_tsupp : tsupport ζ ⊆ ball 0 (3 * r₁ / 4))
    {p q : EuclideanSpace ℝ (Fin (n + 1))} (hpζ : p ∈ tsupport ζ) (hqB : q ∉ ball 0 r₁) :
    r₁ / 4 ≤ dist p q := by
  have hp34 : ‖p‖ < 3 * r₁ / 4 := mem_ball_zero_iff.1 (hζ_tsupp hpζ)
  have hqr1 : r₁ ≤ ‖q‖ := not_lt.1 (mt mem_ball_zero_iff.2 hqB)
  have htri : ‖q‖ ≤ ‖p‖ + dist p q := by
    have h := norm_add_le p (q - p)
    rw [add_sub_cancel, norm_sub_rev] at h
    simpa [dist_eq_norm] using h
  linarith

private theorem tendsto_finset_sum_fin {m : ℕ} (s : Finset (Fin m))
    (f : Fin m → ℕ → ℝ) (l : Fin m → ℝ) (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun k => ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self _ _)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Freeze a uniformly elliptic Hölder matrix `a` on `halfSpace n ∩ ball 0 R` at the origin `0`. -/
private theorem exists_limit_matrix_elliptic {n : ℕ} {α : ℝ≥0} (hα : 0 < α)
    {lam Lam L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hEll : UniformlyEllipticOn (halfSpace n ∩ ball 0 R) a lam Lam)
    (ha : ∀ i j, HolderOnWith L.toNNReal α (fun y => a y i j) (halfSpace n ∩ ball 0 R)) :
    ∃ A₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      (∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ A₀.toQuadraticForm' ξ) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), A₀.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) ∧
      ∀ i j, ∀ y ∈ halfSpace n ∩ ball 0 R, |a y i j - A₀ i j| ≤ L * ‖y‖ ^ (α : ℝ) := by
  choose A₀_fn hA₀_lim hA₀_hol using fun i j =>
    exists_limit_zero_halfBall_of_holderOnWith hα hR (ha i j)
  let A₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of A₀_fn
  let seq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun k => (R / ((k : ℝ) + 2)) • EuclideanSpace.single 0 1
  have hseq : ∀ k, seq k ∈ halfSpace n ∩ ball 0 R := fun k => by
    refine ⟨?_, ?_⟩
    · rw [mem_halfSpace]
      simp only [seq, PiLp.smul_apply, smul_eq_mul]
      rw [show (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = 1 by simp, mul_one]
      positivity
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      simp only [PiLp.norm_single, norm_one, mul_one]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hlim : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)),
      Tendsto (fun k => (a (seq k)).toQuadraticForm' ξ) atTop (𝓝 (A₀.toQuadraticForm' ξ)) :=
    fun ξ => by
      simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
        A₀, Matrix.of_apply]
      refine tendsto_finset_sum_fin _ _ _ fun i _ => tendsto_finset_sum_fin _ _ _ fun j _ => ?_
      have h := (tendsto_const_nhds (x := ξ i)).mul ((hA₀_lim i j).mul
        (tendsto_const_nhds (x := ξ j)))
      simpa [mul_assoc] using h
  refine ⟨A₀,
    fun ξ => ge_of_tendsto (hlim ξ) (Eventually.of_forall fun k => hEll.lower_bound (hseq k) ξ),
    fun ξ => le_of_tendsto (hlim ξ) (Eventually.of_forall fun k => by
      rw [Matrix.toQuadraticForm'_apply]
      exact (le_abs_self _).trans ((hEll.upper_bound (hseq k) ξ ξ).trans_eq (by ring))),
    fun i j y hy => ?_⟩
  have h := hA₀_hol i j y hy
  rw [Real.coe_toNNReal _ hL] at h
  exact h

/-- Product rule for the second Fréchet derivative of `y ↦ ζ y * v y` on
`halfSpace n ∩ ball 0 R`. -/
private theorem halfBall_cutoff_d2_eq {n : ℕ} {R : ℝ}
    {ζ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hv_cd : ContDiffOn ℝ 2 v (halfSpace n ∩ ball 0 R))
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ halfSpace n ∩ ball 0 R)
    (u₁ u₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (fderiv ℝ (fun t => ζ t * v t)) y u₁ u₂ =
      ζ y * fderiv ℝ (fderiv ℝ v) y u₁ u₂ +
      fderiv ℝ ζ y u₁ * fderiv ℝ v y u₂ +
      fderiv ℝ ζ y u₂ * fderiv ℝ v y u₁ +
      fderiv ℝ (fderiv ℝ ζ) y u₁ u₂ * v y := by
  have hopen : IsOpen (halfSpace n ∩ ball 0 R) := (isOpen_halfSpace n).inter isOpen_ball
  have hcdv := hv_cd.contDiffAt (hopen.mem_nhds hy)
  have hcdζ := (hζ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt (x := y)
  have hf1 : fderiv ℝ (fun t => ζ t * v t) =ᶠ[𝓝 y]
      (fun t => ζ t • fderiv ℝ v t) + fun t => v t • fderiv ℝ ζ t := by
    filter_upwards [hopen.mem_nhds hy] with t ht
    have hdv := (hv_cd.contDiffAt (hopen.mem_nhds ht)).differentiableAt (by norm_num)
    have hdζ := (hζ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).differentiable
      (by norm_num) t
    change fderiv ℝ (ζ * v) t = _
    exact fderiv_mul hdζ hdv
  have hdv1 : DifferentiableAt ℝ (fderiv ℝ v) y :=
    (hcdv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdζ1 : DifferentiableAt ℝ (fderiv ℝ ζ) y :=
    (hcdζ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd1 : HasFDerivAt (fun t => ζ t • fderiv ℝ v t)
      (ζ y • fderiv ℝ (fderiv ℝ v) y + (fderiv ℝ ζ y).smulRight (fderiv ℝ v y)) y :=
    (hcdζ.differentiableAt (by norm_num)).hasFDerivAt.smul hdv1.hasFDerivAt
  have hd2 : HasFDerivAt (fun t => v t • fderiv ℝ ζ t)
      (v y • fderiv ℝ (fderiv ℝ ζ) y + (fderiv ℝ v y).smulRight (fderiv ℝ ζ y)) y :=
    (hcdv.differentiableAt (by norm_num)).hasFDerivAt.smul hdζ1.hasFDerivAt
  rw [hf1.fderiv_eq, (hd1.add hd2).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- Regularity, support, global `C²` bounds, and `C^{0,α}` lower-order bounds for `w = ζ * v`. -/
private theorem halfBall_cutoff_properties {n : ℕ} {α : ℝ≥0} (hα1 : α < 1)
    {R r₁ Mζ N : ℝ} (hR : 0 < R) (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < R)
    (hMζ_pos : 0 < Mζ) (hN : 0 ≤ N)
    {ζ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hζ_tsupp : tsupport ζ ⊆ ball 0 (3 * r₁ / 4))
    (hζ_norm : ∀ y, |ζ y| ≤ Mζ ∧ ‖fderiv ℝ ζ y‖ ≤ Mζ ∧ ‖iteratedFDeriv ℝ 2 ζ y‖ ≤ Mζ)
    (hv_cd : ContDiffOn ℝ 2 v (halfSpace n ∩ ball 0 R))
    (hv_cont : ContinuousOn v (closure (halfSpace n) ∩ ball 0 R))
    (hv_bdry : ∀ y ∈ frontier (halfSpace n) ∩ ball 0 R, v y = 0)
    (hv_b : ∀ y ∈ halfSpace n ∩ ball 0 R,
      |v y| ≤ N ∧ ‖fderiv ℝ v y‖ ≤ N ∧ ‖iteratedFDeriv ℝ 2 v y‖ ≤ N) :
    let w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y => ζ y * v y
    ContDiffOn ℝ 2 w (halfSpace n) ∧
    ContinuousOn w (closure (halfSpace n)) ∧
    (∀ y ∈ frontier (halfSpace n), w y = 0) ∧
    (∀ y ∈ closure (halfSpace n), y ∉ closedBall 0 r₁ → w y = 0) ∧
    (∀ y ∈ halfSpace n,
      |w y| ≤ 4 * Mζ * N ∧ ‖fderiv ℝ w y‖ ≤ 4 * Mζ * N ∧ ‖iteratedFDeriv ℝ 2 w y‖ ≤ 4 * Mζ * N) ∧
    (∀ t, t ∉ tsupport ζ → fderiv ℝ (fderiv ℝ w) t = 0 ∧ iteratedFDeriv ℝ 2 w t = 0) ∧
    HolderOnWith (N * (2 * R) ^ (1 - (α : ℝ))).toNNReal α v (halfSpace n ∩ ball 0 R) ∧
    HolderOnWith (N * (2 * R) ^ (1 - (α : ℝ))).toNNReal α
      (fderiv ℝ v) (halfSpace n ∩ ball 0 R) := by
  intro w
  let HBR : Set (EuclideanSpace ℝ (Fin (n + 1))) := halfSpace n ∩ ball 0 R
  have hHBR_open : IsOpen HBR := (isOpen_halfSpace n).inter isOpen_ball
  have hHBR_conv : Convex ℝ HBR := (convex_halfSpace n).inter (convex_ball 0 R)
  have htsupp_sub : tsupport ζ ⊆ ball 0 r₁ := hζ_tsupp.trans (ball_subset_ball (by linarith))
  have htsupp_R : tsupport ζ ⊆ ball 0 R := htsupp_sub.trans (ball_subset_ball hr₁_lt.le)
  have hw_zero_out : ∀ y, y ∉ tsupport ζ →
      w =ᶠ[𝓝 y] (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := fun y hy => by
    have hopen : IsOpen (tsupport ζ)ᶜ := (isClosed_tsupport ζ).isOpen_compl
    exact Filter.eventually_of_mem (hopen.mem_nhds hy) fun t ht => by
      simp [w, image_eq_zero_of_notMem_tsupport ht]
  have hzero_d2 : ∀ t, t ∉ tsupport ζ →
      fderiv ℝ (fderiv ℝ w) t = 0 ∧ iteratedFDeriv ℝ 2 w t = 0 := fun t ht => by
    have hev := hw_zero_out t ht
    refine ⟨?_, ?_⟩
    · have h1 : fderiv ℝ w =ᶠ[𝓝 t] 0 := hev.eventuallyEq_nhds.mono fun s hs => by
        rw [hs.fderiv_eq]; exact fderiv_const_apply 0
      rw [h1.fderiv_eq]; exact fderiv_const_apply 0
    · rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev 2).eq_of_nhds]; simp
  have hw_cd : ContDiffOn ℝ 2 w (halfSpace n) := by
    intro y hy
    by_cases hyB : y ∈ ball 0 R
    · exact ((hζ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt.mul
        (hv_cd.contDiffAt (hHBR_open.mem_nhds ⟨hy, hyB⟩))).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq
        (hw_zero_out y fun h => hyB (htsupp_R h))).contDiffWithinAt
  have hw_cont : ContinuousOn w (closure (halfSpace n)) := by
    intro y hy
    by_cases hyB : y ∈ ball 0 R
    · have h1 := hζ_cd.continuous.continuousAt.continuousWithinAt.mul
        (hv_cont.continuousWithinAt ⟨hy, hyB⟩)
      exact h1.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds hyB))
    · exact (continuousAt_const.congr
        (hw_zero_out y fun h => hyB (htsupp_R h)).symm).continuousWithinAt
  have hw_bdry : ∀ y ∈ frontier (halfSpace n), w y = 0 := fun y hy => by
    by_cases hyB : y ∈ ball 0 R
    · simp [w, hv_bdry y ⟨hy, hyB⟩]
    · simp [w, image_eq_zero_of_notMem_tsupport fun h => hyB (htsupp_R h)]
  have hw_supp : ∀ y ∈ closure (halfSpace n), y ∉ closedBall 0 r₁ → w y = 0 := fun y _ hy => by
    simp [w, image_eq_zero_of_notMem_tsupport fun h => hy (ball_subset_closedBall (htsupp_sub h))]
  have hw_bound : ∀ y ∈ halfSpace n,
      |w y| ≤ 4 * Mζ * N ∧ ‖fderiv ℝ w y‖ ≤ 4 * Mζ * N ∧ ‖iteratedFDeriv ℝ 2 w y‖ ≤ 4 * Mζ * N := by
    intro y hy
    by_cases hyB : y ∈ ball 0 R
    · have hyH : y ∈ HBR := ⟨hy, hyB⟩
      have hvb := hv_b y hyH
      have hζb := hζ_norm y
      have hcdv := hv_cd.contDiffAt (hHBR_open.mem_nhds hyH)
      have hcdζ := (hζ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt (x := y)
      refine ⟨?_, ?_, ?_⟩
      · calc |ζ y * v y| = |ζ y| * |v y| := abs_mul _ _
          _ ≤ Mζ * N := mul_le_mul hζb.1 hvb.1 (abs_nonneg _) hMζ_pos.le
          _ ≤ 4 * Mζ * N := by nlinarith
      · have hdv := hcdv.differentiableAt (by norm_num)
        have hdζ := hcdζ.differentiableAt (by norm_num)
        rw [show fderiv ℝ w y = ζ y • fderiv ℝ v y + v y • fderiv ℝ ζ y from by
          change fderiv ℝ (ζ * v) y = _
          exact fderiv_mul hdζ hdv]
        calc ‖ζ y • fderiv ℝ v y + v y • fderiv ℝ ζ y‖
            ≤ |ζ y| * ‖fderiv ℝ v y‖ + |v y| * ‖fderiv ℝ ζ y‖ := by
              simpa [norm_smul, Real.norm_eq_abs] using
                norm_add_le (ζ y • fderiv ℝ v y) (v y • fderiv ℝ ζ y)
          _ ≤ Mζ * N + N * Mζ := add_le_add
              (mul_le_mul hζb.1 hvb.2.1 (norm_nonneg _) hMζ_pos.le)
              (mul_le_mul hvb.1 hζb.2.1 (norm_nonneg _) hN)
          _ ≤ 4 * Mζ * N := by nlinarith
      · rw [← norm_fderiv_fderiv_eq_iteratedFDeriv_two]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u₁ => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u₂ => ?_
        rw [halfBall_cutoff_d2_eq hζ_cd hv_cd hyH u₁ u₂, Real.norm_eq_abs]
        have h2v : |fderiv ℝ (fderiv ℝ v) y u₁ u₂| ≤ N * ‖u₁‖ * ‖u₂‖ :=
          (abs_fderiv_fderiv_apply_le v y u₁ u₂).trans (by gcongr; exact hvb.2.2)
        have h2ζ : |fderiv ℝ (fderiv ℝ ζ) y u₁ u₂| ≤ Mζ * ‖u₁‖ * ‖u₂‖ :=
          (abs_fderiv_fderiv_apply_le ζ y u₁ u₂).trans (by gcongr; exact hζb.2.2)
        have h1v1 : |fderiv ℝ v y u₁| ≤ N * ‖u₁‖ := by
          simpa [Real.norm_eq_abs] using ((fderiv ℝ v y).le_opNorm u₁).trans
            (mul_le_mul_of_nonneg_right hvb.2.1 (norm_nonneg u₁))
        have h1v2 : |fderiv ℝ v y u₂| ≤ N * ‖u₂‖ := by
          simpa [Real.norm_eq_abs] using ((fderiv ℝ v y).le_opNorm u₂).trans
            (mul_le_mul_of_nonneg_right hvb.2.1 (norm_nonneg u₂))
        have h1ζ1 : |fderiv ℝ ζ y u₁| ≤ Mζ * ‖u₁‖ := by
          simpa [Real.norm_eq_abs] using ((fderiv ℝ ζ y).le_opNorm u₁).trans
            (mul_le_mul_of_nonneg_right hζb.2.1 (norm_nonneg u₁))
        have h1ζ2 : |fderiv ℝ ζ y u₂| ≤ Mζ * ‖u₂‖ := by
          simpa [Real.norm_eq_abs] using ((fderiv ℝ ζ y).le_opNorm u₂).trans
            (mul_le_mul_of_nonneg_right hζb.2.1 (norm_nonneg u₂))
        have t1 := abs_add_le (ζ y * fderiv ℝ (fderiv ℝ v) y u₁ u₂ +
          fderiv ℝ ζ y u₁ * fderiv ℝ v y u₂ + fderiv ℝ ζ y u₂ * fderiv ℝ v y u₁)
          (fderiv ℝ (fderiv ℝ ζ) y u₁ u₂ * v y)
        have t2 := abs_add_le (ζ y * fderiv ℝ (fderiv ℝ v) y u₁ u₂ +
          fderiv ℝ ζ y u₁ * fderiv ℝ v y u₂) (fderiv ℝ ζ y u₂ * fderiv ℝ v y u₁)
        have t3 := abs_add_le (ζ y * fderiv ℝ (fderiv ℝ v) y u₁ u₂)
          (fderiv ℝ ζ y u₁ * fderiv ℝ v y u₂)
        simp only [abs_mul] at t1 t2 t3
        have m1 := mul_le_mul hζb.1 h2v (abs_nonneg _) hMζ_pos.le
        have m2 := mul_le_mul h1ζ1 h1v2 (abs_nonneg _) (by positivity)
        have m3 := mul_le_mul h1ζ2 h1v1 (abs_nonneg _) (by positivity)
        have m4 := mul_le_mul h2ζ hvb.1 (abs_nonneg _) (by positivity)
        linarith
    · have hnot : y ∉ tsupport ζ := fun h => hyB (htsupp_R h)
      have hev := hw_zero_out y hnot
      have hw0 : w y = 0 := hev.self_of_nhds
      have hdw0 : fderiv ℝ w y = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
      rw [hw0, hdw0, (hzero_d2 y hnot).2, abs_zero, norm_zero, norm_zero]
      exact ⟨by positivity, by positivity, by positivity⟩
  have hHBR_dist : ∀ x ∈ HBR, ∀ y ∈ HBR, dist x y ≤ 2 * R := fun x hx y hy => by
    calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
      _ ≤ R + R := add_le_add (mem_ball.1 hx.2).le (mem_ball.1 hy.2).le
      _ = 2 * R := by ring
  have hv_lip0 : LipschitzOnWith N.toNNReal v HBR :=
    hHBR_conv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy => (hv_cd.contDiffAt (hHBR_open.mem_nhds hy)).differentiableAt (by norm_num))
      (fun y hy => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hN]
        exact (hv_b y hy).2.1)
  have hv_lip1 : LipschitzOnWith N.toNNReal (fderiv ℝ v) HBR :=
    hHBR_conv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy => ((hv_cd.contDiffAt (hHBR_open.mem_nhds hy)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero)
      (fun y hy => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hN,
          norm_fderiv_fderiv_eq_iteratedFDeriv_two]
        exact (hv_b y hy).2.2)
  have hv_hol0 : HolderOnWith (N * (2 * R) ^ (1 - (α : ℝ))).toNNReal α v HBR := by
    simpa [Real.coe_toNNReal _ hN] using
      holderOnWith_of_lipschitzOnWith_of_diam hv_lip0 (by positivity) hHBR_dist hα1.le
  have hv_hol1 : HolderOnWith (N * (2 * R) ^ (1 - (α : ℝ))).toNNReal α (fderiv ℝ v) HBR := by
    simpa [Real.coe_toNNReal _ hN] using
      holderOnWith_of_lipschitzOnWith_of_diam hv_lip1 (by positivity) hHBR_dist hα1.le
  exact ⟨hw_cd, hw_cont, hw_bdry, hw_supp, hw_bound, hzero_d2, hv_hol0, hv_hol1⟩

/-- `D²(ζ v)` has finite `α`-Hölder seminorm on `halfSpace n`. -/
private theorem halfBall_cutoff_memHolder {n : ℕ} {α K_v : ℝ≥0}
    {R r₁ Mζ N : ℝ} (hR : 0 < R) (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < R)
    (hMζ_pos : 0 < Mζ) (hN : 0 ≤ N)
    {ζ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hζ_tsupp : tsupport ζ ⊆ ball 0 (3 * r₁ / 4))
    (hζ_norm : ∀ y, |ζ y| ≤ Mζ ∧ ‖fderiv ℝ ζ y‖ ≤ Mζ ∧ ‖iteratedFDeriv ℝ 2 ζ y‖ ≤ Mζ)
    (hζ_h0 : HolderWith Mζ.toNNReal α ζ)
    (hζ_h1 : HolderWith Mζ.toNNReal α (fderiv ℝ ζ))
    (hζ_h2 : HolderWith Mζ.toNNReal α (iteratedFDeriv ℝ 2 ζ))
    (hv_cd : ContDiffOn ℝ 2 v (halfSpace n ∩ ball 0 R))
    (hv_b : ∀ y ∈ halfSpace n ∩ ball 0 R,
      |v y| ≤ N ∧ ‖fderiv ℝ v y‖ ≤ N ∧ ‖iteratedFDeriv ℝ 2 v y‖ ≤ N)
    (hv_hol0 : HolderOnWith (N * (2 * R) ^ (1 - (α : ℝ))).toNNReal α v (halfSpace n ∩ ball 0 R))
    (hv_hol1 : HolderOnWith (N * (2 * R) ^ (1 - (α : ℝ))).toNNReal α
      (fderiv ℝ v) (halfSpace n ∩ ball 0 R))
    (hv_hol2 : HolderOnWith K_v α (iteratedFDeriv ℝ 2 v) (halfSpace n ∩ ball 0 R))
    (hw_b2 : ∀ y ∈ halfSpace n, ‖iteratedFDeriv ℝ 2 (fun t => ζ t * v t) y‖ ≤ 4 * Mζ * N)
    (hzero_d2 : ∀ t, t ∉ tsupport ζ → iteratedFDeriv ℝ 2 (fun t => ζ t * v t) t = 0) :
    MemHolder α ((halfSpace n).domRestrict (iteratedFDeriv ℝ 2 (fun t => ζ t * v t))) := by
  let w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun t => ζ t * v t
  let dα : ℝ := (2 * R) ^ (1 - (α : ℝ))
  let δα : ℝ := (r₁ / 4) ^ (-(α : ℝ))
  let Kw_in : ℝ := Mζ * (K_v : ℝ) + Mζ * N + 3 * (Mζ * (N * dα) + Mζ * N)
  let Kw_out : ℝ := 4 * Mζ * N * δα
  have htsupp_sub : tsupport ζ ⊆ ball 0 r₁ := hζ_tsupp.trans (ball_subset_ball (by linarith))
  have hcross : ∀ p ∈ halfSpace n, ∀ q ∈ halfSpace n, p ∈ tsupport ζ → q ∉ ball 0 r₁ →
      dist (iteratedFDeriv ℝ 2 w p) (iteratedFDeriv ℝ 2 w q) ≤
        Kw_out * dist p q ^ (α : ℝ) := fun p hp q _ hpζ hqB => by
    rw [hzero_d2 q fun h => hqB (htsupp_sub h), dist_zero_right]
    have hdpq := dist_ge_of_mem_tsupport_notMem_ball hζ_tsupp hpζ hqB
    have hr14 : δα * (r₁ / 4) ^ (α : ℝ) = 1 := by
      dsimp only [δα]
      rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
    calc ‖iteratedFDeriv ℝ 2 w p‖ ≤ 4 * Mζ * N := hw_b2 p hp
      _ = 4 * Mζ * N * (δα * (r₁ / 4) ^ (α : ℝ)) := by rw [hr14, mul_one]
      _ = Kw_out * (r₁ / 4) ^ (α : ℝ) := by dsimp only [Kw_out]; ring
      _ ≤ Kw_out * dist p q ^ (α : ℝ) := by gcongr
  refine (HolderWith.restrict_iff.2 (HolderOnWith.of_dist_le (C := (max Kw_in Kw_out).toNNReal)
    fun x hx y hy => ?_)).memHolder
  rw [Real.coe_toNNReal _ (le_trans (by positivity : 0 ≤ Kw_out) (le_max_right _ _))]
  by_cases hxB : x ∈ ball 0 r₁
  · by_cases hyB : y ∈ ball 0 r₁
    · have hxH : x ∈ halfSpace n ∩ ball 0 R := ⟨hx, ball_subset_ball hr₁_lt.le hxB⟩
      have hyH : y ∈ halfSpace n ∩ ball 0 R := ⟨hy, ball_subset_ball hr₁_lt.le hyB⟩
      rw [dist_eq_norm, ← norm_fderiv_fderiv_sub]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left Kw_in Kw_out) (by positivity))
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u₁ => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u₂ => ?_
      rw [sub_apply, sub_apply, halfBall_cutoff_d2_eq hζ_cd hv_cd hxH u₁ u₂,
        halfBall_cutoff_d2_eq hζ_cd hv_cd hyH u₁ u₂, Real.norm_eq_abs]
      have hζx := hζ_norm x; have hvy := hv_b y hyH
      have hd_ζ0 : |ζ x - ζ y| ≤ Mζ * dist x y ^ (α : ℝ) := by
        have h := hζ_h0.dist_le x y
        rwa [Real.dist_eq, Real.coe_toNNReal _ hMζ_pos.le] at h
      have hd_ζ1 : ‖fderiv ℝ ζ x - fderiv ℝ ζ y‖ ≤ Mζ * dist x y ^ (α : ℝ) := by
        have h := hζ_h1.dist_le x y
        rwa [dist_eq_norm, Real.coe_toNNReal _ hMζ_pos.le] at h
      have hd_ζ2 : ‖iteratedFDeriv ℝ 2 ζ x - iteratedFDeriv ℝ 2 ζ y‖ ≤
          Mζ * dist x y ^ (α : ℝ) := by
        have h := hζ_h2.dist_le x y
        rwa [dist_eq_norm, Real.coe_toNNReal _ hMζ_pos.le] at h
      have hd_v0 : |v x - v y| ≤ N * dα * dist x y ^ (α : ℝ) := by
        have h := hv_hol0.dist_le hxH hyH
        rwa [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
      have hd_v1 : ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ N * dα * dist x y ^ (α : ℝ) := by
        have h := hv_hol1.dist_le hxH hyH
        rwa [dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h
      have hd_v2 : ‖iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 v y‖ ≤
          (K_v : ℝ) * dist x y ^ (α : ℝ) := by
        simpa [dist_eq_norm] using hv_hol2.dist_le hxH hyH
      have h2vy : |fderiv ℝ (fderiv ℝ v) y u₁ u₂| ≤ N * ‖u₁‖ * ‖u₂‖ :=
        (abs_fderiv_fderiv_apply_le v y u₁ u₂).trans (by have := hvy.2.2; gcongr)
      have h2vd : |fderiv ℝ (fderiv ℝ v) x u₁ u₂ - fderiv ℝ (fderiv ℝ v) y u₁ u₂| ≤
          (K_v : ℝ) * dist x y ^ (α : ℝ) * ‖u₁‖ * ‖u₂‖ :=
        (abs_fderiv_fderiv_sub_apply_le v x y u₁ u₂).trans (by gcongr)
      have ht1 := abs_mul_sub_mul_le hζx.1 h2vy hd_ζ0 h2vd hMζ_pos.le
      have h1ζx : ∀ u, |fderiv ℝ ζ x u| ≤ Mζ * ‖u‖ := fun u => by
        simpa [Real.norm_eq_abs] using ((fderiv ℝ ζ x).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right hζx.2.1 (norm_nonneg u))
      have h1vy : ∀ u, |fderiv ℝ v y u| ≤ N * ‖u‖ := fun u => by
        simpa [Real.norm_eq_abs] using ((fderiv ℝ v y).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right hvy.2.1 (norm_nonneg u))
      have h1ζd : ∀ u, |fderiv ℝ ζ x u - fderiv ℝ ζ y u| ≤ Mζ * dist x y ^ (α : ℝ) * ‖u‖ :=
        fun u => by
          simpa [Real.norm_eq_abs, sub_apply] using
            ((fderiv ℝ ζ x - fderiv ℝ ζ y).le_opNorm u).trans
              (mul_le_mul_of_nonneg_right hd_ζ1 (norm_nonneg u))
      have h1vd : ∀ u, |fderiv ℝ v x u - fderiv ℝ v y u| ≤
          N * dα * dist x y ^ (α : ℝ) * ‖u‖ := fun u => by
        simpa [Real.norm_eq_abs, sub_apply] using ((fderiv ℝ v x - fderiv ℝ v y).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right hd_v1 (norm_nonneg u))
      have ht2 := abs_mul_sub_mul_le (h1ζx u₁) (h1vy u₂) (h1ζd u₁) (h1vd u₂) (by positivity)
      have ht3 := abs_mul_sub_mul_le (h1ζx u₂) (h1vy u₁) (h1ζd u₂) (h1vd u₁) (by positivity)
      have h2ζx : |fderiv ℝ (fderiv ℝ ζ) x u₁ u₂| ≤ Mζ * ‖u₁‖ * ‖u₂‖ :=
        (abs_fderiv_fderiv_apply_le ζ x u₁ u₂).trans (by have := hζx.2.2; gcongr)
      have h2ζd : |fderiv ℝ (fderiv ℝ ζ) x u₁ u₂ - fderiv ℝ (fderiv ℝ ζ) y u₁ u₂| ≤
          Mζ * dist x y ^ (α : ℝ) * ‖u₁‖ * ‖u₂‖ :=
        (abs_fderiv_fderiv_sub_apply_le ζ x y u₁ u₂).trans (by gcongr)
      have ht4 := abs_mul_sub_mul_le h2ζx hvy.1 h2ζd hd_v0 (by positivity)
      have h4split : ∀ (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℝ),
          |(p₁ + p₂ + p₃ + p₄) - (q₁ + q₂ + q₃ + q₄)| ≤
            |p₁ - q₁| + |p₂ - q₂| + |p₃ - q₃| + |p₄ - q₄| := fun p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ => by
        have heq : (p₁ + p₂ + p₃ + p₄) - (q₁ + q₂ + q₃ + q₄) =
            (p₁ - q₁) + (p₂ - q₂) + (p₃ - q₃) + (p₄ - q₄) := by ring
        rw [heq]
        linarith [abs_add_le ((p₁ - q₁) + (p₂ - q₂) + (p₃ - q₃)) (p₄ - q₄),
          abs_add_le ((p₁ - q₁) + (p₂ - q₂)) (p₃ - q₃), abs_add_le (p₁ - q₁) (p₂ - q₂)]
      refine (h4split _ _ _ _ _ _ _ _).trans ?_
      dsimp only [Kw_in]
      linarith
    · by_cases hxζ : x ∈ tsupport ζ
      · exact (hcross x hx y hy hxζ hyB).trans (by gcongr; exact le_max_right _ _)
      · rw [hzero_d2 x hxζ, hzero_d2 y fun h => hyB (htsupp_sub h), dist_self]
        positivity
  · by_cases hyB : y ∈ ball 0 r₁
    · by_cases hyζ : y ∈ tsupport ζ
      · rw [dist_comm, dist_comm x y]
        exact (hcross y hy x hx hyζ hxB).trans (by gcongr; exact le_max_right _ _)
      · rw [hzero_d2 x fun h => hxB (htsupp_sub h), hzero_d2 y hyζ, dist_self]
        positivity
    · rw [hzero_d2 x fun h => hxB (htsupp_sub h), hzero_d2 y fun h => hyB (htsupp_sub h),
        dist_self]
      positivity

/-- Hölder estimate for the frozen-coefficient perturbation term
`g₁(y) = ∑ᵢⱼ (A₀ᵢⱼ - aᵢⱼ(y)) ∂ᵢ∂ⱼw`. -/
private theorem halfBall_perturbation_holder {n : ℕ} {α J : ℝ≥0}
    {L R r₁ B_fac N : ℝ} (hL : 0 ≤ L) (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < R)
    (hB_fac : 0 < B_fac) (hN : 0 ≤ N)
    {A₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {ζ w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (ha_hol : ∀ i j, HolderOnWith L.toNNReal α (fun y => a y i j) (halfSpace n ∩ ball 0 R))
    (hA₀_hol : ∀ i j, ∀ y ∈ halfSpace n ∩ ball 0 R, |a y i j - A₀ i j| ≤ L * ‖y‖ ^ (α : ℝ))
    (hζ_tsupp : tsupport ζ ⊆ ball 0 (3 * r₁ / 4))
    (hw_b2 : ∀ y ∈ halfSpace n, ‖iteratedFDeriv ℝ 2 w y‖ ≤ B_fac * N)
    (hzero_d2 : ∀ t, t ∉ tsupport ζ → fderiv ℝ (fderiv ℝ w) t = 0)
    (hJ : HolderOnWith J α (iteratedFDeriv ℝ 2 w) (halfSpace n)) :
    let δα : ℝ := (r₁ / 4) ^ (-(α : ℝ))
    let K₁_fac : ℝ := ((n : ℝ) + 1) ^ 2 * L * B_fac * (1 + r₁ ^ (α : ℝ) * δα)
    let g₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y =>
      ∑ i, ∑ j, (A₀ i j - a y i j) *
        fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    ∀ x ∈ halfSpace n, ∀ y ∈ halfSpace n,
      |g₁ x - g₁ y| ≤ (((n : ℝ) + 1) ^ 2 * L * r₁ ^ (α : ℝ) * (J : ℝ) +
        K₁_fac * N) * dist x y ^ (α : ℝ) := by
  intro δα K₁_fac g₁
  have htsupp_sub : tsupport ζ ⊆ ball 0 r₁ := hζ_tsupp.trans (ball_subset_ball (by linarith))
  have hg₁_zero : ∀ t, t ∉ tsupport ζ → g₁ t = 0 := fun t ht => by
    simp [g₁, hzero_d2 t ht]
  have hw_e : ∀ p ∈ halfSpace n, ∀ i j : Fin (n + 1),
      |fderiv ℝ (fderiv ℝ w) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        B_fac * N := fun p hp i j => by
    simpa using (abs_fderiv_fderiv_apply_le w p
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).trans
      (by simpa using hw_b2 p hp)
  have ha_rad : ∀ p ∈ halfSpace n, p ∈ ball 0 r₁ → ∀ i j,
      |A₀ i j - a p i j| ≤ L * r₁ ^ (α : ℝ) := fun p hp hp1 i j => by
    rw [abs_sub_comm]
    exact (hA₀_hol i j p ⟨hp, ball_subset_ball hr₁_lt.le hp1⟩).trans
      (by gcongr; exact (mem_ball_zero_iff.1 hp1).le)
  have hg₁_cross : ∀ p ∈ halfSpace n, ∀ q ∈ halfSpace n, p ∈ tsupport ζ → q ∉ ball 0 r₁ →
      |g₁ p - g₁ q| ≤ K₁_fac * N * dist p q ^ (α : ℝ) := fun p hp q _ hpζ hqB => by
    rw [hg₁_zero q fun h => hqB (htsupp_sub h), sub_zero]
    simp only [g₁]
    have hsum : |∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (A₀ i j - a p i j) *
        fderiv ℝ (fderiv ℝ w) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        ((n : ℝ) + 1) ^ 2 * (L * r₁ ^ (α : ℝ) * (B_fac * N)) := by
      calc _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            |A₀ i j - a p i j| * |fderiv ℝ (fderiv ℝ w) p
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs
              (fun j => (A₀ i j - a p i j) * fderiv ℝ (fderiv ℝ w) p
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Finset.univ
        _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), L * r₁ ^ (α : ℝ) * (B_fac * N) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul (ha_rad p hp (htsupp_sub hpζ) i j) (hw_e p hp i j)
                (abs_nonneg _) (by positivity)
        _ = ((n : ℝ) + 1) ^ 2 * (L * r₁ ^ (α : ℝ) * (B_fac * N)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have hdpq := dist_ge_of_mem_tsupport_notMem_ball hζ_tsupp hpζ hqB
    have hr14 : δα * (r₁ / 4) ^ (α : ℝ) = 1 := by
      dsimp only [δα]
      rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
    calc _ ≤ ((n : ℝ) + 1) ^ 2 * (L * r₁ ^ (α : ℝ) * (B_fac * N)) := hsum
      _ = ((n : ℝ) + 1) ^ 2 * L * B_fac * (r₁ ^ (α : ℝ) * δα) * N * (r₁ / 4) ^ (α : ℝ) := by
          calc _ = ((n : ℝ) + 1) ^ 2 * L * B_fac * r₁ ^ (α : ℝ) * N * 1 := by ring
            _ = ((n : ℝ) + 1) ^ 2 * L * B_fac * r₁ ^ (α : ℝ) * N *
                  (δα * (r₁ / 4) ^ (α : ℝ)) := by rw [hr14]
            _ = _ := by ring
      _ ≤ K₁_fac * N * dist p q ^ (α : ℝ) := by
          dsimp only [K₁_fac]
          have hle1 : r₁ ^ (α : ℝ) * δα ≤ 1 + r₁ ^ (α : ℝ) * δα := by linarith
          gcongr
  intro x hx y hy
  by_cases hx1 : x ∈ ball 0 r₁
  · by_cases hy1 : y ∈ ball 0 r₁
    · have hxR : x ∈ ball 0 R := ball_subset_ball hr₁_lt.le hx1
      have hyR : y ∈ ball 0 R := ball_subset_ball hr₁_lt.le hy1
      simp only [g₁]
      rw [← Finset.sum_sub_distrib]
      calc |∑ i : Fin (n + 1), (∑ j : Fin (n + 1), (A₀ i j - a x i j) *
            fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
            ∑ j : Fin (n + 1), (A₀ i j - a y i j) *
            fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))|
          ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            |(A₀ i j - a x i j) * fderiv ℝ (fderiv ℝ w) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
              (A₀ i j - a y i j) * fderiv ℝ (fderiv ℝ w) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [← Finset.sum_sub_distrib]
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1),
            (L * r₁ ^ (α : ℝ) * (J : ℝ) + L * (B_fac * N)) * dist x y ^ (α : ℝ) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have ha_xy : |(A₀ i j - a x i j) - (A₀ i j - a y i j)| ≤ L * dist x y ^ (α : ℝ) := by
              have h := (ha_hol i j).dist_le ⟨hx, hxR⟩ ⟨hy, hyR⟩
              rw [Real.dist_eq, Real.coe_toNNReal _ hL] at h
              simpa [sub_sub_sub_cancel_left, abs_sub_comm] using h
            have hw_xy : |fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) -
                fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)| ≤ (J : ℝ) * dist x y ^ (α : ℝ) := by
              have h2 := hJ.dist_le hx hy
              rw [dist_eq_norm] at h2
              simpa using (abs_fderiv_fderiv_sub_apply_le w x y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).trans (by simpa using h2)
            have htot := abs_mul_sub_mul_le (ha_rad x hx hx1 i j) (hw_e y hy i j)
              ha_xy hw_xy (by positivity)
            linarith
        _ ≤ (((n : ℝ) + 1) ^ 2 * L * r₁ ^ (α : ℝ) * (J : ℝ) +
              K₁_fac * N) * dist x y ^ (α : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            have hle1 : ((n : ℝ) + 1) ^ 2 * L * B_fac * N ≤ K₁_fac * N := by
              dsimp only [K₁_fac]
              have hge : 1 ≤ 1 + r₁ ^ (α : ℝ) * δα := le_add_of_nonneg_right (by positivity)
              nlinarith [mul_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) ^ 2 * L * B_fac) hN]
            have hnon : 0 ≤ dist x y ^ (α : ℝ) := by positivity
            nlinarith
    · by_cases hxζ : x ∈ tsupport ζ
      · refine (hg₁_cross x hx y hy hxζ hy1).trans ?_
        have hnon : 0 ≤ dist x y ^ (α : ℝ) := by positivity
        have hJnon : 0 ≤ ((n : ℝ) + 1) ^ 2 * L * r₁ ^ (α : ℝ) * (J : ℝ) := by positivity
        nlinarith
      · rw [hg₁_zero x hxζ, hg₁_zero y fun h => hy1 (htsupp_sub h), sub_self, abs_zero]
        positivity
  · by_cases hy1 : y ∈ ball 0 r₁
    · by_cases hyζ : y ∈ tsupport ζ
      · rw [abs_sub_comm, dist_comm x y]
        refine (hg₁_cross y hy x hx hyζ hx1).trans ?_
        have hnon : 0 ≤ dist y x ^ (α : ℝ) := by positivity
        have hJnon : 0 ≤ ((n : ℝ) + 1) ^ 2 * L * r₁ ^ (α : ℝ) * (J : ℝ) := by positivity
        nlinarith
      · rw [hg₁_zero x fun h => hx1 (htsupp_sub h), hg₁_zero y hyζ, sub_self, abs_zero]
        positivity
    · rw [hg₁_zero x fun h => hx1 (htsupp_sub h), hg₁_zero y fun h => hy1 (htsupp_sub h),
        sub_self, abs_zero]
      positivity

/-- Hölder estimate for the localized operator + commutator term `g₂(y) = ∑ᵢⱼ aᵢⱼ(y) ∂ᵢ∂ⱼ(ζ v)`. -/
private theorem halfBall_commutator_holder {n : ℕ} {α : ℝ≥0}
    {L R r₁ Mζ Mf N : ℝ} (hL : 0 ≤ L) (hR : 0 < R) (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < R)
    (hMζ_pos : 0 < Mζ) (hMf : 0 ≤ Mf) (hN : 0 ≤ N)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {ζ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (ha : ∀ i j, (∀ y ∈ halfSpace n ∩ ball 0 R, |a y i j| ≤ L) ∧
      HolderOnWith L.toNNReal α (fun y => a y i j) (halfSpace n ∩ ball 0 R))
    (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hζ_tsupp : tsupport ζ ⊆ ball 0 (3 * r₁ / 4))
    (hζ_norm : ∀ y, |ζ y| ≤ Mζ ∧ ‖fderiv ℝ ζ y‖ ≤ Mζ ∧ ‖iteratedFDeriv ℝ 2 ζ y‖ ≤ Mζ)
    (hζ_h0 : HolderWith Mζ.toNNReal α ζ)
    (hζ_h1 : HolderWith Mζ.toNNReal α (fderiv ℝ ζ))
    (hζ_h2 : HolderWith Mζ.toNNReal α (iteratedFDeriv ℝ 2 ζ))
    (hv_cd : ContDiffOn ℝ 2 v (halfSpace n ∩ ball 0 R))
    (hv_b : ∀ y ∈ halfSpace n ∩ ball 0 R,
      |v y| ≤ N ∧ ‖fderiv ℝ v y‖ ≤ N ∧ ‖iteratedFDeriv ℝ 2 v y‖ ≤ N)
    (hv_hol0 : HolderOnWith (N * (2 * R) ^ (1 - (α : ℝ))).toNNReal α v (halfSpace n ∩ ball 0 R))
    (hv_hol1 : HolderOnWith (N * (2 * R) ^ (1 - (α : ℝ))).toNNReal α
      (fderiv ℝ v) (halfSpace n ∩ ball 0 R))
    (hLv_b : ∀ y ∈ halfSpace n ∩ ball 0 R,
      |∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ v) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ Mf)
    (hLv_hol : HolderOnWith Mf.toNNReal α (fun y => ∑ i, ∑ j, a y i j *
      fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (halfSpace n ∩ ball 0 R))
    (hzero_d2 : ∀ t, t ∉ tsupport ζ → fderiv ℝ (fderiv ℝ (fun s => ζ s * v s)) t = 0) :
    let dα : ℝ := (2 * R) ^ (1 - (α : ℝ))
    let δα : ℝ := (r₁ / 4) ^ (-(α : ℝ))
    let K₂_in : ℝ := Mζ * (2 + 4 * ((n : ℝ) + 1) ^ 2 * L * (2 + dα))
    let K₂_sup : ℝ := Mζ * (1 + 3 * ((n : ℝ) + 1) ^ 2 * L)
    let K₂_fac : ℝ := max K₂_in (K₂_sup * δα)
    let g₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y =>
      ∑ i, ∑ j, a y i j *
        fderiv ℝ (fderiv ℝ (fun s => ζ s * v s)) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    ∀ x ∈ halfSpace n, ∀ y ∈ halfSpace n,
      |g₂ x - g₂ y| ≤ K₂_fac * (Mf + N) * dist x y ^ (α : ℝ) := by
  intro dα δα K₂_in K₂_sup K₂_fac g₂
  let HBR : Set (EuclideanSpace ℝ (Fin (n + 1))) := halfSpace n ∩ ball 0 R
  have htsupp_sub : tsupport ζ ⊆ ball 0 r₁ := hζ_tsupp.trans (ball_subset_ball (by linarith))
  have htsupp_R : tsupport ζ ⊆ ball 0 R := htsupp_sub.trans (ball_subset_ball hr₁_lt.le)
  let Bterm : EuclideanSpace ℝ (Fin (n + 1)) → Fin (n + 1) → Fin (n + 1) → ℝ := fun y i j =>
    fderiv ℝ ζ y (EuclideanSpace.single i 1) * fderiv ℝ v y (EuclideanSpace.single j 1) +
    fderiv ℝ ζ y (EuclideanSpace.single j 1) * fderiv ℝ v y (EuclideanSpace.single i 1) +
    fderiv ℝ (fderiv ℝ ζ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * v y
  have hg₂_eq : ∀ y ∈ HBR, g₂ y =
      ζ y * (∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ v) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      ∑ i, ∑ j, a y i j * Bterm y i j := fun y hy => by
    simp only [g₂, Bterm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [halfBall_cutoff_d2_eq hζ_cd hv_cd hy
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)]
    ring
  have hg₂_zero : ∀ t, t ∉ tsupport ζ → g₂ t = 0 := fun t ht => by
    simp [g₂, hzero_d2 t ht]
  have hBterm_le : ∀ p ∈ HBR, ∀ i j, |Bterm p i j| ≤ 3 * Mζ * N := fun p hp i j => by
    have hζp := hζ_norm p; have hvp := hv_b p hp
    have hζ1 : ∀ k, |fderiv ℝ ζ p (EuclideanSpace.single k 1)| ≤ Mζ := fun k => by
      simpa [Real.norm_eq_abs] using ((fderiv ℝ ζ p).le_opNorm
        (EuclideanSpace.single k 1)).trans (by simpa using hζp.2.1)
    have hv1 : ∀ k, |fderiv ℝ v p (EuclideanSpace.single k 1)| ≤ N := fun k => by
      simpa [Real.norm_eq_abs] using ((fderiv ℝ v p).le_opNorm
        (EuclideanSpace.single k 1)).trans (by simpa using hvp.2.1)
    have hζ2 : |fderiv ℝ (fderiv ℝ ζ) p (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)| ≤ Mζ := by
      simpa using (abs_fderiv_fderiv_apply_le ζ p
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).trans
        (by simpa using hζp.2.2)
    have t1 := abs_add_le
      (fderiv ℝ ζ p (EuclideanSpace.single i 1) * fderiv ℝ v p (EuclideanSpace.single j 1) +
       fderiv ℝ ζ p (EuclideanSpace.single j 1) * fderiv ℝ v p (EuclideanSpace.single i 1))
      (fderiv ℝ (fderiv ℝ ζ) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * v p)
    have t2 := abs_add_le
      (fderiv ℝ ζ p (EuclideanSpace.single i 1) * fderiv ℝ v p (EuclideanSpace.single j 1))
      (fderiv ℝ ζ p (EuclideanSpace.single j 1) * fderiv ℝ v p (EuclideanSpace.single i 1))
    simp only [abs_mul] at t1 t2
    have m1 := mul_le_mul (hζ1 i) (hv1 j) (abs_nonneg _) hMζ_pos.le
    have m2 := mul_le_mul (hζ1 j) (hv1 i) (abs_nonneg _) hMζ_pos.le
    have m3 := mul_le_mul hζ2 hvp.1 (abs_nonneg _) hMζ_pos.le
    dsimp only [Bterm]; linarith
  have hg₂_sup : ∀ p ∈ HBR, |g₂ p| ≤ K₂_sup * (Mf + N) := fun p hp => by
    rw [hg₂_eq p hp]
    refine (abs_add_le _ _).trans ?_
    have hterm1 : |ζ p * ∑ i, ∑ j, a p i j * fderiv ℝ (fderiv ℝ v) p
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ Mζ * Mf := by
      rw [abs_mul]
      exact mul_le_mul (hζ_norm p).1 (hLv_b p hp) (abs_nonneg _) hMζ_pos.le
    have hterm2 : |∑ i : Fin (n + 1), ∑ j : Fin (n + 1), a p i j * Bterm p i j| ≤
        ((n : ℝ) + 1) ^ 2 * L * (3 * Mζ * N) := by
      calc _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), |a p i j| * |Bterm p i j| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            simpa [abs_mul] using
              Finset.abs_sum_le_sum_abs (fun j => a p i j * Bterm p i j) Finset.univ
        _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), L * (3 * Mζ * N) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul ((ha i j).1 p hp) (hBterm_le p hp i j) (abs_nonneg _) hL
        _ = ((n : ℝ) + 1) ^ 2 * L * (3 * Mζ * N) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    dsimp only [K₂_sup]
    nlinarith [mul_nonneg hMζ_pos.le hMf,
      mul_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) ^ 2 * L * Mζ) hMf,
      mul_nonneg hMζ_pos.le hN]
  have hg₂_cross : ∀ p ∈ halfSpace n, ∀ q ∈ halfSpace n, p ∈ tsupport ζ → q ∉ ball 0 r₁ →
      |g₂ p - g₂ q| ≤ K₂_sup * δα * (Mf + N) * dist p q ^ (α : ℝ) := fun p hp q _ hpζ hqB => by
    rw [hg₂_zero q fun h => hqB (htsupp_sub h), sub_zero]
    have hdpq := dist_ge_of_mem_tsupport_notMem_ball hζ_tsupp hpζ hqB
    have hr14 : δα * (r₁ / 4) ^ (α : ℝ) = 1 := by
      dsimp only [δα]
      rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
    calc |g₂ p| ≤ K₂_sup * (Mf + N) := hg₂_sup p ⟨hp, htsupp_R hpζ⟩
      _ = K₂_sup * δα * (Mf + N) * (r₁ / 4) ^ (α : ℝ) := by
          calc _ = K₂_sup * (Mf + N) * 1 := by ring
            _ = K₂_sup * (Mf + N) * (δα * (r₁ / 4) ^ (α : ℝ)) := by rw [hr14]
            _ = _ := by ring
      _ ≤ K₂_sup * δα * (Mf + N) * dist p q ^ (α : ℝ) := by gcongr
  intro x hx y hy
  by_cases hx1 : x ∈ ball 0 r₁
  · by_cases hy1 : y ∈ ball 0 r₁
    · have hxH : x ∈ HBR := ⟨hx, ball_subset_ball hr₁_lt.le hx1⟩
      have hyH : y ∈ HBR := ⟨hy, ball_subset_ball hr₁_lt.le hy1⟩
      rw [hg₂_eq x hxH, hg₂_eq y hyH]
      have hζx := hζ_norm x; have hvy := hv_b y hyH
      have hd_ζ0 : |ζ x - ζ y| ≤ Mζ * dist x y ^ (α : ℝ) := by
        have h := hζ_h0.dist_le x y
        rwa [Real.dist_eq, Real.coe_toNNReal _ hMζ_pos.le] at h
      have hd_ζ1 : ‖fderiv ℝ ζ x - fderiv ℝ ζ y‖ ≤ Mζ * dist x y ^ (α : ℝ) := by
        have h := hζ_h1.dist_le x y
        rwa [dist_eq_norm, Real.coe_toNNReal _ hMζ_pos.le] at h
      have hd_ζ2 : ‖iteratedFDeriv ℝ 2 ζ x - iteratedFDeriv ℝ 2 ζ y‖ ≤
          Mζ * dist x y ^ (α : ℝ) := by
        have h := hζ_h2.dist_le x y
        rwa [dist_eq_norm, Real.coe_toNNReal _ hMζ_pos.le] at h
      have hd_v0 : |v x - v y| ≤ N * dα * dist x y ^ (α : ℝ) := by
        have h := hv_hol0.dist_le hxH hyH
        rwa [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
      have hd_v1 : ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ N * dα * dist x y ^ (α : ℝ) := by
        have h := hv_hol1.dist_le hxH hyH
        rwa [dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h
      have hd_Lv : |(∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
          (∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ v) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤
          Mf * dist x y ^ (α : ℝ) := by
        have h := hLv_hol.dist_le hxH hyH
        rwa [Real.dist_eq, Real.coe_toNNReal _ hMf] at h
      have hterm1 := abs_mul_sub_mul_le hζx.1 (hLv_b y hyH) hd_ζ0 hd_Lv hMζ_pos.le
      have hterm2 : |∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (a x i j * Bterm x i j - a y i j * Bterm y i j)| ≤
          ((n : ℝ) + 1) ^ 2 * L * (4 * Mζ * (2 + dα) * N) * dist x y ^ (α : ℝ) := by
        calc
          _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1),
              L * (4 * Mζ * (2 + dα) * N) * dist x y ^ (α : ℝ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            have ha_xy : |a x i j - a y i j| ≤ L * dist x y ^ (α : ℝ) := by
              have h := (ha i j).2.dist_le hxH hyH
              rwa [Real.dist_eq, Real.coe_toNNReal _ hL] at h
            have hζ1x : ∀ k, |fderiv ℝ ζ x (EuclideanSpace.single k 1)| ≤ Mζ := fun k => by
              simpa [Real.norm_eq_abs] using ((fderiv ℝ ζ x).le_opNorm
                (EuclideanSpace.single k 1)).trans (by simpa using hζx.2.1)
            have hv1y : ∀ k, |fderiv ℝ v y (EuclideanSpace.single k 1)| ≤ N := fun k => by
              simpa [Real.norm_eq_abs] using ((fderiv ℝ v y).le_opNorm
                (EuclideanSpace.single k 1)).trans (by simpa using hvy.2.1)
            have hζ1d : ∀ k, |fderiv ℝ ζ x (EuclideanSpace.single k 1) -
                fderiv ℝ ζ y (EuclideanSpace.single k 1)| ≤ Mζ * dist x y ^ (α : ℝ) := fun k => by
              simpa [Real.norm_eq_abs, sub_apply] using ((fderiv ℝ ζ x - fderiv ℝ ζ y).le_opNorm
                (EuclideanSpace.single k 1)).trans (by simpa using hd_ζ1)
            have hv1d : ∀ k, |fderiv ℝ v x (EuclideanSpace.single k 1) -
                fderiv ℝ v y (EuclideanSpace.single k 1)| ≤
                N * dα * dist x y ^ (α : ℝ) := fun k => by
              simpa [Real.norm_eq_abs, sub_apply] using ((fderiv ℝ v x - fderiv ℝ v y).le_opNorm
                (EuclideanSpace.single k 1)).trans (by simpa using hd_v1)
            have hζ2x : |fderiv ℝ (fderiv ℝ ζ) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)| ≤ Mζ := by
              simpa using (abs_fderiv_fderiv_apply_le ζ x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).trans
                (by simpa using hζx.2.2)
            have hζ2d : |fderiv ℝ (fderiv ℝ ζ) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) -
                fderiv ℝ (fderiv ℝ ζ) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)| ≤ Mζ * dist x y ^ (α : ℝ) := by
              simpa using (abs_fderiv_fderiv_sub_apply_le ζ x y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).trans
                (by simpa using hd_ζ2)
            have hp1 := abs_mul_sub_mul_le (hζ1x i) (hv1y j) (hζ1d i) (hv1d j) hMζ_pos.le
            have hp2 := abs_mul_sub_mul_le (hζ1x j) (hv1y i) (hζ1d j) (hv1d i) hMζ_pos.le
            have hp3 := abs_mul_sub_mul_le hζ2x hvy.1 hζ2d hd_v0 hMζ_pos.le
            have hBd : |Bterm x i j - Bterm y i j| ≤
                (3 * Mζ * (1 + dα) * N) * dist x y ^ (α : ℝ) := by
              have h3 : ∀ (p₁ p₂ p₃ q₁ q₂ q₃ : ℝ),
                  |(p₁ + p₂ + p₃) - (q₁ + q₂ + q₃)| ≤ |p₁ - q₁| + |p₂ - q₂| + |p₃ - q₃| :=
                fun p₁ p₂ p₃ q₁ q₂ q₃ => by
                  have heq : (p₁ + p₂ + p₃) - (q₁ + q₂ + q₃) =
                      (p₁ - q₁) + (p₂ - q₂) + (p₃ - q₃) := by ring
                  rw [heq]
                  linarith [abs_add_le ((p₁ - q₁) + (p₂ - q₂)) (p₃ - q₃),
                    abs_add_le (p₁ - q₁) (p₂ - q₂)]
              dsimp only [Bterm]
              exact (h3 _ _ _ _ _ _).trans (by linarith)
            have htot := abs_mul_sub_mul_le ((ha i j).1 x hxH) (hBterm_le y hyH i j) ha_xy hBd hL
            have hMζN : 0 ≤ L * Mζ * N * dα * dist x y ^ (α : ℝ) := by positivity
            have hMζN' : 0 ≤ L * Mζ * N * dist x y ^ (α : ℝ) := by positivity
            linarith
          _ = ((n : ℝ) + 1) ^ 2 * L * (4 * Mζ * (2 + dα) * N) * dist x y ^ (α : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
      have hsub_eq : (ζ x * (∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i, ∑ j, a x i j * Bterm x i j) -
          (ζ y * (∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ v) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i, ∑ j, a y i j * Bterm y i j) =
          (ζ x * (∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
           ζ y * (∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ v) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) +
          ∑ i, ∑ j, (a x i j * Bterm x i j - a y i j * Bterm y i j) := by
        simp only [Finset.sum_sub_distrib]; ring
      rw [hsub_eq]
      refine (abs_add_le _ _).trans ?_
      have hle_in : K₂_in ≤ K₂_fac := le_max_left _ _
      have hsum_le : Mζ * (Mf * dist x y ^ (α : ℝ)) + Mζ * dist x y ^ (α : ℝ) * Mf +
          ((n : ℝ) + 1) ^ 2 * L * (4 * Mζ * (2 + dα) * N) * dist x y ^ (α : ℝ) ≤
          K₂_in * (Mf + N) * dist x y ^ (α : ℝ) := by
        dsimp only [K₂_in]
        have h1 : 0 ≤ Mζ * 2 * N * dist x y ^ (α : ℝ) := by positivity
        have h2 : 0 ≤ Mζ * (4 * ((n : ℝ) + 1) ^ 2 * L * (2 + dα)) * Mf *
            dist x y ^ (α : ℝ) := by positivity
        linarith
      have hle_fac : K₂_in * (Mf + N) * dist x y ^ (α : ℝ) ≤
          K₂_fac * (Mf + N) * dist x y ^ (α : ℝ) := by gcongr
      linarith
    · by_cases hxζ : x ∈ tsupport ζ
      · refine (hg₂_cross x hx y hy hxζ hy1).trans ?_
        have hle : K₂_sup * δα ≤ K₂_fac := le_max_right _ _
        gcongr
      · rw [hg₂_zero x hxζ, hg₂_zero y fun h => hy1 (htsupp_sub h), sub_self, abs_zero]
        positivity
  · by_cases hy1 : y ∈ ball 0 r₁
    · by_cases hyζ : y ∈ tsupport ζ
      · rw [abs_sub_comm, dist_comm x y]
        refine (hg₂_cross y hy x hx hyζ hx1).trans ?_
        have hle : K₂_sup * δα ≤ K₂_fac := le_max_right _ _
        gcongr
      · rw [hg₂_zero x fun h => hx1 (htsupp_sub h), hg₂_zero y hyζ, sub_self, abs_zero]
        positivity
    · rw [hg₂_zero x fun h => hx1 (htsupp_sub h), hg₂_zero y fun h => hy1 (htsupp_sub h),
        sub_self, abs_zero]
      positivity

/-- **Localized variable-coefficient boundary Schauder estimate on a flat half-ball.**
Given dimension `n + 1`, Hölder exponent `0 < α < 1`, ellipticity constants `0 < lam ≤ Lam`,
coefficient bound `L ≥ 0`, and radius `R > 0`, there exist a shrunk radius `0 < r < R` and a
constant `C > 0` depending only on `n, α, lam, Lam, L, R` such that every `C^{2,α}` solution
vanishing on `{y 0 = 0} ∩ B_R` satisfies `[D²v]_{α; H ∩ B_r} ≤ C (Mf + N)`. -/
theorem exists_holderOnWith_iteratedFDeriv_two_halfBall_of_sum_smul
    {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam L R : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hL : 0 ≤ L) (hR : 0 < R) :
    ∃ r C : ℝ, 0 < r ∧ r < R ∧ 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Mf N : ℝ},
        UniformlyEllipticOn (halfSpace n ∩ ball 0 R) a lam Lam →
        (∀ i j, (∀ y ∈ halfSpace n ∩ ball 0 R, |a y i j| ≤ L) ∧
          HolderOnWith L.toNNReal α (fun y => a y i j) (halfSpace n ∩ ball 0 R)) →
        0 ≤ Mf → 0 ≤ N →
        ContDiffOn ℝ 2 v (halfSpace n ∩ ball 0 R) →
        ContinuousOn v (closure (halfSpace n) ∩ ball 0 R) →
        (∀ y ∈ frontier (halfSpace n) ∩ ball 0 R, v y = 0) →
        (∀ y ∈ halfSpace n ∩ ball 0 R,
          |v y| ≤ N ∧ ‖fderiv ℝ v y‖ ≤ N ∧ ‖iteratedFDeriv ℝ 2 v y‖ ≤ N) →
        (∃ K_v : ℝ≥0, HolderOnWith K_v α (iteratedFDeriv ℝ 2 v) (halfSpace n ∩ ball 0 R)) →
        (∀ y ∈ halfSpace n ∩ ball 0 R,
          |∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ v) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (fun y => ∑ i, ∑ j, a y i j *
          fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (halfSpace n ∩ ball 0 R) →
        HolderOnWith (C * (Mf + N)).toNNReal α (iteratedFDeriv ℝ 2 v) (halfSpace n ∩ ball 0 r) := by
  obtain ⟨C₀, hC₀, hconst⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_halfSpace_of_const_matrix (n := n) hα hα1 hlam hlamLam
  have hα_pos : (0 : ℝ) < α := hα
  have hα_le : α ≤ 1 := hα1.le
  let denom : ℝ := 2 * C₀ * ((n : ℝ) + 1) ^ 2 * (L + 1)
  let r₁ : ℝ := min (R / 2) ((1 / denom) ^ (α : ℝ)⁻¹)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hR) (Real.rpow_pos_of_pos (by positivity) _)
  have hr₁_lt : r₁ < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
  have hr₁_small : C₀ * ((n : ℝ) + 1) ^ 2 * L * r₁ ^ (α : ℝ) ≤ 1 / 2 := by
    have hpow : r₁ ^ (α : ℝ) ≤ 1 / denom := by
      calc r₁ ^ (α : ℝ) ≤ ((1 / denom) ^ (α : ℝ)⁻¹) ^ (α : ℝ) :=
            Real.rpow_le_rpow hr₁_pos.le (min_le_right _ _) α.coe_nonneg
        _ = 1 / denom := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
    calc C₀ * ((n : ℝ) + 1) ^ 2 * L * r₁ ^ (α : ℝ)
        ≤ C₀ * ((n : ℝ) + 1) ^ 2 * (L + 1) * (1 / denom) := by gcongr; linarith
      _ = 1 / 2 := by dsimp only [denom]; field_simp
  let r : ℝ := r₁ / 2
  have hr_pos : 0 < r := half_pos hr₁_pos
  have hr_lt : r < R := lt_trans (half_lt_self hr₁_pos) hr₁_lt
  obtain ⟨ζ, hζ_cd, -, hζ_one, hζ_cs, hζ_tsupp⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r).exists_contDiff_cutoff
      isOpen_ball (closedBall_subset_ball (by dsimp [r]; linarith : r < 3 * r₁ / 4))
  obtain ⟨M₀, hζ_hol0, hζ_b0⟩ :=
    (hζ_cd.of_le (by simp)).exists_holderWith_and_norm_le_of_hasCompactSupport hζ_cs hα_le
  obtain ⟨M₁, hζ_hol1, hζ_b1⟩ :=
    ((hζ_cd.fderiv_right (m := 1) (by simp)).of_le (by simp)
      ).exists_holderWith_and_norm_le_of_hasCompactSupport (hζ_cs.fderiv ℝ) hα_le
  obtain ⟨M₂, hζ_hol2, hζ_b2⟩ :=
    ((hζ_cd.iteratedFDeriv_right (m := 1) (by simp)).of_le (by simp)
      ).exists_holderWith_and_norm_le_of_hasCompactSupport (hζ_cs.iteratedFDeriv 2) hα_le
  let Mζ : ℝ := (M₀ : ℝ) + (M₁ : ℝ) + (M₂ : ℝ) + 1
  have hMζ_pos : 0 < Mζ := by positivity
  have hM0_le : (M₀ : ℝ) ≤ Mζ := by dsimp [Mζ]; linarith [M₁.coe_nonneg, M₂.coe_nonneg]
  have hM1_le : (M₁ : ℝ) ≤ Mζ := by dsimp [Mζ]; linarith [M₀.coe_nonneg, M₂.coe_nonneg]
  have hM2_le : (M₂ : ℝ) ≤ Mζ := by dsimp [Mζ]; linarith [M₀.coe_nonneg, M₁.coe_nonneg]
  have hζ_norm : ∀ y, |ζ y| ≤ Mζ ∧ ‖fderiv ℝ ζ y‖ ≤ Mζ ∧ ‖iteratedFDeriv ℝ 2 ζ y‖ ≤ Mζ := fun y =>
    ⟨by simpa [Real.norm_eq_abs] using (hζ_b0 y).trans hM0_le,
     (hζ_b1 y).trans hM1_le, (hζ_b2 y).trans hM2_le⟩
  have hζ_h0 : HolderWith Mζ.toNNReal α ζ :=
    hζ_hol0.mono (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hMζ_pos.le]; exact hM0_le)
  have hζ_h1 : HolderWith Mζ.toNNReal α (fderiv ℝ ζ) :=
    hζ_hol1.mono (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hMζ_pos.le]; exact hM1_le)
  have hζ_h2 : HolderWith Mζ.toNNReal α (iteratedFDeriv ℝ 2 ζ) :=
    hζ_hol2.mono (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hMζ_pos.le]; exact hM2_le)
  let dα : ℝ := (2 * R) ^ (1 - (α : ℝ))
  let δα : ℝ := (r₁ / 4) ^ (-(α : ℝ))
  let B_fac : ℝ := 4 * Mζ
  let K₁_fac : ℝ := ((n : ℝ) + 1) ^ 2 * L * B_fac * (1 + r₁ ^ (α : ℝ) * δα)
  let K₂_in : ℝ := Mζ * (2 + 4 * ((n : ℝ) + 1) ^ 2 * L * (2 + dα))
  let K₂_sup : ℝ := Mζ * (1 + 3 * ((n : ℝ) + 1) ^ 2 * L)
  let K₂_fac : ℝ := max K₂_in (K₂_sup * δα)
  let C_tot : ℝ := 2 * C₀ * (K₁_fac + K₂_fac)
  refine ⟨r, C_tot, hr_pos, hr_lt, by positivity,
    fun {a v Mf N} hEll ha hMf hN hv_cd hv_cont hv_bdry hv_b ⟨K_v, hv_hol⟩ hLv_b hLv_hol => ?_⟩
  obtain ⟨A₀, hA₀_lo, hA₀_hi, hA₀_hol⟩ :=
    exists_limit_matrix_elliptic hα hL hR hEll (fun i j => (ha i j).2)
  obtain ⟨hw_cd, hw_cont, hw_bdry, hw_supp, hw_bound, hzero_d2, hv_hol0, hv_hol1⟩ :=
    halfBall_cutoff_properties hα1 hR hr₁_pos hr₁_lt hMζ_pos hN hζ_cd hζ_tsupp hζ_norm
      hv_cd hv_cont hv_bdry hv_b
  let w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y => ζ y * v y
  have hw_mem : MemHolder α ((halfSpace n).domRestrict (iteratedFDeriv ℝ 2 w)) :=
    halfBall_cutoff_memHolder hR hr₁_pos hr₁_lt hMζ_pos hN hζ_cd hζ_tsupp hζ_norm
      hζ_h0 hζ_h1 hζ_h2 hv_cd hv_b hv_hol0 hv_hol1 hv_hol
      (fun y hy => (hw_bound y hy).2.2) (fun t ht => (hzero_d2 t ht).2)
  let J : ℝ≥0 := nnHolderNorm α ((halfSpace n).domRestrict (iteratedFDeriv ℝ 2 w))
  have hJ : HolderOnWith J α (iteratedFDeriv ℝ 2 w) (halfSpace n) :=
    HolderWith.restrict_iff.1 hw_mem.holderWith
  have hg₁ := halfBall_perturbation_holder hL hr₁_pos hr₁_lt (by positivity : 0 < B_fac) hN
    (fun i j => (ha i j).2) hA₀_hol hζ_tsupp (fun y hy => (hw_bound y hy).2.2)
    (fun t ht => (hzero_d2 t ht).1) hJ
  have hg₂ := halfBall_commutator_holder hL hR hr₁_pos hr₁_lt hMζ_pos hMf hN
    ha hζ_cd hζ_tsupp hζ_norm hζ_h0 hζ_h1 hζ_h2 hv_cd hv_b hv_hol0 hv_hol1 hLv_b hLv_hol
    (fun t ht => (hzero_d2 t ht).1)
  have hgA₀_hol : HolderOnWith
      (((n : ℝ) + 1) ^ 2 * L * r₁ ^ (α : ℝ) * (J : ℝ) +
        (K₁_fac + K₂_fac) * (Mf + N)).toNNReal α
      (fun y => ∑ i, ∑ j, A₀ i j * fderiv ℝ (fderiv ℝ w) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (halfSpace n) := by
    let g₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y =>
      ∑ i, ∑ j, (A₀ i j - a y i j) *
        fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    let g₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y =>
      ∑ i, ∑ j, a y i j *
        fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have hsplit : ∀ y, ∑ i, ∑ j, A₀ i j * fderiv ℝ (fderiv ℝ w) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = g₁ y + g₂ y := fun y => by
      simp only [g₁, g₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), hsplit x, hsplit y]
    have hadd : g₁ x + g₂ x - (g₁ y + g₂ y) = (g₁ x - g₁ y) + (g₂ x - g₂ y) := by ring
    rw [hadd]
    have h1 := hg₁ x hx y hy
    have h2 := hg₂ x hx y hy
    have hK₁_Mf : 0 ≤ K₁_fac * Mf * dist x y ^ (α : ℝ) := by positivity
    linarith [abs_add_le (g₁ x - g₁ y) (g₂ x - g₂ y)]
  have hw_est := hconst hr₁_pos (by positivity) hA₀_lo hA₀_hi hw_cd hw_cont hw_bdry
    hw_supp hw_bound hgA₀_hol
  have hJ_le : (J : ℝ) ≤ C₀ * (((n : ℝ) + 1) ^ 2 * L * r₁ ^ (α : ℝ) * (J : ℝ) +
      (K₁_fac + K₂_fac) * (Mf + N)) := by
    have h := (HolderWith.restrict_iff.2 hw_est).nnholderNorm_le
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)] at h
    exact h
  have hJ_final : (J : ℝ) ≤ C_tot * (Mf + N) := by
    have hmul : C₀ * ((n : ℝ) + 1) ^ 2 * L * r₁ ^ (α : ℝ) * (J : ℝ) ≤ (1 / 2) * (J : ℝ) :=
      mul_le_mul_of_nonneg_right hr₁_small J.coe_nonneg
    dsimp only [C_tot]
    linarith
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have heq_r : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      iteratedFDeriv ℝ 2 v z = iteratedFDeriv ℝ 2 w z := fun z hz => by
    have hζ_ev : ζ =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds (hζ_one (ball_subset_closedBall hz)))
        fun t ht => interior_subset ht
    have hw_ev : v =ᶠ[𝓝 z] w := hζ_ev.mono fun t ht => by simp [w, ht]
    exact (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hw_ev 2).eq_of_nhds
  rw [heq_r x hx.2, heq_r y hy.2, Real.coe_toNNReal _ (by positivity)]
  exact (hJ.dist_le hx.1 hy.1).trans (mul_le_mul_of_nonneg_right hJ_final (by positivity))

end TauCeti.PDE
