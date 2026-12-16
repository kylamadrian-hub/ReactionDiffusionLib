/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
public import PaperLib.Analysis.EllipticPDE.NonDivergence
import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
import TauCeti.Topology.MetricSpace.Holder
import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Entries

/-!
# Between PaperLib's Neumann encoding and the `C^{2,α}(Ω̄)` encoding of Theorem 6.31

PaperLib's screened Neumann theorem takes a source `g ∈ C^θ(Ω̄)` (`MemSpatialHolder`: continuous
on `Ω̄`, finite `spatialHolderENorm`) and returns `V ∈ C²(ℝⁿ)` with finite
`spatialC2HolderENorm` (values, coordinate partials and second partials, each in `C^θ(Ω̄)`). The
oblique problem uses bounds on `Ω` and the operator norms of `fderiv` and `iteratedFDeriv ℝ 2`.
This file provides the conversions:

* a bounded `α`-Hölder function on `Ω` extends to a bounded `α`-Hölder function on `Ω̄` with the
  same constants (`exists_holder_extension_closure`);
* explicit bounds (`|g| ≤ M`, `|g x - g y| ≤ K ‖x - y‖^θ` on `Ω̄`) give membership in `C^θ(Ω̄)`
  and `spatialHolderNorm θ Ω g ≤ M + K`
  (`memSpatialHolder_of_bounds`);
* `V ∈ C^{2,θ}(Ω̄)` gives bounds on `Ω̄` for `|V|`, `‖DV‖`, `‖D²V‖` and the `α`-Hölder constant of
  `D²V` (`bounds_of_memSpatialC2Holder`);
* `nonDivergenceOp` with `a = I`, `b = 0`, `c = -μ` is `Δ - μ` (`nonDivergenceOp_laplace`).
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.BaseProblem

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace Laplacian

variable {n : ℕ}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

/-- A bounded `α`-Hölder function on `Ω` agrees on `Ω` with a function that is continuous,
bounded and `α`-Hölder on `Ω̄`, with the same constants. -/
theorem exists_holder_extension_closure {Ω : Set Eₙ} {f : Eₙ → ℝ} {K α : ℝ≥0} (hα : 0 < α)
    (hb : ∀ x ∈ Ω, |f x| ≤ K) (hH : HolderOnWith K α f Ω) :
    ∃ F : Eₙ → ℝ, EqOn F f Ω ∧ ContinuousOn F (closure Ω) ∧ (∀ x ∈ closure Ω, |F x| ≤ K) ∧
      HolderOnWith K α F (closure Ω) := by
  classical
  let s : Set (closure Ω) := Subtype.val ⁻¹' Ω
  have hs : Dense s := by
    rw [Subtype.dense_iff, Subtype.image_preimage_coe, inter_eq_right.2 subset_closure]
  have hfs : HolderOnWith K α (fun x : closure Ω ↦ f x.1) s := fun x hx y hy ↦ hH x.1 hx y.1 hy
  obtain ⟨g, hg, hgf⟩ := hfs.extend_of_dense hs
  let F : Eₙ → ℝ := fun x ↦ if h : x ∈ closure Ω then g ⟨x, h⟩ else 0
  have hFH : HolderOnWith K α F (closure Ω) := fun x hx y hy ↦ by
    simp only [F, hx, hy, ↓reduceDIte]
    exact hg ⟨x, hx⟩ ⟨y, hy⟩
  have hFc : ContinuousOn F (closure Ω) := hFH.continuousOn hα
  have hFeq : EqOn F f Ω := fun x hx ↦ by
    simp only [F, subset_closure hx, ↓reduceDIte]
    exact (hgf (show (⟨x, subset_closure hx⟩ : closure Ω) ∈ s from hx)).symm
  refine ⟨F, hFeq, hFc, fun x hx ↦ ?_, hFH⟩
  have h1 : ContinuousWithinAt (fun y ↦ |F y|) Ω x := ((hFc x hx).mono subset_closure).abs
  exact h1.closure_le hx continuousWithinAt_const fun y hy ↦ by rw [hFeq hy]; exact hb y hy

/-- Explicit bounds on `Ω̄` bound `spatialHolderENorm`. -/
theorem spatialHolderENorm_le_ofReal {θ : ℝ} {Ω : Set Eₙ} {g : Eₙ → ℝ} {M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hb : ∀ x ∈ closure Ω, |g x| ≤ M)
    (hH : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |g x - g y| ≤ K * ‖x - y‖ ^ θ) :
    spatialHolderENorm θ Ω g ≤ ENNReal.ofReal (M + K) := by
  rw [spatialHolderENorm_apply, spatialC0ENorm_apply, ENNReal.ofReal_add hM hK]
  refine add_le_add (iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (hb x hx))
    (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_)
  have hne : x ≠ y := fun h ↦ hy.2 (mem_singleton_iff.2 h.symm)
  have hp : 0 < ‖x - y‖ ^ θ := Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) θ
  rw [div_le_iff₀ hp]
  exact hH x hx y hy.1

/-- Explicit bounds on `Ω̄` give membership in `C^θ(Ω̄)` and bound `spatialHolderNorm`. -/
theorem memSpatialHolder_of_bounds {θ : ℝ} {Ω : Set Eₙ} {g : Eₙ → ℝ} {M K : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hM : 0 ≤ M) (hK : 0 ≤ K) (hb : ∀ x ∈ closure Ω, |g x| ≤ M)
    (hH : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |g x - g y| ≤ K * ‖x - y‖ ^ θ) :
    MemSpatialHolder θ Ω g ∧ spatialHolderNorm θ Ω g ≤ M + K := by
  have h := spatialHolderENorm_le_ofReal hM hK hb hH
  have hH' : HolderOnWith K.toNNReal ⟨θ, hθ0.le⟩ g (closure Ω) :=
    HolderOnWith.of_dist_le fun x hx y hy ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hK]
      exact hH x hx y hy
  have hc : ContinuousOn g (closure Ω) :=
    hH'.continuousOn ((NNReal.coe_pos (r := ⟨θ, hθ0.le⟩)).1 hθ0)
  refine ⟨memSpatialHolder_iff.2 ⟨hθ0, hθ1, hc, h.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [spatialHolderNorm_apply]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- PaperLib's second partial `∂ᵢ∂ⱼ v` is the entry `D²v(eᵢ, eⱼ)` of `iteratedFDeriv ℝ 2 v`. -/
theorem spatialSecondPartial_eq_iteratedFDeriv {v : Eₙ → ℝ} (hv : ContDiff ℝ 2 v)
    (i j : Fin n) (x : Eₙ) :
    spatialSecondPartial i j v x =
      iteratedFDeriv ℝ 2 v x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  have hd : Differentiable ℝ (fderiv ℝ v) :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : (fun y ↦ gradient v y j) = fun y ↦ fderiv ℝ v y (EuclideanSpace.single j 1) := by
    funext y
    exact gradient_apply_eq_fderiv v y j
  rw [spatialSecondPartial_apply, h1, fderiv_clm_apply (hd x) (differentiableAt_const _),
    iteratedFDeriv_two_apply]
  simp

/-- `nonDivergenceOp` with `a = I`, `b = 0`, `c = -μ` is `Δ - μ`. -/
theorem nonDivergenceOp_laplace (μ : ℝ) (v : Eₙ → ℝ) (x : Eₙ) :
    nonDivergenceOp (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -μ) v x = Δ v x - μ * v x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v
    (EuclideanSpace.basisFun (Fin n) ℝ), nonDivergenceOp_def]
  simp [Matrix.one_apply, iteratedFDeriv_two_apply]
  ring

/-- **From `C^{2,θ}(Ω̄)` to operator-norm bounds.** If `V ∈ C^{2,α}(Ω̄)` in PaperLib's sense with
`‖V‖_{C^{2,α}(Ω̄)} ≤ N`, then on `Ω̄`: `|V| ≤ N`, `‖DV‖ ≤ n N`, `‖D²V‖ ≤ n² N`, and `D²V` is
`α`-Hölder on `Ω̄` with constant `n² N`. -/
theorem bounds_of_memSpatialC2Holder {α : ℝ≥0} {Ω : Set Eₙ} {V : Eₙ → ℝ} {N : ℝ}
    (hV : MemSpatialC2Holder α Ω V) (hN : spatialC2HolderNorm α Ω V ≤ N) :
    (∀ x ∈ closure Ω, |V x| ≤ N ∧ ‖fderiv ℝ V x‖ ≤ n * N ∧
      ‖iteratedFDeriv ℝ 2 V x‖ ≤ n ^ 2 * N) ∧
      HolderOnWith (n ^ 2 * N).toNNReal α (iteratedFDeriv ℝ 2 V) (closure Ω) := by
  have hV2 : ContDiff ℝ 2 V := (memSpatialC2Holder_iff.1 hV).2.2.1
  have hsp : ∀ i j, spatialHolderNorm α Ω (spatialSecondPartial i j V) ≤ N := fun i j ↦
    (hV.spatialHolderNorm_secondPartial_le i j).trans hN
  have hentry : ∀ x ∈ closure Ω, ∀ i j : Fin n,
      |iteratedFDeriv ℝ 2 V x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ N :=
    fun x hx i j ↦ by
      rw [← spatialSecondPartial_eq_iteratedFDeriv hV2]
      exact (abs_le_spatialHolderNorm (hV.memSpatialHolder_secondPartial i j) hx).trans
        (hsp i j)
  have hsum : ∀ {c : Fin n → Fin n → ℝ}, (∀ i j, c i j ≤ N) → ∑ i, ∑ j, c i j ≤ n ^ 2 * N :=
    fun {c} hc ↦ by
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hc i j).trans
        (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  refine ⟨fun x hx ↦ ⟨(abs_le_spatialC2HolderNorm hV hx).trans hN, ?_, ?_⟩, ?_⟩
  · refine (Thm630.norm_le_sum_norm_apply_single _).trans ?_
    calc _ ≤ ∑ _i : Fin n, N := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, ← gradient_apply_eq_fderiv]
            exact (abs_gradient_le_spatialC2HolderNorm hV i hx).trans hN
      _ = n * N := by simp
  · exact (Thm630.norm_le_sum_abs_apply_vec _).trans (hsum fun i j ↦ hentry x hx i j)
  · have hN0 : 0 ≤ N :=
      le_trans (by rw [spatialC2HolderNorm_apply]; exact ENNReal.toReal_nonneg) hN
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    refine (Thm630.norm_le_sum_abs_apply_vec _).trans ?_
    have hr : 0 ≤ ‖x - y‖ ^ (α : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, N * ‖x - y‖ ^ (α : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [sub_apply, ← spatialSecondPartial_eq_iteratedFDeriv hV2,
            ← spatialSecondPartial_eq_iteratedFDeriv hV2]
          exact (abs_sub_le_spatialHolderNorm (hV.memSpatialHolder_secondPartial i j) hx
            hy).trans (mul_le_mul_of_nonneg_right (hsp i j) hr)
      _ = n ^ 2 * N * ‖x - y‖ ^ (α : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

end ReactionDiffusionLib.ObliqueProblem.BaseProblem

end
