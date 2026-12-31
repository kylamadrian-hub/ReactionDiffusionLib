/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors: `domainContactSet`, `domainNormalMap`,
`hasFDerivAt_inl_const'`, `spatialGradient_eventuallyEq'`, `differentiableAt_spatialGradient'`,
`hasFDerivAt_and_det_domainNormalMap`, `posDef_of_uniform_lower'` and `am_gm_parabolic_det'`
adapt `parabolicUpperContactSet` and the private `parabolicNormalMap`, `hasFDerivAt_inl_const`,
`spatialGradient_eventuallyEq_comp_fderiv`, `differentiableAt_spatialGradient`,
`hasFDerivAt_and_det_parabolicNormalMap`, `posDef_of_uniform_lower`, `am_gm_parabolic_det` of
`PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicABP`.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic

/-!
# The parabolic ABP estimate on `F × (t₁, t₂]` with an abstract lateral condition (internal)

A version of the parabolic Aleksandrov–Bakelman–Pucci–Krylov–Tso estimate
(`TauCeti.PDE.parabolic_abp_measure`, whose proof is followed here) in which the spatial ball is
replaced by a compact set `F ⊆ B̄_R(x₀)`, and the condition `v ≤ 0` on the lateral boundary is
replaced by an abstract condition on `F \ interior F`: no affine function with slope `ξ`,
`‖ξ‖ < M/(8R)`, touches `v(·, t)` from above on `F` at a point `x ∈ F \ interior F` where
`v(x, t) > M/8`. This is the form needed for the oblique derivative problem (Húska 2006,
Proposition 3.3, p. 549, for which the contact points are kept away from the oblique part of the
boundary by the boundary condition; G. M. Lieberman, JDE 173 (2001), Proposition 7.1).
The function is assumed `C²` on `E × ℝ`; the drift is put into the right side.

Conclusion: `M^{n+1} ≤ C(n, λ) Rⁿ ∫_E (f⁺)^{n+1}`, where `E` is the set of contact points with
`v > M/8` and `‖∇v‖ < M/(8R)` (so `‖∇v‖ < v/R` on `E`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.domainContactSet`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.domain_abp`

## References

* K. Tso, Comm. Partial Differential Equations **10** (1985), 543–553.
* J. Húska, J. Differential Equations **226** (2006), 541–557, Proposition 3.3.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open Filter Function InnerProductSpace Matrix Metric MeasureTheory Set Topology TauCeti TauCeti.PDE
open scoped ENNReal Gradient RealInnerProductSpace

variable {n : ℕ}

/-- The parabolic upper contact set of `v` relative to `F × (t₁, t₂]`: points `(x, t)` with
`x ∈ interior F`, `t ∈ (t₁, t₂]`, where an affine function of `x` touches `v` from above on
`F × [t₁, t]`. -/
@[expose] def domainContactSet (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (t₁ t₂ : ℝ) : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {z | z.1 ∈ interior F ∧ z.2 ∈ Ioc t₁ t₂ ∧
    ∃ p : EuclideanSpace ℝ (Fin n), ∀ y ∈ F, ∀ s ∈ Icc t₁ z.2, v y s ≤ v z.1 z.2 + ⟪p, y - z.1⟫}

/-- The parabolic normal map `(x, t) ↦ (∇v, v − ⟪∇v, x − x₀⟫)`. -/
@[expose] def domainNormalMap (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  (gradient (fun y ↦ v y z.2) z.1, v z.1 z.2 - ⟪gradient (fun y ↦ v y z.2) z.1, z.1 - x₀⟫)

/-- The constant `2 · 8ⁿ / (ωₙ (n + 1)^{n+1} λⁿ)` of `domain_abp`. -/
@[expose] def domainAbpC (n : ℕ) (lam : ℝ) : ℝ :=
  2 * (8 : ℝ) ^ n /
    ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * ((n + 1 : ℕ) : ℝ) ^ (n + 1) *
      lam ^ n)

theorem domainAbpC_pos {lam : ℝ} (hlam : 0 < lam) : 0 < domainAbpC n lam := by
  have hω : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  unfold domainAbpC
  positivity

section Calculus

/-! The calculus facts of `TauCeti.PDE.parabolic_abp_measure` (private there). -/

theorem hasFDerivAt_inl_const' (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x := by
  have heq : ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0 := by
    ext <;> simp
  rw [heq]
  exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)

theorem spatialGradient_eventuallyEq' {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hv : ContDiffAt ℝ 2 (uncurry v) z) :
    (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ v y w.2) w.1) =ᶠ[𝓝 z]
      fun w ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((fderiv ℝ (uncurry v) w).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) := by
  filter_upwards [(hv.of_le (by simp : (1 : WithTop ℕ∞) ≤ 2)).eventually (by decide)] with w hw
  have hfd : fderiv ℝ (fun y ↦ v y w.2) w.1 =
      (fderiv ℝ (uncurry v) w).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) := by
    have hcomp : HasFDerivAt (fun y ↦ uncurry v (y, w.2))
        ((fderiv ℝ (uncurry v) w).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
        w.1 :=
      HasFDerivAt.comp (g := uncurry v) w.1 (hw.differentiableAt one_ne_zero).hasFDerivAt
        (hasFDerivAt_inl_const' w.1 w.2)
    exact hcomp.fderiv
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  simp [toDual_gradient, hfd]

theorem differentiableAt_spatialGradient' {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hv : ContDiffAt ℝ 2 (uncurry v) z) :
    DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ v y w.2) w.1)
      z := by
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  let toDualSymm := e.toLinearIsometry.toContinuousLinearMap
  let L : (EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    toDualSymm.comp ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
  have hdiff_rhs : DifferentiableAt ℝ (fun w ↦ L (fderiv ℝ (uncurry v) w)) z :=
    L.differentiableAt.comp z ((hv.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
  exact hdiff_rhs.congr_of_eventuallyEq (spatialGradient_eventuallyEq' hv)

/-- The Jacobian determinant of the parabolic normal map is `det D²v · v_t`. -/
theorem hasFDerivAt_and_det_domainNormalMap {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hv : ContDiffAt ℝ 2 (uncurry v) (x, t)) :
    ∃ L : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ),
      HasFDerivAt (domainNormalMap v x₀) L (x, t) ∧
      L.det = (hessianOperator (fun y ↦ v y t) x).det * deriv (v x) t := by
  let g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ gradient (fun y ↦ v y z.2) z.1
  have hg_diff : DifferentiableAt ℝ g (x, t) := differentiableAt_spatialGradient' hv
  let Lg : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ g (x, t)
  have hg_deriv : HasFDerivAt g Lg (x, t) := hg_diff.hasFDerivAt
  have hv_diff : DifferentiableAt ℝ (uncurry v) (x, t) := hv.differentiableAt (by simp)
  have hinner_deriv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ ⟪g z, z.1 - x₀⟫)
      ((innerSL ℝ (x - x₀)).comp Lg + (innerSL ℝ (g (x, t))).comp (ContinuousLinearMap.fst ℝ _ _))
      (x, t) := by
    have h := hg_deriv.inner ℝ
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, t))).sub (hasFDerivAt_const x₀ (x, t)))
    convert h using 1
    ext <;> simp [real_inner_comm, inner_sub_left, add_comm]
  let Lh : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
    fderiv ℝ (uncurry v) (x, t) -
      ((innerSL ℝ (x - x₀)).comp Lg + (innerSL ℝ (g (x, t))).comp (ContinuousLinearMap.fst ℝ _ _))
  have hh_deriv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ v z.1 z.2 - ⟪g z, z.1 - x₀⟫)
      Lh (x, t) := hv_diff.hasFDerivAt.sub hinner_deriv
  let L : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) := Lg.prod Lh
  have hL_deriv : HasFDerivAt (domainNormalMap v x₀) L (x, t) := hg_deriv.prodMk hh_deriv
  have hv_sp : ∀ ξ : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (uncurry v) (x, t) (ξ, 0) = ⟪g (x, t), ξ⟫ := fun ξ ↦ by
    have hcomp : HasFDerivAt (fun y ↦ v y t)
        ((fderiv ℝ (uncurry v) (x, t)).comp (ContinuousLinearMap.inl ℝ _ ℝ)) x :=
      HasFDerivAt.comp (g := uncurry v) x hv_diff.hasFDerivAt (hasFDerivAt_inl_const' x t)
    have hfd : fderiv ℝ (fun y ↦ v y t) x =
        (fderiv ℝ (uncurry v) (x, t)).comp (ContinuousLinearMap.inl ℝ _ ℝ) := hcomp.fderiv
    have hdual := congr_arg (fun T ↦ T ξ) (toDual_gradient (𝕜 := ℝ) (f := fun y ↦ v y t) (x := x))
    rw [InnerProductSpace.toDual_apply_apply, hfd] at hdual
    exact hdual.symm
  have hv_tm : fderiv ℝ (uncurry v) (x, t) (0, 1) = deriv (v x) t := by
    have hcomp : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (hv_diff.hasFDerivAt.comp_hasDerivAt t hcomp).deriv.symm
  have hLh_apply : ∀ ξ τ, Lh (ξ, τ) = τ * deriv (v x) t - ⟪Lg (ξ, τ), x - x₀⟫ := fun ξ τ ↦ by
    have hsplit : (ξ, τ) = (ξ, (0 : ℝ)) + τ • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
      ext <;> simp
    have hfv : fderiv ℝ (uncurry v) (x, t) (ξ, τ) = ⟪g (x, t), ξ⟫ + τ * deriv (v x) t := by
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul, smul_eq_mul, hv_sp, hv_tm]
    simp only [Lh, sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', innerSL_apply_apply, hfv,
      real_inner_comm (x - x₀)]
    ring
  have hLg_sp : ∀ ξ : EuclideanSpace ℝ (Fin n),
      Lg (ξ, 0) = hessianOperator (fun y ↦ v y t) x ξ := fun ξ ↦ by
    have hcomp : HasFDerivAt (fun y ↦ gradient (fun w ↦ v w t) y)
        (Lg.comp (ContinuousLinearMap.inl ℝ _ ℝ)) x :=
      HasFDerivAt.comp (g := g) x hg_deriv (hasFDerivAt_inl_const' x t)
    have hcd_sp : ContDiffAt ℝ 2 (fun y ↦ v y t) x :=
      ContDiffAt.comp (g := uncurry v) x hv (contDiffAt_id.prodMk contDiffAt_const)
    have hhess : HasFDerivAt (fun y ↦ gradient (fun w ↦ v w t) y)
        (hessianOperator (fun y ↦ v y t) x) x :=
      hcd_sp.hasFDerivAt_gradient
    exact congr_arg (fun T ↦ T ξ) (hcomp.unique hhess)
  let S : (EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    { toFun := fun q ↦ (q.1, q.2 + ⟪q.1, x - x₀⟫)
      map_add' := fun a b ↦ Prod.ext rfl (by simp [inner_add_left]; ring)
      map_smul' := fun c a ↦ Prod.ext rfl (by simp [real_inner_smul_left]; ring) }
  let T : (EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    S.comp L.toLinearMap
  have hT_apply : ∀ ξ τ, T (ξ, τ) = (Lg (ξ, τ), τ * deriv (v x) t) := fun ξ τ ↦ by
    simp only [T, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, L,
      ContinuousLinearMap.prod_apply, S, LinearMap.coe_mk, AddHom.coe_mk, hLh_apply]
    exact Prod.ext rfl (by ring)
  let bE : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let bR : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  let b := bE.prod bR
  have hS_mat : LinearMap.toMatrix b b S =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0
        (Matrix.of fun (_ : Unit) (j : Fin n) ↦ ⟪bE j, x - x₀⟫) (1 : Matrix Unit Unit ℝ) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, S, Matrix.one_apply]
      | inr j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, S]
    | inr i =>
      cases j with
      | inl j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, S]
      | inr j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, S]
  have hdet_S : LinearMap.det S = 1 := by
    rw [← LinearMap.det_toMatrix b, hS_mat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
      Matrix.det_one, mul_one]
  let MH : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix bE bE (hessianOperator (fun y ↦ v y t) x).toLinearMap
  have hT_mat : LinearMap.toMatrix b b T =
      Matrix.fromBlocks MH
        (Matrix.of fun (i : Fin n) (_ : Unit) ↦ bE.repr (Lg (0, 1)) i)
        0 (Matrix.of fun (_ : Unit) (_ : Unit) ↦ deriv (v x) t) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, hT_apply, hLg_sp, MH]
      | inr j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, hT_apply]
    | inr i =>
      cases j with
      | inl j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, hT_apply]
      | inr j =>
        simp [b, bE, bR, LinearMap.toMatrix_apply, hT_apply]
  have hdet_T : LinearMap.det T =
      (hessianOperator (fun y ↦ v y t) x).det * deriv (v x) t := by
    rw [← LinearMap.det_toMatrix b, hT_mat, Matrix.det_fromBlocks_zero₂₁,
      LinearMap.det_toMatrix bE, Matrix.det_unique]
    rfl
  have hdet_L : L.det = (hessianOperator (fun y ↦ v y t) x).det * deriv (v x) t := by
    have hmul : LinearMap.det T = LinearMap.det S * LinearMap.det L.toLinearMap :=
      LinearMap.det_comp S L.toLinearMap
    rw [hdet_S, one_mul] at hmul
    exact hmul.symm.trans hdet_T
  exact ⟨L, hL_deriv, hdet_L⟩

theorem posDef_of_uniform_lower' {A : Matrix (Fin n) (Fin n) ℝ} {lam₀ : ℝ}
    (hlam : 0 < lam₀) (hsymm : A.IsSymm)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin n), lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j) :
    A.PosDef ∧ lam₀ ^ n ≤ A.det := by
  have hHerm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsymm.eq
  have hquad : ∀ v : Fin n → ℝ, lam₀ * ‖WithLp.toLp 2 v‖ ^ 2 ≤ star v ⬝ᵥ (A *ᵥ v) := fun v ↦ by
    have h := hlow (WithLp.toLp 2 v)
    convert h using 1
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hPD : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
    have hpos : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.2 fun h0 ↦ hv (by
      simpa using congr_arg WithLp.ofLp h0)
    have h1 := hquad v
    have h2 : 0 < lam₀ * ‖WithLp.toLp 2 v‖ ^ 2 := by positivity
    linarith
  have hsub_herm : (A - lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    refine hHerm.sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  have hsub_psd : (A - lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsub_herm fun v ↦ ?_
    have h1 := hquad v
    have h2 : star v ⬝ᵥ ((lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) =
        lam₀ * ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        EuclideanSpace.norm_sq_eq]
      congr 1; simp [dotProduct, sq]
    rw [Matrix.sub_mulVec, dotProduct_sub, h2]
    linarith
  have hlam_psd : (lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    (Matrix.PosSemidef.one).smul hlam.le
  have hdet_le : (lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).det ≤ A.det := by
    have h := hlam_psd.det_le_det_add hsub_psd
    simpa only [add_sub_cancel] using h
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet_le
  exact ⟨hPD, hdet_le⟩

theorem am_gm_parabolic_det' {X Y : ℝ} (hn : 0 < n) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    X * (Y / n) ^ n ≤ ((X + Y) / (n + 1 : ℕ)) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hw1 : (0 : ℝ) ≤ 1 / (n + 1 : ℕ) := by positivity
  have hw2 : (0 : ℝ) ≤ (n : ℝ) / (n + 1 : ℕ) := by positivity
  have hsum : (1 : ℝ) / (n + 1 : ℕ) + (n : ℝ) / (n + 1 : ℕ) = 1 := by
    push_cast; field_simp; ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hX (div_nonneg hY hn_pos.le) hsum
  have hrhs : (1 : ℝ) / (n + 1 : ℕ) * X + (n : ℝ) / (n + 1 : ℕ) * (Y / n) =
      (X + Y) / (n + 1 : ℕ) := by
    field_simp [hn_pos.ne', hn1_pos.ne']
  rw [hrhs] at hamgm
  have hpow := pow_le_pow_left₀ (by positivity) hamgm (n + 1)
  have hlhs : (X ^ ((1 : ℝ) / (n + 1 : ℕ)) * (Y / n) ^ ((n : ℝ) / (n + 1 : ℕ))) ^ (n + 1) =
      X * (Y / n) ^ n := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hX, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg hY hn_pos.le)]
    rw [div_mul_cancel₀ 1 hn1_pos.ne', Real.rpow_one, div_mul_cancel₀ (n : ℝ) hn1_pos.ne',
      Real.rpow_natCast]
  rwa [hlhs] at hpow

end Calculus

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
