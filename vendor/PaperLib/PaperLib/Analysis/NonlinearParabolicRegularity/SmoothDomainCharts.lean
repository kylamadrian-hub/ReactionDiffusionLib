module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Smooth Domain Charts and Global Defining Functions

This module builds the local chart and defining-function geometry for smooth bounded Euclidean
domains `Ω ⊆ ℝⁿ` (`n ≥ 2`):

1. **Product-space splitting and adapted rigid frames**: `euclidSplitEquiv` identifies
   `EuclideanSpace ℝ (Fin n)` isometrically with `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))`,
   and `exists_unitNormal_affineIsometryEquiv` aligns any boundary point `x₀` and unit vector `ν`
   with the origin and `(1, 0)`.
2. **Local smooth boundary graphs and Lipschitz-domain bridge**: from `IsSmoothBoundedDomain Ω`,
   the inverse function theorem produces local `C^∞` compactly supported boundary graphs `g` with
   `g 0 = 0`, `Dg 0 = 0`, characterizes `HasInwardUnitNormalAt Ω ν x` as the normalized negative
   gradient of any local defining function, and proves
   `(euclidSplitEquiv hn '' Ω).IsLipschitzDomainWith 1`.
3. **Global smooth defining function and curvature barrier**: gluing normalized local defining
   functions via a smooth partition of unity produces `ρ ∈ C^∞(ℝⁿ)` positive on `Ω`, zero on
   `frontier Ω`, negative outside `closure Ω`, with `gradient ρ x` equal to the unique inward unit
   normal on `frontier Ω`, together with the exponential curvature barrier `ψ = exp ((2κ + 1) ρ)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace TauCeti.PDE

/-! ### Isometric Product Splitting and Adapted Rigid Frames -/

section ProductSplitting

variable {n : ℕ}

private lemma affineIsometryEquiv_eq_add {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (y : P) :
    e y = e.linearIsometryEquiv y + e 0 := by
  have h := e.map_vadd (0 : P) y
  rw [vadd_eq_add, add_zero, vadd_eq_add] at h
  exact h

private lemma affineIsometryEquiv_hasFDerivAt {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) :
    HasFDerivAt e e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap x := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact (e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).add_const
    (e 0)

private lemma affineIsometryEquiv_contDiff {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) : ContDiff ℝ ∞ e := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add
    contDiff_const

/-- Linear isometry equivalence splitting `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`) into its first
coordinate `ℝ` and remaining coordinates `EuclideanSpace ℝ (Fin (n - 1))`. -/
def euclidSplitEquiv (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x ↦ WithLp.toLp 2
        (x ⟨0, by omega⟩, WithLp.toLp 2 fun i : Fin (n - 1) ↦ x ⟨i.1 + 1, by omega⟩)
      invFun := fun z ↦ WithLp.toLp 2 fun i : Fin n ↦
        if hi : i.1 = 0 then (WithLp.ofLp z).1
        else (WithLp.ofLp z).2 ⟨i.1 - 1, by omega⟩
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (by ext i; rfl))
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (by ext i; rfl))
      left_inv := fun x ↦ by
        ext i
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
          simp only [hi, ↓reduceDIte]
          exact congrArg (fun j ↦ x j) hi0.symm
        · simp only [hi, ↓reduceDIte]
          have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i :=
            Fin.ext (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi))
          exact congrArg (fun j ↦ x j) hidx
      right_inv := fun z ↦ by
        rcases z with ⟨⟨s, y⟩⟩
        refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
        ext i
        simp }
    (fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hsum := Fin.sum_univ_succ (f := fun i : Fin (m + 1) ↦ ‖x i‖ ^ 2)
      simp only [Real.norm_eq_abs, sq_abs] at hsum ⊢
      change x 0 ^ 2 + ∑ i : Fin m, x i.succ ^ 2 ≤ ∑ i : Fin (m + 1), x i ^ 2
      linarith [hsum])
    (fun z ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rcases z with ⟨⟨s, y⟩⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hsum := Fin.sum_univ_succ (f := fun i : Fin (m + 1) ↦
        ‖(if hi : i.1 = 0 then s else y ⟨i.1 - 1, by omega⟩)‖ ^ 2)
      simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel, Fin.eta, Real.norm_eq_abs, sq_abs] at hsum
      simp only [Real.norm_eq_abs, sq_abs]
      change ∑ i : Fin (m + 1), (if hi : i.1 = 0 then s else y ⟨i.1 - 1, by omega⟩) ^ 2 ≤
        s ^ 2 + ∑ i : Fin m, y i ^ 2
      linarith [hsum])

@[simp]
theorem euclidSplitEquiv_fst (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    (euclidSplitEquiv hn x).fst = x ⟨0, by omega⟩ := by
  rw [euclidSplitEquiv]; rfl

@[simp]
theorem euclidSplitEquiv_snd (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 1)) :
    (euclidSplitEquiv hn x).snd i = x ⟨i.1 + 1, by omega⟩ := by
  rw [euclidSplitEquiv]; rfl

theorem euclidSplitEquiv_measurePreserving (hn : 2 ≤ n) :
    MeasurePreserving (euclidSplitEquiv hn) volume volume :=
  (euclidSplitEquiv hn).measurePreserving

/-- For any point `x₀` and unit vector `ν` in `ℝⁿ` (`n ≥ 2`), there is an affine isometry
equivalence `e : ℝⁿ ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ^{n-1})` with `e x₀ = 0` and
`e.linear ν = (1, 0)`. -/
theorem exists_unitNormal_affineIsometryEquiv (hn : 2 ≤ n)
    (x₀ ν : EuclideanSpace ℝ (Fin n)) (hν : ‖ν‖ = 1) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))),
      e x₀ = 0 ∧ e.linear ν = WithLp.toLp 2 (1, 0) := by
  have hν0 : ν ≠ 0 := by intro h; rw [h, norm_zero] at hν; norm_num at hν
  have hcard : Fintype.card (Fin (finrank ℝ (ℝ ∙ ν)ᗮ)) = Fintype.card (Fin (n - 1)) := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ν)
    have hspan : finrank ℝ (ℝ ∙ ν) = 1 := finrank_span_singleton hν0
    have hfull : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    simp only [Fintype.card_fin]
    omega
  let orthEquiv : (ℝ ∙ ν)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    (stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivOfCardEq hcard))
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
    (ℝ ∙ ν).orthogonalDecomposition.trans
      (LinearIsometryEquiv.withLpProdCongr 2
        (LinearIsometryEquiv.toSpanUnitSingleton ν hν).symm
        orthEquiv)
  let e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
    (AffineIsometryEquiv.vaddConst ℝ (-x₀)).trans L.toAffineIsometryEquiv
  refine ⟨e, ?_, ?_⟩
  · simp [e]
  · have hlin : ∀ x, e.linear x = L x := fun x ↦ by
      have h := affineIsometryEquiv_eq_add e x
      have h1 : e x = L (x - x₀) := by
        change L (x + -x₀) = L (x - x₀)
        rw [sub_eq_add_neg]
      have h0 : e 0 = L (-x₀) := by
        change L (0 + -x₀) = L (-x₀)
        rw [zero_add]
      have heq : L (x - x₀) = e.linearIsometryEquiv x + L (-x₀) := by rw [← h1, ← h0]; exact h
      have hsub : L (x - x₀) = L x + L (-x₀) := by rw [sub_eq_add_neg, map_add]
      exact add_right_cancel (heq.symm.trans hsub)
    rw [hlin]
    have hmem : ν ∈ (ℝ ∙ ν) := Submodule.mem_span_singleton_self ν
    have hdecomp : (ℝ ∙ ν).orthogonalDecomposition ν =
        WithLp.toLp 2 (⟨ν, hmem⟩, (0 : (ℝ ∙ ν)ᗮ)) := by
      apply (ℝ ∙ ν).orthogonalDecomposition.symm.injective
      rw [LinearIsometryEquiv.symm_apply_apply]
      have hcoe := Submodule.coe_orthogonalDecomposition_symm (K := ℝ ∙ ν)
      have happ := congrArg (fun f : WithLp 2 ((ℝ ∙ ν) × (ℝ ∙ ν)ᗮ) →L[ℝ]
          EuclideanSpace ℝ (Fin n) ↦ f (WithLp.toLp 2 (⟨ν, hmem⟩, (0 : (ℝ ∙ ν)ᗮ)))) hcoe
      simp
    change (LinearIsometryEquiv.withLpProdCongr 2
        (LinearIsometryEquiv.toSpanUnitSingleton ν hν).symm orthEquiv)
        ((ℝ ∙ ν).orthogonalDecomposition ν) = WithLp.toLp 2 (1, 0)
    rw [hdecomp]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ (by simp))
    change (LinearIsometryEquiv.toSpanUnitSingleton ν hν).symm ⟨ν, hmem⟩ = 1
    rw [LinearIsometryEquiv.symm_apply_eq]
    ext
    simp [LinearIsometryEquiv.toSpanUnitSingleton]

end ProductSplitting

/-! ### Local Smooth Boundary Graph Charts and Inward Normal Characterization -/

section SmoothGraphCharts

variable {n : ℕ}

private lemma norm_inv_smul_gradient_eq_one {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hgrad : gradient φ x ≠ 0) :
    ‖-(‖gradient φ x‖⁻¹ • gradient φ x)‖ = 1 := by
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hgrad)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgrad)]

/-- On a smooth open set `Ω ⊆ ℝⁿ` (`n ≥ 2`), at every boundary point `x₀` equipped with a local
smooth defining function `(V, φ)`, the inverse function theorem produces adapted rigid coordinates
`e`, a globally smooth compactly supported graph `g : ℝ^{n-1} → ℝ` with `g 0 = 0`, `Dg 0 = 0`, and
radii `a, b > 0` such that `e⁻¹(normalCylinder a b) ⊆ V`, `|g y| < a / 2` on `ball 0 b`, and
inside `normalCylinder a b`, membership in `Ω`, `frontier Ω`, and `closure Ω` are given by
`g y < s`, `s = g y`, and `g y ≤ s` respectively. -/
theorem exists_smoothGraphChart_of_definingFunction (hn : 2 ≤ n)
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hΩopen : IsOpen Ω)
    (hV : IsOpen V) (hx₀V : x₀ ∈ V) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ x₀ = 0)
    (hgrad : gradient φ x₀ ≠ 0) (hchart : V ∩ Ω = V ∩ {x | φ x < 0}) :
    ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
      (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a b : ℝ),
      e x₀ = 0 ∧
      e.linear (-(‖gradient φ x₀‖⁻¹ • gradient φ x₀)) = WithLp.toLp 2 (1, 0) ∧
      0 < a ∧ 0 < b ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      e.symm '' normalCylinder a b ⊆ V ∧
      (∀ z ∈ normalCylinder a b, |g (WithLp.ofLp z).2| < a / 2) ∧
      (∀ z ∈ normalCylinder a b, (e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1)) ∧
      (∀ z ∈ normalCylinder a b,
        (e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2)) ∧
      (∀ z ∈ normalCylinder a b,
        (e.symm z ∈ closure Ω ↔ g (WithLp.ofLp z).2 ≤ (WithLp.ofLp z).1)) := by
  set E := EuclideanSpace ℝ (Fin (n - 1))
  set ν₀ : EuclideanSpace ℝ (Fin n) := -(‖gradient φ x₀‖⁻¹ • gradient φ x₀)
  have hν₀ : ‖ν₀‖ = 1 := norm_inv_smul_gradient_eq_one hgrad
  obtain ⟨e, hex₀, heν₀⟩ := exists_unitNormal_affineIsometryEquiv hn x₀ ν₀ hν₀
  have he0 : e.symm 0 = x₀ := by rw [← hex₀, e.symm_apply_apply]
  let ψ : WithLp 2 (ℝ × E) → ℝ := fun z ↦ -φ (e.symm z)
  let F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun z ↦
    WithLp.toLp 2 (ψ z, (WithLp.ofLp z).2)
  have hψ_cd : ContDiff ℝ ∞ ψ := (hφ.comp (affineIsometryEquiv_contDiff e.symm)).neg
  have hF_cd : ContDiff ℝ ∞ F :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.comp
      (hψ_cd.prodMk (WithLp.sndL 2 ℝ ℝ E).contDiff)
  have hψ0 : ψ 0 = 0 := by simp [ψ, he0, hφ0]
  have hF0 : F 0 = 0 := WithLp.ofLp_injective 2 (Prod.ext (by simp [F, hψ0]) rfl)
  set c : ℝ := ‖gradient φ x₀‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hgrad
  have hψ_deriv : HasFDerivAt ψ (c • WithLp.fstL 2 ℝ ℝ E) 0 := by
    have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x₀)) x₀ :=
      hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable (by simp) x₀).hasGradientAt
    have hcomp := ((he0 ▸ hφ_at).comp 0 (affineIsometryEquiv_hasFDerivAt e.symm 0)).neg
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      smul_apply, WithLp.fstL_apply, InnerProductSpace.toDual_apply_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv, smul_eq_mul]
    have hgrad_eq : gradient φ x₀ = (-c) • ν₀ := by
      rw [show ν₀ = -(c⁻¹ • gradient φ x₀) from rfl, smul_neg, neg_smul, neg_neg, smul_smul,
        mul_inv_cancel₀ hc_pos.ne', one_smul]
    have hsymm_lin : e.symm.linearIsometryEquiv = e.linearIsometryEquiv.symm := rfl
    rw [he0, hgrad_eq, real_inner_smul_left, ← e.linearIsometryEquiv.inner_map_map, hsymm_lin,
      e.linearIsometryEquiv.apply_symm_apply]
    have heν' : e.linearIsometryEquiv ν₀ = WithLp.toLp 2 (1, (0 : E)) := heν₀
    rw [heν']
    have hinner : inner ℝ (WithLp.toLp 2 ((1 : ℝ), (0 : E))) v = (WithLp.ofLp v).1 := by
      rw [WithLp.prod_inner_apply]; simp
    rw [hinner]
    change -((-c) * (WithLp.ofLp v).1) = c * (WithLp.ofLp v).1
    ring
  let L : WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).trans <|
      (ContinuousLinearEquiv.prodCongr
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc_pos.ne'))
        (ContinuousLinearEquiv.refl ℝ E)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm
  have hF_deriv : HasFDerivAt F (L : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) 0 := by
    have hpair := hψ_deriv.prodMk (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt
    refine ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp 0 hpair).congr_fderiv
      ?_
    ext v
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simp [L]
    · simp [L]
  have hF_strict : HasStrictFDerivAt F (L : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) 0 :=
    hF_cd.contDiffAt.hasStrictFDerivAt hF_deriv (by simp)
  let ph := hF_strict.toOpenPartialHomeomorph F
  have h0src : (0 : WithLp 2 (ℝ × E)) ∈ ph.source :=
    hF_strict.mem_toOpenPartialHomeomorph_source
  have h0tgt : (0 : WithLp 2 (ℝ × E)) ∈ ph.target := by
    simpa [hF0] using hF_strict.image_mem_toOpenPartialHomeomorph_target
  have hsymm0 : ph.symm 0 = 0 := by
    have h := hF_strict.localInverse_apply_image
    simpa [hF0, HasStrictFDerivAt.localInverse_def, ph] using h
  let inc : E → WithLp 2 (ℝ × E) := fun y ↦ WithLp.toLp 2 ((0 : ℝ), y)
  have hinc_cd : ContDiff ℝ ∞ inc :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.comp
      (contDiff_const.prodMk contDiff_id)
  let g₀ : E → ℝ := fun y ↦ (WithLp.ofLp (ph.symm (inc y))).1
  have hg₀0 : g₀ 0 = 0 := by
    change (WithLp.ofLp (ph.symm 0)).1 = 0
    rw [hsymm0]; rfl
  have hg₀_fderiv0 : fderiv ℝ g₀ 0 = 0 := by
    have hsymm_deriv :
        HasFDerivAt ph.symm (L.symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) 0 := by
      have h := hF_strict.to_localInverse.hasFDerivAt
      simpa [hF0, HasStrictFDerivAt.localInverse_def, ph] using h
    have hinc_deriv : HasFDerivAt inc
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ ℝ E)) 0 :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp 0
        (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt
    have h0inc : inc 0 = 0 := rfl
    have hcomp1 : HasFDerivAt (ph.symm ∘ inc)
        ((L.symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.inr ℝ ℝ E))) 0 :=
      (h0inc ▸ hsymm_deriv).comp 0 hinc_deriv
    have htot : HasFDerivAt g₀
        ((WithLp.fstL 2 ℝ ℝ E).comp
          ((L.symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).comp
            ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
              (ContinuousLinearMap.inr ℝ ℝ E)))) 0 :=
      (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.comp 0 hcomp1
    rw [htot.fderiv]
    ext v
    simp [L]
  -- Choose `r₁ > 0` so `ball 0 r₁ ⊆ ph.source ∩ e.symm ⁻¹' V ∩ {∂_s ψ > 0}`.
  have hds_pos : 0 < fderiv ℝ ψ 0 (WithLp.toLp 2 (1, (0 : E))) := by
    rw [hψ_deriv.fderiv]; simp [hc_pos]
  have hds_cont : Continuous (fun z : WithLp 2 (ℝ × E) ↦
      fderiv ℝ ψ z (WithLp.toLp 2 (1, (0 : E)))) :=
    (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hopen_good : IsOpen (ph.source ∩ (e.symm ⁻¹' V) ∩
      {z | 0 < fderiv ℝ ψ z (WithLp.toLp 2 (1, (0 : E)))}) :=
    (ph.open_source.inter (hV.preimage e.symm.continuous)).inter
      (isOpen_lt continuous_const hds_cont)
  have h0_good : (0 : WithLp 2 (ℝ × E)) ∈ ph.source ∩ (e.symm ⁻¹' V) ∩
      {z | 0 < fderiv ℝ ψ z (WithLp.toLp 2 (1, (0 : E)))} :=
    ⟨⟨h0src, by simpa [he0] using hx₀V⟩, hds_pos⟩
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen_good 0 h0_good
  -- At every `w ∈ ph.target` with `ph.symm w ∈ ball 0 r₁`, `DF(ph.symm w)` is invertible,
  -- hence `ph.symm` is `C^∞` at `w`.
  have hsymm_cd_of : ∀ w ∈ ph.target, ph.symm w ∈ ball (0 : WithLp 2 (ℝ × E)) r₁ →
      ContDiffAt ℝ ∞ ph.symm w := by
    intro w hw hball
    set z := ph.symm w
    have hd_pos : 0 < fderiv ℝ ψ z (WithLp.toLp 2 ((1 : ℝ), (0 : E))) := (hr₁_sub hball).2
    set d : ℝ := fderiv ℝ ψ z (WithLp.toLp 2 ((1 : ℝ), (0 : E)))
    let Dψ : WithLp 2 (ℝ × E) →L[ℝ] ℝ := fderiv ℝ ψ z
    let Dψy : E →L[ℝ] ℝ :=
      Dψ.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ ℝ E))
    have hDψ_eq : ∀ v : WithLp 2 (ℝ × E),
        Dψ v = d * (WithLp.ofLp v).1 + Dψy (WithLp.ofLp v).2 := by
      intro v
      have hv : v = (WithLp.ofLp v).1 • WithLp.toLp 2 ((1 : ℝ), (0 : E)) +
          WithLp.toLp 2 ((0 : ℝ), (WithLp.ofLp v).2) :=
        WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      conv_lhs => rw [hv]
      rw [map_add, map_smul, smul_eq_mul, mul_comm]
      rfl
    let DF_fwd : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
        (Dψ.prod (WithLp.sndL 2 ℝ ℝ E))
    let DF_inv : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
        ((d⁻¹ • (WithLp.fstL 2 ℝ ℝ E - Dψy.comp (WithLp.sndL 2 ℝ ℝ E))).prod
          (WithLp.sndL 2 ℝ ℝ E))
    let DF_equiv : WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E) :=
      ContinuousLinearEquiv.equivOfInverse DF_fwd DF_inv
        (fun v ↦ WithLp.ofLp_injective 2 (Prod.ext (by
          change d⁻¹ * (Dψ v - Dψy (WithLp.ofLp v).2) = (WithLp.ofLp v).1
          rw [hDψ_eq v]
          field_simp [hd_pos.ne']
          ring) (by
          simp [DF_fwd, DF_inv])))
        (fun v ↦ WithLp.ofLp_injective 2 (Prod.ext (by
          change Dψ (WithLp.toLp 2 (d⁻¹ * ((WithLp.ofLp v).1 - Dψy (WithLp.ofLp v).2),
            (WithLp.ofLp v).2)) = (WithLp.ofLp v).1
          rw [hDψ_eq]
          field_simp [hd_pos.ne']
          ring) (by
          simp [DF_fwd, DF_inv])))
    have hF_at :
        HasFDerivAt F (DF_equiv : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) z := by
      have hpair :=
        (hψ_cd.differentiable (by simp) z).hasFDerivAt.prodMk (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp z hpair
    exact ph.contDiffAt_symm hw hF_at hF_cd.contDiffAt
  -- Choose `r₂ > 0` so on `ball 0 r₂`: `(0, y) ∈ ph.target`, `ph.symm (0, y) ∈ ball 0 r₁`,
  -- and `|g₀ y| < r₁ / 4`.
  have h0inc : inc 0 = 0 := rfl
  have hsymm_cont0 : ContinuousAt (ph.symm ∘ inc) 0 :=
    (h0inc ▸ ph.symm.continuousAt h0tgt).comp hinc_cd.continuous.continuousAt
  have htgt_ev : ∀ᶠ y in 𝓝 (0 : E), inc y ∈ ph.target :=
    (ph.open_target.preimage hinc_cd.continuous).mem_nhds h0tgt
  have hsrc_ball_ev :
      ∀ᶠ y in 𝓝 (0 : E), ph.symm (inc y) ∈ ball (0 : WithLp 2 (ℝ × E)) r₁ := by
    have h0val : (ph.symm ∘ inc) 0 = 0 := by change ph.symm 0 = 0; exact hsymm0
    exact hsymm_cont0.eventually (h0val ▸ Metric.ball_mem_nhds (0 : WithLp 2 (ℝ × E)) hr₁)
  have hcd_ev : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ ∞ g₀ y := by
    filter_upwards [htgt_ev, hsrc_ball_ev] with y hy_tgt hy_ball
    exact (WithLp.fstL 2 ℝ ℝ E).contDiff.contDiffAt.comp _
      ((hsymm_cd_of (inc y) hy_tgt hy_ball).comp y hinc_cd.contDiffAt)
  have hg₀_cont0 : ContinuousAt g₀ 0 :=
    (WithLp.fstL 2 ℝ ℝ E).continuous.continuousAt.comp hsymm_cont0
  have hball_ev : ∀ᶠ y in 𝓝 (0 : E), |g₀ y| < r₁ / 4 :=
    hg₀_cont0.abs.eventually (gt_mem_nhds (by dsimp only; rw [hg₀0, abs_zero]; linarith))
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp (hcd_ev.and (htgt_ev.and hball_ev))
  set a : ℝ := r₁ / 2
  set b : ℝ := min (r₁ / 2) (r₂ / 2)
  have ha : 0 < a := by positivity
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hbr₂ : b < 3 * r₂ / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let bump : ContDiffBump (0 : E) := ⟨b, 3 * r₂ / 4, hb, hbr₂⟩
  let g : E → ℝ := fun y ↦ bump y * g₀ y
  have hg_cd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ball (0 : E) r₂
    · exact bump.contDiff.contDiffAt.mul (hr₂_sub (by simpa [dist_zero_right] using hy)).1
    · have hnot : y ∉ tsupport bump := by
        rw [bump.tsupport_eq]
        intro hmem
        exact hy (closedBall_subset_ball (by change (3 * r₂ / 4 : ℝ) < r₂; linarith) hmem)
      have hev : g =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_tsupport bump |>.isOpen_compl.mem_nhds hnot] with w hw
        simp [g, image_eq_zero_of_notMem_tsupport hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hg_cpt : HasCompactSupport g := bump.hasCompactSupport.mul_right
  have hg_eq : ∀ y ∈ ball (0 : E) b, g y = g₀ y := fun y hy ↦ by
    simp [g, bump.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hg_ev0 : g =ᶠ[𝓝 (0 : E)] g₀ :=
    Filter.eventually_of_mem (ball_mem_nhds 0 hb) hg_eq
  have hg0 : g 0 = 0 := by rw [hg_eq 0 (mem_ball_self hb), hg₀0]
  have hg_fderiv0 : fderiv ℝ g 0 = 0 := by rw [hg_ev0.fderiv_eq, hg₀_fderiv0]
  -- Every point of `normalCylinder a b` lies in `ball 0 r₁`.
  have hcyl_ball : normalCylinder a b ⊆ ball (0 : WithLp 2 (ℝ × E)) r₁ := by
    intro z hz
    rw [mem_normalCylinder] at hz
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hr₁.le,
      WithLp.prod_norm_sq_eq_of_L2]
    have h1 : |z.fst| < a := abs_lt.mpr ⟨hz.1, hz.2.1⟩
    have h2 : ‖z.snd‖ < r₁ / 2 := hz.2.2.trans_le (min_le_left _ _)
    have h1sq : ‖z.fst‖ ^ 2 < (r₁ / 2) ^ 2 := by
      rw [Real.norm_eq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg z.fst]) h1
    have h2sq : ‖z.snd‖ ^ 2 < (r₁ / 2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg z.snd]) h2
    nlinarith
  have hcyl_V : e.symm '' normalCylinder a b ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hr₁_sub (hcyl_ball hz)).1.2
  have hg_bound : ∀ z ∈ normalCylinder a b, |g (WithLp.ofLp z).2| < a / 2 := by
    intro z hz
    have hyb : (WithLp.ofLp z).2 ∈ ball (0 : E) b := by
      simpa [Metric.mem_ball, dist_zero_right] using (mem_normalCylinder.mp hz).2.2
    have hyr₂ : dist (WithLp.ofLp z).2 0 < r₂ := by
      rw [dist_zero_right]
      exact (mem_normalCylinder.mp hz).2.2.trans_le ((min_le_right _ _).trans (by linarith))
    rw [hg_eq _ hyb]
    have hlt := (hr₂_sub hyr₂).2.2
    change |g₀ (WithLp.ofLp z).2| < r₁ / 2 / 2
    linarith
  -- Key property of `g`: for `‖y‖ < b`, `ψ (g y, y) = 0`, and `s ↦ ψ (s, y)` is strictly increasing
  -- on `(-a, a)`.
  have hψ_zero : ∀ y ∈ ball (0 : E) b, ψ (WithLp.toLp 2 (g y, y)) = 0 := by
    intro y hy
    have hyr₂ : dist y 0 < r₂ := by
      have hlt : ‖y‖ < b := by simpa [Metric.mem_ball, dist_zero_right] using hy
      rw [dist_zero_right]
      exact hlt.trans_le ((min_le_right _ _).trans (by linarith))
    have htgt : inc y ∈ ph.target := (hr₂_sub hyr₂).2.1
    have hrt : F (ph.symm (inc y)) = inc y := ph.right_inv htgt
    have hsnd : (WithLp.ofLp (ph.symm (inc y))).2 = y := by
      have := congrArg (fun w : WithLp 2 (ℝ × E) ↦ (WithLp.ofLp w).2) hrt
      simpa [F, inc] using this
    have hfst : ψ (ph.symm (inc y)) = 0 := by
      have := congrArg (fun w : WithLp 2 (ℝ × E) ↦ (WithLp.ofLp w).1) hrt
      simpa [F, inc] using this
    have hpt : ph.symm (inc y) = WithLp.toLp 2 (g y, y) := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · simp [hg_eq y hy, g₀]
      · exact hsnd
    rwa [hpt] at hfst
  have hψ_strictMono : ∀ y ∈ ball (0 : E) b,
      StrictMonoOn (fun s : ℝ ↦ ψ (WithLp.toLp 2 (s, y))) (Ioo (-a) a) := by
    intro y hy
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-a) a) ?_ ?_
    · exact (hψ_cd.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
        (continuous_id.prodMk continuous_const))).continuousOn
    · intro s hs
      rw [interior_Ioo] at hs
      have hz : WithLp.toLp 2 (s, y) ∈ normalCylinder a b := by
        rw [mem_normalCylinder]
        exact ⟨hs.1, hs.2, by simpa [Metric.mem_ball, dist_zero_right] using hy⟩
      have hline : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (t, y))
          (WithLp.toLp 2 ((1 : ℝ), (0 : E))) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t, y)) ((1 : ℝ), (0 : E)) s :=
          HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s y)
        exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp_hasDerivAt s h1
      have hcomp := (hψ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline
      change deriv (ψ ∘ fun t : ℝ ↦ WithLp.toLp 2 (t, y)) s > 0
      rw [hcomp.deriv]
      exact (hr₁_sub (hcyl_ball hz)).2
  have hψ_sign : ∀ z ∈ normalCylinder a b,
      (0 < ψ z ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1) ∧
      (ψ z = 0 ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2) ∧
      (0 ≤ ψ z ↔ g (WithLp.ofLp z).2 ≤ (WithLp.ofLp z).1) := by
    intro z hz
    set s : ℝ := (WithLp.ofLp z).1
    set y : E := (WithLp.ofLp z).2
    have hz_eq : z = WithLp.toLp 2 (s, y) := WithLp.ofLp_injective 2 rfl
    have hyb : y ∈ ball (0 : E) b := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (mem_normalCylinder.mp hz).2.2
    have hsIoo : s ∈ Ioo (-a) a := ⟨(mem_normalCylinder.mp hz).1, (mem_normalCylinder.mp hz).2.1⟩
    have hgy_abs : |g y| < a / 2 := hg_bound z hz
    have hgyIoo : g y ∈ Ioo (-a) a :=
      ⟨by linarith [(abs_lt.mp hgy_abs).1], by linarith [(abs_lt.mp hgy_abs).2]⟩
    have hmono := hψ_strictMono y hyb
    have h0 := hψ_zero y hyb
    rw [hz_eq]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro hpos
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with h | hlt
        · rw [h] at hpos; linarith [h0]
        · linarith [hmono hsIoo hgyIoo hlt, h0]
      · intro hlt
        rw [← h0]; exact hmono hgyIoo hsIoo hlt
    · constructor
      · intro heq
        rcases lt_trichotomy s (g y) with hlt | h | hgt
        · linarith [hmono hsIoo hgyIoo hlt, h0]
        · exact h
        · linarith [hmono hgyIoo hsIoo hgt, h0]
      · intro heq; rw [heq, h0]
    · constructor
      · intro hnn
        by_contra hlt
        push Not at hlt
        linarith [hmono hsIoo hgyIoo hlt, h0]
      · intro hle
        rcases eq_or_lt_of_le hle with h | hlt
        · rw [← h, h0]
        · rw [← h0]; exact (hmono hgyIoo hsIoo hlt).le
  have hmem_Ω : ∀ z ∈ normalCylinder a b,
      e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1 := by
    intro z hz
    have hzV : e.symm z ∈ V := hcyl_V ⟨z, hz, rfl⟩
    have h1 : e.symm z ∈ Ω ↔ φ (e.symm z) < 0 := by
      constructor
      · intro h; exact ((hchart ▸ ⟨hzV, h⟩ : e.symm z ∈ V ∩ {x | φ x < 0})).2
      · intro h; exact ((hchart.symm ▸ ⟨hzV, h⟩ : e.symm z ∈ V ∩ Ω)).2
    rw [h1]
    have h2 : φ (e.symm z) < 0 ↔ 0 < ψ z := by simp [ψ]
    rw [h2]
    exact (hψ_sign z hz).1
  have hmem_cl : ∀ z ∈ normalCylinder a b,
      e.symm z ∈ closure Ω ↔ g (WithLp.ofLp z).2 ≤ (WithLp.ofLp z).1 := by
    intro z hz
    constructor
    · intro hcl
      rw [← (hψ_sign z hz).2.2]
      by_contra hneg
      push Not at hneg
      have hopen : IsOpen (e.symm '' (normalCylinder a b ∩ {w | ψ w < 0})) :=
        e.symm.toHomeomorph.isOpenMap _ ((isOpen_normalCylinder a b).inter
          (isOpen_lt hψ_cd.continuous continuous_const))
      have hmem : e.symm z ∈ e.symm '' (normalCylinder a b ∩ {w | ψ w < 0}) :=
        ⟨z, ⟨hz, hneg⟩, rfl⟩
      obtain ⟨w, ⟨w', ⟨hw'cyl, hw'neg⟩, rfl⟩, hwΩ⟩ := mem_closure_iff.mp hcl _ hopen hmem
      have hgt : g (WithLp.ofLp w').2 < (WithLp.ofLp w').1 := (hmem_Ω w' hw'cyl).mp hwΩ
      change ψ w' < 0 at hw'neg
      linarith [(hψ_sign w' hw'cyl).1.mpr hgt]
    · intro hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · -- `s = g y`: approximate by `(s + ε, y) ∈ normalCylinder a b` with `g y < s + ε`.
        rw [Metric.mem_closure_iff]
        intro ε hε
        rcases z with ⟨⟨s, y⟩⟩
        have hs_gt : -a < s := (mem_normalCylinder.mp hz).1
        have hs_lt : s < a := (mem_normalCylinder.mp hz).2.1
        set δ : ℝ := min (ε / 2) ((a - s) / 2)
        have hδ : 0 < δ := lt_min (by positivity) (by linarith)
        let w : WithLp 2 (ℝ × E) := WithLp.toLp 2 (s + δ, y)
        have hw_cyl : w ∈ normalCylinder a b := by
          rw [mem_normalCylinder]
          refine ⟨?_, ?_, (mem_normalCylinder.mp hz).2.2⟩
          · change -a < s + δ; linarith
          · change s + δ < a; linarith [min_le_right (ε / 2) ((a - s) / 2)]
        have hwΩ : e.symm w ∈ Ω := (hmem_Ω w hw_cyl).mpr (by
          change g y < s + δ; linarith [heq])
        refine ⟨e.symm w, hwΩ, ?_⟩
        rw [e.symm.dist_map]
        have hdist : dist (WithLp.toLp 2 (s, y)) w = δ := by
          rw [dist_eq_norm]
          have hsub : WithLp.toLp 2 (s, y) - w = WithLp.toLp 2 (-δ, (0 : E)) :=
            WithLp.ofLp_injective 2 (Prod.ext (by simp [w]) (by simp [w]))
          rw [hsub, ← Real.sqrt_sq hδ.le, ← Real.sqrt_sq (norm_nonneg _),
            WithLp.prod_norm_sq_eq_of_L2]
          simp [Real.norm_eq_abs]
        rw [hdist]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · exact subset_closure ((hmem_Ω z hz).mpr hlt)
  have hmem_fr : ∀ z ∈ normalCylinder a b,
      e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2 := by
    intro z hz
    rw [frontier, Set.mem_sdiff, hΩopen.interior_eq, hmem_cl z hz, hmem_Ω z hz]
    constructor
    · rintro ⟨hle, hnot⟩; linarith
    · intro heq; exact ⟨heq.ge, by linarith⟩
  exact ⟨e, g, a, b, hex₀, heν₀, ha, hb, hg_cd, hg_cpt, hg0, hg_fderiv0, hcyl_V,
    hg_bound, hmem_Ω, hmem_fr, hmem_cl⟩

/-- Characterization of `HasInwardUnitNormalAt` via any local smooth defining function `(V, φ)`:
for `x ∈ V ∩ frontier Ω` with `∇φ x ≠ 0`, `ν` is an inward unit normal at `x` if and only if
`ν = -(‖∇φ x‖⁻¹ • ∇φ x)`. -/
theorem hasInwardUnitNormalAt_iff_of_definingFunction (hn : 2 ≤ n)
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hΩopen : IsOpen Ω)
    (hV : IsOpen V) (hxV : x ∈ V) (hxfr : x ∈ frontier Ω) (hφ : ContDiff ℝ ∞ φ)
    (hgrad : gradient φ x ≠ 0) (hchart : V ∩ Ω = V ∩ {y | φ y < 0})
    (ν : EuclideanSpace ℝ (Fin n)) :
    HasInwardUnitNormalAt Ω ν x ↔ ν = -(‖gradient φ x‖⁻¹ • gradient φ x) := by
  have hφ0 : φ x = 0 := by
    have hnot_lt : ¬ φ x < 0 := fun hlt ↦ by
      have hxΩ : x ∈ Ω := (hchart.symm ▸ ⟨hxV, hlt⟩ : x ∈ V ∩ Ω).2
      exact hxfr.2 (hΩopen.interior_eq.symm ▸ hxΩ)
    have hle : φ x ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hopen : IsOpen (V ∩ {y | 0 < φ y}) :=
        hV.inter (isOpen_lt continuous_const hφ.continuous)
      obtain ⟨y, ⟨hyV, hypos⟩, hyΩ⟩ := mem_closure_iff.mp hxfr.1 _ hopen ⟨hxV, hpos⟩
      have hylt : φ y < 0 := (hchart ▸ ⟨hyV, hyΩ⟩ : y ∈ V ∩ {z | φ z < 0}).2
      change 0 < φ y at hypos
      linarith
    linarith
  obtain ⟨e, g, a, b, hex, heν, ha, hb, hg_cd, -, hg0, hdg0, hcyl_V, hg_bound,
    hmem_Ω, hmem_fr, -⟩ :=
    exists_smoothGraphChart_of_definingFunction hn hΩopen hV hxV hφ hφ0 hgrad hchart
  have he0 : e.symm 0 = x := by rw [← hex, e.symm_apply_apply]
  set ν₀ : EuclideanSpace ℝ (Fin n) := -(‖gradient φ x‖⁻¹ • gradient φ x)
  have hν₀_norm : ‖ν₀‖ = 1 := norm_inv_smul_gradient_eq_one hgrad
  constructor
  · intro hν
    obtain ⟨-, hνnorm, ⟨ε, hε, hray⟩, htan⟩ := hasInwardUnitNormalAt_iff.mp hν
    -- Every `τ ⊥ ν` satisfies `⟨∇φ x, τ⟩ = 0`.
    have horth : ∀ τ : EuclideanSpace ℝ (Fin n),
        inner ℝ τ ν = 0 → inner ℝ (gradient φ x) τ = 0 := by
      intro τ hτ
      obtain ⟨γ, hγ0, hγderiv, hγfr⟩ := htan τ hτ
      have hγV : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ V :=
        (hγderiv.continuousAt.eventually (hV.mem_nhds (by rwa [hγ0])))
      have hφγ : (fun r ↦ φ (γ r)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        filter_upwards [hγfr, hγV] with r hrfr hrV
        have hnot_lt : ¬ φ (γ r) < 0 := fun hlt ↦
          hrfr.2 (hΩopen.interior_eq.symm ▸ (hchart.symm ▸ ⟨hrV, hlt⟩ : γ r ∈ V ∩ Ω).2)
        have hle : φ (γ r) ≤ 0 := by
          by_contra hpos
          push Not at hpos
          obtain ⟨y, ⟨hyV, hypos⟩, hyΩ⟩ :=
            mem_closure_iff.mp hrfr.1 _ (hV.inter (isOpen_lt continuous_const hφ.continuous))
              ⟨hrV, hpos⟩
          have hylt : φ y < 0 := (hchart ▸ ⟨hyV, hyΩ⟩ : y ∈ V ∩ {z | φ z < 0}).2
          change 0 < φ y at hypos
          linarith
        exact le_antisymm hle (not_lt.mp hnot_lt)
      have hderiv0 : deriv (fun r ↦ φ (γ r)) 0 = 0 := by
        rw [hφγ.deriv_eq]; simp
      have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x)) (γ 0) := by
        rw [hγ0]
        exact hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable (by simp) x).hasGradientAt
      have hcomp := hφ_at.comp_hasDerivAt (0 : ℝ) hγderiv
      have hval : deriv (fun r ↦ φ (γ r)) 0 = inner ℝ (gradient φ x) τ := by
        change deriv (φ ∘ γ) 0 = inner ℝ (gradient φ x) τ
        rw [hcomp.deriv, InnerProductSpace.toDual_apply_apply]
      linarith
    -- Decompose `∇φ x` along `ν`: `∇φ x - ⟨∇φ x, ν⟩ ν` is orthogonal to `ν`, hence vanishes.
    set c : ℝ := inner ℝ (gradient φ x) ν
    have hw_orth : inner ℝ (gradient φ x - c • ν) ν = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνnorm]
      simp [c]
    have hgrad_colin : gradient φ x = c • ν := by
      have h0 := horth (gradient φ x - c • ν) hw_orth
      have hsq : inner ℝ (gradient φ x - c • ν) (gradient φ x - c • ν) = 0 := by
        rw [inner_sub_right, inner_smul_right, hw_orth, mul_zero, sub_zero, real_inner_comm, h0]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hsq)
    -- The inward ray `x + r ν ∈ Ω` forces `c < 0`.
    have hc_le : c ≤ 0 := by
      have hray_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), φ (x + r • ν) < 0 := by
        have hV_ev : ∀ᶠ r in 𝓝 (0 : ℝ), x + r • ν ∈ V :=
          ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
            (by simpa using hV.mem_nhds hxV))
        filter_upwards [nhdsWithin_le_nhds hV_ev, Ioo_mem_nhdsGT hε] with r hrV hrIoo
        exact (hchart ▸ ⟨hrV, hray r hrIoo⟩ : x + r • ν ∈ V ∩ {z | φ z < 0}).2
      have hslope :
          ∀ᶠ r in 𝓝[>] (0 : ℝ), r⁻¹ • (φ (x + (0 + r) • ν) - φ (x + (0 : ℝ) • ν)) ≤ 0 := by
        filter_upwards [hray_ev, self_mem_nhdsWithin] with r hr hrpos
        simp only [zero_add, zero_smul, add_zero, hφ0, sub_zero, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hrpos)) hr.le
      have hderiv : HasDerivAt (fun r : ℝ ↦ φ (x + r • ν)) c 0 := by
        have hlin : HasDerivAt (fun r : ℝ ↦ x + r • ν) ν (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x
        have hφ_at :
            HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x)) (x + (0 : ℝ) • ν) := by
          simpa using
            hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable (by simp) x).hasGradientAt
        have h1 := hφ_at.comp_hasDerivAt (0 : ℝ) hlin
        have h1' : HasDerivAt (fun r : ℝ ↦ φ (x + r • ν))
            (InnerProductSpace.toDual ℝ _ (gradient φ x) ν) 0 := h1
        simpa only [InnerProductSpace.toDual_apply_apply, c] using h1'
      have htend := hderiv.tendsto_slope_zero_right
      exact le_of_tendsto htend hslope
    have hc_ne : c ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hgrad_colin; exact hgrad hgrad_colin
    have hc_neg : c < 0 := lt_of_le_of_ne hc_le hc_ne
    have hnorm_grad : ‖gradient φ x‖ = -c := by
      rw [hgrad_colin, norm_smul, Real.norm_eq_abs, abs_of_neg hc_neg, hνnorm, mul_one]
    change ν = -(‖gradient φ x‖⁻¹ • gradient φ x)
    rw [hnorm_grad, hgrad_colin, smul_smul]
    have hinv : (-c)⁻¹ * c = -1 := by field_simp [hc_ne]
    rw [hinv, neg_smul, one_smul, neg_neg]
  · rintro rfl
    refine hasInwardUnitNormalAt_iff.mpr ⟨hxfr, hν₀_norm, ?_, ?_⟩
    · refine ⟨a, ha, fun r hr ↦ ?_⟩
      have hpt : x + r • ν₀ = e.symm (WithLp.toLp 2 (r, 0)) := by
        apply e.injective
        rw [e.apply_symm_apply]
        have hmap := e.map_vadd x (r • ν₀)
        have heν' : e.linearIsometryEquiv ν₀ =
            WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (n - 1)))) := heν
        rw [vadd_eq_add, vadd_eq_add, hex, add_zero, map_smul, heν'] at hmap
        rw [add_comm, hmap]
        exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      rw [hpt]
      refine (hmem_Ω _ ?_).mpr ?_
      · rw [mem_normalCylinder]
        refine ⟨?_, ?_, ?_⟩
        · change -a < r; linarith [hr.1]
        · exact hr.2
        · simpa using hb
      · simpa [hg0] using hr.1
    · intro τ hτ
      have hfst : (WithLp.ofLp (e.linear τ)).1 = 0 := by
        have h := e.linearIsometryEquiv.inner_map_map τ ν₀
        have heν' : e.linearIsometryEquiv ν₀ =
            WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (n - 1)))) := heν
        rw [hτ, heν', WithLp.prod_inner_apply] at h
        simpa using h
      set τ' : EuclideanSpace ℝ (Fin (n - 1)) := (WithLp.ofLp (e.linear τ)).2
      let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
        fun r ↦ e.symm (WithLp.toLp 2 (g (r • τ'), r • τ'))
      refine ⟨γ, ?_, ?_, ?_⟩
      · have h0eq : WithLp.toLp 2 (g ((0 : ℝ) • τ'), (0 : ℝ) • τ') = 0 :=
          WithLp.ofLp_injective 2 (Prod.ext (by simp [hg0]) (by simp))
        change e.symm (WithLp.toLp 2 (g ((0 : ℝ) • τ'), (0 : ℝ) • τ')) = x
        rw [h0eq, he0]
      · have hg_comp : HasDerivAt (fun r : ℝ ↦ g (r • τ')) 0 0 := by
          have h1 : HasDerivAt (fun r : ℝ ↦ r • τ') τ' (0 : ℝ) := by
            simpa using (hasDerivAt_id (0 : ℝ)).smul_const τ'
          have hg_at : HasFDerivAt g (fderiv ℝ g 0) ((0 : ℝ) • τ') := by
            simpa using (hg_cd.differentiable (by simp) 0).hasFDerivAt
          have h2 : HasDerivAt (fun r : ℝ ↦ g (r • τ')) (fderiv ℝ g 0 τ') (0 : ℝ) :=
            hg_at.comp_hasDerivAt (0 : ℝ) h1
          simpa only [hdg0, zero_apply] using h2
        have hpair : HasDerivAt (fun r : ℝ ↦ WithLp.toLp 2 (g (r • τ'), r • τ'))
            (WithLp.toLp 2 ((0 : ℝ), τ')) (0 : ℝ) := by
          have h1 : HasDerivAt (fun r : ℝ ↦ (g (r • τ'), r • τ')) ((0 : ℝ), τ') (0 : ℝ) :=
            HasDerivAt.prodMk hg_comp (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const τ')
          exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.hasFDerivAt.comp_hasDerivAt
            (0 : ℝ) h1
        have hcomp : HasDerivAt γ
            (e.symm.linearIsometryEquiv (WithLp.toLp 2 ((0 : ℝ), τ'))) (0 : ℝ) :=
          (affineIsometryEquiv_hasFDerivAt e.symm _).comp_hasDerivAt (0 : ℝ) hpair
        have hvec : e.symm.linearIsometryEquiv (WithLp.toLp 2 ((0 : ℝ), τ')) = τ := by
          apply e.linearIsometryEquiv.injective
          have hsymm_lin : e.symm.linearIsometryEquiv = e.linearIsometryEquiv.symm := rfl
          rw [hsymm_lin, e.linearIsometryEquiv.apply_symm_apply]
          exact WithLp.ofLp_injective 2 (Prod.ext (by simpa using hfst.symm) rfl)
        rwa [hvec] at hcomp
      · have hcont : Continuous (fun r : ℝ ↦ WithLp.toLp 2 (g (r • τ'), r • τ')) :=
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.continuous.comp
            ((hg_cd.continuous.comp (continuous_id.smul continuous_const)).prodMk
              (continuous_id.smul continuous_const))
        have h0mem : WithLp.toLp 2 (g ((0 : ℝ) • τ'), (0 : ℝ) • τ') ∈ normalCylinder a b := by
          have h0eq : WithLp.toLp 2 (g ((0 : ℝ) • τ'), (0 : ℝ) • τ') = 0 :=
            WithLp.ofLp_injective 2 (Prod.ext (by simp [hg0]) (by simp))
          rw [h0eq]
          exact zero_mem_normalCylinder ha hb
        filter_upwards [(isOpen_normalCylinder a b).preimage hcont |>.mem_nhds h0mem] with r hr
        exact (hmem_fr _ hr).mpr rfl

/-- Every smooth bounded domain in `ℝⁿ` (`n ≥ 2`) becomes a Lipschitz domain (with constant `1`)
after isometric splitting via `euclidSplitEquiv hn`. -/
theorem isLipschitzDomainWith_euclidSplit (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    (euclidSplitEquiv hn '' Ω).IsLipschitzDomainWith 1 := by
  set S := euclidSplitEquiv hn '' Ω
  have hSopen : IsOpen S := (euclidSplitEquiv hn).toHomeomorph.isOpenMap Ω hΩ.isOpen
  refine isLipschitzDomainWith_of_contDiffAt_fderiv_eq_zero hSopen zero_lt_one fun y hy ↦ ?_
  have hy' : (euclidSplitEquiv hn).symm y ∈ frontier Ω := by
    have hfr := (euclidSplitEquiv hn).toHomeomorph.image_frontier Ω
    change y ∈ frontier ((euclidSplitEquiv hn).toHomeomorph '' Ω) at hy
    rw [← hfr] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using hx
  obtain ⟨V, φ, hV, hxV, hφ, hφ0, hgrad, hchart⟩ := (isSmoothBoundedDomain_iff.mp hΩ).2.2 _ hy'
  obtain ⟨e, g, a, b, hex, -, ha, hb, hg_cd, -, hg0, hdg0, -, -, hmem_Ω, -, -⟩ :=
    exists_smoothGraphChart_of_definingFunction hn hΩ.isOpen hV hxV hφ hφ0 hgrad hchart
  let e' : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
    (euclidSplitEquiv hn).symm.toAffineIsometryEquiv.trans e
  refine ⟨e', g, a, b, ?_, ha, hb, hg0, (hg_cd.of_le (by simp)).contDiffAt, hdg0, fun z hz ↦ ?_⟩
  · simp [e', hex]
  · have hsymm : e'.symm z = euclidSplitEquiv hn (e.symm z) := rfl
    rw [hsymm, (euclidSplitEquiv hn).injective.mem_set_image]
    exact hmem_Ω z hz

end SmoothGraphCharts

/-! ### Global Smooth Defining Function and Curvature Barrier -/

section GlobalDefiningFunction

variable {n : ℕ}

/-- Every smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) admits a global smooth defining function
`ρ ∈ C^∞(ℝⁿ)` that is strictly positive on `Ω`, zero on `frontier Ω`, strictly negative outside
`closure Ω`, and whose gradient on `frontier Ω` is the unique inward unit normal field. -/
theorem exists_globalSmoothDefiningFunction (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ ρ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ρ ∧
      (∀ x ∈ Ω, 0 < ρ x) ∧
      (∀ x ∈ frontier Ω, ρ x = 0) ∧
      (∀ x ∈ (closure Ω)ᶜ, ρ x < 0) ∧
      (∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1 ∧
        ∀ ν, HasInwardUnitNormalAt Ω ν x ↔ ν = gradient ρ x) := by
  classical
  -- At each boundary point `x₀`, shrink `V` so `∇φ ≠ 0` on `V` and `V ∩ cl Ω = V ∩ {φ ≤ 0}`.
  have hloc : ∀ x₀ ∈ frontier Ω, ∃ (W : Set (EuclideanSpace ℝ (Fin n)))
      (ψ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ ContDiff ℝ ∞ ψ ∧
      (∀ x ∈ W, x ∈ Ω → 0 < ψ x) ∧
      (∀ x ∈ W, x ∈ frontier Ω → ψ x = 0) ∧
      (∀ x ∈ W, x ∈ (closure Ω)ᶜ → ψ x < 0) ∧
      (∀ x ∈ W, x ∈ frontier Ω → ‖gradient ψ x‖ = 1 ∧
        ∀ ν, HasInwardUnitNormalAt Ω ν x ↔ ν = gradient ψ x) := by
    intro x₀ hx₀
    obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
      (isSmoothBoundedDomain_iff.mp hΩ).2.2 x₀ hx₀
    obtain ⟨e, g, a, b, hex, -, ha, hb, -, -, -, -, hcyl_V, -, hmem_Ω, hmem_fr, hmem_cl⟩ :=
      exists_smoothGraphChart_of_definingFunction hn hΩ.isOpen hV hx₀V hφ hφ0 hgrad hchart
    have hgnz : IsOpen {x | gradient φ x ≠ 0} :=
      isOpen_ne.preimage (hφ.continuous_fderiv (by simp) |>.comp continuous_id |> fun _ ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
          (hφ.continuous_fderiv (by simp)))
    let W₀ : Set (EuclideanSpace ℝ (Fin n)) :=
      (e.symm '' normalCylinder a b) ∩ {x | gradient φ x ≠ 0}
    have hW₀_open : IsOpen W₀ :=
      (e.symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder a b)).inter hgnz
    have hx₀W₀ : x₀ ∈ W₀ :=
      ⟨⟨0, zero_mem_normalCylinder ha hb, by rw [← hex, e.symm_apply_apply]⟩, hgrad⟩
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hW₀_open x₀ hx₀W₀
    let bump : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
    let W : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x₀ (r / 2)
    have hW_sub : W ⊆ W₀ := (Metric.ball_subset_ball (by linarith)).trans hr_sub
    -- Smoothly modify `‖∇φ‖` outside `ball x₀ (3r/4)` so `ψ = -φ / ‖∇φ‖` is `C^∞`.
    let denom : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ Real.sqrt (‖gradient φ x‖ ^ 2 + (1 - bump x) ^ 2)
    have hdenom_pos : ∀ x, 0 < denom x := by
      intro x
      refine Real.sqrt_pos.mpr ?_
      by_cases hx : x ∈ Metric.ball x₀ r
      · have hne : gradient φ x ≠ 0 := (hr_sub hx).2
        have h1 : 0 < ‖gradient φ x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        nlinarith [sq_nonneg (1 - bump x)]
      · have hnot : x ∉ tsupport bump := by
          rw [bump.tsupport_eq]
          exact fun h ↦ hx (Metric.closedBall_subset_ball
            (by change (3 * r / 4 : ℝ) < r; linarith) h)
        rw [image_eq_zero_of_notMem_tsupport hnot]
        positivity
    have hdenom_cd : ContDiff ℝ ∞ denom := by
      have hgrad_cd : ContDiff ℝ ∞ (gradient φ) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
          (hφ.fderiv_right (m := ∞) (by simp))
      have hinner_cd : ContDiff ℝ ∞ (fun x ↦ ‖gradient φ x‖ ^ 2 + (1 - bump x) ^ 2) := by
        have h1 : ContDiff ℝ ∞ (fun x ↦ ‖gradient φ x‖ ^ 2) := by
          have heq : (fun x ↦ ‖gradient φ x‖ ^ 2) =
              fun x ↦ inner ℝ (gradient φ x) (gradient φ x) :=
            funext fun x ↦ (real_inner_self_eq_norm_sq _).symm
          rw [heq]
          exact hgrad_cd.inner ℝ hgrad_cd
        exact h1.add ((contDiff_const.sub bump.contDiff).pow 2)
      refine hinner_cd.sqrt fun x ↦ ?_
      have := hdenom_pos x
      exact (Real.sqrt_pos.mp this).ne'
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -φ x / denom x
    have hψ_cd : ContDiff ℝ ∞ ψ := hφ.neg.div hdenom_cd (fun x ↦ (hdenom_pos x).ne')
    have hdenom_eq : ∀ x ∈ W, denom x = ‖gradient φ x‖ := by
      intro x hx
      have hb1 : bump x = 1 := bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      simp [denom, hb1, Real.sqrt_sq (norm_nonneg _)]
    have hW_V : W ⊆ V := hW_sub.trans (inter_subset_left.trans hcyl_V)
    have hW_φ_neg : ∀ x ∈ W, x ∈ Ω ↔ φ x < 0 := fun x hx ↦ by
      have hxV : x ∈ V := hW_V hx
      constructor
      · intro h; exact (hchart ▸ ⟨hxV, h⟩ : x ∈ V ∩ {y | φ y < 0}).2
      · intro h; exact (hchart.symm ▸ ⟨hxV, h⟩ : x ∈ V ∩ Ω).2
    refine ⟨W, ψ, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), hψ_cd, ?_, ?_, ?_, ?_⟩
    · intro x hx hxΩ
      exact div_pos (neg_pos.mpr ((hW_φ_neg x hx).mp hxΩ)) (hdenom_pos x)
    · intro x hx hxfr
      have hφx : φ x = 0 := by
        have hnot : ¬ φ x < 0 := fun hlt ↦
          hxfr.2 (hΩ.isOpen.interior_eq.symm ▸ (hW_φ_neg x hx).mpr hlt)
        have hle : φ x ≤ 0 := by
          by_contra hpos; push Not at hpos
          obtain ⟨y, ⟨hyW, hypos⟩, hyΩ⟩ := mem_closure_iff.mp hxfr.1 _
            (Metric.isOpen_ball.inter (isOpen_lt continuous_const hφ.continuous)) ⟨hx, hpos⟩
          have hylt : φ y < 0 := (hW_φ_neg y hyW).mp hyΩ
          change 0 < φ y at hypos
          linarith
        linarith
      simp [ψ, hφx]
    · intro x hx hxout
      have hφ_pos : 0 < φ x := by
        have hnotfr : x ∉ frontier Ω := fun h ↦ hxout h.1
        have hnotΩ : x ∉ Ω := fun h ↦ hxout (subset_closure h)
        have hge : 0 ≤ φ x := not_lt.mp fun hlt ↦ hnotΩ ((hW_φ_neg x hx).mpr hlt)
        have hne : φ x ≠ 0 := by
          intro h0
          -- If `φ x = 0` and `x ∈ W`, `x ∈ frontier Ω`, contradiction!
          have hfrx : x ∈ frontier Ω := by
            have hgradx : gradient φ x ≠ 0 := (hW_sub hx).2
            have hclx : x ∈ closure Ω := by
              rw [Metric.mem_closure_iff]
              intro ε hε
              have hderiv : HasDerivAt (fun t : ℝ ↦ φ (x + t • (-gradient φ x)))
                  (-‖gradient φ x‖ ^ 2) 0 := by
                have hlin : HasDerivAt (fun t : ℝ ↦ x + t • (-gradient φ x))
                    (-gradient φ x) (0 : ℝ) := by
                  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-gradient φ x)).const_add x
                have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x))
                    (x + (0 : ℝ) • (-gradient φ x)) := by
                  simpa using hasGradientAt_iff_hasFDerivAt.mp
                    (hφ.differentiable (by simp) x).hasGradientAt
                have h1 : HasDerivAt (fun t : ℝ ↦ φ (x + t • (-gradient φ x)))
                    (InnerProductSpace.toDual ℝ _ (gradient φ x) (-gradient φ x)) 0 :=
                  hφ_at.comp_hasDerivAt (0 : ℝ) hlin
                simpa only [InnerProductSpace.toDual_apply_apply, inner_neg_right,
                  real_inner_self_eq_norm_sq] using h1
              have hneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (x + t • (-gradient φ x)) < 0 := by
                have hslope := hderiv.tendsto_slope_zero_right
                have hlt : -‖gradient φ x‖ ^ 2 < 0 :=
                  neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hgradx))
                filter_upwards [hslope.eventually (gt_mem_nhds hlt), self_mem_nhdsWithin] with
                  t ht htpos
                simp only [zero_add, zero_smul, add_zero, h0, sub_zero, smul_eq_mul] at ht
                have hpos_inv : 0 < t⁻¹ := inv_pos.mpr htpos
                nlinarith
              have hW_ev : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • (-gradient φ x) ∈ W :=
                (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
                  (by simpa using Metric.isOpen_ball.mem_nhds hx)
              have hball_ev : ∀ᶠ t in 𝓝 (0 : ℝ), dist x (x + t • (-gradient φ x)) < ε := by
                have hcont : ContinuousAt (fun t : ℝ ↦ dist x (x + t • (-gradient φ x))) 0 :=
                  (continuous_const.dist (continuous_const.add
                    (continuous_id.smul continuous_const))).continuousAt
                have hmem : Iio ε ∈ 𝓝 (dist x (x + (0 : ℝ) • (-gradient φ x))) := by
                  simpa [dist_self] using Iio_mem_nhds hε
                exact hcont.eventually hmem
              have hW_ev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • (-gradient φ x) ∈ W :=
                hW_ev.filter_mono nhdsWithin_le_nhds
              have hball_ev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist x (x + t • (-gradient φ x)) < ε :=
                hball_ev.filter_mono nhdsWithin_le_nhds
              obtain ⟨t, htneg, htW, htball⟩ := (hneg_ev.and (hW_ev'.and hball_ev')).exists
              exact ⟨x + t • (-gradient φ x), (hW_φ_neg _ htW).mpr htneg, htball⟩
            exact ⟨hclx, by rwa [hΩ.isOpen.interior_eq]⟩
          exact hnotfr hfrx
        exact lt_of_le_of_ne hge hne.symm
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hφ_pos) (hdenom_pos x)
    · intro x hx hxfr
      have hgradx : gradient φ x ≠ 0 := (hW_sub hx).2
      have hφx : φ x = 0 := by
        have hnot : ¬ φ x < 0 := fun hlt ↦
          hxfr.2 (hΩ.isOpen.interior_eq.symm ▸ (hW_φ_neg x hx).mpr hlt)
        have hle : φ x ≤ 0 := by
          by_contra hpos; push Not at hpos
          obtain ⟨y, ⟨hyW, hypos⟩, hyΩ⟩ := mem_closure_iff.mp hxfr.1 _
            (Metric.isOpen_ball.inter (isOpen_lt continuous_const hφ.continuous)) ⟨hx, hpos⟩
          have hylt : φ y < 0 := (hW_φ_neg y hyW).mp hyΩ
          change 0 < φ y at hypos
          linarith
        linarith
      -- At `x ∈ W ∩ frontier Ω`, `φ x = 0`, so `∇ψ x = -(‖∇φ x‖⁻¹ • ∇φ x)`.
      have hgrad_ψ : gradient ψ x = -(‖gradient φ x‖⁻¹ • gradient φ x) := by
        have h1 : HasFDerivAt (fun y ↦ -φ y) (-InnerProductSpace.toDual ℝ _ (gradient φ x)) x :=
          (hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable (by simp) x).hasGradientAt).neg
        have h2 : HasFDerivAt (fun y ↦ (denom y)⁻¹)
            (-((denom x) ^ 2)⁻¹ • fderiv ℝ denom x) x := by
          have hinv := (hasDerivAt_inv (hdenom_pos x).ne').comp_hasFDerivAt x
            (hdenom_cd.differentiable (by simp) x).hasFDerivAt
          refine hinv.congr_fderiv ?_
          ext v; simp
        have hmul : HasFDerivAt ψ
            (InnerProductSpace.toDual ℝ _ (-(‖gradient φ x‖⁻¹ • gradient φ x))) x := by
          have hm := h1.fun_mul h2
          have heq : ψ = fun y ↦ (-φ y) * (denom y)⁻¹ :=
            funext fun y ↦ div_eq_mul_inv (-φ y) (denom y)
          rw [← heq] at hm
          refine hm.congr_fderiv ?_
          ext v
          simp only [add_apply, smul_apply, neg_apply,
            InnerProductSpace.toDual_apply_apply, smul_eq_mul, hφx, neg_zero, zero_mul, zero_add,
            hdenom_eq x hx, inner_neg_left, real_inner_smul_left]
          ring
        exact HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr hmul)
      rw [hgrad_ψ]
      exact ⟨norm_inv_smul_gradient_eq_one hgradx, fun ν ↦
        hasInwardUnitNormalAt_iff_of_definingFunction hn hΩ.isOpen hV (hW_V hx) hxfr hφ hgradx
          hchart ν⟩
  -- Cover compact `frontier Ω` with finitely many such charts, plus `Ω` and `(closure Ω)ᶜ`.
  have hfr_cpt : IsCompact (frontier Ω) := hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  choose W ψ hW_open hxW hψ_cd hψ_pos hψ_zero hψ_neg hψ_grad using hloc
  have hcover : frontier Ω ⊆ ⋃ x : frontier Ω, W x.1 x.2 := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hxW x hx⟩
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover (fun x : frontier Ω ↦ W x.1 x.2)
    (fun x ↦ hW_open x.1 x.2) hcover
  -- Open cover of `univ`: `none` = `Ω`, `some none` = `(closure Ω)ᶜ`, `some (some i)` = `W i`.
  let ι := Option (Option t)
  let U : ι → Set (EuclideanSpace ℝ (Fin n)) := fun
    | none => Ω
    | some none => (closure Ω)ᶜ
    | some (some i) => W i.1.1 i.1.2
  have hU_open : ∀ i : ι, IsOpen (U i) := by
    rintro (_ | _ | i)
    · exact hΩ.isOpen
    · exact isClosed_closure.isOpen_compl
    · exact hW_open i.1.1 i.1.2
  have hU_cover : (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ i : ι, U i := by
    intro x _
    by_cases hxΩ : x ∈ Ω
    · exact mem_iUnion.mpr ⟨none, hxΩ⟩
    · by_cases hxcl : x ∈ closure Ω
      · have hxfr : x ∈ frontier Ω := ⟨hxcl, by rwa [hΩ.isOpen.interior_eq]⟩
        obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht hxfr)
        exact mem_iUnion.mpr ⟨some (some ⟨i, hit⟩), hxi⟩
      · exact mem_iUnion.mpr ⟨some none, hxcl⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    isClosed_univ U hU_open hU_cover
  let f : ι → EuclideanSpace ℝ (Fin n) → ℝ := fun
    | none => fun _ ↦ 1
    | some none => fun _ ↦ -1
    | some (some i) => ψ i.1.1 i.1.2
  have hf_cd : ∀ i : ι, ContDiff ℝ ∞ (f i) := by
    rintro (_ | _ | i)
    · exact contDiff_const
    · exact contDiff_const
    · exact hψ_cd i.1.1 i.1.2
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ i : ι, χ i x * f i x
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    ContDiff.sum fun i _ ↦ (χ i).contMDiff.contDiff.mul (hf_cd i)
  have hχ_sum : ∀ x, ∑ i : ι, χ i x = 1 := fun x ↦ by
    simpa [finsum_eq_sum_of_fintype] using χ.sum_eq_one (mem_univ x)
  have hχ_supp : ∀ i x, χ i x ≠ 0 → x ∈ U i := fun i x hx ↦
    hχ i (subset_tsupport (χ i) hx)
  refine ⟨ρ, hρ_cd, ?_, ?_, ?_, ?_⟩
  · -- `ρ > 0` on `Ω`.
    intro x hxΩ
    have hnonneg : ∀ i : ι, 0 ≤ χ i x * f i x := by
      intro i
      by_cases h0 : χ i x = 0
      · simp [h0]
      · have hxU := hχ_supp i x h0
        rcases i with _ | _ | i
        · exact mul_nonneg (χ.nonneg _ x) zero_le_one
        · exact (hxU (subset_closure hxΩ)).elim
        · exact mul_nonneg (χ.nonneg _ x) (hψ_pos i.1.1 i.1.2 x hxU hxΩ).le
    have hpos_ex : ∃ i : ι, 0 < χ i x * f i x := by
      have hne : ∃ i : ι, χ i x ≠ 0 := by
        by_contra hall
        push Not at hall
        have := hχ_sum x
        simp [hall] at this
      obtain ⟨i, hi⟩ := hne
      have hpos : 0 < χ i x := lt_of_le_of_ne (χ.nonneg i x) (Ne.symm hi)
      have hxU := hχ_supp i x hi
      refine ⟨i, mul_pos hpos ?_⟩
      rcases i with _ | _ | i
      · exact zero_lt_one
      · exact (hxU (subset_closure hxΩ)).elim
      · exact hψ_pos i.1.1 i.1.2 x hxU hxΩ
    obtain ⟨i₀, hi₀⟩ := hpos_ex
    exact Finset.sum_pos' (fun i _ ↦ hnonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  · -- `ρ = 0` on `frontier Ω`.
    intro x hxfr
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h0 : χ i x = 0
    · simp [h0]
    · have hxU := hχ_supp i x h0
      rcases i with _ | _ | i
      · exact (hxfr.2 (hΩ.isOpen.interior_eq.symm ▸ hxU)).elim
      · exact (hxU hxfr.1).elim
      · simp [f, hψ_zero i.1.1 i.1.2 x hxU hxfr]
  · -- `ρ < 0` on `(closure Ω)ᶜ`.
    intro x hxout
    have hnonpos : ∀ i : ι, χ i x * f i x ≤ 0 := by
      intro i
      by_cases h0 : χ i x = 0
      · simp [h0]
      · have hxU := hχ_supp i x h0
        rcases i with _ | _ | i
        · exact (hxout (subset_closure hxU)).elim
        · exact mul_nonpos_of_nonneg_of_nonpos (χ.nonneg _ x) (by norm_num)
        · exact mul_nonpos_of_nonneg_of_nonpos (χ.nonneg _ x) (hψ_neg i.1.1 i.1.2 x hxU hxout).le
    have hneg_ex : ∃ i : ι, χ i x * f i x < 0 := by
      have hne : ∃ i : ι, χ i x ≠ 0 := by
        by_contra hall; push Not at hall
        have := hχ_sum x; simp [hall] at this
      obtain ⟨i, hi⟩ := hne
      have hpos : 0 < χ i x := lt_of_le_of_ne (χ.nonneg i x) (Ne.symm hi)
      have hxU := hχ_supp i x hi
      refine ⟨i, mul_neg_of_pos_of_neg hpos ?_⟩
      rcases i with _ | _ | i
      · exact (hxout (subset_closure hxU)).elim
      · norm_num
      · exact hψ_neg i.1.1 i.1.2 x hxU hxout
    obtain ⟨i₀, hi₀⟩ := hneg_ex
    have hpos_sum : 0 < ∑ i : ι, -(χ i x * f i x) :=
      Finset.sum_pos' (fun i _ ↦ neg_nonneg.mpr (hnonpos i))
        ⟨i₀, Finset.mem_univ i₀, neg_pos.mpr hi₀⟩
    rw [Finset.sum_neg_distrib] at hpos_sum
    linarith
  · -- On `frontier Ω`, `∇ρ x` is the unique inward unit normal.
    intro x hxfr
    obtain ⟨i₀, hi₀t, hxWi₀⟩ := mem_iUnion₂.mp (ht hxfr)
    obtain ⟨hν₀_norm, hν₀_iff⟩ := hψ_grad i₀.1 i₀.2 x hxWi₀ hxfr
    set ν₀ : EuclideanSpace ℝ (Fin n) := gradient (ψ i₀.1 i₀.2) x
    have hν₀_inw : HasInwardUnitNormalAt Ω ν₀ x := (hν₀_iff ν₀).mpr rfl
    -- Compute `fderiv ℝ ρ x` term-by-term: at `x ∈ frontier Ω`, `χ none` and `χ (some none)`
    -- vanish on a neighborhood of `x`, and for `some (some i)` with `x ∈ tsupport (χ i)`,
    -- `f i x = 0` and `∇(f i) x = ν₀`!
    have hterm_deriv : ∀ i : ι, HasFDerivAt (fun y ↦ χ i y * f i y)
        (χ i x • InnerProductSpace.toDual ℝ _ ν₀) x := by
      intro i
      by_cases hxts : x ∈ tsupport (χ i)
      · have hxU : x ∈ U i := hχ i hxts
        rcases i with _ | _ | i
        · exact (hxfr.2 (hΩ.isOpen.interior_eq.symm ▸ hxU)).elim
        · exact (hxU hxfr.1).elim
        · have hf0 : f (some (some i)) x = 0 := hψ_zero i.1.1 i.1.2 x hxU hxfr
          have hgrad_eq : gradient (f (some (some i))) x = ν₀ :=
            ((hψ_grad i.1.1 i.1.2 x hxU hxfr).2 ν₀).mp hν₀_inw |>.symm
          have h1 := ((χ (some (some i))).contMDiff.contDiff.differentiable (by simp) x).hasFDerivAt
          have h2 : HasFDerivAt (f (some (some i))) (InnerProductSpace.toDual ℝ _ ν₀) x := by
            rw [← hgrad_eq]
            exact hasGradientAt_iff_hasFDerivAt.mp
              ((hf_cd (some (some i))).differentiable (by simp) x).hasGradientAt
          have hmul := h1.fun_mul h2
          simpa [hf0] using hmul
      · have hev : (fun y ↦ χ i y * f i y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport (χ i)).isOpen_compl.mem_nhds hxts] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        have hχ0 : χ i x = 0 := image_eq_zero_of_notMem_tsupport hxts
        simpa [hχ0] using (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
    have hρ_deriv : HasFDerivAt ρ (InnerProductSpace.toDual ℝ _ ν₀) x := by
      have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_deriv i
      refine hsum.congr_fderiv ?_
      ext v
      simp only [sum_apply, smul_apply, smul_eq_mul, ← Finset.sum_mul, hχ_sum x, one_mul]
    have hgrad_ρ : gradient ρ x = ν₀ :=
      HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr hρ_deriv)
    rw [hgrad_ρ]
    exact ⟨hν₀_norm, hν₀_iff⟩

/-- Curvature barrier associated with a global smooth defining function `ρ`: for `κ` bounding
`‖fderiv ℝ (gradient ρ) x‖` on `closure Ω`, `ψ(x) = exp ((2κ + 1) ρ(x))` satisfies `ψ ∈ C^∞`,
`1 ≤ ψ ≤ C₀` on `closure Ω`, and `⟨∇ψ x, ∇ρ x⟩ = (2κ + 1) ψ x` on `frontier Ω`. -/
theorem exists_curvatureBarrier {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) :
    ∃ (κ C₀ : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ),
      0 ≤ κ ∧ 1 ≤ C₀ ∧ ContDiff ℝ ∞ ψ ∧
      (∀ x ∈ closure Ω, ‖fderiv ℝ (gradient ρ) x‖ ≤ κ) ∧
      (∀ x ∈ closure Ω, 1 ≤ ψ x ∧ ψ x ≤ C₀) ∧
      (∀ x ∈ frontier Ω, inner ℝ (gradient ψ x) (gradient ρ x) = (2 * κ + 1) * ψ x) := by
  have hgrad_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hρ_cd.fderiv_right (m := ∞) (by simp))
  have hκ_cont : Continuous (fun x ↦ ‖fderiv ℝ (gradient ρ) x‖) :=
    (hgrad_cd.continuous_fderiv (by simp)).norm
  obtain ⟨κ₀, hκ₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hκ_cont.continuousOn
  set κ : ℝ := max 0 κ₀
  have hκ_nn : 0 ≤ κ := le_max_left 0 κ₀
  have hκ_bd : ∀ x ∈ closure Ω, ‖fderiv ℝ (gradient ρ) x‖ ≤ κ := fun x hx ↦
    (by simpa using hκ₀ x hx : ‖fderiv ℝ (gradient ρ) x‖ ≤ κ₀).trans (le_max_right 0 κ₀)
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp ((2 * κ + 1) * ρ x)
  have hψ_cd : ContDiff ℝ ∞ ψ := (contDiff_const.mul hρ_cd).exp
  obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
  set C₀ : ℝ := max 1 M
  refine ⟨κ, C₀, ψ, hκ_nn, le_max_left 1 M, hψ_cd, hκ_bd, fun x hx ↦ ?_, fun x hxfr ↦ ?_⟩
  · have hρ_nn : 0 ≤ ρ x := by
      by_cases hxΩ : x ∈ Ω
      · exact (hρ_pos x hxΩ).le
      · exact (hρ_zero x ⟨hx, by rwa [hΩ.isOpen.interior_eq]⟩).ge
    refine ⟨Real.one_le_exp (mul_nonneg (by linarith) hρ_nn), ?_⟩
    have hle : |ψ x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
    exact (le_abs_self (ψ x)).trans (hle.trans (le_max_right 1 M))
  · have hderiv : HasFDerivAt ψ (((2 * κ + 1) * ψ x) •
        InnerProductSpace.toDual ℝ _ (gradient ρ x)) x := by
      have h1 := (hasGradientAt_iff_hasFDerivAt.mp
        (hρ_cd.differentiable (by simp) x).hasGradientAt).const_mul (2 * κ + 1)
      have h2 := (Real.hasDerivAt_exp ((2 * κ + 1) * ρ x)).comp_hasFDerivAt x h1
      refine h2.congr_fderiv ?_
      ext v
      simp [ψ, smul_eq_mul]
      ring
    have hgrad_ψ : gradient ψ x = ((2 * κ + 1) * ψ x) • gradient ρ x := by
      refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
      refine hderiv.congr_fderiv ?_
      ext v
      simp
    rw [hgrad_ψ, real_inner_smul_left, real_inner_self_eq_norm_sq, hρ_norm x hxfr, one_pow, mul_one]

end GlobalDefiningFunction

end TauCeti.PDE


