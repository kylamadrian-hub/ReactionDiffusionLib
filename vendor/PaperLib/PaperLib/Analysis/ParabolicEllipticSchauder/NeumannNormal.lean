module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.GraphFlattening
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.ProdHalfSpace

/-!
# Geometric Outward Normal Identification on Smooth Neumann Domains

This module establishes the local epigraph Gauss--Green divergence theorem and uses it to
identify the outward unit normal of a `IsSmoothNeumannDomain θ D` with the explicit geometric
outward normal of every `BoundaryGraphChart` matching `D.interiorSet` in a cylinder.

## Main declarations

* `TauCeti.PDE.splitLinearIsometryEquiv`: linear isometry equivalence between
  `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))` and `EuclideanSpace ℝ (Fin n)`.
* `TauCeti.PDE.chartRawNormal`, `TauCeti.PDE.chartOutwardNormal`: explicit unnormalized and
  unit geometric outward normal vector fields of a `BoundaryGraphChart`.
* `TauCeti.PDE.fderivDivergence_rigid_pullback`: invariance of `fderivDivergence` under rigid
  Euclidean motions.
* `TauCeti.PDE.integral_fderivDivergence_epigraph`: divergence theorem on a $C^2$ epigraph for
  compactly supported $C^1$ vector fields.
* `TauCeti.PDE.IsSmoothNeumannDomain.outwardNormal_eq_chartOutwardNormal`: pointwise equality
  of `D.outwardNormal` and `chartOutwardNormal C` on every chart boundary.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### Orthogonal Coordinate Split and Geometric Chart Normal -/

section ChartNormal

variable {n : ℕ}

/-- Linear isometry equivalence between `WithLp 2 (ℝ × ℝ^{n-1})` and `ℝⁿ` sending
`(y_n, y') ↦ euclideanSplitJoin y' y_n`, for `0 < n`. -/
def splitLinearIsometryEquiv (hn : 0 < n) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun p := @euclideanSplitJoin n p.snd p.fst
  map_add' p q := by
    ext i
    simp only [euclideanSplitJoin_apply, PiLp.add_apply]
    split_ifs <;> rfl
  map_smul' c p := by
    ext i
    simp only [euclideanSplitJoin_apply, PiLp.smul_apply, RingHom.id_apply]
    split_ifs <;> rfl
  invFun x := WithLp.toLp 2 (verticalCoord x, tangentialCoord x)
  left_inv p := by
    apply (WithLp.ext_iff 2).mpr
    ext1
    · exact verticalCoord_euclideanSplitJoin hn p.snd p.fst
    · exact tangentialCoord_euclideanSplitJoin p.snd p.fst
  right_inv x := euclideanSplitJoin_tangentialCoord_verticalCoord x
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖@euclideanSplitJoin n p.snd p.fst‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_sq_euclideanSplitJoin hn, WithLp.prod_norm_sq_eq_of_L2]
    simp [add_comm]

/-- Evaluation of `splitLinearIsometryEquiv`. -/
@[simp] theorem splitLinearIsometryEquiv_apply (hn : 0 < n)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :
    splitLinearIsometryEquiv hn p = @euclideanSplitJoin n p.snd p.fst := by
  rfl

/-- Evaluation of `(splitLinearIsometryEquiv hn).symm`. -/
@[simp] theorem splitLinearIsometryEquiv_symm_apply (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (splitLinearIsometryEquiv hn).symm x =
      WithLp.toLp 2 (verticalCoord x, tangentialCoord x) := by
  rfl

/-- Continuity of `tangentialCoord` on $\mathbb{R}^n$. -/
theorem continuous_tangentialCoord (n : ℕ) : Continuous (@tangentialCoord n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact continuous_of_discreteTopology
  · have h : (@tangentialCoord n) = fun y ↦ ((splitLinearIsometryEquiv hn).symm y).snd :=
      funext fun _ ↦ by simp
    rw [h]
    exact (WithLp.sndL 2 ℝ ℝ _).continuous.comp (splitLinearIsometryEquiv hn).symm.continuous

/-- Unnormalized geometric outward normal $Q^{-1}(\nabla\psi(y'), -1)$ of a boundary graph chart
`C` at tangential coordinate `y'`. -/
def chartRawNormal (C : BoundaryGraphChart n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) : EuclideanSpace ℝ (Fin n) :=
  C.rotation.symm (@euclideanSplitJoin n (gradient C.profile y') (-1))

/-- Unit geometric outward normal $Q^{-1}(\nabla\psi(y'), -1) / \sqrt{1 + \|\nabla\psi(y')\|^2}$
of a boundary graph chart `C` at tangential coordinate `y'`. -/
def chartOutwardNormal (C : BoundaryGraphChart n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) : EuclideanSpace ℝ (Fin n) :=
  (Real.sqrt (1 + ‖gradient C.profile y'‖ ^ 2))⁻¹ • chartRawNormal C y'

/-- Unfolding lemma for `chartRawNormal`. -/
theorem chartRawNormal_apply (C : BoundaryGraphChart n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    chartRawNormal C y' =
      C.rotation.symm (@euclideanSplitJoin n (gradient C.profile y') (-1)) := by
  rfl

/-- Unfolding lemma for `chartOutwardNormal`. -/
theorem chartOutwardNormal_apply (C : BoundaryGraphChart n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    chartOutwardNormal C y' =
      (Real.sqrt (1 + ‖gradient C.profile y'‖ ^ 2))⁻¹ • chartRawNormal C y' := by
  rfl

/-- Euclidean norm of `chartRawNormal C y'` equals $\sqrt{1 + \|\nabla\psi(y')\|^2}$ when `0 < n`.
-/
theorem norm_chartRawNormal (hn : 0 < n) (C : BoundaryGraphChart n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖chartRawNormal C y'‖ = Real.sqrt (1 + ‖gradient C.profile y'‖ ^ 2) := by
  rw [chartRawNormal, C.rotation.symm.norm_map]
  have hsq : ‖@euclideanSplitJoin n (gradient C.profile y') (-1)‖ ^ 2 =
      1 + ‖gradient C.profile y'‖ ^ 2 := by
    rw [norm_sq_euclideanSplitJoin hn]; ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- `chartOutwardNormal C y'` has unit Euclidean norm whenever `0 < n`. -/
theorem norm_chartOutwardNormal (hn : 0 < n) (C : BoundaryGraphChart n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖chartOutwardNormal C y'‖ = 1 := by
  rw [chartOutwardNormal, norm_smul, norm_chartRawNormal hn, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hpos : 0 < Real.sqrt (1 + ‖gradient C.profile y'‖ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  exact inv_mul_cancel₀ hpos.ne'

/-- Continuity of `chartOutwardNormal C` when `C.profile` is $C^1$. -/
theorem continuous_chartOutwardNormal {C : BoundaryGraphChart n} (hn : 0 < n)
    (hψ : ContDiff ℝ 1 C.profile) : Continuous (chartOutwardNormal C) := by
  have hg : Continuous (gradient C.profile) := (contDiff_gradient (k := 0) hψ).continuous
  have hraw : Continuous (chartRawNormal C) := by
    have hfun : chartRawNormal C = fun y' ↦
        C.rotation.symm (splitLinearIsometryEquiv hn (WithLp.toLp 2 (-1, gradient C.profile y'))) :=
      funext fun y' ↦ by simp [chartRawNormal]
    rw [hfun]
    exact C.rotation.symm.continuous.comp ((splitLinearIsometryEquiv hn).continuous.comp
      ((WithLp.homeomorphProd 2 ℝ _).symm.continuous.comp (continuous_const.prodMk hg)))
  have hden : Continuous (fun y' ↦ Real.sqrt (1 + ‖gradient C.profile y'‖ ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (hg.norm.pow 2))
  have hne : ∀ y', Real.sqrt (1 + ‖gradient C.profile y'‖ ^ 2) ≠ 0 := fun y' ↦
    (Real.sqrt_pos.mpr (by positivity)).ne'
  exact (hden.inv₀ hne).smul hraw

end ChartNormal

/-! ### Orthogonal Invariance of Divergence and Local Epigraph Divergence Theorem -/

section EpigraphDivergence

variable {n : ℕ}

private lemma fderivDivergence_eq_sum_inner
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) :
    fderivDivergence F x =
      ∑ j : Fin n, ⟪fderiv ℝ F x (EuclideanSpace.single j 1), EuclideanSpace.single j 1⟫_ℝ := by
  rw [fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hcomp : fderiv ℝ (fun y ↦ F y j) x = pj.comp (fderiv ℝ F x) :=
    (pj.hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply, EuclideanSpace.inner_single_right]
  simp [pj]

/-- Coordinate divergence is invariant under rigid Euclidean motions $w \mapsto z + Q^{-1} w$. -/
theorem fderivDivergence_rigid_pullback
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n))
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F (z + Q.symm y)) :
    fderivDivergence (fun w ↦ Q (F (z + Q.symm w))) y = fderivDivergence F (z + Q.symm y) := by
  have haff : HasFDerivAt (fun w ↦ z + Q.symm w) Q.symm.toContinuousLinearMap y := by
    simpa using (hasFDerivAt_const z y).fun_add Q.symm.toContinuousLinearMap.hasFDerivAt
  have hG : HasFDerivAt (fun w ↦ Q (F (z + Q.symm w)))
      (Q.toContinuousLinearMap.comp ((fderiv ℝ F (z + Q.symm y)).comp
        Q.symm.toContinuousLinearMap)) y :=
    Q.toContinuousLinearMap.hasFDerivAt.comp y (hF.hasFDerivAt.comp y haff)
  rw [fderivDivergence_eq_sum_inner hG.differentiableAt, fderivDivergence_eq_sum_inner hF,
    hG.fderiv]
  set L := fderiv ℝ F (z + Q.symm y)
  have hstep : ∀ j : Fin n,
      ⟪Q (L (Q.symm (EuclideanSpace.single j 1))), EuclideanSpace.single j 1⟫_ℝ =
        ⟪L (Q.symm (EuclideanSpace.single j 1)), Q.symm (EuclideanSpace.single j 1)⟫_ℝ := by
    intro j
    simpa [LinearIsometryEquiv.apply_symm_apply] using
      (Q.inner_map_map (L (Q.symm (EuclideanSpace.single j 1)))
        (Q.symm (EuclideanSpace.single j 1)))
  have hcomp_app : ∀ j : Fin n,
      (Q.toContinuousLinearMap.comp (L.comp Q.symm.toContinuousLinearMap))
        (EuclideanSpace.single j 1) = Q (L (Q.symm (EuclideanSpace.single j 1))) := fun _ ↦ rfl
  simp_rw [hcomp_app, hstep]
  have hexp : ∀ v : EuclideanSpace ℝ (Fin n),
      v = ∑ k : Fin n, (v k) • EuclideanSpace.single k (1 : ℝ) := fun v ↦ by
    ext m
    simp [EuclideanSpace.single, Pi.single_apply]
  have hterm : ∀ j : Fin n,
      ⟪L (Q.symm (EuclideanSpace.single j 1)), Q.symm (EuclideanSpace.single j 1)⟫_ℝ =
        ∑ k : Fin n, ∑ l : Fin n,
          (Q.symm (EuclideanSpace.single j 1) k) * (Q.symm (EuclideanSpace.single j 1) l) *
            ⟪L (EuclideanSpace.single k 1), EuclideanSpace.single l 1⟫_ℝ := by
    intro j
    conv_lhs => rw [hexp (Q.symm (EuclideanSpace.single j 1))]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  have hq_gen : ∀ (a b : Fin n), Q.symm (EuclideanSpace.single b 1) a =
      Q (EuclideanSpace.single a 1) b := fun a b ↦ by
    have h1 : Q.symm (EuclideanSpace.single b 1) a =
        ⟪Q.symm (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right]; simp
    have h2 : Q (EuclideanSpace.single a 1) b =
        ⟪Q (EuclideanSpace.single a 1), EuclideanSpace.single b 1⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [h1, h2]
    have := Q.inner_map_map (Q.symm (EuclideanSpace.single b 1)) (EuclideanSpace.single a 1)
    simpa [real_inner_comm] using this.symm
  have horth : ∀ l : Fin n,
      ∑ j : Fin n, Q.symm (EuclideanSpace.single j 1) k *
        Q.symm (EuclideanSpace.single j 1) l = if k = l then 1 else 0 := by
    intro l
    simp_rw [hq_gen k, hq_gen l]
    have hin : ⟪Q (EuclideanSpace.single k 1), Q (EuclideanSpace.single l 1)⟫_ℝ =
        ∑ j : Fin n, Q (EuclideanSpace.single k 1) j * Q (EuclideanSpace.single l 1) j := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [mul_comm]
    rw [← hin, Q.inner_map_map, EuclideanSpace.inner_single_right]
    simp [EuclideanSpace.single, eq_comm]
  calc ∑ l : Fin n, ∑ j : Fin n,
          Q.symm (EuclideanSpace.single j 1) k * Q.symm (EuclideanSpace.single j 1) l *
            ⟪L (EuclideanSpace.single k 1), EuclideanSpace.single l 1⟫_ℝ
      = ∑ l : Fin n, (∑ j : Fin n, Q.symm (EuclideanSpace.single j 1) k *
          Q.symm (EuclideanSpace.single j 1) l) *
            ⟪L (EuclideanSpace.single k 1), EuclideanSpace.single l 1⟫_ℝ := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_mul]
    _ = ∑ l : Fin n, (if k = l then (1 : ℝ) else 0) *
          ⟪L (EuclideanSpace.single k 1), EuclideanSpace.single l 1⟫_ℝ := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [horth l]
    _ = ⟪L (EuclideanSpace.single k 1), EuclideanSpace.single k 1⟫_ℝ := by simp

private lemma fderiv_split_comp_flattening_symm (hn : 0 < n)
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (z : ℝ × EuclideanSpace ℝ (Fin (n - 1))) :
    let Φ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ (splitLinearIsometryEquiv hn) ((TauCeti.graphFlattening ψ hψ.continuous).symm p)
    (∀ i : Fin (n - 1),
      fderiv ℝ (f ∘ Φ) (WithLp.toLp 2 z) (WithLp.toLp 2 (0, EuclideanSpace.single i 1)) =
        fderiv ℝ f (Φ (WithLp.toLp 2 z))
          (EuclideanSpace.single ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ 1) +
        gradient ψ z.2 i *
          fderiv ℝ f (Φ (WithLp.toLp 2 z))
            (EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1)) ∧
    fderiv ℝ (f ∘ Φ) (WithLp.toLp 2 z) (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (n - 1))))) =
      fderiv ℝ f (Φ (WithLp.toLp 2 z))
        (EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1) := by
  intro Φ
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hflat : HasFDerivAt (TauCeti.graphFlattening ψ hψ.continuous).symm
      (TauCeti.graphFlatteningL (-fderiv ℝ ψ z.2)).toContinuousLinearMap (WithLp.toLp 2 z) := by
    rw [TauCeti.graphFlattening_symm]
    simpa [fderiv_neg] using TauCeti.hasFDerivAt_graphFlattening hψ.continuous.neg
      (hψd z.2).neg.hasFDerivAt
  have hΦ : HasFDerivAt Φ
      ((splitLinearIsometryEquiv hn).toContinuousLinearMap.comp
        (TauCeti.graphFlatteningL (-fderiv ℝ ψ z.2)).toContinuousLinearMap) (WithLp.toLp 2 z) :=
    (splitLinearIsometryEquiv hn).toContinuousLinearMap.hasFDerivAt.comp _ hflat
  have hcomp : HasFDerivAt (f ∘ Φ)
      ((fderiv ℝ f (Φ (WithLp.toLp 2 z))).comp
        ((splitLinearIsometryEquiv hn).toContinuousLinearMap.comp
          (TauCeti.graphFlatteningL (-fderiv ℝ ψ z.2)).toContinuousLinearMap))
      (WithLp.toLp 2 z) :=
    (hfd (Φ (WithLp.toLp 2 z))).hasFDerivAt.comp _ hΦ
  have he_tan : ∀ i : Fin (n - 1),
      @euclideanSplitJoin n (EuclideanSpace.single i 1) 0 =
        EuclideanSpace.single ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ 1 := by
    intro i; ext k
    by_cases hk : k.1 < n - 1
    · simp only [euclideanSplitJoin_apply, hk, ↓reduceDIte, EuclideanSpace.single,
        PiLp.single_apply, Fin.ext_iff]
    · have hne : k ≠ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ := by
        intro h; simp only [Fin.ext_iff] at h; have hi := i.isLt; omega
      simp [euclideanSplitJoin_apply, hk, EuclideanSpace.single, hne]
  have he_last : @euclideanSplitJoin n 0 1 =
      EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1 := by
    ext k
    by_cases hk : k.1 < n - 1
    · have hne : k ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
        intro h; simp only [Fin.ext_iff] at h; omega
      simp [euclideanSplitJoin_apply, hk, EuclideanSpace.single, hne]
    · have heq : k = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
        ext; change k.1 = n - 1; have := k.isLt; omega
      simp [euclideanSplitJoin_apply, EuclideanSpace.single, heq]
  constructor
  · intro i
    rw [hcomp.fderiv]
    have hval : ((splitLinearIsometryEquiv hn).toContinuousLinearMap.comp
        (TauCeti.graphFlatteningL (-fderiv ℝ ψ z.2)).toContinuousLinearMap)
        (WithLp.toLp 2 (0, EuclideanSpace.single i 1)) =
        @euclideanSplitJoin n (EuclideanSpace.single i 1)
          (fderiv ℝ ψ z.2 (EuclideanSpace.single i 1)) := by
      change splitLinearIsometryEquiv hn
        (TauCeti.graphFlatteningL (-fderiv ℝ ψ z.2)
          (WithLp.toLp 2 (0, EuclideanSpace.single i 1))) = _
      rw [TauCeti.graphFlatteningL_apply, splitLinearIsometryEquiv_apply]
      simp [neg_apply]
    rw [ContinuousLinearMap.comp_apply, hval]
    have hsplit : @euclideanSplitJoin n (EuclideanSpace.single i 1)
        (fderiv ℝ ψ z.2 (EuclideanSpace.single i 1)) =
        @euclideanSplitJoin n (EuclideanSpace.single i 1) 0 +
          (fderiv ℝ ψ z.2 (EuclideanSpace.single i 1)) • @euclideanSplitJoin n 0 1 := by
      ext k; simp only [euclideanSplitJoin_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul]; split_ifs <;> ring
    rw [hsplit, map_add, map_smul, smul_eq_mul, he_tan i, he_last, gradient_apply_eq_fderiv]
  · rw [hcomp.fderiv]
    have hval : ((splitLinearIsometryEquiv hn).toContinuousLinearMap.comp
        (TauCeti.graphFlatteningL (-fderiv ℝ ψ z.2)).toContinuousLinearMap)
        (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (n - 1))))) =
        @euclideanSplitJoin n 0 1 := by
      change splitLinearIsometryEquiv hn
        (TauCeti.graphFlatteningL (-fderiv ℝ ψ z.2)
          (WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (n - 1)))))) = _
      rw [TauCeti.graphFlatteningL_apply, splitLinearIsometryEquiv_apply]
      simp
    rw [ContinuousLinearMap.comp_apply, hval, he_last]

/-- Divergence theorem on a smooth $C^2$ epigraph $\{y \in \mathbb{R}^n : \psi(y') < y_n\}$ for
compactly supported $C^1$ vector fields $F : \mathbb{R}^n \to \mathbb{R}^n$. -/
theorem integral_fderivDivergence_epigraph (hn : 0 < n)
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    ∫ y in {y : EuclideanSpace ℝ (Fin n) | ψ (tangentialCoord y) < verticalCoord y},
        fderivDivergence F y =
      ∫ y' : EuclideanSpace ℝ (Fin (n - 1)),
        ⟪F (@euclideanSplitJoin n y' (ψ y')),
          @euclideanSplitJoin n (gradient ψ y') (-1)⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin (n - 1))
  let Φe : WithLp 2 (ℝ × E) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (TauCeti.graphFlattening ψ hψ.continuous).symm.trans (splitLinearIsometryEquiv hn).toHomeomorph
  have hΦ_apply : ∀ p : WithLp 2 (ℝ × E),
      Φe p = @euclideanSplitJoin n p.snd (p.fst + ψ p.snd) := fun p ↦ by
    change splitLinearIsometryEquiv hn ((TauCeti.graphFlattening ψ hψ.continuous).symm p) = _
    rw [TauCeti.graphFlattening_symm_apply, splitLinearIsometryEquiv_apply]
    rfl
  have hmp_flat : MeasurePreserving (TauCeti.graphFlattening ψ hψ.continuous).symm
      volume volume := by
    rw [TauCeti.graphFlattening_symm]
    exact TauCeti.measurePreserving_graphFlattening (-ψ) hψ.continuous.neg
  have hmp_Φ : MeasurePreserving Φe volume volume :=
    ((splitLinearIsometryEquiv hn).measurePreserving).comp hmp_flat
  have hΦ_pre : Φe ⁻¹' {y | ψ (tangentialCoord y) < verticalCoord y} =
      {p : WithLp 2 (ℝ × E) | 0 < p.fst} := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, hΦ_apply, tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin hn, lt_add_iff_pos_left]
  have hch1 : ∫ y in {y | ψ (tangentialCoord y) < verticalCoord y}, fderivDivergence F y =
      ∫ p in {p : WithLp 2 (ℝ × E) | 0 < p.fst}, fderivDivergence F (Φe p) := by
    rw [← hΦ_pre]
    exact (hmp_Φ.setIntegral_preimage_emb Φe.measurableEmbedding
      (fderivDivergence F) {y | ψ (tangentialCoord y) < verticalCoord y}).symm
  have hmp_toLp : MeasurePreserving (WithLp.toLp 2 : ℝ × E → WithLp 2 (ℝ × E)) volume volume :=
    WithLp.volume_preserving_toLp ℝ E
  have hch2 : ∫ p in {p : WithLp 2 (ℝ × E) | 0 < p.fst}, fderivDivergence F (Φe p) =
      ∫ z, fderivDivergence F (Φe (WithLp.toLp 2 z))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    have hpre : (WithLp.toLp 2 : ℝ × E → WithLp 2 (ℝ × E)) ⁻¹' {p | 0 < p.fst} =
        Ioi (0 : ℝ) ×ˢ (univ : Set E) := by ext z; simp
    have hmeas_emb : MeasurableEmbedding (WithLp.toLp 2 : ℝ × E → WithLp 2 (ℝ × E)) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.measurableEmbedding
    rw [← hmp_toLp.setIntegral_preimage_emb hmeas_emb (fun p ↦ fderivDivergence F (Φe p))
      {p | 0 < p.fst}, hpre, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  rw [hch1, hch2]
  have hΦ_cd : ContDiff ℝ 1 Φe :=
    (splitLinearIsometryEquiv hn).toContinuousLinearMap.contDiff.comp
      (TauCeti.contDiff_graphFlattening_symm (hψ.of_le (by norm_num)))
  let g_tan : Fin (n - 1) → WithLp 2 (ℝ × E) → ℝ := fun i p ↦
    F (Φe p) ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
  let h_tan : Fin (n - 1) → WithLp 2 (ℝ × E) → ℝ := fun i p ↦
    gradient ψ p.snd i * g_tan i p
  let g_last : WithLp 2 (ℝ × E) → ℝ := fun p ↦
    F (Φe p) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hg_tan_cd : ∀ i, ContDiff ℝ 1 (g_tan i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ)
      (⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n)).contDiff.comp
      (hF.comp hΦ_cd)
  have hg_tan_cs : ∀ i, HasCompactSupport (g_tan i) := fun i ↦
    (hc.comp_homeomorph Φe).comp_left (g := fun v : EuclideanSpace ℝ (Fin n) ↦
      v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) rfl
  have hh_tan_cd : ∀ i, ContDiff ℝ 1 (h_tan i) := fun i ↦ by
    have hgrad : ContDiff ℝ 1 (fun p : WithLp 2 (ℝ × E) ↦ gradient ψ p.snd i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
        ((contDiff_gradient (k := 1) hψ).comp (WithLp.sndL 2 ℝ ℝ E).contDiff)
    exact hgrad.mul (hg_tan_cd i)
  have hh_tan_cs : ∀ i, HasCompactSupport (h_tan i) := fun i ↦ (hg_tan_cs i).mul_left
  have hg_last_cd : ContDiff ℝ 1 g_last :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n)).contDiff.comp
      (hF.comp hΦ_cd)
  have hg_last_cs : HasCompactSupport g_last :=
    (hc.comp_homeomorph Φe).comp_left (g := fun v : EuclideanSpace ℝ (Fin n) ↦
      v ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) rfl
  have hdiv_eq : ∀ z : ℝ × E,
      fderivDivergence F (Φe (WithLp.toLp 2 z)) =
        (∑ i : Fin (n - 1),
          (fderiv ℝ (g_tan i) (WithLp.toLp 2 z) (WithLp.toLp 2 (0, EuclideanSpace.single i 1)) -
            fderiv ℝ (h_tan i) (WithLp.toLp 2 z) (WithLp.toLp 2 (1, (0 : E))))) +
        fderiv ℝ g_last (WithLp.toLp 2 z) (WithLp.toLp 2 (1, (0 : E))) := by
    intro z
    have h_last_idx : fderivDivergence F (Φe (WithLp.toLp 2 z)) =
        (∑ i : Fin (n - 1),
          fderiv ℝ (fun y ↦ F y ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩)
            (Φe (WithLp.toLp 2 z))
            (EuclideanSpace.single ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ 1)) +
        fderiv ℝ (fun y ↦ F y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
          (Φe (WithLp.toLp 2 z))
          (EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1) := by
      cases n with
      | zero => omega
      | succ m =>
        rw [fderivDivergence_apply, Fin.sum_univ_castSucc]; rfl
    rw [h_last_idx]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord_cd : ContDiff ℝ 1
          (fun y ↦ F y ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) :=
        (EuclideanSpace.proj (𝕜 := ℝ)
          (⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n)).contDiff.comp hF
      have hdg := fderiv_split_comp_flattening_symm hn hψ hcoord_cd z
      have hgrad_cd : ContDiff ℝ 1 (fun p : WithLp 2 (ℝ × E) ↦ gradient ψ p.snd i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
          ((contDiff_gradient (k := 1) hψ).comp (WithLp.sndL 2 ℝ ℝ E).contDiff)
      have hgrad_zero : fderiv ℝ (fun p : WithLp 2 (ℝ × E) ↦ gradient ψ p.snd i)
          (WithLp.toLp 2 z) (WithLp.toLp 2 (1, (0 : E))) = 0 := by
        have hcomp_grad : HasFDerivAt (fun p : WithLp 2 (ℝ × E) ↦ gradient ψ p.snd i)
            ((fderiv ℝ (fun y' : E ↦ gradient ψ y' i) z.2).comp (WithLp.sndL 2 ℝ ℝ E))
            (WithLp.toLp 2 z) := by
          simpa [Function.comp_def] using
            (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
              (contDiff_gradient (k := 1) hψ)).differentiable one_ne_zero z.2).hasFDerivAt.comp
              (WithLp.toLp 2 z) (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt
        rw [hcomp_grad.fderiv]; simp
      have hdh : fderiv ℝ (h_tan i) (WithLp.toLp 2 z) (WithLp.toLp 2 (1, (0 : E))) =
          gradient ψ z.2 i *
            fderiv ℝ (g_tan i) (WithLp.toLp 2 z) (WithLp.toLp 2 (1, (0 : E))) := by
        have hm := ((hgrad_cd.differentiable one_ne_zero (WithLp.toLp 2 z)).hasFDerivAt.fun_mul
          ((hg_tan_cd i).differentiable one_ne_zero (WithLp.toLp 2 z)).hasFDerivAt).fderiv
        change fderiv ℝ (fun p ↦ gradient ψ p.snd i * g_tan i p) (WithLp.toLp 2 z)
          (WithLp.toLp 2 (1, (0 : E))) = _
        rw [hm]
        simp only [add_apply, smul_apply, smul_eq_mul, hgrad_zero, mul_zero, add_zero]
        rfl
      have htan_eq := hdg.1 i
      have hnorm_eq := hdg.2
      change fderiv ℝ (fun p ↦ F (Φe p) ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩)
          (WithLp.toLp 2 z) (WithLp.toLp 2 (0, EuclideanSpace.single i 1)) =
        fderiv ℝ (fun y ↦ F y ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩)
          (Φe (WithLp.toLp 2 z))
          (EuclideanSpace.single ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ 1) +
        gradient ψ z.2 i *
          fderiv ℝ (fun y ↦ F y ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩)
            (Φe (WithLp.toLp 2 z))
            (EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1) at htan_eq
      change fderiv ℝ (fun p ↦ F (Φe p) ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩)
          (WithLp.toLp 2 z) (WithLp.toLp 2 (1, (0 : E))) =
        fderiv ℝ (fun y ↦ F y ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩)
          (Φe (WithLp.toLp 2 z))
          (EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1) at hnorm_eq
      dsimp only [g_tan] at hdh ⊢
      rw [hdh, htan_eq, hnorm_eq]; ring
    · have hcoord_cd : ContDiff ℝ 1 (fun y ↦ F y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :=
        (EuclideanSpace.proj (𝕜 := ℝ)
          (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n)).contDiff.comp hF
      exact (fderiv_split_comp_flattening_symm hn hψ hcoord_cd z).2.symm
  simp_rw [hdiv_eq]
  set μp : Measure (ℝ × E) := (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)
  have hint_tan : ∀ i : Fin (n - 1),
      Integrable (fun z : ℝ × E ↦
        fderiv ℝ (g_tan i) (WithLp.toLp 2 z) (WithLp.toLp 2 (0, EuclideanSpace.single i 1))) μp :=
    fun i ↦ TauCeti.integrable_fderiv_apply_prod (hg_tan_cd i) (hg_tan_cs i) 0 _
  have hint_h : ∀ i : Fin (n - 1),
      Integrable (fun z : ℝ × E ↦
        fderiv ℝ (h_tan i) (WithLp.toLp 2 z) (WithLp.toLp 2 (1, (0 : E)))) μp :=
    fun i ↦ TauCeti.integrable_fderiv_apply_prod (hh_tan_cd i) (hh_tan_cs i) 0 _
  have hint_last : Integrable (fun z : ℝ × E ↦
      fderiv ℝ g_last (WithLp.toLp 2 z) (WithLp.toLp 2 (1, (0 : E)))) μp :=
    TauCeti.integrable_fderiv_apply_prod hg_last_cd hg_last_cs 0 _
  have hint_sub : ∀ i : Fin (n - 1), Integrable (fun z : ℝ × E ↦
      fderiv ℝ (g_tan i) (WithLp.toLp 2 z) (WithLp.toLp 2 (0, EuclideanSpace.single i 1)) -
        fderiv ℝ (h_tan i) (WithLp.toLp 2 z) (WithLp.toLp 2 (1, (0 : E)))) μp :=
    fun i ↦ (hint_tan i).sub (hint_h i)
  rw [integral_add (integrable_finsetSum _ fun i _ ↦ hint_sub i) hint_last,
    integral_finsetSum _ fun i _ ↦ hint_sub i]
  have hterm_int : ∀ i : Fin (n - 1),
      ∫ z, (fderiv ℝ (g_tan i) (WithLp.toLp 2 z) (WithLp.toLp 2 (0, EuclideanSpace.single i 1)) -
        fderiv ℝ (h_tan i) (WithLp.toLp 2 z) (WithLp.toLp 2 (1, (0 : E)))) ∂μp =
      ∫ y' : E, h_tan i (WithLp.toLp 2 (0, y')) := by
    intro i
    rw [integral_sub (hint_tan i) (hint_h i),
      TauCeti.integral_prod_fderiv_tangent (hg_tan_cd i) (hg_tan_cs i) 0 _,
      TauCeti.integral_prod_fderiv_normal (hh_tan_cd i) (hh_tan_cs i) 0, zero_sub, neg_neg]
  simp_rw [hterm_int]
  rw [TauCeti.integral_prod_fderiv_normal hg_last_cd hg_last_cs 0]
  have hint_slice_h : ∀ i : Fin (n - 1),
      Integrable (fun y' : E ↦ h_tan i (WithLp.toLp 2 (0, y'))) := by
    intro i
    have he : IsClosedEmbedding (fun y' : E ↦ WithLp.toLp 2 ((0 : ℝ), y')) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
        (.of_isEmbedding_isClosedMap (isEmbedding_prodMkRight 0) (isClosedMap_prodMk_left 0))
    exact ((hh_tan_cd i).continuous.comp he.continuous).integrable_of_hasCompactSupport
      ((hh_tan_cs i).comp_isClosedEmbedding he)
  have hint_slice_last : Integrable (fun y' : E ↦ g_last (WithLp.toLp 2 (0, y'))) := by
    have he : IsClosedEmbedding (fun y' : E ↦ WithLp.toLp 2 ((0 : ℝ), y')) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
        (.of_isEmbedding_isClosedMap (isEmbedding_prodMkRight 0) (isClosedMap_prodMk_left 0))
    exact (hg_last_cd.continuous.comp he.continuous).integrable_of_hasCompactSupport
      (hg_last_cs.comp_isClosedEmbedding he)
  rw [← integral_finsetSum _ fun i _ ↦ hint_slice_h i, ← sub_eq_add_neg,
    ← integral_sub (integrable_finsetSum _ fun i _ ↦ hint_slice_h i) hint_slice_last]
  refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
  cases n with
  | zero => omega
  | succ m =>
    dsimp only
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    dsimp only [h_tan, g_tan, g_last, WithLp.fst, WithLp.snd]
    simp only [hΦ_apply, WithLp.fst, WithLp.snd, zero_add, euclideanSplitJoin_apply,
      Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false,
      Nat.add_sub_cancel, RCLike.inner_apply, conj_trivial]
    rw [show (-1 : ℝ) * F (@euclideanSplitJoin (m + 1) y' (ψ y')) (Fin.last m) =
        -F (@euclideanSplitJoin (m + 1) y' (ψ y')) (Fin.last m) by ring, sub_eq_add_neg]
    rfl

/-- Outward normal identification on a smooth $C^{2,\theta}$ Neumann domain: on every
`BoundaryGraphChart` matching `D.interiorSet` in `boundaryCylinder n r₀ M`, the bundle normal
`D.outwardNormal` equals the geometric outward normal `chartOutwardNormal C y'` at every boundary
point `C.fromCoord (y', C.profile y')` with `‖y'‖ < r₀`. -/
theorem IsSmoothNeumannDomain.outwardNormal_eq_chartOutwardNormal {θ r₀ M : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D)
    {C : BoundaryGraphChart n} (hr₀ : 0 < r₀) (hM : 0 < M)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 2 C.profile)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin (n - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M D.interiorSet)
    {y'₀ : EuclideanSpace ℝ (Fin (n - 1))} (hy'₀ : ‖y'₀‖ < r₀) :
    D.outwardNormal (C.fromCoord (@euclideanSplitJoin n y'₀ (C.profile y'₀))) =
      chartOutwardNormal C y'₀ := by
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) hD.two_le_dim
  set x₀ : EuclideanSpace ℝ (Fin n) := C.fromCoord (@euclideanSplitJoin n y'₀ (C.profile y'₀))
  have hx₀_fr : x₀ ∈ frontier D.interiorSet :=
    C.graphPoint_mem_frontier hn hr₀ hM.le h0 hlip hmatch hy'₀
  have hx₀_bd : x₀ ∈ D.boundarySet := hD.boundarySet_eq.symm ▸ hx₀_fr
  set ν_D := D.outwardNormal x₀
  set ν_g := chartOutwardNormal C y'₀
  by_contra hne
  have hνD_norm : ‖ν_D‖ = 1 := hD.norm_outwardNormal_eq_one x₀ hx₀_bd
  have hνg_norm : ‖ν_g‖ = 1 := norm_chartOutwardNormal hn C y'₀
  have hinner_lt : ⟪ν_D, ν_g⟫_ℝ < 1 := by
    have hsq : 0 < ‖ν_g - ν_D‖ ^ 2 := by
      rw [sq_pos_iff]
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hexp : ‖ν_g - ν_D‖ ^ 2 = ‖ν_g‖ ^ 2 - 2 * ⟪ν_g, ν_D⟫_ℝ + ‖ν_D‖ ^ 2 :=
      norm_sub_sq_real ν_g ν_D
    rw [hνD_norm, hνg_norm, one_pow, real_inner_comm] at hexp
    linarith
  set w : EuclideanSpace ℝ (Fin n) := ν_g - ν_D
  have hw_g : 0 < ⟪w, ν_g⟫_ℝ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hνg_norm, one_pow]; linarith
  have hw_D : ⟪w, ν_D⟫_ℝ < 0 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hνD_norm, one_pow, real_inner_comm]; linarith
  have htoCoord_cont : Continuous C.toCoord := by
    rw [C.toCoord_def]
    exact C.rotation.continuous.comp (continuous_id.sub continuous_const)
  have hfromCoord_cd : ContDiff ℝ 1 C.fromCoord := by
    rw [C.fromCoord_def]
    exact contDiff_const.add C.rotation.symm.toContinuousLinearMap.contDiff
  let hfrom_homeo : Homeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    { toFun := C.fromCoord
      invFun := C.toCoord
      left_inv := C.toCoord_fromCoord
      right_inv := C.fromCoord_toCoord
      continuous_toFun := hfromCoord_cd.continuous
      continuous_invFun := htoCoord_cont }
  have hcyl_open : IsOpen (C.fromCoord '' boundaryCylinder n r₀ M) := by
    have hc_open : IsOpen (boundaryCylinder n r₀ M) := by
      rw [boundaryCylinder_def]
      exact (isOpen_lt (continuous_tangentialCoord n).norm continuous_const).inter
        (isOpen_lt (continuous_abs.comp (continuous_verticalCoord n)) continuous_const)
    have hpre : C.fromCoord '' boundaryCylinder n r₀ M = C.toCoord ⁻¹' boundaryCylinder n r₀ M := by
      ext x
      refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨C.toCoord x, hx, C.fromCoord_toCoord x⟩⟩
      simp only [mem_preimage, ← hxy, C.toCoord_fromCoord, hy]
    rw [hpre]
    exact hc_open.preimage htoCoord_cont
  have hx₀_cyl : x₀ ∈ C.fromCoord '' boundaryCylinder n r₀ M := by
    refine ⟨@euclideanSplitJoin n y'₀ (C.profile y'₀), ?_, rfl⟩
    rw [mem_boundaryCylinder, tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin hn]
    have hp : |C.profile y'₀| ≤ M * ‖y'₀‖ := by simpa [h0] using hlip y'₀ 0
    exact ⟨hy'₀, hp.trans_lt (by nlinarith)⟩
  have hcont_D : ContinuousWithinAt (fun x ↦ ⟪w, D.outwardNormal x⟫_ℝ) D.boundarySet x₀ :=
    continuousWithinAt_const.inner (hD.continuousOn_outwardNormal x₀ hx₀_bd)
  have hnhds_D : {x | ⟪w, D.outwardNormal x⟫_ℝ < 0} ∈ 𝓝[D.boundarySet] x₀ :=
    hcont_D.preimage_mem_nhdsWithin (Iio_mem_nhds hw_D)
  rw [Metric.mem_nhdsWithin_iff] at hnhds_D
  obtain ⟨ε₁, hε₁, hball_D⟩ := hnhds_D
  have hcont_g : Continuous (fun y' ↦ ⟪w, chartOutwardNormal C y'⟫_ℝ) :=
    continuous_const.inner (continuous_chartOutwardNormal hn (hcd.of_le (by norm_num)))
  have hnhds_g : {y' | 0 < ⟪w, chartOutwardNormal C y'⟫_ℝ} ∈ 𝓝 y'₀ :=
    hcont_g.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hw_g)
  rw [Metric.mem_nhds_iff] at hnhds_g
  obtain ⟨ε₂, hε₂, hball_g⟩ := hnhds_g
  obtain ⟨ε₃, hε₃, hball_cyl⟩ := Metric.isOpen_iff.mp hcyl_open x₀ hx₀_cyl
  set ε : ℝ := min ε₁ (min ε₂ ε₃)
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ hε₃)
  let φ : ContDiffBump x₀ :=
    { rIn := ε / 4
      rOut := ε / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ φ x • w
  have hF_cd : ContDiff ℝ 1 F := (φ.contDiff (n := 1)).smul contDiff_const
  have hF_cs : HasCompactSupport F := φ.hasCompactSupport.smul_right
  have htsupp_F : tsupport F ⊆ ball x₀ ε := by
    refine (tsupport_smul_subset_left (⇑φ) (fun _ ↦ w)).trans ?_
    rw [φ.tsupport_eq]
    exact closedBall_subset_ball (by change ε / 2 < ε; linarith)
  have hGG := (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.2.2.2.2.2 F hF_cd
  have hLHS_le : ∫ x in D.interiorSet, fderivDivergence F x ≤ 0 := by
    rw [hGG.2.2]
    refine integral_nonpos_of_ae (ae_restrict_of_forall_mem isClosed_frontier.measurableSet
      fun x hx ↦ ?_)
    have hφ_nn : 0 ≤ φ x := φ.nonneg
    by_cases hxb : x ∈ ball x₀ ε
    · have hxb₁ : x ∈ ball x₀ ε₁ ∩ D.boundarySet :=
        ⟨Metric.ball_subset_ball (min_le_left _ _) hxb, hD.boundarySet_eq.symm ▸ hx⟩
      have hneg : ⟪w, D.outwardNormal x⟫_ℝ < 0 := hball_D hxb₁
      dsimp only [F]; rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos hφ_nn hneg.le
    · have hφ0 : φ x = 0 := φ.zero_of_le_dist (by
        have hge : ε ≤ dist x x₀ := not_lt.mp (by simpa [mem_ball] using hxb)
        change ε / 2 ≤ dist x x₀; linarith)
      change ⟪φ x • w, D.outwardNormal x⟫_ℝ ≤ 0
      rw [hφ0, zero_smul, inner_zero_left]
  let Ftilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ C.rotation (F (C.fromCoord y))
  have hFtilde_cd : ContDiff ℝ 1 Ftilde :=
    C.rotation.toContinuousLinearMap.contDiff.comp (hF_cd.comp hfromCoord_cd)
  have hFtilde_cs : HasCompactSupport Ftilde :=
    (hF_cs.comp_homeomorph hfrom_homeo).comp_left C.rotation.map_zero
  have hmp_from : MeasurePreserving C.fromCoord volume volume := by
    rw [C.fromCoord_def]
    exact (measurePreserving_add_left volume C.center).comp C.rotation.symm.measurePreserving
  have hdiv_eq_ep : ∫ x in D.interiorSet, fderivDivergence F x =
      ∫ y in {y | C.profile (tangentialCoord y) < verticalCoord y},
        fderivDivergence Ftilde y := by
    rw [← hmp_from.setIntegral_preimage_emb hfrom_homeo.measurableEmbedding
      (fderivDivergence F) D.interiorSet]
    have hpre_eq : C.fromCoord ⁻¹' D.interiorSet = C.toCoord '' D.interiorSet := by
      ext y; rw [mem_preimage, C.mem_image_toCoord]
    rw [hpre_eq]
    have hdiv_pull : ∀ y, fderivDivergence F (C.fromCoord y) = fderivDivergence Ftilde y := by
      intro y
      have hFtilde_eq : Ftilde = fun u ↦ C.rotation (F (C.center + C.rotation.symm u)) :=
        funext fun u ↦ by dsimp only [Ftilde]; rw [C.fromCoord_apply]
      rw [hFtilde_eq, C.fromCoord_apply]
      exact (fderivDivergence_rigid_pullback C.rotation C.center
        (hF_cd.differentiable one_ne_zero _)).symm
    simp_rw [hdiv_pull]
    have hsupp_sub : Function.support (fderivDivergence Ftilde) ⊆ boundaryCylinder n r₀ M := by
      intro y hy
      have hy_F : y ∈ tsupport Ftilde := by
        by_contra hnot
        have hzero : Ftilde =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hdiv0 : fderivDivergence Ftilde y = 0 := by
          rw [fderivDivergence_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hj : (fun u ↦ Ftilde u j) =ᶠ[𝓝 y] 0 := hzero.mono fun u hu ↦ by simp [hu]
          rw [hj.fderiv_eq]; simp
        exact hy hdiv0
      have hxf : C.fromCoord y ∈ tsupport F := by
        have : tsupport Ftilde ⊆ C.fromCoord ⁻¹' tsupport F :=
          closure_minimal (fun u hu ↦ subset_tsupport F (by
            intro h0; exact hu (by simp [Ftilde, h0])))
            ((isClosed_tsupport F).preimage hfrom_homeo.continuous)
        exact this hy_F
      have hxb : C.fromCoord y ∈ C.fromCoord '' boundaryCylinder n r₀ M :=
        hball_cyl (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
          (htsupp_F hxf))
      obtain ⟨u, hu, huy⟩ := hxb
      have hEq : y = u := by
        have h := congrArg C.toCoord huy
        rw [C.toCoord_fromCoord, C.toCoord_fromCoord] at h
        exact h.symm
      exact hEq ▸ hu
    have h_ind : (C.toCoord '' D.interiorSet).indicator (fderivDivergence Ftilde) =
        ({y | C.profile (tangentialCoord y) < verticalCoord y}).indicator
          (fderivDivergence Ftilde) := by
      funext y
      by_cases hy : y ∈ Function.support (fderivDivergence Ftilde)
      · have hcyl : y ∈ boundaryCylinder n r₀ M := hsupp_sub hy
        have hmatch1 := (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1
        have hiff : y ∈ C.toCoord '' D.interiorSet ↔
            C.profile (tangentialCoord y) < verticalCoord y := by
          constructor
          · intro h1
            have hm : y ∈ C.toCoord '' D.interiorSet ∩ boundaryCylinder n r₀ M := ⟨h1, hcyl⟩
            rw [hmatch1, mem_ofPred_eq] at hm; exact hm.2
          · intro h2
            have hm : y ∈ {u | u ∈ boundaryCylinder n r₀ M ∧
                C.profile (tangentialCoord u) < verticalCoord u} := ⟨hcyl, h2⟩
            rw [← hmatch1, mem_inter_iff] at hm; exact hm.1
        by_cases h1 : y ∈ C.toCoord '' D.interiorSet
        · rw [indicator_of_mem h1, indicator_of_mem (hiff.mp h1)]
        · rw [indicator_of_notMem h1, indicator_of_notMem (mt hiff.mpr h1)]
      · have h0 : fderivDivergence Ftilde y = 0 := by simpa [Function.mem_support] using hy
        simp [indicator, h0]
    have hm1 : MeasurableSet (C.toCoord '' D.interiorSet) := by
      have : C.toCoord '' D.interiorSet = C.fromCoord ⁻¹' D.interiorSet := by
        ext y; rw [mem_preimage, C.mem_image_toCoord]
      rw [this]; exact hD.isOpen.measurableSet.preimage hfrom_homeo.continuous.measurable
    have hm2 : MeasurableSet {y : EuclideanSpace ℝ (Fin n) |
        C.profile (tangentialCoord y) < verticalCoord y} :=
      (isOpen_lt (hcd.continuous.comp (continuous_tangentialCoord n))
        (continuous_verticalCoord n)).measurableSet
    rw [← integral_indicator hm1, ← integral_indicator hm2, h_ind]
  have hRHS_eq : ∫ x in D.interiorSet, fderivDivergence F x =
      ∫ y' : EuclideanSpace ℝ (Fin (n - 1)),
        φ (C.fromCoord (@euclideanSplitJoin n y' (C.profile y'))) *
          Real.sqrt (1 + ‖gradient C.profile y'‖ ^ 2) *
          ⟪w, chartOutwardNormal C y'⟫_ℝ := by
    rw [hdiv_eq_ep, integral_fderivDivergence_epigraph hn hcd hFtilde_cd hFtilde_cs]
    refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
    have hinner : ⟪Ftilde (@euclideanSplitJoin n y' (C.profile y')),
        @euclideanSplitJoin n (gradient C.profile y') (-1)⟫_ℝ =
        ⟪F (C.fromCoord (@euclideanSplitJoin n y' (C.profile y'))),
          chartRawNormal C y'⟫_ℝ := by
      dsimp only [Ftilde, chartRawNormal]
      simpa [LinearIsometryEquiv.apply_symm_apply] using
        C.rotation.inner_map_map (F (C.fromCoord (@euclideanSplitJoin n y' (C.profile y'))))
          (C.rotation.symm (@euclideanSplitJoin n (gradient C.profile y') (-1)))
    dsimp only
    rw [hinner]
    dsimp only [F]
    have hraw_eq : chartRawNormal C y' =
        Real.sqrt (1 + ‖gradient C.profile y'‖ ^ 2) • chartOutwardNormal C y' := by
      rw [chartOutwardNormal, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_smul]
    rw [hraw_eq, real_inner_smul_left, real_inner_smul_right]; ring
  set integrand : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun y' ↦
    φ (C.fromCoord (@euclideanSplitJoin n y' (C.profile y'))) *
      Real.sqrt (1 + ‖gradient C.profile y'‖ ^ 2) * ⟪w, chartOutwardNormal C y'⟫_ℝ
  have hint_nn : ∀ y', 0 ≤ integrand y' := by
    intro y'
    by_cases hmem : C.fromCoord (@euclideanSplitJoin n y' (C.profile y')) ∈ ball x₀ ε
    · have hy'_dist : dist y' y'₀ < ε := by
        have hd : ‖@euclideanSplitJoin n y' (C.profile y') -
            @euclideanSplitJoin n y'₀ (C.profile y'₀)‖ < ε := by
          rw [mem_ball, dist_eq_norm] at hmem
          have hdiff : C.fromCoord (@euclideanSplitJoin n y' (C.profile y')) - x₀ =
              C.rotation.symm (@euclideanSplitJoin n y' (C.profile y') -
                @euclideanSplitJoin n y'₀ (C.profile y'₀)) := by
            simp [x₀, BoundaryGraphChart.fromCoord_apply, map_sub]
          rwa [hdiff, C.rotation.symm.norm_map] at hmem
        have htan : ‖y' - y'₀‖ ≤ ‖@euclideanSplitJoin n y' (C.profile y') -
            @euclideanSplitJoin n y'₀ (C.profile y'₀)‖ := by
          have : y' - y'₀ = tangentialCoord (@euclideanSplitJoin n y' (C.profile y') -
              @euclideanSplitJoin n y'₀ (C.profile y'₀)) := by
            ext i; simp [tangentialCoord_apply, euclideanSplitJoin_apply, i.isLt]
          rw [this]; exact norm_tangentialCoord_le _
        rw [dist_eq_norm]; exact htan.trans_lt hd
      have hpos_g : 0 < ⟪w, chartOutwardNormal C y'⟫_ℝ :=
        hball_g (lt_of_lt_of_le hy'_dist ((min_le_right _ _).trans (min_le_left _ _)))
      exact mul_nonneg (mul_nonneg φ.nonneg (Real.sqrt_nonneg _)) hpos_g.le
    · have hφ0 : φ (C.fromCoord (@euclideanSplitJoin n y' (C.profile y'))) = 0 :=
        φ.zero_of_le_dist (by
          have hge : ε ≤ dist (C.fromCoord (@euclideanSplitJoin n y' (C.profile y'))) x₀ :=
            not_lt.mp (by simpa [mem_ball] using hmem)
          change ε / 2 ≤ _; linarith)
      simp [integrand, hφ0]
  have hint_cont : Continuous integrand := by
    have hgraph : Continuous (fun y' : EuclideanSpace ℝ (Fin (n - 1)) ↦
        C.fromCoord (@euclideanSplitJoin n y' (C.profile y'))) := by
      have : (fun y' ↦ C.fromCoord (@euclideanSplitJoin n y' (C.profile y'))) =
          fun y' ↦ C.fromCoord (splitLinearIsometryEquiv hn (WithLp.toLp 2 (C.profile y', y'))) :=
        funext fun y' ↦ by simp
      rw [this]
      exact hfrom_homeo.continuous.comp ((splitLinearIsometryEquiv hn).continuous.comp
        ((WithLp.homeomorphProd 2 ℝ _).symm.continuous.comp (hcd.continuous.prodMk continuous_id)))
    have hsqrt : Continuous (fun y' ↦ Real.sqrt (1 + ‖gradient C.profile y'‖ ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add
        ((contDiff_gradient (k := 1) hcd).continuous.norm.pow 2))
    exact ((φ.continuous.comp hgraph).mul hsqrt).mul hcont_g
  have hint_int : Integrable integrand := by
    have hcs : HasCompactSupport integrand := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y'₀ ε)
        fun y' hy' ↦ ?_
      rw [Function.mem_support] at hy'
      have hφne : φ (C.fromCoord (@euclideanSplitJoin n y' (C.profile y'))) ≠ 0 :=
        fun h0 ↦ hy' (by simp [integrand, h0])
      have hmem : C.fromCoord (@euclideanSplitJoin n y' (C.profile y')) ∈ ball x₀ ε := by
        have hlt : dist (C.fromCoord (@euclideanSplitJoin n y' (C.profile y'))) x₀ < ε / 2 :=
          by_contra fun hge ↦ hφne (φ.zero_of_le_dist (not_lt.mp hge))
        exact lt_trans hlt (by linarith)
      rw [mem_closedBall, dist_eq_norm]
      have hd : ‖@euclideanSplitJoin n y' (C.profile y') -
          @euclideanSplitJoin n y'₀ (C.profile y'₀)‖ < ε := by
        rw [mem_ball, dist_eq_norm] at hmem
        have hdiff : C.fromCoord (@euclideanSplitJoin n y' (C.profile y')) - x₀ =
            C.rotation.symm (@euclideanSplitJoin n y' (C.profile y') -
              @euclideanSplitJoin n y'₀ (C.profile y'₀)) := by
          simp [x₀, BoundaryGraphChart.fromCoord_apply, map_sub]
        rwa [hdiff, C.rotation.symm.norm_map] at hmem
      have htan : ‖y' - y'₀‖ ≤ ‖@euclideanSplitJoin n y' (C.profile y') -
          @euclideanSplitJoin n y'₀ (C.profile y'₀)‖ := by
        have : y' - y'₀ = tangentialCoord (@euclideanSplitJoin n y' (C.profile y') -
            @euclideanSplitJoin n y'₀ (C.profile y'₀)) := by
          ext i; simp [tangentialCoord_apply, euclideanSplitJoin_apply, i.isLt]
        rw [this]; exact norm_tangentialCoord_le _
      exact (htan.trans_lt hd).le
    exact hint_cont.integrable_of_hasCompactSupport hcs
  have hint_pos_at : 0 < integrand y'₀ := by
    have hφ1 : φ x₀ = 1 := φ.one_of_mem_closedBall (mem_closedBall_self (by positivity))
    dsimp only [integrand]
    change 0 < φ x₀ * Real.sqrt (1 + ‖gradient C.profile y'₀‖ ^ 2) * ⟪w, ν_g⟫_ℝ
    rw [hφ1, one_mul]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hw_g
  have hRHS_pos : 0 < ∫ y', integrand y' :=
    (integral_pos_iff_support_of_nonneg hint_nn hint_int).mpr
      ((hint_cont.isOpen_support).measure_pos volume ⟨y'₀, hint_pos_at.ne'⟩)
  linarith [hRHS_eq]

end EpigraphDivergence

end TauCeti.PDE

end
