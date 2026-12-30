/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import ReactionDiffusionLib.LamLou.Internal.StrongMax.InteriorPositivity
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.BoundaryDerivative

/-!
# Local tools for comparing a strong solution with a generalized super- or subsolution

The proofs of Lam–Lou, Lemmas 1.3.12–1.3.14 (pp. 19–20) compare the principal eigenfunction `φ`
(a strong solution, `φ ∈ ∩_{p>1} W^{2,p}(Ω)`) with a function `w` that is a super- or
subsolution in the generalized sense of Definition 1.2.2 (touched by `C²` functions `θ`). At a
touching point `x₀` of `φ - k w` the comparison is local:

* at an interior point, `y = kθ - φ ≥ 0` (or its analogue) is a strong function vanishing at
  `x₀` with `L y > 0`; the weak Harnack inequality (Gilbarg–Trudinger, Theorem 9.22, through
  `ReactionDiffusionLib.LamLou.StrongMax.eq_zero_on_ball_of_strongOp_nonpos`) makes `y ≡ 0` near
  `x₀`, which is incompatible with `L y > 0` (`false_of_strongOp_neg`);
* at a boundary point, a `C¹` function with a maximum over `Ω̄` at `x₀` has nonnegative
  derivative along every outward direction (`sum_mul_nonneg_of_isMaxOn`).

This file also provides the cut-off of a `C²` function (`exists_contDiff_eventuallyEq`), the
`W^{2,p}` data of a globally `C²` function (`hasW2pWeakDerivs_of_contDiff`) and the identity
between `strongOp` with classical derivatives and `nonDivergenceOp`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Definition 1.2.2 and Lemmas 1.3.12–1.3.14.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, Theorem 9.22.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Comparison

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal RealInnerProductSpace ContDiff

variable {n : ℕ}

/-- The classical first derivatives `Dᵢ g(x) = Dg(x) eᵢ`. -/
@[expose] def classD (g : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ g x (EuclideanSpace.single i 1)

/-- The classical second derivatives `Dᵢⱼ g(x) = D²g(x)(eᵢ, eⱼ)`. -/
@[expose] def classD2 (g : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- A vector is the sum of its coordinates times the unit vectors. -/
theorem sum_smul_single (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, v i • EuclideanSpace.single i (1 : ℝ) = v := by
  ext k
  simp [Pi.single_apply]

/-- A linear form evaluated in coordinates. -/
theorem sum_mul_apply_single (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, v i * L (EuclideanSpace.single i 1) = L v := by
  conv_rhs => rw [← sum_smul_single v]
  simp [map_sum, map_smul]

/-- A linear form is the sum of its values on the unit vectors times the coordinate maps. -/
theorem eq_sum_smul_proj (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    L = ∑ i, L (EuclideanSpace.single i 1) • EuclideanSpace.proj (𝕜 := ℝ) i := by
  ext v
  rw [← sum_mul_apply_single L v]
  simp [mul_comm]

/-- The value of `∑ᵢ dᵢ eᵢ*` at `v`. -/
theorem sum_smul_proj_apply (d : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (∑ i, d i • EuclideanSpace.proj (𝕜 := ℝ) i) v = ∑ i, v i * d i := by
  simp [mul_comm]

/-- Linear combinations in `W^{2,p}`. -/
theorem hasW2pWeakDerivs_lin {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {Du Dv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u D2v : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HasW2pWeakDerivs Ω p u Du D2u) (hv : HasW2pWeakDerivs Ω p v Dv D2v) (s t : ℝ) :
    HasW2pWeakDerivs Ω p (fun x ↦ s * u x + t * v x) (fun i x ↦ s * Du i x + t * Dv i x)
      (fun i j x ↦ s * D2u i j x + t * D2v i j x) :=
  StrongMax.HasW2pWeakDerivs.add (StrongMax.HasW2pWeakDerivs.const_mul hu s)
    (StrongMax.HasW2pWeakDerivs.const_mul hv t)

/-- `L(su + tv) = s Lu + t Lv`. -/
theorem strongOp_lin (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c u v : EuclideanSpace ℝ (Fin n) → ℝ) (Du Dv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (D2u D2v : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (s t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    strongOp a b c (fun x ↦ s * u x + t * v x) (fun i x ↦ s * Du i x + t * Dv i x)
        (fun i j x ↦ s * D2u i j x + t * D2v i j x) x =
      s * strongOp a b c u Du D2u x + t * strongOp a b c v Dv D2v x := by
  rw [StrongMax.strongOp_add a b c (fun x ↦ s * u x) (fun x ↦ t * v x),
    StrongMax.strongOp_const_mul, StrongMax.strongOp_const_mul]

/-- Coordinate sums of linear combinations. -/
theorem sum_mul_lin (v A B : Fin n → ℝ) (s t : ℝ) :
    ∑ i, v i * (s * A i + t * B i) = s * ∑ i, v i * A i + t * ∑ i, v i * B i := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Derivatives of linear combinations, in coordinates. -/
theorem hasFDerivAt_lin {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {Du Dv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : HasFDerivAt u (∑ i, Du i x • EuclideanSpace.proj (𝕜 := ℝ) i) x)
    (hv : HasFDerivAt v (∑ i, Dv i x • EuclideanSpace.proj (𝕜 := ℝ) i) x) (s t : ℝ) :
    HasFDerivAt (fun x ↦ s * u x + t * v x)
      (∑ i, (s * Du i x + t * Dv i x) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  refine ((hu.const_mul s).add (hv.const_mul t)).congr_fderiv ?_
  ext w
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    sum_smul_proj_apply, sum_mul_lin]

/-- **`strongOp` with classical derivatives is `nonDivergenceOp`.** -/
theorem strongOp_classD (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    strongOp a b c g (classD g) (classD2 g) x = nonDivergenceOp a b c g x := by
  rw [nonDivergenceOp_def]
  simp only [strongOp, classD, classD2]
  rw [sum_mul_apply_single]

/-- **`W^{2,p}` data of a `C²` function** on a bounded set, with the classical derivatives. -/
theorem hasW2pWeakDerivs_of_contDiff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) : HasW2pWeakDerivs Ω p g (classD g) (classD2 g) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hdf : Differentiable ℝ (fderiv ℝ g) := hf1.differentiable (by norm_num)
  have hf0 : Continuous (fderiv ℝ (fderiv ℝ g)) := hf1.continuous_fderiv (by norm_num)
  refine StrongMax.hasW2pWeakDerivs_of_fderiv hΩ hp (hg.differentiable (by norm_num))
    (fun i x => rfl) (fun i x => (hdf x).clm_apply (differentiableAt_const _)) ?_ ?_ ?_
  · intro i j x
    rw [show classD g j = fun y => fderiv ℝ g y (EuclideanSpace.single j 1) from rfl,
      classD2, fderiv_clm_apply (hdf x) (differentiableAt_const _)]
    simp
  · intro i j
    exact (hf0.clm_apply continuous_const).clm_apply continuous_const
  · intro i j x
    exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- `nonDivergenceOp` at `x` only depends on the germ of the function at `x`. -/
theorem nonDivergenceOp_congr (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) {θ θ' : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : θ' =ᶠ[𝓝 x] θ) :
    nonDivergenceOp a b c θ' x = nonDivergenceOp a b c θ x := by
  simp only [nonDivergenceOp_def, h.fderiv_eq, h.fderiv.fderiv_eq, h.eq_of_nhds]

/-- **Cut-off.** A function of class `C²` on an open neighbourhood `V` of `x₀` agrees near every
point of a small ball around `x₀` with a function of class `C²` on `ℝⁿ`. -/
theorem exists_contDiff_eventuallyEq {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ V) {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : ContDiffOn ℝ 2 θ V) :
    ∃ r > 0, ball x₀ r ⊆ V ∧ ∃ θ' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 θ' ∧
      ∀ x ∈ ball x₀ r, θ' =ᶠ[𝓝 x] θ := by
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.1 hV x₀ hx₀
  let f : ContDiffBump x₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  refine ⟨R / 4, by positivity, (ball_subset_ball (by linarith)).trans hRV,
    fun x => f x * θ x, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ V
    · exact f.contDiffAt.mul (hθ.contDiffAt (hV.mem_nhds hx))
    · have hxf : x ∉ tsupport f := by
        rw [f.tsupport_eq]
        intro h
        exact hx (hRV (closedBall_subset_ball (by simp [f]; linarith) h))
      have hev : (fun y => f y * θ y) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hxf] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro x hx
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [f.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]

/-- **Interior contradiction.** On a ball where `L` is uniformly elliptic with bounded
coefficients, a nonnegative continuous `y ∈ W^{2,n+2}` with `y(x₀) = 0` at the centre cannot
satisfy `Ly < 0` (Gilbarg–Trudinger sign, `Ly = aⁱʲDᵢⱼy + bⁱDᵢy + cy`) almost everywhere: by
the weak Harnack inequality `y ≡ 0` near `x₀`, so that `Ly = 0` there. -/
theorem false_of_strongOp_neg {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam K : ℝ} (hlam : 0 < lam)
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 < ρ)
    (hell : ∀ x ∈ ball x₀ ρ, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hK : ∀ x ∈ ball x₀ ρ, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K)
    {y : EuclideanSpace ℝ (Fin n) → ℝ} {Dy : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2y : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : HasW2pWeakDerivs (ball x₀ ρ) ((n + 2 : ℕ) : ℝ≥0∞) y Dy D2y)
    (hcont : ContinuousOn y (ball x₀ ρ)) (hnonneg : ∀ x ∈ ball x₀ ρ, 0 ≤ y x) (hy0 : y x₀ = 0)
    (hL : ∀ᵐ x ∂(volume.restrict (ball x₀ ρ)), strongOp a b c y Dy D2y x < 0) : False := by
  suffices h : ∃ r > 0, ball x₀ r ⊆ ball x₀ ρ ∧
      ∀ᵐ x ∂(volume.restrict (ball x₀ r)), strongOp a b c y Dy D2y x = 0 by
    obtain ⟨r, hr, hsub, h0⟩ := h
    have hL' := ae_restrict_of_ae_restrict_of_subset hsub hL
    have : (ae (volume.restrict (ball x₀ r))).NeBot := ae_neBot.2 (by
      rw [Ne, Measure.restrict_eq_zero]
      exact (measure_ball_pos volume x₀ hr).ne')
    obtain ⟨x, hx1, hx2⟩ := (h0.and hL').exists
    rw [hx1] at hx2
    exact lt_irrefl _ hx2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsing : ∀ x z : EuclideanSpace ℝ (Fin 0), x = z := fun x z ↦
      PiLp.ext fun i ↦ i.elim0
    refine ⟨ρ, hρ, subset_rfl, Eventually.of_forall fun x => ?_⟩
    simp [strongOp, hsing x x₀, hy0]
  have hn1 : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
  have hnn : (n : ℝ≥0∞) ≤ ((n + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : n ≤ n + 2)
  have hWn : HasW2pWeakDerivs (ball x₀ ρ) n y Dy D2y :=
    StrongMax.hasW2pWeakDerivs_of_le hW measure_ball_lt_top.ne hn1 hnn
  have hcond := StrongMax.condition947_of_bounds hlam hell hK
  obtain ⟨r, hr, hsub, hz⟩ := StrongMax.eq_zero_on_ball_of_strongOp_nonpos hn isOpen_ball hcond
    (fun x hx => by
      obtain ⟨s, hs, hsb⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
      exact ⟨s, hs, hsb,
        ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono' hWn hsb⟩)
    (hL.mono fun x hx => hx.le) hcont hnonneg (mem_ball_self hρ) hy0
  refine ⟨r, hr, hsub, ?_⟩
  have hWr := ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono' hWn hsub
  have hZ : HasW2pWeakDerivs (ball x₀ r) n (fun _ => (0 : ℝ)) (fun _ _ => 0)
      (fun _ _ _ => 0) :=
    StrongMax.hasW2pWeakDerivs_of_fderiv isBounded_ball hn1 (differentiable_const _)
      (fun _ _ => by simp) (fun _ => differentiable_const _) (fun _ _ _ => by simp)
      (fun _ _ => continuous_const) (fun _ _ _ => rfl)
  have hae : y =ᵐ[volume.restrict (ball x₀ r)] fun _ => 0 :=
    ae_restrict_of_forall_mem measurableSet_ball hz
  have h1 : ∀ᵐ x ∂(volume.restrict (ball x₀ r)), ∀ i, Dy i x = 0 :=
    ae_all_iff.2 fun i => PrincipalEigen.HasW2pWeakDerivs.ae_eq_grad isOpen_ball hWr hZ hae i
  have h2 : ∀ᵐ x ∂(volume.restrict (ball x₀ r)), ∀ i j, D2y i j x = 0 :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      PrincipalEigen.HasW2pWeakDerivs.ae_eq_hess isOpen_ball hWr hZ hae i j
  filter_upwards [h1, h2, ae_restrict_mem measurableSet_ball] with x hx1 hx2 hx
  simp [strongOp, hx1, hx2, hz x hx]

/-- **Boundary maximum.** Let `Ω` be a smooth bounded domain, `x₀ ∈ ∂Ω`, and let `y` be `C¹` on
`Ω̄ ∩ B_r(x₀)` (derivative `∑ᵢ Dyᵢ eᵢ*`, continuous up to the boundary) with a maximum over
`Ω̄ ∩ B_r(x₀)` at `x₀`. Then `∑ᵢ vᵢ Dyᵢ(x₀) ≥ 0` for every `v` pointing outward,
`⟪v, n(x₀)⟫ > 0`. -/
theorem sum_mul_nonneg_of_isMaxOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω)
    {r : ℝ} (hr : 0 < r) {y : EuclideanSpace ℝ (Fin n) → ℝ}
    {Dy : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hyc : ContinuousOn y (closure Ω ∩ ball x₀ r))
    (hDyc : ∀ i, ContinuousOn (Dy i) (closure Ω ∩ ball x₀ r))
    (hfd : ∀ x ∈ Ω ∩ ball x₀ r,
      HasFDerivAt y (∑ i, Dy i x • EuclideanSpace.proj (𝕜 := ℝ) i) x)
    (hle : ∀ x ∈ closure Ω ∩ ball x₀ r, y x ≤ y x₀) {v : EuclideanSpace ℝ (Fin n)}
    (hv : 0 < ⟪v, -inwardUnitNormal Ω x₀⟫) : 0 ≤ ∑ i, v i * Dy i x₀ := by
  set Ω' := Ω ∩ ball x₀ (r / 2) with hΩ'
  have hΩ'o : IsOpen Ω' := hΩ.isOpen.inter isOpen_ball
  have hcl : closure Ω' ⊆ closure Ω ∩ ball x₀ r := fun x hx => by
    refine ⟨closure_mono inter_subset_left hx, ?_⟩
    have h := closure_mono (inter_subset_right (s := Ω)) hx
    rw [closure_ball x₀ (by linarith : r / 2 ≠ 0)] at h
    exact closedBall_subset_ball (by linarith) h
  have hsub : Ω' ⊆ Ω ∩ ball x₀ r := fun x hx => ⟨hx.1, ball_subset_ball (by linarith) hx.2⟩
  have hx₀cl : x₀ ∈ closure Ω' := by
    have h := isOpen_ball.inter_closure (s := ball x₀ (r / 2)) (t := Ω)
      ⟨mem_ball_self (by linarith), frontier_subset_closure hx₀⟩
    rwa [inter_comm] at h
  have hmax : IsMaxOn y (closure Ω') x₀ := fun x hx => hle x (hcl hx)
  obtain ⟨hν1, R, hR, hball⟩ := exists_ball_subset_of_isSmoothBoundedDomain hΩ hx₀
  set ν := inwardUnitNormal Ω x₀ with hνdef
  set R' := min R (r / 4) with hR'def
  have hR' : 0 < R' := lt_min hR (by linarith)
  have hR'r : R' ≤ r / 4 := min_le_right _ _
  have hball' : ball (x₀ + R' • ν) R' ⊆ Ω' := by
    intro x hx
    refine ⟨hball (ball_add_smul_subset hν1 (min_le_left _ _) hx), ?_⟩
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x - x₀‖ = ‖(x - (x₀ + R' • ν)) + R' • ν‖ := by congr 1; abel
      _ ≤ ‖x - (x₀ + R' • ν)‖ + ‖R' • ν‖ := norm_add_le _ _
      _ < R' + R' := by
          rw [norm_smul, hν1, mul_one, Real.norm_of_nonneg hR'.le]
          linarith
      _ ≤ r / 2 := by linarith
  have hdist : ‖x₀ - (x₀ + R' • ν)‖ = R' := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, hν1, mul_one, Real.norm_of_nonneg hR'.le]
  have hin : 0 < ⟪-v, (x₀ + R' • ν) - x₀⟫ := by
    rw [add_sub_cancel_left, real_inner_smul_right, inner_neg_left, ← inner_neg_right]
    exact mul_pos hR' hv
  obtain ⟨ε, hε, hseg⟩ := ObliqueProblem.exists_add_smul_mem_ball hdist hin
  have h := ObliqueProblem.apply_nonpos_of_isMaxOn
    (Du := fun x => ∑ i, Dy i x • EuclideanSpace.proj (𝕜 := ℝ) i) hΩ'o (hyc.mono hcl)
    (fun x hx => (hfd x (hsub hx)).differentiableAt.differentiableWithinAt)
    (continuousOn_finsetSum _ fun i _ => ((hDyc i).mono hcl).smul continuousOn_const)
    (fun x hx => (hfd x (hsub hx)).fderiv.symm) hx₀cl hmax hε (fun t ht => hball' (hseg t ht))
  rw [sum_smul_proj_apply] at h
  simp only [PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_nonpos] at h
  exact h

end ReactionDiffusionLib.LamLou.Internal.Comparison

end
