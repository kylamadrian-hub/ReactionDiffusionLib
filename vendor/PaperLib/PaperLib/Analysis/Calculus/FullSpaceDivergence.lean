/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Full-Space Euclidean Divergence Calculus and Integration by Parts

Coordinate-free divergence calculus, symmetric box divergence theorems, full-space divergence
vanishing criteria, and full-space integration by parts on `EuclideanSpace ℝ (Fin d)`, extending
`MeasureTheory.fderivDivergence` from
`PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen`:

1. **Differential calculus and trace invariance for `fderivDivergence`**:
   trace characterization `fderivDivergence_eq_trace`, basis-invariant representation along any
   orthonormal basis `fderivDivergence_eq_sum_inner_orthonormalBasis`, `C^1` continuity
   (`ContDiffOn.continuousOn_fderivDivergence`, `ContDiff.continuous_fderivDivergence`), linearity,
   scalar-multiplication product rule `fderivDivergence_smul`, Laplacian compatibility
   `laplacian_eq_fderivDivergence_gradient`, and the entropy-rate divergence identity
   `fderivDivergence_mul_log_smul`.
2. **Coordinate boxes and symmetric box divergence theorem**:
   `euclidBox a b` and `euclidBoxBoundaryFlux a b F`, with full-dimension (`d : ℕ`) box
   divergence theorem `integral_fderivDivergence_euclidBox` bridging `EuclideanSpace ℝ (Fin d)` to
   Mathlib's `integral_divergence_of_hasFDerivAt_off_countable`.
3. **Full-space divergence vanishing and integration by parts**:
   vanishing of `∫ x, fderivDivergence F x` under vanishing symmetric-box flux limits (both
   continuous `R → ∞` and sequential `R k → ∞`), antitone radial decay envelopes
   `R ^ (d - 1) * M R → 0`, Gaussian-polynomial decay bounds, global `L^1` integrability of both
   `F` and `fderivDivergence F` via smooth compactly supported radial cutoffs, and compact support;
   together with full-space integration by parts
   `integral_mul_fderivDivergence_eq_neg_integral_inner_gradient` (in both flux-limit and
   `L^1`-field forms) and logarithmic-score integration by parts
   `integral_mul_fderivDivergence_eq_neg_integral_inner_gradient_log`.
4. **Non-vacuity and sharpness witnesses under standard Lean axioms**:
   explicit Gaussian-density integration by parts via `TauCeti.heatKernel` alongside two
   counterexamples showing sharpness of the vanishing-flux / `F ∈ L^1` hypotheses (`F x = x` on
   `Fin 1`, and the uniformly bounded smooth field `F x = (arctan (x 0)) • single 0 1` whose
   divergence `(1 + (x 0) ^ 2)⁻¹` is globally integrable with nonzero integral `π`).

## Main declarations

* `MeasureTheory.fderivDivergence_eq_trace`,
  `MeasureTheory.fderivDivergence_eq_sum_inner_orthonormalBasis`,
  `ContDiffOn.continuousOn_fderivDivergence`, `ContDiff.continuous_fderivDivergence`,
  `MeasureTheory.fderivDivergence_const`, `MeasureTheory.fderivDivergence_add`,
  `MeasureTheory.fderivDivergence_neg`, `MeasureTheory.fderivDivergence_sub`,
  `MeasureTheory.fderivDivergence_const_smul`, `MeasureTheory.fderivDivergence_smul`,
  `MeasureTheory.laplacian_eq_fderivDivergence_gradient`,
  `MeasureTheory.fderivDivergence_mul_log_smul`.
* `MeasureTheory.euclidBox`, `MeasureTheory.euclidBoxBoundaryFlux`,
  `MeasureTheory.integral_fderivDivergence_euclidBox`.
* `MeasureTheory.integral_fderivDivergence_eq_zero_of_tendsto_box`,
  `MeasureTheory.integral_fderivDivergence_eq_zero_of_tendsto_box_seq`,
  `MeasureTheory.integral_fderivDivergence_eq_zero_of_antitone_bound`,
  `MeasureTheory.integral_fderivDivergence_eq_zero_of_gaussian_bound`,
  `MeasureTheory.integral_fderivDivergence_eq_zero_of_hasCompactSupport`,
  `ContDiff.integral_fderivDivergence_eq_zero_of_hasCompactSupport`,
  `MeasureTheory.integral_fderivDivergence_eq_zero_of_integrable`.
* `MeasureTheory.integral_mul_fderivDivergence_eq_neg_integral_inner_gradient`,
  `MeasureTheory.integral_mul_fderivDivergence_eq_neg_integral_inner_gradient_of_integrable`,
  `MeasureTheory.integral_mul_fderivDivergence_eq_neg_integral_inner_gradient_log`.
* `MeasureTheory.integral_heatKernel_mul_fderivDivergence_id`,
  `MeasureTheory.not_integrable_fderivDivergence_id_fin1`,
  `MeasureTheory.bounded_arctan_field_divergence_ne_zero`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ContDiff Gradient InnerProductSpace Laplacian RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Trace Invariance and Divergence Calculus -/

section DivergenceCalculus

variable {d : ℕ}

private lemma fderiv_proj_apply
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) (j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ F y j) x v = (fderiv ℝ F x v) j := by
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hpj : HasFDerivAt (fun y ↦ F y j) (pj.comp (fderiv ℝ F x)) x :=
    pj.hasFDerivAt.comp x hF.hasFDerivAt
  rw [hpj.fderiv]
  rfl

/-- Coordinate divergence of a differentiable vector field at `x` equals the linear trace
`LinearMap.trace ℝ _ (fderiv ℝ F x)`. -/
theorem fderivDivergence_eq_trace
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) :
    fderivDivergence F x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ F x) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace, fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, b.coe_toBasis,
    b.coe_toBasis_repr_apply, b.repr_apply_apply, fderiv_proj_apply hF]
  have hbj : b j = EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  rw [hbj, PiLp.inner_apply]
  simp [PiLp.single_apply]

/-- Coordinate divergence at a point of differentiability equals the trace sum along any
orthonormal basis `v` of `EuclideanSpace ℝ (Fin d)`. -/
theorem fderivDivergence_eq_sum_inner_orthonormalBasis
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d))) :
    fderivDivergence F x = ∑ i : ι, ⟪v i, fderiv ℝ F x (v i)⟫_ℝ := by
  classical
  rw [fderivDivergence_eq_trace hF, LinearMap.trace_eq_matrix_trace ℝ v.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, v.coe_toBasis,
    v.coe_toBasis_repr_apply, v.repr_apply_apply]

end DivergenceCalculus
end MeasureTheory

namespace ContDiffOn

variable {d : ℕ}

/-- Divergence of a `C^1` vector field on an open set `s` is continuous on `s`. -/
theorem continuousOn_fderivDivergence
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hF : ContDiffOn ℝ 1 F s) (hs : IsOpen s) :
    ContinuousOn (fderivDivergence F) s := by
  rw [fderivDivergence_def]
  refine continuousOn_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp_contDiffOn hF).continuousOn_fderiv_of_isOpen hs
    le_rfl).clm_apply continuousOn_const

end ContDiffOn

namespace ContDiff

variable {d : ℕ}

/-- Divergence of a globally `C^1` vector field is continuous. -/
theorem continuous_fderivDivergence
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    Continuous (fderivDivergence F) :=
  continuousOn_univ.mp (hF.contDiffOn.continuousOn_fderivDivergence isOpen_univ)

end ContDiff

namespace MeasureTheory
section DivergenceCalculus
variable {d : ℕ}

/-- The divergence of a constant vector field vanishes identically. -/
@[simp] theorem fderivDivergence_const (c x : EuclideanSpace ℝ (Fin d)) :
    fderivDivergence (fun _ ↦ c) x = 0 := by
  simp [fderivDivergence_apply]

/-- Divergence is additive at points where both vector fields are differentiable. -/
theorem fderivDivergence_add
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    fderivDivergence (fun y ↦ F y + G y) x = fderivDivergence F x + fderivDivergence G x := by
  simp only [fderivDivergence_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x := pj.differentiableAt.comp x hF
  have hGj : DifferentiableAt ℝ (fun y ↦ G y j) x := pj.differentiableAt.comp x hG
  have heq : (fun y ↦ (F y + G y) j) = fun y ↦ F y j + G y j := rfl
  rw [heq, (hFj.hasFDerivAt.fun_add hGj.hasFDerivAt).fderiv, add_apply]

/-- Divergence negates when the vector field is negated. -/
theorem fderivDivergence_neg
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    fderivDivergence (fun y ↦ -F y) x = -fderivDivergence F x := by
  simp only [fderivDivergence_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun y ↦ (-F y) j) = fun y ↦ -(F y j) := rfl
  rw [heq, fderiv_fun_neg, neg_apply]

/-- Divergence is subtractive at points where both vector fields are differentiable. -/
theorem fderivDivergence_sub
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    fderivDivergence (fun y ↦ F y - G y) x = fderivDivergence F x - fderivDivergence G x := by
  simp only [sub_eq_add_neg, fderivDivergence_add hF hG.fun_neg, fderivDivergence_neg]

/-- Divergence commutes with constant scalar multiplication. -/
theorem fderivDivergence_const_smul (c : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    fderivDivergence (fun y ↦ c • F y) x = c * fderivDivergence F x := by
  simp only [fderivDivergence_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun y ↦ (c • F y) j) = c • fun y ↦ F y j := rfl
  rw [heq, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]

/-- Product rule for scalar multiplication of a vector field:
`\mathrm{div}(\varphi F)(x) = \langle \nabla \varphi(x), F(x) \rangle +`
`\varphi(x)\,\mathrm{div}\,F(x)`. -/
theorem fderivDivergence_smul
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x)
    (hF : DifferentiableAt ℝ F x) :
    fderivDivergence (fun y ↦ φ y • F y) x =
      ⟪∇ φ x, F x⟫_ℝ + φ x * fderivDivergence F x := by
  have hcoord : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ (φ y • F y) j) x (EuclideanSpace.single j 1) =
        fderiv ℝ φ x (EuclideanSpace.single j 1) * F x j +
          φ x * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := fun j ↦ by
    let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x := pj.differentiableAt.comp x hF
    have heq : (fun y ↦ (φ y • F y) j) = fun y ↦ φ y * F y j := rfl
    rw [heq, (hφ.hasFDerivAt.fun_mul hFj.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [fderivDivergence_apply, fderivDivergence_apply]
  simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hF_expand : F x = ∑ j : Fin d, F x j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  rw [inner_gradient_left]
  conv_rhs => rw [hF_expand, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Laplacian of a twice-differentiable scalar field equals the divergence of its gradient:
`\Delta u(x) = \mathrm{div}(\nabla u)(x)`. -/
theorem laplacian_eq_fderivDivergence_gradient
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) :
    Δ u x = fderivDivergence (∇ u) x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b, fderivDivergence_apply]
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb_eq : b j = EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hfun : (fun y ↦ ∇ u y j) = fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) := by
    ext y
    have hproj : ∇ u y j = ⟪∇ u y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp [PiLp.single_apply]
    rw [hproj, inner_gradient_left]
  rw [hfun, iteratedFDeriv_two_apply, hb_eq, fderiv_clm_apply hf_diff (differentiableAt_const _)]
  simp

/-- Coordinate-free entropy-rate divergence identity on `EuclideanSpace ℝ (Fin d)`:
`\mathrm{div}(\rho F)(x)\,(\log \rho(x) + 1) =`
`\rho(x)\,\mathrm{div}\,F(x) + \mathrm{div}((\rho \log \rho) F)(x)`. -/
theorem fderivDivergence_mul_log_smul
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hρ : DifferentiableAt ℝ ρ x) (hρ_pos : 0 < ρ x)
    (hF : DifferentiableAt ℝ F x) :
    fderivDivergence (fun y ↦ ρ y • F y) x * (Real.log (ρ x) + 1) =
      ρ x * fderivDivergence F x +
        fderivDivergence (fun y ↦ (ρ y * Real.log (ρ y)) • F y) x := by
  have hlog : DifferentiableAt ℝ (fun y ↦ Real.log (ρ y)) x :=
    ((Real.hasDerivAt_log hρ_pos.ne').differentiableAt).comp x hρ
  have hρlog : DifferentiableAt ℝ (fun y ↦ ρ y * Real.log (ρ y)) x := hρ.fun_mul hlog
  have hgrad_mul_log : ∇ (fun y ↦ ρ y * Real.log (ρ y)) x =
      (Real.log (ρ x) + 1) • ∇ ρ x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_smul_left, inner_gradient_left, inner_gradient_left]
    rw [(hρ.hasFDerivAt.fun_mul hlog.hasFDerivAt).fderiv,
      (hρ.hasFDerivAt.log hρ_pos.ne').fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, conj_trivial]
    field_simp [hρ_pos.ne']
    ring
  rw [fderivDivergence_smul hρ hF, fderivDivergence_smul hρlog hF, hgrad_mul_log, inner_smul_left]
  simp only [conj_trivial]
  ring

end DivergenceCalculus

/-! ### 2. Coordinate Boxes and Euclidean Box Divergence Theorem -/

section BoxDivergence

variable {d : ℕ}

/-- Coordinate-aligned closed box `\{x \in \mathbb{R}^d : \forall i,\, a_i \le x_i \le b_i\}`
in `EuclideanSpace ℝ (Fin d)`. -/
def euclidBox (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

/-- Defining formula for `euclidBox`. -/
theorem euclidBox_def (a b : Fin d → ℝ) :
    euclidBox a b = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (b i)} := rfl

/-- Membership characterization for `euclidBox`. -/
@[simp, grind =]
theorem mem_euclidBox_iff {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclidBox a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := by rfl

/-- `euclidBox a b` is measurable. -/
theorem measurableSet_euclidBox (a b : Fin d → ℝ) : MeasurableSet (euclidBox a b) := by
  have heq : euclidBox a b =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Icc (a i) (b i) := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable

/-- `euclidBox a b` equals the preimage of `Set.Icc a b` under the coordinate isomorphism. -/
theorem euclidBox_eq_preimage_Icc (a b : Fin d → ℝ) :
    euclidBox a b = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.Icc a b := by
  ext x
  simp [euclidBox_def, Set.Icc, Pi.le_def, forall_and]

/-- Boundary flux of `F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` across the
oriented faces of `euclidBox a b`. -/
def euclidBoxBoundaryFlux : ∀ {d : ℕ}, (Fin d → ℝ) → (Fin d → ℝ) →
    (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) → ℝ
  | 0, _, _, _ => 0
  | n + 1, a, b, F =>
      ∑ i : Fin (n + 1),
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            F (WithLp.toLp 2 (i.insertNth (b i) y)) i) -
          ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            F (WithLp.toLp 2 (i.insertNth (a i) y)) i)

/-- In dimension `0`, every box boundary flux vanishes. -/
@[simp, grind =]
theorem euclidBoxBoundaryFlux_zero (a b : Fin 0 → ℝ)
    (F : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)) :
    euclidBoxBoundaryFlux a b F = 0 := rfl

/-- In dimension `n + 1`, `euclidBoxBoundaryFlux` expands as the front-minus-back face integral
sum over all `n + 1` coordinate axes. -/
theorem euclidBoxBoundaryFlux_succ {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    euclidBoxBoundaryFlux a b F =
      ∑ i : Fin (n + 1),
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            F (WithLp.toLp 2 (i.insertNth (b i) y)) i) -
          ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            F (WithLp.toLp 2 (i.insertNth (a i) y)) i) := rfl

/-- Divergence theorem on a coordinate box `euclidBox a b` in `EuclideanSpace ℝ (Fin d)` for
every dimension `d : ℕ`, allowing an arbitrary countable exceptional set `s` inside the open box
where `F` need not be differentiable. -/
theorem integral_fderivDivergence_euclidBox {a b : Fin d → ℝ} (hle : a ≤ b)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (s : Set (EuclideanSpace ℝ (Fin d))) (hs : s.Countable)
    (hc : ContinuousOn F (euclidBox a b))
    (hd : ∀ x ∈ euclidBox a b \ s, (∀ i, a i < x i ∧ x i < b i) →
      DifferentiableAt ℝ F x)
    (hi : IntegrableOn (fderivDivergence F) (euclidBox a b) volume) :
    ∫ x in euclidBox a b, fderivDivergence F x = euclidBoxBoundaryFlux a b F := by
  cases d with
  | zero =>
    have heq0 : fderivDivergence F = 0 := by
      ext x
      simp [fderivDivergence_apply]
    simp [heq0, euclidBoxBoundaryFlux_zero]
  | succ n =>
    let e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toContinuousLinearEquiv
    let me : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
      MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
    have hmp : MeasurePreserving me volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm
    let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦ e (F (e.symm u))
    have he_symm : ∀ u, e.symm u = WithLp.toLp 2 u := fun _ ↦ rfl
    have hme_eq : ∀ u, me u = e.symm u := fun _ ↦ rfl
    have hpre : me ⁻¹' euclidBox a b = Set.Icc a b := by
      ext u
      simp [me, Set.Icc, Pi.le_def, forall_and]
    have hfc : ContinuousOn f (Set.Icc a b) := by
      refine e.continuous.comp_continuousOn
        (hc.comp e.symm.continuous.continuousOn fun u hu ↦ ?_)
      rw [he_symm, mem_euclidBox_iff]
      exact fun i ↦ ⟨hu.1 i, hu.2 i⟩
    let f' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
      fun u ↦ ContinuousLinearMap.pi fun j ↦
        (fderiv ℝ (fun y ↦ F y j) (e.symm u)).comp e.symm.toContinuousLinearMap
    have hdiv_eq : ∀ u ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ (e.symm ⁻¹' s),
        HasFDerivAt f (f' u) u := by
      intro u hu
      have hbox : e.symm u ∈ euclidBox a b \ s := by
        refine ⟨?_, hu.2⟩
        rw [mem_euclidBox_iff]
        intro i
        have hi_mem := hu.1 i (Set.mem_univ i)
        simpa [he_symm] using ⟨hi_mem.1.le, hi_mem.2.le⟩
      have hoo : ∀ i, a i < (e.symm u) i ∧ (e.symm u) i < b i := fun i ↦ by
        simpa [he_symm] using hu.1 i (Set.mem_univ i)
      have hFd := hd (e.symm u) hbox hoo
      rw [hasFDerivAt_pi]
      intro j
      let pj : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hFj : HasFDerivAt (fun y ↦ F y j) (fderiv ℝ (fun y ↦ F y j) (e.symm u)) (e.symm u) :=
        (pj.differentiableAt.comp (e.symm u) hFd).hasFDerivAt
      exact hFj.comp u e.symm.hasFDerivAt
    have hdiv_sum : ∀ u : Fin (n + 1) → ℝ,
        (∑ i : Fin (n + 1), f' u (Pi.single i 1) i) = fderivDivergence F (e.symm u) := by
      intro u
      rw [fderivDivergence_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsingle : e.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by
        ext k
        simp [he_symm, PiLp.single_apply]
      simp [f', hsingle]
    have hInt_sum : IntegrableOn (fun u ↦ ∑ i : Fin (n + 1), f' u (Pi.single i 1) i)
        (Set.Icc a b) volume := by
      have hi' : IntegrableOn (fun u ↦ fderivDivergence F (me u)) (Set.Icc a b) volume := by
        rw [← hpre]
        exact (hmp.integrableOn_comp_preimage me.measurableEmbedding).mpr hi
      exact hi'.congr_fun (fun u _ ↦ (hdiv_sum u).symm) measurableSet_Icc
    have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable a b hle f f'
      (e.symm ⁻¹' s) (hs.preimage e.symm.injective) hfc hdiv_eq hInt_sum
    have hvol_eq : ∫ x in euclidBox a b, fderivDivergence F x =
        ∫ u in Set.Icc a b, ∑ i : Fin (n + 1), f' u (Pi.single i 1) i := by
      rw [← hmp.setIntegral_preimage_emb me.measurableEmbedding (fderivDivergence F)
        (euclidBox a b), hpre]
      exact setIntegral_congr_fun measurableSet_Icc fun u _ ↦ (hdiv_sum u).symm
    rw [hvol_eq, hdiv, euclidBoxBoundaryFlux_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl

end BoxDivergence

/-! ### 3. Full-Space Divergence Vanishing and Integration by Parts -/

section FullSpaceDivergence

variable {d : ℕ}

/-- **Sequential full-space divergence vanishing**: if `F : ℝ^d → ℝ^d` is everywhere
differentiable, `fderivDivergence F` is globally integrable, and the symmetric box boundary
flux across `[-R_k, R_k]^d` tends to `0` along a sequence `R_k → ∞`, then
`∫ x, fderivDivergence F x = 0`. -/
theorem integral_fderivDivergence_eq_zero_of_tendsto_box_seq
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : Differentiable ℝ F) (hInt : Integrable (fderivDivergence F) volume)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hflux : Tendsto (fun k ↦ euclidBoxBoundaryFlux (fun _ ↦ -R k) (fun _ ↦ R k) F)
      atTop (𝓝 0)) :
    ∫ x, fderivDivergence F x = 0 := by
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k ↦ (euclidBox (fun _ ↦ -R k) (fun _ ↦ R k)).indicator (fderivDivergence F)
  have hmeas : ∀ k, AEStronglyMeasurable (g k) volume := fun k ↦
    hInt.aestronglyMeasurable.indicator (measurableSet_euclidBox _ _)
  have hbound : ∀ k, ∀ᵐ x ∂volume, ‖g k x‖ ≤ ‖fderivDivergence F x‖ := fun k ↦
    ae_of_all _ fun x ↦ norm_indicator_le_norm_self (fderivDivergence F) x
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun k ↦ g k x) atTop (𝓝 (fderivDivergence F x)) := by
    refine ae_of_all _ fun x ↦ ?_
    have hev : ∀ᶠ k in atTop, g k x = fderivDivergence F x := by
      have hbox : ∀ i : Fin d, ∀ᶠ k in atTop, |x i| ≤ R k := fun i ↦
        (tendsto_atTop.mp hR) |x i|
      filter_upwards [eventually_all.mpr hbox] with k hk
      exact indicator_of_mem (mem_euclidBox_iff.mpr fun i ↦ abs_le.mp (hk i)) _
    exact tendsto_const_nhds.congr' (hev.mono fun _ hk ↦ hk.symm)
  have hdom := tendsto_integral_of_dominated_convergence (fun x ↦ ‖fderivDivergence F x‖) hmeas
    hInt.norm hbound hlim
  have hev_eq : ∀ᶠ k in atTop,
      (∫ x, g k x) = euclidBoxBoundaryFlux (fun _ ↦ -R k) (fun _ ↦ R k) F := by
    filter_upwards [(tendsto_atTop.mp hR) 0] with k hk
    rw [integral_indicator (measurableSet_euclidBox _ _)]
    exact integral_fderivDivergence_euclidBox (fun _ ↦ neg_le_self hk) ∅ countable_empty
      hF.continuous.continuousOn (fun x _ _ ↦ hF x) hInt.integrableOn
  exact tendsto_nhds_unique hdom (hflux.congr' (hev_eq.mono fun _ h ↦ h.symm))

/-- **Full-space divergence vanishing via continuous box flux**: if `F : ℝ^d → ℝ^d` is
everywhere differentiable, `fderivDivergence F` is globally integrable, and the symmetric box
boundary flux across `[-R, R]^d` tends to `0` as `R → ∞`, then
`∫ x, fderivDivergence F x = 0`. -/
theorem integral_fderivDivergence_eq_zero_of_tendsto_box
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : Differentiable ℝ F) (hInt : Integrable (fderivDivergence F) volume)
    (hflux : Tendsto (fun R : ℝ ↦ euclidBoxBoundaryFlux (fun _ ↦ -R) (fun _ ↦ R) F)
      atTop (𝓝 0)) :
    ∫ x, fderivDivergence F x = 0 :=
  integral_fderivDivergence_eq_zero_of_tendsto_box_seq hF hInt
    tendsto_natCast_atTop_atTop (hflux.comp tendsto_natCast_atTop_atTop)

/-- **Full-space divergence vanishing under radial decay**: if `F : ℝ^d → ℝ^d` is everywhere
differentiable with integrable divergence and satisfies `‖F x‖ ≤ M ‖x‖` for `‖x‖ ≥ R₀`, where
`M` is antitone on `[R₀, ∞)` and `R ^ (d - 1) * M R → 0` as `R → ∞`, then
`∫ x, fderivDivergence F x = 0`. -/
theorem integral_fderivDivergence_eq_zero_of_antitone_bound
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : Differentiable ℝ F) (hInt : Integrable (fderivDivergence F) volume)
    {R₀ : ℝ} {M : ℝ → ℝ} (hM : AntitoneOn M (Ici R₀))
    (hbd : ∀ x : EuclideanSpace ℝ (Fin d), R₀ ≤ ‖x‖ → ‖F x‖ ≤ M ‖x‖)
    (hlim : Tendsto (fun R : ℝ ↦ R ^ (d - 1) * M R) atTop (𝓝 0)) :
    ∫ x, fderivDivergence F x = 0 := by
  refine integral_fderivDivergence_eq_zero_of_tendsto_box hF hInt ?_
  cases d with
  | zero =>
    simp [euclidBoxBoundaryFlux_zero]
  | succ n =>
    let C : ℝ := 2 * (n + 1 : ℝ) * (2 : ℝ) ^ n
    have hC_lim : Tendsto (fun R : ℝ ↦ C * (R ^ n * M R)) atTop (𝓝 0) := by
      simpa using hlim.const_mul C
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_lim
      (Eventually.of_forall fun R ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (max R₀ 0)] with R hR
    have hR₀ : R₀ ≤ R := (le_max_left R₀ 0).trans hR
    have hR_nn : 0 ≤ R := (le_max_right R₀ 0).trans hR
    have hface_bound : ∀ (i : Fin (n + 1)) (s : ℝ), |s| = R →
        ‖∫ y in Icc (fun _ : Fin n ↦ -R) (fun _ ↦ R),
            F (WithLp.toLp 2 (i.insertNth s y)) i‖ ≤
          (2 : ℝ) ^ n * (R ^ n * M R) := by
      intro i s hs
      have hpt : ∀ y ∈ Icc (fun _ : Fin n ↦ -R) (fun _ ↦ R),
          ‖F (WithLp.toLp 2 (i.insertNth s y)) i‖ ≤ M R := by
        intro y _
        let z : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (i.insertNth s y)
        have hRz : R ≤ ‖z‖ := by
          have hz_i : ‖z i‖ = R := by
            simp [z, Real.norm_eq_abs, hs]
          exact hz_i ▸ PiLp.norm_apply_le z i
        have hcomp : ‖F z i‖ ≤ ‖F z‖ := PiLp.norm_apply_le (F z) i
        exact hcomp.trans ((hbd z (hR₀.trans hRz)).trans (hM hR₀ (hR₀.trans hRz) hRz))
      have hvol_lt : volume (Icc (fun _ : Fin n ↦ -R) (fun _ ↦ R)) < ⊤ :=
        (isCompact_Icc (a := fun _ : Fin n ↦ -R) (b := fun _ ↦ R)).measure_lt_top
      have hnorm_le := norm_setIntegral_le_of_norm_le_const hvol_lt (fun y hy ↦ hpt y hy)
      have hvol : (volume (Icc (fun _ : Fin n ↦ -R) (fun _ ↦ R))).toReal =
          (2 : ℝ) ^ n * R ^ n := by
        rw [Real.volume_Icc_pi, ENNReal.toReal_prod]
        simp_rw [ENNReal.toReal_ofReal (show 0 ≤ R - -R by linarith)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← mul_pow]
        congr 1
        ring
      calc ‖∫ y in Icc (fun _ : Fin n ↦ -R) (fun _ ↦ R), F (WithLp.toLp 2 (i.insertNth s y)) i‖
          ≤ M R * volume.real (Icc (fun _ : Fin n ↦ -R) (fun _ ↦ R)) := hnorm_le
        _ = (2 : ℝ) ^ n * (R ^ n * M R) := by
            rw [Measure.real_def, hvol]
            ring
    rw [euclidBoxBoundaryFlux_succ]
    calc ‖∑ i : Fin (n + 1),
          ((∫ y in Icc ((fun _ ↦ -R) ∘ i.succAbove) ((fun _ ↦ R) ∘ i.succAbove),
              F (WithLp.toLp 2 (i.insertNth R y)) i) -
            ∫ y in Icc ((fun _ ↦ -R) ∘ i.succAbove) ((fun _ ↦ R) ∘ i.succAbove),
              F (WithLp.toLp 2 (i.insertNth (-R) y)) i)‖
        ≤ ∑ i : Fin (n + 1),
            ‖(∫ y in Icc (fun _ : Fin n ↦ -R) (fun _ ↦ R),
                F (WithLp.toLp 2 (i.insertNth R y)) i) -
              ∫ y in Icc (fun _ : Fin n ↦ -R) (fun _ ↦ R),
                F (WithLp.toLp 2 (i.insertNth (-R) y)) i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (n + 1), (2 : ℝ) * ((2 : ℝ) ^ n * (R ^ n * M R)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 := hface_bound i R (abs_of_nonneg hR_nn)
            have h2 := hface_bound i (-R) (by rw [abs_neg, abs_of_nonneg hR_nn])
            linarith [norm_sub_le
              (∫ y in Icc (fun _ : Fin n ↦ -R) (fun _ ↦ R),
                F (WithLp.toLp 2 (i.insertNth R y)) i)
              (∫ y in Icc (fun _ : Fin n ↦ -R) (fun _ ↦ R),
                F (WithLp.toLp 2 (i.insertNth (-R) y)) i)]
      _ = C * (R ^ n * M R) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]
            push_cast
            ring

/-- **Full-space divergence vanishing under Gaussian decay**: if `F : ℝ^d → ℝ^d` is everywhere
differentiable with integrable divergence and satisfies
`‖F x‖ ≤ C * (1 + ‖x‖) ^ p * Real.exp (-α * ‖x‖ ^ 2)` for some `α > 0`, then
`∫ x, fderivDivergence F x = 0`. -/
theorem integral_fderivDivergence_eq_zero_of_gaussian_bound
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : Differentiable ℝ F) (hInt : Integrable (fderivDivergence F) volume)
    {C α : ℝ} {p : ℕ} (hα : 0 < α)
    (hbd : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖F x‖ ≤ C * (1 + ‖x‖) ^ p * Real.exp (-α * ‖x‖ ^ 2)) :
    ∫ x, fderivDivergence F x = 0 := by
  let C₀ : ℝ := max C 0
  let R₀ : ℝ := max 1 ((p : ℝ) / (2 * α))
  let M : ℝ → ℝ := fun R ↦ C₀ * (1 + R) ^ p * Real.exp (-α * R ^ 2)
  have hM_cd : ContDiff ℝ 1 M :=
    ((contDiff_const.mul ((contDiff_const.add contDiff_id).pow p)).mul
      ((contDiff_const.neg.mul (contDiff_id.pow 2)).exp))
  have hM_anti : AntitoneOn M (Ici R₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici R₀) hM_cd.continuous.continuousOn
      (hM_cd.differentiable one_ne_zero).differentiableOn ?_
    intro r hr
    have hr_gt : R₀ < r := mem_Ioi.mp (interior_Ici (a := R₀) ▸ hr)
    have hr1 : (1 : ℝ) ≤ r := (le_max_left 1 ((p : ℝ) / (2 * α))).trans hr_gt.le
    have hrp : (p : ℝ) ≤ 2 * α * r := by
      have h1 : (p : ℝ) / (2 * α) ≤ r := (le_max_right 1 ((p : ℝ) / (2 * α))).trans hr_gt.le
      exact ((div_le_iff₀ (show 0 < 2 * α by positivity)).mp h1).trans_eq (mul_comm _ _)
    have hp_lin : (p : ℝ) ≤ 2 * α * r * (1 + r) := by
      nlinarith [show (0 : ℝ) ≤ r by linarith, show (0 : ℝ) ≤ α * r by positivity]
    have hd_poly : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p)
        (if p = 0 then 0 else (p : ℝ) * (1 + r) ^ (p - 1)) r := by
      cases p with
      | zero => simp [hasDerivAt_const]
      | succ q =>
        have hd0 := (hasDerivAt_pow (q + 1) (1 + r)).comp r
          ((hasDerivAt_id r).const_add (1 : ℝ))
        exact (hd0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t ^ 2))
        (Real.exp (-α * r ^ 2) * (-2 * α * r)) r := by
      refine ((hasDerivAt_pow 2 r).const_mul (-α)).exp.congr_deriv ?_
      ring
    have hd_M : HasDerivAt M (C₀ * (if p = 0 then 0 else (p : ℝ) * (1 + r) ^ (p - 1)) *
        Real.exp (-α * r ^ 2) +
        C₀ * (1 + r) ^ p * (Real.exp (-α * r ^ 2) * (-2 * α * r))) r :=
      (hd_poly.const_mul C₀).mul hd_exp
    rw [hd_M.deriv]
    have hfactor : C₀ * (if p = 0 then 0 else (p : ℝ) * (1 + r) ^ (p - 1)) *
          Real.exp (-α * r ^ 2) +
          C₀ * (1 + r) ^ p * (Real.exp (-α * r ^ 2) * (-2 * α * r)) =
        C₀ * Real.exp (-α * r ^ 2) *
          ((if p = 0 then 0 else (p : ℝ) * (1 + r) ^ (p - 1)) -
            2 * α * r * (1 + r) ^ p) := by ring
    rw [hfactor]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) ?_
    rw [sub_nonpos]
    cases p with
    | zero =>
      simp only [↓reduceIte, pow_zero, mul_one]
      positivity
    | succ q =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, pow_succ]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 + r by linarith) q,
        show ((q + 1 : ℕ) : ℝ) ≤ 2 * α * r * (1 + r) by exact_mod_cast hp_lin]
  have hbd' : ∀ x : EuclideanSpace ℝ (Fin d), R₀ ≤ ‖x‖ → ‖F x‖ ≤ M ‖x‖ := fun x _ ↦ by
    refine (hbd x).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)) (Real.exp_pos _).le
  have hlim : Tendsto (fun R : ℝ ↦ R ^ (d - 1) * M R) atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun R : ℝ ↦ (C₀ * (2 : ℝ) ^ p) *
        (R ^ (d - 1 + p) * Real.exp (-α * R ^ 2))) atTop (𝓝 0) := by
      have hbase : Tendsto (fun R : ℝ ↦ R ^ (d - 1 + p) * Real.exp (-α * R ^ 2)) atTop (𝓝 0) := by
        have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (d - 1 + p)).comp
          (tendsto_id.const_mul_atTop hα)
        have hle : ∀ᶠ R : ℝ in atTop,
            0 ≤ R ^ (d - 1 + p) * Real.exp (-α * R ^ 2) ∧
              R ^ (d - 1 + p) * Real.exp (-α * R ^ 2) ≤
                ((α)⁻¹ ^ (d - 1 + p)) * ((α * R) ^ (d - 1 + p) * Real.exp (-(α * R))) := by
          filter_upwards [eventually_ge_atTop 1] with R hR
          refine ⟨by positivity, ?_⟩
          have hsq : R ≤ R ^ 2 := by nlinarith
          have hexp : Real.exp (-α * R ^ 2) ≤ Real.exp (-(α * R)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          calc R ^ (d - 1 + p) * Real.exp (-α * R ^ 2)
              ≤ R ^ (d - 1 + p) * Real.exp (-(α * R)) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = ((α⁻¹ * α) * R) ^ (d - 1 + p) * Real.exp (-(α * R)) := by
                rw [inv_mul_cancel₀ hα.ne', one_mul]
            _ = (α)⁻¹ ^ (d - 1 + p) * ((α * R) ^ (d - 1 + p) * Real.exp (-(α * R))) := by
                rw [mul_assoc, mul_pow, mul_assoc]
        have hupper := hcomp.const_mul ((α)⁻¹ ^ (d - 1 + p))
        rw [mul_zero] at hupper
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
          (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)
      simpa using hbase.const_mul (C₀ * (2 : ℝ) ^ p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with R hR
      dsimp only [M]
      have : 0 ≤ C₀ := le_max_right _ _
      positivity
    · filter_upwards [eventually_ge_atTop 1] with R hR
      dsimp only [M]
      have h2R : 1 + R ≤ 2 * R := by linarith
      have hp2 : (1 + R) ^ p ≤ (2 * R) ^ p := pow_le_pow_left₀ (by linarith) h2R p
      calc R ^ (d - 1) * (C₀ * (1 + R) ^ p * Real.exp (-α * R ^ 2))
          ≤ R ^ (d - 1) * (C₀ * (2 * R) ^ p * Real.exp (-α * R ^ 2)) := by
            gcongr
        _ = C₀ * (2 : ℝ) ^ p * (R ^ (d - 1 + p) * Real.exp (-α * R ^ 2)) := by
            rw [mul_pow, pow_add]
            ring
  exact integral_fderivDivergence_eq_zero_of_antitone_bound hF hInt hM_anti hbd' hlim

/-- **Full-space divergence vanishing under compact support** (differentiable field in any
dimension `d : ℕ`). -/
theorem integral_fderivDivergence_eq_zero_of_hasCompactSupport
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : Differentiable ℝ F) (hc : HasCompactSupport F)
    (hInt : Integrable (fderivDivergence F) volume) :
    ∫ x, fderivDivergence F x = 0 := by
  obtain ⟨R, _, hRbd⟩ := hc.isBounded.exists_pos_norm_lt
  refine integral_fderivDivergence_eq_zero_of_tendsto_box hF hInt ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop R] with r hr
  cases d with
  | zero => simp [euclidBoxBoundaryFlux_zero]
  | succ n =>
    symm
    rw [euclidBoxBoundaryFlux_succ]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hzero : ∀ s : ℝ, |s| = r → ∀ y : Fin n → ℝ,
        F (WithLp.toLp 2 (i.insertNth s y)) i = 0 := fun s hs y ↦ by
      let z : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (i.insertNth s y)
      have hz_norm : R ≤ ‖z‖ := by
        have hzi : ‖z i‖ = r := by simp [z, Real.norm_eq_abs, hs]
        exact hr.trans (hzi ▸ PiLp.norm_apply_le z i)
      have hz_supp : z ∉ tsupport F := fun hm ↦ (hRbd z hm).not_ge hz_norm
      have hFz : F z = 0 := image_eq_zero_of_notMem_tsupport hz_supp
      simp [z, hFz]
    simp [hzero r (abs_of_nonneg (by linarith)),
      hzero (-r) (by rw [abs_neg, abs_of_nonneg (by linarith)])]

end FullSpaceDivergence
end MeasureTheory

namespace ContDiff

variable {d : ℕ}

/-- **Full-space divergence vanishing for `C^1` compactly supported vector fields** in any
dimension `d : ℕ`, with automatic integrability of `fderivDivergence F`. -/
theorem integral_fderivDivergence_eq_zero_of_hasCompactSupport
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (fderivDivergence F) volume ∧ ∫ x, fderivDivergence F x = 0 := by
  have hsupp_div : HasCompactSupport (fderivDivergence F) := by
    refine HasCompactSupport.of_support_subset_isCompact hc fun x hx ↦ ?_
    by_contra hx'
    have hzero : fderivDivergence F x = 0 := by
      rw [fderivDivergence_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hts : tsupport (pj ∘ F) ⊆ tsupport F := tsupport_comp_subset (map_zero pj) F
      have hxj : x ∉ tsupport (fun y ↦ F y j) := fun hm ↦ hx' (hts hm)
      simp [fderiv_of_notMem_tsupport ℝ hxj]
    exact absurd hzero (Function.mem_support.mp hx)
  have hInt : Integrable (fderivDivergence F) volume :=
    hF.continuous_fderivDivergence.integrable_of_hasCompactSupport hsupp_div
  exact ⟨hInt, MeasureTheory.integral_fderivDivergence_eq_zero_of_hasCompactSupport
    (hF.differentiable one_ne_zero) hc hInt⟩

end ContDiff

namespace MeasureTheory
section FullSpaceDivergence
variable {d : ℕ}

/-- **Full-space divergence vanishing under `L^1` hypotheses**: if `F : ℝ^d → ℝ^d` is
everywhere differentiable and both `F` and `fderivDivergence F` are globally integrable on
`EuclideanSpace ℝ (Fin d)`, then `∫ x, fderivDivergence F x = 0`. -/
theorem integral_fderivDivergence_eq_zero_of_integrable
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : Differentiable ℝ F) (hF_int : Integrable F volume)
    (hdiv_int : Integrable (fderivDivergence F) volume) :
    ∫ x, fderivDivergence F x = 0 := by
  let ψ : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 - t)
  have hψ_diff : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hψ_one : ∀ {t : ℝ}, t ≤ 1 → ψ t = 1 := fun ht ↦
    Real.smoothTransition.one_of_one_le (by linarith)
  have hψ_zero : ∀ {t : ℝ}, 2 ≤ t → ψ t = 0 := fun ht ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hψ_nonneg : ∀ t, 0 ≤ ψ t := fun t ↦ Real.smoothTransition.nonneg _
  have hψ_le_one : ∀ t, ψ t ≤ 1 := fun t ↦ Real.smoothTransition.le_one _
  have hdψ_supp : ∀ {t : ℝ}, t ∉ Set.Icc (0 : ℝ) 3 → deriv ψ t = 0 := fun {t} ht ↦ by
    rcases not_and_or.mp ht with hlt | hgt
    · have ht1 : t < 1 := lt_of_lt_of_le (not_le.mp hlt) (by norm_num)
      have hev : ψ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
        (eventually_lt_nhds ht1).mono fun _ hs ↦ hψ_one hs.le
      rw [hev.deriv_eq, deriv_const]
    · have ht2 : 2 < t := lt_of_le_of_lt (by norm_num) (not_le.mp hgt)
      have hev : ψ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        (eventually_gt_nhds ht2).mono fun _ hs ↦ hψ_zero hs.le
      rw [hev.deriv_eq, deriv_const]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (hψ_diff.continuous_deriv (by simp)).continuousOn
  have hM_nn : 0 ≤ M := (norm_nonneg (deriv ψ 0)).trans (hM 0 ⟨le_rfl, by norm_num⟩)
  have hM_all : ∀ t : ℝ, ‖deriv ψ t‖ ≤ M := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 3
    · exact hM t ht
    · rw [hdψ_supp ht, norm_zero]
      exact hM_nn
  let R : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hR_pos : ∀ k, 0 < R k := fun k ↦ by positivity
  let φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k x ↦ ψ (‖x‖ ^ 2 / (R k) ^ 2)
  have hφ_cd : ∀ k, ContDiff ℝ ∞ (φ k) := fun k ↦
    hψ_diff.comp ((contDiff_norm_sq ℝ).div_const ((R k) ^ 2))
  have hφ_one : ∀ k x, ‖x‖ ≤ R k → φ k x = 1 := fun k x hx ↦ by
    refine hψ_one ((div_le_one (sq_pos_of_pos (hR_pos k))).mpr ?_)
    exact pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hφ_zero : ∀ k x, 2 * R k ≤ ‖x‖ → φ k x = 0 := fun k x hx ↦ by
    refine hψ_zero ((le_div_iff₀ (sq_pos_of_pos (hR_pos k))).mpr ?_)
    nlinarith [norm_nonneg x, hR_pos k]
  have hφ_bound : ∀ k x, ‖φ k x‖ ≤ 1 := fun k x ↦ by
    rw [Real.norm_of_nonneg (hψ_nonneg _)]
    exact hψ_le_one _
  have hgrad_bound : ∀ k x, ‖∇ (φ k) x‖ ≤ (4 * M) / R k := fun k x ↦ by
    by_cases hstrict : 2 * R k < ‖x‖
    · have hev : φ k =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        ((isOpen_lt continuous_const continuous_norm).eventually_mem hstrict).mono
          fun y hy ↦ hφ_zero k y hy.le
      have hd0 : fderiv ℝ (φ k) x = 0 := by rw [hev.fderiv_eq]; simp
      rw [TauCeti.norm_gradient_eq_norm_fderiv, hd0, norm_zero]
      positivity
    · have hle_2R : ‖x‖ ≤ 2 * R k := not_lt.mp hstrict
      have hdiv_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / (R k) ^ 2)
          (((R k) ^ 2)⁻¹ • (2 • innerSL ℝ x)) x :=
        ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul ((R k) ^ 2)⁻¹).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ div_eq_inv_mul _ _)
      have hcomp : HasFDerivAt (φ k)
          (deriv ψ (‖x‖ ^ 2 / (R k) ^ 2) • ((R k) ^ 2)⁻¹ • (2 • innerSL ℝ x)) x :=
        ((hψ_diff.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x hdiv_sq
      have hinv : ‖((R k) ^ 2)⁻¹‖ = ((R k) ^ 2)⁻¹ :=
        Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))
      have h2inner : ‖(2 : ℕ) • innerSL ℝ x‖ ≤ 2 * (2 * R k) := by
        rw [← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, norm_smul,
          Real.norm_of_nonneg (by positivity), innerSL_apply_norm]
        linarith
      rw [TauCeti.norm_gradient_eq_norm_fderiv, hcomp.fderiv, norm_smul, norm_smul, hinv]
      calc ‖deriv ψ (‖x‖ ^ 2 / (R k) ^ 2)‖ * (((R k) ^ 2)⁻¹ * ‖(2 : ℕ) • innerSL ℝ x‖)
          ≤ M * (((R k) ^ 2)⁻¹ * (2 * (2 * R k))) := by
            gcongr
            exact hM_all _
        _ = (4 * M) / R k := by
            field_simp [(hR_pos k).ne']
            ring
  have hcompact : ∀ k, HasCompactSupport (fun x ↦ φ k x • F x) := fun k ↦ by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R k)) ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [mem_closedBall_zero_iff]
    by_contra! hlt
    exact hx (by simp [hφ_zero k x hlt.le])
  have hstep : ∀ k, ∫ x, φ k x * fderivDivergence F x = -∫ x, ⟪∇ (φ k) x, F x⟫_ℝ := fun k ↦ by
    have hdiff_k : Differentiable ℝ (fun x ↦ φ k x • F x) :=
      ((hφ_cd k).differentiable (by simp)).smul hF
    have hint1 : Integrable (fun x ↦ ⟪∇ (φ k) x, F x⟫_ℝ) volume := by
      refine (hF_int.norm.const_mul ((4 * M) / R k)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact (((hφ_cd k).continuous_gradient (by simp)).inner hF.continuous).aestronglyMeasurable
      · calc ‖⟪∇ (φ k) x, F x⟫_ℝ‖ ≤ ‖∇ (φ k) x‖ * ‖F x‖ := norm_inner_le_norm _ _
          _ ≤ ((4 * M) / R k) * ‖F x‖ :=
              mul_le_mul_of_nonneg_right (hgrad_bound k x) (norm_nonneg _)
    have hint2 : Integrable (fun x ↦ φ k x * fderivDivergence F x) volume := by
      refine hdiv_int.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact ((hφ_cd k).continuous.aestronglyMeasurable.mul hdiv_int.aestronglyMeasurable)
      · calc ‖φ k x * fderivDivergence F x‖ = ‖φ k x‖ * ‖fderivDivergence F x‖ := norm_mul _ _
          _ ≤ 1 * ‖fderivDivergence F x‖ :=
              mul_le_mul_of_nonneg_right (hφ_bound k x) (norm_nonneg _)
          _ = ‖fderivDivergence F x‖ := one_mul _
    have hrew : fderivDivergence (fun y ↦ φ k y • F y) =
        fun x ↦ ⟪∇ (φ k) x, F x⟫_ℝ + φ k x * fderivDivergence F x := funext fun x ↦
      fderivDivergence_smul (((hφ_cd k).differentiable (by simp)) x) (hF x)
    have hzero := integral_fderivDivergence_eq_zero_of_hasCompactSupport hdiff_k (hcompact k)
      (hrew ▸ hint1.add hint2)
    rw [hrew, integral_add hint1 hint2] at hzero
    linarith
  have hLHS : Tendsto (fun k ↦ ∫ x, φ k x * fderivDivergence F x) atTop
      (𝓝 (∫ x, fderivDivergence F x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖fderivDivergence F x‖)
      (fun k ↦ ((hφ_cd k).continuous.aestronglyMeasurable.mul hdiv_int.aestronglyMeasurable))
      hdiv_int.norm
      (fun k ↦ ae_of_all _ fun x ↦ by
        calc ‖φ k x * fderivDivergence F x‖ = ‖φ k x‖ * ‖fderivDivergence F x‖ := norm_mul _ _
          _ ≤ 1 * ‖fderivDivergence F x‖ :=
              mul_le_mul_of_nonneg_right (hφ_bound k x) (norm_nonneg _)
          _ = ‖fderivDivergence F x‖ := one_mul _)
      (ae_of_all _ fun x ↦ ?_)
    have hev : ∀ᶠ k in atTop, φ k x * fderivDivergence F x = fderivDivergence F x := by
      have hR_lim : Tendsto R atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      filter_upwards [(tendsto_atTop.mp hR_lim) ‖x‖] with k hk
      rw [hφ_one k x hk, one_mul]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hRHS : Tendsto (fun k ↦ -∫ x, ⟪∇ (φ k) x, F x⟫_ℝ) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun k ↦ ‖∫ x, ⟪∇ (φ k) x, F x⟫_ℝ‖) atTop (𝓝 0) := by
      have hupper : Tendsto (fun k ↦ ((4 * M) / R k) * ∫ x, ‖F x‖) atTop (𝓝 0) := by
        have hdiv : Tendsto (fun k : ℕ ↦ (4 * M) / R k) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using hdiv.mul_const (∫ x, ‖F x‖)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ ?_)
      calc ‖∫ x, ⟪∇ (φ k) x, F x⟫_ℝ‖ ≤ ∫ x, ‖⟪∇ (φ k) x, F x⟫_ℝ‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ((4 * M) / R k) * ‖F x‖ := by
            refine integral_mono ?_ (hF_int.norm.const_mul _) fun x ↦
              (norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hgrad_bound k x) (norm_nonneg _))
            refine (hF_int.norm.const_mul ((4 * M) / R k)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
            · exact ((((hφ_cd k).continuous_gradient (by simp)).inner
                hF.continuous).norm).aestronglyMeasurable
            · simp only [norm_norm]
              exact (norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hgrad_bound k x) (norm_nonneg _))
        _ = ((4 * M) / R k) * ∫ x, ‖F x‖ := integral_const_mul _ _
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm).neg
  exact tendsto_nhds_unique (hLHS.congr fun k ↦ hstep k) hRHS

/-- **Full-space Euclidean integration by parts (box-flux limit form)**: if `ρ : ℝ^d → ℝ` and
`F : ℝ^d → ℝ^d` are everywhere differentiable, the symmetric box flux of `ρ • F` vanishes as
`R → ∞`, and both `⟪∇ ρ, F⟫` and `ρ * fderivDivergence F` are integrable, then
`∫ x, ρ x * fderivDivergence F x = -∫ x, ⟪∇ ρ x, F x⟫_ℝ`. -/
theorem integral_mul_fderivDivergence_eq_neg_integral_inner_gradient
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ : Differentiable ℝ ρ) (hF : Differentiable ℝ F)
    (hgrad_int : Integrable (fun x ↦ ⟪∇ ρ x, F x⟫_ℝ) volume)
    (hdiv_int : Integrable (fun x ↦ ρ x * fderivDivergence F x) volume)
    (hflux : Tendsto (fun R : ℝ ↦
      euclidBoxBoundaryFlux (fun _ ↦ -R) (fun _ ↦ R) (fun x ↦ ρ x • F x)) atTop (𝓝 0)) :
    ∫ x, ρ x * fderivDivergence F x = -∫ x, ⟪∇ ρ x, F x⟫_ℝ := by
  have hprod : fderivDivergence (ρ • F) =
      fun x ↦ ⟪∇ ρ x, F x⟫_ℝ + ρ x * fderivDivergence F x := funext fun x ↦
    fderivDivergence_smul (hρ x) (hF x)
  have hzero := integral_fderivDivergence_eq_zero_of_tendsto_box (hρ.smul hF)
    (hprod ▸ hgrad_int.add hdiv_int) hflux
  rw [hprod, integral_add hgrad_int hdiv_int] at hzero
  linarith

/-- **Full-space Euclidean integration by parts (`L^1`-field form)**: if `ρ` and `F` are
everywhere differentiable and `ρ • F`, `⟪∇ ρ, F⟫`, and `ρ * fderivDivergence F` are all globally
integrable on `EuclideanSpace ℝ (Fin d)`, then
`∫ x, ρ x * fderivDivergence F x = -∫ x, ⟪∇ ρ x, F x⟫_ℝ`. -/
theorem integral_mul_fderivDivergence_eq_neg_integral_inner_gradient_of_integrable
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ : Differentiable ℝ ρ) (hF : Differentiable ℝ F)
    (hρF_int : Integrable (fun x ↦ ρ x • F x) volume)
    (hgrad_int : Integrable (fun x ↦ ⟪∇ ρ x, F x⟫_ℝ) volume)
    (hdiv_int : Integrable (fun x ↦ ρ x * fderivDivergence F x) volume) :
    ∫ x, ρ x * fderivDivergence F x = -∫ x, ⟪∇ ρ x, F x⟫_ℝ := by
  have hprod : fderivDivergence (ρ • F) =
      fun x ↦ ⟪∇ ρ x, F x⟫_ℝ + ρ x * fderivDivergence F x := funext fun x ↦
    fderivDivergence_smul (hρ x) (hF x)
  have hzero := integral_fderivDivergence_eq_zero_of_integrable (hρ.smul hF) hρF_int
    (hprod ▸ hgrad_int.add hdiv_int)
  rw [hprod, integral_add hgrad_int hdiv_int] at hzero
  linarith

/-- **Logarithmic-score integration by parts on `EuclideanSpace ℝ (Fin d)`**: for a positive
differentiable density `ρ` and differentiable field `F` with `ρ • F`, `⟪∇ ρ, F⟫`, and
`ρ * fderivDivergence F` globally integrable,
`∫ x, ρ x * fderivDivergence F x = -∫ x, ρ x * ⟪∇ (fun y ↦ Real.log (ρ y)) x, F x⟫_ℝ`. -/
theorem integral_mul_fderivDivergence_eq_neg_integral_inner_gradient_log
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ : Differentiable ℝ ρ) (hρ_pos : ∀ x, 0 < ρ x) (hF : Differentiable ℝ F)
    (hρF_int : Integrable (fun x ↦ ρ x • F x) volume)
    (hgrad_int : Integrable (fun x ↦ ⟪∇ ρ x, F x⟫_ℝ) volume)
    (hdiv_int : Integrable (fun x ↦ ρ x * fderivDivergence F x) volume) :
    ∫ x, ρ x * fderivDivergence F x =
      -∫ x, ρ x * ⟪∇ (fun y ↦ Real.log (ρ y)) x, F x⟫_ℝ := by
  have hibp := integral_mul_fderivDivergence_eq_neg_integral_inner_gradient_of_integrable
    hρ hF hρF_int hgrad_int hdiv_int
  have hlog : ∀ x, ρ x * ⟪∇ (fun y ↦ Real.log (ρ y)) x, F x⟫_ℝ = ⟪∇ ρ x, F x⟫_ℝ := fun x ↦ by
    rw [inner_gradient_left, inner_gradient_left]
    rw [((hρ x).hasFDerivAt.log (hρ_pos x).ne').fderiv, smul_apply, smul_eq_mul]
    field_simp [(hρ_pos x).ne']
  rw [hibp]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ (hlog x).symm)

end FullSpaceDivergence

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Positive Gaussian IBP witness**: for `t > 0` and the heat kernel `K_t = TauCeti.heatKernel t`
on `EuclideanSpace ℝ (Fin d)`, integrating against the divergence of the identity vector field
`F x = x` yields
`∫ x, K_t(x) * div(x) = -∫ x, K_t(x) * ⟪∇ (log K_t)(x), x⟫ = d`. -/
theorem integral_heatKernel_mul_fderivDivergence_id (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel t x * fderivDivergence (fun y ↦ y) x =
      -∫ x : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel t x *
        ⟪∇ (fun y ↦ Real.log (TauCeti.heatKernel t y)) x, x⟫_ℝ ∧
    ∫ x : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel t x * fderivDivergence (fun y ↦ y) x =
      (d : ℝ) := by
  let K : EuclideanSpace ℝ (Fin d) → ℝ := TauCeti.heatKernel t
  have hK_cd : ContDiff ℝ ∞ K := TauCeti.contDiff_heatKernel t
  have hK_diff : Differentiable ℝ K := hK_cd.differentiable (by simp)
  have hK_pos : ∀ x, 0 < K x := TauCeti.heatKernel_pos ht
  have hK_int : Integrable K volume := TauCeti.integrable_heatKernel ht
  have hc_K : ∀ x : EuclideanSpace ℝ (Fin d),
      K x = (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t)) := fun x ↦ by
    simp [K, TauCeti.heatKernel_apply]
  have hgradK : ∀ x : EuclideanSpace ℝ (Fin d),
      ∇ K x = (-(2 * t)⁻¹ * K x) • x := fun x ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, inner_smul_left, conj_trivial]
    have hexp : K = fun y ↦ (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * t)) :=
      funext hc_K
    have harg : ∀ y : EuclideanSpace ℝ (Fin d), -‖y‖ ^ 2 / (4 * t) = -(4 * t)⁻¹ * ‖y‖ ^ 2 :=
      fun y ↦ by ring
    have hd : HasFDerivAt K
        ((4 * π * t) ^ (-(d : ℝ) / 2) •
          (Real.exp (-‖x‖ ^ 2 / (4 * t)) • ((-(4 * t)⁻¹) • (2 • innerSL ℝ x)))) x := by
      rw [hexp]
      simp_rw [harg]
      exact (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(4 * t)⁻¹)).exp).const_mul _
    rw [hd.fderiv]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, hc_K x]
    field_simp [ht.ne']
    ring
  have hdiv_val :
      ∫ x : EuclideanSpace ℝ (Fin d), K x * fderivDivergence (fun y ↦ y) x = (d : ℝ) := by
    simp only [K, fderivDivergence_id, integral_mul_const, TauCeti.integral_heatKernel ht, one_mul]
  let K2 : EuclideanSpace ℝ (Fin d) → ℝ := TauCeti.heatKernel (2 * t)
  have hK2_int : Integrable K2 volume := TauCeti.integrable_heatKernel (by positivity)
  let c1 : ℝ := (4 * π * t) ^ (-(d : ℝ) / 2)
  let c2 : ℝ := (4 * π * (2 * t)) ^ (-(d : ℝ) / 2)
  let C2 : ℝ := 8 * t * (c1 / c2)
  have hC2_pos : 0 < C2 := by positivity
  have hc_K2 : ∀ x : EuclideanSpace ℝ (Fin d),
      K2 x = c2 * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t))) := fun x ↦ by
    simp [K2, c2, TauCeti.heatKernel_apply]
  have hsq_dom : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 * K x ≤ C2 * K2 x := fun x ↦ by
    have hsplit : Real.exp (-‖x‖ ^ 2 / (4 * t)) =
        Real.exp (-‖x‖ ^ 2 / (8 * t)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_bound : ‖x‖ ^ 2 / (8 * t) * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ 1 := by
      have hlin : ‖x‖ ^ 2 / (8 * t) ≤ Real.exp (‖x‖ ^ 2 / (8 * t)) :=
        le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
      calc ‖x‖ ^ 2 / (8 * t) * Real.exp (-‖x‖ ^ 2 / (8 * t))
          ≤ Real.exp (‖x‖ ^ 2 / (8 * t)) * Real.exp (-‖x‖ ^ 2 / (8 * t)) :=
            mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
        _ = 1 := by
            rw [← Real.exp_add, show ‖x‖ ^ 2 / (8 * t) + -‖x‖ ^ 2 / (8 * t) = 0 by ring,
              Real.exp_zero]
    have hmul : ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2 / (4 * t)) ≤
        (8 * t) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t))) := by
      calc ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2 / (4 * t))
          = (8 * t) * (‖x‖ ^ 2 / (8 * t) * Real.exp (-‖x‖ ^ 2 / (8 * t))) *
              Real.exp (-‖x‖ ^ 2 / (4 * (2 * t))) := by
            rw [hsplit]
            field_simp [ht.ne']
        _ ≤ (8 * t) * 1 * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t))) := by
            gcongr
        _ = (8 * t) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t))) := by ring
    have hc2_ne : c2 ≠ 0 := by positivity
    calc ‖x‖ ^ 2 * K x = c1 * (‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2 / (4 * t))) := by
          rw [hc_K x]
          simp only [c1]
          ring
      _ ≤ c1 * ((8 * t) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t)))) := by gcongr
      _ = C2 * K2 x := by
          rw [hc_K2 x]
          simp only [C2]
          field_simp [hc2_ne]
  have hK_id_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ K x • x) volume := by
    refine (hK_int.add (hK2_int.const_mul C2)).mono'
      ((hK_diff.continuous.smul continuous_id).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have hnorm1 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    calc ‖K x • x‖ = K x * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (hK_pos x).le]
      _ ≤ K x * (1 + ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm1 (hK_pos x).le
      _ = K x + ‖x‖ ^ 2 * K x := by ring
      _ ≤ K x + C2 * K2 x := add_le_add le_rfl (hsq_dom x)
  have hgrad_id_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪∇ K x, x⟫_ℝ) volume := by
    refine (hK2_int.const_mul ((2 * t)⁻¹ * C2)).mono'
      (((hK_cd.continuous_gradient (by simp)).inner continuous_id).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [hgradK x, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
      show -(2 * t)⁻¹ * K x * ‖x‖ ^ 2 = -((2 * t)⁻¹ * (‖x‖ ^ 2 * K x)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hK_pos x).le))]
    exact (mul_le_mul_of_nonneg_left (hsq_dom x)
      (show 0 ≤ (2 * t)⁻¹ by positivity)).trans_eq (mul_assoc _ _ _).symm
  have hdiv_id_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ K x * fderivDivergence (fun y ↦ y) x) volume := by
    simpa only [fderivDivergence_id] using hK_int.mul_const (d : ℝ)
  exact ⟨integral_mul_fderivDivergence_eq_neg_integral_inner_gradient_log hK_diff hK_pos
    differentiable_id hK_id_int hgrad_id_int hdiv_id_int, hdiv_val⟩

/-- **Sharpness counterexample 1 (`fderivDivergence F ∉ L^1`)**: on `EuclideanSpace ℝ (Fin 1)`,
the identity field `F x = x` has constant unit divergence `1`, which fails global integrability. -/
theorem not_integrable_fderivDivergence_id_fin1 :
    ¬ Integrable (fderivDivergence (fun y : EuclideanSpace ℝ (Fin 1) ↦ y)) volume := by
  have heq : fderivDivergence (fun y : EuclideanSpace ℝ (Fin 1) ↦ y) = fun _ ↦ (1 : ℝ) := by
    ext y
    simp
  rw [heq]
  let me : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hmp : MeasurePreserving me volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
      ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm _)
  intro hInt
  have hIntR : Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume :=
    (hmp.integrable_comp_emb me.measurableEmbedding (g := fun _ ↦ (1 : ℝ))).mpr hInt
  rcases integrable_const_iff.mp hIntR with h0 | hfin
  · exact one_ne_zero h0
  · have htop : (volume (Set.univ : Set ℝ)) < ⊤ := hfin.measure_univ_lt_top
    simp at htop

/-- **Sharpness counterexample 2 (vanishing flux / `F ∈ L^1` sharpness)**: on
`EuclideanSpace ℝ (Fin 1)`, the smooth uniformly bounded field
`F x = (Real.arctan (x 0)) • EuclideanSpace.single 0 (1 : ℝ)` has globally integrable divergence
`x ↦ (1 + (x 0) ^ 2)⁻¹`, yet `∫ x, fderivDivergence F x = π ≠ 0` because its symmetric box
boundary flux tends to `π` rather than `0` (and `F` is not globally integrable). -/
theorem bounded_arctan_field_divergence_ne_zero :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (Real.arctan (x 0)) • EuclideanSpace.single 0 (1 : ℝ)
    ContDiff ℝ ∞ F ∧ (∀ x, ‖F x‖ ≤ π / 2) ∧
      Integrable (fderivDivergence F) volume ∧
      Tendsto (fun R : ℝ ↦ euclidBoxBoundaryFlux (fun _ ↦ -R) (fun _ ↦ R) F) atTop (𝓝 π) ∧
      ∫ x, fderivDivergence F x = π ∧
      ∫ x, fderivDivergence F x ≠ 0 := by
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ (Real.arctan (x 0)) • EuclideanSpace.single 0 (1 : ℝ)
  let pj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hpj_cd : ContDiff ℝ ∞ pj := pj.contDiff
  have hF_cd : ContDiff ℝ ∞ F :=
    ((Real.contDiff_arctan (n := ∞)).comp hpj_cd).smul (contDiff_const (n := ∞))
  have hF_bd : ∀ x, ‖F x‖ ≤ π / 2 := fun x ↦ by
    have hsingle : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
      simp [PiLp.norm_single]
    rw [norm_smul, hsingle, mul_one, Real.norm_eq_abs]
    exact abs_le.mpr
      ⟨(Real.neg_pi_div_two_lt_arctan (x 0)).le, (Real.arctan_lt_pi_div_two (x 0)).le⟩
  have hdiv_eq : fderivDivergence F = fun x ↦ (1 + (x 0) ^ 2)⁻¹ := by
    ext x
    rw [fderivDivergence_apply, Fin.sum_univ_one]
    have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ F y 0) = Real.arctan ∘ pj := by
      ext y
      simp [F, pj]
    have hd : HasFDerivAt (Real.arctan ∘ pj) ((1 + (x 0) ^ 2)⁻¹ • pj) x :=
      (Real.hasDerivAt_arctan' (x 0)).comp_hasFDerivAt x pj.hasFDerivAt
    rw [hfun, hd.fderiv, smul_apply, smul_eq_mul]
    simp [pj]
  let me : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hmp : MeasurePreserving me volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
      ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm _)
  have hme_apply : ∀ t : ℝ, (me t) 0 = t := fun _ ↦ rfl
  have hdiv_int : Integrable (fderivDivergence F) volume := by
    rw [hdiv_eq]
    rw [← hmp.integrable_comp_emb me.measurableEmbedding
      (g := fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 + (x 0) ^ 2)⁻¹)]
    exact integrable_inv_one_add_sq.congr (ae_of_all _ fun t ↦ by simp [hme_apply])
  have hdiv_int_val : ∫ x, fderivDivergence F x = π := by
    rw [hdiv_eq, ← hmp.integral_comp me.measurableEmbedding]
    simpa only [Function.comp_def, hme_apply] using integral_univ_inv_one_add_sq
  have hflux_eq : ∀ R : ℝ,
      euclidBoxBoundaryFlux (fun _ ↦ -R) (fun _ ↦ R) F = 2 * Real.arctan R := fun R ↦ by
    rw [euclidBoxBoundaryFlux_succ, Fin.sum_univ_one]
    have hface : ∀ s : ℝ,
        (∫ y in Set.Icc ((fun _ ↦ -R) ∘ (0 : Fin 1).succAbove)
            ((fun _ ↦ R) ∘ (0 : Fin 1).succAbove),
          F (WithLp.toLp 2 ((0 : Fin 1).insertNth s y)) 0) = Real.arctan s := fun s ↦ by
      have hconst : ∀ y : Fin 0 → ℝ,
          F (WithLp.toLp 2 ((0 : Fin 1).insertNth s y)) 0 = Real.arctan s := fun y ↦ by
        simp [F]
      simp_rw [hconst, setIntegral_const, smul_eq_mul]
      have hvol : volume.real
          (Set.Icc ((fun _ ↦ -R) ∘ (0 : Fin 1).succAbove)
            ((fun _ ↦ R) ∘ (0 : Fin 1).succAbove)) = 1 := by
        rw [Measure.real_def, Real.volume_Icc_pi, Finset.prod_eq_one (by simp), ENNReal.toReal_one]
      rw [hvol, one_mul]
    rw [hface R, hface (-R), Real.arctan_neg]
    ring
  have hflux : Tendsto (fun R : ℝ ↦ euclidBoxBoundaryFlux (fun _ ↦ -R) (fun _ ↦ R) F)
      atTop (𝓝 π) := by
    simp_rw [hflux_eq]
    have htend : Tendsto (fun R : ℝ ↦ 2 * Real.arctan R) atTop (𝓝 (2 * (π / 2))) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2
    simpa only [show 2 * (π / 2) = π by ring] using htend
  exact ⟨hF_cd, hF_bd, hdiv_int, hflux, hdiv_int_val, hdiv_int_val ▸ Real.pi_ne_zero⟩

end Witnesses

end MeasureTheory

end
