module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Classical and Strong Second-Order Non-Divergence Operators

This module defines classical (`TauCeti.PDE.nonDivergenceOp`) and strong Sobolev
(`TauCeti.PDE.strongNonDivergenceOp`) second-order linear partial differential operators in
non-divergence form on `ℝⁿ`, establishes their pointwise algebraic properties and Euclidean
Laplacian specialization, and proves almost-everywhere compatibility between strong `W^{2,p}(Ω, μ)`
and classical `C²(Ω)` evaluations.

## Main declarations

* `TauCeti.PDE.nonDivergenceOp`: classical second-order operator
  `∑ᵢ ∑ⱼ aᵢⱼ(x) D²u(x)(eᵢ, eⱼ) + Du(x)(b(x)) + c(x) u(x)`.
* `TauCeti.PDE.strongNonDivergenceOp`: strong `W^{2,p}(Ω, μ)` non-divergence operator built from
  `Wkp.iteratedGradient 1 u`, `Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)`, and `Wkp.value 2 u`.
* `TauCeti.PDE.nonDivergenceOp_one_zero_zero_eq_laplacian`: identity `ℒ_{1,0,0} u = Δ u`.
* `TauCeti.PDE.nonDivergenceOp_one_zero_zero_half_norm_sq`: explicit evaluation
  `ℒ_{1,0,0} ((1 / 2) ‖·‖²) = n` on `ℝⁿ`.
* `TauCeti.PDE.strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn`: almost-everywhere
  agreement of strong and classical operators when `u ∈ W^{2,p}(Ω, μ)` has a `C²(Ω)`
  representative.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open InnerProductSpace Laplacian MeasureTheory Module TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

/-! ### Classical and strong non-divergence operators -/

section Operators

variable {n : ℕ}

/-- Classical second-order linear partial differential operator in non-divergence form on `ℝⁿ`,
`(ℒ_{a,b,c} u)(x) = ∑ᵢ ∑ⱼ aᵢⱼ(x) D²u(x)(eᵢ, eⱼ) + Du(x)(b(x)) + c(x) u(x)`. -/
def nonDivergenceOp (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, ∑ j, a x i j *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
    fderiv ℝ u x (b x) + c x * u x

/-- Function-level unfolding equation for `TauCeti.PDE.nonDivergenceOp`. -/
theorem nonDivergenceOp_def (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    nonDivergenceOp a b c u = fun x ↦
      ∑ i, ∑ j, a x i j *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ u x (b x) + c x * u x := by
  ext x
  rw [nonDivergenceOp]

/-- Pointwise evaluation of `TauCeti.PDE.nonDivergenceOp`. -/
@[simp, grind =]
theorem nonDivergenceOp_apply (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp a b c u x =
      ∑ i, ∑ j, a x i j *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ u x (b x) + c x * u x := by
  rw [nonDivergenceOp]

/-- Evaluating `nonDivergenceOp` on the zero function yields zero everywhere. -/
theorem nonDivergenceOp_zero (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp a b c 0 x = 0 := by
  have hd1 : fderiv ℝ (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 :=
    funext fun _ ↦ fderiv_const_apply 0
  have hd2 : fderiv ℝ (fderiv ℝ (0 : EuclideanSpace ℝ (Fin n) → ℝ)) x = 0 := by
    rw [hd1]
    exact fderiv_const_apply 0
  rw [nonDivergenceOp_apply, hd2]
  simp [hd1]

/-- Evaluating `nonDivergenceOp` on a constant function `k` leaves only the zeroth-order term
`c(x) k`. -/
theorem nonDivergenceOp_const (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp a b c (fun _ ↦ k) x = c x * k := by
  have hd1 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ k) = 0 :=
    funext fun _ ↦ fderiv_const_apply k
  have hd2 : fderiv ℝ (fderiv ℝ fun _ : EuclideanSpace ℝ (Fin n) ↦ k) x = 0 := by
    rw [hd1]
    exact fderiv_const_apply 0
  rw [nonDivergenceOp_apply, hd2]
  simp [hd1]

/-- `nonDivergenceOp` commutes with negation without regularity hypotheses. -/
theorem nonDivergenceOp_neg (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp a b c (-u) x = -nonDivergenceOp a b c u x := by
  have hd1 : fderiv ℝ (-u) = -fderiv ℝ u := funext fun _ ↦ fderiv_neg
  rw [nonDivergenceOp_apply, nonDivergenceOp_apply, hd1, fderiv_neg]
  simp only [Pi.neg_apply, neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Strong second-order linear partial differential operator in non-divergence form on
`W^{2,p}(Ω, μ)`, pairing `a` with the weak Hessian `Wkp.iteratedGradient 1 u`, `b` with the weak
gradient `Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)`, and `c` with `Wkp.value 2 u`. -/
def strongNonDivergenceOp {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (u : Wkp mu Omega p 2)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ +
    ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x

/-- Function-level unfolding equation for `TauCeti.PDE.strongNonDivergenceOp`. -/
theorem strongNonDivergenceOp_def {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (u : Wkp mu Omega p 2) :
    strongNonDivergenceOp a b c u = fun x ↦
      ∑ i, ∑ j, a x i j *
          ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ +
        ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x := by
  ext x
  rw [strongNonDivergenceOp]

/-- Pointwise evaluation of `TauCeti.PDE.strongNonDivergenceOp`. -/
@[simp, grind =]
theorem strongNonDivergenceOp_apply {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (u : Wkp mu Omega p 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    strongNonDivergenceOp a b c u x =
      ∑ i, ∑ j, a x i j *
          ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ +
        ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x := by
  rw [strongNonDivergenceOp]

/-! ### Pointwise linearity and classical–strong compatibility -/

/-- Pointwise additivity of `nonDivergenceOp` at points where both functions are `C²`. -/
theorem nonDivergenceOp_add (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x) :
    nonDivergenceOp a b c (u + w) x =
      nonDivergenceOp a b c u x + nonDivergenceOp a b c w x := by
  have h2 : fderiv ℝ (fderiv ℝ (u + w)) x =
      fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ w) x := by
    ext v₁ v₂
    simpa [iteratedFDeriv_two_apply] using
      congrArg (· ![v₁, v₂]) (iteratedFDeriv_add_apply hu hw)
  rw [nonDivergenceOp_apply, nonDivergenceOp_apply, nonDivergenceOp_apply, h2,
    fderiv_add (hu.differentiableAt two_ne_zero) (hw.differentiableAt two_ne_zero)]
  simp only [Pi.add_apply, add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Pointwise scalar homogeneity of `nonDivergenceOp`. -/
theorem nonDivergenceOp_smul (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp a b c (r • u) x = r * nonDivergenceOp a b c u x := by
  rw [nonDivergenceOp_apply, nonDivergenceOp_apply, fderiv_fderiv_const_smul,
    fderiv_const_smul_field]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  rw [mul_add, mul_add, Finset.mul_sum]
  have hsum : ∑ i, ∑ j, a x i j * (r * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      ∑ i, r * ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  ring

/-- Pointwise subtractivity of `nonDivergenceOp` at points where both functions are `C²`. -/
theorem nonDivergenceOp_sub (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x) :
    nonDivergenceOp a b c (u - w) x =
      nonDivergenceOp a b c u x - nonDivergenceOp a b c w x := by
  have hneg : ContDiffAt ℝ 2 (-w) x := hw.neg
  rw [sub_eq_add_neg, nonDivergenceOp_add a b c hu hneg, nonDivergenceOp_neg, ← sub_eq_add_neg]

/-- With principal matrix `a = 1` and vanishing lower-order coefficients, `nonDivergenceOp` is the
Euclidean Laplacian `Δ`. -/
theorem nonDivergenceOp_one_zero_zero_eq_laplacian
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp (fun _ ↦ 1) 0 0 u x = Δ u x := by
  rw [nonDivergenceOp_apply,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin n) ℝ)) x]
  simp [Matrix.one_apply, iteratedFDeriv_two_apply]

/-- Classical–strong compatibility: if `u ∈ W^{2,p}(Ω, μ)` agrees `μ`-almost everywhere on `Ω`
with a classical `C²(Ω)` function `w`, then `strongNonDivergenceOp a b c u` agrees `μ`-almost
everywhere on `Ω` with `nonDivergenceOp a b c w`. -/
theorem strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (u : Wkp mu Omega p 2)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiffOn ℝ 2 w Omega)
    (huw : (Wkp.value 2 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[mu.restrict Omega] w) :
    strongNonDivergenceOp a b c u =ᵐ[mu.restrict Omega] nonDivergenceOp a b c w := by
  have huw1 : (Wkp.value 1 (Wkp.lowerOrder 1 u) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[mu.restrict Omega] w := by
    simpa only [Wkp.value_succ] using huw
  have hG := Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (Wkp.lowerOrder 1 u)
    (hw.of_le (by norm_num)) huw1
  have hH := Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 u hw huw
  filter_upwards [huw, hG, hH] with x hvx hGx hHx
  rw [strongNonDivergenceOp_apply, nonDivergenceOp_apply, hvx, hGx, hHx,
    iteratedGradientChain_zero, inner_gradient_right, conj_trivial,
    iteratedGradientChain_succ, iteratedGradientChain_zero, fderiv_gradient]
  have hsum : ∑ i, ∑ j, a x i j *
      ⟪hessianOperator w x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ w) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_hessianOperator_left]
  rw [hsum]

/-- Evaluating `strongNonDivergenceOp` on `0 : Wkp mu Omega p 2` yields `0` `μ`-almost everywhere
on `Ω`. -/
theorem strongNonDivergenceOp_zero_ae
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) :
    strongNonDivergenceOp a b c (0 : Wkp mu Omega p 2) =ᵐ[mu.restrict Omega] 0 := by
  have hv0 : (Wkp.value 2 (0 : Wkp mu Omega p 2) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[mu.restrict Omega] (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [← Wkp.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ p (mu.restrict Omega)
  filter_upwards [strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn a b c 0
    (w := fun _ ↦ 0) contDiffOn_const hv0] with x hx
  rw [hx, nonDivergenceOp_const, mul_zero, Pi.zero_apply]

/-- If `u ∈ W^{2,p}(Ω, μ)` has constant representative `k` almost everywhere on `Ω`, then
`strongNonDivergenceOp a b c u` equals `x ↦ c x * k` almost everywhere on `Ω`. -/
theorem strongNonDivergenceOp_ae_eq_mul_of_value_ae_eq_const
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (u : Wkp mu Omega p 2) (k : ℝ)
    (huk : (Wkp.value 2 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[mu.restrict Omega] fun _ ↦ k) :
    strongNonDivergenceOp a b c u =ᵐ[mu.restrict Omega] fun x ↦ c x * k := by
  filter_upwards [strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn a b c u
    contDiffOn_const huk] with x hx
  rw [hx, nonDivergenceOp_const]

/-- `strongNonDivergenceOp` commutes with negation almost everywhere on `Ω`. -/
theorem strongNonDivergenceOp_neg_ae
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (u : Wkp mu Omega p 2) :
    strongNonDivergenceOp a b c (-u) =ᵐ[mu.restrict Omega] -strongNonDivergenceOp a b c u := by
  have hv : Wkp.value 2 (-u) = -Wkp.value 2 u := by
    rw [← Wkp.valueL_apply, map_neg, Wkp.valueL_apply]
  have hg : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (-u)) =
      -Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
    rw [← Wkp.lowerOrderL_apply, map_neg, ← Wkp.iteratedGradientL_apply, map_neg,
      Wkp.lowerOrderL_apply, Wkp.iteratedGradientL_apply]
  have hh : Wkp.iteratedGradient 1 (-u) = -Wkp.iteratedGradient 1 u := by
    rw [← Wkp.iteratedGradientL_apply, map_neg, Wkp.iteratedGradientL_apply]
  filter_upwards [Lp.coeFn_neg (Wkp.value 2 u),
    Lp.coeFn_neg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)),
    Lp.coeFn_neg (Wkp.iteratedGradient 1 u)] with x hxv hxg hxh
  rw [strongNonDivergenceOp_apply, Pi.neg_apply, strongNonDivergenceOp_apply, hv, hg, hh,
    hxv, hxg, hxh]
  simp only [Pi.neg_apply, neg_apply, inner_neg_left, inner_neg_right,
    mul_neg, Finset.sum_neg_distrib]
  ring


/-- On `ℝⁿ`, the smooth quadratic `q(x) = (1 / 2) ‖x‖²` satisfies
`nonDivergenceOp (fun _ ↦ 1) 0 0 q x = n` at every point `x`. -/
theorem nonDivergenceOp_one_zero_zero_half_norm_sq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp (fun _ ↦ 1) 0 0 (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x =
      n := by
  have hsmul : (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) =
      (1 / 2 : ℝ) • fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 := rfl
  rw [hsmul, nonDivergenceOp_smul, nonDivergenceOp_one_zero_zero_eq_laplacian,
    TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
  ring

end Operators

end PDE

end TauCeti
