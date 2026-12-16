/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.HeatKernelP
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_1_1Aux
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The kernel `p(t, s, x)` of Krylov, Remark 2.1.3: a probability density

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, Remark 2.1.3, p. 48: for `s > t`, `A_{ts} = ∫_t^s a(r) dr`, `B_{ts} = A_{ts}^{-1}`
and `p(t, s, x) = (4π)^{−d/2} (det B_{ts})^{1/2} exp(−(B_{ts}x, x)/4)`.

Facts used in the proof of Lemma 2.2.11 (i) (p. 55):
* `A_{ts}` is positive definite for `t < s` (`posDef_covMat`);
* the Gaussian integral `∫ (4π)^{−d/2} (det B)^{1/2} exp(−(Bx, x)/4) dx = 1` for every positive
  definite `B` (`integral_gaussian_posDef`), hence `∫ p(t, s, y) dy = 1` for `t < s`
  (`integral_heatKernelP`);
* `p ≥ 0` and `p` is jointly measurable in `(t, s, x)` (`measurable_heatKernelP`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Chapter 2, §1, Remark 2.1.3 and §2, Lemma 2.2.11.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Lemma2211

open MeasureTheory Matrix Set

variable {d : ℕ}

/-- `A_{ts} = ∫_t^s a(r) dr` (Krylov, Remark 2.1.3, p. 48). -/
noncomputable def covMat (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (t s : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ r in t..s, a r i j

theorem heatKernelP_eq (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (t s : ℝ) (x : Fin d → ℝ) :
    heatKernelP a t s x = if t < s then
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.sqrt (covMat a t s)⁻¹.det *
        Real.exp (-(x ⬝ᵥ ((covMat a t s)⁻¹ *ᵥ x)) / 4) else 0 := rfl

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem exists_eq_transpose_mul_self {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef) :
    ∃ C : Matrix (Fin d) (Fin d) ℝ, B = Cᵀ * C := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  exact ⟨C, by simpa [star_eq_conjTranspose] using hC⟩

theorem integral_exp_neg_dotProduct_self :
    ∫ y : Fin d → ℝ, Real.exp (-(y ⬝ᵥ y) / 4) = Real.sqrt (4 * Real.pi) ^ d := by
  have h : ∀ y : Fin d → ℝ, Real.exp (-(y ⬝ᵥ y) / 4) = ∏ i, Real.exp (-(1 / 4) * y i ^ 2) := by
    intro y
    rw [← Real.exp_sum]
    congr 1
    simp only [dotProduct, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [h]
  rw [integral_fintype_prod_volume_eq_prod (f := fun _ (v : ℝ) => Real.exp (-(1 / 4) * v ^ 2))]
  simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 2
  field_simp

/-- **Linear change of variables.** For an invertible `C` and any integrand with values in a real
normed space, `∫ F(Cx) dx = |det C|⁻¹ ∫ F(y) dy`. -/
theorem integral_comp_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.det ≠ 0) (F : (Fin d → ℝ) → E) :
    ∫ x, F (C *ᵥ x) = |C.det|⁻¹ • ∫ y, F y := by
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hC
  have hdet : LinearMap.det (toLin' C) ≠ 0 := by rwa [LinearMap.det_toLin']
  have hemb : MeasurableEmbedding (toLin' C) :=
    ((toLin' C).equivOfDetNeZero hdet).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have h1 := hemb.integral_map (μ := volume) F
  rw [hmap, integral_smul_measure] at h1
  simp only [toLin'_apply] at h1
  rw [← h1, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

/-- The Gaussian integral `∫ (4π)^{−d/2} (det B)^{1/2} exp(−(Bx, x)/4) dx = 1` for a positive
definite `B`. -/
theorem integral_gaussian_posDef {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    ∫ x : Fin d → ℝ, (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.sqrt B.det *
      Real.exp (-(x ⬝ᵥ (B *ᵥ x)) / 4) = 1 := by
  obtain ⟨C, rfl⟩ := exists_eq_transpose_mul_self hB.posSemidef
  have hdetB : (Cᵀ * C).det = C.det ^ 2 := by rw [det_mul, det_transpose, sq]
  have hC : C.det ≠ 0 := by
    intro h
    have := hB.det_pos
    rw [hdetB, h] at this
    simp at this
  have hq : ∀ x : Fin d → ℝ, x ⬝ᵥ ((Cᵀ * C) *ᵥ x) = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    intro x
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp_rw [hq]
  rw [integral_const_mul, integral_comp_mulVec hC (fun y => Real.exp (-(y ⬝ᵥ y) / 4)), smul_eq_mul,
    integral_exp_neg_dotProduct_self, hdetB, Real.sqrt_sq_eq_abs]
  have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
  have habs : |C.det| ≠ 0 := abs_ne_zero.mpr hC
  have h4 : (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.sqrt (4 * Real.pi) ^ d = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpi.le, ← Real.rpow_add hpi,
      show -(d : ℝ) / 2 + 1 / 2 * (d : ℝ) = 0 by ring, Real.rpow_zero]
  calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * |C.det| * (|C.det|⁻¹ * Real.sqrt (4 * Real.pi) ^ d)
      = (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.sqrt (4 * Real.pi) ^ d * (|C.det| * |C.det|⁻¹) := by
        ring
    _ = 1 := by rw [h4, mul_inv_cancel₀ habs, one_mul]

theorem intervalIntegrable_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {t s : ℝ}
    (h : ∀ i ∈ S, IntervalIntegrable (f i) volume t s) :
    IntervalIntegrable (fun r => ∑ i ∈ S, f i r) volume t s := by
  convert IntervalIntegrable.sum S h using 1
  ext r
  simp [Finset.sum_apply]

theorem intervalIntegrable_entry {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (hκ : 0 < κ) (i j : Fin d) (t s : ℝ) :
    IntervalIntegrable (fun r => a r i j) volume t s :=
  (intervalIntegrable_const (c := κ⁻¹)).mono_fun' ((ha.1 i j).aestronglyMeasurable.restrict)
    (Filter.Eventually.of_forall fun r => by
      simpa [Real.norm_eq_abs] using ha.abs_entry_le hκ r i j)

/-- `A_{ts}` is positive definite for `t < s` (Krylov, Remark 2.1.3, p. 48). -/
theorem posDef_covMat {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (hκ : 0 < κ) {t s : ℝ} (hts : t < s) : (covMat a t s).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine IsHermitian.ext fun i j => ?_
    simp only [covMat, of_apply, star_trivial]
    exact intervalIntegral.integral_congr fun r _ => ha.2.1 r j i
  · have hint := intervalIntegrable_entry ha hκ
    have hform : star x ⬝ᵥ (covMat a t s *ᵥ x) =
        ∫ r in t..s, ∑ i, ∑ j, a r i j * x i * x j := by
      simp only [star_trivial, dotProduct, mulVec, covMat, of_apply]
      rw [intervalIntegral.integral_finsetSum fun i _ =>
        intervalIntegrable_finset_sum _ fun j _ => ((hint i j t s).mul_const _).mul_const _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, intervalIntegral.integral_finsetSum fun j _ =>
        ((hint i j t s).mul_const _).mul_const _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
      ring
    have hpos : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      have hi' : x i ≠ 0 := hi
      exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => x i ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    rw [hform]
    have hmono : ∫ r in t..s, κ * ∑ i, x i ^ 2 ≤ ∫ r in t..s, ∑ i, ∑ j, a r i j * x i * x j :=
      intervalIntegral.integral_mono_on hts.le intervalIntegrable_const
        (intervalIntegrable_finset_sum _ fun i _ => intervalIntegrable_finset_sum _ fun j _ =>
          ((hint i j t s).mul_const _).mul_const _)
        fun r _ => (ha.2.2 r x).1
    refine lt_of_lt_of_le ?_ hmono
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_pos (sub_pos.mpr hts) (mul_pos hκ hpos)

/-- `∫ p(t, s, y) dy = 1` for `t < s` (Krylov, Remark 2.1.3, p. 48). -/
theorem integral_heatKernelP {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (hκ : 0 < κ) {t s : ℝ} (hts : t < s) : ∫ y, heatKernelP a t s y = 1 := by
  simp only [heatKernelP_eq, hts, ↓reduceIte]
  exact integral_gaussian_posDef (posDef_covMat ha hκ hts).inv

theorem heatKernelP_nonneg (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (t s : ℝ) (x : Fin d → ℝ) :
    0 ≤ heatKernelP a t s x := by
  rw [heatKernelP_eq]
  split_ifs
  · positivity
  · exact le_rfl

theorem continuous_covMat_entry {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (hκ : 0 < κ) (i j : Fin d) :
    Continuous fun w : ℝ × ℝ => covMat a w.1 w.2 i j := by
  have hint := intervalIntegrable_entry ha hκ i j
  have hprim : Continuous fun u : ℝ => ∫ r in (0 : ℝ)..u, a r i j :=
    intervalIntegral.continuous_primitive hint 0
  have heq : (fun w : ℝ × ℝ => covMat a w.1 w.2 i j) =
      fun w => (∫ r in (0 : ℝ)..w.2, a r i j) - ∫ r in (0 : ℝ)..w.1, a r i j := by
    ext w
    simp only [covMat, of_apply]
    rw [intervalIntegral.integral_interval_sub_left (hint 0 w.2) (hint 0 w.1)]
  rw [heq]
  exact (hprim.comp continuous_snd).sub (hprim.comp continuous_fst)

/-- `p(t, s, x)` is jointly measurable in `(t, s, x)`. -/
theorem measurable_heatKernelP {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (hκ : 0 < κ) :
    Measurable fun w : (ℝ × ℝ) × (Fin d → ℝ) => heatKernelP a w.1.1 w.1.2 w.2 := by
  have hA : ∀ i j, Continuous fun w : (ℝ × ℝ) × (Fin d → ℝ) => covMat a w.1.1 w.1.2 i j :=
    fun i j => (continuous_covMat_entry ha hκ i j).comp continuous_fst
  have hAm : Continuous fun w : (ℝ × ℝ) × (Fin d → ℝ) => covMat a w.1.1 w.1.2 :=
    continuous_matrix fun i j => hA i j
  have hdet : Measurable fun w : (ℝ × ℝ) × (Fin d → ℝ) => (covMat a w.1.1 w.1.2).det⁻¹ :=
    (hAm.matrix_det).measurable.inv
  have hB : ∀ i j, Measurable fun w : (ℝ × ℝ) × (Fin d → ℝ) => (covMat a w.1.1 w.1.2)⁻¹ i j := by
    intro i j
    have heq : (fun w : (ℝ × ℝ) × (Fin d → ℝ) => (covMat a w.1.1 w.1.2)⁻¹ i j) =
        fun w => (covMat a w.1.1 w.1.2).det⁻¹ * (covMat a w.1.1 w.1.2).adjugate i j := by
      ext w
      rw [inv_def, Ring.inverse_eq_inv']
      rfl
    rw [heq]
    exact hdet.mul ((hAm.matrix_adjugate).matrix_elem i j).measurable
  simp_rw [heatKernelP_eq, det_nonsing_inv, Ring.inverse_eq_inv']
  refine Measurable.ite (measurableSet_lt measurable_fst.fst measurable_fst.snd) ?_
    measurable_const
  refine (measurable_const.mul hdet.sqrt).mul (Measurable.exp ?_)
  refine (Measurable.neg ?_).div_const _
  simp only [dotProduct, mulVec]
  exact Finset.measurable_sum _ fun i _ => (measurable_snd.eval).mul
    (Finset.measurable_sum _ fun j _ => (hB i j).mul measurable_snd.eval)

end ReactionDiffusionLib.Krylov.Lemma2211

end
