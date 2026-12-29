/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Classical functions as `W^{2,p}` functions, and linear combinations

A twice differentiable function `g` on `ℝⁿ` whose first and second partial derivatives `Dg`,
`D2g` are continuous (with `D2g` symmetric) lies in `W^{2,p}(Ω)` on every bounded set `Ω`, with
weak derivatives `Dg`, `D2g` (`HasW2pWeakDerivs`): this is integration by parts against test
functions. With sums and scalar multiples of `W^{2,p}` functions this lets a classical barrier be
compared with a strong supersolution.

## Main statements

* `ReactionDiffusionLib.LamLou.StrongMax.hasW2pWeakDerivs_of_fderiv`
* `ReactionDiffusionLib.LamLou.StrongMax.HasW2pWeakDerivs.add`,
  `ReactionDiffusionLib.LamLou.StrongMax.HasW2pWeakDerivs.const_mul`
* `ReactionDiffusionLib.LamLou.StrongMax.strongOp_add`,
  `ReactionDiffusionLib.LamLou.StrongMax.strongOp_const_mul`

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, §7.3 (weak derivatives).
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ReactionDiffusionLib.LamLou.StrongMax

open ReactionDiffusionLib.GilbargTrudinger

variable {n : ℕ}

/-- A continuous function on `ℝⁿ` lies in `Lᵖ(Ω)` for every bounded `Ω`. -/
theorem memLp_restrict_of_continuous {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    (p : ℝ≥0∞) : MemLp g p (volume.restrict Ω) := by
  have hfin : volume (closure Ω) ≠ ∞ := hΩ.isCompact_closure.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (closure Ω)) := isFiniteMeasure_restrict.2 hfin
  obtain ⟨C, hC⟩ := (hΩ.isCompact_closure.image hg).isBounded.exists_norm_le
  have h : MemLp g p (volume.restrict (closure Ω)) :=
    MemLp.of_bound hg.aestronglyMeasurable C
      (ae_restrict_of_forall_mem isClosed_closure.measurableSet fun x hx ↦
        hC _ (mem_image_of_mem g hx))
  exact h.mono_measure (Measure.restrict_mono subset_closure le_rfl)

/-- Integration by parts against a test function, on all of `ℝⁿ`. -/
theorem integral_mul_fderiv_eq_neg {φ g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hg : Differentiable ℝ g)
    (v : EuclideanSpace ℝ (Fin n)) (hgv : Continuous fun x ↦ fderiv ℝ g x v) :
    ∫ x, φ x * fderiv ℝ g x v = -∫ x, g x * fderiv ℝ φ x v := by
  have hφv : Continuous fun x ↦ fderiv ℝ φ x v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcv : HasCompactSupport fun x ↦ fderiv ℝ φ x v := hc.fderiv_apply (𝕜 := ℝ) v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := φ) (g := g)
    ((hφv.mul hg.continuous).integrable_of_hasCompactSupport (hcv.mul_right))
    ((hφ.continuous.mul hgv).integrable_of_hasCompactSupport (hc.mul_right))
    ((hφ.continuous.mul hg.continuous).integrable_of_hasCompactSupport (hc.mul_right))
    (fun x _ ↦ hφ.differentiable one_ne_zero x) (fun x _ ↦ hg x)
  rw [h]
  simp only [mul_comm]

/-- A set integral over `Ω` of a function vanishing off `tsupport φ ⊆ Ω` is the full integral. -/
theorem setIntegral_eq_integral_of_tsupport {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ F : EuclideanSpace ℝ (Fin n) → ℝ} (hs : tsupport φ ⊆ Ω)
    (hF : ∀ x, x ∉ tsupport φ → F x = 0) : ∫ x in Ω, F x = ∫ x, F x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hF x fun h ↦ hx (hs h)

/-- **Classical functions are `W^{2,p}` on bounded sets.** If `g` is differentiable on `ℝⁿ` with
`∂ᵢg = Dg i` continuous and differentiable, `∂ᵢ(Dg j) = D2g i j` continuous and symmetric in
`i, j`, then `g ∈ W^{2,p}(Ω)` with weak derivatives `Dg`, `D2g` for every bounded `Ω`. -/
theorem hasW2pWeakDerivs_of_fderiv {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {Dg : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2g : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hg : Differentiable ℝ g)
    (hDg : ∀ i x, fderiv ℝ g x (EuclideanSpace.single i 1) = Dg i x)
    (hDgd : ∀ i, Differentiable ℝ (Dg i))
    (hD2g : ∀ i j x, fderiv ℝ (Dg j) x (EuclideanSpace.single i 1) = D2g i j x)
    (hD2gc : ∀ i j, Continuous (D2g i j)) (hsymm : ∀ i j x, D2g i j x = D2g j i x) :
    HasW2pWeakDerivs Ω p g Dg D2g := by
  have hDgf : ∀ i, (fun x ↦ fderiv ℝ g x (EuclideanSpace.single i 1)) = Dg i :=
    fun i ↦ funext fun x ↦ hDg i x
  have hD2gf : ∀ i j, (fun x ↦ fderiv ℝ (Dg j) x (EuclideanSpace.single i 1)) = D2g i j :=
    fun i j ↦ funext fun x ↦ hD2g i j x
  refine ⟨hp, memLp_restrict_of_continuous hΩ hg.continuous p,
    fun i ↦ memLp_restrict_of_continuous hΩ (hDgd i).continuous p,
    fun i j ↦ memLp_restrict_of_continuous hΩ (hD2gc i j) p, fun φ hφ hc hs i ↦ ?_,
    fun φ hφ hc hs i j ↦ ?_⟩
  · have h0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have h0' : ∀ x, x ∉ tsupport φ → fderiv ℝ φ x = 0 :=
      fun x hx ↦ fderiv_of_notMem_tsupport ℝ hx
    rw [setIntegral_eq_integral_of_tsupport hs fun x hx ↦ by rw [h0 x hx, zero_mul],
      setIntegral_eq_integral_of_tsupport hs fun x hx ↦ by rw [h0' x hx]; simp]
    have := integral_mul_fderiv_eq_neg hφ hc hg (EuclideanSpace.single i 1)
      (by rw [hDgf i]; exact (hDgd i).continuous)
    simpa only [hDg] using this
  · have hφ2 := hφ
    set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)
    have hψ : ContDiff ℝ 1 ψ := (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hψc : HasCompactSupport ψ := hc.fderiv_apply (𝕜 := ℝ) _
    have key : ∀ x, iteratedFDeriv ℝ 2 φ x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
          fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
      intro x
      have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
        ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
      rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have h0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have h0' : ∀ x, x ∉ tsupport φ → iteratedFDeriv ℝ 2 φ x = 0 := fun x hx ↦
      Function.notMem_support.1 fun h ↦ hx (support_iteratedFDeriv_subset 2 h)
    rw [setIntegral_eq_integral_of_tsupport hs fun x hx ↦ by rw [h0 x hx, zero_mul],
      setIntegral_eq_integral_of_tsupport hs fun x hx ↦ by rw [h0' x hx]; simp]
    simp only [key]
    have hφ1 : ContDiff ℝ 1 φ := hφ2.of_le (by norm_num)
    have e1 := integral_mul_fderiv_eq_neg hφ1 hc (hDgd i) (EuclideanSpace.single j 1)
      (by rw [hD2gf j i]; exact hD2gc j i)
    have e2 := integral_mul_fderiv_eq_neg hψ hψc hg (EuclideanSpace.single i 1)
      (by rw [hDgf i]; exact (hDgd i).continuous)
    simp only [hD2g, hDg] at e1 e2
    simp only [hsymm i j]
    rw [e1]
    have e3 : ∫ x, Dg i x * fderiv ℝ φ x (EuclideanSpace.single j 1) = ∫ x, ψ x * Dg i x := by
      simp only [ψ, mul_comm]
    rw [e3, e2, neg_neg]

/-- A continuous compactly supported multiple of an `Lᵖ(Ω)` function, `p ≥ 1`, is integrable
on `Ω`. -/
theorem integrable_mul_of_memLp {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f F : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p (volume.restrict Ω))
    (hF : Continuous F) (hFc : HasCompactSupport F) :
    Integrable (fun x ↦ F x * f x) (volume.restrict Ω) := by
  have hK : IntegrableOn f (tsupport F) (volume.restrict Ω) :=
    (hf.locallyIntegrable hp).integrableOn_isCompact hFc
  have h1 : IntegrableOn (fun x ↦ F x * f x) (tsupport F) (volume.restrict Ω) :=
    hK.continuousOn_mul hF.continuousOn hFc
  have h2 := h1.of_forall_sdiff_eq_zero MeasurableSet.univ fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport hx.2, zero_mul]
  exact integrableOn_univ.1 h2

/-- `u + v ∈ W^{2,p}(Ω)`, with the sums of the weak derivatives. -/
theorem HasW2pWeakDerivs.add {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {Du Dv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u D2v : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HasW2pWeakDerivs Ω p u Du D2u) (hv : HasW2pWeakDerivs Ω p v Dv D2v) :
    HasW2pWeakDerivs Ω p (fun x ↦ u x + v x) (fun i x ↦ Du i x + Dv i x)
      (fun i j x ↦ D2u i j x + D2v i j x) := by
  obtain ⟨hp, hu0, hDu, hD2u, hu1, hu2⟩ := hu
  obtain ⟨-, hv0, hDv, hD2v, hv1, hv2⟩ := hv
  refine ⟨hp, hu0.add hv0, fun i ↦ (hDu i).add (hDv i), fun i j ↦ (hD2u i j).add (hD2v i j),
    fun φ hφ hc hs i ↦ ?_, fun φ hφ hc hs i j ↦ ?_⟩
  · have hφv : Continuous fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcv := hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
    simp only [mul_add, add_mul]
    rw [integral_add (integrable_mul_of_memLp hp (hDu i) hφ.continuous hc)
        (integrable_mul_of_memLp hp (hDv i) hφ.continuous hc),
      hu1 φ hφ hc hs i, hv1 φ hφ hc hs i, ← neg_add, ← integral_add]
    · simpa only [mul_comm] using integrable_mul_of_memLp hp hu0 hφv hcv
    · simpa only [mul_comm] using integrable_mul_of_memLp hp hv0 hφv hcv
  · have hφv : Continuous fun x ↦
        iteratedFDeriv ℝ 2 φ x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] :=
      (continuous_eval_const _).comp (hφ.continuous_iteratedFDeriv le_rfl)
    have hcv : HasCompactSupport fun x ↦
        iteratedFDeriv ℝ 2 φ x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] :=
      (hc.iteratedFDeriv (𝕜 := ℝ) 2).comp_left
        (g := fun T : EuclideanSpace ℝ (Fin n) [×2]→L[ℝ] ℝ ↦
          T ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])
        (by simp)
    simp only [mul_add, add_mul]
    rw [integral_add (integrable_mul_of_memLp hp (hD2u i j) hφ.continuous hc)
        (integrable_mul_of_memLp hp (hD2v i j) hφ.continuous hc),
      hu2 φ hφ hc hs i j, hv2 φ hφ hc hs i j, ← integral_add]
    · simpa only [mul_comm] using integrable_mul_of_memLp hp hu0 hφv hcv
    · simpa only [mul_comm] using integrable_mul_of_memLp hp hv0 hφv hcv

/-- `t u ∈ W^{2,p}(Ω)`, with the weak derivatives multiplied by `t`. -/
theorem HasW2pWeakDerivs.const_mul {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HasW2pWeakDerivs Ω p u Du D2u) (t : ℝ) :
    HasW2pWeakDerivs Ω p (fun x ↦ t * u x) (fun i x ↦ t * Du i x)
      (fun i j x ↦ t * D2u i j x) := by
  obtain ⟨hp, hu0, hDu, hD2u, hu1, hu2⟩ := hu
  refine ⟨hp, hu0.const_mul t, fun i ↦ (hDu i).const_mul t, fun i j ↦ (hD2u i j).const_mul t,
    fun φ hφ hc hs i ↦ ?_, fun φ hφ hc hs i j ↦ ?_⟩
  · have e : ∀ x, φ x * (t * Du i x) = t * (φ x * Du i x) := fun x ↦ by ring
    have e' : ∀ x, t * u x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        t * (u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := fun x ↦ by ring
    simp only [e, e', integral_const_mul, hu1 φ hφ hc hs i, mul_neg]
  · have e : ∀ x, φ x * (t * D2u i j x) = t * (φ x * D2u i j x) := fun x ↦ by ring
    have e' : ∀ x, t * u x *
        iteratedFDeriv ℝ 2 φ x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
        t * (u x *
          iteratedFDeriv ℝ 2 φ x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) :=
      fun x ↦ by ring
    simp only [e, e', integral_const_mul, hu2 φ hφ hc hs i j]

/-- `L(u + v) = Lu + Lv`. -/
theorem strongOp_add (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c u v : EuclideanSpace ℝ (Fin n) → ℝ) (Du Dv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (D2u D2v : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    strongOp a b c (fun x ↦ u x + v x) (fun i x ↦ Du i x + Dv i x)
        (fun i j x ↦ D2u i j x + D2v i j x) x =
      strongOp a b c u Du D2u x + strongOp a b c v Dv D2v x := by
  simp only [strongOp, mul_add, Finset.sum_add_distrib]
  ring

/-- `L(t u) = t Lu`. -/
theorem strongOp_const_mul (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c u : EuclideanSpace ℝ (Fin n) → ℝ) (Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    strongOp a b c (fun x ↦ t * u x) (fun i x ↦ t * Du i x) (fun i j x ↦ t * D2u i j x) x =
      t * strongOp a b c u Du D2u x := by
  have h1 : ∑ i, ∑ j, a x i j * (t * D2u i j x) = t * ∑ i, ∑ j, a x i j * D2u i j x := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i, b x i * (t * Du i x) = t * ∑ i, b x i * Du i x := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [strongOp, h1, h2]
  ring

end ReactionDiffusionLib.LamLou.StrongMax

end
