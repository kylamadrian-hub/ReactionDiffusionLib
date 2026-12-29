/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import Mathlib.Analysis.SpecialFunctions.Exp
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The barrier of the Hopf boundary point lemma

The barrier `h(x) = e^{-α|x-y|²} - e^{-αR²}` of the proof of the Hopf lemma (Gilbarg–Trudinger,
Lemma 3.4, p. 34), with its first and second derivatives
`Dᵢh = -2α (x-y)ᵢ e^{-α|x-y|²}` and `Dᵢⱼh = (4α² (x-y)ᵢ(x-y)ⱼ - 2α δᵢⱼ) e^{-α|x-y|²}`.
It lies in `W^{2,p}` of every bounded set, and for `α` large, depending on the ellipticity
constant `lam`, a bound `K` of the coefficients and the radii, `Lh ≥ 0` in the annulus
`ρ ≤ |x - y| ≤ R` with no sign condition on `c`.

## Main statements

* `ReactionDiffusionLib.LamLou.StrongMax.hasW2pWeakDerivs_barrier`
* `ReactionDiffusionLib.LamLou.StrongMax.strongOp_barrier_nonneg`

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, Lemma 3.4.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace ReactionDiffusionLib.LamLou.StrongMax

open ReactionDiffusionLib.GilbargTrudinger

variable {n : ℕ}

/-- The Gaussian factor `e^{-α|x-y|²}`. -/
@[expose] def gaussFactor (α : ℝ) (y x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-α * ‖x - y‖ ^ 2)

/-- The barrier `h(x) = e^{-α|x-y|²} - e^{-αR²}`. -/
@[expose] def barrier (α R : ℝ) (y x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gaussFactor α y x - Real.exp (-α * R ^ 2)

/-- `Dⱼh = -2α (x-y)ⱼ e^{-α|x-y|²}`. -/
@[expose] def barrierD (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -2 * α * (x - y) j * gaussFactor α y x

/-- `Dᵢⱼh = (4α² (x-y)ᵢ(x-y)ⱼ - 2α δᵢⱼ) e^{-α|x-y|²}`. -/
@[expose] def barrierD2 (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (4 * α ^ 2 * (x - y) i * (x - y) j - 2 * α * (if i = j then 1 else 0)) * gaussFactor α y x

theorem hasFDerivAt_gaussFactor (α : ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (gaussFactor α y)
      (gaussFactor α y x • ((-α) • (2 • (innerSL ℝ (x - y)).comp
        (ContinuousLinearMap.id ℝ _)))) x :=
  (((hasFDerivAt_id x).sub_const y).norm_sq.const_mul (-α)).exp

theorem fderiv_gaussFactor_apply (α : ℝ) (y x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (gaussFactor α y) x v = -2 * α * ⟪x - y, v⟫ * gaussFactor α y x := by
  rw [(hasFDerivAt_gaussFactor α y x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem differentiable_gaussFactor (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Differentiable ℝ (gaussFactor α y) :=
  fun x ↦ (hasFDerivAt_gaussFactor α y x).differentiableAt

theorem continuous_gaussFactor (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Continuous (gaussFactor α y) :=
  (differentiable_gaussFactor α y).continuous

theorem gaussFactor_pos (α : ℝ) (y x : EuclideanSpace ℝ (Fin n)) : 0 < gaussFactor α y x :=
  Real.exp_pos _

theorem fderiv_barrier_apply_single (α R : ℝ) (y x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ (barrier α R y) x (EuclideanSpace.single i 1) = barrierD α y i x := by
  have : barrier α R y = fun x ↦ gaussFactor α y x - Real.exp (-α * R ^ 2) := rfl
  rw [this, fderiv_sub_const, fderiv_gaussFactor_apply, barrierD]
  simp [EuclideanSpace.inner_single_right]

theorem hasFDerivAt_sub_apply (y : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (x - y) j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
  simpa [Function.comp_def] using h

theorem hasFDerivAt_barrierD (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (barrierD α y j)
      ((-2 * α * (x - y) j) • fderiv ℝ (gaussFactor α y) x +
        gaussFactor α y x •
          (-2 * α) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x :=
  ((hasFDerivAt_sub_apply y j x).const_mul (-2 * α)).mul
    (differentiable_gaussFactor α y x).hasFDerivAt

theorem differentiable_barrierD (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    Differentiable ℝ (barrierD α y j) :=
  fun x ↦ (hasFDerivAt_barrierD α y j x).differentiableAt

theorem fderiv_barrierD_apply_single (α : ℝ) (y x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    fderiv ℝ (barrierD α y j) x (EuclideanSpace.single i 1) = barrierD2 α y i j x := by
  rw [(hasFDerivAt_barrierD α y j x).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_gaussFactor_apply, barrierD2,
    EuclideanSpace.inner_single_right]
  simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply]
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h, Ne.symm h]; ring

theorem continuous_barrierD2 (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    Continuous (barrierD2 α y i j) := by
  unfold barrierD2
  have hc : ∀ k : Fin n, Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ (x - y) k :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (continuous_id.sub continuous_const)
  have hg := continuous_gaussFactor α y
  fun_prop

theorem barrierD2_symm (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : barrierD2 α y i j x = barrierD2 α y j i x := by
  simp only [barrierD2, eq_comm (a := i)]
  ring

/-- The barrier lies in `W^{2,p}(Ω)` on every bounded `Ω`, with weak derivatives `barrierD`,
`barrierD2`. -/
theorem hasW2pWeakDerivs_barrier {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (α R : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    HasW2pWeakDerivs Ω p (barrier α R y) (barrierD α y) (barrierD2 α y) :=
  hasW2pWeakDerivs_of_fderiv hΩ hp ((differentiable_gaussFactor α y).sub_const _)
    (fun i x ↦ fderiv_barrier_apply_single α R y x i) (differentiable_barrierD α y)
    (fun i j x ↦ fderiv_barrierD_apply_single α y x i j) (continuous_barrierD2 α y)
    (barrierD2_symm α y)

/-- `Lh = e^{-α|x-y|²} (4α² aⁱʲdᵢdⱼ - 2α aⁱⁱ - 2α bⁱdᵢ) + c h`, `d = x - y`. -/
theorem strongOp_barrier_eq (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (α R : ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    strongOp a b c (barrier α R y) (barrierD α y) (barrierD2 α y) x =
      gaussFactor α y x * (4 * α ^ 2 * ∑ i, ∑ j, a x i j * (x - y) i * (x - y) j -
        2 * α * ∑ i, a x i i - 2 * α * ∑ i, b x i * (x - y) i) +
        c x * barrier α R y x := by
  set E := gaussFactor α y x
  have inner : ∀ i, ∑ j, a x i j * barrierD2 α y i j x =
      4 * α ^ 2 * E * ∑ j, a x i j * (x - y) i * (x - y) j - 2 * α * E * a x i i := by
    intro i
    have h : ∀ j, a x i j * barrierD2 α y i j x =
        4 * α ^ 2 * E * (a x i j * (x - y) i * (x - y) j) -
          2 * α * E * (if i = j then a x i j else 0) := by
      intro j
      simp only [barrierD2, E]
      split_ifs <;> ring
    simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hD : ∀ i, b x i * barrierD α y i x = -2 * α * E * (b x i * (x - y) i) := by
    intro i
    simp only [barrierD, E]
    ring
  simp only [strongOp, inner, hD, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **The barrier is a subsolution in the annulus.** If `lam |ξ|² ≤ aⁱʲ(x)ξᵢξⱼ`,
`|aⁱⁱ(x)| ≤ K`, `|b(x)| ≤ K`, `|c(x)| ≤ K`, `0 < ρ ≤ |x - y| ≤ R`, `α ≥ 1` and
`2nK + 2KR + K ≤ 4α lam ρ²`, then `Lh(x) ≥ 0`. -/
theorem strongOp_barrier_nonneg {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam K ρ R α : ℝ} {y x : EuclideanSpace ℝ (Fin n)}
    (hlam : 0 < lam) (hρ : 0 < ρ) (hα1 : 1 ≤ α)
    (hα : 2 * n * K + 2 * K * R + K ≤ 4 * α * lam * ρ ^ 2)
    (hell : ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (ha : ∀ i, |a x i i| ≤ K) (hb : ‖b x‖ ≤ K) (hc : |c x| ≤ K)
    (hx1 : ρ ≤ ‖x - y‖) (hx2 : ‖x - y‖ ≤ R) :
    0 ≤ strongOp a b c (barrier α R y) (barrierD α y) (barrierD2 α y) x := by
  rw [strongOp_barrier_eq]
  set E := gaussFactor α y x
  set d := x - y
  have hK : 0 ≤ K := (norm_nonneg _).trans hb
  have hE : 0 < E := gaussFactor_pos α y x
  have hS : lam * ρ ^ 2 ≤ ∑ i, ∑ j, a x i j * d i * d j := by
    refine le_trans ?_ (hell d)
    gcongr
  have hT : ∑ i, a x i i ≤ n * K := by
    calc ∑ i, a x i i ≤ ∑ _i : Fin n, K := Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (ha i)
      _ = n * K := by simp
  have hB : ∑ i, b x i * d i ≤ K * R := by
    have h1 : ∑ i, b x i * d i = ⟪b x, d⟫ := by
      simp [PiLp.inner_apply, mul_comm]
    rw [h1]
    calc ⟪b x, d⟫ ≤ ‖b x‖ * ‖d‖ := real_inner_le_norm _ _
      _ ≤ K * R := mul_le_mul hb hx2 (norm_nonneg _) hK
  have hX : K ≤ 4 * α ^ 2 * ∑ i, ∑ j, a x i j * d i * d j - 2 * α * ∑ i, a x i i -
      2 * α * ∑ i, b x i * d i := by
    have hα0 : 0 ≤ α := by linarith
    have e1 : 4 * α ^ 2 * (lam * ρ ^ 2) ≤ 4 * α ^ 2 * ∑ i, ∑ j, a x i j * d i * d j := by gcongr
    have e2 : 2 * α * ∑ i, a x i i ≤ 2 * α * (n * K) := by gcongr
    have e3 : 2 * α * ∑ i, b x i * d i ≤ 2 * α * (K * R) := by gcongr
    have e4 : α * (2 * n * K + 2 * K * R + K) ≤ α * (4 * α * lam * ρ ^ 2) := by gcongr
    nlinarith
  have hh0 : 0 ≤ barrier α R y x := by
    simp only [barrier, gaussFactor, sub_nonneg]
    apply Real.exp_le_exp.2
    have := pow_le_pow_left₀ (norm_nonneg d) hx2 2
    nlinarith
  have hhE : barrier α R y x ≤ E := by
    simp only [barrier, E]
    linarith [Real.exp_pos (-α * R ^ 2)]
  have hch : -(K * E) ≤ c x * barrier α R y x := by
    have : -(|c x| * barrier α R y x) ≤ c x * barrier α R y x := by
      rw [← abs_of_nonneg hh0, ← abs_mul, abs_of_nonneg hh0]
      exact neg_abs_le _
    have : |c x| * barrier α R y x ≤ K * E := mul_le_mul hc hhE hh0 hK
    linarith
  have := mul_le_mul_of_nonneg_left hX hE.le
  linarith

end ReactionDiffusionLib.LamLou.StrongMax

end
