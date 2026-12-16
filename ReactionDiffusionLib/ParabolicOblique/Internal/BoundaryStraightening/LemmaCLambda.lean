/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCMult
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCNorm
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCW

/-!
# Lemma C with explicit `λ`-dependence

Boundary-straightening argument, Lemma C. On `Q = {x_k > 0}` let `u ∈ W^{1,2}_p(Q)` (`1 ≤ p < ∞`),
`λ ≥ 1`, and `f = η · (x_k E_ψ m)(t, |x_k|, x′)` (`extMul`, `θ > ½`) with a `C²` cut-off `η` of
compact support, vanishing on `{|x_k| ≥ λ^{−1/2}}`, with `|η|, |∂_t η| ≤ A`, `|D_i η| ≤ A √λ`, `η`
Lipschitz in `x` with constant `A √λ` and `D_i η` with constant `A λ` (for instance
`η = χ(√λ x_k) ζ(t, x)`). Then for `v = f u` (`lemmaC_lambda`):
* `v ∈ W^{1,2}_p(Q)` with the Leibniz derivatives;
* `D_k v − η m(t, x′) u ∈ W̊^{0,1}_p(Q)`;
* `‖v‖_{W,λ} ≤ N A λ^{−1/2} ‖u‖_{W,λ}` (`wNormLam`), with `N` depending only on `ψ, m, k`
  (through `θ, K, L, H`), not on `λ, A, η, u, p`.

Lemma C is one step of the boundary-straightening argument for the oblique-derivative problem:
after the boundary is flattened to `{x_k = 0}`, the multiplier produces the boundary term
`η m u` in `D_k v` while `v` itself is of order `λ^{−1/2}` in the `λ`-weighted norm.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Chapter 2, §2 (the spaces `W^{1,2}_p`).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2 (local straightening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {n : ℕ} {θ K L H : ℝ} {m ψ : ℝ × (Fin n → ℝ) → ℝ}

/-- **Lemma C with explicit `λ`-dependence.** -/
theorem lemmaC_lambda (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    (k : Fin (n + 1)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ lam A : ℝ, 1 ≤ lam → 0 ≤ A →
      ∀ η : ℝ × (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ 2 η → ∀ R : ℝ,
      (∀ z, R < ‖z‖ → η z = 0) → (∀ z, 1 / Real.sqrt lam ≤ |z.2 k| → η z = 0) →
      (∀ z, |η z| ≤ A) → (∀ z, |dT η z| ≤ A) → (∀ i z, |dX η i z| ≤ A * Real.sqrt lam) →
      (∀ t (x y : Fin (n + 1) → ℝ), |η (t, x) - η (t, y)| ≤ A * Real.sqrt lam * dist x y) →
      (∀ i t (x y : Fin (n + 1) → ℝ),
        |dX η i (t, x) - dX η i (t, y)| ≤ A * lam * dist x y) →
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
      ∀ (u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ) (ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ)
        (uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ),
      IsW12pSobolev p (halfCyl k) u ut ux uxx →
      IsW12pSobolev p (halfCyl k) (fun z => u z * extMul ψ m η k z)
        (fun z => ut z * extMul ψ m η k z + u z * dT (extMul ψ m η k) z)
        (fun i z => ux i z * extMul ψ m η k z + u z * dX (extMul ψ m η k) i z)
        (fun i j z => uxx i j z * extMul ψ m η k z + ux i z * dX (extMul ψ m η k) j z +
          (ux j z * dX (extMul ψ m η k) i z +
            u z * sliceDeriv (dX (extMul ψ m η k) i) j z)) ∧
      IsW01pZero p (halfCyl k) (fun z =>
        (ux k z * extMul ψ m η k z + u z * dX (extMul ψ m η k) k z) -
          ((η z * m (z.1, fun j => z.2 (k.succAbove j)) : ℝ) : ℂ) * u z) ∧
      wNormLam p (halfCyl k) lam (fun z => u z * extMul ψ m η k z)
        (fun z => ut z * extMul ψ m η k z + u z * dT (extMul ψ m η k) z)
        (fun i z => ux i z * extMul ψ m η k z + u z * dX (extMul ψ m η k) i z)
        (fun i j z => uxx i j z * extMul ψ m η k z + ux i z * dX (extMul ψ m η k) j z +
          (ux j z * dX (extMul ψ m η k) i z +
            u z * sliceDeriv (dX (extMul ψ m η k) i) j z)) ≤
        ENNReal.ofReal (N * A / Real.sqrt lam) * wNormLam p (halfCyl k) lam u ut ux uxx := by
  have hθ0 : 0 < θ := by linarith
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  obtain ⟨C, hC, hb⟩ := exists_extMul_bounds hm hθ hH hL hψ hψc hψ1 k
  refine ⟨((((n + 1 : ℕ) : ℝ) + 1) ^ 2 + 1) * (4 * C), by positivity,
    fun lam A hlam hA η hη R hηR hηδ hB₀ hBT hB₁ hηL hDL p hp1 hpt u ut ux uxx hu => ?_⟩
  have hs1 : 1 ≤ Real.sqrt lam := Real.one_le_sqrt.2 hlam
  have hs0 : 0 < Real.sqrt lam := by linarith
  have hss : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt (by linarith)
  have hδ0 : 0 ≤ 1 / Real.sqrt lam := by positivity
  have hδ1 : 1 / Real.sqrt lam ≤ 1 := by rw [div_le_one hs0]; exact hs1
  have hηk : ∀ z, 1 ≤ |z.2 k| → η z = 0 := fun z hz => hηδ z (hδ1.trans hz)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  obtain ⟨bf, bft, bfx, bfl⟩ := hb η hη1 (1 / Real.sqrt lam) hδ0 hδ1 hηδ A A
    (A * Real.sqrt lam) (A * Real.sqrt lam) (A * lam) (by positivity) (by positivity) hB₀ hBT
    hB₁ hηL hDL
  set f := extMul ψ m η k with hf_def
  have hf : ContDiff ℝ 1 f :=
    hη1.mul ((contDiff_extProd hm hθ hH hL hψ1' hψc hψ1).comp (splitMap k).contDiff)
  have hdXc : ∀ i, Continuous (dX f i) := fun i =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdTc : Continuous (dT f) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  set M := 4 * C * A
  have hM : 0 ≤ M := by positivity
  have e1 : Real.sqrt lam * (1 / Real.sqrt lam) = 1 := by field_simp
  have e2 : lam * (1 / Real.sqrt lam) = Real.sqrt lam := by
    rw [mul_one_div, div_eq_iff hs0.ne', hss]
  have hCA : 0 ≤ C * A := mul_nonneg hC hA
  refine ⟨isW12pSobolev_mul_extMul hm hθ hH hL hψ hψc hψ1 hη hηR k hηk hp1 hpt hu,
    lemmaC_boundary hm hθ hH hL hψ hψc hψ1 hη hηR k hηk hp1 hpt hu, ?_⟩
  have key := wNormLam_mul_le hp1 (Ω := halfCyl k) hlam hM (u := u) (ut := ut) (ux := ux)
    (uxx := uxx) (f := f) (ft := dT f) (fx := fun i => dX f i)
    (fxx := fun i j => sliceDeriv (dX f i) j) hf.continuous.measurable hdTc.measurable
    (fun i => (hdXc i).measurable)
    (fun i j => measurable_fderiv_apply_const_with_param ℝ (f := fun t x => dX f i (t, x))
      (hdXc i) (Pi.single j 1))
    (fun z => (bf z).trans (by
      rw [mul_one_div, mul_div_assoc', le_div_iff₀ hs0, div_mul_cancel₀ _ hs0.ne']
      simp only [M]; nlinarith))
    (fun z => (bft z).trans (by
      simp only [M]; nlinarith [mul_le_mul_of_nonneg_left hδ1 hCA]))
    (fun i z => (bfx i z).trans (by
      rw [mul_assoc, e1]; simp only [M]; nlinarith))
    (fun i j z => abs_sliceDeriv_le (by positivity)
      (fun t x y => by
        have := bfl i t x y
        rw [dist_eq_norm] at this
        refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [mul_assoc A lam, e2]
        simp only [M]
        nlinarith [mul_le_mul_of_nonneg_left hs1 hCA]) j z)
  have heq : (fun i j z => uxx i j z * (f z : ℂ) + ux i z * (dX f j z : ℂ) +
        (ux j z * (dX f i z : ℂ) + u z * (sliceDeriv (dX f i) j z : ℂ))) =
      (fun i j z => uxx i j z * (f z : ℂ) + ux i z * (dX f j z : ℂ) +
        ux j z * (dX f i z : ℂ) + u z * (sliceDeriv (dX f i) j z : ℂ)) := by
    funext i j z; ring
  rw [heq]
  refine key.trans_eq ?_
  congr 2
  simp only [M]
  ring

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
