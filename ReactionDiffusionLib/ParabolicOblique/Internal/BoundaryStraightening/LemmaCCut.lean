/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCLambda
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCCutoff

/-!
# Lemma C for the multiplier `x_k χ(√λ x_k) ζ E m`

Boundary-straightening argument, Lemma C, assembled. For `θ > ½`, `χ ∈ C²(ℝ)` vanishing on
`{|s| ≥ 1}`, `ζ ∈ C²` vanishing outside a ball, and `λ ≥ 1`, let
`f_λ = χ(√λ x_k) ζ · (x_k E_ψ m)(t, |x_k|, x′)` (`extMul ψ m (cutLam χ ζ k λ) k`). There is `N`,
independent of `λ`, `p` and `u`, such that for `u ∈ W^{1,2}_p({x_k > 0})` (`1 ≤ p < ∞`) the
product `v = f_λ u` lies in `W^{1,2}_p({x_k > 0})`, satisfies
`D_k v − χ(√λ x_k) ζ m(t, x′) u ∈ W̊^{0,1}_p({x_k > 0})`, and
`‖v‖_{W,λ} ≤ N λ^{−1/2} ‖u‖_{W,λ}` (`lemmaC_cutLam`).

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

/-- **Lemma C, assembled.** -/
theorem lemmaC_cutLam (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχ1 : ∀ s, 1 ≤ |s| → χ s = 0)
    {ζ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hζ : ContDiff ℝ 2 ζ) {R : ℝ}
    (hζR : ∀ z, R < ‖z‖ → ζ z = 0) (k : Fin (n + 1)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ lam : ℝ, 1 ≤ lam → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
      ∀ (u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ) (ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ)
        (uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ),
      IsW12pSobolev p (halfCyl k) u ut ux uxx →
      let f := extMul ψ m (cutLam χ ζ k lam) k
      IsW12pSobolev p (halfCyl k) (fun z => u z * f z)
        (fun z => ut z * f z + u z * dT f z)
        (fun i z => ux i z * f z + u z * dX f i z)
        (fun i j z => uxx i j z * f z + ux i z * dX f j z +
          (ux j z * dX f i z + u z * sliceDeriv (dX f i) j z)) ∧
      IsW01pZero p (halfCyl k) (fun z =>
        (ux k z * f z + u z * dX f k z) -
          ((cutLam χ ζ k lam z * m (z.1, fun j => z.2 (k.succAbove j)) : ℝ) : ℂ) * u z) ∧
      wNormLam p (halfCyl k) lam (fun z => u z * f z)
        (fun z => ut z * f z + u z * dT f z)
        (fun i z => ux i z * f z + u z * dX f i z)
        (fun i j z => uxx i j z * f z + ux i z * dX f j z +
          (ux j z * dX f i z + u z * sliceDeriv (dX f i) j z)) ≤
        ENNReal.ofReal (N / Real.sqrt lam) * wNormLam p (halfCyl k) lam u ut ux uxx := by
  obtain ⟨A, hA0, hcut⟩ := exists_cutLam_bounds hχ hχ1 hζ hζR k
  obtain ⟨N, hN, hC⟩ := lemmaC_lambda hm hθ hH hL hψ hψc hψ1 k
  refine ⟨N * A, mul_nonneg hN hA0, fun lam hlam p hp1 hpt u ut ux uxx hu => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcut lam hlam
  exact hC lam A hlam hA0 _ h1 R h2 h3 h4 h5 h6 h7 h8 p hp1 hpt u ut ux uxx hu

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
