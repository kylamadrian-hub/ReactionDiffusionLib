/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsC1k2Witness
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.DnNorm
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import ReactionDiffusionLib.Proof.Krylov_2_1_1

/-!
# Krylov, Lemma 2.1.1 (p. 46)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1. p. 45: "In this section we consider the parabolic equation
`u_t + Lu − λu = f` (1) in `ℝ^{d+1}`, where `λ > 0` is a fixed number and for each `t ∈ ℝ`
`L = L(t) = a^{ij}(t) D_{ij}` (2) is an elliptic operator in the sense of Definition 1.4.1 with
constant of ellipticity `κ` independent of `t`. The coefficients `a^{ij}` are assumed to depend
only on `t` and to be at least measurable."

p. 46: "**1. Lemma.** Let `k ≥ 0`, `u ∈ C_0^{1,k+2}(ℝ^{d+1}_T)` satisfy (1) in `ℝ^{d+1}_T`.
Then for any `n ∈ {0,1,...,k}`
`‖D^n u_t‖_{L_2(ℝ^{d+1}_T)} + ‖D^n u_xx‖_{L_2(ℝ^{d+1}_T)} + √λ‖D^n u_x‖_{L_2(ℝ^{d+1}_T)}
  + λ‖D^n u‖_{L_2(ℝ^{d+1}_T)} ≤ N(d,κ,k)‖D^n f‖_{L_2(ℝ^{d+1}_T)}`."

Encoding.
* The coefficients: `IsCh4Coeff κ a` (measurable in `t`, symmetric, `κ|ξ|² ≤ a^{ij}ξ^iξ^j ≤
  κ^{-1}|ξ|²`), i.e. Definition 1.4.1 (p. 14) for `a = a(t)` with `κ` independent of `t`.
* `u ∈ C_0^{1,k+2}(ℝ^{d+1}_T)` (p. 46: `C^{1,k+2}(Ω)` functions "vanishing for large
  `|t| + |x|`"): a family `D, Dt` with `IsC1k2Witness k (ℝ^{d+1}_T) D Dt`, `u = D 0`, and
  `u = 0` at the points of `ℝ^{d+1}_T` with `|t| + ‖x‖ > R` (`‖x‖` the sup norm; any norm on
  `ℝ^d` gives the same condition).
* `f` is `u_t + Lu − λu` (it satisfies (1) in `ℝ^{d+1}_T`); its `x`-derivatives are
  `D^α f = ∂_t D^α u + a^{ij}(t) D^{α+e_i+e_j} u − λ D^α u` (the coefficients depend on `t`
  only).
* `D^n u_t` is `∂_t D^α u`, `|α| = n` (in `C^{1,k+2}` the derivatives `∂_t D^β u`, `|β| ≤ k`,
  are given); `D^n u_x` and `D^n u_xx` are `D^{α+e_i} u` and `D^{α+e_i+e_j} u`.
* `|D^n v|` is the Euclidean norm `dnNorm` over the multi-indices of order `n` (and over the
  components of `u_x`, `u_xx`), Preface p. xiv ("any fixed norm").
* `N = N(d,κ,k)`: chosen after `d, κ, k` and before `a, λ, T, u, n`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped NNReal ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Lemma 2.1.1 (p. 46).** Let `κ > 0` and `k ≥ 0`. There is `N = N(d,κ,k)` such that
for every coefficient `a = a(t)` as in §2.1, every `λ > 0`, `T ∈ [−∞,∞)` and every
`u ∈ C_0^{1,k+2}(ℝ^{d+1}_T)` (derivatives `D α = D^α u`, `Dt α = ∂_t D^α u`) with
`f = u_t + Lu − λu`, and every `n ∈ {0,...,k}`:
`‖D^n u_t‖ + ‖D^n u_xx‖ + √λ‖D^n u_x‖ + λ‖D^n u‖ ≤ N‖D^n f‖` in `L_2(ℝ^{d+1}_T)`. -/
theorem krylov_lemma_2_1_1 (d : ℕ) {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 < lam →
      ∀ (T : WithBot ℝ) (D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ),
        IsC1k2Witness k (halfSpace d T) D Dt →
        (∃ R : ℝ, ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → D 0 z = 0) →
        ∀ n : ℕ, n ≤ k →
          eLpNorm (dnNorm n fun α (_ : Unit) => Dt α) 2 (volume.restrict (halfSpace d T)) +
              eLpNorm (dnNorm n fun α (c : Fin d × Fin d) =>
                D (α + Pi.single c.1 1 + Pi.single c.2 1)) 2
                (volume.restrict (halfSpace d T)) +
              ENNReal.ofReal (Real.sqrt lam) *
                eLpNorm (dnNorm n fun α (i : Fin d) => D (α + Pi.single i 1)) 2
                  (volume.restrict (halfSpace d T)) +
              ENNReal.ofReal lam *
                eLpNorm (dnNorm n fun α (_ : Unit) => D α) 2 (volume.restrict (halfSpace d T)) ≤
            (N : ℝ≥0∞) * eLpNorm (dnNorm n fun α (_ : Unit) z =>
                Dt α z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (α + Pi.single i 1 + Pi.single j 1) z -
                  (lam : ℂ) * D α z) 2 (volume.restrict (halfSpace d T)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_lemma_2_1_1 d hκ k
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
