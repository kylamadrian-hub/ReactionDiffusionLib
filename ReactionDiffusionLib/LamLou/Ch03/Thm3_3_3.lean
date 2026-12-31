/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemEigenvalue
import ReactionDiffusionLib.Proof.LamLou_3_3_3

/-!
# Theorem 3.3.3 (Lam–Lou, pp. 69–70)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 3.3.3
(pp. 69–70).
In the book: if `a_k^{ij}, b_k^i, c_{kℓ}, p_k^i, p_k^0` are continuous and
`T`-periodic with `max{c_{12}, c_{21}} < 0` in `Ω̄`, then the periodic-parabolic eigenvalue
problem (3.21) has a principal eigenvalue `λ_1`, meaning:
1. `λ_1 ∈ ℝ` is a simple eigenvalue of (3.21);
2. `λ_1 < inf_{λ≠λ_1} Re λ`, the infimum over all eigenvalues of (3.21);
3. an eigenfunction `(φ(x, t), ψ(x, t))` for `λ_1` can be chosen with `φ(x, t) < 0 < ψ(x, t)` in
   `Ω̄_T`;
4. if `λ` is an eigenvalue of (3.21) with an eigenfunction `(φ, ψ)` satisfying `φ ≤ 0 ≤ ψ` in
   `Ω_T`, then `λ = λ_1`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_3_3_3`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 3.3.3,
  pp. 69–70; §3.1, p. 59.
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 3.3.3** (pp. 69–70).
In the book: if `a_k^{ij}, b_k^i, c_{kℓ}, p_k^i, p_k^0` are continuous and
`T`-periodic with `max{c_{12}, c_{21}} < 0` in `Ω̄`, then the periodic-parabolic eigenvalue
problem (3.21) has a principal eigenvalue `λ_1`, meaning:
1. `λ_1 ∈ ℝ` is a simple eigenvalue of (3.21);
2. `λ_1 < inf_{λ≠λ_1} Re λ`, the infimum over all eigenvalues of (3.21);
3. an eigenfunction `(φ(x, t), ψ(x, t))` for `λ_1` can be chosen with `φ(x, t) < 0 < ψ(x, t)` in
   `Ω̄_T`;
4. if `λ` is an eigenvalue of (3.21) with an eigenfunction `(φ, ψ)` satisfying `φ ≤ 0 ≤ ψ` in
   `Ω_T`, then `λ = λ_1`.

Encoding.
* `K = 2`; standing setting of §3.1 for each `k` (`IsParabolicObliqueSetting`, `c = 0`); `c_{kℓ}`
  continuous on `Ω̄_T`; `T`-periodicity of `a_k, b_k, c_{kℓ}` on `Ω̄ × ℝ` and of `p_k, p_k^0` on `∂Ω
  × ℝ`; `p_k, p_k^0` Lipschitz in `x` and Hölder of some order `θ ∈ (1/2, 1]` in `t` on `∂Ω × ℝ` (as
  in `lamlou_thm_3_2_1`; the book states continuity).
* (3.21) is (3.9) with `K = 2` and the matrix `(c_{kℓ})`; its eigenvalues are
  `IsPeriodicParabolicSystemEigenvalue` with `K = 2`; eigenfunctions `(φ, ψ)` solve (3.21) in the
  strong sense of §2.1 (`IsPeriodicParabolicStrongSolution` per component).
* "`max{c_{12}, c_{21}} < 0` in `Ω̄`" read as at every point of `Ω̄_T` (time-dependent coefficients;
  equivalent to `inf_{Ω_T}(−c_{12}), inf_{Ω_T}(−c_{21}) > 0` by continuity and compactness).
* Items 1–4 inline, as in `IsPeriodicParabolicSystemPrincipalEigenvalue` with the sign pattern
  `φ < 0 < ψ`: item 3 on `Ω̄_T`; item 1 geometric simplicity (every real eigenfunction for `λ_1`
  is a multiple on `Ω̄_T`) and algebraic simplicity (no strong solution of (3.21) with right-hand
  side `+ (φ_1, ψ_1)`); item 2 a uniform gap for eigenvalues outside `λ_1 + (2π i / T) ℤ` (these
  have real part `λ_1`); item 4 for real `λ` with a real nontrivial eigenfunction, `φ ≤ 0 ≤ ψ` in
  `Ω_T` as printed. -/
theorem lamlou_thm_3_3_3 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t))
    (hpper : ∀ k, ∀ x ∈ frontier Ω, ∀ t : ℝ,
      p k (x, t + T) = p k (x, t) ∧ p0 k (x, t + T) = p0 k (x, t))
    (hp : ∀ k, ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p k (x, t) - p k (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 k (x, t) - p0 k (y, s)| ≤ L * (dist x y + |t - s| ^ θ))
    (hneg : ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, max (C X 0 1) (C X 1 0) < 0) :
    ∃ lam1 : ℝ, ∃ φ1 ψ1 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      (IsPeriodicParabolicStrongSolution Ω T (a 0) (b 0) (fun _ => 0) (p 0) (p0 0) φ1
        (fun X => C X 0 0 * φ1 X + C X 0 1 * ψ1 X + lam1 * φ1 X) ∧
      IsPeriodicParabolicStrongSolution Ω T (a 1) (b 1) (fun _ => 0) (p 1) (p0 1) ψ1
        (fun X => C X 1 0 * φ1 X + C X 1 1 * ψ1 X + lam1 * ψ1 X)) ∧
      (∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, φ1 X < 0 ∧ 0 < ψ1 X) ∧
      (∀ φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        IsPeriodicParabolicStrongSolution Ω T (a 0) (b 0) (fun _ => 0) (p 0) (p0 0) φ
          (fun X => C X 0 0 * φ X + C X 0 1 * ψ X + lam1 * φ X) ∧
        IsPeriodicParabolicStrongSolution Ω T (a 1) (b 1) (fun _ => 0) (p 1) (p0 1) ψ
          (fun X => C X 1 0 * φ X + C X 1 1 * ψ X + lam1 * ψ X) →
        ∃ r : ℝ, ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, φ X = r * φ1 X ∧ ψ X = r * ψ1 X) ∧
      (¬ ∃ φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        IsPeriodicParabolicStrongSolution Ω T (a 0) (b 0) (fun _ => 0) (p 0) (p0 0) φ
          (fun X => C X 0 0 * φ X + C X 0 1 * ψ X + lam1 * φ X + φ1 X) ∧
        IsPeriodicParabolicStrongSolution Ω T (a 1) (b 1) (fun _ => 0) (p 1) (p0 1) ψ
          (fun X => C X 1 0 * φ X + C X 1 1 * ψ X + lam1 * ψ X + ψ1 X)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℂ, IsPeriodicParabolicSystemEigenvalue Ω T a b C p p0 μ →
        (∀ n : ℤ, μ ≠ ⟨lam1, 2 * Real.pi * n / T⟩) → lam1 + δ ≤ μ.re) ∧
      ∀ (μ : ℝ) (φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
        IsPeriodicParabolicStrongSolution Ω T (a 0) (b 0) (fun _ => 0) (p 0) (p0 0) φ
          (fun X => C X 0 0 * φ X + C X 0 1 * ψ X + μ * φ X) ∧
        IsPeriodicParabolicStrongSolution Ω T (a 1) (b 1) (fun _ => 0) (p 1) (p0 1) ψ
          (fun X => C X 1 0 * φ X + C X 1 1 * ψ X + μ * ψ X) →
        (∃ X ∈ Ω ×ˢ Set.Ioc 0 T, φ X ≠ 0 ∨ ψ X ≠ 0) →
        (∀ X ∈ Ω ×ˢ Set.Ioc 0 T, φ X ≤ 0 ∧ 0 ≤ ψ X) → μ = lam1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_3_3_3 hset hC hper hpper hp hneg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
