/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemEigenvalue
import ReactionDiffusionLib.Proof.LamLou_3_3_2

/-!
# Theorem 3.3.2 (Lam–Lou, p. 69)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 3.3.2
(p. 69). In the book: for the periodic-parabolic eigenvalue problem (3.21)
`φ_t + ℒ_1 φ = c_{11} φ + c_{12} ψ + λ φ` in `Ω_T`, `ψ_t + ℒ_2 ψ = c_{21} φ + c_{22} ψ + λ ψ` in
`Ω_T`, `ℬ_1 φ = ℬ_2 ψ = 0` on `SΩ_T`, `φ(x, 0) = φ(x, T)`, `ψ(x, 0) = ψ(x, T)` for `x ∈ Ω`, with
`a_k^{ij}, b_k^i, c_{kℓ}, p_k^i, p_k^0` continuous and `T`-periodic and "`c_{12} ≤ 0` and
`c_{21} ≤ 0` in `Ω`", (3.21) has a principal eigenvalue `λ_1`: 1. `λ_1` is a real eigenvalue of
(3.21); 2. `λ_1 ≤ inf Re λ` over all eigenvalues `λ` of (3.21); 3. an eigenfunction
`(φ(x, t), ψ(x, t))` for `λ_1` can be taken with `φ ≤ 0 ≤ ψ` in `Ω̄_T`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_3_3_2`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 3.3.2,
  p. 69; §3.1, p. 59.
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 3.3.2** (p. 69). In the book: for the periodic-parabolic eigenvalue
problem (3.21) `φ_t + ℒ_1 φ = c_{11} φ + c_{12} ψ + λ φ` in `Ω_T`,
`ψ_t + ℒ_2 ψ = c_{21} φ + c_{22} ψ + λ ψ` in `Ω_T`, `ℬ_1 φ = ℬ_2 ψ = 0` on `SΩ_T`,
`φ(x, 0) = φ(x, T)`, `ψ(x, 0) = ψ(x, T)` for `x ∈ Ω`, with `a_k^{ij}, b_k^i, c_{kℓ}, p_k^i, p_k^0`
continuous and `T`-periodic and "`c_{12} ≤ 0` and `c_{21} ≤ 0` in `Ω`", (3.21) has a principal
eigenvalue `λ_1`: 1. `λ_1` is a real eigenvalue of (3.21); 2. `λ_1 ≤ inf Re λ` over all
eigenvalues `λ` of (3.21); 3. an eigenfunction `(φ(x, t), ψ(x, t))` for `λ_1` can be taken with
`φ ≤ 0 ≤ ψ` in `Ω̄_T`.

Encoding.
* `K = 2`; standing setting of §3.1 for each `k` (`IsParabolicObliqueSetting`, `c = 0`); `c_{kℓ}`
  continuous on `Ω̄_T`; `T`-periodicity of `a_k, b_k, c_{kℓ}` on `Ω̄ × ℝ` and of `p_k, p_k^0` on `∂Ω
  × ℝ`; `p_k, p_k^0` Lipschitz in `x` and Hölder of some order `θ ∈ (1/2, 1]` in `t` on `∂Ω × ℝ` (as
  in `lamlou_thm_3_2_1`; the book states continuity).
* (3.21) is (3.9) with `K = 2` and the matrix `(c_{kℓ})`; its eigenvalues are
  `IsPeriodicParabolicSystemEigenvalue` with `K = 2`; eigenfunctions `(φ, ψ)` solve (3.21) in the
  strong sense of §2.1 (`IsPeriodicParabolicStrongSolution` per component).
* "`c_{12} ≤ 0` and `c_{21} ≤ 0` in `Ω`" read as on `Ω_T` (time-dependent coefficients; as `c_{kℓ} ≥
  0` in `Ω_T` in Theorem 3.2.1).
* Items 1 and 3 together: a real eigenfunction `(φ, ψ) ≢ 0` for `λ_1` with `φ ≤ 0 ≤ ψ` on `Ω̄_T`;
  item 2: `λ_1 ≤ Re μ` for every eigenvalue `μ ∈ ℂ` of (3.21). -/
theorem lamlou_thm_3_3_2 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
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
    (hcomp : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, C X 0 1 ≤ 0 ∧ C X 1 0 ≤ 0) :
    ∃ lam1 : ℝ,
      (∃ φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (∃ X ∈ Ω ×ˢ Set.Ioc 0 T, φ X ≠ 0 ∨ ψ X ≠ 0) ∧
        (∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, φ X ≤ 0 ∧ 0 ≤ ψ X) ∧
        IsPeriodicParabolicStrongSolution Ω T (a 0) (b 0) (fun _ => 0) (p 0) (p0 0) φ
          (fun X => C X 0 0 * φ X + C X 0 1 * ψ X + lam1 * φ X) ∧
        IsPeriodicParabolicStrongSolution Ω T (a 1) (b 1) (fun _ => 0) (p 1) (p0 1) ψ
          (fun X => C X 1 0 * φ X + C X 1 1 * ψ X + lam1 * ψ X)) ∧
      ∀ μ : ℂ, IsPeriodicParabolicSystemEigenvalue Ω T a b C p p0 μ → lam1 ≤ μ.re :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_3_3_2 hset hC hper hpper hp hcomp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
