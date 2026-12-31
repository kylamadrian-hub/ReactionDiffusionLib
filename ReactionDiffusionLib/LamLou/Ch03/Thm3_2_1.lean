/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemEigenvalue
import ReactionDiffusionLib.Proof.LamLou_3_2_1

/-!
# Principal eigenvalue of cooperative periodic-parabolic systems (Lam–Lou, Theorem 3.2.1, p. 62)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 3.2.1
(p. 62). In the book: when `a_k^{ij}, b_k^i, c_{kℓ}, p_k^i, p_k^0` are continuous and
`T`-periodic and `c_{kℓ} ≥ 0` in `Ω_T` for `k ≠ ℓ`, the periodic-parabolic eigenvalue problem
(3.9) `(φ_k)_t + L_k φ_k = c_{kℓ} φ_ℓ + λ φ_k` in `Ω_T`, `B_k φ_k = 0` on `SΩ_T`,
`φ_k(x, 0) = φ_k(x, T)` for `x ∈ Ω` has a principal eigenvalue `λ_1`, meaning:
1. `λ_1` is a real eigenvalue of (3.9);
2. `λ_1 ≤ inf Re λ`, the infimum over all eigenvalues `λ` of (3.9);
3. an eigenfunction for `λ_1` can be taken componentwise nonnegative in `Ω̄_T`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_1`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1, p. 59;
  §3.2.1, pp. 62–64.
-/

public section

namespace ReactionDiffusionLib.LamLou

open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 3.2.1** (p. 62). In the book: when `a_k^{ij}, b_k^i, c_{kℓ}, p_k^i, p_k^0`
are continuous and `T`-periodic and `c_{kℓ} ≥ 0` in `Ω_T` for `k ≠ ℓ`, the periodic-parabolic
eigenvalue problem (3.9) `(φ_k)_t + L_k φ_k = c_{kℓ} φ_ℓ + λ φ_k` in `Ω_T`, `B_k φ_k = 0` on
`SΩ_T`, `φ_k(x, 0) = φ_k(x, T)` for `x ∈ Ω` has a principal eigenvalue `λ_1`, meaning:
1. `λ_1` is a real eigenvalue of (3.9);
2. `λ_1 ≤ inf Re λ`, the infimum over all eigenvalues `λ` of (3.9);
3. an eigenfunction for `λ_1` can be taken componentwise nonnegative in `Ω̄_T`.

Encoding.
* The standing setting of §3.1 (p. 59) for each `k`: `IsParabolicObliqueSetting` for
  `L_k = −a_k^{ij} D_{ij} − b_k^j D_j` (no zero-order term, `c = 0`) and `B_k`; uniform
  ellipticity of each `L_k` is read from Chapter 1 ((1.3)). `K ≥ 1` (`k = 1, …, K`).
* `c_{kℓ}` continuous on `Ω̄_T`; `T`-periodicity of `a_k, b_k, c_{kℓ}` on `Ω̄ × ℝ` and of
  `p_k, p_k^0` on `∂Ω × ℝ`.
* `p_k`, `p_k^0` Lipschitz in `x` and Hölder of some order `θ ∈ (1/2, 1]` in `t` on `∂Ω × ℝ`
  (regularity for the `W^{2,1}_p` theory of oblique problems, as in
  `ReactionDiffusionLib.LamLou.lamlou_thm_2_1_1`); the book states continuity.
* `c_{kℓ} ≥ 0` in `Ω_T` for `k ≠ ℓ` as printed.
* Items 1 and 3 together: some real eigenfunction `φ ≢ 0` (strong sense of §2.1 per component)
  for `λ_1` with `φ_k ≥ 0` on `Ω̄_T` for every `k`. Item 2: `λ_1 ≤ Re μ` for every eigenvalue
  `μ ∈ ℂ` of (3.9) (`IsPeriodicParabolicSystemEigenvalue`). -/
theorem lamlou_thm_3_2_1 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ} (hK : 1 ≤ K)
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
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l) :
    ∃ lam1 : ℝ,
      (∃ φ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        (∃ k, ∃ X ∈ Ω ×ˢ Set.Ioc 0 T, φ k X ≠ 0) ∧
        (∀ k, ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, 0 ≤ φ k X) ∧
        ∀ k, IsPeriodicParabolicStrongSolution Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k)
          (φ k) (fun X => ∑ l, C X k l * φ l X + lam1 * φ k X)) ∧
      ∀ μ : ℂ, IsPeriodicParabolicSystemEigenvalue Ω T a b C p p0 μ → lam1 ≤ μ.re :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_3_2_1 hK hset hC hper hpper hp hcoop
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
