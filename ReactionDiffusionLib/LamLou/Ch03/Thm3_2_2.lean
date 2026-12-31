/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemPrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_3_2_2

/-!
# Strong form: cooperative periodic-parabolic systems (Lam–Lou, Theorem 3.2.2, p. 63)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 3.2.2
(p. 63). In the book: if `a_k^{ij}, b_k^i, c_{kℓ}, p_k^i, p_k^0` are continuous and
`T`-periodic, and `inf_{Ω_T} c_{kℓ} > 0` for `k ≠ ℓ`, then the periodic-parabolic eigenvalue
problem (3.9) has a principal eigenvalue `λ_1`, meaning:
1. `λ_1 ∈ ℝ` is a simple eigenvalue of (3.9);
2. `λ_1 < inf_{λ≠λ_1} Re λ`;
3. an eigenfunction for `λ_1` can be chosen with every component strictly positive in `Ω̄_T`;
4. an eigenvalue `λ` of (3.9) having a componentwise nonnegative eigenfunction equals `λ_1`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_2`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1, p. 59;
  §3.2.1, pp. 62–64.
-/

public section

namespace ReactionDiffusionLib.LamLou

open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 3.2.2** (p. 63).
In the book: if `a_k^{ij}, b_k^i, c_{kℓ}, p_k^i, p_k^0` are continuous and
`T`-periodic, and `inf_{Ω_T} c_{kℓ} > 0` for `k ≠ ℓ`, then the periodic-parabolic eigenvalue
problem (3.9) has a principal eigenvalue `λ_1`, meaning:
1. `λ_1 ∈ ℝ` is a simple eigenvalue of (3.9);
2. `λ_1 < inf_{λ≠λ_1} Re λ`;
3. an eigenfunction for `λ_1` can be chosen with every component strictly positive in `Ω̄_T`;
4. an eigenvalue `λ` of (3.9) having a componentwise nonnegative eigenfunction equals `λ_1`.

Encoding.
* The standing setting of §3.1 (p. 59) for each `k`: `IsParabolicObliqueSetting` for
  `L_k = −a_k^{ij} D_{ij} − b_k^j D_j` (no zero-order term, `c = 0`) and `B_k`; uniform
  ellipticity of each `L_k` is read from Chapter 1 ((1.3)). `K ≥ 1` (`k = 1, …, K`).
* `c_{kℓ}` continuous on `Ω̄_T`; `T`-periodicity of `a_k, b_k, c_{kℓ}` on `Ω̄ × ℝ` and of
  `p_k, p_k^0` on `∂Ω × ℝ`.
* `p_k`, `p_k^0` Lipschitz in `x` and Hölder of some order `θ ∈ (1/2, 1]` in `t` on `∂Ω × ℝ`
  (regularity for the `W^{2,1}_p` theory of oblique problems, as in
  `ReactionDiffusionLib.LamLou.lamlou_thm_2_1_1`); the book states continuity.
* `inf_{Ω_T} c_{kℓ} > 0` for `k ≠ ℓ`: some `ε > 0` with `ε ≤ c_{kℓ}` on `Ω_T` (no `sInf`).
* Items 1–4 are `IsPeriodicParabolicSystemPrincipalEigenvalue` (item 2 for the eigenvalues
  outside `λ_1 + (2π i / T) ℤ`). -/
theorem lamlou_thm_3_2_2 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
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
    (hcoop : ∀ k l, k ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, ε ≤ C X k l) :
    ∃ lam1 : ℝ, IsPeriodicParabolicSystemPrincipalEigenvalue Ω T a b C p p0 lam1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_3_2_2 hK hset hC hper hpper hp hcoop
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
