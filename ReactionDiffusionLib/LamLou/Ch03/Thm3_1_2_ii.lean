/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
import ReactionDiffusionLib.Proof.LamLou_3_1_2_ii

/-!
# Strong maximum principle for cooperative systems (Lam–Lou, Theorem 3.1.2, part 2)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Theorem 3.1.2 (p. 60). In the book: let `c_{kℓ} ∈ C(Ω̄_T)` with `c_{kℓ} ≥ 0` for `k ≠ ℓ`, and assume
1. `u_k(x, t) ≤ 0` in `Ω_T` for `1 ≤ k ≤ K`;
2. `(u_k)_t + L_k u_k ≤ c_{kℓ} u_ℓ` in `Ω_T` in the generalized sense for `1 ≤ k ≤ K`;
3. `u_{k_0}(x_0, t_0) = 0` for some `k_0` and `(x_0, t_0) ∈ Ω_T`.
Then `u_{k_0} ≡ 0` in `Ω × (0, t_0]`. If moreover `inf_{Ω_T} c_{ij} > 0` whenever `i ≠ j`, then
`u_k ≡ 0` in `Ω × (0, t_0]` for every `k`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_3_1_2_ii`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1,
  pp. 59–62; Definition 1.1.1, pp. 4–5.
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 3.1.2, second conclusion** (p. 60).
In the book: let `c_{kℓ} ∈ C(Ω̄_T)` with `c_{kℓ} ≥ 0` for `k ≠ ℓ`, and assume
1. `u_k(x, t) ≤ 0` in `Ω_T` for `1 ≤ k ≤ K`;
2. `(u_k)_t + L_k u_k ≤ c_{kℓ} u_ℓ` in `Ω_T` in the generalized sense for `1 ≤ k ≤ K`;
3. `u_{k_0}(x_0, t_0) = 0` for some `k_0` and `(x_0, t_0) ∈ Ω_T`.
Then `u_{k_0} ≡ 0` in `Ω × (0, t_0]`. If moreover `inf_{Ω_T} c_{ij} > 0` whenever `i ≠ j`, then
`u_k ≡ 0` in `Ω × (0, t_0]` for every `k`.

Encoding.
* Standing setting of §3.1 for each `k`, interior part only (no boundary operator enters):
  `IsParabolicSetting` for `L_k = −a_k^{ij} D_{ij} − b_k^j D_j` (`c = 0`); uniform ellipticity
  read from Chapter 1 ((1.3)). `c_{kℓ} ∈ C(Ω̄_T)`; `c_{kℓ} ≥ 0` (`k ≠ ℓ`) on `Ω_T`.
* `u_k ∈ C(Ω̄_T)` (Definition 3.1.1). Definition 3.1.1 (pp. 59–60) is the generalized sense of
  Chapter 1 ("We recall the notion of a generalized subsolution, as introduced in Chapter 1"), used
  through `IsParabolicGenSubsolution` (touching from below, `θ ≤ u`, as in Definition 1.1.1(3); the
  printed "`ũ ≥ u` in `U`" is read as `ũ ≤ u`, the Chapter 1 convention) with
  `f(x, t, s, ξ) = ∑_ℓ c_{kℓ}(x, t) u_ℓ(x, t)` for the `k`-th equation.
* "`inf_{Ω_T} c_{ij} > 0` whenever `i ≠ j`": some `ε > 0` with `ε ≤ c_{ij}` on `Ω_T` (no `sInf`).
* Conclusion: `u_k = 0` on `Ω × (0, t_0]` for every `k`. -/
theorem lamlou_thm_3_1_2_ii {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}
    (hset : ∀ k, IsParabolicSetting Ω T (a k) (b k) (fun _ => 0))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l)
    {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Set.Icc 0 T))
    (hu_nonpos : ∀ k, ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, u k X ≤ 0)
    (hu : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Set.Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => ∑ l, C X k l * u l X) (u k))
    {k0 : Fin K} {X0 : EuclideanSpace ℝ (Fin N) × ℝ}
    (hX0 : X0 ∈ Ω ×ˢ Set.Ioc 0 T) (hzero : u k0 X0 = 0)
    (hpos : ∀ i j, i ≠ j → ∃ ε : ℝ, 0 < ε ∧ ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, ε ≤ C X i j) :
    ∀ k, ∀ X ∈ Ω ×ˢ Set.Ioc 0 X0.2, u k X = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_3_1_2_ii
      hset hC hcoop hu_cont hu_nonpos hu hX0 hzero hpos
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
