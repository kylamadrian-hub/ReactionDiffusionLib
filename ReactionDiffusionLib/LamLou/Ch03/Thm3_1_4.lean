/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
import ReactionDiffusionLib.Proof.LamLou_3_1_4

/-!
# Weak maximum principle for cooperative systems (Lam–Lou, Theorem 3.1.4, p. 60)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Theorem 3.1.4 (Weak maximum principle; p. 60): let `c_{kℓ} ∈ C(Ω̄_T)` with `c_{kℓ} ≥ 0` for
`k ≠ ℓ` (no irreducibility assumed). If `(u_k)_{k=1}^K` satisfies (3.3), `u_k(x, 0) ≤ 0` for
`x ∈ Ω`, `1 ≤ k ≤ K`, and (3.4), `(u_k)_t + L_k u_k ≤ c_{kℓ} u_ℓ` in `Ω_T` and `B_k u_k ≤ 0` on
`SΩ_T` in the generalized sense, then `u_k ≤ 0` in `Ω_T` for every `k`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_3_1_4`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1,
  pp. 59–62; Definition 1.1.1, pp. 4–5.
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 3.1.4** (p. 60). In the book: let `c_{kℓ} ∈ C(Ω̄_T)` with `c_{kℓ} ≥ 0`
for `k ≠ ℓ` (no irreducibility assumed). If `(u_k)_{k=1}^K` satisfies (3.3), `u_k(x, 0) ≤ 0`
for `x ∈ Ω`, `1 ≤ k ≤ K`, and (3.4), `(u_k)_t + L_k u_k ≤ c_{kℓ} u_ℓ` in `Ω_T` and
`B_k u_k ≤ 0` on `SΩ_T` in the generalized sense, then `u_k ≤ 0` in `Ω_T` for every `k`.

Encoding.
* Standing setting of §3.1 for each `k`: `IsParabolicObliqueSetting` for `L_k` (`c = 0`) and
  `B_k = p_k^i D_i + p_k^0`; `c_{kℓ} ∈ C(Ω̄_T)`, `c_{kℓ} ≥ 0` (`k ≠ ℓ`) on `Ω_T`.
* `u_k ∈ C(Ω̄_T)`; (3.4) in the generalized sense is Definition 1.1.1(5) for each `k` (interior
  part `IsParabolicGenSubsolution` on `Ω_T`, boundary part `IsParabolicGenBoundarySubsolution` on
  `SΩ_T` with touching in `Ω̄_T`, `g = 0`), as in `lamlou_thm_1_1_9_i`. Definition 3.1.1 (pp. 59–60)
  is the generalized sense of Chapter 1 ("We recall the notion of a generalized subsolution, as
  introduced in Chapter 1"), used through `IsParabolicGenSubsolution` (touching from below, `θ ≤ u`,
  as in Definition 1.1.1(3); the printed "`ũ ≥ u` in `U`" is read as `ũ ≤ u`, the Chapter 1
  convention) with `f(x, t, s, ξ) = ∑_ℓ c_{kℓ}(x, t) u_ℓ(x, t)` for the `k`-th equation. -/
theorem lamlou_thm_3_1_4 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l)
    {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Set.Icc 0 T))
    (h0 : ∀ k, ∀ x ∈ Ω, u k (x, 0) ≤ 0)
    (hu : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Set.Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => ∑ l, C X k l * u l X) (u k))
    (hB : ∀ k, IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p k) (p0 k) (fun _ => 0) (u k)) :
    ∀ k, ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, u k X ≤ 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_3_1_4 hset hC hcoop hu_cont h0 hu hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
