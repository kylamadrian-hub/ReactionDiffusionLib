/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySupersolution
import ReactionDiffusionLib.Proof.LamLou_3_3_1_ii

/-!
# Theorem 3.3.1, last part (Lam–Lou, p. 69)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 3.3.1,
last part (p. 69). In the book: let `c_{kℓ} ∈ C(Ω̄_T)` with `c_{12}, c_{21} ≤ 0`, and let `(u, v)`
satisfy, for each `k`, `u(x, 0) ≤ 0 ≤ v(x, 0)` in `Ω` and (3.20)
`u_t + ℒ_1 u ≤ c_{11} u + c_{12} v` in `Ω_T`, `v_t + ℒ_2 v ≥ c_{21} u + c_{22} v` in `Ω_T`,
`ℬ_1 u ≤ 0` and `ℬ_2 v ≥ 0` on `SΩ_T`, in the generalized sense. Then `u ≤ 0` and `v ≥ 0` in
`Ω_T`, and: 1. if `u(x_0, t_0) = 0` at some `(x_0, t_0) ∈ Ω_T`, then `u ≡ 0` in
`Ω × [0, t_0]`; 2. if `v(x_0, t_0) = 0` at some `(x_0, t_0) ∈ Ω_T`, then `v ≡ 0` in
`Ω × [0, t_0]`. If moreover "both `c_{12}, c_{21}` are nonnegative and nontrivial", then
`min{−u(x_0, t_0), v(x_0, t_0)} = 0` at some `(x_0, t_0)` gives `u ≡ v ≡ 0` in `Ω × [0, t_0]`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_3_3_1_ii`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 3.3.1,
  last part, p. 69; §3.1, p. 59.
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 3.3.1, last part** (p. 69). In the book: let `c_{kℓ} ∈ C(Ω̄_T)` with
`c_{12}, c_{21} ≤ 0`, and let `(u, v)` satisfy, for each `k`, `u(x, 0) ≤ 0 ≤ v(x, 0)` in `Ω` and
(3.20) `u_t + ℒ_1 u ≤ c_{11} u + c_{12} v` in `Ω_T`, `v_t + ℒ_2 v ≥ c_{21} u + c_{22} v` in
`Ω_T`, `ℬ_1 u ≤ 0` and `ℬ_2 v ≥ 0` on `SΩ_T`, in the generalized sense. Then `u ≤ 0` and `v ≥ 0`
in `Ω_T`, and: 1. if `u(x_0, t_0) = 0` at some `(x_0, t_0) ∈ Ω_T`, then `u ≡ 0` in
`Ω × [0, t_0]`; 2. if `v(x_0, t_0) = 0` at some `(x_0, t_0) ∈ Ω_T`, then `v ≡ 0` in
`Ω × [0, t_0]`. If moreover "both `c_{12}, c_{21}` are nonnegative and nontrivial", then
`min{−u(x_0, t_0), v(x_0, t_0)} = 0` at some `(x_0, t_0)` gives `u ≡ v ≡ 0` in `Ω × [0, t_0]`.

Encoding.
* `K = 2` (§3.3); standing setting of §3.1 for each `k` (`IsParabolicObliqueSetting` for `ℒ_k =
  −a_k^{ij} D_{ij} − b_k^j D_j`, `c = 0`, and `ℬ_k = p_k^i D_i + p_k^0`), as in
  `lamlou_thm_3_1_4`; `C X k ℓ = c_{kℓ}(X)` (indices `0, 1` for `1, 2`); `c_{kℓ} ∈ C(Ω̄_T)`;
  `c_{12}, c_{21} ≤ 0` on `Ω_T`.
* `u, v ∈ C(Ω̄_T)`; (3.20) in the generalized sense (Definition 3.1.1 = Definition 1.1.1(5)): `u` a
  generalized subsolution and `v` a generalized supersolution of their equations in `Ω_T`
  (right-hand sides `c_{11} u + c_{12} v`, `c_{21} u + c_{22} v` evaluated at the touching point),
  `ℬ_1 u ≤ 0`, `ℬ_2 v ≥ 0` on `SΩ_T` with touching in `Ω̄_T`.
* `Ω × [0, t_0]` as printed (`x ∈ Ω`, `0 ≤ t ≤ t_0`; `t = 0` follows by continuity).
* "Both `c_{12}, c_{21}` are nonnegative and nontrivial" is stated as `c_{12} < 0` and
  `c_{21} < 0` at every point of `Ω_T` (the sign of the standing assumption
  `c_{12}, c_{21} ≤ 0`; strict negativity is required at every point, since `c_{21} < 0` only
  for small times does not give the conclusion). Pointwise negativity suffices by a local
  touching argument; an argument through Theorem 3.1.2 would use the stronger
  `inf_{Ω_T}(−c_{12}), inf_{Ω_T}(−c_{21}) > 0`. -/
theorem lamlou_thm_3_3_1_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hcomp : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, C X 0 1 ≤ 0 ∧ C X 1 0 ≤ 0)
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Set.Icc 0 T))
    (hv_cont : ContinuousOn v (closure Ω ×ˢ Set.Icc 0 T))
    (h0 : ∀ x ∈ Ω, u (x, 0) ≤ 0 ∧ 0 ≤ v (x, 0))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Set.Ioc 0 T) (a 0) (b 0) (fun _ => 0)
      (fun X _ _ => C X 0 0 * u X + C X 0 1 * v X) u)
    (hv : IsParabolicGenSupersolution (Ω ×ˢ Set.Ioc 0 T) (a 1) (b 1) (fun _ => 0)
      (fun X _ _ => C X 1 0 * u X + C X 1 1 * v X) v)
    (huB : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p 0) (p0 0) (fun _ => 0) u)
    (hvB : IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p 1) (p0 1) (fun _ => 0) v)
    (hneg : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, C X 0 1 < 0 ∧ C X 1 0 < 0) :
    ∀ X₀ ∈ Ω ×ˢ Set.Ioc 0 T, min (-u X₀) (v X₀) = 0 →
      ∀ X ∈ Ω ×ˢ Set.Icc 0 X₀.2, u X = 0 ∧ v X = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_3_3_1_ii
      hset hC hcomp hu_cont hv_cont h0 hu hv huB hvB hneg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
