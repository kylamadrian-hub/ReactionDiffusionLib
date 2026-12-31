/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
import ReactionDiffusionLib.Proof.LamLou_1_2_5_ii

/-!
# Harnack inequality up to the boundary (Lam–Lou, Theorem 1.2.5, (1.18))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 1.2.5
(Interior Harnack's inequality) (pp. 11–12). In the book: let
`u ∈ W^{2,1}_{N+1,loc}(Ω × (0, T)) ∩ C(Ω̄_T)` be a strong solution of `u_t + L u = 0` in
`Ω × (0, T)`, nonnegative on `Ω_T`. For every compact `K ⊂ Ω` and `δ > 0` there is `C_1 = C_1(K)`
with (1.17) `sup_K u(·, s) ≤ C_1 inf_K u(·, t)` for all `s, t ∈ [0, T]` with `s ≥ δ`, `t − s ≥ δ`.
If in addition `u ∈ C^{1,0}(Ω̄_T)` and `B u = 0` on `SΩ_T` in the classical sense, then `C_1` can be
taken independent of `K`: (1.18) `sup_Ω u(·, s) ≤ C_1 inf_Ω u(·, t)` for all `s, t ∈ [0, T]` with
`s ≥ δ`, `t − s ≥ δ`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_1_2_5_ii`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.2.5, (1.17), (1.18), pp. 11–12.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Filter Topology

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 1.2.5, (1.18)** (p. 12). Standing assumptions with the oblique boundary
operator. `C_1` is chosen after `δ` and before `u` (independent of `K` and of `u`). Additional
hypotheses: `u ∈ C^{1,0}(Ω̄_T)` and `B u = 0` on `SΩ_T` classically (Definition 1.1.1(2), both
inequalities), and a uniform modulus of continuity `ω` of `p` and `p^0` on `∂Ω × [0, T]` (`ω(r) → 0`
as `r → 0⁺`, `|p(X) − p(Y)| ≤ ω(dist(X, Y))`, the same for `p^0`; for fixed `T` this is continuity
on the compact set `∂Ω × [0, T]`); none is stated in Chapter 1, and the source of the boundary
Harnack inequality (J. Húska, J. Differential Equations 226 (2006), (1.7)–(1.9)) needs control of
the local oscillation of the direction of `p`, which a modulus together with `p · n > 0` on the
compact set `∂Ω × [0, T]` provides. -/
theorem lamlou_thm_1_2_5_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hmod : ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ X ∈ frontier Ω ×ˢ Icc 0 T, ∀ Y ∈ frontier Ω ×ˢ Icc 0 T,
        ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContinuousOn u (closure Ω ×ˢ Icc 0 T) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ Ω ×ˢ Ioo 0 T →
        IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), 0 ≤ u X) →
      IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T) p p0
        (fun _ => 0) u →
      IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T) p p0
        (fun _ => 0) u →
      ∀ s t : ℝ, s ∈ Icc 0 T → t ∈ Icc 0 T → δ ≤ s → δ ≤ t - s →
        ∀ x ∈ Ω, ∀ y ∈ Ω, u (x, s) ≤ C₁ * u (y, t) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_1_2_5_ii hset hmod δ hδ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
