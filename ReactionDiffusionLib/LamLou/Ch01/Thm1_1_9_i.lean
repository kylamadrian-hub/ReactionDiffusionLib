/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
import ReactionDiffusionLib.Proof.LamLou_1_1_9_i

/-!
# Strong maximum principle, part 1 (Lam–Lou, Theorem 1.1.9)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 1.1.9
(Strong Maximum Principle) (p. 8). Assume `u_t + L u ≤ 0` in `Ω_T` and `B u ≤ 0` on `SΩ_T` in the
generalized sense. Part 1: `u(x, 0) ≤ 0` in `Ω` implies `u ≤ 0` in `Ω_T`. Part 2: if moreover
`u(x_0, t_0) = 0` at some `(x_0, t_0) ∈ Ω̄ × (0, T]`, then `u ≡ 0` in `Ω̄ × (0, t_0]`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_1_1_9_i`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.1.9, pp. 8–9.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 1.1.9, part 1** (p. 8). Standing assumptions with the oblique boundary
operator (`IsParabolicObliqueSetting`); `u ∈ C(Ω̄_T)` satisfies (1.8) with `f = 0`, `g = 0` in the
generalized sense (`IsParabolicGenSubsolution` on `Ω_T` and `IsParabolicGenBoundarySubsolution` on
`SΩ_T` with touching in `Ω̄_T`); `u(x, 0) ≤ 0` in `Ω`. Conclusion: `u ≤ 0` in `Ω_T`. -/
theorem lamlou_thm_1_1_9_i {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicObliqueSetting Ω T a b c p p0) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hB : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T) (closure Ω ×ˢ Icc 0 T) p p0
      (fun _ => 0) u)
    (h0 : ∀ x ∈ Ω, u (x, 0) ≤ 0) :
    ∀ X ∈ (Ω ×ˢ Ioc 0 T), u X ≤ 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_1_1_9_i hset hu_cont hu hB h0
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
