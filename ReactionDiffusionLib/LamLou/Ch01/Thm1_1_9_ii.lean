/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
import ReactionDiffusionLib.Proof.LamLou_1_1_9_ii

/-!
# Strong maximum principle, part 2 (Lam–Lou, Theorem 1.1.9)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 1.1.9
(Strong Maximum Principle) (p. 8). In the book: let `u_t + L u ≤ 0` in `Ω_T` and `B u ≤ 0` on
`SΩ_T` in the generalized sense. 1. If `u(x, 0) ≤ 0` in `Ω`, then `u ≤ 0` in `Ω_T`. 2. If
moreover `u(x_0, t_0) = 0` at some `(x_0, t_0) ∈ Ω̄ × (0, T]`, then `u ≡ 0` in `Ω̄ × (0, t_0]`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_1_1_9_ii`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.1.9, pp. 8–9.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 1.1.9, part 2** (p. 8). The hypotheses of part 1 and `u(x_0, t_0) = 0` for
some `(x_0, t_0) ∈ Ω̄ × (0, T]`. Conclusion: `u ≡ 0` in `Ω̄ × (0, t_0]`. -/
theorem lamlou_thm_1_1_9_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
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
    (h0 : ∀ x ∈ Ω, u (x, 0) ≤ 0)
    {X₀ : EuclideanSpace ℝ (Fin N) × ℝ} (hX₀ : X₀ ∈ closure Ω ×ˢ Ioc 0 T) (hX₀0 : u X₀ = 0) :
    ∀ X ∈ closure Ω ×ˢ Ioc 0 X₀.2, u X = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_1_1_9_ii hset hu_cont hu hB h0 hX₀ hX₀0
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
