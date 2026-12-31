/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Weak

/-!
# Provider of Lam–Lou, Theorem 1.1.3, part 2

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_1_1_3_ii`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_1_1_3_ii` with exactly the type of that statement.

Proof: `M = max_{PΩ_T} u⁺` is attained at some `Y ∈ PΩ_T` (compact); the constant `M` is a
supersolution as `c M ≤ 0`, so the comparison core gives `u ≤ M`
(`Internal.Ch01Cmp.exists_le_max_of_genSub`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.1.3, part 2, p. 6.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

/-- **Lam–Lou, Theorem 1.1.3, part 2** (provider). -/
theorem lamlou_thm_1_1_3_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicSetting Ω T a b c) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hc : ∀ X ∈ (Ω ×ˢ Ioc 0 T), c X ≤ 0) :
    ∀ X ∈ (closure Ω ×ˢ Icc 0 T), ∃ Y ∈ ((closure Ω ×ˢ Icc 0 T) \ (Ω ×ˢ Ioc 0 T)),
      u X ≤ max (u Y) 0 := by
  exact exists_le_max_of_genSub hset hu_cont hu hc

end ReactionDiffusionLib.Proof

end
