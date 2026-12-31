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
# Provider of Lam–Lou, Theorem 1.1.3, part 1

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_1_1_3_i`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_1_1_3_i` with exactly the type of that statement.

Proof: the comparison core `Internal.Ch01Cmp.le_of_data` with `w₂ = 0`
(`Internal.Ch01Cmp.le_const_of_genSub` with `M = 0`): at a positive maximum of `e^{−λt} u`,
`λ > sup c`, the touching function contradicts `θ_t + L θ ≤ 0`; on `PΩ_T`, `u ≤ 0`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.1.3, part 1, p. 6.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

/-- **Lam–Lou, Theorem 1.1.3, part 1** (provider). -/
theorem lamlou_thm_1_1_3_i {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicSetting Ω T a b c) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hPu : ∀ X ∈ ((closure Ω ×ˢ Icc 0 T) \ (Ω ×ˢ Ioc 0 T)), u X ≤ 0) :
    ∀ X ∈ (Ω ×ˢ Ioc 0 T), u X ≤ 0 := by
  intro X hX
  exact le_const_of_genSub hset hu_cont hu (M := 0) (fun _ _ => by simp) hPu X
    ⟨subset_closure hX.1, hX.2.1.le, hX.2.2⟩

end ReactionDiffusionLib.Proof

end
