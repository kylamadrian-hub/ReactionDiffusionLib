/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Weak

/-!
# Provider of Lam–Lou, Remark 1.1.4

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_1_1_4`. Exports
`ReactionDiffusionLib.Proof.lamlou_rem_1_1_4` with exactly the type of that statement.

Proof: Theorem 1.1.3(2) for `u` and for `−u`, a generalized subsolution since `u` is a
generalized supersolution (`Internal.Ch01Cmp.exists_abs_le_of_genSub_genSuper`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 1.1.4, p. 6.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

/-- **Lam–Lou, Remark 1.1.4** (provider). -/
theorem lamlou_rem_1_1_4 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicSetting Ω T a b c) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsub : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hsuper : IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hc : ∀ X ∈ (Ω ×ˢ Ioc 0 T), c X ≤ 0) :
    ∀ X ∈ (closure Ω ×ˢ Icc 0 T), ∃ Y ∈ ((closure Ω ×ˢ Icc 0 T) \ (Ω ×ˢ Ioc 0 T)),
      |u X| ≤ |u Y| := by
  exact exists_abs_le_of_genSub_genSuper hset hu_cont hsub hsuper hc

end ReactionDiffusionLib.Proof

end
