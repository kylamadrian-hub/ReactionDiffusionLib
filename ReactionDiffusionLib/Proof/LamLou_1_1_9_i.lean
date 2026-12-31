/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Weak

/-!
# Provider of Lam–Lou, Theorem 1.1.9, part 1

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_1_1_9_i`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_1_1_9_i` with exactly the type of that statement.

Proof: the comparison core with the boundary weight `h` (`h ≤ 0`, `B h < 0` on `∂Ω`): at a
positive maximum of `e^{−λt} u + ε h` on `∂Ω × (0, T]` the oblique derivative of the touching
function `e^{−λt} θ + ε h` is nonnegative, against `B θ ≤ 0`, `B h < 0`; no Hopf lemma
(`Internal.Ch01Cmp.nonpos_of_genSub_oblique`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.1.9, part 1, p. 8.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

/-- **Lam–Lou, Theorem 1.1.9, part 1** (provider). -/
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
    ∀ X ∈ (Ω ×ˢ Ioc 0 T), u X ≤ 0 := by
  intro X hX
  exact nonpos_of_genSub_oblique hset hu_cont hu hB h0 X
    ⟨subset_closure hX.1, hX.2.1.le, hX.2.2⟩

end ReactionDiffusionLib.Proof

end
