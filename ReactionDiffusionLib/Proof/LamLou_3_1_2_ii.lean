/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
import ReactionDiffusionLib.LamLou.Internal.Ch03Max.StrongMax

/-!
# Provider of Lam–Lou, Thm 3.1.2 (ii)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_3_1_2_ii`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_3_1_2_ii` with exactly the type of that statement.

Proof: `LamLou.Internal.Ch03Max.strong_max_all`, by a touching argument at the zero of one
component, then part (i) for every component.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 3.1.2 (ii).
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_3_1_2_ii`. -/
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
  LamLou.Internal.Ch03Max.strong_max_all hset hC hcoop hu_cont hu_nonpos hu hX0 hzero hpos

end ReactionDiffusionLib.Proof

end
