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
# Provider of Lam–Lou, Rem 3.1.3

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_3_1_3`. Exports
`ReactionDiffusionLib.Proof.lamlou_rem_3_1_3` with exactly the type of that statement.

Proof: `LamLou.Internal.Ch03Max.strong_max_irreducible`. The components that vanish up to the
time `t₀` give a zero block in the supremum matrix of the slice at `t₀`, which irreducibility
excludes.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 3.1.3.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_rem_3_1_3`. -/
theorem lamlou_rem_3_1_3 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}
    (hset : ∀ k, IsParabolicSetting Ω T (a k) (b k) (fun _ => 0))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l)
    (hirr : ∀ t ∈ Set.Ioc 0 T, ∃ M : Matrix (Fin K) (Fin K) ℝ,
      (∀ k l, IsLUB ((fun x => C (x, t) k l) '' Ω) (M k l)) ∧
      ∃ m : ℕ, 1 ≤ m ∧ ∃ α : ℝ, 0 < α ∧
        ∀ k l, 0 < ((α • (1 : Matrix (Fin K) (Fin K) ℝ) + M) ^ m) k l)
    {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Set.Icc 0 T))
    (hu_nonpos : ∀ k, ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, u k X ≤ 0)
    (hu : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Set.Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => ∑ l, C X k l * u l X) (u k))
    {k0 : Fin K} {X0 : EuclideanSpace ℝ (Fin N) × ℝ}
    (hX0 : X0 ∈ Ω ×ˢ Set.Ioc 0 T) (hzero : u k0 X0 = 0) :
    ∀ k, ∀ X ∈ Ω ×ˢ Set.Ioc 0 X0.2, u k X = 0 :=
  LamLou.Internal.Ch03Max.strong_max_irreducible hset hC hcoop hirr hu_cont hu_nonpos hu hX0 hzero

end ReactionDiffusionLib.Proof

end
