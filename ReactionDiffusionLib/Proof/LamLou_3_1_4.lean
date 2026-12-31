/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
import ReactionDiffusionLib.LamLou.Internal.Ch03Max.WeakMaxMain

/-!
# Provider of Lam–Lou, Thm 3.1.4

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_3_1_4`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_3_1_4` with exactly the type of that statement.

Proof: `LamLou.Internal.Ch03Max.weak_max`, by a first-time argument for the perturbed functions u_k
− εe^{Mt} and the scalar strong maximum principle.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 3.1.4.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_3_1_4`. -/
theorem lamlou_thm_3_1_4 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l)
    {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Set.Icc 0 T))
    (h0 : ∀ k, ∀ x ∈ Ω, u k (x, 0) ≤ 0)
    (hu : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Set.Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => ∑ l, C X k l * u l X) (u k))
    (hB : ∀ k, IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p k) (p0 k) (fun _ => 0) (u k)) :
    ∀ k, ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, u k X ≤ 0 :=
  LamLou.Internal.Ch03Max.weak_max hset hC hcoop hu_cont h0 hu hB

end ReactionDiffusionLib.Proof

end
