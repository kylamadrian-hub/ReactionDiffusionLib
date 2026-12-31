/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySupersolution
import ReactionDiffusionLib.LamLou.Internal.Ch03Comp.MaxPrinciple

/-!
# Provider of Lam–Lou, Theorem 3.3.1, first part

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_3_3_1_i`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_3_3_1_i` with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_3_3_1_i`. -/
theorem lamlou_thm_3_3_1_i {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hcomp : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, C X 0 1 ≤ 0 ∧ C X 1 0 ≤ 0)
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Set.Icc 0 T))
    (hv_cont : ContinuousOn v (closure Ω ×ˢ Set.Icc 0 T))
    (h0 : ∀ x ∈ Ω, u (x, 0) ≤ 0 ∧ 0 ≤ v (x, 0))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Set.Ioc 0 T) (a 0) (b 0) (fun _ => 0)
      (fun X _ _ => C X 0 0 * u X + C X 0 1 * v X) u)
    (hv : IsParabolicGenSupersolution (Ω ×ˢ Set.Ioc 0 T) (a 1) (b 1) (fun _ => 0)
      (fun X _ _ => C X 1 0 * u X + C X 1 1 * v X) v)
    (huB : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p 0) (p0 0) (fun _ => 0) u)
    (hvB : IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p 1) (p0 1) (fun _ => 0) v) :
    (∀ X ∈ Ω ×ˢ Set.Ioc 0 T, u X ≤ 0 ∧ 0 ≤ v X) ∧
      (∀ X₀ ∈ Ω ×ˢ Set.Ioc 0 T, u X₀ = 0 → ∀ X ∈ Ω ×ˢ Set.Icc 0 X₀.2, u X = 0) ∧
      ∀ X₀ ∈ Ω ×ˢ Set.Ioc 0 T, v X₀ = 0 → ∀ X ∈ Ω ×ˢ Set.Icc 0 X₀.2, v X = 0 :=
  Internal.Ch03Comp.thm_3_3_1_i hset hC hcomp hu_cont hv_cont h0 hu hv huB hvB

end ReactionDiffusionLib.Proof

end
