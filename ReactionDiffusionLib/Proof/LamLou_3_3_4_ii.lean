/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySupersolution
import ReactionDiffusionLib.LamLou.Internal.Ch03Comp.StrongComparison

/-!
# Provider of Lam–Lou, Theorem 3.3.4, second part

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_3_3_4_ii`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_3_3_4_ii` with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_3_3_4_ii`. -/
theorem lamlou_thm_3_3_4_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → ℝ → ℝ}
    (hf₁ : ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, Differentiable ℝ (fun z : ℝ × ℝ => f₁ X z.1 z.2))
    (hf₂ : ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, Differentiable ℝ (fun z : ℝ × ℝ => f₂ X z.1 z.2))
    (hf₁C : ContinuousOn
      (fun w : (EuclideanSpace ℝ (Fin N) × ℝ) × (ℝ × ℝ) =>
        fderiv ℝ (fun z : ℝ × ℝ => f₁ w.1 z.1 z.2) w.2)
      ((closure Ω ×ˢ Set.Icc 0 T) ×ˢ Set.univ))
    (hf₂C : ContinuousOn
      (fun w : (EuclideanSpace ℝ (Fin N) × ℝ) × (ℝ × ℝ) =>
        fderiv ℝ (fun z : ℝ × ℝ => f₂ w.1 z.1 z.2) w.2)
      ((closure Ω ×ˢ Set.Icc 0 T) ×ˢ Set.univ))
    (hf₁v : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, ∀ s : ℝ, Antitone (fun w => f₁ X s w))
    (hf₂u : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, ∀ w : ℝ, Antitone (fun s => f₂ X s w))
    {g₁ g₂ u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu₁c : ContinuousOn u₁ (closure Ω ×ˢ Set.Icc 0 T))
    (hv₁c : ContinuousOn v₁ (closure Ω ×ˢ Set.Icc 0 T))
    (hu₂c : ContinuousOn u₂ (closure Ω ×ˢ Set.Icc 0 T))
    (hv₂c : ContinuousOn v₂ (closure Ω ×ˢ Set.Icc 0 T))
    (hu₁ : IsParabolicGenSubsolution (Ω ×ˢ Set.Ioc 0 T) (a 0) (b 0) (fun _ => 0)
      (fun X _ _ => f₁ X (u₁ X) (v₁ X)) u₁)
    (hv₁ : IsParabolicGenSupersolution (Ω ×ˢ Set.Ioc 0 T) (a 1) (b 1) (fun _ => 0)
      (fun X _ _ => f₂ X (u₁ X) (v₁ X)) v₁)
    (hu₁B : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p 0) (p0 0) g₁ u₁)
    (hv₁B : IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p 1) (p0 1) g₂ v₁)
    (hu₂ : IsParabolicGenSupersolution (Ω ×ˢ Set.Ioc 0 T) (a 0) (b 0) (fun _ => 0)
      (fun X _ _ => f₁ X (u₂ X) (v₂ X)) u₂)
    (hv₂ : IsParabolicGenSubsolution (Ω ×ˢ Set.Ioc 0 T) (a 1) (b 1) (fun _ => 0)
      (fun X _ _ => f₂ X (u₂ X) (v₂ X)) v₂)
    (hu₂B : IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p 0) (p0 0) g₁ u₂)
    (hv₂B : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p 1) (p0 1) g₂ v₂)
    (h0 : ∀ x ∈ Ω, u₁ (x, 0) ≤ u₂ (x, 0) ∧ v₂ (x, 0) ≤ v₁ (x, 0))
    (hf₁v' : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, ∀ s w : ℝ, 0 ≤ s → 0 ≤ w →
      deriv (fun w' => f₁ X s w') w < 0)
    (hf₂u' : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, ∀ s w : ℝ, 0 ≤ s → 0 ≤ w →
      deriv (fun s' => f₂ X s' w) s < 0)
    (hnn : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ u₁ X ∧ 0 ≤ v₂ X)
    (hne : ∃ x ∈ Ω, u₁ (x, 0) ≠ u₂ (x, 0) ∨ v₁ (x, 0) ≠ v₂ (x, 0)) :
    ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, u₁ X < u₂ X ∧ v₂ X < v₁ X :=
  Internal.Ch03Comp.thm_3_3_4_ii hset hf₁ hf₂ hf₁C hf₂C hf₁v hf₂u hu₁c hv₁c hu₂c hv₂c
    hu₁ hv₁ hu₁B hv₁B hu₂ hv₂ hu₂B hv₂B h0 hf₁v' hf₂u' hnn hne

end ReactionDiffusionLib.Proof

end
