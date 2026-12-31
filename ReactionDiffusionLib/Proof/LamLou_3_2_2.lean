/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.Final

/-!
# Provider of Lam–Lou, Thm 3.2.2

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_2`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_3_2_2` with exactly the type of that statement.

Proof: `LamLou.Internal.Ch03Per2.exists_strong_principal`, by strong positivity of the period map
and the strong Krein–Rutman theorem on the closure of liftable tuples.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 3.2.2.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou
open scoped NNReal

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_2`. -/
theorem lamlou_thm_3_2_2 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ} (hK : 1 ≤ K)
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t))
    (hpper : ∀ k, ∀ x ∈ frontier Ω, ∀ t : ℝ,
      p k (x, t + T) = p k (x, t) ∧ p0 k (x, t + T) = p0 k (x, t))
    (hp : ∀ k, ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p k (x, t) - p k (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 k (x, t) - p0 k (y, s)| ≤ L * (dist x y + |t - s| ^ θ))
    (hcoop : ∀ k l, k ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, ε ≤ C X k l) :
    ∃ lam1 : ℝ, IsPeriodicParabolicSystemPrincipalEigenvalue Ω T a b C p p0 lam1 :=
  LamLou.Internal.Ch03Per2.exists_strong_principal hK hset hC hper hpper hp hcoop

end ReactionDiffusionLib.Proof

end
