/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.Weak

/-!
# Provider of Lam–Lou, Thm 3.2.1

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_1`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_3_2_1` with exactly the type of that statement.

Proof: `LamLou.Internal.Ch03Per.exists_weak_principal`, by Krein–Rutman applied to the period map of
the system on the closure of liftable tuples, the eigenfunction built from the eigenvector, and a
comparison with rotated combinations of a complex eigenfunction for the bound on the real parts.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 3.2.1.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou
open scoped NNReal

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_1`. -/
theorem lamlou_thm_3_2_1 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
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
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l) :
    ∃ lam1 : ℝ,
      (∃ φ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        (∃ k, ∃ X ∈ Ω ×ˢ Set.Ioc 0 T, φ k X ≠ 0) ∧
        (∀ k, ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, 0 ≤ φ k X) ∧
        ∀ k, IsPeriodicParabolicStrongSolution Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k)
          (φ k) (fun X => ∑ l, C X k l * φ l X + lam1 * φ k X)) ∧
      ∀ μ : ℂ, IsPeriodicParabolicSystemEigenvalue Ω T a b C p p0 μ → lam1 ≤ μ.re :=
  LamLou.Internal.Ch03Per.exists_weak_principal hK hset hC hper hpper hp hcoop

end ReactionDiffusionLib.Proof

end
