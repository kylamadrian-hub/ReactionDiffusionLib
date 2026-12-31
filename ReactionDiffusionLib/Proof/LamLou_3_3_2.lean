/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch03Comp.Eigen

/-!
# Provider of Lam–Lou, Theorem 3.3.2

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_3_3_2`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_3_3_2` with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_3_3_2`. -/
theorem lamlou_thm_3_3_2 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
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
    (hcomp : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, C X 0 1 ≤ 0 ∧ C X 1 0 ≤ 0) :
    ∃ lam1 : ℝ,
      (∃ φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (∃ X ∈ Ω ×ˢ Set.Ioc 0 T, φ X ≠ 0 ∨ ψ X ≠ 0) ∧
        (∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, φ X ≤ 0 ∧ 0 ≤ ψ X) ∧
        IsPeriodicParabolicStrongSolution Ω T (a 0) (b 0) (fun _ => 0) (p 0) (p0 0) φ
          (fun X => C X 0 0 * φ X + C X 0 1 * ψ X + lam1 * φ X) ∧
        IsPeriodicParabolicStrongSolution Ω T (a 1) (b 1) (fun _ => 0) (p 1) (p0 1) ψ
          (fun X => C X 1 0 * φ X + C X 1 1 * ψ X + lam1 * ψ X)) ∧
      ∀ μ : ℂ, IsPeriodicParabolicSystemEigenvalue Ω T a b C p p0 μ → lam1 ≤ μ.re :=
  Internal.Ch03Comp.thm_3_3_2 hset hC hper hpper hp hcomp

end ReactionDiffusionLib.Proof

end
