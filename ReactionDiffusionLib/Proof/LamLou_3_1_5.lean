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
import ReactionDiffusionLib.LamLou.Internal.Ch03Max.Comparison

/-!
# Provider of Lam–Lou, Thm 3.1.5

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_3_1_5`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_3_1_5` with exactly the type of that statement.

Proof: `LamLou.Internal.Ch03Max.comparison`. The difference of the two solutions satisfies a
linear cooperative system whose coefficients are difference quotients of `f` along a coordinate
path, and Theorem 3.1.4 for bounded coefficients applies.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 3.1.5.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_3_1_5`. -/
theorem lamlou_thm_3_1_5 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    {f : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → (Fin K → ℝ) → ℝ}
    (hf_diff : ∀ k, ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, Differentiable ℝ (f k X))
    (hf_C1 : ∀ k, ContinuousOn
      (fun z : (EuclideanSpace ℝ (Fin N) × ℝ) × (Fin K → ℝ) => fderiv ℝ (f k z.1) z.2)
      ((closure Ω ×ˢ Set.Icc 0 T) ×ˢ Set.univ))
    (hf_coop : ∀ k l, l ≠ k → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, ∀ w : Fin K → ℝ,
      Monotone (fun s => f k X (Function.update w l s)))
    {g : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {u0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {u v : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Set.Icc 0 T))
    (hv_cont : ∀ k, ContinuousOn (v k) (closure Ω ×ˢ Set.Icc 0 T))
    (hu : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Set.Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => f k X (fun l => u l X)) (u k))
    (huB : ∀ k, IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p k) (p0 k) (g k) (u k))
    (hv : ∀ k, IsParabolicGenSupersolution (Ω ×ˢ Set.Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => f k X (fun l => v l X)) (v k))
    (hvB : ∀ k, IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p k) (p0 k) (g k) (v k))
    (hu0 : ∀ k, ∀ x ∈ Ω, u k (x, 0) ≤ u0 k x) (hv0 : ∀ k, ∀ x ∈ Ω, u0 k x ≤ v k (x, 0)) :
    ∀ k, ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, u k X ≤ v k X :=
  LamLou.Internal.Ch03Max.comparison
    hset hf_diff hf_C1 hf_coop hu_cont hv_cont hu huB hv hvB hu0 hv0

end ReactionDiffusionLib.Proof

end
