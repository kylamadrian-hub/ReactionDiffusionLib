/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Final

/-!
# Provider of the periodic-parabolic principal eigenvalue (Lam–Lou, Thm 2.1.1)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_2_1_1`.
Exports `ReactionDiffusionLib.Proof.lamlou_thm_2_1_1` with exactly the type of that statement.

Proof: `LamLou.Internal.Ch02Eig.exists_principal`. The periodic hypotheses are translated into
the evolution setting; the period map on the closure of liftable initial values is compact and
strongly positive, and the strong Krein–Rutman theorem gives the principal eigenvalue
`λ₁ = -(log r)/T`, a positive periodic eigenfunction, simplicity and the uniform spectral gap.
The case `N = 0` is an ordinary differential equation.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 2.1.1.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou


/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_2_1_1`. -/
theorem lamlou_thm_2_1_1 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + T) = a (x, t) ∧ b (x, t + T) = b (x, t) ∧ c (x, t + T) = c (x, t))
    (hpper : ∀ x ∈ frontier Ω, ∀ t : ℝ, p (x, t + T) = p (x, t) ∧ p0 (x, t + T) = p0 (x, t))
    (hp : ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p (x, t) - p (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 (x, t) - p0 (y, s)| ≤ L * (dist x y + |t - s| ^ θ)) :
    ∃ lam1 : ℝ, IsPeriodicParabolicPrincipalEigenvalue Ω T a b c p p0 lam1 :=
  LamLou.Internal.Ch02Eig.exists_principal hset hper hpper hp

end ReactionDiffusionLib.Proof

end
