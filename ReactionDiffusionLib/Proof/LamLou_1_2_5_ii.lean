/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.Main125

/-!
# Provider of the Harnack inequality up to the boundary (Lam–Lou, Theorem 1.2.5, (1.18))

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_1_2_5_ii`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_1_2_5_ii` with exactly the type of that statement.

Proof: `Internal.Ch01Harnack.lamlou_125ii`. For the fixed coefficients and `T`, compactness gives
an ellipticity constant, a bound `Λ` and an obliqueness constant `κ` (the modulus makes `p`,
`p⁰` continuous on `∂Ω × [0, T]`, where `p · n > 0`). For `N ≥ 1` the chain of J. Húska,
J. Differential Equations 226 (2006), (3.13)–(3.26) (boundary local maximum principle and
boundary weak Harnack inequality near `∂Ω`, interior Harnack inequality with lag) gives
`u(x, s) ≤ C u(y, t)` for lags in `[ℓ, 2ℓ]`, iterated to every lag `t − s ≥ δ`; `t = T` follows by
continuity. For `N = 0` the equation is an ODE.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.2.5, (1.18), p. 12.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Filter Topology TauCeti.PDE

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_1_2_5_ii`. -/
theorem lamlou_thm_1_2_5_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : LamLou.IsParabolicObliqueSetting Ω T a b c p p0)
    (hmod : ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ X ∈ frontier Ω ×ˢ Icc 0 T, ∀ Y ∈ frontier Ω ×ˢ Icc 0 T,
        ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContinuousOn u (closure Ω ×ˢ Icc 0 T) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ Ω ×ˢ Ioo 0 T →
        LamLou.IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), 0 ≤ u X) →
      LamLou.IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T) p p0
        (fun _ => 0) u →
      LamLou.IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T) p p0
        (fun _ => 0) u →
      ∀ s t : ℝ, s ∈ Icc 0 T → t ∈ Icc 0 T → δ ≤ s → δ ≤ t - s →
        ∀ x ∈ Ω, ∀ y ∈ Ω, u (x, s) ≤ C₁ * u (y, t) :=
  LamLou.Internal.Ch01Harnack.lamlou_125ii hset hmod δ hδ

end ReactionDiffusionLib.Proof

end
