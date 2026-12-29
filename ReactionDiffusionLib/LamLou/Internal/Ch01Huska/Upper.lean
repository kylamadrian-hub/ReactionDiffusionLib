/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.WMPMain
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Zero

/-!
# The one-sided exponential bound in all dimensions (internal)

`upper_all`: `u ≤ e^{k t} M` on `Ω̄ × [0, T]` for every `N` (`wmp_upper` for `N ≥ 1`,
`zero_upper` for `N = 0`), in the form of the hypotheses of the frozen statements modelled on
Húska 2006, Lemmas 3.1 and 3.2.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.upper_all`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE
open scoped RealInnerProductSpace

/-- **One-sided exponential bound** for every `N`. -/
theorem upper_all {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain Ω) {T lam Λ k M : ℝ} (hlam : 0 < lam)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hco : CoeffBd Ω T lam Λ a b c)
    (hck : ∀ X ∈ Ω ×ˢ Ioo 0 T, c X ≤ k) (hu : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsol : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 T →
      LamLou.IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u)
    (hB : LamLou.IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) p p0
      (fun _ => 0) u)
    (hobl : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
      0 < inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ 0 ≤ p0 X)
    (hM : 0 ≤ M) (h0 : ∀ x ∈ Ω, u (x, 0) ≤ M) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, u (x, t) ≤ Real.exp (k * t) * M := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exact zero_upper hN hck hu hsol hM h0
  · exact wmp_upper hN hΩ hlam hco hck hu hsol hB hobl hM h0

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska
