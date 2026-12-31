/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch02Large.Large
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Lem221Parts

/-!
# Provider of Lam–Lou, Remark 2.2.12 (p. 45)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_12`.
Exports `ReactionDiffusionLib.Proof.lamlou_rem_2_2_12` with exactly the type of that statement.

For `N ≥ 1` the claim is `Internal.Ch02Large.monotoneOn_lam_large` (continuity of `c` suffices);
for `N = 0` the domain is a point, `c` does not depend on `x` and `λ₁(d) = −∫_0^1 c` for every
`d` (`Internal.Ch02Qual.lam1_eq_of_indep`). The time-regularity hypothesis `hct` is not used.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_12`. -/
theorem lamlou_rem_2_2_12 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (_hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    (_hct : ∃ ct : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      MemLp ct 2 (volume.restrict (Ω ×ˢ Set.Ioo 0 1)) ∧
      ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        c (x, t) = c (x, 0) + ∫ s in (0 : ℝ)..t, ct (x, s))
    {lam1 : ℝ → ℝ}
    (hlam1 : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam1 d)) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ MonotoneOn lam1 (Set.Ioi d₀) := by
  obtain ⟨K, hK⟩ := hc
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · -- `N = 0`: `Ω` is a point, so `c` does not depend on `x` and `λ₁` is constant
    subst hN0
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    have hind : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ, c (x, t) = c (y, t) := fun x _ y _ t => by
      rw [Subsingleton.elim x y]
    refine ⟨1, one_pos, fun d₁ h₁ d₂ h₂ _ => ?_⟩
    have h₁' : (0 : ℝ) < d₁ := one_pos.trans h₁
    have h₂' : (0 : ℝ) < d₂ := one_pos.trans h₂
    rw [Internal.Ch02Qual.lam1_eq_of_indep hΩ hα ⟨K, hK⟩ (hlam1 d₁ h₁') hind hx₀,
      Internal.Ch02Qual.lam1_eq_of_indep hΩ hα ⟨K, hK⟩ (hlam1 d₂ h₂') hind hx₀]
  · exact Internal.Ch02Large.monotoneOn_lam_large hN hΩ (hK.continuousOn hα) hcper hlam1

end ReactionDiffusionLib.Proof

end
