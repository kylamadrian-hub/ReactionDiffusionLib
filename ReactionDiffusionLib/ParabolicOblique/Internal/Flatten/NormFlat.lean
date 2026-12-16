/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.ChainRuleFlat
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.NormBound

/-!
# Norm of a flattened function

Flattening layer of the bounded-domain assembly (forward direction).
The `W^{1,2}_p({y_k > 0})` norm of the flattened function `cut k y₀ r (u ∘ Ψ)` (with the
chain-rule derivatives) is at most the norm on the preimage of `Q` (`w12pNorm_cut_le`), hence
at most `C · ‖u‖_{W^{1,2}_p(Q)}` with the explicit constant of
`ChangeOfVariables.w12pNorm_chain_le` (`w12pNorm_cut_le_mul`).

The reverse direction (from the half-space back to `Q`) is `w12pNorm_chain_le` on the
half-space for the forward chart `Φ` of `exists_flat_chart_pair`, together with
`ChangeOfVariables.IsW12pSobolev.comp_spaceMap_halfCyl`.

## References

- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  2008, Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The flat norm is at most the norm on the preimage of `Q`. -/
theorem w12pNorm_cut_le {k : Fin d} {Q : Set (ℝ × (Fin d → ℝ))} {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {y₀ : Fin d → ℝ} {r : ℝ} (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k)
    (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (p : ℝ≥0∞)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    w12pNorm p (halfCyl k) (cut k y₀ r fun z => u (spaceMap Ψ z)) (cut k y₀ r (chainDT ut Ψ))
        (fun i => cut k y₀ r (chainDX ux Ψ DΨ i))
        (fun i j => cut k y₀ r (chainDXX ux uxx Ψ DΨ i j)) ≤
      w12pNorm p (spaceMap Ψ ⁻¹' Q) (fun z => u (spaceMap Ψ z)) (chainDT ut Ψ)
        (chainDX ux Ψ DΨ) (chainDXX ux uxx Ψ DΨ) := by
  unfold w12pNorm
  refine add_le_add (add_le_add (add_le_add (eLpNorm_cut_le hflat _ p)
    (eLpNorm_cut_le hflat _ p)) (Finset.sum_le_sum fun i _ => eLpNorm_cut_le hflat _ p))
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => eLpNorm_cut_le hflat _ p)

/-- **Forward norm bound for flattening.** -/
theorem w12pNorm_cut_le_mul {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {Q : Set (ℝ × (Fin d → ℝ))} (hQm : MeasurableSet Q) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Q u ut ux uxx) {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M : ℝ}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith K DΨ) (hM : ∀ y, ‖DΨ y‖ ≤ M)
    (hanti : AntilipschitzWith L Ψ) {y₀ : Fin d → ℝ} {r : ℝ}
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k) :
    w12pNorm p (halfCyl k) (cut k y₀ r fun z => u (spaceMap Ψ z)) (cut k y₀ r (chainDT ut Ψ))
        (fun i => cut k y₀ r (chainDX ux Ψ DΨ i))
        (fun i j => cut k y₀ r (chainDXX ux uxx Ψ DΨ i j)) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        (2 + d * d * (M.toNNReal : ℝ≥0∞) + d * d * (d * d * (M.toNNReal : ℝ≥0∞) *
          (M.toNNReal : ℝ≥0∞) + d * (K : ℝ≥0∞))) * w12pNorm p Q u ut ux uxx :=
  (w12pNorm_cut_le hflat DΨ p u ut ux uxx).trans
    (w12pNorm_chain_le hp1 hp hQm hu hΨ hDΨ hM hanti)

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
