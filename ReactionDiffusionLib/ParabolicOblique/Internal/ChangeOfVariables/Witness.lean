/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.ChainRule

/-!
# Non-vacuity of the hypotheses of the change of variables

The hypotheses on `Φ` of `IsW12pSobolev.comp_spaceMap` and `IsW01pZero.comp_spaceMap` are met by
the dilation `Φ(x) = 2x` (`dilation_hyps`), and the approximation hypothesis
`HasSmoothW12pApprox` by every `φ ∈ C_c²(ℝ^{d+1})` (`hasSmoothW12pApprox_of_contDiff`, the
constant sequence). Hence `IsW12pSobolev.comp_spaceMap` applies, e.g., with
`Ψ(t, x) = (t, 2x)` (`isW12pSobolev_comp_dilation`). The Sobolev hypothesis on `φ` is
discharged by `isW12pSobolev_of_contDiff_complex` (the case `Φ = id`), which gives the closed
instance `isW12pSobolev_comp_dilation_of_contDiff`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set ContinuousLinearMap
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The dilation `Φ(x) = 2x` satisfies the hypotheses on `Φ`. -/
theorem dilation_hyps :
    (∀ x : Fin d → ℝ, HasFDerivAt (fun y : Fin d → ℝ => (2 : ℝ) • y)
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin d → ℝ)) x) ∧
    LipschitzWith 0 (fun _ : Fin d → ℝ => (2 : ℝ) • ContinuousLinearMap.id ℝ (Fin d → ℝ)) ∧
    (∀ x : Fin d → ℝ, ‖(fun _ : Fin d → ℝ => (2 : ℝ) • ContinuousLinearMap.id ℝ (Fin d → ℝ)) x‖
      ≤ 2) ∧
    AntilipschitzWith 1 (fun y : Fin d → ℝ => (2 : ℝ) • y) := by
  refine ⟨fun x => ((ContinuousLinearMap.id ℝ (Fin d → ℝ)).hasFDerivAt.const_smul (2 : ℝ)),
    LipschitzWith.const _, fun x => ?_, AntilipschitzWith.of_le_mul_dist fun x y => ?_⟩
  · refine (norm_smul_le _ _).trans ?_
    have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Fin d → ℝ)
    rw [Real.norm_two]
    linarith
  · rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_two, NNReal.coe_one,
      one_mul]
    linarith [norm_nonneg (x - y)]

/-- A `C²` function vanishing outside a ball is its own approximating sequence. -/
theorem hasSmoothW12pApprox_of_contDiff (p : ℝ≥0∞) (Ω : Set (ℝ × (Fin d → ℝ)))
    {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ 2 φ) {R : ℝ} (hR : ∀ y, R < ‖y‖ → φ y = 0) :
    HasSmoothW12pApprox p Ω φ (cDT φ) (cDX φ) (cDXX φ) :=
  ⟨fun _ => φ, fun _ => ⟨hφ, R, hR⟩, by simp [w12pNorm]⟩

/-- `IsW12pSobolev.comp_spaceMap` for the dilation `Ψ(t, x) = (t, 2x)`. -/
theorem isW12pSobolev_comp_dilation {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω) {φ : ℝ × (Fin d → ℝ) → ℂ}
    (hφ : ContDiff ℝ 2 φ) {R : ℝ} (hR : ∀ y, R < ‖y‖ → φ y = 0)
    (hu : IsW12pSobolev p Ω φ (cDT φ) (cDX φ) (cDXX φ)) :
    IsW12pSobolev p (spaceMap (fun y : Fin d → ℝ => (2 : ℝ) • y) ⁻¹' Ω)
      (fun z => φ (spaceMap (fun y : Fin d → ℝ => (2 : ℝ) • y) z))
      (chainDT (cDT φ) fun y : Fin d → ℝ => (2 : ℝ) • y)
      (chainDX (cDX φ) (fun y : Fin d → ℝ => (2 : ℝ) • y)
        fun _ => (2 : ℝ) • ContinuousLinearMap.id ℝ (Fin d → ℝ))
      (chainDXX (cDX φ) (cDXX φ) (fun y : Fin d → ℝ => (2 : ℝ) • y)
        fun _ => (2 : ℝ) • ContinuousLinearMap.id ℝ (Fin d → ℝ)) :=
  IsW12pSobolev.comp_spaceMap hp1 hp hΩ hu (hasSmoothW12pApprox_of_contDiff p Ω hφ hR)
    dilation_hyps.1 dilation_hyps.2.1 dilation_hyps.2.2.1 dilation_hyps.2.2.2

/-- Every complex `φ ∈ C²` vanishing outside a ball is in `W^{1,2}_p(Ω)` with its classical
derivatives (the identity case `Φ = id` of `isW12pSobolev_comp_spaceMap_complex`). -/
theorem isW12pSobolev_of_contDiff_complex {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (Ω : Set (ℝ × (Fin d → ℝ))) {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ 2 φ) {R : ℝ}
    (hR : ∀ y, R < ‖y‖ → φ y = 0) :
    IsW12pSobolev p Ω φ (cDT φ) (cDX φ) (cDXX φ) := by
  have hid : AntilipschitzWith 1 (id : (Fin d → ℝ) → Fin d → ℝ) :=
    AntilipschitzWith.of_le_mul_dist fun x y => by simp
  have H := isW12pSobolev_comp_spaceMap_complex hp1 hp Ω hφ hR (Φ := id)
    (DΦ := fun _ => ContinuousLinearMap.id ℝ (Fin d → ℝ)) (M := 1)
    (fun x => hasFDerivAt_id x) (LipschitzWith.const _)
    (fun _ => ContinuousLinearMap.norm_id_le) hid
  have hd1 : ∀ i k : Fin d, ∀ x,
      dPhi (fun _ => ContinuousLinearMap.id ℝ (Fin d → ℝ)) i k x =
        (Pi.single i (1 : ℝ) : Fin d → ℝ) k := by
    intro i k x
    simp [dPhi]
  have hd2 : ∀ i j k : Fin d, ∀ x,
      d2Phi (fun _ => ContinuousLinearMap.id ℝ (Fin d → ℝ)) i j k x = 0 := by
    intro i j k x
    simp [d2Phi]
  convert H using 1
  · funext z
    rfl
  · funext z
    rfl
  · funext i z
    simp only [chainDX, hd1]
    simp [Pi.single_apply, spaceMap, apply_ite Complex.ofReal, mul_ite]
  · funext i j z
    simp only [chainDXX, hd1, hd2]
    simp [Pi.single_apply, spaceMap, apply_ite Complex.ofReal, mul_ite]

/-- The dilation witness with no open hypothesis: for every complex `φ ∈ C²` vanishing outside a
ball, `φ ∘ Ψ` with `Ψ(t, x) = (t, 2x)` is in `W^{1,2}_p(Ψ⁻¹Ω)` with the chain-rule
derivatives. -/
theorem isW12pSobolev_comp_dilation_of_contDiff {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω) {φ : ℝ × (Fin d → ℝ) → ℂ}
    (hφ : ContDiff ℝ 2 φ) {R : ℝ} (hR : ∀ y, R < ‖y‖ → φ y = 0) :
    IsW12pSobolev p (spaceMap (fun y : Fin d → ℝ => (2 : ℝ) • y) ⁻¹' Ω)
      (fun z => φ (spaceMap (fun y : Fin d → ℝ => (2 : ℝ) • y) z))
      (chainDT (cDT φ) fun y : Fin d → ℝ => (2 : ℝ) • y)
      (chainDX (cDX φ) (fun y : Fin d → ℝ => (2 : ℝ) • y)
        fun _ => (2 : ℝ) • ContinuousLinearMap.id ℝ (Fin d → ℝ))
      (chainDXX (cDX φ) (cDXX φ) (fun y : Fin d → ℝ => (2 : ℝ) • y)
        fun _ => (2 : ℝ) • ContinuousLinearMap.id ℝ (Fin d → ℝ)) :=
  isW12pSobolev_comp_dilation hp1 hp hΩ hφ hR
    (isW12pSobolev_of_contDiff_complex hp1 hp Ω hφ hR)

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
