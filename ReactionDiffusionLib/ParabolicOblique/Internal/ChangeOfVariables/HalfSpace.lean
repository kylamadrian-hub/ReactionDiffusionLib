/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.W01pZeroComp
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.DensityW2

/-!
# Change of the space variables on the half-space `{x_k > 0}`

On `Q = halfCyl k = {x_k > 0}` every `u ∈ W^{1,2}_p(Q)` has `C_c^∞(ℝ^{d+1})` approximants in the
`W^{1,2}_p(Q)` norm (`IsW12pSobolev.exists_smooth_w12`, density step of the boundary-straightening
argument), so the approximation hypothesis of `IsW12pSobolev.comp_spaceMap` holds
(`hasSmoothW12pApprox_halfCyl`) and the chain rule holds without extra hypothesis
(`IsW12pSobolev.comp_spaceMap_halfCyl`). If `Φ` preserves the sign of the `k`-th coordinate (e.g. a
boundary-flattening map fixing the boundary hyperplane and mapping the half-space onto itself),
`Ψ⁻¹(Q) = Q` (`preimage_spaceMap_halfCyl`), so `u ∘ Ψ ∈ W^{1,2}_p(Q)` and `W̊^{0,1}_p(Q)` is
preserved (`IsW01pZero.comp_spaceMap_halfCyl`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

theorem measurableSet_halfCyl (k : Fin d) : MeasurableSet (halfCyl k) :=
  (isOpen_halfCyl k).measurableSet

/-- `Ψ⁻¹(halfCyl k) = halfCyl k` when `Φ` preserves the sign of `x_k`. -/
theorem preimage_spaceMap_halfCyl {Φ : (Fin d → ℝ) → Fin d → ℝ} {k : Fin d}
    (hΦk : ∀ x, 0 < Φ x k ↔ 0 < x k) : spaceMap Φ ⁻¹' halfCyl k = halfCyl k := by
  ext z
  simp [halfCyl, spaceMap, hΦk]

/-- The density on the half-space gives the approximation hypothesis. -/
theorem hasSmoothW12pApprox_halfCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfCyl k) u ut ux uxx) :
    HasSmoothW12pApprox p (halfCyl k) u ut ux uxx := by
  obtain ⟨ψ, hψ, h0, h1, h2, h3⟩ := BoundaryStraightening.IsW12pSobolev.exists_smooth_w12 hp1 hp hu
  refine ⟨ψ, fun n => ⟨(hψ n).1.of_le (by simp), ?_⟩, ?_⟩
  · obtain ⟨R, hR⟩ := (hψ n).2.isCompact.isBounded.subset_closedBall 0
    refine ⟨R, fun y hy => image_eq_zero_of_notMem_tsupport fun hm => ?_⟩
    have := hR hm
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  · have h2' := tendsto_finsetSum Finset.univ fun i _ => h2 i
    have h3' := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => h3 i j
    simp only [Finset.sum_const_zero] at h2' h3'
    have hall := ((h0.add h1).add h2').add h3'
    simp only [add_zero] at hall
    unfold w12pNorm
    exact hall

/-- **Chain rule on the half-space** (no approximation hypothesis). -/
theorem IsW12pSobolev.comp_spaceMap_halfCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {k : Fin d} {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfCyl k) u ut ux uxx)
    {Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith K DΦ)
    (hM : ∀ x, ‖DΦ x‖ ≤ M) (hanti : AntilipschitzWith L Φ) :
    IsW12pSobolev p (spaceMap Φ ⁻¹' halfCyl k) (fun z => u (spaceMap Φ z)) (chainDT ut Φ)
      (chainDX ux Φ DΦ) (chainDXX ux uxx Φ DΦ) :=
  IsW12pSobolev.comp_spaceMap hp1 hp (measurableSet_halfCyl k) hu
    (hasSmoothW12pApprox_halfCyl hp1 hp hu) hΦ hDΦ hM hanti

/-- **Chain rule on the half-space, `Φ` preserving it.** -/
theorem IsW12pSobolev.comp_spaceMap_halfCyl_of_preserves {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {k : Fin d} {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfCyl k) u ut ux uxx)
    {Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith K DΦ)
    (hM : ∀ x, ‖DΦ x‖ ≤ M) (hanti : AntilipschitzWith L Φ) (hΦk : ∀ x, 0 < Φ x k ↔ 0 < x k) :
    IsW12pSobolev p (halfCyl k) (fun z => u (spaceMap Φ z)) (chainDT ut Φ)
      (chainDX ux Φ DΦ) (chainDXX ux uxx Φ DΦ) := by
  have h := IsW12pSobolev.comp_spaceMap_halfCyl hp1 hp hu hΦ hDΦ hM hanti
  rwa [preimage_spaceMap_halfCyl hΦk] at h

/-- **`W̊^{0,1}_p(halfCyl k)` is preserved** by `Φ` preserving the half-space. -/
theorem IsW01pZero.comp_spaceMap_halfCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {h : ℝ × (Fin d → ℝ) → ℂ} (hh : ParabolicOblique.IsW01pZero p (halfCyl k) h)
    {Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith K DΦ)
    (hM : ∀ x, ‖DΦ x‖ ≤ M) (hanti : AntilipschitzWith L Φ) (hΦk : ∀ x, 0 < Φ x k ↔ 0 < x k) :
    ParabolicOblique.IsW01pZero p (halfCyl k) (fun z => h (spaceMap Φ z)) := by
  have h1 := IsW01pZero.comp_spaceMap hp1 hp (isOpen_halfCyl k) hh hΦ hDΦ hM hanti
  rwa [preimage_spaceMap_halfCyl hΦk] at h1

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
