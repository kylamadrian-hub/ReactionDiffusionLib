/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.StraightenUnif
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.HalfSpace
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.LiftClassCompT

/-!
# Time-dependent changes of variables preserving the half-space, and the straightening map

The time-dependent change of variables on `halfCyl k = {x_k > 0}`. If a time-dependent
`C^{1,1}` family `Φ` preserves the sign of the `k`-th coordinate, then `Ψ⁻¹(halfCyl k) = halfCyl k`
for `Ψ(t, x) = (t, Φ(t, x))` (`preimage_timeMap_halfCyl`), and
* `IsW12pSobolev.comp_timeMap_halfCyl`: `u ∈ W^{1,2}_p(halfCyl k)` gives
  `u ∘ Ψ ∈ W^{1,2}_p(halfCyl k)` with the chain-rule derivatives `chainDTT` (with the drift
  `∂_tΦ`), `chainDXT`, `chainDXXT` (the density hypothesis is discharged on the half-space);
* `IsW01pZero.comp_timeMap_halfCyl`: `W̊(halfCyl k)` is preserved;
* `IsLiftClassG.comp_timeMap_halfCyl`: the class `G(halfCyl k)` is preserved;
* `ae_comp_timeMap`: a.e. statements on `Ω` pull back to `Ψ⁻¹(Ω)` (used with
  `chain_equation_eqT` to transport the equation).

`exists_straightenGlob_transport` packages the `W^{1,2}_p` transport for the globalised
straightening map of `exists_isC11Family_straightenGlob` (`k = 0`); the `W̊` and `G` transports
apply to it in the same way.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ} {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}

theorem preimage_timeMap_halfCyl {k : Fin d} (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) :
    timeMap Φ ⁻¹' halfCyl k = halfCyl k := by
  ext z
  simp [halfCyl, timeMap, hΦk]

/-- A.e. statements on `Ω` pull back to `Ψ⁻¹(Ω)`. -/
theorem ae_comp_timeMap (hfam : IsC11Family Φ DΦ Φt K L M H) {Ω : Set (ℝ × (Fin d → ℝ))}
    (hΩ : MeasurableSet Ω) {P : ℝ × (Fin d → ℝ) → Prop} (hP : ∀ᵐ z ∂volume.restrict Ω, P z) :
    ∀ᵐ z ∂volume.restrict (timeMap Φ ⁻¹' Ω), P (timeMap Φ z) := by
  have hac := Measure.absolutelyContinuous_of_le_smul (hfam.map_restrict_timeMap_le hΩ)
  exact ae_of_ae_map hfam.measurable_timeMap.aemeasurable (hac.ae_le hP)

/-- **Change of variables on the half-space.** -/
theorem IsW12pSobolev.comp_timeMap_halfCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfCyl k) u ut ux uxx) (hfam : IsC11Family Φ DΦ Φt K L M H)
    (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) :
    IsW12pSobolev p (halfCyl k) (fun z => u (timeMap Φ z)) (chainDTT ut ux Φ Φt)
      (chainDXT ux Φ DΦ) (chainDXXT ux uxx Φ DΦ) := by
  have h := IsW12pSobolev.comp_timeMap hp1 hp (measurableSet_halfCyl k) hu
    (hasSmoothW12pApprox_halfCyl hp1 hp hu) hfam
  rwa [preimage_timeMap_halfCyl hΦk] at h

/-- `W̊(halfCyl k)` is preserved. -/
theorem IsW01pZero.comp_timeMap_halfCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {h : ℝ × (Fin d → ℝ) → ℂ} (hh : ParabolicOblique.IsW01pZero p (halfCyl k) h)
    (hfam : IsC11Family Φ DΦ Φt K L M H) (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) :
    ParabolicOblique.IsW01pZero p (halfCyl k) (fun z => h (timeMap Φ z)) := by
  have h1 := IsW01pZero.comp_timeMap hp1 hp (isOpen_halfCyl k) hh hfam
  rwa [preimage_timeMap_halfCyl hΦk] at h1

/-- `G(halfCyl k)` is preserved. -/
theorem IsLiftClassG.comp_timeMap_halfCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : ParabolicOblique.IsLiftClassG p (halfCyl k) g gt gx)
    (hfam : IsC11Family Φ DΦ Φt K L M H) (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) :
    ParabolicOblique.IsLiftClassG p (halfCyl k) (fun z => g (timeMap Φ z))
      (chainDTT gt gx Φ Φt) (chainDXT gx Φ DΦ) := by
  have h1 := IsLiftClassG.comp_timeMap hp1 hp (measurableSet_halfCyl k) hg hfam
  rwa [preimage_timeMap_halfCyl hΦk] at h1

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory ReactionDiffusionLib.Krylov ChangeOfVariables
open scoped ENNReal NNReal

variable {n : ℕ} {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}

/-- **Change of variables by the straightening map (uniform).** With `r, τ` and the constants of
`exists_isC11Family_straightenGlob`, for every base point `(t₀, y₀)` and every
`u ∈ W^{1,2}_p(halfCyl 0)`, `u ∘ Ψ̃ ∈ W^{1,2}_p(halfCyl 0)` with the chain-rule derivatives, where
`Ψ̃(t, x) = (t, Φ̃(t, x))` and `Φ̃ = straightenGlob ψ V1 V' r τ t₀ y₀`. -/
theorem exists_straightenGlob_transport (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q)
    (hψ1 : ∫ q, ψ q = 1) {c : ℝ} (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧ ∃ (K' L' : ℝ≥0) (M' H' : ℝ),
      ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)),
        IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) K' L' M' H' ∧
        (∀ t x, 0 < straightenGlob ψ V1 V' r τ t₀ y₀ t x 0 ↔ 0 < x 0) ∧
        ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ}
          {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
          {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
          IsW12pSobolev p (halfCyl 0) u ut ux uxx →
          IsW12pSobolev p (halfCyl 0)
            (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z))
            (chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobT ψ V1 V' r τ t₀ y₀))
            (chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobD ψ V1 V' r τ t₀ y₀))
            (chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobD ψ V1 V' r τ t₀ y₀)) := by
  have hθ0 : 0 < θ := by linarith
  have hψ' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  obtain ⟨r, τ, hr0, hr3, hτ0, K', L', M', H', hfam⟩ :=
    exists_isC11Family_straightenGlob hV hV' hθ hH hL hψ hψc hψ1 hc0 hc
  refine ⟨r, τ, hr0, hr3, hτ0, K', L', M', H', fun t₀ y₀ => ?_⟩
  have hk := straightenGlob_zero_pos_iff hψ1 hψ0 hV hV' hθ0 hψ' hψc hc0 hc r τ t₀ y₀
  exact ⟨(hfam t₀ y₀).1, hk, fun hp1 hp _ _ _ _ hu =>
    IsW12pSobolev.comp_timeMap_halfCyl hp1 hp hu (hfam t₀ y₀).1 hk⟩

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
