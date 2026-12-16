/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.ChainRule

/-!
# Norm comparison for the change of the space variables in `W^{1,2}_p`

For `u ∈ W^{1,2}_p(Ω)` and `Ψ(t, x) = (t, Φ(x))` with `‖DΦ‖ ≤ M`, `DΦ` `K`-Lipschitz and `Φ`
`L`-antilipschitz:

`‖u ∘ Ψ‖_{W^{1,2}_p(Ψ⁻¹Ω)} ≤ L^{d/p} (2 + d² M + d²(d² M² + d K)) ‖u‖_{W^{1,2}_p(Ω)}`

for the norm `w12pNorm` (sum of the `L_p` norms of `u, u_t, D_i u, D_iD_j u`), the derivatives
of `u ∘ Ψ` being the chain-rule ones (`w12pNorm_chain_le`). Only this one-sided bound is
proved; the reverse bound would follow by applying it to the inverse map, whose hypotheses
are not established here.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §7.3, (7.19), p. 151 (change of variables in weak derivatives).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Norm comparison** (one direction). -/
theorem w12pNorm_chain_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx)
    {Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith K DΦ)
    (hM : ∀ x, ‖DΦ x‖ ≤ M) (hanti : AntilipschitzWith L Φ) :
    w12pNorm p (spaceMap Φ ⁻¹' Ω) (fun z => u (spaceMap Φ z)) (chainDT ut Φ)
        (chainDX ux Φ DΦ) (chainDXX ux uxx Φ DΦ) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        (2 + d * d * (M.toNNReal : ℝ≥0∞) + d * d * (d * d * (M.toNNReal : ℝ≥0∞) *
          (M.toNNReal : ℝ≥0∞) + d * (K : ℝ≥0∞))) * w12pNorm p Ω u ut ux uxx := by
  obtain ⟨hu1, hu2, hu3, hu4, -⟩ := hu
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦ x).continuousAt
  have hΦm : Measurable Φ := hΦc.measurable
  set C : ℝ≥0∞ := ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal
  set M' : ℝ≥0 := M.toNNReal
  set W := w12pNorm p Ω u ut ux uxx
  set μ' := volume.restrict (spaceMap Φ ⁻¹' Ω)
  have hW := le_w12pNorm (p := p) (Ω := Ω) (u := u) (ut := ut) (ux := ux) (uxx := uxx)
  have hdP : ∀ i k z, |dPhi DΦ i k (z : ℝ × (Fin d → ℝ)).2| ≤ M' := fun i k z =>
    (abs_dPhi_le hM i k z.2).trans (Real.le_coe_toNNReal M)
  have hdPP : ∀ i j k l z, |dPhi DΦ i k (z : ℝ × (Fin d → ℝ)).2 * dPhi DΦ j l z.2| ≤
      (M' * M' : ℝ≥0) := fun i j k l z => by
    rw [abs_mul, NNReal.coe_mul]
    exact mul_le_mul (hdP i k z) (hdP j l z) (abs_nonneg _) M'.coe_nonneg
  have hd2 : ∀ i j k z, |d2Phi DΦ i j k (z : ℝ × (Fin d → ℝ)).2| ≤ K := fun i j k z =>
    abs_d2Phi_le hDΦ i j k z.2
  have hdPm : ∀ i k, Measurable fun z : ℝ × (Fin d → ℝ) => dPhi DΦ i k z.2 := fun i k =>
    (continuous_dPhi hDΦ.continuous i k).measurable
  have hdPPm : ∀ i j k l, Measurable fun z : ℝ × (Fin d → ℝ) =>
      dPhi DΦ i k z.2 * dPhi DΦ j l z.2 := fun i j k l => (hdPm i k).mul (hdPm j l)
  -- the four parts
  have P0 : eLpNorm (fun z => u (spaceMap Φ z)) p μ' ≤ C * W :=
    (eLpNorm_comp_spaceMap_le hΦm hanti hΩ hp hu1.aestronglyMeasurable).trans
      (mul_le_mul_of_nonneg_left hW.1 zero_le)
  have P1 : eLpNorm (chainDT ut Φ) p μ' ≤ C * W :=
    (eLpNorm_comp_spaceMap_le hΦm hanti hΩ hp hu2.aestronglyMeasurable).trans
      (mul_le_mul_of_nonneg_left hW.2.1 zero_le)
  have PX : ∀ i, eLpNorm (chainDX ux Φ DΦ i) p μ' ≤ d * (M' * (C * W)) := by
    intro i
    have e : chainDX ux Φ DΦ i = ∑ k, fun z => ux k (spaceMap Φ z) * dPhi DΦ i k z.2 := by
      funext z; simp [chainDX, Finset.sum_apply]
    rw [e]
    refine (eLpNorm_sum_le hp1).trans ?_
    calc ∑ k, eLpNorm (fun z => ux k (spaceMap Φ z) * dPhi DΦ i k z.2) p μ'
        ≤ ∑ _k : Fin d, (M' : ℝ≥0∞) * (C * W) := Finset.sum_le_sum fun k _ =>
          (eLpNorm_comp_mul_le hΦm hanti hΩ hp (hu3 k).aestronglyMeasurable (hdPm i k)
            (hdP i k)).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hW.2.2.1 k) zero_le)
              zero_le)
      _ = d * (M' * (C * W)) := by simp
  have PXX : ∀ i j, eLpNorm (chainDXX ux uxx Φ DΦ i j) p μ' ≤
      d * (d * ((M' * M' : ℝ≥0) * (C * W))) + d * (K * (C * W)) := by
    intro i j
    have e : chainDXX ux uxx Φ DΦ i j =
        (∑ k, ∑ l, fun z => uxx k l (spaceMap Φ z) *
          (dPhi DΦ i k z.2 * dPhi DΦ j l z.2 : ℝ)) +
        ∑ k, fun z => ux k (spaceMap Φ z) * d2Phi DΦ i j k z.2 := by
      funext z; simp [chainDXX, Finset.sum_apply]
    rw [e]
    refine (eLpNorm_add_le hp1).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_sum_le hp1).trans ?_
      calc ∑ k, eLpNorm (∑ l, fun z => uxx k l (spaceMap Φ z) *
            (dPhi DΦ i k z.2 * dPhi DΦ j l z.2 : ℝ)) p μ'
          ≤ ∑ _k : Fin d, ∑ _l : Fin d, ((M' * M' : ℝ≥0) : ℝ≥0∞) * (C * W) :=
            Finset.sum_le_sum fun k _ => (eLpNorm_sum_le hp1).trans
              (Finset.sum_le_sum fun l _ => (eLpNorm_comp_mul_le hΦm hanti hΩ hp
                (hu4 k l).aestronglyMeasurable (hdPPm i j k l) (hdPP i j k l)).trans
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hW.2.2.2 k l) zero_le) zero_le))
        _ = d * (d * ((M' * M' : ℝ≥0) * (C * W))) := by simp
    · refine (eLpNorm_sum_le hp1).trans ?_
      calc ∑ k, eLpNorm (fun z => ux k (spaceMap Φ z) * d2Phi DΦ i j k z.2) p μ'
          ≤ ∑ _k : Fin d, (K : ℝ≥0∞) * (C * W) := Finset.sum_le_sum fun k _ =>
            (eLpNorm_comp_mul_le hΦm hanti hΩ hp (hu3 k).aestronglyMeasurable
              (measurable_d2Phi i j k) (hd2 i j k)).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hW.2.2.1 k) zero_le)
              zero_le)
        _ = d * (K * (C * W)) := by simp
  unfold w12pNorm
  calc _ ≤ C * W + C * W + ∑ _i : Fin d, (d : ℝ≥0∞) * (M' * (C * W)) +
        ∑ _i : Fin d, ∑ _j : Fin d, ((d : ℝ≥0∞) * (d * ((M' * M' : ℝ≥0) * (C * W))) +
          d * (K * (C * W))) :=
        add_le_add (add_le_add (add_le_add P0 P1) (Finset.sum_le_sum fun i _ => PX i))
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => PXX i j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.coe_mul]
      ring

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
