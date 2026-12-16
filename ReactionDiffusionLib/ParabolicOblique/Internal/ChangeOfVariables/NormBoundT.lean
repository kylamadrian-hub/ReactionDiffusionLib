/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.ChainRuleT

/-!
# Norm comparison for time-dependent changes of the space variables in `W^{1,2}_p`

For `u ∈ W^{1,2}_p(Ω)` and `Ψ(t, x) = (t, Φ(t, x))` with `IsC11Family Φ DΦ Φt K L M H`:

`‖u ∘ Ψ‖_{W^{1,2}_p(Ψ⁻¹Ω)} ≤ L^{d/p} (2 + d H + d² M + d²(d² M² + d K)) ‖u‖_{W^{1,2}_p(Ω)}`

for the norm `w12pNorm`, the derivatives of `u ∘ Ψ` being the chain-rule ones (with the drift
`Σ_k (D_k u ∘ Ψ) ∂_tΦ^k` in the time derivative) (`w12pNorm_chainT_le`). Applied to the inverse
family (`IsC11Family.isC11Family_invFam`) it gives the reverse bound.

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

/-- **Norm comparison for a time-dependent change of variables.** -/
theorem w12pNorm_chainT_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ DΦ Φt K L M H) :
    w12pNorm p (timeMap Φ ⁻¹' Ω) (fun z => u (timeMap Φ z)) (chainDTT ut ux Φ Φt)
        (chainDXT ux Φ DΦ) (chainDXXT ux uxx Φ DΦ) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        (2 + d * (H.toNNReal : ℝ≥0∞) + d * d * (M.toNNReal : ℝ≥0∞) +
          d * d * (d * d * (M.toNNReal : ℝ≥0∞) * (M.toNNReal : ℝ≥0∞) + d * (K : ℝ≥0∞))) *
        w12pNorm p Ω u ut ux uxx := by
  obtain ⟨hu1, hu2, hu3, hu4, -⟩ := hu
  set C : ℝ≥0∞ := ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal
  set M' : ℝ≥0 := M.toNNReal
  set W := w12pNorm p Ω u ut ux uxx
  set μ' := volume.restrict (timeMap Φ ⁻¹' Ω)
  have hW := le_w12pNorm (p := p) (Ω := Ω) (u := u) (ut := ut) (ux := ux) (uxx := uxx)
  have hdP : ∀ i k z, |dPhiT DΦ i k (z : ℝ × (Fin d → ℝ))| ≤ M' := fun i k z =>
    (abs_dPhi_le (hfam.norm_deriv_le z.1) i k z.2).trans (Real.le_coe_toNNReal M)
  have hdPP : ∀ i j k l z, |dPhiT DΦ i k (z : ℝ × (Fin d → ℝ)) * dPhiT DΦ j l z| ≤
      (M' * M' : ℝ≥0) := fun i j k l z => by
    rw [abs_mul, NNReal.coe_mul]
    exact mul_le_mul (hdP i k z) (hdP j l z) (abs_nonneg _) M'.coe_nonneg
  have hd2 : ∀ i j k z, |d2PhiT DΦ i j k (z : ℝ × (Fin d → ℝ))| ≤ K := fun i j k z =>
    abs_d2Phi_le (hfam.lipschitz_deriv z.1) i j k z.2
  have hdPm : ∀ i k, Measurable fun z : ℝ × (Fin d → ℝ) => dPhiT DΦ i k z := fun i k =>
    ((continuous_apply k).comp (hfam.continuous_deriv.clm_apply continuous_const)).measurable
  have hdPPm : ∀ i j k l, Measurable fun z : ℝ × (Fin d → ℝ) =>
      dPhiT DΦ i k z * dPhiT DΦ j l z := fun i j k l => (hdPm i k).mul (hdPm j l)
  set H' : ℝ≥0 := H.toNNReal
  have hTB : ∀ k z, |Φt (z : ℝ × (Fin d → ℝ)).1 z.2 k| ≤ H' := fun k z =>
    ((norm_le_pi_norm _ k).trans (hfam.norm_time_le _ _)).trans (Real.le_coe_toNNReal H)
  have hTm : ∀ k, Measurable fun z : ℝ × (Fin d → ℝ) => Φt z.1 z.2 k := fun k =>
    (measurable_pi_apply k).comp hfam.measurable_time
  -- the four parts
  have P0 : eLpNorm (fun z => u (timeMap Φ z)) p μ' ≤ C * W :=
    (hfam.eLpNorm_comp_le hΩ hp hu1.aestronglyMeasurable).trans
      (mul_le_mul_of_nonneg_left hW.1 zero_le)
  have P1 : eLpNorm (chainDTT ut ux Φ Φt) p μ' ≤ C * W + d * (H' * (C * W)) := by
    have e : chainDTT ut ux Φ Φt = (fun z => ut (timeMap Φ z)) +
        ∑ k, fun z => ux k (timeMap Φ z) * Φt z.1 z.2 k := by
      funext z; simp [chainDTT, Finset.sum_apply]
    rw [e]
    refine (eLpNorm_add_le hp1).trans (add_le_add ?_ ?_)
    · exact (hfam.eLpNorm_comp_le hΩ hp hu2.aestronglyMeasurable).trans
        (mul_le_mul_of_nonneg_left hW.2.1 zero_le)
    · refine (eLpNorm_sum_le hp1).trans ?_
      calc ∑ k, eLpNorm (fun z => ux k (timeMap Φ z) * Φt z.1 z.2 k) p μ'
          ≤ ∑ _k : Fin d, (H' : ℝ≥0∞) * (C * W) := Finset.sum_le_sum fun k _ =>
            (eLpNorm_comp_mul_leT hfam hΩ hp (hu3 k).aestronglyMeasurable (hTm k)
              (hTB k)).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hW.2.2.1 k) zero_le)
              zero_le)
        _ = d * (H' * (C * W)) := by simp
  have PX : ∀ i, eLpNorm (chainDXT ux Φ DΦ i) p μ' ≤ d * (M' * (C * W)) := by
    intro i
    have e : chainDXT ux Φ DΦ i = ∑ k, fun z => ux k (timeMap Φ z) * dPhiT DΦ i k z := by
      funext z; simp [chainDXT, Finset.sum_apply]
    rw [e]
    refine (eLpNorm_sum_le hp1).trans ?_
    calc ∑ k, eLpNorm (fun z => ux k (timeMap Φ z) * dPhiT DΦ i k z) p μ'
        ≤ ∑ _k : Fin d, (M' : ℝ≥0∞) * (C * W) := Finset.sum_le_sum fun k _ =>
          (eLpNorm_comp_mul_leT hfam hΩ hp (hu3 k).aestronglyMeasurable (hdPm i k)
            (hdP i k)).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hW.2.2.1 k) zero_le)
              zero_le)
      _ = d * (M' * (C * W)) := by simp
  have PXX : ∀ i j, eLpNorm (chainDXXT ux uxx Φ DΦ i j) p μ' ≤
      d * (d * ((M' * M' : ℝ≥0) * (C * W))) + d * (K * (C * W)) := by
    intro i j
    have e : chainDXXT ux uxx Φ DΦ i j =
        (∑ k, ∑ l, fun z => uxx k l (timeMap Φ z) *
          (dPhiT DΦ i k z * dPhiT DΦ j l z : ℝ)) +
        ∑ k, fun z => ux k (timeMap Φ z) * d2PhiT DΦ i j k z := by
      funext z; simp [chainDXXT, Finset.sum_apply]
    rw [e]
    refine (eLpNorm_add_le hp1).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_sum_le hp1).trans ?_
      calc ∑ k, eLpNorm (∑ l, fun z => uxx k l (timeMap Φ z) *
            (dPhiT DΦ i k z * dPhiT DΦ j l z : ℝ)) p μ'
          ≤ ∑ _k : Fin d, ∑ _l : Fin d, ((M' * M' : ℝ≥0) : ℝ≥0∞) * (C * W) :=
            Finset.sum_le_sum fun k _ => (eLpNorm_sum_le hp1).trans
              (Finset.sum_le_sum fun l _ => (eLpNorm_comp_mul_leT hfam hΩ hp
                (hu4 k l).aestronglyMeasurable (hdPPm i j k l) (hdPP i j k l)).trans
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hW.2.2.2 k l) zero_le) zero_le))
        _ = d * (d * ((M' * M' : ℝ≥0) * (C * W))) := by simp
    · refine (eLpNorm_sum_le hp1).trans ?_
      calc ∑ k, eLpNorm (fun z => ux k (timeMap Φ z) * d2PhiT DΦ i j k z) p μ'
          ≤ ∑ _k : Fin d, (K : ℝ≥0∞) * (C * W) := Finset.sum_le_sum fun k _ =>
            (eLpNorm_comp_mul_leT hfam hΩ hp (hu3 k).aestronglyMeasurable
              (measurable_d2PhiT hfam i j k) (hd2 i j k)).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hW.2.2.1 k) zero_le)
              zero_le)
        _ = d * (K * (C * W)) := by simp
  unfold w12pNorm
  calc _ ≤ C * W + (C * W + d * (H' * (C * W))) + ∑ _i : Fin d, (d : ℝ≥0∞) * (M' * (C * W)) +
        ∑ _i : Fin d, ∑ _j : Fin d, ((d : ℝ≥0∞) * (d * ((M' * M' : ℝ≥0) * (C * W))) +
          d * (K * (C * W))) :=
        add_le_add (add_le_add (add_le_add P0 P1) (Finset.sum_le_sum fun i _ => PX i))
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => PXX i j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.coe_mul]
      ring

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
