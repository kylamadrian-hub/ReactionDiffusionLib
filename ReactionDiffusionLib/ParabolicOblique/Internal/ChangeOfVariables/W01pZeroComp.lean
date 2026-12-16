/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.ChainRule
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.SmoothApproxSupport
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.W01pZero
public import ReactionDiffusionLib.ParabolicOblique.IsW01pZero

/-!
# Transport of the zero boundary class `W̊^{0,1}_p` under `Ψ(t, x) = (t, Φ(x))`

Let `Q` be open, `h ∈ W̊^{0,1}_p(Q)` (`IsW01pZero`) and `Φ` as in `ChainRule` (differentiable,
`‖DΦ‖ ≤ M`, `DΦ` Lipschitz, `Φ` antilipschitz). Then `h ∘ Ψ ∈ W̊^{0,1}_p(Ψ⁻¹(Q))`
(`IsW01pZero.comp_spaceMap`), with spatial derivatives `Σ_k (D_k h ∘ Ψ) D_iΦ^k`.

Proof: the approximants `φ_n ∈ C_c^∞(Q)` give `φ_n ∘ Ψ ∈ C_c¹(Ψ⁻¹(Q))` (`Ψ⁻¹` of a compact set
is compact, `Φ` being antilipschitz), which are approximated by `C_c^∞(Ψ⁻¹(Q))` functions
(`exists_smooth_approx_C1_support`); the chain rule and the `L_p` bound for composition with `Ψ`
give the convergence. When `Φ` maps the half-space `{x_k > 0}` onto itself,
`Ψ⁻¹(halfCyl k) = halfCyl k`, so the class is transported to the same half-space.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 7.5 and §7.5 (the spaces `W̊^{k,p}`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Points far from the origin are mapped far from the origin by `Ψ`, `Φ` antilipschitz. -/
theorem exists_far_spaceMap {Φ : (Fin d → ℝ) → Fin d → ℝ} {L : ℝ≥0}
    (hanti : AntilipschitzWith L Φ) (R₀ : ℝ) :
    ∃ R : ℝ, ∀ z : ℝ × (Fin d → ℝ), R < ‖z‖ → R₀ < ‖spaceMap Φ z‖ := by
  refine ⟨max R₀ (L * (R₀ + ‖Φ 0‖)), fun z hz => ?_⟩
  rw [Prod.norm_def] at hz
  rw [spaceMap, Prod.norm_def]
  rcases lt_max_iff.1 hz with h1 | h2
  · exact lt_max_of_lt_left ((le_max_left _ _).trans_lt h1)
  · refine lt_max_of_lt_right ?_
    by_contra hle
    rw [not_lt] at hle
    have h3 := hanti.le_mul_dist z.2 0
    rw [dist_zero_right, dist_eq_norm] at h3
    have h4 : ‖Φ z.2 - Φ 0‖ ≤ R₀ + ‖Φ 0‖ := (norm_sub_le _ _).trans (by linarith)
    have h5 : (L : ℝ) * ‖Φ z.2 - Φ 0‖ ≤ L * (R₀ + ‖Φ 0‖) :=
      mul_le_mul_of_nonneg_left h4 L.coe_nonneg
    have : ‖z.2‖ ≤ max R₀ (L * (R₀ + ‖Φ 0‖)) := h3.trans (h5.trans (le_max_right _ _))
    linarith

/-- The chain rule for `φ ∘ Ψ` along `e_i`, `φ` differentiable. -/
theorem fderiv_comp_spaceMap_dirX {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : Differentiable ℝ φ)
    {Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (fun z => φ (spaceMap Φ z)) z (0, Pi.single i 1) = chainDX (cDX φ) Φ DΦ i z := by
  have hΨ : HasFDerivAt (spaceMap Φ)
      ((ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)).prod
        ((DΦ z.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ)))) z :=
    (hasFDerivAt_fst).prodMk ((hΦ z.2).comp z hasFDerivAt_snd)
  have h := (hφ (spaceMap Φ z)).hasFDerivAt.comp z hΨ
  rw [show (fun z => φ (spaceMap Φ z)) = φ ∘ spaceMap Φ from rfl, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [clm_zero_prod, chainDX]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.real_smul, mul_comm]
  rfl

/-- **Transport of `W̊^{0,1}_p`.** -/
theorem IsW01pZero.comp_spaceMap {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : IsOpen Q) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : ParabolicOblique.IsW01pZero p Q h)
    {Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith K DΦ)
    (hM : ∀ x, ‖DΦ x‖ ≤ M) (hanti : AntilipschitzWith L Φ) :
    ParabolicOblique.IsW01pZero p (spaceMap Φ ⁻¹' Q) (fun z => h (spaceMap Φ z)) := by
  obtain ⟨hh0, hx, φ, hhx, hφ, hl0, hl1⟩ := hh
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦ x).continuousAt
  have hΦm : Measurable Φ := hΦc.measurable
  have hΨc : Continuous (spaceMap Φ) := continuous_fst.prodMk (hΦc.comp continuous_snd)
  have hQm : MeasurableSet Q := hQ.measurableSet
  have hQ' : IsOpen (spaceMap Φ ⁻¹' Q) := hQ.preimage hΨc
  have hfd : fderiv ℝ Φ = DΦ := funext fun x => (hΦ x).fderiv
  have hΦ1 : ContDiff ℝ 1 Φ := contDiff_one_iff_fderiv.2
    ⟨fun x => (hΦ x).differentiableAt, by rw [hfd]; exact hDΦ.continuous⟩
  have hΨ1 : ContDiff ℝ 1 (spaceMap Φ) := contDiff_fst.prodMk (hΦ1.comp contDiff_snd)
  set g : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun n z => φ n (spaceMap Φ z) with hg_def
  have hg1 : ∀ n, ContDiff ℝ 1 (g n) := fun n => ((hφ n).1.of_le (by simp)).comp hΨ1
  have hgc : ∀ n, HasCompactSupport (g n) := fun n => by
    obtain ⟨R₀, hR₀⟩ := (hφ n).2.1.isCompact.isBounded.subset_closedBall 0
    obtain ⟨R, hR⟩ := exists_far_spaceMap hanti R₀
    refine HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz => ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    change φ n (spaceMap Φ z) = 0
    refine image_eq_zero_of_notMem_tsupport (f := φ n) fun hm => ?_
    have := hR₀ hm
    rw [mem_closedBall, dist_zero_right] at this
    linarith [hR z hz]
  have hgQ : ∀ n, tsupport (g n) ⊆ spaceMap Φ ⁻¹' Q := fun n =>
    (closure_minimal (s := support (g n)) (t := spaceMap Φ ⁻¹' tsupport (φ n))
      (fun z hz => subset_tsupport (φ n) (show spaceMap Φ z ∈ support (φ n) from hz))
      ((isClosed_tsupport (φ n)).preimage hΨc)).trans (preimage_mono (hφ n).2.2)
  -- convergence of the composed approximants
  have hdP : ∀ i k z, |dPhi DΦ i k (z : ℝ × (Fin d → ℝ)).2| ≤ M.toNNReal := fun i k z =>
    (abs_dPhi_le hM i k z.2).trans (Real.le_coe_toNNReal M)
  have hdPm : ∀ i k, Measurable fun z : ℝ × (Fin d → ℝ) => dPhi DΦ i k z.2 := fun i k =>
    (continuous_dPhi hDΦ.continuous i k).measurable
  have E0 : Tendsto (fun n => eLpNorm (g n - fun z => h (spaceMap Φ z)) p
      (volume.restrict (spaceMap Φ ⁻¹' Q))) atTop (𝓝 0) := by
    have h1 := tendsto_eLpNorm_comp_mul hΦm hanti hQm hp (f := fun n => φ n - h)
      (fun n => ((hφ n).1.continuous.aestronglyMeasurable.sub hh0.aestronglyMeasurable)) hl0
      (c := fun _ => 1) (B := 1) measurable_const (fun _ => by simp)
    refine h1.congr fun n => ?_
    congr 1
    funext z
    simp [hg_def]
  have E1 : ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (g n) z (0, Pi.single i 1) -
      chainDX hx Φ DΦ i z) p (volume.restrict (spaceMap Φ ⁻¹' Q))) atTop (𝓝 0) := by
    intro i
    have h1 := tendsto_eLpNorm_finset_sum hp1 Finset.univ
      (g := fun k n z => (cDX (φ n) k - hx k) (spaceMap Φ z) * dPhi DΦ i k z.2)
      fun k _ => tendsto_eLpNorm_comp_mul hΦm hanti hQm hp
        (fun n => (differentiable_cDX ((hφ n).1.of_le (by simp)) k).continuous.aestronglyMeasurable
          |>.sub (hhx k).aestronglyMeasurable) (hl1 k) (hdPm i k)
        (hdP i k)
    refine h1.congr fun n => ?_
    congr 1
    funext z
    rw [hg_def]
    simp only
    rw [fderiv_comp_spaceMap_dirX ((hφ n).1.differentiable (by simp)) hΦ]
    simp only [chainDX, Finset.sum_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  -- the limit belongs to `L_p`
  have hmem : ∀ i, MemLp (chainDX hx Φ DΦ i) p (volume.restrict (spaceMap Φ ⁻¹' Q)) := by
    intro i
    have e : chainDX hx Φ DΦ i = ∑ k, fun z => hx k (spaceMap Φ z) * dPhi DΦ i k z.2 := by
      funext z; simp [chainDX, Finset.sum_apply]
    rw [e]
    exact memLp_iff.2 ((eLpNorm_sum_le hp1).trans_lt (ENNReal.sum_lt_top.2 fun k _ =>
      (memLp_mul_ofReal (MemLp.comp_spaceMap hΦm hanti hQm hp (hhx k))
        (hdPm i k).aestronglyMeasurable (Eventually.of_forall (hdP i k))).eLpNorm_lt_top))
  refine isW01pZero_of_approx (hx := chainDX hx Φ DΦ)
    (MemLp.comp_spaceMap hΦm hanti hQm hp hh0) hmem fun n => ?_
  set δ : ℝ≥0∞ := (n : ℝ≥0∞)⁻¹ / 2
  have hδ : 0 < δ := ENNReal.half_pos (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  obtain ⟨m, hm0, hm1⟩ := ((ENNReal.tendsto_nhds_zero.1 E0 δ hδ).and
    (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (E1 i) δ hδ)).exists
  obtain ⟨ψ, hψs, hψc, hψQ, hψ0, hψ1⟩ :=
    exists_smooth_approx_C1_support hp1 hp (hg1 m) (hgc m) hQ' (hgQ m) hδ
  refine ⟨ψ, hψs, hψc, hψQ, ?_, fun i => ?_⟩
  · have e : ψ - (fun z => h (spaceMap Φ z)) =
        (ψ - g m) + (g m - fun z => h (spaceMap Φ z)) := by abel
    rw [e, ← ENNReal.add_halves (n : ℝ≥0∞)⁻¹]
    exact (eLpNorm_add_le hp1).trans (add_le_add hψ0 hm0)
  · have e : (fun z => fderiv ℝ ψ z (0, Pi.single i 1) - chainDX hx Φ DΦ i z) =
        (fun z => fderiv ℝ ψ z (0, Pi.single i 1) - fderiv ℝ (g m) z (0, Pi.single i 1)) +
          (fun z => fderiv ℝ (g m) z (0, Pi.single i 1) - chainDX hx Φ DΦ i z) := by
      funext z; simp
    rw [e, ← ENNReal.add_halves (n : ℝ≥0∞)⁻¹]
    exact (eLpNorm_add_le hp1).trans (add_le_add (hψ1 i) (hm1 i))

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
