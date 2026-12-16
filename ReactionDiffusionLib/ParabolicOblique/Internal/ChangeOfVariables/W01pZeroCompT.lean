/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.ChainRuleT
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.SmoothApproxLine
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.W01pZeroComp

/-!
# Transport of `W̊^{0,1}_p` under a time-dependent `Ψ(t, x) = (t, Φ(t, x))`

Time-dependent change of variables. For `Q` open, `h ∈ W̊^{0,1}_p(Q)` and
`IsC11Family Φ DΦ Φt K L M H`: `h ∘ Ψ ∈ W̊^{0,1}_p(Ψ⁻¹(Q))` (`IsW01pZero.comp_timeMap`), with
spatial derivatives `Σ_k (D_k h ∘ Ψ) D_iΦ^k`. The composed approximants `φ_n ∘ Ψ` are only
Lipschitz in time, but differentiable along the space axes with continuous derivatives
(`hasDerivAt_comp_timeMap_dirX`), which is what `exists_smooth_approx_line_support` needs.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 7.5 and §7.5.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

section

variable {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}

/-- `‖(f_n ∘ Ψ) c‖_{L_p(Ψ⁻¹Ω)} → 0` when `‖f_n‖_{L_p(Ω)} → 0` and `c` is bounded. -/
theorem tendsto_eLpNorm_comp_mulT (hfam : IsC11Family Φ DΦ Φt K L M H)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω) {p : ℝ≥0∞} (hp : p ≠ ∞)
    {f : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict Ω))
    (hl : Tendsto (fun n => eLpNorm (f n) p (volume.restrict Ω)) atTop (𝓝 0))
    {c : ℝ × (Fin d → ℝ) → ℝ} (hc : Measurable c) {B : ℝ≥0} (hcB : ∀ z, |c z| ≤ B) :
    Tendsto (fun n => eLpNorm (fun z => f n (timeMap Φ z) * c z) p
      (volume.restrict (timeMap Φ ⁻¹' Ω))) atTop (𝓝 0) := by
  have hC : ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top)
  have h := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hl (Or.inr hC))
    (Or.inr (ENNReal.coe_ne_top (r := B)))
  rw [mul_zero, mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => eLpNorm_comp_mul_leT hfam hΩ hp (hf n) hc hcB

/-- `φ ∘ Ψ` along the space axis `e_i`: derivative `Σ_k (D_k φ ∘ Ψ) D_iΦ^k`. -/
theorem hasDerivAt_comp_timeMap_dirX (hfam : IsC11Family Φ DΦ Φt K L M H)
    {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : Differentiable ℝ φ) (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun h : ℝ => φ (timeMap Φ (z + h • dirX i))) (chainDXT (cDX φ) Φ DΦ i z) 0 := by
  have hc : HasDerivAt (fun h : ℝ => (((z.1, Φ z.1 (z.2 + h • Pi.single i 1))) :
      ℝ × (Fin d → ℝ))) ((0 : ℝ), DΦ z.1 z.2 (Pi.single i 1)) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_line_Phi (hfam.hasFDerivAt z.1) z.2 _)
  have h := (hφ (z.1, Φ z.1 (z.2 + (0 : ℝ) • Pi.single i 1))).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hc
  simp only [zero_smul, add_zero] at h
  simp only [timeMap_add_dirX]
  refine h.congr_deriv ?_
  rw [clm_zero_prod, chainDXT]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.real_smul, mul_comm]
  rfl

/-- **Transport of `W̊^{0,1}_p`, time-dependent `Ψ`.** -/
theorem IsW01pZero.comp_timeMap {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : IsOpen Q) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : ParabolicOblique.IsW01pZero p Q h) (hfam : IsC11Family Φ DΦ Φt K L M H) :
    ParabolicOblique.IsW01pZero p (timeMap Φ ⁻¹' Q) (fun z => h (timeMap Φ z)) := by
  obtain ⟨hh0, hx, φ, hhx, hφ, hl0, hl1⟩ := hh
  have hΨc : Continuous (timeMap Φ) := hfam.continuous_timeMap
  have hQm : MeasurableSet Q := hQ.measurableSet
  have hQ' : IsOpen (timeMap Φ ⁻¹' Q) := hQ.preimage hΨc
  have hφd : ∀ n, Differentiable ℝ (φ n) := fun n => (hφ n).1.differentiable (by simp)
  set g : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun n z => φ n (timeMap Φ z) with hg_def
  have hdP : ∀ i k z, |dPhiT DΦ i k (z : ℝ × (Fin d → ℝ))| ≤ M.toNNReal := fun i k z =>
    (abs_dPhi_le (hfam.norm_deriv_le z.1) i k z.2).trans (Real.le_coe_toNNReal M)
  have hdPc : ∀ i k, Continuous fun z : ℝ × (Fin d → ℝ) => dPhiT DΦ i k z := fun i k =>
    (continuous_apply k).comp (hfam.continuous_deriv.clm_apply continuous_const)
  have hcDX : ∀ n k, Continuous (cDX (φ n) k) := fun n k =>
    (differentiable_cDX ((hφ n).1.of_le (by simp)) k).continuous
  -- supports
  have hfarφ : ∀ n, ∃ R, ∀ z : ℝ × (Fin d → ℝ), R < ‖z‖ → timeMap Φ z ∉ tsupport (φ n) :=
    fun n => by
      obtain ⟨R₀, hR₀⟩ := (hφ n).2.1.isCompact.isBounded.subset_closedBall 0
      obtain ⟨R, hR⟩ := hfam.exists_far R₀
      refine ⟨R, fun z hz hm => ?_⟩
      have := hR₀ hm
      rw [mem_closedBall, dist_zero_right] at this
      linarith [hR z hz]
  have hgc : ∀ n, HasCompactSupport (g n) := fun n => by
    obtain ⟨R, hR⟩ := hfarφ n
    refine HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz => ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    exact image_eq_zero_of_notMem_tsupport (f := φ n) (hR z hz)
  have hGc : ∀ n i, HasCompactSupport (chainDXT (cDX (φ n)) Φ DΦ i) := fun n i => by
    obtain ⟨R, hR⟩ := hfarφ n
    refine HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz => ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    have h0 : fderiv ℝ (φ n) (timeMap Φ z) = 0 :=
      notMem_support.1 fun hs => hR z hz (support_fderiv_subset ℝ hs)
    simp [chainDXT, cDX, h0]
  have hGcont : ∀ n i, Continuous (chainDXT (cDX (φ n)) Φ DΦ i) := fun n i =>
    continuous_finsetSum _ fun k _ =>
      ((hcDX n k).comp hΨc).mul (Complex.continuous_ofReal.comp (hdPc i k))
  have hgQ : ∀ n, tsupport (g n) ⊆ timeMap Φ ⁻¹' Q := fun n =>
    (closure_minimal (s := support (g n)) (t := timeMap Φ ⁻¹' tsupport (φ n))
      (fun z hz => subset_tsupport (φ n) (show timeMap Φ z ∈ support (φ n) from hz))
      ((isClosed_tsupport (φ n)).preimage hΨc)).trans (preimage_mono (hφ n).2.2)
  -- convergence of the composed approximants
  have E0 : Tendsto (fun n => eLpNorm (g n - fun z => h (timeMap Φ z)) p
      (volume.restrict (timeMap Φ ⁻¹' Q))) atTop (𝓝 0) := by
    have h1 := tendsto_eLpNorm_comp_mulT hfam hQm hp (f := fun n => φ n - h)
      (fun n => ((hφ n).1.continuous.aestronglyMeasurable.sub hh0.aestronglyMeasurable)) hl0
      (c := fun _ => 1) (B := 1) measurable_const (fun _ => by simp)
    refine h1.congr fun n => ?_
    congr 1
    funext z
    simp [hg_def]
  have E1 : ∀ i, Tendsto (fun n => eLpNorm (fun z => chainDXT (cDX (φ n)) Φ DΦ i z -
      chainDXT hx Φ DΦ i z) p (volume.restrict (timeMap Φ ⁻¹' Q))) atTop (𝓝 0) := by
    intro i
    have h1 := tendsto_eLpNorm_finset_sum hp1 Finset.univ
      (g := fun k n z => (cDX (φ n) k - hx k) (timeMap Φ z) * dPhiT DΦ i k z)
      fun k _ => tendsto_eLpNorm_comp_mulT hfam hQm hp
        (fun n => (hcDX n k).aestronglyMeasurable.sub (hhx k).aestronglyMeasurable) (hl1 k)
        (hdPc i k).measurable (hdP i k)
    refine h1.congr fun n => ?_
    congr 1
    funext z
    simp only [chainDXT, Finset.sum_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  -- the limit belongs to `L_p`
  have hmem : ∀ i, MemLp (chainDXT hx Φ DΦ i) p (volume.restrict (timeMap Φ ⁻¹' Q)) := by
    intro i
    have e : chainDXT hx Φ DΦ i = ∑ k, fun z => hx k (timeMap Φ z) * dPhiT DΦ i k z := by
      funext z; simp [chainDXT, Finset.sum_apply]
    rw [e]
    exact memLp_iff.2 ((eLpNorm_sum_le hp1).trans_lt (ENNReal.sum_lt_top.2 fun k _ =>
      (memLp_mul_ofReal (hfam.memLp_comp hQm hp (hhx k))
        (hdPc i k).measurable.aestronglyMeasurable
        (Eventually.of_forall (hdP i k))).eLpNorm_lt_top))
  refine isW01pZero_of_approx (hx := chainDXT hx Φ DΦ)
    (hfam.memLp_comp hQm hp hh0) hmem fun n => ?_
  set δ : ℝ≥0∞ := (n : ℝ≥0∞)⁻¹ / 2
  have hδ : 0 < δ := ENNReal.half_pos (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  obtain ⟨m, hm0, hm1⟩ := ((ENNReal.tendsto_nhds_zero.1 E0 δ hδ).and
    (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (E1 i) δ hδ)).exists
  obtain ⟨ψ, hψs, hψc, hψQ, hψ0, hψ1⟩ := exists_smooth_approx_line_support hp1 hp
    ((hφ m).1.continuous.comp hΨc) (hgc m) hQ' (hgQ m) dirX (hGcont m) (hGc m)
    (fun i z => hasDerivAt_comp_timeMap_dirX hfam (hφd m) i z) hδ
  refine ⟨ψ, hψs, hψc, hψQ, ?_, fun i => ?_⟩
  · have e : ψ - (fun z => h (timeMap Φ z)) =
        (ψ - g m) + (g m - fun z => h (timeMap Φ z)) := by abel
    rw [e, ← ENNReal.add_halves (n : ℝ≥0∞)⁻¹]
    exact (eLpNorm_add_le hp1).trans (add_le_add hψ0 hm0)
  · have e : (fun z => fderiv ℝ ψ z (0, Pi.single i 1) - chainDXT hx Φ DΦ i z) =
        (fun z => fderiv ℝ ψ z (dirX i) - chainDXT (cDX (φ m)) Φ DΦ i z) +
          (fun z => chainDXT (cDX (φ m)) Φ DΦ i z - chainDXT hx Φ DΦ i z) := by
      funext z; simp [dirX]
    rw [e, ← ENNReal.add_halves (n : ℝ≥0∞)⁻¹]
    exact (eLpNorm_add_le hp1).trans (add_le_add (hψ1 i) (hm1 i))

end

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
