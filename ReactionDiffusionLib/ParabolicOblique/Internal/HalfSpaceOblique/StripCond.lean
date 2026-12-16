/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.StripTrace
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The averaged boundary condition from approximation

Our own lemma (Step 2 (b) of the oblique model). Let `Q = {x^k > 0}` in `ℝ × ℝ^{d+1}`,
`1 ≤ p`, `g, h ∈ L_p(Q)`, and let `g_m → g`, `h_m → h` in `L_p(Q)`, where each `g_m` vanishes
on `{x^k = 0}` and has the continuous `x^k`-derivative `h_m`. Then `g` satisfies the boundary
condition of `integral_adjOp_eq_zero_of_strip`:
`δ⁻¹ ∫_{Q ∩ K ∩ {x^k ≤ 2δ}} |g| → 0` (`δ ↓ 0`) for every compact `K`
(`tendsto_strip_of_approx`).

Proof: on the boxes `E_δ = {0 < x^k ≤ 2δ, (t, x′) ∈ W}` the strip estimate
`∫_{E_δ} |g_m| ≤ 2δ ∫_{E_δ} |h_m|` (`lintegral_strip_le`) passes to the limit since `E_δ` has
finite measure, and `∫_{E_δ} |h| → 0`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

/-- The tangential variables `(t, x′)` of a point. -/
noncomputable def tanProj (k : Fin (d + 1)) (x : ℝ × (Fin (d + 1) → ℝ)) : ℝ × (Fin d → ℝ) :=
  (sliceSplit k x).2

theorem continuous_tanProj (k : Fin (d + 1)) : Continuous (tanProj k) :=
  continuous_fst.prodMk (continuous_pi fun j =>
    (continuous_apply (k.succAbove j)).comp continuous_snd)

/-- The box `E_δ = {0 < x^k ≤ 2δ, (t, x′) ∈ W}`. -/
noncomputable def stripBox (k : Fin (d + 1)) (δ : ℝ) (W : Set (ℝ × (Fin d → ℝ))) :
    Set (ℝ × (Fin (d + 1) → ℝ)) :=
  sliceSplit k ⁻¹' (Ioc 0 (2 * δ) ×ˢ W)

theorem mem_stripBox {k : Fin (d + 1)} {δ : ℝ} {W : Set (ℝ × (Fin d → ℝ))}
    {x : ℝ × (Fin (d + 1) → ℝ)} :
    x ∈ stripBox k δ W ↔ (0 < x.2 k ∧ x.2 k ≤ 2 * δ) ∧ tanProj k x ∈ W := Iff.rfl

theorem stripBox_subset (k : Fin (d + 1)) (δ : ℝ) (W : Set (ℝ × (Fin d → ℝ))) :
    stripBox k δ W ⊆ {x | 0 < x.2 k} := fun _ hx => hx.1.1

theorem measurableSet_stripBox (k : Fin (d + 1)) (δ : ℝ) {W : Set (ℝ × (Fin d → ℝ))}
    (hW : MeasurableSet W) : MeasurableSet (stripBox k δ W) :=
  (sliceSplit k).measurable (measurableSet_Ioc.prod hW)

theorem lintegral_stripBox (k : Fin (d + 1)) (δ : ℝ) {W : Set (ℝ × (Fin d → ℝ))}
    {F : ℝ × (Fin (d + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in stripBox k δ W, F x = ∫⁻ s in Ioc 0 (2 * δ), ∫⁻ w in W, F (sliceIncl k s w) := by
  have h := (measurePreserving_sliceSplit k).setLIntegral_comp_preimage_emb
    (sliceSplit k).measurableEmbedding (fun y => F ((sliceSplit k).symm y)) (Ioc 0 (2 * δ) ×ˢ W)
  simp only [MeasurableEquiv.symm_apply_apply] at h
  rw [stripBox, h, Measure.volume_eq_prod, setLIntegral_prod]
  · rfl
  · exact (hF.comp (sliceSplit k).symm.measurable).aemeasurable

theorem volume_stripBox (k : Fin (d + 1)) (δ : ℝ) {W : Set (ℝ × (Fin d → ℝ))}
    (hW : MeasurableSet W) :
    volume (stripBox k δ W) = ENNReal.ofReal (2 * δ) * volume W := by
  rw [stripBox, (measurePreserving_sliceSplit k).measure_preimage
    (measurableSet_Ioc.prod hW).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioc, sub_zero]

/-- `∫_E |f| ≤ C ‖f‖_{L_p(Q)}` for a set `E ⊆ Q` of finite measure. -/
theorem lintegral_le_eLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) {Q E : Set (ℝ × (Fin (d + 1) → ℝ))}
    (hEQ : E ⊆ Q) {f : ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict Q)) :
    ∫⁻ x in E, ‖f x‖ₑ ≤
      eLpNorm f p (volume.restrict Q) * volume E ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) := by
  have hfE : AEStronglyMeasurable f (volume.restrict E) := hf.mono_measure
    (Measure.restrict_mono hEQ le_rfl)
  rw [← eLpNorm_one_eq_lintegral_eNorm hfE]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := p) hp hfE).trans ?_
  rw [Measure.restrict_apply_univ]
  exact mul_le_mul_left (eLpNorm_mono_measure f (Measure.restrict_mono hEQ le_rfl)) _

/-- **The averaged boundary condition** for an `L_p` limit of functions vanishing on
`{x^k = 0}` whose `x^k`-derivatives converge in `L_p(Q)`. -/
theorem tendsto_strip_of_approx (k : Fin (d + 1)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g h : ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hg : MemLp g p (volume.restrict {x | 0 < x.2 k}))
    (hh : MemLp h p (volume.restrict {x | 0 < x.2 k}))
    (gm hm : ℕ → ℝ × (Fin (d + 1) → ℝ) → ℂ) (hgc : ∀ m, Continuous (gm m))
    (hhc : ∀ m, Continuous (hm m)) (hg0 : ∀ m w, gm m (sliceIncl k 0 w) = 0)
    (hgd : ∀ m w r, HasDerivAt (fun s => gm m (sliceIncl k s w)) (hm m (sliceIncl k r w)) r)
    (hgt : Tendsto (fun m => eLpNorm (gm m - g) p (volume.restrict {x | 0 < x.2 k})) atTop
      (𝓝 0))
    (hht : Tendsto (fun m => eLpNorm (hm m - h) p (volume.restrict {x | 0 < x.2 k})) atTop
      (𝓝 0))
    (K : Set (ℝ × (Fin (d + 1) → ℝ))) (hK : IsCompact K) :
    Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in {x | 0 < x.2 k} ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖g x‖)
      (𝓝[>] 0) (𝓝 0) := by
  set Q : Set (ℝ × (Fin (d + 1) → ℝ)) := {x | 0 < x.2 k}
  have hQm : MeasurableSet Q :=
    measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_snd)
  set W := tanProj k '' K
  have hWc : IsCompact W := hK.image (continuous_tanProj k)
  have hWm : MeasurableSet W := hWc.isClosed.measurableSet
  have hWf : volume W ≠ ⊤ := hWc.measure_lt_top.ne
  have hEm : ∀ δ, MeasurableSet (stripBox k δ W) := fun δ => measurableSet_stripBox k δ hWm
  have hEf : ∀ δ, volume (stripBox k δ W) ≠ ⊤ := fun δ => by
    rw [volume_stripBox k δ hWm]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWf
  set c : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal
  have hc : 0 ≤ c := by
    simp only [c, ENNReal.toReal_one, div_one, sub_nonneg]
    rcases eq_or_ne p ⊤ with rfl | hpt'
    · simp
    · exact div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hpt' hp) ENNReal.toReal_nonneg
  -- the strip estimate for `g`
  have hkey : ∀ δ, 0 < δ → ∫⁻ x in stripBox k δ W, ‖g x‖ₑ ≤
      ENNReal.ofReal (2 * δ) * ∫⁻ x in stripBox k δ W, ‖h x‖ₑ := fun δ hδ => by
    have hm1 : ∀ m, ∫⁻ x in stripBox k δ W, ‖gm m x‖ₑ ≤
        ENNReal.ofReal (2 * δ) * ∫⁻ x in stripBox k δ W, ‖hm m x‖ₑ := fun m => by
      rw [lintegral_stripBox k δ (hgc m).measurable.eNorm,
        lintegral_stripBox k δ (hhc m).measurable.eNorm]
      exact lintegral_strip_le k (hhc m) (hg0 m) (hgd m) δ W
    set C := volume (stripBox k δ W) ^ c
    have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hc (hEf δ)
    have hsub := stripBox_subset k δ W
    have herr : ∀ {f f' : ℝ × (Fin (d + 1) → ℝ) → ℂ},
        AEStronglyMeasurable f' (volume.restrict Q) →
        ∫⁻ x in stripBox k δ W, ‖f x‖ₑ ≤ (∫⁻ x in stripBox k δ W, ‖f' x‖ₑ) +
          ∫⁻ x in stripBox k δ W, ‖(f - f') x‖ₑ := fun {f f'} hf' => by
      rw [← lintegral_add_left' (hf'.mono_measure (Measure.restrict_mono hsub le_rfl)).eNorm]
      refine lintegral_mono fun x => ?_
      calc ‖f x‖ₑ = ‖f' x + (f - f') x‖ₑ := by simp
        _ ≤ ‖f' x‖ₑ + ‖(f - f') x‖ₑ := eNorm_add_le _ _
    -- bound for each `m`
    have hb : ∀ m, ∫⁻ x in stripBox k δ W, ‖g x‖ₑ ≤
        C * eLpNorm (gm m - g) p (volume.restrict Q) + ENNReal.ofReal (2 * δ) *
          ((∫⁻ x in stripBox k δ W, ‖h x‖ₑ) +
            C * eLpNorm (hm m - h) p (volume.restrict Q)) := fun m => by
      have e1 := herr (f := g) (f' := gm m) (hgc m).aestronglyMeasurable
      have e2 := herr (f := hm m) (f' := h) hh.aestronglyMeasurable
      have l1 : ∫⁻ x in stripBox k δ W, ‖(g - gm m) x‖ₑ ≤
          C * eLpNorm (gm m - g) p (volume.restrict Q) := by
        have := lintegral_le_eLpNorm hp hsub
          ((hgc m).aestronglyMeasurable.sub hg.aestronglyMeasurable)
          (f := gm m - g)
        refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (mul_comm _ _)))
        refine lintegral_congr fun x => ?_
        rw [← eNorm_neg]; simp
      have l2 : ∫⁻ x in stripBox k δ W, ‖(hm m - h) x‖ₑ ≤
          C * eLpNorm (hm m - h) p (volume.restrict Q) :=
        (lintegral_le_eLpNorm hp hsub
          ((hhc m).aestronglyMeasurable.sub hh.aestronglyMeasurable)).trans
          (le_of_eq (mul_comm _ _))
      calc ∫⁻ x in stripBox k δ W, ‖g x‖ₑ
          ≤ (∫⁻ x in stripBox k δ W, ‖gm m x‖ₑ) + ∫⁻ x in stripBox k δ W, ‖(g - gm m) x‖ₑ := e1
        _ ≤ ENNReal.ofReal (2 * δ) * (∫⁻ x in stripBox k δ W, ‖hm m x‖ₑ) +
              C * eLpNorm (gm m - g) p (volume.restrict Q) := add_le_add (hm1 m) l1
        _ ≤ ENNReal.ofReal (2 * δ) * ((∫⁻ x in stripBox k δ W, ‖h x‖ₑ) +
              C * eLpNorm (hm m - h) p (volume.restrict Q)) +
              C * eLpNorm (gm m - g) p (volume.restrict Q) := by
            gcongr; exact e2.trans (add_le_add le_rfl l2)
        _ = _ := add_comm _ _
    have hlim : Tendsto (fun m => C * eLpNorm (gm m - g) p (volume.restrict Q) +
        ENNReal.ofReal (2 * δ) * ((∫⁻ x in stripBox k δ W, ‖h x‖ₑ) +
          C * eLpNorm (hm m - h) p (volume.restrict Q))) atTop
        (𝓝 (C * 0 + ENNReal.ofReal (2 * δ) * ((∫⁻ x in stripBox k δ W, ‖h x‖ₑ) + C * 0))) := by
      refine (ENNReal.Tendsto.const_mul hgt (Or.inr hC)).add
        (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add
          (ENNReal.Tendsto.const_mul hht (Or.inr hC))) (Or.inr ENNReal.ofReal_ne_top))
    simp only [mul_zero, zero_add, add_zero] at hlim
    exact ge_of_tendsto' hlim hb
  -- `∫_{E_δ} |h| → 0`
  have hhE : Tendsto (fun δ : ℝ => ∫⁻ x in stripBox k δ W, ‖h x‖ₑ) (𝓝[>] 0) (𝓝 0) := by
    have hh' : AEMeasurable (fun x => ‖h x‖ₑ) (volume.restrict Q) :=
      hh.aestronglyMeasurable.eNorm
    have e : ∀ δ, ∫⁻ x in stripBox k δ W, ‖h x‖ₑ =
        ∫⁻ x in Q, (stripBox k δ W).indicator (fun x => ‖h x‖ₑ) x := fun δ => by
      rw [lintegral_indicator (hEm δ), Measure.restrict_restrict (hEm δ),
        inter_eq_left.2 (stripBox_subset k δ W)]
    simp_rw [e]
    have hfin : ∫⁻ x in Q, (stripBox k 1 W).indicator (fun x => ‖h x‖ₑ) x ≠ ⊤ := by
      rw [← e]
      refine ne_top_of_le_ne_top ?_ (lintegral_le_eLpNorm hp (stripBox_subset k 1 W)
        hh.aestronglyMeasurable)
      exact ENNReal.mul_ne_top hh.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg hc (hEf 1))
    have h0 := tendsto_lintegral_filter_of_dominated_convergence'
      (μ := volume.restrict Q) (l := 𝓝[>] (0 : ℝ))
      (F := fun δ => (stripBox k δ W).indicator (fun x => ‖h x‖ₑ)) (f := 0)
      ((stripBox k 1 W).indicator fun x => ‖h x‖ₑ)
      (Eventually.of_forall fun δ => hh'.indicator (hEm δ))
      (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun δ hδ =>
        Eventually.of_forall fun x => by
          by_cases hx : x ∈ stripBox k δ W
          · have hx1 : x ∈ stripBox k 1 W :=
              ⟨⟨hx.1.1, hx.1.2.trans (by linarith [hδ.2])⟩, hx.2⟩
            simp [indicator_of_mem hx, indicator_of_mem hx1]
          · simp [indicator_of_notMem hx])
      hfin
      ((ae_restrict_mem hQm).mono fun x hx => by
        have hxk : 0 < x.2 k := hx
        refine tendsto_const_nhds.congr' ?_
        refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (show (0 : ℝ) < x.2 k / 2 by linarith))
          fun δ hδ => ?_
        have hx' : x ∉ stripBox k δ W := fun h' => by
          have h2 : x.2 k ≤ 2 * δ := h'.1.2
          linarith [hδ.2]
        simp [indicator_of_notMem hx'])
    simpa using h0
  -- conclusion
  have hupper : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      δ⁻¹ * ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖g x‖ ≤
        2 * (∫⁻ x in stripBox k δ W, ‖h x‖ₑ).toReal := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => ?_
    have hδ0 : (0 : ℝ) < δ := hδ
    have hsub : Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}) ⊆ stripBox k δ W := fun x hx =>
      ⟨⟨hx.1, hx.2.2⟩, ⟨x, hx.2.1, rfl⟩⟩
    have hgE : AEStronglyMeasurable g (volume.restrict (Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}))) :=
      hg.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    have hfinh : ∫⁻ x in stripBox k δ W, ‖h x‖ₑ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top hh.eLpNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hc (hEf δ)))
        (lintegral_le_eLpNorm hp (stripBox_subset k δ W) hh.aestronglyMeasurable)
    rw [integral_norm_eq_lintegral_eNorm hgE]
    have h1 : ∫⁻ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖g x‖ₑ ≤
        ENNReal.ofReal (2 * δ) * ∫⁻ x in stripBox k δ W, ‖h x‖ₑ :=
      (lintegral_mono_set hsub).trans (hkey δ hδ0)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinh) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
    calc δ⁻¹ * (∫⁻ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖g x‖ₑ).toReal
        ≤ δ⁻¹ * (2 * δ * (∫⁻ x in stripBox k δ W, ‖h x‖ₑ).toReal) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * (∫⁻ x in stripBox k δ W, ‖h x‖ₑ).toReal := by field_simp
  have hlower : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 ≤ δ⁻¹ * ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖g x‖ :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ =>
      mul_nonneg (inv_nonneg.2 (le_of_lt hδ)) (integral_nonneg fun _ => norm_nonneg _)
  have hR : Tendsto (fun δ : ℝ => 2 * (∫⁻ x in stripBox k δ W, ‖h x‖ₑ).toReal) (𝓝[>] 0)
      (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hhE
    simpa using this.const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR hlower hupper

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
