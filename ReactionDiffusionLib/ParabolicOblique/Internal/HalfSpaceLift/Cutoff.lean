/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.Linear
public import ReactionDiffusionLib.ParabolicOblique.IsLiftClassG
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Cutoff
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.VanishingProduct

/-!
# Compactly supported smooth approximants of the data class `G`

The approximants in `IsLiftClassG p Q g gt gx` are smooth on `ℝ^{d+1}` but need not have compact
support. Multiplying by the cut-offs `ζ_m(z) = b(z/(m+1))` (`Krylov.cutoff`, with
`|∂ζ_m| ≤ C/(m+1)`) and choosing `m` along a diagonal gives smooth compactly supported
approximants with the same limits (`IsLiftClassG.exists_smooth_compact`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

/-- The cut-off `ζ_m = Krylov.cutoff (1/(m+1))`. -/
noncomputable def cutM (m : ℕ) : ℝ × (Fin d → ℝ) → ℝ := cutoff (d := d) (1 / ((m : ℝ) + 1))

theorem contDiff_cutM (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutM (d := d) m) :=
  contDiff_bump0.comp (contDiff_id.const_smul _) |>.of_le (by simp)

theorem tendsto_cutM_sub_one (z : ℝ × (Fin d → ℝ)) :
    Tendsto (fun m : ℕ => cutM (d := d) m z - 1) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := cutoff_props (d := d)
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨M, hM⟩ := exists_nat_ge ‖z‖
  filter_upwards [eventually_ge_atTop M] with m hm
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : ‖(1 / ((m : ℝ) + 1)) • z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hpos]
    have : (M : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [cutM, (hC _ (by positivity)).2.2.1 z h1, sub_self]

/-- Cut-off approximation of one smooth function with `φ, ∂_t φ, ∂_i φ ∈ L_p(μ)`. -/
theorem tendsto_cutM_mul {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞)
    {μ : Measure (ℝ × (Fin d → ℝ))} {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ 1 φ)
    (h0 : MemLp φ p μ) (hT : MemLp (dTc φ) p μ) (hX : ∀ i, MemLp (dXc φ i) p μ) :
    Tendsto (fun m => eLpNorm ((fun z => (cutM m z : ℂ) * φ z) - φ) p μ) atTop (𝓝 0) ∧
    Tendsto (fun m => eLpNorm (dTc (fun z => (cutM m z : ℂ) * φ z) - dTc φ) p μ) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun m => eLpNorm (dXc (fun z => (cutM m z : ℂ) * φ z) i - dXc φ i) p μ)
      atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨C, hC0, hC⟩ := cutoff_props (d := d)
  have hc1 : ∀ (m : ℕ) z, |cutM (d := d) m z - 1| ≤ 1 := fun m z => by
    have := (hC (1 / ((m : ℝ) + 1)) (by positivity)).2.1 z
    rw [abs_le]; constructor <;> simp only [cutM] at this ⊢ <;> linarith [this.1, this.2]
  have hcm : ∀ m, AEStronglyMeasurable (fun z => cutM (d := d) m z - 1) μ := fun m =>
    ((contDiff_cutM m).continuous.sub continuous_const).aestronglyMeasurable
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun m : ℕ => cutM (d := d) m z - 1) atTop (𝓝 0) :=
    ae_of_all _ tendsto_cutM_sub_one
  have hdiff : ∀ m, Differentiable ℝ (cutM (d := d) m) := fun m =>
    (contDiff_cutM m).differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  -- the multiplier part
  have hA : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, MemLp f p μ →
      Tendsto (fun m => eLpNorm (fun z => ((cutM m z - 1 : ℝ) : ℂ) * f z) p μ) atTop (𝓝 0) :=
    fun hf => tendsto_eLpNorm_mul_of_tendsto_zero hp0 hpt hf hcm hc1 hlim
  -- the derivative of the cut-off part
  have hB : ∀ (v : ℝ × (Fin d → ℝ)), (∀ (m : ℕ) z, |fderiv ℝ (cutM (d := d) m) z v| ≤
      1 / ((m : ℝ) + 1) * C) →
      Tendsto (fun m => eLpNorm (fun z => φ z * (fderiv ℝ (cutM (d := d) m) z v : ℂ)) p μ)
        atTop (𝓝 0) := fun v hv => by
    have hle : ∀ m : ℕ, eLpNorm (fun z => φ z * (fderiv ℝ (cutM (d := d) m) z v : ℂ)) p μ ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1) * C) * eLpNorm φ p μ := fun m =>
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (h0.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp (((contDiff_cutM m).continuous_fderiv (by simp)).clm_apply
          continuous_const)).aestronglyMeasurable) (ae_of_all _ fun z => by
          change ‖φ z * (fderiv ℝ (cutM m) z v : ℂ)‖ ≤ _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hv m z) (norm_nonneg _)) _
    have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1) * C) * eLpNorm φ p μ)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1) * C) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const C
      have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr h0.eLpNorm_ne_top)
      simpa using h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hle
  have hfd : ∀ (m : ℕ) (v : ℝ × (Fin d → ℝ)), (fun z => fderiv ℝ (fun z =>
      (cutM (d := d) m z : ℂ) * φ z) z v - fderiv ℝ φ z v) = fun z =>
      ((cutM m z - 1 : ℝ) : ℂ) * fderiv ℝ φ z v + φ z * (fderiv ℝ (cutM m) z v : ℂ) :=
    fun m v => funext fun z => by
      rw [fderiv_ofReal_mul_apply (hdiff m) hφd]; push_cast; ring
  have hsum : ∀ {a b : ℕ → ℝ × (Fin d → ℝ) → ℂ},
      Tendsto (fun m => eLpNorm (a m) p μ) atTop (𝓝 0) →
      Tendsto (fun m => eLpNorm (b m) p μ) atTop (𝓝 0) →
      Tendsto (fun m => eLpNorm (a m + b m) p μ) atTop (𝓝 0) := fun ha hb =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using ha.add hb)
      (fun _ => zero_le) fun m => eLpNorm_add_le hp1
  refine ⟨?_, ?_, fun i => ?_⟩
  · have : ∀ m : ℕ, (fun z => (cutM (d := d) m z : ℂ) * φ z) - φ =
        fun z => ((cutM m z - 1 : ℝ) : ℂ) * φ z := fun m => funext fun z => by
      simp only [Pi.sub_apply]; push_cast; ring
    simp_rw [this]
    exact hA h0
  · have : ∀ m : ℕ, dTc (fun z => (cutM (d := d) m z : ℂ) * φ z) - dTc φ =
        (fun z => ((cutM m z - 1 : ℝ) : ℂ) * dTc φ z) +
          fun z => φ z * (fderiv ℝ (cutM m) z (1, 0) : ℂ) := fun m => by
      funext z
      have := congrFun (hfd m (1, 0)) z
      simpa [dTc] using this
    simp_rw [this]
    exact hsum (hA hT) (hB (1, 0) fun m z => (hC _ (by positivity)).2.2.2.2.1 z)
  · have : ∀ m : ℕ, dXc (fun z => (cutM (d := d) m z : ℂ) * φ z) i - dXc φ i =
        (fun z => ((cutM m z - 1 : ℝ) : ℂ) * dXc φ i z) +
          fun z => φ z * (fderiv ℝ (cutM m) z (0, Pi.single i 1) : ℂ) := fun m => by
      funext z
      have := congrFun (hfd m (0, Pi.single i 1)) z
      simpa [dXc] using this
    simp_rw [this]
    exact hsum (hA (hX i)) (hB _ fun m z => (hC _ (by positivity)).2.2.2.2.2.1 i z)

theorem hasCompactSupport_cutM_mul (m : ℕ) (φ : ℝ × (Fin d → ℝ) → ℂ) :
    HasCompactSupport fun z => (cutM (d := d) m z : ℂ) * φ z := by
  obtain ⟨C, -, hC⟩ := cutoff_props (d := d)
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × (Fin d → ℝ)) (2 * ((m : ℝ) + 1)))
    fun z hz => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  have h2 : ‖(1 / ((m : ℝ) + 1)) • z‖ ≥ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div, ge_iff_le,
      le_inv_mul_iff₀ hpos]
    linarith
  have hz0 : cutM (d := d) m z = 0 := (hC _ (by positivity)).2.2.2.1 z h2
  simp [hz0]

/-- **Smooth compactly supported approximants of the class `G`.** -/
theorem IsLiftClassG.exists_smooth_compact {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} {g gt : ℝ × (Fin d → ℝ) → ℂ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ} (hG : IsLiftClassG p Q g gt gx) :
    ∃ gs : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (gs n) ∧ HasCompactSupport (gs n)) ∧
      Tendsto (fun n => eLpNorm (gs n - g) p (volume.restrict Q)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (dTc (gs n) - gt) p (volume.restrict Q)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (dXc (gs n) i - gx i) p (volume.restrict Q)) atTop
        (𝓝 0) := by
  obtain ⟨hgL, hgtL, hgxL, ψ, hψ, h0, hT, hX⟩ := hG
  set μ := volume.restrict Q
  set ε : ℕ → ℝ≥0∞ := fun n => (n : ℝ≥0∞)⁻¹
  have hε : Tendsto ε atTop (𝓝 0) := ENNReal.tendsto_inv_nat_nhds_zero
  have hεpos : ∀ n, 0 < ε n := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  have hψ1 : ∀ n, ContDiff ℝ 1 (ψ n) := fun n => (hψ n).of_le (by simp)
  set good : ℕ → Prop := fun n => MemLp (ψ n) p μ ∧ MemLp (dTc (ψ n)) p μ ∧
    ∀ i, MemLp (dXc (ψ n) i) p μ
  have hm : ∀ n, ∃ m : ℕ, good n →
      eLpNorm ((fun z => (cutM m z : ℂ) * ψ n z) - ψ n) p μ ≤ ε n ∧
      eLpNorm (dTc (fun z => (cutM m z : ℂ) * ψ n z) - dTc (ψ n)) p μ ≤ ε n ∧
      ∀ i, eLpNorm (dXc (fun z => (cutM m z : ℂ) * ψ n z) i - dXc (ψ n) i) p μ ≤ ε n := by
    intro n
    by_cases hn : good n
    · obtain ⟨t0, tT, tX⟩ := tendsto_cutM_mul hp1 hpt (hψ1 n) hn.1 hn.2.1 hn.2.2
      have e0 := (ENNReal.tendsto_nhds_zero.1 t0) _ (hεpos n)
      have eT := (ENNReal.tendsto_nhds_zero.1 tT) _ (hεpos n)
      have eX := Filter.eventually_all.2 fun i => (ENNReal.tendsto_nhds_zero.1 (tX i)) _ (hεpos n)
      obtain ⟨m, hm⟩ := (e0.and (eT.and eX)).exists
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose m hm using hm
  have memOf : ∀ {f F : ℝ × (Fin d → ℝ) → ℂ}, Continuous f → MemLp F p μ →
      eLpNorm (f - F) p μ ≤ 1 → MemLp f p μ := fun {f F} hf hF h => by
    have h1 : MemLp (f - F) p μ := lt_of_le_of_lt h ENNReal.one_lt_top
    simpa using h1.add hF
  have ev : ∀ {a : ℕ → ℝ≥0∞}, Tendsto a atTop (𝓝 0) → ∀ᶠ n in atTop, a n ≤ 1 := fun ha =>
    (ENNReal.tendsto_nhds_zero.1 ha) 1 one_pos
  have hgood : ∀ᶠ n in atTop, good n := by
    filter_upwards [ev h0, ev hT, Filter.eventually_all.2 fun i => ev (hX i)] with n h0n hTn hXn
    exact ⟨memOf (hψ n).continuous hgL h0n,
      memOf (continuous_dTc (hψ1 n) le_rfl) hgtL hTn,
      fun i => memOf (continuous_dXc (hψ1 n) le_rfl i) (hgxL i) (hXn i)⟩
  have comb : ∀ {a b c : ℕ → ℝ × (Fin d → ℝ) → ℂ},
      (∀ᶠ n in atTop, eLpNorm (a n - b n) p μ ≤ ε n) →
      Tendsto (fun n => eLpNorm (b n - c n) p μ) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (a n - c n) p μ) atTop (𝓝 0) := fun {a b c} hab hbc => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hε.add hbc)
      (Eventually.of_forall fun n => (zero_le : 0 ≤ eLpNorm (a n - c n) p μ)) ?_
    filter_upwards [hab] with n hn
    rw [← sub_add_sub_cancel (a n) (b n) (c n)]
    exact (eLpNorm_add_le hp1).trans (add_le_add hn le_rfl)
  refine ⟨fun n z => (cutM (m n) z : ℂ) * ψ n z, fun n =>
    ⟨(Complex.ofRealCLM.contDiff.comp (contDiff_cutM (m n))).mul (hψ n),
      hasCompactSupport_cutM_mul (m n) (ψ n)⟩, ?_, ?_, fun i => ?_⟩
  · exact comb (hgood.mono fun n hn => (hm n hn).1) h0
  · exact comb (b := fun n => dTc (ψ n)) (hgood.mono fun n hn => (hm n hn).2.1) hT
  · exact comb (b := fun n => dXc (ψ n) i) (hgood.mono fun n hn => (hm n hn).2.2 i) (hX i)

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
