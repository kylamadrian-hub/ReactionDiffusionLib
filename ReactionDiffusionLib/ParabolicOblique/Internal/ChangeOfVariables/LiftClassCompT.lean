/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.W01pZeroCompT
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.SmoothApproxDir
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.LiftClassComp

/-!
# Transport of the boundary data class `G` under a time-dependent `Ψ(t, x) = (t, Φ(t, x))`

Time-dependent change of variables. For `Q` measurable, `g ∈ G(Q)` (`IsLiftClassG`) and
`IsC11Family Φ DΦ Φt K L M H`: `g ∘ Ψ ∈ G(Ψ⁻¹(Q))` with
`∂_t(g ∘ Ψ) = g_t ∘ Ψ + Σ_k (D_k g ∘ Ψ) ∂_tΦ^k` and `D_i(g ∘ Ψ) = Σ_k (D_k g ∘ Ψ) D_iΦ^k`
(`IsLiftClassG.comp_timeMap`).

Proof: the smooth approximants of `g` may be taken with compact support
(`IsLiftClassG.exists_compact_approx`, cut-off); their compositions with `Ψ` are continuous,
compactly supported, Lipschitz along the time and space axes with line derivatives given by the
chain rule (almost everywhere in time), so they are approximated by `C^∞` functions
(`exists_smooth_approx_lip_dir_complex`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1 and p. 51.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Complex version of `exists_smooth_approx_lip_dir`, errors measured on `Q`. -/
theorem exists_smooth_approx_lip_dir_complex {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (Q : Set (ℝ × (Fin d → ℝ))) {f : ℝ × (Fin d → ℝ) → ℂ} {ι : Type*} [Finite ι]
    (w : ι → ℝ × (Fin d → ℝ)) {G : ι → ℝ × (Fin d → ℝ) → ℂ} {B R : ℝ} (hB : 0 ≤ B)
    (hf : Continuous f) (hfR : ∀ z, R < ‖z‖ → f z = 0) (hfB : ∀ z, ‖f z‖ ≤ B)
    (hGm : ∀ a, Measurable (G a)) (hGB : ∀ a z, ‖G a z‖ ≤ B)
    (hGR : ∀ a z, R < ‖z‖ → G a z = 0)
    (hl : ∀ a z (h h' : ℝ), ‖f (z + h • w a) - f (z + h' • w a)‖ ≤ B * |h - h'|)
    (hd : ∀ a, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => f (z + h • w a)) (G a z) 0)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      eLpNorm (ψ - f) p (volume.restrict Q) ≤ δ ∧
      ∀ a, eLpNorm (fun z => fderiv ℝ ψ z (w a) - G a z) p (volume.restrict Q) ≤ δ := by
  obtain ⟨ψ, hψ, -, h0, h1⟩ := exists_smooth_approx_lip_dir hp1 hp (gr := fun z => (f z).re)
    (gi := fun z => (f z).im) w (Gr := fun a z => (G a z).re) (Gi := fun a z => (G a z).im)
    (R := R) hB (Complex.continuous_re.comp hf) (Complex.continuous_im.comp hf)
    (fun z hz => by simp [hfR z hz]) (fun z hz => by simp [hfR z hz])
    (fun z => (Complex.abs_re_le_norm _).trans (hfB z))
    (fun z => (Complex.abs_im_le_norm _).trans (hfB z))
    (fun a => Complex.measurable_re.comp (hGm a)) (fun a => Complex.measurable_im.comp (hGm a))
    (fun a z => (Complex.abs_re_le_norm _).trans (hGB a z))
    (fun a z => (Complex.abs_im_le_norm _).trans (hGB a z))
    (fun a z hz => by simp [hGR a z hz]) (fun a z hz => by simp [hGR a z hz])
    (fun a z h h' => by
      have := Complex.abs_re_le_norm (f (z + h • w a) - f (z + h' • w a))
      rw [Complex.sub_re] at this
      exact this.trans (hl a z h h'))
    (fun a z h h' => by
      have := Complex.abs_im_le_norm (f (z + h • w a) - f (z + h' • w a))
      rw [Complex.sub_im] at this
      exact this.trans (hl a z h h'))
    (fun a => (hd a).mono fun z hz => Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hz)
    (fun a => (hd a).mono fun z hz => Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hz)
    hδ
  refine ⟨ψ, hψ, ?_, fun a => ?_⟩
  · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (le_of_eq_of_le ?_ h0)
    congr 1
    funext z
    simp only [Pi.sub_apply]
    rw [mul_comm, Complex.re_add_im]
  · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (le_of_eq_of_le ?_ (h1 a))
    congr 1
    funext z
    rw [mul_comm, Complex.re_add_im]

/-- Smooth approximants of `g ∈ G(Q)` may be taken with compact support. -/
theorem IsLiftClassG.exists_compact_approx {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} {g gt : ℝ × (Fin d → ℝ) → ℂ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ} (hg : ParabolicOblique.IsLiftClassG p Q g gt gx)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      eLpNorm (ψ - g) p (volume.restrict Q) ≤ δ + δ + δ ∧
      eLpNorm (fun z => fderiv ℝ ψ z dirT - gt z) p (volume.restrict Q) ≤ δ + δ + δ ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ ψ z (dirX i) - gx i z) p (volume.restrict Q) ≤
        δ + δ + δ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨hg0, hg1, hg2, ψ, hψ, l0, l1, l2⟩ := hg
  set μ := volume.restrict Q
  obtain ⟨n, ⟨hn0, hn1⟩, hn2⟩ := (((ENNReal.tendsto_nhds_zero.1 l0 δ hδ).and
    (ENNReal.tendsto_nhds_zero.1 l1 δ hδ)).and
    (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (l2 i) δ hδ)).exists
  by_cases hδt : δ = ∞
  · refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_, fun i => ?_⟩ <;>
      simp [hδt]
  have memOf : ∀ {f h : ℝ × (Fin d → ℝ) → ℂ}, eLpNorm (f - h) p μ ≤ δ → MemLp h p μ →
      MemLp f p μ := fun {f h} hle hh => by
    have h1 : MemLp (f - h) p μ := memLp_iff.2 (hle.trans_lt (lt_top_iff_ne_top.2 hδt))
    simpa using h1.add hh
  have hψ0 : MemLp (ψ n) p μ := memOf hn0 hg0
  obtain ⟨C, hC0, hC⟩ := cutoff_props (d := d)
  set χ : ℕ → ℝ × (Fin d → ℝ) → ℝ := fun k => cutoff (d := d) (scale k)
  have hχ : ∀ k, IsC2Bdd (χ k) := fun k => (hC _ (scale_pos k).le).1
  have hχd : ∀ k, Differentiable ℝ (χ k) := fun k => (hχ k).1.differentiable (by norm_num)
  have hχ01 : ∀ k z, 0 ≤ χ k z ∧ χ k z ≤ 1 := fun k => (hC _ (scale_pos k).le).2.1
  have hψd : Differentiable ℝ (ψ n) := (hψ n).differentiable (by simp)
  have hGd : ∀ k z v, fderiv ℝ (fun z => ψ n z * χ k z) z v =
      fderiv ℝ (ψ n) z v * χ k z + ψ n z * (fderiv ℝ (χ k) z v : ℂ) := by
    intro k z v
    have h := (hψd z).hasFDerivAt.mul
      ((Complex.ofRealCLM.hasFDerivAt).comp z (hχd k z).hasFDerivAt)
    rw [show (fun z => ψ n z * (χ k z : ℂ)) = ψ n * (Complex.ofRealCLM ∘ χ k) from rfl,
      h.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Function.comp_apply]
    ring
  -- a pointwise contraction
  have contr : ∀ k {f : ℝ × (Fin d → ℝ) → ℂ}, AEStronglyMeasurable f μ →
      eLpNorm (fun z => f z * χ k z) p μ ≤ eLpNorm f p μ := fun k f hf =>
    eLpNorm_mono_ae (hf.mul (Complex.continuous_ofReal.comp
      (hχd k).continuous).aestronglyMeasurable) (Eventually.of_forall fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ01 k z).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hχ01 k z).2)
  have hψc1 : ∀ v, Continuous fun z => fderiv ℝ (ψ n) z v := fun v =>
    ((hψ n).continuous_fderiv (by simp)).clm_apply continuous_const
  -- the cut-off errors
  have c0 := tendsto_mul_cutoff_sub (μ := μ) hp0 hp hg0
  have c1 := tendsto_mul_cutoff_sub (μ := μ) hp0 hp hg1
  have c2 := fun i => tendsto_mul_cutoff_sub (μ := μ) hp0 hp (hg2 i)
  have s1 := tendsto_mul_small (μ := μ) hp0 hp hψ0
    (ψ := fun k z => fderiv ℝ (χ k) z dirT)
    (fun k => ((hχ k).1.continuous_fderiv (by norm_num)).clm_apply continuous_const) hC0
    (fun k z => (hC _ (scale_pos k).le).2.2.2.2.1 z)
  have s2 := fun i => tendsto_mul_small (μ := μ) hp0 hp hψ0
    (ψ := fun k z => fderiv ℝ (χ k) z (dirX i))
    (fun k => ((hχ k).1.continuous_fderiv (by norm_num)).clm_apply continuous_const) hC0
    (fun k z => (hC _ (scale_pos k).le).2.2.2.2.2.1 i z)
  have ev0 := ENNReal.tendsto_nhds_zero.1 c0 δ hδ
  have ev1 := ENNReal.tendsto_nhds_zero.1 c1 δ hδ
  have ev2 := eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (c2 i) δ hδ
  have ev3 := ENNReal.tendsto_nhds_zero.1 s1 δ hδ
  have ev4 := eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (s2 i) δ hδ
  obtain ⟨k, hk0, hk1, hk2, hk3, hk4⟩ := (ev0.and (ev1.and (ev2.and (ev3.and ev4)))).exists
  have hχs : ContDiff ℝ (⊤ : ℕ∞) (χ k) :=
    (contDiff_bump0 (d := d)).comp (contDiff_id.const_smul (scale k))
  refine ⟨fun z => ψ n z * χ k z, (hψ n).mul (Complex.ofRealCLM.contDiff.comp hχs), ?_, ?_,
    ?_, fun i => ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall 0 (2 / scale k)) fun z hz => ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    have h2 : ‖scale k • z‖ ≥ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (scale_pos k).le]
      have := (div_lt_iff₀' (scale_pos k)).1 hz
      linarith
    simp [χ, (hC _ (scale_pos k).le).2.2.2.1 z h2]
  · have e : (fun z => ψ n z * χ k z) - g =
        (fun z => (ψ n - g) z * χ k z) + (fun z => g z * χ k z - g z) := by
      funext z; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [e]
    refine (eLpNorm_add_le hp1).trans ?_
    calc _ ≤ δ + δ := add_le_add ((contr k ((hψ n).continuous.aestronglyMeasurable.sub
        hg0.aestronglyMeasurable)).trans hn0) hk0
      _ ≤ δ + δ + δ := le_self_add
  · have e : (fun z => fderiv ℝ (fun z => ψ n z * χ k z) z dirT - gt z) =
        (fun z => (fderiv ℝ (ψ n) z (1, 0) - gt z) * χ k z) +
          (fun z => gt z * χ k z - gt z) + fun z => ψ n z * (fderiv ℝ (χ k) z dirT : ℂ) := by
      funext z; simp only [Pi.add_apply, hGd, dirT]; ring
    rw [e]
    refine (eLpNorm_add_le hp1).trans (add_le_add ((eLpNorm_add_le hp1).trans
      (add_le_add ((contr k ((hψc1 _).aestronglyMeasurable.sub
        hg1.aestronglyMeasurable)).trans hn1) hk1)) hk3)
  · have e : (fun z => fderiv ℝ (fun z => ψ n z * χ k z) z (dirX i) - gx i z) =
        (fun z => (fderiv ℝ (ψ n) z (0, Pi.single i 1) - gx i z) * χ k z) +
          (fun z => gx i z * χ k z - gx i z) +
            fun z => ψ n z * (fderiv ℝ (χ k) z (dirX i) : ℂ) := by
      funext z; simp only [Pi.add_apply, hGd, dirX]; ring
    rw [e]
    refine (eLpNorm_add_le hp1).trans (add_le_add ((eLpNorm_add_le hp1).trans
      (add_le_add ((contr k ((hψc1 _).aestronglyMeasurable.sub
        (hg2 i).aestronglyMeasurable)).trans (hn2 i)) (hk2 i))) (hk4 i))

/-- `∂_t(φ ∘ Ψ)` in fderiv form. -/
theorem chainDTT_cDT_eq (φ : ℝ × (Fin d → ℝ) → ℂ) (Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (z : ℝ × (Fin d → ℝ)) :
    chainDTT (cDT φ) (cDX φ) Φ Φt z = fderiv ℝ φ (timeMap Φ z) ((1 : ℝ), Φt z.1 z.2) := by
  rw [one_prod_eq, map_add, clm_zero_prod, chainDTT]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.real_smul, mul_comm]
  rfl

/-- `D_i(φ ∘ Ψ)` in fderiv form. -/
theorem chainDXT_cDX_eq (φ : ℝ × (Fin d → ℝ) → ℂ) (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    chainDXT (cDX φ) Φ DΦ i z =
      fderiv ℝ φ (timeMap Φ z) ((0 : ℝ), DΦ z.1 z.2 (Pi.single i 1)) := by
  rw [clm_zero_prod, chainDXT]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.real_smul, mul_comm]
  rfl

/-- The directions of `ψ ∘ Ψ`: `(1, ∂_tΦ)` (`none`) and `(0, D_xΦ e_i)` (`some i`). -/
def chainVec (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ) : Option (Fin d) → ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)
  | none => fun z => ((1 : ℝ), Φt z.1 z.2)
  | some i => fun z => ((0 : ℝ), DΦ z.1 z.2 (Pi.single i 1))

/-- **Transport of the class `G`, time-dependent `Ψ`.** -/
theorem IsLiftClassG.comp_timeMap {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q) {g gt : ℝ × (Fin d → ℝ) → ℂ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ} (hg : ParabolicOblique.IsLiftClassG p Q g gt gx)
    {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ DΦ Φt K L M H) :
    ParabolicOblique.IsLiftClassG p (timeMap Φ ⁻¹' Q) (fun z => g (timeMap Φ z))
      (chainDTT gt gx Φ Φt) (chainDXT gx Φ DΦ) := by
  have hg' := hg
  obtain ⟨hg0, hg1, hg2, -⟩ := hg
  have hΨc : Continuous (timeMap Φ) := hfam.continuous_timeMap
  set μ' := volume.restrict (timeMap Φ ⁻¹' Q)
  -- compactly supported approximants
  choose ψ hψs hψc e0 e1 e2 using fun m : ℕ => IsLiftClassG.exists_compact_approx hp1 hp hg'
    (δ := (m : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top m))
  have hε : Tendsto (fun m : ℕ => (m : ℝ≥0∞)⁻¹ + (m : ℝ≥0∞)⁻¹ + (m : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_inv_nat_nhds_zero.add ENNReal.tendsto_inv_nat_nhds_zero).add
      ENNReal.tendsto_inv_nat_nhds_zero
  have sq : ∀ {e : ℕ → ℝ≥0∞}, (∀ m, e m ≤ (m : ℝ≥0∞)⁻¹ + (m : ℝ≥0∞)⁻¹ + (m : ℝ≥0∞)⁻¹) →
      Tendsto e atTop (𝓝 0) := fun he =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le) he
  have hψd : ∀ m, Differentiable ℝ (ψ m) := fun m => (hψs m).differentiable (by simp)
  have hcDT : ∀ m, Continuous (cDT (ψ m)) := fun m =>
    ((hψs m).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcDX : ∀ m k, Continuous (cDX (ψ m) k) := fun m k =>
    (differentiable_cDX ((hψs m).of_le (by simp)) k).continuous
  have hdP : ∀ i k z, |dPhiT DΦ i k (z : ℝ × (Fin d → ℝ))| ≤ M.toNNReal := fun i k z =>
    (abs_dPhi_le (hfam.norm_deriv_le z.1) i k z.2).trans (Real.le_coe_toNNReal M)
  have hdPc : ∀ i k, Continuous fun z : ℝ × (Fin d → ℝ) => dPhiT DΦ i k z := fun i k =>
    (continuous_apply k).comp (hfam.continuous_deriv.clm_apply continuous_const)
  have hTB : ∀ k z, |Φt (z : ℝ × (Fin d → ℝ)).1 z.2 k| ≤ H.toNNReal := fun k z =>
    ((norm_le_pi_norm _ k).trans (hfam.norm_time_le _ _)).trans (Real.le_coe_toNNReal H)
  have hTm : ∀ k, Measurable fun z : ℝ × (Fin d → ℝ) => Φt z.1 z.2 k := fun k =>
    (measurable_pi_apply k).comp hfam.measurable_time
  -- convergence of the composed approximants
  have E0 : Tendsto (fun m => eLpNorm ((fun z => ψ m (timeMap Φ z)) -
      fun z => g (timeMap Φ z)) p μ') atTop (𝓝 0) := by
    have h1 := tendsto_eLpNorm_comp_mulT hfam hQ hp (f := fun m => ψ m - g)
      (fun m => ((hψs m).continuous.aestronglyMeasurable.sub hg0.aestronglyMeasurable))
      (sq e0) (c := fun _ => 1) (B := 1) measurable_const (fun _ => by simp)
    refine h1.congr fun m => ?_
    congr 1
    funext z
    simp
  have E1 : Tendsto (fun m => eLpNorm (chainDTT (cDT (ψ m)) (cDX (ψ m)) Φ Φt -
      chainDTT gt gx Φ Φt) p μ') atTop (𝓝 0) := by
    have e : ∀ m, chainDTT (cDT (ψ m)) (cDX (ψ m)) Φ Φt - chainDTT gt gx Φ Φt =
        (fun z => (cDT (ψ m) - gt) (timeMap Φ z) * (1 : ℝ)) +
          ∑ k, fun z => (cDX (ψ m) k - gx k) (timeMap Φ z) * Φt z.1 z.2 k := fun m => by
      funext z
      simp only [Pi.sub_apply, Pi.add_apply, chainDTT, Finset.sum_apply, sub_mul,
        Finset.sum_sub_distrib, Complex.ofReal_one, mul_one]
      ring
    simp_rw [e]
    have t0 := tendsto_eLpNorm_comp_mulT hfam hQ hp (f := fun m => cDT (ψ m) - gt)
      (fun m => (hcDT m).aestronglyMeasurable.sub hg1.aestronglyMeasurable) (sq e1)
      (c := fun _ => 1) (B := 1) measurable_const (fun _ => by simp)
    have t1 := tendsto_eLpNorm_finset_sum hp1 Finset.univ
      (g := fun k m z => (cDX (ψ m) k - gx k) (timeMap Φ z) * Φt z.1 z.2 k)
      fun k _ => tendsto_eLpNorm_comp_mulT hfam hQ hp
        (fun m => (hcDX m k).aestronglyMeasurable.sub (hg2 k).aestronglyMeasurable)
        (sq fun m => e2 m k) (hTm k) (hTB k)
    have h := t0.add t1
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun m => eLpNorm_add_le hp1
  have E2 : ∀ i, Tendsto (fun m => eLpNorm ((chainDXT (cDX (ψ m)) Φ DΦ -
      chainDXT gx Φ DΦ) i) p μ') atTop (𝓝 0) := fun i => by
    simp_rw [chainDXT_sub]
    exact tendsto_eLpNorm_finset_sum hp1 Finset.univ fun k _ =>
      tendsto_eLpNorm_comp_mulT hfam hQ hp
        (fun m => (hcDX m k).aestronglyMeasurable.sub (hg2 k).aestronglyMeasurable)
        (sq fun m => e2 m k) (hdPc i k).measurable (hdP i k)
  -- the limits belong to `L_p`
  have memSum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ × (Fin d → ℝ) → ℂ),
      (∀ k ∈ s, MemLp (f k) p μ') → MemLp (∑ k ∈ s, f k) p μ' := fun s f h =>
    memLp_iff.2 ((eLpNorm_sum_le hp1).trans_lt
      (ENNReal.sum_lt_top.2 fun k hk => (h k hk).eLpNorm_lt_top))
  have hG0 : MemLp (fun z => g (timeMap Φ z)) p μ' := hfam.memLp_comp hQ hp hg0
  have hG1 : MemLp (chainDTT gt gx Φ Φt) p μ' := by
    have e : chainDTT gt gx Φ Φt = (fun z => gt (timeMap Φ z)) +
        ∑ k, fun z => gx k (timeMap Φ z) * Φt z.1 z.2 k := by
      funext z; simp [chainDTT, Finset.sum_apply]
    rw [e]
    exact (hfam.memLp_comp hQ hp hg1).add (memSum _ _ fun k _ => memLp_mul_ofReal
      (hfam.memLp_comp hQ hp (hg2 k)) (hTm k).aestronglyMeasurable
      (Eventually.of_forall (hTB k)))
  have hG2 : ∀ i, MemLp (chainDXT gx Φ DΦ i) p μ' := by
    intro i
    have e : chainDXT gx Φ DΦ i = ∑ k, fun z => gx k (timeMap Φ z) * dPhiT DΦ i k z := by
      funext z; simp [chainDXT, Finset.sum_apply]
    rw [e]
    exact memSum _ _ fun k _ => memLp_mul_ofReal (hfam.memLp_comp hQ hp (hg2 k))
      (hdPc i k).measurable.aestronglyMeasurable (Eventually.of_forall (hdP i k))
  refine isLiftClassG_of_approx hG0 hG1 hG2 fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, contDiff_const, by simp, by simp, fun i => by simp⟩
  set η : ℝ≥0∞ := (n : ℝ≥0∞)⁻¹ / 2
  have hη : 0 < η := ENNReal.half_pos (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  obtain ⟨m, hm0, hm1, hm2⟩ := ((ENNReal.tendsto_nhds_zero.1 E0 η hη).and
    ((ENNReal.tendsto_nhds_zero.1 E1 η hη).and
      (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (E2 i) η hη))).exists
  -- mollify `ψ m ∘ Ψ`
  set f : ℝ × (Fin d → ℝ) → ℂ := fun z => ψ m (timeMap Φ z) with hf_def
  set G : Option (Fin d) → ℝ × (Fin d → ℝ) → ℂ :=
    fun a z => fderiv ℝ (ψ m) (timeMap Φ z) (chainVec DΦ Φt a z) with hG_def
  have hcs := hψc m
  obtain ⟨M₀, hM₀⟩ := (hψs m).continuous.bounded_above_of_compact_support hcs
  obtain ⟨M₁, hM₁⟩ := ((hψs m).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hcs.fderiv (𝕜 := ℝ))
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hM0 : 0 ≤ M := hfam.M_nonneg
  set B : ℝ := max M₀ (M₁ * max (max 1 H) M)
  have hB0 : 0 ≤ B := (mul_nonneg hM₁0 ((zero_le_one.trans (le_max_left _ _)).trans
    (le_max_left _ _))).trans (le_max_right _ _)
  have hψlip : ∀ a b, ‖ψ m a - ψ m b‖ ≤ M₁ * ‖a - b‖ := fun a b =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hψd m x) (fun x _ => hM₁ x)
      (mem_univ _) (mem_univ _)
  have hvec : ∀ a z, ‖chainVec DΦ Φt a z‖ ≤ max (max 1 H) M := fun a z => by
    cases a with
    | none =>
      simp only [chainVec, Prod.norm_def, norm_one]
      exact (max_le_max le_rfl (hfam.norm_time_le _ _)).trans (le_max_left _ _)
    | some i =>
      simp only [chainVec, Prod.norm_def, norm_zero]
      refine max_le ((zero_le_one.trans (le_max_left _ _)).trans (le_max_left _ _)) ?_
      refine (((DΦ z.1 z.2).le_opNorm _).trans ?_).trans (le_max_right _ _)
      exact (mul_le_mul (hfam.norm_deriv_le _ _) (norm_single_le i) (norm_nonneg _)
        hM0).trans (le_of_eq (mul_one M))
  obtain ⟨R₀, hR₀⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R, hR⟩ := hfam.exists_far R₀
  have hfar : ∀ z : ℝ × (Fin d → ℝ), R < ‖z‖ → timeMap Φ z ∉ tsupport (ψ m) := fun z hz hm' => by
    have := hR₀ hm'
    rw [mem_closedBall, dist_zero_right] at this
    linarith [hR z hz]
  have hvecm : ∀ a, Measurable (chainVec DΦ Φt a) := fun a => by
    cases a with
    | none => exact measurable_const.prodMk hfam.measurable_time
    | some i => exact (continuous_const.prodMk
        (hfam.continuous_deriv.clm_apply continuous_const)).measurable
  have hBH : max 1 H ≤ max (max 1 H) M := le_max_left _ _
  have hBM : M ≤ max (max 1 H) M := le_max_right _ _
  have hlipF : ∀ a z (h h' : ℝ), ‖f (z + h • dirTX a) - f (z + h' • dirTX a)‖ ≤
      B * |h - h'| := by
    intro a z h h'
    have hΔ : ‖timeMap Φ (z + h • dirTX a) - timeMap Φ (z + h' • dirTX a)‖ ≤
        max (max 1 H) M * |h - h'| := by
      cases a with
      | none =>
        simp only [dirTX, timeMap_add_dirT]
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · simp only [Prod.fst_sub, add_sub_add_left_eq_sub, Real.norm_eq_abs]
          exact le_mul_of_one_le_left (abs_nonneg _)
            ((le_max_left _ _).trans hBH)
        · simp only [Prod.snd_sub]
          refine (hfam.lip_time _ _ _).trans ?_
          rw [add_sub_add_left_eq_sub]
          exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hBH) (abs_nonneg _)
      | some i =>
        simp only [dirTX, timeMap_add_dirX]
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · simp only [Prod.fst_sub, sub_self, norm_zero]
          exact mul_nonneg ((zero_le_one.trans (le_max_left _ _)).trans hBH) (abs_nonneg _)
        · simp only [Prod.snd_sub]
          refine (hfam.norm_sub_le _ _ _).trans ?_
          rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
          refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
            (norm_single_le i)) hM0).trans ?_
          exact mul_le_mul_of_nonneg_right hBM (abs_nonneg _)
    calc ‖f (z + h • dirTX a) - f (z + h' • dirTX a)‖
        ≤ M₁ * ‖timeMap Φ (z + h • dirTX a) - timeMap Φ (z + h' • dirTX a)‖ := hψlip _ _
      _ ≤ M₁ * (max (max 1 H) M * |h - h'|) := mul_le_mul_of_nonneg_left hΔ hM₁0
      _ ≤ B * |h - h'| := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  have hderF : ∀ a, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => f (z + h • dirTX a)) (G a z) 0 := by
    intro a
    cases a with
    | none =>
      filter_upwards [hfam.hasDerivAt_time] with z hz
      have hz' : HasDerivAt (fun s => Φ s z.2) (Φt z.1 z.2) (z.1 + 0) := by simpa using hz
      have hc : HasDerivAt (fun h : ℝ => (((z.1 + h, Φ (z.1 + h) z.2)) : ℝ × (Fin d → ℝ)))
          ((1 : ℝ), Φt z.1 z.2) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add z.1).prodMk (hz'.comp_const_add z.1 0)
      have h := (hψd m (z.1 + 0, Φ (z.1 + 0) z.2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
      simp only [add_zero] at h
      refine (h.congr_deriv rfl).congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)
      simp only [Function.comp_apply, hf_def, dirTX, timeMap_add_dirT]
    | some i =>
      refine Eventually.of_forall fun z => ?_
      have h := hasDerivAt_comp_timeMap_dirX hfam (hψd m) i z
      rw [chainDXT_cDX_eq] at h
      exact h
  obtain ⟨θ, hθ, hθ0, hθ1⟩ := exists_smooth_approx_lip_dir_complex hp1 hp (timeMap Φ ⁻¹' Q)
    (f := f) dirTX (G := G) (B := B) (R := R) hB0 ((hψs m).continuous.comp hΨc)
    (fun z hz => image_eq_zero_of_notMem_tsupport (f := ψ m) (hfar z hz))
    (fun z => (hM₀ _).trans (le_max_left _ _))
    (fun a => (isBoundedBilinearMap_apply.continuous.measurable).comp
      ((((hψs m).continuous_fderiv (by simp)).comp hΨc).measurable.prodMk (hvecm a)))
    (fun a z => ((fderiv ℝ (ψ m) _).le_opNorm _).trans ((mul_le_mul (hM₁ _) (hvec a z)
      (norm_nonneg _) hM₁0).trans (le_max_right _ _)))
    (fun a z hz => by
      have h0 : fderiv ℝ (ψ m) (timeMap Φ z) = 0 :=
        notMem_support.1 fun hs => hfar z hz (support_fderiv_subset ℝ hs)
      simp [hG_def, h0])
    hlipF hderF hη
  refine ⟨θ, hθ, ?_, ?_, fun i => ?_⟩
  · have e : θ - (fun z => g (timeMap Φ z)) =
        (θ - f) + ((fun z => ψ m (timeMap Φ z)) - fun z => g (timeMap Φ z)) := by abel
    rw [e, ← ENNReal.add_halves (n : ℝ≥0∞)⁻¹]
    exact (eLpNorm_add_le hp1).trans (add_le_add hθ0 hm0)
  · have e : (fun z => fderiv ℝ θ z (1, 0) - chainDTT gt gx Φ Φt z) =
        (fun z => fderiv ℝ θ z (dirTX none) - G none z) +
          (chainDTT (cDT (ψ m)) (cDX (ψ m)) Φ Φt - chainDTT gt gx Φ Φt) := by
      funext z
      simp only [Pi.add_apply, Pi.sub_apply, hG_def, chainVec, dirTX, dirT, chainDTT_cDT_eq]
      ring
    rw [e, ← ENNReal.add_halves (n : ℝ≥0∞)⁻¹]
    exact (eLpNorm_add_le hp1).trans (add_le_add (hθ1 none) hm1)
  · have e : (fun z => fderiv ℝ θ z (0, Pi.single i 1) - chainDXT gx Φ DΦ i z) =
        (fun z => fderiv ℝ θ z (dirTX (some i)) - G (some i) z) +
          (chainDXT (cDX (ψ m)) Φ DΦ - chainDXT gx Φ DΦ) i := by
      funext z
      simp only [Pi.add_apply, Pi.sub_apply, hG_def, chainVec, dirTX, dirX, chainDXT_cDX_eq]
      ring
    rw [e, ← ENNReal.add_halves (n : ℝ≥0∞)⁻¹]
    exact (eLpNorm_add_le hp1).trans (add_le_add (hθ1 (some i)) (hm2 i))

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
