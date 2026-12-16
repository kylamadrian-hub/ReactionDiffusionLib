/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.DissipEps

/-!
# The `L_p` dissipativity of `∂_t + L`: `λ‖u‖_{L_p} ≤ ‖Lu + u_t − λu‖_{L_p}`

Krylov, GSM 96, proof of Theorem 4.3.8 (p. 110): "it only remains to notice that by Lemma 2.2.11
`λ‖u‖_{𝓛_p(ℝ^{d+1})} ≤ ‖Lu + u_t − λu‖_{𝓛_p(ℝ^{d+1})}` (9)". Krylov derives (9) from the integral
representation `u = 𝒢_λ(λu − Lu − u_t)`; here (9) is proved on `ℝ^{d+1}_T` for every
`p ∈ (1, ∞)` by letting `ε ↓ 0` in `dissip_eps` and applying Hölder's inequality
(`dissip_C0`, for `C^{1,2}(Ω̄)` functions vanishing for large `|t| + |x|`), and then for all of
`W^{1,2}_p(ℝ^{d+1}_T)` by the density of these functions (`dissip_W12p`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ} {T : WithBot ℝ}

/-- The operator bound `‖Lu + u_t − λu‖_{L_p} ≤ (1 + κ⁻¹d² + |λ|) ‖u‖_{W^{1,2}_p}`, `p ≥ 1`. -/
theorem eLpNorm_heatP_le {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (hκ : 0 < κ) (lam : ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))}
    (hΩ : Ω = halfSpace d T) {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (huxx : ∀ i j, AEStronglyMeasurable (uxx i j) (volume.restrict Ω)) :
    eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p (volume.restrict Ω) ≤
      (1 + ENNReal.ofReal (κ⁻¹ * d ^ 2) + ‖(lam : ℂ)‖ₑ) * w12pNorm p Ω u ut ux uxx := by
  subst hΩ
  set ν := volume.restrict (halfSpace d T)
  set W := w12pNorm p (halfSpace d T) u ut ux uxx
  obtain ⟨hW1, hW2, -, -⟩ := le_w12pNorm (p := p) (Ω := halfSpace d T) (u := u) (ut := ut)
    (ux := ux) (uxx := uxx)
  have hsum : ∑ i, ∑ j, eLpNorm (uxx i j) p ν ≤ W := le_add_self
  have hL : eLpNorm (modelOp a uxx) p ν ≤ ENNReal.ofReal (κ⁻¹ * d ^ 2) * W := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := hessNorm uxx) (c := κ⁻¹ * d ^ 2)
      (aestronglyMeasurable_modelOp ha huxx) (Eventually.of_forall fun z => ?_) p).trans ?_
    · exact (norm_modelOp_le ha hκ _ z).trans_eq (by
        rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ hessNorm uxx z from Real.sqrt_nonneg _)])
    · gcongr
      exact (eLpNorm_hessNorm_le hp1 huxx).trans hsum
  have hsplit : (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) =
      modelOp a uxx + ut - (lam : ℂ) • u := by
    funext z; simp
  rw [hsplit]
  refine (eLpNorm_sub_le hp1).trans ?_
  rw [eLpNorm_const_smul]
  calc eLpNorm (modelOp a uxx + ut) p ν + ‖(lam : ℂ)‖ₑ * eLpNorm u p ν
      ≤ (eLpNorm (modelOp a uxx) p ν + eLpNorm ut p ν) + ‖(lam : ℂ)‖ₑ * W := by
        gcongr
        exact eLpNorm_add_le hp1
    _ ≤ (ENNReal.ofReal (κ⁻¹ * d ^ 2) * W + W) + ‖(lam : ℂ)‖ₑ * W := by gcongr
    _ = _ := by ring

section C0

variable {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
  {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}

/-- `(s + ε)^q s → s^{q+1}` as `ε ↓ 0` (with `s^{q+1} = 0` at `s = 0` if `q + 1 > 0`). -/
theorem tendsto_wgt_mul {s : ℝ} (hs : 0 ≤ s) {q r : ℝ} (hr : 0 < r) (hqr : 0 < q + r) :
    Tendsto (fun n : ℕ => (s + 1 / ((n : ℝ) + 1)) ^ q * s ^ r) atTop (𝓝 (s ^ (q + r))) := by
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0
    simp [Real.zero_rpow hr.ne', Real.zero_rpow hqr.ne']
  · have h1 : Tendsto (fun n : ℕ => s + 1 / ((n : ℝ) + 1)) atTop (𝓝 s) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add s
    have := (h1.rpow_const (p := q) (Or.inl hpos.ne')).mul_const (s ^ r)
    rwa [← Real.rpow_add hpos] at this

/-- **(9) for `C^{1,2}(Ω̄)` functions vanishing for large `|t| + |x|`.** -/
theorem dissip_C0 {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (hv : IsC12BarWitness (halfSpace d T) v vt vx vxx) {R : ℝ}
    (hR : ∀ z, R < |z.1| + ‖z.2‖ → v z = 0) {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞}
    (hp : 1 < p) (hpt : p ≠ ∞) :
    ENNReal.ofReal lam * eLpNorm v p (volume.restrict (halfSpace d T)) ≤
      eLpNorm (fun z => modelOp a vxx z + vt z - (lam : ℂ) * v z) p
        (volume.restrict (halfSpace d T)) := by
  obtain ⟨C, hC0, hC⟩ := hv.exists_bound
  set Ω := halfSpace d T
  set μ := volume.restrict Ω
  have hΩ := measurableSet_halfSpace d T
  set P := p.toReal
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hP : 1 < P := by
    have := ENNReal.toReal_strict_mono hpt hp; simpa using this
  set q := (P - 2) / 2
  set g : ℝ × (Fin d → ℝ) → ℂ := fun z => modelOp a vxx z + vt z - (lam : ℂ) * v z
  set K : Set (ℝ × (Fin d → ℝ)) := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hv0 : ∀ z, z ∉ K → v z = 0 := fun z hz => hR z (not_mem_closedBall_lt hz)
  have mv : AEStronglyMeasurable v μ := hv.2.2.2.1.2.1.aestronglyMeasurable hΩ
  have mg : AEStronglyMeasurable g μ :=
    ((aestronglyMeasurable_modelOp ha fun i j =>
      (hv.2.2.2.2.2.2 i j).2.1.aestronglyMeasurable hΩ).add
      (hv.2.2.2.2.1.2.1.aestronglyMeasurable hΩ)).sub (aestronglyMeasurable_const.mul mv)
  set BL := κ⁻¹ * d ^ 2 * (d * d * C)
  set Bg := BL + C + |lam| * C
  have hgB : ∀ z ∈ Ω, ‖g z‖ ≤ Bg := fun z hz => by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_modelOp_le_bound hκ ha fun i j => (hC z hz).2.2.2 i j)
        (hC z hz).2.1)) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC z hz).1 (abs_nonneg _)
  have hBg : 0 ≤ Bg := by positivity
  set M := C ^ 2 + 1
  have hM : 0 < M := by positivity
  -- the functions
  set εn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεn : ∀ n, 0 < εn n := fun n => by positivity
  have hεn1 : ∀ n, εn n ≤ 1 := fun n => by
    simp only [εn]; rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  set F : ℕ → ℝ × (Fin d → ℝ) → ℝ := fun n z => (‖v z‖ ^ 2 + εn n) ^ q * ‖v z‖ ^ 2
  set G : ℕ → ℝ × (Fin d → ℝ) → ℝ := fun n z => (‖v z‖ ^ 2 + εn n) ^ q * (‖v z‖ * ‖g z‖)
  set f : ℝ × (Fin d → ℝ) → ℝ := fun z => ‖v z‖ ^ P
  set Gf : ℝ × (Fin d → ℝ) → ℝ := fun z => ‖v z‖ ^ (P - 1) * ‖g z‖
  -- pointwise bounds
  have hW : ∀ n, ∀ z ∈ Ω, 0 < ‖v z‖ ^ 2 + εn n ∧ ‖v z‖ ^ 2 + εn n ≤ M := fun n z hz =>
    ⟨by positivity, add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hC z hz).1 2) (hεn1 n)⟩
  have bF : ∀ n, ∀ z ∈ Ω, ‖F n z‖ ≤ M ^ (P / 2) := fun n z hz => by
    obtain ⟨h0, h1⟩ := hW n z hz
    rw [Real.norm_of_nonneg (by positivity)]
    calc (‖v z‖ ^ 2 + εn n) ^ q * ‖v z‖ ^ 2 ≤ (‖v z‖ ^ 2 + εn n) ^ q * (‖v z‖ ^ 2 + εn n) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hεn n).le)
            (Real.rpow_nonneg h0.le _)
      _ = (‖v z‖ ^ 2 + εn n) ^ (P / 2) := by
          rw [← Real.rpow_add_one h0.ne']; congr 1; ring
      _ ≤ M ^ (P / 2) := Real.rpow_le_rpow h0.le h1 (by positivity)
  have bG : ∀ n, ∀ z ∈ Ω, ‖G n z‖ ≤ M ^ ((P - 1) / 2) * Bg := fun n z hz => by
    obtain ⟨h0, h1⟩ := hW n z hz
    rw [Real.norm_of_nonneg (by positivity)]
    change (‖v z‖ ^ 2 + εn n) ^ q * (‖v z‖ * ‖g z‖) ≤ _
    rw [← mul_assoc]
    refine mul_le_mul ?_ (hgB z hz) (norm_nonneg _) (by positivity)
    have hs : ‖v z‖ ≤ (‖v z‖ ^ 2 + εn n) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (hεn n).le)
    calc (‖v z‖ ^ 2 + εn n) ^ q * ‖v z‖ ≤
          (‖v z‖ ^ 2 + εn n) ^ q * (‖v z‖ ^ 2 + εn n) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg h0.le _)
      _ = (‖v z‖ ^ 2 + εn n) ^ ((P - 1) / 2) := by
          rw [← Real.rpow_add h0]; congr 1; ring
      _ ≤ M ^ ((P - 1) / 2) := Real.rpow_le_rpow h0.le h1 (by linarith)
  have h0F : ∀ n z, v z = 0 → F n z = 0 := fun n z h => by simp [F, h]
  have h0G : ∀ n z, v z = 0 → G n z = 0 := fun n z h => by simp [G, h]
  -- pointwise limits
  have lF : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (f z)) := fun z => by
    have h := tendsto_wgt_mul (sq_nonneg ‖v z‖) (q := q) (r := 1) one_pos (by
      simp only [q]; linarith)
    have e1 : ∀ n, F n z = (‖v z‖ ^ 2 + εn n) ^ q * (‖v z‖ ^ 2) ^ (1 : ℝ) := fun n => by
      rw [Real.rpow_one]
    have e2 : (‖v z‖ ^ 2) ^ (q + 1) = f z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; simp only [f, q]; congr 1
      push_cast; ring
    simp_rw [e1]; rwa [e2] at h
  have lG : ∀ z, Tendsto (fun n => G n z) atTop (𝓝 (Gf z)) := fun z => by
    have h := tendsto_wgt_mul (sq_nonneg ‖v z‖) (q := q) (r := 1 / 2) (by norm_num) (by
      simp only [q]; linarith)
    have e1 : ∀ n, G n z = (‖v z‖ ^ 2 + εn n) ^ q * (‖v z‖ ^ 2) ^ (1 / 2 : ℝ) * ‖g z‖ :=
      fun n => by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]; simp only [G]; ring
    have e2 : (‖v z‖ ^ 2) ^ (q + 1 / 2) = ‖v z‖ ^ (P - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; simp only [q]; congr 1
      push_cast; ring
    simp_rw [e1]; rw [e2] at h
    exact h.mul_const _
  -- dominated convergence
  have hbd : ∀ B : ℝ, Integrable (K.indicator fun _ => B) μ := fun B =>
    ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator
      hK.isClosed.measurableSet).mono_measure Measure.restrict_le_self
  have hdom : ∀ (H : ℝ × (Fin d → ℝ) → ℝ) (B : ℝ), (∀ z ∈ Ω, ‖H z‖ ≤ B) →
      (∀ z, v z = 0 → H z = 0) → ∀ᵐ z ∂μ, ‖H z‖ ≤ K.indicator (fun _ => B) z :=
    fun H B hB h0 => ae_restrict_of_forall_mem hΩ fun z hz => by
      by_cases hzK : z ∈ K
      · rw [indicator_of_mem hzK]; exact hB z hz
      · rw [indicator_of_notMem hzK, h0 z (hv0 z hzK), norm_zero]
  have mw : ∀ n, AEStronglyMeasurable (fun z => (‖v z‖ ^ 2 + εn n) ^ q) μ := fun n => by
    have : ContinuousOn (fun z => (‖v z‖ ^ 2 + εn n) ^ q) Ω :=
      ((hv.2.2.2.1.2.1.norm.pow 2).add continuousOn_const).rpow_const
        fun z _ => Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (hεn n)).ne'
    exact this.aestronglyMeasurable hΩ
  have tF := tendsto_integral_of_dominated_convergence (μ := μ) (F := F) (f := f) _
    (fun n => (mw n).mul (mv.norm.pow 2)) (hbd _) (fun n => hdom _ _ (bF n) (h0F n))
    (Eventually.of_forall lF)
  have tG := tendsto_integral_of_dominated_convergence (μ := μ) (F := G) (f := Gf) _
    (fun n => (mw n).mul (mv.norm.mul mg.norm)) (hbd _) (fun n => hdom _ _ (bG n) (h0G n))
    (Eventually.of_forall lG)
  have hreal : lam * ∫ z, f z ∂μ ≤ ∫ z, Gf z ∂μ :=
    le_of_tendsto_of_tendsto' (tF.const_mul lam) tG fun n =>
      dissip_eps hκ ha hv hR (hεn n) hP lam
  -- integrability of the limits
  have mf : AEStronglyMeasurable f μ := (mv.norm.aemeasurable.pow_const P).aestronglyMeasurable
  have mGf : AEStronglyMeasurable Gf μ :=
    (mv.norm.aemeasurable.pow_const (P - 1)).aestronglyMeasurable.mul mg.norm
  have iF : Integrable f μ := (hbd (C ^ P)).mono' mf (hdom _ _ (fun z hz => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hC z hz).1 (by linarith))
    fun z h => by simp [f, h, Real.zero_rpow (by linarith : P ≠ 0)])
  have iGf : Integrable Gf μ := (hbd (C ^ (P - 1) * Bg)).mono' mGf (hdom _ _ (fun z hz => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hC z hz).1 (by linarith))
        (hgB z hz) (norm_nonneg _) (by positivity))
    fun z h => by simp [Gf, h, Real.zero_rpow (by linarith : P - 1 ≠ 0)])
  -- to lower integrals
  set J := ∫⁻ z, ‖v z‖ₑ ^ P ∂μ
  set Gp := ∫⁻ z, ‖g z‖ₑ ^ P ∂μ
  have eJ : ENNReal.ofReal (∫ z, f z ∂μ) = J := by
    rw [ofReal_integral_eq_lintegral_ofReal iF (Eventually.of_forall fun z => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm]
  have eG : ENNReal.ofReal (∫ z, Gf z ∂μ) = ∫⁻ z, ‖v z‖ₑ ^ (P - 1) * ‖g z‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal iGf (Eventually.of_forall fun z => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm, ofReal_norm]
  have hJt : J ≠ ∞ := by rw [← eJ]; exact ENNReal.ofReal_ne_top
  have hlin : ENNReal.ofReal lam * J ≤ ∫⁻ z, ‖v z‖ₑ ^ (P - 1) * ‖g z‖ₑ ∂μ := by
    rw [← eJ, ← eG, ← ENNReal.ofReal_mul hlam.le]
    exact ENNReal.ofReal_le_ofReal hreal
  -- Hölder
  have hPP := (Real.HolderConjugate.conjExponent hP).symm
  have hP'0 : 0 < P.conjExponent := hPP.pos
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hPP
    (f := fun z => ‖v z‖ₑ ^ (P - 1)) (g := fun z => ‖g z‖ₑ)
    (mv.eNorm.pow_const _) mg.eNorm
  have e3 : ∀ z, (‖v z‖ₑ ^ (P - 1)) ^ P.conjExponent = ‖v z‖ₑ ^ P := fun z => by
    rw [← ENNReal.rpow_mul]; congr 1
    simp only [Real.conjExponent]; field_simp [(by linarith : P - 1 ≠ 0)]
  simp only [Pi.mul_apply, e3] at hhol
  -- conclusion
  have hnv : eLpNorm v p μ = J ^ (1 / P) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt mv]
  have hng : eLpNorm g p μ = Gp ^ (1 / P) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt mg]
  rw [hnv, hng]
  rcases eq_or_ne J 0 with hJ0 | hJ0
  · rw [hJ0, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]; exact zero_le
  have hsum : 1 / P + 1 / P.conjExponent = 1 := by
    rw [one_div, one_div]; exact hPP.symm.inv_add_inv_eq_one
  have hsplitJ : J = J ^ (1 / P) * J ^ (1 / P.conjExponent) := by
    rw [← ENNReal.rpow_add _ _ hJ0 hJt, hsum, ENNReal.rpow_one]
  have hc0 : J ^ (1 / P.conjExponent) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hJ0) hJt).ne'
  have hct : J ^ (1 / P.conjExponent) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hJt
  have key : ENNReal.ofReal lam * J ^ (1 / P) * J ^ (1 / P.conjExponent) ≤
      Gp ^ (1 / P) * J ^ (1 / P.conjExponent) := by
    calc ENNReal.ofReal lam * J ^ (1 / P) * J ^ (1 / P.conjExponent) = ENNReal.ofReal lam * J := by
          rw [mul_assoc, ← hsplitJ]
      _ ≤ J ^ (1 / P.conjExponent) * Gp ^ (1 / P) := hlin.trans hhol
      _ = _ := mul_comm _ _
  exact (ENNReal.mul_le_mul_iff_left hc0 hct).1 key

end C0

/-- **(9) on `W^{1,2}_p(ℝ^{d+1}_T)`** (Krylov, p. 110): for `p ∈ (1, ∞)`, `λ > 0` and
`u ∈ W^{1,2}_p(ℝ^{d+1}_T)`, `λ‖u‖_{L_p} ≤ ‖Lu + u_t − λu‖_{L_p}`. -/
theorem dissip_W12p {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx) :
    ENNReal.ofReal lam * eLpNorm u p (volume.restrict (halfSpace d T)) ≤
      eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
        (volume.restrict (halfSpace d T)) := by
  set μ := volume.restrict (halfSpace d T)
  obtain ⟨v, vt, vx, vxx, hv, hvR, hvL, hlim⟩ := hu.exists_C0_seq hp.le hpt
  set g := fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z
  set c := 1 + ENNReal.ofReal (κ⁻¹ * d ^ 2) + ‖(lam : ℂ)‖ₑ
  set e : ℕ → ℝ≥0∞ := fun n => w12pNorm p (halfSpace d T) (v n - u) (vt n - ut) (vx n - ux)
    (vxx n - uxx)
  have hb : ∀ n, ENNReal.ofReal lam * eLpNorm u p μ ≤
      eLpNorm g p μ + (c + ENNReal.ofReal lam) * e n := by
    intro n
    obtain ⟨R, hR⟩ := hvR n
    have h1 := dissip_C0 hκ ha (hv n) hR hlam hp hpt
    have hsub : eLpNorm (fun z => modelOp a (vxx n) z + vt n z - (lam : ℂ) * v n z) p μ ≤
        eLpNorm g p μ + c * e n := by
      have hd := eLpNorm_heatP_le ha hκ lam hp.le rfl (u := v n - u) (ut := vt n - ut)
        (ux := vx n - ux) (uxx := vxx n - uxx)
        fun i j => ((hvL n).2.2.2 i j).aestronglyMeasurable.sub
          (hu.2.2.2.1 i j).aestronglyMeasurable
      have he : (fun z => modelOp a (vxx n) z + vt n z - (lam : ℂ) * v n z) =
          g + fun z => modelOp a (vxx n - uxx) z + (vt n - ut) z - (lam : ℂ) * (v n - u) z := by
        funext z; simp only [g, Pi.add_apply, modelOp_sub, Pi.sub_apply]; ring
      rw [he]
      exact (eLpNorm_add_le hp.le).trans (add_le_add le_rfl hd)
    have hu' : eLpNorm u p μ ≤ eLpNorm (v n) p μ + e n := by
      have : u = v n - (v n - u) := by abel
      calc eLpNorm u p μ = eLpNorm (v n - (v n - u)) p μ := by rw [← this]
        _ ≤ eLpNorm (v n) p μ + eLpNorm (v n - u) p μ := eLpNorm_sub_le hp.le
        _ ≤ _ := add_le_add le_rfl (le_w12pNorm (p := p)).1
    calc ENNReal.ofReal lam * eLpNorm u p μ ≤ ENNReal.ofReal lam * (eLpNorm (v n) p μ + e n) := by
          gcongr
      _ = ENNReal.ofReal lam * eLpNorm (v n) p μ + ENNReal.ofReal lam * e n := mul_add _ _ _
      _ ≤ (eLpNorm g p μ + c * e n) + ENNReal.ofReal lam * e n :=
          add_le_add (h1.trans hsub) le_rfl
      _ = _ := by ring
  have hc : Tendsto (fun n => eLpNorm g p μ + (c + ENNReal.ofReal lam) * e n) atTop
      (𝓝 (eLpNorm g p μ)) := by
    have : Tendsto (fun n => (c + ENNReal.ofReal lam) * e n) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hlim (Or.inr (by finiteness))
    simpa using tendsto_const_nhds.add this
  exact ge_of_tendsto' hc hb

end ReactionDiffusionLib.Krylov.Ch04b

end
