/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.Density

/-!
# Localised `L_p` bounds and scaled cut-offs

Infrastructure for Krylov, GSM 96, Theorem 4.3.12 (p. 111). The proof multiplies a solution by
the cut-offs `ζ_n(t, x) = ζ(t/n, x/n)` and uses Hölder's inequality on the support of `ζ_n`:

* `eLpNorm_mul_le_ball`: if `|ψ| ≤ B` and `ψ = 0` outside the ball `B_R` of `ℝ^{d+1}`, then
  `‖gψ‖_{L_r} ≤ B ‖g‖_{L_p} |B_R|^{1/r − 1/p}` for `r ≤ p`;
* `support_cutoff_subset`, `support_dT_subset`, …: `ζ_c` and its derivatives vanish outside
  `B_{2/c}`;
* `tendsto_mul_decay`: if `|ψ_n| ≤ C/(n+1)` and `ψ_n = 0` outside `B_{2(n+1)}`, then
  `‖g ψ_n‖_{L_r} → 0` for `g ∈ L_p` provided `(d + 1)(1/r − 1/p) < 1`;
* `memLp_of_between`: `L_p ∩ L_q ⊂ L_s` for `s` between `p` and `q`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04d

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### Interpolation of `L_p` spaces -/

/-- `L_p ∩ L_q ⊂ L_s` for `p ≤ s ≤ q`. -/
theorem memLp_of_between {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    {p q s : ℝ≥0∞} (hp : MemLp f p μ) (hq : MemLp f q μ) (hp0 : p ≠ 0) (hqt : q ≠ ∞)
    (hps : p ≤ s) (hsq : s ≤ q) : MemLp f s μ := by
  have hpt : p ≠ ∞ := ne_top_of_le_ne_top hqt (hps.trans hsq)
  have hs0 : s ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hp0) hps).ne'
  have hst : s ≠ ∞ := ne_top_of_le_ne_top hqt hsq
  have hq0 : q ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hs0) hsq).ne'
  have hm := hp.aestronglyMeasurable
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hs0 hst hm).2 ?_
  have hP := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hpt hp
  have hQ := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hq0 hqt hq
  have h1 : p.toReal ≤ s.toReal := ENNReal.toReal_mono hst hps
  have h2 : s.toReal ≤ q.toReal := ENNReal.toReal_mono hqt hsq
  calc ∫⁻ x, ‖f x‖ₑ ^ s.toReal ∂μ
      ≤ ∫⁻ x, (‖f x‖ₑ ^ p.toReal + ‖f x‖ₑ ^ q.toReal) ∂μ := by
        refine lintegral_mono fun x => ?_
        rcases le_total ‖f x‖ₑ 1 with hx | hx
        · exact (ENNReal.rpow_le_rpow_of_exponent_ge hx h1).trans le_self_add
        · exact (ENNReal.rpow_le_rpow_of_exponent_le hx h2).trans le_add_self
    _ = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ + ∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂μ :=
        lintegral_add_left' (hm.eNorm.pow_const _) _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hP, hQ⟩

/-! ### Hölder's inequality on a ball -/

theorem one_div_sub_nonneg {p r : ℝ≥0∞} (hr0 : r ≠ 0) (hrp : r ≤ p) (hpt : p ≠ ∞) :
    0 ≤ 1 / r.toReal - 1 / p.toReal := by
  have hrt : r ≠ ∞ := ne_top_of_le_ne_top hpt hrp
  rw [sub_nonneg]
  exact one_div_le_one_div_of_le (ENNReal.toReal_pos hr0 hrt) (ENNReal.toReal_mono hpt hrp)

/-- **Hölder's inequality on a ball.** If `|ψ| ≤ B` and `ψ = 0` outside `B_R`, then
`‖gψ‖_{L_r(Ω)} ≤ B ‖g‖_{L_p(Ω)} |B_R|^{1/r − 1/p}` for `r ≤ p`. -/
theorem eLpNorm_mul_le_ball {Ω : Set (ℝ × (Fin d → ℝ))} {p r : ℝ≥0∞} (hr0 : r ≠ 0)
    (hrp : r ≤ p) (hpt : p ≠ ∞) {g ψ : ℝ × (Fin d → ℝ) → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hψ : AEStronglyMeasurable ψ (volume.restrict Ω)) {B R : ℝ} (hB : ∀ z, ‖ψ z‖ ≤ B)
    (hR : ∀ z, R < ‖z‖ → ψ z = 0) :
    eLpNorm (fun z => g z * ψ z) r (volume.restrict Ω) ≤
      ENNReal.ofReal B * eLpNorm g p (volume.restrict Ω) *
        volume (closedBall (0 : ℝ × (Fin d → ℝ)) R) ^ (1 / r.toReal - 1 / p.toReal) := by
  set μ := volume.restrict Ω
  set K := closedBall (0 : ℝ × (Fin d → ℝ)) R
  have hF : AEStronglyMeasurable (fun z => g z * ψ z) μ := hg.mul hψ
  have hsupp : support (fun z => g z * ψ z) ⊆ K := fun z hz => by
    by_contra h
    rw [mem_closedBall_zero_iff, not_le] at h
    exact hz (by simp [hR z h])
  rw [← eLpNorm_restrict_eq_of_support_subset hF hsupp]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrp hF.restrict).trans ?_
  gcongr ?_ * ?_
  · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hF (Eventually.of_forall fun z => ?_) p)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
  · rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_le_rpow (Measure.restrict_le_self K) (one_div_sub_nonneg hr0 hrp hpt)

theorem volume_closedBall_lt_top (R : ℝ) :
    volume (closedBall (0 : ℝ × (Fin d → ℝ)) R) < ∞ :=
  measure_closedBall_lt_top

/-- A real function on `ℝ^{d+1}`, continuous, bounded and vanishing outside `B_R`. -/
def IsLoc (R : ℝ) (ψ : ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  Continuous ψ ∧ (∃ B, ∀ z, |ψ z| ≤ B) ∧ ∀ z, R < ‖z‖ → ψ z = 0

theorem IsLoc.eLpNorm_mul_le {Ω : Set (ℝ × (Fin d → ℝ))} {p r : ℝ≥0∞} (hr0 : r ≠ 0)
    (hrp : r ≤ p) (hpt : p ≠ ∞) {R : ℝ} {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : IsLoc R ψ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ g : ℝ × (Fin d → ℝ) → ℂ,
      AEStronglyMeasurable g (volume.restrict Ω) →
        eLpNorm (fun z => g z * ψ z) r (volume.restrict Ω) ≤
          K * eLpNorm g p (volume.restrict Ω) := by
  obtain ⟨hc, ⟨B, hB⟩, hR⟩ := hψ
  set V := volume (closedBall (0 : ℝ × (Fin d → ℝ)) R) ^ (1 / r.toReal - 1 / p.toReal)
  refine ⟨ENNReal.ofReal B * V, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (one_div_sub_nonneg hr0 hrp hpt)
      (volume_closedBall_lt_top R).ne), fun g hg => ?_⟩
  have h := eLpNorm_mul_le_ball (Ω := Ω) hr0 hrp hpt hg
    (Complex.continuous_ofReal.comp hc).aestronglyMeasurable (ψ := fun z => (ψ z : ℂ))
    (B := B) (R := R) (fun z => by simpa using hB z) (fun z hz => by simp [hR z hz])
  calc _ ≤ _ := h
    _ = ENNReal.ofReal B * V * eLpNorm g p (volume.restrict Ω) := by ring

theorem IsLoc.memLp_mul {Ω : Set (ℝ × (Fin d → ℝ))} {p r : ℝ≥0∞} (hr0 : r ≠ 0)
    (hrp : r ≤ p) (hpt : p ≠ ∞) {R : ℝ} {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : IsLoc R ψ)
    {g : ℝ × (Fin d → ℝ) → ℂ} (hg : MemLp g p (volume.restrict Ω)) :
    MemLp (fun z => g z * ψ z) r (volume.restrict Ω) := by
  obtain ⟨K, hK, hle⟩ := hψ.eLpNorm_mul_le (Ω := Ω) hr0 hrp hpt
  exact (hle g hg.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top hK.lt_top hg)

theorem IsLoc.tendsto_mul {Ω : Set (ℝ × (Fin d → ℝ))} {p r : ℝ≥0∞} (hr0 : r ≠ 0)
    (hrp : r ≤ p) (hpt : p ≠ ∞) {R : ℝ} {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : IsLoc R ψ)
    {f : ℕ → ℝ × (Fin d → ℝ) → ℂ} {g : ℝ × (Fin d → ℝ) → ℂ}
    (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict Ω))
    (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (h : Tendsto (fun n => eLpNorm (f n - g) p (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun z => f n z * ψ z) - fun z => g z * ψ z) r
      (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hle⟩ := hψ.eLpNorm_mul_le (Ω := Ω) hr0 hrp hpt
  have e : ∀ n, ((fun z => f n z * ψ z) - fun z => g z * ψ z) =
      fun z => (f n - g) z * ψ z := fun n => by
    funext z
    simp [sub_mul]
  simp_rw [e]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul h (Or.inr hK)) (fun _ => zero_le)
    (fun n => hle _ ((hf n).sub hg))

/-! ### Supports of the scaled cut-offs -/

theorem fderiv_eq_zero_of_support {φ : ℝ × (Fin d → ℝ) → ℝ} {K : Set (ℝ × (Fin d → ℝ))}
    (hK : IsClosed K) (hs : support φ ⊆ K) {z : ℝ × (Fin d → ℝ)} (hz : z ∉ K) :
    fderiv ℝ φ z = 0 := by
  by_contra h
  exact hz (closure_minimal hs hK (support_fderiv_subset ℝ h))

theorem support_dT_subset {φ : ℝ × (Fin d → ℝ) → ℝ} {K : Set (ℝ × (Fin d → ℝ))}
    (hK : IsClosed K) (hs : support φ ⊆ K) : support (dT φ) ⊆ K := fun z hz => by
  by_contra h
  exact hz (by simp [dT, fderiv_eq_zero_of_support hK hs h])

theorem support_dX_subset {φ : ℝ × (Fin d → ℝ) → ℝ} {K : Set (ℝ × (Fin d → ℝ))}
    (hK : IsClosed K) (hs : support φ ⊆ K) (i : Fin d) : support (dX φ i) ⊆ K := fun z hz => by
  by_contra h
  exact hz (by simp [dX, fderiv_eq_zero_of_support hK hs h])

theorem support_dXX_subset {φ : ℝ × (Fin d → ℝ) → ℝ} {K : Set (ℝ × (Fin d → ℝ))}
    (hK : IsClosed K) (hs : support φ ⊆ K) (i j : Fin d) : support (dXX φ i j) ⊆ K :=
  support_dX_subset hK (support_dX_subset hK hs i) j

theorem support_cutoff_subset {c : ℝ} (hc : 0 < c) :
    support (cutoff (d := d) c) ⊆ closedBall 0 (2 / c) := fun z hz => by
  obtain ⟨C, -, hC⟩ := cutoff_props (d := d)
  rw [mem_closedBall_zero_iff, le_div_iff₀ hc]
  by_contra h
  refine hz ((hC c hc.le).2.2.2.1 z ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  linarith

theorem eq_zero_of_support {φ : ℝ × (Fin d → ℝ) → ℝ} {R : ℝ}
    (hs : support φ ⊆ closedBall 0 R) {z : ℝ × (Fin d → ℝ)} (hz : R < ‖z‖) : φ z = 0 := by
  by_contra h
  have := hs h
  rw [mem_closedBall_zero_iff] at this
  linarith

/-- The cut-off `ζ_c` and its derivatives `∂_t ζ_c`, `D_i ζ_c`, `D_j D_i ζ_c` vanish outside
`B_{2/c}`, are continuous and bounded. -/
theorem isLoc_cutoff {c : ℝ} (hc : 0 < c) :
    IsLoc (2 / c) (cutoff (d := d) c) ∧ IsLoc (2 / c) (dT (cutoff (d := d) c)) ∧
      (∀ i, IsLoc (2 / c) (dX (cutoff (d := d) c) i)) ∧
      ∀ i j, IsLoc (2 / c) (dXX (cutoff (d := d) c) i j) := by
  obtain ⟨C, -, hC⟩ := cutoff_props (d := d)
  have hφ := (hC c hc.le).1
  have hs := support_cutoff_subset (d := d) hc
  have hK : IsClosed (closedBall (0 : ℝ × (Fin d → ℝ)) (2 / c)) := isClosed_closedBall
  obtain ⟨h1, h2, h3, h4, h5⟩ := hφ
  refine ⟨⟨h1.continuous, h2, fun z hz => eq_zero_of_support hs hz⟩,
    ⟨IsC2Bdd.continuous_dT ⟨h1, h2, h3, h4, h5⟩, h3,
      fun z hz => eq_zero_of_support (support_dT_subset hK hs) hz⟩,
    fun i => ⟨(IsC2Bdd.differentiable_dX ⟨h1, h2, h3, h4, h5⟩ i).continuous, h4 i,
      fun z hz => eq_zero_of_support (support_dX_subset hK hs i) hz⟩,
    fun i j => ⟨IsC2Bdd.continuous_dXX ⟨h1, h2, h3, h4, h5⟩ i j, h5 i j,
      fun z hz => eq_zero_of_support (support_dXX_subset hK hs i j) hz⟩⟩

/-! ### Decay of the localised terms -/

theorem volume_closedBall_eq {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall (0 : ℝ × (Fin d → ℝ)) R) = ENNReal.ofReal (2 * R) ^ (d + 1) := by
  have h : closedBall (0 : ℝ × (Fin d → ℝ)) R =
      closedBall (0 : ℝ) R ×ˢ closedBall (0 : Fin d → ℝ) R := by
    rw [closedBall_prod_same]
    rfl
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall,
    Real.volume_pi_closedBall _ hR, Fintype.card_fin, pow_succ', ENNReal.ofReal_pow (by positivity)]

theorem decay_aux {c C θ : ℝ} (hc : 0 < c) (d : ℕ) :
    c * C * ((2 * (2 / c)) ^ (d + 1)) ^ θ =
      C * 4 ^ (((d : ℝ) + 1) * θ) * c ^ (1 - ((d : ℝ) + 1) * θ) := by
  have h4 : 2 * (2 / c) = 4 / c := by ring
  rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.div_rpow (by norm_num) hc.le,
    Real.rpow_sub hc, Real.rpow_one]
  push_cast
  have : 0 < c ^ (((d : ℝ) + 1) * θ) := Real.rpow_pos_of_pos hc _
  field_simp

/-- **Decay of the cut-off terms.** If `|ψ_n| ≤ C/(n+1)` and `ψ_n = 0` outside `B_{2(n+1)}`, then
`‖g ψ_n‖_{L_r} → 0` for `g ∈ L_p`, `r ≤ p`, provided `(d + 1)(1/r − 1/p) < 1`. -/
theorem tendsto_mul_decay {Ω : Set (ℝ × (Fin d → ℝ))} {p r : ℝ≥0∞} (hr0 : r ≠ 0)
    (hrp : r ≤ p) (hpt : p ≠ ∞) {g : ℝ × (Fin d → ℝ) → ℂ} (hg : MemLp g p (volume.restrict Ω))
    {ψ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hψm : ∀ n, AEStronglyMeasurable (ψ n) (volume.restrict Ω))
    {C : ℝ} (hC : 0 ≤ C) (hψB : ∀ n z, ‖ψ n z‖ ≤ scale n * C)
    (hψR : ∀ n z, 2 / scale n < ‖z‖ → ψ n z = 0)
    (hθ : ((d : ℝ) + 1) * (1 / r.toReal - 1 / p.toReal) < 1) :
    Tendsto (fun n => eLpNorm (fun z => g z * ψ n z) r (volume.restrict Ω)) atTop (𝓝 0) := by
  set θ := 1 / r.toReal - 1 / p.toReal
  have hθ0 : 0 ≤ θ := one_div_sub_nonneg hr0 hrp hpt
  set s := ((d : ℝ) + 1) * θ
  have key : ∀ n, eLpNorm (fun z => g z * ψ n z) r (volume.restrict Ω) ≤
      eLpNorm g p (volume.restrict Ω) * ENNReal.ofReal (C * 4 ^ s * scale n ^ (1 - s)) := by
    intro n
    have hc := scale_pos n
    refine (eLpNorm_mul_le_ball hr0 hrp hpt hg.aestronglyMeasurable (hψm n) (hψB n)
      (hψR n)).trans (le_of_eq ?_)
    change _ * _ * _ ^ θ = _
    rw [volume_closedBall_eq (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0,
      mul_comm (ENNReal.ofReal _) (eLpNorm g p _), mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg hc.le hC), decay_aux hc d]
  have h1 : Tendsto (fun n => scale n ^ (1 - s)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 - s) (Or.inr (by linarith))).tendsto.comp
      tendsto_scale
    rwa [Real.zero_rpow (by linarith)] at h
  have h2 : Tendsto (fun n => ENNReal.ofReal (C * 4 ^ s * scale n ^ (1 - s))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (h1.const_mul (C * 4 ^ s))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul h2 (Or.inr hg.ne)) (fun _ => zero_le) key

end ReactionDiffusionLib.Krylov.Ch04d

end
