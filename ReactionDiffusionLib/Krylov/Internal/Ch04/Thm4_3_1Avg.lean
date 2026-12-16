/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Theorem4_2_6

/-!
# Averages and mean oscillations over cylinders

Infrastructure for Krylov, GSM 96, proof of Theorem 4.3.1 (pp. 105–106).

* `oscQ r F = ⨍_{Q_r} |F − F_{Q_r}|²`, `avgH ρ F = ⨍_{Q_ρ} |F|²`, `avgN ρ f = ⨍_{Q_ρ} |f|²`.
* `oscQ_le_avgH`: `⨍_{Q_r} |F − F_{Q_r}|² ≤ ⨍_{Q_r} |F|²` (used on p. 106,
  "`≤ 2 ⨍ |w_xx|² + 2 ⨍ |v_xx − (v_xx)_{Q_r}|²`");
* `oscQ_le_two_mul`: `oscQ r F ≤ 2 oscQ r G + 2 avgH r (F − G)`;
* `volume_cylQ_mul`: `|Q_{νr}| = ν^{d+2} |Q_r|`, and `avgH_le_of_subset`;
* `oscQ_le_of_approx`: an estimate of the form of Theorem 4.3.1 passes to `L_2` limits.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Pointwise

variable {d : ℕ}

/-- `⨍_{Q_r} |F − F_{Q_r}|²` for a matrix of functions. -/
noncomputable def oscQ (r : ℝ) (F : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : ℝ :=
  ⨍ z in cylQ d r, hessNorm (fun i j z => F i j z - ⨍ w in cylQ d r, F i j w) z ^ 2

/-- `⨍_{Q_ρ} |F|²` for a matrix of functions. -/
noncomputable def avgH (ρ : ℝ) (F : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : ℝ :=
  ⨍ z in cylQ d ρ, hessNorm F z ^ 2

/-- `⨍_{Q_ρ} |f|²`. -/
noncomputable def avgN (ρ : ℝ) (f : ℝ × (Fin d → ℝ) → ℂ) : ℝ :=
  ⨍ z in cylQ d ρ, ‖f z‖ ^ 2

/-- Entries in `L_2(Q_ρ)`. -/
def HessL2 (ρ : ℝ) (F : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  ∀ i j, MemLp (F i j) 2 (volume.restrict (cylQ d ρ))

theorem integrable_norm_sq {X : Type*} [MeasurableSpace X] {ν : Measure X} {e : X → ℂ}
    (he : MemLp e 2 ν) : Integrable (fun x => ‖e x‖ ^ 2) ν :=
  he.norm.integrable_sq

theorem integrable_hessNorm_sq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {F : Fin d → Fin d → X → ℂ} (hF : ∀ i j, MemLp (F i j) 2 ν) :
    Integrable (fun x => hessNorm F x ^ 2) ν := by
  simp_rw [hessNorm_sq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_norm_sq (hF i j)

/-- **Variance bound.** -/
theorem integral_norm_sub_average_sq_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {e : X → ℂ} (he : MemLp e 2 ν) :
    ∫ x, ‖e x - ⨍ y, e y ∂ν‖ ^ 2 ∂ν ≤ ∫ x, ‖e x‖ ^ 2 ∂ν := by
  set c := ⨍ y, e y ∂ν
  set m := ν.real univ
  have hei : Integrable e ν := he.integrable one_le_two
  have hc : ∫ x, e x ∂ν = m • c := by
    rcases eq_or_ne (ν univ) 0 with h0 | h0
    · have : ν = 0 := Measure.measure_univ_eq_zero.1 h0
      subst this; simp [m]
    · have hm : m ≠ 0 := by
        simp only [m, measureReal_def, ne_eq, ENNReal.toReal_eq_zero_iff, h0,
          measure_ne_top, or_self, not_false_eq_true]
      simp only [c, average_eq, smul_smul]
      rw [show m * (ν.real univ)⁻¹ = 1 from mul_inv_cancel₀ hm, one_smul]
  have h1 : ∀ x, ‖e x - c‖ ^ 2 = ‖e x‖ ^ 2 - 2 * inner ℝ c (e x) + ‖c‖ ^ 2 :=
    fun x => by rw [norm_sub_sq_real, real_inner_comm]
  have hint : ∫ x, ‖e x - c‖ ^ 2 ∂ν ≤ ∫ x, ‖e x‖ ^ 2 ∂ν := by
    simp_rw [h1]
    have i1 := integrable_norm_sq he
    have i2 : Integrable (fun x => 2 * inner ℝ c (e x)) ν := (hei.const_inner c).const_mul 2
    rw [integral_add (f := fun x => ‖e x‖ ^ 2 - 2 * inner ℝ c (e x)) (g := fun _ => ‖c‖ ^ 2)
        (i1.sub i2) (integrable_const _),
      integral_sub (f := fun x => ‖e x‖ ^ 2) (g := fun x => 2 * inner ℝ c (e x)) i1 i2,
      integral_const_mul,
      integral_inner hei, hc, integral_const, real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [smul_eq_mul]
    have : 0 ≤ m * ‖c‖ ^ 2 := mul_nonneg measureReal_nonneg (sq_nonneg _)
    change ∫ x, ‖e x‖ ^ 2 ∂ν - 2 * (m * ‖c‖ ^ 2) + m * ‖c‖ ^ 2 ≤ _
    linarith
  exact hint

theorem volume_cylQ_ne_top (r : ℝ) : volume (cylQ d r) ≠ ⊤ := (volume_cyl_lt_top _ _).ne

instance (r : ℝ) : IsFiniteMeasure (volume.restrict (cylQ d r)) :=
  isFiniteMeasure_restrict.2 (volume_cylQ_ne_top r)

/-- `⨍_{Q_r} |F − F_{Q_r}|² ≤ ⨍_{Q_r} |F|²`. -/
theorem oscQ_le_avgH {r : ℝ} {F : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hF : HessL2 r F) :
    oscQ r F ≤ avgH r F := by
  have hsub : ∀ i j, MemLp (fun z => F i j z - ⨍ w in cylQ d r, F i j w) 2
      (volume.restrict (cylQ d r)) := fun i j => (hF i j).sub (memLp_const _)
  unfold oscQ avgH
  set c : Fin d → Fin d → ℂ := fun i j => ⨍ w in cylQ d r, F i j w with hc
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 measureReal_nonneg)
  simp_rw [hessNorm_sq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_norm_sq (hsub i j),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_norm_sq (hF i j)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_norm_sq (hsub i j),
    integral_finsetSum _ fun j _ => integrable_norm_sq (hF i j)]
  exact Finset.sum_le_sum fun j _ => integral_norm_sub_average_sq_le (hF i j)

theorem sq_norm_add_le (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  nlinarith [norm_add_le x y, norm_nonneg (x + y), norm_nonneg x, norm_nonneg y,
    sq_nonneg (‖x‖ - ‖y‖)]

theorem hessNorm_add_sq_le {X : Type*} (F G : Fin d → Fin d → X → ℂ) (z : X) :
    hessNorm (fun i j z => F i j z + G i j z) z ^ 2 ≤
      2 * hessNorm F z ^ 2 + 2 * hessNorm G z ^ 2 := by
  simp only [hessNorm_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sq_norm_add_le _ _

theorem integral_cylQ_le_avg {ρ : ℝ} {g : ℝ × (Fin d → ℝ) → ℝ} {C : ℝ}
    (h : ∫ z in cylQ d ρ, g z ≤ C) : ⨍ z in cylQ d ρ, g z ≤ (volume.real (cylQ d ρ))⁻¹ * C := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.2 measureReal_nonneg)

/-- `⨍ (f + g) ≤ 2 ⨍ |f|² + 2 ⨍ |g|²`, abstractly. -/
theorem setAverage_le_two_add {ρ : ℝ} {g g1 g2 : ℝ × (Fin d → ℝ) → ℝ}
    (hg1 : IntegrableOn g1 (cylQ d ρ)) (hg2 : IntegrableOn g2 (cylQ d ρ))
    (hg : IntegrableOn g (cylQ d ρ)) (h : ∀ z, g z ≤ 2 * g1 z + 2 * g2 z) :
    ⨍ z in cylQ d ρ, g z ≤ 2 * (⨍ z in cylQ d ρ, g1 z) + 2 * ⨍ z in cylQ d ρ, g2 z := by
  simp only [setAverage_eq, smul_eq_mul]
  have := setIntegral_mono hg ((hg1.const_mul 2).add (hg2.const_mul 2))
    (g := fun z => 2 * g1 z + 2 * g2 z) h
  rw [integral_add (hg1.const_mul 2) (hg2.const_mul 2), integral_const_mul,
    integral_const_mul] at this
  have hc := inv_nonneg.2 (measureReal_nonneg (μ := volume) (s := cylQ d ρ))
  nlinarith [mul_le_mul_of_nonneg_left this hc]

theorem HessL2.sub {ρ : ℝ} {F G : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hF : HessL2 ρ F)
    (hG : HessL2 ρ G) : HessL2 ρ fun i j z => F i j z - G i j z :=
  fun i j => (hF i j).sub (hG i j)

theorem HessL2.mono {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') {F : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hF : HessL2 ρ' F) : HessL2 ρ F :=
  fun i j => (hF i j).mono_measure (Measure.restrict_mono (cylQ_mono hρ h) le_rfl)

/-- `avgH ρ F ≤ 2 avgH ρ G + 2 avgH ρ (F − G)`. -/
theorem avgH_le_two {ρ : ℝ} {F G : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hF : HessL2 ρ F)
    (hG : HessL2 ρ G) : avgH ρ F ≤ 2 * avgH ρ G + 2 * avgH ρ (fun i j z => F i j z - G i j z) := by
  refine setAverage_le_two_add (integrable_hessNorm_sq hG) (integrable_hessNorm_sq (hF.sub hG))
    (integrable_hessNorm_sq hF) fun z => ?_
  have := hessNorm_add_sq_le G (fun i j z => F i j z - G i j z) z
  simpa using this

theorem avgN_le_two {ρ : ℝ} {f g : ℝ × (Fin d → ℝ) → ℂ}
    (hf : MemLp f 2 (volume.restrict (cylQ d ρ))) (hg : MemLp g 2 (volume.restrict (cylQ d ρ))) :
    avgN ρ f ≤ 2 * avgN ρ g + 2 * avgN ρ (fun z => f z - g z) := by
  refine setAverage_le_two_add (integrable_norm_sq hg) (integrable_norm_sq (hf.sub hg))
    (integrable_norm_sq hf) fun z => ?_
  have := sq_norm_add_le (g z) (f z - g z)
  simpa using this

/-- `oscQ r F ≤ 2 oscQ r G + 2 avgH r (F − G)`. -/
theorem oscQ_le_two_mul {r : ℝ} {F G : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hF : HessL2 r F) (hG : HessL2 r G) :
    oscQ r F ≤ 2 * oscQ r G + 2 * avgH r (fun i j z => F i j z - G i j z) := by
  set E : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i j z => F i j z - G i j z
  have hE : HessL2 r E := hF.sub hG
  have havg : ∀ i j, ⨍ w in cylQ d r, F i j w =
      (⨍ w in cylQ d r, G i j w) + ⨍ w in cylQ d r, E i j w := by
    intro i j
    simp only [E, setAverage_eq, ← smul_add]
    rw [← integral_add ((hG i j).integrable one_le_two) ((hE i j).integrable one_le_two)]
    congr 1; congr 1; funext w; ring
  have hc : ∀ (H : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ), HessL2 r H → HessL2 r
      (fun i j z => H i j z - ⨍ w in cylQ d r, H i j w) := fun H hH i j =>
    (hH i j).sub (memLp_const _)
  have h1 : oscQ r F ≤ 2 * oscQ r G + 2 * oscQ r E := setAverage_le_two_add
    (integrable_hessNorm_sq (hc G hG))
    (integrable_hessNorm_sq (hc E hE)) (integrable_hessNorm_sq (hc F hF)) fun z => by
      have := hessNorm_add_sq_le (fun i j z => G i j z - ⨍ w in cylQ d r, G i j w)
        (fun i j z => E i j z - ⨍ w in cylQ d r, E i j w) z
      convert this using 3
      funext i j z
      rw [havg]; simp only [E]; ring
  refine h1.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (oscQ_le_avgH hE) zero_le_two

/-! ### Volumes of cylinders -/

theorem eBall_smul {c r : ℝ} (hc : 0 < c) : eBall d (c * r) = c • eBall d r := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp only [eBall, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.2 hc.le), inv_mul_lt_iff₀ hc]

theorem volume_cylQ_mul {c r : ℝ} (hc : 0 < c) :
    volume.real (cylQ d (c * r)) = c ^ (d + 2) * volume.real (cylQ d r) := by
  simp only [cylQ, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    eBall_smul hc, Measure.addHaar_smul, Module.finrank_fin_fun, ENNReal.toReal_mul, sub_zero]
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (pow_nonneg hc.le d)]
  ring

theorem volume_cylQ_pos {r : ℝ} (hr : 0 < r) : 0 < volume.real (cylQ d r) := by
  rw [cylQ_eq_cyl]; exact volume_cyl_pos (by positivity) hr

/-- `⨍_{Q_r} g ≤ ν^{d+2} ⨍_{Q_{νr}} g` for `g ≥ 0`, `ν ≥ 1`. -/
theorem setAverage_le_mul_of_subset {r ν : ℝ} (hr : 0 < r) (hν : 1 ≤ ν)
    {g : ℝ × (Fin d → ℝ) → ℝ} (hg0 : ∀ z, 0 ≤ g z) (hg : IntegrableOn g (cylQ d (ν * r))) :
    ⨍ z in cylQ d r, g z ≤ ν ^ (d + 2) * ⨍ z in cylQ d (ν * r), g z := by
  have hsub : cylQ d r ⊆ cylQ d (ν * r) := cylQ_mono hr.le (by nlinarith)
  have hI : ∫ z in cylQ d r, g z ≤ ∫ z in cylQ d (ν * r), g z :=
    setIntegral_mono_set hg (Eventually.of_forall hg0) (Eventually.of_forall hsub)
  have hv := volume_cylQ_mul (d := d) (r := r) (by linarith : 0 < ν)
  have hp := volume_cylQ_pos (d := d) hr
  simp only [setAverage_eq, smul_eq_mul]
  have hν0 : ν ^ (d + 2) ≠ 0 := by positivity
  calc (volume.real (cylQ d r))⁻¹ * ∫ z in cylQ d r, g z
      ≤ (volume.real (cylQ d r))⁻¹ * ∫ z in cylQ d (ν * r), g z :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hp.le)
    _ = _ := by rw [hv]; field_simp

theorem avgH_le_mul {r ν : ℝ} (hr : 0 < r) (hν : 1 ≤ ν) {F : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hF : HessL2 (ν * r) F) : avgH r F ≤ ν ^ (d + 2) * avgH (ν * r) F :=
  setAverage_le_mul_of_subset hr hν (fun _ => sq_nonneg _) (integrable_hessNorm_sq hF)

theorem avgH_nonneg (ρ : ℝ) (F : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : 0 ≤ avgH ρ F := by
  simp only [avgH, setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ => sq_nonneg _)

theorem avgN_nonneg (ρ : ℝ) (f : ℝ × (Fin d → ℝ) → ℂ) : 0 ≤ avgN ρ f := by
  simp only [avgN, setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ => sq_nonneg _)

/-- **Passage to the limit** in an estimate of the form of Theorem 4.3.1. -/
theorem oscQ_le_of_approx {r ν A B : ℝ} (hr : 0 < r) (hν : 1 ≤ ν) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {F : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} {f : ℝ × (Fin d → ℝ) → ℂ}
    (hF : HessL2 (ν * r) F) (hf : MemLp f 2 (volume.restrict (cylQ d (ν * r))))
    (h : ∀ ε > 0, ∃ (F' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (f' : ℝ × (Fin d → ℝ) → ℂ),
      HessL2 (ν * r) F' ∧ MemLp f' 2 (volume.restrict (cylQ d (ν * r))) ∧
      oscQ r F' ≤ A * avgN (ν * r) f' + B * avgH (ν * r) F' ∧
      avgH (ν * r) (fun i j z => F i j z - F' i j z) ≤ ε ∧
      avgN (ν * r) (fun z => f z - f' z) ≤ ε) :
    oscQ r F ≤ 4 * A * avgN (ν * r) f + 4 * B * avgH (ν * r) F := by
  have hνr : r ≤ ν * r := by nlinarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  set K : ℝ := 2 * ν ^ (d + 2) + 4 * A + 4 * B + 1
  have hK : 0 < K := by positivity
  obtain ⟨F', f', hF', hf', hest, hεF, hεf⟩ := h (η / K) (by positivity)
  have h1 := oscQ_le_two_mul (hF.mono hr.le hνr) (hF'.mono hr.le hνr)
  have h2 := avgH_le_mul hr hν (hF.sub hF')
  have h3 := avgH_le_two hF' hF
  have h4 := avgN_le_two hf' hf
  have e3 : avgH (ν * r) (fun i j z => F' i j z - F i j z) =
      avgH (ν * r) (fun i j z => F i j z - F' i j z) := by
    simp only [avgH, hessNorm_sq]
    congr 1; funext z
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← norm_neg]; ring_nf
  have e4 : avgN (ν * r) (fun z => f' z - f z) = avgN (ν * r) (fun z => f z - f' z) := by
    simp only [avgN]
    congr 1; funext z
    rw [← norm_neg]; ring_nf
  rw [e3] at h3
  rw [e4] at h4
  have hpow : 0 ≤ ν ^ (d + 2) := by positivity
  have hb0 := avgH_nonneg (ν * r) (fun i j z => F i j z - F' i j z)
  have hb1 := avgN_nonneg (ν * r) (fun z => f z - f' z)
  calc oscQ r F ≤ 2 * (A * avgN (ν * r) f' + B * avgH (ν * r) F') +
        2 * (ν ^ (d + 2) * (η / K)) := by
        refine h1.trans (add_le_add (by linarith) ?_)
        exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hεF hpow))
          zero_le_two
    _ ≤ 4 * A * avgN (ν * r) f + 4 * B * avgH (ν * r) F + K * (η / K) := by
        have := mul_le_mul_of_nonneg_left h4 hA
        have := mul_le_mul_of_nonneg_left h3 hB
        have := mul_le_mul_of_nonneg_left hεf hA
        have := mul_le_mul_of_nonneg_left hεF hB
        have hη' : 0 ≤ η / K := by positivity
        simp only [K]
        nlinarith
    _ = _ := by rw [mul_div_cancel₀ _ hK.ne']

end ReactionDiffusionLib.Krylov

end
