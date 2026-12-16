/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Energy

/-!
# The interior energy (Caccioppoli) estimate for `L`-caloric functions

Infrastructure for Krylov, GSM 96, Lemma 4.2.5 (p. 102), proved directly for `a = a(t)` (instead
of through Theorem 2.4.9). For a smooth real `w` with `w_t + a^{ij}(t) w_{x^i x^j} = 0` in
`(0, S) × B_R` and a cut-off `φ` (`IsCylCutoff`):

`κ ∫_{(0,S) × ℝ^d} φ² |w_x|² ≤ N ∫_{(0,S) × B_R} w²`  (`energy_estimate`).

Proof: `∫ ∂_t(φ² w²) ≤ 0` over `(0, S) × ℝ^d` (the equation is backward in time and `φ = 0` for
`t ≥ S`); `2 φ² w w_t = -2 a^{ij} φ² w w_{x^i x^j}`; integration by parts in `x^j`; ellipticity and
Young's inequality. Consequently (`caccioppoli`), for `T < S`, `r < R` there is
`N = N(d, κ, T, S, r, R)` with `∫_{(0,T) × B_r} |w_x|² ≤ N ∫_{(0,S) × B_R} w²`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ}

theorem dd_sq_mul {φ w : ℝ × (Fin d → ℝ) → ℝ} (hφ : Differentiable ℝ φ) (hw : Differentiable ℝ w)
    (v z : ℝ × (Fin d → ℝ)) :
    dd v (fun z => φ z ^ 2 * w z) z = 2 * φ z * dd v φ z * w z + φ z ^ 2 * dd v w z := by
  have h1 := hasDerivAt_dd (hφ.pow 2 |>.mul hw) z v 0
  have h2 := ((hasDerivAt_dd hφ z v 0).pow 2).mul (hasDerivAt_dd hw z v 0)
  simp only [zero_smul, add_zero] at h1 h2
  change dd v (φ ^ 2 * w) z = _
  rw [h1.unique h2]
  simp

/-- Ellipticity and Young's inequality at one point. -/
theorem young_term {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ ξ : Fin d → ℝ, κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j)
    (hAb : ∀ i j, |A i j| ≤ κ⁻¹) (φv wv : ℝ) (φj wi : Fin d → ℝ) (hφj : ∀ j, |φj j| ≤ C) :
    κ * φv ^ 2 * ∑ i, wi i ^ 2 - d * (4 / κ) * (κ⁻¹ * C * d) ^ 2 * wv ^ 2 ≤
      2 * ∑ i, ∑ j, A i j * ((2 * φv * φj j * wv + φv ^ 2 * wi j) * wi i) := by
  have hsplit : ∀ i j, A i j * ((2 * φv * φj j * wv + φv ^ 2 * wi j) * wi i) =
      φv ^ 2 * (A i j * wi i * wi j) + (2 * φv * wv) * (A i j * φj j * wi i) := by
    intro i j; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  set X := ∑ i, ∑ j, A i j * φj j * wi i
  set q := κ⁻¹ * C * d
  have hq : 0 ≤ q := by positivity
  have hX : |X| ≤ ∑ i, q * |wi i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j, |A i j * φj j * wi i| ≤ κ⁻¹ * C * |wi i| := by
      intro j
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hAb i j) (hφj j) (abs_nonneg _) (by positivity)) le_rfl
        (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum fun j _ => this j).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, q]
    ring_nf; rfl
  have hyoung : ∀ i, 4 * (|φv| * |wi i|) * (q * |wv|) ≤
      κ * φv ^ 2 * wi i ^ 2 + 4 / κ * q ^ 2 * wv ^ 2 := by
    intro i
    have h0 : 0 ≤ (κ * (|φv| * |wi i|) - 2 * (q * |wv|)) ^ 2 := sq_nonneg _
    have e1 : (|φv| * |wi i|) ^ 2 = φv ^ 2 * wi i ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
    have e2 : (q * |wv|) ^ 2 = q ^ 2 * wv ^ 2 := by rw [mul_pow, sq_abs]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_nonneg]
    have : κ * φv ^ 2 * wi i ^ 2 + 4 * q ^ 2 * wv ^ 2 / κ - 4 * (|φv| * |wi i|) * (q * |wv|) =
        (κ * (|φv| * |wi i|) - 2 * (q * |wv|)) ^ 2 / κ := by
      field_simp
      linear_combination (-κ ^ 2 * |wi i| ^ 2) * (sq_abs φv) + (-κ ^ 2 * φv ^ 2) * (sq_abs (wi i))
        + (-4 * q ^ 2) * (sq_abs wv)
    rw [this]; positivity
  have hcross : |2 * (2 * φv * wv * X)| ≤
      κ * φv ^ 2 * ∑ i, wi i ^ 2 + d * (4 / κ) * q ^ 2 * wv ^ 2 := by
    calc |2 * (2 * φv * wv * X)| = 4 * |φv| * |wv| * |X| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]; ring
      _ ≤ 4 * |φv| * |wv| * ∑ i, q * |wi i| := by gcongr
      _ = ∑ i, 4 * (|φv| * |wi i|) * (q * |wv|) := by rw [Finset.mul_sum]; congr 1; ext i; ring
      _ ≤ ∑ i, (κ * φv ^ 2 * wi i ^ 2 + 4 / κ * q ^ 2 * wv ^ 2) :=
          Finset.sum_le_sum fun i _ => hyoung i
      _ = κ * φv ^ 2 * ∑ i, wi i ^ 2 + d * (4 / κ) * q ^ 2 * wv ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hell : κ * ∑ i, wi i ^ 2 ≤ ∑ i, ∑ j, A i j * wi i * wi j := hA wi
  have hφ2 : 0 ≤ φv ^ 2 := sq_nonneg _
  have := neg_abs_le (2 * (2 * φv * wv * X))
  nlinarith [mul_le_mul_of_nonneg_left hell hφ2]


theorem ae_slab_of_isCal {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {S R : ℝ} {w : ℝ × (Fin d → ℝ) → ℝ}
    (hw : IsCal a S R w) :
    ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))), z ∈ slab d S → z.2 ∈ eBall d R →
      dd dirT w z + ∑ i, ∑ j, a z.1 i j * dd (dirX j) (dd (dirX i) w) z = 0 := by
  have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Fin d → ℝ)))).ae hw.2
  filter_upwards [h] with z hz hzs hzx
  exact hz hzs.1 z.2 hzx

/-- **The energy estimate.** For `w` `L`-caloric in `(0, S) × B_R` and a cut-off `φ` for this
cylinder, `κ ∫_{(0,S) × ℝ^d} φ² |w_x|² ≤ (2C + K) ∫_{(0,S) × B_R} w²`. -/
theorem cal_energy_estimate {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {S R C : ℝ} (hS : 0 < S) (hC : 0 ≤ C) {w φ : ℝ × (Fin d → ℝ) → ℝ}
    (hw : IsCal a S R w) (hφ : IsCylCutoff S R C φ) :
    κ * ∫ z in slab d S, φ z ^ 2 * ∑ i, dd (dirX i) w z ^ 2 ≤
      (2 * C + d * (4 / κ) * (κ⁻¹ * C * d) ^ 2) * ∫ z in cyl d S R, w z ^ 2 := by
  set K := d * (4 / κ) * (κ⁻¹ * C * d) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hws := hw.1
  have hφs := hφ.smooth
  have hwd := differentiable_of_smooth hws
  have hφd := differentiable_of_smooth hφs
  have hwc : Continuous w := hws.continuous
  have hφc : Continuous φ := hφs.continuous
  have hwtc : Continuous (dd dirT w) := (contDiff_dd hws _).continuous
  have hφtc : Continuous (dd dirT φ) := (contDiff_dd hφs _).continuous
  have hwic : ∀ i, Continuous (dd (dirX i) w) := fun i => (contDiff_dd hws _).continuous
  have hφjc : ∀ j, Continuous (dd (dirX j) φ) := fun j => (contDiff_dd hφs _).continuous
  have hwijc : ∀ i j, Continuous (dd (dirX j) (dd (dirX i) w)) :=
    fun i j => (contDiff_dd (contDiff_dd hws _) _).continuous
  have hφ0 : ∀ z : ℝ × (Fin d → ℝ), z.2 ∉ eBall d R → φ z = 0 := fun z hz => by
    by_contra h; exact hz (hφ.mem_of_ne_zero z h)
  have hsl := measurableSet_slab (d := d) S
  have hcoef := aestronglyMeasurable_coef ha.1
  have hab := ha.abs_entry_le hκ
  -- the terms
  set T1 : ℝ × (Fin d → ℝ) → ℝ := fun z => 2 * φ z * dd dirT φ z * w z ^ 2 with hT1
  set T2 : ℝ × (Fin d → ℝ) → ℝ := fun z => 2 * φ z ^ 2 * w z * dd dirT w z with hT2
  set M : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ := fun i j z => a z.1 i j *
    ((2 * φ z * dd (dirX j) φ z * w z + φ z ^ 2 * dd (dirX j) w z) * dd (dirX i) w z) with hM
  set E : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ := fun i j z =>
    a z.1 i j * (φ z ^ 2 * w z) * dd (dirX j) (dd (dirX i) w) z with hE
  have iT1 : IntegrableOn T1 (slab d S) :=
    integrableOn_slab_cont (R := R) (by fun_prop) fun z hz => by simp [hT1, hφ0 z hz]
  have iT2 : IntegrableOn T2 (slab d S) :=
    integrableOn_slab_cont (R := R) (by fun_prop) fun z hz => by simp [hT2, hφ0 z hz]
  have iM : ∀ i j, IntegrableOn (M i j) (slab d S) := by
    intro i j
    have := hwic i; have := hwic j; have := hφjc j
    exact integrableOn_slab_coef (R := R) (hcoef i j) (fun z => hab z.1 i j) (by fun_prop)
      fun z hz => by simp [hφ0 z hz]
  have iE : ∀ i j, IntegrableOn (E i j) (slab d S) := by
    intro i j
    have := hwijc i j
    refine (integrableOn_slab_coef (R := R) (hcoef i j) (fun z => hab z.1 i j)
      (h := fun z => φ z ^ 2 * w z * dd (dirX j) (dd (dirX i) w) z) (by fun_prop)
      fun z hz => by simp [hφ0 z hz]).congr_fun (fun z _ => by simp only [hE]; ring) hsl
  -- (I) the time integral
  have hI : ∫ z in slab d S, (T1 z + T2 z) ≤ 0 := by
    refine setIntegral_slab_timeDeriv_nonpos hS (G := fun z => φ z ^ 2 * w z ^ 2) ?_
      (by fun_prop) (fun x => by simp [hφ.eq_zero_of_le (S, x) le_rfl])
      (fun x => by positivity) (iT1.add iT2)
    intro z
    have h := ((hasDerivAt_dd_time hφd z.2 z.1).pow 2).mul
      ((hasDerivAt_dd_time hwd z.2 z.1).pow 2)
    convert h using 1
    simp only [hT1, hT2, Prod.mk.eta, Pi.pow_apply]
    push_cast
    ring
  -- (II) the equation
  have hII : ∫ z in slab d S, T2 z = ∑ i, ∑ j, -2 * ∫ z in slab d S, E i j z := by
    have hae : T2 =ᵐ[volume.restrict (slab d S)] fun z => ∑ i, ∑ j, -2 * E i j z := by
      filter_upwards [ae_restrict_of_ae (ae_slab_of_isCal hw), ae_restrict_mem hsl] with z hz hzs
      have hsum : ∑ i, ∑ j, -2 * E i j z = (-2 * (φ z ^ 2 * w z)) *
          ∑ i, ∑ j, a z.1 i j * dd (dirX j) (dd (dirX i) w) z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hE]; ring
      rw [hsum]
      by_cases h0 : φ z = 0
      · simp [hT2, h0]
      · have he := hz hzs (hφ.mem_of_ne_zero z h0)
        simp only [hT2]
        linear_combination (2 * φ z ^ 2 * w z) * he
    rw [integral_congr_ae hae, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (iE i j).const_mul (-2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (iE i j).const_mul (-2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact integral_const_mul _ _
  -- (III) integration by parts
  have hIII : ∀ i j, ∫ z in slab d S, M i j z = -∫ z in slab d S, E i j z := by
    intro i j
    have h := setIntegral_slab_ibp (S := S) j (c := fun t => a t i j)
      (f := fun z => φ z ^ 2 * w z) (g := dd (dirX i) w) ((hφd.pow 2).mul hwd)
      (differentiable_of_smooth (contDiff_dd hws _)) (iE i j) ?_ ?_
    · rw [h, neg_neg]
      refine setIntegral_congr_fun hsl fun z _ => ?_
      simp only [hM, dd_sq_mul hφd hwd]
      ring
    · refine (iM i j).congr_fun (fun z _ => ?_) hsl
      simp only [hM, dd_sq_mul hφd hwd]
      ring
    · have := hwic i
      refine (integrableOn_slab_coef (R := R) (hcoef i j) (fun z => hab z.1 i j)
        (h := fun z => φ z ^ 2 * w z * dd (dirX i) w z) (by fun_prop)
        fun z hz => by simp [hφ0 z hz]).congr_fun (fun z _ => by ring) hsl
  -- (IV) the pointwise inequality
  set F : ℝ × (Fin d → ℝ) → ℝ := fun z => φ z ^ 2 * ∑ i, dd (dirX i) w z ^ 2 with hF
  set Ind : ℝ × (Fin d → ℝ) → ℝ := (cyl d S R).indicator fun z => w z ^ 2 with hInd
  have iF : IntegrableOn F (slab d S) := by
    have := hwic
    exact integrableOn_slab_cont (R := R) (by fun_prop) fun z hz => by simp [hF, hφ0 z hz]
  have iInd : IntegrableOn Ind (slab d S) := by
    obtain ⟨Mw, hMw⟩ := exists_bound_on_cyl (hwc.pow 2) S R
    have h1 : IntegrableOn (fun z => w z ^ 2) (cyl d S R) :=
      Measure.integrableOn_of_bounded (M := Mw) (volume_cyl_lt_top S R).ne
        (hwc.pow 2).aestronglyMeasurable
        (ae_restrict_of_forall_mem (measurableSet_cyl S R) fun z hz => by
          rw [Real.norm_eq_abs]; exact hMw z hz)
    exact (h1.integrable_indicator (measurableSet_cyl S R)).integrableOn
  have hpt : ∀ z ∈ slab d S, κ * F z - (2 * C + K) * Ind z ≤
      T1 z + 2 * ∑ i, ∑ j, M i j z := by
    intro z hz
    by_cases h0 : φ z = 0
    · have hI0 : 0 ≤ Ind z := indicator_nonneg (fun _ _ => sq_nonneg _) _
      simp only [hF, hT1, hM, h0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
        add_zero, Finset.sum_const_zero, sub_nonpos, mul_zero]
      positivity
    · have hzc : z ∈ cyl d S R := ⟨hz.1, hφ.mem_of_ne_zero z h0⟩
      have hInd' : Ind z = w z ^ 2 := indicator_of_mem hzc _
      have hy := young_term hκ hC (A := a z.1) (fun ξ => (ha.2.2 z.1 ξ).1)
        (fun i j => hab z.1 i j) (φ z) (w z) (fun j => dd (dirX j) φ z)
        (fun i => dd (dirX i) w z) (fun j => hφ.abs_dX_le z j)
      have ht : -(2 * C * w z ^ 2) ≤ T1 z := by
        have h1 : |T1 z| ≤ 2 * C * w z ^ 2 := by
          simp only [hT1]
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (w z)), abs_two]
          have := hφ.abs_le_one z
          have := hφ.abs_dT_le z
          have h3 : |φ z| * |dd dirT φ z| ≤ 1 * C :=
            mul_le_mul (hφ.abs_le_one z) (hφ.abs_dT_le z) (abs_nonneg _) zero_le_one
          nlinarith [sq_nonneg (w z)]
        exact (neg_le_neg h1).trans (neg_abs_le _)
      rw [hInd']
      simp only [hF, hM, ← hK] at hy ⊢
      nlinarith
  -- assemble
  have hQ : ∫ z in slab d S, (κ * F z - (2 * C + K) * Ind z) =
      κ * (∫ z in slab d S, F z) - (2 * C + K) * ∫ z in cyl d S R, w z ^ 2 := by
    have hcylint : ∫ z in slab d S, Ind z = ∫ z in cyl d S R, w z ^ 2 := by
      rw [hInd, setIntegral_indicator (measurableSet_cyl S R), slab_inter_cyl]
    rw [integral_sub (iF.const_mul κ) (iInd.const_mul _), integral_const_mul, integral_const_mul,
      hcylint]
  have hP : ∫ z in slab d S, (T1 z + 2 * ∑ i, ∑ j, M i j z) ≤ 0 := by
    have hsumM : IntegrableOn (fun z => ∑ i, ∑ j, M i j z) (slab d S) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iM i j
    rw [integral_add iT1 (hsumM.const_mul 2), integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iM i j]
    have h2 : 2 * ∑ i, ∫ z in slab d S, ∑ j, M i j z = ∫ z in slab d S, T2 z := by
      rw [hII, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => iM i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hIII]; ring
    rw [h2, ← integral_add iT1 iT2]
    exact hI
  have hmono : ∫ z in slab d S, (κ * F z - (2 * C + K) * Ind z) ≤
      ∫ z in slab d S, (T1 z + 2 * ∑ i, ∑ j, M i j z) :=
    setIntegral_mono_on ((iF.const_mul κ).sub (iInd.const_mul _))
    (iT1.add ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      iM i j).const_mul 2)) hsl hpt
  rw [hQ] at hmono
  have := hmono.trans hP
  simp only [hF] at this
  linarith

end ReactionDiffusionLib.Krylov

end
