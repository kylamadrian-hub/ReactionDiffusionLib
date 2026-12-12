/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.HalfLineOscillatorSpectralGap.GroundStateFactorisation

/-!
# A weighted Poincaré inequality and a spectral gap

* Ground-state substitution: for `w` in the form domain and a constant `c`, `v = w − c e₀` is in
  integral form with `v' − φ v = w' − φ w` on `(0, ∞)`.
* Weighted Poincaré inequality: with `z₀ = √(4p+1)` and `v(z₀) = 0`,
  `∫₀^∞ v² ≤ 16 (4p+1) ∫₀^∞ (v' − φ v)²` (`weightedPoincare_Ioi`).
* Projection minimality and assembly: `Q_𝔞(w) ≥ γ ‖w^⊥‖²` for some `γ > 0`
  (`halfLineForm_spectralGap`; the proof takes `γ = 1/(16(4p+1))`).
* `halfLineForm_spectralGap_zero`: the case `𝔞 = 0`, with `e₀ = z e^{−z²/8}`,
  `Q(w) = ∫ (w'² + (z²/16 − 3/4) w²)` and `γ = 1/80`.

The proof uses no spectral theory. The sharp gap constant for `𝔞 = 0` is `1` (the spectrum of
`𝓜` is `{0, 1, 2, …}`, by the expansion of the harmonic oscillator in Hermite functions, see
G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS, 2014, Theorem 8.5); the
constant `1/80` proved here is smaller, and any positive constant suffices for the applications.
-/

public section

namespace ReactionDiffusionLib.SpectralGap

open Set Filter Topology MeasureTheory

theorem weightedPoincare_Icc_left {p : ℝ} {v v' g : ℝ → ℝ} {z₀ : ℝ}
    (hz₀sq : z₀ ^ 2 = 4 * p + 1) (hz₀ : 0 < z₀)
    (hi : IntervalIntegrable v' volume 0 z₀) (hf : ∀ x ∈ Icc 0 z₀, v x = v 0 + ∫ t in 0..x, v' t)
    (hv0 : v 0 = 0) (hvz : v z₀ = 0)
    (hg : ∀ x, 0 < x → v' x = g x + (p / x - x / 4) * v x)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume 0 z₀) :
    ∫ x in (0:ℝ)..z₀, v x ^ 2 ≤ 16 * z₀ ^ 2 * ∫ x in (0:ℝ)..z₀, g x ^ 2 := by
  have hψi : IntervalIntegrable (fun _ : ℝ => (2:ℝ)) volume 0 z₀ := intervalIntegrable_const
  have hψ : ∀ x ∈ Icc (0:ℝ) z₀, (fun x : ℝ => 2 * x) x =
      (fun x : ℝ => 2 * x) 0 + ∫ t in (0:ℝ)..x, (fun _ : ℝ => (2:ℝ)) t := by
    intro x _; simp; ring
  have hI := integral_deriv_mul_sq_eq_sub_of_integralForm hz₀.le hψi hi hψ hf
  have hIi := intervalIntegrable_deriv_mul_sq_of_integralForm hz₀.le hψi hi hψ hf
  simp only [hvz, hv0] at hI
  have hc := continuousOn_of_integralForm hz₀.le hi hf
  have hv2 : IntervalIntegrable (fun x => v x ^ 2) volume 0 z₀ :=
    ((hc.pow 2).mono (by rw [uIcc_of_le hz₀.le])).intervalIntegrable
  have hmono : ∫ x in (0:ℝ)..z₀, v x ^ 2 ≤ ∫ x in (0:ℝ)..z₀,
      ((2 * v x ^ 2 + 2 * (2 * x) * v x * v' x) + v x ^ 2 / 2 + 8 * z₀ ^ 2 * g x ^ 2) := by
    refine intervalIntegral.integral_mono_on hz₀.le hv2
      ((hIi.add (hv2.div_const 2)).add (hg2.const_mul _)) (fun x hx => ?_)
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst h
      rw [hv0]
      nlinarith [mul_nonneg (sq_nonneg z₀) (sq_nonneg (g 0))]
    · rw [hg x h]
      have key : 2 * (2 * x) * v x * (g x + (p / x - x / 4) * v x) =
          4 * x * v x * g x + (4 * p - x ^ 2) * v x ^ 2 := by
        field_simp; ring
      rw [key]
      have hx2 : x ^ 2 ≤ z₀ ^ 2 := by nlinarith [hx.2]
      nlinarith [sq_nonneg (v x + 4 * x * g x), mul_nonneg (sub_nonneg.2 hx2) (sq_nonneg (v x)),
        mul_nonneg (sub_nonneg.2 hx2) (sq_nonneg (g x))]
  rw [intervalIntegral.integral_add (hIi.add (hv2.div_const 2)) (hg2.const_mul _),
    intervalIntegral.integral_add hIi (hv2.div_const 2), intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul] at hmono
  simp only [mul_zero] at hI
  rw [hI] at hmono
  linarith

theorem weightedPoincare_Icc_right {p : ℝ} (hp : 1 ≤ p) {v v' g : ℝ → ℝ} {z₀ R : ℝ}
    (hz₀sq : z₀ ^ 2 = 4 * p + 1) (hz₀ : 0 < z₀) (hR : z₀ ≤ R)
    (hi : IntervalIntegrable v' volume z₀ R) (hf : ∀ x ∈ Icc z₀ R, v x = v z₀ + ∫ t in z₀..x, v' t)
    (hvz : v z₀ = 0)
    (hg : ∀ x, 0 < x → v' x = g x + (p / x - x / 4) * v x)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume z₀ R) :
    ∫ x in z₀..R, v x ^ 2 ≤ 16 * z₀ ^ 2 * ∫ x in z₀..R, g x ^ 2 := by
  have hψi : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume z₀ R := intervalIntegrable_const
  have hψ : ∀ x ∈ Icc z₀ R, (fun _ : ℝ => (1:ℝ)) x =
      (fun _ : ℝ => (1:ℝ)) z₀ + ∫ t in z₀..x, (fun _ : ℝ => (0:ℝ)) t := by
    intro x _; simp
  have hI := integral_deriv_mul_sq_eq_sub_of_integralForm hR hψi hi hψ hf
  have hIi := intervalIntegrable_deriv_mul_sq_of_integralForm hR hψi hi hψ hf
  simp only [hvz] at hI
  have hc := continuousOn_of_integralForm hR hi hf
  have hv2 : IntervalIntegrable (fun x => v x ^ 2) volume z₀ R :=
    ((hc.pow 2).mono (by rw [uIcc_of_le hR])).intervalIntegrable
  have hmono : ∫ x in z₀..R, v x ^ 2 ≤ ∫ x in z₀..R,
      (-(2 * z₀) * (0 * v x ^ 2 + 2 * 1 * v x * v' x) + v x ^ 2 / 2 + 8 * z₀ ^ 2 * g x ^ 2) := by
    refine intervalIntegral.integral_mono_on hR hv2
      (((hIi.const_mul (-(2 * z₀))).add (hv2.div_const 2)).add (hg2.const_mul _)) (fun x hx => ?_)
    have hxz : z₀ ≤ x := hx.1
    have hx : 0 < x := lt_of_lt_of_le hz₀ hxz
    rw [hg x hx]
    have key : 4 * z₀ * (p / x - x / 4) ≤ -1 := by
      have e : 4 * z₀ * (p / x - x / 4) = (4 * z₀ * p - z₀ * x ^ 2) / x := by
        field_simp
      rw [e, div_le_iff₀ hx]
      nlinarith [mul_nonneg (sub_nonneg.2 hxz) (show 0 ≤ z₀ * (x + z₀) - 1 by nlinarith)]
    generalize p / x - x / 4 = φ at key ⊢
    nlinarith [mul_le_mul_of_nonneg_right key (sq_nonneg (v x)), sq_nonneg (v x - 4 * z₀ * g x)]
  rw [intervalIntegral.integral_add ((hIi.const_mul (-(2 * z₀))).add (hv2.div_const 2))
      (hg2.const_mul _),
    intervalIntegral.integral_add (hIi.const_mul (-(2 * z₀))) (hv2.div_const 2),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  simp only [one_mul] at hI
  rw [hI] at hmono
  have : 0 ≤ v R ^ 2 := sq_nonneg _
  nlinarith

/-- The weighted Poincaré inequality on `(0, ∞)`, in the variable `v = e₀ f`. -/
theorem weightedPoincare_Ioi {p : ℝ} (hp : 1 ≤ p) {v v' g : ℝ → ℝ}
    (hform : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable v' volume a b ∧ ∀ x ∈ Icc a b, v x = v a + ∫ t in a..x, v' t)
    (hv0 : v 0 = 0) (hvz : v (Real.sqrt (4 * p + 1)) = 0)
    (hg : ∀ x, 0 < x → v' x = g x + (p / x - x / 4) * v x)
    (hv2 : IntegrableOn (fun x => v x ^ 2) (Ioi 0))
    (hg2 : IntegrableOn (fun x => g x ^ 2) (Ioi 0)) :
    ∫ x in Ioi 0, v x ^ 2 ≤ 16 * (4 * p + 1) * ∫ x in Ioi 0, g x ^ 2 := by
  set z₀ := Real.sqrt (4 * p + 1) with hz₀def
  have hz₀sq : z₀ ^ 2 = 4 * p + 1 := Real.sq_sqrt (by linarith)
  have hz₀ : 0 < z₀ := Real.sqrt_pos.2 (by linarith)
  have hii : ∀ {f : ℝ → ℝ}, IntegrableOn f (Ioi 0) → ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable f volume a b := by
    intro f hf a b ha hab
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hf.mono_set ?_)
    intro x hx; exact lt_of_le_of_lt ha hx.1
  have hbound : ∀ R, z₀ ≤ R → ∫ x in (0:ℝ)..R, v x ^ 2 ≤
      16 * (4 * p + 1) * ∫ x in Ioi 0, g x ^ 2 := by
    intro R hR
    obtain ⟨hi1, hf1⟩ := hform 0 z₀ le_rfl hz₀.le
    obtain ⟨hi2, hf2⟩ := hform z₀ R hz₀.le hR
    have hL := weightedPoincare_Icc_left hz₀sq hz₀ hi1 hf1 hv0 hvz hg (hii hg2 0 z₀ le_rfl hz₀.le)
    have hRt := weightedPoincare_Icc_right hp hz₀sq hz₀ hR hi2 hf2 hvz hg (hii hg2 z₀ R hz₀.le hR)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii hv2 0 z₀ le_rfl hz₀.le)
      (hii hv2 z₀ R hz₀.le hR)]
    have hgR : ∫ x in (0:ℝ)..R, g x ^ 2 ≤ ∫ x in Ioi 0, g x ^ 2 := by
      rw [intervalIntegral.integral_of_le (hz₀.le.trans hR)]
      exact setIntegral_mono_set hg2 (ae_of_all _ fun x => sq_nonneg (g x))
        Ioc_subset_Ioi_self.eventuallySubset
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hii hg2 0 z₀ le_rfl hz₀.le)
      (hii hg2 z₀ R hz₀.le hR)
    rw [← hz₀sq]
    have h16 : 0 ≤ 16 * z₀ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hgR h16]
  have htend := intervalIntegral_tendsto_integral_Ioi 0 hv2 tendsto_id
  exact le_of_tendsto htend ((eventually_ge_atTop z₀).mono fun R hR => hbound R hR)

/-- `w e₀ ∈ L¹(0, ∞)` for `w` in the form domain. -/
theorem IsFormDomain.integrableOn_mul {w w' u u' : ℝ → ℝ} (hw : IsFormDomain w w')
    (hu : IsFormDomain u u') :
    IntegrableOn (fun z => w z * u z) (Ioi 0) := by
  have hcw : ContinuousOn w (Ioi 0) := (IsFormDomain.continuousOn hw).mono Ioi_subset_Ici_self
  have hcu : ContinuousOn u (Ioi 0) := (IsFormDomain.continuousOn hu).mono Ioi_subset_Ici_self
  refine Integrable.mono' ((hw.sq.add hu.sq).div_const 2)
    ((hcw.mul hcu).aestronglyMeasurable measurableSet_Ioi) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact abs_mul_le_add_sq_div_two _ _

/-- `∫ (w − d e₀)² = ∫ w² − 2d ∫ w e₀ + d² ∫ e₀²`. -/
theorem integral_sub_smul_groundState_sq {𝔞 : ℝ} (ha : 0 ≤ 𝔞) {w w' : ℝ → ℝ}
    (hw : IsFormDomain w w') (d : ℝ) :
    ∫ z in Ioi 0, (w z - d * groundState 𝔞 z) ^ 2 =
      (∫ z in Ioi 0, w z ^ 2) - 2 * d * (∫ z in Ioi 0, w z * groundState 𝔞 z) +
        d ^ 2 * ∫ z in Ioi 0, groundState 𝔞 z ^ 2 := by
  have he := isFormDomain_groundState ha
  have hwe := IsFormDomain.integrableOn_mul hw he
  have e : (fun z => (w z - d * groundState 𝔞 z) ^ 2) = fun z =>
      (w z ^ 2 - 2 * d * (w z * groundState 𝔞 z)) + d ^ 2 * groundState 𝔞 z ^ 2 := by
    funext z; ring
  have h1 : IntegrableOn (fun z => w z ^ 2 - 2 * d * (w z * groundState 𝔞 z)) (Ioi 0) :=
    hw.sq.sub (hwe.const_mul _)
  have h2 : IntegrableOn (fun z => d ^ 2 * groundState 𝔞 z ^ 2) (Ioi 0) := he.sq.const_mul _
  have h3 : IntegrableOn (fun z => 2 * d * (w z * groundState 𝔞 z)) (Ioi 0) := hwe.const_mul _
  rw [e, integral_add h1 h2, integral_sub hw.sq h3, integral_const_mul, integral_const_mul]

theorem integral_groundState_sq_pos {𝔞 : ℝ} (ha : 0 ≤ 𝔞) :
    0 < ∫ z in Ioi 0, groundState 𝔞 z ^ 2 := by
  have he := isFormDomain_groundState ha
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun z => by simp only [Pi.zero_apply]; exact sq_nonneg _) he.sq]
  have hsub : Ioi (0:ℝ) ⊆ (Function.support fun z => groundState 𝔞 z ^ 2) ∩ Ioi 0 := by
    intro z hz
    exact ⟨(pow_pos (groundState_pos 𝔞 hz) 2).ne', hz⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  simp [Real.volume_Ioi]

/-- Minimality of the orthogonal projection on `e₀`. -/
theorem integral_sub_groundCoeff_sq_le {𝔞 : ℝ} (ha : 0 ≤ 𝔞) {w w' : ℝ → ℝ}
    (hw : IsFormDomain w w') (c : ℝ) :
    ∫ z in Ioi 0, (w z - groundCoeff 𝔞 w * groundState 𝔞 z) ^ 2 ≤
      ∫ z in Ioi 0, (w z - c * groundState 𝔞 z) ^ 2 := by
  rw [integral_sub_smul_groundState_sq ha hw, integral_sub_smul_groundState_sq ha hw]
  have hB := integral_groundState_sq_pos ha
  have hc0 : groundCoeff 𝔞 w = (∫ z in Ioi 0, w z * groundState 𝔞 z) /
      ∫ z in Ioi 0, groundState 𝔞 z ^ 2 := by unfold groundCoeff; rfl
  rw [hc0]
  generalize ∫ z in Ioi 0, groundState 𝔞 z ^ 2 = B at hB ⊢
  generalize ∫ z in Ioi 0, w z * groundState 𝔞 z = A
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = A / B := ⟨_, rfl⟩
  have hA : A = c₀ * B := by rw [hc₀]; field_simp
  rw [← hc₀, hA]
  nlinarith [mul_nonneg hB.le (sq_nonneg (c - c₀))]

/-- Ground-state substitution and the weighted Poincaré inequality for `w`: some
multiple of `e₀` is close to `w` in `L²`. -/
theorem exists_integral_sub_groundState_sq_le {𝔞 : ℝ} (ha : 0 ≤ 𝔞) {w w' : ℝ → ℝ}
    (hw : IsFormDomain w w') :
    ∃ c : ℝ, ∫ z in Ioi 0, (w z - c * groundState 𝔞 z) ^ 2 ≤
      16 * (4 * inverseSquareExponent 𝔞 + 1) *
        ∫ z in Ioi 0, (w' z - groundStateLogDeriv 𝔞 z * w z) ^ 2 := by
  obtain ⟨hp, -⟩ := inverseSquareExponent_spec ha
  set p := inverseSquareExponent 𝔞 with hpdef
  have he := isFormDomain_groundState ha
  set z₀ := Real.sqrt (4 * p + 1) with hz₀def
  have hz₀ : 0 < z₀ := Real.sqrt_pos.2 (by linarith)
  have hez : 0 < groundState 𝔞 z₀ := groundState_pos 𝔞 hz₀
  set c := w z₀ / groundState 𝔞 z₀ with hcdef
  refine ⟨c, ?_⟩
  have hform : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun z => w' z - c * groundStateDeriv 𝔞 z) volume a b ∧
      ∀ x ∈ Icc a b, (fun z => w z - c * groundState 𝔞 z) x =
        (fun z => w z - c * groundState 𝔞 z) a +
          ∫ t in a..x, (fun z => w' z - c * groundStateDeriv 𝔞 z) t := by
    intro a b ha hab
    obtain ⟨hiw, hfw⟩ := IsFormDomain.integralForm hw ha hab
    obtain ⟨hie, hfe⟩ := IsFormDomain.integralForm he ha hab
    refine ⟨hiw.sub (hie.const_mul c), fun x hx => ?_⟩
    have hsub : uIcc a x ⊆ uIcc a b := by
      rw [uIcc_of_le hx.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hx.2
    simp only
    rw [intervalIntegral.integral_sub (hiw.mono_set hsub) ((hie.const_mul c).mono_set hsub),
      intervalIntegral.integral_const_mul, hfw x hx, hfe x hx]
    ring
  have hv0 : (fun z => w z - c * groundState 𝔞 z) 0 = 0 := by
    simp only [IsFormDomain.apply_zero hw, groundState_apply_zero ha]; ring
  have hvz : (fun z => w z - c * groundState 𝔞 z) z₀ = 0 := by
    simp only [hcdef]; field_simp; ring
  have hg : ∀ x : ℝ, 0 < x → (fun z => w' z - c * groundStateDeriv 𝔞 z) x =
      (fun z => w' z - groundStateLogDeriv 𝔞 z * w z) x +
        (p / x - x / 4) * (fun z => w z - c * groundState 𝔞 z) x := by
    intro x hx
    simp only
    rw [groundStateDeriv_eq_logDeriv_mul 𝔞 hx]
    unfold groundStateLogDeriv
    rw [← hpdef]
    ring
  have hv2 : IntegrableOn (fun x => (fun z => w z - c * groundState 𝔞 z) x ^ 2) (Ioi 0) := by
    have hwe := IsFormDomain.integrableOn_mul hw he
    refine IntegrableOn.congr_fun
      ((hw.sq.sub (hwe.const_mul (2 * c))).add (he.sq.const_mul (c ^ 2)))
      (fun z _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  exact weightedPoincare_Ioi hp hform hv0 hvz hg hv2
      (IsFormDomain.integrableOn_sq_sub_logDeriv 𝔞 hw)

/-- **Ground state and spectral gap** of the half-line operator `𝓜_𝔞`, with some gap
constant `γ > 0` (the proof takes `γ = 1/(16(4p+1))`). -/
theorem halfLineForm_spectralGap :
    ∀ 𝔞 : ℝ, 0 ≤ 𝔞 →
      IsFormDomain (groundState 𝔞) (groundStateDeriv 𝔞) ∧
      halfLineForm 𝔞 (groundState 𝔞) (groundStateDeriv 𝔞) = 0 ∧
      ∃ γ : ℝ, 0 < γ ∧ ∀ w w' : ℝ → ℝ, IsFormDomain w w' →
        γ * ∫ z in Ioi 0, (w z - groundCoeff 𝔞 w * groundState 𝔞 z) ^ 2 ≤
          halfLineForm 𝔞 w w' := by
  intro 𝔞 ha
  refine ⟨isFormDomain_groundState ha, halfLineForm_groundState ha, ?_⟩
  obtain ⟨hp, -⟩ := inverseSquareExponent_spec ha
  have hK : 0 < 16 * (4 * inverseSquareExponent 𝔞 + 1) := by linarith
  refine ⟨1 / (16 * (4 * inverseSquareExponent 𝔞 + 1)), by positivity, fun w w' hw => ?_⟩
  obtain ⟨c, hc⟩ := exists_integral_sub_groundState_sq_le ha hw
  have hproj := integral_sub_groundCoeff_sq_le ha hw c
  rw [halfLineForm_eq_integral_sq ha hw]
  have hK' : 0 ≤ 1 / (16 * (4 * inverseSquareExponent 𝔞 + 1)) := by positivity
  calc 1 / (16 * (4 * inverseSquareExponent 𝔞 + 1)) *
        ∫ z in Ioi 0, (w z - groundCoeff 𝔞 w * groundState 𝔞 z) ^ 2
      ≤ 1 / (16 * (4 * inverseSquareExponent 𝔞 + 1)) *
        ∫ z in Ioi 0, (w z - c * groundState 𝔞 z) ^ 2 :=
          mul_le_mul_of_nonneg_left hproj hK'
    _ ≤ 1 / (16 * (4 * inverseSquareExponent 𝔞 + 1)) *
        (16 * (4 * inverseSquareExponent 𝔞 + 1) *
          ∫ z in Ioi 0, (w' z - groundStateLogDeriv 𝔞 z * w z) ^ 2) :=
          mul_le_mul_of_nonneg_left hc hK'
    _ = ∫ z in Ioi 0, (w' z - groundStateLogDeriv 𝔞 z * w z) ^ 2 := by
          field_simp

/-! ## The case `𝔞 = 0`: the operator `−∂_zz + z²/16 − 3/4` -/

theorem inverseSquareExponent_zero : inverseSquareExponent 0 = 1 := by
  unfold inverseSquareExponent; norm_num

theorem groundState_zero : groundState 0 = fun z => z * Real.exp (-(z ^ 2) / 8) := by
  funext z; unfold groundState; rw [inverseSquareExponent_zero, Real.rpow_one]

theorem groundStateDeriv_zero :
    groundStateDeriv 0 = fun z => (1 - z ^ 2 / 4) * Real.exp (-(z ^ 2) / 8) := by
  funext z
  unfold groundStateDeriv
  rw [inverseSquareExponent_zero, sub_self, Real.rpow_zero, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num,
    Real.rpow_natCast]
  ring

theorem blowupPotential_zero : blowupPotential 0 = fun z => z ^ 2 / 16 - 3 / 4 := by
  funext z; unfold blowupPotential; rw [inverseSquareExponent_zero]; ring

/-- **Spectral gap of the half-line oscillator.** For
`𝓜 = −∂_zz + z²/16 − 3/4` on `(0, ∞)` with form `Q(w) = ∫₀^∞ (|w_z|² + (z²/16 − 3/4) w²)` on
`𝓓(Q) = {w ∈ H¹₀(0,∞) : zw ∈ L²(0,∞)}` (`IsFormDomain`), the function
`e₀(z) = z e^{−z²/8}` (unnormalised) lies in `𝓓(Q)` with derivative `(1 − z²/4) e^{−z²/8}`,
`Q(e₀) = 0`, and for `w^⊥ = w − (⟨w, e₀⟩/‖e₀‖²) e₀`, `Q(w) ≥ (1/80) ‖w^⊥‖²_{L²(0,∞)}`.

The proof (ground-state factorisation and a weighted Poincaré inequality, no spectral
theory) gives the constant `1/80`; the sharp constant is `1` (Teschl, *Mathematical Methods in
Quantum Mechanics*, Theorem 8.5). -/
theorem halfLineForm_spectralGap_zero :
    IsFormDomain (fun z => z * Real.exp (-(z ^ 2) / 8))
        (fun z => (1 - z ^ 2 / 4) * Real.exp (-(z ^ 2) / 8)) ∧
      (∫ z in Ioi 0, (((1 - z ^ 2 / 4) * Real.exp (-(z ^ 2) / 8)) ^ 2 +
        (z ^ 2 / 16 - 3 / 4) * (z * Real.exp (-(z ^ 2) / 8)) ^ 2)) = 0 ∧
      ∀ w w' : ℝ → ℝ, IsFormDomain w w' →
        1 / 80 * ∫ z in Ioi 0, (w z - (∫ x in Ioi 0, w x * (x * Real.exp (-(x ^ 2) / 8))) /
            (∫ x in Ioi 0, (x * Real.exp (-(x ^ 2) / 8)) ^ 2) *
              (z * Real.exp (-(z ^ 2) / 8))) ^ 2 ≤
          ∫ z in Ioi 0, (w' z ^ 2 + (z ^ 2 / 16 - 3 / 4) * w z ^ 2) := by
  obtain ⟨hD, hQ, γ, hγ, hgap⟩ := halfLineForm_spectralGap 0 le_rfl
  have hγ' : ∀ w w' : ℝ → ℝ, IsFormDomain w w' →
      1 / 80 * ∫ z in Ioi 0, (w z - groundCoeff 0 w * groundState 0 z) ^ 2 ≤
        halfLineForm 0 w w' := by
    intro w w' hw
    have hK := exists_integral_sub_groundState_sq_le le_rfl hw
    obtain ⟨c, hc⟩ := hK
    have hproj := integral_sub_groundCoeff_sq_le le_rfl hw c
    rw [halfLineForm_eq_integral_sq le_rfl hw]
    rw [inverseSquareExponent_zero] at hc
    have h80 : (0 : ℝ) ≤ 1 / 80 := by norm_num
    calc 1 / 80 * ∫ z in Ioi 0, (w z - groundCoeff 0 w * groundState 0 z) ^ 2
        ≤ 1 / 80 * ∫ z in Ioi 0, (w z - c * groundState 0 z) ^ 2 :=
          mul_le_mul_of_nonneg_left hproj h80
      _ ≤ 1 / 80 * (16 * (4 * 1 + 1) * ∫ z in Ioi 0, (w' z - groundStateLogDeriv 0 z * w z) ^ 2) :=
          mul_le_mul_of_nonneg_left hc h80
      _ = ∫ z in Ioi 0, (w' z - groundStateLogDeriv 0 z * w z) ^ 2 := by ring
  clear hγ hgap γ
  rw [groundState_zero, groundStateDeriv_zero] at hD
  refine ⟨hD, ?_, fun w w' hw => ?_⟩
  · have h := hQ
    unfold halfLineForm at h
    rw [groundState_zero, groundStateDeriv_zero, blowupPotential_zero] at h
    exact h
  · have h := hγ' w w' hw
    unfold halfLineForm groundCoeff at h
    rw [groundState_zero, blowupPotential_zero] at h
    exact h

end ReactionDiffusionLib.SpectralGap
