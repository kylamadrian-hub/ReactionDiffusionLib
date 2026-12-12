/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.HalfLineOscillatorSpectralGap.FormDomainGroundState

/-!
# The ground-state factorisation of the quadratic form

For `w` in the form domain, `halfLineForm 𝔞 w w' = ∫₀^∞ (w' − φ w)²` with
`φ(z) = p/z − z/4 = e₀'/e₀`, `p = inverseSquareExponent 𝔞` (`halfLineForm_eq_integral_sq`).
-/

public section

namespace ReactionDiffusionLib.SpectralGap

open Set Filter Topology MeasureTheory

/-- `w` is in integral form on every `[a, b] ⊆ [0, ∞)`. -/
theorem IsFormDomain.integralForm {w w' : ℝ → ℝ} (hw : IsFormDomain w w') {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    IntervalIntegrable w' volume a b ∧ ∀ x ∈ Icc a b, w x = w a + ∫ t in a..x, w' t := by
  have hb : 0 ≤ b := ha.trans hab
  refine ⟨(hw.intervalIntegrable b hb).mono_set ?_, fun x hx => ?_⟩
  · rw [uIcc_of_le hab, uIcc_of_le hb]; exact Icc_subset_Icc ha le_rfl
  · have hx0 : 0 ≤ x := ha.trans hx.1
    have hsub : uIcc a x ⊆ uIcc 0 b := by
      rw [uIcc_of_le hx.1, uIcc_of_le hb]; exact Icc_subset_Icc ha hx.2
    rw [hw.eq_integral x hx0, hw.eq_integral a ha,
      intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable a ha)
        ((hw.intervalIntegrable b hb).mono_set hsub)]

theorem IsFormDomain.apply_zero {w w' : ℝ → ℝ} (hw : IsFormDomain w w') : w 0 = 0 := by
  rw [hw.eq_integral 0 le_rfl]; simp

theorem IsFormDomain.continuousOn {w w' : ℝ → ℝ} (hw : IsFormDomain w w') :
    ContinuousOn w (Ici 0) := by
  intro x hx
  have hx0 : (0:ℝ) ≤ x := hx
  obtain ⟨hi, hf⟩ := IsFormDomain.integralForm hw le_rfl (show (0:ℝ) ≤ x + 1 by linarith)
  have hc := continuousOn_of_integralForm (by linarith) hi hf
  refine (hc x ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

theorem IsFormDomain.aestronglyMeasurable_deriv {w w' : ℝ → ℝ} (hw : IsFormDomain w w') :
    AEStronglyMeasurable w' (volume.restrict (Ioi 0)) := by
  have h : Ioi (0:ℝ) ⊆ ⋃ n : ℕ, Ioc 0 (n:ℝ) := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact mem_iUnion.mpr ⟨n, hx, hn⟩
  refine AEStronglyMeasurable.mono_set h ?_
  rw [aestronglyMeasurable_iUnion_iff]
  intro n
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mp
    (hw.intervalIntegrable n (Nat.cast_nonneg n))).aestronglyMeasurable

/-- The logarithmic derivative of the ground state, `φ(z) = p/z − z/4`. -/
@[expose] noncomputable def groundStateLogDeriv (𝔞 z : ℝ) : ℝ := inverseSquareExponent 𝔞 / z - z / 4

theorem continuousOn_groundStateLogDeriv (𝔞 : ℝ) : ContinuousOn
    (groundStateLogDeriv 𝔞) (Ioi 0) := by
  unfold groundStateLogDeriv
  exact (continuousOn_const.div continuousOn_id (fun x hx => (show (0:ℝ) < x from hx).ne')).sub
    (continuousOn_id.div_const 4)

theorem sq_sub_logDeriv_mul_le (a b p z : ℝ) :
    (a - (p / z - z / 4) * b) ^ 2 ≤ 3 * a ^ 2 + 3 * p ^ 2 * (b ^ 2 / z ^ 2) +
      3 / 16 * (z ^ 2 * b ^ 2) := by
  have e1 : (a - (p / z - z / 4) * b) = a - p / z * b + z / 4 * b := by ring
  have e2 : 3 * p ^ 2 * (b ^ 2 / z ^ 2) = 3 * (p / z * b) ^ 2 := by ring
  have e3 : 3 / 16 * (z ^ 2 * b ^ 2) = 3 * (z / 4 * b) ^ 2 := by ring
  rw [e1, e2, e3]
  nlinarith [sq_nonneg (a + p / z * b), sq_nonneg (a - z / 4 * b),
    sq_nonneg (p / z * b + z / 4 * b)]

/-- `(w' − φ w)² ∈ L¹(0, ∞)`. -/
theorem IsFormDomain.integrableOn_sq_sub_logDeriv (𝔞 : ℝ) {w w' : ℝ → ℝ} (hw : IsFormDomain w w') :
    IntegrableOn (fun z => (w' z - groundStateLogDeriv 𝔞 z * w z) ^ 2) (Ioi 0) := by
  have hm : AEStronglyMeasurable (fun z => (w' z - groundStateLogDeriv 𝔞 z * w z) ^ 2)
      (volume.restrict (Ioi 0)) := by
    have hw0 : ContinuousOn w (Ioi 0) := (IsFormDomain.continuousOn hw).mono Ioi_subset_Ici_self
    have h1 : AEStronglyMeasurable (fun z => groundStateLogDeriv 𝔞 z * w z)
        (volume.restrict (Ioi 0)) :=
      ((continuousOn_groundStateLogDeriv 𝔞).mul hw0).aestronglyMeasurable measurableSet_Ioi
    exact ((IsFormDomain.aestronglyMeasurable_deriv hw).sub h1).pow 2
  refine Integrable.mono' (((hw.sq_deriv.const_mul 3).add
    (hw.sq_div.const_mul (3 * inverseSquareExponent 𝔞 ^ 2))).add (hw.sq_mul.const_mul (3 / 16)))
    hm ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z _ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  unfold groundStateLogDeriv
  have := sq_sub_logDeriv_mul_le (w' z) (w z) (inverseSquareExponent 𝔞) z
  linarith

/-- Boundary identity on `[ε, R]`. -/
theorem IsFormDomain.integral_eq_logDeriv_boundary {𝔞 : ℝ} {w w' : ℝ → ℝ}
    (hw : IsFormDomain w w') {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) :
    ∫ x in ε..R, ((-(inverseSquareExponent 𝔞) / x ^ 2 - 1 / 4) * w x ^ 2 +
        2 * groundStateLogDeriv 𝔞 x * w x * w' x) =
      groundStateLogDeriv 𝔞 R * w R ^ 2 - groundStateLogDeriv 𝔞 ε * w ε ^ 2 := by
  obtain ⟨hi, hf⟩ := IsFormDomain.integralForm hw hε.le hεR
  set p := inverseSquareExponent 𝔞
  have hderiv : ∀ x ∈ Icc ε R, HasDerivAt (groundStateLogDeriv 𝔞) (-p / x ^ 2 - 1 / 4) x := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hε hx.1).ne'
    change HasDerivAt (fun y => p / y - y / 4) _ x
    have h1 := (hasDerivAt_inv hx0).const_mul p
    have h2 := (hasDerivAt_id x).div_const 4
    convert h1.sub h2 using 1
    · funext y; simp [div_eq_mul_inv]
    · simp; ring
  have hcont : ContinuousOn (fun x : ℝ => -p / x ^ 2 - 1 / 4) (Icc ε R) := by
    refine (continuousOn_const.div (continuousOn_pow 2) ?_).sub continuousOn_const
    intro x hx; exact pow_ne_zero 2 (lt_of_lt_of_le hε hx.1).ne'
  have hii : IntervalIntegrable (fun x : ℝ => -p / x ^ 2 - 1 / 4) volume ε R :=
    (hcont.mono (by rw [uIcc_of_le hεR])).intervalIntegrable
  have hφ : ∀ x ∈ Icc ε R, groundStateLogDeriv 𝔞 x = groundStateLogDeriv 𝔞 ε + ∫ t in ε..x,
      (-p / t ^ 2 - 1 / 4) := by
    intro x hx
    have hsub : uIcc ε x ⊆ Icc ε R := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hderiv y (hsub hy))
      ((hcont.mono hsub).intervalIntegrable)]
    ring
  exact integral_deriv_mul_sq_eq_sub_of_integralForm hεR hii hi hφ hf

/-- **Factorisation**: `Q(w) = ∫₀^∞ (w' − φ w)²`. -/
theorem halfLineForm_eq_integral_sq {𝔞 : ℝ} (ha : 0 ≤ 𝔞) {w w' : ℝ → ℝ} (hw : IsFormDomain w w') :
    halfLineForm 𝔞 w w' = ∫ z in Ioi 0, (w' z - groundStateLogDeriv 𝔞 z * w z) ^ 2 := by
  obtain ⟨hp, hpa⟩ := inverseSquareExponent_spec ha
  set p := inverseSquareExponent 𝔞 with hpdef
  have hF := IsFormDomain.integrableOn_form_integrand 𝔞 hw
  have hg := IsFormDomain.integrableOn_sq_sub_logDeriv 𝔞 hw
  set H : ℝ → ℝ := fun z => (w' z ^ 2 + blowupPotential 𝔞 z * w z ^ 2) -
    (w' z - groundStateLogDeriv 𝔞 z * w z) ^ 2 with hHdef
  have hH : IntegrableOn H (Ioi 0) := hF.sub hg
  have hpt : ∀ x : ℝ, 0 < x → H x = (-p / x ^ 2 - 1 / 4) * w x ^ 2 +
      2 * groundStateLogDeriv 𝔞 x * w x * w' x := by
    intro x hx
    simp only [hHdef, blowupPotential, groundStateLogDeriv]
    rw [← hpdef, ← hpa]
    field_simp
    ring
  have hG : ∀ ε R : ℝ, 0 < ε → ε ≤ R →
      groundStateLogDeriv 𝔞 R * w R ^ 2 - groundStateLogDeriv 𝔞 ε * w ε ^ 2 = ∫ x in ε..R, H x := by
    intro ε R hε hεR
    rw [← IsFormDomain.integral_eq_logDeriv_boundary hw hε hεR]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le hεR] at hx
    exact (hpt x (lt_of_lt_of_le hε hx.1)).symm
  have hφabs : ∀ x : ℝ, 0 < x → |groundStateLogDeriv 𝔞 x| ≤ p / x + x / 4 := by
    intro x hx
    unfold groundStateLogDeriv
    have h1 : 0 ≤ p / x := div_nonneg (by linarith) hx.le
    rw [abs_le]; constructor <;> linarith
  have h0 : ∀ δ > 0, ∃ ε ∈ Ioo 0 δ, |groundStateLogDeriv 𝔞 ε * w ε ^ 2| < δ := by
    intro δ hδ
    obtain ⟨ε, hε, hlt⟩ := exists_mul_lt_of_integrableOn_Ioi (hw.sq_div.const_mul (p + 1)) (min δ 1)
      (lt_min hδ one_pos)
    have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_right _ _)
    refine ⟨ε, ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩, ?_⟩
    have hε0 := hε.1
    calc |groundStateLogDeriv 𝔞 ε * w ε ^ 2| = |groundStateLogDeriv 𝔞 ε| * w ε ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (w ε))]
      _ ≤ (p / ε + ε / 4) * w ε ^ 2 := by gcongr; exact hφabs ε hε0
      _ ≤ ε * ((p + 1) * (w ε ^ 2 / ε ^ 2)) := by
          have hw2 : 0 ≤ w ε ^ 2 / ε ^ 2 := by positivity
          have e : (p / ε + ε / 4) * w ε ^ 2 = (p * ε + ε ^ 3 / 4) * (w ε ^ 2 / ε ^ 2) := by
            field_simp
          rw [e]
          have : p * ε + ε ^ 3 / 4 ≤ ε * (p + 1) := by nlinarith
          nlinarith
      _ < min δ 1 := hlt
      _ ≤ δ := min_le_left _ _
  have hinf : ∀ δ > 0, ∀ R₀ : ℝ, ∃ R > R₀, |groundStateLogDeriv 𝔞 R * w R ^ 2| < δ := by
    intro δ hδ R₀
    obtain ⟨R, hR, hlt⟩ :=
        exists_gt_lt_of_integrableOn_Ioi (hw.sq_mul.const_mul (p + 1)) δ hδ (max R₀ 1)
    have hR1 : 1 < R := lt_of_le_of_lt (le_max_right _ _) hR
    refine ⟨R, lt_of_le_of_lt (le_max_left _ _) hR, ?_⟩
    calc |groundStateLogDeriv 𝔞 R * w R ^ 2| = |groundStateLogDeriv 𝔞 R| * w R ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (w R))]
      _ ≤ (p / R + R / 4) * w R ^ 2 := by gcongr; exact hφabs R (by linarith)
      _ ≤ (p + 1) * (R ^ 2 * w R ^ 2) := by
          have h1 : p / R ≤ p * R ^ 2 := by
            have hR3 : 1 ≤ R ^ 2 * R := by nlinarith
            rw [div_le_iff₀ (by linarith)]
            nlinarith [mul_le_mul_of_nonneg_left hR3 (show 0 ≤ p by linarith)]
          have h2 : R / 4 ≤ R ^ 2 := by nlinarith
          have hw2 : 0 ≤ w R ^ 2 := sq_nonneg _
          nlinarith
      _ < δ := hlt
  have hzero := integral_Ioi_eq_zero_of_boundary hH hG h0 hinf
  have hsub : ∫ z in Ioi 0, H z = halfLineForm 𝔞 w w' -
      ∫ z in Ioi 0, (w' z - groundStateLogDeriv 𝔞 z * w z) ^ 2 := by
    unfold halfLineForm
    exact integral_sub hF hg
  linarith

end ReactionDiffusionLib.SpectralGap
