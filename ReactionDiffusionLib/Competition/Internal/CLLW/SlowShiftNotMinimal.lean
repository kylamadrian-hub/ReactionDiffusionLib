/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.CLLW.SlowShiftUpper
import ReactionDiffusionLib.Competition.Internal.CLLW.StrictMono
import ReactionDiffusionLib.Competition.Internal.CLLW.TailDichotomy
import ReactionDiffusionLib.Competition.Internal.CLLW.BOneMinusInfinity
import ReactionDiffusionLib.Competition.Internal.Wave.DerivBounds
import ReactionDiffusionLib.Competition.Internal.Wave.WholeLineLimit
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A slow tail is not minimal

Note "`c_LLW < 2`", Proposition 3.9: if `c > c_L = 2√(1 − a)` and a monotone wave of speed `c`
has the slow tail `U'/U → −λ₋(c)`, then monotone waves exist for all speeds in
`(c − ε₀, c]`. Step 1 (the constants), the choice of `ε₀` in Step 2, and Step 4.

## Main statements

* `ReactionDiffusionLib.Competition.Internal.exists_slowShiftData`
* `ReactionDiffusionLib.Competition.Internal.slowShift_not_minimal`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal

open Set Filter Topology Real Wave

variable {d r a b c : ℝ} {U V : ℝ → ℝ}

/-- **Note, Proposition 3.9, Steps 1 and 2.** Under the hypotheses of the proposition there is
`ε₀ ∈ (0, c)` such that for every `ε ∈ (0, ε₀)` the data of Step 2 exist with this `ε`. -/
theorem exists_slowShiftData (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hc : 2 * √(1 - a) < c) (hw : IsLVTravelingWave d r a b c U V)
    (hU : Antitone U) (hV : Monotone V) (hUb : ∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ lvUStar a b)
    (hVb : ∀ ξ, lvVStar a b ≤ V ξ ∧ V ξ ≤ 1)
    (hslow : Tendsto (fun ξ ↦ deriv U ξ / U ξ) atTop
      (𝓝 (-((c - √(c ^ 2 - 4 * (1 - a))) / 2)))) :
    ∃ ε₀, 0 < ε₀ ∧ ε₀ < c ∧ ∀ ε, 0 < ε → ε < ε₀ →
      ∃ D : SlowShiftData d r a b c U V, D.ε = ε := by
  have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc
  obtain ⟨hus0, hus1, hvs0, hvs1, -⟩ := lvStar_bounds ha₀ ha₁ hb₀
  have hstrict := lvWave_deriv_strict_of_monotone hd hr ha₀ ha₁ hb₀ hw hU hV hUb hVb
  have hUpos := lvWave_U_pos ha₀ ha₁ hw hUb
  have hVstrict : StrictMono V := strictMono_of_deriv_pos fun z ↦ (hstrict z).2
  have hVpos : ∀ z, 0 < V z := fun z ↦
    lt_of_le_of_lt (hvs0.trans (hVb (z - 1)).1) (hVstrict (sub_one_lt z))
  have hdU : ∀ z, HasDerivAt U (deriv U z) z := fun z ↦
    ((hw.1.differentiable (by norm_num)) z).hasDerivAt
  have hddU : ∀ z, HasDerivAt (deriv U) (deriv (deriv U) z) z := fun z ↦
    ((((show ContDiff ℝ (1 + 1) U from hw.1).deriv').differentiable one_ne_zero) z).hasDerivAt
  have hdV : ∀ z, HasDerivAt V (deriv V z) z := fun z ↦
    ((hw.2.1.differentiable (by norm_num)) z).hasDerivAt
  have hddV : ∀ z, HasDerivAt (deriv V) (deriv (deriv V) z) z := fun z ↦
    ((((show ContDiff ℝ (1 + 1) V from hw.2.1).deriv').differentiable one_ne_zero) z).hasDerivAt
  -- Step 1: the bound `C_F` for the reactions and `M'` for the derivatives
  set CF := 2 + r * (1 + b) with hCFdef
  have hCF : ∀ y, |lvF₁ a (U y) (1 - V y)| ≤ CF ∧ |lvF₂ r b (U y) (1 - V y)| ≤ CF := by
    intro y
    have hU0 := (hUb y).1
    have hU1 := (hUb y).2.trans hus1
    have hV0 := hvs0.trans (hVb y).1
    have hV1 := (hVb y).2
    have hp0 : 0 ≤ V y * U y := mul_nonneg hV0 hU0
    have hp1 : V y * U y ≤ 1 := by nlinarith
    have hq0 : 0 ≤ V y * (1 - V y) := mul_nonneg hV0 (by linarith)
    have hq1 : V y * (1 - V y) ≤ 1 := by nlinarith
    have hu0 : 0 ≤ U y * (1 - U y) := mul_nonneg hU0 (by linarith)
    have hu1 : U y * (1 - U y) ≤ 1 := by nlinarith
    rw [lvF₁_one_sub, lvF₂_one_sub]
    have hrb : 0 ≤ r * b := mul_nonneg hr.le hb₀.le
    constructor
    · have e : U y * (1 - U y - a * V y) = U y * (1 - U y) - a * (V y * U y) := by ring
      have := mul_le_mul_of_nonneg_left hp1 ha₀.le
      have := mul_nonneg ha₀.le hp0
      rw [e, abs_le]; constructor <;> nlinarith
    · have e : r * V y * (1 - V y - b * U y) = r * (V y * (1 - V y)) - r * b * (V y * U y) := by
        ring
      have := mul_le_mul_of_nonneg_left hp1 hrb
      have := mul_nonneg hrb hp0
      have := mul_le_mul_of_nonneg_left hq1 hr.le
      have := mul_nonneg hr.le hq0
      rw [abs_neg, e, abs_le]; constructor <;> nlinarith
  have hCF0 : 0 < CF := by positivity
  set M' := CF / c with hM'def
  have hM'pos : 0 < M' := div_pos hCF0 hc0
  have hM' : ∀ y, |deriv U y| ≤ M' ∧ |deriv V y| ≤ M' := by
    intro y
    constructor
    · refine abs_le_div_of_bounded_Iic hc0 (β := y) (M := 1) (fun z _ ↦ hdU z)
        (fun z _ ↦ hddU z) (fun z _ ↦ ?_) (fun z _ ↦ ?_) y le_rfl
      · have h1 := hw.2.2.1 z
        have h2 := (hCF z).1
        rw [lvF₁_one_sub] at h2
        rw [show deriv (deriv U) z + c * deriv U z = -(U z * (1 - U z - a * V z)) by linarith,
          abs_neg]
        exact h2
      · exact abs_le.2 ⟨by linarith [(hUb z).1], by linarith [(hUb z).2]⟩
    · have h := abs_le_div_of_bounded_Iic (div_pos hc0 hd) (β := y) (M := 1) (F := CF / d)
        (fun z _ ↦ hdV z) (fun z _ ↦ hddV z) (fun z _ ↦ ?_) (fun z _ ↦ ?_) y le_rfl
      · rwa [div_div_div_cancel_right₀ hd.ne'] at h
      · have h1 := hw.2.2.2.1 z
        have h2 := (hCF z).2
        rw [lvF₂_one_sub, abs_neg] at h2
        rw [show deriv (deriv V) z + c / d * deriv V z =
            -(r * V z * (1 - V z - b * U z)) / d by field_simp; linarith, abs_div, abs_neg,
          abs_of_pos hd]
        exact div_le_div_of_nonneg_right h2 hd.le
      · exact abs_le.2 ⟨by linarith [hVpos z], by linarith [(hVb z).2]⟩
  -- Step 1 (i): the stability vector, `γ`, `K₂`, `R₀`
  obtain ⟨q₂, hq₂, hq1, -, hg₁, hg₂⟩ := exists_lvCoop_stability_vector hr ha₀ ha₁ hb₀
  obtain ⟨γ, hγ, R, hR⟩ := exists_lvCoopGrad_le_neg hw hg₁ hg₂
  set K₂ := 2 * M' / γ with hK₂def
  have hK₂ : 0 < K₂ := by positivity
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, b = 1 → ∀ y ≤ R₁,
      (1 - a) / 2 * V y ≤ U y - (1 - V y) ∧ deriv V y ≤ r * (1 - a) * K₂ / 2 * V y := by
    by_cases hb : b = 1
    · subst hb
      have hus : lvUStar a 1 = 1 := by simp [lvUStar]
      have hvs : lvVStar a 1 = 0 := by simp [lvVStar]
      obtain ⟨hk, -, hq⟩ := lvWave_bOne_tail_minus hd hr ha₀ ha₁ hc0 hw hU hV
        (fun ξ ↦ by rw [← hus]; exact hUb ξ)
        (fun ξ ↦ ⟨by rw [← hvs]; exact (hVb ξ).1, (hVb ξ).2⟩)
      have hη : 0 < r * (1 - a) * K₂ / 2 := by
        have : 0 < 1 - a := by linarith
        positivity
      obtain ⟨R₁, hR₁⟩ := eventually_atBot.1 ((hk.eventually (gt_mem_nhds hη)).and
        (hq.eventually (lt_mem_nhds (by linarith : (1 - a) / 2 < 1 - a))))
      refine ⟨R₁, fun _ y hy ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hR₁ y hy
      have hVy := hVpos y
      constructor
      · rw [lt_div_iff₀ hVy] at h2; linarith
      · rw [div_lt_iff₀ hVy] at h1; linarith
    · exact ⟨0, fun h ↦ absurd h hb⟩
  set R₀ := max (1 - R) (1 - R₁) with hR₀def
  have hR₀R : -R₀ + 1 ≤ R := by linarith [le_max_left (1 - R) (1 - R₁)]
  have hR₀R₁ : -R₀ + 1 ≤ R₁ := by linarith [le_max_right (1 - R) (1 - R₁)]
  -- Step 1 (ii): the tail
  have h1a : 0 ≤ 1 - a := by linarith
  have hdisc : 0 < c ^ 2 - 4 * (1 - a) := by
    have h0 := Real.sq_sqrt h1a
    nlinarith [Real.sqrt_nonneg (1 - a)]
  set s := √(c ^ 2 - 4 * (1 - a)) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 hdisc
  have hss : s ^ 2 = c ^ 2 - 4 * (1 - a) := Real.sq_sqrt hdisc.le
  have hsc : s < c := by nlinarith
  set lam := c / 2 with hlamdef
  set lam' := ((c - s) / 2 + lam) / 2 with hlam'def
  have hlam' : 0 < lam' := by rw [hlam'def, hlamdef]; linarith
  have hlam'lam : lam' < lam := by rw [hlam'def, hlamdef]; linarith
  have hlam : 0 < lam := by rw [hlamdef]; linarith
  have hP : lvCharPoly a c lam < 0 :=
    lvCharPoly_neg hdisc.le (by rw [hlamdef]; linarith) (by rw [hlamdef]; linarith)
  set p₀ := -lvCharPoly a c lam with hp₀def
  have hp₀ : 0 < p₀ := by linarith
  obtain ⟨hσb, hγ₀⟩ := slowShift_sigmaBar_gamma0_pos hlam' hlam'lam
  set σbar := min 1 ((lam / lam' - 1) / 2) with hσbardef
  set γ₀ := lam - lam' * (1 + σbar) with hγ₀def
  have hev1 : ∀ᶠ ξ in atTop, -lam' < deriv U ξ / U ξ :=
    hslow.eventually (lt_mem_nhds (by rw [hlam'def, hlamdef]; linarith))
  have hev2 : ∀ᶠ ξ in atTop, a * (1 - V ξ) < p₀ / 2 := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hw.2.2.2.2.2.2.2 |>.const_mul a
    rw [sub_self, mul_zero] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hev1.and hev2)
  set ξc := max X (-R₀ + 1) with hξcdef
  have htail : ∀ y ≥ ξc, -deriv U y ≤ lam' * U y ∧ a * (1 - V y) ≤ p₀ / 2 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hX y ((le_max_left _ _).trans hy)
    rw [lt_div_iff₀ (hUpos y)] at h1
    exact ⟨by linarith, h2.le⟩
  -- Step 1 (iii): the compact part
  set L := ξc + 2 + (ξc + R₀ + 3) with hLdef
  have hfc : Continuous fun y ↦ min (-deriv U y) (deriv V y) :=
    (hw.1.continuous_deriv (by norm_num)).neg.min (hw.2.1.continuous_deriv (by norm_num))
  have hIne : (Icc (-R₀ - 1) L).Nonempty :=
    nonempty_Icc.2 (by linarith [le_max_right X (-R₀ + 1)])
  obtain ⟨y₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn hIne hfc.continuousOn
  set m₀ := min (-deriv U y₀) (deriv V y₀) with hm₀def
  have hm₀ : 0 < m₀ := lt_min (neg_pos.2 (hstrict y₀).1) (hstrict y₀).2
  have hm₀I : ∀ y ∈ Icc (-R₀ - 1) L, m₀ ≤ -deriv U y ∧ m₀ ≤ deriv V y := fun y hy ↦
    ⟨(isMinOn_iff.1 hmin y hy).trans (min_le_left _ _),
      (isMinOn_iff.1 hmin y hy).trans (min_le_right _ _)⟩
  set CQ := |a * q₂ - 1| + |r * q₂ * (q₂ - b)| with hCQdef
  have hCQ₀ : 0 ≤ CQ := by positivity
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_bound_deriv_smoothTransition
  have hμ : 0 < min 1 d := lt_min one_pos hd
  have hmax : 0 ≤ max 1 q₂ := le_max_of_le_left zero_le_one
  set K₁ := (2 + 2 * c + (3 * CF + (1 + d + c) * Cχ * max 1 q₂ + CQ) / m₀) / min 1 d
    with hK₁def
  have hnum : 0 ≤ 2 + 2 * c + (3 * CF + (1 + d + c) * Cχ * max 1 q₂ + CQ) / m₀ := by
    have : 0 ≤ 1 + d + c := by linarith
    positivity
  have hK₀ : 0 ≤ K₁ := div_nonneg hnum hμ.le
  have hK₁ : 2 + 2 * c + (3 * CF + (1 + d + c) * Cχ * max 1 q₂ + CQ) / m₀ ≤ min 1 d * K₁ :=
    le_of_eq (by rw [hK₁def]; field_simp)
  -- Step 2: the constants `C_σ`, `m₁` and the choice of `ε₀`
  set E₁ := exp (K₁ * (ξc + R₀ + 2)) with hE₁def
  have hE₁ : 1 ≤ E₁ := one_le_exp (mul_nonneg hK₀ (by linarith [le_max_right X (-R₀ + 1)]))
  set Cσ := max ((1 + K₂) * E₁) (2 / c) with hCσdef
  have hCσ : 0 < Cσ := lt_of_lt_of_le (div_pos two_pos hc0) (le_max_right _ _)
  have heγ : exp (-γ₀) < 1 := by
    have := exp_lt_exp.2 (by linarith : -γ₀ < 0)
    rwa [exp_zero] at this
  set m₁ := r * b * V ξc * (1 - exp (-γ₀)) * U L with hm₁def
  have hm₁ : 0 < m₁ := by
    have := hVpos ξc
    have := hUpos L
    have : 0 < 1 - exp (-γ₀) := by linarith
    positivity
  set Amid := M' * (2 + 2 * c * Cσ + d * (Cσ + 2 / c)) + 3 * Cσ * CF with hAmiddef
  have hAmid : 0 < Amid := by positivity
  set ε₀ := min (c / 4) (min (σbar / Cσ) (min (1 / K₂) (min (γ / (2 * K₂ * (CQ + 1)))
    (min (p₀ / (2 * lam)) (min (c * (1 - exp (-γ₀)) / 2) (m₁ / Amid)))))) with hε₀def
  have hε₀ : 0 < ε₀ := by
    have : 0 < 1 - exp (-γ₀) := by linarith
    simp only [hε₀def, lt_min_iff]
    refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity⟩
  refine ⟨ε₀, hε₀, lt_of_le_of_lt (min_le_left _ _) (by linarith), fun ε hε hεε₀ ↦ ?_⟩
  have hεs := hεε₀.le
  simp only [hε₀def, le_min_iff] at hεs
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hεs
  have hρ : 0 < K₂ * ε := mul_pos hK₂ hε
  have hK₂γ : K₂ * γ = 2 * M' := by rw [hK₂def]; field_simp
  refine ⟨SlowShiftData.mk (ε := ε) (ρ := K₂ * ε) (R₀ := R₀) (ξc := ξc) (K₁ := K₁) (τ := 2 * ε / c)
    (q₂ := q₂) (lam := lam) (lam' := lam') (σbar := σbar) (p₀ := p₀) (γ := γ) (M' := M') (CQ := CQ)
    (CF := CF) (Cχ := Cχ) (m₀ := m₀) (m₁ := m₁) (L := L) (S := Cσ * ε) (hd := hd) (hr := hr)
    (ha₀ := ha₀) (ha₁ := ha₁) (hb₀ := hb₀) (hw := hw) (hUa := hU) (hVm := hV) (hUb := hUb)
    (hVb := hVb) (hε := hε) (hεc := by linarith) (hρ₀ := hρ) (hρ₁ := ?_) (hξc := le_max_right _ _)
    (hq₂ := hq₂) (hgrad := fun y hy ↦ hR y (hy.trans hR₀R)) (hγ := hγ) (hbone := ?_) (hM' := hM')
    (hCQ := ⟨(le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)),
      (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))⟩)
    (hCQ₀ := hCQ₀) (hA := ?_) (hCF := hCF) (hCχ := hCχ) (hm₀ := hm₀) (hm₀I := hm₀I) (hL := le_rfl)
    (hK₀ := hK₀) (hK₁ := hK₁) (hpk := ?_) (hτS := ?_) (hSσ := ?_) (hσbar := min_le_left _ _)
    (hτ₀ := by positivity) (hτ := ?_) (hcτ := by field_simp) (hlam' := hlam') (hγ₀ := hγ₀)
    (hτexp := ?_) (htail := htail) (hp₀ := by rw [hp₀def, neg_neg]) (hεlam := ?_) (hm₁ := le_rfl)
    (hmid := ?_), rfl⟩
  · -- `ρ ≤ 1`
    rw [le_div_iff₀ hK₂] at e3; linarith
  · -- the case `b = 1`
    intro hb
    refine ⟨hq1 hb.ge, fun y hy ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hR₁ hb y (hy.trans hR₀R₁)
    have hVy := hVpos y
    have h3 : 0 ≤ (1 - a) / 2 * V y := by positivity
    refine ⟨by linarith, ?_⟩
    have t1 := mul_le_mul_of_nonneg_left h2 hε.le
    have t2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ r * (K₂ * ε))
    have : ε * (r * (1 - a) * K₂ / 2 * V y) = r * (K₂ * ε) * ((1 - a) / 2 * V y) := by ring
    linarith
  · -- Step 3 (a): `εM' − ργ + ρ²C_Q ≤ 0`
    have h4 : 2 * K₂ * ε * CQ ≤ γ := by
      rw [le_div_iff₀ (by positivity)] at e4
      have : ε * (2 * K₂ * (CQ + 1)) = 2 * K₂ * ε * CQ + 2 * (K₂ * ε) := by ring
      linarith
    have h5 : (K₂ * ε) ^ 2 * CQ ≤ K₂ * ε * (γ / 2) := by
      have : (K₂ * ε) ^ 2 * CQ = K₂ * ε * (K₂ * ε * CQ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) hρ.le
    have : K₂ * ε * γ = 2 * M' * ε := by rw [← hK₂γ]; ring
    linarith
  · -- the peak of the stretching rate
    unfold slowShiftPeak
    rw [← hE₁def]
    have : (ε + K₂ * ε) * (E₁ - 1) ≤ (1 + K₂) * E₁ * ε := by
      have : (ε + K₂ * ε) * (E₁ - 1) = (1 + K₂) * E₁ * ε - (1 + K₂) * ε := by ring
      have : 0 ≤ (1 + K₂) * ε := by positivity
      linarith
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)
  · -- `τ ≤ S`
    have : 2 * ε / c = 2 / c * ε := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le
  · -- `S ≤ σ̄`
    rw [le_div_iff₀ hCσ] at e2; linarith
  · -- `τ ≤ 1/2`
    rw [div_le_iff₀ hc0]; linarith
  · -- `e^{−2γ₀} ≤ (1 − τ)²`
    have hτ1 : exp (-γ₀) ≤ 1 - 2 * ε / c := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hc0]; linarith
    have : exp (-γ₀ * 2) = exp (-γ₀) * exp (-γ₀) := by rw [← exp_add]; ring_nf
    rw [this, sq]
    exact mul_le_mul hτ1 hτ1 (exp_pos _).le ((exp_pos _).le.trans hτ1)
  · -- `ελ ≤ p₀/2`
    rw [le_div_iff₀ (by positivity)] at e5; linarith
  · -- the middle estimate
    rw [le_div_iff₀ hAmid] at e7
    have : M' * (2 * ε + 2 * c * (Cσ * ε) + d * (Cσ * ε + 2 * ε / c)) +
        3 * (Cσ * ε) * CF = ε * Amid := by rw [hAmiddef]; ring
    linarith

/-- **Note, Proposition 3.9 (a slow tail is not minimal).** Let `d, r > 0`, `0 < a < 1`,
`b > 0`, `c > 2√(1 − a)`, and let `(U, V)` be a traveling wave of speed `c` with `U`
nonincreasing, `V` nondecreasing, `0 ≤ U ≤ u⋆`, `v⋆ ≤ V ≤ 1` and the slow tail
`U'/U → −λ₋(c) = −(c − √(c² − 4(1 − a)))/2` at `+∞`. Then there is `ε₀ ∈ (0, c)` such that for
every `c' ∈ (c − ε₀, c]` there is a traveling wave of speed `c'` with the same monotonicity and
bounds. -/
theorem slowShift_not_minimal (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hc : 2 * √(1 - a) < c) (hw : IsLVTravelingWave d r a b c U V)
    (hU : Antitone U) (hV : Monotone V) (hUb : ∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ lvUStar a b)
    (hVb : ∀ ξ, lvVStar a b ≤ V ξ ∧ V ξ ≤ 1)
    (hslow : Tendsto (fun ξ ↦ deriv U ξ / U ξ) atTop
      (𝓝 (-((c - √(c ^ 2 - 4 * (1 - a))) / 2)))) :
    ∃ ε₀, 0 < ε₀ ∧ ε₀ < c ∧ ∀ c', c - ε₀ < c' → c' ≤ c →
      ∃ U' V' : ℝ → ℝ, IsLVTravelingWave d r a b c' U' V' ∧ Antitone U' ∧ Monotone V' ∧
        (∀ ξ, 0 ≤ U' ξ ∧ U' ξ ≤ lvUStar a b) ∧ (∀ ξ, lvVStar a b ≤ V' ξ ∧ V' ξ ≤ 1) := by
  obtain ⟨ε₀, hε₀, hε₀c, hD⟩ :=
    exists_slowShiftData hd hr ha₀ ha₁ hb₀ hc hw hU hV hUb hVb hslow
  refine ⟨ε₀, hε₀, hε₀c, fun c' hc' hc'c ↦ ?_⟩
  rcases eq_or_lt_of_le hc'c with h | h
  · subst h; exact ⟨U, V, hw, hU, hV, hUb, hVb⟩
  obtain ⟨D, hDε⟩ := hD (c - c') (by linarith) (by linarith)
  have hB := D.isLVKinkUpperFunction
  rw [hDε, sub_sub_cancel] at hB
  obtain ⟨U', V', hw', hU', hV', hUb', hVb', -⟩ :=
    exists_monotone_lvWave_of_kinkUpper hd hr ha₀ ha₁ hb₀ (by linarith) hB
  exact ⟨U', V', hw', hU', hV', hUb', hVb'⟩

end ReactionDiffusionLib.Competition.Internal

end
