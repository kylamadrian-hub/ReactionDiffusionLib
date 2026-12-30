/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAStrongCore
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.LlwSpeeds3
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAStrongExp
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAA2Speed
import ReactionDiffusionLib.LVTravelingWaves.LVWaveSpeedTailBounds
import ReactionDiffusionLib.Competition.ExistsMinimalLVWaveSpeed
import ReactionDiffusionLib.Competition.Internal.CLLW.BOneMinusInfinity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lemma A.2 of part III, strong competition, without tail information on the wave

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Lemma A.2 (used in Lemma 3.12) when
`a₂₃ ≥ 1 − a₂₁`, including the borderline `a₂₃ = 1 − a₂₁`. The wave input is any strictly
monotone wave of the standard system `(1/d₃, (1 − a₂₁)/r₃, a₃₂(1 − a₂₁), a₂₃/(1 − a₂₁))` at a
speed between `M` and `c₀` (minimal-speed theorem); the slow tail is supplied by the term
`ηe^{−λξ}` of the pair `exists_expPair`, with `λ` the smaller root at `M`. In the borderline case
`b = 1`, the order `1 − U ≤ V` behind comes from `(U − (1 − V))/V → 1 − a` at `−∞`
(`Competition.Internal.lvWave_bOne_tail_minus`).

With `R = r₃(1 − a₃₂(1 − a₂₁))` and `λ(c)` the smaller root of `d₃λ² − cλ + R`: for every `c`
above a speed of a nonnegative wave of (1.11) with `λ(c)(ĉ − c) < μ`, `μ > 0`, there is
`T₀ ≥ 0` such that, for `T ≥ T₀`, `u₃(t, ĉt) ≤ e^{−μt}` and `u₂(t, ĉt) ≥ 1 − a₂₁` (`t ≥ T`)
imply `u₃ → 0` uniformly on `[ct, ĉt]` (`tendsto_u₃_zero_aa2_ge'`).

## Main statements

* `LiuLiuLam.Internal.ThmAStrong.tendsto_u₃_zero_aa2_ge'`
-/

public section

namespace LiuLiuLam.Internal.ThmAStrong

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  LiuLiuLam.III LiuLiuLam.Internal.ThmAA2

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {u₀ : Fin 3 → ℝ → ℝ}
  {u : Fin 3 → ℝ → ℝ → ℝ}

/-- `1 − U ≤ V` on a left half-line, for a strictly monotone wave with `b = 1`. -/
theorem key_of_bOne {d r a c : ℝ} {U V : ℝ → ℝ} (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a)
    (ha₁ : a < 1) (hc : 0 < c) (hw : IsLVTravelingWave d r a 1 c U V)
    (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) :
    ∃ ξk, ∀ ξ, ξ ≤ ξk → 1 - U ξ ≤ V ξ := by
  obtain ⟨hUs, hVs, hbU, hbV⟩ := LV.lvWave_bounds hw hmono
  have hus : lvUStar a 1 = 1 := by simp [lvUStar]
  have hvs : lvVStar a 1 = 0 := by simp [lvVStar]
  obtain ⟨-, -, h3⟩ := Internal.lvWave_bOne_tail_minus hd hr ha₀ ha₁ hc hw hUs.antitone
    hVs.monotone (fun ξ => ⟨(hbU ξ).1.le, (hus ▸ (hbU ξ).2).le⟩)
    (fun ξ => ⟨(hvs ▸ (hbV ξ).1).le, (hbV ξ).2.le⟩)
  obtain ⟨ξk, hk⟩ := eventually_atBot.1 (h3.eventually (lt_mem_nhds (show (0 : ℝ) < 1 - a by
    linarith)))
  refine ⟨ξk, fun ξ hξ => ?_⟩
  have h := hk ξ hξ
  have hV := hvs ▸ (hbV ξ).1
  rw [lt_div_iff₀ hV, zero_mul] at h
  linarith

/-- **Lemma A.2 of part III, strong competition, at fixed speeds.** -/
theorem tendsto_u₃_zero_aa2_ge'_aux (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₂₁ : 0 ≤ a₂₁)
    (ha₂₁₁ : a₂₁ < 1) (hb₁ : 1 - a₂₁ ≤ a₂₃) (ha₃₁ : 0 ≤ a₃₁) (ha₃₂ : 0 < a₃₂)
    (ha₃₂₁ : a₃₂ < 1)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    {c₁ M c₀ c ĉ μ lM : ℝ} (hc₁ : c₁ ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂) (hc₁₀ : c₁ < c₀)
    (hM : M < c₀) (hc₀c : c₀ < c) (hĉ : 0 ≤ ĉ) (hc₀0 : 0 < c₀)
    (hlM0 : 0 < lM) (hlM : d₃ * lM ^ 2 - M * lM + r₃ * (1 - a₃₂ * (1 - a₂₁)) = 0)
    (hμ0 : 0 < μ) (hμ : lM * (ĉ - c₀) < μ) :
    ∃ T₀ ≥ 0, ∀ T ≥ T₀,
      (∀ t ≥ T, u 2 t (ĉ * t) ≤ exp (-(μ * t)) ∧ 1 - a₂₁ ≤ u 1 t (ĉ * t)) →
      ∀ ε' > 0, ∃ T' : ℝ, ∀ t ≥ T', ∀ x, c * t ≤ x → x ≤ ĉ * t → u 2 t x ≤ ε' := by
  have hκ : 0 < 1 - a₂₁ := by linarith
  have ha₂₃ : 0 < a₂₃ := by linarith
  obtain ⟨α, hα, hαd⟩ : ∃ α : ℝ, 0 < α ∧ d₃ * α ^ 2 = r₃ :=
    ⟨Real.sqrt (r₃ / d₃), Real.sqrt_pos.2 (div_pos hr₃ hd₃), by
      rw [Real.sq_sqrt (div_pos hr₃ hd₃).le]; field_simp⟩
  have hσ : 0 < d₃ * α := mul_pos hd₃ hα
  have ha₀ : 0 < a₃₂ * (1 - a₂₁) := mul_pos ha₃₂ hκ
  have ha₁ : a₃₂ * (1 - a₂₁) < 1 := by
    have : a₃₂ * (1 - a₂₁) ≤ a₃₂ := mul_le_of_le_one_right ha₃₂.le (by linarith)
    linarith
  have hb₁' : 1 ≤ a₂₃ / (1 - a₂₁) := by rw [le_div_iff₀ hκ]; linarith
  have hb₀ : 0 < a₂₃ / (1 - a₂₁) := by linarith
  have hdstd : 0 < 1 / d₃ := by positivity
  have hrstd : 0 < (1 - a₂₁) / r₃ := div_pos hκ hr₃
  obtain ⟨U₁, V₁, hW₁, hn₁⟩ := std_wave_of_llwSpeeds3 hd₃ hκ hα hαd hc₁
  -- a strictly monotone wave at a speed `c_w ∈ (M, c₀)` (standard units)
  obtain ⟨cS, -, -, hex, hmin⟩ := exists_minimal_lvWave_speed hdstd hrstd ha₀ ha₁ hb₀
  have hcS := hmin _ U₁ V₁ hW₁ hn₁
  set Ms := M / (d₃ * α) with hMs
  set cs := c₀ / (d₃ * α) with hcs
  have hMcs : Ms < cs := div_lt_div_of_pos_right hM hσ
  have hcScs : cS < cs := lt_of_le_of_lt hcS (div_lt_div_of_pos_right hc₁₀ hσ)
  set cw := (max cS Ms + cs) / 2 with hcw
  have hcwM : Ms < cw := by rw [hcw]; linarith [le_max_right cS Ms, max_lt hcScs hMcs]
  have hcwcs : cw < cs := by rw [hcw]; linarith [max_lt hcScs hMcs]
  have hcwS : cS ≤ cw := by rw [hcw]; linarith [le_max_left cS Ms, max_lt hcScs hMcs]
  obtain ⟨U, V, hW, -, hmono⟩ := hex cw hcwS
  have hcs0 : 0 < cs := div_pos hc₀0 hσ
  have hcw0 : 0 < cw := by
    have := LV.lvWave_two_sqrt_le_speed (d := 1 / d₃) (r := (1 - a₂₁) / r₃) ha₁ hW hmono
    have : 0 < 2 * Real.sqrt (1 - a₃₂ * (1 - a₂₁)) := by
      have := Real.sqrt_pos.2 (show 0 < 1 - a₃₂ * (1 - a₂₁) by linarith); positivity
    linarith
  -- the rate `λ = λ_M/α`, a root at `M` (standard units)
  set lam := lM / α with hlamd
  have hlam0 : 0 < lam := div_pos hlM0 hα
  have hroot : lam ^ 2 - Ms * lam + (1 - a₃₂ * (1 - a₂₁)) = 0 := by
    have e : (lM / α) ^ 2 - M / (d₃ * α) * (lM / α) + (1 - a₃₂ * (1 - a₂₁)) =
        (d₃ * lM ^ 2 - M * lM + r₃ * (1 - a₃₂ * (1 - a₂₁))) / (d₃ * α ^ 2) := by
      rw [hαd]; field_simp; rw [← hαd]; ring
    rw [hlamd, hMs, e, hlM, zero_div]
  have hδ : lam ^ 2 - cs * lam + (1 - a₃₂ * (1 - a₂₁)) < 0 := by
    have : 0 < (cs - Ms) * lam := mul_pos (by linarith) hlam0
    linarith
  have hkey : a₂₃ / (1 - a₂₁) = 1 → ∃ ξk, ∀ ξ, ξ ≤ ξk → 1 - U ξ ≤ V ξ := by
    intro hb
    rw [hb] at hW
    exact key_of_bOne hdstd hrstd ha₀ ha₁ hcw0 hW hmono
  obtain ⟨p, θ, η, hp, -, hθ, hη, hA, hB⟩ :=
    exists_expPair hrstd ha₀ ha₁ hb₁' hW hmono hcw0 hcwcs hlam0 hδ hkey
  -- the profiles
  have hus : lvUStar (a₃₂ * (1 - a₂₁)) (a₂₃ / (1 - a₂₁)) = 1 := by simp [lvUStar, hb₁']
  have hvs : lvVStar (a₃₂ * (1 - a₂₁)) (a₂₃ / (1 - a₂₁)) = 0 := by simp [lvVStar, hb₁']
  obtain ⟨hUsa, -, hbU, hbV⟩ := LV.lvWave_bounds hW hmono
  obtain ⟨hU1, hU2⟩ := ReactionDiffusionLib.ODE.hasDerivAt_of_contDiff_two hW.1
  have hE1 : ∀ ξ, HasDerivAt (fun y => exp (-(lam * y))) (-lam * exp (-(lam * ξ))) ξ := by
    intro ξ
    have h : HasDerivAt (fun y => -(lam * y)) (-lam) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (-lam)
    exact h.exp.congr_deriv (by ring)
  have hE2 : ∀ ξ, HasDerivAt (fun y => -lam * exp (-(lam * y)))
      (lam ^ 2 * exp (-(lam * ξ))) ξ := by
    intro ξ
    convert (hE1 ξ).const_mul (-lam) using 1; ring
  have hdP : deriv (fun ξ => (1 + θ) * U ξ + η * exp (-(lam * ξ))) =
      fun ξ => (1 + θ) * deriv U ξ + η * (-lam * exp (-(lam * ξ))) :=
    funext fun ξ => (((hU1 ξ).const_mul (1 + θ)).add ((hE1 ξ).const_mul η)).deriv
  have hddP : deriv (deriv (fun ξ => (1 + θ) * U ξ + η * exp (-(lam * ξ)))) =
      fun ξ => (1 + θ) * deriv (deriv U) ξ + η * (lam ^ 2 * exp (-(lam * ξ))) := by
    rw [hdP]
    exact funext fun ξ => (((hU2 ξ).const_mul (1 + θ)).add ((hE2 ξ).const_mul η)).deriv
  have hUbot : Tendsto U atBot (𝓝 1) := hus ▸ hW.2.2.2.2.1
  have hVbot : Tendsto V atBot (𝓝 0) := hvs ▸ hW.2.2.2.2.2.1
  obtain ⟨ξL, hξL⟩ := eventually_atBot.1
    ((hUbot.eventually (lt_mem_nhds (show 1 / (1 + θ) < 1 by
      rw [div_lt_one (by linarith)]; linarith))).and (hVbot.eventually (gt_mem_nhds hp)))
  have hEt : Tendsto (fun ξ => exp (-(lam * ξ))) atTop (𝓝 0) := by
    have : Tendsto (fun ξ => -(lam * ξ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlam0)
    exact tendsto_exp_atBot.comp this
  have hPtop : Tendsto (fun ξ => (1 + θ) * U ξ + η * exp (-(lam * ξ))) atTop (𝓝 0) := by
    simpa using (hW.2.2.2.2.2.2.1.const_mul (1 + θ)).add (hEt.const_mul η)
  have hcore := aa2_core_pos hd₃ hr₃ ha₂₁ ha₂₁₁ ha₂₃.le ha₃₁ ha₃₂.le hmem hsol
    (d := 1 / d₃) (r := (1 - a₂₁) / r₃) (a := a₃₂ * (1 - a₂₁)) (b := a₂₃ / (1 - a₂₁))
    (by field_simp) (by field_simp) rfl (by field_simp)
    (P := fun ξ => (1 + θ) * U ξ + η * exp (-(lam * ξ))) (Q := fun ξ => V ξ - p)
    ((contDiff_const.mul hW.1).add (contDiff_const.mul
      ((contDiff_const.mul contDiff_id).neg.exp))) (hW.2.1.sub contDiff_const)
    (c' := c₀ / (d₃ * α))
    (fun ξ => by have := (hbU ξ).1; positivity) (fun ξ => by linarith [(hbV ξ).2])
    (fun ξ => by rw [hddP, hdP]; exact hA ξ)
    (fun ξ hξ => by
      have e : deriv (fun ξ => V ξ - p) = deriv V := funext fun ξ => deriv_sub_const p
      rw [e]; exact hB ξ (by linarith))
    (fun x y h => add_le_add (mul_le_mul_of_nonneg_left (hUsa.antitone h) (by linarith))
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left h hlam0.le))) hη.le))
    hPtop (ξL := ξL)
    (fun ξ hξ => by
      obtain ⟨h1, h2⟩ := hξL ξ hξ
      refine ⟨?_, by linarith⟩
      rw [div_lt_iff₀ (by linarith)] at h1
      have : 0 ≤ η * exp (-(lam * ξ)) := by positivity
      linarith)
    hlam0 hη (ξs := 0) (fun ξ _ => by
      have := (hbU ξ).1
      have : 0 ≤ (1 + θ) * U ξ := by positivity
      linarith)
    hα hαd (c₀ := c₀) (by rw [← hαd]; field_simp) hc₀c (cL := 0) hc₀0 hĉ hμ0
    (by rw [hlamd, mul_div_cancel₀ _ hα.ne']; linarith)
  exact hcore

/-- **Lemma A.2 of part III, strong competition** (see the module docstring). -/
theorem tendsto_u₃_zero_aa2_ge' (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₂₁ : 0 ≤ a₂₁)
    (ha₂₁₁ : a₂₁ < 1) (hb₁ : 1 - a₂₁ ≤ a₂₃) (ha₃₁ : 0 ≤ a₃₁) (ha₃₂ : 0 < a₃₂)
    (ha₃₂₁ : a₃₂ < 1)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    {c ĉ μ : ℝ} (hc : ∃ c₁ ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c₁ < c) (hĉ : 0 ≤ ĉ)
    (hμ0 : 0 < μ)
    (hμ : (c - Real.sqrt (c ^ 2 - 4 * d₃ * (r₃ * (1 - a₃₂ * (1 - a₂₁))))) / (2 * d₃) *
      (ĉ - c) < μ) :
    ∃ T₀ ≥ 0, ∀ T ≥ T₀,
      (∀ t ≥ T, u 2 t (ĉ * t) ≤ exp (-(μ * t)) ∧ 1 - a₂₁ ≤ u 1 t (ĉ * t)) →
      ∀ ε' > 0, ∃ T' : ℝ, ∀ t ≥ T', ∀ x, c * t ≤ x → x ≤ ĉ * t → u 2 t x ≤ ε' := by
  obtain ⟨c₁, hc₁, hc₁c⟩ := hc
  have hκ : 0 < 1 - a₂₁ := by linarith
  have ha₁ : a₃₂ * (1 - a₂₁) < 1 := by
    have : a₃₂ * (1 - a₂₁) ≤ a₃₂ := mul_le_of_le_one_right ha₃₂.le (by linarith)
    linarith
  obtain ⟨hc₁0, hc₁2⟩ := llwSpeeds3_sq_ge hd₃ hr₃ ha₂₁₁ (by linarith) ha₃₂ ha₁ hc₁
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = r₃ * (1 - a₃₂ * (1 - a₂₁)) := ⟨_, rfl⟩
  rw [← hR] at hμ hc₁2
  have hR0 : 0 < R := by rw [hR]; exact mul_pos hr₃ (by linarith)
  have hc0 : 0 < c := hc₁0.trans hc₁c
  have hc2 : 4 * d₃ * R < c ^ 2 := by nlinarith
  have hcont : Continuous fun M : ℝ =>
      (M - Real.sqrt (M ^ 2 - 4 * d₃ * R)) / (2 * d₃) * (ĉ - M) := by
    fun_prop
  have hev : ∀ᶠ M in 𝓝 c, (M - Real.sqrt (M ^ 2 - 4 * d₃ * R)) / (2 * d₃) * (ĉ - M) < μ ∧
      4 * d₃ * R < M ^ 2 ∧ c₁ < M ∧ 0 < M := by
    have h1 := (hcont.tendsto c).eventually (gt_mem_nhds hμ)
    have h2 : ∀ᶠ M in 𝓝 c, 4 * d₃ * R < M ^ 2 :=
      ((continuous_pow 2).tendsto c).eventually (lt_mem_nhds hc2)
    exact h1.and (h2.and ((lt_mem_nhds hc₁c).and (lt_mem_nhds hc0)))
  obtain ⟨M, ⟨hMμ, hM2, hMc₁, hM0⟩, hMc⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio c))).exists
  have hMc' : M < c := hMc
  set s := Real.sqrt (M ^ 2 - 4 * d₃ * R) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = M ^ 2 - 4 * d₃ * R := Real.sq_sqrt (by linarith)
  have hsM : s < M := by
    have := mul_pos (mul_pos (four_pos : (0 : ℝ) < 4) hd₃) hR0
    exact (Real.sqrt_lt' hM0).2 (by linarith)
  have hL0 : 0 < (M - s) / (2 * d₃) := div_pos (by linarith) (by positivity)
  refine tendsto_u₃_zero_aa2_ge'_aux hd₃ hr₃ ha₂₁ ha₂₁₁ hb₁ ha₃₁ ha₃₂ ha₃₂₁ hmem hsol hc₁
    (M := M) (c₀ := (M + c) / 2) (lM := (M - s) / (2 * d₃)) (by linarith) (by linarith)
    (by linarith) hĉ (by linarith) hL0 ?_ hμ0 ?_
  · rw [← hR]
    field_simp
    linear_combination hs2
  · have : (M - s) / (2 * d₃) * (ĉ - (M + c) / 2) ≤ (M - s) / (2 * d₃) * (ĉ - M) :=
      mul_le_mul_of_nonneg_left (by linarith) hL0.le
    linarith

end LiuLiuLam.Internal.ThmAStrong

end
