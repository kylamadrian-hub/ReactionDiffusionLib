/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.FasterWaveAssemblyLemmas

/-!
# Faster waves: a wave from a supersolution

`hasMonotoneLVWave_of_kinkSuper`: given a supersolution `(Ū, W̄)` of the cooperative system with
coefficient `β`, with values in `[0, 2] × [0, 1]`, nonincreasing, `η min(1, e^{−λξ}) ≤ Ū ≤ Ce^{−λξ}`
(`ξ ≥ 0`), `W̄ → 0` at `+∞`, and `W̄ ≤ 1 − ε` when `β < 1`, there is a wave
`IsLVTravelingWave d r a β c U V` with `U` nonincreasing, `V` nondecreasing, and
`κ e^{−λξ} ≤ U ≤ C e^{−λξ}` on a right half-line.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

/-- **A wave from a supersolution.** -/
theorem hasMonotoneLVWave_of_kinkSuper {d r a β c lam Lam η : ℝ} {Ub Wb : ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r)
    (ha0 : 0 < a) (ha1 : a < 1) (hβ0 : 0 < β) (hsum : lam + Lam = c)
    (hprod : lam * Lam = 1 - a) (hlam : 0 < lam) (hLam : lam < Lam) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hUb : IsKinkSuper 1 c (fun x => lvF₁ a (Ub x) (Wb x)) Ub)
    (hWb : IsKinkSuper d c (fun x => lvF₂ r β (Ub x) (Wb x)) Wb)
    (hUa : Antitone Ub) (hWa : Antitone Wb)
    (hbd : ∀ x, 0 ≤ Ub x ∧ Ub x ≤ 2 ∧ 0 ≤ Wb x ∧ Wb x ≤ 1)
    (hlow : ∀ x, η * min 1 (Real.exp (-(lam * x))) ≤ Ub x)
    (hdec : ∃ C, ∀ x, 0 ≤ x → Ub x ≤ C * Real.exp (-(lam * x)))
    (hWt : Tendsto Wb atTop (𝓝 0)) (hleft : β < 1 → ∃ ε, 0 < ε ∧ ∀ x, Wb x ≤ 1 - ε) :
    ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a β c U V ∧ Antitone U ∧ Monotone V ∧
      (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ ∧ V ξ ≤ 1) ∧
      ∃ κ C ξs : ℝ, 0 < κ ∧ ∀ ξ, ξs ≤ ξ →
        κ * Real.exp (-(lam * ξ)) ≤ U ξ ∧ U ξ ≤ C * Real.exp (-(lam * ξ)) := by
  -- the lower solution
  obtain ⟨ε, M, hε, hM, hsub⟩ : ∃ ε M : ℝ, 0 < ε ∧ 1 ≤ M ∧
      IsKinkSub 1 c (fun ξ => lvF₁ a (lowerU η lam ε M ξ) 0) (lowerU η lam ε M) := by
    refine ⟨_, _, div_pos (lt_min hlam (by linarith)) two_pos, le_max_left _ _,
      fasterWave_lowerU_isKinkSub hsum hprod hlam hLam hη0 hη1⟩
  obtain ⟨hl0, hlle, hllow⟩ := lowerU_bounds hη0 hlam hε hM
  -- the operator
  obtain ⟨ρ1m, ρ1p, h1m, h1p, hr1m, hr1p⟩ := exists_char_roots one_pos (by norm_num : (0 : ℝ) < 5) c
  obtain ⟨ρ2m, ρ2p, h2m, h2p, hr2m, hr2p⟩ :=
    exists_char_roots hd (by positivity : (0 : ℝ) < r * (2 * β + 2) + 1) c
  obtain ⟨U, W, U', U'', W', W'', hUa', hWa', hbet, hU1, hU2, hW1, hW2, he1, he2⟩ :=
    monotone_iteration (F₁ := lvF₁ a) (F₂ := lvF₂ r β) (lo₁ := 0) (hi₁ := 2) (lo₂ := 0)
      (hi₂ := 1) (Ul := lowerU η lam ε M) (Wl := fun _ => 0) one_pos hd (by norm_num)
      (by positivity) h1m h1p h2m h2p hr1m hr1p hr2m hr2p (continuous_lvF₁ a)
      (continuous_lvF₂ r β) (lvF₁_add_mul_monotone ha0.le ha1.le)
          (lvF₂_add_mul_monotone hr.le hβ0.le) hUb hWb hsub
      (fasterWave_lowerW_isKinkSub hr.le hβ0.le hl0)
      (fun x => ⟨(hlle x).trans (hlow x), (hbd x).2.2.1⟩)
      (fun x => ⟨hl0 x, (hbd x).2.1, le_rfl, (hbd x).2.2.2⟩) hUa hWa
  have hUbd : ∀ x, 0 ≤ U x ∧ U x ≤ 2 := fun x =>
    ⟨(hl0 x).trans (hbet x).1, (hbet x).2.1.trans (hbd x).2.1⟩
  have hWbd : ∀ x, 0 ≤ W x ∧ W x ≤ 1 := fun x =>
    ⟨(hbet x).2.2.1, (hbet x).2.2.2.trans (hbd x).2.2.2⟩
  obtain ⟨Lm₁, Lm₂, Lp₁, Lp₂, tUb, tWb, tUt, tWt, hF1, hF2, -, -⟩ :=
    wave_limits one_pos hd (continuous_lvF₁ a) (continuous_lvF₂ r β) hU1 hU2 hW1 hW2 he1 he2
      hUa' hWa' hUbd hWbd
  obtain ⟨C, hC⟩ := hdec
  -- the limits at `+∞`
  have hUtop : Tendsto U atTop (𝓝 0) := by
    have hup : Tendsto (fun x => C * Real.exp (-(lam * x))) atTop (𝓝 0) := by
      simpa using (tendsto_expNeg_atTop hlam).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun x => (hUbd x).1) ?_
    filter_upwards [eventually_ge_atTop 0] with x hx using (hbet x).2.1.trans (hC x hx)
  have hWtop : Tendsto W atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWt (fun x => (hWbd x).1)
      (fun x => (hbet x).2.2.2)
  -- the limits at `−∞`
  set x₀ := Real.log (2 * M) / ε
  have hLm₁ : 0 < Lm₁ := by
    have h1 := hllow x₀ le_rfl
    have h2 := (hbet x₀).1
    have h3 := hUa'.ge_of_tendsto tUb x₀
    have := mul_pos (half_pos hη0) (Real.exp_pos (-(lam * x₀)))
    linarith
  have hLm₂ : Lm₂ ≤ 1 := le_of_tendsto' tWb fun x => (hWbd x).2
  have hleft' : β < 1 → Lm₂ < 1 := fun hβ => by
    obtain ⟨ε', hε', hW⟩ := hleft hβ
    have := le_of_tendsto' tWb fun x => (hbet x).2.2.2.trans (hW x)
    linarith
  obtain ⟨hL1, hL2⟩ := eq_lvStar_of_reaction_eq_zero ha0 ha1 hr hLm₁ hLm₂ hF1 hF2 hleft'
  refine ⟨U, fun x => 1 - W x, isLVTravelingWave_of_coop hd hU1 hU2 hW1 hW2 he1 he2 (hL1 ▸ tUb)
      (by rw [← hL2]; simpa using tWb) hUtop hWtop, hUa',
    fun x y h => by linarith [hWa' h], fun ξ => ⟨(hUbd ξ).1, by linarith [(hWbd ξ).2],
      by linarith [(hWbd ξ).1]⟩, η / 2, C, max x₀ 0, half_pos hη0, fun ξ hξ => ?_⟩
  exact ⟨(hllow ξ ((le_max_left _ _).trans hξ)).trans (hbet ξ).1,
    (hbet ξ).2.1.trans (hC ξ ((le_max_right _ _).trans hξ))⟩

end ReactionDiffusionLib.LV

end
