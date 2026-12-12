/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.MonotoneIterationWaves
public import ReactionDiffusionLib.Foundations.LinearODETools.MonotoneWaveLimits
public import ReactionDiffusionLib.Foundations.LinearODETools.WavePositivitySpeedBound
public import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest
public import ReactionDiffusionLib.Foundations.LinearODETools.GlueKinkSuperSub
public import ReactionDiffusionLib.KPPTravelingWaves.TravelingWaveDefs

/-!
# KPP travelling waves from an ordered pair of kink sub/supersolutions

For `Φ'' + cΦ' + Φ(ν − Φ) = 0`, an antitone upper solution `Φ̄ → 0` at `+∞` and a lower solution
`0 ≤ Φ̲ ≤ Φ̄ ≤ ν`, positive somewhere, give a wave in the sense of
`IsKPPTravelingWave ν c` that is strictly decreasing, lies in `(0, ν)` and between `Φ̲` and `Φ̄`
(`kpp_wave_of_bounds`). The construction is the monotone iteration `monotone_iteration` for
two-component wave systems, used with a second, identically zero, component.
-/

public section

namespace ReactionDiffusionLib.KPP

open Set Filter Topology Real ReactionDiffusionLib.ODE

/-- The negative and positive roots of `ρ² + cρ − σ = 0` for `σ > 0`. -/
theorem roots_of_pos {c σ : ℝ} (hσ : 0 < σ) :
    ∃ ρm ρp : ℝ, ρm < 0 ∧ 0 < ρp ∧ 1 * ρm ^ 2 + c * ρm - σ = 0 ∧ 1 * ρp ^ 2 + c * ρp - σ = 0 := by
  set s := Real.sqrt (c ^ 2 + 4 * σ)
  have hs2 : s ^ 2 = c ^ 2 + 4 * σ := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsc : |c| < s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine ⟨(-c - s) / 2, (-c + s) / 2, ?_, ?_, ?_, ?_⟩
  · have := neg_abs_le c; linarith
  · have := le_abs_self c; linarith
  · nlinarith
  · nlinarith

/-- **KPP wave from ordered kink sub/supersolutions.** -/
theorem kpp_wave_of_bounds {ν c : ℝ} (hν : 0 < ν) {Ub Ul : ℝ → ℝ}
    (hUb : IsKinkSuper 1 c (fun x => Ub x * (ν - Ub x)) Ub)
    (hUl : IsKinkSub 1 c (fun x => Ul x * (ν - Ul x)) Ul)
    (hord : ∀ x, Ul x ≤ Ub x) (hbox : ∀ x, 0 ≤ Ul x ∧ Ub x ≤ ν) (hanti : Antitone Ub)
    (hpos : ∃ x, 0 < Ul x) (hUb0 : Tendsto Ub atTop (𝓝 0)) :
    ∃ Φ : ℝ → ℝ, IsKPPTravelingWave ν c Φ ∧ (∀ x, deriv Φ x < 0) ∧
      (∀ x, 0 < Φ x ∧ Φ x < ν) ∧ ∀ x, Ul x ≤ Φ x ∧ Φ x ≤ Ub x := by
  set σ := ν + 1
  have hσ : 0 < σ := by positivity
  obtain ⟨ρm, ρp, hm, hp, hrm, hrp⟩ := roots_of_pos (c := c) hσ
  set F₁ : ℝ → ℝ → ℝ := fun u _ => u * (ν - u)
  set F₂ : ℝ → ℝ → ℝ := fun _ _ => 0
  have hF₁ : Continuous (Function.uncurry F₁) := by
    simp only [F₁]; fun_prop
  have hF₂ : Continuous (Function.uncurry F₂) := continuous_const
  have hH₁ : ∀ u u' w w', 0 ≤ u → u ≤ u' → u' ≤ ν → (0 : ℝ) ≤ w → w ≤ w' → w' ≤ 0 →
      σ * u + F₁ u w ≤ σ * u' + F₁ u' w' := by
    intro u u' w w' h0 h1 h2 _ _ _
    simp only [F₁, σ]; nlinarith
  have hH₂ : ∀ u u' w w', 0 ≤ u → u ≤ u' → u' ≤ ν → (0 : ℝ) ≤ w → w ≤ w' → w' ≤ 0 →
      σ * w + F₂ u w ≤ σ * w' + F₂ u' w' := by
    intro u u' w w' _ _ _ _ h _
    simp only [F₂]; nlinarith
  have hzS : IsKinkSuper 1 c (fun x => F₂ (Ub x) ((fun _ : ℝ => (0 : ℝ)) x))
      (fun _ : ℝ => (0 : ℝ)) :=
    isKinkSuper_smooth (g' := fun _ => 0) (g'' := fun _ => 0)
      (fun x => hasDerivAt_const x 0) (fun x => hasDerivAt_const x 0) fun x => by simp [F₂]
  have hzL : IsKinkSub 1 c (fun x => F₂ (Ul x) ((fun _ : ℝ => (0 : ℝ)) x))
      (fun _ : ℝ => (0 : ℝ)) :=
    isKinkSub_smooth (g' := fun _ => 0) (g'' := fun _ => 0)
      (fun x => hasDerivAt_const x 0) (fun x => hasDerivAt_const x 0) fun x => by simp [F₂]
  obtain ⟨U, W, U', U'', W', W'', haU, haW, hbd, hU, hU', hW, hW', he₁, he₂⟩ :=
    monotone_iteration (D₁ := 1) (D₂ := 1) (c := c) one_pos one_pos hσ hσ hm hp hm hp hrm hrp
      hrm hrp hF₁ hF₂ hH₁ hH₂ (Ub := Ub) (Wb := fun _ => 0) (Ul := Ul) (Wl := fun _ => 0)
      hUb hzS hUl hzL (fun x => ⟨hord x, le_rfl⟩)
      (fun x => ⟨(hbox x).1, (hbox x).2, le_rfl, le_rfl⟩) hanti (fun _ _ _ => le_rfl)
  have heq : ∀ x, U'' x + c * U' x + U x * (ν - U x) = 0 := fun x => by
    have := he₁ x; simp only [F₁] at this; linarith
  have hU0 : ∀ x, 0 ≤ U x ∧ U x ≤ ν := fun x =>
    ⟨(hbox x).1.trans (hbd x).1, (hbd x).2.1.trans (hbox x).2⟩
  have hW0 : ∀ x, (0 : ℝ) ≤ W x ∧ W x ≤ 0 := fun x => ⟨(hbd x).2.2.1, (hbd x).2.2.2⟩
  obtain ⟨Lm, Lm₂, Lp, Lp₂, hLm, -, -, -, hFm, -, -, -⟩ :=
    wave_limits one_pos one_pos hF₁ hF₂ hU hU' hW hW'
    he₁ he₂ haU haW hU0 hW0
  -- the limits
  obtain ⟨x₀, hx₀⟩ := hpos
  have hLm_pos : 0 < Lm :=
    lt_of_lt_of_le (lt_of_lt_of_le hx₀ (hbd x₀).1) (haU.ge_of_tendsto hLm x₀)
  have hLmν : Lm = ν := by
    simp only [F₁] at hFm
    rcases mul_eq_zero.1 hFm with h | h
    · exact absurd h hLm_pos.ne'
    · linarith
  have htop : Tendsto U atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUb0 (fun x => (hU0 x).1)
      (fun x => (hbd x).2.1)
  have hbot : Tendsto U atBot (𝓝 ν) := hLmν ▸ hLm
  -- regularity
  have cU' : Continuous U' := continuous_iff_continuousAt.2 fun x => (hU' x).continuousAt
  have cU : Continuous U := continuous_iff_continuousAt.2 fun x => (hU x).continuousAt
  have hU''eq : U'' = fun x => -(c * U' x) - U x * (ν - U x) := by
    funext x; linarith [heq x]
  have cU'' : Continuous U'' := by rw [hU''eq]; fun_prop
  have hcd := contDiff_two_of_hasDerivAt hU hU' cU''
  have hd1 : deriv U = U' := funext fun x => (hU x).deriv
  have hd2 : deriv U' = U'' := funext fun x => (hU' x).deriv
  -- third derivative and strictness
  set U3 : ℝ → ℝ := fun x => -(c * U'' x) - U' x * (ν - 2 * U x)
  have hU'' : ∀ x, HasDerivAt U'' (U3 x) x := by
    intro x
    rw [hU''eq]
    have h1 := ((hU' x).const_mul c).neg.sub ((hU x).mul ((hasDerivAt_const x ν).sub (hU x)))
    convert h1 using 1
    simp only [U3, Pi.sub_apply]; ring
  have hψ : ∀ x, 0 < -U' x := by
    have hnn : ∀ x, 0 ≤ -U' x := fun x => by
      have := haU.deriv_nonpos (x := x); rw [hd1] at this; linarith
    have hne : ∃ x, -U' x ≠ 0 := by
      by_contra hall
      push Not at hall
      have hconst : ∀ x, U x = U 0 := fun x =>
        is_const_of_deriv_eq_zero (fun y => (hU y).differentiableAt)
          (fun y => by rw [hd1]; linarith [hall y]) x 0
      have h1 : Tendsto U atTop (𝓝 (U 0)) := by
        rw [show U = fun _ => U 0 from funext hconst]; exact tendsto_const_nhds
      have h2 : Tendsto U atBot (𝓝 (U 0)) := by
        rw [show U = fun _ => U 0 from funext hconst]; exact tendsto_const_nhds
      have := tendsto_nhds_unique h1 htop
      have := tendsto_nhds_unique h2 hbot
      linarith
    exact pos_of_linear_ode (q := fun x => ν - 2 * U x) (c := c) (by fun_prop)
      (fun x => (hU' x).neg) (fun x => (hU'' x).neg)
      (fun x => by simp only [U3]; ring) hnn hne
  have hstrict : StrictAnti U :=
    strictAnti_of_deriv_neg fun x => by rw [hd1]; linarith [hψ x]
  refine ⟨U, ⟨hcd, fun x => ?_, hbot, htop⟩, fun x => ?_, fun x => ⟨?_, ?_⟩,
    fun x => ⟨(hbd x).1, (hbd x).2.1⟩⟩
  · rw [hd1, hd2]; linarith [heq x]
  · rw [hd1]; linarith [hψ x]
  · exact lt_of_le_of_lt (hU0 (x + 1)).1 (hstrict (lt_add_one x))
  · exact lt_of_lt_of_le (hstrict (sub_one_lt x)) (hU0 (x - 1)).2

end ReactionDiffusionLib.KPP
