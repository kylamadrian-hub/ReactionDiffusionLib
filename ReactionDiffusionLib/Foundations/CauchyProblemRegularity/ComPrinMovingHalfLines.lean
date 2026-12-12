/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.WeakMaxPrinMovingStrip

/-!
# Fixed-frame comparison on moving half-lines

Comparison principles in the fixed frame `(t, x)` on the moving domains
`{t > t₀, x < Γ(t)}` (left) and `{t > t₀, x > Γ(t)}` (right), for `Γ` continuous, between a
subsolution and a supersolution in the fixed-frame class `IsFixedFrameSub`/`IsFixedFrameSuper`
(`WeakMaxPrinMovingStrip`), which contains the solution of the Cauchy problem
(`cauchy_isFixedFrameSub_and_super`) and the `W^{2,1}_{∞,loc}` barriers (`IsFixedFrameAESub`,
`IsFixedFrameAESuper`).

* `comparison_movingLeftHalf`, `comparison_movingRightHalf`: if `f` is locally Lipschitz in `z` on
  the domain, `u` is a subsolution and `w` a supersolution on the domain, `u` is bounded above and
  `w` below on each `[t₀, T] × (closed domain)`, `u ≤ w` at `t = t₀` and on `x = Γ(t)`, then `u ≤ w`
  on the closed domain. No growth condition on `u` from below or on `w` from above.
* `comparison_movingStrip`: the same on a moving strip `{t > t₀, Γ₁(t) < x < Γ₂(t)}`,
  with `u ≤ w` on both lateral boundaries.
* `kppReaction_locally_lipschitz`: the reaction `z (g(x − s(t)) − z)` is locally Lipschitz when
  `|g| ≤ 1`.
* `cauchy_ge_of_sub_movingLeftHalf`, `cauchy_ge_of_sub_movingRightHalf`: a subsolution below `n` at
  `t₀` and on the moving boundary stays below `n`. `cauchy_le_of_super_movingLeftHalf`,
  `cauchy_le_of_super_movingRightHalf`: the same for a supersolution `V` bounded below (e.g.
  `V ≥ 0`; no bound above) staying above `n`.

Proof of the comparison. As `w21Comparison_of_bdd`: if `u − w = z* > 0` at `(t*, x*)`, take
`P = u − w − Φ` in the coordinates `y = x − X` of one quadrant, with the barrier
`Φ = e^{k(t−t₀)} (ε(1 + (y − c)²) + m₀)` centred at the point (`movingBarrier`), the far edge
`x = x* ∓ R` (where `Φ` beats `sup u − inf w`) chosen beyond the range of `Γ` on `[t₀, t* + 1]`,
and `X` below everything. `P < 0` on the moving boundary and on the far edge, `P < 0` at
`t = t₀`, and a.e. in the domain `P > 0 ⇒ P_t − P_yy ≤ L P`; the moving-strip maximum
principle `movingStrip_weak_max_of_init` gives `P ≤ 0`, contradicting the choice of `ε`, `m₀`.
-/

public section

namespace ReactionDiffusionLib.Cauchy
open Set Filter Topology MeasureTheory ReactionDiffusionLib.Comparison

/-- **Comparison on a moving left half-line, fixed frame.** Let `Γ` be continuous on
`[t₀, ∞)` and `D = {t > t₀, x < Γ(t)}`. Let `f` be locally Lipschitz in `z`, uniformly on `D`,
`u` a subsolution and `w` a supersolution of `u_t − u_xx = f((t, x), u)` on `D` in the
fixed-frame class (`IsFixedFrameSub`, `IsFixedFrameSuper`). If `u` is bounded above and `w` below on
each `{t₀ ≤ t ≤ T, x ≤ Γ(t)}`, `u ≤ w` at `t = t₀` for `x ≤ Γ(t₀)` and on `x = Γ(t)` for `t > t₀`,
then `u ≤ w` on `{t ≥ t₀, x ≤ Γ(t)}`. -/
theorem comparison_movingLeftHalf {t₀ : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {Γ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ}
    (hΓ : ContinuousOn Γ (Ici t₀))
    (hlip : ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p : ℝ × ℝ, t₀ < p.1 → p.2 < Γ p.1 → ∀ z z' : ℝ,
      |z| ≤ M → |z'| ≤ M → |f p z - f p z'| ≤ L * |z - z'|)
    (hu : IsFixedFrameSub f {p | t₀ < p.1 ∧ p.2 < Γ p.1} u t₀)
    (hw : IsFixedFrameSuper f {p | t₀ < p.1 ∧ p.2 < Γ p.1} w t₀)
    (hub : ∀ T : ℝ, ∃ U : ℝ, ∀ t x, t₀ ≤ t → t ≤ T → x ≤ Γ t → u (t, x) ≤ U)
    (hwb : ∀ T : ℝ, ∃ W : ℝ, ∀ t x, t₀ ≤ t → t ≤ T → x ≤ Γ t → W ≤ w (t, x))
    (h0 : ∀ x, x ≤ Γ t₀ → u (t₀, x) ≤ w (t₀, x))
    (hb : ∀ t, t₀ < t → u (t, Γ t) ≤ w (t, Γ t)) :
    ∀ t x, t₀ ≤ t → x ≤ Γ t → u (t, x) ≤ w (t, x) := by
  intro t x ht hx
  by_contra hcon
  replace hcon := not_le.1 hcon
  -- constants
  obtain ⟨T, hT⟩ : ∃ T, T = t + 1 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ := hub T
  obtain ⟨W, hW⟩ := hwb T
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, M₀ = max |U| |W| + 1 := ⟨_, rfl⟩
  obtain ⟨L₀, hL₀⟩ := hlip M₀ (by rw [hM₀]; positivity)
  obtain ⟨L, hL⟩ : ∃ L, L = max L₀ 0 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ le_max_right _ _
  obtain ⟨k, hk⟩ : ∃ k, k = L + 2 := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hTt₀ : t₀ ≤ T := by linarith
  obtain ⟨tm, htm, hΓmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hTt₀) (hΓ.mono Icc_subset_Ici_self)
  obtain ⟨zs, hzs⟩ : ∃ zs, zs = u (t, x) - w (t, x) := ⟨_, rfl⟩
  have hzs0 : 0 < zs := by rw [hzs]; linarith
  obtain ⟨es, hes⟩ : ∃ es, es = Real.exp (k * (t - t₀)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (k * (T - t₀)) := ⟨_, rfl⟩
  have hes0 : 0 < es := hes ▸ Real.exp_pos _
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hesE : es ≤ E := by
    rw [hes, hE]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hk0)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = zs / (2 * es) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεeq : es * ε = zs / 2 := by rw [hε]; field_simp
  obtain ⟨m₀, hm⟩ : ∃ m₀, m₀ = zs / 4 / E := ⟨_, rfl⟩
  have hm0 : 0 < m₀ := by rw [hm]; positivity
  have hEm : E * m₀ = zs / 4 := by rw [hm]; field_simp
  -- the width `R` of the strip behind `x`
  obtain ⟨R, hR⟩ : ∃ R, R = max (max 1 (x - Γ tm + 1)) ((|U - W| + 1) / ε) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := hR ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hRΓ : x - R < Γ tm := by
    have : x - Γ tm + 1 ≤ R := hR ▸ (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hεR : |U - W| + 1 ≤ ε * (1 + R ^ 2) := by
    have h1 : (|U - W| + 1) / ε ≤ R := hR ▸ le_max_right _ _
    have h2 : |U - W| + 1 ≤ ε * R := by rwa [div_le_iff₀ hε0, mul_comm] at h1
    nlinarith [mul_nonneg hε0.le
      (mul_nonneg (by linarith : (0:ℝ) ≤ R - 1) (by linarith : (0:ℝ) ≤ R))]
  have hΓt : ∀ t' ∈ Icc t₀ T, x - R < Γ t' := fun t' ht' => hRΓ.trans_le (hΓmin ht')
  -- coordinates `y = x' − X`, the point is at `y = c`
  obtain ⟨X, hX⟩ : ∃ X, X = x - R - 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = R + 1 := ⟨_, rfl⟩
  have hXc : X + c = x := by rw [hX, hc]; ring
  obtain ⟨ut, uy, uyy, hu', hus⟩ := hu X
  obtain ⟨wt, wy, wyy, hw', hws⟩ := hw X
  have hPd := HasW21pDerivs.sub (HasW21pDerivs.sub hu' hw')
    (HasAEDerivs.hasW21pDerivs (hasAEDerivs_movingBarrier t₀ k ε m₀ c))
  have hMU : |U| ≤ M₀ - 1 := by rw [hM₀]; linarith [le_max_left |U| |W|]
  have hMW : |W| ≤ M₀ - 1 := by rw [hM₀]; linarith [le_max_right |U| |W|]
  have hmax := movingStrip_weak_max_of_init (α := fun _ => 1) (β := fun t' => Γ t' - X)
    (b := fun _ => 0) (K := L) (B := 0) (T := T) hPd le_rfl continuousOn_const
    ((hΓ.mono Icc_subset_Ici_self).sub continuousOn_const) (fun _ _ => one_pos)
    (fun t' ht' => by have := hΓt t' ht'; linarith) (fun _ _ _ => by simp)
    (by
      filter_upwards [hus, hws, ae_restrict_mem (measurableSet_quadrant t₀)]
        with q hq1 hq2 hqQ hqT hqα hqβ hPq
      have hqt : t₀ < q.1 := hqQ.1
      have hqx : X + q.2 < Γ q.1 := by linarith
      have hD : (q.1, X + q.2) ∈ {p : ℝ × ℝ | t₀ < p.1 ∧ p.2 < Γ p.1} := ⟨hqt, hqx⟩
      have hu1 := hq1 hD
      have hw1 := hq2 hD
      have hΦ := movingBarrier_pos (t₀ := t₀) (k := k) (c := c) q hε0.le hm0
      have hΦi := movingBarrier_ineq (t₀ := t₀) (ε := ε) (m := m₀) (c := c) q hε0.le hm0.le hk
      have huU := hU q.1 (X + q.2) hqt.le hqT hqx.le
      have hwW := hW q.1 (X + q.2) hqt.le hqT hqx.le
      have huw : w (q.1, X + q.2) < u (q.1, X + q.2) := by linarith
      have hua : |u (q.1, X + q.2)| ≤ M₀ :=
        abs_le.2 ⟨by linarith [neg_abs_le W], by linarith [le_abs_self U]⟩
      have hwa : |w (q.1, X + q.2)| ≤ M₀ :=
        abs_le.2 ⟨by linarith [neg_abs_le W], by linarith [le_abs_self U]⟩
      have hf := hL₀ (q.1, X + q.2) hqt hqx _ _ hua hwa
      rw [abs_of_pos (sub_pos.2 huw)] at hf
      have hLL : L₀ * (u (q.1, X + q.2) - w (q.1, X + q.2)) ≤
          L * (u (q.1, X + q.2) - w (q.1, X + q.2)) :=
        mul_le_mul_of_nonneg_right (hL ▸ le_max_left _ _) (sub_pos.2 huw).le
      have hfa := (le_abs_self _).trans hf
      simp only [zero_mul, sub_zero] at hΦi ⊢
      linarith)
    (fun y hy => by
      have h1 := h0 (X + y) (by linarith [hy.2])
      have h2 := movingBarrier_pos (t₀ := t₀) (k := k) (c := c) (t₀, y) hε0.le hm0
      simp only
      linarith)
    (fun t' ht' => by
      have hx' : X + 1 ≤ Γ t' := by have := hΓt t' ht'; rw [hX]; linarith
      have h1 := hU t' (X + 1) ht'.1 ht'.2 hx'
      have h2 := hW t' (X + 1) ht'.1 ht'.2 hx'
      have h3 := movingBarrier_ge (t₀ := t₀) (k := k) (ε := ε) (m := m₀) (c := c)
        (q := (t', 1)) hk0 ht'.1 hε0.le hm0.le
      have h4 : (1 - c) ^ 2 = R ^ 2 := by rw [hc]; ring
      simp only [h4] at h3 ⊢
      linarith [le_abs_self (U - W)])
    (fun t' ht' => by
      have hxe : X + (Γ t' - X) = Γ t' := by ring
      have h1 : u (t', Γ t') ≤ w (t', Γ t') := by
        rcases ht'.1.eq_or_lt with h | h
        · rw [← h]; exact h0 _ le_rfl
        · exact hb t' h
      have h2 := movingBarrier_pos (t₀ := t₀) (k := k) (c := c) (t', Γ t' - X) hε0.le hm0
      simp only [hxe]
      linarith)
  have hP := hmax t ⟨ht, by linarith⟩ c
    ⟨by rw [hc]; linarith, by rw [← hXc] at hx; linarith⟩
  have hΦt : movingBarrier t₀ k ε m₀ c (t, c) = es * ε + es * m₀ := by
    rw [movingBarrier, hes]; simp only [sub_self]; ring
  simp only [hXc, hΦt] at hP
  have : es * m₀ ≤ E * m₀ := mul_le_mul_of_nonneg_right hesE hm0.le
  linarith


/-- **Comparison on a moving right half-line, fixed frame.** As `comparison_movingLeftHalf` on
`D = {t > t₀, x > Γ(t)}`: if `u` is bounded above and `w` below on each
`{t₀ ≤ t ≤ T, x ≥ Γ(t)}`, `u ≤ w` at `t = t₀` for `x ≥ Γ(t₀)` and on `x = Γ(t)` for `t > t₀`, then
`u ≤ w` on `{t ≥ t₀, x ≥ Γ(t)}`. -/
theorem comparison_movingRightHalf {t₀ : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {Γ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ}
    (hΓ : ContinuousOn Γ (Ici t₀))
    (hlip : ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p : ℝ × ℝ, t₀ < p.1 → Γ p.1 < p.2 → ∀ z z' : ℝ,
      |z| ≤ M → |z'| ≤ M → |f p z - f p z'| ≤ L * |z - z'|)
    (hu : IsFixedFrameSub f {p | t₀ < p.1 ∧ Γ p.1 < p.2} u t₀)
    (hw : IsFixedFrameSuper f {p | t₀ < p.1 ∧ Γ p.1 < p.2} w t₀)
    (hub : ∀ T : ℝ, ∃ U : ℝ, ∀ t x, t₀ ≤ t → t ≤ T → Γ t ≤ x → u (t, x) ≤ U)
    (hwb : ∀ T : ℝ, ∃ W : ℝ, ∀ t x, t₀ ≤ t → t ≤ T → Γ t ≤ x → W ≤ w (t, x))
    (h0 : ∀ x, Γ t₀ ≤ x → u (t₀, x) ≤ w (t₀, x))
    (hb : ∀ t, t₀ < t → u (t, Γ t) ≤ w (t, Γ t)) :
    ∀ t x, t₀ ≤ t → Γ t ≤ x → u (t, x) ≤ w (t, x) := by
  intro t x ht hx
  by_contra hcon
  replace hcon := not_le.1 hcon
  -- constants
  obtain ⟨T, hT⟩ : ∃ T, T = t + 1 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ := hub T
  obtain ⟨W, hW⟩ := hwb T
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, M₀ = max |U| |W| + 1 := ⟨_, rfl⟩
  obtain ⟨L₀, hL₀⟩ := hlip M₀ (by rw [hM₀]; positivity)
  obtain ⟨L, hL⟩ : ∃ L, L = max L₀ 0 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ le_max_right _ _
  obtain ⟨k, hk⟩ : ∃ k, k = L + 2 := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hTt₀ : t₀ ≤ T := by linarith
  obtain ⟨tm, htm, hΓmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hTt₀) (hΓ.mono Icc_subset_Ici_self)
  obtain ⟨tM, htM, hΓmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hTt₀) (hΓ.mono Icc_subset_Ici_self)
  obtain ⟨zs, hzs⟩ : ∃ zs, zs = u (t, x) - w (t, x) := ⟨_, rfl⟩
  have hzs0 : 0 < zs := by rw [hzs]; linarith
  obtain ⟨es, hes⟩ : ∃ es, es = Real.exp (k * (t - t₀)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (k * (T - t₀)) := ⟨_, rfl⟩
  have hes0 : 0 < es := hes ▸ Real.exp_pos _
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hesE : es ≤ E := by
    rw [hes, hE]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hk0)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = zs / (2 * es) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεeq : es * ε = zs / 2 := by rw [hε]; field_simp
  obtain ⟨m₀, hm⟩ : ∃ m₀, m₀ = zs / 4 / E := ⟨_, rfl⟩
  have hm0 : 0 < m₀ := by rw [hm]; positivity
  have hEm : E * m₀ = zs / 4 := by rw [hm]; field_simp
  -- the width `R` of the strip ahead of `x`
  obtain ⟨R, hR⟩ : ∃ R, R = max (max 1 (Γ tM - x + 1)) ((|U - W| + 1) / ε) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := hR ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hRΓ : Γ tM < x + R := by
    have : Γ tM - x + 1 ≤ R := hR ▸ (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hεR : |U - W| + 1 ≤ ε * (1 + R ^ 2) := by
    have h1 : (|U - W| + 1) / ε ≤ R := hR ▸ le_max_right _ _
    have h2 : |U - W| + 1 ≤ ε * R := by rwa [div_le_iff₀ hε0, mul_comm] at h1
    nlinarith [mul_nonneg hε0.le
      (mul_nonneg (by linarith : (0:ℝ) ≤ R - 1) (by linarith : (0:ℝ) ≤ R))]
  have hΓt : ∀ t' ∈ Icc t₀ T, Γ t' < x + R := fun t' ht' => (hΓmax ht').trans_lt hRΓ
  -- coordinates `y = x' − X`, the point is at `y = c`
  obtain ⟨X, hX⟩ : ∃ X, X = Γ tm - 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = x - X := ⟨_, rfl⟩
  have hXc : X + c = x := by rw [hc]; ring
  have hΓX : ∀ t' ∈ Icc t₀ T, X + 1 ≤ Γ t' := fun t' ht' => by
    have : Γ tm ≤ Γ t' := hΓmin ht'; rw [hX]; linarith
  obtain ⟨ut, uy, uyy, hu', hus⟩ := hu X
  obtain ⟨wt, wy, wyy, hw', hws⟩ := hw X
  have hPd := HasW21pDerivs.sub (HasW21pDerivs.sub hu' hw')
    (HasAEDerivs.hasW21pDerivs (hasAEDerivs_movingBarrier t₀ k ε m₀ c))
  have hMU : |U| ≤ M₀ - 1 := by rw [hM₀]; linarith [le_max_left |U| |W|]
  have hMW : |W| ≤ M₀ - 1 := by rw [hM₀]; linarith [le_max_right |U| |W|]
  have hmax := movingStrip_weak_max_of_init (α := fun t' => Γ t' - X) (β := fun _ => c + R)
    (b := fun _ => 0) (K := L) (B := 0) (T := T) hPd le_rfl
    ((hΓ.mono Icc_subset_Ici_self).sub continuousOn_const) continuousOn_const
    (fun t' ht' => by have := hΓX t' ht'; linarith)
    (fun t' ht' => by have := hΓt t' ht'; rw [hc]; linarith) (fun _ _ _ => by simp)
    (by
      filter_upwards [hus, hws, ae_restrict_mem (measurableSet_quadrant t₀)]
        with q hq1 hq2 hqQ hqT hqα hqβ hPq
      have hqt : t₀ < q.1 := hqQ.1
      have hqx : Γ q.1 < X + q.2 := by linarith
      have hD : (q.1, X + q.2) ∈ {p : ℝ × ℝ | t₀ < p.1 ∧ Γ p.1 < p.2} := ⟨hqt, hqx⟩
      have hu1 := hq1 hD
      have hw1 := hq2 hD
      have hΦ := movingBarrier_pos (t₀ := t₀) (k := k) (c := c) q hε0.le hm0
      have hΦi := movingBarrier_ineq (t₀ := t₀) (ε := ε) (m := m₀) (c := c) q hε0.le hm0.le hk
      have huU := hU q.1 (X + q.2) hqt.le hqT hqx.le
      have hwW := hW q.1 (X + q.2) hqt.le hqT hqx.le
      have huw : w (q.1, X + q.2) < u (q.1, X + q.2) := by linarith
      have hua : |u (q.1, X + q.2)| ≤ M₀ :=
        abs_le.2 ⟨by linarith [neg_abs_le W], by linarith [le_abs_self U]⟩
      have hwa : |w (q.1, X + q.2)| ≤ M₀ :=
        abs_le.2 ⟨by linarith [neg_abs_le W], by linarith [le_abs_self U]⟩
      have hf := hL₀ (q.1, X + q.2) hqt hqx _ _ hua hwa
      rw [abs_of_pos (sub_pos.2 huw)] at hf
      have hLL : L₀ * (u (q.1, X + q.2) - w (q.1, X + q.2)) ≤
          L * (u (q.1, X + q.2) - w (q.1, X + q.2)) :=
        mul_le_mul_of_nonneg_right (hL ▸ le_max_left _ _) (sub_pos.2 huw).le
      have hfa := (le_abs_self _).trans hf
      simp only [zero_mul, sub_zero] at hΦi ⊢
      linarith)
    (fun y hy => by
      have h1 := h0 (X + y) (by linarith [hy.1])
      have h2 := movingBarrier_pos (t₀ := t₀) (k := k) (c := c) (t₀, y) hε0.le hm0
      linarith)
    (fun t' ht' => by
      have hxe : X + (Γ t' - X) = Γ t' := by ring
      have h1 : u (t', Γ t') ≤ w (t', Γ t') := by
        rcases ht'.1.eq_or_lt with h | h
        · rw [← h]; exact h0 _ le_rfl
        · exact hb t' h
      have h2 := movingBarrier_pos (t₀ := t₀) (k := k) (c := c) (t', Γ t' - X) hε0.le hm0
      simp only [hxe]
      linarith)
    (fun t' ht' => by
      have hx' : Γ t' ≤ X + (c + R) := by have := hΓt t' ht'; rw [← add_assoc, hXc]; linarith
      have h1 := hU t' (X + (c + R)) ht'.1 ht'.2 hx'
      have h2 := hW t' (X + (c + R)) ht'.1 ht'.2 hx'
      have h3 := movingBarrier_ge (t₀ := t₀) (k := k) (ε := ε) (m := m₀) (c := c)
        (q := (t', c + R)) hk0 ht'.1 hε0.le hm0.le
      have h4 : (c + R - c) ^ 2 = R ^ 2 := by ring
      simp only [h4] at h3 ⊢
      linarith [le_abs_self (U - W)])
  have hP := hmax t ⟨ht, by linarith⟩ c
    ⟨by rw [hc]; linarith, by linarith⟩
  have hΦt : movingBarrier t₀ k ε m₀ c (t, c) = es * ε + es * m₀ := by
    rw [movingBarrier, hes]; simp only [sub_self]; ring
  simp only [hXc, hΦt] at hP
  have : es * m₀ ≤ E * m₀ := mul_le_mul_of_nonneg_right hesE hm0.le
  linarith



/-- **Comparison on a moving strip, fixed frame.** Let `Γ₁ ≤ Γ₂` be continuous on
`[t₀, ∞)` and `D = {t > t₀, Γ₁(t) < x < Γ₂(t)}`. If `f` is locally Lipschitz in `z` on `D`, `u` is
a subsolution and `w` a supersolution on `D` (`IsFixedFrameSub`, `IsFixedFrameSuper`), `u` is
bounded above and `w` below on each `{t₀ ≤ t ≤ T, Γ₁(t) ≤ x ≤ Γ₂(t)}`, `u ≤ w` at `t = t₀` and on
both lateral boundaries, then `u ≤ w` on `{t ≥ t₀, Γ₁(t) ≤ x ≤ Γ₂(t)}`. -/
theorem comparison_movingStrip {t₀ : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {Γ₁ Γ₂ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ}
    (hΓ₁ : ContinuousOn Γ₁ (Ici t₀)) (hΓ₂ : ContinuousOn Γ₂ (Ici t₀))
    (hΓ : ∀ t, t₀ ≤ t → Γ₁ t ≤ Γ₂ t)
    (hlip : ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p : ℝ × ℝ, t₀ < p.1 → Γ₁ p.1 < p.2 → p.2 < Γ₂ p.1 →
      ∀ z z' : ℝ, |z| ≤ M → |z'| ≤ M → |f p z - f p z'| ≤ L * |z - z'|)
    (hu : IsFixedFrameSub f {p | t₀ < p.1 ∧ Γ₁ p.1 < p.2 ∧ p.2 < Γ₂ p.1} u t₀)
    (hw : IsFixedFrameSuper f {p | t₀ < p.1 ∧ Γ₁ p.1 < p.2 ∧ p.2 < Γ₂ p.1} w t₀)
    (hub : ∀ T : ℝ, ∃ U : ℝ, ∀ t x, t₀ ≤ t → t ≤ T → Γ₁ t ≤ x → x ≤ Γ₂ t → u (t, x) ≤ U)
    (hwb : ∀ T : ℝ, ∃ W : ℝ, ∀ t x, t₀ ≤ t → t ≤ T → Γ₁ t ≤ x → x ≤ Γ₂ t → W ≤ w (t, x))
    (h0 : ∀ x, Γ₁ t₀ ≤ x → x ≤ Γ₂ t₀ → u (t₀, x) ≤ w (t₀, x))
    (hb₁ : ∀ t, t₀ < t → u (t, Γ₁ t) ≤ w (t, Γ₁ t))
    (hb₂ : ∀ t, t₀ < t → u (t, Γ₂ t) ≤ w (t, Γ₂ t)) :
    ∀ t x, t₀ ≤ t → Γ₁ t ≤ x → x ≤ Γ₂ t → u (t, x) ≤ w (t, x) := by
  intro t x ht hx1 hx2
  by_contra hcon
  replace hcon := not_le.1 hcon
  -- constants
  obtain ⟨T, hT⟩ : ∃ T, T = t + 1 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ := hub T
  obtain ⟨W, hW⟩ := hwb T
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, M₀ = max |U| |W| + 1 := ⟨_, rfl⟩
  obtain ⟨L₀, hL₀⟩ := hlip M₀ (by rw [hM₀]; positivity)
  obtain ⟨L, hL⟩ : ∃ L, L = max L₀ 0 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ le_max_right _ _
  obtain ⟨k, hk⟩ : ∃ k, k = L + 2 := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hTt₀ : t₀ ≤ T := by linarith
  obtain ⟨tm, htm, hΓmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hTt₀) (hΓ₁.mono Icc_subset_Ici_self)
  obtain ⟨zs, hzs⟩ : ∃ zs, zs = u (t, x) - w (t, x) := ⟨_, rfl⟩
  have hzs0 : 0 < zs := by rw [hzs]; linarith
  obtain ⟨es, hes⟩ : ∃ es, es = Real.exp (k * (t - t₀)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (k * (T - t₀)) := ⟨_, rfl⟩
  have hes0 : 0 < es := hes ▸ Real.exp_pos _
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hesE : es ≤ E := by
    rw [hes, hE]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hk0)
  obtain ⟨m₀, hm⟩ : ∃ m₀, m₀ = zs / 2 / E := ⟨_, rfl⟩
  have hm0 : 0 < m₀ := by rw [hm]; positivity
  have hEm : E * m₀ = zs / 2 := by rw [hm]; field_simp
  -- coordinates `y = x' − X`
  obtain ⟨X, hX⟩ : ∃ X, X = Γ₁ tm - 1 := ⟨_, rfl⟩
  have hΓX : ∀ t' ∈ Icc t₀ T, X + 1 ≤ Γ₁ t' := fun t' ht' => by
    have : Γ₁ tm ≤ Γ₁ t' := hΓmin ht'; rw [hX]; linarith
  obtain ⟨ut, uy, uyy, hu', hus⟩ := hu X
  obtain ⟨wt, wy, wyy, hw', hws⟩ := hw X
  have hPd := HasW21pDerivs.sub (HasW21pDerivs.sub hu' hw')
    (HasAEDerivs.hasW21pDerivs (hasAEDerivs_movingBarrier t₀ k 0 m₀ 0))
  have hMU : |U| ≤ M₀ - 1 := by rw [hM₀]; linarith [le_max_left |U| |W|]
  have hMW : |W| ≤ M₀ - 1 := by rw [hM₀]; linarith [le_max_right |U| |W|]
  have hmax := movingStrip_weak_max_of_init (α := fun t' => Γ₁ t' - X) (β := fun t' => Γ₂ t' - X)
    (b := fun _ => 0) (K := L) (B := 0) (T := T) hPd le_rfl
    ((hΓ₁.mono Icc_subset_Ici_self).sub continuousOn_const)
    ((hΓ₂.mono Icc_subset_Ici_self).sub continuousOn_const)
    (fun t' ht' => by have := hΓX t' ht'; linarith)
    (fun t' ht' => by have := hΓ t' ht'.1; linarith) (fun _ _ _ => by simp)
    (by
      filter_upwards [hus, hws, ae_restrict_mem (measurableSet_quadrant t₀)]
        with q hq1 hq2 hqQ hqT hqα hqβ hPq
      have hqt : t₀ < q.1 := hqQ.1
      have hqx1 : Γ₁ q.1 < X + q.2 := by linarith
      have hqx2 : X + q.2 < Γ₂ q.1 := by linarith
      have hD : (q.1, X + q.2) ∈ {p : ℝ × ℝ | t₀ < p.1 ∧ Γ₁ p.1 < p.2 ∧ p.2 < Γ₂ p.1} :=
        ⟨hqt, hqx1, hqx2⟩
      have hu1 := hq1 hD
      have hw1 := hq2 hD
      have hΦ := movingBarrier_pos (t₀ := t₀) (k := k) (c := 0) q le_rfl hm0
      have hΦi := movingBarrier_ineq (t₀ := t₀) (ε := 0) (m := m₀) (c := 0) q le_rfl hm0.le hk
      have huU := hU q.1 (X + q.2) hqt.le hqT hqx1.le hqx2.le
      have hwW := hW q.1 (X + q.2) hqt.le hqT hqx1.le hqx2.le
      have huw : w (q.1, X + q.2) < u (q.1, X + q.2) := by linarith
      have hua : |u (q.1, X + q.2)| ≤ M₀ :=
        abs_le.2 ⟨by linarith [neg_abs_le W], by linarith [le_abs_self U]⟩
      have hwa : |w (q.1, X + q.2)| ≤ M₀ :=
        abs_le.2 ⟨by linarith [neg_abs_le W], by linarith [le_abs_self U]⟩
      have hf := hL₀ (q.1, X + q.2) hqt hqx1 hqx2 _ _ hua hwa
      rw [abs_of_pos (sub_pos.2 huw)] at hf
      have hLL : L₀ * (u (q.1, X + q.2) - w (q.1, X + q.2)) ≤
          L * (u (q.1, X + q.2) - w (q.1, X + q.2)) :=
        mul_le_mul_of_nonneg_right (hL ▸ le_max_left _ _) (sub_pos.2 huw).le
      have hfa := (le_abs_self _).trans hf
      simp only [zero_mul, sub_zero, mul_zero] at hΦi ⊢
      linarith)
    (fun y hy => by
      have h1 := h0 (X + y) (by linarith [hy.1]) (by linarith [hy.2])
      have h2 := movingBarrier_pos (t₀ := t₀) (k := k) (c := 0) (t₀, y) le_rfl hm0
      linarith)
    (fun t' ht' => by
      have hxe : X + (Γ₁ t' - X) = Γ₁ t' := by ring
      have h1 : u (t', Γ₁ t') ≤ w (t', Γ₁ t') := by
        rcases ht'.1.eq_or_lt with h | h
        · rw [← h]; exact h0 _ le_rfl (hΓ t₀ le_rfl)
        · exact hb₁ t' h
      have h2 := movingBarrier_pos (t₀ := t₀) (k := k) (c := 0) (t', Γ₁ t' - X) le_rfl hm0
      simp only [hxe]
      linarith)
    (fun t' ht' => by
      have hxe : X + (Γ₂ t' - X) = Γ₂ t' := by ring
      have h1 : u (t', Γ₂ t') ≤ w (t', Γ₂ t') := by
        rcases ht'.1.eq_or_lt with h | h
        · rw [← h]; exact h0 _ (hΓ t₀ le_rfl) le_rfl
        · exact hb₂ t' h
      have h2 := movingBarrier_pos (t₀ := t₀) (k := k) (c := 0) (t', Γ₂ t' - X) le_rfl hm0
      simp only [hxe]
      linarith)
  have hP := hmax t ⟨ht, by linarith⟩ (x - X) ⟨by linarith, by linarith⟩
  have hΦt : movingBarrier t₀ k 0 m₀ 0 (t, x - X) = es * m₀ := by
    rw [movingBarrier, hes]; ring
  have hXx : X + (x - X) = x := by ring
  simp only [hXx, hΦt] at hP
  have : es * m₀ ≤ E * m₀ := mul_le_mul_of_nonneg_right hesE hm0.le
  linarith

/-! ### The solution of the Cauchy problem -/

/-- The KPP reaction `f((t, x), z) = z (g(x − s(t)) − z)` is Lipschitz in `z` on `[−M, M]`,
with constant `1 + 2M`, when `|g| ≤ 1`. -/
theorem kppReaction_locally_lipschitz {g s : ℝ → ℝ} (hg : ∀ y, |g y| ≤ 1) :
    ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p : ℝ × ℝ, ∀ z z' : ℝ, |z| ≤ M → |z'| ≤ M →
      |z * (g (p.2 - s p.1) - z) - z' * (g (p.2 - s p.1) - z')| ≤ L * |z - z'| := by
  intro M _
  refine ⟨1 + 2 * M, fun p z z' hz hz' => ?_⟩
  have h : z * (g (p.2 - s p.1) - z) - z' * (g (p.2 - s p.1) - z') =
      (z - z') * (g (p.2 - s p.1) - z - z') := by ring
  rw [h, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 := abs_le.1 (hg (p.2 - s p.1))
  have h2 := abs_le.1 hz
  have h3 := abs_le.1 hz'
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Lower barrier on a moving left half-line.** Let `n` solve the Cauchy problem with
`|g| ≤ 1`, `t₀ > 0`, `Γ` continuous on `[t₀, ∞)`, and `v` a fixed-frame subsolution of
`v_t − v_xx = v(g(x − s(t)) − v)` on `D = {t > t₀, x < Γ(t)}` (`IsFixedFrameSub`), bounded above on
each `{t₀ ≤ t ≤ T, x ≤ Γ(t)}`. If `v ≤ n` at `t = t₀` for `x ≤ Γ(t₀)` and on `x = Γ(t)`, then
`v ≤ n` on `{t ≥ t₀, x ≤ Γ(t)}`. -/
theorem cauchy_ge_of_sub_movingLeftHalf {g s n₀ Γ : ℝ → ℝ} {n v : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hn : IsCauchySol g s n₀ n) (hg : ∀ y, |g y| ≤ 1) (ht₀ : 0 < t₀)
    (hΓ : ContinuousOn Γ (Ici t₀))
    (hv : IsFixedFrameSub (fun p z => z * (g (p.2 - s p.1) - z)) {p | t₀ < p.1 ∧ p.2 < Γ p.1} v t₀)
    (hvb : ∀ T : ℝ, ∃ U : ℝ, ∀ t x, t₀ ≤ t → t ≤ T → x ≤ Γ t → v (t, x) ≤ U)
    (h0 : ∀ x, x ≤ Γ t₀ → v (t₀, x) ≤ n (t₀, x))
    (hb : ∀ t, t₀ < t → v (t, Γ t) ≤ n (t, Γ t)) :
    ∀ t x, t₀ ≤ t → x ≤ Γ t → v (t, x) ≤ n (t, x) :=
  comparison_movingLeftHalf hΓ
    (fun M hM => let ⟨L, hL⟩ :=
        kppReaction_locally_lipschitz (s := s) hg M hM; ⟨L, fun p _ _ => hL p⟩)
    hv (cauchy_isFixedFrameSub_and_super hn _ ht₀).2 hvb
    (fun _ => ⟨0, fun t x ht _ _ => hn.nonneg t x (ht₀.trans_le ht)⟩) h0 hb

/-- **Lower barrier on a moving right half-line.** As `cauchy_ge_of_sub_movingLeftHalf` on
`D = {t > t₀, x > Γ(t)}`. -/
theorem cauchy_ge_of_sub_movingRightHalf {g s n₀ Γ : ℝ → ℝ} {n v : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hn : IsCauchySol g s n₀ n) (hg : ∀ y, |g y| ≤ 1) (ht₀ : 0 < t₀)
    (hΓ : ContinuousOn Γ (Ici t₀))
    (hv : IsFixedFrameSub (fun p z => z * (g (p.2 - s p.1) - z)) {p | t₀ < p.1 ∧ Γ p.1 < p.2} v t₀)
    (hvb : ∀ T : ℝ, ∃ U : ℝ, ∀ t x, t₀ ≤ t → t ≤ T → Γ t ≤ x → v (t, x) ≤ U)
    (h0 : ∀ x, Γ t₀ ≤ x → v (t₀, x) ≤ n (t₀, x))
    (hb : ∀ t, t₀ < t → v (t, Γ t) ≤ n (t, Γ t)) :
    ∀ t x, t₀ ≤ t → Γ t ≤ x → v (t, x) ≤ n (t, x) :=
  comparison_movingRightHalf hΓ
    (fun M hM => let ⟨L, hL⟩ :=
        kppReaction_locally_lipschitz (s := s) hg M hM; ⟨L, fun p _ _ => hL p⟩)
    hv (cauchy_isFixedFrameSub_and_super hn _ ht₀).2 hvb
    (fun _ => ⟨0, fun t x ht _ _ => hn.nonneg t x (ht₀.trans_le ht)⟩) h0 hb

/-- **Upper barrier on a moving left half-line.** Let `n` solve the Cauchy problem with
`|g| ≤ 1`, `t₀ > 0`, `Γ` continuous on `[t₀, ∞)`, and `V` a fixed-frame supersolution of
`V_t − V_xx = V(g(x − s(t)) − V)` on `D = {t > t₀, x < Γ(t)}` (`IsFixedFrameSuper`), bounded below
on each `{t₀ ≤ t ≤ T, x ≤ Γ(t)}` (e.g. `V ≥ 0`; no bound above is needed). If `n ≤ V` at `t = t₀`
for `x ≤ Γ(t₀)` and on `x = Γ(t)`, then `n ≤ V` on `{t ≥ t₀, x ≤ Γ(t)}`. -/
theorem cauchy_le_of_super_movingLeftHalf {g s n₀ Γ : ℝ → ℝ} {n V : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hn : IsCauchySol g s n₀ n) (hg : ∀ y, |g y| ≤ 1) (ht₀ : 0 < t₀)
    (hΓ : ContinuousOn Γ (Ici t₀))
    (hV : IsFixedFrameSuper (fun p z => z * (g (p.2 - s p.1) - z))
    {p | t₀ < p.1 ∧ p.2 < Γ p.1} V t₀)
    (hVb : ∀ T : ℝ, ∃ W : ℝ, ∀ t x, t₀ ≤ t → t ≤ T → x ≤ Γ t → W ≤ V (t, x))
    (h0 : ∀ x, x ≤ Γ t₀ → n (t₀, x) ≤ V (t₀, x))
    (hb : ∀ t, t₀ < t → n (t, Γ t) ≤ V (t, Γ t)) :
    ∀ t x, t₀ ≤ t → x ≤ Γ t → n (t, x) ≤ V (t, x) :=
  comparison_movingLeftHalf hΓ
    (fun M hM => let ⟨L, hL⟩ :=
        kppReaction_locally_lipschitz (s := s) hg M hM; ⟨L, fun p _ _ => hL p⟩)
    (cauchy_isFixedFrameSub_and_super hn _ ht₀).1 hV
    (fun _ => ⟨1, fun t x ht _ _ => hn.le_one t x (ht₀.trans_le ht)⟩) hVb h0 hb

/-- **Upper barrier on a moving right half-line.** As `cauchy_le_of_super_movingLeftHalf` on
`D = {t > t₀, x > Γ(t)}`. -/
theorem cauchy_le_of_super_movingRightHalf {g s n₀ Γ : ℝ → ℝ} {n V : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hn : IsCauchySol g s n₀ n) (hg : ∀ y, |g y| ≤ 1) (ht₀ : 0 < t₀)
    (hΓ : ContinuousOn Γ (Ici t₀))
    (hV : IsFixedFrameSuper (fun p z => z * (g (p.2 - s p.1) - z))
    {p | t₀ < p.1 ∧ Γ p.1 < p.2} V t₀)
    (hVb : ∀ T : ℝ, ∃ W : ℝ, ∀ t x, t₀ ≤ t → t ≤ T → Γ t ≤ x → W ≤ V (t, x))
    (h0 : ∀ x, Γ t₀ ≤ x → n (t₀, x) ≤ V (t₀, x))
    (hb : ∀ t, t₀ < t → n (t, Γ t) ≤ V (t, Γ t)) :
    ∀ t x, t₀ ≤ t → Γ t ≤ x → n (t, x) ≤ V (t, x) :=
  comparison_movingRightHalf hΓ
    (fun M hM => let ⟨L, hL⟩ :=
        kppReaction_locally_lipschitz (s := s) hg M hM; ⟨L, fun p _ _ => hL p⟩)
    (cauchy_isFixedFrameSub_and_super hn _ ht₀).1 hV
    (fun _ => ⟨1, fun t x ht _ _ => hn.le_one t x (ht₀.trans_le ht)⟩) hVb h0 hb

end ReactionDiffusionLib.Cauchy
