/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.WeakMaxPrinRectangleW21p
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.WeakComPrinQuadrant

/-!
# Comparison principle in `W^{2,1}_{p,loc}`

The solution `n` of the Cauchy problem is only assumed in `W^{2,1}_{p,loc}`, `p < ∞`
(`HasW21pDerivs`), while explicit barriers are typically in
`W^{2,1}_{∞,loc}` (`HasAEDerivs`). This file extends the comparison principle
`aeComparison_of_bdd` (`WeakComPrinQuadrant`) to sub- and supersolutions in the
class `HasW21pDerivs`.

* `w21Sub`, `w21Super`: strong sub- and supersolutions in `W^{2,1}_{p,loc}` (the a.e.
  differential inequality, no local bound on `v_t − v_yy − b v_y`).
* `w21Sub_of_isAESub`, `w21Super_of_isAESuper`, `w21Super_of_isW21pSuper`: the barriers
  (`IsAESub`, `IsAESuper`) and the class `IsW21pSuper` are in these classes.
* `w21Comparison_of_bdd`: the comparison principle, with the hypotheses of
  `aeComparison_of_bdd`. The proof is that of `aeComparison_of_bdd`, with
  `HasW21pDerivs.sub` and the maximum principle `rect_weak_max_of_bdd_w21p` of
  `WeakMaxPrinRectangleW21p` (which needs only `P_t ∈ L¹_loc`).
* `w21Comparison_of_bdd_aeSub`, `w21Comparison_of_bdd_aeSuper`,
  `w21Comparison_of_bdd_isW21pSuper`: one side a barrier in `W^{2,1}_{∞,loc}`.
* `cauchy_w21Sub_and_w21Super`: on every quadrant `{t > t₀ > 0, x > X}`, `v(t, y) = n(t, X + y)` is
  both a subsolution and a supersolution in `W^{2,1}_{p,loc}`, with drift `0` and reaction
  `z (g(X + y − s(t)) − z)`.
* `cauchy_heatOp_bdd`: for the witnesses of
  `IsCauchySol.strong`, `|v_t − v_yy| ≤ 1` a.e. when `0 ≤ g ≤ 1`; hence
  `cauchy_isW21pSuper`: `v` is in the class `IsW21pSuper`.
-/

public section

namespace ReactionDiffusionLib.Cauchy
open Set Filter Topology MeasureTheory ReactionDiffusionLib.Comparison

/-- **Strong subsolution in `W^{2,1}_{p,loc}`** of `v_t = v_yy + b v_y + f(v)` on the quadrant:
`v` has weak derivatives in the class `HasW21pDerivs` and `v_t − v_yy − b v_y − f(v) ≤ 0` a.e. on
the quadrant. As `IsAESub` with `W^{2,1}_{∞,loc}` weakened to
`W^{2,1}_{p,loc}`. -/
@[expose] def w21Sub (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (v : ℝ × ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∃ vt vy vyy : ℝ × ℝ → ℝ, HasW21pDerivs v vt vy vyy t₀ ∧
    ∀ᵐ q ∂(volume.restrict (quadrant t₀)), vt q - vyy q - b q * vy q - f q (v q) ≤ 0

/-- **Strong supersolution in `W^{2,1}_{p,loc}`** of `v_t = v_yy + b v_y + f(v)` on the
quadrant: `v` has weak derivatives in the class `HasW21pDerivs` and
`v_t − v_yy − b v_y − f(v) ≥ 0` a.e. on the quadrant. As `IsW21pSuper` without the local bound
on `v_t − v_yy − b v_y`. -/
@[expose] def w21Super (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (v : ℝ × ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∃ vt vy vyy : ℝ × ℝ → ℝ, HasW21pDerivs v vt vy vyy t₀ ∧
    ∀ᵐ q ∂(volume.restrict (quadrant t₀)), 0 ≤ vt q - vyy q - b q * vy q - f q (v q)

/-- A weak subsolution in `W^{2,1}_{∞,loc}` (`IsAESub`) is a subsolution in
`W^{2,1}_{p,loc}`. -/
theorem w21Sub_of_isAESub {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {v : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hv : IsAESub b f v t₀) : w21Sub b f v t₀ := by
  obtain ⟨vt, vy, vyy, hd, hi⟩ := hv
  exact ⟨vt, vy, vyy, HasAEDerivs.hasW21pDerivs hd, hi⟩

/-- A weak supersolution in `W^{2,1}_{∞,loc}` (`IsAESuper`) is a supersolution in
`W^{2,1}_{p,loc}`. -/
theorem w21Super_of_isAESuper {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {v : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hv : IsAESuper b f v t₀) : w21Super b f v t₀ := by
  obtain ⟨vt, vy, vyy, hd, hi⟩ := hv
  exact ⟨vt, vy, vyy, HasAEDerivs.hasW21pDerivs hd, hi⟩

/-- A strong supersolution in the class `IsW21pSuper` is in `w21Super` (the local
bound on `v_t − v_yy − b v_y` is forgotten). -/
theorem w21Super_of_isW21pSuper {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {v : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hv : IsW21pSuper b f v t₀) : w21Super b f v t₀ := by
  obtain ⟨vt, vy, vyy, hd, -, hi⟩ := hv
  exact ⟨vt, vy, vyy, hd, hi⟩

/-- **Comparison principle in `W^{2,1}_{p,loc}`, bounded drift.** As `aeComparison_of_bdd`, for
a subsolution `u` and a supersolution `w` in `W^{2,1}_{p,loc}` (`w21Sub`, `w21Super`): if the
drift `b` is bounded on each strip `t ≤ T` of the quadrant (no continuity or measurability),
`f` is locally Lipschitz in `z` uniformly over the quadrant, `u` is bounded above and `w` below
on each strip `[t₀, T] × [0, ∞)`, and `u ≤ w` on `{t = t₀} ∪ {y = 0}`, then `u ≤ w` on
`[t₀, ∞) × [0, ∞)`. -/
theorem w21Comparison_of_bdd {t₀ : ℝ} {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {u w : ℝ × ℝ → ℝ}
    (hbdd : ∀ T : ℝ, ∃ B : ℝ, ∀ p ∈ quadrant t₀, p.1 ≤ T → |b p| ≤ B)
    (hlip : ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ quadrant t₀, ∀ z z' : ℝ, |z| ≤ M → |z'| ≤ M →
      |f p z - f p z'| ≤ L * |z - z'|)
    (hu : w21Sub b f u t₀) (hw : w21Super b f w t₀)
    (hub : ∀ T : ℝ, BddAbove (u '' (Icc t₀ T ×ˢ Ici 0)))
    (hwb : ∀ T : ℝ, BddBelow (w '' (Icc t₀ T ×ˢ Ici 0)))
    (h0 : ∀ y, 0 ≤ y → u (t₀, y) ≤ w (t₀, y))
    (hb : ∀ t, t₀ ≤ t → u (t, 0) ≤ w (t, 0)) :
    ∀ t y, t₀ ≤ t → 0 ≤ y → u (t, y) ≤ w (t, y) := by
  intro t y ht hy
  rcases ht.eq_or_lt with rfl | ht'
  · exact h0 y hy
  rcases hy.eq_or_lt with rfl | hy'
  · exact hb t ht
  by_contra hcon
  replace hcon := not_le.1 hcon
  -- constants
  obtain ⟨T, hT⟩ : ∃ T, T = t + 1 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ := hub T
  obtain ⟨W, hW⟩ := hwb T
  have hUq : ∀ q ∈ Icc t₀ T ×ˢ Ici (0 : ℝ), u q ≤ U := fun q hq => hU (mem_image_of_mem u hq)
  have hWq : ∀ q ∈ Icc t₀ T ×ˢ Ici (0 : ℝ), W ≤ w q := fun q hq => hW (mem_image_of_mem w hq)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, M₀ = max |U| |W| + 1 := ⟨_, rfl⟩
  obtain ⟨L₀, hL₀⟩ := hlip M₀ (by rw [hM₀]; positivity)
  obtain ⟨B₀, hB₀⟩ := hbdd T
  obtain ⟨L, hL⟩ : ∃ L, L = max L₀ 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = max B₀ 0 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ le_max_right _ _
  have hB0 : 0 ≤ B := hB ▸ le_max_right _ _
  have hLip : ∀ p ∈ quadrant t₀, ∀ z z' : ℝ, |z| ≤ M₀ → |z'| ≤ M₀ →
      |f p z - f p z'| ≤ L * |z - z'| := fun p hp z z' hz hz' =>
    (hL₀ p hp z z' hz hz').trans
      (mul_le_mul_of_nonneg_right (hL ▸ le_max_left _ _) (abs_nonneg _))
  have hBb : ∀ p ∈ quadrant t₀, p.1 ≤ T → |b p| ≤ B := fun p hp hpT =>
    (hB₀ p hp hpT).trans (hB ▸ le_max_left _ _)
  obtain ⟨k, hk⟩ : ∃ k, k = L + B + 2 := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨ut, uy, uyy, hu', hus⟩ := hu
  obtain ⟨wt, wy, wyy, hw', hws⟩ := hw
  obtain ⟨zs, hzs⟩ : ∃ zs, zs = u (t, y) - w (t, y) := ⟨_, rfl⟩
  have hzs0 : 0 < zs := by rw [hzs]; linarith
  obtain ⟨es, hes⟩ : ∃ es, es = Real.exp (k * (t - t₀)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (k * (T - t₀)) := ⟨_, rfl⟩
  have hes0 : 0 < es := hes ▸ Real.exp_pos _
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hesE : es ≤ E := by
    rw [hes, hE]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hk0)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = zs / (2 * es * (1 + y ^ 2)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεeq : es * (ε * (1 + y ^ 2)) = zs / 2 := by
    rw [hε]; field_simp
  obtain ⟨m₀, hm⟩ : ∃ m₀, m₀ = zs / 2 / (2 * E) := ⟨_, rfl⟩
  have hm0 : 0 < m₀ := by rw [hm]; positivity
  have hEm : E * m₀ = zs / 4 := by rw [hm]; field_simp; ring
  -- the function `P = u - w - Φ`
  have hPd := HasW21pDerivs.sub (HasW21pDerivs.sub hu' hw')
    (HasAEDerivs.hasW21pDerivs (hasAEDerivs_aeBarrier t₀ k ε m₀))
  -- truncation height
  obtain ⟨R, hR⟩ : ∃ R, R = max 1 y + (|U - W| + 1) / ε := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]; have : 0 < (|U - W| + 1) / ε := by positivity
    linarith [le_max_left 1 y]
  have hRy : y < R := by
    rw [hR]; have : 0 < (|U - W| + 1) / ε := by positivity
    linarith [le_max_right 1 y]
  have hεR : |U - W| + 1 ≤ ε * (1 + R ^ 2) := by
    have h1 : ε * R ≥ |U - W| + 1 := by
      rw [hR, mul_add, mul_div_cancel₀ _ hε0.ne']
      nlinarith [le_max_left 1 y]
    nlinarith [mul_nonneg hε0.le
      (mul_nonneg (by linarith : (0:ℝ) ≤ R - 1) (by linarith : (0:ℝ) ≤ R))]
  -- the edges
  have hK : Icc t₀ T ×ˢ Icc 0 R ⊆ Ici t₀ ×ˢ Ici (0 : ℝ) := fun q hq =>
    ⟨mem_Ici.2 hq.1.1, mem_Ici.2 hq.2.1⟩
  obtain ⟨δ₀, hδ₀, hδ⟩ :=
    aeComparison_exists_delta_edges (P := fun q => u q - w q - aeBarrier t₀ k ε m₀ q)
    (hPd.continuousOn.mono hK) hm0
    (fun y' hy' => by
      have h1 := h0 y' hy'.1
      have h2 := aeBarrier_ge (t₀ := t₀) (k := k) (ε := ε) (m := m₀) (q := (t₀, y')) hk0
        le_rfl hε0.le hm0.le
      have h3 : 0 ≤ ε * (1 + y' ^ 2) := by positivity
      simp only at h2 ⊢
      linarith)
    (fun t' ht' => by
      have h1 := hb t' ht'.1
      have h2 := aeBarrier_ge (t₀ := t₀) (k := k) (ε := ε) (m := m₀) (q := (t', 0)) hk0
        ht'.1 hε0.le hm0.le
      simp only at h2 ⊢
      linarith)
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min δ₀ (min ((t - t₀) / 2) (y / 2)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min hδ₀ (lt_min (by linarith) (by linarith))
  have hδ1 : δ ≤ δ₀ := hδdef ▸ min_le_left _ _
  have hδ2 : δ ≤ (t - t₀) / 2 := hδdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ y / 2 := hδdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  -- the rectangle
  have hsub : Icc (t₀ + δ) T ×ˢ Icc δ R ⊆ quadrant t₀ := fun q hq =>
    ⟨mem_Ioi.2 (by linarith [hq.1.1]), mem_Ioi.2 (by linarith [hq.2.1])⟩
  have hmeas : MeasurableSet (Icc (t₀ + δ) T ×ˢ Icc δ R) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hineq : ∀ᵐ q ∂(volume.restrict (Icc (t₀ + δ) T ×ˢ Icc δ R)),
      0 < u q - w q - aeBarrier t₀ k ε m₀ q →
      (ut q - wt q - k * aeBarrier t₀ k ε m₀ q)
        - (uyy q - wyy q - Real.exp (k * (q.1 - t₀)) * (2 * ε))
        - b q * (uy q - wy q - Real.exp (k * (q.1 - t₀)) * (2 * ε * q.2))
        ≤ L * (u q - w q - aeBarrier t₀ k ε m₀ q - 0) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hus,
      ae_restrict_of_ae_restrict_of_subset hsub hws, ae_restrict_mem hmeas]
      with q hq1 hq2 hq hPq
    have hqQ := hsub hq
    have hqS : q ∈ Icc t₀ T ×ˢ Ici (0 : ℝ) :=
      ⟨⟨by linarith [hq.1.1], hq.1.2⟩, mem_Ici.2 (by linarith [hq.2.1])⟩
    have hΦ := aeBarrier_pos (t₀ := t₀) (k := k) q hε0.le hm0
    have huw : w q < u q := by linarith
    have hu1 := hUq q hqS
    have hw1 := hWq q hqS
    have hMU : |U| ≤ M₀ - 1 := by rw [hM₀]; linarith [le_max_left |U| |W|]
    have hMW : |W| ≤ M₀ - 1 := by rw [hM₀]; linarith [le_max_right |U| |W|]
    have hua : |u q| ≤ M₀ := abs_le.2 ⟨by linarith [neg_abs_le W], by linarith [le_abs_self U]⟩
    have hwa : |w q| ≤ M₀ := abs_le.2 ⟨by linarith [neg_abs_le W], by linarith [le_abs_self U]⟩
    have hf := hLip q hqQ (u q) (w q) hua hwa
    rw [abs_of_pos (sub_pos.2 huw)] at hf
    exact aeComparison_pointwise hq1 hq2 ((le_abs_self _).trans hf)
      (aeBarrier_ineq q hε0 hm0.le (hBb q hqQ hq.1.2) hqQ.2.le hk)
  have hmax := rect_weak_max_of_bdd_w21p hPd (by linarith : t₀ < t₀ + δ) hδ0
    (by linarith : δ ≤ R) (fun q hq => hBb q (hsub hq) hq.1.2) hineq
    (fun y' hy' => hδ (t₀ + δ) y' ⟨by linarith, by linarith⟩ ⟨by linarith [hy'.1], hy'.2⟩
      (Or.inl (by linarith)))
    (fun t' ht' => hδ t' δ ⟨by linarith [ht'.1], ht'.2⟩ ⟨hδ0.le, by linarith⟩
      (Or.inr hδ1))
    (fun t' ht' => by
      have hqS : ((t', R) : ℝ × ℝ) ∈ Icc t₀ T ×ˢ Ici (0 : ℝ) :=
        ⟨⟨by linarith [ht'.1], ht'.2⟩, mem_Ici.2 (by linarith)⟩
      have h1 := hUq _ hqS
      have h2 := hWq _ hqS
      have h3 := aeBarrier_ge (t₀ := t₀) (k := k) (ε := ε) (m := m₀) (q := (t', R)) hk0
        (by simp only; linarith [ht'.1]) hε0.le hm0.le
      simp only at h3 ⊢
      linarith [le_abs_self (U - W)])
    (t, y) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hRy.le⟩⟩
  have hΦt : aeBarrier t₀ k ε m₀ (t, y) = es * (ε * (1 + y ^ 2)) + es * m₀ := by
    rw [aeBarrier, hes]; ring
  rw [hΦt, hεeq] at hmax
  have : es * m₀ ≤ E * m₀ := mul_le_mul_of_nonneg_right hesE hm0.le
  linarith

/-- **Comparison, subsolution in `W^{2,1}_{∞,loc}`.** `w21Comparison_of_bdd` with a weak
subsolution `u` in the class `IsAESub` (a barrier) and a supersolution `w` in
`W^{2,1}_{p,loc}`. -/
theorem w21Comparison_of_bdd_aeSub {t₀ : ℝ} {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ}
    {u w : ℝ × ℝ → ℝ}
    (hbdd : ∀ T : ℝ, ∃ B : ℝ, ∀ p ∈ quadrant t₀, p.1 ≤ T → |b p| ≤ B)
    (hlip : ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ quadrant t₀, ∀ z z' : ℝ, |z| ≤ M → |z'| ≤ M →
      |f p z - f p z'| ≤ L * |z - z'|)
    (hu : IsAESub b f u t₀) (hw : w21Super b f w t₀)
    (hub : ∀ T : ℝ, BddAbove (u '' (Icc t₀ T ×ˢ Ici 0)))
    (hwb : ∀ T : ℝ, BddBelow (w '' (Icc t₀ T ×ˢ Ici 0)))
    (h0 : ∀ y, 0 ≤ y → u (t₀, y) ≤ w (t₀, y))
    (hb : ∀ t, t₀ ≤ t → u (t, 0) ≤ w (t, 0)) :
    ∀ t y, t₀ ≤ t → 0 ≤ y → u (t, y) ≤ w (t, y) :=
  w21Comparison_of_bdd hbdd hlip (w21Sub_of_isAESub hu) hw hub hwb h0 hb

/-- **Comparison, supersolution in `W^{2,1}_{∞,loc}`.** `w21Comparison_of_bdd` with a
subsolution `u` in `W^{2,1}_{p,loc}` and a weak supersolution `w` in the class `IsAESuper`
(a barrier). -/
theorem w21Comparison_of_bdd_aeSuper {t₀ : ℝ} {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ}
    {u w : ℝ × ℝ → ℝ}
    (hbdd : ∀ T : ℝ, ∃ B : ℝ, ∀ p ∈ quadrant t₀, p.1 ≤ T → |b p| ≤ B)
    (hlip : ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ quadrant t₀, ∀ z z' : ℝ, |z| ≤ M → |z'| ≤ M →
      |f p z - f p z'| ≤ L * |z - z'|)
    (hu : w21Sub b f u t₀) (hw : IsAESuper b f w t₀)
    (hub : ∀ T : ℝ, BddAbove (u '' (Icc t₀ T ×ˢ Ici 0)))
    (hwb : ∀ T : ℝ, BddBelow (w '' (Icc t₀ T ×ˢ Ici 0)))
    (h0 : ∀ y, 0 ≤ y → u (t₀, y) ≤ w (t₀, y))
    (hb : ∀ t, t₀ ≤ t → u (t, 0) ≤ w (t, 0)) :
    ∀ t y, t₀ ≤ t → 0 ≤ y → u (t, y) ≤ w (t, y) :=
  w21Comparison_of_bdd hbdd hlip hu (w21Super_of_isAESuper hw) hub hwb h0 hb

/-- **Comparison of a barrier with a strong supersolution in the class of `n`.**
`w21Comparison_of_bdd` with a weak subsolution `u` in the class `IsAESub` and a supersolution
`w` in the class `IsW21pSuper`. -/
theorem w21Comparison_of_bdd_isW21pSuper {t₀ : ℝ} {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ}
    {u w : ℝ × ℝ → ℝ}
    (hbdd : ∀ T : ℝ, ∃ B : ℝ, ∀ p ∈ quadrant t₀, p.1 ≤ T → |b p| ≤ B)
    (hlip : ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ quadrant t₀, ∀ z z' : ℝ, |z| ≤ M → |z'| ≤ M →
      |f p z - f p z'| ≤ L * |z - z'|)
    (hu : IsAESub b f u t₀) (hw : IsW21pSuper b f w t₀)
    (hub : ∀ T : ℝ, BddAbove (u '' (Icc t₀ T ×ˢ Ici 0)))
    (hwb : ∀ T : ℝ, BddBelow (w '' (Icc t₀ T ×ˢ Ici 0)))
    (h0 : ∀ y, 0 ≤ y → u (t₀, y) ≤ w (t₀, y))
    (hb : ∀ t, t₀ ≤ t → u (t, 0) ≤ w (t, 0)) :
    ∀ t y, t₀ ≤ t → 0 ≤ y → u (t, y) ≤ w (t, y) :=
  w21Comparison_of_bdd hbdd hlip (w21Sub_of_isAESub hu) (w21Super_of_isW21pSuper hw)
    hub hwb h0 hb

/-- **The solution of the Cauchy problem as a sub- and supersolution.** If
`IsCauchySol g s n₀ n`, then on every quadrant `{t > t₀, x > X}` with `t₀ > 0`, the function
`v(t, y) = n(t, X + y)` is both a subsolution and a supersolution in `W^{2,1}_{p,loc}` of
`v_t = v_yy + 0 · v_y + v (g(X + y − s(t)) − v)` (field `IsCauchySol.strong`). -/
theorem cauchy_w21Sub_and_w21Super {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ}
    (hn : IsCauchySol g s n₀ n) (X t₀ : ℝ) (ht₀ : 0 < t₀) :
    w21Sub (fun _ => 0) (fun q z => z * (g (X + q.2 - s q.1) - z))
        (fun q => n (q.1, X + q.2)) t₀ ∧
      w21Super (fun _ => 0) (fun q z => z * (g (X + q.2 - s q.1) - z))
        (fun q => n (q.1, X + q.2)) t₀ := by
  obtain ⟨vt, vy, vyy, hv, heq⟩ := hn.strong X t₀ ht₀
  refine ⟨⟨vt, vy, vyy, hv, ?_⟩, ⟨vt, vy, vyy, hv, ?_⟩⟩
  · filter_upwards [heq] with q hq
    linarith
  · filter_upwards [heq] with q hq
    linarith

/-- **The combination `n_t − n_xx` is bounded.** If
`IsCauchySol g s n₀ n` and `0 ≤ g ≤ 1`, then on every quadrant `{t > t₀ > 0, x > X}` any
witnesses `vt, vy, vyy` of `IsCauchySol.strong` satisfy `|vt − vyy| ≤ 1` a.e.: indeed
`vt − vyy = n (g − n)` with `0 ≤ n ≤ 1`, `0 ≤ g ≤ 1`. (`vt`, `vyy` separately are only in
`L^p_loc`.) -/
theorem cauchy_heatOp_bdd {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ}
    (hn : IsCauchySol g s n₀ n) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (X t₀ : ℝ) (ht₀ : 0 < t₀) (vt vy vyy : ℝ × ℝ → ℝ)
    (hv : HasW21pDerivs (fun q => n (q.1, X + q.2)) vt vy vyy t₀ ∧
      ∀ᵐ q ∂(volume.restrict (quadrant t₀)),
        vt q - vyy q = n (q.1, X + q.2) * (g (X + q.2 - s q.1) - n (q.1, X + q.2))) :
    ∀ᵐ q ∂(volume.restrict (quadrant t₀)), |vt q - vyy q| ≤ 1 := by
  filter_upwards [hv.2, ae_restrict_mem (measurableSet_quadrant t₀)] with q hq hqQ
  have hq1 : 0 < q.1 := ht₀.trans hqQ.1
  have h0 := hn.nonneg q.1 (X + q.2) hq1
  have h1 := hn.le_one q.1 (X + q.2) hq1
  have hg0' := hg0 (X + q.2 - s q.1)
  have hg1' := hg1 (X + q.2 - s q.1)
  rw [hq]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- **The solution of the Cauchy problem is in the class `IsW21pSuper`.** If
`IsCauchySol g s n₀ n` and `0 ≤ g ≤ 1`, then on every quadrant `{t > t₀ > 0, x > X}`,
`v(t, y) = n(t, X + y)` is a strong supersolution in `W^{2,1}_{p,loc}` (`IsW21pSuper`) with
drift `0` and reaction `z (g(X + y − s(t)) − z)`; the local bound is
`|v_t − v_yy| ≤ 1` (`cauchy_heatOp_bdd`). -/
theorem cauchy_isW21pSuper {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ}
    (hn : IsCauchySol g s n₀ n) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (X t₀ : ℝ) (ht₀ : 0 < t₀) :
    IsW21pSuper (fun _ => 0) (fun q z => z * (g (X + q.2 - s q.1) - z))
      (fun q => n (q.1, X + q.2)) t₀ := by
  obtain ⟨vt, vy, vyy, hv, heq⟩ := hn.strong X t₀ ht₀
  have hbd := cauchy_heatOp_bdd hn hg0 hg1 X t₀ ht₀ vt vy vyy ⟨hv, heq⟩
  refine ⟨vt, vy, vyy, hv, fun K _ hKq => ⟨1, ?_⟩, ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hKq hbd] with q hq
    rwa [zero_mul, sub_zero]
  · filter_upwards [heq] with q hq
    linarith

end ReactionDiffusionLib.Cauchy
