/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.WeakMaxPrinRectangle

/-!
# Comparison principle for weak sub- and supersolutions on the quadrant

`aeComparison`: if `u` is a weak subsolution and `w` a weak supersolution
(`IsAESub`, `IsAESuper`) on `quadrant t₀`, the coefficients satisfy `CoeffHyp`, `u` is bounded
above and `w` below on each strip `[t₀, T] × [0, ∞)`, and `u ≤ w` on `{t = t₀} ∪ {y = 0}`,
then `u ≤ w` on `[t₀, ∞) × [0, ∞)`. It is a corollary of `aeComparison_of_bdd`, which only
assumes `b` bounded on each strip `t ≤ T` (no continuity, no measurability).

Proof. The edges `t = t₀` and `y = 0` are hypotheses. Suppose `z* = u − w > 0` at an
interior point `(t*, y*)`. Let `T = t* + 1`, `U ≥ u` and `W ≤ w` on the strip
`[t₀, T] × [0, ∞)`, `L ≥ 0` the Lipschitz constant of `f` on `[−M₀, M₀]` with
`M₀ = max |U| |W| + 1`, `B ≥ 0` a bound on `|b|` for `t ≤ T`, and `k = L + B + 2`.
* The barrier `Φ = e^{k(t − t₀)} (ε(1 + y²) + m₀)` (`aeBarrier`) is smooth, and
  `Φ_t − Φ_yy − b Φ_y ≥ L Φ` for `y ≥ 0`, `|b| ≤ B` (`aeBarrier_ineq`).
* `P = u − w − Φ` has weak derivatives (`hasAEDerivs_sub`, `hasAEDerivs_aeBarrier`), and
  a.e. on any rectangle in the quadrant with `t ≤ T`, `P > 0` implies
  `P_t − P_yy − b P_y ≤ L P` (`aeComparison_pointwise` with the Lipschitz bound, valid as
  `W ≤ w < u ≤ U`). No measurability of `f` is needed.
* For `R` large `P < 0` on `y = R`; `P ≤ −m₀` on `{t = t₀} ∪ {y = 0}`, so by uniform
  continuity `P ≤ 0` where `t ≤ t₀ + δ` or `y ≤ δ` (`aeComparison_exists_delta_edges`).
* The weak maximum principle `rect_weak_max` on `[t₀ + δ, T] × [δ, R]` gives
  `P(t*, y*) ≤ 0`, i.e. `z* ≤ ε e^{k(t*−t₀)} (1 + y*²) + e^{k(t*−t₀)} m₀ ≤ z*/2 + z*/4`
  for the chosen `ε`, `m₀`: a contradiction.
-/

public section

namespace ReactionDiffusionLib.Cauchy
open Set Filter Topology MeasureTheory ReactionDiffusionLib.Comparison

/-- `|a − b| ≤ M₁ + M₂` when `|a| ≤ M₁` and `|b| ≤ M₂`. -/
private theorem aeCmp_abs_sub_le {a b M₁ M₂ : ℝ} (h1 : |a| ≤ M₁) (h2 : |b| ≤ M₂) :
    |a - b| ≤ M₁ + M₂ :=
  abs_sub_le_iff.2 ⟨by linarith [le_abs_self a, neg_abs_le b],
    by linarith [neg_abs_le a, le_abs_self b]⟩

/-- Weak derivatives of a difference are the differences of the weak derivatives. -/
theorem hasAEDerivs_sub {v vt vy vyy w wt wy wyy : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hv : HasAEDerivs v vt vy vyy t₀) (hw : HasAEDerivs w wt wy wyy t₀) :
    HasAEDerivs (fun q => v q - w q) (fun q => vt q - wt q) (fun q => vy q - wy q)
      (fun q => vyy q - wyy q) t₀ where
  continuousOn := hv.continuousOn.sub hw.continuousOn
  hasDerivAt_y t y ht hy := (hv.hasDerivAt_y t y ht hy).sub (hw.hasDerivAt_y t y ht hy)
  intervalIntegrable_t y t₁ t₂ h0 h1 h2 :=
    (hv.intervalIntegrable_t y t₁ t₂ h0 h1 h2).sub (hw.intervalIntegrable_t y t₁ t₂ h0 h1 h2)
  eq_integral_t y t₁ t₂ h0 h1 h2 := by
    rw [intervalIntegral.integral_sub (hv.intervalIntegrable_t y t₁ t₂ h0 h1 h2)
      (hw.intervalIntegrable_t y t₁ t₂ h0 h1 h2), ← hv.eq_integral_t y t₁ t₂ h0 h1 h2,
      ← hw.eq_integral_t y t₁ t₂ h0 h1 h2]
    ring
  intervalIntegrable_yy t y₁ y₂ h0 h1 h2 :=
    (hv.intervalIntegrable_yy t y₁ y₂ h0 h1 h2).sub (hw.intervalIntegrable_yy t y₁ y₂ h0 h1 h2)
  eq_integral_yy t y₁ y₂ h0 h1 h2 := by
    rw [intervalIntegral.integral_sub (hv.intervalIntegrable_yy t y₁ y₂ h0 h1 h2)
      (hw.intervalIntegrable_yy t y₁ y₂ h0 h1 h2), ← hv.eq_integral_yy t y₁ y₂ h0 h1 h2,
      ← hw.eq_integral_yy t y₁ y₂ h0 h1 h2]
    ring
  aemeasurable_t := hv.aemeasurable_t.sub hw.aemeasurable_t
  aemeasurable_yy := hv.aemeasurable_yy.sub hw.aemeasurable_yy
  bddOnCompact K hK hKq := by
    obtain ⟨M₁, h₁⟩ := hv.bddOnCompact K hK hKq
    obtain ⟨M₂, h₂⟩ := hw.bddOnCompact K hK hKq
    exact ⟨M₁ + M₂, fun q hq =>
      ⟨aeCmp_abs_sub_le (h₁ q hq).1 (h₂ q hq).1, aeCmp_abs_sub_le (h₁ q hq).2 (h₂ q hq).2⟩⟩

/-- A function on `ℝ × ℝ` with continuous classical derivatives `v_t`, `v_y`, `v_yy`
everywhere has these as weak derivatives on any quadrant. -/
theorem hasAEDerivs_of_continuous {v vt vy vyy : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hv : Continuous v) (hvt : Continuous vt) (hvyy : Continuous vyy)
    (ht : ∀ s y, HasDerivAt (fun s => v (s, y)) (vt (s, y)) s)
    (hy : ∀ t z, HasDerivAt (fun z => v (t, z)) (vy (t, z)) z)
    (hyy : ∀ t z, HasDerivAt (fun z => vy (t, z)) (vyy (t, z)) z) :
    HasAEDerivs v vt vy vyy t₀ := by
  refine hasAEDerivs_of_ftc hv.continuousOn (fun t y _ _ => hy t y)
    (fun y t₁ t₂ _ _ _ => ftc_of_hasDerivAt_of_continuousOn (fun s _ => ht s y)
      (hvt.comp (continuous_id.prodMk continuous_const)).continuousOn)
    (fun t y₁ y₂ _ _ _ => ftc_of_hasDerivAt_of_continuousOn (fun z _ => hyy t z)
      (hvyy.comp (continuous_const.prodMk continuous_id)).continuousOn)
    hvt.aemeasurable hvyy.aemeasurable fun K hK _ => ?_
  obtain ⟨M₁, h₁⟩ := exists_abs_le_of_continuousOn hK (subset_univ K) hvt.continuousOn
  obtain ⟨M₂, h₂⟩ := exists_abs_le_of_continuousOn hK (subset_univ K) hvyy.continuousOn
  exact ⟨max M₁ M₂, fun q hq => ⟨(h₁ q hq).trans (le_max_left _ _),
    (h₂ q hq).trans (le_max_right _ _)⟩⟩

/-- The barrier `Φ(t, y) = e^{k(t − t₀)} (ε(1 + y²) + m)`. -/
@[expose] noncomputable def aeBarrier (t₀ k ε m : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (k * (q.1 - t₀)) * (ε * (1 + q.2 ^ 2) + m)

/-- Derivatives of the barrier: `Φ_t = kΦ`, `Φ_y = e^{k(t−t₀)} 2εy`,
`Φ_yy = e^{k(t−t₀)} 2ε`. -/
theorem hasAEDerivs_aeBarrier (t₀ k ε m : ℝ) :
    HasAEDerivs (aeBarrier t₀ k ε m) (fun q => k * aeBarrier t₀ k ε m q)
      (fun q => Real.exp (k * (q.1 - t₀)) * (2 * ε * q.2))
      (fun q => Real.exp (k * (q.1 - t₀)) * (2 * ε)) t₀ := by
  unfold aeBarrier
  refine hasAEDerivs_of_continuous (by fun_prop) (by fun_prop) (by fun_prop)
    (fun s y => ?_) (fun t z => ?_) (fun t z => ?_)
  · have h := (((hasDerivAt_id' s).sub_const t₀).const_mul k).exp.mul_const
      (ε * (1 + y ^ 2) + m)
    convert h using 1; simp only; ring
  · have h := (((hasDerivAt_pow 2 z).const_add 1).const_mul ε).add_const m |>.const_mul
      (Real.exp (k * (t - t₀)))
    convert h using 1; ring
  · have h := ((hasDerivAt_id' z).const_mul (2 * ε)).const_mul (Real.exp (k * (t - t₀)))
    convert h using 1; simp only; ring

/-- The barrier is positive when `ε ≥ 0` and `m > 0`. -/
theorem aeBarrier_pos {t₀ k ε m : ℝ} (q : ℝ × ℝ) (hε : 0 ≤ ε) (hm : 0 < m) :
    0 < aeBarrier t₀ k ε m q := by
  unfold aeBarrier
  have := Real.exp_pos (k * (q.1 - t₀))
  positivity

/-- For `t ≥ t₀` and `k ≥ 0`: `Φ(t, y) ≥ ε(1 + y²) + m`. -/
theorem aeBarrier_ge {t₀ k ε m : ℝ} {q : ℝ × ℝ} (hk : 0 ≤ k) (ht : t₀ ≤ q.1) (hε : 0 ≤ ε)
    (hm : 0 ≤ m) : ε * (1 + q.2 ^ 2) + m ≤ aeBarrier t₀ k ε m q := by
  unfold aeBarrier
  have h1 : 1 ≤ Real.exp (k * (q.1 - t₀)) :=
    Real.one_le_exp (mul_nonneg hk (sub_nonneg.2 ht))
  have h2 : 0 ≤ ε * (1 + q.2 ^ 2) + m := by positivity
  nlinarith

/-- Barrier inequality: for `y ≥ 0`, `|b| ≤ B` and `k = L + B + 2`,
`LΦ ≤ Φ_t − Φ_yy − bΦ_y` (uses `2|y| ≤ 1 + y²`). -/
theorem aeBarrier_ineq {t₀ k ε m L B bq : ℝ} (q : ℝ × ℝ) (hε : 0 < ε) (hm : 0 ≤ m)
    (hB : |bq| ≤ B) (hy : 0 ≤ q.2) (hk : k = L + B + 2) :
    L * aeBarrier t₀ k ε m q ≤ k * aeBarrier t₀ k ε m q - Real.exp (k * (q.1 - t₀)) * (2 * ε)
      - bq * (Real.exp (k * (q.1 - t₀)) * (2 * ε * q.2)) := by
  have he := Real.exp_pos (k * (q.1 - t₀))
  have hb1 : bq ≤ B := (le_abs_self _).trans hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have inner : 0 ≤ (B + 2) * (ε * (1 + q.2 ^ 2) + m) - 2 * ε - bq * (2 * ε * q.2) := by
    nlinarith [mul_nonneg (mul_nonneg hε.le hB0) (sq_nonneg (1 - q.2)),
      mul_nonneg (mul_nonneg hε.le hy) (sub_nonneg.2 hb1), mul_nonneg hε.le (sq_nonneg q.2),
      mul_nonneg hB0 hm]
  unfold aeBarrier
  subst hk
  nlinarith [mul_nonneg he.le inner]

/-- Uniform continuity: if `P` is continuous on `[t₀, T] × [0, R]` and `P ≤ −m < 0` on the
edges `t = t₀` and `y = 0`, then `P ≤ 0` on the strips `t ≤ t₀ + δ` and `y ≤ δ`. -/
theorem aeComparison_exists_delta_edges {P : ℝ × ℝ → ℝ} {t₀ T R m : ℝ}
    (hP : ContinuousOn P (Icc t₀ T ×ˢ Icc 0 R)) (hm : 0 < m)
    (hl : ∀ y ∈ Icc 0 R, P (t₀, y) ≤ -m) (hbot : ∀ t ∈ Icc t₀ T, P (t, 0) ≤ -m) :
    ∃ δ > 0, ∀ t y, t ∈ Icc t₀ T → y ∈ Icc 0 R → (t ≤ t₀ + δ ∨ y ≤ δ) → P (t, y) ≤ 0 := by
  have hK : IsCompact (Icc t₀ T ×ˢ Icc (0 : ℝ) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, h⟩ :=
    Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hP) m hm
  refine ⟨δ / 2, half_pos hδ, fun t y ht hy hor => ?_⟩
  rcases hor with h1 | h1
  · have hd : dist (t, y) (t₀, y) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
        abs_of_nonneg (by linarith [ht.1])]
      exact max_lt (by linarith) hδ
    have h2 := h (t, y) ⟨ht, hy⟩ (t₀, y) ⟨⟨le_rfl, ht.1.trans ht.2⟩, hy⟩ hd
    rw [Real.dist_eq] at h2
    linarith [(abs_sub_lt_iff.1 h2).1, hl y hy]
  · have hd : dist (t, y) (t, 0) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero,
        abs_of_nonneg hy.1]
      exact max_lt hδ (by linarith)
    have h2 := h (t, y) ⟨ht, hy⟩ (t, 0) ⟨ht, ⟨le_rfl, hy.1.trans hy.2⟩⟩ hd
    rw [Real.dist_eq] at h2
    linarith [(abs_sub_lt_iff.1 h2).1, hbot t ht]

/-- Pointwise algebra: subtracting the sub/supersolution inequalities and the barrier
inequality gives `P_t − P_yy − b P_y ≤ L (P − 0)` for `P = u − w − Φ`. -/
theorem aeComparison_pointwise {ut uyy uy wt wyy wy fu fw bq L u w Φ Φt Φy Φyy : ℝ}
    (hus : ut - uyy - bq * uy - fu ≤ 0) (hws : 0 ≤ wt - wyy - bq * wy - fw)
    (hf : fu - fw ≤ L * (u - w)) (hΦ : L * Φ ≤ Φt - Φyy - bq * Φy) :
    (ut - wt - Φt) - (uyy - wyy - Φyy) - bq * (uy - wy - Φy) ≤ L * (u - w - Φ - 0) := by
  linarith

/-- **Comparison principle with a bounded drift.** As `aeComparison`, but the drift `b` is
only assumed bounded on each strip `t ≤ T` of the quadrant: no continuity and no
measurability of `b` (nor of `f` in the point) is needed. `f` is locally Lipschitz in `z`,
uniformly over the quadrant (the field `CoeffHyp.lip_f`). -/
theorem aeComparison_of_bdd {t₀ : ℝ} {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {u w : ℝ × ℝ → ℝ}
    (hbdd : ∀ T : ℝ, ∃ B : ℝ, ∀ p ∈ quadrant t₀, p.1 ≤ T → |b p| ≤ B)
    (hlip : ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ quadrant t₀, ∀ z z' : ℝ, |z| ≤ M → |z'| ≤ M →
      |f p z - f p z'| ≤ L * |z - z'|)
    (hu : IsAESub b f u t₀) (hw : IsAESuper b f w t₀)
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
  have hPd := hasAEDerivs_sub (hasAEDerivs_sub hu' hw') (hasAEDerivs_aeBarrier t₀ k ε m₀)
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
  have hmax := rect_weak_max_of_bdd hPd (by linarith : t₀ < t₀ + δ) hδ0 (by linarith : δ ≤ R)
    (fun q hq => hBb q (hsub hq) hq.1.2) hineq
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

/-- **Comparison principle** for a weak subsolution `u` and a weak supersolution `w` on the
quadrant, bounded on strips, with `u ≤ w` on `{t = t₀} ∪ {y = 0}`. The continuity of `b`
in `CoeffHyp` is not used (`aeComparison_of_bdd`). -/
theorem aeComparison {t₀ : ℝ} {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {u w : ℝ × ℝ → ℝ}
    (hcoef : CoeffHyp b f (quadrant t₀)) (hu : IsAESub b f u t₀) (hw : IsAESuper b f w t₀)
    (hub : ∀ T : ℝ, BddAbove (u '' (Icc t₀ T ×ˢ Ici 0)))
    (hwb : ∀ T : ℝ, BddBelow (w '' (Icc t₀ T ×ˢ Ici 0)))
    (h0 : ∀ y, 0 ≤ y → u (t₀, y) ≤ w (t₀, y))
    (hb : ∀ t, t₀ ≤ t → u (t, 0) ≤ w (t, 0)) :
    ∀ t y, t₀ ≤ t → 0 ≤ y → u (t, y) ≤ w (t, y) :=
  aeComparison_of_bdd hcoef.bdd_b hcoef.lip_f hu hw hub hwb h0 hb

end ReactionDiffusionLib.Cauchy
