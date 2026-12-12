/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.TimeLipKernelEstimates

/-!
# Time regularity of mild solutions in the moving frame: the one-step estimate

`IsMildSolution g s n₀ n` collects the fields of `IsCauchySol` other than `strong`
(bounds `0 ≤ n ≤ 1` and the Duhamel formula), plus continuity of `n` for `t > 0`. The
time-Lipschitz estimates are the first step towards `strong`.

Main result here, `mild_movingFrame_timeLip_step`: for `t = t₁ + T`, a time step `h > 0`, and
`d(τ, ζ) = n(τ + h, ζ + s(τ + h) − s(τ)) − n(τ, ζ)` (the time increment in the frame moving with
the shift), if `|d(t₁ + σ, ·)| ≤ e(σ)` for `0 < σ < T`, then
`|d(t, x)| ≤ (96/T + 2S/√T + 1 + 2LT√T) h + 2 ∫₀ᵀ e`,
where `|s'| ≤ S` and `s'` is `L`-Lipschitz on `(0, B]`, `t + h ≤ B`.

Proof: both `n(t + h, ·)` and `n(t, ·)` are written by the Duhamel formula restarted at `t₁`.
In the frame moving with the shift, the environment `g(· − s)` does not depend on time, so the
difference of the reaction terms is `≤ 2|d|`. The kernels differ by a time step `h`
(`heatConv_time_le`, the smoothing estimate) and by space shifts of size `O(h)`
(`heatConv_shift_lipschitz`).
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory

/-- **Mild solution** of `n_t − n_xx = n(g(x − s(t)) − n)`, `n(0, ·) = n₀`: `n` is continuous
for `t > 0`, takes values in `[0, 1]`, and satisfies the Duhamel formula. These are the fields
of `IsCauchySol` other than `strong`, plus continuity. -/
structure IsMildSolution (g s n₀ : ℝ → ℝ) (n : ℝ × ℝ → ℝ) : Prop where
  /-- `n` is continuous on `t > 0`. -/
  continuousOn : ContinuousOn n (Ioi 0 ×ˢ univ)
  /-- `0 ≤ n` for `t > 0`. -/
  nonneg : ∀ t x, 0 < t → 0 ≤ n (t, x)
  /-- `n ≤ 1` for `t > 0`. -/
  le_one : ∀ t x, 0 < t → n (t, x) ≤ 1
  /-- The Duhamel formula. -/
  duhamel : ∀ t x, 0 < t →
    n (t, x) = (∫ z, heatKernel t (x - z) * n₀ z) +
      ∫ τ in (0 : ℝ)..t, ∫ z, heatKernel (t - τ) (x - z) * (n (τ, z) * (g (z - s τ) - n (τ, z)))

/-- The reaction term `n (g(x − s(t)) − n)`, made globally measurable by cutting `n` and `s`
off for `t ≤ 0`. -/
@[expose] noncomputable def cutoffReaction (g s : ℝ → ℝ) (n : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (Ioi 0 ×ˢ univ).indicator n q *
    (g (q.2 - (Ioi (0:ℝ)).indicator s q.1) - (Ioi 0 ×ˢ univ).indicator n q)

lemma cutoffReaction_of_pos {g s : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {t : ℝ} (ht : 0 < t) (z : ℝ) :
    cutoffReaction g s n (t, z) = n (t, z) * (g (z - s t) - n (t, z)) := by
  have h1 : ((t, z) : ℝ × ℝ) ∈ (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) := ⟨ht, mem_univ _⟩
  have h2 : t ∈ Ioi (0:ℝ) := ht
  simp only [cutoffReaction, Set.indicator_of_mem h1, Set.indicator_of_mem h2]

/-- Measurability and bounds of the cut-off solution and reaction term. -/
lemma cutoffReaction_props {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hn : IsMildSolution g s n₀ n) :
    Measurable ((Ioi 0 ×ˢ univ).indicator n) ∧
    (∀ q, 0 ≤ (Ioi 0 ×ˢ univ).indicator n q ∧ (Ioi 0 ×ˢ univ).indicator n q ≤ 1) ∧
    Measurable (cutoffReaction g s n) ∧ (∀ q, |cutoffReaction g s n q| ≤ 1) := by
  set Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ with hQ
  have hQm : MeasurableSet Q := measurableSet_Ioi.prod MeasurableSet.univ
  have hmemQ : ∀ q : ℝ × ℝ, q ∈ Q ↔ 0 < q.1 := fun q => by simp [hQ]
  have hmm : Measurable (Q.indicator n) := measurable_indicator_of_continuousOn hn.continuousOn hQm
  have hrm : Measurable ((Ioi (0:ℝ)).indicator s) :=
      measurable_indicator_of_continuousOn hs measurableSet_Ioi
  have hmb : ∀ q, 0 ≤ Q.indicator n q ∧ Q.indicator n q ≤ 1 := by
    intro q
    by_cases hq : q ∈ Q
    · rw [Set.indicator_of_mem hq]
      exact ⟨hn.nonneg q.1 q.2 ((hmemQ q).1 hq), hn.le_one q.1 q.2 ((hmemQ q).1 hq)⟩
    · rw [Set.indicator_of_notMem hq]; exact ⟨le_rfl, zero_le_one⟩
  refine ⟨hmm, hmb, ?_, fun q => ?_⟩
  · unfold cutoffReaction; fun_prop
  · have h1 := hmb q
    have h2 := hg01 (q.2 - (Ioi (0:ℝ)).indicator s q.1)
    unfold cutoffReaction
    rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- **The Duhamel formula restarted at `t₁ > 0`.** -/
theorem cauchy_duhamel_restart {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1) (hn : IsMildSolution g s n₀ n)
    {t₁ : ℝ} (ht₁ : 0 < t₁) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    n (t₁ + T, x) = heatConv T (fun y => n (t₁, y)) x +
      ∫ τ in (0:ℝ)..T, ∫ z, heatKernel (T - τ) (x - z) * cutoffReaction g s n (t₁ + τ, z) := by
  obtain ⟨hNm, hN01, hFm, hFM⟩ := cutoffReaction_props hg hg01 hs hn
  set Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ with hQ
  have hpos : ∀ t y, 0 < t → Q.indicator n (t, y) = n (t, y) := fun t y ht =>
    Set.indicator_of_mem (show ((t, y) : ℝ × ℝ) ∈ Q from ⟨ht, mem_univ _⟩) _
  have hNM : ∀ q, |Q.indicator n q| ≤ 1 := fun q => by
    rw [abs_of_nonneg (hN01 q).1]; exact (hN01 q).2
  have hn₀M : ∀ z, |n₀ z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (hn₀01 z).1]; exact (hn₀01 z).2
  have hD : ∀ t x, 0 < t → Q.indicator n (t, x) = heatConv t n₀ x +
      duhamelTerm (cutoffReaction g s n) t x := by
    intro t x ht
    rw [hpos t x ht, hn.duhamel t x ht]
    unfold heatConv duhamelTerm
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le ht.le] at hτ
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [cutoffReaction_of_pos hτ.1]
  have h := duhamel_restart_at (u := Q.indicator n) hn₀ hn₀M hFm hFM hD ht₁ hT x
  rw [hpos _ _ (by linarith)] at h
  rw [h]
  congr 1
  unfold heatConv
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hpos t₁ z ht₁]

/-- A bound on the derivative of the shift gives a Lipschitz bound. -/
lemma shift_lipschitz_of_deriv_le {s s' : ℝ → ℝ}
    (hsd : ∀ t, 0 < t → HasDerivAt s (s' t) t) {B S : ℝ}
    (hS : ∀ t ∈ Ioc 0 B, |s' t| ≤ S) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ B) :
    |s b - s a| ≤ S * (b - a) := by
  have hd : ∀ r ∈ Icc a b, HasDerivWithinAt s (s' r) (Icc a b) r := fun r hr =>
    (hsd r (lt_of_lt_of_le ha hr.1)).hasDerivWithinAt
  have hbd : ∀ r ∈ Icc a b, ‖s' r‖ ≤ S := fun r hr => by
    rw [Real.norm_eq_abs]; exact hS r ⟨lt_of_lt_of_le ha hr.1, hr.2.trans hb⟩
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at h

/-- The increment `δ(r) = s(r + h) − s(r)` is Lipschitz with constant `L h`. -/
private lemma tl_delta_lip {s s' : ℝ → ℝ} (hsd : ∀ t, 0 < t → HasDerivAt s (s' t) t) {B L : ℝ}
    (hL : ∀ t ∈ Ioc 0 B, ∀ t' ∈ Ioc 0 B, |s' t - s' t'| ≤ L * |t - t'|) {h a b : ℝ}
    (hh : 0 ≤ h) (ha : 0 < a) (hab : a ≤ b) (hb : b + h ≤ B) :
    |(s (b + h) - s b) - (s (a + h) - s a)| ≤ L * h * (b - a) := by
  have hd : ∀ r ∈ Icc a b, HasDerivWithinAt (fun r => s (r + h) - s r)
      (s' (r + h) - s' r) (Icc a b) r := fun r hr => by
    have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
    exact ((HasDerivAt.comp_add_const r h (hsd (r + h) (by linarith))).sub
      (hsd r hr0)).hasDerivWithinAt
  have hbd : ∀ r ∈ Icc a b, ‖s' (r + h) - s' r‖ ≤ L * h := fun r hr => by
    have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
    have := hL (r + h) ⟨by linarith, by linarith [hr.2]⟩ r ⟨hr0, by linarith [hr.2]⟩
    rw [show r + h - r = h by ring, abs_of_nonneg hh] at this
    rw [Real.norm_eq_abs]; exact this
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at h

/-- **One step of the time-Lipschitz estimate in the moving frame** (see the module
docstring). -/
theorem mild_movingFrame_timeLip_step {g s s' n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hsd : ∀ t, 0 < t → HasDerivAt s (s' t) t)
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1) (hn : IsMildSolution g s n₀ n)
    {B S L : ℝ} (hL0 : 0 ≤ L) (hS : ∀ t ∈ Ioc 0 B, |s' t| ≤ S)
    (hL : ∀ t ∈ Ioc 0 B, ∀ t' ∈ Ioc 0 B, |s' t - s' t'| ≤ L * |t - t'|)
    {t₁ T h : ℝ} (ht₁ : 0 < t₁) (hT : 0 < T) (hh : 0 < h) (hB : t₁ + T + h ≤ B)
    {e : ℝ → ℝ} (he : IntervalIntegrable e volume 0 T)
    (hde : ∀ σ ∈ Ioo 0 T, ∀ ζ,
      |n (t₁ + σ + h, ζ + (s (t₁ + σ + h) - s (t₁ + σ))) - n (t₁ + σ, ζ)| ≤ e σ) (x : ℝ) :
    |n (t₁ + T + h, x + (s (t₁ + T + h) - s (t₁ + T))) - n (t₁ + T, x)| ≤
      (96 / T + 2 * S / Real.sqrt T + 1 + 2 * L * T * Real.sqrt T) * h +
        2 * ∫ σ in (0:ℝ)..T, e σ := by
  obtain ⟨hNm, hN01, hFm, hFM⟩ := cutoffReaction_props hg hg01 hs hn
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS B ⟨by linarith, le_rfl⟩)
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  -- the datum at time `t₁`
  have hφm : Measurable (fun y => n (t₁, y)) := by
    have : (fun y => n (t₁, y)) = fun y => (Ioi 0 ×ˢ univ).indicator n (t₁, y) := by
      funext y
      exact (Set.indicator_of_mem (show ((t₁, y) : ℝ × ℝ) ∈ Ioi (0:ℝ) ×ˢ (univ : Set ℝ) from
        ⟨ht₁, mem_univ _⟩) _).symm
    rw [this]
    exact hNm.comp measurable_prodMk_left
  have hφM : ∀ y, |n (t₁, y)| ≤ 1 := fun y => by
    rw [abs_of_nonneg (hn.nonneg t₁ y ht₁)]; exact hn.le_one t₁ y ht₁
  -- the increments of the shift
  have hδT : |s (t₁ + T + h) - s (t₁ + T)| ≤ S * h := by
    have := shift_lipschitz_of_deriv_le hsd hS (a := t₁ + T) (b := t₁ + T + h)
        (by linarith) (by linarith) hB
    rwa [show t₁ + T + h - (t₁ + T) = h by ring] at this
  -- the two restarted Duhamel formulas
  have e1 : n (t₁ + T + h, x + (s (t₁ + T + h) - s (t₁ + T))) =
      heatConv (T + h) (fun y => n (t₁, y)) (x + (s (t₁ + T + h) - s (t₁ + T))) +
        ∫ τ in (0:ℝ)..(T + h), ∫ z, heatKernel (T + h - τ)
          (x + (s (t₁ + T + h) - s (t₁ + T)) - z) * cutoffReaction g s n (t₁ + τ, z) := by
    have := cauchy_duhamel_restart hg hg01 hs hn₀ hn₀01 hn ht₁ (show 0 < T + h by linarith)
      (x + (s (t₁ + T + h) - s (t₁ + T)))
    rwa [← add_assoc] at this
  have e2 := cauchy_duhamel_restart hg hg01 hs hn₀ hn₀01 hn ht₁ hT x
  set X : ℝ := x + (s (t₁ + T + h) - s (t₁ + T)) with hX
  set J : ℝ → ℝ := fun τ => ∫ z, heatKernel (T + h - τ) (X - z) *
      cutoffReaction g s n (t₁ + τ, z) with hJ
  set Q : ℝ → ℝ := fun σ => ∫ z, heatKernel (T - σ) (x - z) *
      cutoffReaction g s n (t₁ + σ, z) with hQ
  have hHm : Measurable (fun q : ℝ × ℝ => cutoffReaction g s n (t₁ + q.1, q.2)) :=
    hFm.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hJm : StronglyMeasurable J :=
    stronglyMeasurable_heatConv_param (H := fun q : ℝ × ℝ =>
        cutoffReaction g s n (t₁ + q.1, q.2)) hHm (T + h) X
  have hJb : ∀ τ, |J τ| ≤ 1 := fun τ => dh_conv_abs_le _ _ (fun z => hFM _)
  have hJi : ∀ a b, IntervalIntegrable J volume a b :=
    intervalIntegrable_of_bdd_aestronglyMeasurable hJm.aestronglyMeasurable hJb
  have hQm : StronglyMeasurable Q :=
    stronglyMeasurable_heatConv_param (H := fun q : ℝ × ℝ =>
        cutoffReaction g s n (t₁ + q.1, q.2)) hHm T x
  have hQb : ∀ τ, |Q τ| ≤ 1 := fun τ => dh_conv_abs_le _ _ (fun z => hFM _)
  have hQi : ∀ a b, IntervalIntegrable Q volume a b :=
    intervalIntegrable_of_bdd_aestronglyMeasurable hQm.aestronglyMeasurable hQb
  have hJh_i : IntervalIntegrable (fun σ => J (σ + h)) volume 0 T :=
    intervalIntegrable_of_bdd_aestronglyMeasurable
      ((hJm.measurable.comp (measurable_id.add_const h)).aestronglyMeasurable)
      (fun σ => hJb _) 0 T
  have hsplit : ∫ τ in (0:ℝ)..(T + h), J τ =
      (∫ τ in (0:ℝ)..h, J τ) + ∫ σ in (0:ℝ)..T, J (σ + h) := by
    rw [intervalIntegral.integral_comp_add_right (fun τ => J τ) h, zero_add,
      intervalIntegral.integral_add_adjacent_intervals (hJi _ _) (hJi _ _)]
  have hJ0 : |∫ τ in (0:ℝ)..h, J τ| ≤ h := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := h) (f := J)
      (C := 1) (fun τ _ => by rw [Real.norm_eq_abs]; exact hJb τ)
    rwa [Real.norm_eq_abs, sub_zero, abs_of_pos hh, one_mul] at this
  have hd : n (t₁ + T + h, X) - n (t₁ + T, x) =
      (heatConv (T + h) (fun y => n (t₁, y)) X - heatConv T (fun y => n (t₁, y)) x) +
        (∫ τ in (0:ℝ)..h, J τ) + ∫ σ in (0:ℝ)..T, (J (σ + h) - Q σ) := by
    rw [e1, e2, intervalIntegral.integral_sub hJh_i (hQi 0 T)]
    have : ∫ τ in (0:ℝ)..(T + h), ∫ z, heatKernel (T + h - τ) (X - z) *
        cutoffReaction g s n (t₁ + τ, z) = ∫ τ in (0:ℝ)..(T + h), J τ := rfl
    rw [this, hsplit]
    have hq : ∫ τ in (0:ℝ)..T, ∫ z, heatKernel (T - τ) (x - z) * cutoffReaction g s n (t₁ + τ, z) =
        ∫ σ in (0:ℝ)..T, Q σ := rfl
    rw [hq]; ring
  -- pointwise bound of the integrand
  have hpt : ∀ σ ∈ Ioo 0 T, |J (σ + h) - Q σ| ≤ 2 * L * h * Real.sqrt T + 2 * e σ := by
    intro σ hσ
    have hTσ : 0 < T - σ := by linarith [hσ.2]
    set δσ : ℝ := s (t₁ + σ + h) - s (t₁ + σ) with hδσ
    set P : ℝ → ℝ := fun ζ => cutoffReaction g s n (t₁ + σ + h, ζ + δσ) with hP
    have hPm : Measurable P := hFm.comp (measurable_const.prodMk (measurable_id.add_const δσ))
    have hPM : ∀ ζ, |P ζ| ≤ 1 := fun ζ => hFM _
    set R : ℝ → ℝ := fun ζ => cutoffReaction g s n (t₁ + σ, ζ) with hR
    have hRm : Measurable R := hFm.comp measurable_prodMk_left
    have hRM : ∀ ζ, |R ζ| ≤ 1 := fun ζ => hFM _
    set a : ℝ := s (t₁ + T + h) - s (t₁ + T) - δσ with ha
    have hJσ : J (σ + h) = ∫ ζ, heatKernel (T - σ) (x + a - ζ) * P ζ := by
      change ∫ z, heatKernel (T + h - (σ + h)) (X - z) * cutoffReaction g s n (t₁ + (σ + h), z) = _
      rw [← integral_add_right_eq_self
        (fun z => heatKernel (T + h - (σ + h)) (X - z) * cutoffReaction g s n (t₁ + (σ + h), z)) δσ]
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      simp only [hP, hX, ha]
      rw [show T + h - (σ + h) = T - σ by ring,
        show x + (s (t₁ + T + h) - s (t₁ + T)) - (ζ + δσ) =
          x + (s (t₁ + T + h) - s (t₁ + T) - δσ) - ζ by ring,
        show t₁ + (σ + h) = t₁ + σ + h by ring]
    have hlip := heatConv_shift_lipschitz hTσ hPm.aestronglyMeasurable hPM x a
    have haa : |a| ≤ L * h * (T - σ) := by
      have := tl_delta_lip hsd hL hh.le (a := t₁ + σ) (b := t₁ + T) (by linarith [hσ.1])
        (by linarith [hσ.2]) (by linarith)
      rwa [show t₁ + T - (t₁ + σ) = T - σ by ring] at this
    have hsTσ : 0 < Real.sqrt (T - σ) := Real.sqrt_pos.2 hTσ
    have h1 : 2 * 1 / Real.sqrt (T - σ) * |a| ≤ 2 * L * h * Real.sqrt T := by
      calc 2 * 1 / Real.sqrt (T - σ) * |a|
          ≤ 2 * 1 / Real.sqrt (T - σ) * (L * h * (T - σ)) :=
            mul_le_mul_of_nonneg_left haa (by positivity)
        _ = 2 * L * h * ((T - σ) / Real.sqrt (T - σ)) := by ring
        _ = 2 * L * h * Real.sqrt (T - σ) := by rw [Real.div_sqrt]
        _ ≤ 2 * L * h * Real.sqrt T := by
            refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
            linarith [hσ.1]
    have hPR : ∀ ζ, |P ζ - R ζ| ≤ 2 * e σ := by
      intro ζ
      have hpos1 : 0 < t₁ + σ + h := by linarith [hσ.1]
      have hpos2 : 0 < t₁ + σ := by linarith [hσ.1]
      simp only [hP, hR]
      rw [cutoffReaction_of_pos hpos1, cutoffReaction_of_pos hpos2,
        show ζ + δσ - s (t₁ + σ + h) = ζ - s (t₁ + σ) by rw [hδσ]; ring]
      have hm := hde σ hσ ζ
      rw [← hδσ] at hm
      have m0 := hn.nonneg (t₁ + σ + h) (ζ + δσ) hpos1
      have m1 := hn.le_one (t₁ + σ + h) (ζ + δσ) hpos1
      have k0 := hn.nonneg (t₁ + σ) ζ hpos2
      have k1 := hn.le_one (t₁ + σ) ζ hpos2
      have G := hg01 (ζ - s (t₁ + σ))
      generalize n (t₁ + σ + h, ζ + δσ) = m at hm m0 m1 ⊢
      generalize n (t₁ + σ, ζ) = k at hm k0 k1 ⊢
      generalize g (ζ - s (t₁ + σ)) = G' at G ⊢
      rw [show m * (G' - m) - k * (G' - k) = (m - k) * (G' - m - k) by ring, abs_mul]
      have h2 : |G' - m - k| ≤ 2 := by rw [abs_le]; constructor <;> linarith [G.1, G.2]
      calc |m - k| * |G' - m - k| ≤ e σ * 2 :=
            mul_le_mul hm h2 (abs_nonneg _) ((abs_nonneg _).trans hm)
        _ = 2 * e σ := by ring
    have h2 : |(∫ ζ, heatKernel (T - σ) (x - ζ) * P ζ) - Q σ| ≤ 2 * e σ := by
      have hQσ : Q σ = ∫ ζ, heatKernel (T - σ) (x - ζ) * R ζ := rfl
      rw [hQσ, ← integral_sub (integrable_heatKernel_mul _ _ hPm.aestronglyMeasurable hPM)
        (integrable_heatKernel_mul _ _ hRm.aestronglyMeasurable hRM)]
      have := dh_conv_abs_le (T - σ) x (φ := fun ζ => P ζ - R ζ) hPR
      rwa [show (fun ζ => heatKernel (T - σ) (x - ζ) * (P ζ - R ζ)) =
        fun ζ => heatKernel (T - σ) (x - ζ) * P ζ - heatKernel (T - σ) (x - ζ) * R ζ from
        funext fun ζ => by ring] at this
    rw [hJσ]
    calc |(∫ ζ, heatKernel (T - σ) (x + a - ζ) * P ζ) - Q σ|
        ≤ |(∫ ζ, heatKernel (T - σ) (x + a - ζ) * P ζ) -
            ∫ ζ, heatKernel (T - σ) (x - ζ) * P ζ| +
          |(∫ ζ, heatKernel (T - σ) (x - ζ) * P ζ) - Q σ| := abs_sub_le _ _ _
      _ ≤ 2 * L * h * Real.sqrt T + 2 * e σ := add_le_add (hlip.trans h1) h2
  -- the integral of the pointwise bound
  have hI : |∫ σ in (0:ℝ)..T, (J (σ + h) - Q σ)| ≤
      2 * L * h * Real.sqrt T * T + 2 * ∫ σ in (0:ℝ)..T, e σ := by
    have hb : IntervalIntegrable (fun σ => 2 * L * h * Real.sqrt T + 2 * e σ) volume 0 T :=
      intervalIntegrable_const.add (he.const_mul 2)
    have := intervalIntegral.norm_integral_le_of_norm_le hT.le
      (f := fun σ => J (σ + h) - Q σ) (g := fun σ => 2 * L * h * Real.sqrt T + 2 * e σ)
      (by
        filter_upwards [(MeasureTheory.Measure.ae_ne MeasureTheory.volume) T] with σ hσT hσ
        rw [Real.norm_eq_abs]
        exact hpt σ ⟨hσ.1, lt_of_le_of_ne hσ.2 hσT⟩) hb
    rw [Real.norm_eq_abs, intervalIntegral.integral_add intervalIntegrable_const
      (he.const_mul 2), intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      sub_zero, smul_eq_mul] at this
    linarith
  -- the free part
  have hI0 : |heatConv (T + h) (fun y => n (t₁, y)) X - heatConv T (fun y => n (t₁, y)) x| ≤
      2 * S / Real.sqrt T * h + 96 / T * h := by
    have ht := heatConv_time_le hT hh hφm hφM x
    have hl := heatConv_shift_lipschitz (show 0 < T + h by linarith) hφm.aestronglyMeasurable hφM x
      (s (t₁ + T + h) - s (t₁ + T))
    have hsTh : Real.sqrt T ≤ Real.sqrt (T + h) := Real.sqrt_le_sqrt (by linarith)
    have h3 : 2 * 1 / Real.sqrt (T + h) * |s (t₁ + T + h) - s (t₁ + T)| ≤
        2 * S / Real.sqrt T * h := by
      calc 2 * 1 / Real.sqrt (T + h) * |s (t₁ + T + h) - s (t₁ + T)|
          ≤ 2 * 1 / Real.sqrt T * (S * h) := by
            refine mul_le_mul ?_ hδT (abs_nonneg _) (by positivity)
            exact div_le_div_of_nonneg_left (by norm_num) hsT hsTh
        _ = 2 * S / Real.sqrt T * h := by ring
    have hl' : |heatConv (T + h) (fun y => n (t₁, y)) X -
        heatConv (T + h) (fun y => n (t₁, y)) x| ≤ 2 * S / Real.sqrt T * h := hl.trans h3
    have ht' : |heatConv (T + h) (fun y => n (t₁, y)) x - heatConv T (fun y => n (t₁, y)) x| ≤
        96 / T * h := by
      refine ht.trans (le_of_eq ?_); ring
    exact (abs_sub_le _ _ _).trans (add_le_add hl' ht')
  rw [hd]
  have habs : ∀ p q r : ℝ, |p + q + r| ≤ |p| + |q| + |r| := fun p q r =>
    (abs_add_le _ _).trans (by linarith [abs_add_le p q])
  refine (habs _ _ _).trans ?_
  have hring : 2 * L * h * Real.sqrt T * T = 2 * L * T * Real.sqrt T * h := by ring
  linarith [hI0, hJ0, hI]

end ReactionDiffusionLib.Cauchy
