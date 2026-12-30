/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.MildSpaceRegularity

/-!
# Difference quotients of mild solutions

For a whole-line mild solution `st_Mild w Q a b M` of `w_t − w_xx = Q` (Duhamel formula restarted
at every time of `(a, b)`, `Q` bounded measurable):

* `lvCut a b F`: `F` cut off to the slab `(a, b) × ℝ`; `st_Mild_cut` builds a mild solution whose
  source is cut off, from bounds on the slab only;
* `lvDq_restart`: the space difference quotient `δ_k w = (w(·, · + k) − w)/k` satisfies the
  restarted Duhamel formula with source `δ_k Q`;
* `lv_dx_lip`: if `w(t, ·)` and `Q(t, ·)` are Lipschitz on the slab, then `w_x(t, ·)` is
  Lipschitz for `t ∈ (a + T, b)`, with the constant `lvC N T = 2N/√T + 4N√T`, `N = max L B`
  (`st_hasDerivAt_x` applied to `δ_k w`, uniformly in `k`);
* `lip_of_hasDerivAt`: a bounded derivative gives a Lipschitz bound.
-/

public section

open ReactionDiffusionLib ReactionDiffusionLib.Cauchy

namespace ReactionDiffusionLib.Competition.Internal.Regularity

open Set Filter Topology MeasureTheory

/-- The space difference quotient `(w(t, x + k) − w(t, x))/k`. -/
@[expose] noncomputable def lvDq (k : ℝ) (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (w (q.1, q.2 + k) - w q) / k

/-- `F` cut off to the slab `(a, b) × ℝ`. -/
@[expose] noncomputable def lvCut (a b : ℝ) (F : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (Ioo a b ×ˢ univ).indicator F

/-- The constant of `st_hasDerivAt_x`. -/
@[expose] noncomputable def lvC (N T : ℝ) : ℝ := 2 * N / Real.sqrt T + 4 * N * Real.sqrt T

theorem lvC_nonneg {N T : ℝ} (hN : 0 ≤ N) : 0 ≤ lvC N T := by unfold lvC; positivity

theorem lvCut_of_mem {a b t : ℝ} (F : ℝ × ℝ → ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
    lvCut a b F (t, x) = F (t, x) :=
  Set.indicator_of_mem (show ((t, x) : ℝ × ℝ) ∈ Ioo a b ×ˢ univ from ⟨ht, mem_univ _⟩) _

theorem abs_lvCut_le {a b M : ℝ} {F : ℝ × ℝ → ℝ} (hM : 0 ≤ M)
    (hF : ∀ t ∈ Ioo a b, ∀ x, |F (t, x)| ≤ M) (q : ℝ × ℝ) : |lvCut a b F q| ≤ M := by
  unfold lvCut
  by_cases hq : q ∈ Ioo a b ×ˢ univ
  · rw [indicator_of_mem hq]; exact hF q.1 hq.1 q.2
  · rw [indicator_of_notMem hq, abs_zero]; exact hM

theorem measurable_lvCut {a b : ℝ} {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    Measurable (lvCut a b F) :=
  hF.indicator (measurableSet_Ioo.prod MeasurableSet.univ)

theorem measurable_lvCut_of_continuousOn {a b : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Ioo a b ×ˢ univ)) : Measurable (lvCut a b F) :=
  measurable_indicator_of_continuousOn hF (measurableSet_Ioo.prod MeasurableSet.univ)

/-- A mild solution whose source is cut off to the slab, from bounds on the slab. -/
theorem st_Mild_cut {w Q : ℝ × ℝ → ℝ} {a b M : ℝ} (hM : 0 ≤ M) (hQm : Measurable Q)
    (hQM : ∀ t ∈ Ioo a b, ∀ x, |Q (t, x)| ≤ M) (hc : ContinuousOn w (Ioo a b ×ˢ univ))
    (hwM : ∀ t ∈ Ioo a b, ∀ x, |w (t, x)| ≤ M)
    (hr : ∀ t₁ T x, a < t₁ → 0 < T → t₁ + T < b →
      w (t₁ + T, x) = heatConv T (fun y => w (t₁, y)) x +
        ∫ τ in (0 : ℝ)..T, ∫ z, heatKernel (T - τ) (x - z) * Q (t₁ + τ, z)) :
    IsWholeLineMild w (lvCut a b Q) a b M where
  src_measurable := measurable_lvCut hQm
  src_bound := abs_lvCut_le hM hQM
  continuousOn := hc
  bound := hwM
  restart t₁ T x h1 h2 h3 := by
    rw [hr t₁ T x h1 h2 h3]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le h2.le] at hτ
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [lvCut_of_mem Q (show t₁ + τ ∈ Ioo a b from
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) z]

/-- Change of the source of a mild solution off the slab. -/
theorem st_Mild.congr_src {w Q Q' : ℝ × ℝ → ℝ} {a b M : ℝ} (hw : IsWholeLineMild w Q a b M)
    (hQ'm : Measurable Q') (hQ'M : ∀ q, |Q' q| ≤ M)
    (heq : ∀ t ∈ Ioo a b, ∀ x, Q' (t, x) = Q (t, x)) : IsWholeLineMild w Q' a b M where
  src_measurable := hQ'm
  src_bound := hQ'M
  continuousOn := hw.continuousOn
  bound := hw.bound
  restart t₁ T x h1 h2 h3 := by
    rw [hw.restart t₁ T x h1 h2 h3]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le h2.le] at hτ
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [heq (t₁ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ z]

/-- A larger bound. -/
theorem st_Mild.mono_bound {w Q : ℝ × ℝ → ℝ} {a b M M' : ℝ} (hw : IsWholeLineMild w Q a b M)
    (hMM' : M ≤ M') : IsWholeLineMild w Q a b M' where
  src_measurable := hw.src_measurable
  src_bound q := (hw.src_bound q).trans hMM'
  continuousOn := hw.continuousOn
  bound t ht x := (hw.bound t ht x).trans hMM'
  restart := hw.restart

theorem lv_conv_shift (ψ : ℝ → ℝ) (s y k : ℝ) :
    ∫ z, heatKernel s (y + k - z) * ψ z = ∫ z, heatKernel s (y - z) * ψ (z + k) := by
  rw [← integral_add_right_eq_self (μ := volume) (fun z => heatKernel s (y + k - z) * ψ z) k]
  congr 1; funext z; congr 2; ring

/-- **The difference quotient of a mild solution satisfies the restarted Duhamel formula.** -/
theorem lvDq_restart {w Q : ℝ × ℝ → ℝ} {a b M : ℝ} (hw : IsWholeLineMild w Q a b M) (k : ℝ)
    {t₁ T x : ℝ} (h1 : a < t₁) (h2 : 0 < T) (h3 : t₁ + T < b) :
    lvDq k w (t₁ + T, x) = heatConv T (fun y => lvDq k w (t₁, y)) x +
      ∫ τ in (0 : ℝ)..T, ∫ z, heatKernel (T - τ) (x - z) * lvDq k Q (t₁ + τ, z) := by
  have ht₁ : t₁ ∈ Ioo a b := ⟨h1, by linarith⟩
  have hφm : Measurable (fun y => w (t₁, y)) := (IsWholeLineMild.continuous_slice hw ht₁).measurable
  have hφM := hw.bound t₁ ht₁
  have hconv : heatConv T (fun y => lvDq k w (t₁, y)) x =
      (heatConv T (fun y => w (t₁, y)) (x + k) - heatConv T (fun y => w (t₁, y)) x) / k := by
    have i1 : Integrable (fun z => heatKernel T (x - z) * w (t₁, z + k)) :=
      integrable_heatKernel_mul T x (hφm.comp (measurable_add_const k)).aestronglyMeasurable
        fun z => hφM _
    have i2 : Integrable (fun z => heatKernel T (x - z) * w (t₁, z)) :=
      integrable_heatKernel_mul T x hφm.aestronglyMeasurable hφM
    unfold heatConv lvDq
    rw [lv_conv_shift, ← integral_sub i1 i2, ← integral_div]
    congr 1; funext z; ring
  have hQs : ∀ τ, Measurable (fun z => Q (t₁ + τ, z)) := fun τ =>
    hw.src_measurable.comp (measurable_const.prodMk measurable_id)
  have hQm' : Measurable (fun p : ℝ × ℝ => Q (t₁ + p.1, p.2)) :=
    hw.src_measurable.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hii : ∀ y, IntervalIntegrable
      (fun τ => ∫ z, heatKernel (T - τ) (y - z) * Q (t₁ + τ, z)) volume 0 T := fun y =>
    intervalIntegrable_of_bdd_aestronglyMeasurable (stronglyMeasurable_heatConv_param hQm' T
        y).aestronglyMeasurable
      (fun τ => dh_conv_abs_le _ _ fun z => hw.src_bound _) 0 T
  have hduh : (∫ τ in (0 : ℝ)..T, ∫ z, heatKernel (T - τ) (x - z) * lvDq k Q (t₁ + τ, z)) =
      ((∫ τ in (0 : ℝ)..T, ∫ z, heatKernel (T - τ) (x + k - z) * Q (t₁ + τ, z)) -
        ∫ τ in (0 : ℝ)..T, ∫ z, heatKernel (T - τ) (x - z) * Q (t₁ + τ, z)) / k := by
    rw [← intervalIntegral.integral_sub (hii _) (hii _), ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    have i1 : Integrable (fun z => heatKernel (T - τ) (x - z) * Q (t₁ + τ, z + k)) :=
      integrable_heatKernel_mul _ x ((hQs τ).comp (measurable_add_const k)).aestronglyMeasurable
        fun z => hw.src_bound _
    have i2 : Integrable (fun z => heatKernel (T - τ) (x - z) * Q (t₁ + τ, z)) :=
      integrable_heatKernel_mul _ x (hQs τ).aestronglyMeasurable fun z => hw.src_bound _
    simp only [lvDq]
    rw [lv_conv_shift, ← integral_sub i1 i2, ← integral_div]
    congr 1; funext z; ring
  have e1 := hw.restart t₁ T (x + k) h1 h2 h3
  have e2 := hw.restart t₁ T x h1 h2 h3
  rw [hconv, hduh]
  simp only [lvDq]
  rw [e1, e2]
  unfold heatConv
  ring

theorem measurable_lvDq {k : ℝ} {w : ℝ × ℝ → ℝ} (hw : Measurable w) :
    Measurable (lvDq k w) := by
  unfold lvDq
  exact ((hw.comp (measurable_fst.prodMk (measurable_snd.add_const k))).sub hw).div_const k

theorem continuousOn_lvDq {k a b : ℝ} {w : ℝ × ℝ → ℝ} (hw : ContinuousOn w (Ioo a b ×ˢ univ)) :
    ContinuousOn (lvDq k w) (Ioo a b ×ˢ univ) := by
  unfold lvDq
  have hmap : Continuous (fun q : ℝ × ℝ => ((q.1, q.2 + k) : ℝ × ℝ)) := by fun_prop
  exact ((hw.comp hmap.continuousOn fun q hq => ⟨(mem_prod.1 hq).1, mem_univ _⟩).sub hw).div_const
    k

theorem abs_lvDq_le {k L : ℝ} {w : ℝ × ℝ → ℝ} {t : ℝ}
    (hL : ∀ x y, |w (t, x) - w (t, y)| ≤ L * |x - y|) (x : ℝ) : |lvDq k w (t, x)| ≤ L := by
  unfold lvDq
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [div_zero, abs_zero]
    exact (abs_nonneg _).trans ((hL 1 0).trans (by simp))
  · rw [abs_div, div_le_iff₀ (abs_pos.2 hk)]
    have := hL (x + k) x
    rwa [show x + k - x = k by ring] at this

/-- **The difference quotient is a mild solution** with the cut-off difference quotient of the
source, when `w(t, ·)`, `Q(t, ·)` are Lipschitz on the slab. -/
theorem lvDq_mild {w Q : ℝ × ℝ → ℝ} {a b M N : ℝ} (hw : IsWholeLineMild w Q a b M) (k : ℝ)
    (hN : 0 ≤ N) (hL : ∀ t ∈ Ioo a b, ∀ x y, |w (t, x) - w (t, y)| ≤ N * |x - y|)
    (hB : ∀ t ∈ Ioo a b, ∀ x y, |Q (t, x) - Q (t, y)| ≤ N * |x - y|) :
    IsWholeLineMild (lvDq k w) (lvCut a b (lvDq k Q)) a b N :=
  st_Mild_cut hN (measurable_lvDq hw.src_measurable)
    (fun t ht x => abs_lvDq_le (hB t ht) x) (continuousOn_lvDq hw.continuousOn)
    (fun t ht x => abs_lvDq_le (hL t ht) x) fun _ _ _ h1 h2 h3 => lvDq_restart hw k h1 h2 h3

/-- A bounded derivative gives a Lipschitz bound. -/
theorem lip_of_hasDerivAt {f f' : ℝ → ℝ} {C : ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hC : ∀ y, |f' y| ≤ C) (x y : ℝ) : |f x - f y| ≤ C * |x - y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hf z).hasDerivWithinAt) (fun z _ => by rw [Real.norm_eq_abs]; exact hC z)
    (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using h

/-- **`w_x(t, ·)` is Lipschitz** for `t ∈ (a + T, b)` when `w(t, ·)` and `Q(t, ·)` are
`N`-Lipschitz on the slab. -/
theorem lv_dx_lip {w Q : ℝ × ℝ → ℝ} {a b M N T : ℝ} (hw : IsWholeLineMild w Q a b M) (hN : 0 ≤ N)
    (hT : 0 < T) (hL : ∀ t ∈ Ioo a b, ∀ x y, |w (t, x) - w (t, y)| ≤ N * |x - y|)
    (hB : ∀ t ∈ Ioo a b, ∀ x y, |Q (t, x) - Q (t, y)| ≤ N * |x - y|) {t : ℝ}
    (hat : a < t - T) (htb : t < b) (x y : ℝ) :
    |deriv (fun z => w (t, z)) x - deriv (fun z => w (t, z)) y| ≤ lvC N T * |x - y| := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  set k := x - y with hk
  have hk0 : k ≠ 0 := sub_ne_zero.2 hxy
  have hd := wholeLineMild_hasDerivAt_space (lvDq_mild hw k hN hL hB) hT hat htb y
  have hwx : ∀ z, HasDerivAt (fun z => w (t, z)) (deriv (fun z => w (t, z)) z) z := fun z =>
    (wholeLineMild_hasDerivAt_space hw hT hat htb z).1
  have hdq : HasDerivAt (fun z => lvDq k w (t, z))
      ((deriv (fun z => w (t, z)) (y + k) - deriv (fun z => w (t, z)) y) / k) y := by
    unfold lvDq
    exact (((hwx (y + k)).comp_add_const y k).sub (hwx y)).div_const k
  rw [hd.1.unique hdq, show y + k = x by rw [hk]; ring] at hd
  have h2 := hd.2
  rw [abs_div, div_le_iff₀ (abs_pos.2 hk0)] at h2
  exact h2

end ReactionDiffusionLib.Competition.Internal.Regularity
