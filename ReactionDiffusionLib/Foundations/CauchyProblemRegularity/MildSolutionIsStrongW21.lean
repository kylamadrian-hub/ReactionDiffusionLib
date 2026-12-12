/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.MildSolutionTimeLip
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.StrongSolutionDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Mild solutions of the Cauchy problem have `W^{2,1}` regularity

* `cauchy_hasW21pDerivs`: a mild solution of the Cauchy problem (`IsMildSolution`) satisfies the
  clause `strong` of `IsCauchySol`: on every quadrant `{t > t₀ > 0, x > X}` it has
  derivatives in the sense of `HasW21pDerivs` (here they are even bounded on bounded sets) and it
  solves the equation almost everywhere.

The derivatives are: `vt = ∂_t n` (the classical derivative where it exists; `n` is Lipschitz in
time on `[t₀, B] × ℝ`), `vy = ∂_x n` (classical), `vyy = ∂_x (∂_x n)` (the classical derivative
where it exists; `∂_x n` is Lipschitz in `x`). To make `vt`, `vyy` globally measurable, time is
fixed at `t₀` for `t ≤ t₀` (this does not change them on the quadrant).
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory

/-- **The clause `strong` of `IsCauchySol` for a mild solution.** -/
theorem cauchy_hasW21pDerivs {g s s' n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hsd : ∀ t, 0 < t → HasDerivAt s (s' t) t)
    (hsl : ∀ b : ℝ, ∃ L : NNReal, LipschitzOnWith L s' (Ioc 0 b))
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1) (hn : IsMildSolution g s n₀ n)
    (X t₀ : ℝ) (ht₀ : 0 < t₀) :
    ∃ vt vy vyy : ℝ × ℝ → ℝ, HasW21pDerivs (fun q => n (q.1, X + q.2)) vt vy vyy t₀ ∧
      ∀ᵐ q ∂(volume.restrict (quadrant t₀)),
        vt q - vyy q = n (q.1, X + q.2) * (g (X + q.2 - s q.1) - n (q.1, X + q.2)) := by
  have hh : (0:ℝ) < t₀ / 2 := half_pos ht₀
  -- the data on every bounded time interval
  have hdata : ∀ B : ℝ, ∃ Λ : ℝ, 0 ≤ Λ ∧ IsWholeLineMild n (cutoffReaction g s n) (t₀ / 2) B 1 ∧
      ∀ t ∈ Ioo (t₀ / 2) B, ∀ t' ∈ Ioo (t₀ / 2) B, ∀ x,
        |n (t', x) - n (t, x)| ≤ Λ * |t' - t| := by
    intro B
    obtain ⟨Λ, hΛ, hlip⟩ := cauchy_timeLipschitz hg hg01 hs hsd hsl hn₀ hn₀01 hn hh B
    exact ⟨Λ, hΛ, (cauchy_isWholeLineMild hg hg01 hs hn₀ hn₀01 hn B).mono hh.le le_rfl, hlip⟩
  -- the space derivative
  obtain ⟨p, hp⟩ : ∃ p : ℝ × ℝ → ℝ, p = fun q => deriv (fun z => n (q.1, z)) q.2 := ⟨_, rfl⟩
  have hpd : ∀ t, t₀ / 2 < t → ∀ x, HasDerivAt (fun z => n (t, z)) (p (t, x)) x := by
    intro t ht x
    obtain ⟨Λ, hΛ, hm, hlip⟩ := hdata (t + 1)
    rw [hp]
    exact (wholeLineMild_hasDerivAt_space hm (T := (t - t₀ / 2) / 2)
        (by linarith) (by linarith) (by linarith)
      x).1
  have hplip : ∀ B : ℝ, ∃ Λ' : ℝ, 0 ≤ Λ' ∧ ∀ t ∈ Ioo (t₀ / 2) B, ∀ x x',
      |p (t, x') - p (t, x)| ≤ Λ' * |x' - x| := by
    intro B
    obtain ⟨Λ, hΛ, hm, hlip⟩ := hdata B
    refine ⟨Λ + 1, by linarith, fun t ht x x' => ?_⟩
    rw [hp]
    exact wholeLineMild_deriv_lipschitz hm hlip ht x x'
  have hpc : ∀ q : ℝ × ℝ, t₀ / 2 < q.1 → ContinuousAt p q := by
    intro q hq
    obtain ⟨Λ, hΛ, hm, hlip⟩ := hdata (q.1 + 1)
    have hc := wholeLineMild_deriv_continuousOn hm (add_nonneg hΛ zero_le_one)
      (fun t ht x x' => wholeLineMild_deriv_lipschitz hm hlip ht x x')
    rw [hp]
    exact hc.continuousAt (prod_mem_nhds (Ioo_mem_nhds hq (by linarith)) univ_mem)
  -- time fixed at `t₀`
  have hclamp : Continuous (fun q : ℝ × ℝ => ((max q.1 t₀, q.2) : ℝ × ℝ)) :=
    (continuous_fst.max continuous_const).prodMk continuous_snd
  have hmax : ∀ r : ℝ, t₀ / 2 < max r t₀ := fun r =>
    lt_of_lt_of_le (by linarith) (le_max_right r t₀)
  have hnc : Continuous (fun q : ℝ × ℝ => n (max q.1 t₀, q.2)) :=
    hn.continuousOn.comp_continuous hclamp
      (fun q => ⟨lt_of_lt_of_le ht₀ (le_max_right _ _), mem_univ _⟩)
  have hpcc : Continuous (fun q : ℝ × ℝ => p (max q.1 t₀, q.2)) :=
    continuous_iff_continuousAt.2 fun q =>
      ContinuousAt.comp (g := p) (f := fun q : ℝ × ℝ => ((max q.1 t₀, q.2) : ℝ × ℝ))
        (hpc (max q.1 t₀, q.2) (hmax q.1)) hclamp.continuousAt
  -- measurability of the derivatives
  have hvtm : Measurable (fun q : ℝ × ℝ => deriv (fun r => n (max r t₀, X + q.2)) q.1) := by
    have hf : Continuous (Function.uncurry fun (y r : ℝ) => n (max r t₀, X + y)) :=
      hnc.comp (by fun_prop : Continuous fun q : ℝ × ℝ => ((q.2, X + q.1) : ℝ × ℝ))
    exact (measurable_deriv_with_param hf).comp measurable_swap
  have hvyym : Measurable (fun q : ℝ × ℝ => deriv (fun z => p (max q.1 t₀, X + z)) q.2) := by
    have hf : Continuous (Function.uncurry fun (t z : ℝ) => p (max t t₀, X + z)) :=
      hpcc.comp (by fun_prop : Continuous fun q : ℝ × ℝ => ((q.1, X + q.2) : ℝ × ℝ))
    exact measurable_deriv_with_param hf
  -- absolute continuity on lines
  have hACt : ∀ y t₁ t₂ : ℝ, t₀ < t₁ → t₀ < t₂ →
      AbsolutelyContinuousOnInterval (fun r => n (max r t₀, X + y)) t₁ t₂ := by
    intro y t₁ t₂ h1 h2
    obtain ⟨Λ, hΛ, hm, hlip⟩ := hdata (max t₁ t₂ + 1)
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal Λ)
      (LipschitzOnWith.of_dist_le_mul fun r hr r' hr' => ?_)
    have hr1 : t₀ < r := lt_of_lt_of_le (lt_min h1 h2) hr.1
    have hr2 : r ≤ max t₁ t₂ := hr.2
    have hr1' : t₀ < r' := lt_of_lt_of_le (lt_min h1 h2) hr'.1
    have hr2' : r' ≤ max t₁ t₂ := hr'.2
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hΛ, max_eq_left hr1.le,
      max_eq_left hr1'.le]
    exact hlip r' ⟨by linarith, by linarith⟩ r ⟨by linarith, by linarith⟩ (X + y)
  have hACy : ∀ t : ℝ, t₀ < t → ∀ y₁ y₂ : ℝ,
      AbsolutelyContinuousOnInterval (fun z => p (max t t₀, X + z)) y₁ y₂ := by
    intro t ht y₁ y₂
    obtain ⟨Λ', hΛ', hl⟩ := hplip (t + 1)
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal Λ')
      (LipschitzOnWith.of_dist_le_mul fun z _ z' _ => ?_)
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hΛ', max_eq_left ht.le]
    have := hl t ⟨by linarith, by linarith⟩ (X + z') (X + z)
    rwa [show X + z - (X + z') = z - z' by ring] at this
  have hquad : MeasurableSet (quadrant t₀) := measurableSet_Ioi.prod measurableSet_Ioi
  refine ⟨fun q => deriv (fun r => n (max r t₀, X + q.2)) q.1, fun q => p (q.1, X + q.2),
    fun q => deriv (fun z => p (max q.1 t₀, X + z)) q.2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- continuity
    exact hn.continuousOn.comp
      (by fun_prop : Continuous fun q : ℝ × ℝ => ((q.1, X + q.2) : ℝ × ℝ)).continuousOn
      (fun q hq => ⟨lt_of_lt_of_le ht₀ hq.1, mem_univ _⟩)
  · -- `vy`
    intro t y ht hy
    exact HasDerivAt.comp_const_add X y (hpd t (by linarith) (X + y))
  · intro y t₁ t₂ _ h1 h2
    exact (hACt y t₁ t₂ h1 h2).intervalIntegrable_deriv
  · intro y t₁ t₂ _ h1 h2
    have h := (hACt y t₁ t₂ h1 h2).integral_deriv_eq_sub
    change n (t₂, X + y) - n (t₁, X + y) = ∫ r in t₁..t₂, deriv (fun r => n (max r t₀, X + y)) r
    rw [h]
    simp only [max_eq_left h1.le, max_eq_left h2.le]
  · intro t y₁ y₂ ht _ _
    exact (hACy t ht y₁ y₂).intervalIntegrable_deriv
  · intro t y₁ y₂ ht _ _
    have h := (hACy t ht y₁ y₂).integral_deriv_eq_sub
    change p (t, X + y₂) - p (t, X + y₁) = ∫ z in y₁..y₂, deriv (fun z => p (max t t₀, X + z)) z
    rw [h]
    simp only [max_eq_left ht.le]
  · exact hvtm.aemeasurable
  · exact hvyym.aemeasurable
  · -- `L^p` on compact sets: both derivatives are bounded there
    intro K hK hKq pp _
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
    have hKB : ∀ q ∈ K, t₀ < q.1 ∧ q.1 < R + 1 := fun q hq => by
      have hq' : q ∈ Ioi t₀ ×ˢ Ioi (0:ℝ) := hKq hq
      have h1 := hR hq
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      have h2 : |q.1| ≤ ‖q‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le q
      exact ⟨hq'.1, by linarith [le_abs_self q.1]⟩
    obtain ⟨Λ, hΛ, hm, hlip⟩ := hdata (R + 1)
    obtain ⟨Λ', hΛ', hl⟩ := hplip (R + 1)
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    refine ⟨MemLp.of_bound hvtm.aestronglyMeasurable Λ ?_,
      MemLp.of_bound hvyym.aestronglyMeasurable Λ' ?_⟩
    · rw [ae_restrict_iff' hK.measurableSet]
      refine Eventually.of_forall fun q hq => ?_
      obtain ⟨h1, h2⟩ := hKB q hq
      have h3 := norm_deriv_le_of_lipschitzOn (f := fun r => n (max r t₀, X + q.2))
        (s := Ioo t₀ (R + 1)) (Ioo_mem_nhds h1 h2) (C := Real.toNNReal Λ)
        (LipschitzOnWith.of_dist_le_mul fun r hr r' hr' => by
          rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hΛ, max_eq_left hr.1.le,
            max_eq_left hr'.1.le]
          exact hlip r' ⟨by linarith [hr'.1], hr'.2⟩ r ⟨by linarith [hr.1], hr.2⟩ _)
      rwa [Real.coe_toNNReal _ hΛ] at h3
    · rw [ae_restrict_iff' hK.measurableSet]
      refine Eventually.of_forall fun q hq => ?_
      obtain ⟨h1, h2⟩ := hKB q hq
      have h3 := norm_deriv_le_of_lipschitz (f := fun z => p (max q.1 t₀, X + z)) (x₀ := q.2)
        (C := Real.toNNReal Λ') (LipschitzWith.of_dist_le_mul fun z z' => by
          rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hΛ', max_eq_left h1.le]
          have := hl q.1 ⟨by linarith, h2⟩ (X + z') (X + z)
          rwa [show X + z - (X + z') = z - z' by ring] at this)
      rwa [Real.coe_toNNReal _ hΛ'] at h3
  · -- the equation almost everywhere
    obtain ⟨-, -, hFm, -⟩ := cutoffReaction_props hg hg01 hs hn
    have hEm : MeasurableSet {q : ℝ × ℝ |
        deriv (fun r => n (max r t₀, X + q.2)) q.1 - deriv (fun z => p (max q.1 t₀, X + z)) q.2 =
          cutoffReaction g s n (q.1, X + q.2)} :=
      measurableSet_eq_fun (hvtm.sub hvyym)
        (hFm.comp (measurable_fst.prodMk (measurable_const.add measurable_snd)))
    have hae : ∀ᵐ q : ℝ × ℝ, q ∈ (quadrant t₀)ᶜ ∪ {q : ℝ × ℝ |
        deriv (fun r => n (max r t₀, X + q.2)) q.1 - deriv (fun z => p (max q.1 t₀, X + z)) q.2 =
          cutoffReaction g s n (q.1, X + q.2)} := by
      rw [Measure.volume_eq_prod, Measure.ae_prod_mem_iff_ae_ae_mem (hquad.compl.union hEm)]
      have hN : ∀ᵐ t : ℝ, ∀ N : ℕ, t ∈ Ioo (t₀ / 2) (N : ℝ) → ∀ᵐ x,
          deriv (fun r => n (r, x)) t - deriv (deriv (fun z => n (t, z))) x =
            cutoffReaction g s n (t, x) := by
        rw [ae_all_iff]
        intro N
        obtain ⟨Λ, hΛ, hm, hlip⟩ := hdata N
        exact wholeLineMild_ae_equation hm hΛ hlip
      filter_upwards [hN] with t ht
      by_cases htt : t₀ < t
      · obtain ⟨N, hNt⟩ := exists_nat_gt t
        have h1 := ht N ⟨by linarith, hNt⟩
        have h2 : ∀ᵐ y : ℝ, deriv (fun r => n (r, X + y)) t -
            deriv (deriv (fun z => n (t, z))) (X + y) = cutoffReaction g s n (t, X + y) :=
          (measurePreserving_add_left volume X).quasiMeasurePreserving.ae
            (p := fun x => deriv (fun r => n (r, x)) t - deriv (deriv (fun z => n (t, z))) x =
              cutoffReaction g s n (t, x)) h1
        filter_upwards [h2] with y hy
        refine Or.inr ?_
        change deriv (fun r => n (max r t₀, X + y)) t - deriv (fun z => p (max t t₀, X + z)) y =
          cutoffReaction g s n (t, X + y)
        have e1 : deriv (fun r => n (max r t₀, X + y)) t = deriv (fun r => n (r, X + y)) t := by
          refine Filter.EventuallyEq.deriv_eq ?_
          filter_upwards [Ioi_mem_nhds htt] with r hr
          rw [max_eq_left (le_of_lt hr)]
        have e2 : deriv (fun z => p (max t t₀, X + z)) y =
            deriv (deriv (fun z => n (t, z))) (X + y) := by
          rw [max_eq_left htt.le, hp]
          exact deriv_comp_const_add (deriv (fun z => n (t, z))) X y
        rw [e1, e2]
        exact hy
      · refine Eventually.of_forall fun y => Or.inl fun hq => ?_
        have hq' : ((t, y) : ℝ × ℝ) ∈ Ioi t₀ ×ˢ Ioi (0:ℝ) := hq
        exact htt hq'.1
    rw [ae_restrict_iff' hquad]
    filter_upwards [hae] with q hq hqq
    have hqq' : q ∈ Ioi t₀ ×ˢ Ioi (0:ℝ) := hqq
    rcases hq with hq | hq
    · exact absurd hqq hq
    · have hq' : deriv (fun r => n (max r t₀, X + q.2)) q.1 -
          deriv (fun z => p (max q.1 t₀, X + z)) q.2 = cutoffReaction g s n (q.1, X + q.2) := hq
      rw [hq', cutoffReaction_of_pos (lt_trans ht₀ hqq'.1)]

end ReactionDiffusionLib.Cauchy
