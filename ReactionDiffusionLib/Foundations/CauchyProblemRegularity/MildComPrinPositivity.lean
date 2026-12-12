/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.CauchySolutionStrongClass
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.WeakStrongSuperSubDefs

/-!
# Restarted Duhamel formulas, comparison of mild subsolutions, positivity

* `duhamel_restart_at`: a Duhamel formula `u(t) = G_t ∗ u₀ + ∫₀ᵗ G_{t−τ} ∗ F(τ) dτ` restarts at any
  time `t₁ > 0`: `u(t₁ + T) = G_T ∗ u(t₁) + ∫₀ᵀ G_{T−τ} ∗ F(t₁ + τ) dτ`.
* `duhamel_exp_shift_at`: the exponentially shifted form of the restarted formula
  (`duhamel_exp_shift`).
* `mild_comparison`: **comparison of a mild subsolution with a mild supersolution**, both written in
  the exponentially shifted form
  `u(t) ≤ e^{−Lt} G_t ∗ u₀ + ∫₀ᵗ e^{−L(t−τ)} G_{t−τ} ∗ H(τ) dτ` (resp. `≥`), with
  `H₁ − H₂ ≤ K (u₁ − u₂)₊` and `u₀₁ ≤ u₀₂`. The proof is the iteration of
  `mild_comparison_from_zero`.
* `cauchy_duhamel_exp_shift`: the shifted Duhamel formula of a solution of the Cauchy problem,
  restarted at `t₁ > 0`.
* `cauchy_ge_heat`, `cauchy_pos`, `cauchySolution_pos`: `n ≥ e^{−t} G_t ∗ n₀`, hence
  `n > 0` for `t > 0` as soon as `n₀ ≠ 0` on a set of positive measure (for instance when
  `liminf_{x→−∞} n₀ > 0`).
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Comparison

/-- **Shifted restarted Duhamel formula**: `u(t₁ + T) = e^{−LT} G_T ∗ u(t₁) +
∫₀ᵀ e^{−L(T−τ)} G_{T−τ} ∗ (F + L u)(t₁ + τ) dτ`. -/
theorem duhamel_exp_shift_at {u : ℝ × ℝ → ℝ} {u₀ : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {M : ℝ} (L : ℝ)
    (hu : Measurable u) (huM : ∀ q, |u q| ≤ M) (hu₀ : Measurable u₀) (hu₀M : ∀ z, |u₀ z| ≤ M)
    (hF : Measurable F) (hFM : ∀ q, |F q| ≤ M)
    (hD : ∀ t x, 0 < t → u (t, x) = heatConv t u₀ x + duhamelTerm F t x) {t₁ : ℝ} (ht₁ : 0 < t₁)
    {T : ℝ} (hT : 0 < T) (x : ℝ) :
    u (t₁ + T, x) = Real.exp (-(L * T)) * heatConv T (fun y => u (t₁, y)) x +
      ∫ τ in (0 : ℝ)..T, Real.exp (-(L * (T - τ))) *
        ∫ z, heatKernel (T - τ) (x - z) * (F (t₁ + τ, z) + L * u (t₁ + τ, z)) := by
  have hum : Measurable (fun q : ℝ × ℝ => u (t₁ + q.1, q.2)) :=
    hu.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hFm : Measurable (fun q : ℝ × ℝ => F (t₁ + q.1, q.2)) :=
    hF.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hu₁m : Measurable (fun y => u (t₁, y)) := hu.comp measurable_prodMk_left
  have h := duhamel_exp_shift (u := fun q => u (t₁ + q.1, q.2)) (u₀ := fun y => u (t₁, y))
    (F := fun q => F (t₁ + q.1, q.2)) (M := M) L hum (fun q => huM _) hu₁m (fun z => huM _)
    hFm (fun q => hFM _) (fun t x ht => duhamel_restart_at hu₀ hu₀M hF hFM hD ht₁ ht x) hT x
  exact h

/-- **Comparison of a mild subsolution with a mild supersolution**, both in the exponentially
shifted Duhamel form (`duhamel_exp_shift`):
`u₁(t) ≤ e^{−Lt} G_t ∗ u₀₁ + ∫₀ᵗ e^{−L(t−τ)} G_{t−τ} ∗ H₁(τ) dτ`,
`u₂(t) ≥ e^{−Lt} G_t ∗ u₀₂ + ∫₀ᵗ e^{−L(t−τ)} G_{t−τ} ∗ H₂(τ) dτ`, `u₀₁ ≤ u₀₂`,
`H₁ − H₂ ≤ K (u₁ − u₂)₊` for `t > 0`, `u₁ − u₂ ≤ M` for `t > 0`. Then `u₁ ≤ u₂` for `t > 0`.
Only the data `u₀ᵢ`, `Hᵢ` need to be measurable. -/
theorem mild_comparison {u₁ u₂ H₁ H₂ : ℝ × ℝ → ℝ} {u₀₁ u₀₂ : ℝ → ℝ} {M L K : ℝ}
    (hw : ∀ t x, 0 < t → u₁ (t, x) - u₂ (t, x) ≤ M)
    (hu₀₁ : Measurable u₀₁) (hu₀₁M : ∀ z, |u₀₁ z| ≤ M)
    (hu₀₂ : Measurable u₀₂) (hu₀₂M : ∀ z, |u₀₂ z| ≤ M)
    (hH₁ : Measurable H₁) (hH₁M : ∀ q, |H₁ q| ≤ M) (hH₂ : Measurable H₂)
    (hH₂M : ∀ q, |H₂ q| ≤ M)
    (hS₁ : ∀ t x, 0 < t → u₁ (t, x) ≤ Real.exp (-(L * t)) * heatConv t u₀₁ x +
      ∫ τ in (0 : ℝ)..t, Real.exp (-(L * (t - τ))) * ∫ z, heatKernel (t - τ) (x - z) * H₁ (τ, z))
    (hS₂ : ∀ t x, 0 < t → Real.exp (-(L * t)) * heatConv t u₀₂ x +
      ∫ τ in (0 : ℝ)..t, Real.exp (-(L * (t - τ))) * ∫ z, heatKernel (t - τ) (x - z) * H₂ (τ, z)
        ≤ u₂ (t, x))
    (h₀ : ∀ z, u₀₁ z ≤ u₀₂ z) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hH : ∀ τ z, 0 < τ → H₁ (τ, z) - H₂ (τ, z) ≤ K * max (u₁ (τ, z) - u₂ (τ, z)) 0) :
    ∀ t x, 0 < t → u₁ (t, x) ≤ u₂ (t, x) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hu₀₁M 0)
  set B := M with hB
  have hB0 : 0 ≤ B := hM0
  have key : ∀ k : ℕ, ∀ t x, 0 < t →
      u₁ (t, x) - u₂ (t, x) ≤ B * (K * t) ^ k / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => intro t x ht; simpa using hw t x ht
    | succ k ih =>
      intro t x ht
      have e1 := hS₁ t x ht
      have e2 := hS₂ t x ht
      set e : ℝ → ℝ := fun τ => Real.exp (-(L * (t - τ))) with he
      have he_cont : Continuous e := by fun_prop
      set A₁ : ℝ → ℝ := fun τ => ∫ z, heatKernel (t - τ) (x - z) * H₁ (τ, z) with hA₁
      set A₂ : ℝ → ℝ := fun τ => ∫ z, heatKernel (t - τ) (x - z) * H₂ (τ, z) with hA₂
      have hA₁i : IntervalIntegrable (fun τ => e τ * A₁ τ) volume 0 t :=
        (intervalIntegrable_of_bdd_aestronglyMeasurable
            (stronglyMeasurable_heatConv_param hH₁ t x).aestronglyMeasurable
          (fun τ => dh_conv_abs_le _ _ (fun z => hH₁M _)) 0 t).continuousOn_mul
          he_cont.continuousOn
      have hA₂i : IntervalIntegrable (fun τ => e τ * A₂ τ) volume 0 t :=
        (intervalIntegrable_of_bdd_aestronglyMeasurable
            (stronglyMeasurable_heatConv_param hH₂ t x).aestronglyMeasurable
          (fun τ => dh_conv_abs_le _ _ (fun z => hH₂M _)) 0 t).continuousOn_mul
          he_cont.continuousOn
      have hconv : heatConv t u₀₁ x ≤ heatConv t u₀₂ x :=
        integral_mono (integrable_heatKernel_mul t x hu₀₁.aestronglyMeasurable hu₀₁M)
          (integrable_heatKernel_mul t x hu₀₂.aestronglyMeasurable hu₀₂M)
          (fun z => mul_le_mul_of_nonneg_left (h₀ z) (Heat.heatKernel_nonneg _ _))
      set c : ℝ := K * B * K ^ k / (k.factorial : ℝ) with hc
      have hc0 : 0 ≤ c := by positivity
      have hpt : ∀ τ ∈ Ioo 0 t, e τ * A₁ τ - e τ * A₂ τ ≤ c * τ ^ k := by
        intro τ hτ
        have htτ : 0 < t - τ := sub_pos.2 hτ.2
        have hcτ : 0 ≤ c * τ ^ k := mul_nonneg hc0 (pow_nonneg hτ.1.le _)
        have hdiff : A₁ τ - A₂ τ ≤ c * τ ^ k := by
          have i1 := integrable_heatKernel_mul (t - τ) x (φ := fun z => H₁ (τ, z))
            (hH₁.comp measurable_prodMk_left).aestronglyMeasurable (fun z => hH₁M _)
          have i2 := integrable_heatKernel_mul (t - τ) x (φ := fun z => H₂ (τ, z))
            (hH₂.comp measurable_prodMk_left).aestronglyMeasurable (fun z => hH₂M _)
          rw [hA₁, hA₂]
          simp only
          rw [← integral_sub i1 i2]
          calc ∫ z, (heatKernel (t - τ) (x - z) * H₁ (τ, z) -
                heatKernel (t - τ) (x - z) * H₂ (τ, z))
              ≤ ∫ z, heatKernel (t - τ) (x - z) * (c * τ ^ k) := by
                refine integral_mono (i1.sub i2)
                    ((Heat.integrable_heatKernel_sub htτ x).mul_const _)
                  fun z => ?_
                simp only
                rw [← mul_sub]
                refine mul_le_mul_of_nonneg_left ?_ (Heat.heatKernel_nonneg _ _)
                have h1 := hH τ z hτ.1
                have h2 := ih τ z hτ.1
                have h3 : max (u₁ (τ, z) - u₂ (τ, z)) 0 ≤ B * (K * τ) ^ k / (k.factorial : ℝ) :=
                  max_le h2 (div_nonneg (mul_nonneg hB0 (pow_nonneg (mul_nonneg hK hτ.1.le) _))
                    (Nat.cast_nonneg _))
                have h4 : c * τ ^ k = K * (B * (K * τ) ^ k / (k.factorial : ℝ)) := by
                  rw [hc, mul_pow]; ring
                rw [h4]
                exact h1.trans (mul_le_mul_of_nonneg_left h3 hK)
            _ = c * τ ^ k := by rw [integral_mul_const, Heat.integral_heatKernel_sub htτ, one_mul]
        have he1 : e τ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hτ.2])
        have he0 : 0 ≤ e τ := (Real.exp_pos _).le
        rw [← mul_sub]
        calc e τ * (A₁ τ - A₂ τ) ≤ e τ * (c * τ ^ k) := mul_le_mul_of_nonneg_left hdiff he0
          _ ≤ 1 * (c * τ ^ k) := mul_le_mul_of_nonneg_right he1 hcτ
          _ = c * τ ^ k := one_mul _
      have hint : (∫ τ in (0 : ℝ)..t, e τ * A₁ τ) - (∫ τ in (0 : ℝ)..t, e τ * A₂ τ) ≤
          ∫ τ in (0 : ℝ)..t, c * τ ^ k := by
        rw [← intervalIntegral.integral_sub hA₁i hA₂i]
        exact intervalIntegral.integral_mono_on_of_le_Ioo ht.le (hA₁i.sub hA₂i)
          ((continuous_const.mul (continuous_pow k)).intervalIntegrable _ _) hpt
      have hcomp : ∫ τ in (0 : ℝ)..t, c * τ ^ k =
          B * (K * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        rw [intervalIntegral.integral_const_mul, integral_pow, hc, Nat.factorial_succ]
        push_cast
        field_simp
        ring
      have hexp : Real.exp (-(L * t)) * heatConv t u₀₁ x ≤ Real.exp (-(L * t)) * heatConv t u₀₂ x :=
        mul_le_mul_of_nonneg_left hconv (Real.exp_pos _).le
      rw [← hcomp]
      linarith [hint, hexp]
  intro t x ht
  have hlim : Tendsto (fun k : ℕ => B * ((K * t) ^ k / (k.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (K * t)).const_mul B
  have := ge_of_tendsto' hlim (fun k => by rw [← mul_div_assoc]; exact key k t x ht)
  linarith

/-! ## Solutions of the Cauchy problem -/

/-- The modified (globally measurable) data of a solution of the Cauchy problem: the
indicator of `t > 0` applied to `n` and to the shift, and the Duhamel formula for them. -/
theorem cauchy_indicator_duhamel {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {C : ℝ}
    (hg : Measurable g) (hgC : ∀ y, |g y| ≤ C) (hs : ContinuousOn s (Ioi 0))
    (_hn₀ : Measurable n₀) (hn₀C : ∀ x, |n₀ x| ≤ C) (hn : IsCauchySol g s n₀ n) :
    Measurable ((Ioi 0 ×ˢ univ).indicator n) ∧
    Measurable (fun q : ℝ × ℝ => (Ioi 0 ×ˢ univ).indicator n q *
      (g (q.2 - (Ioi (0 : ℝ)).indicator s q.1) - (Ioi 0 ×ˢ univ).indicator n q)) ∧
    (∀ q, |(Ioi 0 ×ˢ univ).indicator n q| ≤ C + 2) ∧
    (∀ q, |(Ioi 0 ×ˢ univ).indicator n q *
      (g (q.2 - (Ioi (0 : ℝ)).indicator s q.1) - (Ioi 0 ×ˢ univ).indicator n q)| ≤ C + 2) ∧
    (∀ x, |n₀ x| ≤ C + 2) ∧
    (∀ t x, 0 < t → (Ioi 0 ×ˢ univ).indicator n (t, x) = heatConv t n₀ x +
      duhamelTerm (fun q => (Ioi 0 ×ˢ univ).indicator n q *
        (g (q.2 - (Ioi (0 : ℝ)).indicator s q.1) - (Ioi 0 ×ˢ univ).indicator n q)) t x) := by
  set Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ with hQ
  have hQm : MeasurableSet Q := measurableSet_Ioi.prod MeasurableSet.univ
  have hmemQ : ∀ q : ℝ × ℝ, q ∈ Q ↔ 0 < q.1 := fun q => by simp [hQ]
  have hmm : Measurable (Q.indicator n) :=
      measurable_indicator_of_continuousOn (cauchy_continuousOn hn) hQm
  have hrm : Measurable ((Ioi (0 : ℝ)).indicator s) :=
      measurable_indicator_of_continuousOn hs measurableSet_Ioi
  have hmb : ∀ q, 0 ≤ Q.indicator n q ∧ Q.indicator n q ≤ 1 := by
    intro q
    by_cases hq : q ∈ Q
    · rw [Set.indicator_of_mem hq]
      exact ⟨hn.nonneg q.1 q.2 ((hmemQ q).1 hq), hn.le_one q.1 q.2 ((hmemQ q).1 hq)⟩
    · rw [Set.indicator_of_notMem hq]; exact ⟨le_rfl, zero_le_one⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hgC 0)
  refine ⟨hmm, by fun_prop, fun q => ?_, fun q => ?_, fun x => by linarith [hn₀C x], ?_⟩
  · rw [abs_of_nonneg (hmb q).1]; linarith [(hmb q).2]
  · have h1 := hmb q
    have h2 := abs_le.1 (hgC (q.2 - (Ioi (0 : ℝ)).indicator s q.1))
    rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · intro t x ht
    rw [Set.indicator_of_mem ((hmemQ _).2 ht), hn.duhamel t x ht]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le ht.le] at hτ
    have hτ0 : 0 < τ := hτ.1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [Set.indicator_of_mem ((hmemQ _).2 hτ0), Set.indicator_of_mem (show τ ∈ Ioi 0 from hτ0)]

/-- **Shifted Duhamel formula of a solution of the Cauchy problem, restarted at `t₁ > 0`**:
`n(t₁ + T, x) = e^{−LT} ∫ G(T, x − z) n(t₁, z) dz +
∫₀ᵀ e^{−L(T−τ)} ∫ G(T − τ, x − z) [n(g(· − s) − n) + L n](t₁ + τ, z) dz dτ`. -/
theorem cauchy_duhamel_exp_shift {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {C : ℝ} (L : ℝ)
    (hg : Measurable g) (hgC : ∀ y, |g y| ≤ C) (hs : ContinuousOn s (Ioi 0))
    (hn₀ : Measurable n₀) (hn₀C : ∀ x, |n₀ x| ≤ C) (hn : IsCauchySol g s n₀ n)
    {t₁ : ℝ} (ht₁ : 0 < t₁) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    n (t₁ + T, x) = Real.exp (-(L * T)) * heatConv T (fun y => n (t₁, y)) x +
      ∫ τ in (0 : ℝ)..T, Real.exp (-(L * (T - τ))) *
        ∫ z, heatKernel (T - τ) (x - z) * (n (t₁ + τ, z) * (g (z - s (t₁ + τ)) - n (t₁ + τ, z))
          + L * n (t₁ + τ, z)) := by
  obtain ⟨hmm, hFm, hmM, hFM, hn₀M, hD⟩ := cauchy_indicator_duhamel hg hgC hs hn₀ hn₀C hn
  set Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ with hQ
  have hmemQ : ∀ q : ℝ × ℝ, q ∈ Q ↔ 0 < q.1 := fun q => by simp [hQ]
  have h := duhamel_exp_shift_at L hmm hmM hn₀ hn₀M hFm hFM hD ht₁ hT x
  have hpos : ∀ t y, 0 < t → Q.indicator n (t, y) = n (t, y) := fun t y ht =>
    Set.indicator_of_mem ((hmemQ _).2 ht) _
  rw [hpos _ _ (by linarith)] at h
  rw [h]
  congr 1
  · congr 1
    unfold heatConv
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hpos t₁ z ht₁]
  · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le hT.le] at hτ
    have hτ0 : 0 < t₁ + τ := by linarith [hτ.1]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [hpos _ _ hτ0, Set.indicator_of_mem (show t₁ + τ ∈ Ioi 0 from hτ0)]

/-- **Lower heat bound**: `n(t, x) ≥ e^{−t} ∫ G(t, x − z) n₀(z) dz` for `t > 0`, when
`0 ≤ g ≤ 1` (from `duhamel_exp_shift` with `L = 1`: `n (g − n) + n ≥ 0`). -/
theorem cauchy_ge_heat {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1) (hn : IsCauchySol g s n₀ n)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Real.exp (-t) * heatConv t n₀ x ≤ n (t, x) := by
  have hgC : ∀ y, |g y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (hg01 y).1]; exact (hg01 y).2
  have hn₀C : ∀ x, |n₀ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hn₀01 x).1]; exact (hn₀01 x).2
  obtain ⟨hmm, hFm, hmM, hFM, hn₀M, hD⟩ := cauchy_indicator_duhamel hg hgC hs hn₀ hn₀C hn
  set Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ with hQ
  have hmemQ : ∀ q : ℝ × ℝ, q ∈ Q ↔ 0 < q.1 := fun q => by simp [hQ]
  have h := duhamel_exp_shift 1 hmm hmM hn₀ hn₀M hFm hFM hD ht x
  rw [Set.indicator_of_mem ((hmemQ _).2 ht)] at h
  rw [h, one_mul]
  have hmb : ∀ q, 0 ≤ Q.indicator n q ∧ Q.indicator n q ≤ 1 := by
    intro q
    by_cases hq : q ∈ Q
    · rw [Set.indicator_of_mem hq]
      exact ⟨hn.nonneg q.1 q.2 ((hmemQ q).1 hq), hn.le_one q.1 q.2 ((hmemQ q).1 hq)⟩
    · rw [Set.indicator_of_notMem hq]; exact ⟨le_rfl, zero_le_one⟩
  have hint : 0 ≤ ∫ τ in (0 : ℝ)..t, Real.exp (-(1 * (t - τ))) *
      ∫ z, heatKernel (t - τ) (x - z) *
        (Q.indicator n (τ, z) * (g (z - (Ioi (0 : ℝ)).indicator s τ) - Q.indicator n (τ, z)) +
          1 * Q.indicator n (τ, z)) := by
    refine intervalIntegral.integral_nonneg ht.le fun τ _ => ?_
    refine mul_nonneg (Real.exp_pos _).le (integral_nonneg fun z => ?_)
    refine mul_nonneg (Heat.heatKernel_nonneg _ _) ?_
    have h1 := hmb (τ, z)
    have h2 := hg01 (z - (Ioi (0 : ℝ)).indicator s τ)
    nlinarith [h1.1, h1.2, h2.1]
  linarith

/-- **Positivity**: if `0 ≤ g ≤ 1` and `n₀ ≥ 0` is nonzero on a set of positive measure,
then `n > 0` for `t > 0`. -/
theorem cauchy_pos {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1)
    (hsupp : volume (Function.support n₀) ≠ 0) (hn : IsCauchySol g s n₀ n)
    {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < n (t, x) := by
  refine lt_of_lt_of_le ?_ (cauchy_ge_heat hg hg01 hs hn₀ hn₀01 hn ht x)
  refine mul_pos (Real.exp_pos _) ?_
  have hn₀C : ∀ x, |n₀ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hn₀01 x).1]; exact (hn₀01 x).2
  have hint := integrable_heatKernel_mul t x hn₀.aestronglyMeasurable hn₀C
  unfold heatConv
  rw [integral_pos_iff_support_of_nonneg (fun z => mul_nonneg (Heat.heatKernel_nonneg _ _)
    (hn₀01 z).1) hint]
  have hG : ∀ z, 0 < heatKernel t (x - z) := fun z => by
    unfold heatKernel
    exact div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by positivity))
  have hs : Function.support (fun z => heatKernel t (x - z) * n₀ z) = Function.support n₀ := by
    ext z
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or]
    exact ⟨fun h => h.2, fun h => ⟨(hG z).ne', h⟩⟩
  rw [hs]
  exact pos_iff_ne_zero.2 hsupp

/-- **A mild subsolution started below `n` at time `t₁` stays below `n`.** Let `n` solve the
Cauchy problem with `0 ≤ g ≤ 1` nondecreasing, and let `V` (time counted from `t₁`) be measurable
with `0 ≤ V ≤ 1`, satisfying the shifted mild inequality (with `L = 2`)
`V(T) ≤ e^{−2T} G_T ∗ V(0) + ∫₀ᵀ e^{−2(T−τ)} G_{T−τ} ∗ [V (g(· − Y(τ)) − V) + 2V](τ) dτ`, where
the frame lags behind the shift, `s(t₁ + τ) ≤ Y(τ)`. If `V(0, ·) ≤ n(t₁, ·)`, then
`V(T, z) ≤ n(t₁ + T, z)` for `T > 0`. Proof: `cauchy_duhamel_exp_shift` and `mild_comparison` with
`K = 3`. -/
theorem cauchy_ge_of_mildSub {g s n₀ Y : ℝ → ℝ} {n V : ℝ × ℝ → ℝ} {t₁ : ℝ}
    (hg : Monotone g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1) (hn : IsCauchySol g s n₀ n)
    (ht₁ : 0 < t₁) (hV : Measurable V) (hV01 : ∀ q, 0 ≤ V q ∧ V q ≤ 1) (hY : Measurable Y)
    (hsY : ∀ τ, 0 < τ → s (t₁ + τ) ≤ Y τ)
    (h₀ : ∀ z, V (0, z) ≤ n (t₁, z))
    (hmild : ∀ T z, 0 < T → V (T, z) ≤ Real.exp (-(2 * T)) * heatConv T (fun w => V (0, w)) z +
      ∫ τ in (0 : ℝ)..T, Real.exp (-(2 * (T - τ))) *
        ∫ w, heatKernel (T - τ) (z - w) * (V (τ, w) * (g (w - Y τ) - V (τ, w)) + 2 * V (τ, w))) :
    ∀ T z, 0 < T → V (T, z) ≤ n (t₁ + T, z) := by
  have hgm : Measurable g := hg.measurable
  have hgC : ∀ y, |g y| ≤ 1 := fun y => by rw [abs_of_nonneg (hg01 y).1]; exact (hg01 y).2
  have hn₀C : ∀ x, |n₀ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hn₀01 x).1]; exact (hn₀01 x).2
  set Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ with hQ
  have hQm : MeasurableSet Q := measurableSet_Ioi.prod MeasurableSet.univ
  have hmemQ : ∀ q : ℝ × ℝ, q ∈ Q ↔ 0 < q.1 := fun q => by simp [hQ]
  set m := Q.indicator n with hm
  set r := (Ioi (0 : ℝ)).indicator s with hr
  have hmm : Measurable m := measurable_indicator_of_continuousOn (cauchy_continuousOn hn) hQm
  have hrm : Measurable r := measurable_indicator_of_continuousOn hs measurableSet_Ioi
  have hmb : ∀ q, 0 ≤ m q ∧ m q ≤ 1 := by
    intro q
    by_cases hq : q ∈ Q
    · rw [hm, Set.indicator_of_mem hq]
      exact ⟨hn.nonneg q.1 q.2 ((hmemQ q).1 hq), hn.le_one q.1 q.2 ((hmemQ q).1 hq)⟩
    · rw [hm, Set.indicator_of_notMem hq]; exact ⟨le_rfl, zero_le_one⟩
  have hmpos : ∀ t y, 0 < t → m (t, y) = n (t, y) := fun t y ht =>
    Set.indicator_of_mem ((hmemQ _).2 ht) _
  have hrpos : ∀ t, 0 < t → r t = s t := fun t ht => Set.indicator_of_mem ht _
  set H₁ : ℝ × ℝ → ℝ := fun q => V q * (g (q.2 - Y q.1) - V q) + 2 * V q with hH₁
  set H₂ : ℝ × ℝ → ℝ := fun q => m (t₁ + q.1, q.2) * (g (q.2 - r (t₁ + q.1)) -
    m (t₁ + q.1, q.2)) + 2 * m (t₁ + q.1, q.2) with hH₂
  have hshift : Measurable (fun q : ℝ × ℝ => (t₁ + q.1, q.2)) :=
    (measurable_const.add measurable_fst).prodMk measurable_snd
  have hH₁m : Measurable H₁ := by
    have : Measurable (fun q : ℝ × ℝ => q.2 - Y q.1) := measurable_snd.sub (hY.comp measurable_fst)
    exact (hV.mul ((hgm.comp this).sub hV)).add (measurable_const.mul hV)
  have hH₂m : Measurable H₂ := by
    have h1 : Measurable (fun q : ℝ × ℝ => m (t₁ + q.1, q.2)) := hmm.comp hshift
    have h2 : Measurable (fun q : ℝ × ℝ => q.2 - r (t₁ + q.1)) :=
      measurable_snd.sub (hrm.comp (measurable_const.add measurable_fst))
    exact (h1.mul ((hgm.comp h2).sub h1)).add (measurable_const.mul h1)
  have hbd : ∀ (a b c : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → |a * (b - a) + 2 * a| ≤ 4 := by
    intro a b c h1 h2 h3 h4
    rw [abs_le]; constructor <;> nlinarith
  have hH₁M : ∀ q, |H₁ q| ≤ 4 := fun q =>
    hbd _ _ 0 (hV01 q).1 (hV01 q).2 (hg01 _).1 (hg01 _).2
  have hH₂M : ∀ q, |H₂ q| ≤ 4 := fun q =>
    hbd _ _ 0 (hmb _).1 (hmb _).2 (hg01 _).1 (hg01 _).2
  have hn₁m : Measurable (fun y => n (t₁, y)) := by
    have : (fun y => n (t₁, y)) = fun y => m (t₁, y) := funext fun y => (hmpos t₁ y ht₁).symm
    rw [this]; exact hmm.comp measurable_prodMk_left
  have hcmp := mild_comparison (u₁ := V) (u₂ := fun q => n (t₁ + q.1, q.2)) (H₁ := H₁) (H₂ := H₂)
    (u₀₁ := fun w => V (0, w)) (u₀₂ := fun y => n (t₁, y)) (M := 4) (L := 2) (K := 3)
    (fun t x ht => by
      have := (hV01 (t, x)).2
      have := hn.nonneg (t₁ + t) x (by linarith)
      simp only; linarith)
    (hV.comp measurable_prodMk_left) (fun z => by
      rw [abs_of_nonneg (hV01 _).1]; linarith [(hV01 (0, z)).2])
    hn₁m (fun z => by
      rw [abs_of_nonneg (hn.nonneg t₁ z ht₁)]; linarith [hn.le_one t₁ z ht₁])
    hH₁m hH₁M hH₂m hH₂M hmild
    (fun T x hT => by
      rw [cauchy_duhamel_exp_shift 2 hgm hgC hs hn₀ hn₀C hn ht₁ hT x]
      refine le_of_eq (congrArg₂ _ rfl ?_)
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
      rw [uIoc_of_le hT.le] at hτ
      have hτ0 : 0 < t₁ + τ := by linarith [hτ.1]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [hH₂]
      rw [hmpos _ _ hτ0, hrpos _ hτ0])
    h₀ (by norm_num) (by norm_num)
    (fun τ w hτ => by
      simp only [hH₁, hH₂]
      have hτ0 : 0 < t₁ + τ := by linarith
      rw [hmpos _ _ hτ0, hrpos _ hτ0]
      have hG : g (w - Y τ) ≤ g (w - s (t₁ + τ)) := hg (by linarith [hsY τ hτ])
      have a1 := (hV01 (τ, w)).1
      have a2 := (hV01 (τ, w)).2
      have b1 := hn.nonneg (t₁ + τ) w hτ0
      have b2 := hn.le_one (t₁ + τ) w hτ0
      have c1 := (hg01 (w - s (t₁ + τ))).1
      have c2 := (hg01 (w - s (t₁ + τ))).2
      have hstep : V (τ, w) * (g (w - Y τ) - V (τ, w)) ≤
          V (τ, w) * (g (w - s (t₁ + τ)) - V (τ, w)) :=
        mul_le_mul_of_nonneg_left (by linarith) a1
      rcases le_total (n (t₁ + τ, w)) (V (τ, w)) with h12 | h12
      · rw [max_eq_left (by linarith)]
        nlinarith
      · rw [max_eq_right (by linarith)]
        nlinarith)
  intro T z hT
  exact hcmp T z hT

end ReactionDiffusionLib.Cauchy
