/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.RateBox
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.RateDefs
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBIter

/-!
# Zero upper rate implies persistence

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Lemma 3.1; II Lemma 3.1; I Prop. 4.1 (after
Evans–Souganidis, §4). If `−log w(t, st)/t ≤ δ` eventually, uniformly for `s ∈ [α, β]`, for every
`δ > 0`, and `w_t − D w_xx ≥ ρ w (k − w)` on the cone `αt ≤ x ≤ βt`, then `w ≥ k − ε` eventually
on every smaller cone (`ge_of_rate_small`). Route: a box of fixed width and time length
`logTime ρ k ε e^{−δ(t+1)} = O(δt)` fits in the cone (`box_lower_log`); no compactness of
translates. `rate_small_of_upperRate_nonpos`: the hypothesis from `upperRate w ≤ 0` on `[α, β]`.
-/

public section

namespace LiuLiuLam.Internal.Rate

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Comparison
  LiuLiuLam.Internal.ThmB

variable {w : ℝ → ℝ → ℝ}

theorem logTime_exp {ρ k ε δ t : ℝ} (_hρ : 0 < ρ) (hε : 0 < ε) (hK : 0 < k - ε / 2) :
    logTime ρ k ε (exp (-(δ * (t + 1)))) =
      (Real.log (2 * (k - ε / 2) ^ 2 / ε) + δ * (t + 1)) / (ρ * (k - ε / 2)) := by
  unfold logTime
  congr 1
  rw [div_mul_eq_div_div, Real.log_div (by positivity) (exp_pos _).ne', Real.log_exp]
  ring

/-- Boxes `[t − τ, t + 1] × [x − L, x + L]` in the cone `αs ≤ y ≤ βs`. -/
theorem box_in_cone_gen {α α' β β' t x τ L T' : ℝ} (hτ0 : 0 ≤ τ)
    (hgeomα : L + |α| * (τ + 1) ≤ (α' - α) * t) (hgeomβ : L + |β| * (τ + 1) ≤ (β - β') * t)
    (hx1 : α' * t ≤ x) (hx2 : x ≤ β' * t) (hstart : T' ≤ t - τ) :
    ∀ p ∈ boxC (t - τ) τ x L, T' ≤ p.1 ∧ α * p.1 ≤ p.2 ∧ p.2 ≤ β * p.1 := by
  intro p hp
  obtain ⟨⟨hp1, hp2⟩, hp3, hp4⟩ := hp
  have hpt : |p.1 - t| ≤ τ + 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have e1 : α * (p.1 - t) ≤ |α| * (τ + 1) := by
    calc α * (p.1 - t) ≤ |α * (p.1 - t)| := le_abs_self _
      _ = |α| * |p.1 - t| := abs_mul _ _
      _ ≤ |α| * (τ + 1) := mul_le_mul_of_nonneg_left hpt (abs_nonneg _)
  have e2 : -(β * (p.1 - t)) ≤ |β| * (τ + 1) := by
    calc -(β * (p.1 - t)) ≤ |β * (p.1 - t)| := neg_le_abs _
      _ = |β| * |p.1 - t| := abs_mul _ _
      _ ≤ |β| * (τ + 1) := mul_le_mul_of_nonneg_left hpt (abs_nonneg _)
  have e3 : α * p.1 = α * t + α * (p.1 - t) := by ring
  have e4 : β * p.1 = β * t + β * (p.1 - t) := by ring
  have e5 : (α' - α) * t = α' * t - α * t := by ring
  have e6 : (β - β') * t = β * t - β' * t := by ring
  exact ⟨by linarith, by linarith, by linarith⟩

theorem exists_small_c {α α' β β' : ℝ} (hα : α < α') (hβ : β' < β) :
    ∃ c > (0 : ℝ), c ≤ 1 / 2 ∧ |α| * c ≤ (α' - α) / 2 ∧ |β| * c ≤ (β - β') / 2 := by
  have hpa : 0 < (α' - α) / (2 * (|α| + 1)) := by apply div_pos <;> linarith [abs_nonneg α]
  have hpb : 0 < (β - β') / (2 * (|β| + 1)) := by apply div_pos <;> linarith [abs_nonneg β]
  set c := min (1 / 2) (min ((α' - α) / (2 * (|α| + 1))) ((β - β') / (2 * (|β| + 1)))) with hc
  have hc0 : 0 < c := lt_min (by norm_num) (lt_min hpa hpb)
  refine ⟨c, hc0, min_le_left _ _, ?_, ?_⟩
  · have : c ≤ (α' - α) / (2 * (|α| + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [abs_nonneg α]
  · have : c ≤ (β - β') / (2 * (|β| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [abs_nonneg β]

theorem geom_bound {A d τ a c t L : ℝ} (hA : 0 ≤ A) (hτv : τ = a + c * t)
    (h1 : L + A * (|a| + 1) ≤ t * (d / 2)) (hc : A * c ≤ d / 2) (ht0 : 0 ≤ t) :
    L + A * (τ + 1) ≤ d * t := by
  have h2 : A * τ ≤ A * |a| + A * c * t := by
    rw [hτv]
    have := mul_le_mul_of_nonneg_left (le_abs_self a) hA
    have e : A * (a + c * t) = A * a + A * c * t := by ring
    linarith
  have h3 := mul_le_mul_of_nonneg_right hc ht0
  have e4 : A * (τ + 1) = A * τ + A := by ring
  have e5 : A * (|a| + 1) = A * |a| + A := by ring
  have e6 : d / 2 * t = t * (d / 2) := by ring
  linarith

theorem logTime_nonneg {ρ k ε m : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hεk : ε < k)
    (hm : 0 < m) (hmK : m ≤ k - ε / 2) : 0 ≤ logTime ρ k ε m := by
  have hK0 : 0 < k - ε / 2 := by linarith
  unfold logTime
  refine div_nonneg (Real.log_nonneg ?_) (by positivity)
  rw [le_div_iff₀ (by positivity), one_mul]
  have h1 : ε * m ≤ ε * (k - ε / 2) := mul_le_mul_of_nonneg_left hmK hε.le
  have h2 : ε * (k - ε / 2) ≤ 2 * (k - ε / 2) * (k - ε / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hK0.le
  nlinarith

/-- The box step of the persistence lemma at one point. -/
theorem ge_of_box {D ρ k ε M T₀ T₁ δ t x τ L m α β : ℝ} (_hρ : 0 < ρ)
    (hw : HasC21d w (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x) (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1)
    (hM1 : 1 ≤ M) (hMT₀ : T₀ ≤ M) (hMT₁ : T₁ ≤ M) (hδ : 0 ≤ δ)
    (hT₁ : ∀ t, T₁ ≤ t → ∀ s ∈ Icc α β, rateFn w (t, s) ≤ δ)
    (hsup : ∀ t, T₀ ≤ t → ∀ x, α * t ≤ x → x ≤ β * t →
      ρ * w t x * (k - w t x) ≤ deriv (fun s => w s x) t - D * deriv (deriv (w t)) x)
    (hin : ∀ p ∈ boxC (t - τ) τ x L, M ≤ p.1 ∧ α * p.1 ≤ p.2 ∧ p.2 ≤ β * p.1)
    (hm : m = exp (-(δ * (t + 1))))
    (hb : ∀ (t₀ x₀ : ℝ) (w wt wx wxx : ℝ × ℝ → ℝ), HasC21 w wt wx wxx (boxO t₀ τ x₀ L) →
      ContinuousOn w (boxC t₀ τ x₀ L) → (∀ p ∈ boxC t₀ τ x₀ L, m ≤ w p ∧ w p ≤ 1) →
      (∀ p ∈ boxO t₀ τ x₀ L, ρ * w p * (k - w p) ≤ wt p - D * wxx p) →
      k - ε ≤ w (t₀ + τ, x₀)) :
    k - ε ≤ w t x := by
  have hOs : boxO (t - τ) τ x L ⊆ Ioi 0 ×ˢ univ := fun p hp =>
    ⟨show (0 : ℝ) < p.1 by linarith [(hin p (boxO_subset _ _ _ _ hp)).1], trivial⟩
  have hCs : boxC (t - τ) τ x L ⊆ Ici 0 ×ˢ univ := fun p hp =>
    ⟨show (0 : ℝ) ≤ p.1 by linarith [(hin p hp).1], trivial⟩
  have key := hb (t - τ) x (Function.uncurry w) _ _ _ (hw.mono hOs) (hwc.mono hCs)
    (fun p hp => by
      obtain ⟨h1', h2', h3'⟩ := hin p hp
      have hp0 : 0 < p.1 := by linarith
      refine ⟨?_, h1 p.1 hp0 p.2⟩
      have hs : p.2 / p.1 ∈ Icc α β := ⟨by rw [le_div_iff₀ hp0]; linarith,
        by rw [div_le_iff₀ hp0]; linarith⟩
      have hr := hT₁ p.1 (hMT₁.trans h1') _ hs
      unfold rateFn at hr
      simp only at hr
      rw [div_mul_cancel₀ _ hp0.ne', div_le_iff₀ hp0] at hr
      have hw0 := hpos p.1 hp0 p.2
      have hp1 : p.1 ≤ t + 1 := by have := hp.1.2; linarith
      have e1 : δ * p.1 ≤ δ * (t + 1) := mul_le_mul_of_nonneg_left hp1 hδ
      calc m = exp (-(δ * (t + 1))) := hm
        _ ≤ exp (-(δ * p.1)) := exp_le_exp.2 (by linarith)
        _ ≤ exp (Real.log (w p.1 p.2)) := exp_le_exp.2 (by linarith [mul_comm δ p.1])
        _ = Function.uncurry w p := exp_log hw0)
    (fun p hp => by
      obtain ⟨h1', h2', h3'⟩ := hin p (boxO_subset _ _ _ _ hp)
      exact hsup p.1 (hMT₀.trans h1') p.2 h2' h3')
  simpa [Function.uncurry_apply_pair] using key

/-- **Zero rate implies persistence.** -/
theorem ge_of_rate_small {D ρ k α β T₀ : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    (hw : HasC21d w (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x) (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1)
    (hsmall : ∀ δ > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ s ∈ Icc α β, rateFn w (t, s) ≤ δ)
    (hsup : ∀ t, T₀ ≤ t → ∀ x, α * t ≤ x → x ≤ β * t →
      ρ * w t x * (k - w t x) ≤ deriv (fun s => w s x) t - D * deriv (deriv (w t)) x) :
    ∀ α' β', α < α' → β' < β → ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, α' * t ≤ x →
      x ≤ β' * t → k - ε ≤ w t x := by
  intro α' β' hα hβ ε hε
  rcases le_or_gt k ε with hkε | hkε
  · exact ⟨1, fun t ht x _ _ => by linarith [hpos t (by linarith) x]⟩
  obtain ⟨βb, hβb, hbox⟩ := box_lower_log hD hρ hε hkε
  have hK0 : 0 < k - ε / 2 := by linarith
  obtain ⟨c, hc0, hc2, hcα, hcβ⟩ := exists_small_c hα hβ
  have hδ0 : 0 < c * (ρ * (k - ε / 2)) := by positivity
  obtain ⟨T₁, hT₁⟩ := hsmall _ hδ0
  have hτ : ∀ t, logTime ρ k ε (exp (-(c * (ρ * (k - ε / 2)) * (t + 1)))) =
      (Real.log (2 * (k - ε / 2) ^ 2 / ε) + c * (ρ * (k - ε / 2))) / (ρ * (k - ε / 2)) +
        c * t := by
    intro t
    rw [logTime_exp hρ hε hK0]
    have hC : ρ * (k - ε / 2) ≠ 0 := by positivity
    rw [div_add' _ _ _ hC]
    congr 1
    ring
  set a := (Real.log (2 * (k - ε / 2) ^ 2 / ε) + c * (ρ * (k - ε / 2))) / (ρ * (k - ε / 2))
    with ha
  set M := max T₀ (max T₁ 1) with hM
  set L := π / (2 * βb) with hL
  have hev1 : ∀ᶠ t in atTop, exp (-(c * (ρ * (k - ε / 2)) * (t + 1))) ≤ k - ε / 2 := by
    have : Tendsto (fun t : ℝ => exp (-(c * (ρ * (k - ε / 2)) * (t + 1)))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hδ0))
    exact this.eventually (ge_mem_nhds hK0)
  have hev3 : ∀ᶠ t in atTop, L + |α| * (|a| + 1) ≤ t * ((α' - α) / 2) :=
    (eventually_ge_atTop ((L + |α| * (|a| + 1)) / ((α' - α) / 2))).mono fun t ht => by
      rwa [div_le_iff₀ (by linarith)] at ht
  have hev4 : ∀ᶠ t in atTop, L + |β| * (|a| + 1) ≤ t * ((β - β') / 2) :=
    (eventually_ge_atTop ((L + |β| * (|a| + 1)) / ((β - β') / 2))).mono fun t ht => by
      rwa [div_le_iff₀ (by linarith)] at ht
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hev1.and ((eventually_ge_atTop
    (2 * (M + |a| + 1))).and (hev3.and hev4)))
  refine ⟨T, fun t ht x hx1 hx2 => ?_⟩
  obtain ⟨hmK, ht2, h3, h4⟩ := hT t ht
  have hM1 : 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hMT₀ : T₀ ≤ M := le_max_left _ _
  have hMT₁ : T₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have ht0 : 0 < t := by linarith [abs_nonneg a]
  set m := exp (-(c * (ρ * (k - ε / 2)) * (t + 1))) with hm
  have hm0 : 0 < m := exp_pos _
  set τ := logTime ρ k ε m with hτdef
  have hτv : τ = a + c * t := hτ t
  have hτ0 : 0 ≤ τ := logTime_nonneg hρ hε hkε hm0 hmK
  have hτ1 : τ ≤ |a| + t / 2 := by
    rw [hτv]
    have := le_abs_self a
    have := mul_le_mul_of_nonneg_right hc2 ht0.le
    linarith
  have hstart : M ≤ t - τ := by linarith [abs_nonneg a]
  have hin := box_in_cone_gen hτ0 (geom_bound (abs_nonneg α) hτv h3 hcα ht0.le)
    (geom_bound (abs_nonneg β) hτv h4 hcβ ht0.le) hx1 hx2 hstart
  exact ge_of_box hρ hw hwc hpos h1 hM1 hMT₀ hMT₁ hδ0.le hT₁ hsup hin rfl (hbox m hm0 hmK)

/-- `upperRate w ≤ 0` on `[α, β]` (with finite rates) gives the uniform smallness. -/
theorem rate_small_of_upperRate_nonpos {α β : ℝ} (hfin : RateFin w (Icc α β))
    (hzero : ∀ s ∈ Icc α β, upperRate w s ≤ 0) :
    ∀ δ > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ s ∈ Icc α β, rateFn w (t, s) ≤ δ := by
  intro δ hδ
  have hloc : ∀ s ∈ Icc α β, ∃ U ∈ 𝓝 s, ∃ T : ℝ, ∀ t, T ≤ t → ∀ s' ∈ U, rateFn w (t, s') ≤ δ := by
    intro s hs
    obtain ⟨Q, hQ⟩ := hfin s hs
    have h := eventually_lt_of_upperRate_lt hQ (by linarith [hzero s hs] : upperRate w s < δ)
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h
    obtain ⟨T, hT⟩ := mem_atTop_sets.1 hA
    exact ⟨B, hB, T, fun t ht s' hs' => (hAB ⟨hT t ht, hs'⟩).le⟩
  choose! U hU T hT using hloc
  obtain ⟨F, hFs, hcover⟩ := isCompact_Icc.elim_nhds_subcover U hU
  refine ⟨∑ s ∈ F, |T s|, fun t ht s' hs' => ?_⟩
  obtain ⟨s, hsF, hs'U⟩ := mem_iUnion₂.1 (hcover hs')
  exact hT s (hFs s hsF) t (le_trans (le_trans (le_abs_self _)
    (Finset.single_le_sum (f := fun s => |T s|) (fun _ _ => abs_nonneg _) hsF)) ht) s' hs'U

end LiuLiuLam.Internal.Rate

end
