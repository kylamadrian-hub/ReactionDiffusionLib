/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBStrip
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBCone
public import ReactionDiffusionLib.Spreading.LowerSpeedSet

/-!
# Theorem B: assembly

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem B, p. 6: "Let `(uᵢ)` be any solution of (1.1) with the
initial data `u_{3,0} ≢ 0`. Suppose that `a₁₃, a₂₃ > 1` and (1.2) hold. Then
`c̲₃ ≥ 2√(d₃r₃)√(1 − a₃₁ − a₃₂)`, and for each small `η > 0`,
`lim_{t→∞} sup_{0<x<(c̲₃−η)t} (|u₁(t,x)| + |u₂(t,x)| + |u₃(t,x) − 1|) = 0`."

* `sol_mem`, `sol_eq₀`, `sol_eq₁`, `sol_eq₂`: bounds and the equations of (1.1);
* the hair-trigger cone of `u₃` (a supersolution of the logistic equation with rate
  `r₃(1 − a₃₁ − a₃₂)`, as `u₁, u₂ ≤ 1`), obtained inline from `cone_lower`;
* `thmB_internal`: Theorem B, with exactly the type of `LiuLiuLam.III.thmB`.

Route: cone, minimum principle on the strip between the cone and a
window of `lowerSpeedSet u₃`, then the iteration `m ↦ 1 − (a₃₁ + a₃₂)(1 − m)` of lower bounds of
`u₃` on cones, each step by comparison on bounded parabolic boxes (no limits of translates).
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison ReactionDiffusionLib.Spreading LiuLiuLam.III

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {u₀ : Fin 3 → ℝ → ℝ}
  {u : Fin 3 → ℝ → ℝ → ℝ}

theorem sol_mem (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hu₀ : ∀ i, Continuous (u₀ i) ∧ ∀ x, u₀ i x ∈ Set.Icc (0 : ℝ) 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    (∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1) ∧
    (u₀ 2 ≠ 0 → ∀ t, 0 < t → ∀ x, 0 < u 2 t x) := by
  have hd : ∀ i, 0 < (![d₁, 1, d₃] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [hd₁, hd₃]
  have hr : ∀ i, 0 < (![r₁, 1, r₃] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [hr₁, hr₃]
  have hA : ∀ i j, 0 ≤ (![![1, a₁₂, a₁₃], ![a₂₁, 1, a₂₃], ![a₃₁, a₃₂, 1]] : Fin 3 → Fin 3 → ℝ)
      i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hAii : ∀ i, (![![1, a₁₂, a₁₃], ![a₂₁, 1, a₂₃], ![a₃₁, a₃₂, 1]] : Fin 3 → Fin 3 → ℝ)
      i i = 1 := by
    intro i; fin_cases i <;> simp
  have hu₀' : ∀ i x, u₀ i x ∈ Icc (0 : ℝ) 1 := fun i x => (hu₀ i).2 x
  exact ⟨fun i t ht x => lvn_mem_Icc hd hr hA hAii hu₀' hsol i t ht x,
    fun hne => lvn_pos hd hr hA hAii hu₀' hsol 2 hne⟩

theorem sol_eq₀ (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), deriv (fun s => u 0 s p.2) p.1 -
      d₁ * deriv (deriv (u 0 p.1)) p.2 =
      r₁ * u 0 p.1 p.2 * (1 - u 0 p.1 p.2 - a₁₂ * u 1 p.1 p.2 - a₁₃ * u 2 p.1 p.2) := by
  intro p hp
  have := (hsol 0).2.2.2.2 p.1 hp.1 p.2
  simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero,
    Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_three, one_mul, Matrix.cons_val_one,
    Matrix.cons_val] at this
  rw [this]; ring

theorem sol_eq₁ (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), deriv (fun s => u 1 s p.2) p.1 -
      1 * deriv (deriv (u 1 p.1)) p.2 =
      1 * u 1 p.1 p.2 * (1 - a₂₁ * u 0 p.1 p.2 - u 1 p.1 p.2 - a₂₃ * u 2 p.1 p.2) := by
  intro p hp
  have := (hsol 1).2.2.2.2 p.1 hp.1 p.2
  simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero,
    Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_three, one_mul, Matrix.cons_val_one,
    Matrix.cons_val] at this
  rw [one_mul, this]; ring

theorem sol_eq₂ (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), deriv (fun s => u 2 s p.2) p.1 -
      d₃ * deriv (deriv (u 2 p.1)) p.2 =
      r₃ * u 2 p.1 p.2 * (1 - a₃₁ * u 0 p.1 p.2 - a₃₂ * u 1 p.1 p.2 - u 2 p.1 p.2) := by
  intro p hp
  have := (hsol 2).2.2.2.2 p.1 hp.1 p.2
  simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero,
    Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_three, one_mul, Matrix.cons_val_one,
    Matrix.cons_val] at this
  rw [this]; ring

/-- **Theorem B** (internal form, exact type of the statement). -/
theorem thmB_internal {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {u₀ : Fin 3 → ℝ → ℝ}
    {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (_hdr₃ : d₃ * r₃ < 1) (_hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1) (_ha₁₂₁ : 1 < a₁₂)
    (ha₃ : a₃₁ + a₃₂ < 1)
    (ha₁₃₁ : 1 < a₁₃) (ha₂₃₁ : 1 < a₂₃)
    (hu₀ : ∀ i, Continuous (u₀ i) ∧ ∀ x, u₀ i x ∈ Set.Icc (0 : ℝ) 1) (hu₃ : u₀ 2 ≠ 0)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    (∀ c < 2 * Real.sqrt (d₃ * r₃) * Real.sqrt (1 - a₃₁ - a₃₂), ∃ c' ∈ lowerSpeedSet (u 2),
      c < c') ∧
    ∀ c₀ : ℝ, (∃ c' ∈ lowerSpeedSet (u 2), c₀ < c') → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
      0 < x → x < c₀ * t → |u 0 t x| + |u 1 t x| + |u 2 t x - 1| ≤ η := by
  obtain ⟨hmem, hposf⟩ := sol_mem hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hu₀ hsol
  have hpos := hposf hu₃
  have hC : ∀ i, HasC21d (u i) (Ioi 0 ×ˢ univ) := fun i => lvn_hasC21 hsol i
  have hcont : ∀ i, ContinuousOn (Function.uncurry (u i)) (Ici 0 ×ˢ univ) := fun i => (hsol i).1
  have E0 := sol_eq₀ hsol
  have E1 := sol_eq₁ hsol
  have E2 := sol_eq₂ hsol
  set μ := 1 - a₃₁ - a₃₂ with hμ
  have hμ0 : 0 < μ := by rw [hμ]; linarith
  have hsup3 : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), r₃ * u 2 p.1 p.2 * (μ - u 2 p.1 p.2) ≤
      deriv (fun s => u 2 s p.2) p.1 - d₃ * deriv (deriv (u 2 p.1)) p.2 := by
    intro p hp
    rw [E2 p hp]
    have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
    have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
    have h2 := hmem 2 p.1 (le_of_lt hp.1) p.2
    have h3 : 0 ≤ r₃ * u 2 p.1 p.2 := mul_nonneg hr₃.le h2.1
    have h4 : μ - u 2 p.1 p.2 ≤ 1 - a₃₁ * u 0 p.1 p.2 - a₃₂ * u 1 p.1 p.2 - u 2 p.1 p.2 := by
      have := mul_le_mul_of_nonneg_left h0.2 ha₃₁.le
      have := mul_le_mul_of_nonneg_left h1.2 ha₃₂.le
      rw [hμ]; linarith
    exact mul_le_mul_of_nonneg_left h4 h3
  -- the cone
  have hcone : ∀ c < 2 * Real.sqrt (d₃ * r₃ * μ), ∃ κ > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x,
      |x| ≤ c * t → κ ≤ u 2 t x := fun c hc =>
    cone_lower (w := Function.uncurry (u 2)) hd₃ hr₃ hμ0 (hC 2) (hcont 2)
      (fun p hp => hmem 2 p.1 hp p.2) (fun x => hpos 1 one_pos x) hsup3 hc
  have hsq : 2 * Real.sqrt (d₃ * r₃) * Real.sqrt μ = 2 * Real.sqrt (d₃ * r₃ * μ) := by
    rw [Real.sqrt_mul (by positivity) μ, mul_assoc]
  have hm0 : 0 < Real.sqrt (d₃ * r₃ * μ) := Real.sqrt_pos.2 (by positivity)
  refine ⟨fun c hc => ?_, fun c₀ ⟨c', hc'mem, hc₀⟩ η hη => ?_⟩
  · -- first claim
    rw [hsq] at hc
    set m := 2 * Real.sqrt (d₃ * r₃ * μ) with hm
    set c' := (max c 0 + m) / 2 with hc'
    have hcc' : max c 0 < c' := by
      have := max_lt hc (by linarith : (0 : ℝ) < m); rw [hc']; linarith
    have hc'm : c' < m := by
      have := max_lt hc (by linarith : (0 : ℝ) < m); rw [hc']; linarith
    have hc'0 : 0 < c' := lt_of_le_of_lt (le_max_right c 0) hcc'
    obtain ⟨κ, hκ, T, hT⟩ := hcone ((c' + m) / 2) (by linarith)
    refine ⟨c', ⟨hc'0, κ, hκ, eventually_atTop.2 ⟨max T (1 / (c' + (c' + m) / 2)),
      fun t ht x hx1 hx2 => ?_⟩⟩, lt_of_le_of_lt (le_max_left c 0) hcc'⟩
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have ht1 : 1 / (c' + (c' + m) / 2) ≤ t := (le_max_right _ _).trans ht
    have hpos' : 0 < c' + (c' + m) / 2 := by linarith
    have h1 : 1 ≤ t * (c' + (c' + m) / 2) := by rwa [div_le_iff₀ hpos'] at ht1
    have ht0 : 0 ≤ t := by
      have : 0 < 1 / (c' + (c' + m) / 2) := by positivity
      linarith
    refine hT t htT x (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  · -- second claim
    obtain ⟨hc'0, δ, hδ, hwin⟩ := hc'mem
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hwin
    set c₁ := min (c' / 2) (Real.sqrt (d₃ * r₃ * μ)) with hc₁
    have hc₁0 : 0 < c₁ := lt_min (by linarith) hm0
    have hc₁c' : c₁ < c' := (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨κ, hκ, T₂, hT₂⟩ := hcone c₁ ((min_le_right _ _).trans_lt (by linarith))
    obtain ⟨δ', hδ', T₃, hT₃⟩ := strip_lower hd₃ hr₃ hμ0 hκ hδ hc₁0 hc₁c' (hC 2) (hcont 2)
      (fun t ht x => hmem 2 t ht x) hpos hsup3 hT₂ (fun t ht x h1 h2 => hT₁ t ht x h1 h2)
    set α₀ := -c₁ with hα₀
    have hgood0 : GoodLower (u 2) δ' α₀ c' := by
      intro α β hα hβ
      refine ⟨max (max T₃ 0) (1 / (2 * (c' - β))), fun t ht x hx1 hx2 => ?_⟩
      have ht3 : T₃ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
      have ht0 : 0 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
      have htb : 1 / (2 * (c' - β)) ≤ t := (le_max_right _ _).trans ht
      have h1 : 1 ≤ t * (2 * (c' - β)) := by rwa [div_le_iff₀ (by linarith)] at htb
      refine hT₃ t ht3 x ?_ (by nlinarith)
      have : -c₁ * t ≤ α * t := mul_le_mul_of_nonneg_right hα.le ht0
      linarith
    set m₀ := min δ' 1 with hm₀
    have hm₀0 : 0 < m₀ := lt_min hδ' one_pos
    have hgood₀ : GoodLower (u 2) m₀ α₀ c' := hgood0.mono (min_le_left _ _)
    -- upper bounds of `u₁, u₂` from a lower bound of `u₃`
    have hU : ∀ m ε, 0 < ε → GoodLower (u 2) m α₀ c' →
        GoodUpper (u 0) (u 1) (max (max (1 - a₁₃ * m) 0) (max (1 - a₂₃ * m) 0) + ε) α₀ c' := by
      intro m ε hε hg α β hα hβ
      obtain ⟨T, hT⟩ := upper_of_good (D := d₁) (ρ := r₁) (a := a₁₃) hd₁ hr₁ ha₁₃.le hε
        (hC 0) (hcont 0) (hmem 0) (fun p hp => by
          rw [E0 p hp]
          have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
          have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
          have h3 : 0 ≤ r₁ * u 0 p.1 p.2 := mul_nonneg hr₁.le h0.1
          have := mul_nonneg ha₁₂.le h1.1
          exact mul_le_mul_of_nonneg_left (by linarith) h3) hg α β hα hβ
      obtain ⟨T', hT'⟩ := upper_of_good (D := 1) (ρ := 1) (a := a₂₃) one_pos one_pos ha₂₃.le hε
        (hC 1) (hcont 1) (hmem 1) (fun p hp => by
          rw [E1 p hp]
          have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
          have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
          have h3 : 0 ≤ 1 * u 1 p.1 p.2 := by linarith [h1.1]
          have := mul_nonneg ha₂₁.le h0.1
          exact mul_le_mul_of_nonneg_left (by linarith) h3) hg α β hα hβ
      exact ⟨max T T', fun t ht x h1 h2 =>
        ⟨(hT t ((le_max_left _ _).trans ht) x h1 h2).trans (by
          have := le_max_left (max (1 - a₁₃ * m) 0) (max (1 - a₂₃ * m) 0); linarith),
        (hT' t ((le_max_right _ _).trans ht) x h1 h2).trans (by
          have := le_max_right (max (1 - a₁₃ * m) 0) (max (1 - a₂₃ * m) 0); linarith)⟩⟩
    -- the step
    have hstep : ∀ m, 0 ≤ m → m ≤ 1 → GoodLower (u 2) m α₀ c' → ∀ ε > (0 : ℝ),
        GoodLower (u 2) (1 - (a₃₁ + a₃₂) * (1 - m) - ε) α₀ c' := by
      intro m hm0' hm1 hg ε hε
      have hup := (hU m (ε / 2) (by linarith) hg).mono (M' := 1 - m + ε / 2) (by
        have e1 : max (1 - a₁₃ * m) 0 ≤ 1 - m :=
          max_le (by nlinarith) (by linarith)
        have e2 : max (1 - a₂₃ * m) 0 ≤ 1 - m :=
          max_le (by nlinarith) (by linarith)
        have := max_le e1 e2
        linarith)
      have hl := lower_of_good (D := d₃) (ρ := r₃) (a₁ := a₃₁) (a₂ := a₃₂) (ε := ε / 2) hd₃ hr₃
        ha₃₁.le ha₃₂.le hm₀0 (by linarith) (hC 2) (hcont 2) (hmem 2)
        (fun p hp => by rw [E2 p hp]) hgood₀ hup
      refine hl.mono ?_
      have : (a₃₁ + a₃₂) * (ε / 2) ≤ ε / 2 := by nlinarith
      nlinarith
    have hall := goodLower_all (by linarith) ha₃ (min_le_right _ _)
      (fun t ht x => (hmem 2 t ht x).1) hgood₀ hstep
    -- conclusion
    set m := max (1 - η / 3) (max (1 / a₁₃) (1 / a₂₃)) with hm
    have hm1 : m < 1 := max_lt (by linarith) (max_lt
      ((div_lt_one (by linarith)).2 ha₁₃₁) ((div_lt_one (by linarith)).2 ha₂₃₁))
    have hgm := hall m hm1
    have hma₁ : 1 ≤ a₁₃ * m := by
      have : 1 / a₁₃ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
      rw [div_le_iff₀ (by linarith)] at this; linarith
    have hma₂ : 1 ≤ a₂₃ * m := by
      have : 1 / a₂₃ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
      rw [div_le_iff₀ (by linarith)] at this; linarith
    have hup := hU m (η / 3) (by linarith) hgm
    rw [max_eq_right (by linarith : 1 - a₁₃ * m ≤ 0), max_eq_right (by linarith :
      1 - a₂₃ * m ≤ 0), max_self, zero_add] at hup
    obtain ⟨Ta, hTa⟩ := hgm 0 c₀ (by linarith) hc₀
    obtain ⟨Tb, hTb⟩ := hup 0 c₀ (by linarith) hc₀
    refine eventually_atTop.2 ⟨max (max Ta Tb) 0, fun t ht x hx0 hxc => ?_⟩
    have hta : Ta ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
    have htb : Tb ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    have h1 : 0 * t ≤ x := by linarith
    have hu3 := hTa t hta x h1 hxc.le
    obtain ⟨hu1, hu2⟩ := hTb t htb x h1 hxc.le
    have g0 := hmem 0 t ht0 x
    have g1 := hmem 1 t ht0 x
    have g2 := hmem 2 t ht0 x
    have hm' : 1 - η / 3 ≤ m := le_max_left _ _
    rw [abs_of_nonneg g0.1, abs_of_nonneg g1.1, abs_of_nonpos (by linarith [g2.2])]
    linarith

end LiuLiuLam.Internal.ThmB

end
