/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison
public import ReactionDiffusionLib.Foundations.StrongMaxPrinCoopSys.StrongMaxPrinScalar

/-!
# Positivity of `u`

If `u₀ ≢ 0`, then `u > 0` for `t > 0`. Positivity near `t = 0` at a point comes from continuity;
it propagates forward by comparison with the Gaussian barrier `max(gaussBarrier, 0)` of the
library's strong maximum principle (`isGenSub_max_gaussBarrier_zero`), as in the library's
(private) `pos_propagates`, here on a half-space `{t > t₁}` (the solution is only defined for
`t ≥ 0`), with diffusion `1`, no drift, and `u_t − u_xx + Ku ≥ 0`, `K = 1 + a`.

## Main statements

* `pos_propagates_halfSpace`, `lvClassical_u_pos`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison ReactionDiffusionLib.MaxPrin

/-- **Positivity propagates forward in time** for a nonnegative generalized supersolution of
`w_t − w_xx + Kw ≥ 0` on `{t > t₁}`, continuous on `[t₁, t₀] × ℝ`. -/
theorem pos_propagates_halfSpace {K t₁ t₀ x₁ y₀ : ℝ} {W : ℝ × ℝ → ℝ} (hK : 0 ≤ K)
    (hWc : ContinuousOn W (Icc t₁ t₀ ×ˢ univ))
    (hsuper : IsGenSuper (fun _ => 0) (fun _ z => -(K * z)) W (Ioi t₁ ×ˢ univ))
    (hnn : ∀ p ∈ Icc t₁ t₀ ×ˢ (univ : Set ℝ), 0 ≤ W p) (ht : t₁ < t₀)
    (hpos : 0 < W (t₁, x₁)) : 0 < W (t₀, y₀) := by
  set m := W (t₁, x₁)
  have hcont : ContinuousAt (fun x => W (t₁, x)) x₁ := by
    have h1 : ContinuousOn (fun x => W (t₁, x)) univ :=
      hWc.comp (Continuous.prodMk_right t₁).continuousOn
        (fun x _ => ⟨⟨le_rfl, ht.le⟩, trivial⟩)
    exact h1.continuousAt univ_mem
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont (m / 2) (by positivity)
  set r := δ / 2 with hrdef
  have hr : 0 < r := by positivity
  have hnear : ∀ x, |x - x₁| ≤ r → m / 2 ≤ W (t₁, x) := by
    intro x hx
    have h1 : dist x x₁ < δ := by rw [Real.dist_eq]; linarith [hrdef]
    have h2 := hball h1
    rw [Real.dist_eq, abs_lt] at h2
    linarith [h2.1]
  set τ₀ := t₀ - t₁
  have hτ₀ : 0 < τ₀ := by simp only [τ₀]; linarith
  set ξ₀ := y₀ - x₁ + 0 * τ₀
  set A := exp (-(ξ₀ ^ 2 / (4 * τ₀)) - log (τ₀ + 1) / 2)
  have hA : 0 < A := exp_pos _
  obtain ⟨s₀, hs₀, hs₁, hsr⟩ := exists_gaussBarrier_scale (A := A) hr
  set κ := A / 2 * exp (log s₀ / 2)
  have hκ : 0 < κ := by positivity
  have hlogκ : log κ = log (A / 2) + log s₀ / 2 := by
    simp only [κ]; rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
  set ε := m / 2
  have hε : 0 < ε := by positivity
  set u : ℝ × ℝ → ℝ := fun p => max (MaxPrin.gaussBarrier s₀ ε κ K 0 t₁ x₁ p) 0
  have hcoeff : CoeffHyp (fun _ => (0 : ℝ)) (fun _ z => -(K * z)) (Ioi t₁ ×ˢ univ) :=
    ⟨continuousOn_const, fun _ => ⟨0, fun _ _ _ => by simp⟩, fun _ _ => ⟨|K|,
      fun _ _ z z' _ _ => by
        rw [show -(K * z) - -(K * z') = -(K * (z - z')) by ring, abs_neg, abs_mul]⟩⟩
  have hubdd : BddAbove (u '' (Icc t₁ t₀ ×ˢ univ)) := by
    refine ⟨ε, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact max_le (gaussBarrier_le hs₀ hε.le hK hκ.le hp.1.1) hε.le
  have hvbdd : BddBelow (W '' (Icc t₁ t₀ ×ˢ univ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hnn p hp
  have hinit : ∀ x : ℝ, u (t₁, x) ≤ W (t₁, x) := by
    intro x
    have hW0 : 0 ≤ W (t₁, x) := hnn _ ⟨⟨le_rfl, ht.le⟩, trivial⟩
    rcases le_or_gt |x - x₁| r with h | h
    · exact max_le ((gaussBarrier_le hs₀ hε.le hK hκ.le le_rfl).trans (hnear x h)) hW0
    · have hsq : r ^ 2 < (x - x₁) ^ 2 := by
        have := sq_lt_sq' (by linarith [abs_nonneg (x - x₁)]) h
        simpa [sq_abs] using this
      have hle : -(4 * s₀ * log κ) ≤ (x - x₁) ^ 2 := by
        rw [hlogκ]; nlinarith
      exact max_le ((gaussBarrier_init_nonpos (K := K) (β := 0) (t₁ := t₁) hs₀ hε.le hκ
        hle).trans hW0) hW0
  have hcmp := comparison_wholeLine hcoeff
    (continuousOn_max_gaussBarrier_zero hs₀ t₀) hWc hubdd hvbdd
    (isGenSub_max_gaussBarrier_zero hs₀) hsuper hinit t₀ ⟨ht.le, le_rfl⟩ y₀
  have hφ : log A + log s₀ / 2 ≤ gaussExponent s₀ 0 t₁ x₁ (t₀, y₀) := by
    have h1 : ξ₀ ^ 2 / (4 * (τ₀ + s₀)) ≤ ξ₀ ^ 2 / (4 * τ₀) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have h2 : log (τ₀ + s₀) ≤ log (τ₀ + 1) := log_le_log (by positivity) (by linarith)
    have hA' : log A = -(ξ₀ ^ 2 / (4 * τ₀)) - log (τ₀ + 1) / 2 := log_exp _
    unfold gaussExponent
    simp only
    rw [hA']
    linarith
  have hE : 2 * κ ≤ exp (gaussExponent s₀ 0 t₁ x₁ (t₀, y₀)) := by
    calc 2 * κ = exp (log A + log s₀ / 2) := by
          simp only [κ]; rw [exp_add, exp_log hA]; ring
      _ ≤ _ := exp_le_exp.2 hφ
  have hgb : 0 < MaxPrin.gaussBarrier s₀ ε κ K 0 t₁ x₁ (t₀, y₀) := by
    unfold MaxPrin.gaussBarrier
    exact mul_pos (mul_pos hε (exp_pos _)) (by linarith)
  exact lt_of_lt_of_le (lt_of_lt_of_le hgb (le_max_left _ _)) hcmp

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Positivity of `u`**: `u₀ ≢ 0` gives `u > 0`
for `t > 0`. -/
theorem lvClassical_u_pos (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (hu₀ne : u₀ ≠ 0) :
    ∀ t, 0 < t → ∀ x, 0 < u t x := by
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  obtain ⟨hU, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, 0 < u₀ x₀ := by
    by_contra h
    push Not at h
    exact hu₀ne (funext fun x => le_antisymm (h x) (hu₀I x).1)
  -- positivity at `(t₁, x₀)` for small `t₁ > 0`
  have hc0 : ContinuousWithinAt (Function.uncurry u) (Ici 0 ×ˢ univ) (0, x₀) :=
    hsol.1 _ ⟨le_rfl, trivial⟩
  have hu0x : Function.uncurry u (0, x₀) = u₀ x₀ := (hsol.2.2.2.2.2.1 x₀).1
  obtain ⟨ε, hε, hball⟩ := Metric.continuousWithinAt_iff.1 hc0 (u₀ x₀ / 2) (by positivity)
  intro t ht x
  set t₁ := min (ε / 2) (t / 2) with ht₁
  have ht₁0 : 0 < t₁ := lt_min (by positivity) (by positivity)
  have ht₁t : t₁ < t := (min_le_right _ _).trans_lt (by linarith)
  have hpos1 : 0 < u t₁ x₀ := by
    have h := hball (show (t₁, x₀) ∈ Ici (0 : ℝ) ×ˢ univ from ⟨ht₁0.le, trivial⟩)
      (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero,
          abs_of_pos ht₁0]
        exact max_lt ((min_le_left _ _).trans_lt (by linarith)) hε)
    rw [hu0x, Real.dist_eq, abs_lt] at h
    change 0 < Function.uncurry u (t₁, x₀)
    linarith [h.1]
  -- propagation
  set K := 1 + a with hK
  have hK0 : 0 ≤ K := by linarith
  have hO : IsOpen (Ioi t₁ ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hOs : Ioi t₁ ×ˢ (univ : Set ℝ) ⊆ Ioi 0 ×ˢ univ :=
    prod_mono (Ioi_subset_Ioi ht₁0.le) subset_rfl
  have hsuper : IsGenSuper (fun _ => 0) (fun _ z => -(K * z)) (Function.uncurry u)
      (Ioi t₁ ×ˢ univ) := by
    refine isGenSuper_of_isClassicalSuper hO ⟨_, _, _, hU.mono hOs, fun p hp => ?_⟩
    have hp' := hOs hp
    have h1 := hmem p.1 (le_of_lt hp'.1) p.2
    unfold parabolicOp
    have e := hUeq p hp'
    rw [one_mul] at e
    change 0 ≤ deriv (fun s => u s p.2) p.1 - deriv (deriv (u p.1)) p.2 - 0 * _ -
      -(K * u p.1 p.2)
    rw [e, hK]
    have := mul_nonneg h1.1.1 (show 0 ≤ 1 - u p.1 p.2 - a * v p.1 p.2 + (1 + a) by
      nlinarith [h1.1.2, h1.2.2, mul_le_mul_of_nonneg_left h1.2.2 ha])
    linarith
  exact pos_propagates_halfSpace (W := Function.uncurry u) hK0
    (hsol.1.mono (prod_mono (fun s hs => ht₁0.le.trans hs.1) subset_rfl)) hsuper
    (fun p hp => (hmem p.1 (ht₁0.le.trans hp.1.1) p.2).1.1) ht₁t hpos1

end GirardinLam.Internal

end
