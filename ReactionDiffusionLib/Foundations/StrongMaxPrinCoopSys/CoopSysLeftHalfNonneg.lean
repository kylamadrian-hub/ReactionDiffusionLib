/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.StrongMaxPrinCoopSys.CoopSysFirstTouchingRect

/-!
# Nonnegativity on a left half-line for cooperative systems

Let `Z` (components `Z_k`, `k ∈ ι` finite) be `C^{2,1}` on `ℝ²` with, for `y ≤ yb`,

    Z_{k,t} − d_k Z_{k,yy} − c Z_{k,y} − Σ_j B_{kj} Z_j ≥ 0,

`d_k ≥ 0`, `B` Metzler with `B a ≤ −μ a` for some `a ≫ 0`, `μ > 0`. If `Z` is
bounded on `y ≤ yb`, `Z(t, yb) ≥ 0` for all `t`, and `Z ≥ −ε` for `y` near `−∞` uniformly in `t`,
then `Z ≥ 0` on `ℝ × (−∞, yb]` (`coop_halfline_nonneg`).

*Proof.* Compare on `[t₀ − T, t₀] × [y₁, yb]` the barrier
`W = Z + (ε + M e^{−α(t − t₀ + T)}) a`, `α = μ/2`, with `coop_pos_rect`, then let `T → ∞`, `ε → 0`.
-/

public section

namespace ReactionDiffusionLib.MaxPrin

open Set Real Comparison

theorem coop_halfline_nonneg {ι : Type*} [Fintype ι] {c μ yb : ℝ} {d a : ι → ℝ}
    {Z : ℝ × ℝ → ι → ℝ} {Zt Zy Zyy : ι → ℝ × ℝ → ℝ} {B : ℝ × ℝ → ι → ι → ℝ}
    (hd : ∀ k, 0 ≤ d k) (hZ : ∀ k, HasC21 (fun p => Z p k) (Zt k) (Zy k) (Zyy k) univ)
    (hM : ∀ p, IsMetzler (B p)) (hμ : 0 < μ) (ha : ∀ k, 0 < a k)
    (hBa : ∀ t y, y ≤ yb → ∀ k, ∑ j, B (t, y) k j * a j ≤ -(μ * a k))
    (hsup : ∀ t y, y ≤ yb → ∀ k,
      0 ≤ Zt k (t, y) - d k * Zyy k (t, y) - c * Zy k (t, y) - ∑ j, B (t, y) k j * Z (t, y) j)
    (hbdd : ∃ Mz, ∀ t y, y ≤ yb → ∀ k, |Z (t, y) k| ≤ Mz)
    (hbd : ∀ t k, 0 ≤ Z (t, yb) k)
    (hlim : ∀ ε > (0 : ℝ), ∃ Y, ∀ t y, y ≤ Y → ∀ k, -ε ≤ Z (t, y) k) :
    ∀ t y, y ≤ yb → ∀ k, 0 ≤ Z (t, y) k := by
  intro t₀ y₀ hy₀ k₀
  by_contra hneg
  push Not at hneg
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨k₀, Finset.mem_univ _⟩
  obtain ⟨kₘ, -, hkm⟩ := Finset.exists_min_image Finset.univ a hne
  set m := a kₘ
  have hm : 0 < m := ha kₘ
  have ham : ∀ k, m ≤ a k := fun k => hkm k (Finset.mem_univ k)
  obtain ⟨Mz, hMz⟩ := hbdd
  have hMz0 : 0 ≤ Mz := (abs_nonneg _).trans (hMz t₀ y₀ hy₀ k₀)
  set M := Mz / m
  have hM0 : 0 ≤ M := by positivity
  have hZM : ∀ t y, y ≤ yb → ∀ k, 0 ≤ Z (t, y) k + M * a k := by
    intro t y hy k
    have h1 : Mz ≤ M * a k := by
      calc Mz = M * m := by simp only [M]; field_simp
        _ ≤ M * a k := mul_le_mul_of_nonneg_left (ham k) hM0
    have h2 := neg_abs_le (Z (t, y) k)
    linarith [hMz t y hy k]
  have ha₀ := ha k₀
  set ε := -Z (t₀, y₀) k₀ / (4 * a k₀)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨Y, hY⟩ := hlim (ε * m / 2) (by positivity)
  set y₁ := min Y (y₀ - 1)
  have hy₁ : y₁ < y₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set α := μ / 2
  have hα : 0 < α := by positivity
  set T := max 1 (log ((M + 1) / ε) / α)
  have hT : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hdecay : M * exp (-(α * T)) ≤ ε := by
    have h1 : log ((M + 1) / ε) ≤ α * T := by
      have := le_max_right 1 (log ((M + 1) / ε) / α)
      rw [div_le_iff₀ hα] at this
      linarith
    have h2 : exp (-(α * T)) ≤ ε / (M + 1) := by
      calc exp (-(α * T)) ≤ exp (-log ((M + 1) / ε)) := exp_le_exp.2 (by linarith)
        _ = ε / (M + 1) := by
          rw [exp_neg, exp_log (by positivity), inv_div]
    calc M * exp (-(α * T)) ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left h2 hM0
      _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
  set t₁ := t₀ - T
  -- the barrier
  set e : ℝ → ℝ := fun s => exp (-(α * (s - t₁)))
  set W : ℝ × ℝ → ι → ℝ := fun p k => Z p k + (ε + M * e p.1) * a k
  set Wt : ι → ℝ × ℝ → ℝ := fun k p => Zt k p + M * (e p.1 * -α) * a k
  have he : ∀ s, HasDerivAt e (e s * -α) s := fun s => by
    have := (((hasDerivAt_id s).sub_const t₁).const_mul α).neg.exp
    simpa [e] using this
  have hW : ∀ k, HasC21 (fun p => W p k) (Wt k) (Zy k) (Zyy k) univ := by
    intro k
    have hce : Continuous e := by fun_prop
    refine ⟨fun p _ => ?_, fun p _ => ?_, fun p _ => (hZ k).hasDerivAt_xx p trivial, ?_,
      (hZ k).continuousOn_x, (hZ k).continuousOn_xx⟩
    · have h1 := (hZ k).hasDerivAt_t p trivial
      have h2 := (((he p.1).const_mul M).const_add ε).mul_const (a k)
      exact (h1.add h2).congr_deriv (by simp only [Wt])
    · exact ((hZ k).hasDerivAt_x p trivial).add_const ((ε + M * e p.1) * a k)
    · exact (hZ k).continuousOn_t.add (by fun_prop)
  have hpos := coop_pos_rect (c := c) (t₁ := t₁) (t₀ := t₀) (y₁ := y₁) (y₂ := yb) (B := B) hd hW hM
    ?_ ?_ ?_ ?_ t₀ y₀ (by simp only [t₁]; linarith) le_rfl hy₁.le hy₀ k₀
  · -- conclusion
    have h1 : W (t₀, y₀) k₀ ≤ Z (t₀, y₀) k₀ + 2 * ε * a k₀ := by
      have : M * e t₀ ≤ ε := by
        simp only [e, t₁, sub_sub_cancel]; exact hdecay
      simp only [W]
      nlinarith
    have h2 : 2 * ε * a k₀ = -Z (t₀, y₀) k₀ / 2 := by
      simp only [ε]; field_simp; ring
    linarith
  · -- the operator is positive
    intro t y _ _ _ hy k
    have h1 := hsup t y hy k
    have h2 := hBa t y hy k
    have hsum : ∑ j, B (t, y) k j * W (t, y) j =
        ∑ j, B (t, y) k j * Z (t, y) j + (ε + M * e t) * ∑ j, B (t, y) k j * a j := by
      simp only [W, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have het := exp_pos (-(α * (t - t₁)))
    have hka := ha k
    have h3 : (ε + M * e t) * ∑ j, B (t, y) k j * a j ≤ -((ε + M * e t) * (μ * a k)) := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ε + M * e t)
      linarith
    simp only [Wt]
    rw [hsum]
    have h4 : 0 < ε * μ * a k := by positivity
    have h5 : 0 ≤ M * e t * (μ - α) * a k := by
      have : 0 ≤ μ - α := by simp only [α]; linarith
      positivity
    nlinarith
  · -- `t = t₁`
    intro y _ hy k
    have h1 := hZM t₁ y hy k
    have h2 : e t₁ = 1 := by simp [e]
    simp only [W, h2]
    nlinarith [ha k]
  · -- `y = y₁`
    intro t _ _ k
    have h1 := hY t y₁ (min_le_left _ _) k
    have h2 := ham k
    have h3 : 0 ≤ M * e t * a k := by
      have := exp_pos (-(α * (t - t₁))); have := ha k; positivity
    simp only [W]
    nlinarith [ha k]
  · -- `y = yb`
    intro t _ _ k
    have h1 := hbd t k
    have h3 : 0 ≤ M * e t * a k := by
      have := exp_pos (-(α * (t - t₁))); have := ha k; positivity
    simp only [W]
    nlinarith [ha k]

end ReactionDiffusionLib.MaxPrin
