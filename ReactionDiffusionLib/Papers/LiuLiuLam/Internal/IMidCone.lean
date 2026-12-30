/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IRateZone
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Coexist

/-!
# Bounds towards the coexistence state behind the front of `v`

Tools for Q. Liu, S. Liu, K.-Y. Lam I, Theorem 1.3. For a classical solution of
`u_t − u_xx = u(1 − u − av)`, `v_t − dv_xx = rv(1 − v − bu)` with `0 < a, b < 1`:
* `goodLower_v_wide`: under `(H_∞)` and `dr ≥ 1`, `v ≥ κ > 0` on every cone inside
  `c₀t ≤ x ≤ 2√(dr) t`, `0 < c₀ < 2` (the rate of `v` vanishes at every `s ≤ 2√(dr)`);
* `coexist_bounds_v`: if `v ≥ m₀ > 0` on the cones inside `α₀t ≤ x ≤ β₀t`, then
  `v ≥ k₂ − ε` and `u ≤ k₁ + ε` there (iteration `m ↦ 1 − b(1 − am)`, fixed point `k₂`).
-/

public section

namespace LiuLiuLam.Internal.PartI

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  LiuLiuLam.Internal LiuLiuLam.Internal.Rate LiuLiuLam.Internal.ThmB GirardinLam.Internal

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **`v` is bounded below on `(c₀t, 2√(dr) t)`** when `dr ≥ 1` and `0 < c₀ < 2`. -/
theorem goodLower_v_wide (hd : 0 < d) (hr : 0 < r) (ha0 : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hdr : 1 ≤ d * r) (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (c₀ : ℝ) (hc₀ : 0 < c₀) (hc₀2 : c₀ < 2) :
    ∃ κ > (0 : ℝ), GoodLower v κ c₀ (2 * Real.sqrt (d * r)) := by
  have hmem := lvClassical_mem_Icc hd hr ha0.le hb0.le hH.2.1 hH.2.2.2.1 hsol
  obtain ⟨-, hV, -, hVeq⟩ := lvClassical_hasC21 hsol
  have hpos := lvClassical_v_pos hd hr ha0.le hb0.le hH.2.1 hH.2.2.2.1 hsol hH.2.2.2.2.2.1
  have hsmall := u_small_ahead hd hr ha0.le hb0.le hH hsol
  have h1 : ∀ t, 0 < t → ∀ x, v t x ≤ 1 := fun t ht x => (hmem t ht.le x).2.2
  have hnear : ∀ t, 0 < t → ∀ x, r * v t x * ((1 - b) - v t x) ≤
      deriv (fun s => v s x) t - d * deriv (deriv (v t)) x := by
    intro t ht x
    rw [hVeq (t, x) ⟨ht, trivial⟩]
    have g0 := hmem t ht.le x
    have : 0 ≤ r * v t x := mul_nonneg hr.le g0.2.1
    have := mul_le_mul_of_nonneg_left g0.1.2 hb0.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hfar : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 + ε) * t < x →
      v t x * (r - η - r * v t x) ≤ deriv (fun s => v s x) t - d * deriv (deriv (v t)) x := by
    intro ε hε η hη
    filter_upwards [hsmall ε hε (η / r) (by positivity), eventually_gt_atTop 0]
      with t ht ht0 x hx
    rw [hVeq (t, x) ⟨ht0, trivial⟩]
    have g0 := hmem t ht0.le x
    have hu := ht x hx
    have h2 : b * u t x ≤ η / r := by
      have := mul_le_mul_of_nonneg_right hb1.le g0.1.1
      linarith
    have h3 : r * (b * u t x) ≤ η := by
      have := mul_le_mul_of_nonneg_left h2 hr.le
      rwa [mul_div_cancel₀ _ hr.ne'] at this
    have h4 : r - η - r * v t x ≤ r * (1 - v t x - b * u t x) := by nlinarith
    have := mul_le_mul_of_nonneg_left h4 g0.2.1
    linarith
  have hm0 : 0 < r * (1 - b) := mul_pos hr (by linarith)
  have hsub := isSpeedSub_upperRate_step (m := r * (1 - b)) (R₀ := r) (c₂ := 2)
    (Ω := Ioi c₀) hd hr (by linarith) le_rfl isOpen_Ioi hV hsol.2.1 hpos h1 hnear hfar
  have hmR : r * (1 - b) ≤ r := by nlinarith
  have hs2 : (2 * Real.sqrt (d * r)) ^ 2 = 4 * d * r := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  refine ⟨(1 - b) / 2, by linarith, goodLower_of_rate_zero hd hr (by linarith) hV hsol.2.1
    hpos h1 hnear fun s hs hsS => ?_⟩
  refine le_zero_of_isSpeedSub_zone (c₂ := 2) (m := r * (1 - b)) (R₀ := r) hd hc₀.le hm0
    (locBdd_stepR _ _ _ _) hsub
    (fun _ _ => Eventually.of_forall (stepR_ge hmR)) (fun s' hs' => ?_) hc₀2
    (by nlinarith) s hs (Or.inr ?_)
  · exact nhdsWithin_le_nhds ((eventually_gt_nhds hs').mono fun t ht => by
      simp [stepR, not_le.2 ht])
  · have hs0 : 0 ≤ s := by linarith
    have : s ^ 2 ≤ (2 * Real.sqrt (d * r)) ^ 2 := pow_le_pow_left₀ hs0 hsS.le 2
    linarith

/-- **Bounds towards `(k₁, k₂)`** where `v` is bounded below by a positive constant. -/
theorem coexist_bounds_v (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hb₁ : b < 1) (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {m₀ α₀ β₀ : ℝ} (hm₀ : 0 < m₀)
    (hgv : GoodLower v m₀ α₀ β₀) :
    ∀ ε > (0 : ℝ), GoodLower v ((1 - b) / (1 - a * b) - ε) α₀ β₀ ∧
      GoodUpper1 u ((1 - a) / (1 - a * b) + ε) α₀ β₀ := by
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb₀.le hu₀I hv₀I hsol
  obtain ⟨hU, hV, hUeq, hVeq⟩ := lvClassical_hasC21 hsol
  have hmu : ∀ t, 0 ≤ t → ∀ x, 0 ≤ u t x ∧ u t x ≤ 1 := fun t ht x => (hmem t ht x).1
  have hmv : ∀ t, 0 ≤ t → ∀ x, 0 ≤ v t x ∧ v t x ≤ 1 := fun t ht x => (hmem t ht x).2
  set k₁ := (1 - a) / (1 - a * b) with hk₁
  set k₂ := (1 - b) / (1 - a * b) with hk₂
  have hab : 0 < 1 - a * b := by nlinarith
  have habne : 1 - a * b ≠ 0 := hab.ne'
  have habne' : 1 - b * a ≠ 0 := by rw [mul_comm]; exact habne
  have hk₁e : 1 - a * k₂ = k₁ := by rw [hk₁, hk₂]; field_simp; ring
  have hk₂e : 1 - b * k₁ = k₂ := by rw [hk₁, hk₂]; field_simp; ring
  have hk₂1 : k₂ ≤ 1 := by rw [hk₂, div_le_one hab]; nlinarith
  have hk₂0 : 0 ≤ k₂ := div_nonneg (by linarith) hab.le
  have hzero : GoodUpper1 (fun _ _ => (0 : ℝ)) 0 α₀ β₀ := fun _ _ _ _ =>
    ⟨0, fun _ _ _ _ _ => le_rfl⟩
  -- upper bound of `u` from a lower bound of `v`
  have hupu : ∀ m ε, 0 < ε → GoodLower v m α₀ β₀ →
      GoodUpper1 u (max (1 - a * m) 0 + ε) α₀ β₀ := fun m ε hε hg =>
    upper_of_good (D := 1) (ρ := 1) (a := a) one_pos one_pos ha₀.le hε hU hsol.1 hmu
      (fun p hp => le_of_eq (by rw [hUeq p hp]; ring)) hg
  -- lower bound of `v` from an upper bound of `u`
  have hvlo : ∀ M ε, 0 < ε → GoodUpper1 u M α₀ β₀ →
      GoodLower v (1 - b * M - ε) α₀ β₀ := fun M ε hε hg => by
    have := lower_of_good2 (D := d) (ρ := r) (a₁ := b) (a₂ := 0) (M₁ := M) (M₂ := 0)
      (m₀ := m₀) (ε := ε) hd hr hb₀.le le_rfl hm₀ hε (w := v) (v₁ := u)
      (v₂ := fun _ _ => 0) hV hsol.2.1 hmv (fun p hp => le_of_eq (by
        rw [hVeq p hp]; ring)) hgv hg hzero
    exact this.mono (by linarith)
  have hθ0 : 0 ≤ a * b := by positivity
  have hθ1 : a * b < 1 := by nlinarith
  have hind : ∀ n : ℕ, ∀ ε > (0 : ℝ), GoodLower v (k₂ - (a * b) ^ n * k₂ - ε) α₀ β₀ := by
    intro n
    induction n with
    | zero =>
      intro ε hε
      exact (goodLower_zero (fun t ht x => (hmv t ht x).1) α₀ β₀).mono (by simp; linarith)
    | succ n ih =>
      intro ε hε
      set D := (a * b) ^ n * k₂ with hD
      have hD0 : 0 ≤ D := mul_nonneg (pow_nonneg hθ0 n) hk₂0
      have hg := ih (ε / 4) (by positivity)
      have hu := hupu _ (ε / 4) (by positivity) hg
      have harg : 0 ≤ 1 - a * (k₂ - D - ε / 4) := by
        have : a * (k₂ - D - ε / 4) ≤ a * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) ha₀.le
        linarith
      rw [max_eq_left harg] at hu
      have hv := hvlo _ (ε / 4) (by positivity) hu
      refine hv.mono ?_
      have e : 1 - b * (1 - a * (k₂ - D - ε / 4) + ε / 4) - ε / 4 =
          k₂ - a * b * D - (a * b + b + 1) * (ε / 4) := by
        linear_combination hk₂e - b * hk₁e
      rw [e, pow_succ]
      have : (a * b + b + 1) * (ε / 4) ≤ 3 * (ε / 4) := by
        have : a * b + b + 1 ≤ 3 := by nlinarith
        nlinarith
      have e2 : (a * b) ^ n * (a * b) * k₂ = a * b * D := by rw [hD]; ring
      rw [e2]; linarith
  have hfin : ∀ ε > (0 : ℝ), GoodLower v (k₂ - ε) α₀ β₀ := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity) hθ1
    refine (hind n (ε / 2) (by positivity)).mono ?_
    have : (a * b) ^ n * k₂ ≤ (a * b) ^ n := by
      have := pow_nonneg hθ0 n
      nlinarith
    linarith
  intro ε hε
  refine ⟨hfin ε hε, ?_⟩
  have hu := hupu _ (ε / 2) (by positivity) (hfin (ε / 2) (by positivity))
  have harg : 0 ≤ 1 - a * (k₂ - ε / 2) := by
    have : a * (k₂ - ε / 2) ≤ a * 1 := mul_le_mul_of_nonneg_left (by linarith) ha₀.le
    linarith
  rw [max_eq_left harg] at hu
  refine goodUpper1_mono hu ?_
  have : a * (ε / 2) ≤ ε / 2 := by nlinarith
  have e : 1 - a * (k₂ - ε / 2) + ε / 2 = k₁ + a * (ε / 2) + ε / 2 := by
    linear_combination hk₁e
  rw [e]; linarith

end LiuLiuLam.Internal.PartI

end
