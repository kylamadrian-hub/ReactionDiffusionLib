/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.RateDefs
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBIter
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison

/-!
# Linear growth of the upper rate from an exponential lower bound of the data

Tool for Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple
fronts II: exponentially decaying initial data* (arXiv:1908.05026v3), the left front of `v`.
If `0 ≤ w ≤ 1`, `w_t − D w_xx ≥ −K w` and `w(0, x) ≥ m e^{−lx}` for `x ≥ X`, then
`w(t, x) ≥ m e^{(Dl² − K)t − lx} − m e^{lX} e^{(4Dl² − K)t − 2lx}` (`ge_twoExp`: the positive
part of the right side, an exact solution of the linear equation, is a generalized subsolution
below the data), hence `upperRate w s ≤ ls + K` for `s > 3Dl + 1` (`upperRate_le_of_init`).
-/

public section

namespace LiuLiuLam.Internal.PartII

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Comparison
  GirardinLam.Internal LiuLiuLam.Internal.Rate LiuLiuLam.Internal.ThmB

theorem hasDerivAt_expAff_t (C α β x t : ℝ) :
    HasDerivAt (fun s => C * exp (α * s - β * x)) (α * (C * exp (α * t - β * x))) t := by
  have h1 : HasDerivAt (fun s => α * s - β * x) α t := by
    simpa using ((hasDerivAt_id t).const_mul α).sub_const (β * x)
  exact (h1.exp.const_mul C).congr_deriv (by ring)

theorem hasDerivAt_expAff_x (C α β t x : ℝ) :
    HasDerivAt (fun y => C * exp (α * t - β * y)) (-β * (C * exp (α * t - β * x))) x := by
  have h1 : HasDerivAt (fun y => α * t - β * y) (-β) x := by
    simpa using ((hasDerivAt_id x).const_mul β).const_sub (α * t)
  exact (h1.exp.const_mul C).congr_deriv (by ring)

/-- `C^{2,1}` structure of a difference of two exponentials `C e^{αt − βx}`. -/
theorem hasC21_twoExp (C₁ α₁ β₁ C₂ α₂ β₂ : ℝ) (O : Set (ℝ × ℝ)) :
    HasC21 (fun p => C₁ * exp (α₁ * p.1 - β₁ * p.2) - C₂ * exp (α₂ * p.1 - β₂ * p.2))
      (fun p => α₁ * (C₁ * exp (α₁ * p.1 - β₁ * p.2)) - α₂ * (C₂ * exp (α₂ * p.1 - β₂ * p.2)))
      (fun p => -β₁ * (C₁ * exp (α₁ * p.1 - β₁ * p.2)) -
        -β₂ * (C₂ * exp (α₂ * p.1 - β₂ * p.2)))
      (fun p => -β₁ * (-β₁ * (C₁ * exp (α₁ * p.1 - β₁ * p.2))) -
        -β₂ * (-β₂ * (C₂ * exp (α₂ * p.1 - β₂ * p.2)))) O := by
  refine ⟨fun p _ => ?_, fun p _ => ?_, fun p _ => ?_, ?_, ?_, ?_⟩
  · exact (hasDerivAt_expAff_t C₁ α₁ β₁ p.2 p.1).sub (hasDerivAt_expAff_t C₂ α₂ β₂ p.2 p.1)
  · exact (hasDerivAt_expAff_x C₁ α₁ β₁ p.1 p.2).sub (hasDerivAt_expAff_x C₂ α₂ β₂ p.1 p.2)
  · exact ((hasDerivAt_expAff_x C₁ α₁ β₁ p.1 p.2).const_mul (-β₁)).sub
      ((hasDerivAt_expAff_x C₂ α₂ β₂ p.1 p.2).const_mul (-β₂))
  · exact Continuous.continuousOn (by fun_prop)
  · exact Continuous.continuousOn (by fun_prop)
  · exact Continuous.continuousOn (by fun_prop)

variable {D K l m X : ℝ} {w : ℝ → ℝ → ℝ}

/-- **Lower barrier from an exponential lower bound of the data.** -/
theorem ge_twoExp (hD : 0 < D) (hl : 0 < l) (hm : 0 < m)
    (hw : HasC21d w (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (h01 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ w t x ∧ w t x ≤ 1)
    (hlin : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), -(K * w p.1 p.2) ≤
      deriv (fun s => w s p.2) p.1 - D * deriv (deriv (w p.1)) p.2)
    (hinit : ∀ x, X ≤ x → m * exp (-(l * x)) ≤ w 0 x) :
    ∀ t, 0 ≤ t → ∀ x, m * exp ((D * l ^ 2 - K) * t - l * x) -
      m * exp (l * X) * exp ((4 * D * l ^ 2 - K) * t - 2 * l * x) ≤ w t x := by
  set α := D * l ^ 2 - K with hα
  set A := exp (l * X) with hA
  have hA0 : 0 < A := exp_pos _
  set W : ℝ × ℝ → ℝ := fun p => m * exp (α * p.1 - l * p.2) -
    m * A * exp ((4 * D * l ^ 2 - K) * p.1 - (2 * l) * p.2) with hW
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  set f : ℝ × ℝ → ℝ → ℝ := fun _ z => -K * z with hf
  have hWsub : IsGenSubD D (fun _ => 0) f W (Ioi 0 ×ˢ univ) :=
    isGenSubD_of_isClassicalSubD hO ⟨_, _, _, hasC21_twoExp m α l (m * A)
      (4 * D * l ^ 2 - K) (2 * l) _, fun p _ => by
        simp only [parabolicOpD, hf, hW, hα]; ring_nf; exact le_rfl⟩
  have h0sub : IsGenSubD D (fun _ => 0) f (fun _ => 0) (Ioi 0 ×ˢ univ) :=
    isGenSubD_const hO fun _ _ => by simp [hf]
  have hsub := isGenSubD_max hWsub h0sub
  have hsup : IsGenSuperD D (fun _ => 0) f (Function.uncurry w) (Ioi 0 ×ˢ univ) :=
    isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hw, fun p hp => by
      simp only [parabolicOpD, hf]
      rw [show Function.uncurry w p = w p.1 p.2 from rfl]
      linarith [hlin p hp]⟩
  -- the bound `W ≤ m e^{|α|T}/(4A)` on `[0, T]`
  have hWle : ∀ p : ℝ × ℝ, 0 ≤ p.1 → W p ≤ m * exp (α * p.1) / (4 * A) := by
    intro p hp
    set y := exp (-(l * p.2)) with hy
    set E := exp (α * p.1) with hE
    set G := exp (3 * D * l ^ 2 * p.1) with hG
    have hG1 : 1 ≤ G := one_le_exp (by positivity)
    have e1 : exp (α * p.1 - l * p.2) = E * y := by
      rw [hE, hy, ← exp_add]; ring_nf
    have e2 : exp ((4 * D * l ^ 2 - K) * p.1 - 2 * l * p.2) = E * G * y * y := by
      rw [hE, hG, hy, ← exp_add, ← exp_add, ← exp_add]; congr 1; rw [hα]; ring
    have hy0 : 0 < y := exp_pos _
    have hE0 : 0 < E := exp_pos _
    change m * exp (α * p.1 - l * p.2) - m * A * exp ((4 * D * l ^ 2 - K) * p.1 - 2 * l * p.2)
      ≤ m * E / (4 * A)
    rw [e1, e2, le_div_iff₀ (by positivity)]
    have h1 : 0 ≤ (2 * A * y - 1) ^ 2 := sq_nonneg _
    have h2 : A * y * y ≤ A * G * y * y := by
      have : 0 ≤ A * y * y := by positivity
      nlinarith
    have h3 : 0 ≤ m * E := by positivity
    nlinarith [mul_nonneg h3 h1, mul_le_mul_of_nonneg_left h2 h3]
  intro t ht x
  have key := scalar_comparisonD (t₀ := 0) (T₁ := t) hD.le (f := f)
    (fun M' _ => ⟨|K|, fun _ _ z z' _ _ => by
      simp only [hf]
      rw [show -K * z - -K * z' = -K * (z - z') by ring, abs_mul, abs_neg]⟩)
    (Continuous.continuousOn (by simp only [hW]; fun_prop))
    (hwc.mono (prod_mono (fun s hs => hs.1) subset_rfl))
    ⟨max (m * exp (|α| * t) / (4 * A)) 1, fun p hp => ⟨by
      have hp0 : 0 ≤ p.1 := hp.1.1
      rw [abs_of_nonneg (le_max_right _ _)]
      refine max_le ((hWle p hp0).trans (le_max_of_le_left ?_))
        (zero_le_one.trans (le_max_right _ _))
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hm.le)
        (by positivity)
      exact (mul_le_mul_of_nonneg_right (le_abs_self α) hp0).trans
        (mul_le_mul_of_nonneg_left hp.1.2 (abs_nonneg α)), by
      have h := h01 p.1 hp.1.1 p.2
      rw [show Function.uncurry w p = w p.1 p.2 from rfl, abs_of_nonneg h.1]
      exact le_max_of_le_right h.2⟩⟩
    hsub hsup (fun y => by
      change max (W (0, y)) 0 ≤ w 0 y
      refine max_le ?_ (h01 0 le_rfl y).1
      simp only [hW, mul_zero, zero_sub]
      have e : exp (-(2 * l * y)) = exp (-(l * y)) * exp (-(l * y)) := by
        rw [← exp_add]; congr 1; ring
      have hy0 := exp_pos (-(l * y))
      rcases le_or_gt X y with hxy | hxy
      · have : 0 ≤ m * A * exp (-(2 * l * y)) := by positivity
        have h := hinit y hxy
        linarith
      · have hAy : 1 ≤ A * exp (-(l * y)) := by
          rw [hA, ← exp_add]; exact one_le_exp (by nlinarith)
        rw [e]
        have h0 := (h01 0 le_rfl y).1
        have : m * exp (-(l * y)) * 1 ≤ m * exp (-(l * y)) * (A * exp (-(l * y))) :=
          mul_le_mul_of_nonneg_left hAy (by positivity)
        nlinarith) t ⟨ht, le_rfl⟩ x
  have := (le_max_left _ _).trans key
  simpa [hW] using this

/-- **Linear growth of the upper rate**: `upperRate w s ≤ ls + K` for `s > 3Dl + 1`. -/
theorem upperRate_le_of_init (hD : 0 < D) (hl : 0 < l) (hm : 0 < m)
    (hw : HasC21d w (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x) (h01 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ w t x ∧ w t x ≤ 1)
    (hlin : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), -(K * w p.1 p.2) ≤
      deriv (fun s => w s p.2) p.1 - D * deriv (deriv (w p.1)) p.2)
    (hinit : ∀ x, X ≤ x → m * exp (-(l * x)) ≤ w 0 x) :
    ∀ s, 3 * D * l + 1 < s → upperRate w s ≤ l * s + K := by
  intro s hs
  have hb := ge_twoExp hD hl hm hw hwc h01 hlin hinit
  set η := min ((s - (3 * D * l + 1)) / 2) (D * l / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by positivity)
  have hηl : l * η ≤ D * l ^ 2 / 2 := by
    have : η ≤ D * l / 2 := min_le_right _ _
    have := mul_le_mul_of_nonneg_left this hl.le
    nlinarith
  set B := |Real.log (m / 2)| with hB
  set T := max (|X| + 1 / l) (2 * B / (D * l ^ 2) + 1) with hT
  refine upperRate_le_of_eventually hpos (fun t ht x => (h01 t ht.le x).2) ?_
  filter_upwards [prod_mem_prod (eventually_ge_atTop T) (Metric.ball_mem_nhds s hη0)] with p hp
  obtain ⟨ht, hs'⟩ := hp
  have ht : T ≤ p.1 := ht
  have hs' : |p.2 - s| < η := by
    have := Metric.mem_ball.1 hs'; rwa [Real.dist_eq] at this
  set t := p.1 with htdef
  set s' := p.2 with hs'def
  have hT1 : |X| + 1 / l ≤ t := (le_max_left _ _).trans ht
  have hT2 : 2 * B / (D * l ^ 2) + 1 ≤ t := (le_max_right _ _).trans ht
  have hB0 : 0 ≤ B := abs_nonneg _
  have ht0 : 0 < t := by
    have : 0 ≤ 2 * B / (D * l ^ 2) := by positivity
    linarith
  have hs'1 : 3 * D * l + 1 < s' := by
    have := (abs_lt.1 hs').1
    have : η ≤ (s - (3 * D * l + 1)) / 2 := min_le_left _ _
    linarith
  -- lower bound at `x = s't`
  set α := D * l ^ 2 - K with hα
  set E := exp (α * t - l * (s' * t)) with hE
  set F := exp (l * X + 3 * D * l ^ 2 * t - l * (s' * t)) with hF
  have hEF : exp (l * X) * exp ((4 * D * l ^ 2 - K) * t - 2 * l * (s' * t)) = E * F := by
    rw [hE, hF, ← exp_add, ← exp_add]; congr 1; rw [hα]; ring
  have hF2 : F ≤ 1 / 2 := by
    have h1 : l * X + 3 * D * l ^ 2 * t - l * (s' * t) ≤ -1 := by
      have h2 : l * (3 * D * l + 1) * t ≤ l * s' * t := by
        have := mul_le_mul_of_nonneg_left hs'1.le hl.le
        exact mul_le_mul_of_nonneg_right this ht0.le
      have h3 : l * X ≤ l * |X| := mul_le_mul_of_nonneg_left (le_abs_self X) hl.le
      have h4 : l * (|X| + 1 / l) ≤ l * t := mul_le_mul_of_nonneg_left hT1 hl.le
      rw [mul_add, mul_one_div_cancel hl.ne'] at h4
      nlinarith
    calc F ≤ exp (-1) := exp_le_exp.2 h1
      _ ≤ 1 / 2 := by
        have h2 : (1 : ℝ) + 1 ≤ exp 1 := add_one_le_exp 1
        have h3 : exp (-1) * exp 1 = 1 := by rw [← exp_add]; simp
        nlinarith [exp_pos (-1)]
  have hw1 : m / 2 * E ≤ w t (s' * t) := by
    have := hb t ht0.le (s' * t)
    rw [mul_assoc m, hEF] at this
    have hE0 : 0 < E := exp_pos _
    have : m * E * F ≤ m * E * (1 / 2) := mul_le_mul_of_nonneg_left hF2 (by positivity)
    nlinarith
  have hlog : Real.log (m / 2) + (α * t - l * (s' * t)) ≤ Real.log (w t (s' * t)) := by
    have := Real.log_le_log (by positivity) hw1
    rwa [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp] at this
  unfold rateFn
  rw [div_le_iff₀ ht0]
  have hBt : B ≤ D * l ^ 2 / 2 * t := by
    have h1 : 2 * B / (D * l ^ 2) ≤ t := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith
  have hss : l * s' ≤ l * s + l * η := by
    have := (abs_lt.1 hs').2
    nlinarith
  have hlB : -B ≤ Real.log (m / 2) := neg_abs_le _
  have : l * s' * t ≤ (l * s + D * l ^ 2 / 2) * t :=
    mul_le_mul_of_nonneg_right (by linarith) ht0.le
  rw [hα] at hlog
  nlinarith

end LiuLiuLam.Internal.PartII

end
