/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import
    ReactionDiffusionLib.Foundations.CauchyProblemRegularity.ShiftSolutionComPrinUniqueness
public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.DuhamelTimeModulus

/-!
# Continuity of `IsShiftSolution` on `t > 0`

For `u(t) = G_t ∗ u₀ + ∫₀ᵗ G_{t−τ} ∗ F(τ) dτ` with `|u₀| ≤ A`, `|F| ≤ B` measurable:

* `duhamelForm_space_lipschitz`: `u(t, ·)` is Lipschitz with constant `Lip(t) = A/√(πt) + B·2√t/√π`;
* `duhamelForm_time_modulus`: `|u(t₁ + T, x) − u(t₁, x)| ≤ Lip(t₁)·2T/√(πT) + B T` (restart, then
  the heat semigroup on Lipschitz data);
* `duhamelForm_continuousOn`: `u` is continuous on `(0, ∞) × ℝ`;
* `shift_continuousOn`: hence every `IsShiftSolution` is continuous for `t > 0`.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory Real

/-- `duhamelTerm` is the Duhamel term `duhamelStep` of `ReactionDiffusionLib.Heat` with `D = 1`,
`c = 0`. -/
private theorem dhDuh_eq_duhQ (F : ℝ × ℝ → ℝ) (t x : ℝ) :
    duhamelTerm F t x = ReactionDiffusionLib.Heat.duhamelStep 1 0 t (fun τ z => F (τ, z)) x := by
  unfold duhamelTerm ReactionDiffusionLib.Heat.duhamelStep
  simp only [one_mul, zero_mul, add_zero]

/-- The space-Lipschitz constant at time `t`. -/
@[expose] noncomputable def duhamelLipConst (A B t : ℝ) : ℝ := A / √(π * t) + B * (2 * √t) / √π

private theorem lipT_nonneg {A B t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ duhamelLipConst A B t := by
  unfold duhamelLipConst; positivity

/-- **Space Lipschitz bound** for a Duhamel-form function. -/
theorem duhamelForm_space_lipschitz {u : ℝ × ℝ → ℝ} {u₀ : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {A B : ℝ}
    (hu₀ : Measurable u₀) (hA : ∀ z, |u₀ z| ≤ A) (hF : Measurable F) (hB : ∀ q, |F q| ≤ B)
    (hD : ∀ t x, 0 < t → u (t, x) = heatConv t u₀ x + duhamelTerm F t x) {t : ℝ} (ht : 0 < t)
    (a b : ℝ) : |u (t, a) - u (t, b)| ≤ duhamelLipConst A B t * |a - b| := by
  rw [hD t a ht, hD t b ht, dhDuh_eq_duhQ, dhDuh_eq_duhQ]
  have h1 := ReactionDiffusionLib.Heat.abs_conv_sub_conv_le ht hu₀.aestronglyMeasurable hA a b
  have hFm : Measurable (Function.uncurry fun τ z => F (τ, z)) := by
    have : (Function.uncurry fun τ z => F (τ, z)) = F := by funext p; rfl
    rw [this]; exact hF
  have h2 := ReactionDiffusionLib.Heat.duhamelStep_lipschitz (c := 0) (h := t) one_pos ht.le hFm
    (fun τ z => hB (τ, z)) a b
  unfold heatConv
  rw [mul_one] at h2
  have e : (∫ z, heatKernel t (a - z) * u₀ z) + ReactionDiffusionLib.Heat.duhamelStep 1 0 t
      (fun τ z => F (τ, z)) a - ((∫ z, heatKernel t (b - z) * u₀ z) +
      ReactionDiffusionLib.Heat.duhamelStep 1 0 t (fun τ z => F (τ, z)) b) =
      ((∫ z, heatKernel t (a - z) * u₀ z) - ∫ z, heatKernel t (b - z) * u₀ z) +
      (ReactionDiffusionLib.Heat.duhamelStep 1 0 t (fun τ z => F (τ, z)) a -
        ReactionDiffusionLib.Heat.duhamelStep 1 0 t (fun τ z => F (τ, z)) b) := by ring
  rw [e]
  calc _ ≤ |(∫ z, heatKernel t (a - z) * u₀ z) - ∫ z, heatKernel t (b - z) * u₀ z| +
        |ReactionDiffusionLib.Heat.duhamelStep 1 0 t (fun τ z => F (τ, z)) a -
          ReactionDiffusionLib.Heat.duhamelStep 1 0 t (fun τ z => F (τ, z)) b| := abs_add_le _ _
    _ ≤ A * (|a - b| / √(π * t)) + B * |a - b| / √π * (2 * √t) := add_le_add h1 h2
    _ = duhamelLipConst A B t * |a - b| := by unfold duhamelLipConst; ring

/-- A bound for a Duhamel-form function. -/
theorem duhamelForm_abs_le {u : ℝ × ℝ → ℝ} {u₀ : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {A B : ℝ}
    (hA : ∀ z, |u₀ z| ≤ A) (hB : ∀ q, |F q| ≤ B)
    (hD : ∀ t x, 0 < t → u (t, x) = heatConv t u₀ x + duhamelTerm F t x) {t : ℝ} (ht : 0 < t)
    (x : ℝ) : |u (t, x)| ≤ A + B * t := by
  rw [hD t x ht]
  have h1 := ReactionDiffusionLib.Heat.abs_heatConv_le ht hA x
  have h2 := abs_duhamelTerm_le hB ht.le x
  unfold heatConv
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Time modulus** for a Duhamel-form function, by restarting at `t₁`. -/
theorem duhamelForm_time_modulus {u : ℝ × ℝ → ℝ} {u₀ : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {A B : ℝ}
    (hu₀ : Measurable u₀) (hA : ∀ z, |u₀ z| ≤ A) (hF : Measurable F) (hB : ∀ q, |F q| ≤ B)
    (hD : ∀ t x, 0 < t → u (t, x) = heatConv t u₀ x + duhamelTerm F t x) {t₁ T : ℝ} (ht₁ : 0 < t₁)
    (hT : 0 < T) (x : ℝ) :
    |u (t₁ + T, x) - u (t₁, x)| ≤ duhamelLipConst A B t₁ * (2 * T / √(π * T)) + B * T := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0))
  have hR := duhamel_restart_at (M := A + B) hu₀ (fun z => (hA z).trans (by linarith)) hF
    (fun q => (hB q).trans (by linarith)) hD ht₁ hT x
  set φ : ℝ → ℝ := fun y => u (t₁, y)
  have hlip : ∀ a b, |φ a - φ b| ≤ duhamelLipConst A B t₁ * |a - b| :=
    duhamelForm_space_lipschitz hu₀ hA hF hB hD ht₁
  have hcont : Continuous φ := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨duhamelLipConst A B t₁, lipT_nonneg hA0 hB0⟩)
      fun a b => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]; exact hlip a b
  have hφb : ∀ y, |φ y| ≤ A + B * t₁ := fun y => duhamelForm_abs_le hA hB hD ht₁ y
  have h1 := ReactionDiffusionLib.Heat.conv_sub_self_le (c := 0) one_pos hT hcont hφb hlip x
  simp only [one_mul, zero_mul, add_zero, abs_zero, zero_add] at h1
  have h2 := abs_duhamelTerm_le (F := fun q => F (t₁ + q.1, q.2)) (fun q => hB _) hT.le x
  rw [hR]
  unfold heatConv
  have e : (∫ z, heatKernel T (x - z) * φ z) + duhamelTerm (fun q => F (t₁ + q.1, q.2)) T x - φ x =
      ((∫ z, heatKernel T (x - z) * φ z) - φ x) + duhamelTerm (fun q => F (t₁ + q.1, q.2)) T x := by
    ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- `2T/√(πT) = 2√T/√π` for `T ≥ 0`. -/
private theorem two_mul_div_sqrt_eq {T : ℝ} (hT : 0 ≤ T) : 2 * T / √(π * T) = 2 * √T / √π := by
  rcases hT.eq_or_lt with h | h
  · subst h; simp
  · rw [Real.sqrt_mul pi_pos.le]
    have hs : 0 < √T := Real.sqrt_pos.2 h
    have hp : 0 < √π := Real.sqrt_pos.2 pi_pos
    field_simp
    rw [Real.sq_sqrt hT]

/-- `duhamelLipConst` is bounded on `[t/2, 2t]`. -/
private theorem lipT_le {A B t s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t) (hs1 : t / 2 ≤ s)
    (hs2 : s ≤ 2 * t) : duhamelLipConst A B s ≤ duhamelLipConst A B (t / 2) + B *
    (2 * √(2 * t)) / √π := by
  unfold duhamelLipConst
  have h1 : A / √(π * s) ≤ A / √(π * (t / 2)) := by
    apply div_le_div_of_nonneg_left hA (Real.sqrt_pos.2 (by positivity))
    exact Real.sqrt_le_sqrt (by nlinarith [pi_pos])
  have h2 : B * (2 * √s) / √π ≤ B * (2 * √(2 * t)) / √π := by
    gcongr
  have h3 : 0 ≤ B * (2 * √(t / 2)) / √π := by positivity
  linarith

/-- For `K ≥ 0` and `ε > 0`, `K(δ + √δ) < ε` for some `δ ∈ (0, 1]`. -/
private theorem exists_delta_small {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ K * (δ + √δ) < ε := by
  set r := ε / (2 * K + 2)
  have hr : 0 < r := by positivity
  refine ⟨min 1 (r ^ 2), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  set δ := min 1 (r ^ 2)
  have hδ0 : 0 ≤ δ := le_min zero_le_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hsq : √δ ≤ r := by
    rw [show r = √(r ^ 2) from (Real.sqrt_sq hr.le).symm]
    exact Real.sqrt_le_sqrt (min_le_right _ _)
  have hδs : δ ≤ √δ := by
    have := Real.sqrt_le_sqrt hδ1
    rw [Real.sqrt_one] at this
    calc δ = √δ * √δ := (Real.mul_self_sqrt hδ0).symm
      _ ≤ √δ * 1 := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
      _ = √δ := mul_one _
  have h2 : K * (δ + √δ) ≤ 2 * K * r := by nlinarith
  have h3 : 2 * K * r < ε := by
    have : 2 * K * r = ε * (2 * K / (2 * K + 2)) := by simp only [r]; ring
    rw [this]
    have : 2 * K / (2 * K + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  linarith

/-- **Continuity** of a Duhamel-form function on `(0, ∞) × ℝ`. -/
theorem duhamelForm_continuousOn {u : ℝ × ℝ → ℝ} {u₀ : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {A B : ℝ}
    (hu₀ : Measurable u₀) (hA : ∀ z, |u₀ z| ≤ A) (hF : Measurable F) (hB : ∀ q, |F q| ≤ B)
    (hD : ∀ t x, 0 < t → u (t, x) = heatConv t u₀ x + duhamelTerm F t x) :
    ContinuousOn u (Ioi 0 ×ˢ univ) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0))
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have ht : (0 : ℝ) < t := ht
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set Lm := duhamelLipConst A B (t / 2) + B * (2 * √(2 * t)) / √π
  have hLm : 0 ≤ Lm := by have := lipT_nonneg (t := t / 2) hA0 hB0; positivity
  set K := Lm + Lm * 2 / √π + B
  have hK : 0 ≤ K := by positivity
  obtain ⟨δ₀, hδ₀, hδ₀1, hδ₀ε⟩ := exists_delta_small hK hε
  refine ⟨min δ₀ (t / 2), lt_min hδ₀ (by positivity), fun {p} hp => ?_⟩
  obtain ⟨t', x'⟩ := p
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
  obtain ⟨hpt, hpx⟩ := hp
  simp only at hpt hpx
  have hδt : min δ₀ (t / 2) ≤ t / 2 := min_le_right _ _
  have hδδ : min δ₀ (t / 2) ≤ δ₀ := min_le_left _ _
  have ht'1 : t / 2 ≤ t' := by have := (abs_lt.1 hpt).1; linarith
  have ht'2 : t' ≤ 2 * t := by have := (abs_lt.1 hpt).2; linarith
  have ht' : 0 < t' := by linarith
  rw [Real.dist_eq]
  -- space part at time `t'`
  have hsp : |u (t', x') - u (t', x)| ≤ Lm * δ₀ := by
    have := duhamelForm_space_lipschitz hu₀ hA hF hB hD ht' x' x
    have hl := lipT_le hA0 hB0 ht ht'1 ht'2
    calc _ ≤ duhamelLipConst A B t' * |x' - x| := this
      _ ≤ Lm * δ₀ := mul_le_mul hl (by linarith) (abs_nonneg _) hLm
  -- time part at `x`
  set T := |t' - t|
  have hT0 : 0 ≤ T := abs_nonneg _
  have hTδ : T ≤ δ₀ := by linarith
  have hsqT : √T ≤ √δ₀ := Real.sqrt_le_sqrt hTδ
  have htm : |u (t', x) - u (t, x)| ≤ Lm * (2 * √δ₀ / √π) + B * δ₀ := by
    rcases hT0.eq_or_lt with h0 | hpos
    · have : t' = t := by
        have := abs_eq_zero.1 h0.symm; linarith
      rw [this, sub_self, abs_zero]; positivity
    have hbound : ∀ t₁, t / 2 ≤ t₁ → t₁ ≤ 2 * t →
        duhamelLipConst A B t₁ * (2 * T / √(π * T)) + B * T ≤ Lm * (2 * √δ₀ / √π) + B * δ₀ := by
      intro t₁ h1 h2
      rw [two_mul_div_sqrt_eq hT0]
      have hl := lipT_le hA0 hB0 ht h1 h2
      have hq : 2 * √T / √π ≤ 2 * √δ₀ / √π := by gcongr
      have hl0 := lipT_nonneg (t := t₁) hA0 hB0
      have : duhamelLipConst A B t₁ * (2 * √T / √π) ≤ Lm * (2 * √δ₀ / √π) :=
        mul_le_mul hl hq (by positivity) hLm
      nlinarith
    rcases le_total t t' with hle | hle
    · have hTe : T = t' - t := by simp only [T]; exact abs_of_nonneg (by linarith)
      have := duhamelForm_time_modulus hu₀ hA hF hB hD ht (show 0 < t' -
          t by rw [← hTe]; exact hpos) x
      rw [show t + (t' - t) = t' by ring, ← hTe] at this
      exact this.trans (hbound t (by linarith) (by linarith))
    · have hTe : T = t - t' := by
        simp only [T]; rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      have := duhamelForm_time_modulus hu₀ hA hF hB hD ht'
          (show 0 < t - t' by rw [← hTe]; exact hpos) x
      rw [show t' + (t - t') = t by ring, ← hTe, abs_sub_comm] at this
      exact this.trans (hbound t' ht'1 ht'2)
  have hsum : Lm * δ₀ + (Lm * (2 * √δ₀ / √π) + B * δ₀) ≤ K * (δ₀ + √δ₀) := by
    have hs0 := Real.sqrt_nonneg δ₀
    have hpi : 0 < √π := Real.sqrt_pos.2 pi_pos
    have e1 : Lm * (2 * √δ₀ / √π) = Lm * 2 / √π * √δ₀ := by ring
    have h4 : B * δ₀ ≤ B * (δ₀ + √δ₀) := by nlinarith
    have h5 : Lm * δ₀ ≤ Lm * (δ₀ + √δ₀) := by nlinarith
    have h6 : Lm * 2 / √π * √δ₀ ≤ Lm * 2 / √π * (δ₀ + √δ₀) := by
      have : 0 ≤ Lm * 2 / √π := by positivity
      nlinarith
    simp only [K]; nlinarith
  calc |u (t', x') - u (t, x)| ≤ |u (t', x') - u (t', x)| + |u (t', x) - u (t, x)| := by
        have := abs_add_le (u (t', x') - u (t', x)) (u (t', x) - u (t, x))
        rwa [show u (t', x') - u (t', x) + (u (t', x) - u (t, x)) = u (t', x') - u (t, x) by
          ring] at this
    _ ≤ Lm * δ₀ + (Lm * (2 * √δ₀ / √π) + B * δ₀) := add_le_add hsp htm
    _ ≤ K * (δ₀ + √δ₀) := hsum
    _ < ε := hδ₀ε

/-- **Solutions in the class `IsShiftSolution` are continuous for `t > 0`.** -/
theorem shift_continuousOn {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {C : ℝ} (hg : Measurable g)
    (hgC : ∀ y, |g y| ≤ C) (hs : Measurable s) (hn₀ : Measurable n₀) (hn₀C : ∀ x, |n₀ x| ≤ C)
    (hn : IsShiftSolution g s n₀ n) : ContinuousOn n (Ioi 0 ×ˢ univ) := by
  obtain ⟨N, hN, -, -, hFm, hFb, hD⟩ := shiftSolution_duhamel_data hg hgC hs hn
  have hc := duhamelForm_continuousOn hn₀ hn₀C hFm hFb hD
  refine hc.congr fun p hp => ?_
  exact (posTime_indicator_of_pos hp.1 p.2).symm

end ReactionDiffusionLib.Cauchy
