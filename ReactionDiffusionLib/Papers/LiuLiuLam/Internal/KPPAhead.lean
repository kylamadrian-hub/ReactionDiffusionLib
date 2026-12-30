/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBIter
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.SimExpAtTop

/-!
# Exponential barriers ahead of a KPP front

Tool for Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with
three species* (arXiv:1910.04217v2), Theorem 1.2 (and the parts "ahead of the fronts" of the
two-species theorems of parts I and II). If `0 ≤ w ≤ 1`, `w_t − D w_xx ≤ ρ w (1 − w)` and
`w(0, x) ≤ C e^{−μx}`, then `w(t, x) ≤ C e^{−μ(x − (Dμ + ρ/μ)t)}` (`exp_ahead`: comparison with
`min(1, C e^{−μ(x − st)})`, a generalized supersolution). Consequences: compactly supported
data spread at most at speed `2√(Dρ)` (`init_le_of_support`, `exists_eq_zero_of_hasCompactSupport`),
data `≲ e^{−ℓx}` at most at speed `Dℓ + ρ/ℓ` for `ℓ < √(ρ/D)` (`init_le_of_simExp`,
`eventually_le_of_exp`).
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Comparison
  GirardinLam.Internal

variable {D ρ μ C : ℝ} {w : ℝ → ℝ → ℝ}

/-- **Exponential barrier.** -/
theorem exp_ahead (hD : 0 < D) (hρ : 0 < ρ) (hμ : 0 < μ) (hC : 0 ≤ C)
    (hw : HasC21d w (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (h01 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ w t x ∧ w t x ≤ 1)
    (hsub : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), deriv (fun s => w s p.2) p.1 -
      D * deriv (deriv (w p.1)) p.2 ≤ ρ * w p.1 p.2 * (1 - w p.1 p.2))
    (hinit : ∀ x, w 0 x ≤ C * exp (-(μ * x))) :
    ∀ t, 0 ≤ t → ∀ x, w t x ≤ C * exp (-(μ * (x - (D * μ + ρ / μ) * t))) := by
  set s := D * μ + ρ / μ with hs
  have hμs : μ * s = D * μ ^ 2 + ρ := by rw [hs]; field_simp
  set W : ℝ × ℝ → ℝ := fun p => C * exp (-(μ * (p.2 - s * p.1))) with hW
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  set f : ℝ × ℝ → ℝ → ℝ := fun _ z => ρ * z * (1 - z) with hf
  have hWC : HasC21 W (fun p => μ * s * W p) (fun p => -μ * W p) (fun p => μ ^ 2 * W p)
      (Ioi 0 ×ˢ univ) := by
    refine ⟨fun p _ => ?_, fun p _ => ?_, fun p _ => ?_, ?_, ?_, ?_⟩
    · have h1 : HasDerivAt (fun t => -(μ * (p.2 - s * t))) (μ * s) p.1 := by
        have := (((hasDerivAt_id p.1).const_mul s).const_sub p.2).const_mul μ |>.neg
        exact this.congr_deriv (by simp)
      have := (h1.exp).const_mul C
      exact this.congr_deriv (by simp only [hW]; ring)
    · have h1 : HasDerivAt (fun y => -(μ * (y - s * p.1))) (-μ) p.2 := by
        have := (((hasDerivAt_id p.2).sub_const (s * p.1)).const_mul μ).neg
        exact this.congr_deriv (by simp)
      have := (h1.exp).const_mul C
      exact this.congr_deriv (by simp only [hW]; ring)
    · have h1 : HasDerivAt (fun y => -(μ * (y - s * p.1))) (-μ) p.2 := by
        have := (((hasDerivAt_id p.2).sub_const (s * p.1)).const_mul μ).neg
        exact this.congr_deriv (by simp)
      have := ((h1.exp).const_mul C).const_mul (-μ)
      exact this.congr_deriv (by simp only [hW]; ring)
    · exact Continuous.continuousOn (by simp only [hW]; fun_prop)
    · exact Continuous.continuousOn (by simp only [hW]; fun_prop)
    · exact Continuous.continuousOn (by simp only [hW]; fun_prop)
  have hW0 : ∀ p, 0 ≤ W p := fun p => by simp only [hW]; positivity
  have hsupW : IsGenSuperD D (fun _ => 0) f W (Ioi 0 ×ˢ univ) :=
    isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hWC, fun p _ => by
      simp only [parabolicOpD, hf]
      have := hW0 p
      have e : μ * s * W p - D * (μ ^ 2 * W p) - 0 * (-μ * W p) - ρ * W p * (1 - W p) =
          ρ * W p ^ 2 := by rw [hμs]; ring
      rw [e]; positivity⟩
  have hsup1 : IsGenSuperD D (fun _ => 0) f (fun _ => 1) (Ioi 0 ×ˢ univ) :=
    isGenSuperD_const hO fun _ _ => by simp [hf]
  have hsup := isGenSuperD_min hsup1 hsupW
  have hsubw : IsGenSubD D (fun _ => 0) f (Function.uncurry w) (Ioi 0 ×ˢ univ) :=
    isGenSubD_of_isClassicalSubD hO ⟨_, _, _, hw, fun p hp => by
      simp only [parabolicOpD, hf]
      rw [show Function.uncurry w p = w p.1 p.2 from rfl]
      linarith [hsub p hp]⟩
  intro t ht x
  have key := scalar_comparisonD (t₀ := 0) (T₁ := t) hD.le (f := f)
    (fun M' _ => ⟨|ρ| * (|1| + 2 * M'), fun _ _ z z' hz hz' => lip_logisticG le_rfl hz hz'⟩)
    (hwc.mono (prod_mono (fun s hs => hs.1) subset_rfl))
    (Continuous.continuousOn (by simp only [hW]; fun_prop))
    ⟨1, fun p hp => ⟨by
      have h := h01 p.1 hp.1.1 p.2
      rw [show Function.uncurry w p = w p.1 p.2 from rfl, abs_of_nonneg h.1]; exact h.2, by
      rw [abs_of_nonneg (le_min zero_le_one (hW0 p))]; exact min_le_left _ _⟩⟩
    hsubw hsup (fun y => by
      change w 0 y ≤ min 1 (W (0, y))
      refine le_min (h01 0 le_rfl y).2 ?_
      simp only [hW, mul_zero, sub_zero]
      exact hinit y) t ⟨ht, le_rfl⟩ x
  exact key.trans (min_le_right _ _)

/-- Barrier eventually below `η` beyond `ct`, `c > s`. -/
theorem eventually_le_of_exp {s c η : ℝ} (hμ : 0 < μ) (hC : 0 ≤ C) (hc : s < c) (hη : 0 < η)
    (h : ∀ t, 0 ≤ t → ∀ x, w t x ≤ C * exp (-(μ * (x - s * t)))) :
    ∀ᶠ t in atTop, ∀ x, c * t < x → w t x ≤ η := by
  have hlim : Tendsto (fun t => C * exp (-(μ * ((c - s) * t)))) atTop (𝓝 (C * 0)) := by
    refine (tendsto_exp_atBot.comp ?_).const_mul C
    have : Tendsto (fun t : ℝ => μ * ((c - s) * t)) atTop atTop :=
      (tendsto_id.const_mul_atTop (by linarith : 0 < c - s)).const_mul_atTop hμ
    exact tendsto_neg_atTop_atBot.comp this
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hη), eventually_ge_atTop 0] with t ht ht0 x hx
  refine (h t ht0 x).trans (le_trans ?_ ht.le)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC
  have : (c - s) * t ≤ x - s * t := by nlinarith
  nlinarith

/-- Compactly supported data: `w(0, x) ≤ e^{μR} e^{−μx}`. -/
theorem init_le_of_support {g : ℝ → ℝ} {R : ℝ} (hμ : 0 < μ) (hg1 : ∀ x, g x ≤ 1)
    (hR : ∀ x, R < x → g x = 0) : ∀ x, g x ≤ exp (μ * R) * exp (-(μ * x)) := by
  intro x
  rcases le_or_gt x R with hx | hx
  · rw [← exp_add]
    exact (hg1 x).trans (one_le_exp (by nlinarith))
  · rw [hR x hx]; positivity

/-- A compactly supported function vanishes beyond some `R`. -/
theorem exists_eq_zero_of_hasCompactSupport {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    ∃ R : ℝ, ∀ x, R < x → g x = 0 := by
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall 0
  refine ⟨R, fun x hx => image_eq_zero_of_notMem_tsupport fun hmem => ?_⟩
  have := hR hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  linarith [le_abs_self x]

/-- Data `≲ e^{−ℓx}` at `+∞` and `≤ 1`: `g(x) ≤ C e^{−μx}` for every `μ ∈ (0, ℓ]`. -/
theorem init_le_of_simExp {g : ℝ → ℝ} {ℓ : ℝ} (hμ : 0 < μ) (hμℓ : μ ≤ ℓ)
    (hg1 : ∀ x, g x ≤ 1) (hg : LiuLiuLam.II.simExpAtTop g ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, g x ≤ C * exp (-(μ * x)) := by
  obtain ⟨m, M, hm, hev⟩ := hg
  obtain ⟨X, hX⟩ := eventually_atTop.1 hev
  set X' := max X 0 with hX'
  have hM : 0 ≤ M := by
    have := hX X' (le_max_left _ _); linarith [this.1, this.2]
  refine ⟨max M (exp (μ * X')), le_max_of_le_left hM, fun x => ?_⟩
  rcases le_or_gt X' x with hx | hx
  · have h1 := (hX x ((le_max_left _ _).trans hx)).2
    have hx0 : 0 ≤ x := (le_max_right _ _).trans hx
    have h2 : g x ≤ M * exp (-(ℓ * x)) := by
      have he := exp_pos (ℓ * x)
      rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ he]; linarith [mul_comm (exp (ℓ * x)) (g x)]
    refine h2.trans (mul_le_mul (le_max_left _ _) (exp_le_exp.2 (by nlinarith)) (exp_pos _).le
      (le_max_of_le_left hM))
  · have : 1 ≤ max M (exp (μ * X')) * exp (-(μ * x)) := by
      calc (1 : ℝ) ≤ exp (μ * X') * exp (-(μ * x)) := by
            rw [← exp_add]; exact one_le_exp (by nlinarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
    exact (hg1 x).trans this

end LiuLiuLam.Internal.ThmB

end
