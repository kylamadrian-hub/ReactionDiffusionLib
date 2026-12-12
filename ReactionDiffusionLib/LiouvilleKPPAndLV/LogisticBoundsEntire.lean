/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.StrongMaxPrinCoopSys.StrongMaxPrinScalar
import ReactionDiffusionLib.Foundations.ComPrinSuperSub.WeakMaxPrinUnboundedDomain

/-!
# Logistic bounds for entire scalar sub- and supersolutions

For `D > 0`, `ρ > 0` and a `C^{2,1}` function `w` on `ℝ²`:

* `logistic_comparison`: the comparison principle on `[t₁, ∞) × ℝ` for the operator
  `w_t − D w_yy − c w_y − ρ w(θ − w)`, by the rescaling `y = √D x` (`MaxPrin.hasC21_rescale`) and
  `comparison_wholeLine`;
* `le_of_logistic_sub`: if `0 ≤ w ≤ M` and `w_t − D w_yy − c w_y ≤ ρ w(θ − w)` on `ℝ²`, then
  `w ≤ max θ 0` (supersolution `θ + K e^{−ρθ(t − t₁)}` for `θ > 0`, then `t₁ → −∞`);
* `ge_of_logistic_super`: if `w ≥ m > 0` and `w_t − D w_yy − c w_y ≥ ρ w(θ − w)` on `ℝ²`, then
  `w ≥ θ` (subsolution `θ − (θ − m) e^{−ρm(t − t₁)}`, then `t₁ → −∞`).

These are comparisons with spatially homogeneous solutions of the logistic equation.
-/

public section

namespace ReactionDiffusionLib.Liouville

open Set Filter Topology Comparison Real

/-- The logistic reaction `ρ z (θ − z)` of the comparison library. -/
@[expose] def logisticReaction (ρ θ : ℝ) : ℝ × ℝ → ℝ → ℝ := fun _ z => ρ * z * (θ - z)

theorem logisticReaction_coeffHyp (β ρ θ : ℝ) (Dm : Set (ℝ × ℝ)) :
    CoeffHyp (fun _ => β) (logisticReaction ρ θ) Dm := by
  refine ⟨continuousOn_const, fun _ => ⟨|β|, fun _ _ _ => le_rfl⟩, fun M _ => ?_⟩
  refine ⟨|ρ| * (|θ| + 2 * M), fun _ _ z z' hz hz' => ?_⟩
  have e : logisticReaction ρ θ (0, 0) z - logisticReaction ρ θ (0, 0) z' = ρ *
      (θ - z - z') * (z - z') := by
    simp only [logisticReaction]; ring
  simp only [logisticReaction] at e ⊢
  rw [e, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    (abs_nonneg _)
  calc |θ - z - z'| ≤ |θ| + |z| + |z'| := by
        have := abs_sub (θ - z) z'; have := abs_sub θ z; linarith
    _ ≤ |θ| + 2 * M := by linarith

/-- **Comparison** for `w_t − D w_yy − c w_y = ρ w (θ − w)` on `[t₁, ∞) × ℝ`. -/
theorem logistic_comparison {D c ρ θ t₁ : ℝ} {u ut uy uyy v vt vy vyy : ℝ × ℝ → ℝ} (hD : 0 < D)
    (hu : HasC21 u ut uy uyy univ) (hv : HasC21 v vt vy vyy univ)
    (huB : ∃ M, ∀ p, u p ≤ M) (hvB : ∃ m, ∀ p, m ≤ v p)
    (hsub : ∀ p : ℝ × ℝ, t₁ < p.1 → ut p - D * uyy p - c * uy p ≤ ρ * u p * (θ - u p))
    (hsup : ∀ p : ℝ × ℝ, t₁ < p.1 → ρ * v p * (θ - v p) ≤ vt p - D * vyy p - c * vy p)
    (hinit : ∀ y, u (t₁, y) ≤ v (t₁, y)) : ∀ t y, t₁ ≤ t → u (t, y) ≤ v (t, y) := by
  set s := Real.sqrt D with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hD
  have hss : s * s = D := Real.mul_self_sqrt hD.le
  have hU := MaxPrin.hasC21_rescale s hu
  have hV := MaxPrin.hasC21_rescale s hv
  set U : ℝ × ℝ → ℝ := fun p => u (p.1, s * p.2)
  set V : ℝ × ℝ → ℝ := fun p => v (p.1, s * p.2)
  have hO : IsOpen (Ioi t₁ ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hop : ∀ (w wt wy wyy : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      parabolicOp (fun _ => c / s) (logisticReaction ρ θ) (fun p => w (p.1, s * p.2))
        (fun p => wt (p.1, s * p.2)) (fun p => s * wy (p.1, s * p.2))
        (fun p => s * (s * wyy (p.1, s * p.2))) p =
        wt (p.1, s * p.2) - D * wyy (p.1, s * p.2) - c * wy (p.1, s * p.2) -
          ρ * w (p.1, s * p.2) * (θ - w (p.1, s * p.2)) := by
    intro w wt wy wyy p
    simp only [parabolicOp, logisticReaction]
    rw [← hss]
    field_simp
  have hsubG : IsGenSub (fun _ => c / s) (logisticReaction ρ θ) U (Ioi t₁ ×ˢ univ) :=
    isGenSub_of_isClassicalSub hO ⟨_, _, _, HasC21.mono hU (subset_univ _), fun p hp => by
      rw [hop]; linarith [hsub (p.1, s * p.2) hp.1]⟩
  have hsupG : IsGenSuper (fun _ => c / s) (logisticReaction ρ θ) V (Ioi t₁ ×ˢ univ) :=
    isGenSuper_of_isClassicalSuper hO ⟨_, _, _, HasC21.mono hV (subset_univ _), fun p hp => by
      rw [hop]; linarith [hsup (p.1, s * p.2) hp.1]⟩
  obtain ⟨M, hM⟩ := huB
  obtain ⟨m, hm⟩ := hvB
  intro t y ht
  have hcmp := comparison_wholeLine (t₀ := t₁) (T₁ := t) (logisticReaction_coeffHyp (c / s) ρ θ _)
    ((hU.continuousOn isOpen_univ).mono (subset_univ _))
    ((hV.continuousOn isOpen_univ).mono (subset_univ _))
    ⟨M, by rintro _ ⟨p, -, rfl⟩; exact hM _⟩ ⟨m, by rintro _ ⟨p, -, rfl⟩; exact hm _⟩
    hsubG hsupG (fun x => hinit _) t ⟨ht, le_rfl⟩ (y / s)
  simpa only [U, V, mul_div_cancel₀ y hs0.ne'] using hcmp

/-- `HasC21` of the spatially constant function `g(t)` with `g' = g'`. -/
private theorem hasC21_time {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') :
    HasC21 (fun p : ℝ × ℝ => g p.1) (fun p => g' p.1) (fun _ => 0) (fun _ => 0) univ :=
  ⟨fun p _ => hg p.1, fun p _ => hasDerivAt_const p.2 (g p.1),
    fun p _ => hasDerivAt_const p.2 (0 : ℝ),
    (hg'.comp continuous_fst).continuousOn, continuousOn_const, continuousOn_const⟩

private theorem hasDerivAt_expDecay (k t₁ t : ℝ) :
    HasDerivAt (fun s => exp (-(k * (s - t₁)))) (-k * exp (-(k * (t - t₁)))) t := by
  have h : HasDerivAt (fun s => -(k * (s - t₁))) (-(k * 1)) t :=
    (((hasDerivAt_id t).sub_const t₁).const_mul k).neg
  convert h.exp using 1
  ring

private theorem tendsto_expDecay {k : ℝ} (hk : 0 < k) (t : ℝ) :
    Tendsto (fun t₁ => exp (-(k * (t - t₁)))) atBot (𝓝 0) := by
  have h1 : Tendsto (fun t₁ : ℝ => t - t₁) atBot atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hk))

/-- Upper logistic bound, `θ > 0`. -/
private theorem le_of_logistic_sub_pos {D c ρ θ M : ℝ} {w wt wy wyy : ℝ × ℝ → ℝ} (hD : 0 < D)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hw : HasC21 w wt wy wyy univ) (hM : ∀ p, w p ≤ M)
    (hsub : ∀ p, wt p - D * wyy p - c * wy p ≤ ρ * w p * (θ - w p)) : ∀ p, w p ≤ θ := by
  rintro ⟨t, y⟩
  by_contra hlt
  push Not at hlt
  set K := max (M - θ) 0 + 1
  have hK : 0 < K := by positivity
  have hk : 0 < ρ * θ := mul_pos hρ hθ
  obtain ⟨t₁, ht₁, hsmall⟩ := ((eventually_le_atBot t).and
    (((tendsto_expDecay hk t).const_mul K).eventually
      (gt_mem_nhds (show K * 0 < w (t, y) - θ by rw [mul_zero]; linarith)))).exists
  set g : ℝ → ℝ := fun s => θ + K * exp (-(ρ * θ * (s - t₁)))
  have hg : ∀ s, HasDerivAt g (K * (-(ρ * θ) * exp (-(ρ * θ * (s - t₁))))) s :=
    fun s => ((hasDerivAt_expDecay (ρ * θ) t₁ s).const_mul K).const_add θ
  have hcmp := logistic_comparison (D := D) (c := c) (ρ := ρ) (θ := θ) (t₁ := t₁) hD hw
    (hasC21_time hg (by fun_prop)) ⟨M, hM⟩
    ⟨θ, fun p => by
      have := mul_pos hK (exp_pos (-(ρ * θ * (p.1 - t₁)))); simp only [g]; linarith⟩
    (fun p _ => hsub p) (fun p _ => by
      simp only [g]
      have hE := exp_pos (-(ρ * θ * (p.1 - t₁)))
      nlinarith [sq_nonneg (K * exp (-(ρ * θ * (p.1 - t₁))))])
    (fun x => by
      simp only [g, sub_self, mul_zero, neg_zero, exp_zero, mul_one]
      have := hM (t₁, x)
      have : M - θ ≤ max (M - θ) 0 := le_max_left _ _
      linarith) t y ht₁
  simp only [g] at hcmp
  linarith

/-- **Upper logistic bound**: a bounded nonnegative entire subsolution of
`w_t − D w_yy − c w_y = ρ w (θ − w)` satisfies `w ≤ max θ 0`. -/
theorem le_of_logistic_sub {D c ρ θ M : ℝ} {w wt wy wyy : ℝ × ℝ → ℝ} (hD : 0 < D)
    (hρ : 0 < ρ) (hw : HasC21 w wt wy wyy univ) (hM : ∀ p, w p ≤ M) (h0 : ∀ p, 0 ≤ w p)
    (hsub : ∀ p, wt p - D * wyy p - c * wy p ≤ ρ * w p * (θ - w p)) :
    ∀ p, w p ≤ max θ 0 := by
  intro p
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hθ' : 0 < max θ 0 + ε := by have := le_max_right θ 0; linarith
  refine le_of_logistic_sub_pos (c := c) hD hρ hθ' hw hM (fun q => ?_) p
  have h1 := hsub q
  have h2 : θ ≤ max θ 0 + ε := by have := le_max_left θ 0; linarith
  have h3 : 0 ≤ ρ * w q := mul_nonneg hρ.le (h0 q)
  nlinarith

/-- **Lower logistic bound**: an entire supersolution of `w_t − D w_yy − c w_y = ρ w (θ − w)`
with a positive lower bound satisfies `w ≥ θ`. -/
theorem ge_of_logistic_super {D c ρ θ m : ℝ} {w wt wy wyy : ℝ × ℝ → ℝ} (hD : 0 < D)
    (hρ : 0 < ρ) (hm : 0 < m) (hw : HasC21 w wt wy wyy univ) (hmw : ∀ p, m ≤ w p)
    (hsup : ∀ p, ρ * w p * (θ - w p) ≤ wt p - D * wyy p - c * wy p) : ∀ p, θ ≤ w p := by
  rintro ⟨t, y⟩
  rcases le_or_gt θ m with hθm | hθm
  · exact hθm.trans (hmw _)
  by_contra hlt
  push Not at hlt
  have hk : 0 < ρ * m := mul_pos hρ hm
  obtain ⟨t₁, ht₁, hsmall⟩ := ((eventually_le_atBot t).and
    (((tendsto_expDecay hk t).const_mul (θ - m)).eventually
      (gt_mem_nhds (show (θ - m) * 0 < θ - w (t, y) by rw [mul_zero]; linarith)))).exists
  set g : ℝ → ℝ := fun s => θ - (θ - m) * exp (-(ρ * m * (s - t₁)))
  have hg : ∀ s, HasDerivAt g (-((θ - m) * (-(ρ * m) * exp (-(ρ * m * (s - t₁)))))) s :=
    fun s => ((hasDerivAt_expDecay (ρ * m) t₁ s).const_mul (θ - m)).const_sub θ
  have hcmp := logistic_comparison (D := D) (c := c) (ρ := ρ) (θ := θ) (t₁ := t₁) hD
    (hasC21_time hg (by fun_prop)) hw
    ⟨θ, fun p => by
      have := exp_pos (-(ρ * m * (p.1 - t₁)))
      simp only [g]
      nlinarith⟩ ⟨m, hmw⟩
    (fun p hp => by
      simp only [g]
      set E := exp (-(ρ * m * (p.1 - t₁)))
      have hE : 0 < E := exp_pos _
      have hE1 : E ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ ρ * m * (p.1 - t₁) := mul_nonneg hk.le (by linarith)
        linarith
      have e : -((θ - m) * (-(ρ * m) * E)) - D * 0 - c * 0 -
          ρ * (θ - (θ - m) * E) * (θ - (θ - (θ - m) * E)) =
          ρ * (θ - m) ^ 2 * E * (E - 1) := by ring
      have : ρ * (θ - m) ^ 2 * E * (E - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith)
    (fun p _ => hsup p)
    (fun x => by
      simp only [g, sub_self, mul_zero, neg_zero, exp_zero, mul_one]
      linarith [hmw (t₁, x)]) t y ht₁
  simp only [g] at hcmp
  linarith

end ReactionDiffusionLib.Liouville
