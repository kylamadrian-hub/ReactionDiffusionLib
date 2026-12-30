/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBBasic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Theorem B: logistic bounds on parabolic boxes

Tools for the Liouville-type iteration in the proof of Q. Liu, S. Liu, K.-Y. Lam, *Stacked
invasion waves in a competition–diffusion model with three species* (arXiv:1910.04217v2),
Theorem B, p. 6. On the box `[t₀, t₀ + τ + 1] × [x₀ − L, x₀ + L]`, for a function `0 ≤ w ≤ 1`:

* `box_upper`: if `w_t − D w_xx ≤ ρ w (k − w)`, then `w(t₀ + τ, x₀) ≤ max k 0 + ε` (supersolution
  `K + e^{−γ(t − t₀)} + (e^{(x−x₀)/ℓ} + e^{−(x−x₀)/ℓ}) e^{−L/ℓ}`); `τ`, `L` depend only on
  `D, ρ, ε`;
* `box_lower`: if `w ≥ m > 0` and `w_t − D w_xx ≥ ρ w (k − w)`, then `w(t₀ + τ, x₀) ≥ k − ε`
  (subsolution `(K − (K − m′) e^{−ρm′(t − t₀)}) cos(β(x − x₀))`).

These replace the limits of translates and the Liouville theorem for entire solutions (route
deviation from the paper): only comparisons on bounded boxes are used.
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Comparison
  GirardinLam.Internal

/-- The open box. -/
@[expose] def boxO (t₀ τ x₀ L : ℝ) : Set (ℝ × ℝ) :=
  Ioo t₀ (t₀ + τ + 1) ×ˢ Ioo (x₀ - L) (x₀ + L)

/-- The closed box. -/
@[expose] def boxC (t₀ τ x₀ L : ℝ) : Set (ℝ × ℝ) :=
  Icc t₀ (t₀ + τ + 1) ×ˢ Icc (x₀ - L) (x₀ + L)

theorem isOpen_boxO (t₀ τ x₀ L : ℝ) : IsOpen (boxO t₀ τ x₀ L) :=
  isOpen_Ioo.prod isOpen_Ioo

theorem isClosed_boxC (t₀ τ x₀ L : ℝ) : IsClosed (boxC t₀ τ x₀ L) :=
  isClosed_Icc.prod isClosed_Icc

theorem boxO_subset (t₀ τ x₀ L : ℝ) : boxO t₀ τ x₀ L ⊆ boxC t₀ τ x₀ L :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem boxO_time (t₀ τ x₀ L : ℝ) : boxO t₀ τ x₀ L ⊆ {p | t₀ < p.1} := fun _ hp => hp.1.1

/-- Parabolic boundary of the box, up to time `t₀ + τ`. -/
theorem boxC_boundary {t₀ τ x₀ L : ℝ} {p : ℝ × ℝ} (hp : p ∈ boxC t₀ τ x₀ L)
    (hpO : p ∉ boxO t₀ τ x₀ L) (hpT : p.1 ≤ t₀ + τ) : p.1 = t₀ ∨ |p.2 - x₀| = L := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  by_contra hcon
  push Not at hcon
  apply hpO
  refine ⟨⟨lt_of_le_of_ne h1 (Ne.symm hcon.1), by linarith⟩, ?_, ?_⟩
  · rcases lt_or_eq_of_le h3 with h | h
    · exact h
    · exfalso; apply hcon.2; rw [← h]; simp [abs_neg]; linarith
  · rcases lt_or_eq_of_le h4 with h | h
    · exact h
    · exfalso; apply hcon.2; rw [h]; simp; linarith

/-- Lipschitz bound of `ρ z (k − z)`. -/
theorem lip_logistic_const (ρ k : ℝ) (Dm : Set (ℝ × ℝ)) :
    ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ Dm, ∀ z z' : ℝ, |z| ≤ M → |z'| ≤ M →
      |(fun (_ : ℝ × ℝ) z => ρ * z * (k - z)) p z - (fun (_ : ℝ × ℝ) z => ρ * z * (k - z)) p z'|
        ≤ L * |z - z'| :=
  fun M _ => ⟨|ρ| * (|k| + 2 * M), fun _ _ _ _ hz hz' => lip_logisticG le_rfl hz hz'⟩

/-! ### The upper barrier -/

/-- `cosh`-type profile `(e^{y/ℓ} + e^{−y/ℓ}) e^{−L/ℓ}`. -/
noncomputable def chProf (ℓ L y : ℝ) : ℝ := (exp (y / ℓ) + exp (-(y / ℓ))) * exp (-(L / ℓ))

theorem hasDerivAt_chProf (ℓ L y : ℝ) :
    HasDerivAt (chProf ℓ L) ((exp (y / ℓ) / ℓ - exp (-(y / ℓ)) / ℓ) * exp (-(L / ℓ))) y := by
  have h1 : HasDerivAt (fun y => y / ℓ) (1 / ℓ) y := (hasDerivAt_id y).div_const ℓ
  have h2 := h1.exp
  have h3 := h1.neg.exp
  have := (h2.add h3).mul_const (exp (-(L / ℓ)))
  refine this.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

theorem hasDerivAt_chProf' (ℓ L y : ℝ) :
    HasDerivAt (fun y => (exp (y / ℓ) / ℓ - exp (-(y / ℓ)) / ℓ) * exp (-(L / ℓ)))
      (chProf ℓ L y / ℓ ^ 2) y := by
  have h1 : HasDerivAt (fun y => y / ℓ) (1 / ℓ) y := (hasDerivAt_id y).div_const ℓ
  have h2 := h1.exp.div_const ℓ
  have h3 := h1.neg.exp.div_const ℓ
  have := (h2.sub h3).mul_const (exp (-(L / ℓ)))
  refine this.congr_deriv ?_
  simp only [chProf, Pi.neg_apply]
  field_simp
  ring

theorem chProf_nonneg (ℓ L y : ℝ) : 0 ≤ chProf ℓ L y := by
  unfold chProf; positivity

theorem chProf_ge_one {ℓ L y : ℝ} (hy : |y| = L) : 1 ≤ chProf ℓ L y := by
  unfold chProf
  have h : exp (L / ℓ) ≤ exp (y / ℓ) + exp (-(y / ℓ)) := by
    rcases abs_eq (by rw [← hy]; exact abs_nonneg y) |>.1 hy with h | h
    · rw [h]; linarith [exp_pos (-(L / ℓ))]
    · rw [h, neg_div, neg_neg]; linarith [exp_pos (-(L / ℓ))]
  calc (1 : ℝ) = exp (L / ℓ) * exp (-(L / ℓ)) := by rw [← exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h (exp_pos _).le

theorem chProf_le_two {ℓ L y : ℝ} (hℓ : 0 < ℓ) (hy : |y| ≤ L) : chProf ℓ L y ≤ 2 := by
  unfold chProf
  have h1 : exp (y / ℓ) ≤ exp (L / ℓ) :=
    exp_le_exp.2 (div_le_div_of_nonneg_right (le_of_abs_le hy) hℓ.le)
  have h2 : exp (-(y / ℓ)) ≤ exp (L / ℓ) :=
    exp_le_exp.2 (by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [neg_abs_le y]) hℓ.le)
  have h3 : exp (L / ℓ) * exp (-(L / ℓ)) = 1 := by rw [← exp_add]; simp
  have h4 := exp_pos (-(L / ℓ))
  nlinarith

theorem chProf_zero (ℓ L : ℝ) : chProf ℓ L 0 = 2 * exp (-(L / ℓ)) := by
  simp [chProf]; ring

/-- **Upper bound on a box.** -/
theorem box_upper {D ρ ε : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ τ > (0 : ℝ), ∃ L > (0 : ℝ), ∀ (k t₀ x₀ : ℝ) (w wt wx wxx : ℝ × ℝ → ℝ),
      HasC21 w wt wx wxx (boxO t₀ τ x₀ L) → ContinuousOn w (boxC t₀ τ x₀ L) →
      (∀ p ∈ boxC t₀ τ x₀ L, 0 ≤ w p ∧ w p ≤ 1) →
      (∀ p ∈ boxO t₀ τ x₀ L, wt p - D * wxx p ≤ ρ * w p * (k - w p)) →
      w (t₀ + τ, x₀) ≤ max k 0 + ε := by
  set γ := ρ * (ε / 3) with hγ
  have hγ0 : 0 < γ := by positivity
  set ℓ := Real.sqrt (D / γ) with hℓ
  have hℓ0 : 0 < ℓ := Real.sqrt_pos.2 (by positivity)
  have hℓ2 : ℓ ^ 2 = D / γ := Real.sq_sqrt (by positivity)
  set τ := Real.log (3 / ε + 1) / γ with hτ
  have h3ε : 0 < 3 / ε := by positivity
  have hlog0 : 0 < Real.log (3 / ε + 1) := Real.log_pos (by linarith)
  have hτ0 : 0 < τ := by positivity
  set L := ℓ * Real.log (6 / ε + 1) with hL
  have h6ε : 0 < 6 / ε := by positivity
  have hlog1 : 0 < Real.log (6 / ε + 1) := Real.log_pos (by linarith)
  have hL0 : 0 < L := by positivity
  refine ⟨τ, hτ0, L, hL0, fun k t₀ x₀ w wt wx wxx hw hwc hw01 hsub => ?_⟩
  set K := max k 0 + ε / 3 with hK
  have hK0 : ε / 3 ≤ K := by have := le_max_right k 0; linarith
  have hkK : k + ε / 3 ≤ K := by have := le_max_left k 0; linarith
  set W : ℝ × ℝ → ℝ := fun p => K + exp (-(γ * (p.1 - t₀))) + chProf ℓ L (p.2 - x₀) with hW
  have hWC : HasC21 W (fun p => -(γ * exp (-(γ * (p.1 - t₀)))))
      (fun p => (exp ((p.2 - x₀) / ℓ) / ℓ - exp (-((p.2 - x₀) / ℓ)) / ℓ) * exp (-(L / ℓ)))
      (fun p => chProf ℓ L (p.2 - x₀) / ℓ ^ 2) (boxO t₀ τ x₀ L) := by
    refine ⟨fun p _ => ?_, fun p _ => ?_, fun p _ => ?_, ?_, ?_, ?_⟩
    · have h1 : HasDerivAt (fun s => -(γ * (s - t₀))) (-(γ * 1)) p.1 :=
        (((hasDerivAt_id p.1).sub_const t₀).const_mul γ).neg
      have := (h1.exp.const_add K).add_const (chProf ℓ L (p.2 - x₀))
      exact this.congr_deriv (by ring)
    · have := ((hasDerivAt_chProf ℓ L (p.2 - x₀)).comp p.2
        ((hasDerivAt_id p.2).sub_const x₀)).const_add (K + exp (-(γ * (p.1 - t₀))))
      exact this.congr_deriv (by simp)
    · have := (hasDerivAt_chProf' ℓ L (p.2 - x₀)).comp p.2 ((hasDerivAt_id p.2).sub_const x₀)
      exact this.congr_deriv (by simp)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by unfold chProf; fun_prop)
  have hO := isOpen_boxO t₀ τ x₀ L
  set f : ℝ × ℝ → ℝ → ℝ := fun _ z => ρ * z * (k - z) with hf
  have hsupW : IsGenSuperD D (fun _ => 0) f W (boxO t₀ τ x₀ L) := by
    refine isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hWC, fun p hp => ?_⟩
    simp only [parabolicOpD, hf, hW]
    set E := exp (-(γ * (p.1 - t₀)))
    set Ch := chProf ℓ L (p.2 - x₀)
    have hE : 0 ≤ E := (exp_pos _).le
    have hCh : 0 ≤ Ch := chProf_nonneg _ _ _
    have hDl : D / ℓ ^ 2 = γ := by rw [hℓ2]; field_simp
    have e1 : D * (Ch / ℓ ^ 2) = γ * Ch := by rw [← hDl]; ring
    rw [e1]
    have h1 : 0 ≤ ρ * (K + E + Ch) * (K + E + Ch - k) - γ * E - γ * Ch := by
      have h2 : ε / 3 ≤ K + E + Ch := by linarith
      have h3 : E + Ch ≤ K + E + Ch - k := by linarith
      have h4 : 0 ≤ E + Ch := by linarith
      have h5 : ρ * (ε / 3) * (E + Ch) ≤ ρ * (K + E + Ch) * (K + E + Ch - k) := by
        have := mul_le_mul h2 h3 h4 (by linarith)
        have := mul_le_mul_of_nonneg_left this hρ.le
        linarith [mul_assoc ρ (ε / 3) (E + Ch), mul_assoc ρ (K + E + Ch) (K + E + Ch - k)]
      rw [hγ]; nlinarith
    nlinarith
  have hsubw : IsGenSubD D (fun _ => 0) f w (boxO t₀ τ x₀ L) :=
    isGenSubD_of_isClassicalSubD hO ⟨_, _, _, hw, fun p hp => by
      simp only [parabolicOpD, hf]; linarith [hsub p hp]⟩
  have hcmp := scalar_comparisonD_closed (t₀ := t₀) (T₁ := t₀ + τ) hD.le hO (boxO_time _ _ _ _)
    (boxO_subset _ _ _ _) (isClosed_boxC _ _ _ _) (lip_logistic_const ρ k _)
    (hwc.mono inter_subset_left) (Continuous.continuousOn (by simp only [hW, chProf]; fun_prop))
    ⟨K + 3, fun p hp => by
      have h01 := hw01 p hp.1
      have hE : exp (-(γ * (p.1 - t₀))) ≤ 1 := exp_le_one_iff.2 (by
        have := hp.1.1.1; nlinarith)
      have hCh := chProf_le_two hℓ0 (abs_le.2 ⟨by linarith [hp.1.2.1], by linarith [hp.1.2.2]⟩ :
        |p.2 - x₀| ≤ L)
      have hCh0 := chProf_nonneg ℓ L (p.2 - x₀)
      refine ⟨by rw [abs_of_nonneg h01.1]; linarith, ?_⟩
      rw [abs_of_nonneg (by simp only [hW]; positivity)]
      simp only [hW]; linarith⟩
    hsubw hsupW (fun p hp hpO hpT => by
      have h01 := hw01 p hp
      simp only [hW]
      have hE := exp_pos (-(γ * (p.1 - t₀)))
      have hCh0 := chProf_nonneg ℓ L (p.2 - x₀)
      rcases boxC_boundary hp hpO hpT with h | h
      · rw [h, sub_self, mul_zero, neg_zero, exp_zero]; linarith
      · have := chProf_ge_one (ℓ := ℓ) h; linarith)
  have hp : (t₀ + τ, x₀) ∈ boxC t₀ τ x₀ L :=
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have key := hcmp _ hp le_rfl
  simp only [hW, sub_self, chProf_zero] at key
  have he1 : exp (-(γ * (t₀ + τ - t₀))) ≤ ε / 3 := by
    have : -(γ * (t₀ + τ - t₀)) = -Real.log (3 / ε + 1) := by
      rw [hτ]; field_simp; ring
    rw [this, exp_neg, exp_log (by positivity)]
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
    linarith
  have he2 : 2 * exp (-(L / ℓ)) ≤ ε / 3 := by
    have : L / ℓ = Real.log (6 / ε + 1) := by rw [hL]; field_simp
    rw [this, exp_neg, exp_log (by positivity)]
    have h6 : 0 < 6 / ε + 1 := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ h6]
    have : ε / 3 * (6 / ε) = 2 := by field_simp; norm_num
    nlinarith
  linarith

/-! ### The lower barrier -/

/-- **Lower bound on a box.** -/
theorem box_lower {D ρ k m ε : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hm : 0 < m)
    (hε : 0 < ε) :
    ∃ τ > (0 : ℝ), ∃ L > (0 : ℝ), ∀ (t₀ x₀ : ℝ) (w wt wx wxx : ℝ × ℝ → ℝ),
      HasC21 w wt wx wxx (boxO t₀ τ x₀ L) → ContinuousOn w (boxC t₀ τ x₀ L) →
      (∀ p ∈ boxC t₀ τ x₀ L, m ≤ w p ∧ w p ≤ 1) →
      (∀ p ∈ boxO t₀ τ x₀ L, ρ * w p * (k - w p) ≤ wt p - D * wxx p) →
      k - ε ≤ w (t₀ + τ, x₀) := by
  rcases le_or_gt k ε with hkε | hkε
  · refine ⟨1, one_pos, 1, one_pos, fun t₀ x₀ w _ _ _ _ _ hw _ => ?_⟩
    have := (hw (t₀ + 1, x₀) ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩).1
    linarith
  set K := k - ε / 2 with hK
  have hK0 : 0 < K := by rw [hK]; linarith
  set m' := min m K with hm'
  have hm'0 : 0 < m' := lt_min hm hK0
  have hm'K : m' ≤ K := min_le_right _ _
  set lam := ρ * m' with hlam
  have hlam0 : 0 < lam := by positivity
  set β := Real.sqrt (ρ * m' * ε / (2 * D * K)) with hβ
  have hβ0 : 0 < β := Real.sqrt_pos.2 (by positivity)
  have hβ2 : D * β ^ 2 * K = ρ * m' * ε / 2 := by
    rw [hβ, Real.sq_sqrt (by positivity)]; field_simp
  set L := π / (2 * β) with hL
  have hL0 : 0 < L := by positivity
  have h2K : 0 < 2 * K / ε := by positivity
  set τ := Real.log (2 * K / ε + 1) / lam with hτ
  have hlog0 : 0 < Real.log (2 * K / ε + 1) := Real.log_pos (by linarith)
  have hτ0 : 0 < τ := by positivity
  refine ⟨τ, hτ0, L, hL0, fun t₀ x₀ w wt wx wxx hw hwc hw01 hsup => ?_⟩
  set θ : ℝ → ℝ := fun t => K - (K - m') * exp (-(lam * (t - t₀))) with hθ
  set W : ℝ × ℝ → ℝ := fun p => θ p.1 * cos (β * (p.2 - x₀)) with hW
  have hWC : HasC21 W
      (fun p => (K - m') * (lam * exp (-(lam * (p.1 - t₀)))) * cos (β * (p.2 - x₀)))
      (fun p => θ p.1 * (-(sin (β * (p.2 - x₀))) * β))
      (fun p => θ p.1 * (-(cos (β * (p.2 - x₀)) * β) * β)) (boxO t₀ τ x₀ L) := by
    refine ⟨fun p _ => ?_, fun p _ => ?_, fun p _ => ?_, ?_, ?_, ?_⟩
    · have h1 : HasDerivAt (fun s => -(lam * (s - t₀))) (-(lam * 1)) p.1 :=
        (((hasDerivAt_id p.1).sub_const t₀).const_mul lam).neg
      have := ((h1.exp.const_mul (K - m')).const_sub K).mul_const (cos (β * (p.2 - x₀)))
      exact this.congr_deriv (by ring)
    · have h1 : HasDerivAt (fun y => β * (y - x₀)) (β * 1) p.2 :=
        ((hasDerivAt_id p.2).sub_const x₀).const_mul β
      have := ((Real.hasDerivAt_cos _).comp p.2 h1).const_mul (θ p.1)
      exact this.congr_deriv (by ring)
    · have h1 : HasDerivAt (fun y => β * (y - x₀)) (β * 1) p.2 :=
        ((hasDerivAt_id p.2).sub_const x₀).const_mul β
      have := ((((Real.hasDerivAt_sin _).comp p.2 h1).neg).mul_const β).const_mul (θ p.1)
      exact this.congr_deriv (by ring)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by simp only [hθ]; fun_prop)
    · exact Continuous.continuousOn (by simp only [hθ]; fun_prop)
  -- facts on the box
  have hθ_mem : ∀ t, t₀ ≤ t → m' ≤ θ t ∧ θ t ≤ K := by
    intro t ht
    have hE : exp (-(lam * (t - t₀))) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    have hE0 := exp_pos (-(lam * (t - t₀)))
    simp only [hθ]
    constructor <;> nlinarith
  have hcos : ∀ y, |y - x₀| ≤ L → 0 ≤ cos (β * (y - x₀)) := by
    intro y hy
    apply cos_nonneg_of_mem_Icc
    have h1 : |β * (y - x₀)| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos hβ0]
      calc β * |y - x₀| ≤ β * L := mul_le_mul_of_nonneg_left hy hβ0.le
        _ = π / 2 := by rw [hL]; field_simp
    exact abs_le.1 h1
  have hO := isOpen_boxO t₀ τ x₀ L
  set f : ℝ × ℝ → ℝ → ℝ := fun _ z => ρ * z * (k - z) with hf
  have hsubW : IsGenSubD D (fun _ => 0) f W (boxO t₀ τ x₀ L) := by
    refine isGenSubD_of_isClassicalSubD hO ⟨_, _, _, hWC, fun p hp => ?_⟩
    simp only [parabolicOpD, hf, hW]
    have hx : |p.2 - x₀| ≤ L := abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    set φ := cos (β * (p.2 - x₀))
    have hφ0 : 0 ≤ φ := hcos p.2 hx
    have hφ1 : φ ≤ 1 := cos_le_one _
    obtain ⟨hθ1, hθ2⟩ := hθ_mem p.1 hp.1.1.le
    set E := exp (-(lam * (p.1 - t₀)))
    have hθE : θ p.1 = K - (K - m') * E := rfl
    have e1 : (K - m') * (lam * E) = lam * (K - θ p.1) := by rw [hθE]; ring
    have hinner : lam * (K - θ p.1) + D * β ^ 2 * θ p.1 -
        ρ * θ p.1 * (k - θ p.1 * φ) ≤ 0 := by
      have h1 : D * β ^ 2 * θ p.1 ≤ D * β ^ 2 * K :=
        mul_le_mul_of_nonneg_left hθ2 (by positivity)
      have h2 : ρ * θ p.1 * (k - θ p.1) ≤ ρ * θ p.1 * (k - θ p.1 * φ) := by
        have h4 : θ p.1 * φ ≤ θ p.1 := mul_le_of_le_one_right (by linarith) hφ1
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hρ.le (by linarith))
      have h3 : ρ * m' * (ε / 2) + ρ * m' * (K - θ p.1) ≤ ρ * θ p.1 * (k - θ p.1) := by
        have e : k - θ p.1 = ε / 2 + (K - θ p.1) := by rw [hK]; ring
        rw [e]
        have h5 : ρ * m' ≤ ρ * θ p.1 := mul_le_mul_of_nonneg_left hθ1 hρ.le
        have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ ε / 2 + (K - θ p.1) by linarith)
        linarith [mul_add (ρ * m') (ε / 2) (K - θ p.1)]
      rw [hlam]
      linarith
    have e2 : (K - m') * (lam * E) * φ - D * (θ p.1 * (-(φ * β) * β)) - 0 * 0 -
        ρ * (θ p.1 * φ) * (k - θ p.1 * φ) =
        φ * (lam * (K - θ p.1) + D * β ^ 2 * θ p.1 - ρ * θ p.1 * (k - θ p.1 * φ)) := by
      rw [e1]; ring
    simp only [zero_mul, sub_zero] at e2 ⊢
    have e3 : (K - m') * (lam * E) * φ - D * (θ p.1 * (-(φ * β) * β)) -
        ρ * (θ p.1 * φ) * (k - θ p.1 * φ) =
        φ * (lam * (K - θ p.1) + D * β ^ 2 * θ p.1 - ρ * θ p.1 * (k - θ p.1 * φ)) := by
      linarith [e2]
    rw [e3]
    exact mul_nonpos_of_nonneg_of_nonpos hφ0 hinner
  have hsupw : IsGenSuperD D (fun _ => 0) f w (boxO t₀ τ x₀ L) :=
    isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hw, fun p hp => by
      simp only [parabolicOpD, hf]; linarith [hsup p hp]⟩
  have hcmp := scalar_comparisonD_closed (t₀ := t₀) (T₁ := t₀ + τ) hD.le hO (boxO_time _ _ _ _)
    (boxO_subset _ _ _ _) (isClosed_boxC _ _ _ _) (lip_logistic_const ρ k _)
    (Continuous.continuousOn (by simp only [hW, hθ]; fun_prop)) (hwc.mono inter_subset_left)
    ⟨K + 1, fun p hp => by
      have h01 := hw01 p hp.1
      obtain ⟨hθ1, hθ2⟩ := hθ_mem p.1 hp.1.1.1
      refine ⟨?_, by rw [abs_of_nonneg (by linarith)]; linarith⟩
      simp only [hW]
      rw [abs_mul, abs_of_pos (by linarith : 0 < θ p.1)]
      have := abs_cos_le_one (β * (p.2 - x₀))
      nlinarith⟩
    hsubW hsupw (fun p hp hpO hpT => by
      have h01 := hw01 p hp
      simp only [hW]
      rcases boxC_boundary hp hpO hpT with h | h
      · have hθt : θ p.1 = m' := by simp only [hθ, h, sub_self, mul_zero, neg_zero, exp_zero]; ring
        rw [hθt]
        have := cos_le_one (β * (p.2 - x₀))
        have := min_le_left m K
        nlinarith
      · have hc0 : cos (β * (p.2 - x₀)) = 0 := by
          rcases abs_eq hL0.le |>.1 h with h' | h'
          · rw [h', hL]; field_simp; exact cos_pi_div_two
          · rw [h', hL, mul_neg]; field_simp; rw [cos_neg]; exact cos_pi_div_two
        rw [hc0, mul_zero]; exact (hm.trans_le h01.1).le)
  have hp : (t₀ + τ, x₀) ∈ boxC t₀ τ x₀ L :=
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have key := hcmp _ hp le_rfl
  simp only [hW, hθ, sub_self, mul_zero, cos_zero, mul_one] at key
  have he1 : K * exp (-(lam * (t₀ + τ - t₀))) ≤ ε / 2 := by
    have : -(lam * (t₀ + τ - t₀)) = -Real.log (2 * K / ε + 1) := by
      rw [hτ]; field_simp; ring
    rw [this, exp_neg, exp_log (by positivity), ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    have : ε / 2 * (2 * K / ε) = K := by field_simp
    nlinarith
  have hE0 := exp_pos (-(lam * (t₀ + τ - t₀)))
  have : (K - m') * exp (-(lam * (t₀ + τ - t₀))) ≤ K * exp (-(lam * (t₀ + τ - t₀))) := by
    nlinarith
  linarith

end LiuLiuLam.Internal.ThmB

end
