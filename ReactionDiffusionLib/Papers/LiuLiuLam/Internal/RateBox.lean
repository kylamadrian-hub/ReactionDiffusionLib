/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBBox

/-!
# Logistic growth from a tiny lower bound on a box

Tool for the persistence lemma of the rate-function layer (Q. Liu, S. Liu, K.-Y. Lam I–III:
"rate zero implies persistence", III Lemma 3.1, II Lemma 3.1). `box_lower_profile`: for a
time profile `θ ≥ 0` with
`θ′ + Dβ²θ ≤ ρθ(k − θ)`, the function `θ(t) cos(β(x − x₀))` is a subsolution on the box of
half-width `π/(2β)`, so a supersolution `w ≥ θ(t₀)` of `w_t − D w_xx = ρ w (k − w)` satisfies
`w(t₀ + τ, x₀) ≥ θ(t₀ + τ)`. `box_lower_log`: with the logistic profile the box width does not
depend on the initial lower bound `m`, and the time needed to reach `k − ε` is
`log(2K²/(εm))/(ρK)`, `K = k − ε/2`.
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Comparison
  GirardinLam.Internal

/-- **Box subsolution from a time profile.** -/
theorem box_lower_profile {D ρ k β τ m B t₀ : ℝ} {θ θ' : ℝ → ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hθ : ∀ t, HasDerivAt θ (θ' t) t) (hθc : Continuous θ')
    (hθ0 : ∀ t, 0 ≤ θ t) (hθB : ∀ t, θ t ≤ B) (hθinit : θ t₀ ≤ m)
    (hode : ∀ t, t₀ < t → θ' t + D * β ^ 2 * θ t ≤ ρ * θ t * (k - θ t))
    {x₀ : ℝ} {w wt wx wxx : ℝ × ℝ → ℝ}
    (hw : HasC21 w wt wx wxx (boxO t₀ τ x₀ (π / (2 * β))))
    (hwc : ContinuousOn w (boxC t₀ τ x₀ (π / (2 * β))))
    (hw01 : ∀ p ∈ boxC t₀ τ x₀ (π / (2 * β)), m ≤ w p ∧ w p ≤ 1)
    (hsup : ∀ p ∈ boxO t₀ τ x₀ (π / (2 * β)), ρ * w p * (k - w p) ≤ wt p - D * wxx p) :
    θ (t₀ + τ) ≤ w (t₀ + τ, x₀) := by
  set L := π / (2 * β) with hL
  have hL0 : 0 < L := by positivity
  have hθcont : Continuous θ := continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt
  set W : ℝ × ℝ → ℝ := fun p => θ p.1 * cos (β * (p.2 - x₀)) with hW
  have hWC : HasC21 W (fun p => θ' p.1 * cos (β * (p.2 - x₀)))
      (fun p => θ p.1 * (-(sin (β * (p.2 - x₀))) * β))
      (fun p => θ p.1 * (-(cos (β * (p.2 - x₀)) * β) * β)) (boxO t₀ τ x₀ L) := by
    refine ⟨fun p _ => ?_, fun p _ => ?_, fun p _ => ?_, ?_, ?_, ?_⟩
    · exact (hθ p.1).mul_const (cos (β * (p.2 - x₀)))
    · have h1 : HasDerivAt (fun y => β * (y - x₀)) (β * 1) p.2 :=
        ((hasDerivAt_id p.2).sub_const x₀).const_mul β
      have := ((Real.hasDerivAt_cos _).comp p.2 h1).const_mul (θ p.1)
      exact this.congr_deriv (by ring)
    · have h1 : HasDerivAt (fun y => β * (y - x₀)) (β * 1) p.2 :=
        ((hasDerivAt_id p.2).sub_const x₀).const_mul β
      have := ((((Real.hasDerivAt_sin _).comp p.2 h1).neg).mul_const β).const_mul (θ p.1)
      exact this.congr_deriv (by ring)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by fun_prop)
  have hcos : ∀ y, |y - x₀| ≤ L → 0 ≤ cos (β * (y - x₀)) := by
    intro y hy
    apply cos_nonneg_of_mem_Icc
    have h1 : |β * (y - x₀)| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos hβ]
      calc β * |y - x₀| ≤ β * L := mul_le_mul_of_nonneg_left hy hβ.le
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
    have hθp := hθ0 p.1
    have hinner : θ' p.1 + D * β ^ 2 * θ p.1 - ρ * θ p.1 * (k - θ p.1 * φ) ≤ 0 := by
      have h2 : ρ * θ p.1 * (k - θ p.1) ≤ ρ * θ p.1 * (k - θ p.1 * φ) := by
        have h4 : θ p.1 * φ ≤ θ p.1 := mul_le_of_le_one_right hθp hφ1
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hρ.le hθp)
      have := hode p.1 hp.1.1
      linarith
    have e3 : θ' p.1 * φ - D * (θ p.1 * (-(φ * β) * β)) - 0 * (θ p.1 * (-(sin (β * (p.2 - x₀)))
        * β)) - ρ * (θ p.1 * φ) * (k - θ p.1 * φ) =
        φ * (θ' p.1 + D * β ^ 2 * θ p.1 - ρ * θ p.1 * (k - θ p.1 * φ)) := by ring
    rw [e3]
    exact mul_nonpos_of_nonneg_of_nonpos hφ0 hinner
  have hsupw : IsGenSuperD D (fun _ => 0) f w (boxO t₀ τ x₀ L) :=
    isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hw, fun p hp => by
      simp only [parabolicOpD, hf]; linarith [hsup p hp]⟩
  have hcmp := scalar_comparisonD_closed (t₀ := t₀) (T₁ := t₀ + τ) hD.le hO (boxO_time _ _ _ _)
    (boxO_subset _ _ _ _) (isClosed_boxC _ _ _ _) (lip_logistic_const ρ k _)
    (Continuous.continuousOn (by simp only [hW]; fun_prop)) (hwc.mono inter_subset_left)
    ⟨max |B| 1, fun p hp => by
      have h01 := hw01 p hp.1
      refine ⟨?_, ?_⟩
      · simp only [hW]
        rw [abs_mul]
        have h1 := abs_cos_le_one (β * (p.2 - x₀))
        have h2 : |θ p.1| ≤ |B| := by
          rw [abs_of_nonneg (hθ0 _)]; exact (hθB _).trans (le_abs_self _)
        calc |θ p.1| * |cos (β * (p.2 - x₀))| ≤ |B| * 1 :=
              mul_le_mul h2 h1 (abs_nonneg _) (abs_nonneg _)
          _ ≤ max |B| 1 := by rw [mul_one]; exact le_max_left _ _
      · have : 0 ≤ w p := (le_trans (by
          have := hθ0 t₀; linarith) h01.1)
        rw [abs_of_nonneg this]; exact h01.2.trans (le_max_right _ _)⟩
    hsubW hsupw (fun p hp hpO hpT => by
      have h01 := hw01 p hp
      simp only [hW]
      rcases boxC_boundary hp hpO hpT with h | h
      · rw [h]
        have h1 := cos_le_one (β * (p.2 - x₀))
        have h2 := hθ0 t₀
        calc θ t₀ * cos (β * (p.2 - x₀)) ≤ θ t₀ * 1 := mul_le_mul_of_nonneg_left h1 h2
          _ ≤ w p := by rw [mul_one]; linarith [h01.1]
      · have hc0 : cos (β * (p.2 - x₀)) = 0 := by
          rcases abs_eq hL0.le |>.1 h with h' | h'
          · rw [h', hL]; field_simp; exact cos_pi_div_two
          · rw [h', hL, mul_neg]; field_simp; rw [cos_neg]; exact cos_pi_div_two
        rw [hc0, mul_zero]
        exact le_trans (hθ0 t₀) (hθinit.trans h01.1))
  have hp : (t₀ + τ, x₀) ∈ boxC t₀ τ x₀ L := by
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have key := hcmp _ hp le_rfl
  simpa [hW] using key

/-- The time for logistic growth from `m` to `k − ε`. -/
@[expose] noncomputable def logTime (ρ k ε m : ℝ) : ℝ :=
  Real.log (2 * (k - ε / 2) ^ 2 / (ε * m)) / (ρ * (k - ε / 2))

/-- **Logistic growth on a box from a tiny lower bound.** The half-width `π/(2β)` does not
depend on `m`. -/
theorem box_lower_log {D ρ k ε : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hε : 0 < ε) (hεk : ε < k) :
    ∃ β > (0 : ℝ), ∀ m, 0 < m → m ≤ k - ε / 2 → ∀ (t₀ x₀ : ℝ) (w wt wx wxx : ℝ × ℝ → ℝ),
      HasC21 w wt wx wxx (boxO t₀ (logTime ρ k ε m) x₀ (π / (2 * β))) →
      ContinuousOn w (boxC t₀ (logTime ρ k ε m) x₀ (π / (2 * β))) →
      (∀ p ∈ boxC t₀ (logTime ρ k ε m) x₀ (π / (2 * β)), m ≤ w p ∧ w p ≤ 1) →
      (∀ p ∈ boxO t₀ (logTime ρ k ε m) x₀ (π / (2 * β)),
        ρ * w p * (k - w p) ≤ wt p - D * wxx p) →
      k - ε ≤ w (t₀ + logTime ρ k ε m, x₀) := by
  set K := k - ε / 2 with hK
  have hK0 : 0 < K := by rw [hK]; linarith
  set β := Real.sqrt (ρ * ε / (2 * D)) with hβ
  have hβ0 : 0 < β := Real.sqrt_pos.2 (by positivity)
  have hβ2 : D * β ^ 2 = ρ * (ε / 2) := by
    rw [hβ, Real.sq_sqrt (by positivity)]; field_simp
  refine ⟨β, hβ0, fun m hm hmK t₀ x₀ w wt wx wxx hw hwc hw01 hsup => ?_⟩
  set C := K / m - 1 with hC
  have hC0 : 0 ≤ C := by
    rw [hC, sub_nonneg, le_div_iff₀ hm]; linarith
  set e : ℝ → ℝ := fun t => exp (-(ρ * K * (t - t₀))) with he
  set θ : ℝ → ℝ := fun t => K * (1 + C * e t)⁻¹ with hθ
  set θ' : ℝ → ℝ := fun t => ρ * K ^ 2 * C * e t / (1 + C * e t) ^ 2 with hθ'
  have hden : ∀ t, 1 ≤ 1 + C * e t := fun t => by
    have : 0 ≤ C * e t := mul_nonneg hC0 (exp_pos _).le
    linarith
  have hderiv : ∀ t, HasDerivAt θ (θ' t) t := by
    intro t
    have h1 : HasDerivAt e (e t * (-(ρ * K * 1))) t :=
      ((((hasDerivAt_id t).sub_const t₀).const_mul (ρ * K)).neg).exp
    have h2 := ((h1.const_mul C).const_add 1).inv (by linarith [hden t])
    have h3 := h2.const_mul K
    refine h3.congr_deriv ?_
    simp only [hθ']
    field_simp
  have hθ'c : Continuous θ' := by
    simp only [hθ', he]
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
    have := hden t
    positivity
  have hθ0 : ∀ t, 0 ≤ θ t := fun t => by
    simp only [hθ]; have := hden t; positivity
  have hθK : ∀ t, θ t ≤ K := fun t => by
    simp only [hθ]
    have h1 := hden t
    have h2 : (1 + C * e t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    nlinarith
  have hθinit : θ t₀ ≤ m := by
    simp only [hθ, he, sub_self, mul_zero, neg_zero, exp_zero, mul_one, hC]
    rw [show 1 + (K / m - 1) = K / m by ring, inv_div]
    field_simp
    exact le_rfl
  have hode : ∀ t, t₀ < t → θ' t + D * β ^ 2 * θ t ≤ ρ * θ t * (k - θ t) := by
    intro t _
    have h1 := hden t
    have e1 : θ' t = ρ * θ t * (K - θ t) := by
      simp only [hθ', hθ]
      field_simp
      ring
    rw [e1, hβ2]
    have : k - θ t = ε / 2 + (K - θ t) := by rw [hK]; ring
    rw [this]
    ring_nf
    rfl
  have hτ : 0 ≤ logTime ρ k ε m := by
    unfold logTime
    refine div_nonneg (Real.log_nonneg ?_) (by positivity)
    rw [le_div_iff₀ (by positivity), one_mul]
    have h1 : ε * m ≤ ε * K := mul_le_mul_of_nonneg_left hmK hε.le
    nlinarith
  have key := box_lower_profile (θ := θ) (θ' := θ') (B := K) (m := m) hD hρ hβ0 hτ hderiv
    hθ'c hθ0 hθK hθinit hode hw hwc hw01 hsup
  refine le_trans ?_ key
  -- the value of the profile at the final time
  have hE : e (t₀ + logTime ρ k ε m) = ε * m / (2 * K ^ 2) := by
    simp only [he]
    unfold logTime
    rw [← hK, show t₀ + Real.log (2 * K ^ 2 / (ε * m)) / (ρ * K) - t₀ =
      Real.log (2 * K ^ 2 / (ε * m)) / (ρ * K) by ring]
    rw [show ρ * K * (Real.log (2 * K ^ 2 / (ε * m)) / (ρ * K)) =
      Real.log (2 * K ^ 2 / (ε * m)) by field_simp]
    rw [exp_neg, exp_log (by positivity), inv_div]
  set y := C * e (t₀ + logTime ρ k ε m) with hy
  have hy0 : 0 ≤ y := mul_nonneg hC0 (exp_pos _).le
  have hyK : K * y ≤ ε / 2 := by
    rw [hy, hE]
    have h1 : C ≤ K / m := by rw [hC]; linarith
    have h2 : 0 ≤ ε * m / (2 * K ^ 2) := by positivity
    calc K * (C * (ε * m / (2 * K ^ 2))) ≤ K * (K / m * (ε * m / (2 * K ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h2) hK0.le
      _ = ε / 2 := by field_simp
  have hθv : θ (t₀ + logTime ρ k ε m) = K * (1 + y)⁻¹ := rfl
  rw [hθv]
  have hpos : 0 < 1 + y := by linarith
  have h1 : 1 - y ≤ (1 + y)⁻¹ := by
    calc 1 - y = ((1 - y) * (1 + y)) / (1 + y) := by field_simp
      _ ≤ 1 / (1 + y) := div_le_div_of_nonneg_right (by nlinarith) hpos.le
      _ = (1 + y)⁻¹ := one_div _
  have h2 := mul_le_mul_of_nonneg_left h1 hK0.le
  rw [hK] at h2 hyK ⊢
  linarith

end LiuLiuLam.Internal.ThmB

end
