/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm626.Pieces

/-!
# The weighted estimate on `B_R(x₀)⁺` by covering

Let `B₁ = B_R(x₀) ∩ {xₙ > 0}` and `B₂ = B_{2R}(x₀) ∩ {xₙ > 0}`, and let `T` be the flat part
`{x' : (x', 0) ∈ B_{2R}(x₀)}`. Under the hypotheses of Gilbarg–Trudinger, Theorem 6.26, with
`|b| = 1`, `bₙ ≥ κ > 0`, `a ≤ 0`, and the weighted bounds
`|u| ≤ M₀`, `|φ|, R ‖Dφ‖, R^{1+α} [Dφ]_α ≤ M_φ`, `|f|, R^α [f]_α ≤ M_f`, put
`Λ = M₀ + R M_φ + R² M_f`. Then on `B₁`
`R ‖Du‖, R² ‖D²u‖ ≤ C Λ` and `R^{2+α} ‖D²u(x) - D²u(y)‖ ≤ C Λ |x - y|^α`, with `C = C(n, α, κ)`
(`exists_weighted_estimate`).

Each `x ∈ B₁` is covered by a boundary piece (`xₙ < R/32`: the half-ball of radius `R/2` centred at
`(x', 0)`) or by an interior piece (`xₙ ≥ R/32`: the ball of radius `R/64` about `x`). Two points at
distance `< R/64` lie in the piece of the first one; for points further apart the sup bound on
`D²u` suffices.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm626

open Set Metric
open scoped NNReal

variable {m : ℕ}

/-- `(k r)^{2+α} ≤ k³ r^{2+α}` for `k ≥ 1`, `α ≤ 1`. -/
theorem mul_rpow_two_add_le {k r α : ℝ} (hk : 1 ≤ k) (hr : 0 ≤ r) (hα : α ≤ 1) :
    (k * r) ^ (2 + α) ≤ k ^ 3 * r ^ (2 + α) := by
  rw [Real.mul_rpow (by linarith) hr]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr _)
  calc k ^ (2 + α) ≤ k ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by linarith)
    _ = k ^ 3 := by exact_mod_cast Real.rpow_natCast k 3

/-- **The local estimate at each point of `B₁`.** -/
private theorem local_bounds (m : ℕ) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x₀ b : EuclideanSpace ℝ (Fin (m + 1))} {R a M₀ Mφ Mf : ℝ}
      {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
      {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ},
      0 < R → a ≤ 0 → ‖b‖ = 1 → κ ≤ b (Fin.last m) → 0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
      ContDiffOn ℝ 2 u (ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}) →
      ContinuousOn u (ball x₀ (2 * R) ∩ {x | 0 ≤ x (Fin.last m)}) →
      ContinuousOn Du (ball x₀ (2 * R) ∩ {x | 0 ≤ x (Fin.last m)}) →
      EqOn Du (fderiv ℝ u) (ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}) →
      (∀ x ∈ ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}, ∑ i, iteratedFDeriv ℝ 2 u x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = f x) →
      (∀ x ∈ ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}, |u x| ≤ M₀) →
      (∀ x ∈ ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}, |f x| ≤ Mf) →
      (∀ x ∈ ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)},
        ∀ y ∈ ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)},
          R ^ (α : ℝ) * |f x - f y| ≤ Mf * dist x y ^ (α : ℝ)) →
      ContDiffOn ℝ 1 φ (flatEmb m ⁻¹' ball x₀ (2 * R)) →
      (∀ x' ∈ flatEmb m ⁻¹' ball x₀ (2 * R), |φ x'| ≤ Mφ) →
      (∀ x' ∈ flatEmb m ⁻¹' ball x₀ (2 * R), R * ‖fderiv ℝ φ x'‖ ≤ Mφ) →
      (∀ x' ∈ flatEmb m ⁻¹' ball x₀ (2 * R), ∀ y' ∈ flatEmb m ⁻¹' ball x₀ (2 * R),
        R ^ (1 + (α : ℝ)) * ‖fderiv ℝ φ x' - fderiv ℝ φ y'‖ ≤ Mφ * dist x' y' ^ (α : ℝ)) →
      (∀ x' ∈ flatEmb m ⁻¹' ball x₀ (2 * R),
        a * u (flatEmb m x') + Du (flatEmb m x') b = φ x') →
      ∀ x ∈ ball x₀ R ∩ {x | 0 < x (Fin.last m)},
        R * ‖fderiv ℝ u x‖ ≤ C * (M₀ + R * Mφ + R ^ 2 * Mf) ∧
        R ^ 2 * ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + R * Mφ + R ^ 2 * Mf) ∧
        ∀ y ∈ ball x₀ R ∩ {x | 0 < x (Fin.last m)}, dist x y < R / 64 →
          R ^ (2 + (α : ℝ)) * ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
            C * (M₀ + R * Mφ + R ^ 2 * Mf) * dist x y ^ (α : ℝ) := by
  obtain ⟨Cb, hCb, hB⟩ := exists_boundary_piece m hα0 hα1 hκ
  obtain ⟨Ci, hCi, hI⟩ := exists_interior_piece m hα0 hα1
  have hα1' : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  have hα0' : (0 : ℝ) ≤ α := α.coe_nonneg
  refine ⟨8 * Cb + 4096 * Ci, by positivity, ?_⟩
  intro x₀ b R a M₀ Mφ Mf u f φ Du hR ha hb hκb hM₀ hMφ hMf hu hucont hDucont hDu hΔ hu0 hf0
    hfα hφ hφ0 hφ1 hφα hbc x hx
  set Λ := M₀ + R * Mφ + R ^ 2 * Mf with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hxn : 0 < x (Fin.last m) := hx.2
  have hxR : dist x x₀ < R := hx.1
  -- Monotonicity of the weights in the radius.
  have hwt : ∀ r, 0 < r → r ≤ R →
      r ^ (α : ℝ) ≤ R ^ (α : ℝ) ∧ r ^ (1 + (α : ℝ)) ≤ R ^ (1 + (α : ℝ)) := fun r hr hrR ↦
    ⟨Real.rpow_le_rpow hr.le hrR hα0', Real.rpow_le_rpow hr.le hrR (by positivity)⟩
  by_cases hcase : x (Fin.last m) < R / 32
  · -- Boundary piece of radius `R / 2` centred at `p = (x', 0)`.
    set p := flatEmb m (flatProj m x) with hp_def
    have hpn : p (Fin.last m) = 0 := flatEmb_last _
    have hxp : dist x p < R / 32 := by
      rw [hp_def, dist_flatEmb_flatProj, abs_of_pos hxn]; exact hcase
    have hball : ball p (R / 2) ⊆ ball x₀ (2 * R) := by
      refine ball_subset_ball' ?_
      have := dist_triangle p x x₀
      rw [dist_comm p x] at this
      linarith
    have hS : ∀ t : ℝ → Prop, ball p (R / 2) ∩ {z | t (z (Fin.last m))} ⊆
        ball x₀ (2 * R) ∩ {z | t (z (Fin.last m))} := fun t ↦ inter_subset_inter_left _ hball
    have hT : flatEmb m ⁻¹' ball p (R / 2) ⊆ flatEmb m ⁻¹' ball x₀ (2 * R) :=
      preimage_mono hball
    have hr : (0 : ℝ) < R / 2 := by positivity
    obtain ⟨hw1, hw2⟩ := hwt (R / 2) hr (by linarith)
    have hpiece := hB (p := p) (b := b) (r := R / 2) (a := a) (M₀ := M₀) (Mφ := Mφ) (Mf := Mf)
      (u := u) (f := f) (φ := φ) (Du := Du) hpn hr ha hb hκb hM₀ hMφ hMf
      (hu.mono (hS (0 < ·))) (hucont.mono (hS (0 ≤ ·))) (hDucont.mono (hS (0 ≤ ·)))
      (hDu.mono (hS (0 < ·))) (fun z hz ↦ hΔ z (hS (0 < ·) hz))
      (fun z hz ↦ hu0 z (hS (0 < ·) hz)) (fun z hz ↦ hf0 z (hS (0 < ·) hz))
      (fun z hz w hw ↦ (mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)).trans
        (hfα z (hS (0 < ·) hz) w (hS (0 < ·) hw)))
      (hφ.mono hT) (fun z hz ↦ hφ0 z (hT hz))
      (fun z hz ↦ (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
        (hφ1 z (hT hz)))
      (fun z hz w hw ↦ (mul_le_mul_of_nonneg_right hw2 (norm_nonneg _)).trans
        (hφα z (hT hz) w (hT hw)))
      (fun z hz ↦ hbc z (hT hz))
    have hxb : x ∈ ball p (R / 2 / 8) := by rw [mem_ball]; linarith
    obtain ⟨h1, h2, h3⟩ := hpiece x hxb hxn
    have hΛb : M₀ + R / 2 * Mφ + (R / 2) ^ 2 * Mf ≤ Λ := by
      rw [hΛ]; nlinarith [mul_nonneg hR.le hMφ, mul_nonneg (sq_nonneg R) hMf]
    have hCΛ : Cb * (M₀ + R / 2 * Mφ + (R / 2) ^ 2 * Mf) ≤ Cb * Λ :=
      mul_le_mul_of_nonneg_left hΛb hCb
    have hC8 : 0 ≤ 4096 * Ci * Λ := by positivity
    refine ⟨?_, ?_, fun y hy hxy ↦ ?_⟩
    · have : R * ‖fderiv ℝ u x‖ = 2 * (R / 2 * ‖fderiv ℝ u x‖) := by ring
      nlinarith [mul_nonneg hCb hΛ0]
    · have : R ^ 2 * ‖iteratedFDeriv ℝ 2 u x‖ =
          4 * ((R / 2) ^ 2 * ‖iteratedFDeriv ℝ 2 u x‖) := by ring
      nlinarith [mul_nonneg hCb hΛ0]
    · have hyb : y ∈ ball p (R / 2 / 8) := by
        rw [mem_ball]
        have := dist_triangle y x p
        rw [dist_comm y x] at this
        linarith
      have h4 := h3 y hyb hy.2
      have hd : 0 ≤ dist x y ^ (α : ℝ) := by positivity
      have hk := mul_rpow_two_add_le (k := 2) (r := R / 2) (by norm_num) hr.le hα1'
      rw [show 2 * (R / 2) = R by ring] at hk
      have hN : 0 ≤ ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ := norm_nonneg _
      calc R ^ (2 + (α : ℝ)) * ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖
          ≤ 2 ^ 3 * (R / 2) ^ (2 + (α : ℝ)) *
              ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ :=
            mul_le_mul_of_nonneg_right hk hN
        _ = 8 * ((R / 2) ^ (2 + (α : ℝ)) *
              ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖) := by ring
        _ ≤ 8 * (Cb * (M₀ + R / 2 * Mφ + (R / 2) ^ 2 * Mf) * dist x y ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left h4 (by norm_num)
        _ ≤ 8 * (Cb * Λ * dist x y ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCΛ hd) (by norm_num)
        _ ≤ (8 * Cb + 4096 * Ci) * Λ * dist x y ^ (α : ℝ) := by
            have h5 : 0 ≤ Ci * Λ * dist x y ^ (α : ℝ) :=
              mul_nonneg (mul_nonneg hCi hΛ0) hd
            have e' : (8 * Cb + 4096 * Ci) * Λ * dist x y ^ (α : ℝ) =
                8 * (Cb * Λ * dist x y ^ (α : ℝ)) + 4096 * (Ci * Λ * dist x y ^ (α : ℝ)) := by
              ring
            rw [e']; linarith
  · -- Interior piece of radius `R / 16`, centred so that the ball `B_{R/64}(x)` is covered.
    push Not at hcase
    set r := R / 16 with hr_def
    have hr : 0 < r := by positivity
    set q := x - r • interiorCentre m with hq_def
    have hcn : interiorCentre m (Fin.last m) = 1 / 2 := by simp [interiorCentre]
    have hcnorm : ‖interiorCentre m‖ = 1 / 2 := by
      rw [interiorCentre, norm_smul]; simp
    have hqx : q + r • interiorCentre m = x := sub_add_cancel _ _
    have hqn : 0 ≤ q (Fin.last m) := by
      simp only [hq_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hcn]
      linarith
    have hdq : dist q x = r / 2 := by
      rw [dist_eq_norm, hq_def, sub_sub_cancel_left, norm_neg, norm_smul, hcnorm,
        Real.norm_eq_abs, abs_of_pos hr]; ring
    have hS : ball q r ∩ {z | q (Fin.last m) < z (Fin.last m)} ⊆
        ball x₀ (2 * R) ∩ {z | 0 < z (Fin.last m)} := by
      intro z hz
      refine ⟨?_, lt_of_le_of_lt hqn hz.2⟩
      rw [mem_ball]
      have h1 := dist_triangle z q x₀
      have h2 := dist_triangle q x x₀
      have h3 : dist z q < r := hz.1
      linarith
    obtain ⟨hw1, -⟩ := hwt r hr (by linarith)
    have hpiece := hI (q := q) (r := r) (M₀ := M₀) (Mf := Mf) (u := u) (f := f) hr hM₀ hMf
      (hu.mono hS) (fun z hz ↦ hΔ z (hS hz)) (fun z hz ↦ hu0 z (hS hz))
      (fun z hz ↦ hf0 z (hS hz))
      (fun z hz w hw ↦ (mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)).trans
        (hfα z (hS hz) w (hS hw)))
    have hxb : x ∈ ball (q + r • interiorCentre m) (r / 4) := by
      rw [hqx]; exact mem_ball_self (by positivity)
    obtain ⟨h1, h2, h3⟩ := hpiece x hxb
    have hΛi : M₀ + r ^ 2 * Mf ≤ Λ := by
      rw [hΛ, hr_def]; nlinarith [mul_nonneg hR.le hMφ, mul_nonneg (sq_nonneg R) hMf]
    have hCΛ : Ci * (M₀ + r ^ 2 * Mf) ≤ Ci * Λ := mul_le_mul_of_nonneg_left hΛi hCi
    have hC8 : 0 ≤ 8 * Cb * Λ := by positivity
    have e : (8 * Cb + 4096 * Ci) * Λ = 8 * (Cb * Λ) + 4096 * (Ci * Λ) := by ring
    have hbΛ := mul_nonneg hCb hΛ0
    have hiΛ := mul_nonneg hCi hΛ0
    refine ⟨?_, ?_, fun y hy hxy ↦ ?_⟩
    · have : R * ‖fderiv ℝ u x‖ = 16 * (r * ‖fderiv ℝ u x‖) := by rw [hr_def]; ring
      rw [this, e]
      linarith
    · have : R ^ 2 * ‖iteratedFDeriv ℝ 2 u x‖ =
          256 * (r ^ 2 * ‖iteratedFDeriv ℝ 2 u x‖) := by rw [hr_def]; ring
      rw [this, e]
      linarith
    · have hyb : y ∈ ball (q + r • interiorCentre m) (r / 4) := by
        rw [hqx, mem_ball, dist_comm]
        linarith
      have h4 := h3 y hyb
      have hd : 0 ≤ dist x y ^ (α : ℝ) := by positivity
      have hk := mul_rpow_two_add_le (k := 16) (r := r) (by norm_num) hr.le hα1'
      rw [show 16 * r = R by rw [hr_def]; ring] at hk
      have hN : 0 ≤ ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ := norm_nonneg _
      calc R ^ (2 + (α : ℝ)) * ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖
          ≤ 16 ^ 3 * r ^ (2 + (α : ℝ)) *
              ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ :=
            mul_le_mul_of_nonneg_right hk hN
        _ = 4096 * (r ^ (2 + (α : ℝ)) *
              ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖) := by ring
        _ ≤ 4096 * (Ci * (M₀ + r ^ 2 * Mf) * dist x y ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left h4 (by norm_num)
        _ ≤ 4096 * (Ci * Λ * dist x y ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCΛ hd) (by norm_num)
        _ ≤ (8 * Cb + 4096 * Ci) * Λ * dist x y ^ (α : ℝ) := by
            have h5 : 0 ≤ Cb * Λ * dist x y ^ (α : ℝ) := mul_nonneg hbΛ hd
            have e' : (8 * Cb + 4096 * Ci) * Λ * dist x y ^ (α : ℝ) =
                8 * (Cb * Λ * dist x y ^ (α : ℝ)) + 4096 * (Ci * Λ * dist x y ^ (α : ℝ)) := by
              ring
            rw [e']; linarith

/-- **The weighted estimate on `B_R(x₀)⁺`**, for `|b| = 1`, uniform in `a ≤ 0`, `R` and `x₀`
(operator norms). -/
theorem exists_weighted_estimate (m : ℕ) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x₀ b : EuclideanSpace ℝ (Fin (m + 1))} {R a M₀ Mφ Mf : ℝ}
      {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
      {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ},
      0 < R → a ≤ 0 → ‖b‖ = 1 → κ ≤ b (Fin.last m) → 0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
      ContDiffOn ℝ 2 u (ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}) →
      ContinuousOn u (ball x₀ (2 * R) ∩ {x | 0 ≤ x (Fin.last m)}) →
      ContinuousOn Du (ball x₀ (2 * R) ∩ {x | 0 ≤ x (Fin.last m)}) →
      EqOn Du (fderiv ℝ u) (ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}) →
      (∀ x ∈ ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}, ∑ i, iteratedFDeriv ℝ 2 u x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = f x) →
      (∀ x ∈ ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}, |u x| ≤ M₀) →
      (∀ x ∈ ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}, |f x| ≤ Mf) →
      (∀ x ∈ ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)},
        ∀ y ∈ ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)},
          R ^ (α : ℝ) * |f x - f y| ≤ Mf * dist x y ^ (α : ℝ)) →
      ContDiffOn ℝ 1 φ (flatEmb m ⁻¹' ball x₀ (2 * R)) →
      (∀ x' ∈ flatEmb m ⁻¹' ball x₀ (2 * R), |φ x'| ≤ Mφ) →
      (∀ x' ∈ flatEmb m ⁻¹' ball x₀ (2 * R), R * ‖fderiv ℝ φ x'‖ ≤ Mφ) →
      (∀ x' ∈ flatEmb m ⁻¹' ball x₀ (2 * R), ∀ y' ∈ flatEmb m ⁻¹' ball x₀ (2 * R),
        R ^ (1 + (α : ℝ)) * ‖fderiv ℝ φ x' - fderiv ℝ φ y'‖ ≤ Mφ * dist x' y' ^ (α : ℝ)) →
      (∀ x' ∈ flatEmb m ⁻¹' ball x₀ (2 * R),
        a * u (flatEmb m x') + Du (flatEmb m x') b = φ x') →
      (∀ x ∈ ball x₀ R ∩ {x | 0 < x (Fin.last m)},
        R * ‖fderiv ℝ u x‖ ≤ C * (M₀ + R * Mφ + R ^ 2 * Mf) ∧
        R ^ 2 * ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + R * Mφ + R ^ 2 * Mf)) ∧
      ∀ x ∈ ball x₀ R ∩ {x | 0 < x (Fin.last m)}, ∀ y ∈ ball x₀ R ∩ {x | 0 < x (Fin.last m)},
        R ^ (2 + (α : ℝ)) * ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
          C * (M₀ + R * Mφ + R ^ 2 * Mf) * dist x y ^ (α : ℝ) := by
  obtain ⟨C₁, hC₁, hL⟩ := local_bounds m hα0 hα1 hκ
  have hα1' : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  have hα0' : (0 : ℝ) ≤ α := α.coe_nonneg
  refine ⟨128 * C₁, by positivity, ?_⟩
  intro x₀ b R a M₀ Mφ Mf u f φ Du hR ha hb hκb hM₀ hMφ hMf hu hucont hDucont hDu hΔ hu0 hf0
    hfα hφ hφ0 hφ1 hφα hbc
  have hloc := fun x hx ↦ hL (x₀ := x₀) (b := b) (R := R) (a := a) (M₀ := M₀) (Mφ := Mφ)
    (Mf := Mf) (u := u) (f := f) (φ := φ) (Du := Du) hR ha hb hκb hM₀ hMφ hMf hu hucont hDucont
    hDu hΔ hu0 hf0 hfα hφ hφ0 hφ1 hφα hbc x hx
  set Λ := M₀ + R * Mφ + R ^ 2 * Mf with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hCΛ : 0 ≤ C₁ * Λ := mul_nonneg hC₁ hΛ0
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, fun x hx y hy ↦ ?_⟩
  · exact (hloc x hx).1.trans (mul_le_mul_of_nonneg_right (by linarith) hΛ0)
  · exact (hloc x hx).2.1.trans (mul_le_mul_of_nonneg_right (by linarith) hΛ0)
  obtain ⟨-, hx2, hx3⟩ := hloc x hx
  obtain ⟨-, hy2, -⟩ := hloc y hy
  have hd : 0 ≤ dist x y ^ (α : ℝ) := by positivity
  by_cases hxy : dist x y < R / 64
  · refine (hx3 y hy hxy).trans (mul_le_mul_of_nonneg_right ?_ hd)
    exact mul_le_mul_of_nonneg_right (by linarith) hΛ0
  · push Not at hxy
    -- Far apart: `R^{2+α} ‖D²u(x) - D²u(y)‖ ≤ R^α · 2 C₁ Λ ≤ 2 C₁ Λ (64 |x - y|)^α`.
    have hsup : R ^ 2 * ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ 2 * (C₁ * Λ) := by
      have := norm_sub_le (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y)
      nlinarith [sq_nonneg R]
    have hRα : R ^ (α : ℝ) ≤ 64 * dist x y ^ (α : ℝ) := by
      calc R ^ (α : ℝ) ≤ (64 * dist x y) ^ (α : ℝ) :=
            Real.rpow_le_rpow hR.le (by linarith) hα0'
        _ = 64 ^ (α : ℝ) * dist x y ^ (α : ℝ) := Real.mul_rpow (by norm_num) dist_nonneg
        _ ≤ 64 * dist x y ^ (α : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hd
            calc (64 : ℝ) ^ (α : ℝ) ≤ 64 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1'
              _ = 64 := Real.rpow_one 64
    have h2 : R ^ (2 : ℝ) = R ^ 2 := by exact_mod_cast Real.rpow_natCast R 2
    have hsplit : R ^ (2 + (α : ℝ)) = R ^ (α : ℝ) * R ^ 2 := by
      rw [Real.rpow_add hR, mul_comm, h2]
    rw [hsplit, mul_assoc]
    have hRα0 : 0 ≤ R ^ (α : ℝ) := Real.rpow_nonneg hR.le _
    calc R ^ (α : ℝ) * (R ^ 2 * ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖)
        ≤ R ^ (α : ℝ) * (2 * (C₁ * Λ)) := mul_le_mul_of_nonneg_left hsup hRα0
      _ ≤ 64 * dist x y ^ (α : ℝ) * (2 * (C₁ * Λ)) :=
          mul_le_mul_of_nonneg_right hRα (by positivity)
      _ = 128 * C₁ * Λ * dist x y ^ (α : ℝ) := by ring

end ReactionDiffusionLib.ObliqueProblem.Thm626
