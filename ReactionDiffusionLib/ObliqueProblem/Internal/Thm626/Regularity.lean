/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm626.Covering
import TauCeti.Topology.MetricSpace.Holder

/-!
# Normalisation of `b` and the regularity `u ∈ C^{2,α}(B̄₁⁺)`

* `exists_weighted_estimate_of_pos`: the weighted estimate of `exists_weighted_estimate` for a
  general `b` with `bₙ > 0` and `bₙ / |b| ≥ κ`; the boundary condition is divided by `|b|`, so the
  `φ`-term on the right is `R M_φ / |b|`.
* `exists_holderOnWith_iteratedFDeriv_two`: without any bounds on the data, `D²u` is uniformly
  `α`-Hölder on `B₁⁺ = B_R(x₀) ∩ {xₙ > 0}`. The data are bounded on the compact set
  `B̄_{3R/2}(x₀) ∩ {xₙ ≥ 0}` (and its flat part), and the weighted estimate is applied on the
  balls of radius `R/4` centred at the points of `B₁⁺`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm626

open Set Metric
open scoped NNReal

variable {m : ℕ}

/-- **The weighted estimate for a general `b`** (`bₙ > 0`, `bₙ / |b| ≥ κ`). -/
theorem exists_weighted_estimate_of_pos (m : ℕ) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x₀ b : EuclideanSpace ℝ (Fin (m + 1))} {R a M₀ Mφ Mf : ℝ}
      {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
      {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ},
      0 < R → a ≤ 0 → 0 < b (Fin.last m) → κ ≤ b (Fin.last m) / ‖b‖ →
      0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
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
        R * ‖fderiv ℝ u x‖ ≤ C * (M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf) ∧
        R ^ 2 * ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf)) ∧
      ∀ x ∈ ball x₀ R ∩ {x | 0 < x (Fin.last m)}, ∀ y ∈ ball x₀ R ∩ {x | 0 < x (Fin.last m)},
        R ^ (2 + (α : ℝ)) * ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
          C * (M₀ + R * Mφ / ‖b‖ + R ^ 2 * Mf) * dist x y ^ (α : ℝ) := by
  obtain ⟨C, hC, hW⟩ := exists_weighted_estimate m hα0 hα1 hκ
  refine ⟨C, hC, ?_⟩
  intro x₀ b R a M₀ Mφ Mf u f φ Du hR ha hbn hκb hM₀ hMφ hMf hu hucont hDucont hDu hΔ hu0 hf0
    hfα hφ hφ0 hφ1 hφα hbc
  have hb0 : b ≠ 0 := fun h ↦ by rw [h] at hbn; simp at hbn
  set β := ‖b‖ with hβ_def
  have hβ : 0 < β := norm_pos_iff.2 hb0
  have hβi : 0 < β⁻¹ := inv_pos.2 hβ
  have hTo : IsOpen (flatEmb m ⁻¹' ball x₀ (2 * R)) := isOpen_ball.preimage (flatEmb m).continuous
  have hfd : ∀ x' ∈ flatEmb m ⁻¹' ball x₀ (2 * R),
      fderiv ℝ (β⁻¹ • φ) x' = β⁻¹ • fderiv ℝ φ x' := fun x' hx' ↦
    fderiv_const_smul ((hφ.contDiffAt (hTo.mem_nhds hx')).differentiableAt one_ne_zero) _
  have e : R * Mφ / β = R * (Mφ / β) := mul_div_assoc _ _ _
  rw [e]
  refine hW (b := β⁻¹ • b) (a := β⁻¹ * a) (Mφ := Mφ / β) (φ := β⁻¹ • φ) hR
    (mul_nonpos_of_nonneg_of_nonpos hβi.le ha) (norm_smul_inv_norm hb0)
    (by simpa [div_eq_inv_mul] using hκb) hM₀ (div_nonneg hMφ hβ.le) hMf hu hucont hDucont hDu
    hΔ hu0 hf0 hfα (show ContDiffOn ℝ 1 (β⁻¹ • φ) _ from hφ.const_smul β⁻¹)
    (fun x' hx' ↦ by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hβi, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hφ0 x' hx') hβ.le)
    (fun x' hx' ↦ by
      rw [hfd x' hx', norm_smul, Real.norm_eq_abs, abs_of_pos hβi, ← mul_assoc,
        mul_comm R, mul_assoc, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hφ1 x' hx') hβ.le)
    (fun x' hx' y' hy' ↦ by
      rw [hfd x' hx', hfd y' hy', ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hβi,
        ← mul_assoc, mul_comm (R ^ _), mul_assoc, div_mul_eq_mul_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hφα x' hx' y' hy') hβ.le)
    (fun x' hx' ↦ by
      rw [map_smul, Pi.smul_apply, ← hbc x' hx', smul_eq_mul, smul_eq_mul]
      ring)

/-- **`D²u` is uniformly `α`-Hölder on `B_R(x₀)⁺`**, with no bounds on the data. -/
theorem exists_holderOnWith_iteratedFDeriv_two (m : ℕ) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {κ : ℝ} (hκ : 0 < κ) {x₀ b : EuclideanSpace ℝ (Fin (m + 1))} {R a : ℝ}
    {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (hR : 0 < R) (ha : a ≤ 0) (hbn : 0 < b (Fin.last m)) (hκb : κ ≤ b (Fin.last m) / ‖b‖)
    (hu : ContDiffOn ℝ 2 u (ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}))
    (hucont : ContinuousOn u (ball x₀ (2 * R) ∩ {x | 0 ≤ x (Fin.last m)}))
    (hDucont : ContinuousOn Du (ball x₀ (2 * R) ∩ {x | 0 ≤ x (Fin.last m)}))
    (hDu : EqOn Du (fderiv ℝ u) (ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}))
    (hΔ : ∀ x ∈ ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}, ∑ i, iteratedFDeriv ℝ 2 u x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = f x)
    (hf : ∃ K : ℝ≥0, HolderOnWith K α f (ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)}))
    (hφ : ContDiffOn ℝ 1 φ (flatEmb m ⁻¹' ball x₀ (2 * R)))
    (hφH : ∀ K ⊆ flatEmb m ⁻¹' ball x₀ (2 * R), IsCompact K →
      ∃ K_φ : ℝ≥0, HolderOnWith K_φ α (fderiv ℝ φ) K)
    (hbc : ∀ x' ∈ flatEmb m ⁻¹' ball x₀ (2 * R),
      a * u (flatEmb m x') + Du (flatEmb m x') b = φ x') :
    ∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u)
      (ball x₀ R ∩ {x | 0 < x (Fin.last m)}) := by
  obtain ⟨C, hC, hW⟩ := exists_weighted_estimate_of_pos m hα0 hα1 hκ
  rcases (ball x₀ R ∩ {x | 0 < x (Fin.last m)}).eq_empty_or_nonempty with hne | ⟨x₁, hx₁⟩
  · exact ⟨0, by rw [hne]; exact fun x hx ↦ absurd hx (notMem_empty x)⟩
  have hα0' : (0 : ℝ) ≤ α := α.coe_nonneg
  have hx₁B : x₁ ∈ ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)} :=
    ⟨ball_subset_ball (by linarith) hx₁.1, hx₁.2⟩
  obtain ⟨Kf, hKf⟩ := hf
  set ρ := R / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  -- Bounds on the compact set `B̄_{3R/2}(x₀) ∩ {xₙ ≥ 0}` and on its flat part.
  have hK₁c : IsCompact (closedBall x₀ (3 * R / 2) ∩ {x | 0 ≤ x (Fin.last m)}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_lastCoord)
  have hcb : closedBall x₀ (3 * R / 2) ⊆ ball x₀ (2 * R) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨A₀, hA₀⟩ := hK₁c.exists_bound_of_continuousOn
    (hucont.mono (inter_subset_inter_left _ hcb))
  have hTo : IsOpen (flatEmb m ⁻¹' ball x₀ (2 * R)) := isOpen_ball.preimage (flatEmb m).continuous
  have hKφc : IsCompact (flatEmb m ⁻¹' closedBall x₀ (3 * R / 2)) := by
    refine isCompact_of_isClosed_isBounded
      (isClosed_closedBall.preimage (flatEmb m).continuous)
      ((isBounded_closedBall (x := 0) (r := ‖x₀‖ + 3 * R / 2)).subset fun x' hx' ↦ ?_)
    rw [mem_closedBall_zero_iff, ← norm_flatEmb]
    have h := mem_closedBall.1 hx'
    rw [dist_eq_norm] at h
    calc ‖flatEmb m x'‖ = ‖(flatEmb m x' - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖flatEmb m x' - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + 3 * R / 2 := by linarith
  have hKφsub : flatEmb m ⁻¹' closedBall x₀ (3 * R / 2) ⊆ flatEmb m ⁻¹' ball x₀ (2 * R) :=
    preimage_mono hcb
  obtain ⟨A₁, hA₁⟩ := hKφc.exists_bound_of_continuousOn (hφ.continuousOn.mono hKφsub)
  obtain ⟨A₂, hA₂⟩ := hKφc.exists_bound_of_continuousOn
    ((hφ.continuousOn_fderiv_of_isOpen hTo le_rfl).mono hKφsub)
  obtain ⟨Kφ, hKφ⟩ := hφH _ hKφsub hKφc
  -- The constants.
  set M₀ := max A₀ 0
  set Mφ := max A₁ 0 + ρ * max A₂ 0 + ρ ^ (1 + (α : ℝ)) * (Kφ : ℝ)
  set Mf := |f x₁| + (Kf : ℝ) * (3 * R) ^ (α : ℝ) + ρ ^ (α : ℝ) * (Kf : ℝ)
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hMφ : 0 ≤ Mφ := by positivity
  have hMf : 0 ≤ Mf := by positivity
  set Λ := M₀ + ρ * Mφ / ‖b‖ + ρ ^ 2 * Mf
  -- The weighted estimate at every centre `y ∈ B₁⁺`, radius `R / 4`.
  have hest : ∀ y ∈ ball x₀ R ∩ {x | 0 < x (Fin.last m)},
      (∀ x ∈ ball y ρ ∩ {x | 0 < x (Fin.last m)},
        ρ * ‖fderiv ℝ u x‖ ≤ C * Λ ∧ ρ ^ 2 * ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * Λ) ∧
      ∀ x ∈ ball y ρ ∩ {x | 0 < x (Fin.last m)}, ∀ z ∈ ball y ρ ∩ {x | 0 < x (Fin.last m)},
        ρ ^ (2 + (α : ℝ)) * ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u z‖ ≤
          C * Λ * dist x z ^ (α : ℝ) := by
    intro y hy
    have hyx : dist y x₀ < R := hy.1
    have hsub : ball y (2 * ρ) ⊆ closedBall x₀ (3 * R / 2) := by
      intro z hz
      rw [mem_closedBall]
      have := dist_triangle z y x₀
      have h2 : dist z y < 2 * ρ := hz
      linarith
    have hS : ∀ t : ℝ → Prop, ball y (2 * ρ) ∩ {z | t (z (Fin.last m))} ⊆
        ball x₀ (2 * R) ∩ {z | t (z (Fin.last m))} := fun t ↦
      inter_subset_inter_left _ (hsub.trans hcb)
    have hS₁ : ∀ z ∈ ball y (2 * ρ) ∩ {z | 0 < z (Fin.last m)},
        z ∈ closedBall x₀ (3 * R / 2) ∩ {x | 0 ≤ x (Fin.last m)} := fun z hz ↦
      ⟨hsub hz.1, (show (0 : ℝ) < z (Fin.last m) from hz.2).le⟩
    have hT : flatEmb m ⁻¹' ball y (2 * ρ) ⊆ flatEmb m ⁻¹' closedBall x₀ (3 * R / 2) :=
      preimage_mono hsub
    have hdist : ∀ z ∈ ball y (2 * ρ) ∩ {z | 0 < z (Fin.last m)},
        dist z x₁ ^ (α : ℝ) ≤ (3 * R) ^ (α : ℝ) := by
      intro z hz
      refine Real.rpow_le_rpow dist_nonneg ?_ hα0'
      have h1 := dist_triangle z x₀ x₁
      have h2 : dist z x₀ ≤ 3 * R / 2 := mem_closedBall.1 (hsub hz.1)
      have h3 : dist x₁ x₀ < R := hx₁.1
      rw [dist_comm x₀ x₁] at h1
      linarith
    refine hW (x₀ := y) (b := b) (R := ρ) (a := a) (M₀ := M₀) (Mφ := Mφ) (Mf := Mf) (u := u)
      (f := f) (φ := φ) (Du := Du) hρ0 ha hbn hκb hM₀ hMφ hMf
      (hu.mono (hS (0 < ·))) (hucont.mono (hS (0 ≤ ·))) (hDucont.mono (hS (0 ≤ ·)))
      (hDu.mono (hS (0 < ·))) (fun z hz ↦ hΔ z (hS (0 < ·) hz))
      (fun z hz ↦ by
        have := hA₀ z (hS₁ z hz)
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _))
      (fun z hz ↦ by
        have h1 := hKf.dist_le (hS (0 < ·) hz) hx₁B
        rw [Real.dist_eq] at h1
        have h2 := mul_le_mul_of_nonneg_left (hdist z hz) Kf.coe_nonneg
        have h3 : |f z| ≤ |f x₁| + |f z - f x₁| := by
          have := abs_add_le (f x₁) (f z - f x₁)
          rwa [add_sub_cancel] at this
        have h4 : 0 ≤ ρ ^ (α : ℝ) * (Kf : ℝ) := by positivity
        simp only [Mf]
        linarith)
      (fun z hz w hw ↦ by
        have h1 := hKf.dist_le (hS (0 < ·) hz) (hS (0 < ·) hw)
        rw [Real.dist_eq] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hρ0.le (α : ℝ))
        refine h2.trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simp only [Mf]
        have : 0 ≤ (Kf : ℝ) * (3 * R) ^ (α : ℝ) := by positivity
        linarith [abs_nonneg (f x₁)])
      (hφ.mono (hT.trans hKφsub))
      (fun z hz ↦ by
        have := hA₁ z (hT hz)
        rw [Real.norm_eq_abs] at this
        have : 0 ≤ ρ * max A₂ 0 + ρ ^ (1 + (α : ℝ)) * (Kφ : ℝ) := by positivity
        simp only [Mφ]
        linarith [le_max_left A₁ 0])
      (fun z hz ↦ by
        have h1 := mul_le_mul_of_nonneg_left ((hA₂ z (hT hz)).trans (le_max_left A₂ 0)) hρ0.le
        have : 0 ≤ max A₁ 0 + ρ ^ (1 + (α : ℝ)) * (Kφ : ℝ) := by positivity
        simp only [Mφ]
        linarith)
      (fun z hz w hw ↦ by
        have h1 := hKφ.dist_le (hT hz) (hT hw)
        rw [dist_eq_norm] at h1
        have h2 := mul_le_mul_of_nonneg_left h1
          (Real.rpow_nonneg hρ0.le (1 + (α : ℝ)))
        refine h2.trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ max A₁ 0 + ρ * max A₂ 0 := by positivity
        simp only [Mφ]
        linarith)
      (fun z hz ↦ hbc z (hKφsub (hT hz)))
  have hΛ0 : 0 ≤ C * Λ := mul_nonneg hC (by positivity)
  have hρα : 0 < ρ ^ (2 + (α : ℝ)) := Real.rpow_pos_of_pos hρ0 _
  refine ⟨(2 * (C * Λ) / ρ ^ (2 + (α : ℝ))).toNNReal,
    HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hρα]
  have hd : 0 ≤ dist x y ^ (α : ℝ) := by positivity
  have hxx : x ∈ ball x ρ ∩ {z | 0 < z (Fin.last m)} := ⟨mem_ball_self hρ0, hx.2⟩
  by_cases hxy : dist x y < ρ
  · have h := (hest x hx).2 x hxx y ⟨by rw [mem_ball, dist_comm]; exact hxy, hy.2⟩
    rw [mul_comm]
    linarith [mul_nonneg hΛ0 hd]
  · push Not at hxy
    have h1 := ((hest x hx).1 x hxx).2
    have h2 := ((hest y hy).1 y ⟨mem_ball_self hρ0, hy.2⟩).2
    have hsq : ρ ^ (2 : ℝ) = ρ ^ 2 := by exact_mod_cast Real.rpow_natCast ρ 2
    have hsplit : ρ ^ (2 + (α : ℝ)) = ρ ^ 2 * ρ ^ (α : ℝ) := by
      rw [Real.rpow_add hρ0, hsq]
    have hρd : ρ ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) := Real.rpow_le_rpow hρ0.le hxy hα0'
    have hN := norm_sub_le (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y)
    have h3 : ρ ^ 2 * ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ 2 * (C * Λ) := by
      nlinarith [sq_nonneg ρ]
    calc ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ * ρ ^ (2 + (α : ℝ))
        = (ρ ^ 2 * ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖) * ρ ^ (α : ℝ) := by
          rw [hsplit]; ring
      _ ≤ 2 * (C * Λ) * dist x y ^ (α : ℝ) :=
          mul_le_mul h3 hρd (Real.rpow_nonneg hρ0.le _) (by positivity)

end ReactionDiffusionLib.ObliqueProblem.Thm626
