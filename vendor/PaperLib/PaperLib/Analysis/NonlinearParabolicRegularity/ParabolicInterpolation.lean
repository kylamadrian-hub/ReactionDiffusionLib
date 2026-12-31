module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Unified Local Parabolic Interpolation on Balls and Half-Balls

This module proves quantitative local parabolic interpolation inequalities (`interp_grad_sup`,
`interp_hess_sup`, `interp_time_sup`, `interp_val_holder`, `interp_grad_holder`) valid
simultaneously on Euclidean balls and half-balls via a unified convex-cone hypothesis, together with
the localized slab Hölder extension (`holder_slab_of_support_cyl`) and product Hölder bound
(`abs_mul_sub_mul_le`).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Set Metric Function Filter Topology TauCeti ParabolicSpaceTime
open scoped ContDiff RealInnerProductSpace

/-! ### Section 4: Unified local parabolic interpolation on balls and half-balls -/

section Interpolation

variable {n : ℕ}

/-- **Local spatial gradient interpolation** on `(closedBall 0 r ∩ K) × [-r², 0]` inside
`(closedBall 0 R ∩ K) × [-R², 0]` for a convex cone `K` containing `v` or `-v` for every `v`. -/
theorem interp_grad_sup {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_cone : ∀ x ∈ K, ∀ v ∈ K, ∀ s ≥ (0 : ℝ), x + s • v ∈ K)
    (hK_half : ∀ v : EuclideanSpace ℝ (Fin n), v ∈ K ∨ -v ∈ K)
    {r R h M₀ M₂ : ℝ} (hr : 0 < r) (hlt : r < R) (hh : 0 < h) (hh_le : h ≤ R - r)
    (hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Du : EuclideanSpace ℝ (Fin n) → ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {D2u : EuclideanSpace ℝ (Fin n) → ℝ →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hDu : ∀ x ∈ closedBall 0 r ∩ K, ∀ v ∈ K, ‖v‖ ≤ 1 → ∀ t ∈ Icc (-r ^ 2) 0,
      ∀ s ∈ Icc (0 : ℝ) h,
        HasDerivWithinAt (fun τ ↦ u (x + τ • v) t) (Du (x + s • v) t v) (Icc 0 h) s)
    (hD2u : ∀ x ∈ closedBall 0 r ∩ K, ∀ v ∈ K, ‖v‖ ≤ 1 → ∀ t ∈ Icc (-r ^ 2) 0,
      ∀ s ∈ Icc (0 : ℝ) h,
        HasDerivWithinAt (fun τ ↦ Du (x + τ • v) t v) (D2u (x + s • v) t v v) (Icc 0 h) s)
    (hu_bd : ∀ x ∈ closedBall 0 R ∩ K, ∀ t ∈ Icc (-R ^ 2) 0, |u x t| ≤ M₀)
    (hD2_bd : ∀ x ∈ closedBall 0 R ∩ K, ∀ t ∈ Icc (-R ^ 2) 0, ‖D2u x t‖ ≤ M₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall 0 r ∩ K)
    {t : ℝ} (ht : t ∈ Icc (-r ^ 2) 0) :
    ‖Du x t‖ ≤ 2 * M₀ / h + M₂ * h := by
  have htR : t ∈ Icc (-R ^ 2) 0 := ⟨by nlinarith [ht.1], ht.2⟩
  refine ContinuousLinearMap.opNorm_le_bound (Du x t) (by positivity) fun v ↦ ?_
  by_cases hv0 : ‖v‖ = 0
  · simp [norm_eq_zero.mp hv0]
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
  let w0 : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hw0_norm : ‖w0‖ = 1 := by
    dsimp only [w0]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨w, hw_K, hw_norm, hw_abs⟩ :
      ∃ w : EuclideanSpace ℝ (Fin n), w ∈ K ∧ ‖w‖ = 1 ∧ |Du x t v| = ‖v‖ * |Du x t w| := by
    rcases hK_half w0 with hwK | hwK
    · refine ⟨w0, hwK, hw0_norm, ?_⟩
      have hv_eq : v = ‖v‖ • w0 := by
        dsimp only [w0]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      conv_lhs => rw [hv_eq]
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hv_pos]
    · refine ⟨-w0, hwK, by simpa only [norm_neg] using hw0_norm, ?_⟩
      have hv_eq : v = (-‖v‖) • (-w0) := by
        dsimp only [w0]; rw [smul_neg, neg_smul, neg_neg, smul_smul,
          mul_inv_cancel₀ hv_pos.ne', one_smul]
      conv_lhs => rw [hv_eq]
      rw [map_smul, smul_eq_mul, abs_mul, abs_neg, abs_of_pos hv_pos]
  rw [Real.norm_eq_abs, hw_abs]
  suffices hunit : |Du x t w| ≤ 2 * M₀ / h + M₂ * h by
    calc ‖v‖ * |Du x t w| ≤ ‖v‖ * (2 * M₀ / h + M₂ * h) :=
          mul_le_mul_of_nonneg_left hunit hv_pos.le
      _ = (2 * M₀ / h + M₂ * h) * ‖v‖ := mul_comm _ _
  have hseg : ∀ s ∈ Icc (0 : ℝ) h, x + s • w ∈ closedBall 0 R ∩ K := fun s hs ↦ by
    refine ⟨?_, hK_cone x hx.2 w hw_K s hs.1⟩
    rw [mem_closedBall_zero_iff]
    calc ‖x + s • w‖ ≤ ‖x‖ + ‖s • w‖ := norm_add_le _ _
      _ = ‖x‖ + s := by rw [norm_smul, Real.norm_of_nonneg hs.1, hw_norm, mul_one]
      _ ≤ r + h := add_le_add (mem_closedBall_zero_iff.mp hx.1) hs.2
      _ ≤ R := by linarith
  have hg_cont : ContinuousOn (fun τ ↦ u (x + τ • w) t) (Icc 0 h) := fun s hs ↦
    (hDu x hx w hw_K hw_norm.le t ht s hs).continuousWithinAt
  have hg_deriv : ∀ s ∈ Ioo (0 : ℝ) h,
      HasDerivAt (fun τ ↦ u (x + τ • w) t) (Du (x + s • w) t w) s := fun s hs ↦
    (hDu x hx w hw_K hw_norm.le t ht s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ u (x + τ • w) t)
    (fun s ↦ Du (x + s • w) t w) hh hg_cont hg_deriv
  rw [sub_zero, zero_smul, add_zero] at hslope
  have hξ_bd : |Du (x + ξ • w) t w| ≤ 2 * M₀ / h := by
    rw [hslope, abs_div, abs_of_pos hh]
    refine div_le_div_of_nonneg_right ?_ hh.le
    calc |u (x + h • w) t - u x t| ≤ |u (x + h • w) t| + |u x t| := abs_sub _ _
      _ ≤ M₀ + M₀ := add_le_add (hu_bd _ (hseg h ⟨hh.le, le_rfl⟩) t htR)
          (hu_bd x ⟨closedBall_subset_closedBall hlt.le hx.1, hx.2⟩ t htR)
      _ = 2 * M₀ := by ring
  have hd_cont : ContinuousOn (fun τ ↦ Du (x + τ • w) t w) (Icc 0 ξ) := fun s hs ↦
    (hD2u x hx w hw_K hw_norm.le t ht s ⟨hs.1, hs.2.trans hξ.2.le⟩).continuousWithinAt.mono
      (Icc_subset_Icc_right hξ.2.le)
  have hd_deriv : ∀ s ∈ Ioo (0 : ℝ) ξ,
      HasDerivAt (fun τ ↦ Du (x + τ • w) t w) (D2u (x + s • w) t w w) s := fun s hs ↦
    (hD2u x hx w hw_K hw_norm.le t ht s ⟨hs.1.le, hs.2.le.trans hξ.2.le⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans hξ.2))
  obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ Du (x + τ • w) t w)
    (fun s ↦ D2u (x + s • w) t w w) hξ.1 hd_cont hd_deriv
  rw [sub_zero, zero_smul, add_zero] at hslope2
  have hdiff : |Du (x + ξ • w) t w - Du x t w| ≤ M₂ * h := by
    have heq : Du (x + ξ • w) t w - Du x t w = D2u (x + η • w) t w w * ξ := by
      rw [hslope2, div_mul_cancel₀ _ hξ.1.ne']
    rw [heq, abs_mul, abs_of_pos hξ.1]
    have hD2_pt : |D2u (x + η • w) t w w| ≤ M₂ := by
      have h1 := (D2u (x + η • w) t).le_opNorm₂ w w
      rw [Real.norm_eq_abs, hw_norm, mul_one, mul_one] at h1
      exact h1.trans (hD2_bd _ (hseg η ⟨hη.1.le, hη.2.le.trans hξ.2.le⟩) t htR)
    exact mul_le_mul hD2_pt hξ.2.le hξ.1.le hM₂
  calc |Du x t w| = |Du (x + ξ • w) t w - (Du (x + ξ • w) t w - Du x t w)| := by ring_nf
    _ ≤ |Du (x + ξ • w) t w| + |Du (x + ξ • w) t w - Du x t w| := abs_sub _ _
    _ ≤ 2 * M₀ / h + M₂ * h := add_le_add hξ_bd hdiff

/-- **Local spatial Hessian interpolation** on `(closedBall 0 r ∩ K) × [-r², 0]` inside
`(closedBall 0 R ∩ K) × [-R², 0]` with `0 < h ≤ (R - r) / 2`. -/
theorem interp_hess_sup {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_cone : ∀ x ∈ K, ∀ v ∈ K, ∀ s ≥ (0 : ℝ), x + s • v ∈ K)
    (hK_half : ∀ v : EuclideanSpace ℝ (Fin n), v ∈ K ∨ -v ∈ K)
    {r R h α M₀ H₂ : ℝ} (hr : 0 < r) (hlt : r < R) (hh : 0 < h) (hh_le : 2 * h ≤ R - r)
    (hα₀ : 0 ≤ α) (hM₀ : 0 ≤ M₀) (hH₂ : 0 ≤ H₂)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Du : EuclideanSpace ℝ (Fin n) → ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {D2u : EuclideanSpace ℝ (Fin n) → ℝ →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hDu : ∀ x ∈ closedBall 0 (r + h) ∩ K, ∀ v ∈ K, ‖v‖ ≤ 1 → ∀ t ∈ Icc (-r ^ 2) 0,
      ∀ s ∈ Icc (0 : ℝ) h,
        HasDerivWithinAt (fun τ ↦ u (x + τ • v) t) (Du (x + s • v) t v) (Icc 0 h) s)
    (hD2u : ∀ x ∈ closedBall 0 (r + h) ∩ K, ∀ v ∈ K, ‖v‖ ≤ 1 → ∀ w ∈ K, ‖w‖ ≤ 1 →
      ∀ t ∈ Icc (-r ^ 2) 0, ∀ s ∈ Icc (0 : ℝ) h,
        HasDerivWithinAt (fun τ ↦ Du (x + τ • w) t v) (D2u (x + s • w) t w v) (Icc 0 h) s)
    (hu_bd : ∀ x ∈ closedBall 0 R ∩ K, ∀ t ∈ Icc (-R ^ 2) 0, |u x t| ≤ M₀)
    (hH2_bd : ∀ z₁ ∈ (closedBall 0 R ∩ K) ×ˢ Icc (-R ^ 2) 0,
      ∀ z₂ ∈ (closedBall 0 R ∩ K) ×ˢ Icc (-R ^ 2) 0,
      ‖D2u z₁.1 z₁.2 - D2u z₂.1 z₂.2‖ ≤ H₂ * parabolicDist z₁ z₂ ^ α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall 0 r ∩ K)
    {t : ℝ} (ht : t ∈ Icc (-r ^ 2) 0) :
    ‖D2u x t‖ ≤ 4 * M₀ / h ^ 2 + H₂ * (2 * h) ^ α := by
  have htR : t ∈ Icc (-R ^ 2) 0 := ⟨by nlinarith [ht.1], ht.2⟩
  refine ContinuousLinearMap.opNorm_le_bound (D2u x t) (by positivity) fun v₁ ↦
    ContinuousLinearMap.opNorm_le_bound (D2u x t v₁) (by positivity) fun v₂ ↦ ?_
  by_cases hv₁ : ‖v₁‖ = 0
  · simp [norm_eq_zero.mp hv₁]
  by_cases hv₂ : ‖v₂‖ = 0
  · simp [norm_eq_zero.mp hv₂]
  have hv₁_pos : 0 < ‖v₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv₁)
  have hv₂_pos : 0 < ‖v₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv₂)
  have hunit_choice : ∀ v : EuclideanSpace ℝ (Fin n), 0 < ‖v‖ →
      ∃ e : EuclideanSpace ℝ (Fin n), e ∈ K ∧ ‖e‖ = 1 ∧ (v = ‖v‖ • e ∨ v = (-‖v‖) • e) := by
    intro v hv
    let e0 := ‖v‖⁻¹ • v
    have he0 : ‖e0‖ = 1 := by
      dsimp only [e0]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le),
        inv_mul_cancel₀ hv.ne']
    rcases hK_half e0 with heK | heK
    · exact ⟨e0, heK, he0, Or.inl (by
        dsimp only [e0]; rw [smul_smul, mul_inv_cancel₀ hv.ne', one_smul])⟩
    · exact ⟨-e0, heK, by simpa only [norm_neg] using he0, Or.inr (by
        dsimp only [e0]
        rw [smul_neg, neg_smul, neg_neg, smul_smul, mul_inv_cancel₀ hv.ne', one_smul])⟩
  obtain ⟨w, hw_K, hw_norm, hw_eq⟩ := hunit_choice v₁ hv₁_pos
  obtain ⟨v, hv_K, hv_norm, hv_eq⟩ := hunit_choice v₂ hv₂_pos
  have habs_eq : |D2u x t v₁ v₂| = ‖v₁‖ * ‖v₂‖ * |D2u x t w v| := by
    rcases hw_eq with hw_eq | hw_eq <;> rcases hv_eq with hv_eq | hv_eq <;>
      (conv_lhs => rw [hw_eq, hv_eq]) <;>
      simp [map_smul, abs_mul, abs_of_pos hv₁_pos, abs_of_pos hv₂_pos] <;> ring
  rw [Real.norm_eq_abs, habs_eq]
  suffices hunit : |D2u x t w v| ≤ 4 * M₀ / h ^ 2 + H₂ * (2 * h) ^ α by
    calc ‖v₁‖ * ‖v₂‖ * |D2u x t w v|
        ≤ ‖v₁‖ * ‖v₂‖ * (4 * M₀ / h ^ 2 + H₂ * (2 * h) ^ α) :=
          mul_le_mul_of_nonneg_left hunit (by positivity)
      _ = (4 * M₀ / h ^ 2 + H₂ * (2 * h) ^ α) * ‖v₁‖ * ‖v₂‖ := by ring
  have hxh : x + h • w ∈ closedBall 0 (r + h) ∩ K := by
    refine ⟨?_, hK_cone x hx.2 w hw_K h hh.le⟩
    rw [mem_closedBall_zero_iff]
    calc ‖x + h • w‖ ≤ ‖x‖ + ‖h • w‖ := norm_add_le _ _
      _ = ‖x‖ + h := by rw [norm_smul, Real.norm_of_nonneg hh.le, hw_norm, mul_one]
      _ ≤ r + h := add_le_add (mem_closedBall_zero_iff.mp hx.1) le_rfl
  have hx_rh : x ∈ closedBall 0 (r + h) ∩ K :=
    ⟨closedBall_subset_closedBall (by linarith) hx.1, hx.2⟩
  let g : ℝ → ℝ := fun s ↦ u (x + h • w + s • v) t - u (x + s • v) t
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) h,
      HasDerivWithinAt g (Du (x + h • w + s • v) t v - Du (x + s • v) t v) (Icc 0 h) s :=
    fun s hs ↦ (hDu _ hxh v hv_K hv_norm.le t ht s hs).sub
      (hDu _ hx_rh v hv_K hv_norm.le t ht s hs)
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope g
    (fun s ↦ Du (x + h • w + s • v) t v - Du (x + s • v) t v) hh
    (fun s hs ↦ (hg_deriv s hs).continuousWithinAt)
    (fun s hs ↦ (hg_deriv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  have hxξ : x + ξ • v ∈ closedBall 0 (r + h) ∩ K := by
    refine ⟨?_, hK_cone x hx.2 v hv_K ξ hξ.1.le⟩
    rw [mem_closedBall_zero_iff]
    calc ‖x + ξ • v‖ ≤ ‖x‖ + ‖ξ • v‖ := norm_add_le _ _
      _ = ‖x‖ + ξ := by rw [norm_smul, Real.norm_of_nonneg hξ.1.le, hv_norm, mul_one]
      _ ≤ r + h := add_le_add (mem_closedBall_zero_iff.mp hx.1) hξ.2.le
  have hd_deriv : ∀ s ∈ Icc (0 : ℝ) h,
      HasDerivWithinAt (fun τ ↦ Du (x + ξ • v + τ • w) t v)
        (D2u (x + ξ • v + s • w) t w v) (Icc 0 h) s := fun s hs ↦
    hD2u _ hxξ v hv_K hv_norm.le w hw_K hw_norm.le t ht s hs
  obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ Du (x + ξ • v + τ • w) t v)
    (fun s ↦ D2u (x + ξ • v + s • w) t w v) hh
    (fun s hs ↦ (hd_deriv s hs).continuousWithinAt)
    (fun s hs ↦ (hd_deriv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  have hcomm : x + ξ • v + h • w = x + h • w + ξ • v := by abel
  rw [sub_zero, zero_smul, add_zero, hcomm, hslope1, sub_zero] at hslope2
  have hpt_mem : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) h → b ∈ Icc (0 : ℝ) h →
      x + a • v + b • w ∈ closedBall 0 R ∩ K := fun a b ha hb ↦ by
    refine ⟨?_, hK_cone _ (hK_cone x hx.2 v hv_K a ha.1) w hw_K b hb.1⟩
    rw [mem_closedBall_zero_iff]
    calc ‖x + a • v + b • w‖ ≤ ‖x + a • v‖ + ‖b • w‖ := norm_add_le _ _
      _ ≤ ‖x‖ + ‖a • v‖ + ‖b • w‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖x‖ + a + b := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.1, Real.norm_of_nonneg hb.1,
            hv_norm, hw_norm, mul_one, mul_one]
      _ ≤ r + h + h := by linarith [mem_closedBall_zero_iff.mp hx.1, ha.2, hb.2]
      _ ≤ R := by linarith
  have hg_bd : |g h - g 0| ≤ 4 * M₀ := by
    dsimp only [g]
    simp only [zero_smul, add_zero]
    have h1 := hu_bd (x + h • w + h • v)
      (by rw [show x + h • w + h • v = x + h • v + h • w by abel]
          exact hpt_mem h h ⟨hh.le, le_rfl⟩ ⟨hh.le, le_rfl⟩) t htR
    have h2 := hu_bd (x + h • v)
      (by simpa using hpt_mem h 0 ⟨hh.le, le_rfl⟩ ⟨le_rfl, hh.le⟩) t htR
    have h3 := hu_bd (x + h • w)
      (by simpa using hpt_mem 0 h ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩) t htR
    have h4 := hu_bd x (by simpa using hpt_mem 0 0 ⟨le_rfl, hh.le⟩ ⟨le_rfl, hh.le⟩) t htR
    calc |u (x + h • w + h • v) t - u (x + h • v) t - (u (x + h • w) t - u x t)|
        ≤ |u (x + h • w + h • v) t - u (x + h • v) t| + |u (x + h • w) t - u x t| :=
          abs_sub _ _
      _ ≤ (|u (x + h • w + h • v) t| + |u (x + h • v) t|) +
            (|u (x + h • w) t| + |u x t|) := add_le_add (abs_sub _ _) (abs_sub _ _)
      _ ≤ 4 * M₀ := by linarith
  have hmid_bd : |D2u (x + ξ • v + η • w) t w v| ≤ 4 * M₀ / h ^ 2 := by
    rw [hslope2, div_div, ← sq, abs_div, abs_of_pos (sq_pos_of_pos hh)]
    exact div_le_div_of_nonneg_right hg_bd (sq_nonneg h)
  have hdist_le : parabolicDist (x + ξ • v + η • w, t) (x, t) ≤ 2 * h := by
    rw [parabolicDist_def, sub_self, abs_zero, Real.sqrt_zero, add_zero]
    rw [show x + ξ • v + η • w - x = ξ • v + η • w by abel]
    calc ‖ξ • v + η • w‖ ≤ ‖ξ • v‖ + ‖η • w‖ := norm_add_le _ _
      _ = ξ + η := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hξ.1.le, Real.norm_of_nonneg hη.1.le,
            hv_norm, hw_norm, mul_one, mul_one]
      _ ≤ 2 * h := by linarith [hξ.2, hη.2]
  have hdiff_bd : |D2u (x + ξ • v + η • w) t w v - D2u x t w v| ≤ H₂ * (2 * h) ^ α := by
    have h1 : |D2u (x + ξ • v + η • w) t w v - D2u x t w v| =
        |(D2u (x + ξ • v + η • w) t - D2u x t) w v| := by simp
    rw [h1]
    have h2 := (D2u (x + ξ • v + η • w) t - D2u x t).le_opNorm₂ w v
    rw [Real.norm_eq_abs, hw_norm, hv_norm, mul_one, mul_one] at h2
    have h3 := hH2_bd (x + ξ • v + η • w, t)
      ⟨hpt_mem ξ η ⟨hξ.1.le, hξ.2.le⟩ ⟨hη.1.le, hη.2.le⟩, htR⟩
      (x, t) ⟨⟨closedBall_subset_closedBall hlt.le hx.1, hx.2⟩, htR⟩
    exact h2.trans (h3.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hdist_le hα₀) hH₂))
  calc |D2u x t w v| = |D2u (x + ξ • v + η • w) t w v -
        (D2u (x + ξ • v + η • w) t w v - D2u x t w v)| := by ring_nf
    _ ≤ |D2u (x + ξ • v + η • w) t w v| +
        |D2u (x + ξ • v + η • w) t w v - D2u x t w v| := abs_sub _ _
    _ ≤ 4 * M₀ / h ^ 2 + H₂ * (2 * h) ^ α := add_le_add hmid_bd hdiff_bd

/-- **Local time-derivative interpolation** on `(closedBall 0 r ∩ K) × [-r², 0]` inside
`(closedBall 0 R ∩ K) × [-R², 0]` with `0 < h ≤ R - r`. -/
theorem interp_time_sup {K : Set (EuclideanSpace ℝ (Fin n))}
    {r R h α M₀ H_t : ℝ} (hr : 0 < r) (hlt : r < R) (hh : 0 < h) (hh_le : h ≤ R - r)
    (hα₀ : 0 ≤ α) (hHt : 0 ≤ H_t)
    {u ut : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hut : ∀ x ∈ closedBall 0 r ∩ K, ∀ s ∈ Icc (-R ^ 2) 0,
      HasDerivWithinAt (u x) (ut x s) (Icc (-R ^ 2) 0) s)
    (hu_bd : ∀ x ∈ closedBall 0 R ∩ K, ∀ t ∈ Icc (-R ^ 2) 0, |u x t| ≤ M₀)
    (hHt_bd : ∀ z₁ ∈ (closedBall 0 R ∩ K) ×ˢ Icc (-R ^ 2) 0,
      ∀ z₂ ∈ (closedBall 0 R ∩ K) ×ˢ Icc (-R ^ 2) 0,
      |ut z₁.1 z₁.2 - ut z₂.1 z₂.2| ≤ H_t * parabolicDist z₁ z₂ ^ α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall 0 r ∩ K)
    {t : ℝ} (ht : t ∈ Icc (-r ^ 2) 0) :
    |ut x t| ≤ 2 * M₀ / h ^ 2 + H_t * h ^ α := by
  have ht_low : -R ^ 2 ≤ t - h ^ 2 := by nlinarith [ht.1]
  have hsub : Icc (t - h ^ 2) t ⊆ Icc (-R ^ 2) 0 := Icc_subset_Icc ht_low ht.2
  have hcont : ContinuousOn (u x) (Icc (t - h ^ 2) t) := fun s hs ↦
    (hut x hx s (hsub hs)).continuousWithinAt.mono hsub
  have hderiv : ∀ s ∈ Ioo (t - h ^ 2) t, HasDerivAt (u x) (ut x s) s := fun s hs ↦
    (hut x hx s (hsub ⟨hs.1.le, hs.2.le⟩)).hasDerivAt
      (Icc_mem_nhds (ht_low.trans_lt hs.1) (hs.2.trans_le ht.2))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (u x) (ut x)
    (by linarith [sq_pos_of_pos hh]) hcont hderiv
  have hξ_bd : |ut x ξ| ≤ 2 * M₀ / h ^ 2 := by
    rw [hslope, show t - (t - h ^ 2) = h ^ 2 by ring, abs_div, abs_of_pos (sq_pos_of_pos hh)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg h)
    have hxR : x ∈ closedBall 0 R ∩ K := ⟨closedBall_subset_closedBall hlt.le hx.1, hx.2⟩
    calc |u x t - u x (t - h ^ 2)| ≤ |u x t| + |u x (t - h ^ 2)| := abs_sub _ _
      _ ≤ M₀ + M₀ := add_le_add (hu_bd x hxR t ⟨by nlinarith [ht.1], ht.2⟩)
          (hu_bd x hxR (t - h ^ 2) ⟨ht_low, by linarith [sq_pos_of_pos hh, ht.2]⟩)
      _ = 2 * M₀ := by ring
  have hdist : parabolicDist (x, ξ) (x, t) ≤ h := by
    rw [parabolicDist_def, sub_self, norm_zero, zero_add]
    have h1 : |ξ - t| ≤ h ^ 2 := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hξ.2)]; linarith [hξ.1]
    exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq hh.le])
  have hdiff : |ut x ξ - ut x t| ≤ H_t * h ^ α := by
    have hxR : x ∈ closedBall 0 R ∩ K := ⟨closedBall_subset_closedBall hlt.le hx.1, hx.2⟩
    have h1 := hHt_bd (x, ξ) ⟨hxR, hsub ⟨hξ.1.le, hξ.2.le⟩⟩
      (x, t) ⟨hxR, ⟨by nlinarith [ht.1], ht.2⟩⟩
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hdist hα₀) hHt)
  calc |ut x t| = |ut x ξ - (ut x ξ - ut x t)| := by ring_nf
    _ ≤ |ut x ξ| + |ut x ξ - ut x t| := abs_sub _ _
    _ ≤ 2 * M₀ / h ^ 2 + H_t * h ^ α := add_le_add hξ_bd hdiff

/-- **Local value Hölder interpolation** on `(closedBall 0 r ∩ K) × [-r², 0]`. -/
theorem interp_val_holder {K : Set (EuclideanSpace ℝ (Fin n))} (hK_conv : Convex ℝ K)
    {r h α M₀ M₁ M_t : ℝ} (hh : 0 < h) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hMt : 0 ≤ M_t)
    {u ut : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Du : EuclideanSpace ℝ (Fin n) → ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hDu_seg : ∀ x ∈ closedBall 0 r ∩ K, ∀ y ∈ closedBall 0 r ∩ K, ∀ t ∈ Icc (-r ^ 2) 0,
      ∀ θ ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ u (x + s • (y - x)) t)
          (Du (x + θ • (y - x)) t (y - x)) (Icc 0 1) θ)
    (hut : ∀ x ∈ closedBall 0 r ∩ K, ∀ s ∈ Icc (-r ^ 2) 0,
      HasDerivWithinAt (u x) (ut x s) (Icc (-r ^ 2) 0) s)
    (hu_bd : ∀ x ∈ closedBall 0 r ∩ K, ∀ t ∈ Icc (-r ^ 2) 0, |u x t| ≤ M₀)
    (hDu_bd : ∀ x ∈ closedBall 0 r ∩ K, ∀ t ∈ Icc (-r ^ 2) 0, ‖Du x t‖ ≤ M₁)
    (hut_bd : ∀ x ∈ closedBall 0 r ∩ K, ∀ t ∈ Icc (-r ^ 2) 0, |ut x t| ≤ M_t)
    {z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ}
    (hz₁ : z₁ ∈ (closedBall 0 r ∩ K) ×ˢ Icc (-r ^ 2) 0)
    (hz₂ : z₂ ∈ (closedBall 0 r ∩ K) ×ˢ Icc (-r ^ 2) 0) :
    |u z₁.1 z₁.2 - u z₂.1 z₂.2| ≤
      (2 * M₀ / h ^ α + M₁ * h ^ (1 - α) + M_t * h ^ (2 - α)) * parabolicDist z₁ z₂ ^ α := by
  let d := parabolicDist z₁ z₂
  have hd_nn : 0 ≤ d := parabolicDist_nonneg z₁ z₂
  by_cases hd_ge : h ≤ d
  · have h1 : |u z₁.1 z₁.2 - u z₂.1 z₂.2| ≤ 2 * M₀ := by
      calc |u z₁.1 z₁.2 - u z₂.1 z₂.2| ≤ |u z₁.1 z₁.2| + |u z₂.1 z₂.2| := abs_sub _ _
        _ ≤ M₀ + M₀ := add_le_add (hu_bd _ hz₁.1 _ hz₁.2) (hu_bd _ hz₂.1 _ hz₂.2)
        _ = 2 * M₀ := by ring
    have hpow : h ^ α ≤ d ^ α := Real.rpow_le_rpow hh.le hd_ge hα₀
    have h2 : 2 * M₀ ≤ 2 * M₀ / h ^ α * d ^ α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hh α)]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have h3 : 2 * M₀ / h ^ α ≤ 2 * M₀ / h ^ α + M₁ * h ^ (1 - α) + M_t * h ^ (2 - α) := by
      linarith [mul_nonneg hM₁ (Real.rpow_nonneg hh.le (1 - α)),
        mul_nonneg hMt (Real.rpow_nonneg hh.le (2 - α))]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hd_nn α)))
  · have hd_lt : d < h := lt_of_not_ge hd_ge
    have hconv_S : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ K) :=
      (convex_closedBall 0 r).inter hK_conv
    have hsp : |u z₁.1 z₁.2 - u z₂.1 z₁.2| ≤ M₁ * ‖z₁.1 - z₂.1‖ := by
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun s ↦ u (z₂.1 + s • (z₁.1 - z₂.1)) z₁.2)
        (fun θ ↦ Du (z₂.1 + θ • (z₁.1 - z₂.1)) z₁.2 (z₁.1 - z₂.1)) zero_lt_one
        (fun θ hθ ↦ (hDu_seg z₂.1 hz₂.1 z₁.1 hz₁.1 z₁.2 hz₁.2 θ hθ).continuousWithinAt)
        (fun θ hθ ↦ (hDu_seg z₂.1 hz₂.1 z₁.1 hz₁.1 z₁.2 hz₁.2 θ
          ⟨hθ.1.le, hθ.2.le⟩).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2))
      rw [sub_zero, div_one, one_smul, zero_smul, add_zero, add_sub_cancel] at hslope
      rw [← hslope]
      have hmid : z₂.1 + ξ • (z₁.1 - z₂.1) ∈ closedBall 0 r ∩ K := by
        have heq : z₂.1 + ξ • (z₁.1 - z₂.1) = (1 - ξ) • z₂.1 + ξ • z₁.1 := by
          rw [smul_sub, sub_smul, one_smul]; abel
        rw [heq]
        exact hconv_S hz₂.1 hz₁.1 (by linarith [hξ.2]) hξ.1.le (by ring)
      have h1 := (Du (z₂.1 + ξ • (z₁.1 - z₂.1)) z₁.2).le_opNorm (z₁.1 - z₂.1)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hDu_bd _ hmid _ hz₁.2) (norm_nonneg _))
    have htm : |u z₂.1 z₁.2 - u z₂.1 z₂.2| ≤ M_t * |z₁.2 - z₂.2| := by
      rcases lt_trichotomy z₁.2 z₂.2 with hlt | heq | hgt
      · have hsub : Icc z₁.2 z₂.2 ⊆ Icc (-r ^ 2) 0 := Icc_subset_Icc hz₁.2.1 hz₂.2.2
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (u z₂.1) (ut z₂.1) hlt
          (fun s hs ↦ (hut z₂.1 hz₂.1 s (hsub hs)).continuousWithinAt.mono hsub)
          (fun s hs ↦ (hut z₂.1 hz₂.1 s (hsub ⟨hs.1.le, hs.2.le⟩)).hasDerivAt
            (Icc_mem_nhds (hz₁.2.1.trans_lt hs.1) (hs.2.trans_le hz₂.2.2)))
        have heq' : u z₂.1 z₂.2 - u z₂.1 z₁.2 = ut z₂.1 ξ * (z₂.2 - z₁.2) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        rw [abs_sub_comm (u z₂.1 z₁.2), heq', abs_mul, abs_sub_comm z₁.2 z₂.2]
        exact mul_le_mul_of_nonneg_right (hut_bd _ hz₂.1 _ (hsub ⟨hξ.1.le, hξ.2.le⟩))
          (abs_nonneg _)
      · rw [heq, sub_self, abs_zero, sub_self, abs_zero, mul_zero]
      · have hsub : Icc z₂.2 z₁.2 ⊆ Icc (-r ^ 2) 0 := Icc_subset_Icc hz₂.2.1 hz₁.2.2
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (u z₂.1) (ut z₂.1) hgt
          (fun s hs ↦ (hut z₂.1 hz₂.1 s (hsub hs)).continuousWithinAt.mono hsub)
          (fun s hs ↦ (hut z₂.1 hz₂.1 s (hsub ⟨hs.1.le, hs.2.le⟩)).hasDerivAt
            (Icc_mem_nhds (hz₂.2.1.trans_lt hs.1) (hs.2.trans_le hz₁.2.2)))
        have heq' : u z₂.1 z₁.2 - u z₂.1 z₂.2 = ut z₂.1 ξ * (z₁.2 - z₂.2) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
        rw [heq', abs_mul]
        exact mul_le_mul_of_nonneg_right (hut_bd _ hz₂.1 _ (hsub ⟨hξ.1.le, hξ.2.le⟩))
          (abs_nonneg _)
    have hx_le : ‖z₁.1 - z₂.1‖ ≤ d := by
      dsimp only [d]; rw [parabolicDist_def]; linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]
    have ht_le : |z₁.2 - z₂.2| ≤ d ^ 2 := by
      have h1 : Real.sqrt |z₁.2 - z₂.2| ≤ d := by
        dsimp only [d]; rw [parabolicDist_def]; linarith [norm_nonneg (z₁.1 - z₂.1)]
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (abs_nonneg _)] at h2
    have hd1 : d ≤ h ^ (1 - α) * d ^ α := by
      by_cases hd0 : d = 0
      · rw [hd0]; positivity
      · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
        calc d = d ^ (1 - α) * d ^ α := by
              rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
          _ ≤ h ^ (1 - α) * d ^ α :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_nn hd_lt.le (by linarith))
                (Real.rpow_nonneg hd_nn α)
    have hd2 : d ^ 2 ≤ h ^ (2 - α) * d ^ α := by
      by_cases hd0 : d = 0
      · rw [hd0, zero_pow two_ne_zero]; positivity
      · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
        calc d ^ 2 = d ^ (2 - α) * d ^ α := by
              rw [← Real.rpow_add hd_pos, sub_add_cancel, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast]
          _ ≤ h ^ (2 - α) * d ^ α :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_nn hd_lt.le (by linarith))
                (Real.rpow_nonneg hd_nn α)
    calc |u z₁.1 z₁.2 - u z₂.1 z₂.2|
        ≤ |u z₁.1 z₁.2 - u z₂.1 z₁.2| + |u z₂.1 z₁.2 - u z₂.1 z₂.2| := by
          rw [show u z₁.1 z₁.2 - u z₂.1 z₂.2 =
            (u z₁.1 z₁.2 - u z₂.1 z₁.2) + (u z₂.1 z₁.2 - u z₂.1 z₂.2) by ring]
          exact abs_add_le _ _
      _ ≤ M₁ * d + M_t * d ^ 2 :=
          add_le_add (hsp.trans (mul_le_mul_of_nonneg_left hx_le hM₁))
            (htm.trans (mul_le_mul_of_nonneg_left ht_le hMt))
      _ ≤ M₁ * (h ^ (1 - α) * d ^ α) + M_t * (h ^ (2 - α) * d ^ α) :=
          add_le_add (mul_le_mul_of_nonneg_left hd1 hM₁) (mul_le_mul_of_nonneg_left hd2 hMt)
      _ ≤ (2 * M₀ / h ^ α + M₁ * h ^ (1 - α) + M_t * h ^ (2 - α)) * d ^ α := by
          have hnn : 0 ≤ 2 * M₀ / h ^ α * d ^ α := by positivity
          linarith

/-- **Local spatial gradient Hölder interpolation** on `(closedBall 0 r ∩ K) × [-r², 0]` inside
`(closedBall 0 R ∩ K) × [-R², 0]` with `0 < h ≤ R - r`. -/
theorem interp_grad_holder {K : Set (EuclideanSpace ℝ (Fin n))} (hK_conv : Convex ℝ K)
    (hK_cone : ∀ x ∈ K, ∀ v ∈ K, ∀ s ≥ (0 : ℝ), x + s • v ∈ K)
    (hK_half : ∀ v : EuclideanSpace ℝ (Fin n), v ∈ K ∨ -v ∈ K)
    {r R h α M₁ M₂ M_t : ℝ} (hr : 0 < r) (hlt : r < R) (hh : 0 < h) (hh_le : h ≤ R - r)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hMt : 0 ≤ M_t)
    {u ut : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Du : EuclideanSpace ℝ (Fin n) → ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {D2u : EuclideanSpace ℝ (Fin n) → ℝ →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hDu_ray : ∀ x ∈ closedBall 0 r ∩ K, ∀ v ∈ K, ‖v‖ ≤ 1 → ∀ t ∈ Icc (-r ^ 2) 0,
      ∀ L ∈ Ioc (0 : ℝ) h, ∀ s ∈ Icc (0 : ℝ) L,
        HasDerivWithinAt (fun τ ↦ u (x + τ • v) t) (Du (x + s • v) t v) (Icc 0 L) s)
    (hD2u_ray : ∀ x ∈ closedBall 0 r ∩ K, ∀ v ∈ K, ‖v‖ ≤ 1 → ∀ t ∈ Icc (-r ^ 2) 0,
      ∀ L ∈ Ioc (0 : ℝ) h, ∀ s ∈ Icc (0 : ℝ) L,
        HasDerivWithinAt (fun τ ↦ Du (x + τ • v) t v) (D2u (x + s • v) t v v) (Icc 0 L) s)
    (hD2u_seg : ∀ x ∈ closedBall 0 r ∩ K, ∀ y ∈ closedBall 0 r ∩ K, ∀ t ∈ Icc (-r ^ 2) 0,
      ∀ w : EuclideanSpace ℝ (Fin n), ∀ θ ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ Du (x + s • (y - x)) t w)
          (D2u (x + θ • (y - x)) t (y - x) w) (Icc 0 1) θ)
    (hut : ∀ x ∈ closedBall 0 R ∩ K, ∀ s ∈ Icc (-R ^ 2) 0,
      HasDerivWithinAt (u x) (ut x s) (Icc (-R ^ 2) 0) s)
    (hDu_bd : ∀ x ∈ closedBall 0 r ∩ K, ∀ t ∈ Icc (-r ^ 2) 0, ‖Du x t‖ ≤ M₁)
    (hD2_bd : ∀ x ∈ closedBall 0 R ∩ K, ∀ t ∈ Icc (-R ^ 2) 0, ‖D2u x t‖ ≤ M₂)
    (hut_bd : ∀ x ∈ closedBall 0 R ∩ K, ∀ t ∈ Icc (-R ^ 2) 0, |ut x t| ≤ M_t)
    {z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ}
    (hz₁ : z₁ ∈ (closedBall 0 r ∩ K) ×ˢ Icc (-r ^ 2) 0)
    (hz₂ : z₂ ∈ (closedBall 0 r ∩ K) ×ˢ Icc (-r ^ 2) 0) :
    ‖Du z₁.1 z₁.2 - Du z₂.1 z₂.2‖ ≤
      (2 * M₁ / h ^ α + (3 * M₂ + 2 * M_t) * h ^ (1 - α)) * parabolicDist z₁ z₂ ^ α := by
  let d := parabolicDist z₁ z₂
  have hd_nn : 0 ≤ d := parabolicDist_nonneg z₁ z₂
  by_cases hd_ge : h ≤ d
  · have h1 : ‖Du z₁.1 z₁.2 - Du z₂.1 z₂.2‖ ≤ 2 * M₁ := by
      calc ‖Du z₁.1 z₁.2 - Du z₂.1 z₂.2‖ ≤ ‖Du z₁.1 z₁.2‖ + ‖Du z₂.1 z₂.2‖ := norm_sub_le _ _
        _ ≤ M₁ + M₁ := add_le_add (hDu_bd _ hz₁.1 _ hz₁.2) (hDu_bd _ hz₂.1 _ hz₂.2)
        _ = 2 * M₁ := by ring
    have hpow : h ^ α ≤ d ^ α := Real.rpow_le_rpow hh.le hd_ge hα₀
    have h2 : 2 * M₁ ≤ 2 * M₁ / h ^ α * d ^ α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hh α)]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have h3 : 2 * M₁ / h ^ α ≤ 2 * M₁ / h ^ α + (3 * M₂ + 2 * M_t) * h ^ (1 - α) := by
      linarith [mul_nonneg (by linarith : 0 ≤ 3 * M₂ + 2 * M_t) (Real.rpow_nonneg hh.le (1 - α))]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hd_nn α)))
  · have hd_lt : d < h := lt_of_not_ge hd_ge
    have hconv_S : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ K) :=
      (convex_closedBall 0 r).inter hK_conv
    have hsp : ‖Du z₁.1 z₁.2 - Du z₂.1 z₁.2‖ ≤ M₂ * ‖z₁.1 - z₂.1‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      rw [_root_.sub_apply, Real.norm_eq_abs]
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun s ↦ Du (z₂.1 + s • (z₁.1 - z₂.1)) z₁.2 w)
        (fun θ ↦ D2u (z₂.1 + θ • (z₁.1 - z₂.1)) z₁.2 (z₁.1 - z₂.1) w) zero_lt_one
        (fun θ hθ ↦ (hD2u_seg z₂.1 hz₂.1 z₁.1 hz₁.1 z₁.2 hz₁.2 w θ hθ).continuousWithinAt)
        (fun θ hθ ↦ (hD2u_seg z₂.1 hz₂.1 z₁.1 hz₁.1 z₁.2 hz₁.2 w θ
          ⟨hθ.1.le, hθ.2.le⟩).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2))
      rw [sub_zero, div_one, one_smul, zero_smul, add_zero, add_sub_cancel] at hslope
      rw [← hslope]
      have hmid : z₂.1 + ξ • (z₁.1 - z₂.1) ∈ closedBall 0 R ∩ K := by
        have hmid_r : z₂.1 + ξ • (z₁.1 - z₂.1) ∈ closedBall 0 r ∩ K := by
          have heq : z₂.1 + ξ • (z₁.1 - z₂.1) = (1 - ξ) • z₂.1 + ξ • z₁.1 := by
            rw [smul_sub, sub_smul, one_smul]; abel
          rw [heq]
          exact hconv_S hz₂.1 hz₁.1 (by linarith [hξ.2]) hξ.1.le (by ring)
        exact ⟨closedBall_subset_closedBall hlt.le hmid_r.1, hmid_r.2⟩
      have h1 := (D2u (z₂.1 + ξ • (z₁.1 - z₂.1)) z₁.2).le_opNorm₂ (z₁.1 - z₂.1) w
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hD2_bd _ hmid _ ⟨by nlinarith [hz₁.2.1], hz₁.2.2⟩)
          (norm_nonneg _)) (norm_nonneg _))
    have htm : ‖Du z₂.1 z₁.2 - Du z₂.1 z₂.2‖ ≤ (2 * M_t + 2 * M₂) * Real.sqrt |z₁.2 - z₂.2| := by
      let τ := Real.sqrt |z₁.2 - z₂.2|
      by_cases hteq : z₁.2 = z₂.2
      · rw [hteq, sub_self, norm_zero, sub_self, abs_zero, Real.sqrt_zero, mul_zero]
      have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hteq))
      have hτ_le_d : τ ≤ d := by
        dsimp only [τ, d]; rw [parabolicDist_def]; linarith [norm_nonneg (z₁.1 - z₂.1)]
      have hτ_le_h : τ ≤ h := hτ_le_d.trans hd_lt.le
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      by_cases hv0 : ‖v‖ = 0
      · simp [norm_eq_zero.mp hv0]
      have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      let w0 := ‖v‖⁻¹ • v
      have hw0_norm : ‖w0‖ = 1 := by
        dsimp only [w0]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      obtain ⟨w, hw_K, hw_norm, hw_abs⟩ :
          ∃ w : EuclideanSpace ℝ (Fin n), w ∈ K ∧ ‖w‖ = 1 ∧
            |(Du z₂.1 z₁.2 - Du z₂.1 z₂.2) v| = ‖v‖ * |(Du z₂.1 z₁.2 - Du z₂.1 z₂.2) w| := by
        rcases hK_half w0 with hwK | hwK
        · refine ⟨w0, hwK, hw0_norm, ?_⟩
          have hv_eq : v = ‖v‖ • w0 := by
            dsimp only [w0]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
          conv_lhs => rw [hv_eq]
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hv_pos]
        · refine ⟨-w0, hwK, by simpa only [norm_neg] using hw0_norm, ?_⟩
          have hv_eq : v = (-‖v‖) • (-w0) := by
            dsimp only [w0]; rw [smul_neg, neg_smul, neg_neg, smul_smul,
              mul_inv_cancel₀ hv_pos.ne', one_smul]
          conv_lhs => rw [hv_eq]
          rw [map_smul, smul_eq_mul, abs_mul, abs_neg, abs_of_pos hv_pos]
      rw [Real.norm_eq_abs, hw_abs]
      suffices hunit : |(Du z₂.1 z₁.2 - Du z₂.1 z₂.2) w| ≤ (2 * M_t + 2 * M₂) * τ by
        calc ‖v‖ * |(Du z₂.1 z₁.2 - Du z₂.1 z₂.2) w|
            ≤ ‖v‖ * ((2 * M_t + 2 * M₂) * τ) := mul_le_mul_of_nonneg_left hunit hv_pos.le
          _ = (2 * M_t + 2 * M₂) * τ * ‖v‖ := by ring
      have hseg : ∀ s ∈ Icc (0 : ℝ) τ, z₂.1 + s • w ∈ closedBall 0 R ∩ K := fun s hs ↦ by
        refine ⟨?_, hK_cone _ hz₂.1.2 w hw_K s hs.1⟩
        rw [mem_closedBall_zero_iff]
        calc ‖z₂.1 + s • w‖ ≤ ‖z₂.1‖ + ‖s • w‖ := norm_add_le _ _
          _ = ‖z₂.1‖ + s := by rw [norm_smul, Real.norm_of_nonneg hs.1, hw_norm, mul_one]
          _ ≤ r + h := add_le_add (mem_closedBall_zero_iff.mp hz₂.1.1) (hs.2.trans hτ_le_h)
          _ ≤ R := by linarith
      let g : ℝ → ℝ := fun s ↦ u (z₂.1 + s • w) z₁.2 - u (z₂.1 + s • w) z₂.2
      have hg_deriv : ∀ s ∈ Icc (0 : ℝ) τ,
          HasDerivWithinAt g ((Du (z₂.1 + s • w) z₁.2 - Du (z₂.1 + s • w) z₂.2) w)
            (Icc 0 τ) s := fun s hs ↦ by
        rw [_root_.sub_apply]
        exact (hDu_ray _ hz₂.1 w hw_K hw_norm.le _ hz₁.2 τ ⟨hτ_pos, hτ_le_h⟩ s hs).sub
          (hDu_ray _ hz₂.1 w hw_K hw_norm.le _ hz₂.2 τ ⟨hτ_pos, hτ_le_h⟩ s hs)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun s ↦ (Du (z₂.1 + s • w) z₁.2 - Du (z₂.1 + s • w) z₂.2) w) hτ_pos
        (fun s hs ↦ (hg_deriv s hs).continuousWithinAt)
        (fun s hs ↦ (hg_deriv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      have hg_val_bd : ∀ s ∈ Icc (0 : ℝ) τ, |g s| ≤ M_t * τ ^ 2 := fun s hs ↦ by
        have hτ2 : τ ^ 2 = |z₁.2 - z₂.2| := Real.sq_sqrt (abs_nonneg _)
        rw [hτ2]
        dsimp only [g]
        have hxR := hseg s hs
        rcases lt_or_gt_of_ne hteq with h12 | h21
        · have hsub : Icc z₁.2 z₂.2 ⊆ Icc (-R ^ 2) 0 :=
            Icc_subset_Icc (by nlinarith [hz₁.2.1]) hz₂.2.2
          obtain ⟨ζ, hζ, hsl⟩ := exists_hasDerivAt_eq_slope (u (z₂.1 + s • w))
            (ut (z₂.1 + s • w)) h12
            (fun a ha ↦ (hut _ hxR a (hsub ha)).continuousWithinAt.mono hsub)
            (fun a ha ↦ (hut _ hxR a (hsub ⟨ha.1.le, ha.2.le⟩)).hasDerivAt
              (Icc_mem_nhds ((by nlinarith [hz₁.2.1] : -R ^ 2 ≤ z₁.2).trans_lt ha.1)
                (ha.2.trans_le hz₂.2.2)))
          have heq' : u (z₂.1 + s • w) z₂.2 - u (z₂.1 + s • w) z₁.2 =
              ut (z₂.1 + s • w) ζ * (z₂.2 - z₁.2) := by
            rw [hsl, div_mul_cancel₀ _ (sub_ne_zero.mpr h12.ne')]
          rw [abs_sub_comm (u _ z₁.2), heq', abs_mul, abs_sub_comm z₁.2 z₂.2]
          exact mul_le_mul_of_nonneg_right (hut_bd _ hxR _ (hsub ⟨hζ.1.le, hζ.2.le⟩))
            (abs_nonneg _)
        · have hsub : Icc z₂.2 z₁.2 ⊆ Icc (-R ^ 2) 0 :=
            Icc_subset_Icc (by nlinarith [hz₂.2.1]) hz₁.2.2
          obtain ⟨ζ, hζ, hsl⟩ := exists_hasDerivAt_eq_slope (u (z₂.1 + s • w))
            (ut (z₂.1 + s • w)) h21
            (fun a ha ↦ (hut _ hxR a (hsub ha)).continuousWithinAt.mono hsub)
            (fun a ha ↦ (hut _ hxR a (hsub ⟨ha.1.le, ha.2.le⟩)).hasDerivAt
              (Icc_mem_nhds ((by nlinarith [hz₂.2.1] : -R ^ 2 ≤ z₂.2).trans_lt ha.1)
                (ha.2.trans_le hz₁.2.2)))
          have heq' : u (z₂.1 + s • w) z₁.2 - u (z₂.1 + s • w) z₂.2 =
              ut (z₂.1 + s • w) ζ * (z₁.2 - z₂.2) := by
            rw [hsl, div_mul_cancel₀ _ (sub_ne_zero.mpr h21.ne')]
          rw [heq', abs_mul]
          exact mul_le_mul_of_nonneg_right (hut_bd _ hxR _ (hsub ⟨hζ.1.le, hζ.2.le⟩))
            (abs_nonneg _)
      have hξ_bd : |(Du (z₂.1 + ξ • w) z₁.2 - Du (z₂.1 + ξ • w) z₂.2) w| ≤ 2 * M_t * τ := by
        rw [hslope, sub_zero, abs_div, abs_of_pos hτ_pos]
        calc |g τ - g 0| / τ ≤ (|g τ| + |g 0|) / τ :=
              div_le_div_of_nonneg_right (abs_sub _ _) hτ_pos.le
          _ ≤ (M_t * τ ^ 2 + M_t * τ ^ 2) / τ :=
              div_le_div_of_nonneg_right
                (add_le_add (hg_val_bd τ ⟨hτ_pos.le, le_rfl⟩)
                  (hg_val_bd 0 ⟨le_rfl, hτ_pos.le⟩)) hτ_pos.le
          _ = 2 * M_t * τ := by field_simp [hτ_pos.ne']; ring
      have hd_deriv : ∀ s ∈ Icc (0 : ℝ) ξ,
          HasDerivWithinAt (fun a ↦ (Du (z₂.1 + a • w) z₁.2 - Du (z₂.1 + a • w) z₂.2) w)
            ((D2u (z₂.1 + s • w) z₁.2 - D2u (z₂.1 + s • w) z₂.2) w w) (Icc 0 ξ) s :=
        fun s hs ↦ by
          have h1 := (hD2u_ray _ hz₂.1 w hw_K hw_norm.le _ hz₁.2 τ ⟨hτ_pos, hτ_le_h⟩ s
            ⟨hs.1, hs.2.trans hξ.2.le⟩).mono (Icc_subset_Icc_right hξ.2.le)
          have h2 := (hD2u_ray _ hz₂.1 w hw_K hw_norm.le _ hz₂.2 τ ⟨hτ_pos, hτ_le_h⟩ s
            ⟨hs.1, hs.2.trans hξ.2.le⟩).mono (Icc_subset_Icc_right hξ.2.le)
          have hsub : (fun a : ℝ ↦ (Du (z₂.1 + a • w) z₁.2 - Du (z₂.1 + a • w) z₂.2) w) =
              fun a : ℝ ↦ Du (z₂.1 + a • w) z₁.2 w - Du (z₂.1 + a • w) z₂.2 w := by
            funext a; exact _root_.sub_apply _ _ _
          rw [hsub, _root_.sub_apply, _root_.sub_apply]
          exact h1.sub h2
      obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope
        (fun a ↦ (Du (z₂.1 + a • w) z₁.2 - Du (z₂.1 + a • w) z₂.2) w)
        (fun s ↦ (D2u (z₂.1 + s • w) z₁.2 - D2u (z₂.1 + s • w) z₂.2) w w) hξ.1
        (fun s hs ↦ (hd_deriv s hs).continuousWithinAt)
        (fun s hs ↦ (hd_deriv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      rw [sub_zero, zero_smul, add_zero] at hslope2
      have hdiff_bd : |(Du (z₂.1 + ξ • w) z₁.2 - Du (z₂.1 + ξ • w) z₂.2) w -
          (Du z₂.1 z₁.2 - Du z₂.1 z₂.2) w| ≤ 2 * M₂ * τ := by
        have heq' : (Du (z₂.1 + ξ • w) z₁.2 - Du (z₂.1 + ξ • w) z₂.2) w -
            (Du z₂.1 z₁.2 - Du z₂.1 z₂.2) w =
            (D2u (z₂.1 + η • w) z₁.2 - D2u (z₂.1 + η • w) z₂.2) w w * ξ := by
          rw [hslope2, div_mul_cancel₀ _ hξ.1.ne']
        rw [heq', abs_mul, abs_of_pos hξ.1]
        have hD2_pt : |(D2u (z₂.1 + η • w) z₁.2 - D2u (z₂.1 + η • w) z₂.2) w w| ≤ 2 * M₂ := by
          have h1 := (D2u (z₂.1 + η • w) z₁.2 - D2u (z₂.1 + η • w) z₂.2).le_opNorm₂ w w
          rw [Real.norm_eq_abs, hw_norm, mul_one, mul_one] at h1
          have hη_mem := hseg η ⟨hη.1.le, hη.2.le.trans hξ.2.le⟩
          calc |(D2u (z₂.1 + η • w) z₁.2 - D2u (z₂.1 + η • w) z₂.2) w w|
              ≤ ‖D2u (z₂.1 + η • w) z₁.2‖ + ‖D2u (z₂.1 + η • w) z₂.2‖ :=
                h1.trans (norm_sub_le _ _)
            _ ≤ M₂ + M₂ := add_le_add
                (hD2_bd _ hη_mem _ ⟨by nlinarith [hz₁.2.1], hz₁.2.2⟩)
                (hD2_bd _ hη_mem _ ⟨by nlinarith [hz₂.2.1], hz₂.2.2⟩)
            _ = 2 * M₂ := by ring
        exact mul_le_mul hD2_pt hξ.2.le hξ.1.le (by positivity)
      calc |(Du z₂.1 z₁.2 - Du z₂.1 z₂.2) w|
          = |(Du (z₂.1 + ξ • w) z₁.2 - Du (z₂.1 + ξ • w) z₂.2) w -
              ((Du (z₂.1 + ξ • w) z₁.2 - Du (z₂.1 + ξ • w) z₂.2) w -
                (Du z₂.1 z₁.2 - Du z₂.1 z₂.2) w)| := by ring_nf
        _ ≤ |(Du (z₂.1 + ξ • w) z₁.2 - Du (z₂.1 + ξ • w) z₂.2) w| +
            |(Du (z₂.1 + ξ • w) z₁.2 - Du (z₂.1 + ξ • w) z₂.2) w -
              (Du z₂.1 z₁.2 - Du z₂.1 z₂.2) w| := abs_sub _ _
        _ ≤ (2 * M_t + 2 * M₂) * τ := by linarith
    have hx_le : ‖z₁.1 - z₂.1‖ ≤ d := by
      dsimp only [d]; rw [parabolicDist_def]; linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]
    have ht_le : Real.sqrt |z₁.2 - z₂.2| ≤ d := by
      dsimp only [d]; rw [parabolicDist_def]; linarith [norm_nonneg (z₁.1 - z₂.1)]
    have hd1 : d ≤ h ^ (1 - α) * d ^ α := by
      by_cases hd0 : d = 0
      · rw [hd0]; positivity
      · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
        calc d = d ^ (1 - α) * d ^ α := by
              rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
          _ ≤ h ^ (1 - α) * d ^ α :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_nn hd_lt.le (by linarith))
                (Real.rpow_nonneg hd_nn α)
    calc ‖Du z₁.1 z₁.2 - Du z₂.1 z₂.2‖
        ≤ ‖Du z₁.1 z₁.2 - Du z₂.1 z₁.2‖ + ‖Du z₂.1 z₁.2 - Du z₂.1 z₂.2‖ := by
          rw [show Du z₁.1 z₁.2 - Du z₂.1 z₂.2 =
            (Du z₁.1 z₁.2 - Du z₂.1 z₁.2) + (Du z₂.1 z₁.2 - Du z₂.1 z₂.2) by abel]
          exact norm_add_le _ _
      _ ≤ M₂ * d + (2 * M_t + 2 * M₂) * d :=
          add_le_add (hsp.trans (mul_le_mul_of_nonneg_left hx_le hM₂))
            (htm.trans (mul_le_mul_of_nonneg_left ht_le (by positivity)))
      _ = (3 * M₂ + 2 * M_t) * d := by ring
      _ ≤ (3 * M₂ + 2 * M_t) * (h ^ (1 - α) * d ^ α) :=
          mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ ≤ (2 * M₁ / h ^ α + (3 * M₂ + 2 * M_t) * h ^ (1 - α)) * d ^ α := by
          have hnn : 0 ≤ 2 * M₁ / h ^ α * d ^ α := by positivity
          linarith

end Interpolation

section SlabHelpers

variable {n : ℕ}

/-- Helper: parabolic `α`-Hölder bound on a whole slab `ℝⁿ × [-1, 0]` for a function vanishing
outside `Q_ρ = closedBall 0 ρ × [-ρ², 0]` (`ρ = (r + R) / 2`), from its sup norm and `α`-Hölder
seminorm on `Q_R = closedBall 0 R × [-R², 0]`. -/
lemma holder_slab_of_support_cyl {α r R M_g H_g : ℝ}
    (hα₀ : 0 ≤ α) (hr : 0 < r) (hlt : r < R) (hM : 0 ≤ M_g) (hH : 0 ≤ H_g)
    {g : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0 → ℝ}
    (hsupp : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0,
      ((r + R) / 2 ≤ ‖p.1.space‖ ∨ p.1.time ≤ -((r + R) / 2) ^ 2) → g p = 0)
    (hbd : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0,
      ‖p.1.space‖ ≤ R → -R ^ 2 ≤ p.1.time → |g p| ≤ M_g)
    (hhold : ∀ p q : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0,
      ‖p.1.space‖ ≤ R → -R ^ 2 ≤ p.1.time →
      ‖q.1.space‖ ≤ R → -R ^ 2 ≤ q.1.time →
      |g p - g q| ≤ H_g * dist p q ^ α)
    (p q : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) :
    |g p - g q| ≤ (H_g + M_g * (2 / (R - r)) ^ α) * dist p q ^ α := by
  let ρ : ℝ := (r + R) / 2
  have hRr : 0 < R - r := sub_pos.mpr hlt
  have hgap : ∀ a b : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0,
      ‖a.1.space‖ < ρ → -ρ ^ 2 < a.1.time →
      (R < ‖b.1.space‖ ∨ b.1.time < -R ^ 2) →
      (R - r) / 2 ≤ dist a b := fun a b ha_x ha_t hb ↦ by
    rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, dist_eq_norm]
    rcases hb with hbx | hbt
    · have h1 : (R - r) / 2 ≤ ‖a.1.space - b.1.space‖ := by
        have htri := norm_sub_norm_le b.1.space a.1.space
        rw [norm_sub_rev] at htri
        dsimp only [ρ] at ha_x; linarith
      linarith [Real.sqrt_nonneg |a.1.time - b.1.time|]
    · have h1 : ((R - r) / 2) ^ 2 ≤ |a.1.time - b.1.time| := by
        have hpos : 0 < a.1.time - b.1.time := by dsimp only [ρ] at ha_t; nlinarith
        rw [abs_of_pos hpos]; dsimp only [ρ] at ha_t; nlinarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by linarith)] at h2
      linarith [norm_nonneg (a.1.space - b.1.space)]
  by_cases hpR : ‖p.1.space‖ ≤ R ∧ -R ^ 2 ≤ p.1.time
  · by_cases hqR : ‖q.1.space‖ ≤ R ∧ -R ^ 2 ≤ q.1.time
    · exact (hhold p q hpR.1 hpR.2 hqR.1 hqR.2).trans
        (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hM (Real.rpow_nonneg
          (by positivity : (0 : ℝ) ≤ 2 / (R - r)) α)]) (Real.rpow_nonneg dist_nonneg α))
    · have hq0 : g q = 0 := hsupp q (by
        rcases not_and_or.mp hqR with hx | ht
        · exact Or.inl (by linarith [lt_of_not_ge hx])
        · exact Or.inr (by nlinarith [lt_of_not_ge ht]))
      rw [hq0, sub_zero]
      by_cases hpρ : ‖p.1.space‖ < ρ ∧ -ρ ^ 2 < p.1.time
      · have hd := hgap p q hpρ.1 hpρ.2 (by
          rcases not_and_or.mp hqR with hx | ht
          · exact Or.inl (lt_of_not_ge hx)
          · exact Or.inr (lt_of_not_ge ht))
        have h1 : (1 : ℝ) ≤ (2 / (R - r)) ^ α * dist p q ^ α := by
          rw [← Real.mul_rpow (by positivity) dist_nonneg]
          refine Real.one_le_rpow ?_ hα₀
          rw [div_mul_eq_mul_div, one_le_div hRr]; linarith
        calc |g p| ≤ M_g := hbd p hpR.1 hpR.2
          _ ≤ M_g * ((2 / (R - r)) ^ α * dist p q ^ α) :=
              le_mul_of_one_le_right hM h1
          _ ≤ (H_g + M_g * (2 / (R - r)) ^ α) * dist p q ^ α := by
              nlinarith [Real.rpow_nonneg (dist_nonneg (x := p) (y := q)) α]
      · have hp0 : g p = 0 := hsupp p (by
          rcases not_and_or.mp hpρ with hx | ht
          · exact Or.inl (le_of_not_gt hx)
          · exact Or.inr (le_of_not_gt ht))
        rw [hp0, abs_zero]; positivity
  · have hp0 : g p = 0 := hsupp p (by
      rcases not_and_or.mp hpR with hx | ht
      · exact Or.inl (by linarith [lt_of_not_ge hx])
      · exact Or.inr (by nlinarith [lt_of_not_ge ht]))
    rw [hp0, zero_sub, abs_neg]
    by_cases hqρ : ‖q.1.space‖ < ρ ∧ -ρ ^ 2 < q.1.time
    · have hqR : ‖q.1.space‖ ≤ R ∧ -R ^ 2 ≤ q.1.time :=
        ⟨by dsimp only [ρ] at hqρ; linarith, by dsimp only [ρ] at hqρ; nlinarith⟩
      have hd := hgap q p hqρ.1 hqρ.2 (by
        rcases not_and_or.mp hpR with hx | ht
        · exact Or.inl (lt_of_not_ge hx)
        · exact Or.inr (lt_of_not_ge ht))
      rw [dist_comm] at hd
      have h1 : (1 : ℝ) ≤ (2 / (R - r)) ^ α * dist p q ^ α := by
        rw [← Real.mul_rpow (by positivity) dist_nonneg]
        refine Real.one_le_rpow ?_ hα₀
        rw [div_mul_eq_mul_div, one_le_div hRr]; linarith
      calc |g q| ≤ M_g := hbd q hqR.1 hqR.2
        _ ≤ M_g * ((2 / (R - r)) ^ α * dist p q ^ α) :=
            le_mul_of_one_le_right hM h1
        _ ≤ (H_g + M_g * (2 / (R - r)) ^ α) * dist p q ^ α := by
            nlinarith [Real.rpow_nonneg (dist_nonneg (x := p) (y := q)) α]
    · have hq0 : g q = 0 := hsupp q (by
        rcases not_and_or.mp hqρ with hx | ht
        · exact Or.inl (le_of_not_gt hx)
        · exact Or.inr (le_of_not_gt ht))
      rw [hq0, abs_zero]; positivity

/-- Product parabolic `α`-Hölder estimate on a set `S`: if `|f| ≤ M_f`, `[f]_α ≤ H_f`, `|g| ≤ M_g`,
`[g]_α ≤ H_g`, then `[f * g]_α ≤ M_f * H_g + H_f * M_g`. -/
lemma abs_mul_sub_mul_le {X : Type*} {f g : X → ℝ} {d : X → X → ℝ} {M_f H_f M_g H_g : ℝ}
    {x y : X} (hf_bd : |f x| ≤ M_f) (hg_bd : |g y| ≤ M_g)
    (hf_h : |f x - f y| ≤ H_f * d x y) (hg_h : |g x - g y| ≤ H_g * d x y)
    (hMf : 0 ≤ M_f) :
    |f x * g x - f y * g y| ≤ (M_f * H_g + H_f * M_g) * d x y := by
  have heq : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [heq]
  calc |f x * (g x - g y) + (f x - f y) * g y|
      ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
    _ ≤ M_f * (H_g * d x y) + (H_f * d x y) * M_g :=
        add_le_add (mul_le_mul hf_bd hg_h (abs_nonneg _) hMf)
          (mul_le_mul hf_h hg_bd (abs_nonneg _) (by
            have h0 : 0 ≤ |f x - f y| := abs_nonneg _
            linarith))
    _ = (M_f * H_g + H_f * M_g) * d x y := by ring


end SlabHelpers

end TauCeti.PDE
