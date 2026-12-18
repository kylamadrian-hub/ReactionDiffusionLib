module

public import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryCutoff

/-!
# Boundary $C^{2,\theta}$ Schauder Lift in Conormal Coordinates

This module upgrades the even-reflected weak screened Neumann solution across a flattened
$C^{2,\theta}$ boundary patch to a global `C2HolderSpace` function with a uniform linear
$C^{2,\theta}$ norm bound in `spatialHolderNorm θ D.interiorSet g`.

## Main declarations

* `TauCeti.PDE.ConormalChart.exists_boundary_c2Holder_lift`
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology TopologicalSpace Filter TauCeti
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal
open scoped BoundedContinuousFunction

namespace TauCeti.PDE

section BoundaryLiftMain

/-- Packages the five right-hand-side terms of the boundary cut-off elliptic equation into a single
global `HolderSpace` element `H_hs` supported inside `ball 0 (3 / 8 * χ.radius)`, with a uniform
linear norm bound in `Mg`. -/
private lemma boundary_rhs_holderSpace {m : ℕ} {θ lam γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {z : EuclideanSpace ℝ (Fin (m + 1))}
    (χ : ConormalChart m θ Ω z) (hθ0 : 0 < θ) (hlam : 0 < lam)
    {η ζ₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {Mη Mζ₀ Md C_g C_S C_uH Mg : ℝ} {Kη Kζ₀ Kd : ℝ≥0}
    (hMη_nn : 0 ≤ Mη) (hMζ₀_nn : 0 ≤ Mζ₀) (hMd_nn : 0 ≤ Md)
    (hCg_nn : 0 ≤ C_g) (hC_S_nn : 0 ≤ C_S) (hC_uH_nn : 0 ≤ C_uH) (hMg_nn : 0 ≤ Mg)
    (hMη_bd : ∀ y, |η y| ≤ Mη) (hKη : HolderWith Kη θ.toNNReal η)
    (hη_zero_out : ∀ y ∉ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
      (3 / 4 * (3 / 8 * χ.radius)), η y = 0)
    (hMζ₀_bd : ∀ y, |ζ₀ y| ≤ Mζ₀) (hKζ₀ : HolderWith Kζ₀ θ.toNNReal ζ₀)
    (hζ₀_one : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
      (3 / 4 * (3 / 8 * χ.radius)), ζ₀ y = 1)
    (hζ₀_zero6 : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8 * χ.radius),
      ζ₀ y = 0)
    {c2_hs : HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ}
    {c3_hs c4_hs c5_hs : Fin (m + 1) → Fin (m + 1) →
      HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ}
    (hc2_eq : ∀ y, c2_hs y = η y * (γ - lam * χ.reflectedJacobian y))
    (hc2_zero6 : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8 * χ.radius),
      c2_hs y = 0)
    (hc3_eq : ∀ i j y, c3_hs i j y =
      fderiv ℝ η y (EuclideanSpace.single i 1) * χ.reflectedPrincipal y i j)
    (hc3_zero6 : ∀ i j, ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8 * χ.radius),
      c3_hs i j y = 0)
    (hc4_eq : ∀ i j y, c4_hs i j y =
      fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        χ.reflectedPrincipal y i j)
    (hc4_zero6 : ∀ i j, ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8 * χ.radius),
      c4_hs i j y = 0)
    {d p_pos p_neg : Fin (m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hd_def : ∀ i j y, d i j y = if 0 ≤ verticalCoord y then p_pos i j y else p_neg i j y)
    (hd_bd : ∀ i j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius,
      |p_pos i j y| ≤ Md ∧ |p_neg i j y| ≤ Md ∧ |d i j y| ≤ Md)
    (hp_pos_hold : ∀ i j, HolderOnWith Kd θ.toNNReal (p_pos i j)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius))
    (hp_neg_hold : ∀ i j, HolderOnWith Kd θ.toNNReal (p_neg i j)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius))
    (hc5_eq : ∀ i j, j ≠ Fin.last m → ∀ y, c5_hs i j y = η y * d i j y)
    (hc5_zero6 : ∀ i j, ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8 * χ.radius),
      c5_hs i j y = 0)
    {g u_rep : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg_bd6 : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8 * χ.radius),
      |χ.reflectedJacobian y * χ.reflectedForcing g y| ≤ C_g * Mg)
    (hg_hold6 : HolderOnWith (C_g * Mg).toNNReal θ.toNNReal
      (fun y ↦ χ.reflectedJacobian y * χ.reflectedForcing g y)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8 * χ.radius)))
    (hu_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8 * χ.radius),
      |u_rep y| ≤ Mg / lam)
    (hu_hold : HolderOnWith (C_uH * Mg).toNNReal θ.toNNReal u_rep
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8 * χ.radius)))
    (hdu_bd : ∀ j : Fin (m + 1),
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8 * χ.radius),
        |fderiv ℝ u_rep y (EuclideanSpace.single j 1)| ≤ C_S * Mg)
    (hdu_hold : ∀ j : Fin (m + 1), HolderOnWith (C_S * Mg).toNNReal θ.toNNReal
      (fun y ↦ fderiv ℝ u_rep y (EuclideanSpace.single j 1))
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8 * χ.radius)))
    (hu_norm_zero : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8 * χ.radius),
      verticalCoord y = 0 → fderiv ℝ u_rep y (EuclideanSpace.single (Fin.last m) 1) = 0) :
    let C_Q : ℝ := (Mη + (Kη : ℝ)) * C_S + Mη * C_S
    let C_5_last : ℝ :=
      (Mζ₀ + (Kζ₀ : ℝ)) * (Md * C_Q) + Mζ₀ * ((Kd : ℝ) * C_Q + 2 * Md * C_Q)
    let C_5_ent : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j ↦
      if j = Fin.last m then C_5_last else 3 * ‖c5_hs i j‖ * C_S
    let C_H : ℝ :=
      ((Mη + (Kη : ℝ)) + Mη) * C_g +
      (2 * ‖c2_hs‖ * lam⁻¹ + ‖c2_hs‖ * C_uH) +
      2 * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), 3 * ‖c3_hs i j‖ * C_S) +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (2 * ‖c4_hs i j‖ * lam⁻¹ + ‖c4_hs i j‖ * C_uH)) +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), C_5_ent i j)
    ∃ H_hs : HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
      (∀ y, H_hs y =
        η y * (χ.reflectedJacobian y * χ.reflectedForcing g y) +
        η y * (γ - lam * χ.reflectedJacobian y) * u_rep y -
        2 * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          χ.reflectedPrincipal y i j * fderiv ℝ η y (EuclideanSpace.single i 1) *
            fderiv ℝ u_rep y (EuclideanSpace.single j 1)) -
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          χ.reflectedPrincipal y i j *
            fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
          u_rep y +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          d i j y * (η y * fderiv ℝ u_rep y (EuclideanSpace.single j 1)))) ∧
      ‖H_hs‖ ≤ C_H * Mg ∧
      (∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8 * χ.radius) →
        H_hs y = 0) := by
  intro C_Q C_5_last C_5_ent C_H
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let θnn : ℝ≥0 := θ.toNNReal
  have hθnn0 : (0 : ℝ≥0) < θnn := Real.toNNReal_pos.mpr hθ0
  let r₆ : ℝ := 3 / 8 * χ.radius
  have hr₆ : 0 < r₆ := by dsimp only [r₆]; linarith [χ.radius_pos]
  have hsub_34 : closedBall (0 : E) (3 / 4 * r₆) ⊆ ball (0 : E) r₆ :=
    closedBall_subset_ball (by linarith)
  have hB₆_sub_rad : ball (0 : E) r₆ ⊆ ball (0 : E) χ.radius :=
    ball_subset_ball (by dsimp only [r₆]; linarith [χ.radius_pos])
  have hη_zero6 : ∀ y ∉ ball (0 : E) r₆, η y = 0 := fun y hy ↦
    hη_zero_out y fun hm ↦ hy (hsub_34 hm)
  have hC_Q_nn : 0 ≤ C_Q := add_nonneg
    (mul_nonneg (add_nonneg hMη_nn Kη.coe_nonneg) hC_S_nn) (mul_nonneg hMη_nn hC_S_nn)
  obtain ⟨H_1, hH1_eq, hH1_norm0⟩ := holderSpace_mul_of_eq_zero hθnn0 hMη_nn
    (mul_nonneg hCg_nn hMg_nn) hMη_bd hKη hη_zero6 hg_bd6 hg_hold6
  have hH1_norm : ‖H_1‖ ≤ ((Mη + (Kη : ℝ)) + Mη) * C_g * Mg :=
    hH1_norm0.trans (by rw [Real.coe_toNNReal _ (mul_nonneg hCg_nn hMg_nn)]; linarith)
  obtain ⟨H_2, hH2_eq, hH2_norm0⟩ := holderSpace_mul_of_eq_zero hθnn0 (norm_nonneg c2_hs)
    (div_nonneg hMg_nn hlam.le)
    (fun y ↦ by simpa only [Real.norm_eq_abs] using c2_hs.norm_apply_le y)
    c2_hs.holderWith_nnnorm hc2_zero6 hu_bd hu_hold
  have hH2_norm : ‖H_2‖ ≤ (2 * ‖c2_hs‖ * lam⁻¹ + ‖c2_hs‖ * C_uH) * Mg :=
    hH2_norm0.trans (by
      rw [Real.coe_toNNReal _ (mul_nonneg hC_uH_nn hMg_nn), coe_nnNorm, div_eq_inv_mul]
      linarith [show (‖c2_hs‖ + ‖c2_hs‖) * (lam⁻¹ * Mg) + ‖c2_hs‖ * (C_uH * Mg) =
        (2 * ‖c2_hs‖ * lam⁻¹ + ‖c2_hs‖ * C_uH) * Mg by ring])
  have hH3_ex : ∀ i j : Fin (m + 1),
      ∃ H3 : HolderSpace θnn E ℝ,
        (∀ y, H3 y = χ.reflectedPrincipal y i j * fderiv ℝ η y (EuclideanSpace.single i 1) *
          fderiv ℝ u_rep y (EuclideanSpace.single j 1)) ∧
        ‖H3‖ ≤ 3 * ‖c3_hs i j‖ * C_S * Mg := by
    intro i j
    obtain ⟨H3, hH3_eq, hH3_norm0⟩ :=
      holderSpace_mul_of_eq_zero hθnn0 (norm_nonneg (c3_hs i j))
        (mul_nonneg hC_S_nn hMg_nn)
        (fun y ↦ by simpa only [Real.norm_eq_abs] using (c3_hs i j).norm_apply_le y)
        (c3_hs i j).holderWith_nnnorm (hc3_zero6 i j) (hdu_bd j) (hdu_hold j)
    refine ⟨H3, fun y ↦ by rw [hH3_eq y, hc3_eq i j y]; ring, hH3_norm0.trans ?_⟩
    rw [Real.coe_toNNReal _ (mul_nonneg hC_S_nn hMg_nn), coe_nnNorm]; linarith
  choose H_3 hH3_eq hH3_norm using hH3_ex
  have hH4_ex : ∀ i j : Fin (m + 1),
      ∃ H4 : HolderSpace θnn E ℝ,
        (∀ y, H4 y = χ.reflectedPrincipal y i j *
          fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          u_rep y) ∧
        ‖H4‖ ≤ (2 * ‖c4_hs i j‖ * lam⁻¹ + ‖c4_hs i j‖ * C_uH) * Mg := by
    intro i j
    obtain ⟨H4, hH4_eq, hH4_norm0⟩ :=
      holderSpace_mul_of_eq_zero hθnn0 (norm_nonneg (c4_hs i j))
        (div_nonneg hMg_nn hlam.le)
        (fun y ↦ by simpa only [Real.norm_eq_abs] using (c4_hs i j).norm_apply_le y)
        (c4_hs i j).holderWith_nnnorm (hc4_zero6 i j) hu_bd hu_hold
    refine ⟨H4, fun y ↦ by rw [hH4_eq y, hc4_eq i j y]; ring, hH4_norm0.trans ?_⟩
    rw [Real.coe_toNNReal _ (mul_nonneg hC_uH_nn hMg_nn), coe_nnNorm, div_eq_inv_mul]
    have hEq :
        (‖c4_hs i j‖ + ‖c4_hs i j‖) * (lam⁻¹ * Mg) + ‖c4_hs i j‖ * (C_uH * Mg) =
        (2 * ‖c4_hs i j‖ * lam⁻¹ + ‖c4_hs i j‖ * C_uH) * Mg := by ring
    linarith
  choose H_4 hH4_eq hH4_norm using hH4_ex
  obtain ⟨Q_hs, hQ_eq, hQ_norm0⟩ := holderSpace_mul_of_eq_zero hθnn0 hMη_nn
    (mul_nonneg hC_S_nn hMg_nn) hMη_bd hKη hη_zero6 (hdu_bd (Fin.last m)) (hdu_hold (Fin.last m))
  have hQ_norm : ‖Q_hs‖ ≤ C_Q * Mg :=
    hQ_norm0.trans (by
      rw [Real.coe_toNNReal _ (mul_nonneg hC_S_nn hMg_nn)]; dsimp only [C_Q]; linarith)
  have hH5_ex : ∀ i j : Fin (m + 1),
      ∃ H5 : HolderSpace θnn E ℝ,
        (∀ y, H5 y = d i j y * (η y * fderiv ℝ u_rep y (EuclideanSpace.single j 1))) ∧
        ‖H5‖ ≤ C_5_ent i j * Mg := by
    intro i j
    by_cases hj : j = Fin.last m
    · subst hj
      have hq_bd : ∀ y ∈ ball (0 : E) r₆, |Q_hs y| ≤ C_Q * Mg := fun y _ ↦
        (Real.norm_eq_abs _ ▸ Q_hs.norm_apply_le y).trans hQ_norm
      have hq_hold : HolderOnWith (C_Q * Mg).toNNReal θnn (Q_hs : E → ℝ) (ball (0 : E) r₆) :=
        fun x _ y _ ↦ (Q_hs.holderWith_nnnorm x y).trans (mul_le_mul_of_nonneg_right
          (ENNReal.coe_le_coe.mpr (by
            rw [← NNReal.coe_le_coe, coe_nnNorm,
              Real.coe_toNNReal _ (mul_nonneg hC_Q_nn hMg_nn)]
            exact hQ_norm)) bot_le)
      have hq_zero : ∀ y ∈ ball (0 : E) r₆, verticalCoord y = 0 → Q_hs y = 0 := by
        intro y hy hy0
        rw [hQ_eq y, hu_norm_zero y hy hy0, mul_zero]
      have hpw_hold := PaperLib.PDE.holderOnWith_piecewise_mul_of_zero_hyperplane hMd_nn
        (mul_nonneg hC_Q_nn hMg_nn)
        (fun y hy ↦ (hd_bd i (Fin.last m) y (hB₆_sub_rad hy)).1)
        (fun y hy ↦ (hd_bd i (Fin.last m) y (hB₆_sub_rad hy)).2.1)
        ((hp_pos_hold i (Fin.last m)).mono hB₆_sub_rad)
        ((hp_neg_hold i (Fin.last m)).mono hB₆_sub_rad) hq_bd hq_hold hq_zero
      have hpw_bd : ∀ y ∈ ball (0 : E) r₆,
          |(if 0 ≤ verticalCoord y then p_pos i (Fin.last m) y else p_neg i (Fin.last m) y) *
            Q_hs y| ≤ Md * (C_Q * Mg) := fun y hy ↦ by
        rw [abs_mul, ← hd_def i (Fin.last m) y]
        exact mul_le_mul (hd_bd i (Fin.last m) y (hB₆_sub_rad hy)).2.2 (hq_bd y hy)
          (abs_nonneg _) hMd_nn
      obtain ⟨H5, hH5_eq0, hH5_norm0⟩ := holderSpace_mul_of_eq_zero hθnn0 hMζ₀_nn
        (mul_nonneg hMd_nn (mul_nonneg hC_Q_nn hMg_nn)) hMζ₀_bd hKζ₀ hζ₀_zero6
        hpw_bd hpw_hold
      refine ⟨H5, fun y ↦ ?_, ?_⟩
      · rw [hH5_eq0 y, ← hd_def i (Fin.last m) y, hQ_eq y]
        by_cases hyK : y ∈ closedBall (0 : E) (3 / 4 * r₆)
        · rw [hζ₀_one y hyK, one_mul]
        · rw [hη_zero_out y hyK]; ring
      · have hC5_eq : C_5_ent i (Fin.last m) = C_5_last := by simp [C_5_ent]
        rw [hC5_eq]
        refine hH5_norm0.trans ?_
        have hsum_nn : 0 ≤ (Kd : ℝ) * (C_Q * Mg) + 2 * Md * ((C_Q * Mg).toNNReal : ℝ) :=
          add_nonneg (mul_nonneg Kd.coe_nonneg (mul_nonneg hC_Q_nn hMg_nn))
            (mul_nonneg (mul_nonneg (by norm_num) hMd_nn) (NNReal.coe_nonneg _))
        rw [Real.coe_toNNReal _ hsum_nn, Real.coe_toNNReal _ (mul_nonneg hC_Q_nn hMg_nn)]
        dsimp only [C_5_last]; linarith
    · obtain ⟨H5, hH5_eq0, hH5_norm0⟩ := holderSpace_mul_of_eq_zero hθnn0
        (norm_nonneg (c5_hs i j)) (mul_nonneg hC_S_nn hMg_nn)
        (fun y ↦ by simpa only [Real.norm_eq_abs] using (c5_hs i j).norm_apply_le y)
        (c5_hs i j).holderWith_nnnorm (hc5_zero6 i j) (hdu_bd j) (hdu_hold j)
      refine ⟨H5, fun y ↦ by rw [hH5_eq0 y, hc5_eq i j hj y]; ring, ?_⟩
      have hC5_eq : C_5_ent i j = 3 * ‖c5_hs i j‖ * C_S := by simp [C_5_ent, hj]
      rw [hC5_eq]
      refine hH5_norm0.trans ?_
      rw [Real.coe_toNNReal _ (mul_nonneg hC_S_nn hMg_nn), coe_nnNorm]; linarith
  choose H_5 hH5_eq hH5_norm using hH5_ex
  let H_hs : HolderSpace θnn E ℝ :=
    H_1 + H_2 - (2 : ℝ) • (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), H_3 i j) -
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), H_4 i j) +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), H_5 i j)
  have hH_apply : ∀ y, H_hs y =
      η y * (χ.reflectedJacobian y * χ.reflectedForcing g y) +
      η y * (γ - lam * χ.reflectedJacobian y) * u_rep y -
      2 * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        χ.reflectedPrincipal y i j * fderiv ℝ η y (EuclideanSpace.single i 1) *
          fderiv ℝ u_rep y (EuclideanSpace.single j 1)) -
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        χ.reflectedPrincipal y i j *
          fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
        u_rep y +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        d i j y * (η y * fderiv ℝ u_rep y (EuclideanSpace.single j 1))) := fun y ↦ by
    simp only [H_hs, HolderSpace.add_apply, HolderSpace.sub_apply, HolderSpace.smul_apply,
      HolderSpace.sum_apply, smul_eq_mul, hH1_eq, hH2_eq, hc2_eq, hH3_eq, hH4_eq, hH5_eq,
      Finset.sum_mul]
  have hH_norm : ‖H_hs‖ ≤ C_H * Mg := by
    have h3 : ‖(2 : ℝ) • ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), H_3 i j‖ ≤
        2 * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), 3 * ‖c3_hs i j‖ * C_S) * Mg := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * ‖∑ i : Fin (m + 1), ∑ j : Fin (m + 1), H_3 i j‖
          ≤ 2 * ∑ i : Fin (m + 1), ‖∑ j : Fin (m + 1), H_3 i j‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
        _ ≤ 2 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖H_3 i j‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _) (by norm_num)
        _ ≤ 2 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), 3 * ‖c3_hs i j‖ * C_S * Mg :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ hH3_norm i j) (by norm_num)
        _ = 2 * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), 3 * ‖c3_hs i j‖ * C_S) * Mg := by
            simp_rw [← Finset.sum_mul]; ring
    have h4 : ‖∑ i : Fin (m + 1), ∑ j : Fin (m + 1), H_4 i j‖ ≤
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (2 * ‖c4_hs i j‖ * lam⁻¹ + ‖c4_hs i j‖ * C_uH)) * Mg := by
      calc ‖∑ i : Fin (m + 1), ∑ j : Fin (m + 1), H_4 i j‖
          ≤ ∑ i : Fin (m + 1), ‖∑ j : Fin (m + 1), H_4 i j‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖H_4 i j‖ :=
            Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
        _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              (2 * ‖c4_hs i j‖ * lam⁻¹ + ‖c4_hs i j‖ * C_uH) * Mg :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hH4_norm i j
        _ = (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              (2 * ‖c4_hs i j‖ * lam⁻¹ + ‖c4_hs i j‖ * C_uH)) * Mg := by
            simp_rw [← Finset.sum_mul]
    have h5 : ‖∑ i : Fin (m + 1), ∑ j : Fin (m + 1), H_5 i j‖ ≤
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), C_5_ent i j) * Mg := by
      calc ‖∑ i : Fin (m + 1), ∑ j : Fin (m + 1), H_5 i j‖
          ≤ ∑ i : Fin (m + 1), ‖∑ j : Fin (m + 1), H_5 i j‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖H_5 i j‖ :=
            Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
        _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), C_5_ent i j * Mg :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hH5_norm i j
        _ = (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), C_5_ent i j) * Mg := by
            simp_rw [← Finset.sum_mul]
    have htri : ‖H_hs‖ ≤ ‖H_1‖ + ‖H_2‖ +
        ‖(2 : ℝ) • ∑ i, ∑ j, H_3 i j‖ + ‖∑ i, ∑ j, H_4 i j‖ +
        ‖∑ i, ∑ j, H_5 i j‖ := by
      linarith [
        norm_add_le (H_1 + H_2 - (2 : ℝ) • (∑ i, ∑ j, H_3 i j) - ∑ i, ∑ j, H_4 i j)
          (∑ i, ∑ j, H_5 i j),
        norm_sub_le (H_1 + H_2 - (2 : ℝ) • ∑ i, ∑ j, H_3 i j) (∑ i, ∑ j, H_4 i j),
        norm_sub_le (H_1 + H_2) ((2 : ℝ) • ∑ i, ∑ j, H_3 i j),
        norm_add_le H_1 H_2]
    dsimp only [C_H]; linarith
  have hH_supp : ∀ y, y ∉ ball (0 : E) r₆ → H_hs y = 0 := fun y hy ↦ by
    have hnot : y ∉ closedBall (0 : E) (3 / 4 * r₆) := fun hm ↦ hy (hsub_34 hm)
    have hf_η : fderiv ℝ η y = 0 := by
      have hev : η =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz
        exact hη_zero_out z hz
      simp [hev.fderiv_eq]
    have hf_η2 : fderiv ℝ (fderiv ℝ η) y = 0 := by
      have hev : fderiv ℝ η =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz
        have hev2 : η =ᶠ[𝓝 z] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with q hq
          exact hη_zero_out q hq
        simp [hev2.fderiv_eq]
      simp [hev.fderiv_eq]
    rw [hH_apply y, hη_zero6 y hy, hf_η, hf_η2]
    simp
  exact ⟨H_hs, hH_apply, hH_norm, hH_supp⟩

/-- **Boundary $C^{2,\theta}$ Schauder lift for weak screened Neumann solutions**: on any
conormal boundary chart `χ : ConormalChart m θ D.interiorSet z`, there exists a uniform constant
`C_loc ≥ 0` (independent of `g` and `u`) such that every weak screened Neumann solution `u` for
`g ∈ C^θ(closure Ω)` agrees a.e. on the inner chart neighborhood
`χ.homeomorph '' (ball 0 (3 / 16 * χ.radius) ∩ {y | 0 < verticalCoord y})` with
`w ∘ χ.homeomorph.symm` for a global `w : C2HolderSpace` satisfying
`‖w‖ ≤ C_loc * spatialHolderNorm θ D.interiorSet g`. -/
theorem ConormalChart.exists_boundary_c2Holder_lift {m : ℕ} {θ lam : ℝ}
    {D : GaussGreenBundle (m + 1)} (hD : IsSmoothNeumannDomain θ D) (hlam : 0 < lam)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (χ : ConormalChart m θ D.interiorSet z) :
    ∃ C_loc : ℝ, 0 ≤ C_loc ∧
      ∀ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
        MemSpatialHolder θ D.interiorSet g →
        ∀ u : W1p volume ⟨D.interiorSet, hD.isOpen⟩ 2,
          IsWeakScreenedNeumannSolution lam g u →
          ∃ w : C2HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
            ‖w‖ ≤ C_loc * spatialHolderNorm θ D.interiorSet g ∧
            W1p.value u =ᵐ[volume.restrict
              (χ.homeomorph ''
                (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 16 * χ.radius) ∩
                  {y | 0 < verticalCoord y}))]
              fun x ↦ w (χ.homeomorph.symm x) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hθ0 : 0 < θ := hD.theta_pos
  have hθ1 : θ < 1 := hD.theta_lt_one
  let θnn : ℝ≥0 := θ.toNNReal
  have hθnn0 : (0 : ℝ≥0) < θnn := Real.toNNReal_pos.mpr hθ0
  have hθnn1 : θnn < 1 := by
    change θ.toNNReal < 1
    rw [← Real.toNNReal_one]
    exact (Real.toNNReal_lt_toNNReal_iff zero_lt_one).mpr hθ1
  let r₂ : ℝ := 3 / 4 * χ.radius
  let r₆ : ℝ := 3 / 8 * χ.radius
  have hr₂ : 0 < r₂ := by dsimp only [r₂]; linarith [χ.radius_pos]
  have hr₆ : 0 < r₆ := by dsimp only [r₆]; linarith [χ.radius_pos]
  have hr₆_eq : r₂ / 2 = r₆ := by dsimp only [r₂, r₆]; ring
  have hr_inner_eq : 1 / 2 * r₆ = 3 / 16 * χ.radius := by dsimp only [r₆]; ring
  have hB₂_sub_cball : ball (0 : E) r₂ ⊆ closedBall (0 : E) χ.radius :=
    ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by dsimp only [r₂]; linarith [χ.radius_pos]))
  have hB₆_sub_B₂ : ball (0 : E) r₆ ⊆ ball (0 : E) r₂ :=
    ball_subset_ball (by dsimp only [r₂, r₆]; linarith [χ.radius_pos])
  have hB₆_sub_rad : ball (0 : E) r₆ ⊆ ball (0 : E) χ.radius :=
    ball_subset_ball (by dsimp only [r₆]; linarith [χ.radius_pos])
  have hB₆_sub_cball : ball (0 : E) r₆ ⊆ closedBall (0 : E) χ.radius :=
    hB₆_sub_B₂.trans hB₂_sub_cball
  have hsub_34 : closedBall (0 : E) (3 / 4 * r₆) ⊆ ball (0 : E) r₆ :=
    closedBall_subset_ball (by linarith)
  have hsub_78 : closedBall (0 : E) (7 / 8 * r₆) ⊆ ball (0 : E) r₆ :=
    closedBall_subset_ball (by linarith)
  -- Stage 1: Uniform reflection, Jacobian/forcing, and local $C^{1,\theta}$ gradient constants.
  obtain ⟨C_ref, hC_ref_nn, href⟩ :=
    PaperLib.Analysis.ParabolicEllipticSchauder.ConormalChart.exists_evenReflected_weakSolution
      hD hlam χ hr₂ (by dsimp only [r₂]; linarith [χ.radius_pos])
  obtain ⟨lam_A, Lam_A, hEllA⟩ := χ.uniformlyEllipticOn_reflectedPrincipal
  have hEllA_B₂ : UniformlyEllipticOn (ball (0 : E) r₂) χ.reflectedPrincipal lam_A Lam_A :=
    uniformlyEllipticOn_iff.mpr
      ⟨hEllA.pos, hEllA.le, fun _ hy ↦
        (uniformlyEllipticOn_iff.mp hEllA).2.2 (hB₂_sub_cball hy)⟩
  obtain ⟨K_A, hKA⟩ := χ.holderOnWith_matrixBilinearForm_reflectedPrincipal hθ0.le hθ1.le
  obtain ⟨-, ⟨c₀, M_J, hc₀, hMJ_nn, hJ_bd⟩, L_J, hLJ⟩ :=
    χ.lipschitzOnWith_reflectedJacobian hθ0.le hθ1.le
  obtain ⟨K_J, hKJ⟩ := holderOnWith_of_lipschitzOnWith hLJ isBounded_closedBall
    (by exact_mod_cast Real.toNNReal_le_one.mpr hθ1.le)
  obtain ⟨C_g, hCg_nn, hCg⟩ := χ.holderOnWith_reflectedForcing hθ0.le hθ1.le
  have hlamJ_bd : ∀ y ∈ ball (0 : E) r₂, |lam * χ.reflectedJacobian y| ≤ lam * M_J := by
    intro y hy
    have h1 := hJ_bd y (hB₂_sub_cball hy)
    rw [abs_mul, abs_of_pos hlam, abs_of_nonneg (hc₀.trans_le h1.1).le]
    exact mul_le_mul_of_nonneg_left h1.2 hlam.le
  have hlamJ_hold : HolderOnWith (lam * (K_J : ℝ)).toNNReal θnn
      (fun y ↦ lam * χ.reflectedJacobian y) (ball (0 : E) r₂) :=
    holderOnWith_of_norm_sub_le (mul_nonneg hlam.le K_J.coe_nonneg) fun x hx y hy ↦ by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hlam, mul_assoc]
      have hd : |χ.reflectedJacobian x - χ.reflectedJacobian y| ≤
          (K_J : ℝ) * ‖x - y‖ ^ (θnn : ℝ) := by
        simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
          hKJ.dist_le (hB₂_sub_cball hx) (hB₂_sub_cball hy)
      exact mul_le_mul_of_nonneg_left hd hlam.le
  obtain ⟨C_grad, hC_grad_nn, hgrad_lift⟩ := exists_c1Holder_representative_of_weakPDE
    hθ0 hθ1 hr₂ hEllA_B₂ (hKA.mono hB₂_sub_cball)
    (mul_nonneg hlam.le hMJ_nn) hlamJ_bd hlamJ_hold
  -- Stage 2: Smooth radial cutoffs `η`, `ζ₀`, reflected principal derivatives, and extension.
  obtain ⟨η, hη_cd, _, hη_one, _, hη_tsupp, hη_cpt, _, _⟩ :=
    exists_radialSmoothCutoff (m := m) (a := 1 / 2 * r₆) (b := 3 / 4 * r₆)
      (by linarith) (by linarith)
  obtain ⟨ζ₀, hζ₀_cd, _, hζ₀_one, hζ₀_zero, _, hζ₀_cpt, _, _⟩ :=
    exists_radialSmoothCutoff (m := m) (a := 3 / 4 * r₆) (b := 7 / 8 * r₆)
      (by linarith) (by linarith)
  have hη_zero_out : ∀ y ∉ closedBall (0 : E) (3 / 4 * r₆), η y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (hη_tsupp hm))
  have hη_zero6 : ∀ y ∉ ball (0 : E) r₆, η y = 0 := fun y hy ↦
    hη_zero_out y fun hm ↦ hy (hsub_34 hm)
  have hζ₀_zero6 : ∀ y ∉ ball (0 : E) r₆, ζ₀ y = 0 := fun y hy ↦
    hζ₀_zero y (by
      have hnot : y ∉ closedBall (0 : E) (7 / 8 * r₆) := fun hm ↦ hy (hsub_78 hm)
      rw [mem_closedBall_zero_iff, not_le] at hnot
      exact hnot.le)
  obtain ⟨Mη, Kη, hMη_nn, hMη_bd, hKη⟩ :=
    holderWith_of_contDiff_hasCompactSupport hθnn1.le (hη_cd.of_le (by simp)) hη_cpt
  obtain ⟨Mζ₀, Kζ₀, hMζ₀_nn, hMζ₀_bd, hKζ₀⟩ :=
    holderWith_of_contDiff_hasCompactSupport hθnn1.le (hζ₀_cd.of_le (by simp)) hζ₀_cpt
  obtain ⟨d, p_pos, p_neg, Md, Kd, hMd_nn, hd_def, hd_diff_eq, hd_bd,
      hp_pos_hold, hp_neg_hold, hd_tan_hold⟩ :=
    PaperLib.PDE.ConormalChart.reflectedPrincipal_deriv_data χ hθ0 hθ1
  obtain ⟨A_bar, a_hs, lam_bar, Lam_bar, B_A, ha_hs, hEll_bar, hA_agree,
      hA_lip, hA_diff_off, hA_diff_ae, hBA_nn, hbA_aesm, hbA_bd⟩ :=
    PaperLib.PDE.ConormalChart.exists_global_reflectedPrincipal_ext χ hθ0 hθ1 (r := 13 / 16 * r₆)
      (by linarith) (by dsimp only [r₆]; linarith [χ.radius_pos])
  let γ : ℝ := B_A ^ 2 / (2 * lam_bar) + 1
  have hγ_coer : B_A ^ 2 / (2 * lam_bar) + 1 ≤ γ := le_rfl
  have hγ_pos : 0 < γ := by
    have hnn : 0 ≤ B_A ^ 2 / (2 * lam_bar) :=
      div_nonneg (sq_nonneg _) (by linarith [hEll_bar.pos])
    dsimp only [γ]; linarith
  -- Global elliptic isomorphism `∑ Ā_{ij} ∂_i ∂_j w - γ w = -H` on `ℝ^{m+1}`.
  let b_zero : Fin (m + 1) → HolderSpace θnn E ℝ := fun _ ↦ 0
  let c_negγ : HolderSpace θnn E ℝ := HolderSpace.const (-γ)
  have hEll_univ : UniformlyEllipticOn univ
      (fun y : E ↦ Matrix.of fun i j ↦ a_hs i j y) lam_bar Lam_bar := by
    have hEq : (fun y : E ↦ Matrix.of fun i j ↦ a_hs i j y) = A_bar := by
      funext y; ext i j; exact ha_hs i j y
    rw [hEq]; exact hEll_bar
  let e := c2HolderEllipticOperatorCLE hθnn0 hθnn1 hγ_pos a_hs b_zero c_negγ hEll_univ
    (fun y ↦ by rw [HolderSpace.const_apply])
  -- Stage 3: Pre-package fixed coefficient multipliers in `HolderSpace` (independent of `g, u`).
  have hc2_bd : ∀ y ∈ ball (0 : E) r₆,
      |γ - lam * χ.reflectedJacobian y| ≤ γ + lam * M_J :=
    fun y hy ↦ by
      calc |γ - lam * χ.reflectedJacobian y|
          ≤ |γ| + |lam * χ.reflectedJacobian y| := abs_sub _ _
        _ = γ + |lam * χ.reflectedJacobian y| := by rw [abs_of_pos hγ_pos]
        _ ≤ γ + lam * M_J := add_le_add le_rfl (hlamJ_bd y (hB₆_sub_B₂ hy))
  have hc2_hold : HolderOnWith (lam * (K_J : ℝ)).toNNReal θnn
      (fun y ↦ γ - lam * χ.reflectedJacobian y) (ball (0 : E) r₆) :=
    holderOnWith_of_norm_sub_le (mul_nonneg hlam.le K_J.coe_nonneg) fun x hx y hy ↦ by
      have h1 := hlamJ_hold.dist_le (hB₆_sub_B₂ hx) (hB₆_sub_B₂ hy)
      rw [Real.dist_eq, dist_eq_norm,
        Real.coe_toNNReal _ (mul_nonneg hlam.le K_J.coe_nonneg)] at h1
      rw [Real.norm_eq_abs, show (γ - lam * χ.reflectedJacobian x) -
          (γ - lam * χ.reflectedJacobian y) =
          -(lam * χ.reflectedJacobian x - lam * χ.reflectedJacobian y) by ring, abs_neg]
      exact h1
  obtain ⟨c2_hs, hc2_eq, _⟩ := holderSpace_mul_of_eq_zero hθnn0 hMη_nn
    (add_nonneg hγ_pos.le (mul_nonneg hlam.le hMJ_nn)) hMη_bd hKη hη_zero6 hc2_bd hc2_hold
  have hc2_zero6 : ∀ y ∉ ball (0 : E) r₆, c2_hs y = 0 := fun y hy ↦ by
    rw [hc2_eq y, hη_zero6 y hy, zero_mul]
  have hAent_data : ∀ i j : Fin (m + 1),
      ∃ (MA : ℝ) (KA : ℝ≥0), 0 ≤ MA ∧
        (∀ y ∈ ball (0 : E) r₆, |χ.reflectedPrincipal y i j| ≤ MA) ∧
        HolderOnWith KA θnn (fun y ↦ χ.reflectedPrincipal y i j) (ball (0 : E) r₆) := by
    intro i j
    obtain ⟨LA, hLA⟩ := χ.lipschitzOnWith_reflectedPrincipal_entry hθ0.le hθ1.le i j
    obtain ⟨KA, hKAij⟩ := holderOnWith_of_lipschitzOnWith hLA isBounded_closedBall
      (by exact_mod_cast Real.toNNReal_le_one.mpr hθ1.le)
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : E) χ.radius).exists_bound_of_continuousOn
      hLA.continuousOn
    exact ⟨max 0 M0, KA, le_max_left _ _,
      fun y hy ↦ (Real.norm_eq_abs _ ▸ hM0 y (hB₆_sub_cball hy)).trans (le_max_right _ _),
      hKAij.mono hB₆_sub_cball⟩
  choose MAij KAij hMAij_nn hMAij_bd hKAij_hold using hAent_data
  have hc3_ex : ∀ i j : Fin (m + 1),
      ∃ c3 : HolderSpace θnn E ℝ,
        (∀ y, c3 y =
          fderiv ℝ η y (EuclideanSpace.single i 1) * χ.reflectedPrincipal y i j) ∧
        (∀ y ∉ ball (0 : E) r₆, c3 y = 0) := by
    intro i j
    let ei := EuclideanSpace.single i (1 : ℝ)
    have hcd : ContDiff ℝ 1 (fun y ↦ fderiv ℝ η y ei) :=
      (ContinuousLinearMap.apply ℝ ℝ ei).contDiff.comp (hη_cd.fderiv_right (m := 1) (by simp))
    have hzero : ∀ y ∉ closedBall (0 : E) (3 / 4 * r₆), fderiv ℝ η y ei = 0 := by
      intro y hy
      have hev : η =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with w hw
        exact hη_zero_out w hw
      simp [hev.fderiv_eq]
    have hcpt : HasCompactSupport (fun y ↦ fderiv ℝ η y ei) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 / 4 * r₆))
        fun y hy ↦ by by_contra hnot; exact hy (hzero y hnot)
    obtain ⟨Mi, Ki, hMi_nn, hMi_bd, hKi⟩ :=
      holderWith_of_contDiff_hasCompactSupport hθnn1.le hcd hcpt
    obtain ⟨c3, hc3_eq, _⟩ := holderSpace_mul_of_eq_zero hθnn0 hMi_nn (hMAij_nn i j)
      hMi_bd hKi (fun y hy ↦ hzero y fun hm ↦ hy (hsub_34 hm)) (hMAij_bd i j) (hKAij_hold i j)
    exact ⟨c3, hc3_eq, fun y hy ↦ by
      rw [hc3_eq y, hzero y fun hm ↦ hy (hsub_34 hm), zero_mul]⟩
  choose c3_hs hc3_eq hc3_zero6 using hc3_ex
  have hc4_ex : ∀ i j : Fin (m + 1),
      ∃ c4 : HolderSpace θnn E ℝ,
        (∀ y, c4 y = fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) * χ.reflectedPrincipal y i j) ∧
        (∀ y ∉ ball (0 : E) r₆, c4 y = 0) := by
    intro i j
    let ei := EuclideanSpace.single i (1 : ℝ)
    let ej := EuclideanSpace.single j (1 : ℝ)
    have hcd : ContDiff ℝ 1 (fun y ↦ fderiv ℝ (fderiv ℝ η) y ei ej) :=
      (ContinuousLinearMap.apply ℝ ℝ ej).contDiff.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ei).contDiff.comp
          ((hη_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := 1) (by simp)))
    have hzero : ∀ y ∉ closedBall (0 : E) (3 / 4 * r₆),
        fderiv ℝ (fderiv ℝ η) y ei ej = 0 := fun y hy ↦ by
      have hev : fderiv ℝ η =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with w hw
        have hev2 : η =ᶠ[𝓝 w] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with u hu
          exact hη_zero_out u hu
        simp [hev2.fderiv_eq]
      simp [hev.fderiv_eq]
    have hcpt : HasCompactSupport (fun y ↦ fderiv ℝ (fderiv ℝ η) y ei ej) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 / 4 * r₆))
        fun y hy ↦ by by_contra hnot; exact hy (hzero y hnot)
    obtain ⟨Mij, Kij, hMij_nn, hMij_bd, hKij⟩ :=
      holderWith_of_contDiff_hasCompactSupport hθnn1.le hcd hcpt
    obtain ⟨c4, hc4_eq, _⟩ := holderSpace_mul_of_eq_zero hθnn0 hMij_nn (hMAij_nn i j)
      hMij_bd hKij (fun y hy ↦ hzero y fun hm ↦ hy (hsub_34 hm)) (hMAij_bd i j) (hKAij_hold i j)
    exact ⟨c4, hc4_eq, fun y hy ↦ by
      rw [hc4_eq y, hzero y fun hm ↦ hy (hsub_34 hm), zero_mul]⟩
  choose c4_hs hc4_eq hc4_zero6 using hc4_ex
  have hc5_ex : ∀ i j : Fin (m + 1),
      ∃ c5 : HolderSpace θnn E ℝ,
        (j ≠ Fin.last m → ∀ y, c5 y = η y * d i j y) ∧
        (∀ y ∉ ball (0 : E) r₆, c5 y = 0) := by
    intro i j
    by_cases hj : j = Fin.last m
    · exact ⟨0, fun hne ↦ (hne hj).elim, fun _ _ ↦ rfl⟩
    · obtain ⟨c5, hc5_eq, _⟩ := holderSpace_mul_of_eq_zero hθnn0 hMη_nn hMd_nn hMη_bd hKη
        hη_zero6 (fun y hy ↦ (hd_bd i j y (hB₆_sub_rad hy)).2.2)
        ((hd_tan_hold i j hj).mono hB₆_sub_rad)
      exact ⟨c5, fun _ ↦ hc5_eq, fun y hy ↦ by rw [hc5_eq y, hη_zero6 y hy, zero_mul]⟩
  choose c5_hs hc5_eq hc5_zero6 using hc5_ex
  -- Uniform linear constants independent of `(g, u)`.
  let C_u : ℝ := (min 1 lam)⁻¹ * Real.sqrt (volume D.interiorSet).toReal
  let C_S : ℝ := C_grad * (C_ref * C_u + lam⁻¹ + 2 * C_g)
  let D_ball : ℝ := (max (2 * r₆) 1) ^ (1 - θ)
  let C_uH : ℝ := C_S * D_ball
  let C_Q : ℝ := (Mη + (Kη : ℝ)) * C_S + Mη * C_S
  let C_5_last : ℝ :=
    (Mζ₀ + (Kζ₀ : ℝ)) * (Md * C_Q) + Mζ₀ * ((Kd : ℝ) * C_Q + 2 * Md * C_Q)
  let C_5_ent : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j ↦
    if j = Fin.last m then C_5_last else 3 * ‖c5_hs i j‖ * C_S
  let C_H : ℝ :=
    ((Mη + (Kη : ℝ)) + Mη) * C_g +
    (2 * ‖c2_hs‖ * lam⁻¹ + ‖c2_hs‖ * C_uH) +
    2 * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), 3 * ‖c3_hs i j‖ * C_S) +
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (2 * ‖c4_hs i j‖ * lam⁻¹ + ‖c4_hs i j‖ * C_uH)) +
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), C_5_ent i j)
  have hC_u_nn : 0 ≤ C_u := mul_nonneg (inv_nonneg.mpr (le_min zero_le_one hlam.le))
    (Real.sqrt_nonneg _)
  have hC_S_nn : 0 ≤ C_S := mul_nonneg hC_grad_nn
    (add_nonneg (add_nonneg (mul_nonneg hC_ref_nn hC_u_nn) (inv_nonneg.mpr hlam.le))
      (mul_nonneg (by norm_num) hCg_nn))
  have hD_ball_nn : 0 ≤ D_ball := Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hC_uH_nn : 0 ≤ C_uH := mul_nonneg hC_S_nn hD_ball_nn
  have hC_Q_nn : 0 ≤ C_Q := add_nonneg
    (mul_nonneg (add_nonneg hMη_nn Kη.coe_nonneg) hC_S_nn) (mul_nonneg hMη_nn hC_S_nn)
  have hC_5_last_nn : 0 ≤ C_5_last := add_nonneg
    (mul_nonneg (add_nonneg hMζ₀_nn Kζ₀.coe_nonneg) (mul_nonneg hMd_nn hC_Q_nn))
    (mul_nonneg hMζ₀_nn (add_nonneg (mul_nonneg Kd.coe_nonneg hC_Q_nn)
      (mul_nonneg (mul_nonneg (by norm_num) hMd_nn) hC_Q_nn)))
  have hC_5_ent_nn : ∀ i j, 0 ≤ C_5_ent i j := fun i j ↦ by
    dsimp only [C_5_ent]; split_ifs
    · exact hC_5_last_nn
    · exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hC_S_nn
  have hC_H_nn : 0 ≤ C_H := by
    dsimp only [C_H]
    have h1 : 0 ≤ ((Mη + (Kη : ℝ)) + Mη) * C_g :=
      mul_nonneg (add_nonneg (add_nonneg hMη_nn Kη.coe_nonneg) hMη_nn) hCg_nn
    have h2 : 0 ≤ 2 * ‖c2_hs‖ * lam⁻¹ + ‖c2_hs‖ * C_uH :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (inv_nonneg.mpr hlam.le))
        (mul_nonneg (norm_nonneg _) hC_uH_nn)
    have h3 : 0 ≤ 2 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), 3 * ‖c3_hs i j‖ * C_S :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hC_S_nn)
    have h4 : 0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (2 * ‖c4_hs i j‖ * lam⁻¹ + ‖c4_hs i j‖ * C_uH) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (inv_nonneg.mpr hlam.le))
          (mul_nonneg (norm_nonneg _) hC_uH_nn)
    have h5 : 0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), C_5_ent i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC_5_ent_nn i j
    linarith
  let C_loc : ℝ := ‖e.symm.toContinuousLinearMap‖ * C_H
  refine ⟨C_loc, mul_nonneg (norm_nonneg _) hC_H_nn, fun g hg u hu ↦ ?_⟩
  let Mg : ℝ := spatialHolderNorm θ D.interiorSet g
  have hMg_nn : 0 ≤ Mg := by
    dsimp only [Mg]; rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
  -- Reflect `u` and lift to `C^{1,θ}` representative `u_rep` on `ball 0 r₆`.
  obtain ⟨hu_norm, -⟩ := norm_and_ae_abs_le_of_isWeakScreenedNeumannSolution hD hlam hg hu
  obtain ⟨u_hat, huhat_norm, huhat_pos, huhat_even, huhat_linf, huhat_weak⟩ := href g hg u hu
  obtain ⟨hg_ref_bd, hg_ref_hold⟩ := hCg g hg
  obtain ⟨u_rep, hu_cd1, hu_val, hu_grad, hu_bd, hu_fderiv_bd, hu_fderiv_hold⟩ :=
    hgrad_lift (f₀ := fun y ↦ χ.reflectedJacobian y * χ.reflectedForcing g y)
      (M_f := C_g * Mg) (M_u := Mg / lam) (Kf := (C_g * Mg).toNNReal) (u := u_hat)
      (mul_nonneg hCg_nn hMg_nn) (div_nonneg hMg_nn hlam.le)
      (fun y hy ↦ (hg_ref_bd y (hB₂_sub_cball hy)).2) (hg_ref_hold.mono hB₂_sub_cball)
      huhat_linf huhat_weak
  rw [hr₆_eq] at hu_cd1 hu_val hu_grad hu_bd hu_fderiv_bd hu_fderiv_hold
  -- Uniform linear gradient bound `C_S * Mg` and vanishing normal derivative on `{y_m = 0}`.
  have hS_le : C_grad * (‖u_hat‖ + Mg / lam + C_g * Mg + ((C_g * Mg).toNNReal : ℝ)) ≤
      C_S * Mg := by
    rw [Real.coe_toNNReal _ (mul_nonneg hCg_nn hMg_nn)]
    have huhat_le : ‖u_hat‖ ≤ C_ref * C_u * Mg :=
      huhat_norm.trans (by
        calc C_ref * ‖u‖ ≤ C_ref * (C_u * Mg) := mul_le_mul_of_nonneg_left hu_norm hC_ref_nn
          _ = C_ref * C_u * Mg := by ring)
    have hsum : ‖u_hat‖ + Mg / lam + C_g * Mg + C_g * Mg ≤
        (C_ref * C_u + lam⁻¹ + 2 * C_g) * Mg := by
      have : Mg / lam = lam⁻¹ * Mg := div_eq_inv_mul Mg lam
      linarith
    calc C_grad * (‖u_hat‖ + Mg / lam + C_g * Mg + C_g * Mg)
        ≤ C_grad * ((C_ref * C_u + lam⁻¹ + 2 * C_g) * Mg) :=
          mul_le_mul_of_nonneg_left hsum hC_grad_nn
      _ = C_S * Mg := by dsimp only [C_S]; ring
  have hu_fd_bd : ∀ y ∈ ball (0 : E) r₆, ‖fderiv ℝ u_rep y‖ ≤ C_S * Mg := fun y hy ↦
    (hu_fderiv_bd y hy).trans hS_le
  have hu_fd_hold : HolderOnWith (C_S * Mg).toNNReal θnn (fderiv ℝ u_rep) (ball (0 : E) r₆) :=
    fun x hx y hy ↦ (hu_fderiv_hold x hx y hy).trans
      (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal hS_le)) bot_le)
  have hu_hold : HolderOnWith (C_uH * Mg).toNNReal θnn u_rep (ball (0 : E) r₆) := by
    have h := holderOnWith_of_norm_fderiv_le_on_ball (R := r₆) (M := C_S * Mg)
      hr₆ (mul_nonneg hC_S_nn hMg_nn) hθ0.le hθ1.le hu_cd1 hu_fd_bd
    have hEq : (C_S * Mg * (max (2 * r₆) 1) ^ (1 - θ)).toNNReal = (C_uH * Mg).toNNReal := by
      congr 1; dsimp only [C_uH, D_ball]; ring
    rwa [hEq] at h
  have hu_norm_zero : ∀ y ∈ ball (0 : E) r₆,
      verticalCoord y = 0 → fderiv ℝ u_rep y (EuclideanSpace.single (Fin.last m) 1) = 0 := by
    have heven6 := ae_restrict_of_ae_restrict_of_subset hB₆_sub_B₂ huhat_even
    have hnd := (even_and_normalDeriv_zero_of_ae_even hu_cd1 hu_val heven6).2
    intro y hy hy0
    simpa only [eLast_def] using hnd y hy hy0
  have hdu_bd : ∀ (j : Fin (m + 1)), ∀ y ∈ ball (0 : E) r₆,
      |fderiv ℝ u_rep y (EuclideanSpace.single j 1)| ≤ C_S * Mg := fun j y hy ↦ by
    have h1 := (fderiv ℝ u_rep y).le_opNorm (EuclideanSpace.single j 1)
    have hej : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    rw [hej, mul_one, Real.norm_eq_abs] at h1
    exact h1.trans (hu_fd_bd y hy)
  have hdu_hold : ∀ j : Fin (m + 1), HolderOnWith (C_S * Mg).toNNReal θnn
      (fun y ↦ fderiv ℝ u_rep y (EuclideanSpace.single j 1)) (ball (0 : E) r₆) := fun j ↦ by
    let ej := EuclideanSpace.single j (1 : ℝ)
    have hL : ‖ContinuousLinearMap.apply ℝ ℝ ej‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
        have hej : ‖ej‖ = 1 := by simp [ej]
        simpa [hej] using L.le_opNorm ej
    have hc := holderOnWith_clm_comp (ContinuousLinearMap.apply ℝ ℝ ej) hu_fd_hold
    exact fun x hx y hy ↦ (hc x hx y hy).trans (mul_le_mul_of_nonneg_right
      (ENNReal.coe_le_coe.mpr (mul_le_of_le_one_left bot_le hL)) bot_le)
  -- Stage 4: Package `H_hs` in `HolderSpace θnn E ℝ` with norm `≤ C_H * Mg`.
  obtain ⟨H_hs, hH_apply, hH_norm, hH_supp⟩ := boundary_rhs_holderSpace χ hθ0 hlam
    hMη_nn hMζ₀_nn hMd_nn hCg_nn hC_S_nn hC_uH_nn hMg_nn
    hMη_bd hKη hη_zero_out hMζ₀_bd hKζ₀ hζ₀_one hζ₀_zero6
    hc2_eq hc2_zero6 hc3_eq hc3_zero6 hc4_eq hc4_zero6
    hd_def hd_bd hp_pos_hold hp_neg_hold hc5_eq hc5_zero6
    (fun y hy ↦ (hg_ref_bd y (hB₆_sub_cball hy)).2) (hg_ref_hold.mono hB₆_sub_cball)
    hu_bd hu_hold hdu_bd hdu_hold hu_norm_zero
  -- Stage 5: Solve global elliptic PDE via `e.symm (-H_hs)`, identify `w = η u_rep`, push forward.
  let w : C2HolderSpace θnn E ℝ := e.symm (-H_hs)
  have hw_norm : ‖w‖ ≤ C_loc * Mg := by
    calc ‖w‖ = ‖e.symm.toContinuousLinearMap (-H_hs)‖ := rfl
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖-H_hs‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖e.symm.toContinuousLinearMap‖ * ‖H_hs‖ := by rw [norm_neg]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * (C_H * Mg) :=
          mul_le_mul_of_nonneg_left hH_norm (norm_nonneg _)
      _ = C_loc * Mg := by dsimp only [C_loc]; ring
  have hw_pde : ∀ y,
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A_bar y i j *
        fderiv ℝ (fderiv ℝ (w : E → ℝ)) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
      γ * w y = -H_hs y := by
    intro y
    have happ := congrArg (fun f : HolderSpace θnn E ℝ ↦ f y) (e.apply_symm_apply (-H_hs))
    rw [c2HolderEllipticOperatorCLE_apply, c2HolderEllipticOperatorL_apply,
      HolderSpace.neg_apply] at happ
    have h2 : ∑ i : Fin (m + 1), b_zero i y *
        fderiv ℝ (w : E → ℝ) y (EuclideanSpace.single i 1) = 0 := by simp [b_zero]
    have h3 : c_negγ y = -γ := HolderSpace.const_apply (-γ) y
    simp_rw [ha_hs] at happ
    rw [h2, add_zero, h3] at happ; linarith
  have hg_cont6 : ContinuousOn (fun y ↦ χ.reflectedJacobian y * χ.reflectedForcing g y)
      (ball (0 : E) r₆) :=
    (hg_ref_hold.continuousOn hθnn0).mono hB₆_sub_cball
  have hJ_cont6 : ContinuousOn χ.reflectedJacobian (ball (0 : E) r₆) :=
    hLJ.continuousOn.mono hB₆_sub_cball
  obtain ⟨hw₀_cd1, hw₀_cpt, hw₀_weak⟩ :=
    PaperLib.Analysis.ParabolicEllipticSchauder.boundary_cutoff_weak_pde χ
      (by linarith) (by linarith) (by dsimp only [r₆]; linarith [χ.radius_pos])
      (by linarith [χ.radius_pos])
      hA_agree hA_lip hA_diff_off hbA_aesm hd_def
      (fun i j y hy hy0 ↦ (hd_diff_eq i j y hy hy0).2)
      (fun i j ↦ (hp_pos_hold i j).continuousOn hθnn0)
      (fun i j ↦ (hp_neg_hold i j).continuousOn hθnn0)
      hg_cont6 hJ_cont6 huhat_weak hu_cd1 hu_val hu_grad hη_cd hη_tsupp
  let w₀ : E → ℝ := fun y ↦ η y * u_rep y
  have hw₀_weak' : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ y : E, (matrixBilinearForm (A_bar y) (∇ (φ : E → ℝ) y) (∇ w₀ y) +
        ⟪WithLp.toLp 2 (fun j : Fin (m + 1) ↦
          ∑ i : Fin (m + 1),
            fderiv ℝ (fun z ↦ A_bar z i j) y (EuclideanSpace.single i 1)),
          ∇ w₀ y⟫_ℝ * (φ : E → ℝ) y + γ * w₀ y * (φ : E → ℝ) y) =
        ∫ y : E, H_hs y * (φ : E → ℝ) y := fun φ ↦
    (hw₀_weak φ).trans (by congr 1; funext y; rw [hH_apply y])
  have hw_eq := PaperLib.Analysis.ParabolicEllipticSchauder.boundary_c2_eq_cutoff
    hEll_bar hA_lip hA_diff_ae hbA_aesm hBA_nn hbA_bd
    hγ_coer w H_hs w₀ hw₀_cd1 hw₀_cpt hH_supp hw_pde hw₀_weak'
  refine ⟨w, hw_norm, ?_⟩
  let S_in : Set E := ball (0 : E) (3 / 16 * χ.radius) ∩ {y | 0 < verticalCoord y}
  have hSin_sub6 : S_in ⊆ ball (0 : E) r₆ :=
    inter_subset_left.trans (ball_subset_ball (by dsimp only [r₆]; linarith [χ.radius_pos]))
  have hSin_sub2 : S_in ⊆ ball (0 : E) r₂ ∩ {y | 0 < verticalCoord y} :=
    inter_subset_inter_left _ (ball_subset_ball (by dsimp only [r₂]; linarith [χ.radius_pos]))
  have hSin_open : IsOpen S_in :=
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_verticalCoord (m + 1)))
  have hw_ae_in : (w : E → ℝ) =ᵐ[volume.restrict S_in] fun y ↦ W1p.value u (χ.map y) := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hSin_sub6 hu_val
    have h2 := ae_restrict_of_ae_restrict_of_subset hSin_sub2 huhat_pos
    filter_upwards [h1, h2, ae_restrict_mem hSin_open.measurableSet] with y hy1 hy2 hyS
    have hy_half : y ∈ closedBall (0 : E) (1 / 2 * r₆) := by
      rw [hr_inner_eq]; exact ball_subset_closedBall hyS.1
    rw [hw_eq y, show w₀ y = u_rep y by simp [w₀, hη_one y hy_half], ← hy1, hy2]
  exact PaperLib.Analysis.ParabolicEllipticSchauder.ae_pushforward_along_conormalChart
    χ (by linarith [χ.radius_pos]) hw_ae_in

end BoundaryLiftMain

end TauCeti.PDE
