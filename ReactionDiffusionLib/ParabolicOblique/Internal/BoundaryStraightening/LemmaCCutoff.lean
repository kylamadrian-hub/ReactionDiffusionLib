/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ExtMul

/-!
# The boundary-layer cut-off `χ(√λ x_k) ζ`

Boundary-straightening argument, Lemma C. For `χ ∈ C²(ℝ)` vanishing on `{|s| ≥ 1}` and `ζ ∈ C²`
vanishing outside a ball, the cut-off `η_λ = χ(√λ x_k) ζ(t, x)` (`cutLam`) vanishes on
`{|x_k| ≥ λ^{−1/2}}` and, for `λ ≥ 1`, satisfies `|η_λ|, |∂_t η_λ| ≤ A`, `|D_i η_λ| ≤ A √λ`, `η_λ`
is Lipschitz in `x` with constant `A √λ` and `D_i η_λ` with constant `A λ`, with `A` independent of
`λ` (`exists_cutLam_bounds`). These are the hypotheses of `lemmaC_lambda`.

Lemma C is one step of the boundary-straightening argument for the oblique-derivative problem:
after the boundary is flattened to `{x_k = 0}`, the multiplier produces the boundary term
`η m u` in `D_k v` while `v` itself is of order `λ^{−1/2}` in the `λ`-weighted norm.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Chapter 2, §2 (the spaces `W^{1,2}_p`).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2 (local straightening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The cut-off `η_λ(t, x) = χ(√λ x_k) ζ(t, x)`. -/
noncomputable def cutLam (χ : ℝ → ℝ) (ζ : ℝ × (Fin d → ℝ) → ℝ) (k : Fin d) (lam : ℝ)
    (z : ℝ × (Fin d → ℝ)) : ℝ :=
  χ (Real.sqrt lam * z.2 k) * ζ z

/-- Mean-value bound `|g a − g b| ≤ B |a − b|` from `|g′| ≤ B`. -/
private theorem abs_sub_le_of_deriv_le {g : ℝ → ℝ} (hg : Differentiable ℝ g) {B : ℝ}
    (hB : ∀ s, |deriv g s| ≤ B) (a b : ℝ) : |g a - g b| ≤ B * |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (fun x _ => hg x)
    (fun x _ => by rw [Real.norm_eq_abs]; exact hB x) convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- The linear map `z ↦ s z_k`. -/
noncomputable def coordMap (k : Fin d) (s : ℝ) : (ℝ × (Fin d → ℝ)) →L[ℝ] ℝ :=
  s • (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))

/-- `coordMap k s z = s z_k`. -/
theorem coordMap_apply (k : Fin d) (s : ℝ) (z : ℝ × (Fin d → ℝ)) :
    coordMap k s z = s * z.2 k := by
  simp [coordMap]

/-- `η_λ = (χ ∘ (z ↦ √λ z_k)) · ζ`. -/
theorem cutLam_eq (χ : ℝ → ℝ) (ζ : ℝ × (Fin d → ℝ) → ℝ) (k : Fin d) (lam : ℝ) :
    cutLam χ ζ k lam = (χ ∘ coordMap k (Real.sqrt lam)) * ζ := by
  funext z
  simp [cutLam, coordMap_apply]

/-- The derivative of `η_λ`: `χ(√λ x_k) Dζ + ζ χ′(√λ x_k) √λ dx_k`. -/
theorem hasFDerivAt_cutLam {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) {ζ : ℝ × (Fin d → ℝ) → ℝ}
    (hζ : Differentiable ℝ ζ) (k : Fin d) (lam : ℝ) (z : ℝ × (Fin d → ℝ)) :
    HasFDerivAt (cutLam χ ζ k lam)
      (χ (Real.sqrt lam * z.2 k) • fderiv ℝ ζ z +
        ζ z • (deriv χ (Real.sqrt lam * z.2 k) • coordMap k (Real.sqrt lam))) z := by
  have h1 : HasFDerivAt (χ ∘ coordMap k (Real.sqrt lam))
      (deriv χ (coordMap k (Real.sqrt lam) z) • coordMap k (Real.sqrt lam)) z :=
    (hχ _).hasDerivAt.comp_hasFDerivAt z (coordMap k (Real.sqrt lam)).hasFDerivAt
  rw [cutLam_eq]
  have := h1.mul (hζ z).hasFDerivAt
  simpa [coordMap_apply] using this

/-- `∂_t η_λ = χ(√λ x_k) ∂_t ζ`. -/
theorem dT_cutLam {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) {ζ : ℝ × (Fin d → ℝ) → ℝ}
    (hζ : Differentiable ℝ ζ) (k : Fin d) (lam : ℝ) (z : ℝ × (Fin d → ℝ)) :
    dT (cutLam χ ζ k lam) z = χ (Real.sqrt lam * z.2 k) * dT ζ z := by
  rw [dT, (hasFDerivAt_cutLam hχ hζ k lam z).fderiv]
  simp [dT, dirT, coordMap_apply]

/-- `D_i η_λ = χ′(√λ x_k) √λ δ_{ik} ζ + χ(√λ x_k) D_i ζ`. -/
theorem dX_cutLam {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) {ζ : ℝ × (Fin d → ℝ) → ℝ}
    (hζ : Differentiable ℝ ζ) (k i : Fin d) (lam : ℝ) (z : ℝ × (Fin d → ℝ)) :
    dX (cutLam χ ζ k lam) i z =
      deriv χ (Real.sqrt lam * z.2 k) * (Real.sqrt lam *
          (Pi.single i (1 : ℝ) : Fin d → ℝ) k) * ζ z +
        χ (Real.sqrt lam * z.2 k) * dX ζ i z := by
  rw [dX, (hasFDerivAt_cutLam hχ hζ k lam z).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, coordMap_apply, dirX, dX]
  ring


/-- **Bounds for the boundary-layer cut-off**, uniform in `λ ≥ 1`. -/
theorem exists_cutLam_bounds {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχ1 : ∀ s, 1 ≤ |s| → χ s = 0)
    {ζ : ℝ × (Fin d → ℝ) → ℝ} (hζ : ContDiff ℝ 2 ζ) {R : ℝ} (hζR : ∀ z, R < ‖z‖ → ζ z = 0)
    (k : Fin d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ lam : ℝ, 1 ≤ lam →
      ContDiff ℝ 2 (cutLam χ ζ k lam) ∧ (∀ z, R < ‖z‖ → cutLam χ ζ k lam z = 0) ∧
      (∀ z, 1 / Real.sqrt lam ≤ |z.2 k| → cutLam χ ζ k lam z = 0) ∧
      (∀ z, |cutLam χ ζ k lam z| ≤ A) ∧ (∀ z, |dT (cutLam χ ζ k lam) z| ≤ A) ∧
      (∀ i z, |dX (cutLam χ ζ k lam) i z| ≤ A * Real.sqrt lam) ∧
      (∀ t (x y : Fin d → ℝ),
        |cutLam χ ζ k lam (t, x) - cutLam χ ζ k lam (t, y)| ≤ A * Real.sqrt lam * dist x y) ∧
      ∀ i t (x y : Fin d → ℝ), |dX (cutLam χ ζ k lam) i (t, x) -
        dX (cutLam χ ζ k lam) i (t, y)| ≤ A * lam * dist x y := by
  have hχ1' : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hχd : ContDiff ℝ 1 (deriv χ) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) χ from hχ)).2.2
  have hχc : HasCompactSupport χ := HasCompactSupport.intro (isCompact_closedBall 0 1)
    fun s hs => hχ1 s (by
      rw [mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at hs; exact hs.le)
  obtain ⟨c0, hc0⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨c1, hc1⟩ := hχd.continuous.bounded_above_of_compact_support hχc.deriv
  obtain ⟨c2, hc2⟩ := (hχd.continuous_deriv le_rfl).bounded_above_of_compact_support
    hχc.deriv.deriv
  simp only [Real.norm_eq_abs] at hc0 hc1 hc2
  have hc00 : 0 ≤ c0 := (abs_nonneg _).trans (hc0 0)
  have hc10 : 0 ≤ c1 := (abs_nonneg _).trans (hc1 0)
  have hc20 : 0 ≤ c2 := (abs_nonneg _).trans (hc2 0)
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by norm_num)
  have hζc := hasCompactSupport_of_far hζR
  obtain ⟨Bz, Lz, hBz, hLz, hzB, hzL⟩ := exists_bound_lip_of_contDiff hζ1 hζc
  have hDζ : ∀ i, ContDiff ℝ 1 (dX ζ i) := fun i =>
    (hζ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hDζR : ∀ i z, R < ‖z‖ → dX ζ i z = 0 := fun i z hz =>
    dX_eq_zero_of_open (isOpen_lt continuous_const continuous_norm) (fun y hy => hζR y hy) i hz
  choose BD LD hBD hLD hDB hDL using fun i =>
    exists_bound_lip_of_contDiff (hDζ i) (hasCompactSupport_of_far (hDζR i))
  obtain ⟨BT, hBT⟩ := (hζ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hζc.fderiv (𝕜 := ℝ))
  have hBT0 : 0 ≤ BT := (norm_nonneg _).trans (hBT 0)
  have hTζ : ∀ z, |dT ζ z| ≤ BT := fun z => by
    rw [dT, ← Real.norm_eq_abs]
    refine ((fderiv ℝ ζ z).le_opNorm dirT).trans ?_
    have : ‖(dirT : ℝ × (Fin d → ℝ))‖ ≤ 1 := by simp [dirT, Prod.norm_def]
    nlinarith [hBT z, norm_nonneg (fderiv ℝ ζ z)]
  set SBD := ∑ i, BD i
  set SLD := ∑ i, LD i
  have hSBD : ∀ i, BD i ≤ SBD := fun i =>
    Finset.single_le_sum (fun i _ => hBD i) (Finset.mem_univ i)
  have hSLD : ∀ i, LD i ≤ SLD := fun i =>
    Finset.single_le_sum (fun i _ => hLD i) (Finset.mem_univ i)
  have hSBD0 : 0 ≤ SBD := Finset.sum_nonneg fun i _ => hBD i
  have hSLD0 : 0 ≤ SLD := Finset.sum_nonneg fun i _ => hLD i
  set A := c0 * Bz + c0 * BT + (c1 * Bz + c0 * SBD) + (c1 * Bz + c0 * Lz) +
    (c2 * Bz + c1 * Lz + c1 * SBD + c0 * SLD)
  have hA : ∀ a ∈ [c0 * Bz, c0 * BT, c1 * Bz + c0 * SBD, c1 * Bz + c0 * Lz,
      c2 * Bz + c1 * Lz + c1 * SBD + c0 * SLD], a ≤ A ∧ 0 ≤ a := by
    have := mul_nonneg hc00 hBz; have := mul_nonneg hc00 hBT0; have := mul_nonneg hc10 hBz
    have := mul_nonneg hc00 hSBD0; have := mul_nonneg hc00 hLz; have := mul_nonneg hc20 hBz
    have := mul_nonneg hc10 hLz; have := mul_nonneg hc10 hSBD0; have := mul_nonneg hc00 hSLD0
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, A]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hA
  obtain ⟨⟨hA1, -⟩, ⟨hA2, -⟩, ⟨hA3, -⟩, ⟨hA4, -⟩, ⟨hA5, -⟩⟩ := hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A, hA0, fun lam hlam => ?_⟩
  set s := Real.sqrt lam with hs_def
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hlam
  have hs0 : 0 < s := by linarith
  have hss : s * s = lam := Real.mul_self_sqrt (by linarith)
  have hsl : s ≤ lam := by nlinarith
  have hdχ := hχ1'.differentiable one_ne_zero
  have hdχd := hχd.differentiable one_ne_zero
  have hdζ := hζ1.differentiable one_ne_zero
  have hkd : ∀ x y : Fin d → ℝ, |s * x k - s * y k| ≤ s * dist x y := fun x y => by
    rw [← mul_sub, abs_mul, abs_of_pos hs0, ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y k) hs0.le
  have hχL : ∀ x y : Fin d → ℝ, |χ (s * x k) - χ (s * y k)| ≤ s * c1 * dist x y :=
    fun x y => (abs_sub_le_of_deriv_le hdχ hc1 _ _).trans (by nlinarith [hkd x y])
  have hχdL : ∀ x y : Fin d → ℝ, |deriv χ (s * x k) - deriv χ (s * y k)| ≤
      s * c2 * dist x y :=
    fun x y => (abs_sub_le_of_deriv_le hdχd hc2 _ _).trans (by nlinarith [hkd x y])
  have he : ∀ i, |(Pi.single i (1 : ℝ) : Fin d → ℝ) k| ≤ 1 := fun i => by
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have hηeq : ∀ z, cutLam χ ζ k lam z = χ (s * z.2 k) * ζ z := fun z => rfl
  refine ⟨?_, fun z hz => ?_, fun z hz => ?_, fun z => ?_, fun z => ?_, fun i z => ?_,
    fun t x y => ?_, fun i t x y => ?_⟩
  · rw [cutLam_eq]
    exact (hχ.comp (coordMap k s).contDiff).mul hζ
  · rw [hηeq, hζR z hz, mul_zero]
  · rw [hηeq, hχ1 _ ?_, zero_mul]
    rw [abs_mul, abs_of_pos hs0]
    have := (div_le_iff₀ hs0).1 hz
    linarith
  · rw [hηeq, abs_mul]
    exact (mul_le_mul (hc0 _) (hzB z) (abs_nonneg _) hc00).trans hA1
  · rw [dT_cutLam hdχ hdζ, abs_mul]
    exact (mul_le_mul (hc0 _) (hTζ z) (abs_nonneg _) hc00).trans hA2
  · rw [dX_cutLam hdχ hdζ]
    have h1 : |deriv χ (s * z.2 k) * (s * (Pi.single i (1 : ℝ) : Fin d → ℝ) k) * ζ z| ≤
        c1 * s * Bz := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hs0]
      have := mul_le_mul (hc1 (s * z.2 k)) (mul_le_of_le_one_right hs0.le (he i))
        (mul_nonneg hs0.le (abs_nonneg _)) hc10
      exact mul_le_mul this (hzB z) (abs_nonneg _) (by positivity)
    have h2 : |χ (s * z.2 k) * dX ζ i z| ≤ c0 * SBD := by
      rw [abs_mul]
      exact mul_le_mul (hc0 _) ((hDB i z).trans (hSBD i)) (abs_nonneg _) hc00
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have h3 : c0 * SBD ≤ c0 * SBD * s := le_mul_of_one_le_right (mul_nonneg hc00 hSBD0) hs1
    have h4 := mul_le_mul_of_nonneg_right hA3 hs0.le
    have h5 : c1 * s * Bz + c0 * SBD * s = (c1 * Bz + c0 * SBD) * s := by ring
    linarith
  · have e := lip_mul_of_vanish (S := univ) (a := fun x : Fin d → ℝ => χ (s * x k))
      (b := fun x => ζ (t, x)) hc00 hBz (by positivity) hLz
      (fun x hx => absurd (mem_univ x) hx) (fun x => hc0 _) (fun x y => hχL x y)
      (fun x _ => hzB (t, x)) (fun x _ y _ => hzL t x y) x y
    refine e.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    have h3 : c0 * Lz ≤ c0 * Lz * s := le_mul_of_one_le_right (mul_nonneg hc00 hLz) hs1
    have h4 := mul_le_mul_of_nonneg_right hA4 hs0.le
    have h5 : s * c1 * Bz + c0 * Lz * s = (c1 * Bz + c0 * Lz) * s := by ring
    linarith
  · rw [dX_cutLam hdχ hdζ, dX_cutLam hdχ hdζ]
    set e := (Pi.single i (1 : ℝ) : Fin d → ℝ) k
    have e1 := lip_mul_of_vanish (S := univ) (a := fun x : Fin d → ℝ => deriv χ (s * x k))
      (b := fun x => ζ (t, x)) hc10 hBz (by positivity) hLz
      (fun x hx => absurd (mem_univ x) hx) (fun x => hc1 _) (fun x y => hχdL x y)
      (fun x _ => hzB (t, x)) (fun x _ y _ => hzL t x y) x y
    have e2 := lip_mul_of_vanish (S := univ) (a := fun x : Fin d → ℝ => χ (s * x k))
      (b := fun x => dX ζ i (t, x)) hc00 (hBD i) (by positivity) (hLD i)
      (fun x hx => absurd (mem_univ x) hx) (fun x => hc0 _) (fun x y => hχL x y)
      (fun x _ => hDB i (t, x)) (fun x _ y _ => hDL i t x y) x y
    have hd := dist_nonneg (x := x) (y := y)
    have hse : |s * e| ≤ s := by
      rw [abs_mul, abs_of_pos hs0]; exact mul_le_of_le_one_right hs0.le (he i)
    have heq : deriv χ (s * (t, x).2 k) * (s * e) * ζ (t, x) + χ (s * (t, x).2 k) *
          dX ζ i (t, x) - (deriv χ (s * (t, y).2 k) * (s * e) * ζ (t, y) +
          χ (s * (t, y).2 k) * dX ζ i (t, y)) =
        (s * e) * (deriv χ (s * x k) * ζ (t, x) - deriv χ (s * y k) * ζ (t, y)) +
          (χ (s * x k) * dX ζ i (t, x) - χ (s * y k) * dX ζ i (t, y)) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have t1 := mul_le_mul hse e1 (abs_nonneg _) hs0.le
    have hc : s * (s * c2 * Bz + c1 * Lz) + (s * c1 * BD i + c0 * LD i) ≤
        (c2 * Bz + c1 * Lz + c1 * SBD + c0 * SLD) * lam := by
      have g1 := mul_le_mul_of_nonneg_left (hSBD i) (mul_nonneg hs0.le hc10)
      have g2 := mul_le_mul_of_nonneg_left (hSLD i) hc00
      have h1 : s * (s * c2 * Bz) = c2 * Bz * lam := by rw [← hss]; ring
      have h2 : s * (c1 * Lz) ≤ c1 * Lz * lam := by
        rw [mul_comm s]
        exact mul_le_mul_of_nonneg_left hsl (mul_nonneg hc10 hLz)
      have h3 : s * c1 * SBD ≤ c1 * SBD * lam := by
        rw [mul_assoc, mul_comm _ lam]
        exact mul_le_mul_of_nonneg_right hsl (mul_nonneg hc10 hSBD0)
      have h4 : c0 * SLD ≤ c0 * SLD * lam := le_mul_of_one_le_right (mul_nonneg hc00 hSLD0) hlam
      have h5 : s * (s * c2 * Bz + c1 * Lz) + (s * c1 * BD i + c0 * LD i) =
          s * (s * c2 * Bz) + s * (c1 * Lz) + s * c1 * BD i + c0 * LD i := by ring
      have h6 : (c2 * Bz + c1 * Lz + c1 * SBD + c0 * SLD) * lam =
          c2 * Bz * lam + c1 * Lz * lam + c1 * SBD * lam + c0 * SLD * lam := by ring
      linarith
    calc _ ≤ s * ((s * c2 * Bz + c1 * Lz) * dist x y) +
          (s * c1 * BD i + c0 * LD i) * dist x y := add_le_add t1 e2
      _ = (s * (s * c2 * Bz + c1 * Lz) + (s * c1 * BD i + c0 * LD i)) * dist x y := by ring
      _ ≤ A * lam * dist x y := by
          refine mul_le_mul_of_nonneg_right (hc.trans ?_) hd
          exact mul_le_mul_of_nonneg_right hA5 (by linarith)

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
