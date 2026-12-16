/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma627.Conditional

/-!
# Interpolation on half-balls

For `G_r = B_r(x₀) ∩ ℝⁿ₊` and `u ∈ C²` near `G_{2R}` with `|u| ≤ M₀` and `D²u` (coordinate
entries) `α`-Hölder with constant `H₂` on `G_{2R}`:
`R² |D²u| ≤ 4096 (M₀ + R^{2+α} H₂)` on `G_{7R/4}` (second difference quotients along `eᵢ` and
`eᵢ + eⱼ`, which point into `ℝ̄ⁿ₊`), and `R |Du| ≤ 4096 (M₀ + R^{2+α} H₂)` on `G_{3R/2}`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.interp_d2`
* `ReactionDiffusionLib.ObliqueProblem.Lemma629.interp_d1`
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric
open scoped NNReal

/-- **Second difference quotient.** -/
theorem exists_second_diff {g g' g'' : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hg : ∀ s ∈ Icc 0 (2 * h), HasDerivAt g (g' s) s ∧ HasDerivAt g' (g'' s) s) :
    ∃ η ∈ Ioo 0 (2 * h), g (2 * h) - 2 * g h + g 0 = h ^ 2 * g'' η := by
  have hψ : ∀ s ∈ Icc 0 h, HasDerivAt (fun s ↦ g (s + h) - g s) (g' (s + h) - g' s) s := by
    intro s hs
    have h1 := (hg (s + h) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
    have h2 := (hg s ⟨hs.1, by linarith [hs.2]⟩).1
    exact ((h1.comp s ((hasDerivAt_id s).add_const h)).sub h2).congr_deriv (by simp)
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun s ↦ g (s + h) - g s)
    (fun s ↦ g' (s + h) - g' s) hh
    (fun s hs ↦ (hψ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hψ s (Ioo_subset_Icc_self hs))
  have hg' : ∀ s ∈ Icc ξ (ξ + h), HasDerivAt g' (g'' s) s := fun s hs ↦
    (hg s ⟨by linarith [hξ.1, hs.1], by linarith [hξ.2, hs.2]⟩).2
  obtain ⟨η, hη, hηe⟩ := exists_hasDerivAt_eq_slope g' g'' (by linarith : ξ < ξ + h)
    (fun s hs ↦ (hg' s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hg' s (Ioo_subset_Icc_self hs))
  refine ⟨η, ⟨by linarith [hξ.1, hη.1], by linarith [hξ.2, hη.2]⟩, ?_⟩
  simp only [zero_add, sub_zero] at hξe
  rw [show ξ + h - ξ = h by ring] at hηe
  rw [eq_div_iff hh.ne'] at hξe hηe
  have e2 : h + h = 2 * h := by ring
  simp only [e2] at hξe
  nlinarith [hξe, hηe]

variable {m : ℕ}

/-- Derivatives along a line, for `u ∈ C²` on an open set. -/
theorem hasDerivAt_line {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    {y v : EuclideanSpace ℝ (Fin (m + 1))} {s : ℝ} (hp : y + s • v ∈ Ω) :
    HasDerivAt (fun s ↦ u (y + s • v)) (fderiv ℝ u (y + s • v) v) s ∧
      HasDerivAt (fun s ↦ fderiv ℝ u (y + s • v) v)
        (fderiv ℝ (fderiv ℝ u) (y + s • v) v v) s := by
  have hc := hu.contDiffAt (hΩ.mem_nhds hp)
  have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add y
  refine ⟨(hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hline, ?_⟩
  have h2 := ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt s hline
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s h2)

theorem d2_eq_fderiv (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (x) (i j : Fin (m + 1)) :
    d2 u x i j = fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) := by
  simp [d2, iteratedFDeriv_two_apply]

section Half

variable {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R M₀ H₂ : ℝ} {α : ℝ≥0}

/-- The quadratic form `D²u(y)(v, v)` for `v = eᵢ + eⱼ`. -/
theorem fderiv_fderiv_add_add (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (y) (i j : Fin (m + 1)) :
    fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1 + EuclideanSpace.single j 1) =
      d2 u y i i + d2 u y i j + d2 u y j i + d2 u y j j := by
  simp only [d2_eq_fderiv, map_add, FunLike.coe_add, Pi.add_apply]
  ring

/-- **Interpolation for `D²u`.** -/
theorem interp_d2 (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hR : 0 < R)
    (hB : ball x₀ (2 * R) ∩ upper m ⊆ Ω) (hM : ∀ x ∈ ball x₀ (2 * R) ∩ upper m, |u x| ≤ M₀)
    (hH : ∀ i j, ∀ y ∈ ball x₀ (2 * R) ∩ upper m, ∀ z ∈ ball x₀ (2 * R) ∩ upper m,
      |d2 u y i j - d2 u z i j| ≤ H₂ * dist y z ^ (α : ℝ)) (hH₂ : 0 ≤ H₂) :
    ∀ y ∈ ball x₀ (7 / 4 * R) ∩ upper m, ∀ i j,
      R ^ 2 * |d2 u y i j| ≤ 4096 * (M₀ + R ^ (2 + (α : ℝ)) * H₂) := by
  intro y hy
  set h := R / 16 with hh
  have hh0 : 0 < h := by positivity
  have hM0 : 0 ≤ M₀ := le_trans (abs_nonneg _) (hM y ⟨ball_subset_ball (by linarith) hy.1, hy.2⟩)
  have hRα : R ^ (2 + (α : ℝ)) = R ^ 2 * R ^ (α : ℝ) := by
    rw [Real.rpow_add hR, Real.rpow_two]
  -- the quadratic form along `v` with `‖v‖ ≤ 2` and `0 ≤ vₙ`
  have key : ∀ v : EuclideanSpace ℝ (Fin (m + 1)), ‖v‖ ≤ 2 → 0 ≤ v (Fin.last m) →
      ∀ c : ℝ, 0 ≤ c → (∀ z ∈ ball x₀ (2 * R) ∩ upper m,
        |fderiv ℝ (fderiv ℝ u) z v v - fderiv ℝ (fderiv ℝ u) y v v| ≤
          c * H₂ * dist z y ^ (α : ℝ)) →
      R ^ 2 * |fderiv ℝ (fderiv ℝ u) y v v| ≤ 1024 * M₀ + c * (R ^ 2 * R ^ (α : ℝ) * H₂) := by
    intro v hv hvn c hc hQ
    have hmem : ∀ s ∈ Icc 0 (2 * h), y + s • v ∈ ball x₀ (2 * R) ∩ upper m := by
      intro s hs
      refine ⟨?_, ?_⟩
      · rw [mem_ball]
        have h1 : dist (y + s • v) y ≤ 2 * h * 2 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg hs.1]
          exact mul_le_mul hs.2 hv (norm_nonneg _) (by linarith)
        have h2 := dist_triangle (y + s • v) y x₀
        have h3 : dist y x₀ < 7 / 4 * R := hy.1
        linarith
      · change 0 < (y + s • v) (Fin.last m)
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have := hy.2
        change 0 < y (Fin.last m) at this
        nlinarith [hs.1]
    obtain ⟨η, hη, he⟩ := exists_second_diff (g := fun s ↦ u (y + s • v))
      (g' := fun s ↦ fderiv ℝ u (y + s • v) v)
      (g'' := fun s ↦ fderiv ℝ (fderiv ℝ u) (y + s • v) v v) hh0
      (fun s hs ↦ hasDerivAt_line hΩ hu (hB (hmem s hs)))
    have hz := hmem η (Ioo_subset_Icc_self hη)
    have hb1 : |u (y + (2 * h) • v)| ≤ M₀ := hM _ (hmem _ ⟨by positivity, le_rfl⟩)
    have hb2 : |u (y + h • v)| ≤ M₀ := hM _ (hmem _ ⟨hh0.le, by linarith⟩)
    have hb3 : |u (y + (0 : ℝ) • v)| ≤ M₀ := hM _ (hmem _ ⟨le_rfl, by positivity⟩)
    have hsum : h ^ 2 * |fderiv ℝ (fderiv ℝ u) (y + η • v) v v| ≤ 4 * M₀ := by
      rw [← abs_of_pos (by positivity : 0 < h ^ 2), ← abs_mul, ← he]
      calc |u (y + (2 * h) • v) - 2 * u (y + h • v) + u (y + (0 : ℝ) • v)|
          ≤ |u (y + (2 * h) • v)| + 2 * |u (y + h • v)| + |u (y + (0 : ℝ) • v)| := by
            have := abs_add_le (u (y + (2 * h) • v) - 2 * u (y + h • v)) (u (y + (0 : ℝ) • v))
            have := abs_sub (u (y + (2 * h) • v)) (2 * u (y + h • v))
            rw [abs_mul, abs_two] at this
            linarith
        _ ≤ 4 * M₀ := by linarith
    have hdist : dist (y + η • v) y ≤ R := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hη.1]
      have := hη.2
      nlinarith [norm_nonneg v]
    have hdα : dist (y + η • v) y ^ (α : ℝ) ≤ R ^ (α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg hdist (by positivity)
    have hQ' := (hQ _ hz).trans (mul_le_mul_of_nonneg_left hdα (by positivity))
    have htri := abs_sub_abs_le_abs_sub (fderiv ℝ (fderiv ℝ u) y v v)
      (fderiv ℝ (fderiv ℝ u) (y + η • v) v v)
    rw [abs_sub_comm] at htri
    have hR2 : R ^ 2 = 256 * h ^ 2 := by rw [hh]; ring
    have : R ^ 2 * |fderiv ℝ (fderiv ℝ u) (y + η • v) v v| ≤ 1024 * M₀ := by
      rw [hR2]; nlinarith
    nlinarith [sq_nonneg R]
  have hsing : ∀ k : Fin (m + 1), ‖(EuclideanSpace.single k (1 : ℝ) :
      EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := fun k ↦ by simp
  have hlastnn : ∀ k : Fin (m + 1), 0 ≤ (EuclideanSpace.single k (1 : ℝ) :
      EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) := fun k ↦ by
    by_cases hk : k = Fin.last m <;> simp [hk]
  have hyG : y ∈ ball x₀ (2 * R) ∩ upper m := ⟨ball_subset_ball (by linarith) hy.1, hy.2⟩
  have hdiag : ∀ k, R ^ 2 * |d2 u y k k| ≤ 1024 * M₀ + 1 * (R ^ 2 * R ^ (α : ℝ) * H₂) := by
    intro k
    rw [d2_eq_fderiv]
    refine key _ (by rw [hsing]; norm_num) (hlastnn k) 1 zero_le_one fun z hz ↦ ?_
    rw [← d2_eq_fderiv, ← d2_eq_fderiv, one_mul]
    exact hH k k z hz y hyG
  intro i j
  have hsym : d2 u y j i = d2 u y i j := by
    have hc := hu.contDiffAt (hΩ.mem_nhds (hB hyG))
    have := hc.isSymmSndFDerivAt (by simp) (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1)
    rw [d2_eq_fderiv, d2_eq_fderiv]
    exact this
  have hmix := key (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)
    ((norm_add_le _ _).trans (by rw [hsing, hsing]; norm_num))
    (by rw [PiLp.add_apply]; exact add_nonneg (hlastnn i) (hlastnn j)) 4 (by norm_num)
    (fun z hz ↦ by
      rw [fderiv_fderiv_add_add, fderiv_fderiv_add_add]
      have h1 := hH i i z hz y hyG
      have h2 := hH i j z hz y hyG
      have h3 := hH j i z hz y hyG
      have h4 := hH j j z hz y hyG
      have a1 := abs_add_le ((d2 u z i i - d2 u y i i) + (d2 u z i j - d2 u y i j) +
        (d2 u z j i - d2 u y j i)) (d2 u z j j - d2 u y j j)
      have a2 := abs_add_le ((d2 u z i i - d2 u y i i) + (d2 u z i j - d2 u y i j))
        (d2 u z j i - d2 u y j i)
      have a3 := abs_add_le (d2 u z i i - d2 u y i i) (d2 u z i j - d2 u y i j)
      calc _ = |(d2 u z i i - d2 u y i i) + (d2 u z i j - d2 u y i j) +
            (d2 u z j i - d2 u y j i) + (d2 u z j j - d2 u y j j)| := by ring_nf
        _ ≤ 4 * H₂ * dist z y ^ (α : ℝ) := by linarith)
  rw [fderiv_fderiv_add_add, hsym] at hmix
  have hi := hdiag i
  have hj := hdiag j
  have hab : 2 * |d2 u y i j| ≤ |d2 u y i i + d2 u y i j + d2 u y i j + d2 u y j j| +
      |d2 u y i i| + |d2 u y j j| := by
    have := abs_sub (d2 u y i i + d2 u y i j + d2 u y i j + d2 u y j j)
      (d2 u y i i + d2 u y j j)
    rw [show d2 u y i i + d2 u y i j + d2 u y i j + d2 u y j j - (d2 u y i i + d2 u y j j) =
      2 * d2 u y i j by ring, abs_mul, abs_two] at this
    linarith [abs_add_le (d2 u y i i) (d2 u y j j)]
  have hpos : 0 ≤ R ^ 2 * R ^ (α : ℝ) * H₂ := by positivity
  rw [hRα]
  nlinarith [sq_nonneg R]

/-- **Interpolation for `Du`.** -/
theorem interp_d1 (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hR : 0 < R)
    (hB : ball x₀ (2 * R) ∩ upper m ⊆ Ω) (hM : ∀ x ∈ ball x₀ (2 * R) ∩ upper m, |u x| ≤ M₀)
    (hH : ∀ i j, ∀ y ∈ ball x₀ (2 * R) ∩ upper m, ∀ z ∈ ball x₀ (2 * R) ∩ upper m,
      |d2 u y i j - d2 u z i j| ≤ H₂ * dist y z ^ (α : ℝ)) (hH₂ : 0 ≤ H₂) :
    ∀ y ∈ ball x₀ (3 / 2 * R) ∩ upper m, ∀ i,
      R * |fderiv ℝ u y (EuclideanSpace.single i 1)| ≤ 4096 * (M₀ + R ^ (2 + (α : ℝ)) * H₂) := by
  intro y hy i
  have h2 := interp_d2 hΩ hu hR hB hM hH hH₂
  set h := R / 16 with hh
  have hh0 : 0 < h := by positivity
  set v : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i 1 with hv
  have hvn : ‖v‖ = 1 := by simp [hv]
  have hvl : 0 ≤ v (Fin.last m) := by by_cases hk : i = Fin.last m <;> simp [hv, hk]
  have hmem : ∀ s ∈ Icc 0 h, y + s • v ∈ ball x₀ (7 / 4 * R) ∩ upper m := by
    intro s hs
    refine ⟨?_, ?_⟩
    · rw [mem_ball]
      have h1 : dist (y + s • v) y ≤ h := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1,
          hvn, mul_one]
        exact hs.2
      have h2 := dist_triangle (y + s • v) y x₀
      have h3 : dist y x₀ < 3 / 2 * R := hy.1
      linarith
    · change 0 < (y + s • v) (Fin.last m)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have := hy.2
      change 0 < y (Fin.last m) at this
      nlinarith [hs.1]
  have hsub : ball x₀ (7 / 4 * R) ∩ upper m ⊆ ball x₀ (2 * R) ∩ upper m :=
    fun z hz ↦ ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  have hd : ∀ s ∈ Icc 0 h, HasDerivAt (fun s ↦ u (y + s • v)) (fderiv ℝ u (y + s • v) v) s ∧
      HasDerivAt (fun s ↦ fderiv ℝ u (y + s • v) v) (fderiv ℝ (fderiv ℝ u) (y + s • v) v v) s :=
    fun s hs ↦ hasDerivAt_line hΩ hu (hB (hsub (hmem s hs)))
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun s ↦ u (y + s • v))
    (fun s ↦ fderiv ℝ u (y + s • v) v) hh0
    (fun s hs ↦ (hd s hs).1.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (Ioo_subset_Icc_self hs)).1)
  have hd' : ∀ s ∈ Icc 0 ξ, s ∈ Icc 0 h := fun s hs ↦ ⟨hs.1, hs.2.trans hξ.2.le⟩
  obtain ⟨ζ, hζ, hζe⟩ := exists_hasDerivAt_eq_slope (fun s ↦ fderiv ℝ u (y + s • v) v)
    (fun s ↦ fderiv ℝ (fderiv ℝ u) (y + s • v) v v) hξ.1
    (fun s hs ↦ (hd s (hd' s hs)).2.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (hd' s (Ioo_subset_Icc_self hs))).2)
  simp only [zero_smul, add_zero, sub_zero] at hξe hζe
  rw [eq_div_iff hh0.ne'] at hξe
  rw [eq_div_iff hξ.1.ne'] at hζe
  have hb1 : |u (y + h • v)| ≤ M₀ := hM _ (hsub (hmem _ ⟨hh0.le, le_rfl⟩))
  have hb0 : |u y| ≤ M₀ := hM _ ⟨ball_subset_ball (by linarith) hy.1, hy.2⟩
  have hζmem := hmem ζ ⟨hζ.1.le, hζ.2.le.trans hξ.2.le⟩
  have hU := h2 _ hζmem i i
  rw [d2_eq_fderiv] at hU
  have hA : h * |fderiv ℝ u (y + ξ • v) v| ≤ 2 * M₀ := by
    rw [← abs_of_pos hh0, ← abs_mul, mul_comm, hξe]
    have := abs_sub (u (y + h • v)) (u y)
    linarith
  have hB' : |fderiv ℝ u (y + ξ • v) v - fderiv ℝ u y v| ≤
      ξ * |fderiv ℝ (fderiv ℝ u) (y + ζ • v) v v| := by
    rw [← hζe, abs_mul, abs_of_pos hξ.1, mul_comm]
  have htri := abs_sub_abs_le_abs_sub (fderiv ℝ u y v) (fderiv ℝ u (y + ξ • v) v)
  rw [abs_sub_comm] at htri
  have hR2 : R = 16 * h := by rw [hh]; ring
  have hM0 : 0 ≤ M₀ := le_trans (abs_nonneg _) hb0
  have hW : 0 ≤ M₀ + R ^ (2 + (α : ℝ)) * H₂ := by positivity
  have hξh : ξ ≤ h := hξ.2.le
  -- `R |g'(0)| ≤ 16 (2M₀) + 16 h ξ |g''| ≤ 32 M₀ + R² |g''| / 16`
  rw [← hv] at hU
  set X := |fderiv ℝ (fderiv ℝ u) (y + ζ • v) v v| with hX
  have hX0 : 0 ≤ X := abs_nonneg _
  have e1 : R * |fderiv ℝ u y v| ≤ 16 * (h * |fderiv ℝ u (y + ξ • v) v|) +
      16 * h * (ξ * X) := by
    rw [hR2]
    have := mul_le_mul_of_nonneg_left (htri.trans (by linarith : _ ≤ ξ * X)) hh0.le
    nlinarith
  have e2 : 16 * h * (ξ * X) ≤ R ^ 2 * X / 16 := by
    rw [hR2]
    have := mul_le_mul_of_nonneg_right hξh hX0
    nlinarith
  have hp : 0 ≤ R ^ (2 + (α : ℝ)) * H₂ := by positivity
  linarith

/-- **Lipschitz bound from coordinate derivative bounds** on a convex set. -/
theorem abs_sub_le_of_hasFDerivAt {k : ℕ} {s : Set (EuclideanSpace ℝ (Fin k))}
    (hs : Convex ℝ s) {F : EuclideanSpace ℝ (Fin k) → ℝ}
    {F' : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ} {U : ℝ}
    (hF : ∀ x ∈ s, HasFDerivAt F (F' x) x)
    (hU : ∀ x ∈ s, ∀ j, |F' x (EuclideanSpace.single j 1)| ≤ U) {y z} (hy : y ∈ s)
    (hz : z ∈ s) : |F y - F z| ≤ k * U * dist y z := by
  have hb : ∀ x ∈ s, ‖F' x‖ ≤ k * U := by
    intro x hx
    refine (norm_le_sum_abs_apply_single (F' x)).trans ?_
    calc ∑ j, |F' x (EuclideanSpace.single j 1)| ≤ ∑ _j : Fin k, U :=
          Finset.sum_le_sum fun j _ ↦ hU x hx j
      _ = k * U := by simp
  have := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx ↦ (hF x hx).hasFDerivWithinAt) hb hz hy
  rwa [Real.norm_eq_abs, ← dist_eq_norm] at this

end Half

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
