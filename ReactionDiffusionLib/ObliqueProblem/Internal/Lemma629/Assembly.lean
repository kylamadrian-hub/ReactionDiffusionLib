/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Holder

/-!
# Weighted assembly for Gilbarg–Trudinger Lemma 6.29

From the local estimate `Lemma629.LocalEst` (frozen coefficients on half-balls, with an
`ε₀`-small multiple of the Hölder constant of `D²u` on the doubled half-ball on the right) we
derive the partially interior estimate (6.73), as in GT Theorem 6.2 / Lemma 6.4 (pp. 90–93)
and Lemma 6.27 (p. 125):

* for `ε > 0` put `w = d - ε` (`d_x = dist (x, ∂Ω - T)`), so that `{w > 0}` has compact closure
  in `Ω ∪ T` and the weighted Hölder seminorm `Q` of `D²u` with weight `w` is finite;
* at each `x` with `w x > 0` take the half-ball (or ball) of radius `R ≈ μ w x` given by the
  covering of Lemma 6.27, `μ = min 1 (r₀ / diam)`; the local estimate gives
  `Q ≤ B + Q / 2` with `B` independent of `ε`, hence `Q ≤ 2 B`;
* let `ε = d_x / 2`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.exists_center_radius'`: the covering step.
* `ReactionDiffusionLib.ObliqueProblem.Lemma629.local_step`: the local estimate at a point.
* `ReactionDiffusionLib.ObliqueProblem.Lemma629.assembly`: (6.73) from `LocalEst`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric
open scoped NNReal

variable {m : ℕ}

/-- **Choice of centre and radius** (as `Lemma627.exists_center_radius`, recording which of the
two cases occurs). -/
theorem exists_center_radius' {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {T : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) (hΩH : Ω ⊆ upper m)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) {δ : ℝ} (hδ : 0 < δ)
    (hfr : ∀ z ∈ frontier Ω, dist x z < δ → z ∈ Lemma627.flatEmbed m '' T) :
    ∃ x₀ : EuclideanSpace ℝ (Fin (m + 1)), ∃ R : ℝ, 0 < R ∧ δ ≤ 16 * R ∧ R ≤ δ / 4 ∧
      (x₀ (Fin.last m) = 0 ∨ 2 * R ≤ x₀ (Fin.last m)) ∧
      ball x₀ (2 * R) ∩ upper m ⊆ Ω ∧ Lemma627.flatEmbed m ⁻¹' ball x₀ (2 * R) ⊆ T ∧
      dist x x₀ < R ∧ ∀ y, dist y x < δ / 16 → y ∈ ball x₀ R := by
  have hxn : 0 < x (Fin.last m) := hΩH hx
  by_cases hcase : δ / 8 ≤ x (Fin.last m)
  · obtain ⟨h1, h2⟩ := Lemma627.halfBall_subset (x₀ := x) (r := 2 * (δ / 16)) hΩ hΩH hx
      (by rw [dist_self]; positivity) (by rw [dist_self]; linarith) hfr
    refine ⟨x, δ / 16, by positivity, by linarith, by linarith, Or.inr (by linarith), h1, h2,
      by rw [dist_self]; positivity, fun y hyx ↦ ?_⟩
    rw [mem_ball]
    exact hyx
  · push Not at hcase
    have hd := Lemma627.dist_flatEmbed_tangential x
    rw [abs_of_pos hxn] at hd
    obtain ⟨h1, h2⟩ := Lemma627.halfBall_subset
      (x₀ := Lemma627.flatEmbed m (Lemma627.tangential x)) (r := 2 * (δ / 4))
      hΩ hΩH hx (by rw [hd]; linarith) (by rw [hd]; linarith) hfr
    refine ⟨_, δ / 4, by positivity, by linarith, le_rfl, Or.inl (by simp), h1, h2,
      by rw [hd]; linarith, fun y hyx ↦ ?_⟩
    rw [mem_ball]
    have := dist_triangle y x (Lemma627.flatEmbed m (Lemma627.tangential x))
    linarith

/-- A coordinate entry of a bilinear map is bounded by its norm. -/
theorem abs_apply_single_le (L : ContinuousMultilinearMap ℝ
    (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ) (i j : Fin (m + 1)) :
    |L ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ ‖L‖ := by
  have := L.le_opNorm ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  simpa [Fin.prod_univ_two] using this

section Step

variable {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}
  {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
  {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
  {c u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {β : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))}
  {γ φ : EuclideanSpace ℝ (Fin m) → ℝ}
  {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
  {M₀ Mφ Mf : ℝ} {α : ℝ≥0} {lam Lam κ : ℝ}

/-- **The local estimate at a point**, for a weight `w` that is `1`-Lipschitz from below and
below `dist (·, ∂Ω - T)`, given a bound `Q` for the `w`-weighted Hölder quotients of `D²u`. -/
theorem local_step {ε₀ K r₀ μ : ℝ} (hloc : LocalEstAt m α lam Lam κ ε₀ K r₀) (hε₀ : 0 ≤ ε₀)
    (hH : Hyp α lam Lam κ Ω T a b c u β γ φ Du M₀ Mφ Mf)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμr : ∀ x ∈ Ω, μ * w x ≤ r₀) (hw : ∀ x y, w x - dist x y ≤ w y)
    (hfr : ∀ x ∈ Ω, ∀ z ∈ frontier Ω, dist x z < w x → z ∈ Lemma627.flatEmbed m '' T)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (HQ : ∀ x ∈ Ω, 0 < w x → ∀ y ∈ Ω, 0 < w y → ∀ i j,
      min (w x) (w y) ^ (2 + (α : ℝ)) * |d2 u x i j - d2 u y i j| ≤ Q * dist x y ^ (α : ℝ))
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) (hwx : 0 < w x) :
    ∃ R : ℝ, μ * w x / 64 ≤ R ∧ ∀ y ∈ Ω, dist y x < μ * w x / 64 → ∀ i j,
      R * |fderiv ℝ u y (EuclideanSpace.single i 1)| ≤
        K * (M₀ + Mφ + Mf) + ε₀ * (μ ^ (2 + (α : ℝ)) * Q) ∧
      R ^ 2 * |d2 u y i j| ≤ K * (M₀ + Mφ + Mf) + ε₀ * (μ ^ (2 + (α : ℝ)) * Q) ∧
      ∀ z ∈ Ω, dist z x < μ * w x / 64 → R ^ (2 + (α : ℝ)) * |d2 u y i j - d2 u z i j| ≤
        (K * (M₀ + Mφ + Mf) + ε₀ * (μ ^ (2 + (α : ℝ)) * Q)) * dist y z ^ (α : ℝ) := by
  unfold LocalEstAt at hloc
  set s := μ * w x with hs_def
  have hs : 0 < s := mul_pos hμ0 hwx
  have hsw : s ≤ w x := by
    calc s ≤ 1 * w x := mul_le_mul_of_nonneg_right hμ1 hwx.le
      _ = w x := one_mul _
  have hfr' : ∀ z ∈ frontier Ω, dist x z < s / 4 → z ∈ Lemma627.flatEmbed m '' T :=
    fun z hz hzx ↦ hfr x hx z hz (by linarith)
  obtain ⟨x₀, R, hR, h16, hR4, hcase, hB, hT, hxx₀, hcov⟩ :=
    exists_center_radius' hH.isOpen hH.sub_upper hx (by positivity : 0 < s / 4) hfr'
  have hRs : R ≤ s / 16 := by linarith
  have hRr : R ≤ r₀ := by linarith [hμr x hx]
  set p : ℝ := 2 + (α : ℝ) with hp
  have hp0 : 0 < p := by positivity
  set H₂ : ℝ := Q * (4 / w x) ^ p with hH₂
  have hH₂0 : 0 ≤ H₂ := by positivity
  -- weights on the doubled half-ball
  have hwG : ∀ y ∈ ball x₀ (2 * R) ∩ upper m, w x / 4 ≤ w y := by
    intro y hy
    have h1 := hw x y
    have h2 : dist x y < 3 * R := by
      have := dist_triangle x x₀ y
      have hy' : dist y x₀ < 2 * R := hy.1
      rw [dist_comm y x₀] at hy'
      linarith
    linarith
  have hkey : (w x / 4) ^ p * (4 / w x) ^ p = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    rw [show w x / 4 * (4 / w x) = 1 by field_simp]
    exact Real.one_rpow p
  have hHol : ∀ i j, ∀ y ∈ ball x₀ (2 * R) ∩ upper m, ∀ z ∈ ball x₀ (2 * R) ∩ upper m,
      |d2 u y i j - d2 u z i j| ≤ H₂ * dist y z ^ (α : ℝ) := by
    intro i j y hy z hz
    have hwy := hwG y hy
    have hwz := hwG z hz
    have hw4 : 0 < w x / 4 := by positivity
    have hmin : w x / 4 ≤ min (w y) (w z) := le_min hwy hwz
    have h := HQ y (hB hy) (by linarith) z (hB hz) (by linarith) i j
    have hpow : (w x / 4) ^ p ≤ min (w y) (w z) ^ p :=
      Real.rpow_le_rpow hw4.le hmin hp0.le
    have habs := abs_nonneg (d2 u y i j - d2 u z i j)
    have h' : (w x / 4) ^ p * |d2 u y i j - d2 u z i j| ≤ Q * dist y z ^ (α : ℝ) :=
      (mul_le_mul_of_nonneg_right hpow habs).trans h
    calc |d2 u y i j - d2 u z i j|
        = ((w x / 4) ^ p * (4 / w x) ^ p) * |d2 u y i j - d2 u z i j| := by rw [hkey, one_mul]
      _ = ((w x / 4) ^ p * |d2 u y i j - d2 u z i j|) * (4 / w x) ^ p := by ring
      _ ≤ (Q * dist y z ^ (α : ℝ)) * (4 / w x) ^ p :=
          mul_le_mul_of_nonneg_right h' (by positivity)
      _ = H₂ * dist y z ^ (α : ℝ) := by rw [hH₂]; ring
  have hRH : R ^ p * H₂ ≤ μ ^ p * Q := by
    have h4 : R * (4 / w x) ≤ μ := by
      rw [mul_div_assoc', div_le_iff₀ hwx]
      nlinarith
    calc R ^ p * H₂ = (R * (4 / w x)) ^ p * Q := by
          rw [hH₂, Real.mul_rpow hR.le (by positivity)]; ring
      _ ≤ μ ^ p * Q := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) h4 hp0.le) hQ
  have hE : K * (M₀ + Mφ + Mf) + ε₀ * (R ^ p * H₂) ≤
      K * (M₀ + Mφ + Mf) + ε₀ * (μ ^ p * Q) := by
    have := mul_le_mul_of_nonneg_left hRH hε₀
    linarith
  refine ⟨R, by linarith, fun y hy hyx i j ↦ ?_⟩
  have hyG : y ∈ ball x₀ R ∩ upper m := ⟨hcov y (by linarith), hH.sub_upper hy⟩
  obtain ⟨h1, h2, h3⟩ := hloc hH x₀ R H₂ hR hRr hcase hB hT hH₂0 hHol y hyG i j
  refine ⟨h1.trans hE, h2.trans hE, fun z hz hzx ↦ ?_⟩
  have hzG : z ∈ ball x₀ R ∩ upper m := ⟨hcov z (by linarith), hH.sub_upper hz⟩
  exact (h3 z hzG).trans (mul_le_mul_of_nonneg_right hE (by positivity))

end Step

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
