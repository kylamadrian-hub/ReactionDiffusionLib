/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.BdryChoice
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Auxiliary lemmas for the boundary local maximum principle (internal)

Small standalone lemmas used in `lem35_point` (Húska 2006, Lemma 3.5): the direction
`d = p/|p|` at a boundary point (`dir_geom`, `dir_sign`, `deriv_dir_le`), elementary facts on
closures and frontiers, and the arithmetic of the constants `s = r/3`, `θ = κ'/4`,
`ρ = s (1 + θ²/4)`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.dir_geom`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.l35_arith`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open Filter Metric Set Topology
open scoped RealInnerProductSpace

section Vec

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The oblique direction `d = p/|p|`.** If `p` is oblique at `y` (normal `n`), close to an
oblique `p⁰` at `x₀` (normal `ν₀`), and `y` is close to `x₀`, then `d` points out of `Ω` and the
cutoff centred at `x₀ + s ν₀` decreases along `d` at the point `y + σ n`. -/
theorem dir_geom {x₀ ν₀ y n P P0 : E} {s κ κ' σ : ℝ} (hs : 0 < s) (hκ' : 0 < κ')
    (hκ'κ : κ' ≤ κ) (hn : ‖n‖ = 1) (hP : κ ≤ ‖P‖) (hP0 : κ ≤ ‖P0‖)
    (hPn : κ * ‖P‖ ≤ ⟪P, -n⟫) (hP0ν : κ * ‖P0‖ ≤ ⟪P0, -ν₀⟫) (hPP : ‖P - P0‖ ≤ κ * κ' / 32)
    (hy0 : ‖y - x₀‖ ≤ 2 * (κ' / 4) * s) (hy1 : ‖y - (x₀ + s • ν₀)‖ ≤ 2 * s)
    (hσ : σ ≤ s * κ' / 8) :
    ‖‖P‖⁻¹ • P‖ = 1 ∧ ⟪‖P‖⁻¹ • P, n⟫ < 0 ∧
      s * κ' / 8 ≤ ⟪‖P‖⁻¹ • P, y + σ • n - (x₀ + s • ν₀)⟫ := by
  have hκ : 0 < κ := hκ'.trans_le hκ'κ
  have hPp : 0 < ‖P‖ := hκ.trans_le hP
  have hP0p : 0 < ‖P0‖ := hκ.trans_le hP0
  have hd1 : ‖‖P‖⁻¹ • P‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hPp.ne']
  have he1 : ‖‖P0‖⁻¹ • P0‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hP0p.ne']
  have hdn : ⟪‖P‖⁻¹ • P, n⟫ ≤ -κ := by
    rw [real_inner_smul_left]
    have h1 : ⟪P, n⟫ ≤ -(κ * ‖P‖) := by rw [inner_neg_right] at hPn; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hPp.le)
    have e : ‖P‖⁻¹ * -(κ * ‖P‖) = -κ := by field_simp
    linarith
  have heν : ⟪‖P0‖⁻¹ • P0, ν₀⟫ ≤ -κ' := by
    rw [real_inner_smul_left]
    have h1 : ⟪P0, ν₀⟫ ≤ -(κ * ‖P0‖) := by rw [inner_neg_right] at hP0ν; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hP0p.le)
    have e : ‖P0‖⁻¹ * -(κ * ‖P0‖) = -κ := by field_simp
    linarith
  have hde : ‖‖P‖⁻¹ • P - ‖P0‖⁻¹ • P0‖ ≤ κ' / 8 := by
    have hP0' : P0 ≠ 0 := norm_pos_iff.1 hP0p
    have hP' : P ≠ 0 := norm_pos_iff.1 hPp
    refine (norm_div_sub_div_le hP' hP0').trans ?_
    rw [div_le_iff₀ hP0p]
    have h1 : 2 * ‖P - P0‖ ≤ 2 * (κ * κ' / 32) := by linarith
    have h2 : κ * κ' ≤ ‖P0‖ * κ' := mul_le_mul_of_nonneg_right hP0 hκ'.le
    nlinarith
  have hmain := inner_ge_of_dir hs hκ' he1 heν hde hy0 hy1
  refine ⟨hd1, by linarith, ?_⟩
  have e : y + σ • n - (x₀ + s • ν₀) = (y - (x₀ + s • ν₀)) + σ • n := by abel
  rw [e, inner_add_right, real_inner_smul_right]
  have hσ0 : σ ≤ 0 ∨ 0 ≤ σ := le_total σ 0
  have hb : -1 ≤ ⟪‖P‖⁻¹ • P, n⟫ := by
    have := abs_real_inner_le_norm (‖P‖⁻¹ • P) n
    rw [hd1, hn, one_mul] at this
    linarith [neg_abs_le ⟪‖P‖⁻¹ • P, n⟫]
  have hsκ : 0 < s * κ' := mul_pos hs hκ'
  rcases hσ0 with h | h
  · have : 0 ≤ σ * ⟪‖P‖⁻¹ • P, n⟫ := mul_nonneg_of_nonpos_of_nonpos h (by linarith)
    linarith
  · have : -σ ≤ σ * ⟪‖P‖⁻¹ • P, n⟫ := by nlinarith
    linarith

/-- The boundary inequality `D v(y) p + p⁰ v(y) ≤ 0` with `p⁰, v ≥ 0` gives `D v(y) d ≤ 0`. -/
theorem dir_sign {C : E →L[ℝ] ℝ} {P : E} {p0 v : ℝ} (h : C P + p0 * v ≤ 0) (hp0 : 0 ≤ p0)
    (hv : 0 ≤ v) : C (‖P‖⁻¹ • P) ≤ 0 := by
  rw [map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _))
    (by nlinarith [mul_nonneg hp0 hv])

/-- Comparison of three linear forms along a unit vector. -/
theorem deriv_dir_le {A B C : E →L[ℝ] ℝ} {d : E} {ε ε' : ℝ} (hd : ‖d‖ = 1)
    (hAB : ‖A - B‖ ≤ ε) (hBC : ‖B - C‖ ≤ ε') (hC : C d ≤ 0) : A d ≤ ε + ε' := by
  have h1 : (A - B) d ≤ ε := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact ((A - B).le_opNorm d).trans (by rw [hd, mul_one]; exact hAB)
  have h2 : (B - C) d ≤ ε' := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact ((B - C).le_opNorm d).trans (by rw [hd, mul_one]; exact hBC)
  rw [sub_apply] at h1 h2
  linarith

end Vec

variable {N : ℕ}

theorem frontier_inter_ball_subset {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ y : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hΩo : IsOpen Ω) (hy : y ∈ frontier Ω)
    (hyr : y ∈ ball x₀ r) : y ∈ frontier (Ω ∩ ball x₀ r) := by
  rw [hΩo.frontier_eq] at hy
  rw [(hΩo.inter isOpen_ball).frontier_eq]
  refine ⟨?_, fun h => hy.2 h.1⟩
  have := isOpen_ball.inter_closure (s := ball x₀ r) (t := Ω) ⟨hyr, hy.1⟩
  rwa [inter_comm] at this

theorem nonneg_of_mem_closure {D : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hv : ContinuousOn v (closure D))
    (hv0 : ∀ Y ∈ D, 0 ≤ v Y) {Y : EuclideanSpace ℝ (Fin N) × ℝ} (hY : Y ∈ closure D) :
    0 ≤ v Y := by
  have hne : (𝓝[D] Y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hY
  have ht : Tendsto v (𝓝[D] Y) (𝓝 (v Y)) :=
    ((hv Y hY).mono subset_closure).tendsto
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall hv0)

theorem closure_inter_closedBall_subset {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} {s r : ℝ} (hsr : s < r) :
    closure Ω ∩ closedBall x₀ s ⊆ closure (Ω ∩ ball x₀ r) := by
  intro y hy
  have h1 : y ∈ ball x₀ r := mem_ball.2 ((mem_closedBall.1 hy.2).trans_lt hsr)
  have := isOpen_ball.inter_closure (s := ball x₀ r) (t := Ω) ⟨h1, hy.1⟩
  rwa [inter_comm] at this

/-- **The arithmetic of the constants** `s = r/3`, `θ = κ'/4`, `ρ = s (1 + θ²/4)`. -/
theorem l35_arith {r κ' K s θ ρ : ℝ} (hr : 0 < r) (hκ'0 : 0 < κ') (hκ'1 : κ' ≤ 1)
    (hK : 1 ≤ K) (hrK : r ≤ 3 / (4 * K)) (hr1 : r ≤ 1) (hs : s = r / 3) (hθ : θ = κ' / 4)
    (hρ : ρ = s * (1 + θ ^ 2 / 4)) :
    0 < s ∧ 0 < θ ∧ θ ≤ 1 / 4 ∧ s * K ≤ 1 / 4 ∧ s ≤ ρ ∧ ρ ≤ 2 * s ∧ ρ ≤ 1 ∧
      (θ * s / 4) ^ 2 + ρ ^ 2 < r ^ 2 ∧ ρ + s < r ∧ 2 * θ * s ≤ s / 2 ∧ 0 < ρ := by
  subst hs hθ hρ
  have hK0 : 0 < K := by linarith
  have hsK : r / 3 * K ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * K)).1 hrK
    nlinarith
  have hθ2 : (κ' / 4) ^ 2 ≤ 1 / 16 := by nlinarith
  have hθ20 : 0 ≤ (κ' / 4) ^ 2 := sq_nonneg _
  have hρs : r / 3 * (1 + (κ' / 4) ^ 2 / 4) ≤ r / 3 * (1 + 1 / 64) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsρ : r / 3 ≤ r / 3 * (1 + (κ' / 4) ^ 2 / 4) := by nlinarith
  refine ⟨by positivity, by positivity, by linarith, hsK, hsρ, by linarith, by linarith, ?_,
    by linarith, by nlinarith, by positivity⟩
  have h3 : (κ' / 4 * (r / 3) / 4) ^ 2 ≤ (r / 3 / 16) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have h4 : (r / 3 * (1 + (κ' / 4) ^ 2 / 4)) ^ 2 ≤ (r / 3 * (1 + 1 / 64)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hρs 2
  nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
