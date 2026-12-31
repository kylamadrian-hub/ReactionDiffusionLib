/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometry of the Harnack chains near the boundary (internal)

* The slab `S = {w : ⟪w − x₀, ν₀⟫ ≥ H/2, ‖w − x₀‖ ≤ 3r}` below a boundary point with interior
  quadratic trap: `B̄(w, H/4) ⊆ Ω ∩ B(x₀, 4r)` for `w ∈ S` (`slab_closedBall_subset`); `S` is
  convex (`slab_segment`); the points `x' + H ν(x')` of the normal lines from boundary points
  `x' ∈ B̄(x₀, R')`, `R' + H ≤ 3r`, lie in `S` when `‖ν(x') − ν₀‖ ≤ 1/2` and `K R'² ≤ 3H/8`
  (`normal_mem_slab`).
* Segment chains: `segPt A B L i = A + (i/L)(B − A)`, consecutive points at distance
  `‖B − A‖/L` (`dist_segPt_succ`).
* Normal-line chains: `nlh hs he J j = hs · exp((j/J) log(he/hs))`, a geometric interpolation
  from `hs` to `he` with ratio `q ∈ [44/45, 45/44]` when `J ≥ 45 |log(he/hs)|`
  (`nlh_ratio_le`); for `J = ⌈45 |log(he/hs)|⌉ + 1`, `∑_{j<J} h_j² ≤ 100 max(hs, he)²`
  (`nlh_sum_sq_le`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.slab_closedBall_subset`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.normal_mem_slab`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.nlh_sum_sq_le`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open Set Metric Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Balls in the slab.** -/
theorem slab_closedBall_subset {Ω : Set E} {x₀ ν₀ w : E} {r₀ K H r : ℝ} (hν₀ : ‖ν₀‖ = 1)
    (hin : ∀ x ∈ ball x₀ r₀, K * ‖x - x₀‖ ^ 2 < ⟪x - x₀, ν₀⟫ → x ∈ Ω) (hK : 0 ≤ K)
    (hHr : H < 4 * r) (hr₀ : 4 * r ≤ r₀) (hKr : 16 * K * r ^ 2 < H / 4)
    (hw1 : H / 2 ≤ ⟪w - x₀, ν₀⟫) (hw2 : ‖w - x₀‖ ≤ 3 * r) :
    closedBall w (H / 4) ⊆ Ω ∩ ball x₀ (4 * r) := by
  intro u hu
  rw [mem_closedBall, dist_eq_norm] at hu
  have hux : ‖u - x₀‖ < 4 * r := by
    have := norm_sub_le_norm_sub_add_norm_sub u w x₀
    linarith
  refine ⟨hin u (mem_ball.2 (by rw [dist_eq_norm]; linarith)) ?_, by
    rw [mem_ball, dist_eq_norm]; exact hux⟩
  have h1 : ⟪u - x₀, ν₀⟫ = ⟪w - x₀, ν₀⟫ + ⟪u - w, ν₀⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have h2 : -(H / 4) ≤ ⟪u - w, ν₀⟫ := by
    have := abs_real_inner_le_norm (u - w) ν₀
    rw [hν₀, mul_one] at this
    linarith [neg_abs_le ⟪u - w, ν₀⟫]
  have h3 : K * ‖u - x₀‖ ^ 2 ≤ 16 * K * r ^ 2 := by
    have : ‖u - x₀‖ ^ 2 ≤ (4 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hux.le 2
    nlinarith
  linarith

/-- **The slab is convex.** -/
theorem slab_segment {x₀ ν₀ w₁ w₂ : E} {H r t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h11 : H / 2 ≤ ⟪w₁ - x₀, ν₀⟫) (h12 : ‖w₁ - x₀‖ ≤ 3 * r)
    (h21 : H / 2 ≤ ⟪w₂ - x₀, ν₀⟫) (h22 : ‖w₂ - x₀‖ ≤ 3 * r) :
    H / 2 ≤ ⟪w₁ + t • (w₂ - w₁) - x₀, ν₀⟫ ∧ ‖w₁ + t • (w₂ - w₁) - x₀‖ ≤ 3 * r := by
  have e : w₁ + t • (w₂ - w₁) - x₀ = (1 - t) • (w₁ - x₀) + t • (w₂ - x₀) := by
    module
  rw [e]
  constructor
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
  · calc ‖(1 - t) • (w₁ - x₀) + t • (w₂ - x₀)‖ ≤ ‖(1 - t) • (w₁ - x₀)‖ + ‖t • (w₂ - x₀)‖ :=
          norm_add_le _ _
      _ = (1 - t) * ‖w₁ - x₀‖ + t * ‖w₂ - x₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * (3 * r) + t * (3 * r) := by gcongr
      _ = 3 * r := by ring

/-- **Normal-line points in the slab.** -/
theorem normal_mem_slab {x₀ ν₀ x' ν' : E} {K H r R' : ℝ} (hν₀ : ‖ν₀‖ = 1) (hν' : ‖ν'‖ = 1)
    (hlow : -(K * ‖x' - x₀‖ ^ 2) ≤ ⟪x' - x₀, ν₀⟫) (hK : 0 ≤ K) (hx' : ‖x' - x₀‖ ≤ R')
    (hνν : ‖ν' - ν₀‖ ≤ 1 / 2) (hH : 0 < H) (hR'H : R' + H ≤ 3 * r)
    (hKr : K * R' ^ 2 ≤ 3 * H / 8) :
    H / 2 ≤ ⟪x' + H • ν' - x₀, ν₀⟫ ∧ ‖x' + H • ν' - x₀‖ ≤ 3 * r := by
  have e : x' + H • ν' - x₀ = (x' - x₀) + H • ν' := by abel
  rw [e]
  constructor
  · rw [inner_add_left, real_inner_smul_left]
    have h1 : 7 / 8 ≤ ⟪ν', ν₀⟫ := by
      have := @norm_sub_sq_real _ _ _ ν' ν₀
      rw [hν', hν₀] at this
      have h2 : ‖ν' - ν₀‖ ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hνν 2; nlinarith
      nlinarith
    have h3 : K * ‖x' - x₀‖ ^ 2 ≤ K * R' ^ 2 := by
      have : ‖x' - x₀‖ ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx' 2
      nlinarith
    nlinarith
  · calc ‖(x' - x₀) + H • ν'‖ ≤ ‖x' - x₀‖ + ‖H • ν'‖ := norm_add_le _ _
      _ = ‖x' - x₀‖ + H := by rw [norm_smul, hν', Real.norm_of_nonneg hH.le, mul_one]
      _ ≤ 3 * r := by linarith

/-- The segment chain `A + (i/L)(B − A)`. -/
@[expose] def segPt (A B : E) (L : ℕ) (i : ℕ) : E := A + ((i : ℝ) / L) • (B - A)

theorem dist_segPt_succ (A B : E) {L : ℕ} (hL : 0 < L) (i : ℕ) :
    ‖segPt A B L (i + 1) - segPt A B L i‖ = ‖B - A‖ / L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have e : segPt A B L (i + 1) - segPt A B L i = (1 / (L : ℝ)) • (B - A) := by
    simp only [segPt]
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    push_cast
    field_simp
    ring
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

theorem segPt_zero (A B : E) (L : ℕ) : segPt A B L 0 = A := by simp [segPt]

theorem segPt_self (A B : E) {L : ℕ} (hL : 0 < L) : segPt A B L L = B := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  simp [segPt, div_self hL']

/-- The normal-line heights `hs · exp((j/J) log(he/hs))`. -/
@[expose] def nlh (hs he : ℝ) (J : ℕ) (j : ℕ) : ℝ :=
  hs * Real.exp ((j : ℝ) / J * Real.log (he / hs))

theorem nlh_pos {hs he : ℝ} (hs0 : 0 < hs) (J j : ℕ) : 0 < nlh hs he J j := by
  unfold nlh; positivity

theorem nlh_zero (hs he : ℝ) (J : ℕ) : nlh hs he J 0 = hs := by simp [nlh]

theorem nlh_self {hs he : ℝ} (hs0 : 0 < hs) (he0 : 0 < he) {J : ℕ} (hJ : 0 < J) :
    nlh hs he J J = he := by
  have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  simp only [nlh, div_self hJ', one_mul]
  rw [Real.exp_log (by positivity)]
  field_simp

theorem nlh_succ (hs he : ℝ) {J : ℕ} (hJ : 0 < J) (j : ℕ) :
    nlh hs he J (j + 1) = nlh hs he J j * Real.exp (Real.log (he / hs) / J) := by
  simp only [nlh]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  field_simp

/-- The step ratio is at most `45/44` when `|log(he/hs)| ≤ J/45`. -/
theorem nlh_ratio_le {hs he : ℝ} {J : ℕ} (hJ : 0 < J)
    (hJl : |Real.log (he / hs)| ≤ J / 45) :
    Real.exp (Real.log (he / hs) / J) ≤ 45 / 44 ∧ 44 / 45 ≤ Real.exp (Real.log (he / hs) / J) := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hq : |Real.log (he / hs) / J| ≤ 1 / 45 := by
    rw [abs_div, abs_of_pos hJ', div_le_iff₀ hJ']; linarith
  set y := Real.log (he / hs) / J with hy
  have hy1 : y ≤ 1 / 45 := (le_abs_self y).trans hq
  have hy2 : -(1 / 45) ≤ y := by have := neg_abs_le y; linarith
  constructor
  · -- `e^y ≤ 1/(1 − y)` from `e^{−y} ≥ 1 − y`
    have h1 : 1 - y ≤ Real.exp (-y) := by have := Real.add_one_le_exp (-y); linarith
    have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < 1 - y := by linarith
    have h4 : Real.exp y * (1 - y) ≤ 1 := by
      calc Real.exp y * (1 - y) ≤ Real.exp y * Real.exp (-y) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
        _ = 1 := h2
    have h5 : Real.exp y ≤ 1 / (1 - y) := by rw [le_div_iff₀ h3]; linarith
    calc Real.exp y ≤ 1 / (1 - y) := h5
      _ ≤ 45 / 44 := by
          rw [div_le_div_iff₀ h3 (by norm_num)]; linarith
  · have := Real.add_one_le_exp y
    linarith

theorem nlh_eq_pow (hs he : ℝ) (J j : ℕ) :
    nlh hs he J j = hs * Real.exp (Real.log (he / hs) / J) ^ j := by
  simp only [nlh]
  rw [← Real.exp_nat_mul]
  congr 2
  ring

/-- `∑_{j<J} (h q^j)² ≤ h²/(1 − q)` for `0 ≤ q < 1`. -/
theorem geom_sq_sum_le (h : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, (h * q ^ j) ^ 2 ≤ h ^ 2 / (1 - q) := by
  have h1 : ∑ j ∈ Finset.range J, (h * q ^ j) ^ 2 ≤ h ^ 2 * ∑ j ∈ Finset.range J, q ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_pow, ← pow_mul]
    have : q ^ (j * 2) ≤ q ^ j := pow_le_pow_of_le_one hq0 hq1.le (by omega)
    exact mul_le_mul_of_nonneg_left this (sq_nonneg h)
  have h2 : ∑ j ∈ Finset.range J, q ^ j ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq1.ne]
    have e : (q ^ J - 1) / (q - 1) = (1 - q ^ J) / (1 - q) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 J]) (by linarith)
  calc _ ≤ h ^ 2 * ∑ j ∈ Finset.range J, q ^ j := h1
    _ ≤ h ^ 2 * (1 / (1 - q)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg h)
    _ = h ^ 2 / (1 - q) := by ring

/-- `1 − e^{−y} ≥ y/2` for `0 ≤ y ≤ 1`. -/
theorem one_sub_exp_neg_ge {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : y / 2 ≤ 1 - Real.exp (-y) := by
  have h3 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have h4 : 1 + y ≤ Real.exp y := by have := Real.add_one_le_exp y; linarith
  have h5 : Real.exp (-y) * (1 + y) ≤ 1 := by
    calc Real.exp (-y) * (1 + y) ≤ Real.exp (-y) * Real.exp y :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = 1 := by rw [mul_comm]; exact h3
  have h6 : 0 < Real.exp (-y) := Real.exp_pos _
  nlinarith

/-- The terms of a normal-line chain lie below `max hs he`. -/
theorem nlh_le_max {hs he : ℝ} (hs0 : 0 < hs) (he0 : 0 < he) {J j : ℕ} (hjJ : j ≤ J) :
    nlh hs he J j ≤ max hs he := by
  unfold nlh
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ; simp
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have ht0 : (0 : ℝ) ≤ j / J := by positivity
  have ht1 : (j : ℝ) / J ≤ 1 := by rw [div_le_one hJ']; exact_mod_cast hjJ
  rcases le_total (Real.log (he / hs)) 0 with hl | hl
  · have : Real.exp ((j : ℝ) / J * Real.log (he / hs)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; exact mul_nonpos_of_nonneg_of_nonpos ht0 hl
    calc hs * Real.exp ((j : ℝ) / J * Real.log (he / hs)) ≤ hs * 1 :=
          mul_le_mul_of_nonneg_left this hs0.le
      _ ≤ max hs he := by rw [mul_one]; exact le_max_left _ _
  · have : Real.exp ((j : ℝ) / J * Real.log (he / hs)) ≤ he / hs := by
      rw [← Real.exp_log (show 0 < he / hs by positivity), Real.exp_le_exp, Real.exp_log
        (show 0 < he / hs by positivity)]
      nlinarith
    calc hs * Real.exp ((j : ℝ) / J * Real.log (he / hs)) ≤ hs * (he / hs) :=
          mul_le_mul_of_nonneg_left this hs0.le
      _ = he := by field_simp
      _ ≤ max hs he := le_max_right _ _

/-- Reflection of a normal-line chain. -/
theorem nlh_reflect {hs he : ℝ} (hs0 : 0 < hs) (he0 : 0 < he) {J j : ℕ} (hJ : 0 < J)
    (hjJ : j ≤ J) : nlh hs he J j = nlh he hs J (J - j) := by
  have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  simp only [nlh]
  have hl : Real.log (hs / he) = -Real.log (he / hs) := by
    rw [← Real.log_inv, inv_div]
  rw [hl, Nat.cast_sub hjJ]
  set l := Real.log (he / hs) with hldef
  have e : he = hs * Real.exp l := by
    rw [hldef, Real.exp_log (by positivity)]; field_simp
  rw [e, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **The sum of squares along a normal-line chain**:
`∑_{j<J} h_j² ≤ 100 max(hs, he)²` for `J = ⌈45 |log(he/hs)|⌉ + 1`. -/
theorem nlh_sum_sq_le {hs he : ℝ} (hs0 : 0 < hs) (he0 : 0 < he) :
    ∑ j ∈ Finset.range (⌈45 * |Real.log (he / hs)|⌉₊ + 1),
        nlh hs he (⌈45 * |Real.log (he / hs)|⌉₊ + 1) j ^ 2 ≤ 100 * max hs he ^ 2 := by
  set J := ⌈45 * |Real.log (he / hs)|⌉₊ + 1 with hJ
  set l := Real.log (he / hs) with hl
  have hJpos : 0 < J := by omega
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJpos
  have hJle : (J : ℝ) ≤ 45 * |l| + 2 := by
    rw [hJ]; push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ 45 * |l| by positivity)
    linarith
  have hJge : 45 * |l| ≤ J := by
    rw [hJ]; push_cast
    have := Nat.le_ceil (45 * |l|)
    linarith
  have hM : 0 ≤ max hs he ^ 2 := sq_nonneg _
  rcases lt_or_ge |l| 1 with hsmall | hbig
  · -- few terms, each at most `max hs he`
    have hJ46 : (J : ℝ) ≤ 47 := by linarith
    calc ∑ j ∈ Finset.range J, nlh hs he J j ^ 2 ≤ ∑ _j ∈ Finset.range J, max hs he ^ 2 :=
          Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (nlh_pos hs0 _ _).le
            (nlh_le_max hs0 he0 (Finset.mem_range.1 hj).le) 2
      _ = J * max hs he ^ 2 := by simp
      _ ≤ 47 * max hs he ^ 2 := mul_le_mul_of_nonneg_right hJ46 hM
      _ ≤ 100 * max hs he ^ 2 := by nlinarith
  · -- a geometric series with ratio `e^{−|l|/J} ≤ e^{−1/47}`
    set y := |l| / J with hy
    have hy0 : 0 ≤ y := by positivity
    have hy47 : 1 / 47 ≤ y := by
      rw [hy, le_div_iff₀ hJ0]; nlinarith
    have hy1 : y ≤ 1 := by
      rw [hy, div_le_one hJ0]; nlinarith
    have hq1 : Real.exp (-y) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have hgap : 1 / 94 ≤ 1 - Real.exp (-y) := by
      have := one_sub_exp_neg_ge hy0 hy1; linarith
    have hfrac : ∀ h : ℝ, h ^ 2 / (1 - Real.exp (-y)) ≤ 94 * h ^ 2 := by
      intro h
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg h]
    rcases le_total l 0 with hl0 | hl0
    · -- decreasing chain from `hs`
      have habs : |l| = -l := abs_of_nonpos hl0
      have hterm : ∀ j, nlh hs he J j = hs * Real.exp (-y) ^ j := by
        intro j
        rw [nlh_eq_pow, hy, habs]; congr 3; ring
      simp only [hterm]
      calc _ ≤ hs ^ 2 / (1 - Real.exp (-y)) := geom_sq_sum_le hs (Real.exp_pos _).le hq1 J
        _ ≤ 94 * hs ^ 2 := hfrac hs
        _ ≤ 100 * max hs he ^ 2 := by
            have := pow_le_pow_left₀ hs0.le (le_max_left hs he) 2; nlinarith
    · -- increasing chain: reflect
      have habs : |l| = l := abs_of_nonneg hl0
      have hterm : ∀ j ∈ Finset.range J, nlh hs he J j = he * Real.exp (-y) ^ (J - j) := by
        intro j hj
        rw [nlh_reflect hs0 he0 hJpos (Finset.mem_range.1 hj).le, nlh_eq_pow]
        congr 2
        rw [hy, habs, hl, show hs / he = (he / hs)⁻¹ by rw [inv_div], Real.log_inv]
        ring_nf
      rw [Finset.sum_congr rfl fun j hj => by rw [hterm j hj]]
      have hrefl : ∑ j ∈ Finset.range J, (he * Real.exp (-y) ^ (J - j)) ^ 2 =
          ∑ j ∈ Finset.range J, (he * Real.exp (-y) ^ (j + 1)) ^ 2 := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have : J - (J - 1 - j) = j + 1 := by
          have := Finset.mem_range.1 hj; omega
        rw [this]
      rw [hrefl]
      have hle : ∑ j ∈ Finset.range J, (he * Real.exp (-y) ^ (j + 1)) ^ 2 ≤
          ∑ j ∈ Finset.range (J + 1), (he * Real.exp (-y) ^ j) ^ 2 := by
        have h1 := Finset.sum_range_succ' (fun j => (he * Real.exp (-y) ^ j) ^ 2) J
        have h0 : (0 : ℝ) ≤ (he * Real.exp (-y) ^ 0) ^ 2 := sq_nonneg _
        linarith
      calc _ ≤ ∑ j ∈ Finset.range (J + 1), (he * Real.exp (-y) ^ j) ^ 2 := hle
        _ ≤ he ^ 2 / (1 - Real.exp (-y)) := geom_sq_sum_le he (Real.exp_pos _).le hq1 _
        _ ≤ 94 * he ^ 2 := hfrac he
        _ ≤ 100 * max hs he ^ 2 := by
            have := pow_le_pow_left₀ he0.le (le_max_right hs he) 2; nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
