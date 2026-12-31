-- Modified for ReactionDiffusionLib (2026-12-31): the constants `timeCutoff*` of this module are
-- renamed `timeCutoffNP*` (see vendor/PaperLib/README.md, Local modifications).
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic

/-!
# Parabolic Cutoffs, Ball Retractions, and Iteration Lemma

This module collects the reusable localization infrastructure for linear parabolic Schauder
estimates on unit balls and half-balls:

1. **Simon–Giaquinta iteration lemma** (`iteration_absorb`).
2. **1-Lipschitz ball and half-ball retractions** (`radialProjBall`, `radialProjHalfBall`) and
   global Hölder coefficient extension to `ℝⁿ × [-1, 0]` (`extendHolderToSlab`).
3. **Smooth radial parabolic cutoffs** (`spatialCutoff`, `timeCutoffNP`, `parabolicCutoff`) built
   from `Real.smoothTransition`, with explicit `(R - r)^{-k}` derivative bounds
   (`cutoff_deriv_bounds`).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Set Metric Function Filter Topology TauCeti ParabolicSpaceTime
open scoped BoundedContinuousFunction NNReal ContDiff RealInnerProductSpace

/-! ### Section 1: Simon–Giaquinta iteration lemma -/

section Iteration

/-- **Simon–Giaquinta iteration lemma**: if `φ` is nonnegative and nondecreasing on `[r₀, R₀]`
and satisfies `φ r ≤ θ * φ R + A / (R - r) ^ m + B` for all `r₀ ≤ r < R ≤ R₀` with `0 ≤ θ < 1`
and `0 ≤ m`, then `φ r₀ ≤ C * (A / (R₀ - r₀) ^ m + B)` for a constant `C > 0` depending only on
`θ` and `m`. -/
theorem iteration_absorb {θ m : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hm : 0 ≤ m) :
    ∃ C > 0, ∀ {φ : ℝ → ℝ} {r₀ R₀ A B : ℝ},
      r₀ < R₀ → 0 ≤ A → 0 ≤ B →
      (∀ r ∈ Icc r₀ R₀, 0 ≤ φ r) →
      (∀ r₁ ∈ Icc r₀ R₀, ∀ r₂ ∈ Icc r₀ R₀, r₁ ≤ r₂ → φ r₁ ≤ φ r₂) →
      (∀ r ∈ Icc r₀ R₀, ∀ R ∈ Icc r₀ R₀, r < R →
        φ r ≤ θ * φ R + A / (R - r) ^ m + B) →
      φ r₀ ≤ C * (A / (R₀ - r₀) ^ m + B) := by
  let s : ℝ := (1 + θ) / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_lt1 : s < 1 := by dsimp only [s]; linarith
  have hθ_lt_s : θ < s := by dsimp only [s]; linarith
  let τ : ℝ := s ^ (m + 1)⁻¹
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hs_pos _
  have hτ_lt1 : τ < 1 := Real.rpow_lt_one hs_pos.le hs_lt1 (inv_pos.mpr (by linarith))
  have h1mτ : 0 < 1 - τ := sub_pos.mpr hτ_lt1
  have hτm_ge : s ≤ τ ^ m := by
    have h1 : τ ^ m = s ^ (m / (m + 1)) := by
      dsimp only [τ]
      rw [← Real.rpow_mul hs_pos.le, inv_mul_eq_div]
    rw [h1]
    have hexp : m / (m + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs_pos hs_lt1.le hexp
  have hτm_pos : 0 < τ ^ m := Real.rpow_pos_of_pos hτ_pos m
  let q : ℝ := θ / τ ^ m
  have hq_nn : 0 ≤ q := div_nonneg hθ₀ hτm_pos.le
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    rw [div_lt_one hτm_pos]
    exact hθ_lt_s.trans_le hτm_ge
  have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt1
  have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ₁
  let C : ℝ := max (((1 - τ) ^ m * (1 - q))⁻¹) (1 - θ)⁻¹
  have hC_pos : 0 < C := lt_of_lt_of_le (inv_pos.mpr h1mθ) (le_max_right _ _)
  refine ⟨C, hC_pos, fun {φ r₀ R₀ A B} hr₀R₀ hA hB hφ_nn hφ_mono hstep ↦ ?_⟩
  let d : ℝ := R₀ - r₀
  have hd_pos : 0 < d := sub_pos.mpr hr₀R₀
  let rseq : ℕ → ℝ := fun k ↦ r₀ + d * (1 - τ ^ k)
  have hrseq_mem : ∀ k, rseq k ∈ Icc r₀ R₀ := fun k ↦ by
    have hτk_nn : 0 ≤ τ ^ k := pow_nonneg hτ_pos.le k
    have hτk_le : τ ^ k ≤ 1 := pow_le_one₀ hτ_pos.le hτ_lt1.le
    refine ⟨?_, ?_⟩
    · dsimp only [rseq]; nlinarith
    · dsimp only [rseq, d]; nlinarith
  have hrseq_diff : ∀ k, rseq (k + 1) - rseq k = d * (1 - τ) * τ ^ k := fun k ↦ by
    dsimp only [rseq]; rw [pow_succ]; ring
  have hind : ∀ k : ℕ,
      φ r₀ ≤ θ ^ k * φ (rseq k) +
        (A / (d * (1 - τ)) ^ m) * (∑ j ∈ Finset.range k, q ^ j) +
        B * (∑ j ∈ Finset.range k, θ ^ j) := by
    intro k
    induction k with
    | zero => simp [rseq]
    | succ k ih =>
      have hdiff_pos : 0 < rseq (k + 1) - rseq k := by
        rw [hrseq_diff k]; positivity
      have hst := hstep (rseq k) (hrseq_mem k) (rseq (k + 1)) (hrseq_mem (k + 1))
        (sub_pos.mp hdiff_pos)
      have hmul := mul_le_mul_of_nonneg_left hst (pow_nonneg hθ₀ k)
      have hpow_eq : θ ^ k * (A / (rseq (k + 1) - rseq k) ^ m) =
          (A / (d * (1 - τ)) ^ m) * q ^ k := by
        rw [hrseq_diff k, Real.mul_rpow (by positivity) (pow_nonneg hτ_pos.le k),
          ← Real.rpow_natCast τ k, ← Real.rpow_mul hτ_pos.le, mul_comm (k : ℝ) m,
          Real.rpow_mul hτ_pos.le, Real.rpow_natCast]
        dsimp only [q]
        rw [div_pow]
        field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < d * (1 - τ)) m).ne',
          (pow_pos hτm_pos k).ne']
      rw [mul_add, mul_add, ← mul_assoc, ← pow_succ, hpow_eq] at hmul
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
      linarith
  have hbound : ∀ k : ℕ, φ r₀ ≤ θ ^ k * φ R₀ + C * (A / d ^ m + B) := fun k ↦ by
    have hk := hind k
    have hφk : φ (rseq k) ≤ φ R₀ :=
      hφ_mono (rseq k) (hrseq_mem k) R₀ (right_mem_Icc.mpr hr₀R₀.le) (hrseq_mem k).2
    have hq_sum : ∑ j ∈ Finset.range k, q ^ j ≤ (1 - q)⁻¹ := by
      rw [geom_sum_eq hq_lt1.ne, inv_eq_one_div]
      have h1 : (q ^ k - 1) / (q - 1) = (1 - q ^ k) / (1 - q) := by
        field_simp [h1mq.ne', (sub_ne_zero.mpr hq_lt1.ne)]
        ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_nn k]) h1mq.le
    have hθ_sum : ∑ j ∈ Finset.range k, θ ^ j ≤ (1 - θ)⁻¹ := by
      rw [geom_sum_eq hθ₁.ne, inv_eq_one_div]
      have h1 : (θ ^ k - 1) / (θ - 1) = (1 - θ ^ k) / (1 - θ) := by
        field_simp [h1mθ.ne', (sub_ne_zero.mpr hθ₁.ne)]
        ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hθ₀ k]) h1mθ.le
    have hterm1 : θ ^ k * φ (rseq k) ≤ θ ^ k * φ R₀ :=
      mul_le_mul_of_nonneg_left hφk (pow_nonneg hθ₀ k)
    have hterm2 : (A / (d * (1 - τ)) ^ m) * (∑ j ∈ Finset.range k, q ^ j) ≤
        C * (A / d ^ m) := by
      have hsplit : A / (d * (1 - τ)) ^ m * (1 - q)⁻¹ =
          ((1 - τ) ^ m * (1 - q))⁻¹ * (A / d ^ m) := by
        rw [Real.mul_rpow hd_pos.le h1mτ.le]
        field_simp [(Real.rpow_pos_of_pos hd_pos m).ne',
          (Real.rpow_pos_of_pos h1mτ m).ne', h1mq.ne']
      calc (A / (d * (1 - τ)) ^ m) * (∑ j ∈ Finset.range k, q ^ j)
          ≤ (A / (d * (1 - τ)) ^ m) * (1 - q)⁻¹ :=
            mul_le_mul_of_nonneg_left hq_sum (by positivity)
        _ = ((1 - τ) ^ m * (1 - q))⁻¹ * (A / d ^ m) := hsplit
        _ ≤ C * (A / d ^ m) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hterm3 : B * (∑ j ∈ Finset.range k, θ ^ j) ≤ C * B := by
      calc B * (∑ j ∈ Finset.range k, θ ^ j)
          ≤ B * (1 - θ)⁻¹ := mul_le_mul_of_nonneg_left hθ_sum hB
        _ = (1 - θ)⁻¹ * B := mul_comm _ _
        _ ≤ C * B := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
    linarith [mul_add C (A / d ^ m) B]
  have htend : Tendsto (fun k : ℕ ↦ θ ^ k * φ R₀ + C * (A / d ^ m + B)) atTop
      (𝓝 (0 * φ R₀ + C * (A / d ^ m + B))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).mul_const (φ R₀)).add_const _
  rw [zero_mul, zero_add] at htend
  exact ge_of_tendsto htend (Eventually.of_forall hbound)

end Iteration

/-! ### Section 2: 1-Lipschitz ball/half-ball retractions and slab Hölder extension -/

section Retractions

variable {n : ℕ}

/-- Radial retraction onto the closed Euclidean ball of radius `R > 0`. -/
def radialProjBall (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

lemma norm_radialProjBall_le {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    ‖radialProjBall R x‖ ≤ R := by
  dsimp only [radialProjBall]
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖x‖ := hR.trans (lt_of_not_ge h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hpos.le),
      div_mul_cancel₀ R hpos.ne']

lemma radialProjBall_mem_closedBall {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    radialProjBall R x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
  rw [mem_closedBall_zero_iff]
  exact norm_radialProjBall_le hR x

lemma radialProjBall_of_mem {R : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    radialProjBall R x = x := by
  rw [mem_closedBall_zero_iff] at hx
  simp [radialProjBall, hx]

lemma radialProjBall_coord_nonneg {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)}
    {i : Fin n} (hx : 0 ≤ x i) : 0 ≤ radialProjBall R x i := by
  dsimp only [radialProjBall]
  split_ifs with h
  · exact hx
  · simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (div_nonneg hR.le (norm_nonneg x)) hx

/-- The radial projection onto `closedBall 0 R` (`R > 0`) is `1`-Lipschitz. -/
theorem lipschitzWith_radialProjBall {R : ℝ} (hR : 0 < R) :
    LipschitzWith 1 (radialProjBall (n := n) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  suffices hsq : ‖radialProjBall R x - radialProjBall R y‖ ^ 2 ≤ ‖x - y‖ ^ 2 by
    nlinarith [norm_nonneg (radialProjBall R x - radialProjBall R y), norm_nonneg (x - y)]
  have hcase_one : ∀ a b : EuclideanSpace ℝ (Fin n), R < ‖a‖ → ‖b‖ ≤ R →
      ‖(R / ‖a‖) • a - b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := fun a b ha hb ↦ by
    have ha_pos : 0 < ‖a‖ := hR.trans ha
    let u : EuclideanSpace ℝ (Fin n) := (R / ‖a‖) • a
    have hu_norm : ‖u‖ = R := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le ha_pos.le),
        div_mul_cancel₀ R ha_pos.ne']
    have ha_eq : a = (‖a‖ / R) • u := by
      dsimp only [u]
      rw [smul_smul, show ‖a‖ / R * (R / ‖a‖) = 1 by field_simp [hR.ne', ha_pos.ne'], one_smul]
    have hcs : inner ℝ u b ≤ R ^ 2 := by
      calc inner ℝ u b ≤ |inner ℝ u b| := le_abs_self _
        _ ≤ ‖u‖ * ‖b‖ := abs_real_inner_le_norm u b
        _ = R * ‖b‖ := by rw [hu_norm]
        _ ≤ R * R := mul_le_mul_of_nonneg_left hb hR.le
        _ = R ^ 2 := (sq R).symm
    have h1 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (‖a‖ / R) * inner ℝ u b + ‖b‖ ^ 2 := by
      rw [norm_sub_sq_real, ha_eq, inner_smul_left]
      simp only [conj_trivial]
      rw [← ha_eq]; ring
    have h2 : ‖u - b‖ ^ 2 = R ^ 2 - 2 * inner ℝ u b + ‖b‖ ^ 2 := by
      rw [norm_sub_sq_real, hu_norm]
    have hdiff : ‖a - b‖ ^ 2 - ‖u - b‖ ^ 2 =
        (‖a‖ - R) * (‖a‖ + R - 2 / R * inner ℝ u b) := by
      rw [h1, h2]; field_simp [hR.ne']; ring
    have h2R : 2 / R * inner ℝ u b ≤ 2 * R := by
      calc 2 / R * inner ℝ u b ≤ 2 / R * R ^ 2 :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = 2 * R := by field_simp [hR.ne']
    have hnn : 0 ≤ (‖a‖ - R) * (‖a‖ + R - 2 / R * inner ℝ u b) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  dsimp only [radialProjBall]
  split_ifs with hx hy hy
  · exact le_rfl
  · rw [norm_sub_rev x, norm_sub_rev x y]
    exact hcase_one y x (lt_of_not_ge hy) hx
  · exact hcase_one x y (lt_of_not_ge hx) hy
  · have hx_gt : R < ‖x‖ := lt_of_not_ge hx
    have hy_gt : R < ‖y‖ := lt_of_not_ge hy
    have hx_pos : 0 < ‖x‖ := hR.trans hx_gt
    have hy_pos : 0 < ‖y‖ := hR.trans hy_gt
    let u : EuclideanSpace ℝ (Fin n) := (R / ‖x‖) • x
    let v : EuclideanSpace ℝ (Fin n) := (R / ‖y‖) • y
    have hu_norm : ‖u‖ = R := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hx_pos.le),
        div_mul_cancel₀ R hx_pos.ne']
    have hv_norm : ‖v‖ = R := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hy_pos.le),
        div_mul_cancel₀ R hy_pos.ne']
    have hx_eq : x = (‖x‖ / R) • u := by
      dsimp only [u]
      rw [smul_smul, show ‖x‖ / R * (R / ‖x‖) = 1 by field_simp [hR.ne', hx_pos.ne'], one_smul]
    have hy_eq : y = (‖y‖ / R) • v := by
      dsimp only [v]
      rw [smul_smul, show ‖y‖ / R * (R / ‖y‖) = 1 by field_simp [hR.ne', hy_pos.ne'], one_smul]
    have hcs : inner ℝ u v ≤ R ^ 2 := by
      calc inner ℝ u v ≤ |inner ℝ u v| := le_abs_self _
        _ ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
        _ = R ^ 2 := by rw [hu_norm, hv_norm, sq]
    have h1 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (‖x‖ * ‖y‖ / R ^ 2) * inner ℝ u v + ‖y‖ ^ 2 := by
      rw [norm_sub_sq_real, hx_eq, hy_eq, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      rw [← hx_eq, ← hy_eq]; ring
    have h2 : ‖u - v‖ ^ 2 = R ^ 2 - 2 * inner ℝ u v + R ^ 2 := by
      rw [norm_sub_sq_real, hu_norm, hv_norm]
    have hdiff : ‖x - y‖ ^ 2 - ‖u - v‖ ^ 2 =
        (‖x‖ - ‖y‖) ^ 2 + 2 * (‖x‖ * ‖y‖ / R ^ 2 - 1) * (R ^ 2 - inner ℝ u v) := by
      rw [h1, h2]; field_simp [hR.ne']; ring
    have hxyR : 1 ≤ ‖x‖ * ‖y‖ / R ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hR)]
      nlinarith
    have hnn : 0 ≤ (‖x‖ - ‖y‖) ^ 2 + 2 * (‖x‖ * ‖y‖ / R ^ 2 - 1) * (R ^ 2 - inner ℝ u v) := by
      have hterm2 : 0 ≤ 2 * (‖x‖ * ‖y‖ / R ^ 2 - 1) * (R ^ 2 - inner ℝ u v) := by
        exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
      linarith [sq_nonneg (‖x‖ - ‖y‖)]
    linarith

/-- Replaces the last coordinate of `x` by its absolute value. -/
def absLast (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then |x i| else x i)

lemma lipschitzWith_absLast (hn : 0 < n) : LipschitzWith 1 (absLast hn) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  suffices hsq : ‖absLast hn x - absLast hn y‖ ^ 2 ≤ ‖x - y‖ ^ 2 by
    nlinarith [norm_nonneg (absLast hn x - absLast hn y), norm_nonneg (x - y)]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [absLast, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  split_ifs
  · have h := abs_abs_sub_abs_le_abs_sub (x i) (y i)
    nlinarith [abs_nonneg (|x i| - |y i|), abs_nonneg (x i - y i),
      sq_abs (|x i| - |y i|), sq_abs (x i - y i)]
  · exact le_rfl

/-- `1`-Lipschitz retraction from `ℝⁿ` onto the closed half-ball
`closedBall 0 R ∩ {y | 0 ≤ y ⟨n - 1, _⟩}`. -/
def radialProjHalfBall (hn : 0 < n) (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  radialProjBall R (absLast hn x)

lemma lipschitzWith_radialProjHalfBall (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    LipschitzWith 1 (radialProjHalfBall hn R) := by
  have hcomp : radialProjHalfBall hn R = radialProjBall R ∘ absLast hn := rfl
  rw [hcomp]
  simpa only [mul_one] using (lipschitzWith_radialProjBall hR).comp (lipschitzWith_absLast hn)

lemma radialProjHalfBall_mem (hn : 0 < n) {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    radialProjHalfBall hn R x ∈
      closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩
        {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩} := by
  refine ⟨radialProjBall_mem_closedBall hR _, radialProjBall_coord_nonneg hR ?_⟩
  simp [absLast]

lemma radialProjHalfBall_of_mem (hn : 0 < n) {R : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩
      {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) :
    radialProjHalfBall hn R x = x := by
  have habs : absLast hn x = x := by
    ext i
    dsimp only [absLast]
    split_ifs with hi
    · rw [hi]; exact abs_of_nonneg hx.2
    · rfl
  rw [radialProjHalfBall, habs, radialProjBall_of_mem hx.1]

/-- Clamping a real number to `[a, b]` is `1`-Lipschitz. -/
private lemma abs_clamp_sub_clamp_le (a b t₁ t₂ : ℝ) :
    |max a (min t₁ b) - max a (min t₂ b)| ≤ |t₁ - t₂| := by
  have h1 : |max a (min t₁ b) - max a (min t₂ b)| ≤ |min t₁ b - min t₂ b| := by
    rw [max_comm a (min t₁ b), max_comm a (min t₂ b)]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |min t₁ b - min t₂ b| ≤ |t₁ - t₂| := by
    have hmin : ∀ x : ℝ, min x b = -max (-x) (-b) := fun x ↦ by
      rw [max_neg_neg, neg_neg]
    rw [hmin t₁, hmin t₂, neg_sub_neg, abs_sub_comm]
    exact (abs_max_sub_max_le_abs (-t₁) (-t₂) (-b)).trans (by
      rw [neg_sub_neg, abs_sub_comm])
  exact h1.trans h2

private lemma extendHolderToSlab_holderWith {α : ℝ≥0} {S : Set (EuclideanSpace ℝ (Fin n))}
    {R H₀ : ℝ} (hH₀ : 0 ≤ H₀)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hπ_lip : LipschitzWith 1 π) (hπ_mem : ∀ x, π x ∈ S)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hf_hold : ∀ z₁ ∈ S ×ˢ Icc (-R ^ 2) 0, ∀ z₂ ∈ S ×ˢ Icc (-R ^ 2) 0,
      |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H₀ * parabolicDist z₁ z₂ ^ (α : ℝ)) :
    HolderWith H₀.toNNReal α
      (fun p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0 ↦
        f (π p.1.space) (max (-R ^ 2) (min p.1.time 0))) := by
  intro p q
  rw [edist_dist, edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal H₀ hH₀,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
    ← ENNReal.ofReal_mul hH₀]
  apply ENNReal.ofReal_le_ofReal
  let z₁ := (π p.1.space, max (-R ^ 2) (min p.1.time 0))
  let z₂ := (π q.1.space, max (-R ^ 2) (min q.1.time 0))
  have hmem : ∀ t : ℝ, max (-R ^ 2) (min t 0) ∈ Icc (-R ^ 2) 0 := fun t ↦
    ⟨le_max_left _ _, max_le (by nlinarith) (min_le_right _ _)⟩
  have h1 := hf_hold z₁ ⟨hπ_mem _, hmem _⟩ z₂ ⟨hπ_mem _, hmem _⟩
  have hd_le : parabolicDist z₁ z₂ ≤ dist p q := by
    rw [parabolicDist_def, Subtype.dist_eq, ParabolicSpaceTime.dist_eq, dist_eq_norm]
    have hx_le : ‖z₁.1 - z₂.1‖ ≤ ‖p.1.space - q.1.space‖ := by
      simpa [dist_eq_norm, z₁, z₂] using hπ_lip.dist_le_mul p.1.space q.1.space
    have ht_le : Real.sqrt |z₁.2 - z₂.2| ≤ Real.sqrt |p.1.time - q.1.time| :=
      Real.sqrt_le_sqrt (abs_clamp_sub_clamp_le (-R ^ 2) 0 p.1.time q.1.time)
    exact add_le_add hx_le ht_le
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hd_le (NNReal.coe_nonneg α)) hH₀)

private def extendHolderToSlabBCF {α : ℝ≥0} (hα : 0 < α) {S : Set (EuclideanSpace ℝ (Fin n))}
    {R M₀ H₀ : ℝ} (hH₀ : 0 ≤ H₀)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hπ_lip : LipschitzWith 1 π) (hπ_mem : ∀ x, π x ∈ S)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hf_bd : ∀ z ∈ S ×ˢ Icc (-R ^ 2) 0, |f z.1 z.2| ≤ M₀)
    (hf_hold : ∀ z₁ ∈ S ×ˢ Icc (-R ^ 2) 0, ∀ z₂ ∈ S ×ˢ Icc (-R ^ 2) 0,
      |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H₀ * parabolicDist z₁ z₂ ^ (α : ℝ)) :
    slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0 ↦
      f (π p.1.space) (max (-R ^ 2) (min p.1.time 0)))
    ((extendHolderToSlab_holderWith hH₀ π hπ_lip hπ_mem f hf_hold).continuous hα) M₀ fun p ↦ by
      rw [Real.norm_eq_abs]
      exact hf_bd (π p.1.space, max (-R ^ 2) (min p.1.time 0))
        ⟨hπ_mem _, ⟨le_max_left _ _, max_le (by nlinarith) (min_le_right _ _)⟩⟩

/-- Extends a bounded parabolically `α`-Hölder scalar function on `S × [-R², 0]` to the entire
slab `ℝⁿ × [-1, 0]` via a `1`-Lipschitz spatial retraction `π : ℝⁿ → S` and time clamping,
preserving values on `S × [-R², 0]` and keeping the `HolderSpace` norm at most `M₀ + H₀`. -/
def extendHolderToSlab {α : ℝ≥0} (hα : 0 < α) {S : Set (EuclideanSpace ℝ (Fin n))} {R M₀ H₀ : ℝ}
    (hH₀ : 0 ≤ H₀)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hπ_lip : LipschitzWith 1 π) (hπ_mem : ∀ x, π x ∈ S)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hf_bd : ∀ z ∈ S ×ˢ Icc (-R ^ 2) 0, |f z.1 z.2| ≤ M₀)
    (hf_hold : ∀ z₁ ∈ S ×ˢ Icc (-R ^ 2) 0, ∀ z₂ ∈ S ×ˢ Icc (-R ^ 2) 0,
      |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H₀ * parabolicDist z₁ z₂ ^ (α : ℝ)) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) ℝ :=
  HolderSpace.ofBoundedContinuousFunction
    (extendHolderToSlabBCF hα hH₀ π hπ_lip hπ_mem f hf_bd hf_hold)
    (by
      simpa only [extendHolderToSlabBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
        (extendHolderToSlab_holderWith hH₀ π hπ_lip hπ_mem f hf_hold).memHolder)

@[simp]
lemma extendHolderToSlab_apply {α : ℝ≥0} (hα : 0 < α) {S : Set (EuclideanSpace ℝ (Fin n))}
    {R M₀ H₀ : ℝ} (hH₀ : 0 ≤ H₀)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hπ_lip : LipschitzWith 1 π) (hπ_mem : ∀ x, π x ∈ S)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hf_bd : ∀ z ∈ S ×ˢ Icc (-R ^ 2) 0, |f z.1 z.2| ≤ M₀)
    (hf_hold : ∀ z₁ ∈ S ×ˢ Icc (-R ^ 2) 0, ∀ z₂ ∈ S ×ˢ Icc (-R ^ 2) 0,
      |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H₀ * parabolicDist z₁ z₂ ^ (α : ℝ))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0) :
    extendHolderToSlab hα hH₀ π hπ_lip hπ_mem f hf_bd hf_hold p =
      f (π p.1.space) (max (-R ^ 2) (min p.1.time 0)) := by
  rw [extendHolderToSlab, HolderSpace.ofBoundedContinuousFunction_apply]
  rfl

lemma norm_extendHolderToSlab_le {α : ℝ≥0} (hα : 0 < α) {S : Set (EuclideanSpace ℝ (Fin n))}
    {R M₀ H₀ : ℝ} (hM₀ : 0 ≤ M₀) (hH₀ : 0 ≤ H₀)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hπ_lip : LipschitzWith 1 π) (hπ_mem : ∀ x, π x ∈ S)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hf_bd : ∀ z ∈ S ×ˢ Icc (-R ^ 2) 0, |f z.1 z.2| ≤ M₀)
    (hf_hold : ∀ z₁ ∈ S ×ˢ Icc (-R ^ 2) 0, ∀ z₂ ∈ S ×ˢ Icc (-R ^ 2) 0,
      |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H₀ * parabolicDist z₁ z₂ ^ (α : ℝ)) :
    ‖extendHolderToSlab hα hH₀ π hπ_lip hπ_mem f hf_bd hf_hold‖ ≤ M₀ + H₀ := by
  let g := extendHolderToSlab hα hH₀ π hπ_lip hπ_mem f hf_bd hf_hold
  rw [HolderSpace.norm_def]
  have hsup : ‖g.toBoundedContinuousFunction‖ ≤ M₀ := by
    refine (BoundedContinuousFunction.norm_le hM₀).2 fun p ↦ ?_
    rw [HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs]
    dsimp only [g]
    rw [extendHolderToSlab_apply]
    exact hf_bd (π p.1.space, max (-R ^ 2) (min p.1.time 0))
      ⟨hπ_mem _, ⟨le_max_left _ _, max_le (by nlinarith) (min_le_right _ _)⟩⟩
  have hsemi : (nnHolderNorm α (g.toBoundedContinuousFunction : _ → _) : ℝ) ≤ H₀ := by
    have hhw : HolderWith H₀.toNNReal α (g.toBoundedContinuousFunction : _ → _) := by
      intro p q
      rw [edist_dist, edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal H₀ hH₀,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
        ← ENNReal.ofReal_mul hH₀]
      apply ENNReal.ofReal_le_ofReal
      rw [HolderSpace.toBoundedContinuousFunction_apply,
        HolderSpace.toBoundedContinuousFunction_apply]
      dsimp only [g]
      rw [extendHolderToSlab_apply, extendHolderToSlab_apply]
      let z₁ := (π p.1.space, max (-R ^ 2) (min p.1.time 0))
      let z₂ := (π q.1.space, max (-R ^ 2) (min q.1.time 0))
      have h1 := hf_hold z₁
        ⟨hπ_mem _, ⟨le_max_left _ _, max_le (by nlinarith) (min_le_right _ _)⟩⟩
        z₂ ⟨hπ_mem _, ⟨le_max_left _ _, max_le (by nlinarith) (min_le_right _ _)⟩⟩
      have hd_le : parabolicDist z₁ z₂ ≤ dist p q := by
        rw [parabolicDist_def, Subtype.dist_eq, ParabolicSpaceTime.dist_eq, dist_eq_norm]
        refine add_le_add ?_ (Real.sqrt_le_sqrt (abs_clamp_sub_clamp_le (-R ^ 2) 0 _ _))
        simpa [dist_eq_norm, z₁, z₂] using hπ_lip.dist_le_mul p.1.space q.1.space
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hd_le (NNReal.coe_nonneg α)) hH₀)
    have hnn := hhw.nnholderNorm_le
    exact (NNReal.coe_le_coe.mpr hnn).trans (by rw [Real.coe_toNNReal H₀ hH₀])
  linarith

end Retractions

/-! ### Section 3: Smooth radial parabolic cutoffs -/

section Cutoffs

variable {n : ℕ}

/-- Universal derivative bounds for `Real.smoothTransition` up to order 3. -/
theorem smoothTransition_deriv_bounds :
    ∃ M₁ M₂ M₃ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      (∀ t, |deriv Real.smoothTransition t| ≤ M₁) ∧
      (∀ t, |deriv (deriv Real.smoothTransition) t| ≤ M₂) ∧
      (∀ t, |deriv (deriv (deriv Real.smoothTransition)) t| ≤ M₃) := by
  have h1_supp : ∀ t ∉ Icc (0 : ℝ) 1, deriv Real.smoothTransition t = 0 := fun t ht ↦ by
    rcases not_and_or.mp ht with hlt | hgt
    · have h0 : t < 0 := lt_of_not_ge hlt
      have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds h0) fun s hs ↦
          Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]
    · have h1 : 1 < t := lt_of_not_ge hgt
      have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds h1) fun s hs ↦
          Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]
  have h2_supp : ∀ t ∉ Icc (0 : ℝ) 1, deriv (deriv Real.smoothTransition) t = 0 := fun t ht ↦ by
    have hopen : IsOpen (Icc (0 : ℝ) 1)ᶜ := isClosed_Icc.isOpen_compl
    have hev : deriv Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds ht) fun s hs ↦ h1_supp s hs
    rw [hev.deriv_eq, deriv_const]
  have h3_supp : ∀ t ∉ Icc (0 : ℝ) 1,
      deriv (deriv (deriv Real.smoothTransition)) t = 0 := fun t ht ↦ by
    have hopen : IsOpen (Icc (0 : ℝ) 1)ᶜ := isClosed_Icc.isOpen_compl
    have hev : deriv (deriv Real.smoothTransition) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds ht) fun s hs ↦ h2_supp s hs
    rw [hev.deriv_eq, deriv_const]
  have hcd : ContDiff ℝ 3 Real.smoothTransition := Real.smoothTransition.contDiff
  have hc1 : Continuous (deriv Real.smoothTransition) := (hcd.deriv' (n := 2)).continuous
  have hc2 : Continuous (deriv (deriv Real.smoothTransition)) :=
    ((hcd.deriv' (n := 2)).deriv' (n := 1)).continuous
  have hc3 : Continuous (deriv (deriv (deriv Real.smoothTransition))) :=
    (((hcd.deriv' (n := 2)).deriv' (n := 1)).deriv' (n := 0)).continuous
  have hbdd : ∀ (g : ℝ → ℝ), Continuous g → (∀ t ∉ Icc (0 : ℝ) 1, g t = 0) →
      ∃ M ≥ 0, ∀ t, |g t| ≤ M := fun g hg hsupp ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc 0 1))
    refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have hle : |g t| ≤ M := by simpa only [Real.norm_eq_abs] using hM t ht
      exact hle.trans (le_max_left _ _)
    · rw [hsupp t ht, abs_zero]; exact le_max_right _ _
  obtain ⟨M₁, hM₁, h1⟩ := hbdd _ hc1 h1_supp
  obtain ⟨M₂, hM₂, h2⟩ := hbdd _ hc2 h2_supp
  obtain ⟨M₃, hM₃, h3⟩ := hbdd _ hc3 h3_supp
  exact ⟨M₁, M₂, M₃, hM₁, hM₂, hM₃, h1, h2, h3⟩

/-- Smooth radial spatial cutoff equal to `1` on `closedBall 0 r` and `0` outside
`ball 0 ((r + R) / 2)`. -/
def spatialCutoff (r R : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let ρ := (r + R) / 2
  Real.smoothTransition ((ρ ^ 2 - ‖x‖ ^ 2) / (ρ ^ 2 - r ^ 2))

/-- Smooth temporal cutoff equal to `1` for `t ≥ -r²` and `0` for `t ≤ -((r + R) / 2)²`. -/
def timeCutoffNP (r R t : ℝ) : ℝ :=
  let ρ := (r + R) / 2
  Real.smoothTransition ((t + ρ ^ 2) / (ρ ^ 2 - r ^ 2))

/-- Smooth product parabolic cutoff `χ(x, t) = spatialCutoff r R x * timeCutoffNP r R t`. -/
def parabolicCutoff (r R : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  spatialCutoff r R x * timeCutoffNP r R t

lemma contDiff_spatialCutoff (r R : ℝ) : ContDiff ℝ ∞ (spatialCutoff (n := n) r R) := by
  unfold spatialCutoff
  have hnorm_sq : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) = fun x ↦ inner ℝ x x :=
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnorm_sq).div_const _)

lemma contDiff_timeCutoffNP (r R : ℝ) : ContDiff ℝ ∞ (timeCutoffNP r R) := by
  unfold timeCutoffNP
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

lemma contDiff_parabolicCutoff (r R : ℝ) :
    ContDiff ℝ ∞ (uncurry (parabolicCutoff (n := n) r R)) :=
  ((contDiff_spatialCutoff r R).comp contDiff_fst).mul
    ((contDiff_timeCutoffNP r R).comp contDiff_snd)

@[simp]
lemma parabolicCutoff_apply (r R : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    parabolicCutoff r R x t = spatialCutoff r R x * timeCutoffNP r R t := by rfl

lemma spatialCutoff_mem_Icc (r R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialCutoff r R x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma timeCutoffNP_mem_Icc (r R t : ℝ) :
    timeCutoffNP r R t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma parabolicCutoff_mem_Icc (r R : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    parabolicCutoff r R x t ∈ Icc (0 : ℝ) 1 := by
  rw [parabolicCutoff_apply]
  refine ⟨mul_nonneg (spatialCutoff_mem_Icc r R x).1 (timeCutoffNP_mem_Icc r R t).1, ?_⟩
  calc spatialCutoff r R x * timeCutoffNP r R t
      ≤ 1 * 1 := mul_le_mul (spatialCutoff_mem_Icc r R x).2 (timeCutoffNP_mem_Icc r R t).2
        (timeCutoffNP_mem_Icc r R t).1 zero_le_one
    _ = 1 := one_mul 1

lemma spatialCutoff_eq_one {r R : ℝ} (hr : 0 < r) (hlt : r < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ r) : spatialCutoff r R x = 1 := by
  dsimp only [spatialCutoff]
  apply Real.smoothTransition.one_of_one_le
  have hδ : 0 < ((r + R) / 2) ^ 2 - r ^ 2 := by nlinarith
  rw [le_div_iff₀ hδ, one_mul]
  nlinarith [norm_nonneg x]

lemma spatialCutoff_eq_zero {r R : ℝ} (hr : 0 < r) (hlt : r < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : (r + R) / 2 ≤ ‖x‖) : spatialCutoff r R x = 0 := by
  dsimp only [spatialCutoff]
  apply Real.smoothTransition.zero_of_nonpos
  have hδ : 0 < ((r + R) / 2) ^ 2 - r ^ 2 := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hδ.le

lemma timeCutoffNP_eq_one {r R t : ℝ} (hr : 0 < r) (hlt : r < R) (ht : -r ^ 2 ≤ t) :
    timeCutoffNP r R t = 1 := by
  dsimp only [timeCutoffNP]
  apply Real.smoothTransition.one_of_one_le
  have hδ : 0 < ((r + R) / 2) ^ 2 - r ^ 2 := by nlinarith
  rw [le_div_iff₀ hδ, one_mul]; linarith

lemma timeCutoffNP_eq_zero {r R t : ℝ} (hr : 0 < r) (hlt : r < R) (ht : t ≤ -((r + R) / 2) ^ 2) :
    timeCutoffNP r R t = 0 := by
  dsimp only [timeCutoffNP]
  apply Real.smoothTransition.zero_of_nonpos
  have hδ : 0 < ((r + R) / 2) ^ 2 - r ^ 2 := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

lemma parabolicCutoff_eq_one {r R : ℝ} (hr : 0 < r) (hlt : r < R)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hx : ‖x‖ ≤ r) (ht : -r ^ 2 ≤ t) :
    parabolicCutoff r R x t = 1 := by
  rw [parabolicCutoff, spatialCutoff_eq_one hr hlt hx, timeCutoffNP_eq_one hr hlt ht, mul_one]

lemma parabolicCutoff_eq_zero_of_space {r R : ℝ} (hr : 0 < r) (hlt : r < R)
    {x : EuclideanSpace ℝ (Fin n)} (t : ℝ) (hx : (r + R) / 2 ≤ ‖x‖) :
    parabolicCutoff r R x t = 0 := by
  rw [parabolicCutoff, spatialCutoff_eq_zero hr hlt hx, zero_mul]

lemma parabolicCutoff_eq_zero_of_time {r R : ℝ} (hr : 0 < r) (hlt : r < R)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ≤ -((r + R) / 2) ^ 2) :
    parabolicCutoff r R x t = 0 := by
  rw [parabolicCutoff, timeCutoffNP_eq_zero hr hlt ht, mul_zero]

private lemma norm_smulRightL_apply_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E →L[ℝ] ℝ) :
    ‖ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simp only [ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply, Real.norm_eq_abs, smul_eq_mul, abs_mul]
  have h1 : |f v| ≤ ‖f‖ * ‖v‖ := by simpa only [Real.norm_eq_abs] using f.le_opNorm v
  have h2 : |g w| ≤ ‖g‖ * ‖w‖ := by simpa only [Real.norm_eq_abs] using g.le_opNorm w
  calc |f v| * |g w| ≤ (‖f‖ * ‖v‖) * (‖g‖ * ‖w‖) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = ‖f‖ * ‖g‖ * ‖v‖ * ‖w‖ := by ring

private lemma norm_innerSL_le_one :
    ‖(innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      rw [one_mul, Real.norm_eq_abs, innerSL_apply_apply]
      exact abs_real_inner_le_norm x v

private lemma hasFDerivAt_spatialArg {r R : ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        (((r + R) / 2) ^ 2 - ‖y‖ ^ 2) / (((r + R) / 2) ^ 2 - r ^ 2))
      ((-(2 * (((r + R) / 2) ^ 2 - r ^ 2)⁻¹)) • innerSL ℝ x) x := by
  let ρ : ℝ := (r + R) / 2
  let δ : ℝ := ρ ^ 2 - r ^ 2
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) = fun y ↦ inner ℝ y y :=
      funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [real_inner_comm]
    ring
  have h2 : HasFDerivAt (fun y ↦ δ⁻¹ * (ρ ^ 2 - ‖y‖ ^ 2))
      (δ⁻¹ • (0 - (2 : ℝ) • innerSL ℝ x)) x :=
    ((hasFDerivAt_const (ρ ^ 2) x).sub hsq).const_mul δ⁻¹
  have h2' : HasFDerivAt (fun y ↦ (ρ ^ 2 - ‖y‖ ^ 2) / δ)
      (δ⁻¹ • (0 - (2 : ℝ) • innerSL ℝ x)) x := by
    convert h2 using 1
    funext y; rw [div_eq_inv_mul]
  refine h2'.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [_root_.smul_apply, _root_.sub_apply, _root_.zero_apply, smul_eq_mul]
  ring

private lemma fderiv_spatialCutoff_eq {r R : ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (spatialCutoff r R) x =
      (-(2 * (((r + R) / 2) ^ 2 - r ^ 2)⁻¹) *
        deriv Real.smoothTransition ((((r + R) / 2) ^ 2 - ‖x‖ ^ 2) / (((r + R) / 2) ^ 2 - r ^ 2))) •
      innerSL ℝ x := by
  have hT_d1 : ∀ u, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition u) u := fun u ↦
    ((Real.smoothTransition.contDiff (n := 3)).differentiable (by decide) u).hasDerivAt
  have hcomp := (hT_d1 _).comp_hasFDerivAt x (hasFDerivAt_spatialArg (r := r) (R := R) x)
  change HasFDerivAt (spatialCutoff r R) _ x at hcomp
  rw [hcomp.fderiv]
  ext v
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

private lemma fderiv2_spatialCutoff_eq {r R : ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    let δ := ((r + R) / 2) ^ 2 - r ^ 2
    let sx := (((r + R) / 2) ^ 2 - ‖x‖ ^ 2) / δ
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := innerSL ℝ
    fderiv ℝ (fderiv ℝ (spatialCutoff r R)) x =
      (-(2 * δ⁻¹) * deriv Real.smoothTransition sx) • L +
        ((4 * δ⁻¹ ^ 2) * deriv (deriv Real.smoothTransition) sx) •
          (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (L x) (L x)) := by
  intro δ sx L
  let s : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (((r + R) / 2) ^ 2 - ‖y‖ ^ 2) / δ
  have hT_d2 : HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) sx) sx :=
    (((Real.smoothTransition.contDiff (n := 3)).deriv' (n := 2)).differentiable (by decide)
      sx).hasDerivAt
  have hfun : fderiv ℝ (spatialCutoff r R) =
      fun y ↦ (-(2 * δ⁻¹) * deriv Real.smoothTransition (s y)) • L y :=
    funext (fderiv_spatialCutoff_eq (r := r) (R := R))
  rw [hfun]
  have hcoeff : HasFDerivAt (fun y ↦ -(2 * δ⁻¹) * deriv Real.smoothTransition (s y))
      ((4 * δ⁻¹ ^ 2 * deriv (deriv Real.smoothTransition) sx) • L x) x := by
    have h1 := (hT_d2.comp_hasFDerivAt x (hasFDerivAt_spatialArg (r := r) (R := R) x)).const_mul
      (-(2 * δ⁻¹))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [_root_.smul_apply, smul_eq_mul]; ring
  have hprod : HasFDerivAt (fun y ↦ (-(2 * δ⁻¹) * deriv Real.smoothTransition (s y)) • L y)
      ((-(2 * δ⁻¹) * deriv Real.smoothTransition sx) • L +
        ((4 * δ⁻¹ ^ 2 * deriv (deriv Real.smoothTransition) sx) • L x).smulRight (L x)) x :=
    hcoeff.smul (L.hasFDerivAt (x := x))
  rw [hprod.fderiv]
  ext v w
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRightL_apply_apply, smul_eq_mul]
  ring

private lemma exists_hasFDerivAt_inner_smulRight (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ ≤ 1) :
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := innerSL ℝ
    let S2 := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    ∃ D : EuclideanSpace ℝ (Fin n) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      HasFDerivAt (fun y ↦ S2 (L y) (L y)) D x ∧ ∀ v, ‖D v‖ ≤ 2 * ‖v‖ := by
  intro L S2
  have hL : ‖L‖ ≤ 1 := norm_innerSL_le_one
  have hLx : ‖L x‖ ≤ 1 :=
    (L.le_opNorm x).trans ((mul_le_of_le_one_left (norm_nonneg x) hL).trans hx)
  have hraw := S2.hasFDerivAt_of_bilinear (L.hasFDerivAt (x := x)) (L.hasFDerivAt (x := x))
  refine ⟨_, hraw, fun v ↦ ?_⟩
  have hLv : ‖L v‖ ≤ ‖v‖ := (L.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hL)
  have h1 : ‖S2 (L x) (L v)‖ ≤ ‖v‖ :=
    (norm_smulRightL_apply_apply_le (L x) (L v)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hLx).trans hLv)
  have h2 : ‖S2 (L v) (L x)‖ ≤ ‖v‖ :=
    (norm_smulRightL_apply_apply_le (L v) (L x)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hLx).trans hLv)
  change ‖S2 (L x) (L v) + S2 (L v) (L x)‖ ≤ 2 * ‖v‖
  exact (norm_add_le _ _).trans (by linarith)

private lemma norm_fderiv3_spatialCutoff_le {M₁ M₂ M₃ r R : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hT2 : ∀ t, |deriv (deriv Real.smoothTransition) t| ≤ M₂)
    (hT3 : ∀ t, |deriv (deriv (deriv Real.smoothTransition)) t| ≤ M₃)
    (hr : 1 / 2 ≤ r) (hlt : r < R) (hR : R ≤ 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (spatialCutoff r R))) x‖ ≤
      128 * (M₁ + M₂ + M₃ + 1) / (R - r) ^ 3 := by
  let K : ℝ := 128 * (M₁ + M₂ + M₃ + 1)
  let ρ : ℝ := (r + R) / 2
  let δ : ℝ := ρ ^ 2 - r ^ 2
  have hRr : 0 < R - r := sub_pos.mpr hlt
  have hRr_le : R - r ≤ 1 := by linarith
  have hδ_ge : (R - r) / 2 ≤ δ := by dsimp only [δ, ρ]; nlinarith
  have hδ_pos : 0 < δ := by linarith
  have hinv_δ : δ⁻¹ ≤ 2 / (R - r) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hδ_pos hRr]; linarith
  have hinv_δ_sq : δ⁻¹ ^ 2 ≤ 4 / (R - r) ^ 2 := by
    calc δ⁻¹ ^ 2 ≤ (2 / (R - r)) ^ 2 := by gcongr
      _ = 4 / (R - r) ^ 2 := by rw [div_pow]; norm_num
  have hinv_δ_cu : δ⁻¹ ^ 3 ≤ 8 / (R - r) ^ 3 := by
    calc δ⁻¹ ^ 3 ≤ (2 / (R - r)) ^ 3 := by gcongr
      _ = 8 / (R - r) ^ 3 := by rw [div_pow]; norm_num
  let s : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (ρ ^ 2 - ‖y‖ ^ 2) / δ
  let L_inner : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := innerSL ℝ
  have hL_inner : ‖L_inner‖ ≤ 1 := norm_innerSL_le_one
  by_cases hx : ‖x‖ ≤ 1
  · have hLx : ‖L_inner x‖ ≤ 1 := (L_inner.le_opNorm x).trans
      ((mul_le_of_le_one_left (norm_nonneg x) hL_inner).trans hx)
    let S2 := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    have hT_cd : ContDiff ℝ 3 Real.smoothTransition := Real.smoothTransition.contDiff
    have hT_d2 : HasDerivAt (deriv Real.smoothTransition)
        (deriv (deriv Real.smoothTransition) (s x)) (s x) :=
      ((hT_cd.deriv' (n := 2)).differentiable (by decide) (s x)).hasDerivAt
    have hT_d3 : HasDerivAt (deriv (deriv Real.smoothTransition))
        (deriv (deriv (deriv Real.smoothTransition)) (s x)) (s x) :=
      (((hT_cd.deriv' (n := 2)).deriv' (n := 1)).differentiable (by decide) (s x)).hasDerivAt
    have hfun : fderiv ℝ (fderiv ℝ (spatialCutoff r R)) =
        fun y ↦ (-(2 * δ⁻¹) * deriv Real.smoothTransition (s y)) • L_inner +
          ((4 * δ⁻¹ ^ 2) * deriv (deriv Real.smoothTransition) (s y)) •
            S2 (L_inner y) (L_inner y) :=
      funext (fderiv2_spatialCutoff_eq (r := r) (R := R))
    rw [hfun]
    have hs_fd := hasFDerivAt_spatialArg (r := r) (R := R) x
    have hA : HasFDerivAt (fun y ↦ (-(2 * δ⁻¹) * deriv Real.smoothTransition (s y)) • L_inner)
        (((4 * δ⁻¹ ^ 2 * deriv (deriv Real.smoothTransition) (s x)) • L_inner x).smulRight
          L_inner) x := by
      have h1 := (hT_d2.comp_hasFDerivAt x hs_fd).const_mul (-(2 * δ⁻¹))
      have h1' : HasFDerivAt (fun y ↦ -(2 * δ⁻¹) * deriv Real.smoothTransition (s y))
          ((4 * δ⁻¹ ^ 2 * deriv (deriv Real.smoothTransition) (s x)) • L_inner x) x :=
        h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
          simp only [_root_.smul_apply, smul_eq_mul]; ring)
      exact h1'.smul_const L_inner
    have hB1 : HasFDerivAt (fun y ↦ (4 * δ⁻¹ ^ 2) * deriv (deriv Real.smoothTransition) (s y))
        ((-(8 * δ⁻¹ ^ 3) * deriv (deriv (deriv Real.smoothTransition)) (s x)) • L_inner x) x := by
      have h1 := (hT_d3.comp_hasFDerivAt x hs_fd).const_mul (4 * δ⁻¹ ^ 2)
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [_root_.smul_apply, smul_eq_mul]; ring
    obtain ⟨D2S, hB2, hD2S_bd⟩ := exists_hasFDerivAt_inner_smulRight x hx
    have htot := hA.add (hB1.smul hB2)
    change HasFDerivAt (fun y ↦
        (-(2 * δ⁻¹) * deriv Real.smoothTransition (s y)) • L_inner +
          ((4 * δ⁻¹ ^ 2) * deriv (deriv Real.smoothTransition) (s y)) •
            S2 (L_inner y) (L_inner y)) _ x at htot
    rw [htot.fderiv]
    have hcoeff2_bd : 4 * δ⁻¹ ^ 2 * |deriv (deriv Real.smoothTransition) (s x)| ≤
        16 * M₂ / (R - r) ^ 3 := by
      have hsq : 4 * δ⁻¹ ^ 2 * |deriv (deriv Real.smoothTransition) (s x)| ≤
          16 * M₂ / (R - r) ^ 2 := by
        calc 4 * δ⁻¹ ^ 2 * |deriv (deriv Real.smoothTransition) (s x)|
            ≤ 4 * (4 / (R - r) ^ 2) * M₂ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hinv_δ_sq (by norm_num))
                (hT2 _) (abs_nonneg _) (by positivity)
          _ = 16 * M₂ / (R - r) ^ 2 := by ring
      have hpow : 16 * M₂ / (R - r) ^ 2 ≤ 16 * M₂ / (R - r) ^ 3 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hRr) (pow_pos hRr 3)]
        have hcub : (R - r) ^ 3 ≤ (R - r) ^ 2 := by
          calc (R - r) ^ 3 = (R - r) ^ 2 * (R - r) := by ring
            _ ≤ (R - r) ^ 2 * 1 := mul_le_mul_of_nonneg_left hRr_le (sq_nonneg _)
            _ = (R - r) ^ 2 := mul_one _
        exact mul_le_mul_of_nonneg_left hcub (by positivity)
      exact hsq.trans hpow
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hLv_abs : |L_inner x v| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using
        ((L_inner x).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hLx)
    have hnormA : ‖(((4 * δ⁻¹ ^ 2 * deriv (deriv Real.smoothTransition) (s x)) •
        L_inner x).smulRight L_inner) v‖ ≤ 16 * M₂ / (R - r) ^ 3 * ‖v‖ := by
      simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 4 * δ⁻¹ ^ 2)]
      calc 4 * δ⁻¹ ^ 2 * |deriv (deriv Real.smoothTransition) (s x)| * |L_inner x v| * ‖L_inner‖
          ≤ 16 * M₂ / (R - r) ^ 3 * ‖v‖ * 1 :=
            mul_le_mul (mul_le_mul hcoeff2_bd hLv_abs (abs_nonneg _) (by positivity))
              hL_inner (norm_nonneg _) (by positivity)
        _ = 16 * M₂ / (R - r) ^ 3 * ‖v‖ := mul_one _
    have hS2_xx : ‖S2 (L_inner x) (L_inner x)‖ ≤ 1 :=
      (norm_smulRightL_apply_apply_le (L_inner x) (L_inner x)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hLx).trans hLx)
    have hnormB1 : ‖((-(8 * δ⁻¹ ^ 3) * deriv (deriv (deriv Real.smoothTransition)) (s x)) •
        L_inner x) v • S2 (L_inner x) (L_inner x)‖ ≤ 64 * M₃ / (R - r) ^ 3 * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      simp only [_root_.smul_apply, smul_eq_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 8 * δ⁻¹ ^ 3)]
      have h1 : 8 * δ⁻¹ ^ 3 * |deriv (deriv (deriv Real.smoothTransition)) (s x)| ≤
          64 * M₃ / (R - r) ^ 3 := by
        calc 8 * δ⁻¹ ^ 3 * |deriv (deriv (deriv Real.smoothTransition)) (s x)|
            ≤ 8 * (8 / (R - r) ^ 3) * M₃ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hinv_δ_cu (by norm_num))
                (hT3 _) (abs_nonneg _) (by positivity)
          _ = 64 * M₃ / (R - r) ^ 3 := by ring
      calc 8 * δ⁻¹ ^ 3 * |deriv (deriv (deriv Real.smoothTransition)) (s x)| * |L_inner x v| *
            ‖S2 (L_inner x) (L_inner x)‖
          ≤ 64 * M₃ / (R - r) ^ 3 * ‖v‖ * 1 :=
            mul_le_mul (mul_le_mul h1 hLv_abs (abs_nonneg _) (by positivity))
              hS2_xx (norm_nonneg _) (by positivity)
        _ = 64 * M₃ / (R - r) ^ 3 * ‖v‖ := mul_one _
    have hnormB2 : ‖(4 * δ⁻¹ ^ 2 * deriv (deriv Real.smoothTransition) (s x)) •
        D2S v‖ ≤ 32 * M₂ / (R - r) ^ 3 * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < 4 * δ⁻¹ ^ 2)]
      calc 4 * δ⁻¹ ^ 2 * |deriv (deriv Real.smoothTransition) (s x)| * ‖D2S v‖
          ≤ 16 * M₂ / (R - r) ^ 3 * (2 * ‖v‖) :=
            mul_le_mul hcoeff2_bd (hD2S_bd v) (norm_nonneg _) (by positivity)
        _ = 32 * M₂ / (R - r) ^ 3 * ‖v‖ := by ring
    simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply]
    have htri := (norm_add_le _ _).trans (add_le_add hnormA
      ((norm_add_le _ _).trans (add_le_add hnormB2 hnormB1)))
    have hsum : 16 * M₂ / (R - r) ^ 3 * ‖v‖ +
        (32 * M₂ / (R - r) ^ 3 * ‖v‖ + 64 * M₃ / (R - r) ^ 3 * ‖v‖) ≤
        K / (R - r) ^ 3 * ‖v‖ := by
      have hle : (16 * M₂ + 32 * M₂ + 64 * M₃) / (R - r) ^ 3 ≤ K / (R - r) ^ 3 :=
        div_le_div_of_nonneg_right (by dsimp only [K]; linarith) (pow_nonneg hRr.le 3)
      calc 16 * M₂ / (R - r) ^ 3 * ‖v‖ +
            (32 * M₂ / (R - r) ^ 3 * ‖v‖ + 64 * M₃ / (R - r) ^ 3 * ‖v‖)
          = (16 * M₂ + 32 * M₂ + 64 * M₃) / (R - r) ^ 3 * ‖v‖ := by ring
        _ ≤ K / (R - r) ^ 3 * ‖v‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg v)
    exact htri.trans hsum
  · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | 1 < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    have hev : spatialCutoff r R =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds (lt_of_not_ge hx)) fun y hy ↦
        spatialCutoff_eq_zero (by linarith) hlt (by linarith [mem_ofPred_eq.mp hy])
    have hev1 : fderiv ℝ (spatialCutoff r R) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      hev.fderiv.mono fun y hy ↦ by rw [hy, fderiv_const_apply]
    have hev2 : fderiv ℝ (fderiv ℝ (spatialCutoff r R)) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      hev1.fderiv.mono fun y hy ↦ by rw [hy, fderiv_const_apply]
    rw [hev2.fderiv_eq, fderiv_const_apply, norm_zero]
    positivity

/-- Explicit `(R - r)^{-k}` bounds on all derivatives of `spatialCutoff r R` and `timeCutoffNP r R`
for `1 / 2 ≤ r < R ≤ 1`, independent of `n`, `r`, and `R`. -/
theorem cutoff_deriv_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ {r R : ℝ}, 1 / 2 ≤ r → r < R → R ≤ 1 →
      (∀ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (spatialCutoff r R) x‖ ≤ K / (R - r)) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        ‖fderiv ℝ (fderiv ℝ (spatialCutoff r R)) x‖ ≤ K / (R - r) ^ 2) ∧
      (∀ x y : EuclideanSpace ℝ (Fin n),
        ‖fderiv ℝ (fderiv ℝ (spatialCutoff r R)) x -
          fderiv ℝ (fderiv ℝ (spatialCutoff r R)) y‖ ≤ K / (R - r) ^ 3 * ‖x - y‖) ∧
      (∀ t, |deriv (timeCutoffNP r R) t| ≤ K / (R - r)) ∧
      (∀ t s, |deriv (timeCutoffNP r R) t - deriv (timeCutoffNP r R) s| ≤
        K / (R - r) ^ 2 * |t - s|) := by
  obtain ⟨M₁, M₂, M₃, hM₁, hM₂, hM₃, hT1, hT2, hT3⟩ := smoothTransition_deriv_bounds
  let K : ℝ := 128 * (M₁ + M₂ + M₃ + 1)
  refine ⟨K, by positivity, fun {r R} hr hlt hR ↦ ?_⟩
  let ρ : ℝ := (r + R) / 2
  let δ : ℝ := ρ ^ 2 - r ^ 2
  have hRr : 0 < R - r := sub_pos.mpr hlt
  have hRr_le : R - r ≤ 1 := by linarith
  have hδ_ge : (R - r) / 2 ≤ δ := by dsimp only [δ, ρ]; nlinarith
  have hδ_pos : 0 < δ := by linarith
  have hinv_δ : δ⁻¹ ≤ 2 / (R - r) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hδ_pos hRr]; linarith
  have hinv_δ_sq : δ⁻¹ ^ 2 ≤ 4 / (R - r) ^ 2 := by
    calc δ⁻¹ ^ 2 ≤ (2 / (R - r)) ^ 2 := by gcongr
      _ = 4 / (R - r) ^ 2 := by rw [div_pow]; norm_num
  let s : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (ρ ^ 2 - ‖x‖ ^ 2) / δ
  let L_inner : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := innerSL ℝ
  have hL_inner : ‖L_inner‖ ≤ 1 := norm_innerSL_le_one
  have hT_cd : ContDiff ℝ 3 Real.smoothTransition := Real.smoothTransition.contDiff
  have hT_d1 : ∀ u, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition u) u := fun u ↦
    (hT_cd.differentiable (by decide) u).hasDerivAt
  have hT_d2 : ∀ u, HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) u) u := fun u ↦
    ((hT_cd.deriv' (n := 2)).differentiable (by decide) u).hasDerivAt
  have hfd1_bd : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (spatialCutoff r R) x‖ ≤ K / (R - r) := fun x ↦ by
    rw [fderiv_spatialCutoff_eq]
    by_cases hx : ‖x‖ ≤ 1
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_two,
        abs_of_pos (inv_pos.mpr hδ_pos)]
      have hLx : ‖L_inner x‖ ≤ 1 := (L_inner.le_opNorm x).trans
        ((mul_le_mul_of_nonneg_right hL_inner (norm_nonneg x)).trans (by linarith))
      have hstep1 : 2 * δ⁻¹ * |deriv Real.smoothTransition (s x)| ≤ 4 * M₁ / (R - r) := by
        calc 2 * δ⁻¹ * |deriv Real.smoothTransition (s x)|
            ≤ 2 * (2 / (R - r)) * M₁ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hinv_δ (by norm_num))
                (hT1 _) (abs_nonneg _) (by positivity)
          _ = 4 * M₁ / (R - r) := by ring
      have h1 : 2 * δ⁻¹ * |deriv Real.smoothTransition (s x)| * ‖L_inner x‖ ≤
          4 * M₁ / (R - r) :=
        (mul_le_of_le_one_right (by positivity) hLx).trans hstep1
      exact h1.trans (div_le_div_of_nonneg_right (by dsimp only [K]; linarith) hRr.le)
    · have hs_neg : s x < 0 := by
        dsimp only [s, ρ]; have hx1 : 1 < ‖x‖ := lt_of_not_ge hx
        exact div_neg_of_neg_of_pos (by nlinarith) hδ_pos
      have h0 : deriv Real.smoothTransition (s x) = 0 := by
        have hev : Real.smoothTransition =ᶠ[𝓝 (s x)] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hs_neg) fun u hu ↦
            Real.smoothTransition.zero_of_nonpos hu.le
        rw [hev.deriv_eq, deriv_const]
      rw [show ((((r + R) / 2) ^ 2 - ‖x‖ ^ 2) / (((r + R) / 2) ^ 2 - r ^ 2)) = s x from rfl,
        h0, mul_zero, zero_smul, norm_zero]
      positivity
  have hfd2_bd : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (fderiv ℝ (spatialCutoff r R)) x‖ ≤ K / (R - r) ^ 2 := fun x ↦ by
    rw [fderiv2_spatialCutoff_eq]
    by_cases hx : ‖x‖ ≤ 1
    · have hLx : ‖L_inner x‖ ≤ 1 := (L_inner.le_opNorm x).trans
        ((mul_le_mul_of_nonneg_right hL_inner (norm_nonneg x)).trans (by linarith))
      have hsmulR : ‖ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (L_inner x) (L_inner x)‖ ≤ 1 :=
        (norm_smulRightL_apply_apply_le (L_inner x) (L_inner x)).trans
          (by nlinarith [norm_nonneg (L_inner x)])
      have ht1 : ‖(-(2 * δ⁻¹) * deriv Real.smoothTransition (s x)) • L_inner‖ ≤
          4 * M₁ / (R - r) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_two,
          abs_of_pos (inv_pos.mpr hδ_pos)]
        have h1 : 2 * δ⁻¹ * |deriv Real.smoothTransition (s x)| ≤ 4 * M₁ / (R - r) := by
          calc 2 * δ⁻¹ * |deriv Real.smoothTransition (s x)|
              ≤ 2 * (2 / (R - r)) * M₁ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hinv_δ (by norm_num))
                  (hT1 _) (abs_nonneg _) (by positivity)
            _ = 4 * M₁ / (R - r) := by ring
        have h2 : 4 * M₁ / (R - r) ≤ 4 * M₁ / (R - r) ^ 2 := by
          rw [div_le_div_iff₀ hRr (sq_pos_of_pos hRr)]
          have hRr_sq : (R - r) ^ 2 ≤ R - r := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hRr_sq (by linarith : 0 ≤ 4 * M₁)]
        exact (mul_le_of_le_one_right (by positivity) hL_inner).trans (h1.trans h2)
      have ht2 : ‖((4 * δ⁻¹ ^ 2) * deriv (deriv Real.smoothTransition) (s x)) •
          (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (L_inner x) (L_inner x))‖ ≤
          16 * M₂ / (R - r) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 4 * δ⁻¹ ^ 2)]
        have h1 : 4 * δ⁻¹ ^ 2 * |deriv (deriv Real.smoothTransition) (s x)| ≤
            16 * M₂ / (R - r) ^ 2 := by
          calc 4 * δ⁻¹ ^ 2 * |deriv (deriv Real.smoothTransition) (s x)|
              ≤ 4 * (4 / (R - r) ^ 2) * M₂ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hinv_δ_sq (by norm_num))
                  (hT2 _) (abs_nonneg _) (by positivity)
            _ = 16 * M₂ / (R - r) ^ 2 := by ring
        exact (mul_le_of_le_one_right (by positivity) hsmulR).trans h1
      calc ‖(-(2 * δ⁻¹) * deriv Real.smoothTransition (s x)) • L_inner + _‖
          ≤ 4 * M₁ / (R - r) ^ 2 + 16 * M₂ / (R - r) ^ 2 :=
            (norm_add_le _ _).trans (add_le_add ht1 ht2)
        _ = (4 * M₁ + 16 * M₂) / (R - r) ^ 2 := by ring
        _ ≤ K / (R - r) ^ 2 :=
            div_le_div_of_nonneg_right (by dsimp only [K]; linarith) (sq_nonneg _)
    · have hs_neg : s x < 0 := by
        dsimp only [s, ρ]; have hx1 : 1 < ‖x‖ := lt_of_not_ge hx
        exact div_neg_of_neg_of_pos (by nlinarith) hδ_pos
      have h10 : deriv Real.smoothTransition (s x) = 0 := by
        have hev : Real.smoothTransition =ᶠ[𝓝 (s x)] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hs_neg) fun u hu ↦
            Real.smoothTransition.zero_of_nonpos hu.le
        rw [hev.deriv_eq, deriv_const]
      have h20 : deriv (deriv Real.smoothTransition) (s x) = 0 := by
        have hev : deriv Real.smoothTransition =ᶠ[𝓝 (s x)] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hs_neg) fun u hu ↦ by
            have hev2 : Real.smoothTransition =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
              Filter.eventually_of_mem (Iio_mem_nhds hu) fun w hw ↦
                Real.smoothTransition.zero_of_nonpos hw.le
            rw [hev2.deriv_eq, deriv_const]
        rw [hev.deriv_eq, deriv_const]
      change ‖(-(2 * δ⁻¹) * deriv Real.smoothTransition (s x)) • L_inner +
          ((4 * δ⁻¹ ^ 2) * deriv (deriv Real.smoothTransition) (s x)) • _‖ ≤ _
      rw [h10, h20]; simp only [mul_zero, zero_smul, add_zero, norm_zero]; positivity
  have hfd2_lip : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (fderiv ℝ (spatialCutoff r R)) x -
        fderiv ℝ (fderiv ℝ (spatialCutoff r R)) y‖ ≤ K / (R - r) ^ 3 * ‖x - y‖ := by
    intro x y
    have hc3 : ContDiff ℝ 3 (spatialCutoff (n := n) r R) :=
      (contDiff_spatialCutoff r R).of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)
    have hc2 : ContDiff ℝ 2 (fderiv ℝ (spatialCutoff (n := n) r R)) :=
      hc3.fderiv_right (m := 2) (by decide)
    have hc1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (spatialCutoff (n := n) r R))) :=
      hc2.fderiv_right (m := 1) (by decide)
    have hdiff : Differentiable ℝ (fderiv ℝ (fderiv ℝ (spatialCutoff r R))) :=
      hc1.differentiable one_ne_zero
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
      (fun z _ ↦ hdiff z)
      (fun z _ ↦ norm_fderiv3_spatialCutoff_le hM₁ hM₂ hM₃ hT2 hT3 hr hlt hR z)
      convex_univ (mem_univ y) (mem_univ x)
  have ht_d1 : ∀ t, deriv (timeCutoffNP r R) t =
      δ⁻¹ * deriv Real.smoothTransition ((t + ρ ^ 2) / δ) := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u + ρ ^ 2) / δ) δ⁻¹ t := by
      simpa using ((hasDerivAt_id t).add_const (ρ ^ 2)).div_const δ
    have h2 := (hT_d1 ((t + ρ ^ 2) / δ)).comp t h1
    change HasDerivAt (timeCutoffNP r R) _ t at h2
    rw [h2.deriv, mul_comm]
  have ht_d1_bd : ∀ t, |deriv (timeCutoffNP r R) t| ≤ K / (R - r) := fun t ↦ by
    rw [ht_d1 t, abs_mul, abs_of_pos (inv_pos.mpr hδ_pos)]
    calc δ⁻¹ * |deriv Real.smoothTransition ((t + ρ ^ 2) / δ)|
        ≤ (2 / (R - r)) * M₁ := mul_le_mul hinv_δ (hT1 _) (abs_nonneg _) (by positivity)
      _ = 2 * M₁ / (R - r) := by ring
      _ ≤ K / (R - r) := div_le_div_of_nonneg_right (by dsimp only [K]; linarith) hRr.le
  have ht_d2_bd : ∀ t, |deriv (deriv (timeCutoffNP r R)) t| ≤ K / (R - r) ^ 2 := fun t ↦ by
    have hfun : deriv (timeCutoffNP r R) =
        fun u ↦ δ⁻¹ * deriv Real.smoothTransition ((u + ρ ^ 2) / δ) := funext ht_d1
    rw [hfun]
    have h1 : HasDerivAt (fun u : ℝ ↦ (u + ρ ^ 2) / δ) δ⁻¹ t := by
      simpa using ((hasDerivAt_id t).add_const (ρ ^ 2)).div_const δ
    have h2 : HasDerivAt (fun u ↦ δ⁻¹ * deriv Real.smoothTransition ((u + ρ ^ 2) / δ))
        (δ⁻¹ * (deriv (deriv Real.smoothTransition) ((t + ρ ^ 2) / δ) * δ⁻¹)) t := by
      simpa only [Function.comp_def] using ((hT_d2 ((t + ρ ^ 2) / δ)).comp t h1).const_mul δ⁻¹
    rw [h2.deriv, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hδ_pos)]
    have hsq : δ⁻¹ * (|deriv (deriv Real.smoothTransition) ((t + ρ ^ 2) / δ)| * δ⁻¹) =
        δ⁻¹ ^ 2 * |deriv (deriv Real.smoothTransition) ((t + ρ ^ 2) / δ)| := by ring
    rw [hsq]
    calc δ⁻¹ ^ 2 * |deriv (deriv Real.smoothTransition) ((t + ρ ^ 2) / δ)|
        ≤ (4 / (R - r) ^ 2) * M₂ :=
          mul_le_mul hinv_δ_sq (hT2 _) (abs_nonneg _) (by positivity)
      _ = 4 * M₂ / (R - r) ^ 2 := by ring
      _ ≤ K / (R - r) ^ 2 :=
          div_le_div_of_nonneg_right (by dsimp only [K]; linarith) (sq_nonneg _)
  have ht_lip : ∀ t s, |deriv (timeCutoffNP r R) t - deriv (timeCutoffNP r R) s| ≤
      K / (R - r) ^ 2 * |t - s| := fun t s ↦ by
    have hdiff : Differentiable ℝ (deriv (timeCutoffNP r R)) :=
      (((contDiff_timeCutoffNP r R).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).deriv' (n := 1)
        |>.differentiable one_ne_zero)
    have hconv := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (fun z _ ↦ hdiff z) (fun z _ ↦ by simpa only [Real.norm_eq_abs] using ht_d2_bd z)
      convex_univ (mem_univ s) (mem_univ t)
    simpa only [Real.norm_eq_abs] using hconv
  exact ⟨hfd1_bd, hfd2_bd, hfd2_lip, ht_d1_bd, ht_lip⟩

end Cutoffs

end TauCeti.PDE
