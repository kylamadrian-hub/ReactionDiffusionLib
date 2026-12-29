/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.PosPartPow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The expansion-of-positivity barrier (internal)

The barrier of Chen, Ch. 7, proof of Lemma 3.2 (with the fourth power in place of the square, so
that it is `C²`):

`φ(x, t) = E(t)^{−m} ((1 − s)₊)⁴`, `E(t) = N (t − t₀)/R² + ε²`, `s = ‖x − x₀‖²/(R² E(t))`,

and its classical derivatives on `{E > 0}`:

* `φ_t = −(N/R²) E^{−m−1} (m (1−s)₊⁴ − 4 s (1−s)₊³)`;
* `D_i φ = −8 E^{−m−1} (1−s)₊³ yᵢ / R²`, `y = x − x₀`;
* `D_l D_i φ = E^{−m−1}/R² (48 (1−s)₊² yᵢ y_l /(R² E) − 8 (1−s)₊³ δ_{il})`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.hasDerivAt_barrier_time`
* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.hasDerivAt_barrier_space`
* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.hasDerivAt_barrierX_space`

## References

* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 7, Lemma 3.2, (3.9), p. 165.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open Set Filter
open scoped RealInnerProductSpace Topology

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `(max x 0)^k`. -/
@[expose] def pp (k : ℕ) (x : ℝ) : ℝ := (max x 0) ^ k

/-- `E(t) = N (t − t₀)/R² + ε²`. -/
@[expose] def bE (R t₀ N ε t : ℝ) : ℝ := N * (t - t₀) / R ^ 2 + ε ^ 2

/-- `s = ‖x − x₀‖²/(R² E(t))`. -/
@[expose] def bS (x₀ : 𝔼) (R t₀ N ε : ℝ) (x : 𝔼) (t : ℝ) : ℝ :=
  ‖x - x₀‖ ^ 2 / (R ^ 2 * bE R t₀ N ε t)

/-- The barrier `φ = E^{−m} ((1 − s)₊)⁴`. -/
@[expose] def barrier (x₀ : 𝔼) (R t₀ N ε : ℝ) (m : ℕ) (x : 𝔼) (t : ℝ) : ℝ :=
  (bE R t₀ N ε t)⁻¹ ^ m * pp 4 (1 - bS x₀ R t₀ N ε x t)

/-- `φ_t`. -/
@[expose] def barrierT (x₀ : 𝔼) (R t₀ N ε : ℝ) (m : ℕ) (x : 𝔼) (t : ℝ) : ℝ :=
  -(N / R ^ 2) * (bE R t₀ N ε t)⁻¹ ^ (m + 1) *
    (m * pp 4 (1 - bS x₀ R t₀ N ε x t) - 4 * bS x₀ R t₀ N ε x t * pp 3 (1 - bS x₀ R t₀ N ε x t))

/-- `D_i φ`. -/
@[expose] def barrierX (x₀ : 𝔼) (R t₀ N ε : ℝ) (m : ℕ) (i : Fin n) (x : 𝔼) (t : ℝ) : ℝ :=
  -8 * (bE R t₀ N ε t)⁻¹ ^ (m + 1) * pp 3 (1 - bS x₀ R t₀ N ε x t) * (x - x₀) i / R ^ 2

/-- `D_l D_i φ`. -/
@[expose] def barrierXX (x₀ : 𝔼) (R t₀ N ε : ℝ) (m : ℕ) (i l : Fin n) (x : 𝔼) (t : ℝ) : ℝ :=
  (bE R t₀ N ε t)⁻¹ ^ (m + 1) / R ^ 2 *
    (48 * pp 2 (1 - bS x₀ R t₀ N ε x t) * (x - x₀) i * (x - x₀) l /
        (R ^ 2 * bE R t₀ N ε t) -
      8 * pp 3 (1 - bS x₀ R t₀ N ε x t) * (if i = l then 1 else 0))

theorem hasDerivAt_pp (k : ℕ) (x : ℝ) :
    HasDerivAt (pp (k + 2)) (((k + 2 : ℕ) : ℝ) * pp (k + 1) x) x :=
  hasDerivAt_posPart_pow k x

/-- The derivative of `E^{−m}`. -/
theorem hasDerivAt_bE_inv_pow {R t₀ N ε : ℝ} (m : ℕ) {t : ℝ} (hE : 0 < bE R t₀ N ε t) :
    HasDerivAt (fun τ => (bE R t₀ N ε τ)⁻¹ ^ m)
      (-(m : ℝ) * (N / R ^ 2) * (bE R t₀ N ε t)⁻¹ ^ (m + 1)) t := by
  have hE1 : HasDerivAt (fun τ => bE R t₀ N ε τ) (N / R ^ 2) t := by
    have := (((hasDerivAt_id t).sub_const t₀).const_mul N).div_const (R ^ 2)
    simpa [bE, mul_comm] using this.add_const (ε ^ 2)
  have hEi : HasDerivAt (fun τ => (bE R t₀ N ε τ)⁻¹) (-(N / R ^ 2) / (bE R t₀ N ε t) ^ 2) t :=
    HasDerivAt.inv hE1 hE.ne'
  have h := (hasDerivAt_pow m (bE R t₀ N ε t)⁻¹).comp t hEi
  refine h.congr_deriv ?_
  have hE0 := hE.ne'
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, inv_pow]
    field_simp
    ring

/-- **The time derivative of the barrier.** -/
theorem hasDerivAt_barrier_time (x₀ : 𝔼) {R t₀ N ε : ℝ} (hR : R ≠ 0) (m : ℕ) (x : 𝔼) {t : ℝ}
    (hE : 0 < bE R t₀ N ε t) :
    HasDerivAt (fun τ => barrier x₀ R t₀ N ε m x τ) (barrierT x₀ R t₀ N ε m x t) t := by
  have hE1 : HasDerivAt (fun τ => bE R t₀ N ε τ) (N / R ^ 2) t := by
    have := (((hasDerivAt_id t).sub_const t₀).const_mul N).div_const (R ^ 2)
    simpa [bE, mul_comm] using this.add_const (ε ^ 2)
  have hEi : HasDerivAt (fun τ => (bE R t₀ N ε τ)⁻¹) (-(N / R ^ 2) / (bE R t₀ N ε t) ^ 2) t :=
    HasDerivAt.inv hE1 hE.ne'
  have hS : HasDerivAt (fun τ => bS x₀ R t₀ N ε x τ)
      (‖x - x₀‖ ^ 2 / R ^ 2 * (-(N / R ^ 2) / (bE R t₀ N ε t) ^ 2)) t := by
    have := hEi.const_mul (‖x - x₀‖ ^ 2 / R ^ 2)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    simp only [bS]
    field_simp
  have hP := (hasDerivAt_pp 2 (1 - bS x₀ R t₀ N ε x t)).comp t (hS.const_sub 1)
  have h := (hasDerivAt_bE_inv_pow m hE).mul hP
  refine h.congr_deriv ?_
  have hE0 := hE.ne'
  have hsE : ‖x - x₀‖ ^ 2 = bS x₀ R t₀ N ε x t * (R ^ 2 * bE R t₀ N ε t) := by
    simp only [bS]; field_simp
  simp only [barrierT, Function.comp_apply]
  rw [hsE]
  generalize bS x₀ R t₀ N ε x t = sv
  generalize pp 4 (1 - sv) = P4
  generalize pp (2 + 1) (1 - sv) = P3
  simp only [inv_pow]
  field_simp
  push_cast
  ring

/-- **The spatial derivative of the barrier** in a direction `e`. -/
theorem hasDerivAt_barrier_space (x₀ : 𝔼) {R t₀ N ε : ℝ} (hR : R ≠ 0) (m : ℕ) (x e : 𝔼)
    {t : ℝ} (hE : 0 < bE R t₀ N ε t) :
    HasDerivAt (fun τ : ℝ => barrier x₀ R t₀ N ε m (x + τ • e) t)
      (-8 * (bE R t₀ N ε t)⁻¹ ^ (m + 1) * pp 3 (1 - bS x₀ R t₀ N ε x t) * ⟪x - x₀, e⟫ / R ^ 2)
      0 := by
  have hN : HasDerivAt (fun τ : ℝ => ‖x + τ • e - x₀‖ ^ 2) (2 * ⟪x - x₀, e⟫) 0 := by
    have hl : HasDerivAt (fun τ : ℝ => x + τ • e - x₀) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x |>.sub_const x₀
    have := hl.norm_sq
    simpa [real_inner_comm] using this
  have hS : HasDerivAt (fun τ : ℝ => bS x₀ R t₀ N ε (x + τ • e) t)
      (2 * ⟪x - x₀, e⟫ / (R ^ 2 * bE R t₀ N ε t)) 0 := by
    have := hN.div_const (R ^ 2 * bE R t₀ N ε t)
    simpa [bS] using this
  have hS0 : bS x₀ R t₀ N ε (x + (0 : ℝ) • e) t = bS x₀ R t₀ N ε x t := by simp
  have hP := (hasDerivAt_pp 2 (1 - bS x₀ R t₀ N ε (x + (0 : ℝ) • e) t)).comp (0 : ℝ)
    (hS.const_sub 1)
  rw [hS0] at hP
  have h := hP.const_mul ((bE R t₀ N ε t)⁻¹ ^ m)
  refine h.congr_deriv ?_
  have hE0 := hE.ne'
  simp only [inv_pow]
  push_cast
  field_simp
  ring

/-- **The second spatial derivative of the barrier**: the derivative of `D_i φ` in the direction
`e_l`. -/
theorem hasDerivAt_barrierX_space (x₀ : 𝔼) {R t₀ N ε : ℝ} (hR : R ≠ 0) (m : ℕ) (i l : Fin n)
    (x : 𝔼) {t : ℝ} (hE : 0 < bE R t₀ N ε t) :
    HasDerivAt (fun τ : ℝ =>
        barrierX x₀ R t₀ N ε m i (x + τ • EuclideanSpace.single l (1 : ℝ)) t)
      (barrierXX x₀ R t₀ N ε m i l x t) 0 := by
  set e : 𝔼 := EuclideanSpace.single l (1 : ℝ) with he
  have hN : HasDerivAt (fun τ : ℝ => ‖x + τ • e - x₀‖ ^ 2) (2 * ⟪x - x₀, e⟫) 0 := by
    have hl : HasDerivAt (fun τ : ℝ => x + τ • e - x₀) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x |>.sub_const x₀
    have := hl.norm_sq
    simpa [real_inner_comm] using this
  have hS : HasDerivAt (fun τ : ℝ => bS x₀ R t₀ N ε (x + τ • e) t)
      (2 * ⟪x - x₀, e⟫ / (R ^ 2 * bE R t₀ N ε t)) 0 := by
    have := hN.div_const (R ^ 2 * bE R t₀ N ε t)
    simpa [bS] using this
  have hS0 : bS x₀ R t₀ N ε (x + (0 : ℝ) • e) t = bS x₀ R t₀ N ε x t := by simp
  have hP := (hasDerivAt_pp 1 (1 - bS x₀ R t₀ N ε (x + (0 : ℝ) • e) t)).comp (0 : ℝ)
    (hS.const_sub 1)
  rw [hS0] at hP
  have hC : HasDerivAt (fun τ : ℝ => (x + τ • e - x₀) i) (e i) 0 := by
    have hl : HasDerivAt (fun τ : ℝ => x + τ • e - x₀) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x |>.sub_const x₀
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have h := ((hP.mul hC).const_mul (-8 * (bE R t₀ N ε t)⁻¹ ^ (m + 1))).div_const (R ^ 2)
  have hE0 := hE.ne'
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)).congr_deriv ?_
  · simp only [barrierX, inv_pow, Function.comp_apply, Pi.mul_apply]; field_simp
  · have hinner : ⟪x - x₀, e⟫ = (x - x₀) l := by
      simp [he, EuclideanSpace.inner_single_right]
    have hei : e i = if i = l then 1 else 0 := by
      simp [he]
    simp only [barrierXX, hinner, hei, zero_smul, add_zero, inv_pow, Function.comp_apply]
    have hsE : ‖x - x₀‖ ^ 2 = bS x₀ R t₀ N ε x t * (R ^ 2 * bE R t₀ N ε t) := by
      simp only [bS]; field_simp
    generalize bS x₀ R t₀ N ε x t = sv at *
    generalize pp 2 (1 - sv) = P2
    generalize pp 3 (1 - sv) = P3
    push_cast
    split_ifs <;> (field_simp; ring)

/-- **The one-variable inequality behind `L₀ φ ≤ 0`.** With `σ = min (1/2) (24λ/(4N + A₀))`,
`N ≥ A₀ + 1` and `m σ ≥ 5`: for `0 ≤ s ≤ 1`, `x' = 1 − s` and `T ≤ A₀/8`,
`N x' (m x' − 4 s) + 48 λ s − 8 x' T ≥ 0`. -/
theorem barrier_bracket_nonneg {lam A₀ N m s T : ℝ} (hlam : 0 < lam) (hA : 0 ≤ A₀)
    (hN : A₀ + 1 ≤ N) (hm : 5 ≤ m * min (1 / 2) (24 * lam / (4 * N + A₀))) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (hT : T ≤ A₀ / 8) :
    0 ≤ N * (1 - s) * (m * (1 - s) - 4 * s) + 48 * lam * s - 8 * (1 - s) * T := by
  set σ := min (1 / 2) (24 * lam / (4 * N + A₀)) with hσ
  have hN0 : 0 < N := by linarith
  have hσ0 : 0 < σ := lt_min (by norm_num) (by positivity)
  have hσ1 : σ ≤ 1 / 2 := min_le_left _ _
  have hσ2 : σ * (4 * N + A₀) ≤ 24 * lam := by
    have := min_le_right (1 / 2 : ℝ) (24 * lam / (4 * N + A₀))
    rw [← hσ] at this
    rwa [le_div_iff₀ (by positivity)] at this
  have hm0 : 0 ≤ m := by
    by_contra h
    have : m * σ < 0 := mul_neg_of_neg_of_pos (not_le.mp h) hσ0
    linarith
  have hx0 : 0 ≤ 1 - s := by linarith
  have h8T : 8 * (1 - s) * T ≤ A₀ * (1 - s) := by nlinarith
  rcases le_or_gt (1 - s) σ with hx | hx
  · -- `s` close to `1`
    have h1 : -(4 * N * (1 - s)) ≤ N * (1 - s) * (m * (1 - s) - 4 * s) := by
      have : 0 ≤ N * (1 - s) * (m * (1 - s)) := by positivity
      nlinarith
    have h2 : (1 - s) * (4 * N + A₀) ≤ 24 * lam := le_trans (by nlinarith) hσ2
    have h3 : 24 * lam ≤ 48 * lam * s := by nlinarith
    nlinarith
  · -- `s` away from `1`
    have hmx : m * σ ≤ m * (1 - s) := mul_le_mul_of_nonneg_left hx.le hm0
    have h1 : 1 ≤ m * (1 - s) - 4 * s := by nlinarith
    have h2 : N * (1 - s) ≤ N * (1 - s) * (m * (1 - s) - 4 * s) := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ N * (1 - s) by positivity)
      linarith
    have h3 : A₀ * (1 - s) ≤ N * (1 - s) := by nlinarith
    nlinarith

theorem pp_eq_zero {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : x ≤ 0) : pp k x = 0 := by
  simp [pp, max_eq_right hx, zero_pow hk]

theorem pp_eq_pow {k : ℕ} {x : ℝ} (hx : 0 ≤ x) : pp k x = x ^ k := by
  simp [pp, max_eq_left hx]

/-- **`L₀ φ ≤ 0`.** For `0 < E ≤ 2`, with `λ‖ξ‖² ≤ Aξ·ξ`, `|Aᵢᵢ| ≤ Λ`, `‖b‖ ≤ Λ`, `R ≤ R₀`,
`N ≥ 8 (nΛ + 2ΛR₀) + 1` and `m σ ≥ 5` (`σ` as in `barrier_bracket_nonneg`):
`φ_t − Aⁱˡ D_l D_i φ − bⁱ D_i φ ≤ 0`. -/
theorem barrier_op_nonpos {lam Λ R R₀ t₀ N ε : ℝ} {m : ℕ} {x₀ x : 𝔼} {t : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {bv : 𝔼} (hlam : 0 < lam) (hR : 0 < R) (hRR₀ : R ≤ R₀)
    (hΛ : 0 ≤ Λ) (hE : 0 < bE R t₀ N ε t) (hE1 : bE R t₀ N ε t ≤ 2)
    (hell : ∀ ξ : 𝔼, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, A i k * ξ i * ξ k)
    (hA : ∀ i, |A i i| ≤ Λ) (hb : ‖bv‖ ≤ Λ)
    (hN : 8 * (n * Λ + 2 * Λ * R₀) + 1 ≤ N)
    (hm : 5 ≤ (m : ℝ) * min (1 / 2) (24 * lam / (4 * N + 8 * (n * Λ + 2 * Λ * R₀)))) :
    barrierT x₀ R t₀ N ε m x t -
        ∑ i, ∑ l, A i l * barrierXX x₀ R t₀ N ε m i l x t -
        ∑ i, bv i * barrierX x₀ R t₀ N ε m i x t ≤ 0 := by
  set E := bE R t₀ N ε t with hEdef
  set sv := bS x₀ R t₀ N ε x t with hsv
  set y := x - x₀ with hy
  set e' := E⁻¹ ^ (m + 1) / R ^ 2 with he'
  have he'0 : 0 < e' := by positivity
  set qa := ∑ i, ∑ l, A i l * y i * y l with hqa
  set trA := ∑ i, A i i with htrA
  set by' := ∑ i, bv i * y i with hby
  have hsum1 : ∑ i, ∑ l, A i l * barrierXX x₀ R t₀ N ε m i l x t =
      e' * (48 * pp 2 (1 - sv) * qa / (R ^ 2 * E) - 8 * pp 3 (1 - sv) * trA) := by
    have hterm : ∀ i l, A i l * barrierXX x₀ R t₀ N ε m i l x t =
        e' * (48 * pp 2 (1 - sv) / (R ^ 2 * E)) * (A i l * y i * y l) -
          e' * (8 * pp 3 (1 - sv)) * (if i = l then A i l else 0) := by
      intro i l
      simp only [barrierXX, ← hEdef, ← hsv, ← hy, he']
      split_ifs <;> ring
    have hdiag : ∑ i, ∑ l, (if i = l then A i l else 0) = trA := by
      simp [htrA, Finset.sum_ite_eq]
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hdiag]
    rw [hqa]
    ring
  have hsum2 : ∑ i, bv i * barrierX x₀ R t₀ N ε m i x t = -8 * e' * pp 3 (1 - sv) * by' := by
    simp only [barrierX, ← hEdef, ← hsv, ← hy, hby, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he']; ring
  have hT : barrierT x₀ R t₀ N ε m x t =
      -N * e' * (m * pp 4 (1 - sv) - 4 * sv * pp 3 (1 - sv)) := by
    simp only [barrierT, ← hEdef, ← hsv, he']; ring
  rw [hsum1, hsum2, hT]
  -- the bracket
  suffices hbr : 0 ≤ N * (m * pp 4 (1 - sv) - 4 * sv * pp 3 (1 - sv)) +
      48 * pp 2 (1 - sv) * qa / (R ^ 2 * E) - 8 * pp 3 (1 - sv) * trA -
      8 * pp 3 (1 - sv) * by' by nlinarith
  have hs0 : 0 ≤ sv := by rw [hsv, bS]; positivity
  rcases le_or_gt (1 - sv) 0 with hx | hx
  · rw [pp_eq_zero (by norm_num) hx, pp_eq_zero (by norm_num) hx, pp_eq_zero (by norm_num) hx]
    simp
  rw [pp_eq_pow hx.le, pp_eq_pow hx.le, pp_eq_pow hx.le]
  have hqa' : lam * sv ≤ qa / (R ^ 2 * E) := by
    rw [le_div_iff₀ (by positivity), hsv, bS, ← hEdef]
    have hne : R ^ 2 * E ≠ 0 := by positivity
    rw [mul_assoc, div_mul_cancel₀ _ hne]
    simpa [hqa, hy] using hell y
  have hy2 : ‖y‖ ^ 2 ≤ (2 * R) ^ 2 := by
    have : ‖y‖ ^ 2 = sv * (R ^ 2 * E) := by
      rw [hsv, bS, ← hEdef, ← hy, div_mul_cancel₀ _ (by positivity)]
    rw [this]
    have : sv * (R ^ 2 * E) ≤ 1 * (R ^ 2 * 2) := by
      apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hE1 (by positivity))
        (by positivity) zero_le_one
    nlinarith
  have hyR : ‖y‖ ≤ 2 * R := by nlinarith [norm_nonneg y]
  have htr : trA ≤ n * Λ := by
    calc trA ≤ ∑ _i : Fin n, Λ := Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hA i)
      _ = n * Λ := by simp
  have hbyb : by' ≤ Λ * (2 * R₀) := by
    have h1 : by' = ⟪bv, y⟫ := by
      simp only [hby, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    calc ⟪bv, y⟫ ≤ ‖bv‖ * ‖y‖ := real_inner_le_norm _ _
      _ ≤ Λ * (2 * R) := mul_le_mul hb hyR (norm_nonneg _) hΛ
      _ ≤ Λ * (2 * R₀) := mul_le_mul_of_nonneg_left (by linarith) hΛ
  have hTb : trA + by' ≤ 8 * (n * Λ + 2 * Λ * R₀) / 8 := by linarith
  have hkey := barrier_bracket_nonneg (lam := lam) (A₀ := 8 * (n * Λ + 2 * Λ * R₀)) (N := N)
    (m := m)
    (s := sv) (T := trA + by') hlam (by have : 0 ≤ R₀ := hR.le.trans hRR₀; positivity) hN hm hs0
    (by linarith) hTb
  have hx2 : 0 ≤ (1 - sv) ^ 2 := sq_nonneg _
  have h48 : 48 * (1 - sv) ^ 2 * (lam * sv) ≤ 48 * (1 - sv) ^ 2 * qa / (R ^ 2 * E) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hqa' (by positivity)
  have hexp : N * (m * (1 - sv) ^ 4 - 4 * sv * (1 - sv) ^ 3) + 48 * (1 - sv) ^ 2 * (lam * sv) -
      8 * (1 - sv) ^ 3 * trA - 8 * (1 - sv) ^ 3 * by' =
      (1 - sv) ^ 2 * (N * (1 - sv) * (m * (1 - sv) - 4 * sv) + 48 * lam * sv -
        8 * (1 - sv) * (trA + by')) := by ring
  have := mul_nonneg hx2 hkey
  nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
