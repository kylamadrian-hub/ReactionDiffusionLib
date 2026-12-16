/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The Tau Ceti contributors
(TauCeti/Analysis/PDE/Regularity/KrylovSafonov/LocalMaximumPrinciple.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# The cutoff computation of Gilbarg–Trudinger, Theorem 9.20, with lower-order terms

Pointwise estimates on the upper contact set for the localized function `v = η u`,
`η = (1 - ‖· - c‖² / R²)^(m + 2)`, when `u` is a `C²` subsolution of
`aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c₀ u ≥ f` with `‖b‖ ≤ β`, `|c₀| ≤ γ₀`. These are Tau Ceti's lemmas for
`b = c₀ = 0` (`TauCeti.PDE.exists_le_mul_rpow_mul_eLpNorm_posPart_add`), extended by the
lower-order terms, which on the contact set are bounded through `s ‖Du‖ ≤ 2 (m + 3) u / R`
(Gilbarg–Trudinger, p. 245). The extension replaces `Λ` by any `Λ' ≥ Λ + β R + γ₀ R²`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.abs_det_hessianOperator_cutoff_mul_le_lot`
-/

public section

noncomputable section

open InnerProductSpace Matrix Metric MeasureTheory Set TauCeti TauCeti.PDE
open scoped ENNReal Gradient RealInnerProductSpace

namespace ReactionDiffusionLib.GilbargTrudinger

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : E} {R : ℝ}

/-- **The cross term on the contact set.** Let `η` be the cutoff `(1 - ‖· - c‖² / R²)^(m + 2)` and
`s = 1 - ‖y - c‖² / R²` at `y ∈ B(c, R)`. If `u y ≥ 0` and the gradient of `v = η u` is controlled
by the distance to the sphere, `‖Dv(y)‖ (R - ‖y - c‖) ≤ v y`, then
`s ‖Du(y)‖ ≤ 2 (m + 3) u(y) / R` and `‖Dη(y)‖ ‖Du(y)‖ ≤ 4 (m + 2) (m + 3) R⁻² s^m u(y)`. -/
theorem norm_fderiv_cutoff_mul_norm_fderiv_le_lot {u : E → ℝ} {y : E} (m : ℕ)
    (hy : y ∈ ball c R) (hu : DifferentiableAt ℝ u y) (hu0 : 0 ≤ u y)
    (hgrad : ‖fderiv ℝ ((fun z ↦ (1 - ‖z - c‖ ^ 2 / R ^ 2) ^ (m + 2)) * u) y‖ *
      (R - ‖y - c‖) ≤ (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ (m + 2) * u y) :
    (1 - ‖y - c‖ ^ 2 / R ^ 2) * ‖fderiv ℝ u y‖ ≤ 2 * (m + 3) * u y / R ∧
    ‖fderiv ℝ (fun z ↦ (1 - ‖z - c‖ ^ 2 / R ^ 2) ^ (m + 2)) y‖ * ‖fderiv ℝ u y‖ ≤
      4 * (m + 2) * (m + 3) / R ^ 2 * (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ m * u y := by
  set η : E → ℝ := fun z ↦ (1 - ‖z - c‖ ^ 2 / R ^ 2) ^ (m + 2)
  set s := 1 - ‖y - c‖ ^ 2 / R ^ 2 with hs_def
  have hR : 0 < R := pos_of_mem_ball hy
  have hρ : ‖y - c‖ < R := mem_ball_iff_norm.1 hy
  obtain ⟨hs0, -⟩ := one_sub_norm_sq_sub_div_mem_Ioc hy
  have hηy : η y = s ^ (m + 2) := rfl
  -- `‖Dη‖ ≤ 2 (m + 2) s^(m + 1) / R`.
  have hDη : ‖fderiv ℝ η y‖ ≤ (m + 2) * s ^ (m + 1) * (2 / R) := by
    rw [norm_fderiv_one_sub_norm_sq_sub_div_pow c y R m hs0.le]
    have : 2 / R ^ 2 * ‖y - c‖ ≤ 2 / R := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hR]
      nlinarith [norm_nonneg (y - c)]
    calc (m + 2) * s ^ (m + 1) * (2 / R ^ 2) * ‖y - c‖
        = (m + 2) * s ^ (m + 1) * (2 / R ^ 2 * ‖y - c‖) := by ring
      _ ≤ (m + 2) * s ^ (m + 1) * (2 / R) := by gcongr
  -- `R - ‖y - c‖ ≥ R s / 2`, so `‖Dv‖ ≤ 2 s^(m + 1) u / R`.
  have hRs : R * s / 2 ≤ R - ‖y - c‖ := by
    have e : R * s / 2 = (R - ‖y - c‖) * ((R + ‖y - c‖) / (2 * R)) := by
      rw [hs_def]
      field_simp
      ring
    rw [e]
    refine mul_le_of_le_one_right (by linarith) ?_
    rw [div_le_one (by positivity)]
    linarith
  have hV : ‖fderiv ℝ (η * u) y‖ ≤ 2 * s ^ (m + 1) * u y / R := by
    rw [le_div_iff₀ hR]
    have h := (mul_le_mul_of_nonneg_left hRs (norm_nonneg (fderiv ℝ (η * u) y))).trans hgrad
    rw [pow_succ] at h
    have : ‖fderiv ℝ (η * u) y‖ * R * s ≤ 2 * s ^ (m + 1) * u y * s := by nlinarith
    exact le_of_mul_le_mul_right this hs0
  -- From `Dv = η Du + u Dη`, `s ‖Du‖ ≤ 2 (m + 3) u / R`.
  have hDu : s * ‖fderiv ℝ u y‖ ≤ 2 * (m + 3) * u y / R := by
    have hDv : fderiv ℝ (η * u) y = η y • fderiv ℝ u y + u y • fderiv ℝ η y :=
      fderiv_mul (((contDiff_one_sub_norm_sq_sub_div c R (k := 1)).pow _).differentiable
        one_ne_zero y) hu
    have htri : η y * ‖fderiv ℝ u y‖ ≤ ‖fderiv ℝ (η * u) y‖ + u y * ‖fderiv ℝ η y‖ := by
      have h := norm_sub_le (fderiv ℝ (η * u) y) (u y • fderiv ℝ η y)
      rw [hDv, add_sub_cancel_right, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg hu0] at h
      rw [hDv]
      exact h
    have h3 : s ^ (m + 1) * (s * ‖fderiv ℝ u y‖) ≤ s ^ (m + 1) * (2 * (m + 3) * u y / R) := by
      calc s ^ (m + 1) * (s * ‖fderiv ℝ u y‖) = η y * ‖fderiv ℝ u y‖ := by
            rw [hηy, pow_succ]; ring
        _ ≤ 2 * s ^ (m + 1) * u y / R + u y * ((m + 2) * s ^ (m + 1) * (2 / R)) :=
            htri.trans (add_le_add hV (mul_le_mul_of_nonneg_left hDη hu0))
        _ = s ^ (m + 1) * (2 * (m + 3) * u y / R) := by ring
    exact le_of_mul_le_mul_left h3 (by positivity)
  refine ⟨hDu, ?_⟩
  calc ‖fderiv ℝ η y‖ * ‖fderiv ℝ u y‖ ≤ (m + 2) * s ^ (m + 1) * (2 / R) * ‖fderiv ℝ u y‖ :=
        mul_le_mul_of_nonneg_right hDη (norm_nonneg _)
    _ = (m + 2) * s ^ m * (2 / R) * (s * ‖fderiv ℝ u y‖) := by ring
    _ ≤ (m + 2) * s ^ m * (2 / R) * (2 * (m + 3) * u y / R) := by gcongr
    _ = 4 * (m + 2) * (m + 3) / R ^ 2 * s ^ m * u y := by field_simp; ring

end Cutoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The operator applied to the cutoff.** If the matrix `A` has nonnegative quadratic form, then
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ (1 - ‖· - c‖² / R²)^(m + 2) ≥ -(m + 2) s^(m + 1) (2 / R²) tr A` wherever
`s = 1 - ‖x - c‖² / R² ≥ 0`. -/
theorem neg_le_sum_mul_fderiv_fderiv_cutoff_lot {A : Matrix ι ι ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ A.toQuadraticForm' ξ) (c x : EuclideanSpace ℝ ι) (R : ℝ)
    (m : ℕ) (hs : 0 ≤ 1 - ‖x - c‖ ^ 2 / R ^ 2) :
    -((m + 2) * (1 - ‖x - c‖ ^ 2 / R ^ 2) ^ (m + 1) * (2 / R ^ 2) * A.trace) ≤
      ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ ι ↦
        (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ (m + 2)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) := by
  have hδ (i : ι) : ∑ j, A i j * ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1⟫ =
      A i i := by
    simp [EuclideanSpace.inner_single_right, PiLp.single_apply]
  have hz (k : ι) : ⟪x - c, EuclideanSpace.single k (1 : ℝ)⟫ = (x - c) k := by
    simp [EuclideanSpace.inner_single_right]
  have h1 : ∑ i, ∑ j, A i j * ((m + 2) * (m + 1) * (1 - ‖x - c‖ ^ 2 / R ^ 2) ^ m *
      (2 / R ^ 2) ^ 2 * (x - c) i * (x - c) j) =
      (m + 2) * (m + 1) * (1 - ‖x - c‖ ^ 2 / R ^ 2) ^ m * (2 / R ^ 2) ^ 2 *
        A.toQuadraticForm' (x - c) := by
    simp only [toQuadraticForm'_apply, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [WithLp.ofLp_sub, Pi.sub_apply]
      ring
  have h2 : ∑ i, ∑ j, A i j * ((m + 2) * (1 - ‖x - c‖ ^ 2 / R ^ 2) ^ (m + 1) * (2 / R ^ 2) *
      ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1⟫) =
      (m + 2) * (1 - ‖x - c‖ ^ 2 / R ^ 2) ^ (m + 1) * (2 / R ^ 2) * A.trace := by
    simp only [trace, diag, Finset.mul_sum, ← hδ]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [fderiv_fderiv_one_sub_norm_sq_sub_div_pow_apply, hz, mul_sub, Finset.sum_sub_distrib,
    h1, h2]
  rw [neg_le_sub_iff_le_add, le_add_iff_nonneg_left]
  exact mul_nonneg (by positivity) (hA (x - c))

/-- The drift term `∑ᵢ bⁱ ∂ᵢu` is at most `‖b‖ ‖Du‖`. -/
theorem abs_sum_mul_fderiv_single_le (b : EuclideanSpace ℝ ι)
    (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    |∑ i, b i * L (EuclideanSpace.single i 1)| ≤ ‖b‖ * ‖L‖ := by
  have hb : ∑ i, b i • EuclideanSpace.single i (1 : ℝ) = b := by
    ext k
    simp [Pi.single_apply]
  have h : ∑ i, b i * L (EuclideanSpace.single i 1) = L b := by
    conv_rhs => rw [← hb]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [h, mul_comm]
  exact (Real.norm_eq_abs _ ▸ L.le_opNorm b)

/-- **The equation for the localized function on the contact set, with lower-order terms.** Let
`η` be the cutoff `(1 - ‖· - c‖² / R²)^(m + 2)`, `s = 1 - ‖y - c‖² / R²` its base at
`y ∈ B(c, R)`, and let `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + ∑ᵢ bⁱ ∂ᵢu + c₀ u ≥ f` at `y` with `u y ≥ 0`,
`‖b y‖ ≤ β`, `|c₀ y| ≤ γ₀`. If the gradient of `v = η u` at `y` is controlled by the distance to
the sphere, `‖Dv(y)‖ (R - ‖y - c‖) ≤ v y`, then for `Λ' ≥ Λ + β R + γ₀ R²`
`-∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼv(y) ≤ f⁻(y) + 2 (m + 2) (4 m + 12 + n) Λ' R⁻² s^m u(y)`. -/
theorem neg_sum_mul_fderiv_fderiv_cutoff_mul_le_lot {lam Lam R β γ₀ Λ' : ℝ}
    {c y : EuclideanSpace ℝ ι} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c₀ : EuclideanSpace ℝ ι → ℝ}
    {u f : EuclideanSpace ℝ ι → ℝ} (m : ℕ) (ha : UniformlyEllipticOn (ball c R) a lam Lam)
    (hb : ‖b y‖ ≤ β) (hc₀ : |c₀ y| ≤ γ₀) (hΛ : Lam + β * R + γ₀ * R ^ 2 ≤ Λ')
    (hy : y ∈ ball c R) (hu : ContDiffAt ℝ 2 u y)
    (hf : f y ≤ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + ∑ i, b y i * fderiv ℝ u y (EuclideanSpace.single i 1) +
        c₀ y * u y)
    (hu0 : 0 ≤ u y)
    (hgrad : ‖fderiv ℝ ((fun z ↦ (1 - ‖z - c‖ ^ 2 / R ^ 2) ^ (m + 2)) * u) y‖ *
      (R - ‖y - c‖) ≤ (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ (m + 2) * u y) :
    -∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ ((fun z ↦ (1 - ‖z - c‖ ^ 2 / R ^ 2) ^ (m + 2)) * u))
        y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤
      (f y)⁻ + 2 * (m + 2) * (4 * m + 12 + Fintype.card ι) * Λ' / R ^ 2 *
        (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ m * u y := by
  set η : EuclideanSpace ℝ ι → ℝ := fun z ↦ (1 - ‖z - c‖ ^ 2 / R ^ 2) ^ (m + 2)
  set s := 1 - ‖y - c‖ ^ 2 / R ^ 2
  set n : ℝ := (Fintype.card ι : ℝ)
  obtain ⟨hs0, hs1⟩ := one_sub_norm_sq_sub_div_mem_Ioc hy
  have hR : 0 < R := pos_of_mem_ball hy
  have hβ : 0 ≤ β := (norm_nonneg _).trans hb
  have hγ : 0 ≤ γ₀ := (abs_nonneg _).trans hc₀
  have hLam := ha.upper_nonneg
  have hη : ContDiffAt ℝ 2 η y := ((contDiff_one_sub_norm_sq_sub_div c R).pow _).contDiffAt
  obtain ⟨hDu, hcross⟩ := norm_fderiv_cutoff_mul_norm_fderiv_le_lot m hy
    (hu.differentiableAt two_ne_zero) hu0 hgrad
  -- The three terms of the expansion of `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ(η u)`.
  rw [sum_mul_fderiv_fderiv_mul (a y) hη hu]
  set T₁ := ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)
  set T₂ := ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ η) y (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)
  set A₁ := ∑ i, ∑ j, a y i j * (fderiv ℝ η y (EuclideanSpace.single i 1) *
    fderiv ℝ u y (EuclideanSpace.single j 1))
  set A₂ := ∑ i, ∑ j, a y i j * (fderiv ℝ u y (EuclideanSpace.single i 1) *
    fderiv ℝ η y (EuclideanSpace.single j 1))
  have hsplit : ∑ i, ∑ j, a y i j * (fderiv ℝ η y (EuclideanSpace.single i 1) *
      fderiv ℝ u y (EuclideanSpace.single j 1) + fderiv ℝ u y (EuclideanSpace.single i 1) *
        fderiv ℝ η y (EuclideanSpace.single j 1)) = A₁ + A₂ := by
    simp only [A₁, A₂, mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  set X := s ^ m * u y with hX
  have hX0 : 0 ≤ X := by positivity
  have hη0 : 0 ≤ η y := by positivity
  have hη1 : η y ≤ 1 := pow_le_one₀ hs0.le hs1
  have hηs : η y ≤ s ^ m := pow_le_pow_of_le_one hs0.le hs1 (by omega)
  -- The drift: `η |∑ bⁱ ∂ᵢu| ≤ β η ‖Du‖ ≤ 2 (m + 3) β R⁻¹ s^m u`.
  set Bt := ∑ i, b y i * fderiv ℝ u y (EuclideanSpace.single i 1)
  have hBt : η y * Bt ≤ β * (2 * (m + 3) / R * X) := by
    have h1 : η y * Bt ≤ η y * (β * ‖fderiv ℝ u y‖) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_sum_mul_fderiv_single_le _ _).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))) hη0
    have h2 : η y * ‖fderiv ℝ u y‖ ≤ 2 * (m + 3) / R * X := by
      have hsm : s ^ (m + 1) ≤ s ^ m := pow_le_pow_of_le_one hs0.le hs1 (Nat.le_succ m)
      calc η y * ‖fderiv ℝ u y‖ = s ^ (m + 1) * (s * ‖fderiv ℝ u y‖) := by
            simp only [η, s]; ring
        _ ≤ s ^ (m + 1) * (2 * (m + 3) * u y / R) := by gcongr
        _ ≤ s ^ m * (2 * (m + 3) * u y / R) := by gcongr
        _ = 2 * (m + 3) / R * X := by rw [hX]; ring
    calc η y * Bt ≤ η y * (β * ‖fderiv ℝ u y‖) := h1
      _ = β * (η y * ‖fderiv ℝ u y‖) := by ring
      _ ≤ β * (2 * (m + 3) / R * X) := by gcongr
  -- The zeroth-order term: `η c₀ u ≤ γ₀ s^m u`.
  have hC : η y * (c₀ y * u y) ≤ γ₀ * X := by
    have h1 : c₀ y * u y ≤ γ₀ * u y :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hc₀) hu0
    calc η y * (c₀ y * u y) ≤ η y * (γ₀ * u y) := mul_le_mul_of_nonneg_left h1 hη0
      _ ≤ s ^ m * (γ₀ * u y) := mul_le_mul_of_nonneg_right hηs (by positivity)
      _ = γ₀ * X := by rw [hX]; ring
  -- The principal term: `η ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu ≥ η (f - ∑ bⁱ ∂ᵢu - c₀ u)`.
  have h₁ : -(f y)⁻ - β * (2 * (m + 3) / R * X) - γ₀ * X ≤ η y * T₁ := by
    have hf' : η y * f y ≤ η y * T₁ + η y * Bt + η y * (c₀ y * u y) := by
      have := mul_le_mul_of_nonneg_left hf hη0
      linarith
    have : -(f y)⁻ ≤ η y * f y := by
      have := neg_le_negPart (f y)
      nlinarith [negPart_nonneg (f y)]
    linarith
  -- The cutoff term, as for `b = c₀ = 0`.
  have h₂ : -(2 * (m + 2) * n * Lam / R ^ 2 * s ^ m * u y) ≤ u y * T₂ := by
    have hT₂ := neg_le_sum_mul_fderiv_fderiv_cutoff_lot (ha.quadraticForm_nonneg hy) c y R m
      hs0.le
    have htr0 : 0 ≤ (a y).trace := Finset.sum_nonneg fun i _ => by
      simpa [toQuadraticForm'_apply] using ha.quadraticForm_nonneg hy (EuclideanSpace.single i 1)
    have htr := ha.trace_le hy
    have hsm : s ^ (m + 1) ≤ s ^ m := pow_le_pow_of_le_one hs0.le hs1 (Nat.le_succ m)
    have hkey : -(2 * (m + 2) * n * Lam / R ^ 2 * s ^ m) ≤ T₂ := by
      refine le_trans ?_ hT₂
      rw [neg_le_neg_iff]
      calc (m + 2) * s ^ (m + 1) * (2 / R ^ 2) * (a y).trace
          ≤ (m + 2) * s ^ m * (2 / R ^ 2) * (n * Lam) := by gcongr
        _ = 2 * (m + 2) * n * Lam / R ^ 2 * s ^ m := by ring
    nlinarith
  -- The cross terms: `|Aₖ| ≤ Λ ‖Dη‖ ‖Du‖ ≤ 4 (m + 2) (m + 3) Λ R⁻² s^m u`.
  have hc := mul_le_mul_of_nonneg_left hcross hLam
  have e1 := abs_sum_mul_apply_single_mul_apply_single_le (ha.upper_bound hy)
    (fderiv ℝ η y) (fderiv ℝ u y)
  have e2 := abs_sum_mul_apply_single_mul_apply_single_le (ha.upper_bound hy)
    (fderiv ℝ u y) (fderiv ℝ η y)
  have e3 : Lam * ‖fderiv ℝ u y‖ * ‖fderiv ℝ η y‖ = Lam * (‖fderiv ℝ η y‖ * ‖fderiv ℝ u y‖) := by
    ring
  rw [mul_assoc] at e1
  -- Collect: the lower-order terms enlarge `Λ` to `Λ + β R + γ₀ R² ≤ Λ'`.
  set K : ℝ := 2 * (m + 2) * (4 * m + 12 + n)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hK1 : 2 * (m + 3) ≤ K := by
    have h1 : 0 ≤ (m : ℝ) * (4 * m + 12 + n) := by positivity
    have e : K = 2 * ((m : ℝ) * (4 * m + 12 + n)) + 4 * (4 * m + 12 + n) := by
      simp only [K]; ring
    rw [e]; linarith
  have hK0 : 0 ≤ K := by positivity
  have hsum : 2 * (m + 2) * n * Lam / R ^ 2 * s ^ m * u y +
      2 * (Lam * (4 * (m + 2) * (m + 3) / R ^ 2 * s ^ m * u y)) +
      β * (2 * (m + 3) / R * X) + γ₀ * X ≤ K * Λ' / R ^ 2 * X := by
    have e : 2 * (m + 2) * n * Lam / R ^ 2 * s ^ m * u y +
        2 * (Lam * (4 * (m + 2) * (m + 3) / R ^ 2 * s ^ m * u y)) +
        β * (2 * (m + 3) / R * X) + γ₀ * X =
        X / R ^ 2 * (K * Lam + 2 * (m + 3) * (β * R) + γ₀ * R ^ 2) := by
      simp only [K, hX]
      field_simp
      ring
    have e' : K * Λ' / R ^ 2 * X = X / R ^ 2 * (K * Λ') := by ring
    rw [e, e']
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hX0 (by positivity))
    have hβR : 0 ≤ β * R := mul_nonneg hβ hR.le
    have hγR : 0 ≤ γ₀ * R ^ 2 := mul_nonneg hγ (by positivity)
    have hK1' : 1 ≤ K := by linarith
    have h1 := mul_le_mul_of_nonneg_left hΛ hK0
    rw [mul_add, mul_add] at h1
    have h2 := mul_le_mul_of_nonneg_right hK1 hβR
    have h3 := le_mul_of_one_le_left hγR hK1'
    linarith
  have hfin : K * Λ' / R ^ 2 * X =
      2 * (m + 2) * (4 * m + 12 + n) * Λ' / R ^ 2 * s ^ m * u y := by
    simp only [K, hX]; ring
  linarith [neg_abs_le A₁, neg_abs_le A₂]

/-- **The determinant bound on the contact set.** Let `u` be `C²` in `B = B(c, R)` with
`∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + ∑ᵢ bⁱ ∂ᵢu + c₀ u ≥ f`, `‖b‖ ≤ β`, `|c₀| ≤ γ₀` there, and let
`v = (1 - ‖· - c‖² / R²)^(m + 2) u` be at most
`M = v x₀` on `B`. At a point `y` of the upper contact set of `v` on `B` where
`‖∇v(y)‖ diam B ≤ M`, with `θ = m / (m + 2)`, `q = 2 / (m + 2)` and
`K = 2 (m + 2) (4 m + 12 + n)`,
`|det D²v(y)| ≤ ((f⁻(y) + K Λ' R⁻² M^θ u⁺(y)^q) / n)ⁿ / λⁿ` for `Λ' ≥ Λ + β R + γ₀ R²`. -/
theorem abs_det_hessianOperator_cutoff_mul_le_lot {lam Lam R M β γ₀ Λ' : ℝ}
    {c x₀ y : EuclideanSpace ℝ ι} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c₀ : EuclideanSpace ℝ ι → ℝ}
    {u f : EuclideanSpace ℝ ι → ℝ} (m : ℕ) (ha : UniformlyEllipticOn (ball c R) a lam Lam)
    (hb : ∀ x ∈ ball c R, ‖b x‖ ≤ β) (hc₀ : ∀ x ∈ ball c R, |c₀ x| ≤ γ₀)
    (hΛ : Lam + β * R + γ₀ * R ^ 2 ≤ Λ') (hΛ0 : 0 ≤ Λ')
    (hu : ContDiffOn ℝ 2 u (ball c R))
    (hsub : ∀ x ∈ ball c R, f x ≤ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) + c₀ x * u x)
    (hx₀ : x₀ ∈ ball c R) (hmax : ∀ y ∈ ball c R, (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ (m + 2) * u y ≤ M)
    (hM : (1 - ‖x₀ - c‖ ^ 2 / R ^ 2) ^ (m + 2) * u x₀ = M)
    (hy : y ∈ upperContactSet ((fun z ↦ (1 - ‖z - c‖ ^ 2 / R ^ 2) ^ (m + 2)) * u) (ball c R))
    (hyM : ‖∇ ((fun z ↦ (1 - ‖z - c‖ ^ 2 / R ^ 2) ^ (m + 2)) * u) y‖ * diam (ball c R) ≤ M) :
    |(hessianOperator ((fun z ↦ (1 - ‖z - c‖ ^ 2 / R ^ 2) ^ (m + 2)) * u) y).det| ≤
      (((f y)⁻ + 2 * (m + 2) * (4 * m + 12 + Fintype.card ι) * Λ' / R ^ 2 *
        M ^ ((m : ℝ) / (m + 2)) * (u y)⁺ ^ ((2 : ℝ) / (m + 2))) / Fintype.card ι) ^
          Fintype.card ι / lam ^ Fintype.card ι := by
  set N := Fintype.card ι
  set η : EuclideanSpace ℝ ι → ℝ := fun z ↦ (1 - ‖z - c‖ ^ 2 / R ^ 2) ^ (m + 2)
  set v := η * u
  set G := (f y)⁻ + 2 * (m + 2) * (4 * m + 12 + (N : ℝ)) * Λ' / R ^ 2 *
    M ^ ((m : ℝ) / (m + 2)) * (u y)⁺ ^ ((2 : ℝ) / (m + 2))
  have hyB : y ∈ ball c R := upperContactSet_subset hy
  have hlam := ha.pos
  have hLam := ha.upper_nonneg
  have hv2 : ContDiffOn ℝ 2 v (ball c R) :=
    ((contDiff_one_sub_norm_sq_sub_div c R).pow _).contDiffOn.mul hu
  -- The gradient of `v` at `y` is controlled by the distance to the sphere.
  have hgrad : ‖∇ v y‖ * (R - ‖y - c‖) ≤ v y - 0 := by
    refine norm_mul_le_sub_of_forall_le_add_inner isBounded_ball hx₀
      ((mem_upperContactSet_iff_gradient isOpen_ball (hv2.differentiableOn two_ne_zero)).1 hy).2
      (by rw [sub_zero]; exact hyM.trans_eq hM.symm) (sub_pos.2 (mem_ball_iff_norm.1 hyB))
      (ball_subset_ball' ?_)
    rw [dist_eq_norm]
    linarith
  rw [sub_zero, norm_gradient_eq_norm_fderiv] at hgrad
  obtain ⟨hs0, -⟩ := one_sub_norm_sq_sub_div_mem_Ioc hyB
  have hu0 : 0 ≤ u y := by
    have hv0 : 0 ≤ v y := (mul_nonneg (norm_nonneg _) (by
      linarith [mem_ball_iff_norm.1 hyB] : (0 : ℝ) ≤ R - ‖y - c‖)).trans hgrad
    exact nonneg_of_mul_nonneg_right hv0 (by positivity)
  -- So `-∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼv ≤ G` at `y`.
  have hLG : -∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) ≤ G := by
    refine (neg_sum_mul_fderiv_fderiv_cutoff_mul_le_lot m ha (hb y hyB) (hc₀ y hyB) hΛ hyB
      (hu.contDiffAt (isOpen_ball.mem_nhds hyB)) (hsub y hyB) hu0 hgrad).trans ?_
    have hpow := Real.pow_mul_le_rpow_mul_rpow (b := 2) two_pos hs0.le hu0 (hmax y hyB)
    push_cast at hpow
    calc (f y)⁻ + 2 * (m + 2) * (4 * m + 12 + (N : ℝ)) * Λ' / R ^ 2 *
          (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ m * u y
        = (f y)⁻ + 2 * (m + 2) * (4 * m + 12 + (N : ℝ)) * Λ' / R ^ 2 *
          ((1 - ‖y - c‖ ^ 2 / R ^ 2) ^ m * u y) := by ring
      _ ≤ (f y)⁻ + 2 * (m + 2) * (4 * m + 12 + (N : ℝ)) * Λ' / R ^ 2 *
          (M ^ ((m : ℝ) / (m + 2)) * u y ^ ((2 : ℝ) / (m + 2))) := by gcongr
      _ = G := by simp only [G, posPart_eq_self.2 hu0]; ring
  -- On the contact set, `|det D²v| det A ≤ (-∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼv / n)ⁿ` for the symmetric part `A`.
  have haS := ha.coefficientSymmetricPart
  have hsymm := coefficientSymmetricPart_isSymm (a y)
  have hdet := abs_det_hessianOperator_mul_det_le_of_mem_upperContactSet isOpen_ball hv2 hy
    (haS.posDef hyB hsymm).posSemidef
  rw [sum_coefficientSymmetricPart_mul_fderiv_fderiv (hv2.contDiffAt
    (isOpen_ball.mem_nhds hyB))] at hdet
  have hnonpos := sum_mul_fderiv_fderiv_nonpos_of_mem_upperContactSet isOpen_ball hv2 hy
    (ha.quadraticForm_nonneg hyB)
  rw [le_div_iff₀ (by positivity)]
  calc |(hessianOperator v y).det| * lam ^ N
      ≤ |(hessianOperator v y).det| * (coefficientSymmetricPart (a y)).det :=
        mul_le_mul_of_nonneg_left (haS.pow_card_le_det hyB hsymm) (abs_nonneg _)
    _ ≤ _ := hdet
    _ ≤ (G / N) ^ N := by
        gcongr
        exact div_nonneg (neg_nonneg.2 hnonpos) (Nat.cast_nonneg _)


end ReactionDiffusionLib.GilbargTrudinger
