/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The Tau Ceti contributors: `neg_sum_cutoff_le_neg_mul` follows the
private `neg_sum_mul_fderiv_fderiv_cutoff_mul_le` of
`TauCeti.Analysis.PDE.Regularity.KrylovSafonov.LocalMaximumPrinciple`.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.ClassicalCutoff
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# The cutoff computation on the parabolic contact set (internal)

The parabolic analogue of the cutoff step of Gilbarg–Trudinger, Theorem 9.20 (p. 245), used for
the local maximum principle (Lam–Lou, Theorem 1.2.7: "`sup_{Q(X_0,rR)} u ≤ C [(R^{−N−2}
∫_{Q(X_0,R)} (u⁺)^p dX)^{1/p} + R^{N/(N+1)} ‖f‖_{L^{N+1}(Q(X_0,R))}]`"). On the backward cylinder
`B_R(c) × (t₁, t₁ + R²]` the localized function is
`v(x, t) = s(t)^{j+1} ζ(x)^{2j+2} u(x, t)`, `ζ = 1 − ‖x − c‖² / R²`, `s = (t − t₁) / R²`.

* `neg_sum_cutoff_le_neg_mul`: the spatial cutoff computation of
  `ReactionDiffusionLib.GilbargTrudinger.neg_sum_mul_fderiv_fderiv_cutoff_mul_le_lot` with the
  right side `−η f` in place of `f⁻` (needed because `f = u_t − g` contains the time derivative).
* `norm_mul_le_of_le_add_inner`: at a point of an upper contact set of a function vanishing on
  the sphere, the slope is bounded by the value divided by the distance to the sphere.
* `parabolic_cutoff_le`: at a point of the contact set,
  `v_t − aⁱʲ ∂ᵢ∂ⱼ v ≤ g⁺ + K R⁻² s^j ζ^{2j} u` for a classical subsolution
  `u_t − aⁱʲ ∂ᵢ∂ⱼu − bⁱ ∂ᵢu − c u ≤ g`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Theorem 9.20, pp. 244–246.
* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  1.2.7, p. 13.
-/

public section

noncomputable section

open InnerProductSpace Matrix Metric MeasureTheory Set TauCeti TauCeti.PDE
  ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal Gradient RealInnerProductSpace

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

section Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The spatial cutoff computation, with `−η f` on the right.** As
`ReactionDiffusionLib.GilbargTrudinger.neg_sum_mul_fderiv_fderiv_cutoff_mul_le_lot`, but the
conclusion keeps `−η(y) f(y)` instead of bounding it by `f⁻(y)`:
`-∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ(η u)(y) ≤ −η(y) f(y) + 2 (m + 2) (4 m + 12 + n) Λ' R⁻² s^m u(y)`. -/
theorem neg_sum_cutoff_le_neg_mul {lam Lam R β γ₀ Λ' : ℝ}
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
      -((1 - ‖y - c‖ ^ 2 / R ^ 2) ^ (m + 2) * f y) +
        2 * (m + 2) * (4 * m + 12 + Fintype.card ι) * Λ' / R ^ 2 *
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
  have h₁ : η y * f y - β * (2 * (m + 3) / R * X) - γ₀ * X ≤ η y * T₁ := by
    have hf' : η y * f y ≤ η y * T₁ + η y * Bt + η y * (c₀ y * u y) := by
      have := mul_le_mul_of_nonneg_left hf hη0
      linarith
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


end Spatial

section Contact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- **Slope bound at a contact point.** If `W ≥ 0` on the sphere `S(c, R)` and the affine function
with slope `q` through `(y, W y)`, `y ∈ B(c, R)`, lies above `W` on the sphere, then
`‖q‖ (R − ‖y − c‖) ≤ W y`. -/
theorem norm_mul_le_of_le_add_inner {W : E → ℝ} {c y q : E} {R : ℝ} (hy : y ∈ ball c R)
    (hW : ∀ z ∈ sphere c R, W z ≤ W y + ⟪q, z - y⟫) (hsph : ∀ z ∈ sphere c R, 0 ≤ W z) :
    ‖q‖ * (R - ‖y - c‖) ≤ W y := by
  have hR : 0 < R := pos_of_mem_ball hy
  have hyc : ‖y - c‖ < R := mem_ball_iff_norm.mp hy
  rcases eq_or_ne q 0 with rfl | hq
  · obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := c) (r := R)).mpr hR.le
    have := hW z hz
    simp only [inner_zero_left, add_zero] at this
    simpa using (hsph z hz).trans this
  set e : E := ‖q‖⁻¹ • q with he
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hen : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hqpos.ne']
  set φ : ℝ → ℝ := fun l => ‖y - l • e - c‖ with hφ
  have hφc : ContinuousOn φ (Icc 0 (2 * R)) := by fun_prop
  have h0 : φ 0 ≤ R := by simp [hφ, hyc.le]
  have h1 : R ≤ φ (2 * R) := by
    have : 2 * R - ‖y - c‖ ≤ ‖y - (2 * R) • e - c‖ := by
      have h := norm_sub_norm_le ((2 * R) • e) (y - c)
      rw [norm_smul, hen, Real.norm_of_nonneg (by positivity), mul_one] at h
      calc 2 * R - ‖y - c‖ ≤ ‖(2 * R) • e - (y - c)‖ := h
        _ = ‖y - (2 * R) • e - c‖ := by rw [← norm_neg]; congr 1; abel
    simp only [hφ]
    linarith
  obtain ⟨l, hl, hlR⟩ := intermediate_value_Icc (by positivity) hφc ⟨h0, h1⟩
  have hz : y - l • e ∈ sphere c R := by
    rw [mem_sphere_iff_norm]; exact hlR
  have hineq := (hsph _ hz).trans (hW _ hz)
  have hinner : ⟪q, y - l • e - y⟫ = -(l * ‖q‖) := by
    rw [sub_sub_cancel_left, inner_neg_right, he, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
  rw [hinner] at hineq
  have hl' : R - ‖y - c‖ ≤ l := by
    have h := norm_sub_le (y - c) (l • e)
    rw [norm_smul, hen, Real.norm_of_nonneg hl.1, mul_one,
      show y - c - l • e = y - l • e - c by abel] at h
    simp only [hφ] at hlR
    linarith
  nlinarith

end Contact

section Parabolic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The localized function `v(x, t) = s(t)^{j+1} ζ(x)^{2j+2} u(x, t)` on the backward cylinder
`B_R(c) × (t₁, t₁ + R²]`, `ζ = 1 − ‖x − c‖² / R²`, `s = (t − t₁) / R²`. -/
@[expose] def cutoffV (c : EuclideanSpace ℝ ι) (R t₁ : ℝ) (j : ℕ) (u : EuclideanSpace ℝ ι → ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) (t : ℝ) : ℝ :=
  ((t - t₁) / R ^ 2) ^ (j + 1) * ((1 - ‖x - c‖ ^ 2 / R ^ 2) ^ (2 * j + 2) * u x t)

/-- **The parabolic equation for the localized function on the contact set.** Let
`u_t − aⁱʲ ∂ᵢ∂ⱼu − bⁱ ∂ᵢu − c u ≤ g` at `(y, t)`, `y ∈ B_R(c)`, `t ∈ (t₁, t₁ + R²]`, with
`u(y, t) ≥ 0`, `‖b‖ ≤ β`, `|c| ≤ γ₀`, `Λ + β R + γ₀ R² ≤ Λ'`, and let the spatial gradient of
`ζ^{2j+2} u(·, t)` be controlled by the distance to the sphere. Then
`v_t − aⁱʲ ∂ᵢ∂ⱼ v ≤ g⁺ + (K Λ' + j + 1) R⁻² s^j ζ^{2j} u`, `K = 2 (2j + 2) (8j + 12 + n)`. -/
theorem parabolic_cutoff_le {lam Lam R β γ₀ Λ' t₁ t : ℝ} {c y : EuclideanSpace ℝ ι}
    {a : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    {cc g u : EuclideanSpace ℝ ι → ℝ → ℝ} (j : ℕ)
    (ha : UniformlyEllipticOn (ball c R) (fun x => a x t) lam Lam) (hb : ‖b y t‖ ≤ β)
    (hc : |cc y t| ≤ γ₀) (hΛ : Lam + β * R + γ₀ * R ^ 2 ≤ Λ') (hy : y ∈ ball c R)
    (ht : t ∈ Ioc t₁ (t₁ + R ^ 2)) (hu : ContDiffAt ℝ 2 (fun x => u x t) y)
    (hut : DifferentiableAt ℝ (u y) t)
    (hpde : deriv (u y) t -
        ∑ i, ∑ k, a y t i k * fderiv ℝ (fderiv ℝ (fun x => u x t)) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single k 1) -
        ∑ i, b y t i * fderiv ℝ (fun x => u x t) y (EuclideanSpace.single i 1) -
        cc y t * u y t ≤ g y t)
    (hu0 : 0 ≤ u y t)
    (hgrad : ‖fderiv ℝ ((fun z ↦ (1 - ‖z - c‖ ^ 2 / R ^ 2) ^ (2 * j + 2)) * fun x => u x t) y‖ *
      (R - ‖y - c‖) ≤ (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ (2 * j + 2) * u y t) :
    deriv (fun τ => cutoffV c R t₁ j u y τ) t -
        ∑ i, ∑ k, a y t i k * fderiv ℝ (fderiv ℝ (fun x => cutoffV c R t₁ j u x t)) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) ≤
      max (g y t) 0 + (2 * ((2 * j : ℕ) + 2) * (4 * (2 * j : ℕ) + 12 + Fintype.card ι) * Λ' +
        (j + 1)) / R ^ 2 * ((t - t₁) / R ^ 2) ^ j * (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ (2 * j) *
        u y t := by
  have hR : 0 < R := pos_of_mem_ball hy
  set s := (t - t₁) / R ^ 2 with hs
  set ζ := 1 - ‖y - c‖ ^ 2 / R ^ 2 with hζ
  have hs0 : 0 < s := div_pos (by linarith [ht.1]) (by positivity)
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; linarith [ht.2]
  obtain ⟨hζ0, hζ1⟩ := one_sub_norm_sq_sub_div_mem_Ioc hy
  set W : EuclideanSpace ℝ ι → ℝ :=
    (fun z ↦ (1 - ‖z - c‖ ^ 2 / R ^ 2) ^ (2 * j + 2)) * fun x => u x t with hW
  -- time derivative
  have hσ : HasDerivAt (fun τ : ℝ => ((τ - t₁) / R ^ 2) ^ (j + 1))
      ((j + 1 : ℕ) * s ^ j * (1 / R ^ 2)) t := by
    have h1 : HasDerivAt (fun τ : ℝ => (τ - t₁) / R ^ 2) (1 / R ^ 2) t := by
      simpa using ((hasDerivAt_id t).sub_const t₁).div_const (R ^ 2)
    have h2 := (hasDerivAt_pow (j + 1) ((t - t₁) / R ^ 2)).comp t h1
    refine h2.congr_deriv ?_
    rw [Nat.add_sub_cancel]
  have hτ : HasDerivAt (fun τ => cutoffV c R t₁ j u y τ)
      ((j + 1 : ℕ) * s ^ j * (1 / R ^ 2) * (ζ ^ (2 * j + 2) * u y t) +
        s ^ (j + 1) * (ζ ^ (2 * j + 2) * deriv (u y) t)) t := by
    have h2 : HasDerivAt (fun τ => ζ ^ (2 * j + 2) * u y τ) (ζ ^ (2 * j + 2) * deriv (u y) t) t :=
      hut.hasDerivAt.const_mul _
    exact hσ.mul h2
  -- spatial second derivatives
  have hV : (fun x => cutoffV c R t₁ j u x t) = s ^ (j + 1) • W := by
    funext x; simp [cutoffV, W, hs]
  have hD2 : ∀ i k, fderiv ℝ (fderiv ℝ (fun x => cutoffV c R t₁ j u x t)) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) =
      s ^ (j + 1) * fderiv ℝ (fderiv ℝ W) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single k 1) := by
    intro i k
    rw [hV, fderiv_const_smul_field]
    have h := fderiv_const_smul_field (𝕜 := ℝ) (s ^ (j + 1)) (f := fderiv ℝ W)
    rw [h]
    simp
  have hsum : ∑ i, ∑ k, a y t i k * fderiv ℝ (fderiv ℝ (fun x => cutoffV c R t₁ j u x t)) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) =
      s ^ (j + 1) * ∑ i, ∑ k, a y t i k * fderiv ℝ (fderiv ℝ W) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) := by
    simp only [hD2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  -- the spatial cutoff estimate with `f = u_t − g`
  have hcut := neg_sum_cutoff_le_neg_mul (a := fun x => a x t) (b := fun x => b x t)
    (c₀ := fun x => cc x t) (u := fun x => u x t) (f := fun x => deriv (u x) t - g x t)
    (2 * j) ha hb hc hΛ hy hu (by simp only; linarith) hu0 hgrad
  rw [hτ.deriv, hsum]
  set S := ∑ i, ∑ k, a y t i k * fderiv ℝ (fderiv ℝ W) y (EuclideanSpace.single i 1)
    (EuclideanSpace.single k 1)
  set K := 2 * (((2 * j : ℕ) : ℝ) + 2) * (4 * ((2 * j : ℕ) : ℝ) + 12 + Fintype.card ι) * Λ'
  have hcut' : -S ≤ -(ζ ^ (2 * j + 2) * (deriv (u y) t - g y t)) +
      K / R ^ 2 * ζ ^ (2 * j) * u y t := by
    simp only [K]
    linear_combination hcut
  -- collect
  have hζp : ζ ^ (2 * j + 2) ≤ ζ ^ (2 * j) := pow_le_pow_of_le_one hζ0.le hζ1 (by omega)
  have hsp : s ^ (j + 1) ≤ s ^ j := pow_le_pow_of_le_one hs0.le hs1 (by omega)
  have hsζ : s ^ (j + 1) * ζ ^ (2 * j + 2) ≤ 1 := by
    calc s ^ (j + 1) * ζ ^ (2 * j + 2) ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ hs0.le hs1) (pow_le_one₀ hζ0.le hζ1) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hg : s ^ (j + 1) * ζ ^ (2 * j + 2) * g y t ≤ max (g y t) 0 := by
    rcases le_total 0 (g y t) with h | h
    · calc s ^ (j + 1) * ζ ^ (2 * j + 2) * g y t ≤ 1 * g y t :=
            mul_le_mul_of_nonneg_right hsζ h
        _ ≤ max (g y t) 0 := by rw [one_mul]; exact le_max_left _ _
    · have : s ^ (j + 1) * ζ ^ (2 * j + 2) * g y t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      exact this.trans (le_max_right _ _)
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Λ' := by
      have := ha.upper_nonneg
      have hβ : 0 ≤ β := (norm_nonneg _).trans hb
      have hγ : 0 ≤ γ₀ := (abs_nonneg _).trans hc
      nlinarith
    positivity
  have hX0 : 0 ≤ ζ ^ (2 * j) * u y t := by positivity
  have h1 : (j + 1 : ℕ) * s ^ j * (1 / R ^ 2) * (ζ ^ (2 * j + 2) * u y t) ≤
      (j + 1) / R ^ 2 * s ^ j * ζ ^ (2 * j) * u y t := by
    have := mul_le_mul_of_nonneg_right hζp hu0
    have hc0 : 0 ≤ (j + 1 : ℝ) / R ^ 2 * s ^ j := by positivity
    calc (j + 1 : ℕ) * s ^ j * (1 / R ^ 2) * (ζ ^ (2 * j + 2) * u y t)
        = (j + 1) / R ^ 2 * s ^ j * (ζ ^ (2 * j + 2) * u y t) := by push_cast; ring
      _ ≤ (j + 1) / R ^ 2 * s ^ j * (ζ ^ (2 * j) * u y t) := mul_le_mul_of_nonneg_left this hc0
      _ = _ := by ring
  have h2 : s ^ (j + 1) * (K / R ^ 2 * ζ ^ (2 * j) * u y t) ≤
      K / R ^ 2 * s ^ j * ζ ^ (2 * j) * u y t := by
    have := mul_le_mul_of_nonneg_right hsp (show 0 ≤ K / R ^ 2 * ζ ^ (2 * j) * u y t by
      positivity)
    linarith
  have h3 : s ^ (j + 1) * -S ≤ s ^ (j + 1) * (-(ζ ^ (2 * j + 2) * (deriv (u y) t - g y t)) +
      K / R ^ 2 * ζ ^ (2 * j) * u y t) := mul_le_mul_of_nonneg_left hcut' (by positivity)
  have e : (K + (j + 1)) / R ^ 2 * s ^ j * ζ ^ (2 * j) * u y t =
      K / R ^ 2 * s ^ j * ζ ^ (2 * j) * u y t + (j + 1) / R ^ 2 * s ^ j * ζ ^ (2 * j) * u y t := by
    ring
  rw [e]
  nlinarith

end Parabolic

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
