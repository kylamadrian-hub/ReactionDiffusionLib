/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.BoundaryClass
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

/-!
# The boundary-scale mollifier: zeroth-order estimates (Lemma E, (E1))

Boundary-straightening argument (Lemma E): for a kernel `φ` on `ℝ × E`
(continuous, compactly supported) and a boundary coefficient `m` on `ℝ × E` put
`E_φ m(t, ρ, y) = ∫ m(t − ρ² s, y − ρ z) φ(s, z) d(s, z)`
(`scaleMollify φ m t ρ y`): a mollification at the parabolic scale `ρ²` in time and `ρ` in space,
to be evaluated at `ρ = x¹`. It is defined for every `ρ`; at `ρ = 0` it is `m(t, y) ∫ φ`.

For `m ∈ M_θ(K, L, H)` (`IsBoundaryCoeff`, `θ > 0`):
* `scaleMollify_zero_scale`: `E_φ m(t, 0, y) = m(t, y) ∫ φ`;
* `abs_scaleMollify_sub_le`: the increment of `E_φ m` between two points is bounded by the
  integral of the increment modulus of `m` against `|φ|`;
* `abs_scaleMollify_sub_mul_integral_le`:
  `|E_φ m(t, ρ, y) − m(t, y) ∫ φ| ≤ H (ρ²)^θ ∫ |s|^θ |φ| + L |ρ| ∫ ‖z‖ |φ|`;
* `abs_scaleMollify_le_of_integral_fiber_eq_zero`: if `∫ φ(s, z) ds = 0` for every `z`, then
  `|E_φ m(t, ρ, y)| ≤ H (ρ²)^θ ∫ |s|^θ |φ|` (no Lipschitz term);
* `abs_scaleMollify_le`, `abs_scaleMollify_sub_scaleMollify_space_le`,
  `abs_scaleMollify_sub_scaleMollify_time_le`: `E_φ m` inherits the bound, the Lipschitz constant
  in `y` and the Hölder constant in `t`, multiplied by `∫ |φ|`;
* `IsBoundaryCoeff.scaleMollify`: for `ψ ≥ 0`, `∫ ψ = 1`, every slice `ρ = const` of `E_ψ m` is
  again in `M_θ(K, L, H)`;
* `continuous_scaleMollify`, `tendsto_scaleMollify_zero`: `E_φ m` is jointly continuous in
  `(t, ρ, y)`, and `E_ψ m(t', ρ, y') → m(t, y)` as `(t', ρ, y') → (t, 0, y)` when `∫ ψ = 1`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- The boundary-scale mollifier `E_φ m(t, ρ, y) = ∫ m(t − ρ² s, y − ρ z) φ(s, z) d(s, z)`. -/
noncomputable def scaleMollify (φ m : ℝ × E → ℝ) (t ρ : ℝ) (y : E) : ℝ :=
  ∫ q : ℝ × E, m (t - ρ ^ 2 * q.1, y - ρ • q.2) * φ q

theorem scaleMollify_zero_scale (φ m : ℝ × E → ℝ) (t : ℝ) (y : E) :
    scaleMollify φ m t 0 y = m (t, y) * ∫ q, φ q := by
  simp [scaleMollify, integral_const_mul]

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_mul_kernel {φ g : ℝ × E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hg : Continuous g) [SecondCountableTopology E] : Integrable fun q => g q * φ q :=
  (hg.mul hφ).integrable_of_hasCompactSupport hφc.mul_left

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_mul_abs_kernel {φ g : ℝ × E → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hg : Continuous g) [SecondCountableTopology E] :
    Integrable fun q => g q * |φ q| :=
  integrable_mul_kernel (g := g) hφ.abs (hφc.comp_left (g := abs) abs_zero) hg

variable {θ K L H : ℝ} {m φ : ℝ × E → ℝ}

theorem integrable_scaleMollify_integrand (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (t ρ : ℝ) (y : E) :
    Integrable fun q : ℝ × E => m (t - ρ ^ 2 * q.1, y - ρ • q.2) * φ q :=
  integrable_mul_kernel hφ hφc ((hm.continuous hθ).comp (by fun_prop))

/-- The increment of `E_φ m` is bounded by the integral of the increment modulus of `m`. -/
theorem abs_scaleMollify_sub_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (t ρ t' ρ' : ℝ) (y y' : E) :
    |scaleMollify φ m t ρ y - scaleMollify φ m t' ρ' y'| ≤
      ∫ q : ℝ × E, (H * |(t - ρ ^ 2 * q.1) - (t' - ρ' ^ 2 * q.1)| ^ θ +
        L * ‖(y - ρ • q.2) - (y' - ρ' • q.2)‖) * |φ q| := by
  rw [scaleMollify, scaleMollify, ← integral_sub
    (integrable_scaleMollify_integrand hm hθ hφ hφc t ρ y)
    (integrable_scaleMollify_integrand hm hθ hφ hφc t' ρ' y')]
  have hB : Integrable fun q : ℝ × E => (H * |(t - ρ ^ 2 * q.1) - (t' - ρ' ^ 2 * q.1)| ^ θ +
      L * ‖(y - ρ • q.2) - (y' - ρ' • q.2)‖) * |φ q| :=
    integrable_mul_abs_kernel hφ hφc (by fun_prop (disch := exact hθ.le))
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hB (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hm.abs_sub_le _ _ _ _) (abs_nonneg _)

/-- (E1), quantitative form: `|E_φ m(t, ρ, y) − m(t, y) ∫ φ| ≤ H (ρ²)^θ ∫ |s|^θ |φ| +
L |ρ| ∫ ‖z‖ |φ|`. -/
theorem abs_scaleMollify_sub_mul_integral_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (t ρ : ℝ) (y : E) :
    |scaleMollify φ m t ρ y - m (t, y) * ∫ q, φ q| ≤
      H * (ρ ^ 2) ^ θ * (∫ q : ℝ × E, |q.1| ^ θ * |φ q|) +
        L * |ρ| * ∫ q : ℝ × E, ‖q.2‖ * |φ q| := by
  rw [← scaleMollify_zero_scale]
  refine (abs_scaleMollify_sub_le hm hθ hφ hφc t ρ t 0 y y).trans (le_of_eq ?_)
  have h1 : Integrable fun q : ℝ × E => |q.1| ^ θ * |φ q| :=
    integrable_mul_abs_kernel hφ hφc (by fun_prop (disch := exact hθ.le))
  have h2 : Integrable fun q : ℝ × E => ‖q.2‖ * |φ q| :=
    integrable_mul_abs_kernel hφ hφc (by fun_prop)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul (H * (ρ ^ 2) ^ θ)) (h2.const_mul (L * |ρ|))]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have ht : (t - ρ ^ 2 * q.1) - (t - 0 ^ 2 * q.1) = -(ρ ^ 2 * q.1) := by ring
  have hy : (y - ρ • q.2) - (y - (0 : ℝ) • q.2) = -(ρ • q.2) := by
    rw [zero_smul, sub_zero, sub_sub_cancel_left]
  dsimp only
  rw [ht, hy, abs_neg, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (sq_nonneg ρ), Real.mul_rpow (sq_nonneg ρ) (abs_nonneg _)]
  ring

/-- If `∫ φ = 0`: `|E_φ m(t, ρ, y)| ≤ H (ρ²)^θ ∫ |s|^θ |φ| + L |ρ| ∫ ‖z‖ |φ|`. -/
theorem abs_scaleMollify_le_of_integral_eq_zero (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (h0 : ∫ q, φ q = 0) (t ρ : ℝ) (y : E) :
    |scaleMollify φ m t ρ y| ≤
      H * (ρ ^ 2) ^ θ * (∫ q : ℝ × E, |q.1| ^ θ * |φ q|) +
        L * |ρ| * ∫ q : ℝ × E, ‖q.2‖ * |φ q| := by
  simpa [h0] using abs_scaleMollify_sub_mul_integral_le hm hθ hφ hφc t ρ y

/-- Fibrewise mean zero: if `∫ φ(s, z) ds = 0` for every `z`, then
`|E_φ m(t, ρ, y)| ≤ H (ρ²)^θ ∫ |s|^θ |φ|`. -/
theorem abs_scaleMollify_le_of_integral_fiber_eq_zero (hm : IsBoundaryCoeff θ K L H m)
    (hθ : 0 < θ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hfib : ∀ z : E, ∫ s : ℝ, φ (s, z) = 0) (t ρ : ℝ) (y : E) :
    |scaleMollify φ m t ρ y| ≤ H * (ρ ^ 2) ^ θ * ∫ q : ℝ × E, |q.1| ^ θ * |φ q| := by
  have hg : Integrable fun q : ℝ × E => m (t, y - ρ • q.2) * φ q :=
    integrable_mul_kernel hφ hφc ((hm.continuous hθ).comp (by fun_prop))
  have hg0 : ∫ q : ℝ × E, m (t, y - ρ • q.2) * φ q = 0 := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ hg]
    simp [integral_const_mul, hfib]
  have h1 : Integrable fun q : ℝ × E => |q.1| ^ θ * |φ q| :=
    integrable_mul_abs_kernel hφ hφc (by fun_prop (disch := exact hθ.le))
  rw [← sub_zero (scaleMollify φ m t ρ y), ← hg0, scaleMollify,
    ← integral_sub (integrable_scaleMollify_integrand hm hθ hφ hφc t ρ y) hg,
    ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h1.const_mul (H * (ρ ^ 2) ^ θ)) (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  have hq := hm.hol (t - ρ ^ 2 * q.1) t (y - ρ • q.2)
  have ht : (t - ρ ^ 2 * q.1) - t = -(ρ ^ 2 * q.1) := by ring
  rw [ht, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ρ),
    Real.mul_rpow (sq_nonneg ρ) (abs_nonneg _)] at hq
  calc |m (t - ρ ^ 2 * q.1, y - ρ • q.2) - m (t, y - ρ • q.2)| * |φ q|
      ≤ H * ((ρ ^ 2) ^ θ * |q.1| ^ θ) * |φ q| := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    _ = _ := by ring

/-- Inheritance of the bound: `|E_φ m| ≤ K ∫ |φ|`. -/
theorem abs_scaleMollify_le (hm : IsBoundaryCoeff θ K L H m)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (t ρ : ℝ) (y : E) :
    |scaleMollify φ m t ρ y| ≤ K * ∫ q : ℝ × E, |φ q| := by
  rw [← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((integrable_mul_abs_kernel (g := fun _ => K) hφ hφc continuous_const).congr
      (ae_of_all _ fun q => ?_)) (ae_of_all _ fun q => ?_)
  · simp
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hm.abs_le _) (abs_nonneg _)

/-- Inheritance of the Lipschitz constant in `y`. -/
theorem abs_scaleMollify_sub_scaleMollify_space_le (hm : IsBoundaryCoeff θ K L H m)
    (hθ : 0 < θ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (t ρ : ℝ) (y y' : E) :
    |scaleMollify φ m t ρ y - scaleMollify φ m t ρ y'| ≤
      L * ‖y - y'‖ * ∫ q : ℝ × E, |φ q| := by
  refine (abs_scaleMollify_sub_le hm hθ hφ hφc t ρ t ρ y y').trans (le_of_eq ?_)
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp [Real.zero_rpow hθ.ne']

/-- Inheritance of the Hölder constant in `t`. -/
theorem abs_scaleMollify_sub_scaleMollify_time_le (hm : IsBoundaryCoeff θ K L H m)
    (hθ : 0 < θ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (t t' ρ : ℝ) (y : E) :
    |scaleMollify φ m t ρ y - scaleMollify φ m t' ρ y| ≤
      H * |t - t'| ^ θ * ∫ q : ℝ × E, |φ q| := by
  refine (abs_scaleMollify_sub_le hm hθ hφ hφc t ρ t' ρ y y).trans (le_of_eq ?_)
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have ht : (t - ρ ^ 2 * q.1) - (t' - ρ ^ 2 * q.1) = t - t' := by ring
  simp [ht]

/-- (E1), inheritance: for a probability kernel `ψ ≥ 0`, `∫ ψ = 1`, every slice `ρ = const` of
`E_ψ m` lies in `M_θ(K, L, H)`. -/
theorem IsBoundaryCoeff.scaleMollify (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    {ψ : ℝ × E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q)
    (hψ1 : ∫ q, ψ q = 1) (ρ : ℝ) :
    IsBoundaryCoeff θ K L H fun q : ℝ × E => scaleMollify ψ m q.1 ρ q.2 := by
  have h1 : ∫ q : ℝ × E, |ψ q| = 1 := by
    simpa [abs_of_nonneg (hψ0 _)] using hψ1
  refine ⟨fun q => ?_, fun t y y' => ?_, fun t t' y => ?_⟩
  · simpa [h1] using abs_scaleMollify_le hm hψ hψc q.1 ρ q.2
  · simpa [h1] using abs_scaleMollify_sub_scaleMollify_space_le hm hθ hψ hψc t ρ y y'
  · simpa [h1] using abs_scaleMollify_sub_scaleMollify_time_le hm hθ hψ hψc t t' ρ y

/-- `E_φ m` is jointly continuous in `(t, ρ, y)`. -/
theorem continuous_scaleMollify (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Continuous fun x : ℝ × ℝ × E => scaleMollify φ m x.1 x.2.1 x.2.2 := by
  have hmc := hm.continuous hθ
  unfold scaleMollify
  refine continuous_of_dominated (bound := fun q => K * |φ q|)
    (fun x => (integrable_scaleMollify_integrand hm hθ hφ hφc _ _ _).aestronglyMeasurable)
    (fun x => ae_of_all _ fun q => ?_)
    (integrable_mul_abs_kernel (g := fun _ => K) hφ hφc continuous_const)
    (ae_of_all _ fun q => ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hm.abs_le _) (abs_nonneg _)
  · exact (hmc.comp (by fun_prop)).mul continuous_const

/-- (E1), continuity up to the boundary: if `∫ ψ = 1`, then `E_ψ m(t', ρ, y') → m(t, y)` as
`(t', ρ, y') → (t, 0, y)`. -/
theorem tendsto_scaleMollify_zero (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    {ψ : ℝ × E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    (t : ℝ) (y : E) :
    Tendsto (fun x : ℝ × ℝ × E => scaleMollify ψ m x.1 x.2.1 x.2.2) (𝓝 (t, 0, y))
      (𝓝 (m (t, y))) := by
  have h := (continuous_scaleMollify hm hθ hψ hψc).tendsto (t, 0, y)
  simpa [scaleMollify_zero_scale, hψ1] using h

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
