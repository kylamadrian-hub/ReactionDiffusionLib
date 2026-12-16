/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.HalfSpace
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Derivatives of the half-space Poisson integral of Hölder data

Let `v` be a unit vector of `ℝⁿ` (`n ≥ 1`), `H = (ℝ ∙ v)ᗮ` the bounding hyperplane and
`P[h]` the Poisson integral `TauCeti.halfSpacePoissonIntegral` of data `h` on `H`. If `h` is
bounded and uniformly `α`-Hölder with constant `[h]_α` (`0 ≤ α < 1`), then for every order
`k ≥ 1` and every point `x` at height `t = ⟪v, x⟫ > 0`,

`‖D^k P[h](x)‖ ≤ C(n, α, k) [h]_α t^(α - k)`

(`ReactionDiffusionLib.ObliqueProblem.exists_norm_iteratedFDeriv_halfSpacePoissonIntegral_le`).

## The argument

The kernel has the moment identity `∫_H K(z, ξ) ‖ξ - z‖^α dξ = A(n, α) ⟪v, z⟫^α` for `α < 1`
(translation and dilation reduce it to the integral of the Japanese bracket
`(1 + ‖ξ‖²)^(-(n - α)/2)` over the `(n - 1)`-dimensional space `H`). On the ball `B(x, t/2)` the
function `P[h] - h(p)`, where `p` is the foot of `x` on `H`, is therefore at most a multiple of
`[h]_α t^α` in absolute value, because `‖ξ - p‖ ≤ 4 ‖ξ - z‖` for `z` in that ball. The interior
derivative estimates for harmonic functions
(`InnerProductSpace.HarmonicOnNhd.norm_iteratedFDeriv_le_of_norm_le`) on `B(x, t/2)` then give
the bound. This replaces the classical route through pointwise bounds on the derivatives of the
kernel and their vanishing integrals (Gilbarg–Trudinger, Lemma 4.4 and §6.4); the resulting
estimates are the same.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem

open InnerProductSpace MeasureTheory Metric Module Set Filter Real TauCeti

open scoped RealInnerProductSpace Topology

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "U" => {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1}

/-- A unit vector is nonzero. -/
private theorem unit_ne_zero (v : U) : (v : E) ≠ 0 :=
  ne_of_apply_ne norm (by simp [v.2])

/-- The bounding hyperplane `⟪v, ·⟫ = 0` of the half-space has dimension `n - 1`. -/
private theorem finrank_orthogonal_unit (v : U) : finrank ℝ (ℝ ∙ (v : E))ᗮ = n - 1 := by
  have : Fact (finrank ℝ E = n - 1 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin, Nat.sub_add_cancel
      (pos_of_ne_euclideanSpace (unit_ne_zero v))]⟩
  exact Submodule.finrank_orthogonal_span_singleton (unit_ne_zero v)

/-- The foot `x - ⟪v, x⟫ v` of `x` on the hyperplane `⟪v, ·⟫ = 0`. -/
private def foot (v : U) (x : E) : (ℝ ∙ (v : E))ᗮ :=
  ⟨x - ⟪(v : E), x⟫ • (v : E), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, v.2]
    ring⟩

/-- The constant of the moment identity. -/
private def momentConst (n : ℕ) (α : ℝ) : ℝ :=
  2 * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
    (π ^ (((n : ℝ) - 1) / 2) * Gamma ((1 - α) / 2) / Gamma (((n : ℝ) - α) / 2))

/-- The kernel times `‖ξ - x‖ ^ α`, as a rescaled and translated Japanese bracket. -/
private theorem kernel_mul_rpow_eq (v : U) {x : E} (hx : 0 < ⟪(v : E), x⟫) (α : ℝ)
    (y : (ℝ ∙ (v : E))ᗮ) :
    halfSpacePoissonKernel n v x y * ‖(y : E) - x‖ ^ α =
      2 * ((n : ℝ) * volume.real (ball (0 : E) 1))⁻¹ *
        (⟪(v : E), x⟫ * ⟪(v : E), x⟫ ^ (α - n)) *
        (1 + ‖⟪(v : E), x⟫⁻¹ • (y - foot v x)‖ ^ 2) ^ (-((n : ℝ) - α) / 2) := by
  set t := ⟪(v : E), x⟫
  set q := 1 + ‖t⁻¹ • (y - foot v x)‖ ^ 2 with hq_def
  have hy : ⟪(v : E), y⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
  have hnorm : ‖y - foot v x‖ = ‖(y : E) - (x - t • (v : E))‖ := rfl
  have h1 : ‖(y : E) - x‖ ^ 2 = t ^ 2 * q := by
    rw [hq_def, norm_smul, mul_pow, hnorm, norm_sub_sq_eq_of_inner_eq_zero v.2 x hy,
      Real.norm_eq_abs, abs_inv, abs_of_pos hx]
    field_simp
    ring
  have hq : 0 < q := by positivity
  have h2 : ‖(y : E) - x‖ = t * q ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg _), h1, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hx.le]
  have hpos : 0 < ‖(y : E) - x‖ := by rw [h2]; positivity
  have h3 : ‖(y : E) - x‖ ^ (-(n : ℝ)) * ‖(y : E) - x‖ ^ α =
      t ^ (α - n) * q ^ (-((n : ℝ) - α) / 2) := by
    rw [← Real.rpow_add hpos, h2, Real.mul_rpow hx.le (by positivity), ← Real.rpow_mul hq.le]
    ring_nf
  rw [halfSpacePoissonKernel_def]
  calc 2 * t * (((n : ℝ) * volume.real (ball (0 : E) 1))⁻¹ * ‖(y : E) - x‖ ^ (-(n : ℝ))) *
        ‖(y : E) - x‖ ^ α
      = 2 * ((n : ℝ) * volume.real (ball (0 : E) 1))⁻¹ * t *
          (‖(y : E) - x‖ ^ (-(n : ℝ)) * ‖(y : E) - x‖ ^ α) := by ring
    _ = _ := by rw [h3]; ring

/-- **Moment identity.** For `α < 1` and a pole `x` at height `t = ⟪v, x⟫ > 0`, the function
`ξ ↦ K(x, ξ) ‖ξ - x‖ ^ α` is integrable over the hyperplane with integral `A(n, α) t ^ α`. -/
private theorem integrable_and_integral_kernel_mul_rpow (v : U) {x : E}
    (hx : 0 < ⟪(v : E), x⟫) {α : ℝ} (hα : α < 1) :
    Integrable (fun y : (ℝ ∙ (v : E))ᗮ ↦ halfSpacePoissonKernel n v x y * ‖(y : E) - x‖ ^ α) ∧
      ∫ y : (ℝ ∙ (v : E))ᗮ, halfSpacePoissonKernel n v x y * ‖(y : E) - x‖ ^ α =
        momentConst n α * ⟪(v : E), x⟫ ^ α := by
  set t := ⟪(v : E), x⟫
  have hn : 0 < n := pos_of_ne_euclideanSpace (unit_ne_zero v)
  have hfin : (finrank ℝ (ℝ ∙ (v : E))ᗮ : ℝ) = n - 1 := by
    rw [finrank_orthogonal_unit, Nat.cast_sub hn, Nat.cast_one]
  have hr : (finrank ℝ (ℝ ∙ (v : E))ᗮ : ℝ) < (n : ℝ) - α := by rw [hfin]; linarith
  simp_rw [kernel_mul_rpow_eq v hx α]
  refine ⟨(((integrable_rpow_neg_one_add_norm_sq hr).comp_smul (inv_ne_zero hx.ne')).comp_sub_right
    (foot v x)).const_mul _, ?_⟩
  have hI : ∫ y : (ℝ ∙ (v : E))ᗮ,
      (1 + ‖t⁻¹ • (y - foot v x)‖ ^ 2) ^ (-((n : ℝ) - α) / 2) =
      t ^ (n - 1) * (π ^ (((n : ℝ) - 1) / 2) * Gamma ((1 - α) / 2) /
        Gamma (((n : ℝ) - α) / 2)) := by
    rw [integral_sub_right_eq_self
        (fun y : (ℝ ∙ (v : E))ᗮ ↦ (1 + ‖t⁻¹ • y‖ ^ 2) ^ (-((n : ℝ) - α) / 2)) (foot v x),
      Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
        (fun y : (ℝ ∙ (v : E))ᗮ ↦ (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) - α) / 2)) hx.le,
      integral_rpow_neg_one_add_norm_sq hr, hfin, finrank_orthogonal_unit, smul_eq_mul]
    congr 3
    ring_nf
  rw [integral_const_mul, hI]
  have h1 : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn, Nat.cast_one]
  have htpow : t * t ^ (α - n) * t ^ (n - 1) = t ^ α := by
    rw [← Real.rpow_natCast, ← h1]
    calc t * t ^ (α - n) * t ^ ((n : ℝ) - 1) = t ^ ((1 : ℝ) + (α - n) + ((n : ℝ) - 1)) := by
          rw [Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one]
      _ = t ^ α := by ring_nf
  rw [momentConst]
  calc 2 * ((n : ℝ) * volume.real (ball (0 : E) 1))⁻¹ * (t * t ^ (α - n)) *
        (t ^ (n - 1) * (π ^ (((n : ℝ) - 1) / 2) * Gamma ((1 - α) / 2) /
          Gamma (((n : ℝ) - α) / 2)))
      = 2 * ((n : ℝ) * volume.real (ball (0 : E) 1))⁻¹ *
          (π ^ (((n : ℝ) - 1) / 2) * Gamma ((1 - α) / 2) / Gamma (((n : ℝ) - α) / 2)) *
          (t * t ^ (α - n) * t ^ (n - 1)) := by ring
    _ = _ := by rw [htpow]

/-- The pole lies on the far side of every hyperplane point: `⟪v, z⟫ ≤ ‖ξ - z‖`. -/
private theorem inner_le_norm_sub (v : U) (z : E) (y : (ℝ ∙ (v : E))ᗮ) :
    ⟪(v : E), z⟫ ≤ ‖(y : E) - z‖ := by
  have hy : ⟪(v : E), y⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
  have h := real_inner_le_norm (v : E) (z - y)
  rw [inner_sub_right, hy, sub_zero, v.2, one_mul, norm_sub_rev] at h
  exact h

/-- On the ball of radius `t / 2` about a pole at height `t`, the Poisson integral of Hölder data
stays within `8 A [h]_α t ^ α` of the value of the data at the foot of the pole. -/
private theorem abs_halfSpacePoissonIntegral_sub_le (v : U) {h : (ℝ ∙ (v : E))ᗮ → ℝ}
    {M H α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hmeas : AEStronglyMeasurable h)
    (hM : ∀ y, |h y| ≤ M) (hH0 : 0 ≤ H) (hH : ∀ y z, |h y - h z| ≤ H * ‖y - z‖ ^ α) {x : E}
    (hx : 0 < ⟪(v : E), x⟫) {z : E} (hz : z ∈ ball x (⟪(v : E), x⟫ / 2)) :
    0 < ⟪(v : E), z⟫ ∧ |halfSpacePoissonIntegral v h z - h (foot v x)| ≤
      8 * momentConst n α * H * ⟪(v : E), x⟫ ^ α := by
  set t := ⟪(v : E), x⟫
  set p := foot v x
  have hzx : ‖z - x‖ < t / 2 := mem_ball_iff_norm.1 hz
  have hin : |⟪(v : E), z - x⟫| ≤ ‖z - x‖ := by
    simpa [v.2] using abs_real_inner_le_norm (v : E) (z - x)
  rw [inner_sub_right] at hin
  have hs1 : t / 2 < ⟪(v : E), z⟫ := by linarith [neg_abs_le (⟪(v : E), z⟫ - t)]
  have hs2 : ⟪(v : E), z⟫ ≤ 2 * t := by linarith [le_abs_self (⟪(v : E), z⟫ - t)]
  have hzpos : 0 < ⟪(v : E), z⟫ := by linarith
  refine ⟨hzpos, ?_⟩
  obtain ⟨hint, hval⟩ := integrable_and_integral_kernel_mul_rpow (n := n) v hzpos hα1
  have hA : 0 ≤ momentConst n α := by
    have h0 : 0 ≤ ∫ y : (ℝ ∙ (v : E))ᗮ, halfSpacePoissonKernel n v z y * ‖(y : E) - z‖ ^ α :=
      integral_nonneg fun y ↦
        mul_nonneg (halfSpacePoissonKernel_pos_on_hyperplane v hzpos y).le (by positivity)
    rw [hval] at h0
    exact nonneg_of_mul_nonneg_left h0 (by positivity)
  -- Pointwise: `‖ξ - p‖ ≤ 4 ‖ξ - z‖`, hence the Hölder increment is at most `4 H ‖ξ - z‖ ^ α`.
  have hpt : ∀ y : (ℝ ∙ (v : E))ᗮ, ‖halfSpacePoissonKernel n v z y * (h y - h p)‖ ≤
      4 * H * (halfSpacePoissonKernel n v z y * ‖(y : E) - z‖ ^ α) := by
    intro y
    have hK := (halfSpacePoissonKernel_pos_on_hyperplane (n := n) v hzpos y).le
    have hyp : ‖y - p‖ ≤ 4 * ‖(y : E) - z‖ := by
      have hdec : (y : E) - (p : E) = ((y : E) - z) + (z - x) + t • (v : E) := by
        simp only [p, foot]
        abel
      have hle : ‖(y : E) - (p : E)‖ ≤ ‖(y : E) - z‖ + ‖z - x‖ + t := by
        rw [hdec]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, v.2, Real.norm_eq_abs, abs_of_pos hx, mul_one]
        linarith [norm_add_le ((y : E) - z) (z - x)]
      have := inner_le_norm_sub v z y
      change ‖(y : E) - (p : E)‖ ≤ _
      linarith
    have hpow : ‖y - p‖ ^ α ≤ 4 * ‖(y : E) - z‖ ^ α := by
      calc ‖y - p‖ ^ α ≤ (4 * ‖(y : E) - z‖) ^ α :=
            Real.rpow_le_rpow (norm_nonneg _) hyp hα0
        _ = (4 : ℝ) ^ α * ‖(y : E) - z‖ ^ α := Real.mul_rpow (by norm_num) (norm_nonneg _)
        _ ≤ 4 * ‖(y : E) - z‖ ^ α := by
            gcongr
            calc (4 : ℝ) ^ α ≤ 4 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
              _ = 4 := Real.rpow_one 4
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hK]
    calc halfSpacePoissonKernel n v z y * |h y - h p|
        ≤ halfSpacePoissonKernel n v z y * (H * (4 * ‖(y : E) - z‖ ^ α)) :=
          mul_le_mul_of_nonneg_left ((hH y p).trans (mul_le_mul_of_nonneg_left hpow hH0)) hK
      _ = _ := by ring
  rw [halfSpacePoissonIntegral_sub_const v (integrable_halfSpacePoissonKernel_mul v hmeas hM hzpos)
    hzpos, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hint.const_mul (4 * H)) (ae_of_all _ hpt)).trans ?_
  rw [integral_const_mul, hval]
  have hst : ⟪(v : E), z⟫ ^ α ≤ 2 * t ^ α := by
    calc ⟪(v : E), z⟫ ^ α ≤ (2 * t) ^ α := Real.rpow_le_rpow hzpos.le hs2 hα0
      _ = (2 : ℝ) ^ α * t ^ α := Real.mul_rpow (by norm_num) hx.le
      _ ≤ 2 * t ^ α := by
          gcongr
          calc (2 : ℝ) ^ α ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
            _ = 2 := Real.rpow_one 2
  calc 4 * H * (momentConst n α * ⟪(v : E), z⟫ ^ α)
      ≤ 4 * H * (momentConst n α * (2 * t ^ α)) := by gcongr
    _ = 8 * momentConst n α * H * t ^ α := by ring

/-- **Derivatives of the Poisson integral of Hölder data.** Let `0 ≤ α < 1` and `k ≥ 1`. There is
a constant `C = C(n, α, k)` such that for every unit vector `v`, all bounded measurable data `h` on
the hyperplane `⟪v, ·⟫ = 0` with `|h(ξ) - h(η)| ≤ H ‖ξ - η‖ ^ α`, and every point `x` at height
`t = ⟪v, x⟫ > 0`,
`‖D^k P[h](x)‖ ≤ C H t ^ (α - k)`.
(Compare Gilbarg–Trudinger, Lemma 4.4, for the Newtonian potential.) -/
theorem exists_norm_iteratedFDeriv_halfSpacePoissonIntegral_le {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {k : ℕ} (hk : k ≠ 0) :
    ∃ C : ℝ, ∀ (v : U) (h : (ℝ ∙ (v : E))ᗮ → ℝ) (M H : ℝ), AEStronglyMeasurable h →
      (∀ y, |h y| ≤ M) → 0 ≤ H → (∀ y z, |h y - h z| ≤ H * ‖y - z‖ ^ α) →
      ∀ x : E, 0 < ⟪(v : E), x⟫ →
        ‖iteratedFDeriv ℝ k (halfSpacePoissonIntegral v h) x‖ ≤
          C * H * ⟪(v : E), x⟫ ^ (α - k) := by
  refine ⟨(2 ^ (n + 2) * n * k) ^ k * (8 * momentConst n α), ?_⟩
  intro v h M H hmeas hM hH0 hH x hx
  set t := ⟪(v : E), x⟫
  have hΩ : IsOpen {x : E | 0 < ⟪(v : E), x⟫} := isOpen_lt continuous_const (by fun_prop)
  have hharm := harmonicOnNhd_halfSpacePoissonIntegral v hmeas hM
  have hball : ball x (t / 2) ⊆ {x : E | 0 < ⟪(v : E), x⟫} := fun z hz ↦
    (abs_halfSpacePoissonIntegral_sub_le v hα0 hα1 hmeas hM hH0 hH hx hz).1
  set c := h (foot v x)
  have hu : HarmonicOnNhd (fun z ↦ halfSpacePoissonIntegral v h z - c) (ball x (t / 2)) :=
    (hharm.mono hball).sub fun _ _ ↦ harmonicAt_const c
  have hbound : ∀ z ∈ ball x (t / 2), ‖halfSpacePoissonIntegral v h z - c‖ ≤
      8 * momentConst n α * H * t ^ α := fun z hz ↦
    (abs_halfSpacePoissonIntegral_sub_le v hα0 hα1 hmeas hM hH0 hH hx hz).2
  have hest := HarmonicOnNhd.norm_iteratedFDeriv_le_of_norm_le hu hbound (half_pos hx) k
  have hcd : ContDiffAt ℝ k (halfSpacePoissonIntegral v h) x :=
    (hharm x hx).analyticAt.contDiffAt
  have hderiv : iteratedFDeriv ℝ k (fun z ↦ halfSpacePoissonIntegral v h z - c) x =
      iteratedFDeriv ℝ k (halfSpacePoissonIntegral v h) x := by
    rw [show (fun z ↦ halfSpacePoissonIntegral v h z - c) =
        halfSpacePoissonIntegral v h - fun _ ↦ c from rfl,
      iteratedFDeriv_sub_apply hcd contDiffAt_const, iteratedFDeriv_const_of_ne hk,
      Pi.zero_apply, sub_zero]
  rw [hderiv, finrank_euclideanSpace_fin] at hest
  refine hest.trans_eq ?_
  rw [show 2 ^ (n + 1) * (n : ℝ) * k / (t / 2) = 2 ^ (n + 2) * n * k / t by
      field_simp; ring, Real.rpow_sub hx, Real.rpow_natCast, div_pow]
  field_simp

end ReactionDiffusionLib.ObliqueProblem
