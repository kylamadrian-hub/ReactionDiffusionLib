/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.HeatKernelHeatEquation

/-!
# The heat kernel is an approximate identity

* `continuousAt_heatKernel`, `continuousAt_hkDD`: joint continuity on `{T > 0}`;
* `tendsto_conv_left`: for `u` bounded and jointly continuous,
  `∫ G(D(t − τ), z − x) u(τ, x) dx → u(t, z)` as `τ → t⁻`.

The proof bounds `|u(τ, x) − u(t, z)| ≤ ε/2 + 2M |x − z|/δ` near `(t, z)` and uses
`∫ |x| G(T, x) dx = 2T/√(πT) ≤ 2√T`.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

theorem continuousAt_heatKernel {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => heatKernel q.1 q.2) p := by
  unfold heatKernel
  have h4 : (4 : ℝ) * p.1 ≠ 0 := by positivity
  have hs : √(4 * π * p.1) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  exact (((continuousAt_snd.pow 2).neg.div (continuousAt_const.mul continuousAt_fst)
    h4).rexp).div ((continuous_sqrt.comp (continuous_const.mul continuous_fst)).continuousAt) hs

theorem continuousAt_hkDD {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => hkDD q.1 q.2) p := by
  unfold hkDD
  have h4 : (4 : ℝ) * p.1 ^ 2 ≠ 0 := by positivity
  have h2 : (2 : ℝ) * p.1 ≠ 0 := by positivity
  refine ContinuousAt.mul ?_ (continuousAt_heatKernel hp)
  exact ((continuousAt_snd.pow 2).div (continuousAt_const.mul (continuousAt_fst.pow 2)) h4).sub
    (continuousAt_const.div (continuousAt_const.mul continuousAt_fst) h2)

theorem two_mul_div_sqrt_le {T : ℝ} (hT : 0 < T) : 2 * T / √(π * T) ≤ 2 * √T := by
  have h1 : √T ≤ √(π * T) := sqrt_le_sqrt (by nlinarith [two_le_pi])
  have h2 : 0 < √T := sqrt_pos.2 hT
  rw [div_le_iff₀ (h2.trans_le h1)]
  have h3 : √T * √T = T := mul_self_sqrt hT.le
  nlinarith

/-- **Approximate identity** at the final time. -/
theorem tendsto_conv_left {D t z M : ℝ} (hD : 0 < D) {u : ℝ → ℝ → ℝ}
    (hu : Continuous (uncurry u)) (hM : ∀ τ x, |u τ x| ≤ M) :
    Tendsto (fun τ => ∫ x, heatKernel (D * (t - τ)) (z - x) * u τ x) (𝓝[<] t)
      (𝓝 (u t z)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hca : ContinuousAt (uncurry u) (t, z) := hu.continuousAt
  obtain ⟨δ₁, hδ₁, hc⟩ := Metric.continuousAt_iff.1 hca (ε / 2) (by positivity)
  set η := ε * δ₁ / (8 * (M + 1))
  have hη : 0 < η := by positivity
  refine ⟨min δ₁ (η ^ 2 / D), lt_min hδ₁ (by positivity), fun τ hτ hdist => ?_⟩
  have hτt : τ < t := hτ
  have hd1 : |τ - t| < δ₁ := by
    rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_left _ _)
  have hd2 : t - τ < η ^ 2 / D := by
    have := lt_of_lt_of_le hdist (min_le_right _ _)
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hτt)] at this
    exact this
  set T := D * (t - τ)
  have hT : 0 < T := by have := sub_pos.2 hτt; positivity
  have hTη : T < η ^ 2 := by
    have := mul_lt_mul_of_pos_left hd2 hD
    rw [mul_div_cancel₀ _ hD.ne'] at this; exact this
  -- pointwise bound
  have hpt : ∀ x, |u τ x - u t z| ≤ ε / 2 + 2 * M / δ₁ * |z - x| := by
    intro x
    by_cases hx : |x - z| < δ₁
    · have hp : dist (τ, x) (t, z) < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hd1 hx
      have := hc hp
      rw [Real.dist_eq] at this
      have : 0 ≤ 2 * M / δ₁ * |z - x| := by positivity
      simp only [uncurry_apply_pair] at *
      linarith
    · push Not at hx
      have h1 : |u τ x - u t z| ≤ 2 * M := by
        have := abs_sub (u τ x) (u t z)
        linarith [hM τ x, hM t z]
      have h2 : 2 * M ≤ 2 * M / δ₁ * |z - x| := by
        rw [abs_sub_comm]
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ₁]
        exact mul_le_mul_of_nonneg_left hx (by positivity)
      linarith
  have hG := integrable_heatKernel_sub hT z
  have hcu : Continuous (u τ) := hu.comp (Continuous.prodMk_right τ)
  have hconv : Integrable fun x => heatKernel T (z - x) * u τ x :=
    integrable_conv hT hcu.aestronglyMeasurable (hM τ) z
  have hA : Integrable fun x => |z - x| * heatKernel T (z - x) := by
    have e : (fun y => |y| * heatKernel T y) = fun y => 2 * T * |hkD T y| := by
      funext y
      unfold hkD
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * T),
        abs_of_nonneg (heatKernel_nonneg _ y)]
      field_simp
    have : Integrable fun y => |y| * heatKernel T y := by
      rw [e]; exact (integrable_hkD hT).abs.const_mul _
    exact this.comp_sub_left z
  have e1 : u t z = ∫ x, heatKernel T (z - x) * u t z := by
    rw [integral_mul_const, integral_heatKernel_sub hT, one_mul]
  rw [Real.dist_eq, e1, ← integral_sub hconv (hG.mul_const _)]
  have hbnd : ∫ x, |heatKernel T (z - x) * u τ x - heatKernel T (z - x) * u t z| ≤
      ε / 2 + 2 * M / δ₁ * (2 * T / √(π * T)) := by
    calc _ ≤ ∫ x, (ε / 2 * heatKernel T (z - x) +
          2 * M / δ₁ * (|z - x| * heatKernel T (z - x))) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
            ((hG.const_mul _).add (hA.const_mul _)) (Eventually.of_forall fun x => ?_)
          change |heatKernel T (z - x) * u τ x - heatKernel T (z - x) * u t z| ≤
            ε / 2 * heatKernel T (z - x) + 2 * M / δ₁ * (|z - x| * heatKernel T (z - x))
          rw [← mul_sub, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
          have := mul_le_mul_of_nonneg_left (hpt x) (heatKernel_nonneg T (z - x))
          linarith
      _ = ε / 2 + 2 * M / δ₁ * (2 * T / √(π * T)) := by
          rw [integral_add (hG.const_mul _) (hA.const_mul _), integral_const_mul,
            integral_const_mul, integral_heatKernel_sub hT,
            integral_sub_left_eq_self (fun y => |y| * heatKernel T y) volume z,
            integral_abs_mul_heatKernel hT, mul_one]
  have hsmall : 2 * M / δ₁ * (2 * T / √(π * T)) < ε / 2 := by
    have h1 := two_mul_div_sqrt_le hT
    have h2 : √T < η := by
      rw [show η = √(η ^ 2) from (sqrt_sq hη.le).symm]
      exact sqrt_lt_sqrt hT.le hTη
    have h3 : 2 * M / δ₁ * (2 * T / √(π * T)) ≤ 2 * M / δ₁ * (2 * η) := by
      have : 0 ≤ 2 * M / δ₁ := by positivity
      exact mul_le_mul_of_nonneg_left (h1.trans (by linarith)) this
    have h4 : 2 * M / δ₁ * (2 * η) = ε * (M / (2 * (M + 1))) := by
      simp only [η]; field_simp; ring
    have h5 : M / (2 * (M + 1)) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have h6 : ε * (M / (2 * (M + 1))) < ε * (1 / 2) := mul_lt_mul_of_pos_left h5 hε
    linarith
  calc |∫ x, (heatKernel T (z - x) * u τ x - heatKernel T (z - x) * u t z)|
      ≤ ∫ x, |heatKernel T (z - x) * u τ x - heatKernel T (z - x) * u t z| :=
        abs_integral_le_integral_abs
    _ < ε := by linarith

end ReactionDiffusionLib.Heat
