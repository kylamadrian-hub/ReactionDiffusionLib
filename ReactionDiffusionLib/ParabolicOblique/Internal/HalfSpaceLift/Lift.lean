/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.SpaceDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The half-space lift of boundary data: definition and zeroth-order bounds

The lift of boundary data `g` on the half-space cylinder `Q = {t > T, x_k > 0}` is
`w = x_k χ(√λ x_k) P_ψ g` (`liftW k ψ λ g`), where
* `P_ψ g(t, x) = ∫ g(t − x_k² s, x − x_k z) ψ(s, z)` is the variable-scale mollifier
  (`liftMollify`), with a kernel `ψ ≥ 0`, `∫ ψ = 1`, supported in `{s ≤ 0, z_k ≤ 1/2}`
  (`exists_liftKernel`), so that only values of `g` in `Q` are read;
* `χ(s) = σ(2 − 2 s²)` (`liftCut`, `σ` the smooth transition function) equals `1` for
  `|s| ≤ 1/√2` and `0` for `|s| ≥ 1`.

Formally `∂_k w = g` on `{x_k = 0}`, and the `W^{1,2}_p` norm of `w` with weights in `λ` is
controlled by `‖Dg‖ + √λ ‖g‖ + λ^{-1/2} ‖g_t‖`. This file proves the zeroth-order pieces:
* `abs_liftMult_le`: `|x_k χ(√λ x_k)| ≤ λ^{-1/2}` for `x_k ≥ 0`;
* `eLpNorm_liftW_le`: `‖w‖_{L_p(Q)} ≤ λ^{-1/2} · 2 (∫ |ψ|) ‖g‖_{L_p(Q)}` for measurable `g`;
* `hasDerivAt_liftW_time` and `eLpNorm_liftW_time_le`: for smooth `g`, `∂_t w = x_k χ P_ψ (∂_t g)`
  and `‖∂_t w‖_{L_p(Q)} ≤ λ^{-1/2} · 2 (∫ |ψ|) ‖∂_t g‖_{L_p(Q)}`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces `W^{1,2}_p`, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal

variable {d : ℕ}

/-- A smooth probability kernel supported in `{s ≤ 0, z_k ≤ 1/2}` (in fact in the ball of radius
`1/2` around `(−1, 0)` for the sup norm). -/
theorem exists_liftKernel (k : Fin d) :
    ∃ ψ : ℝ × (Fin d → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ (∀ q, 0 ≤ ψ q) ∧
      ∫ q, ψ q = 1 ∧ ∀ q, ψ q ≠ 0 → q.1 ≤ 0 ∧ q.2 k ≤ 1 / 2 := by
  have : (volume : Measure (ℝ × (Fin d → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let c : ℝ × (Fin d → ℝ) := (-1, 0)
  let f : ContDiffBump c := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, f.nonneg_normed,
    f.integral_normed, fun q hq => ?_⟩
  have hmem : q ∈ Function.support (f.normed volume) := hq
  rw [f.support_normed_eq, Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hmem
  obtain ⟨h1, h2⟩ := hmem
  have h1' : |q.1 + 1| < 1 / 2 := by simpa [c, f, Real.dist_eq] using h1
  have h2' : |q.2 k| < 1 / 2 := by
    have := (dist_le_pi_dist q.2 (0 : Fin d → ℝ) k).trans_lt h2
    simpa [c, f, Real.dist_eq] using this
  constructor
  · linarith [(abs_lt.1 h1').2]
  · linarith [(abs_lt.1 h2').2]

/-- The cut-off `χ(s) = σ(2 − 2 s²)`. -/
noncomputable def liftCut (s : ℝ) : ℝ := Real.smoothTransition (2 - 2 * s ^ 2)

theorem contDiff_liftCut : ContDiff ℝ (⊤ : ℕ∞) liftCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

theorem liftCut_nonneg (s : ℝ) : 0 ≤ liftCut s := Real.smoothTransition.nonneg _

theorem liftCut_le_one (s : ℝ) : liftCut s ≤ 1 := Real.smoothTransition.le_one _

theorem liftCut_of_one_le_abs {s : ℝ} (hs : 1 ≤ |s|) : liftCut s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 1 ≤ s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
  linarith

theorem liftCut_zero : liftCut 0 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

/-- The multiplier `x_k χ(√λ x_k)`. -/
noncomputable def liftMult (k : Fin d) (lam : ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  z.2 k * liftCut (Real.sqrt lam * z.2 k)

/-- The lift `w = x_k χ(√λ x_k) P_ψ g`. -/
noncomputable def liftW (k : Fin d) (ψ : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (g : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  (liftMult k lam z : ℂ) * liftMollify k ψ g z

theorem continuous_liftMult (k : Fin d) (lam : ℝ) : Continuous (liftMult k lam) := by
  unfold liftMult
  exact ((continuous_apply k).comp continuous_snd).mul
    (contDiff_liftCut.continuous.comp (continuous_const.mul ((continuous_apply k).comp
      continuous_snd)))

/-- `|x_k χ(√λ x_k)| ≤ λ^{-1/2}` for `x_k ≥ 0`, `λ > 0`. -/
theorem abs_liftMult_le (k : Fin d) {lam : ℝ} (hlam : 0 < lam) {z : ℝ × (Fin d → ℝ)}
    (hz : 0 ≤ z.2 k) : |liftMult k lam z| ≤ (Real.sqrt lam)⁻¹ := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  rw [liftMult, abs_mul, abs_of_nonneg hz, abs_of_nonneg (liftCut_nonneg _)]
  by_cases h : 1 ≤ Real.sqrt lam * z.2 k
  · rw [liftCut_of_one_le_abs (by rwa [abs_of_nonneg (by positivity)]), mul_zero]
    positivity
  · push Not at h
    calc z.2 k * liftCut (Real.sqrt lam * z.2 k) ≤ z.2 k * 1 :=
          mul_le_mul_of_nonneg_left (liftCut_le_one _) hz
      _ = (Real.sqrt lam)⁻¹ * (Real.sqrt lam * z.2 k) := by field_simp
      _ ≤ (Real.sqrt lam)⁻¹ * 1 := mul_le_mul_of_nonneg_left h.le (by positivity)
      _ = (Real.sqrt lam)⁻¹ := mul_one _

/-- A real multiplier bounded by `λ^{-1/2}` on `Q = {t > T, x_k > 0}` costs `λ^{-1/2}` in
`L_p(Q)`. -/
theorem eLpNorm_liftMult_mul_le {p : ℝ≥0∞} (k : Fin d) (T : WithBot ℝ) {lam : ℝ}
    (hlam : 0 < lam) {f : ℝ × (Fin d → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (neumannCyl k T))) :
    eLpNorm (fun z => (liftMult k lam z : ℂ) * f z) p (volume.restrict (neumannCyl k T)) ≤
      ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm f p (volume.restrict (neumannCyl k T)) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((Complex.continuous_ofReal.comp (continuous_liftMult k lam)).aestronglyMeasurable.mul hf)
    ?_ _
  filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k T)] with z hz
  change ‖(liftMult k lam z : ℂ) * f z‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_liftMult_le k hlam hz.2.le) (norm_nonneg _)

/-- `‖w‖_{L_p(Q)} ≤ λ^{-1/2} · 2 (∫ |ψ|) ‖g‖_{L_p(Q)}` for measurable `g` (so
`λ ‖w‖ ≤ 2 (∫ |ψ|) √λ ‖g‖`). -/
theorem eLpNorm_liftW_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (k : Fin d) (T : WithBot ℝ)
    {lam : ℝ} (hlam : 0 < lam) {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : Measurable ψ)
    (hsupp : ∀ q, ψ q ≠ 0 → q.1 ≤ 0 ∧ q.2 k ≤ 1 / 2) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : Measurable g) :
    eLpNorm (liftW k ψ lam g) p (volume.restrict (neumannCyl k T)) ≤
      ENNReal.ofReal (Real.sqrt lam)⁻¹ *
        (2 * (∫⁻ q, ‖ψ q‖ₑ) * eLpNorm g p (volume.restrict (neumannCyl k T))) :=
  (eLpNorm_liftMult_mul_le k T hlam
    (stronglyMeasurable_liftMollify k hψ hg).aestronglyMeasurable).trans
    (mul_le_mul_right (eLpNorm_liftMollify_neumannCyl_le hp1 hpt k T hψ hsupp hg) _)

/-- For smooth `g`: `∂_t w = x_k χ(√λ x_k) P_ψ (∂_t g)`. -/
theorem hasDerivAt_liftW_time (k : Fin d) (lam : ℝ) {ψ : ℝ × (Fin d → ℝ) → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (t : ℝ) (x : Fin d → ℝ) :
    HasDerivAt (fun τ => liftW k ψ lam g (τ, x))
      (liftW k ψ lam (fun z => fderiv ℝ g z (1, 0)) (t, x)) t :=
  (hasDerivAt_liftMollify_time k hψ hψc hg hgc t x).const_mul (liftMult k lam (t, x) : ℂ)

/-- For smooth `g`: `‖∂_t w‖_{L_p(Q)} ≤ λ^{-1/2} · 2 (∫ |ψ|) ‖∂_t g‖_{L_p(Q)}`. -/
theorem eLpNorm_liftW_time_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (k : Fin d)
    (T : WithBot ℝ) {lam : ℝ} (hlam : 0 < lam) {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : Measurable ψ)
    (hsupp : ∀ q, ψ q ≠ 0 → q.1 ≤ 0 ∧ q.2 k ≤ 1 / 2) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ 1 g) :
    eLpNorm (liftW k ψ lam (fun z => fderiv ℝ g z (1, 0))) p
        (volume.restrict (neumannCyl k T)) ≤
      ENNReal.ofReal (Real.sqrt lam)⁻¹ * (2 * (∫⁻ q, ‖ψ q‖ₑ) *
        eLpNorm (fun z => fderiv ℝ g z (1, 0)) p (volume.restrict (neumannCyl k T))) :=
  eLpNorm_liftW_le hp1 hpt k T hlam hψ hsupp
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
