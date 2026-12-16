/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import TauCeti.Analysis.Sobolev.Mollification.Basic
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Mollification on a finite-dimensional space (internal)

For a function `f ∈ L_p(E)`, `1 ≤ p < ∞`, on a finite-dimensional real normed space `E` with an
additive Haar measure `μ`, the mollifications `f_k = f ⋆ ρ_k` by the normalised smooth bumps
`ρ_k` of outer radius `1/(k+1)` (`mollify`) satisfy:

* `memLp_mollify`, `tendsto_eLpNorm_mollify_sub`: `f_k ∈ L_p` and `f_k → f` in `L_p`
  (Tau Ceti's approximate identity `TauCeti.tendsto_normedBumpLp`);
* `continuous_mollify`, `exists_bound_mollify`: `f_k` is continuous and bounded (Hölder's
  inequality `|f_k(x)| ≤ ‖ρ_k‖_{p'} ‖f‖_p`);
* `hasLineDerivAt_mollify`: if `f'` is the weak derivative of `f` in the direction `v` on the
  whole space, then `f_k` has the classical directional derivative `f'_k` everywhere
  (`TauCeti.HasWeakLineDerivOn.hasLineDerivAt_convolution_right`).

These are the inputs for passing from weak derivatives (Chen, Definition 1.1) to the defining
sequences of Krylov's strong Sobolev classes (Krylov, Definition 2.2.1).

## References

* See also L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  Definition 2.2.1.
* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Definition 1.1.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.Bounded

open MeasureTheory Filter Set TauCeti ContinuousLinearMap
open scoped Convolution ENNReal Topology

section Bump

variable {E : Type*} [NormedAddCommGroup E]

/-- The mollifier bumps: `rIn = 1/(k+2)`, `rOut = 1/(k+1)`. -/
def molBump (k : ℕ) : ContDiffBump (0 : E) where
  rIn := 1 / ((k : ℝ) + 2)
  rOut := 1 / ((k : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- The outer radii `1/(k+1)` of the mollifier bumps tend to `0`. -/
theorem tendsto_molBump_rOut :
    Tendsto (fun k : ℕ => (molBump (E := E) k).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

end Bump

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Mollification `f ⋆ ρ_k` of `f` by the normalised bump `ρ_k`. -/
def mollify (k : ℕ) (f : E → F) : E → F :=
  f ⋆[(lsmul ℝ ℝ).flip, μ] (molBump k).normed μ

/-- `mollify` written as `ρ_k ⋆ f`. -/
theorem mollify_eq (k : ℕ) (f : E → F) :
    mollify μ k f = (molBump k).normed μ ⋆[lsmul ℝ ℝ, μ] f :=
  convolution_flip _

/-- For `f ∈ L_p`, `mollify` agrees a.e. with Tau Ceti's `normedBumpLp`. -/
theorem mollify_ae_eq [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (k : ℕ)
    {f : E → F}
    (hf : MemLp f p μ) :
    mollify μ k f =ᵐ[μ] normedBumpLp hp (molBump k) μ (hf.toLp f) := by
  rw [mollify_eq]
  exact (normedBumpLp_ae_eq_convolution hp (molBump k) hf).symm

/-- Mollification maps `L_p` to `L_p`, `1 ≤ p < ∞`. -/
theorem memLp_mollify [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (k : ℕ)
    {f : E → F} (hf : MemLp f p μ) : MemLp (mollify μ k f) p μ :=
  (Lp.memLp _).ae_eq (mollify_ae_eq μ hp k hf).symm

/-- The mollifications of `f ∈ L_p` converge to `f` in `L_p`, `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_mollify_sub [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : E → F} (hf : MemLp f p μ) :
    Tendsto (fun k => eLpNorm (mollify μ k f - f) p μ) atTop (𝓝 0) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
    (tendsto_normedBumpLp (F := F) (mu := μ) hp tendsto_molBump_rOut (hf.toLp f))
  refine h.congr fun k => eLpNorm_congr_ae ?_
  filter_upwards [mollify_ae_eq μ hp k hf, hf.coeFn_toLp] with x h1 h2
  simp only [Pi.sub_apply, h1, h2]

/-- The mollification of a locally integrable function is continuous. -/
theorem continuous_mollify (k : ℕ) {f : E → F} (hf : LocallyIntegrable f μ) :
    Continuous (mollify μ k f) :=
  (molBump k).hasCompactSupport_normed.continuous_convolution_right _ hf
    (molBump k).continuous_normed

/-- On the whole space, mollification turns the weak derivative in the direction `v` into a
classical directional derivative. -/
theorem hasLineDerivAt_mollify (k : ℕ) {Ω : TopologicalSpace.Opens E} (hΩ : (Ω : Set E) = univ)
    {f f' : E → F} {v : E} (h : HasWeakLineDerivOn μ Ω f f' v) (hf : LocallyIntegrable f μ)
    (x : E) : HasLineDerivAt ℝ (mollify μ k f) (mollify μ k f' x) x v :=
  h.hasLineDerivAt_convolution_right hf _ (molBump k).contDiff_normed
    (molBump k).hasCompactSupport_normed x (fun y _ => by
      rw [← SetLike.mem_coe, hΩ]; exact mem_univ _)

/-- The mollification of `f ∈ L_p`, `1 ≤ p`, is bounded (Hölder's inequality). -/
theorem exists_bound_mollify [CompleteSpace F] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (k : ℕ) {f : E → F}
    (hf : MemLp f p μ) :
    ∃ C : ℝ, ∀ x, ‖mollify μ k f x‖ ≤ C := by
  set ρ := (molBump (E := E) k).normed μ
  set q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hq : ENNReal.HolderTriple q p 1 := ⟨by
    rw [inv_inv, inv_one, tsub_add_cancel_of_le (ENNReal.inv_le_one.2 hp1)]⟩
  have hρq : eLpNorm ρ q μ ≠ ∞ :=
    ((molBump (E := E) k).continuous_normed.memLp_of_hasCompactSupport
      (molBump (E := E) k).hasCompactSupport_normed).eLpNorm_ne_top
  refine ⟨(eLpNorm ρ q μ * eLpNorm f p μ).toReal, fun x => ?_⟩
  have hmp : MeasurePreserving (fun y => x - y) μ μ := Measure.measurePreserving_sub_left μ x
  have hfx : AEStronglyMeasurable (fun y => f (x - y)) μ :=
    hf.aestronglyMeasurable.comp_measurePreserving hmp
  have hρm : AEStronglyMeasurable ρ μ :=
    (molBump (E := E) k).continuous_normed.aestronglyMeasurable
  have hprod : AEStronglyMeasurable (ρ • fun y => f (x - y)) μ := hρm.smul hfx
  have hH := eLpNorm_smul_le_mul_eLpNorm (r := 1) hρm hfx (hpqr := hq)
  have hcomp : eLpNorm (fun y => f (x - y)) p μ = eLpNorm f p μ :=
    eLpNorm_comp_measurePreserving (g := f) (f := fun y => x - y) hf.aestronglyMeasurable hmp
  rw [hcomp] at hH
  rw [mollify_eq, convolution_def]
  calc ‖∫ y, (lsmul ℝ ℝ) (ρ y) (f (x - y)) ∂μ‖
      ≤ ∫ y, ‖(ρ • fun y => f (x - y)) y‖ ∂μ := norm_integral_le_integral_norm _
    _ = (eLpNorm (ρ • fun y => f (x - y)) 1 μ).toReal := by
        rw [integral_norm_eq_lintegral_eNorm hprod, eLpNorm_one_eq_lintegral_eNorm hprod]
    _ ≤ _ := ENNReal.toReal_mono (ENNReal.mul_ne_top hρq hf.eLpNorm_ne_top) hH

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end

end
