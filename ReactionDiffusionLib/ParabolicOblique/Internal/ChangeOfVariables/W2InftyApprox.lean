/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.W2InftyMul
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.SmoothApprox

/-!
# Compactly supported `W^{2,∞}`-type functions belong to `W^{1,2}_p(Ω)`

Tool for the change of variables in `W^{1,2}_p` (Lemma T of the boundary-straightening argument).
Let `g` be a real function on `ℝ × ℝ^d`, continuous and vanishing outside a ball, Lipschitz along
the time axis and along each space axis with line derivatives `g_t`, `g_i` almost everywhere, such
that each `g_i` is continuous and Lipschitz along each space axis with line derivative `g_{ij}`
almost everywhere (all bounded, measurable, vanishing outside the ball). Then for **every** set `Ω`
and `1 ≤ p < ∞`, `g ∈ W^{1,2}_p(Ω)` with Sobolev derivatives `∂_t g = g_t`, `D_i g = g_i`,
`D_j D_i g = g_{ij}` (`isW12pSobolev_of_lineLip`).

Proof: the mollifications `ρ_n ⋆ g` are `C^∞` with bounded derivatives, hence in `C^{1,2}(Ω̄)`;
their derivatives are `ρ_n ⋆ g_t`, `ρ_n ⋆ g_i`, `ρ_n ⋆ g_{ij}` (`fderiv_lipApprox_dir`: no
integration by parts), which converge almost everywhere (Lebesgue differentiation) with uniform
bounds and supports in a fixed ball, hence in `L_p`.

No condition on `Ω` is needed because `g` is given on all of `ℝ^{d+1}`: this is what makes
the lemma usable for compositions `φ ∘ Ψ` with `φ ∈ C_c^∞(ℝ^{d+1})` and `Ψ` of class `C^{1,1}`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal Convolution

variable {d : ℕ}

/-- A bounded continuous real function on `ℝ^{d+1}` is in the component class of
`C^{1,2}(Ω̄)`. -/
theorem isBddContExtendsToClosure_ofReal (Ω : Set (ℝ × (Fin d → ℝ)))
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hc : Continuous φ) {B : ℝ} (hB : ∀ z, |φ z| ≤ B) :
    IsBddContExtendsToClosure Ω (fun z => (φ z : ℂ)) :=
  ⟨⟨B, fun z _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hB z⟩,
    (Complex.continuous_ofReal.comp hc).continuousOn, fun z => (φ z : ℂ),
    (Complex.continuous_ofReal.comp hc).continuousOn, fun _ _ => rfl⟩

/-- A `C²` function with bounded derivatives is a `C^{1,2}(Ω̄)`-witness on every `Ω`. -/
theorem isC12BarWitness_ofReal (Ω : Set (ℝ × (Fin d → ℝ))) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : IsC2Bdd φ) :
    IsC12BarWitness Ω (fun z => (φ z : ℂ)) (fun z => (dT φ z : ℂ)) (fun i z => (dX φ i z : ℂ))
      (fun i j z => (dXX φ i j z : ℂ)) := by
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by norm_num)
  have hdx : ∀ i, Differentiable ℝ (dX φ i) := fun i =>
    (hφ.differentiable_dX i).differentiable (by norm_num)
  have hct := hφ.continuous_dT
  have hcxx := hφ.continuous_dXX
  obtain ⟨-, ⟨C0, h0⟩, ⟨Ct, ht⟩, hx, hxx⟩ := hφ
  refine ⟨fun z _ => hasDerivAt_time_of_diff hd z, fun i z _ => hasDerivAt_space_of_diff hd z i,
    fun i j z _ => hasDerivAt_space_of_diff (hdx i) z j,
    isBddContExtendsToClosure_ofReal Ω hd.continuous h0,
    isBddContExtendsToClosure_ofReal Ω hct ht, fun i => ?_, fun i j => ?_⟩
  · obtain ⟨C, hC⟩ := hx i
    exact isBddContExtendsToClosure_ofReal Ω (hdx i).continuous hC
  · obtain ⟨C, hC⟩ := hxx i j
    exact isBddContExtendsToClosure_ofReal Ω (hcxx i j) hC

/-- A bounded real function vanishing outside a ball is in `L_p(Ω)`. -/
theorem memLp_ofReal_of_ball {Ω : Set (ℝ × (Fin d → ℝ))} {p : ℝ≥0∞}
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hm : AEStronglyMeasurable φ volume) {B R : ℝ}
    (hB : ∀ z, |φ z| ≤ B) (hR : ∀ z, R < ‖z‖ → φ z = 0) :
    MemLp (fun z => (φ z : ℂ)) p (volume.restrict Ω) := by
  have := isAddHaarMeasure_volume_prod (d := d)
  set S := closedBall (0 : ℝ × (Fin d → ℝ)) R
  have hS : MemLp (S.indicator fun _ => (B : ℂ)) p volume :=
    memLp_indicator_const p measurableSet_closedBall.nullMeasurableSet (B : ℂ)
      (Or.inr (measure_closedBall_lt_top).ne)
  refine (hS.of_le (Complex.continuous_ofReal.comp_aestronglyMeasurable hm)
    (Eventually.of_forall fun z => ?_)).restrict Ω
  by_cases hz : z ∈ S
  · simp only [Complex.norm_real, Real.norm_eq_abs, indicator_of_mem hz]
    exact (hB z).trans (le_abs_self B)
  · rw [mem_closedBall, dist_zero_right, not_le] at hz
    simp [hR z hz]

/-- `ρ_n ⋆ G → G` in `L_p(Ω)` for `G` bounded, measurable, vanishing outside a ball. -/
theorem tendsto_eLpNorm_conv_sub {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (Ω : Set (ℝ × (Fin d → ℝ))) {G : ℝ × (Fin d → ℝ) → ℝ} (hG : Measurable G) {B R : ℝ}
    (hGB : ∀ z, |G z| ≤ B) (hGR : ∀ z, R < ‖z‖ → G z = 0) :
    Tendsto (fun n => eLpNorm (fun z =>
      (((approxBump n).normed volume ⋆[lsmul ℝ ℝ, volume] G) z : ℂ) - (G z : ℂ)) p
        (volume.restrict Ω)) atTop (𝓝 0) := by
  have := isAddHaarMeasure_volume_prod (d := d)
  have h := tendsto_eLpNorm_of_ball hp0 hp
    (c := fun n z => ((approxBump n).normed volume ⋆[lsmul ℝ ℝ, volume] G) z - G z)
    (B := B + B) (R := R + 2)
    (fun n => ((approxBump n).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
      (approxBump n).continuous_normed
      ((memLp_top_of_bound hG.aestronglyMeasurable B
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hGB z))
        |>.locallyIntegrable le_top)).aestronglyMeasurable.sub hG.aestronglyMeasurable)
    (fun n z => (abs_sub _ _).trans (add_le_add (abs_conv_le hGB n z) (hGB z)))
    (fun n z hz => by rw [conv_eq_zero_of_far hGR n hz, hGR z (by linarith), sub_self])
    (by
      filter_upwards [ae_tendsto_conv hG hGB] with z hz
      simpa using hz.sub_const (G z))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => ?_
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (le_of_eq ?_)
  congr 1
  funext z
  push_cast
  rfl

/-- **Compactly supported `W^{2,∞}`-type functions are in `W^{1,2}_p(Ω)`**, for every `Ω`
and `1 ≤ p < ∞`. The hypotheses are on all of `ℝ^{d+1}`: `g` continuous, `g`, `g_i`
Lipschitz along the axes (constant `B`) with a.e. line derivatives `g_t`, `g_i`, `g_{ij}`
(`g_{ij}` = derivative of `g_i` along `e_j`), all bounded by `B`, measurable, and vanishing
outside the ball of radius `R`. -/
theorem isW12pSobolev_of_lineLip {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (Ω : Set (ℝ × (Fin d → ℝ))) {g gt : ℝ × (Fin d → ℝ) → ℝ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℝ} {gxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {B R : ℝ} (hB : 0 ≤ B) (hg : Continuous g) (hgx : ∀ i, Continuous (gx i))
    (hgt : Measurable gt) (hgxx : ∀ i j, Measurable (gxx i j))
    (hgB : ∀ z, |g z| ≤ B) (hgtB : ∀ z, |gt z| ≤ B) (hgxB : ∀ i z, |gx i z| ≤ B)
    (hgxxB : ∀ i j z, |gxx i j z| ≤ B)
    (hgR : ∀ z, R < ‖z‖ → g z = 0) (hgtR : ∀ z, R < ‖z‖ → gt z = 0)
    (hgxR : ∀ i z, R < ‖z‖ → gx i z = 0) (hgxxR : ∀ i j z, R < ‖z‖ → gxx i j z = 0)
    (hlt : ∀ z (h h' : ℝ), |g (z + h • dirT) - g (z + h' • dirT)| ≤ B * |h - h'|)
    (hdt : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => g (z + h • dirT)) (gt z) 0)
    (hlx : ∀ i z (h h' : ℝ), |g (z + h • dirX i) - g (z + h' • dirX i)| ≤ B * |h - h'|)
    (hdx : ∀ i, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => g (z + h • dirX i)) (gx i z) 0)
    (hlxx : ∀ i j z (h h' : ℝ),
      |gx i (z + h • dirX j) - gx i (z + h' • dirX j)| ≤ B * |h - h'|)
    (hdxx : ∀ i j, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => gx i (z + h • dirX j)) (gxx i j z) 0) :
    IsW12pSobolev p Ω (fun z => (g z : ℂ)) (fun z => (gt z : ℂ)) (fun i z => (gx i z : ℂ))
      (fun i j z => (gxx i j z : ℂ)) := by
  have := isAddHaarMeasure_volume_prod (d := d)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hdT : ∀ n z, dT (lipApprox g n) z =
      ((approxBump n).normed volume ⋆[lsmul ℝ ℝ, volume] gt) z := fun n z =>
    fderiv_lipApprox_dir hg hgt dirT hB hlt hdt n z
  have hdX : ∀ n i, dX (lipApprox g n) i = lipApprox (gx i) n := fun n i => funext fun z =>
    fderiv_lipApprox_dir hg (hgx i).measurable (dirX i) hB (hlx i) (hdx i) n z
  have hdXX : ∀ n i j z, dXX (lipApprox g n) i j z =
      ((approxBump n).normed volume ⋆[lsmul ℝ ℝ, volume] gxx i j) z := by
    intro n i j z
    rw [dXX, hdX n i]
    exact fderiv_lipApprox_dir (hgx i) (hgxx i j) (dirX j) hB (hlxx i j) (hdxx i j) n z
  have hC2 : ∀ n, IsC2Bdd (lipApprox g n) := fun n =>
    ⟨(contDiff_lipApprox hg n).of_le (by simp), ⟨B, abs_lipApprox_le hgB n⟩,
      ⟨B, fun z => by rw [hdT]; exact abs_conv_le hgtB n z⟩,
      fun i => ⟨B, fun z => by rw [hdX]; exact abs_lipApprox_le (hgxB i) n z⟩,
      fun i j => ⟨B, fun z => by rw [hdXX]; exact abs_conv_le (hgxxB i j) n z⟩⟩
  refine ⟨memLp_ofReal_of_ball hg.aestronglyMeasurable hgB hgR,
    memLp_ofReal_of_ball hgt.aestronglyMeasurable hgtB hgtR,
    fun i => memLp_ofReal_of_ball (hgx i).aestronglyMeasurable (hgxB i) (hgxR i),
    fun i j => memLp_ofReal_of_ball (hgxx i j).aestronglyMeasurable (hgxxB i j) (hgxxR i j),
    fun n z => (lipApprox g n z : ℂ), fun n z => (dT (lipApprox g n) z : ℂ),
    fun n i z => (dX (lipApprox g n) i z : ℂ), fun n i j z => (dXX (lipApprox g n) i j z : ℂ),
    fun n => isC12BarWitness_ofReal Ω (hC2 n), fun n => ?_, ?_, ?_, fun i => ?_, fun i j => ?_⟩
  · refine ⟨memLp_ofReal_of_ball (contDiff_lipApprox hg n).continuous.aestronglyMeasurable
      (abs_lipApprox_le hgB n) (fun z hz => conv_eq_zero_of_far hgR n hz), ?_, fun i => ?_,
      fun i j => ?_⟩
    · exact memLp_ofReal_of_ball (hC2 n).continuous_dT.aestronglyMeasurable
        (fun z => by rw [hdT]; exact abs_conv_le hgtB n z)
        (fun z hz => by rw [hdT]; exact conv_eq_zero_of_far hgtR n hz)
    · exact memLp_ofReal_of_ball ((hC2 n).differentiable_dX i).continuous.aestronglyMeasurable
        (fun z => by rw [hdX]; exact abs_lipApprox_le (hgxB i) n z)
        (fun z hz => by rw [hdX]; exact conv_eq_zero_of_far (hgxR i) n hz)
    · exact memLp_ofReal_of_ball ((hC2 n).continuous_dXX i j).aestronglyMeasurable
        (fun z => by rw [hdXX]; exact abs_conv_le (hgxxB i j) n z)
        (fun z hz => by rw [hdXX]; exact conv_eq_zero_of_far (hgxxR i j) n hz)
  · exact tendsto_eLpNorm_conv_sub hp0 hp Ω hg.measurable hgB hgR
  · refine (tendsto_eLpNorm_conv_sub hp0 hp Ω hgt hgtB hgtR).congr fun n => ?_
    congr 1
    funext z
    simp only [Pi.sub_apply, hdT]
  · refine (tendsto_eLpNorm_conv_sub hp0 hp Ω (hgx i).measurable (hgxB i) (hgxR i)).congr
      fun n => ?_
    congr 1
    funext z
    simp only [Pi.sub_apply, hdX]
    rfl
  · refine (tendsto_eLpNorm_conv_sub hp0 hp Ω (hgxx i j) (hgxxB i j) (hgxxR i j)).congr
      fun n => ?_
    congr 1
    funext z
    simp only [Pi.sub_apply, hdXX]

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
