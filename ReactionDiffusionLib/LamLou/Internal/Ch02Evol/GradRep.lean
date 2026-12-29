/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderSeminormOn
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import ReactionDiffusionLib.ParabolicEmbedding.Defs.ParabolicDist
import ReactionDiffusionLib.ParabolicEmbedding.Internal.WeightedHolder.Partials
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.KrylovToGT
import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuous spatial gradient up to the boundary (internal)

The parabolic Sobolev embedding (`q > N + 2`) gives a gradient `G` of the continuous
representative `U` on `Ω × (0, T]` with a finite parabolic Hölder seminorm. Here: such `G` is
uniformly continuous, extends continuously to `Ω̄ × [0, T]`, and the real part of `U(·, t)` is
Fréchet differentiable on `Ω` with derivative `Σᵢ Re Gᵢ · eᵢ*` (`exists_grad_rep`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.uniformContinuousOn_of_holderSeminormOn`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.exists_continuousOn_closure_of_uniform`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.exists_grad_rep`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal NNReal

variable {N : ℕ}

/-- Pointwise bound from a finite parabolic Hölder seminorm. -/
theorem norm_sub_le_of_holderSeminormOn {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {G : EuclideanSpace ℝ (Fin N) × ℝ → ℂ} {α : ℝ} {B : ℝ≥0∞} (hB : B ≠ ∞)
    (h : holderSeminormOn α Q G ≤ B) {X Y : EuclideanSpace ℝ (Fin N) × ℝ} (hX : X ∈ Q)
    (hY : Y ∈ Q) (hXY : X ≠ Y) : ‖G X - G Y‖ ≤ B.toReal * parabolicDist X Y ^ α := by
  have hpd : 0 < parabolicDist X Y := by
    unfold parabolicDist
    by_cases h1 : X.1 = Y.1
    · have h2 : X.2 ≠ Y.2 := fun h2 => hXY (Prod.ext h1 h2)
      exact lt_max_of_lt_right (Real.sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 h2)))
    · exact lt_max_of_lt_left (norm_pos_iff.2 (sub_ne_zero.2 h1))
  have hd : 0 < parabolicDist X Y ^ α := Real.rpow_pos_of_pos hpd α
  have h1 : ENNReal.ofReal (‖G X - G Y‖ / parabolicDist X Y ^ α) ≤ B := by
    refine le_trans ?_ h
    unfold holderSeminormOn
    exact le_iSup₂_of_le X hX (le_iSup₂_of_le Y hY (le_iSup_of_le hXY le_rfl))
  rw [ENNReal.ofReal_le_iff_le_toReal hB, div_le_iff₀ hd] at h1
  exact h1

/-- A finite parabolic Hölder seminorm (`α > 0`) gives uniform continuity. -/
theorem uniformContinuousOn_of_holderSeminormOn {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {G : EuclideanSpace ℝ (Fin N) × ℝ → ℂ} {α : ℝ} (hα : 0 < α) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (h : holderSeminormOn α Q G ≤ B) : UniformContinuousOn G Q := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  set M := B.toReal
  have hcont : Tendsto (fun r : ℝ => M * r ^ α) (𝓝 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => M * r ^ α :=
      continuous_const.mul (Real.continuous_rpow_const hα.le)
    simpa [Real.zero_rpow hα.ne'] using this.tendsto 0
  obtain ⟨η, hη, hηε⟩ := Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 hcont ε hε)
  refine ⟨min η (η ^ 2), lt_min hη (by positivity), fun X hX Y hY hXY => ?_⟩
  rcases eq_or_ne X Y with rfl | hne
  · simpa using hε
  have hb := norm_sub_le_of_holderSeminormOn hB h hX hY hne
  have hpd : parabolicDist X Y < η := by
    unfold parabolicDist
    have h1 : ‖X.1 - Y.1‖ ≤ dist X Y := by
      rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
    have h2 : |X.2 - Y.2| ≤ dist X Y := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    refine max_lt (by linarith [min_le_left η (η ^ 2)]) ?_
    rw [Real.sqrt_lt' hη]
    linarith [min_le_right η (η ^ 2)]
  have hpd0 : 0 ≤ parabolicDist X Y := le_max_of_le_left (norm_nonneg _)
  have h3 := hηε (y := parabolicDist X Y) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hpd0])
  rw [Real.dist_eq, sub_zero] at h3
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hb (lt_of_le_of_lt (le_abs_self _) h3)

/-- A function uniformly continuous on `S` extends continuously to `closure S`. -/
theorem exists_continuousOn_closure_of_uniform {X : Type*} [MetricSpace X] {S : Set X}
    {f : X → ℂ} (hU : UniformContinuousOn f S) :
    ∃ g : X → ℂ, ContinuousOn g (closure S) ∧ EqOn g f S := by
  have hlim : ∀ x ∈ closure S, ∃ y, Tendsto f (𝓝[S] x) (𝓝 y) := fun x hx => by
    have hne := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hc : Cauchy (𝓝[S] x) := (cauchy_nhds (a := x)).mono' hne nhdsWithin_le_nhds
    exact cauchy_map_iff_exists_tendsto.1 (hc.map_of_le hU inf_le_right)
  refine ⟨extendFrom S f, continuousOn_extendFrom subset_rfl hlim, fun x hx => ?_⟩
  exact extendFrom_eq (subset_closure hx) (hU.continuousOn x hx)

/-- **Continuous real gradient up to the boundary.** `U(·, t)` has partial derivatives `G i` on
`Ω × (0, T]` with finite parabolic Hölder seminorms: then there are `g i` continuous on
`Ω̄ × [0, T]`, equal to `Re G i` on `Ω × (0, T]`, and `Re U(·, t)` has the Fréchet derivative
`Σᵢ g i · eᵢ*` at every point of `Ω × (0, T]`. -/
theorem exists_grad_rep {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {T : ℝ}
    (hT : 0 < T) {α : ℝ} (hα : 0 < α) {B : ℝ≥0∞} (hB : B ≠ ∞)
    {U : EuclideanSpace ℝ (Fin N) × ℝ → ℂ} {G : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℂ}
    (hGd : ∀ i, ∀ X ∈ Ω ×ˢ Ioc 0 T,
      HasDerivAt (fun s : ℝ => U (X.1 + s • EuclideanSpace.single i 1, X.2)) (G i X) 0)
    (hGh : ∀ i, holderSeminormOn α (Ω ×ˢ Ioc 0 T) (G i) ≤ B) :
    ∃ g : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      (∀ i, ContinuousOn (g i) (closure Ω ×ˢ Icc 0 T)) ∧
      (∀ i, ∀ X ∈ Ω ×ˢ Ioc 0 T, g i X = (G i X).re) ∧
      ∀ X ∈ Ω ×ˢ Ioc 0 T, HasFDerivAt (fun y => (U (y, X.2)).re)
        (∑ i, g i X • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) X.1 := by
  choose Gx hGxc hGxe using fun i =>
    exists_continuousOn_closure_of_uniform (uniformContinuousOn_of_holderSeminormOn hα hB (hGh i))
  rw [closure_prod_eq, closure_Ioc hT.ne] at hGxc
  refine ⟨fun i X => (Gx i X).re, fun i => Complex.continuous_re.comp_continuousOn (hGxc i),
    fun i X hX => by simp only [hGxe i hX], fun X hX => ?_⟩
  have hcl : ∀ y ∈ Ω, (y, X.2) ∈ closure Ω ×ˢ Icc 0 T := fun y hy =>
    ⟨subset_closure hy, Ioc_subset_Icc_self hX.2⟩
  have h := WeightedHolder.hasFDerivAt_of_continuousOn_partials (f := fun y => (U (y, X.2)).re)
    (g := fun i y => (Gx i (y, X.2)).re) hΩ (fun i y hy => ?_) (fun i => ?_) hX.1
  · exact h
  · rw [hGxe i (show (y, X.2) ∈ Ω ×ˢ Ioc 0 T from ⟨hy, hX.2⟩)]
    exact PrincipalEigen.hasDerivAt_re_line (v := fun y => U (y, X.2)) (hGd i (y, X.2) ⟨hy, hX.2⟩)
  · exact Complex.continuous_re.comp_continuousOn ((hGxc i).comp
      (continuous_id.prodMk continuous_const).continuousOn hcl)

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end
