/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.Drift1DSign

/-!
# Strict monotonicity of `μ_1` in the drift (towards Lam–Lou, Lemma 1.3.20)

Lam–Lou, Lemma 1.3.20 (p. 27): for the principal eigenvalue `μ_1` of
`dψ'' + αψ' + cψ + μ_1 ψ = 0` in `(0, L)`, `ψ'(0) = ψ'(L) = 0`, with `c(x)` nonconstant and
nonincreasing, one has `∂μ_1/∂α > 0` for `α ∈ ℝ`. This file proves, in the encoding of
`lamlou_lem_1_3_20`, that `μ_1` is strictly increasing in `α`: by `cross_identity`,
`(μ_1(α') − μ_1(α)) ∫ W v ψ = −(α' − α) ∫ W v ψ'` with `W, v, ψ > 0` and `ψ' < 0`
(`drift_eigen_deriv_neg`, Lemma 8.3.6). The derivative `∂μ_1/∂α` itself (and its positivity,
`−∫ e^{αx/d} ψψ' / ∫ e^{αx/d} ψ² > 0`) still needs the continuity of the normalized eigenfunction
in `α`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.strictMono_mu1`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.ParamDependence

open MeasureTheory Filter Set Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger

/-- **`μ_1` is strictly increasing in the drift** (Lemma 1.3.20's setting and hypotheses). -/
theorem strictMono_mu1 {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : Ω = {x | 0 < x 0 ∧ x 0 < L})
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 L)) (hc_anti : AntitoneOn c (Set.Ioo 0 L))
    (hc_ne : ∃ x ∈ Set.Ioo 0 L, ∃ y ∈ Set.Ioo 0 L, c x ≠ c y)
    {μ1 : ℝ → ℝ}
    (hμ1 : ∀ α : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => α • EuclideanSpace.single 0 1) (fun x => c (x 0))
      (fun x => -inwardUnitNormal Ω x) 0 (μ1 α)) :
    StrictMono μ1 := by
  intro α α' hlt
  subst hΩ
  obtain ⟨hΩo, hΩb, hne⟩ := interval1_props hL
  have hG := neumannGreen_interval hL
  have hp : Continuous fun x : EuclideanSpace ℝ (Fin 1) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous
  have hmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
      {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} (Set.Icc 0 L) :=
    fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hcc := hc_cont.comp hp.continuousOn hmaps
  have hcb : Bornology.IsBounded ((fun x : EuclideanSpace ℝ (Fin 1) => c (x 0)) ''
      {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}) := by
    refine ((isCompact_Icc.image_of_continuousOn hc_cont).isBounded).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem c (hmaps hx)
  obtain ⟨ψ, Dψ, D2ψ, hψc, hψpos, hψW, hDψc, hψL, hψB⟩ := exists_drift_eigenData (hμ1 α)
  obtain ⟨v, Dv, D2v, hvc, hvpos, hvW, hDvc, hvL, hvB⟩ := exists_drift_eigenData (hμ1 α')
  have hneg := drift_eigen_deriv_neg hL hd hc_cont hc_anti hc_ne hψc hψpos hψW hDψc hψL hψB
  have hx := cross_identity hΩo hΩb hG hd hcc hcb hψc hψW hDψc hψL hψB hvc hvW hDvc hvL hvB
  set W : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => Real.exp (α' / d * x 0)
  have hx' : (μ1 α' - μ1 α) * ∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L},
      W x * v x * ψ x = -((α' - α) * ∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L},
        W x * v x * Dψ 0 x) := hx
  have hWcont : Continuous W := Real.continuous_exp.comp (continuous_const.mul hp)
  have iP : IntegrableOn (fun x => W x * v x * ψ x)
      {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} :=
    integrableOn_of_continuousOn_closure hΩb ((hWcont.continuousOn.mul hvc).mul hψc)
  have iB : IntegrableOn (fun x => -(W x * v x * Dψ 0 x))
      {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} :=
    integrableOn_of_continuousOn_closure hΩb ((hWcont.continuousOn.mul hvc).mul (hDψc 0)).neg
  have hpos1 : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}, 0 < W x * v x * ψ x :=
    fun x hx => mul_pos (mul_pos (Real.exp_pos _) (hvpos x (subset_closure hx)))
      (hψpos x (subset_closure hx))
  have hpos2 : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L},
      0 < -(W x * v x * Dψ 0 x) := fun x hx => by
    have := mul_pos (Real.exp_pos (α' / d * x 0)) (hvpos x (subset_closure hx))
    have := hneg x hx
    nlinarith
  have hP : 0 < ∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}, W x * v x * ψ x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx =>
        (hpos1 x hx).le)) iP]
    rw [inter_eq_right.2 fun x hx => (hpos1 x hx).ne']
    exact hΩo.measure_pos volume hne
  have hB : 0 < ∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L},
      -(W x * v x * Dψ 0 x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx =>
        (hpos2 x hx).le)) iB]
    rw [inter_eq_right.2 fun x hx => (hpos2 x hx).ne']
    exact hΩo.measure_pos volume hne
  rw [integral_neg] at hB
  have hda : 0 < α' - α := sub_pos.2 hlt
  have : 0 < (μ1 α' - μ1 α) * ∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L},
      W x * v x * ψ x := by
    rw [hx']
    nlinarith
  have := (pos_iff_pos_of_mul_pos this).2 hP
  linarith

end ReactionDiffusionLib.LamLou.Internal.ParamDependence

end
