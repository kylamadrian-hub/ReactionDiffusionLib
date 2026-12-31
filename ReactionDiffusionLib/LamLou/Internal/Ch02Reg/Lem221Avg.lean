/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225Main
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import ReactionDiffusionLib.LamLou.Ch01.Thm1_3_6
import ReactionDiffusionLib.LamLou.Ch02.Rem2_2_6
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.TimeAverage
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.NeumannBounds
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux
import ReactionDiffusionLib.LamLou.Internal.Comparison.Basic

/-!
# Lam–Lou, Lemma 2.2.1: the equality case of the upper bound (internal)

Lam–Lou, Lemma 2.2.1 (p. 37), "only if" direction for `λ₁ = −(1/|Ω|) ∫_Ω ĉ`. Since
`λ₁ ≤ μ₁ ≤ −(1/|Ω|) ∫_Ω ĉ` (Lemma 2.2.5, Remark 2.2.6), equality forces `λ₁ = μ₁` and
`μ₁ = −(1/|Ω|) ∫_Ω ĉ`.

* `μ₁ = −(1/|Ω|) ∫_Ω ĉ` forces `ĉ ≡ −μ₁` (`eq_neg_of_mu_eq_avg`): by (1.55)
  (`ParamDependence.measureReal_mul_eq_of_neumann_eigen`), `∫_Ω |∇ψ₁|²/ψ₁² = 0`, so `∇ψ₁ = 0`
  a.e.; Green's identity then gives `∫_Ω g Δψ₁ = 0` for every test function `g`, so
  `(ĉ + μ₁) ψ₁ = −d Δψ₁` vanishes a.e., hence everywhere in `Ω` (continuity).
* `λ₁ = μ₁` gives `c − ĉ` independent of `x` (equality case of Lemma 2.2.5, `lem_2_2_5`).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter TauCeti.PDE
open scoped NNReal ENNReal ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Equality in `μ₁ ≤ −(1/|Ω|) ∫_Ω ĉ`** (Proposition 1.3.19, (1.55)): the potential is the
constant `−μ₁` on `Ω`. -/
theorem eq_neg_of_mu_eq_avg {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {ĉ : E → ℝ}
    (hcc : ContinuousOn ĉ (closure Ω)) {d μ : ℝ} (hd : 0 < d)
    (hμ : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 ĉ
      (fun x => -inwardUnitNormal Ω x) 0 μ)
    (heq : μ = -⨍ x in Ω, ĉ x) : ∀ x ∈ Ω, ĉ x = -μ := by
  obtain ⟨φ, Dφ, D2φ, hφc, hpos, hW, hDc, hL, hB⟩ :=
    ParamDependence.exists_neumann_eigenData hμ
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hG := ParamDependence.neumannGreen_of_isSmoothConnectedDomain hΩ
  have hcb : Bornology.IsBounded (ĉ '' Ω) :=
    (hΩb.isCompact_closure.image_of_continuousOn hcc).isBounded.subset
      (image_mono subset_closure)
  have h55 := ParamDependence.measureReal_mul_eq_of_neumann_eigen hΩo hΩb hφc hpos hW hDc hL
    hB (hcc.mono subset_closure) hcb hG
  have hv : 0 < volume.real Ω := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hΩo.measure_pos volume hΩ.nonempty).ne' hΩb.measure_lt_top.ne
  have hμ' : volume.real Ω * μ = -∫ x in Ω, ĉ x := by
    rw [heq, setAverage_eq, smul_eq_mul]
    field_simp
  set S : E → ℝ := fun x => ∑ i, (Dφ i x) ^ 2 * (φ x)⁻¹ ^ 2 with hSdef
  have hS0 : ∫ x in Ω, S x = 0 := by
    have : d * ∫ x in Ω, S x = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hd.ne'
  have hSc : ContinuousOn S (closure Ω) :=
    continuousOn_finsetSum _ fun i _ =>
      ((hDc i).pow 2).mul ((hφc.inv₀ fun x hx => (hpos x hx).ne').pow 2)
  have hSi : IntegrableOn S Ω := ParamDependence.integrableOn_of_continuousOn_closure hΩb hSc
  have hSae : S =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x => Finset.sum_nonneg fun i _ => by positivity) hSi).1 hS0
  have hD0 : ∀ᵐ x ∂(volume.restrict Ω), ∀ i, Dφ i x = 0 := by
    filter_upwards [hSae, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ i
    have hne := (hpos x (subset_closure hxΩ)).ne'
    have hsum : ∑ i, (Dφ i x) ^ 2 * (φ x)⁻¹ ^ 2 = 0 := hx
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 hsum i
      (Finset.mem_univ _)
    simpa [hne] using this
  set F : E → ℝ := fun x => (ĉ x + μ) * φ x with hFdef
  have hFc : ContinuousOn F Ω :=
    ((hcc.mono subset_closure).add continuousOn_const).mul (hφc.mono subset_closure)
  have hF : ∀ᵐ x ∂volume, x ∈ Ω → F x = 0 := by
    refine hΩo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hFc.locallyIntegrableOn hΩo.measurableSet) fun g hg hgc hgs => ?_
    have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
    have hgW : ∀ q : ℝ≥0∞, 1 < q → q < (⊤ : ℝ≥0∞) → GilbargTrudinger.HasW2pWeakDerivs Ω q g
        (Comparison.classD g) (Comparison.classD2 g) := fun q hq _ =>
      Comparison.hasW2pWeakDerivs_of_contDiff hΩb hq.le hg2
    have hDgc : ∀ i, ContinuousOn (Comparison.classD g i) (closure Ω) := fun i =>
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
    have hgr := hG φ g Dφ (Comparison.classD g) D2φ (Comparison.classD2 g) hW hφc hDc hB hgW
      hg.continuous.continuousOn hDgc
    have hr : ∫ x in Ω, ∑ i, Comparison.classD g i x * Dφ i x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hD0] with x hx
      simp [hx]
    have hsupp : ∫ x, g x • F x = ∫ x in Ω, g x * F x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      · rfl
      · intro x hx
        simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hgs h))]
    have hae : ∀ᵐ x ∂(volume.restrict Ω),
        g x * F x = -d * (g x * ∑ i, D2φ i i x) := by
      filter_upwards [hL] with x hx
      simp only [hFdef]
      linear_combination (-(g x)) * hx
    rw [hsupp, integral_congr_ae hae, integral_const_mul, hgr, hr]
    simp
  have hFz : EqOn F (fun _ => 0) Ω := by
    have hae : F =ᵐ[volume.restrict Ω] fun _ => 0 := by
      rw [EventuallyEq, ae_restrict_iff' hΩo.measurableSet]
      exact hF
    exact Measure.eqOn_open_of_ae_eq hae hΩo hFc continuousOn_const
  intro x hx
  have h1 : (ĉ x + μ) * φ x = 0 := hFz hx
  have h2 := (mul_eq_zero.1 h1).resolve_right (hpos x (subset_closure hx)).ne'
  linarith

/-- **Lemma 2.2.1, equality in the upper bound, "only if"**: `λ₁ = −(1/|Ω|) ∫_Ω ∫_0^1 c`
forces `c(x, t) = c(y, t)` for `x, y ∈ Ω`. -/
theorem lem_2_2_1_avg_only_if {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d)
    {lam1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam1)
    (heq : lam1 = -(⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t))) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ, c (x, t) = c (y, t) := by
  obtain ⟨K, hK⟩ := hc
  have hĉc : ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (closure Ω) :=
    (Ch02Qual.holderOnWith_timeAvg hα hK).continuousOn hα
  obtain ⟨Ln, hLn⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  obtain ⟨μ, hμ⟩ := lamlou_thm_1_3_6 ⟨hΩ, continuousOn_const, continuousOn_const, hĉc,
    SmallDiffusion.ell_smul_one hd, SmallDiffusion.inner_normal_pos hΩ, fun _ _ => le_rfl⟩
    ⟨Ln, hLn⟩ ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
  have h5 := lem_2_2_5 hΩ hα ⟨K, hK⟩ hcper hd hlam1 hμ
  have h6 := lamlou_rem_2_2_6 hΩ hα hα1 ⟨K, hK⟩ hcper hd hμ
  have hlm : lam1 = μ := le_antisymm h5.1 (by linarith)
  have hconst := eq_neg_of_mu_eq_avg hΩ hĉc hd hμ (by linarith)
  intro x hx y hy t
  have h := h5.2.mp hlm x hx y hy t
  have hx' : (∫ s in (0 : ℝ)..1, c (x, s)) = -μ := hconst x hx
  have hy' : (∫ s in (0 : ℝ)..1, c (y, s)) = -μ := hconst y hy
  rw [hx', hy'] at h
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
