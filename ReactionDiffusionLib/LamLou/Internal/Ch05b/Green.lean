/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p
import TauCeti.Analysis.Sobolev.Leibniz

/-!
# Green's identity with vanishing flux for a `C¹` multiplier

Copy of `ParamDependence.setIntegral_mul_flux_eq` and
`ParamDependence.integral_flux_eq_zero_of_definingFunction` with the hypothesis
`g ∈ W^{2,2}(Ω)` replaced by `g ∈ C¹(Ω)` with partial derivatives `Dg` (the original proofs use
the `W^{2,2}` hypothesis only to obtain exactly this). Used with `g = 1/θ`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.integral_flux_eq_zero_of_definingFunction_C1`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open MeasureTheory Filter Set Topology TauCeti ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal.ParamDependence
open scoped ENNReal

variable {N : ℕ}

variable {Ω : Set (EuclideanSpace ℝ (Fin N))} {ρ : EuclideanSpace ℝ (Fin N) → ℝ}

/-- **The weak identity** `∫_Ω χ (g Δu + ∇g · ∇u) = −∫_Ω g ∇u · ∇χ` for `χ ∈ C¹` with compact
support in `Ω`. -/
theorem setIntegral_mul_flux_eq_C1 (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u g : EuclideanSpace ℝ (Fin N) → ℝ} {Du Dg : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : HasW2pWeakDerivs Ω 2 u Du D2u) (hDuc : ∀ i, ContinuousOn (Du i) (closure Ω))
    (hgC : ContDiffOn ℝ 1 g Ω)
    (hgD : ∀ x ∈ Ω, ∀ i, fderiv ℝ g x (EuclideanSpace.single i 1) = Dg i x)
    (hgc : ContinuousOn g (closure Ω))
    (hDgc : ∀ i, ContinuousOn (Dg i) (closure Ω)) {χ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    ∫ x in Ω, χ x * (g x * ∑ i, D2u i i x + ∑ i, Dg i x * Du i x) =
      -∫ x in Ω, g x * ∑ i, Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1) := by
  set O : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N)) := ⟨Ω, hΩ⟩
  have hu' : HasW2pWeakDerivs (O : Set (EuclideanSpace ℝ (Fin N))) 2 u Du D2u := hu
  have hχΩ : ContinuousOn χ (closure Ω) := hχ.continuous.continuousOn
  have hdχ : ∀ i : Fin N, Continuous fun x => fderiv ℝ χ x (EuclideanSpace.single i 1) :=
    fun i => (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have key : ∀ i, ∫ x in Ω, χ x * (g x * D2u i i x + Dg i x * Du i x) =
      -∫ x in Ω, g x * Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1) := by
    intro i
    have H := (hasWeakLineDerivOn_D2u hu' i i).contDiffOn_smul_of_ne_zero hgC one_ne_zero
    have k := PrincipalEigen.setIntegral_mul_eq_neg_of_hasWeakLineDerivOn hΩ H hχ hc hs
    simp only [smul_eq_mul] at k
    rw [← k]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    simp only [hgD x hx i]
  have h2 : ∀ i, MemLp (D2u i i) 2 (volume.restrict Ω) := fun i => hu.2.2.2.1 i i
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hiL : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntegrableOn (fun x => χ x * (g x * D2u i i x + Dg i x * Du i x)) Ω := by
    intro i _
    have e1 : IntegrableOn (fun x => (χ x * g x) * D2u i i x) Ω :=
      (PrincipalEigen.memLp_mul_of_continuousOn hΩ hΩb (h2 i) (hχΩ.mul hgc)).integrable
        (by norm_num)
    have e2 : IntegrableOn (fun x => χ x * (Dg i x * Du i x)) Ω :=
      integrableOn_of_continuousOn_closure hΩb (hχΩ.mul ((hDgc i).mul (hDuc i)))
    refine (e1.add e2).congr_fun (fun x _ => ?_) hΩ.measurableSet
    simp only [Pi.add_apply]
    ring
  have hiR : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntegrableOn (fun x => g x * Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1)) Ω :=
    fun i _ => integrableOn_of_continuousOn_closure hΩb
      ((hgc.mul (hDuc i)).mul (hdχ i).continuousOn)
  have eL : ∫ x in Ω, χ x * (g x * ∑ i, D2u i i x + ∑ i, Dg i x * Du i x) =
      ∑ i, ∫ x in Ω, χ x * (g x * D2u i i x + Dg i x * Du i x) := by
    rw [← integral_finsetSum _ hiL]
    congr 1
    ext x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  have eR : ∫ x in Ω, g x * ∑ i, Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1) =
      ∑ i, ∫ x in Ω, g x * Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1) := by
    rw [← integral_finsetSum _ hiR]
    congr 1
    ext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [eL, eR, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => key i

/-- **Green's identity with vanishing boundary flux.** Let `ρ` be a `C²` defining function of the
bounded open set `Ω` (`ρ > 0` in `Ω`, `ρ ≤ 0` off `Ω`, `∇ρ ≠ 0` on `∂Ω`). If
`u ∈ W^{2,2}(Ω)` has a continuous gradient on `Ω̄` with `∇u · ∇ρ = 0` on `∂Ω`, and
`g ∈ W^{2,2}(Ω)` is continuous with continuous gradient on `Ω̄`, then
`∫_Ω (g Δu + ∇g · ∇u) = 0`. -/
theorem integral_flux_eq_zero_of_definingFunction_C1 (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hρ : ContDiff ℝ 2 ρ) (hin : ∀ x ∈ Ω, 0 < ρ x)
    (hout : ∀ x ∉ Ω, ρ x ≤ 0)
    (hgrad : ∀ x ∈ frontier Ω, 0 < ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2)
    {u g : EuclideanSpace ℝ (Fin N) → ℝ} {Du Dg : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : HasW2pWeakDerivs Ω 2 u Du D2u) (hDuc : ∀ i, ContinuousOn (Du i) (closure Ω))
    (hflux : ∀ x ∈ frontier Ω, ∑ i, Du i x * fderiv ℝ ρ x (EuclideanSpace.single i 1) = 0)
    (hgC : ContDiffOn ℝ 1 g Ω)
    (hgD : ∀ x ∈ Ω, ∀ i, fderiv ℝ g x (EuclideanSpace.single i 1) = Dg i x)
    (hgc : ContinuousOn g (closure Ω))
    (hDgc : ∀ i, ContinuousOn (Dg i) (closure Ω)) :
    ∫ x in Ω, (g x * ∑ i, D2u i i x + ∑ i, Dg i x * Du i x) = 0 := by
  set f : EuclideanSpace ℝ (Fin N) → ℝ := fun x => g x * ∑ i, D2u i i x + ∑ i, Dg i x * Du i x
  have hf : IntegrableOn f Ω := by
    have hfin : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have hm : MemLp (fun x => ∑ i, D2u i i x) 2 (volume.restrict Ω) :=
      memLp_finsetSum _ fun i _ => hu.2.2.2.1 i i
    exact ((PrincipalEigen.memLp_mul_of_continuousOn hΩ hΩb hm hgc).integrable
      (by norm_num)).add (integrableOn_of_continuousOn_closure hΩb
        (continuousOn_finsetSum _ fun i _ => (hDgc i).mul (hDuc i)))
  set χ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k => bdryCutoff ρ (1 / ((k : ℝ) + 1))
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  have hεpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have heq : ∀ k, ∫ x in Ω, χ k x * f x =
      -∫ x in Ω, g x * ∑ i, Du i x * fderiv ℝ (χ k) x (EuclideanSpace.single i 1) :=
    fun k => setIntegral_mul_flux_eq_C1 hΩ hΩb hu hDuc hgC hgD hgc hDgc (contDiff_bdryCutoff hρ1)
      (hasCompactSupport_bdryCutoff hΩb hρ.continuous hout (hεpos k))
      (tsupport_bdryCutoff_subset_domain hρ.continuous hout (hεpos k))
  have hR := (tendsto_flux_integral hΩ hΩb hρ hin hout hDuc hgc hflux hgrad).neg
  rw [neg_zero] at hR
  have hL : Tendsto (fun k => ∫ x in Ω, χ k x * f x) atTop (𝓝 (∫ x in Ω, f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun k => ((contDiff_bdryCutoff hρ1).continuous.aestronglyMeasurable).mul
        hf.aestronglyMeasurable) hf.norm (fun k => Eventually.of_forall fun x => ?_)
      ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx => ?_))
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg bdryCutoff_nonneg]
      exact bdryCutoff_le_one
    · have hρx := hin x hx
      have hev : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ρ x / 2 :=
        (tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 _ (half_pos hρx)
      refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
      simp only [χ]
      rw [bdryCutoff_eq_one (hεpos k) (by linarith), one_mul]
  have := tendsto_nhds_unique hL (hR.congr fun k => (heq k).symm)
  exact this

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
