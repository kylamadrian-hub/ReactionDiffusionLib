/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.NeumannBounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p
import TauCeti.Analysis.Sobolev.Leibniz
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts

/-!
# Green's identity for the Neumann problem from a global defining function

Let `Ω` be a bounded open set with a `C²` defining function `ρ` (`ρ > 0` in `Ω`, `ρ ≤ 0` off
`Ω`, `∇ρ ≠ 0` on `∂Ω`). If `u ∈ ∩_{1<q<∞} W^{2,q}(Ω)` has a continuous gradient on `Ω̄` with
`∇u · ∇ρ = 0` on `∂Ω`, and `g` is continuous with continuous weak gradient on `Ω̄`, then
`∫_Ω (g Δu + ∇g · ∇u) = 0`, that is, `∫_Ω g Δu = −∫_Ω ∇g · ∇u` (Green's first identity with
vanishing boundary flux).

The proof tests the weak identity `∫_Ω χ (g Δu + ∇g · ∇u) = −∫_Ω g ∇u · ∇χ` with the cut-offs
`χ_ε = h(ρ/ε − 1)` (`h` the smooth transition from `0` to `1`). Then `∇χ_ε = w_ε ∇ρ` with
`w_ε ≥ 0` supported in `{ε ≤ ρ ≤ 2ε}`, the integration by parts
`∫ w_ε |∇ρ|² = −∫ χ_ε Δρ ≤ ∫_Ω |Δρ|` bounds the layer integrals uniformly, and
`|∇u · ∇ρ| ≤ η |∇ρ|²` near `∂Ω` for every `η > 0` (compactness) makes the right side tend to `0`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.integral_flux_eq_zero_of_definingFunction`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.neumannGreen_of_definingFunction`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.ParamDependence

open MeasureTheory Filter Set Topology TauCeti ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal

variable {N : ℕ}

/-- The boundary-layer cut-off `χ_ε = h(ρ/ε − 1)`. -/
noncomputable def bdryCutoff (ρ : EuclideanSpace ℝ (Fin N) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.smoothTransition (ρ x / ε - 1)

/-- The weight `w_ε = h'(ρ/ε − 1)/ε`, so that `∇χ_ε = w_ε ∇ρ`. -/
noncomputable def bdryWeight (ρ : EuclideanSpace ℝ (Fin N) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  deriv Real.smoothTransition (ρ x / ε - 1) / ε

section Cutoff

variable {ρ : EuclideanSpace ℝ (Fin N) → ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin N)}

theorem bdryCutoff_nonneg : 0 ≤ bdryCutoff ρ ε x := Real.smoothTransition.nonneg _

theorem bdryCutoff_le_one : bdryCutoff ρ ε x ≤ 1 := Real.smoothTransition.le_one _

theorem bdryCutoff_eq_zero (hε : 0 < ε) (h : ρ x ≤ ε) : bdryCutoff ρ ε x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hε]; exact h)

theorem bdryCutoff_eq_one (hε : 0 < ε) (h : 2 * ε ≤ ρ x) : bdryCutoff ρ ε x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith)

theorem contDiff_bdryCutoff (hρ : ContDiff ℝ 1 ρ) : ContDiff ℝ 1 (bdryCutoff ρ ε) :=
  (Real.smoothTransition.contDiff (n := 1)).comp ((hρ.div_const ε).sub contDiff_const)

theorem continuous_bdryWeight (hρ : Continuous ρ) : Continuous (bdryWeight ρ ε) :=
  (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
    ((hρ.div_const ε).sub continuous_const)).div_const ε

theorem bdryWeight_nonneg (hε : 0 < ε) : 0 ≤ bdryWeight ρ ε x :=
  div_nonneg Real.smoothTransition.monotone.deriv_nonneg hε.le

theorem bdryWeight_ne_zero (hε : 0 < ε) (h : bdryWeight ρ ε x ≠ 0) :
    ε ≤ ρ x ∧ ρ x ≤ 2 * ε := by
  have ht : 0 ≤ ρ x / ε - 1 ∧ ρ x / ε - 1 ≤ 1 := by
    by_contra hc
    apply h
    rw [bdryWeight]
    rcases not_and_or.1 hc with h0 | h1
    · have hev : Real.smoothTransition =ᶠ[𝓝 (ρ x / ε - 1)] fun _ => 0 :=
        (eventually_lt_nhds (not_le.1 h0)).mono fun y hy =>
          Real.smoothTransition.zero_of_nonpos hy.le
      rw [hev.deriv_eq]
      simp
    · have hev : Real.smoothTransition =ᶠ[𝓝 (ρ x / ε - 1)] fun _ => 1 :=
        (eventually_gt_nhds (not_le.1 h1)).mono fun y hy =>
          Real.smoothTransition.one_of_one_le hy.le
      rw [hev.deriv_eq]
      simp
  obtain ⟨h0, h1⟩ := ht
  refine ⟨?_, ?_⟩
  · have : 1 ≤ ρ x / ε := by linarith
    rwa [le_div_iff₀ hε, one_mul] at this
  · have : ρ x / ε ≤ 2 := by linarith
    rwa [div_le_iff₀ hε] at this

theorem fderiv_bdryCutoff (hρ : Differentiable ℝ ρ) (x v : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (bdryCutoff ρ ε) x v = bdryWeight ρ ε x * fderiv ℝ ρ x v := by
  have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (ρ x / ε - 1))
      (ρ x / ε - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h2 : HasFDerivAt (fun y => ρ y / ε - 1) (ε⁻¹ • fderiv ℝ ρ x) x :=
    (((hρ x).hasFDerivAt.const_mul ε⁻¹).sub_const 1).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp only; ring)
  have h3 := h1.comp_hasFDerivAt x h2
  rw [show bdryCutoff ρ ε = Real.smoothTransition ∘ fun y => ρ y / ε - 1 from rfl, h3.fderiv]
  simp only [bdryWeight, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    div_eq_mul_inv]
  ring

theorem tsupport_bdryCutoff_subset (hρ : Continuous ρ) (hε : 0 < ε) :
    tsupport (bdryCutoff ρ ε) ⊆ {x | ε ≤ ρ x} :=
  closure_minimal (fun x hx => by
      by_contra h
      exact hx (bdryCutoff_eq_zero hε (not_le.1 h).le))
    (isClosed_le continuous_const hρ)

end Cutoff

section Domain

variable {Ω : Set (EuclideanSpace ℝ (Fin N))} {ρ : EuclideanSpace ℝ (Fin N) → ℝ} {ε : ℝ}

/-- The partial derivative `∂ᵢρ`. -/
local notation "∂" ρ:max i:max => fun y => fderiv ℝ ρ y (EuclideanSpace.single i (1 : ℝ))

theorem le_subset_of_nonpos (hout : ∀ x ∉ Ω, ρ x ≤ 0) (hε : 0 < ε) : {x | ε ≤ ρ x} ⊆ Ω :=
  fun x hx => by
    by_contra h
    have := hout x h
    have hx' : ε ≤ ρ x := hx
    linarith

theorem tsupport_bdryCutoff_subset_domain (hρ : Continuous ρ) (hout : ∀ x ∉ Ω, ρ x ≤ 0)
    (hε : 0 < ε) : tsupport (bdryCutoff ρ ε) ⊆ Ω :=
  (tsupport_bdryCutoff_subset hρ hε).trans (le_subset_of_nonpos hout hε)

theorem hasCompactSupport_bdryCutoff (hΩb : Bornology.IsBounded Ω) (hρ : Continuous ρ)
    (hout : ∀ x ∉ Ω, ρ x ≤ 0) (hε : 0 < ε) : HasCompactSupport (bdryCutoff ρ ε) :=
  hΩb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_bdryCutoff_subset_domain hρ hout hε).trans subset_closure)

theorem bdryWeight_eq_zero_of_notMem (hout : ∀ x ∉ Ω, ρ x ≤ 0) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ Ω) : bdryWeight ρ ε x = 0 := by
  by_contra h
  exact hx (le_subset_of_nonpos hout hε (bdryWeight_ne_zero hε h).1)

/-- A function continuous on `Ω̄`, `Ω` bounded, is integrable on `Ω`. -/
theorem integrableOn_of_continuousOn_closure (hΩb : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f (closure Ω)) : IntegrableOn f Ω :=
  (hf.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure

/-- **The layer integrals are bounded**: `∫_Ω w_ε |∇ρ|² ≤ ∑ᵢ ∫_Ω |∂ᵢᵢρ|`. -/
theorem integral_bdryWeight_mul_le (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hρ : ContDiff ℝ 2 ρ)
    (hout : ∀ x ∉ Ω, ρ x ≤ 0) (hε : 0 < ε) :
    ∫ x in Ω, bdryWeight ρ ε x * ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2 ≤
      ∑ i, ∫ x in Ω, |fderiv ℝ (∂ ρ i) x (EuclideanSpace.single i 1)| := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  have hρd : Differentiable ℝ ρ := hρ1.differentiable one_ne_zero
  have hg : ∀ i : Fin N, ContDiff ℝ 1 (∂ ρ i) := fun i =>
    (hρ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgc : ∀ i : Fin N, Continuous fun x =>
      fderiv ℝ (∂ ρ i) x (EuclideanSpace.single i 1) := fun i =>
    ((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hχ := contDiff_bdryCutoff (ε := ε) hρ1
  have hχc := hasCompactSupport_bdryCutoff hΩb hρ.continuous hout hε
  have hw := continuous_bdryWeight (ε := ε) hρ.continuous
  have hsum : ∫ x in Ω, bdryWeight ρ ε x * ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2 =
      ∑ i, ∫ x in Ω, bdryWeight ρ ε x * (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2 := by
    rw [← integral_finsetSum (f := fun i x =>
        bdryWeight ρ ε x * (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2) _ fun i _ =>
      integrableOn_of_continuousOn_closure hΩb
        (f := fun x => bdryWeight ρ ε x * (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2)
        ((hw.mul ((hg i).continuous.pow 2)).continuousOn)]
    congr 1
    ext x
    rw [Finset.mul_sum]
  rw [hsum]
  refine Finset.sum_le_sum fun i _ => ?_
  have key := StrongMax.integral_mul_fderiv_eq_neg hχ hχc
    ((hg i).differentiable one_ne_zero) (EuclideanSpace.single i 1) (hgc i)
  have e1 : ∫ x in Ω, bdryWeight ρ ε x * (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2 =
      -∫ x, bdryCutoff ρ ε x * fderiv ℝ (∂ ρ i) x (EuclideanSpace.single i 1) := by
    rw [key, neg_neg, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [bdryWeight_eq_zero_of_notMem hout hε hx, zero_mul]]
    congr 1
    ext x
    rw [fderiv_bdryCutoff hρd]
    ring
  rw [e1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h =>
      hx (tsupport_bdryCutoff_subset_domain hρ.continuous hout hε h), zero_mul]]
  refine (neg_le_abs _).trans (abs_integral_le_integral_abs.trans ?_)
  refine setIntegral_mono_on ?_ ?_ hΩ.measurableSet fun x _ => ?_
  · exact integrableOn_of_continuousOn_closure hΩb
      ((continuous_abs.comp (hχ.continuous.mul (hgc i))).continuousOn)
  · exact integrableOn_of_continuousOn_closure hΩb
      ((continuous_abs.comp (hgc i)).continuousOn)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.2 ⟨by linarith [bdryCutoff_nonneg (ρ := ρ) (ε := ε) (x := x)],
        bdryCutoff_le_one⟩)

/-- **Near the boundary the flux is small**: if `F = 0` and `P > 0` on `∂Ω` (both continuous on
`Ω̄`), then for every `η > 0` there is `δ > 0` with `|F| ≤ η P` on `{x ∈ Ω : ρ x ≤ δ}`. -/
theorem exists_abs_le_mul_of_frontier (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hρc : Continuous ρ) (hin : ∀ x ∈ Ω, 0 < ρ x) {F P : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContinuousOn F (closure Ω)) (hP : ContinuousOn P (closure Ω))
    (hF0 : ∀ x ∈ frontier Ω, F x = 0) (hP0 : ∀ x ∈ frontier Ω, 0 < P x) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ x ∈ Ω, ρ x ≤ δ → |F x| ≤ η * P x := by
  set B := closure Ω ∩ (fun x => |F x| - η * P x) ⁻¹' Ici 0 with hBdef
  have hBc : IsClosed B :=
    (hF.abs.sub (continuousOn_const.mul hP)).preimage_isClosed_of_isClosed isClosed_closure
      isClosed_Ici
  have hBk : IsCompact B := hΩb.isCompact_closure.of_isClosed_subset hBc inter_subset_left
  have hmem : ∀ x ∈ Ω, ¬ |F x| ≤ η * P x → x ∈ B := fun x hx h =>
    ⟨subset_closure hx, by
      simp only [mem_preimage, mem_Ici]
      linarith [not_le.1 h]⟩
  have hBΩ : B ⊆ Ω := by
    rintro x ⟨hxc, hx⟩
    by_contra hxΩ
    have hfr : x ∈ frontier Ω := ⟨hxc, by rw [hΩ.interior_eq]; exact hxΩ⟩
    simp only [mem_preimage, mem_Ici, hF0 x hfr, abs_zero, zero_sub] at hx
    nlinarith [hP0 x hfr]
  rcases B.eq_empty_or_nonempty with hB | hB
  · refine ⟨1, one_pos, fun x hx _ => ?_⟩
    by_contra h
    have := hmem x hx h
    rw [hB] at this
    exact this
  · obtain ⟨x0, hx0, hmin⟩ := hBk.exists_isMinOn hB hρc.continuousOn
    have h0 := hin x0 (hBΩ hx0)
    refine ⟨ρ x0 / 2, by linarith, fun x hx hρx => ?_⟩
    by_contra h
    have h' : ρ x0 ≤ ρ x := hmin (hmem x hx h)
    linarith

/-- **The flux through the layers tends to zero.** If `X · ∇ρ = 0` and `∇ρ ≠ 0` on `∂Ω`, then
`∫_Ω G X · ∇χ_ε → 0` along `ε = 1/(k+1)`. -/
theorem tendsto_flux_integral (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hρ : ContDiff ℝ 2 ρ) (hin : ∀ x ∈ Ω, 0 < ρ x) (hout : ∀ x ∉ Ω, ρ x ≤ 0)
    {X : Fin N → EuclideanSpace ℝ (Fin N) → ℝ} (hX : ∀ i, ContinuousOn (X i) (closure Ω))
    {G : EuclideanSpace ℝ (Fin N) → ℝ} (hG : ContinuousOn G (closure Ω))
    (hflux : ∀ x ∈ frontier Ω, ∑ i, X i x * fderiv ℝ ρ x (EuclideanSpace.single i 1) = 0)
    (hgrad : ∀ x ∈ frontier Ω, 0 < ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2) :
    Tendsto (fun k : ℕ => ∫ x in Ω, G x *
      ∑ i, X i x * fderiv ℝ (bdryCutoff ρ (1 / ((k : ℝ) + 1))) x (EuclideanSpace.single i 1))
      atTop (𝓝 0) := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  have hρd : Differentiable ℝ ρ := hρ1.differentiable one_ne_zero
  have hgc : ∀ i : Fin N, Continuous (∂ ρ i) := fun i =>
    (hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  set F : EuclideanSpace ℝ (Fin N) → ℝ := fun x =>
    ∑ i, X i x * fderiv ℝ ρ x (EuclideanSpace.single i 1) with hFdef
  set P : EuclideanSpace ℝ (Fin N) → ℝ := fun x =>
    ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2 with hPdef
  have hFc : ContinuousOn F (closure Ω) :=
    continuousOn_finsetSum _ fun i _ => (hX i).mul (hgc i).continuousOn
  have hPcont : Continuous P := continuous_finsetSum _ fun i _ => (hgc i).pow 2
  have hP0 : ∀ x, 0 ≤ P x := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hG
  set Gm := max C 0
  have hGm : 0 ≤ Gm := le_max_right _ _
  set A := ∑ i : Fin N, ∫ x in Ω, |fderiv ℝ (∂ ρ i) x (EuclideanSpace.single i 1)|
  have hA : 0 ≤ A := by
    have := integral_bdryWeight_mul_le hΩ hΩb hρ hout (ε := 1) one_pos
    refine le_trans ?_ this
    exact setIntegral_nonneg hΩ.measurableSet fun x _ =>
      mul_nonneg (bdryWeight_nonneg one_pos) (hP0 x)
  rw [Metric.tendsto_atTop]
  intro r hr
  set η := r / (2 * (Gm * A + 1))
  have hη : 0 < η := div_pos hr (by positivity)
  obtain ⟨δ, hδ, hδF⟩ := exists_abs_le_mul_of_frontier hΩ hΩb hρ.continuous hin hFc
    hPcont.continuousOn hflux hgrad hη
  obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt (half_pos hδ)
  refine ⟨k0, fun k hk => ?_⟩
  set ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε : 0 < ε := by positivity
  have hεδ : 2 * ε ≤ δ := by
    have : ε ≤ 1 / ((k0 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    linarith
  rw [Real.dist_eq, sub_zero]
  have hpt : ∀ x, G x * ∑ i, X i x * fderiv ℝ (bdryCutoff ρ ε) x (EuclideanSpace.single i 1) =
      G x * bdryWeight ρ ε x * F x := by
    intro x
    simp only [hFdef, fderiv_bdryCutoff hρd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [hpt]
  have hint : IntegrableOn (fun x => Gm * η * (bdryWeight ρ ε x * P x)) Ω :=
    integrableOn_of_continuousOn_closure hΩb
      ((continuous_const.mul ((continuous_bdryWeight hρ.continuous).mul hPcont)).continuousOn)
  have hle : ‖∫ x in Ω, G x * bdryWeight ρ ε x * F x‖ ≤
      ∫ x in Ω, Gm * η * (bdryWeight ρ ε x * P x) := by
    refine norm_integral_le_of_norm_le hint ((ae_restrict_iff' hΩ.measurableSet).2
      (Eventually.of_forall fun x hx => ?_))
    have hw := bdryWeight_nonneg (ρ := ρ) (x := x) hε
    have hGx : |G x| ≤ Gm := by
      have := hC x (subset_closure hx)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw]
    by_cases hw0 : bdryWeight ρ ε x = 0
    · rw [hw0]
      simp
    · have hFx : |F x| ≤ η * P x :=
        hδF x hx ((bdryWeight_ne_zero hε hw0).2.trans hεδ)
      calc |G x| * bdryWeight ρ ε x * |F x| ≤ Gm * bdryWeight ρ ε x * (η * P x) := by
            gcongr
        _ = Gm * η * (bdryWeight ρ ε x * P x) := by ring
  rw [integral_const_mul] at hle
  have hlay := integral_bdryWeight_mul_le hΩ hΩb hρ hout hε
  have h1 : Gm * η * ∫ x in Ω, bdryWeight ρ ε x * P x ≤ Gm * η * A :=
    mul_le_mul_of_nonneg_left hlay (mul_nonneg hGm hη.le)
  have h2 : Gm * η * A < r := by
    have : Gm * η * A = r * (Gm * A / (2 * (Gm * A + 1))) := by
      simp only [η]
      field_simp
    rw [this]
    have : Gm * A / (2 * (Gm * A + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [mul_nonneg hGm hA]
    nlinarith
  exact lt_of_le_of_lt (hle.trans h1) h2

/-- **The weak identity** `∫_Ω χ (g Δu + ∇g · ∇u) = −∫_Ω g ∇u · ∇χ` for `χ ∈ C¹` with compact
support in `Ω`. -/
theorem setIntegral_mul_flux_eq (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u g : EuclideanSpace ℝ (Fin N) → ℝ} {Du Dg : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2u D2g : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : HasW2pWeakDerivs Ω 2 u Du D2u) (hDuc : ∀ i, ContinuousOn (Du i) (closure Ω))
    (hg : HasW2pWeakDerivs Ω 2 g Dg D2g) (hgc : ContinuousOn g (closure Ω))
    (hDgc : ∀ i, ContinuousOn (Dg i) (closure Ω)) {χ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    ∫ x in Ω, χ x * (g x * ∑ i, D2u i i x + ∑ i, Dg i x * Du i x) =
      -∫ x in Ω, g x * ∑ i, Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1) := by
  set O : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N)) := ⟨Ω, hΩ⟩
  have hu' : HasW2pWeakDerivs (O : Set (EuclideanSpace ℝ (Fin N))) 2 u Du D2u := hu
  obtain ⟨hgC, hgD⟩ := PrincipalEigen.contDiffOn_of_hasW2pWeakDerivs hΩ hg
    (hgc.mono subset_closure) fun i => (hDgc i).mono subset_closure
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
theorem integral_flux_eq_zero_of_definingFunction (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hρ : ContDiff ℝ 2 ρ) (hin : ∀ x ∈ Ω, 0 < ρ x)
    (hout : ∀ x ∉ Ω, ρ x ≤ 0)
    (hgrad : ∀ x ∈ frontier Ω, 0 < ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2)
    {u g : EuclideanSpace ℝ (Fin N) → ℝ} {Du Dg : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2u D2g : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : HasW2pWeakDerivs Ω 2 u Du D2u) (hDuc : ∀ i, ContinuousOn (Du i) (closure Ω))
    (hflux : ∀ x ∈ frontier Ω, ∑ i, Du i x * fderiv ℝ ρ x (EuclideanSpace.single i 1) = 0)
    (hg : HasW2pWeakDerivs Ω 2 g Dg D2g) (hgc : ContinuousOn g (closure Ω))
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
    fun k => setIntegral_mul_flux_eq hΩ hΩb hu hDuc hg hgc hDgc (contDiff_bdryCutoff hρ1)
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

/-- **`NeumannGreen` from a defining function**: Green's first identity holds on a bounded open
set with a `C²` defining function `ρ` whose gradient on `∂Ω` is a multiple of the inward unit
normal and does not vanish. -/
theorem neumannGreen_of_definingFunction (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hρ : ContDiff ℝ 2 ρ) (hin : ∀ x ∈ Ω, 0 < ρ x) (hout : ∀ x ∉ Ω, ρ x ≤ 0)
    (hgrad : ∀ x ∈ frontier Ω, 0 < ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2)
    (hnormal : ∀ x ∈ frontier Ω, ∃ k : ℝ, ∀ i,
      fderiv ℝ ρ x (EuclideanSpace.single i 1) = k * TauCeti.PDE.inwardUnitNormal Ω x i) :
    NeumannGreen Ω := by
  intro u g Du Dg D2u D2g hu _ hDuc hB hg hgc hDgc
  have hu2 := hu 2 (by norm_num) (by norm_num)
  have hg2 := hg 2 (by norm_num) (by norm_num)
  have hflux : ∀ x ∈ frontier Ω,
      ∑ i, Du i x * fderiv ℝ ρ x (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    obtain ⟨k, hk⟩ := hnormal x hx
    simp only [hk]
    have := hB x hx
    calc ∑ i, Du i x * (k * TauCeti.PDE.inwardUnitNormal Ω x i)
        = k * ∑ i, TauCeti.PDE.inwardUnitNormal Ω x i * Du i x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = 0 := by rw [this, mul_zero]
  have h0 := integral_flux_eq_zero_of_definingFunction hΩ hΩb hρ hin hout hgrad hu2 hDuc hflux
    hg2 hgc hDgc
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hm : MemLp (fun x => ∑ i, D2u i i x) 2 (volume.restrict Ω) :=
    memLp_finsetSum _ fun i _ => hu2.2.2.2.1 i i
  have hi1 : IntegrableOn (fun x => g x * ∑ i, D2u i i x) Ω :=
    (PrincipalEigen.memLp_mul_of_continuousOn hΩ hΩb hm hgc).integrable (by norm_num)
  have hi2 : IntegrableOn (fun x => ∑ i, Dg i x * Du i x) Ω :=
    integrableOn_of_continuousOn_closure hΩb
      (continuousOn_finsetSum _ fun i _ => (hDgc i).mul (hDuc i))
  rw [integral_add hi1 hi2] at h0
  linarith

end Domain

/-- A partial derivative is a coordinate of the gradient. -/
theorem fderiv_single_eq_gradient (v : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    fderiv ℝ v x (EuclideanSpace.single i 1) = (gradient v x) i := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

/-- **Green's first identity for the Neumann problem on smooth bounded domains**, `N ≥ 2`. -/
theorem neumannGreen_of_isSmoothBoundedDomain (hN : 2 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    NeumannGreen Ω := by
  obtain ⟨ρ, hρ, hpos, hfr, hneg, hgr⟩ := TauCeti.PDE.exists_globalSmoothDefiningFunction hN hΩ
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hn : ∀ x ∈ frontier Ω, TauCeti.PDE.inwardUnitNormal Ω x = gradient ρ x := fun x hx =>
    TauCeti.PDE.inwardUnitNormal_eq_of_unique (((hgr x hx).2 _).2 rfl)
      fun ν' h => ((hgr x hx).2 ν').1 h
  refine neumannGreen_of_definingFunction hΩo hΩ.isBounded (hρ.of_le (by simp)) hpos
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ⟨1, fun i => ?_⟩)
  · by_cases hc : x ∈ closure Ω
    · exact (hfr x ⟨hc, by rwa [hΩo.interior_eq]⟩).le
    · exact (hneg x hc).le
  · have h1 := (hgr x hx).1
    have : ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2 = ‖gradient ρ x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [fderiv_single_eq_gradient]
    rw [this, h1]
    norm_num
  · rw [one_mul, hn x hx, fderiv_single_eq_gradient]


/-- **Green's first identity for the Neumann problem on an interval** `(a, b) ⊆ ℝ¹`, with the
defining function `ρ(w) = (w₀ − a)(b − w₀)`. -/
theorem neumannGreen_interval {a b : ℝ} (hab : a < b) :
    NeumannGreen {w : EuclideanSpace ℝ (Fin 1) | a < w 0 ∧ w 0 < b} := by
  set Ω := {w : EuclideanSpace ℝ (Fin 1) | a < w 0 ∧ w 0 < b}
  set p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  set ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun w => (p w - a) * (b - p w)
  have hp : ∀ w, p w = w 0 := fun w => rfl
  have hΩo : IsOpen Ω :=
    (isOpen_lt continuous_const p.continuous).inter (isOpen_lt p.continuous continuous_const)
  have hΩb : Bornology.IsBounded Ω := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨max |a| |b|, fun w hw => ?_⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs,
      Real.norm_eq_abs, abs_abs]
    rcases hw with ⟨h1, h2⟩
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a, le_max_left |a| |b|]
    · linarith [le_abs_self b, le_max_right |a| |b|]
  have hρd : ∀ w, HasFDerivAt ρ ((p w - a) • (-p) + (b - p w) • p) w := fun w => by
    have h1 : HasFDerivAt (fun w => p w - a) p w := p.hasFDerivAt.sub_const a
    have h2 : HasFDerivAt (fun w => b - p w) (-p) w := p.hasFDerivAt.const_sub b
    exact h1.mul h2
  have hρ' : ∀ w, fderiv ℝ ρ w (EuclideanSpace.single 0 1) = (b - w 0) - (w 0 - a) := by
    intro w
    rw [(hρd w).fderiv]
    simp [p]
    ring
  have hρC : ContDiff ℝ 2 ρ := by
    have := p.contDiff (n := 2)
    exact (this.sub contDiff_const).mul (contDiff_const.sub this)
  have hfr : ∀ x ∈ frontier Ω, x 0 = a ∨ x 0 = b := by
    intro x hx
    have hcl : closure Ω ⊆ {w : EuclideanSpace ℝ (Fin 1) | a ≤ w 0 ∧ w 0 ≤ b} :=
      closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
        ((isClosed_le continuous_const p.continuous).inter
          (isClosed_le p.continuous continuous_const))
    have h1 := hcl hx.1
    have h2 : x ∉ Ω := fun h => hx.2 (by rw [hΩo.interior_eq]; exact h)
    by_contra hne
    push Not at hne
    exact h2 ⟨lt_of_le_of_ne h1.1 (Ne.symm hne.1), lt_of_le_of_ne h1.2 hne.2⟩
  refine neumannGreen_of_definingFunction hΩo hΩb hρC (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx => ⟨b - a, fun i => ?_⟩)
  · rcases hx with ⟨h1, h2⟩
    simp only [ρ, hp]
    exact mul_pos (by linarith) (by linarith)
  · simp only [ρ, hp]
    by_cases h1 : a < x 0
    · have h2 : b ≤ x 0 := by
        by_contra h
        exact hx ⟨h1, not_le.1 h⟩
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · rw [Fin.sum_univ_one, hρ']
    rcases hfr x hx with h | h <;> rw [h] <;> nlinarith
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [hρ']
    rcases hfr x hx with h | h
    · rw [TauCeti.PDE.inwardUnitNormal_slab_of_eq_left 0 hab h, h]
      simp
    · rw [TauCeti.PDE.inwardUnitNormal_slab_of_eq_right 0 hab h, h]
      simp

/-- A bounded connected open subset of `ℝ¹` is an open interval. -/
theorem eq_interval_of_isConnected {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hc : IsConnected Ω) :
    ∃ a b : ℝ, a < b ∧ Ω = {w : EuclideanSpace ℝ (Fin 1) | a < w 0 ∧ w 0 < b} := by
  set e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have he : ∀ w, e w = w 0 := fun w => rfl
  set S := e '' Ω
  have hSo : IsOpen S := e.isOpenMap _ hΩo
  have hSc : IsConnected S := hc.image _ e.continuous.continuousOn
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hΩb
  have hnorm : ∀ w : EuclideanSpace ℝ (Fin 1), ‖w‖ = |w 0| := fun w => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs]
  have hbd : ∀ y ∈ S, |y| ≤ R := by
    rintro _ ⟨w, hw, rfl⟩
    have := hR hw
    rw [mem_closedBall_zero_iff, hnorm] at this
    rwa [he]
  have hbb : BddBelow S := ⟨-R, fun y hy => by linarith [neg_abs_le y, hbd y hy]⟩
  have hba : BddAbove S := ⟨R, fun y hy => by linarith [le_abs_self y, hbd y hy]⟩
  have hsub : S ⊆ Ioo (sInf S) (sSup S) := by
    intro y hy
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hSo y hy
    have h1 : y + δ / 2 ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith)
    have h2 : y - δ / 2 ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]
      linarith)
    exact ⟨lt_of_le_of_lt (csInf_le hbb h2) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hba h1)⟩
  have hS : S = Ioo (sInf S) (sSup S) :=
    Subset.antisymm hsub (hSc.Ioo_csInf_csSup_subset hbb hba)
  obtain ⟨y, hy⟩ := hSc.nonempty
  have hy' := hsub hy
  refine ⟨sInf S, sSup S, hy'.1.trans hy'.2, ?_⟩
  ext w
  have : w ∈ Ω ↔ e w ∈ S := (e.injective.mem_set_image).symm
  have key : e w ∈ S ↔ sInf S < e w ∧ e w < sSup S := by
    constructor
    · exact fun h => hsub h
    · exact fun h => (hSc.Ioo_csInf_csSup_subset hbb hba) h
  rw [this, key, he]
  rfl

/-- **Green's first identity for the Neumann problem on every smooth bounded connected domain**
(all dimensions). -/
theorem neumannGreen_of_isSmoothConnectedDomain {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) : NeumannGreen Ω := by
  obtain ⟨hΩs, hΩc⟩ := TauCeti.PDE.isSmoothConnectedDomain_iff.1 hΩ
  rcases Nat.lt_or_ge N 2 with hN | hN
  · interval_cases N
    · intro u g Du Dg D2u D2g _ _ _ _ _ _ _
      simp
    · obtain ⟨a, b, hab, rfl⟩ := eq_interval_of_isConnected hΩs.isOpen hΩs.isBounded hΩc
      exact neumannGreen_interval hab
  · exact neumannGreen_of_isSmoothBoundedDomain hN hΩs

end ReactionDiffusionLib.LamLou.Internal.ParamDependence

end
