/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p

/-!
# The bounds (1.49) for the Neumann principal eigenvalue, relative to Green's identity

Lam–Lou, proof of Proposition 1.3.19 (p. 26): "First, we integrate (1.52)
`−dΔφ_1 − cφ_1 = μ_1 φ_1` in `Ω`, `n · ∇φ_1 = 0` on `∂Ω` over `Ω` to obtain (1.53)
`−∫_Ω cφ_1 = μ_1 ∫_Ω φ_1`. [...] Next, divide (1.52) by `φ_1` (note that `φ_1 > 0` in `Ω`) and
integrate by parts, (1.55) `|Ω|μ_1 = −d ∫_Ω |∇φ_1|²/|φ_1|² − ∫_Ω c ≤ −∫_Ω c`."

Both integrations use Green's first identity for the Neumann problem,
`∫_Ω g Δu = −∫_Ω ∇g · ∇u` when `n · ∇u = 0` on `∂Ω` (`NeumannGreen`), with `g = 1` and
`g = 1/φ_1`. This file proves (1.53), (1.55) and (1.49) `−max c ≤ μ_1 ≤ −(1/|Ω|) ∫_Ω c` for
every principal eigenvalue of (1.37) with `p^0 ≡ 0`, taking `NeumannGreen Ω` as an explicit
hypothesis (it is not yet proved in the library for smooth bounded domains).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.NeumannGreen`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.integral_eq_of_neumann_eigen`: (1.53)
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.measureReal_mul_eq_of_neumann_eigen`:
  (1.55)
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.bounds_1_49_of_neumannGreen`: (1.49)

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (1.37),
  p. 20; Proposition 1.3.19 and its proof, p. 26.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.ParamDependence

open MeasureTheory Filter Set TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal ENNReal

variable {N : ℕ}

/-- **Green's first identity for the Neumann problem** on `Ω`: for `u ∈ ∩_{1<q<∞} W^{2,q}(Ω)`
continuous with continuous gradient on `Ω̄` and `n · ∇u = 0` on `∂Ω`, and for
`g ∈ ∩_{1<q<∞} W^{2,q}(Ω)` continuous with continuous gradient on `Ω̄`,
`∫_Ω g Δu = −∫_Ω ∇g · ∇u`. It holds on every bounded domain with smooth boundary (divergence
theorem); here it is an explicit hypothesis. -/
@[expose] def NeumannGreen (Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ (u g : EuclideanSpace ℝ (Fin N) → ℝ) (Du Dg : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (D2u D2g : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
    (∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q u Du D2u) →
    ContinuousOn u (closure Ω) → (∀ i, ContinuousOn (Du i) (closure Ω)) →
    (∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Du i x = 0) →
    (∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q g Dg D2g) →
    ContinuousOn g (closure Ω) → (∀ i, ContinuousOn (Dg i) (closure Ω)) →
    ∫ x in Ω, g x * ∑ i, D2u i i x = -∫ x in Ω, ∑ i, Dg i x * Du i x

/-- The operator of (1.37): `aⁱʲDᵢⱼu + bⁱDᵢu + cu = dΔu + cu` for `a = dI`, `b = 0`. -/
theorem strongOp_smul_one (d : ℝ) (c u : EuclideanSpace ℝ (Fin N) → ℝ)
    (Du : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    strongOp (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c u Du D2u x =
      d * ∑ i, D2u i i x + c x * u x := by
  simp [strongOp, Matrix.one_apply, Finset.mul_sum]

/-- The data of a principal eigenpair of (1.37) with `p^0 ≡ 0`: a positive eigenfunction `φ`,
continuous with continuous gradient on `Ω̄`, in `W^{2,q}(Ω)` for all `1 < q < ∞`, with
`−(dΔφ + cφ) = μφ` a.e. in `Ω` and `n · ∇φ = 0` on `∂Ω`. -/
theorem exists_neumann_eigenData {Ω : Set (EuclideanSpace ℝ (Fin N))} {d μ : ℝ}
    {c : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun x => -inwardUnitNormal Ω x) 0 μ) :
    ∃ (φ : EuclideanSpace ℝ (Fin N) → ℝ) (Dφ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
      (D2φ : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
      ContinuousOn φ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < φ x) ∧
      (∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q φ Dφ D2φ) ∧
      (∀ i, ContinuousOn (Dφ i) (closure Ω)) ∧
      (∀ᵐ x ∂(volume.restrict Ω), -(d * ∑ i, D2φ i i x + c x * φ x) = μ * φ x) ∧
      ∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Dφ i x = 0 := by
  obtain ⟨φ, ⟨hφc, Dφ, D2φ, hW, hDc, hL, hB⟩, hpos, -⟩ := h
  refine ⟨φ, Dφ, D2φ, hφc, hpos, hW, hDc, hL.mono fun x hx => ?_, fun x hx => ?_⟩
  · rw [← strongOp_smul_one]
    exact hx
  · have := hB x hx
    simp only [PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib, Pi.zero_apply, zero_mul,
      add_zero, neg_eq_zero] at this
    exact this

/-- A function Hölder on a bounded set has bounded image. -/
theorem isBounded_image_of_holderOnWith {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩb : Bornology.IsBounded Ω) {α K : ℝ≥0} {c : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc : HolderOnWith K α c Ω) : Bornology.IsBounded (c '' Ω) := by
  rw [Metric.isBounded_iff_ediam_ne_top]
  refine ne_top_of_le_ne_top ?_ hc.ediam_image_le
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (Metric.isBounded_iff_ediam_ne_top.1 hΩb))

/-- A function continuous on the open bounded set `Ω` and bounded there is integrable on `Ω`. -/
theorem integrableOn_of_continuousOn_of_isBounded {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f Ω) (hfb : Bornology.IsBounded (f '' Ω)) : IntegrableOn f Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hfb.exists_norm_le
  exact Integrable.of_bound (hf.aestronglyMeasurable hΩ.measurableSet) C
    ((ae_restrict_iff' hΩ.measurableSet).2
      (Eventually.of_forall fun x hx => hC _ (mem_image_of_mem f hx)))

/-- The constant function `1` lies in every `W^{2,q}(Ω)`, `Ω` bounded, with zero derivatives. -/
theorem hasW2pWeakDerivs_one {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩb : Bornology.IsBounded Ω) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    HasW2pWeakDerivs Ω q (fun _ => (1 : ℝ)) (fun _ _ => 0) (fun _ _ _ => 0) :=
  StrongMax.hasW2pWeakDerivs_of_fderiv hΩb hq (differentiable_const _) (fun _ _ => by simp)
    (fun _ => differentiable_const _) (fun _ _ _ => by simp) (fun _ _ => continuous_const)
    (fun _ _ _ => rfl)

section Eigen

variable {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
  {d μ : ℝ} {c φ : EuclideanSpace ℝ (Fin N) → ℝ} {Dφ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
  {D2φ : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
  (hφc : ContinuousOn φ (closure Ω)) (hpos : ∀ x ∈ closure Ω, 0 < φ x)
  (hW : ∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q φ Dφ D2φ)
  (hDc : ∀ i, ContinuousOn (Dφ i) (closure Ω))
  (hL : ∀ᵐ x ∂(volume.restrict Ω), -(d * ∑ i, D2φ i i x + c x * φ x) = μ * φ x)
  (hB : ∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Dφ i x = 0)
  (hcc : ContinuousOn c Ω) (hcb : Bornology.IsBounded (c '' Ω))

include hΩb hW in
/-- `Δφ = ∑ Dᵢᵢφ` is integrable on `Ω`. -/
theorem integrableOn_laplacian : IntegrableOn (fun x => ∑ i, D2φ i i x) Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have h2 := hW 2 (by norm_num) (by norm_num)
  exact integrable_finsetSum _ fun i _ => (h2.2.2.2.1 i i).integrable (by norm_num)

include hΩ hΩb hW in
/-- `g Δφ` is integrable on `Ω` for `g` continuous on `Ω̄`. -/
theorem integrableOn_mul_laplacian {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : ContinuousOn g (closure Ω)) : IntegrableOn (fun x => g x * ∑ i, D2φ i i x) Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have h2 := hW 2 (by norm_num) (by norm_num)
  have hm : MemLp (fun x => ∑ i, D2φ i i x) 2 (volume.restrict Ω) :=
    memLp_finsetSum _ fun i _ => h2.2.2.2.1 i i
  exact (PrincipalEigen.memLp_mul_of_continuousOn hΩ hΩb hm hg).integrable (by norm_num)

include hΩ hΩb hφc hcc hcb in
/-- `cφ` is integrable on `Ω`. -/
theorem integrableOn_mul_eigen : IntegrableOn (fun x => c x * φ x) Ω := by
  refine integrableOn_of_continuousOn_of_isBounded hΩ hΩb
    (hcc.mul (hφc.mono subset_closure)) ?_
  obtain ⟨C₁, hC₁⟩ := hcb.exists_norm_le
  obtain ⟨C₂, hC₂⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hφc
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨C₁ * C₂, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff, norm_mul]
  exact mul_le_mul (hC₁ _ (mem_image_of_mem c hx)) (hC₂ x (subset_closure hx)) (norm_nonneg _)
    ((norm_nonneg _).trans (hC₁ _ (mem_image_of_mem c hx)))

include hΩb hφc hW hDc hB in
/-- Green's identity with `g = 1`: `∫_Ω Δφ = 0`. -/
theorem integral_laplacian_eq_zero (hG : NeumannGreen Ω) : ∫ x in Ω, ∑ i, D2φ i i x = 0 := by
  have := hG φ (fun _ => 1) Dφ (fun _ _ => 0) D2φ (fun _ _ _ => 0) hW hφc hDc hB
    (fun q hq _ => hasW2pWeakDerivs_one hΩb hq.le) continuousOn_const
    (fun _ => continuousOn_const)
  simpa using this

include hΩ hΩb hφc hW hDc hL hB hcc hcb in
/-- **(1.53)** `−∫_Ω cφ = μ ∫_Ω φ`. -/
theorem integral_eq_of_neumann_eigen (hG : NeumannGreen Ω) :
    μ * ∫ x in Ω, φ x = -∫ x in Ω, c x * φ x := by
  have hΔ := integral_laplacian_eq_zero hΩb hφc hW hDc hB hG
  have hi1 := integrableOn_laplacian hΩb hW
  have hi2 := integrableOn_mul_eigen hΩ hΩb hφc hcc hcb
  rw [← integral_const_mul, ← integral_congr_ae hL, integral_neg,
    integral_add (hi1.const_mul d) hi2, integral_const_mul, hΔ, mul_zero, zero_add]

include hΩ hΩb hφc hpos hW hDc hL hB hcc hcb in
/-- **(1.55)** `|Ω| μ = −d ∫_Ω |∇φ|²/φ² − ∫_Ω c`. -/
theorem measureReal_mul_eq_of_neumann_eigen (hG : NeumannGreen Ω) :
    volume.real Ω * μ =
      -(d * ∫ x in Ω, ∑ i, (Dφ i x) ^ 2 * (φ x)⁻¹ ^ 2) - ∫ x in Ω, c x := by
  have hinv := fun q (hq : 1 < q) (hq' : q < ∞) =>
    PrincipalEigen.HasW2pWeakDerivs.inv_of_continuousOn hΩ hΩb (hW q hq hq') hφc hDc hpos
  have hinvc : ContinuousOn (fun x => (φ x)⁻¹) (closure Ω) :=
    hφc.inv₀ fun x hx => (hpos x hx).ne'
  have hgr := hG φ (fun x => (φ x)⁻¹) Dφ _ D2φ _ hW hφc hDc hB hinv hinvc
    (fun i => ((hDc i).neg).mul (hinvc.pow 2))
  have hgr' : ∫ x in Ω, (φ x)⁻¹ * ∑ i, D2φ i i x =
      ∫ x in Ω, ∑ i, (Dφ i x) ^ 2 * (φ x)⁻¹ ^ 2 := by
    rw [hgr, ← integral_neg]
    congr 1
    ext x
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hi1 := integrableOn_mul_laplacian hΩ hΩb hW hinvc
  have hi2 : IntegrableOn c Ω := integrableOn_of_continuousOn_of_isBounded hΩ hΩb hcc hcb
  have hae : ∀ᵐ x ∂(volume.restrict Ω),
      -(d * ((φ x)⁻¹ * ∑ i, D2φ i i x)) - c x = μ := by
    filter_upwards [hL, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    have hne : φ x ≠ 0 := (hpos x (subset_closure hxΩ)).ne'
    have : μ = (φ x)⁻¹ * (μ * φ x) := by field_simp
    rw [this, ← hx]
    field_simp
    ring
  have := integral_congr_ae hae
  rw [setIntegral_const, smul_eq_mul] at this
  have hi3 : IntegrableOn (fun x => -(d * ((φ x)⁻¹ * ∑ i, D2φ i i x))) Ω :=
    (hi1.const_mul d).neg
  rw [← this, integral_sub hi3 hi2, integral_neg, integral_const_mul, hgr']

end Eigen

/-- `p^0 ≡ 0` satisfies the regularity hypothesis `0 ≤ p^0 ∈ C^{1+α}(Ω̄)` of (1.37), in the form of
`lamlou_prop_1_3_15`, `lamlou_prop_1_3_16`. -/
theorem zero_p0_regular (Ω : Set (EuclideanSpace ℝ (Fin N))) (α : ℝ≥0) :
    ContinuousOn (0 : EuclideanSpace ℝ (Fin N) → ℝ) (closure Ω) ∧
      ContDiffOn ℝ 1 (0 : EuclideanSpace ℝ (Fin N) → ℝ) Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ (0 : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ≤ K) ∧
        HolderOnWith K α (fderiv ℝ (0 : EuclideanSpace ℝ (Fin N) → ℝ)) Ω := by
  refine ⟨continuousOn_const, contDiffOn_const, 0, fun x _ => ?_, fun x _ y _ => ?_⟩
  · simp [show (0 : EuclideanSpace ℝ (Fin N) → ℝ) = fun _ => 0 from rfl]
  · simp [show (0 : EuclideanSpace ℝ (Fin N) → ℝ) = fun _ => 0 from rfl]

/-- **Lam–Lou, (1.49)** (Proposition 1.3.19, p. 26), relative to Green's identity
`NeumannGreen Ω`: if `p^0 ≡ 0`, every principal eigenvalue `μ` of (1.37) satisfies
`− max_{Ω̄} c ≤ μ ≤ −(1/|Ω|) ∫_Ω c`. -/
theorem bounds_1_49_of_neumannGreen {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    {c : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (hG : NeumannGreen Ω) {d : ℝ} (hd : 0 < d) {μ : ℝ}
    (hμ : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun x => -inwardUnitNormal Ω x) 0 μ) :
    -sSup (c '' Ω) ≤ μ ∧ μ ≤ -⨍ x in Ω, c x := by
  obtain ⟨φ, Dφ, D2φ, hφc, hpos, hW, hDc, hL, hB⟩ := exists_neumann_eigenData hμ
  obtain ⟨hΩs, hΩc⟩ := isSmoothConnectedDomain_iff.1 hΩ
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  have hne : Ω.Nonempty := hΩc.nonempty
  obtain ⟨K, hK⟩ := hc
  have hcc : ContinuousOn c Ω := hK.continuousOn hα
  have hcb := isBounded_image_of_holderOnWith hΩb hK
  have hφi : IntegrableOn φ Ω := integrableOn_of_continuousOn_of_isBounded hΩo hΩb
    (hφc.mono subset_closure)
    ((hΩb.isCompact_closure.image_of_continuousOn hφc).isBounded.subset
      (image_mono subset_closure))
  have hφpos : 0 < ∫ x in Ω, φ x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hΩo.measurableSet).2
        (Eventually.of_forall fun x hx => (hpos x (subset_closure hx)).le)) hφi]
    rw [inter_eq_right.2 fun x hx => (hpos x (subset_closure hx)).ne']
    exact hΩo.measure_pos volume hne
  refine ⟨?_, ?_⟩
  · have h53 := integral_eq_of_neumann_eigen hΩo hΩb hφc hW hDc hL hB hcc hcb hG
    have hle : ∫ x in Ω, c x * φ x ≤ ∫ x in Ω, sSup (c '' Ω) * φ x :=
      setIntegral_mono_on (integrableOn_mul_eigen hΩo hΩb hφc hcc hcb)
        (hφi.const_mul _) hΩo.measurableSet fun x hx =>
          mul_le_mul_of_nonneg_right (le_csSup hcb.bddAbove (mem_image_of_mem c hx))
            (hpos x (subset_closure hx)).le
    rw [integral_const_mul] at hle
    nlinarith
  · have h55 := measureReal_mul_eq_of_neumann_eigen hΩo hΩb hφc hpos hW hDc hL hB hcc hcb hG
    have hS : 0 ≤ ∫ x in Ω, ∑ i, (Dφ i x) ^ 2 * (φ x)⁻¹ ^ 2 :=
      setIntegral_nonneg hΩo.measurableSet fun x _ =>
        Finset.sum_nonneg fun i _ => by positivity
    have hv : 0 < volume.real Ω := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (hΩo.measure_pos volume hne).ne' hΩb.measure_lt_top.ne
    rw [setAverage_eq, smul_eq_mul, le_neg, ← div_eq_inv_mul, div_le_iff₀ hv]
    nlinarith [mul_nonneg hd.le hS]

end ReactionDiffusionLib.LamLou.Internal.ParamDependence

end
