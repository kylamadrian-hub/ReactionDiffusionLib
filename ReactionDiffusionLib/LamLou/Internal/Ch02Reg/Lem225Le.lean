/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.LogAvgOf
public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.NeumannBounds
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux
import ReactionDiffusionLib.LamLou.Internal.Comparison.Basic

/-!
# Lam–Lou, Lemma 2.2.5: `λ₁ ≤ μ₁` (internal)

Lam–Lou, proof of Lemma 2.2.5 (p. 39): with `w = exp ∫_0^1 log φ₁ dt`, the defect
`E = −d Δw − ĉ w − λ₁ w` is nonnegative almost everywhere (`LogAvgHyp.ae_ineq`). Here `w` is
cross-multiplied with the principal eigenfunction `ψ₁ > 0` of the elliptic problem (2.11):
both satisfy the Neumann condition (`LogAvgHyp.neumann_w`), and Green's identity
(`ParamDependence.neumannGreen_of_isSmoothConnectedDomain`) gives
`∫_Ω ψ₁ E = (μ₁ − λ₁) ∫_Ω w ψ₁` (`integral_mul_defect`). Hence `λ₁ ≤ μ₁`, and `λ₁ = μ₁` forces
`E = 0` almost everywhere (`lem_2_2_5_data`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.GilbargTrudinger ReactionDiffusionLib.LamLou.Internal.ParamDependence
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The defect `−d Δw − ĉ w − λ w` of `w = exp ∫_0^1 log φ dt`, `ĉ(x) = ∫_0^1 c(x, t) dt`. -/
@[expose] def defect (φ : E × ℝ → ℝ) (Du : E × ℝ → E →L[ℝ] ℝ)
    (uxx : Fin N → Fin N → E × ℝ → ℝ) (c : E × ℝ → ℝ) (d lam : ℝ) (x : E) : ℝ :=
  -(∑ i, d * D2w φ Du uxx i i x) - (∫ t in (0 : ℝ)..1, c (x, t)) * wAvg φ x - lam * wAvg φ x

namespace LogAvgHyp

variable {Ω : Set E} {O : Opens (E × ℝ)} {φ : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

/-- **The Neumann condition for `w`**: `p · ∇w = w ∫_0^1 Du·p / φ dt = 0` on `∂Ω`. -/
theorem neumann_w (h : LogAvgHyp Ω O φ Du uxx ut) {p : E → E}
    (hB : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) 1, Du (x, t) (p x) = 0) :
    ∀ x ∈ frontier Ω, ∑ i, p x i * Dw φ Du i x = 0 := by
  intro x hx
  have hxc : x ∈ closure Ω := frontier_subset_closure hx
  have hcont : ∀ i, IntervalIntegrable (fun t => dlog φ Du i (x, t)) volume 0 1 := fun i =>
    ((h.cont_dlog i).comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht => ⟨hxc, ht⟩).intervalIntegrable_of_Icc zero_le_one
  have e1 : ∑ i, p x i * Dw φ Du i x =
      wAvg φ x * ∫ t in (0 : ℝ)..1, ∑ i, p x i * dlog φ Du i (x, t) := by
    rw [intervalIntegral.integral_finsetSum fun i _ => (hcont i).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, Dw, G1]
    ring
  have e2 : ∫ t in (0 : ℝ)..1, ∑ i, p x i * dlog φ Du i (x, t) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le zero_le_one] at ht
    have e3 : ∑ i, p x i * dlog φ Du i (x, t) =
        (∑ i, p x i * Du (x, t) (EuclideanSpace.single i 1)) / φ (x, t) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [dlog, mul_div_assoc]
    rw [e3, Comparison.sum_mul_apply_single, hB x hx t ht, zero_div]
  rw [e1, e2]
  simp

end LogAvgHyp

/-- **Cross-multiplication with the elliptic eigenfunction.** For the principal eigenfunction
`ψ > 0` of `−d Δψ − ĉ ψ = μ ψ`, `n · ∇ψ = 0`: `ψ E` is integrable on `Ω` and
`∫_Ω ψ E = (μ − λ) ∫_Ω w ψ`. -/
theorem integral_mul_defect {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {O : Opens (E × ℝ)}
    {φ : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ} {uxx : Fin N → Fin N → E × ℝ → ℝ}
    {ut : E × ℝ → ℝ} (h : LogAvgHyp Ω O φ Du uxx ut)
    (hB : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) 1, Du (x, t) (inwardUnitNormal Ω x) = 0)
    {c : E × ℝ → ℝ} (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d lam μ : ℝ}
    {ψ : E → ℝ} {Dψ : Fin N → E → ℝ} {D2ψ : Fin N → Fin N → E → ℝ}
    (hψc : ContinuousOn ψ (closure Ω))
    (hψW : ∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q ψ Dψ D2ψ)
    (hψDc : ∀ i, ContinuousOn (Dψ i) (closure Ω))
    (hψL : ∀ᵐ x ∂(volume.restrict Ω),
      -(d * ∑ i, D2ψ i i x + (∫ t in (0 : ℝ)..1, c (x, t)) * ψ x) = μ * ψ x)
    (hψB : ∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Dψ i x = 0) :
    IntegrableOn (fun x => ψ x * defect φ Du uxx c d lam x) Ω ∧
      ∫ x in Ω, ψ x * defect φ Du uxx c d lam x = (μ - lam) * ∫ x in Ω, wAvg φ x * ψ x := by
  have hΩo : IsOpen Ω := h.isOpen
  have hΩb : Bornology.IsBounded Ω := h.bdd
  have G := neumannGreen_of_isSmoothConnectedDomain hΩ
  have hwW : ∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q (wAvg φ) (Dw φ Du)
      (D2w φ Du uxx) := fun q hq hq' => h.hasW2pWeakDerivs_w hq.le hq'.ne
  have hwB := h.neumann_w hB
  have g1 := G (wAvg φ) ψ (Dw φ Du) Dψ (D2w φ Du uxx) D2ψ hwW h.contOn_w h.contOn_Dw hwB hψW
    hψc hψDc
  have g2 := G ψ (wAvg φ) Dψ (Dw φ Du) D2ψ (D2w φ Du uxx) hψW hψc hψDc hψB hwW h.contOn_w
    h.contOn_Dw
  have hsym : ∫ x in Ω, ψ x * ∑ i, D2w φ Du uxx i i x =
      ∫ x in Ω, wAvg φ x * ∑ i, D2ψ i i x := by
    rw [g1, g2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hĉ : ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (closure Ω) :=
    continuousOn_timeInt h.bdd.isCompact_closure hcc
  have hi1 := integrableOn_mul_laplacian hΩo hΩb hwW hψc
  have hi4 := integrableOn_mul_laplacian hΩo hΩb hψW h.contOn_w
  have hi2 : IntegrableOn (fun x => (∫ t in (0 : ℝ)..1, c (x, t)) * wAvg φ x * ψ x) Ω :=
    integrableOn_of_continuousOn_closure hΩb ((hĉ.mul h.contOn_w).mul hψc)
  have hi3 : IntegrableOn (fun x => wAvg φ x * ψ x) Ω :=
    integrableOn_of_continuousOn_closure hΩb (h.contOn_w.mul hψc)
  have hfun : (fun x => ψ x * defect φ Du uxx c d lam x) = fun x =>
      -d * (ψ x * ∑ i, D2w φ Du uxx i i x) -
        (∫ t in (0 : ℝ)..1, c (x, t)) * wAvg φ x * ψ x - lam * (wAvg φ x * ψ x) := by
    funext x
    simp only [defect, ← Finset.mul_sum]
    ring
  have hint : IntegrableOn (fun x => ψ x * defect φ Du uxx c d lam x) Ω := by
    rw [hfun]
    exact ((hi1.const_mul _).sub hi2).sub (hi3.const_mul _)
  refine ⟨hint, ?_⟩
  have hA : ∫ x in Ω, ψ x * defect φ Du uxx c d lam x =
      -d * (∫ x in Ω, ψ x * ∑ i, D2w φ Du uxx i i x) -
        (∫ x in Ω, (∫ t in (0 : ℝ)..1, c (x, t)) * wAvg φ x * ψ x) -
          lam * ∫ x in Ω, wAvg φ x * ψ x := by
    have e1 := integral_sub (μ := volume.restrict Ω) ((hi1.const_mul (-d)).sub hi2)
      (hi3.const_mul lam)
    have e2 := integral_sub (μ := volume.restrict Ω) (hi1.const_mul (-d)) hi2
    simp only [Pi.sub_apply] at e1
    rw [hfun, e1, e2, integral_const_mul, integral_const_mul]
  have hL' : ∀ᵐ x ∂(volume.restrict Ω),
      μ * (wAvg φ x * ψ x) + (∫ t in (0 : ℝ)..1, c (x, t)) * wAvg φ x * ψ x =
        -d * (wAvg φ x * ∑ i, D2ψ i i x) := by
    filter_upwards [hψL] with x hx
    linear_combination (-wAvg φ x) * hx
  have hB' : μ * (∫ x in Ω, wAvg φ x * ψ x) +
      (∫ x in Ω, (∫ t in (0 : ℝ)..1, c (x, t)) * wAvg φ x * ψ x) =
        -d * ∫ x in Ω, wAvg φ x * ∑ i, D2ψ i i x := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi3.const_mul _) hi2]
    exact integral_congr_ae hL'
  rw [hA, hsym]
  linarith

/-- **Lemma 2.2.5, inequality and the defect in the equality case.** -/
theorem lem_2_2_5_data {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d : ℝ} (hd : 0 < d) {lam1 mu1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam1)
    (hmu1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (fun x => -inwardUnitNormal Ω x) 0 mu1) :
    ∃ (φ : E × ℝ → ℝ) (Du : E × ℝ → E →L[ℝ] ℝ) (uxx : Fin N → Fin N → E × ℝ → ℝ)
      (ut : E × ℝ → ℝ), LogAvgHyp Ω (cyl Ω hΩ.isOpen) φ Du uxx ut ∧
      (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        ut X - ∑ i, d * uxx i i X - c X * φ X = lam1 * φ X) ∧
      (∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) 1, Du (x, t) (inwardUnitNormal Ω x) = 0) ∧
      lam1 ≤ mu1 ∧
      (lam1 = mu1 → ∀ᵐ x ∂(volume.restrict Ω), defect φ Du uxx c d lam1 x = 0) := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  obtain ⟨φ, hφ, hφpos, -⟩ := hlam1
  obtain ⟨Du, uxx, ut, h, heq, hB⟩ := logAvgHyp_of_strong hΩo hΩb hφ hφpos
  have hB' : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) 1, Du (x, t) (inwardUnitNormal Ω x) = 0 :=
    fun x hx t ht => by simpa [map_neg] using hB (x, t) ⟨hx, ht⟩
  obtain ⟨ψ, Dψ, D2ψ, hψc, hψpos, hψW, hψDc, hψL, hψB⟩ := exists_neumann_eigenData hmu1
  obtain ⟨hint, hid⟩ := integral_mul_defect hΩ h hB' hcc (lam := lam1) hψc hψW hψDc hψL hψB
  have hE : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ defect φ Du uxx c d lam1 x := by
    filter_upwards [h.ae_ineq hd.le hcc heq] with x hx
    simp only [defect]
    linarith
  have hψE : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ ψ x * defect φ Du uxx c d lam1 x := by
    filter_upwards [hE, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
    exact mul_nonneg (hψpos x (subset_closure hxΩ)).le hx
  have hI : 0 < ∫ x in Ω, wAvg φ x * ψ x := by
    have hi3 : IntegrableOn (fun x => wAvg φ x * ψ x) Ω :=
      integrableOn_of_continuousOn_closure hΩb (h.contOn_w.mul hψc)
    have hpos : ∀ x ∈ Ω, 0 < wAvg φ x * ψ x := fun x hx =>
      mul_pos (h.w_pos x) (hψpos x (subset_closure hx))
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hΩo.measurableSet fun x hx => (hpos x hx).le) hi3]
    rw [Measure.restrict_apply' hΩo.measurableSet]
    have hsub : Ω ⊆ Function.support (fun x => wAvg φ x * ψ x) ∩ Ω :=
      fun x hx => ⟨(hpos x hx).ne', hx⟩
    exact (hΩo.measure_pos volume hΩ.nonempty).trans_le (measure_mono hsub)
  have hnn : 0 ≤ ∫ x in Ω, ψ x * defect φ Du uxx c d lam1 x := integral_nonneg_of_ae hψE
  refine ⟨φ, Du, uxx, ut, h, heq, hB', ?_, fun heq' => ?_⟩
  · rw [hid] at hnn
    by_contra hlt
    push Not at hlt
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 hlt) hI]
  · have hid0 : ∫ x in Ω, ψ x * defect φ Du uxx c d lam1 x = 0 := by
      rw [hid, heq', sub_self, zero_mul]
    have h0 := (integral_eq_zero_iff_of_nonneg_ae hψE hint).1 hid0
    filter_upwards [h0, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
    exact (mul_eq_zero.1 hx).resolve_left (hψpos x (subset_closure hxΩ)).ne'

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
