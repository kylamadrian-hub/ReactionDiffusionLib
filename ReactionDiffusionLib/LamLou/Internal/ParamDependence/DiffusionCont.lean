/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.RobinGreen
public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.LargeDiffusion
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus

/-!
# Continuity of `μ_1` in the diffusion rate (towards Lam–Lou, Proposition 1.3.15)

For (1.37) `−dΔφ − cφ = μφ` in `Ω`, `n · ∇φ + p⁰ φ = 0` on `∂Ω`: if `(μ, φ)` and `(μ', φ')` are
principal eigenpairs at `d` and `d'`, Green's second identity
(`robinGreen_of_isSmoothConnectedDomain`, the book's (1.39)) gives the cross identity
`d μ' ∫ φφ' − d' μ ∫ φφ' = (d' − d) ∫ c φφ'`, hence
`|μ_1(d') − μ_1(d)| ≤ (|μ_1(d)| + sup |c|) |d' − d| / d` and `μ_1` is continuous on `(0, ∞)`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.exists_robin_eigenData`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.cross_identity_d`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.continuousOn_mu1_d`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.ParamDependence

open MeasureTheory Filter Set Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal ENNReal

variable {N : ℕ}

/-- The data of a principal eigenpair of (1.37) with Robin coefficient `p⁰`. -/
theorem exists_robin_eigenData {Ω : Set (EuclideanSpace ℝ (Fin N))} {d μ : ℝ}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun x => -inwardUnitNormal Ω x) p0 μ) :
    ∃ (φ : EuclideanSpace ℝ (Fin N) → ℝ) (Dφ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
      (D2φ : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
      ContinuousOn φ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < φ x) ∧
      (∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q φ Dφ D2φ) ∧
      (∀ i, ContinuousOn (Dφ i) (closure Ω)) ∧
      (∀ᵐ x ∂(volume.restrict Ω), -(d * ∑ i, D2φ i i x + c x * φ x) = μ * φ x) ∧
      ∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Dφ i x = p0 x * φ x := by
  obtain ⟨φ, ⟨hφc, Dφ, D2φ, hW, hDc, hL, hB⟩, hpos, -⟩ := h
  refine ⟨φ, Dφ, D2φ, hφc, hpos, hW, hDc, hL.mono fun x hx => ?_, fun x hx => ?_⟩
  · rw [← strongOp_smul_one]
    exact hx
  · have := hB x hx
    simp only [PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib] at this
    linarith

/-- Linearity of the set integral for three integrable functions vanishing a.e. in combination. -/
theorem lin3_of_ae {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ f₃ : EuclideanSpace ℝ (Fin N) → ℝ} (h₁ : IntegrableOn f₁ Ω) (h₂ : IntegrableOn f₂ Ω)
    (h₃ : IntegrableOn f₃ Ω) (a₁ a₂ a₃ : ℝ)
    (h : ∀ᵐ x ∂(volume.restrict Ω), a₁ * f₁ x + a₂ * f₂ x + a₃ * f₃ x = 0) :
    a₁ * (∫ x in Ω, f₁ x) + a₂ * (∫ x in Ω, f₂ x) + a₃ * (∫ x in Ω, f₃ x) = 0 := by
  have i1 : IntegrableOn (fun x => a₁ * f₁ x) Ω := h₁.const_mul _
  have i2 : IntegrableOn (fun x => a₂ * f₂ x) Ω := h₂.const_mul _
  have i3 : IntegrableOn (fun x => a₃ * f₃ x) Ω := h₃.const_mul _
  have i12 : IntegrableOn (fun x => a₁ * f₁ x + a₂ * f₂ x) Ω := i1.add i2
  have := integral_congr_ae h
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul] at this
  simpa using this

/-- **The cross identity in `d`** (from (1.39)): for principal eigenpairs `(μ, φ)` at `d` and
`(μ', φ')` at `d'` of (1.37), `d μ' ∫ φφ' − d' μ ∫ φφ' = (d' − d) ∫ c φφ'`. -/
theorem cross_identity_d {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}
    (hcc : ContinuousOn c Ω) (hcb : Bornology.IsBounded (c '' Ω)) {d d' μ μ' : ℝ}
    {φ φ' : EuclideanSpace ℝ (Fin N) → ℝ} {Dφ Dφ' : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2φ D2φ' : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφc : ContinuousOn φ (closure Ω))
    (hW : ∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q φ Dφ D2φ)
    (hDc : ∀ i, ContinuousOn (Dφ i) (closure Ω))
    (hL : ∀ᵐ x ∂(volume.restrict Ω), -(d * ∑ i, D2φ i i x + c x * φ x) = μ * φ x)
    (hB : ∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Dφ i x = p0 x * φ x)
    (hφc' : ContinuousOn φ' (closure Ω))
    (hW' : ∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q φ' Dφ' D2φ')
    (hDc' : ∀ i, ContinuousOn (Dφ' i) (closure Ω))
    (hL' : ∀ᵐ x ∂(volume.restrict Ω), -(d' * ∑ i, D2φ' i i x + c x * φ' x) = μ' * φ' x)
    (hB' : ∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Dφ' i x = p0 x * φ' x) :
    d * μ' * (∫ x in Ω, φ x * φ' x) - d' * μ * (∫ x in Ω, φ x * φ' x) =
      (d' - d) * ∫ x in Ω, c x * (φ x * φ' x) := by
  obtain ⟨hΩs, -⟩ := isSmoothConnectedDomain_iff.1 hΩ
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  have RG := robinGreen_of_isSmoothConnectedDomain hΩ p0 φ' φ Dφ' Dφ D2φ' D2φ
    (hW' 2 (by norm_num) (by norm_num)) hφc' hDc' hB' (hW 2 (by norm_num) (by norm_num)) hφc
    hDc hB
  have iA : IntegrableOn (fun x => φ x * ∑ i, D2φ' i i x) Ω :=
    integrableOn_mul_laplacian hΩo hΩb hW' hφc
  have iB : IntegrableOn (fun x => φ' x * ∑ i, D2φ i i x) Ω :=
    integrableOn_mul_laplacian hΩo hΩb hW hφc'
  have iC : IntegrableOn (fun x => c x * (φ x * φ' x)) Ω :=
    integrableOn_mul_of_bdd hΩo hΩb hcc hcb (hφc.mul hφc')
  have iP : IntegrableOn (fun x => φ x * φ' x) Ω :=
    integrableOn_of_continuousOn_closure hΩb (hφc.mul hφc')
  rw [integral_sub iA iB] at RG
  have E1 := lin3_of_ae iB iC iP d 1 μ (by
    filter_upwards [hL] with x hx
    linear_combination (-(φ' x)) * hx)
  have E2 := lin3_of_ae iA iC iP d' 1 μ' (by
    filter_upwards [hL'] with x hx
    linear_combination (-(φ x)) * hx)
  linear_combination d * E2 - d' * E1 - d * d' * RG

/-- **`μ_1` is locally Lipschitz in `d`**: with `|c| ≤ B` on `Ω`,
`|μ_1(d') − μ_1(d)| ≤ (|μ_1(d)| + B) |d' − d| / d`. -/
theorem abs_mu_d_sub_le {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    {B : ℝ} (hBc : ∀ x ∈ Ω, |c x| ≤ B) {d d' μ μ' : ℝ} (hd : 0 < d)
    (hμ : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun x => -inwardUnitNormal Ω x) p0 μ)
    (hμ' : IsObliquePrincipalEigenvalue Ω (fun _ => d' • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun x => -inwardUnitNormal Ω x) p0 μ') :
    |μ' - μ| ≤ (|μ| + B) * |d' - d| / d := by
  obtain ⟨hΩs, hΩc⟩ := isSmoothConnectedDomain_iff.1 hΩ
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  obtain ⟨K, hK⟩ := hc
  have hcc : ContinuousOn c Ω := hK.continuousOn hα
  have hcb := isBounded_image_of_holderOnWith hΩb hK
  obtain ⟨φ, Dφ, D2φ, hφc, hpos, hW, hDc, hL, hB⟩ := exists_robin_eigenData hμ
  obtain ⟨φ', Dφ', D2φ', hφc', hpos', hW', hDc', hL', hB'⟩ := exists_robin_eigenData hμ'
  have hx := cross_identity_d hΩ hcc hcb hφc hW hDc hL hB hφc' hW' hDc' hL' hB'
  set P := ∫ x in Ω, φ x * φ' x
  set I := ∫ x in Ω, c x * (φ x * φ' x)
  have iP : IntegrableOn (fun x => φ x * φ' x) Ω :=
    integrableOn_of_continuousOn_closure hΩb (hφc.mul hφc')
  have hpp : ∀ x ∈ Ω, 0 < φ x * φ' x := fun x hx =>
    mul_pos (hpos x (subset_closure hx)) (hpos' x (subset_closure hx))
  have hP : 0 < P := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx =>
        (hpp x hx).le)) iP]
    rw [inter_eq_right.2 fun x hx => (hpp x hx).ne']
    exact hΩo.measure_pos volume hΩc.nonempty
  have hI : |I| ≤ B * P := by
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_mul_of_bdd hΩo hΩb hcc hcb (hφc.mul hφc')).abs
      (iP.const_mul B) hΩo.measurableSet fun x hx => ?_
    rw [abs_mul, abs_of_pos (hpp x hx)]
    exact mul_le_mul_of_nonneg_right (hBc x hx) (hpp x hx).le
  have key : d * (μ' - μ) * P = (d' - d) * (μ * P + I) := by linear_combination hx
  have h1 : d * |μ' - μ| * P ≤ |d' - d| * ((|μ| + B) * P) := by
    have := congrArg abs key
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hd, abs_of_pos hP] at this
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |μ * P + I| ≤ |μ * P| + |I| := abs_add_le _ _
      _ ≤ |μ| * P + B * P := by rw [abs_mul, abs_of_pos hP]; linarith
      _ = (|μ| + B) * P := by ring
  rw [le_div_iff₀ hd]
  have h2 : |μ' - μ| * d * P ≤ (|μ| + B) * |d' - d| * P := by linarith
  have := le_of_mul_le_mul_right h2 hP
  linarith

/-- **`μ_1` is continuous on `(0, ∞)`** (Proposition 1.3.15's setting). -/
theorem continuousOn_mu1_d {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    {μ1 : ℝ → ℝ}
    (hμ1 : ∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (μ1 d)) :
    ContinuousOn μ1 (Set.Ioi 0) := by
  obtain ⟨hΩs, -⟩ := isSmoothConnectedDomain_iff.1 hΩ
  obtain ⟨K, hK⟩ := hc
  obtain ⟨B, hB⟩ := (isBounded_image_of_holderOnWith hΩs.isBounded hK).exists_norm_le
  have hBc : ∀ x ∈ Ω, |c x| ≤ B := fun x hx => by
    simpa [Real.norm_eq_abs] using hB _ (mem_image_of_mem c hx)
  intro d hd
  have hd : 0 < d := hd
  refine (Metric.continuousWithinAt_iff.2 fun ε hε => ?_)
  refine ⟨ε * d / (|μ1 d| + |B| + 1), by positivity, fun d' hd' hdd => ?_⟩
  have hd'0 : 0 < d' := hd'
  have h := abs_mu_d_sub_le hΩ hα ⟨K, hK⟩ hBc hd (hμ1 d hd) (hμ1 d' hd'0)
  rw [Real.dist_eq] at hdd ⊢
  calc |μ1 d' - μ1 d| ≤ (|μ1 d| + B) * |d' - d| / d := h
    _ ≤ (|μ1 d| + |B| + 1) * |d' - d| / d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith [le_abs_self B]) (abs_nonneg _)) hd.le
    _ < (|μ1 d| + |B| + 1) * (ε * d / (|μ1 d| + |B| + 1)) / d := by gcongr
    _ = ε := by field_simp

/-- **The energy inequality for (1.37) with `p⁰ ≥ 0`**: a principal eigenpair satisfies
`d ∫_Ω |∇φ|² ≤ ∫_Ω (c + μ) φ²` (the book's `−μ_1' ∫|φ_1|² = −∫|∇φ_1|² − ∫_{∂Ω} p⁰|φ_1|²`
computation, without the boundary integral). -/
theorem energy_le_of_robin_eigen {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}
    (hp0 : ∀ x ∈ frontier Ω, 0 ≤ p0 x) (hcc : ContinuousOn c Ω)
    (hcb : Bornology.IsBounded (c '' Ω)) {d μ : ℝ} (hd : 0 < d)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {Dφ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2φ : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφc : ContinuousOn φ (closure Ω))
    (hW : ∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q φ Dφ D2φ)
    (hDc : ∀ i, ContinuousOn (Dφ i) (closure Ω))
    (hL : ∀ᵐ x ∂(volume.restrict Ω), -(d * ∑ i, D2φ i i x + c x * φ x) = μ * φ x)
    (hB : ∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Dφ i x = p0 x * φ x) :
    d * ∫ x in Ω, ∑ i, Dφ i x * Dφ i x ≤ ∫ x in Ω, (c x + μ) * (φ x * φ x) := by
  obtain ⟨hΩs, -⟩ := isSmoothConnectedDomain_iff.1 hΩ
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  have hW2 := hW 2 (by norm_num) (by norm_num)
  have hE := integral_mul_laplacian_add_sq_nonpos hΩ hp0 hW2 hφc hDc hB
  have iA : IntegrableOn (fun x => φ x * ∑ i, D2φ i i x) Ω :=
    integrableOn_mul_laplacian hΩo hΩb hW hφc
  have iG : IntegrableOn (fun x => ∑ i, Dφ i x * Dφ i x) Ω :=
    integrableOn_of_continuousOn_closure hΩb
      (continuousOn_finsetSum _ fun i _ => (hDc i).mul (hDc i))
  have iC : IntegrableOn (fun x => c x * (φ x * φ x)) Ω :=
    integrableOn_mul_of_bdd hΩo hΩb hcc hcb (hφc.mul hφc)
  have iP : IntegrableOn (fun x => φ x * φ x) Ω :=
    integrableOn_of_continuousOn_closure hΩb (hφc.mul hφc)
  rw [integral_add iA iG] at hE
  have E := lin3_of_ae iA iC iP d 1 μ (by
    filter_upwards [hL] with x hx
    linear_combination (-(φ x)) * hx)
  have e : ∫ x in Ω, (c x + μ) * (φ x * φ x) =
      (∫ x in Ω, c x * (φ x * φ x)) + μ * ∫ x in Ω, φ x * φ x := by
    rw [← integral_const_mul, ← integral_add iC (iP.const_mul μ)]
    refine setIntegral_congr_fun hΩo.measurableSet fun x _ => ?_
    ring
  rw [e]
  have h := mul_le_mul_of_nonneg_left hE hd.le
  rw [mul_add, mul_zero] at h
  linarith

end ReactionDiffusionLib.LamLou.Internal.ParamDependence

end
