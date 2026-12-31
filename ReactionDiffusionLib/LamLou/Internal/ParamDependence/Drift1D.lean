/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.LargeDiffusion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p

/-!
# The drift problem on an interval: the cross identity (towards Lam–Lou, Lemma 1.3.20)

Lam–Lou, Lemma 1.3.20 (p. 27) concerns the principal eigenvalue `μ_1(α)` of
`dψ'' + αψ' + cψ + μ_1 ψ = 0` in `(0, L)`, `ψ'(0) = ψ'(L) = 0`; its proof refers to Lemma 8.3.7,
which multiplies by the weight `e^{αx/d}` and integrates by parts. This file proves the
identity behind both the continuity and the derivative of `μ_1` in `α`: if `(μ, ψ)` and
`(μ', v)` are eigenpairs for the drifts `α` and `α'`, then with `W = e^{α' x/d}`

`(μ' − μ) ∫_Ω W ψ v = −(α' − α) ∫_Ω W v ψ'`

(two applications of Green's identity, the operator `d(Wψ')'/W = dψ'' + α'ψ'` being symmetric for
the weight `W`). It holds on any bounded open `Ω ⊆ ℝ¹` with `NeumannGreen Ω`, in particular on
intervals (`neumannGreen_interval`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.hasW2pWeakDerivs_expWeight`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.exists_drift_eigenData`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.cross_identity`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.ParamDependence

open MeasureTheory Filter Set Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal ENNReal

/-- The weight `W(x) = e^{β x₀}` lies in `W^{2,q}(Ω)` on bounded `Ω ⊆ ℝ¹`, with `DW = βW`,
`D²W = β²W`. -/
theorem hasW2pWeakDerivs_expWeight {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩb : Bornology.IsBounded Ω) (β : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    HasW2pWeakDerivs Ω q (fun x => Real.exp (β * x 0)) (fun _ x => β * Real.exp (β * x 0))
      (fun _ _ x => β ^ 2 * Real.exp (β * x 0)) := by
  set p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hd : ∀ (k : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      HasFDerivAt (fun y => k * Real.exp (β * y 0)) ((k * (Real.exp (β * x 0) * β)) • p) x := by
    intro k x
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => β * y 0) (β • p) x :=
      p.hasFDerivAt.const_smul β
    have h2 := ((Real.hasDerivAt_exp (β * x 0)).comp_hasFDerivAt x h1).const_mul k
    convert h2 using 1
    · rfl
    · rw [smul_smul, smul_smul]
      congr 1
      ring
  have hi : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
  have hp1 : ∀ i : Fin 1, p (EuclideanSpace.single i 1) = 1 := fun i => by
    rw [hi i]
    simp [p]
  refine StrongMax.hasW2pWeakDerivs_of_fderiv hΩb hq ?_ (fun i x => ?_) (fun i => ?_)
    (fun i j x => ?_) (fun i j => ?_) (fun i j x => rfl)
  · intro x
    simpa using (hd 1 x).differentiableAt
  · have h := (hd 1 x).fderiv
    simp only [one_mul] at h
    rw [h]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hp1]
    ring
  · exact fun x => (hd β x).differentiableAt
  · rw [(hd β x).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hp1]
    ring
  · fun_prop

/-- The data of a principal eigenpair of the drift problem
`−dψ'' − αψ' − cψ = μψ`, `n · ∇ψ = 0` on `∂Ω` (Lemma 1.3.20's problem, `Ω ⊆ ℝ¹`). -/
theorem exists_drift_eigenData {Ω : Set (EuclideanSpace ℝ (Fin 1))} {d α μ : ℝ}
    {c : EuclideanSpace ℝ (Fin 1) → ℝ}
    (h : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => α • EuclideanSpace.single 0 1) c (fun x => -inwardUnitNormal Ω x) 0 μ) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (Dψ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (D2ψ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ),
      ContinuousOn ψ (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < ψ x) ∧
      (∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q ψ Dψ D2ψ) ∧
      (∀ i, ContinuousOn (Dψ i) (closure Ω)) ∧
      (∀ᵐ x ∂(volume.restrict Ω),
        -(d * ∑ i, D2ψ i i x + α * Dψ 0 x + c x * ψ x) = μ * ψ x) ∧
      ∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Dψ i x = 0 := by
  obtain ⟨ψ, ⟨hψc, Dψ, D2ψ, hW, hDc, hL, hB⟩, hpos, -⟩ := h
  refine ⟨ψ, Dψ, D2ψ, hψc, hpos, hW, hDc, hL.mono fun x hx => ?_, fun x hx => ?_⟩
  · rw [show μ * ψ x = (fun x => μ * ψ x) x from rfl, ← hx]
    simp [strongOp, Matrix.one_apply]
  · have := hB x hx
    simp only [PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib, Pi.zero_apply, zero_mul,
      add_zero, neg_eq_zero] at this
    exact this

/-- Linearity of the set integral for a combination of four integrable functions vanishing a.e. -/
theorem lin4_of_ae {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    {f₁ f₂ f₃ f₄ : EuclideanSpace ℝ (Fin 1) → ℝ} (h₁ : IntegrableOn f₁ Ω) (h₂ : IntegrableOn f₂ Ω)
    (h₃ : IntegrableOn f₃ Ω) (h₄ : IntegrableOn f₄ Ω) (a₁ a₂ a₃ a₄ : ℝ)
    (h : ∀ᵐ x ∂(volume.restrict Ω), a₁ * f₁ x + a₂ * f₂ x + a₃ * f₃ x + a₄ * f₄ x = 0) :
    a₁ * (∫ x in Ω, f₁ x) + a₂ * (∫ x in Ω, f₂ x) + a₃ * (∫ x in Ω, f₃ x) +
      a₄ * (∫ x in Ω, f₄ x) = 0 := by
  have i1 : IntegrableOn (fun x => a₁ * f₁ x) Ω := h₁.const_mul _
  have i2 : IntegrableOn (fun x => a₂ * f₂ x) Ω := h₂.const_mul _
  have i3 : IntegrableOn (fun x => a₃ * f₃ x) Ω := h₃.const_mul _
  have i4 : IntegrableOn (fun x => a₄ * f₄ x) Ω := h₄.const_mul _
  have i12 : IntegrableOn (fun x => a₁ * f₁ x + a₂ * f₂ x) Ω := i1.add i2
  have i123 : IntegrableOn (fun x => a₁ * f₁ x + a₂ * f₂ x + a₃ * f₃ x) Ω := i12.add i3
  have := integral_congr_ae h
  rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul] at this
  simpa using this

/-- **The cross identity** for the drift problem on `Ω ⊆ ℝ¹` (with `NeumannGreen Ω`): for
eigenpairs `(μ, ψ)` at drift `α` and `(μ', v)` at drift `α'`, and `W = e^{α' x₀/d}`,
`(μ' − μ) ∫_Ω W v ψ = −(α' − α) ∫_Ω W v ψ'`. -/
theorem cross_identity {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hG : NeumannGreen Ω) {d α α' μ μ' : ℝ} (hd : 0 < d)
    {c : EuclideanSpace ℝ (Fin 1) → ℝ} (hcc : ContinuousOn c Ω)
    (hcb : Bornology.IsBounded (c '' Ω)) {ψ v : EuclideanSpace ℝ (Fin 1) → ℝ}
    {Dψ Dv : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ}
    {D2ψ D2v : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hψc : ContinuousOn ψ (closure Ω))
    (hψW : ∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q ψ Dψ D2ψ)
    (hDψc : ∀ i, ContinuousOn (Dψ i) (closure Ω))
    (hψL : ∀ᵐ x ∂(volume.restrict Ω),
      -(d * ∑ i, D2ψ i i x + α * Dψ 0 x + c x * ψ x) = μ * ψ x)
    (hψB : ∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Dψ i x = 0)
    (hvc : ContinuousOn v (closure Ω))
    (hvW : ∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q v Dv D2v)
    (hDvc : ∀ i, ContinuousOn (Dv i) (closure Ω))
    (hvL : ∀ᵐ x ∂(volume.restrict Ω),
      -(d * ∑ i, D2v i i x + α' * Dv 0 x + c x * v x) = μ' * v x)
    (hvB : ∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Dv i x = 0) :
    (μ' - μ) * ∫ x in Ω, Real.exp (α' / d * x 0) * v x * ψ x =
      -((α' - α) * ∫ x in Ω, Real.exp (α' / d * x 0) * v x * Dψ 0 x) := by
  set β := α' / d with hβdef
  have hβ : d * β - α' = 0 := by rw [hβdef]; field_simp; ring
  set W : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => Real.exp (β * x 0) with hWdef
  have hWcont : Continuous W :=
    Real.continuous_exp.comp (continuous_const.mul
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous)
  have hWc : ContinuousOn W (closure Ω) := hWcont.continuousOn
  have hDWc : ∀ _ : Fin 1, ContinuousOn (fun x => β * W x) (closure Ω) := fun _ =>
    (continuous_const.mul hWcont).continuousOn
  have hWW := fun q (hq : 1 < q) (_ : q < ∞) => hasW2pWeakDerivs_expWeight hΩb β (q := q) hq.le
  -- Green's identity twice
  have I1 := hG ψ (fun x => W x * v x) Dψ _ D2ψ _ hψW hψc hDψc hψB
    (fun q hq hq' => PrincipalEigen.HasW2pWeakDerivs.mul_of_continuousOn hΩ hΩb (hWW q hq hq')
      (hvW q hq hq') hWc hDWc hvc hDvc) (hWc.mul hvc)
    (fun i => ((hDWc i).mul hvc).add (hWc.mul (hDvc i)))
  have I2 := hG v (fun x => W x * ψ x) Dv _ D2v _ hvW hvc hDvc hvB
    (fun q hq hq' => PrincipalEigen.HasW2pWeakDerivs.mul_of_continuousOn hΩ hΩb (hWW q hq hq')
      (hψW q hq hq') hWc hDWc hψc hDψc) (hWc.mul hψc)
    (fun i => ((hDWc i).mul hψc).add (hWc.mul (hDψc i)))
  simp only [Fin.sum_univ_one] at I1 I2
  -- integrability
  have cl : ∀ {f : EuclideanSpace ℝ (Fin 1) → ℝ}, ContinuousOn f (closure Ω) →
      IntegrableOn f Ω := fun hf => integrableOn_of_continuousOn_closure hΩb hf
  have iA1 : IntegrableOn (fun x => W x * v x * D2ψ 0 0 x) Ω := by
    simpa [Fin.sum_univ_one] using integrableOn_mul_laplacian hΩ hΩb hψW (hWc.mul hvc)
  have iA2 : IntegrableOn (fun x => W x * ψ x * D2v 0 0 x) Ω := by
    simpa [Fin.sum_univ_one] using integrableOn_mul_laplacian hΩ hΩb hvW (hWc.mul hψc)
  have iB1 : IntegrableOn (fun x => W x * v x * Dψ 0 x) Ω := cl ((hWc.mul hvc).mul (hDψc 0))
  have iB2 : IntegrableOn (fun x => W x * ψ x * Dv 0 x) Ω := cl ((hWc.mul hψc).mul (hDvc 0))
  have iC : IntegrableOn (fun x => c x * (W x * v x * ψ x)) Ω :=
    integrableOn_mul_of_bdd hΩ hΩb hcc hcb ((hWc.mul hvc).mul hψc)
  have iP : IntegrableOn (fun x => W x * v x * ψ x) Ω := cl ((hWc.mul hvc).mul hψc)
  have iX : IntegrableOn (fun x => W x * Dψ 0 x * Dv 0 x) Ω :=
    cl ((hWc.mul (hDψc 0)).mul (hDvc 0))
  have izero : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 1) => (0 : ℝ)) Ω :=
    integrableOn_zero
  -- the four integral identities
  have e1 := lin4_of_ae iA1 iB1 iC iP d α 1 μ (by
    filter_upwards [hψL] with x hx
    simp only [Fin.sum_univ_one] at hx
    linear_combination (-(W x * v x)) * hx)
  have e2 := lin4_of_ae iA2 iB2 iC iP d α' 1 μ' (by
    filter_upwards [hvL] with x hx
    simp only [Fin.sum_univ_one] at hx
    linear_combination (-(W x * ψ x)) * hx)
  have r1 : ∫ x in Ω, (β * Real.exp (β * x 0) * v x + W x * Dv 0 x) * Dψ 0 x =
      β * (∫ x in Ω, W x * v x * Dψ 0 x) + ∫ x in Ω, W x * Dψ 0 x * Dv 0 x := by
    rw [← integral_const_mul, ← integral_add (iB1.const_mul β) iX]
    congr 1
    ext x
    simp only [hWdef]
    ring
  have r2 : ∫ x in Ω, (β * Real.exp (β * x 0) * ψ x + W x * Dψ 0 x) * Dv 0 x =
      β * (∫ x in Ω, W x * ψ x * Dv 0 x) + ∫ x in Ω, W x * Dψ 0 x * Dv 0 x := by
    rw [← integral_const_mul, ← integral_add (iB2.const_mul β) iX]
    congr 1
    ext x
    simp only [hWdef]
    ring
  rw [r1] at I1
  rw [r2] at I2
  linear_combination e2 - e1 + d * I1 - d * I2 -
    ((∫ x in Ω, W x * v x * Dψ 0 x) - ∫ x in Ω, W x * ψ x * Dv 0 x) * hβ

/-- The interval `(0, L) ⊆ ℝ¹` is open, bounded and nonempty. -/
theorem interval1_props {L : ℝ} (hL : 0 < L) :
    IsOpen {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} ∧
      Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} ∧
      ({x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}).Nonempty := by
  set p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  refine ⟨(isOpen_lt continuous_const p.continuous).inter
    (isOpen_lt p.continuous continuous_const), ?_, ⟨EuclideanSpace.single 0 (L / 2), ?_⟩⟩
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨L, fun w hw => ?_⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs,
      Real.norm_eq_abs, abs_abs, abs_le]
    rcases hw with ⟨h1, h2⟩
    constructor <;> linarith
  · constructor <;> simp <;> linarith

/-- **Local Lipschitz bound** for `μ_1(α)` in Lemma 1.3.20's setting: for every `α` there is `K`
with `|μ_1(α') − μ_1(α)| ≤ K |α' − α|` for all `α'` (from `cross_identity`,
`K = sup |ψ_α'| / min ψ_α`). In particular `μ_1` is continuous. -/
theorem exists_lipschitz_mu1 {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : Ω = {x | 0 < x 0 ∧ x 0 < L})
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 L)) {μ1 : ℝ → ℝ}
    (hμ1 : ∀ α : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => α • EuclideanSpace.single 0 1) (fun x => c (x 0))
      (fun x => -inwardUnitNormal Ω x) 0 (μ1 α)) (α : ℝ) :
    ∃ K : ℝ, ∀ α' : ℝ, |μ1 α' - μ1 α| ≤ K * |α' - α| := by
  obtain ⟨hΩo, hΩb, hne⟩ := interval1_props hL
  rw [← hΩ] at hΩo hΩb hne
  have hG : NeumannGreen Ω := hΩ ▸ neumannGreen_interval hL
  have hmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin 1) => x 0) Ω (Set.Icc 0 L) := by
    intro x hx
    rw [hΩ] at hx
    exact ⟨hx.1.le, hx.2.le⟩
  have hp : Continuous fun x : EuclideanSpace ℝ (Fin 1) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous
  have hcc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 1) => c (x 0)) Ω :=
    hc_cont.comp hp.continuousOn hmaps
  have hcb : Bornology.IsBounded ((fun x : EuclideanSpace ℝ (Fin 1) => c (x 0)) '' Ω) := by
    refine ((isCompact_Icc.image_of_continuousOn hc_cont).isBounded).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem c (hmaps hx)
  obtain ⟨ψ, Dψ, D2ψ, hψc, hψpos, hψW, hDψc, hψL, hψB⟩ := exists_drift_eigenData (hμ1 α)
  obtain ⟨M, hM⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn (hDψc 0)
  obtain ⟨x0, hx0, hmin⟩ := hΩb.isCompact_closure.exists_isMinOn
    (hne.mono subset_closure) hψc
  have hm0 : 0 < ψ x0 := hψpos x0 hx0
  refine ⟨M / ψ x0, fun α' => ?_⟩
  obtain ⟨v, Dv, D2v, hvc, hvpos, hvW, hDvc, hvL, hvB⟩ := exists_drift_eigenData (hμ1 α')
  have hx := cross_identity hΩo hΩb hG hd hcc hcb hψc hψW hDψc hψL hψB hvc hvW hDvc hvL hvB
  set W : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => Real.exp (α' / d * x 0)
  have hWcont : Continuous W :=
    Real.continuous_exp.comp (continuous_const.mul hp)
  have hx' : (μ1 α' - μ1 α) * ∫ x in Ω, W x * v x * ψ x =
      -((α' - α) * ∫ x in Ω, W x * v x * Dψ 0 x) := hx
  have iP : IntegrableOn (fun x => W x * v x * ψ x) Ω :=
    integrableOn_of_continuousOn_closure hΩb ((hWcont.continuousOn.mul hvc).mul hψc)
  have iB : IntegrableOn (fun x => W x * v x * Dψ 0 x) Ω :=
    integrableOn_of_continuousOn_closure hΩb ((hWcont.continuousOn.mul hvc).mul (hDψc 0))
  have hPpos : 0 < ∫ x in Ω, W x * v x * ψ x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx =>
        (mul_pos (mul_pos (Real.exp_pos _) (hvpos x (subset_closure hx)))
          (hψpos x (subset_closure hx))).le)) iP]
    rw [inter_eq_right.2 fun x hx => (mul_pos (mul_pos (Real.exp_pos _)
      (hvpos x (subset_closure hx))) (hψpos x (subset_closure hx))).ne']
    exact hΩo.measure_pos volume hne
  have hBle : |∫ x in Ω, W x * v x * Dψ 0 x| ≤ M / ψ x0 * ∫ x in Ω, W x * v x * ψ x := by
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on iB.abs (iP.const_mul _) hΩo.measurableSet fun x hx => ?_
    have hWv : 0 < W x * v x := mul_pos (Real.exp_pos _) (hvpos x (subset_closure hx))
    have hDx : |Dψ 0 x| ≤ M := by
      have := hM x (subset_closure hx)
      rwa [Real.norm_eq_abs] at this
    have hψx : ψ x0 ≤ ψ x := hmin (subset_closure hx)
    rw [abs_mul, abs_of_pos hWv]
    calc W x * v x * |Dψ 0 x| ≤ W x * v x * M := by gcongr
      _ = W x * v x * (M / ψ x0 * ψ x0) := by field_simp
      _ ≤ W x * v x * (M / ψ x0 * ψ x) := by
          have hM0 : 0 ≤ M := (abs_nonneg _).trans hDx
          gcongr
      _ = M / ψ x0 * (W x * v x * ψ x) := by ring
  have key : |μ1 α' - μ1 α| * ∫ x in Ω, W x * v x * ψ x ≤
      (M / ψ x0 * |α' - α|) * ∫ x in Ω, W x * v x * ψ x := by
    have h1 : |μ1 α' - μ1 α| * ∫ x in Ω, W x * v x * ψ x =
        |α' - α| * |∫ x in Ω, W x * v x * Dψ 0 x| := by
      rw [← abs_of_pos hPpos, ← abs_mul, hx', abs_neg, abs_mul]
    rw [h1]
    calc |α' - α| * |∫ x in Ω, W x * v x * Dψ 0 x|
        ≤ |α' - α| * (M / ψ x0 * ∫ x in Ω, W x * v x * ψ x) := by gcongr
      _ = (M / ψ x0 * |α' - α|) * ∫ x in Ω, W x * v x * ψ x := by ring
  exact le_of_mul_le_mul_right key hPpos

/-- In Lemma 1.3.20's setting, `μ_1` is continuous in the drift `α`. -/
theorem continuous_mu1 {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : Ω = {x | 0 < x 0 ∧ x 0 < L})
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 L)) {μ1 : ℝ → ℝ}
    (hμ1 : ∀ α : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => α • EuclideanSpace.single 0 1) (fun x => c (x 0))
      (fun x => -inwardUnitNormal Ω x) 0 (μ1 α)) : Continuous μ1 := by
  rw [continuous_iff_continuousAt]
  intro α
  obtain ⟨K, hK⟩ := exists_lipschitz_mu1 hL hd hΩ hc_cont hμ1 α
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / (|K| + 1), by positivity, fun α' hα' => ?_⟩
  rw [Real.dist_eq] at hα' ⊢
  calc |μ1 α' - μ1 α| ≤ K * |α' - α| := hK α'
    _ ≤ |K| * |α' - α| := by gcongr; exact le_abs_self K
    _ ≤ (|K| + 1) * |α' - α| := by gcongr; linarith
    _ < (|K| + 1) * (ε / (|K| + 1)) := by gcongr
    _ = ε := by field_simp

end ReactionDiffusionLib.LamLou.Internal.ParamDependence

end
