/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SrcClass
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.LocalWMP
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Rem222
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Lem221Parts
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ClassicalW21
import ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.Data
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.WMPSource
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Items
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds


/-!
# A lower bound for the periodic principal eigenvalue from a smooth supersolution (internal)

Used for Lam–Lou, Lemma 2.2.8 (lower half). If `V` is smooth on `ℝᴺ × ℝ`, positive on
`Ω̄ × [0, 1]`, `V(·, 1) = e^{−μ} V(·, 0)` on `Ω̄`, `V_t − d ΔV − c V ≥ 0` in `Ω × (0, 1)` and
`n · ∇V ≥ 0` on `∂Ω × (0, 1]`, then `μ ≤ λ₁` (`le_of_super`).

Proof: with the principal eigenfunction `φ₁` and `k = max φ₁(·, 0)/V(·, 0)`, the function
`z = k⁻¹ e^{−λ₁ t} φ₁ − V` is a strong subsolution with a nonpositive source and
`n · ∇z ≤ 0`, and `z(·, 0) ≤ 0`; the weak maximum principle with a source
(`Ch02Evol.wmp_source`) gives `z(·, 1) ≤ 0`, which at a maximizer of `φ₁(·, 0)/V(·, 0)` reads
`e^{−λ₁} ≤ e^{−μ}`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped ContDiff NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The time derivative `V_t`. -/
@[expose] def tder (V : E × ℝ → ℝ) (X : E × ℝ) : ℝ := fderiv ℝ V X ((0 : E), (1 : ℝ))

/-- The spatial derivative `D_i V`. -/
@[expose] def xder (V : E × ℝ → ℝ) (i : Fin N) (X : E × ℝ) : ℝ :=
  fderiv ℝ V X (EuclideanSpace.single i 1, 0)

/-- The second spatial derivative `D_l D_i V`. -/
@[expose] def xxder (V : E × ℝ → ℝ) (i l : Fin N) (X : E × ℝ) : ℝ :=
  fderiv ℝ (xder V i) X (EuclideanSpace.single l 1, 0)

theorem contDiff_xder {V : E × ℝ → ℝ} (hV : ContDiff ℝ ∞ V) (i : Fin N) :
    ContDiff ℝ ∞ (xder V i) :=
  (hV.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- **Smooth functions are strong solutions** on bounded open sets, with their classical
derivatives. -/
theorem strongSol_smooth {V : E × ℝ → ℝ} (hV : ContDiff ℝ ∞ V) {Q : Set (E × ℝ)}
    (hQo : IsOpen Q) (hQc : IsCompact (closure Q)) (q : ℝ) (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : E × ℝ → E) (c : E × ℝ → ℝ) :
    IsParabolicStrongSolution q Q a b c (fun X => tder V X -
      ∑ i, ∑ j, a X i j * xxder V i j X - ∑ i, b X i * xder V i X - c X * V X) V := by
  have hd : Differentiable ℝ V := hV.differentiable (by simp)
  have hfc : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by simp)
  have hxd : ∀ i, Differentiable ℝ (xder V i) := fun i =>
    (contDiff_xder hV i).differentiable (by simp)
  have hxxc : ∀ i l, Continuous (xxder V i l) := fun i l =>
    ((contDiff_xder hV i).continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨tder V, xder V, xxder V, Ch01KS.isW21pSobolev_of_classical hQo hQc subset_closure
    hV.continuous.continuousOn (hfc.clm_apply continuous_const).continuousOn
    (fun i => (hfc.clm_apply continuous_const).continuousOn) (fun i l => (hxxc i l).continuousOn)
    (fun X _ => (hd X).hasFDerivAt.hasLineDerivAt _)
    (fun X _ i => (hd X).hasFDerivAt.hasLineDerivAt _)
    (fun X _ i l => (hxd i X).hasFDerivAt.hasLineDerivAt _), Eventually.of_forall fun X => rfl⟩

/-- **The comparison step**: `κ w ≤ V` at `t = 0` gives `κ w ≤ V` at `t = 1`, for a solution `w`
and a smooth supersolution `V` with `n · ∇V ≥ 0`. -/
theorem comp_step (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {d : ℝ}
    {cc : E × ℝ → ℝ} {lam0 Λ' : ℝ} (hlam0 : 0 < lam0) (hΛ' : 0 ≤ Λ')
    (hco : Ch01Huska.CoeffBdOn (Ω ×ˢ Ioo 0 1) lam0 Λ'
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 cc) {w : E × ℝ → ℝ}
    (hv : Ch03Per.IsSrcSol Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun X => -inwardUnitNormal Ω X.1) cc 0 0 1 (fun _ => 0) w)
    {V : E × ℝ → ℝ} (hV : ContDiff ℝ ∞ V)
    (hsup : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, 0 ≤ tder V X - d * ∑ i, xxder V i i X - cc X * V X)
    (hbc : ∀ X ∈ frontier Ω ×ˢ Ioc (0 : ℝ) 1, 0 ≤ fderiv ℝ V X (-inwardUnitNormal Ω X.1, 0))
    {κ : ℝ} (h0 : ∀ x ∈ closure Ω, κ * w (x, 0) ≤ V (x, 0)) :
    ∀ x ∈ closure Ω, κ * w (x, 1) ≤ V (x, 1) := by
  have hΩs := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hSm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioo
  have hfV : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, 0 ≤ tder V X -
      ∑ i, ∑ j, (fun _ : E × ℝ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) X i j * xxder V i j X -
      ∑ i, (0 : E × ℝ → E) X i * xder V i X - cc X * V X := fun X hX => by
    have h1 := hsup X hX
    have e : ∑ i, ∑ j, (fun _ : E × ℝ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) X i j *
        xxder V i j X = d * ∑ i, xxder V i i X := by
      simp [Matrix.one_apply, Finset.mul_sum]
    simp only [e, Pi.zero_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    exact h1
  obtain ⟨Dw, hDwc, hDwd, hBw⟩ := hv.grad
  have hfc : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by simp)
  have hDVd : ∀ X : E × ℝ, HasFDerivAt (fun y => V (y, X.2))
      ((fderiv ℝ V X).comp (ContinuousLinearMap.inl ℝ E ℝ)) X.1 := fun X => by
    have h1 := ((hV.differentiable (by simp)) X).hasFDerivAt
    have h2 : HasFDerivAt (fun y : E => (y, X.2)) (ContinuousLinearMap.inl ℝ E ℝ) X.1 :=
      (hasFDerivAt_id X.1).prodMk (hasFDerivAt_const X.2 X.1)
    exact h1.comp X.1 h2
  set DV : E × ℝ → E →L[ℝ] ℝ := fun X => (fderiv ℝ V X).comp (ContinuousLinearMap.inl ℝ E ℝ)
    with hDV
  set z : E × ℝ → ℝ := fun X => κ * w X - V X with hz
  set fV : E × ℝ → ℝ := fun X => tder V X -
      ∑ i, ∑ j, (fun _ : E × ℝ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) X i j * xxder V i j X -
      ∑ i, (0 : E × ℝ → E) X i * xder V i X - cc X * V X with hfVdef
  have hzsub : ∀ Q' : Set (E × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 1 → IsParabolicStrongSubsolution ((N : ℝ) + 1) Q'
        (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 cc (fun X => κ * 0 - fV X) z :=
    fun Q' h1 h2 h3 => Ch01Harnack.strongSol_sub (Ch03Per.strongSol_comb' κ
      (hv.strong Q' h1 h2 h3) (strongSol_smooth hV h1 h2 _ _ _ cc))
  have hfz : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)), κ * 0 - fV X ≤ 0 := by
    filter_upwards [ae_restrict_mem hSm] with X hX
    have := hfV X hX
    linarith
  have hDVc : Continuous DV := hfc.clm_comp continuous_const
  have hDc : ContinuousOn (fun X => κ • Dw X - DV X) (closure Ω ×ˢ Ioc 0 1) := by
    have h1 : ContinuousOn (fun X => κ • Dw X) (closure Ω ×ˢ Ioc 0 1) := hDwc.const_smul κ
    exact h1.sub hDVc.continuousOn
  have hDzd : ∀ X ∈ Ω ×ˢ Ioc (0 : ℝ) 1,
      HasFDerivAt (fun y => z (y, X.2)) (κ • Dw X - DV X) X.1 := fun X hX =>
    ((hDwd X hX).const_mul κ).sub (hDVd X)
  have hBz : ∀ X ∈ frontier Ω ×ˢ Ioc (0 : ℝ) 1,
      (κ • Dw X - DV X) (-inwardUnitNormal Ω X.1) + (0 : E × ℝ → ℝ) X * z X ≤ 0 :=
    fun X hX => by
      have h1 := hBw X hX
      have h2 := hbc X hX
      simp only [Pi.zero_apply, zero_mul, add_zero] at h1 ⊢
      rw [sub_apply, smul_apply, smul_eq_mul, h1,
        mul_zero, zero_sub, hDV, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        neg_nonpos]
      exact h2
  have hobl : ∀ X ∈ frontier Ω ×ˢ Ioc (0 : ℝ) 1,
      0 < inner ℝ ((fun X : E × ℝ => -inwardUnitNormal Ω X.1) X) (-inwardUnitNormal Ω X.1) ∧
        0 ≤ (0 : E × ℝ → ℝ) X := fun X hX =>
    ⟨SmallDiffusion.inner_normal_pos hΩ X.1 hX.1, le_rfl⟩
  have h0z : ∀ x ∈ closure Ω, z (x, 0) ≤ 0 := fun x hx => by
    have := h0 x hx
    simp only [hz]
    linarith
  have hzc : ContinuousOn z (closure Ω ×ˢ Icc 0 1) :=
    (continuousOn_const.mul hv.cont).sub hV.continuous.continuousOn
  clear_value z fV DV
  have h := Ch02Evol.wmp_source (Ω := Ω) (τ := 0) (T := 1)
    (a := fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) (b := 0) (c := cc)
    (p := fun X => -inwardUnitNormal Ω X.1) (p0 := 0) (M := 0) (u := z)
    (f := fun X => κ * 0 - fV X) (Du := fun X => κ • Dw X - DV X) (k := Λ') (F := 0)
    hN hΩs hlam0 hco hΛ' (fun X hX => (le_abs_self _).trans (hco.hbd X hX).2.2) hzc hzsub
    le_rfl hfz hDc hDzd hBz hobl le_rfl h0z
  intro x hx
  have h1 := h x hx 1 ⟨zero_le_one, le_rfl⟩
  have e : Real.exp (Λ' * (1 - 0)) * (0 + 0 * (1 - 0)) = 0 := by ring
  rw [e, hz] at h1
  exact sub_nonpos.1 h1

/-- **Lower bound from a smooth supersolution** (`N ≥ 1`). -/
theorem le_of_super (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d) {lam : ℝ}
    (hlam : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0 lam)
    {V : E × ℝ → ℝ} (hV : ContDiff ℝ ∞ V) (hVpos : ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 < V X)
    {μ : ℝ} (hV1 : ∀ x ∈ closure Ω, V (x, 1) = Real.exp (-μ) * V (x, 0))
    (hsup : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, 0 ≤ tder V X - d * ∑ i, xxder V i i X - c X * V X)
    (hbc : ∀ X ∈ frontier Ω ×ˢ Ioc (0 : ℝ) 1, 0 ≤ fderiv ℝ V X (-inwardUnitNormal Ω X.1, 0)) :
    μ ≤ lam := by
  have hset := Ch02Qual.neumann_setting hΩ hd hcc
  have hK : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hne : (closure Ω).Nonempty := hΩ.nonempty.mono subset_closure
  obtain ⟨φ, hφ, hφpos, -⟩ := hlam
  have hφc : ContinuousOn φ (closure Ω ×ˢ Icc 0 1) := hφ.2.1.1
  have hper1 := Ch02Qual.eq_one_closure hφc hφ.2.2.2
  have hv := Ch02Qual.srcSol_mul hφ (m := fun _ => 0) contDiff_const
  obtain ⟨lam0, Λ', hlam0, hΛ', hco⟩ := Ch02Qual.coeffBdOn_sub hset
    (fun x hx t => ⟨rfl, rfl, hcper x hx t⟩) (m := fun _ => 0) continuous_const
  have h0c : ∀ {f : E × ℝ → ℝ}, ContinuousOn f (closure Ω ×ˢ Icc 0 1) →
      ContinuousOn (fun x => f (x, 0)) (closure Ω) := fun hf =>
    hf.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, le_rfl, zero_le_one⟩
  have hV0 : ∀ x ∈ closure Ω, 0 < V (x, 0) := fun x hx => hVpos _ ⟨hx, le_rfl, zero_le_one⟩
  obtain ⟨x₀, hx₀, hmax⟩ := Ch02Eig.exists_ratio_max hK hne (h0c hφc)
    (h0c hV.continuous.continuousOn) hV0
  obtain ⟨k, hk⟩ : ∃ k, k = φ (x₀, 0) / V (x₀, 0) := ⟨_, rfl⟩
  have hkpos : 0 < k := hk ▸ div_pos (hφpos _ ⟨hx₀, le_rfl, zero_le_one⟩) (hV0 x₀ hx₀)
  have hφ0 : φ (x₀, 0) = k * V (x₀, 0) := by rw [hk, div_mul_cancel₀ _ (hV0 x₀ hx₀).ne']
  have h := comp_step hN hΩ hlam0 hΛ' hco hv hV (fun X hX => by simpa using hsup X hX) hbc
    (κ := k⁻¹) (fun x hx => by
      have h1 := hmax x hx
      rw [← hk] at h1
      simp only [mul_zero, intervalIntegral.integral_same, sub_zero, Real.exp_zero, one_mul]
      rw [inv_mul_le_iff₀ hkpos]
      exact h1) x₀ hx₀
  simp only [mul_one, intervalIntegral.integral_zero, sub_zero, ← hper1 x₀ hx₀, hV1 x₀ hx₀,
    hφ0] at h
  have e2 : k⁻¹ * (Real.exp (-lam) * (k * V (x₀, 0))) = Real.exp (-lam) * V (x₀, 0) := by
    field_simp
  rw [e2] at h
  have h2 := le_of_mul_le_mul_right h (hV0 x₀ hx₀)
  rw [Real.exp_le_exp] at h2
  exact neg_le_neg_iff.1 h2

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
