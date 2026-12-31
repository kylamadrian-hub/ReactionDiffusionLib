/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ResolventOp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.DiffusionCont
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContRep
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.DimZero
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Limit
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import ReactionDiffusionLib.LamLou.Internal.Comparison.Basic
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.Branch
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz

/-!
# Monotonicity of `μ_1` in the diffusion rate (Lam–Lou, Proposition 1.3.15)

Lam–Lou, Proposition 1.3.15 (p. 20): `μ_1 = μ_1(d)` is a smooth, nondecreasing function of the
diffusion rate `d > 0`, and `∂μ_1/∂d > 0` if moreover `c` is nonconstant or `p^0 ≢ 0`.

The derivative is computed from the cross identity (`ParamDependence.cross_identity_d`, the
book's (1.39)) between the eigenfunction `φ` at `d₀` and the continuous branch `φ_d` of
`Branch.lean`: `d₀ (μ_1(d) − μ_1(d₀)) ∫ φφ_d = (d − d₀)(μ_1(d₀) ∫ φφ_d + ∫ c φφ_d)`, so
`μ_1'(d₀) d₀ ∫ φ² = ∫ (c + μ_1(d₀)) φ² ≥ d₀ ∫ |∇φ|² ≥ 0` (`energy_le_of_robin_eigen`). Equality
forces `∇φ ≡ 0`; then `c ≡ −μ_1` in `Ω` and `p^0 φ = 0` on `∂Ω`.

## Main statements

* `deriv_mul_eq_of_branch`: the derivative formula
* `integral_pos_of_nonconst`: `∫ (c + μ_1) φ² > 0` if `c` is nonconstant or `p^0 ≢ 0`
* `lamlou_prop_1_3_15_internal`: the statement of `lamlou_prop_1_3_15`
-/

public section

open MeasureTheory Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal ENNReal ContDiff

namespace ReactionDiffusionLib.LamLou.Internal.DiffusionDependence

open PrincipalEigen ParamDependence

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- The data of a strong eigenfunction of (1.37), in the form of `ParamDependence`. -/
theorem robin_data {d μ : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun x => -inwardUnitNormal Ω x) p0 u (fun x => μ * u x)) :
    ∃ (Du : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
      (D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
      ContinuousOn u (closure Ω) ∧
      (∀ q : ℝ≥0∞, 1 < q → q < ⊤ → HasW2pWeakDerivs Ω q u Du D2u) ∧
      (∀ i, ContinuousOn (Du i) (closure Ω)) ∧
      (∀ᵐ x ∂(volume.restrict Ω), -(d * ∑ i, D2u i i x + c x * u x) = μ * u x) ∧
      ∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Du i x = p0 x * u x := by
  obtain ⟨hc, Du, D2u, hW, hDc, hL, hB⟩ := h
  refine ⟨Du, D2u, hc, hW, hDc, hL.mono fun x hx => ?_, fun x hx => ?_⟩
  · rw [← SmallDiffusion.strongOp_smul_one]; exact hx
  · have := hB x hx
    simp only [PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib] at this
    linarith

/-- The principal eigenvalue only sees `c` in `Ω`. -/
theorem isObliquePrincipalEigenvalue_congr_c (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hcg : EqOn c g Ω) {μ : ℝ} (h : IsObliquePrincipalEigenvalue Ω a b c p p0 μ) :
    IsObliquePrincipalEigenvalue Ω a b g p p0 μ := by
  obtain ⟨φ, h1, h2, h3, h4, ⟨δ, hδ, h5⟩, h6⟩ := h
  have cg : ∀ {u f}, IsObliqueStrongSolution Ω a b c p p0 u f →
      IsObliqueStrongSolution Ω a b g p p0 u f := fun h =>
    SmallDiffusion.isObliqueStrongSolution_congr_c hΩ hcg h
  have gc : ∀ {u f}, IsObliqueStrongSolution Ω a b g p p0 u f →
      IsObliqueStrongSolution Ω a b c p p0 u f := fun h =>
    SmallDiffusion.isObliqueStrongSolution_congr_c hΩ hcg.symm h
  refine ⟨φ, cg h1, h2, fun ψ hψ => h3 ψ (gc hψ), fun ⟨ψ, hψ⟩ => h4 ⟨ψ, gc hψ⟩,
    ⟨δ, hδ, fun μ' hμ' hne => h5 μ' ?_ hne⟩, fun μ' ψ hψ => h6 μ' ψ (gc hψ)⟩
  obtain ⟨u, v, hne', hu, hv⟩ := hμ'
  exact ⟨u, v, hne', gc hu, gc hv⟩

theorem extendClosure_add (f g : C(closure Ω, ℝ)) (x : EuclideanSpace ℝ (Fin N)) :
    extendClosure Ω (f + g) x = extendClosure Ω f x + extendClosure Ω g x := by
  by_cases hx : x ∈ closure Ω
  · simp [extendClosure_of_mem _ hx]
  · simp [extendClosure, hx]

theorem extendClosure_smul (t : ℝ) (f : C(closure Ω, ℝ)) (x : EuclideanSpace ℝ (Fin N)) :
    extendClosure Ω (t • f) x = t * extendClosure Ω f x := by
  by_cases hx : x ∈ closure Ω
  · simp [extendClosure_of_mem _ hx]
  · simp [extendClosure, hx]

theorem abs_extendClosure_le [CompactSpace (closure Ω)] (f : C(closure Ω, ℝ))
    (x : EuclideanSpace ℝ (Fin N)) : |extendClosure Ω f x| ≤ ‖f‖ := by
  by_cases hx : x ∈ closure Ω
  · rw [extendClosure_of_mem f hx, ← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
  · simp [extendClosure, hx]

/-- `f ↦ ∫_Ω w f` is a continuous linear functional on `C(Ω̄)` for `w` continuous on `Ω̄`. -/
theorem exists_weightCLM [CompactSpace (closure Ω)] (hΩb : Bornology.IsBounded Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : ContinuousOn w (closure Ω)) :
    ∃ L : C(closure Ω, ℝ) →L[ℝ] ℝ, ∀ f, L f = ∫ x in Ω, w x * extendClosure Ω f x := by
  have hint : ∀ f : C(closure Ω, ℝ), IntegrableOn (fun x => w x * extendClosure Ω f x) Ω :=
    fun f => integrableOn_of_continuousOn_closure hΩb (hw.mul (continuousOn_extendClosure f))
  have hint0 : IntegrableOn (fun x => |w x|) Ω := integrableOn_of_continuousOn_closure hΩb hw.abs
  let Ll : C(closure Ω, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x in Ω, w x * extendClosure Ω f x
      map_add' := fun f g => by
        rw [← integral_add (hint f) (hint g)]
        congr 1
        funext x
        rw [extendClosure_add]
        ring
      map_smul' := fun t f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1
        funext x
        rw [extendClosure_smul]
        ring }
  refine ⟨Ll.mkContinuous (∫ x in Ω, |w x|) fun f => ?_, fun f => rfl⟩
  have h := norm_integral_le_of_norm_le (hint0.mul_const ‖f‖)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_extendClosure_le f x) (abs_nonneg _))
  rw [integral_mul_const] at h
  exact h

/-- **The derivative of `μ_1`** (Lam–Lou, proof of Proposition 1.3.15). If `μ_1` is
differentiable at `d₀` and the eigenfunctions `φ_d` for `μ_1(d)` are continuous in `d` in
`C(Ω̄)` near `d₀`, `φ_{d₀} > 0`, then `μ_1'(d₀) d₀ ∫ φ² = ∫ (c + μ_1(d₀)) φ²` for `φ = φ_{d₀}`. -/
theorem deriv_mul_eq_of_branch (hΩ : IsSmoothConnectedDomain Ω)
    (hc : ContinuousOn c (closure Ω)) {μ1 : ℝ → ℝ} {d0 : ℝ} (hd0 : 0 < d0)
    (hdiff : DifferentiableAt ℝ μ1 d0) {Φ : ℝ → C(closure Ω, ℝ)} (hΦc : ContinuousAt Φ d0)
    (hΦpos : ∀ x, 0 < Φ d0 x)
    (hev : ∀ᶠ d in 𝓝 d0, ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
        (fun x => -inwardUnitNormal Ω x) p0 u (fun x => μ1 d * u x) ∧
      ∀ x : closure Ω, u x = Φ d x) :
    ∃ u0 : EuclideanSpace ℝ (Fin N) → ℝ,
      IsObliqueStrongSolution Ω (fun _ => d0 • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
        (fun x => -inwardUnitNormal Ω x) p0 u0 (fun x => μ1 d0 * u0 x) ∧
      (∀ x ∈ closure Ω, 0 < u0 x) ∧
      deriv μ1 d0 * (d0 * ∫ x in Ω, u0 x * u0 x) = ∫ x in Ω, (c x + μ1 d0) * (u0 x * u0 x) := by
  obtain ⟨hΩs, hΩc⟩ := isSmoothConnectedDomain_iff.1 hΩ
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 hΩb.isCompact_closure
  have hcb : Bornology.IsBounded (c '' Ω) :=
    (hΩb.isCompact_closure.image_of_continuousOn hc).isBounded.subset (image_mono subset_closure)
  have hcc : ContinuousOn c Ω := hc.mono subset_closure
  obtain ⟨u0, hu0, hu0Φ⟩ := hev.self_of_nhds
  have hu0pos : ∀ x ∈ closure Ω, 0 < u0 x := fun x hx => by
    rw [hu0Φ ⟨x, hx⟩]; exact hΦpos _
  refine ⟨u0, hu0, hu0pos, ?_⟩
  obtain ⟨Du0, D2u0, hu0c, hW0, hD0, hL0, hB0⟩ := robin_data hu0
  obtain ⟨L1, hL1⟩ := exists_weightCLM hΩb hu0c
  obtain ⟨L2, hL2⟩ := exists_weightCLM hΩb (hc.mul hu0c)
  set P : ℝ → ℝ := fun d => L1 (Φ d) with hP
  set I : ℝ → ℝ := fun d => L2 (Φ d) with hI
  have hPc : ContinuousAt P d0 := L1.continuous.continuousAt.comp hΦc
  have hIc : ContinuousAt I d0 := L2.continuous.continuousAt.comp hΦc
  have hext : ∀ d (u : EuclideanSpace ℝ (Fin N) → ℝ), (∀ x : closure Ω, u x = Φ d x) →
      ∀ x ∈ Ω, extendClosure Ω (Φ d) x = u x := fun d u hu x hx => by
    rw [extendClosure_of_mem _ (subset_closure hx), hu ⟨x, subset_closure hx⟩]
  have hP0 : P d0 = ∫ x in Ω, u0 x * u0 x := by
    simp only [hP, hL1]
    exact setIntegral_congr_fun hΩo.measurableSet fun x hx => by rw [hext d0 u0 hu0Φ x hx]
  have hI0 : I d0 = ∫ x in Ω, c x * (u0 x * u0 x) := by
    simp only [hI, hL2]
    refine setIntegral_congr_fun hΩo.measurableSet fun x hx => ?_
    rw [hext d0 u0 hu0Φ x hx, Pi.mul_apply]
    ring
  have hP0pos : 0 < P d0 := by
    rw [hP0]
    have hpp : ∀ x ∈ Ω, 0 < u0 x * u0 x := fun x hx =>
      mul_pos (hu0pos x (subset_closure hx)) (hu0pos x (subset_closure hx))
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx => (hpp x hx).le))
      (integrableOn_of_continuousOn_closure hΩb (hu0c.mul hu0c))]
    rw [inter_eq_right.2 fun x hx => (hpp x hx).ne']
    exact hΩo.measure_pos volume hΩc.nonempty
  set R : ℝ → ℝ := fun d => (μ1 d0 * P d + I d) / (d0 * P d) with hR
  have hRc : ContinuousAt R d0 :=
    ((continuousAt_const.mul hPc).add hIc).div (continuousAt_const.mul hPc)
      (mul_pos hd0 hP0pos).ne'
  -- the slope equals `R` near `d₀`
  have hslope : slope μ1 d0 =ᶠ[𝓝[≠] d0] R := by
    have hPev : ∀ᶠ d in 𝓝 d0, 0 < P d := hPc.eventually (lt_mem_nhds hP0pos)
    filter_upwards [nhdsWithin_le_nhds (hev.and (hPev.and (lt_mem_nhds hd0))),
      self_mem_nhdsWithin] with d ⟨⟨u, hu, huΦ⟩, hPd, hdpos⟩ hne
    obtain ⟨Du, D2u, huc, hW, hD, hL, hB⟩ := robin_data hu
    have hx := cross_identity_d hΩ hcc hcb hu0c hW0 hD0 hL0 hB0 huc hW hD hL hB
    have ePd : P d = ∫ x in Ω, u0 x * u x := by
      simp only [hP, hL1]
      exact setIntegral_congr_fun hΩo.measurableSet fun x hx => by rw [hext d u huΦ x hx]
    have eId : I d = ∫ x in Ω, c x * (u0 x * u x) := by
      simp only [hI, hL2]
      refine setIntegral_congr_fun hΩo.measurableSet fun x hx => ?_
      rw [hext d u huΦ x hx, Pi.mul_apply]
      ring
    rw [← ePd, ← eId] at hx
    have hdd : d - d0 ≠ 0 := sub_ne_zero.2 hne
    rw [slope_def_field, hR]
    simp only
    rw [div_eq_div_iff hdd (mul_pos hd0 hPd).ne']
    linear_combination hx
  have hderiv := hasDerivAt_iff_tendsto_slope.1 hdiff.hasDerivAt
  have hlim : Tendsto R (𝓝[≠] d0) (𝓝 (R d0)) := hRc.tendsto.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique (hderiv.congr' hslope) hlim
  rw [heq, hR, ← hP0]
  simp only
  have hint : ∫ x in Ω, (c x + μ1 d0) * (u0 x * u0 x) = I d0 + μ1 d0 * P d0 := by
    rw [hI0, hP0, ← integral_const_mul, ← integral_add]
    · exact setIntegral_congr_fun hΩo.measurableSet fun x _ => by ring
    · exact integrableOn_mul_of_bdd hΩo hΩb hcc hcb (hu0c.mul hu0c)
    · exact (integrableOn_of_continuousOn_closure hΩb (hu0c.mul hu0c)).const_mul _
  rw [hint]
  field_simp
  ring

/-- **`∫ (c + μ_1) φ² > 0`** when `c` is nonconstant in `Ω` or `p^0 ≢ 0` on `∂Ω`: otherwise the
energy inequality forces `∇φ ≡ 0`, hence (`Ω` connected) `φ` constant, `c ≡ −μ_1` in `Ω`, and
`p^0 φ = 0` on `∂Ω`. -/
theorem integral_pos_of_nonconst (hΩ : IsSmoothConnectedDomain Ω)
    (hc : ContinuousOn c (closure Ω)) (hp0n : ∀ x ∈ frontier Ω, 0 ≤ p0 x) {d μ : ℝ}
    (hd : 0 < d) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun x => -inwardUnitNormal Ω x) p0 u (fun x => μ * u x))
    (hpos : ∀ x ∈ closure Ω, 0 < u x)
    (hcond : (∃ x ∈ Ω, ∃ y ∈ Ω, c x ≠ c y) ∨ ∃ x ∈ frontier Ω, p0 x ≠ 0) :
    0 < ∫ x in Ω, (c x + μ) * (u x * u x) := by
  obtain ⟨hΩs, hΩc⟩ := isSmoothConnectedDomain_iff.1 hΩ
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  have hcb : Bornology.IsBounded (c '' Ω) :=
    (hΩb.isCompact_closure.image_of_continuousOn hc).isBounded.subset (image_mono subset_closure)
  have hcc : ContinuousOn c Ω := hc.mono subset_closure
  obtain ⟨Du, D2u, huc, hW, hDc, hL, hB⟩ := robin_data hu
  by_contra hle
  push Not at hle
  have hE := energy_le_of_robin_eigen hΩ hp0n hcc hcb hd huc hW hDc hL hB
  have hGc : ContinuousOn (fun x => ∑ i, Du i x * Du i x) (closure Ω) :=
    continuousOn_finsetSum _ fun i _ => (hDc i).mul (hDc i)
  have hnn : 0 ≤ ∫ x in Ω, ∑ i, Du i x * Du i x :=
    setIntegral_nonneg hΩo.measurableSet fun x _ =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hzero : ∫ x in Ω, ∑ i, Du i x * Du i x = 0 := by
    refine le_antisymm ?_ hnn
    by_contra h
    push Not at h
    have := mul_pos hd h
    linarith
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x _ =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg (Du i x)))
    (integrableOn_of_continuousOn_closure hΩb hGc)).1 hzero
  have hGz := Measure.eqOn_open_of_ae_eq hae hΩo (hGc.mono subset_closure) continuousOn_const
  have hDz : ∀ x ∈ Ω, ∀ i, Du i x = 0 := fun x hx i => by
    have h1 : ∑ i, Du i x * Du i x = 0 := hGz hx
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (Du i x)).1 h1 i
      (Finset.mem_univ i)
    exact mul_self_eq_zero.1 h2
  have hDz' : ∀ i, ∀ x ∈ closure Ω, Du i x = 0 := fun i =>
    EqOn.of_subset_closure (fun x hx => hDz x hx i) (hDc i) continuousOn_const subset_closure
      le_rfl
  rcases hcond with ⟨x, hx, y, hy, hxy⟩ | ⟨x, hx, hpx⟩
  · -- `u` is constant on `Ω`
    have hW2 := hW 2 (by norm_num) (by norm_num)
    have hF := Internal.hasFDerivAt_of_hasW2pWeakDerivs hΩo hW2 (huc.mono subset_closure)
      fun i => (hDc i).mono subset_closure
    have hfd : EqOn (fderiv ℝ u) 0 Ω := fun z hz => by
      rw [(hF z hz).fderiv]
      simp [hDz z hz]
    have hconst : ∀ z ∈ Ω, u z = u x := fun z hz =>
      hΩo.is_const_of_fderiv_eq_zero hΩc.isPreconnected
        (fun w hw => (hF w hw).differentiableAt.differentiableWithinAt) hfd hz hx
    set κ := u x with hκ
    have hκ0 : 0 < κ := hpos x (subset_closure hx)
    have huκ : u =ᵐ[volume.restrict Ω] fun _ => κ :=
      (ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun z hz => hconst z hz)
    have hWκ := Comparison.hasW2pWeakDerivs_of_contDiff hΩb (p := 2) (by norm_num)
      (contDiff_const (c := κ))
    have hD2 : ∀ i, D2u i i =ᵐ[volume.restrict Ω] fun _ => 0 := fun i => by
      have := HasW2pWeakDerivs.ae_eq_hess hΩo hW2 hWκ huκ i i
      refine this.trans (Eventually.of_forall fun z => ?_)
      simp [Comparison.classD2]
    have hcae : c =ᵐ[volume.restrict Ω] fun _ => -μ := by
      filter_upwards [hL, huκ, ae_all_iff.2 hD2] with z hz hzκ hz2
      simp only [hz2, Finset.sum_const_zero, mul_zero, zero_add, hzκ] at hz
      have : (c z + μ) * κ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hκ0.ne'
    have hceq := Measure.eqOn_open_of_ae_eq hcae hΩo hcc continuousOn_const
    exact hxy ((hceq hx).trans (hceq hy).symm)
  · have h1 := hB x hx
    simp only [hDz' _ x (frontier_subset_closure hx), mul_zero, Finset.sum_const_zero] at h1
    have hux := hpos x (frontier_subset_closure hx)
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact hpx h
    · exact absurd h hux.ne'

/-- **Lam–Lou, Proposition 1.3.15**, with the hypotheses of `lamlou_prop_1_3_15`. -/
theorem lamlou_prop_1_3_15_internal (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω) (hp0_nonneg : ∀ x ∈ closure Ω, 0 ≤ p0 x)
    (hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p0 x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p0) Ω)
    {μ1 : ℝ → ℝ}
    (hμ1 : ∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (μ1 d)) :
    ContDiffOn ℝ ∞ μ1 (Set.Ioi 0) ∧ MonotoneOn μ1 (Set.Ioi 0) ∧
      ((∃ x ∈ Ω, ∃ y ∈ Ω, c x ≠ c y) ∨ (∃ x ∈ frontier Ω, p0 x ≠ 0) →
        ∀ d : ℝ, 0 < d → 0 < deriv μ1 d) := by
  obtain ⟨hΩs, hΩc⟩ := isSmoothConnectedDomain_iff.1 hΩ
  have hΩo : IsOpen Ω := hΩs.isOpen
  rcases Nat.eq_zero_or_pos N with hN | hN
  · -- dimension zero: `μ_1(d) = −c(0)`
    subst hN
    have hΩu : Ω = univ := eq_univ_dim_zero hΩc.nonempty
    have hconst : ∀ d : ℝ, 0 < d → μ1 d = -c 0 := by
      intro d hd
      obtain ⟨φ, hφ, hpos, -⟩ := hμ1 d hd
      have h1 := (isObliqueStrongSolution_dim_zero_iff hΩu _ _).1 hφ
      have h2 : 0 < φ 0 := hpos 0 (by rw [hΩu, closure_univ]; exact mem_univ _)
      have : (μ1 d + c 0) * φ 0 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h h2.ne'
    refine ⟨contDiffOn_const.congr fun d hd => hconst d hd,
      fun a ha b hb _ => by rw [hconst a ha, hconst b hb], ?_⟩
    rintro (⟨x, -, y, -, hxy⟩ | ⟨x, hx, -⟩)
    · exact absurd (by rw [eq_zero_dim_zero x, eq_zero_dim_zero y]) hxy
    · rw [hΩu, frontier_univ] at hx
      exact absurd hx (notMem_empty x)
  -- `N ≥ 1`: replace `c` by its continuous extension `g` to `Ω̄`
  obtain ⟨K, hK⟩ := hc
  obtain ⟨g, hg, hgc⟩ := exists_continuousOn_closure_of_holder
    (M := (K : ℝ)) (α := (α : ℝ)) (by exact_mod_cast hα) fun x hx y hy => by
      rw [← Real.dist_eq]; exact hK.dist_le hx hy
  have hcg : EqOn c g Ω := fun x hx => (hgc hx).symm
  have hμg : ∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 g (fun x => -inwardUnitNormal Ω x) p0
      (μ1 d) := fun d hd => isObliquePrincipalEigenvalue_congr_c hΩo hcg (hμ1 d hd)
  have hp0n : ∀ x ∈ frontier Ω, 0 ≤ p0 x := fun x hx => hp0_nonneg x (frontier_subset_closure hx)
  obtain ⟨Kp, hKp, -⟩ := hp0.2.2
  have hp0L := exists_lipschitzOnWith_frontier hΩ hp0.1
    (fun x hx => (hp0.2.1.differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)) hKp
  have hbr := fun d (hd : 0 < d) => exists_smooth_branch_mu1 hN hΩ hg hp0n hp0L hμg hd
  have hderiv : ∀ d : ℝ, 0 < d → ∃ u0 : EuclideanSpace ℝ (Fin N) → ℝ,
      IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 g
        (fun x => -inwardUnitNormal Ω x) p0 u0 (fun x => μ1 d * u0 x) ∧
      (∀ x ∈ closure Ω, 0 < u0 x) ∧
      deriv μ1 d * (d * ∫ x in Ω, u0 x * u0 x) = ∫ x in Ω, (g x + μ1 d) * (u0 x * u0 x) := by
    intro d hd
    obtain ⟨hsm, Φ, hΦc, hΦpos, hev⟩ := hbr d hd
    exact deriv_mul_eq_of_branch hΩ hg hd (hsm.differentiableAt (by simp)) hΦc hΦpos hev
  have hP : ∀ (d : ℝ) (u0 : EuclideanSpace ℝ (Fin N) → ℝ), ContinuousOn u0 (closure Ω) →
      (∀ x ∈ closure Ω, 0 < u0 x) → 0 < ∫ x in Ω, u0 x * u0 x := fun d u0 hu0c hu0pos => by
    have hpp : ∀ x ∈ Ω, 0 < u0 x * u0 x := fun x hx =>
      mul_pos (hu0pos x (subset_closure hx)) (hu0pos x (subset_closure hx))
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx => (hpp x hx).le))
      (integrableOn_of_continuousOn_closure hΩs.isBounded (hu0c.mul hu0c))]
    rw [inter_eq_right.2 fun x hx => (hpp x hx).ne']
    exact hΩo.measure_pos volume hΩc.nonempty
  have hgb : Bornology.IsBounded (g '' Ω) :=
    (hΩs.isBounded.isCompact_closure.image_of_continuousOn hg).isBounded.subset
      (image_mono subset_closure)
  have hnonneg : ∀ d ∈ Ioi (0 : ℝ), 0 ≤ deriv μ1 d := by
    intro d hd
    have hd : 0 < d := hd
    obtain ⟨u0, hu0, hu0pos, hform⟩ := hderiv d hd
    obtain ⟨Du, D2u, huc, hW, hDc, hL, hB⟩ := robin_data hu0
    have hE := energy_le_of_robin_eigen hΩ hp0n (hg.mono subset_closure) hgb hd huc hW hDc hL hB
    have hnn : 0 ≤ ∫ x in Ω, ∑ i, Du i x * Du i x :=
      setIntegral_nonneg hΩo.measurableSet fun x _ =>
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hPd := hP d u0 huc hu0pos
    have h1 : 0 ≤ deriv μ1 d * (d * ∫ x in Ω, u0 x * u0 x) := by
      rw [hform]; nlinarith
    exact nonneg_of_mul_nonneg_left h1 (mul_pos hd hPd)
  have hsmooth : ∀ d ∈ Ioi (0 : ℝ), ContDiffAt ℝ ∞ μ1 d := fun d hd => (hbr d hd).1
  refine ⟨fun d hd => (hsmooth d hd).contDiffWithinAt, ?_, ?_⟩
  · refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun d hd => (hsmooth d hd).continuousAt.continuousWithinAt)
      (fun d hd =>
        ((hsmooth d (interior_subset hd)).differentiableAt (by simp)).differentiableWithinAt)
      fun d hd => hnonneg d (interior_subset hd)
  · intro hcond d hd
    have hcond' : (∃ x ∈ Ω, ∃ y ∈ Ω, g x ≠ g y) ∨ ∃ x ∈ frontier Ω, p0 x ≠ 0 := by
      rcases hcond with ⟨x, hx, y, hy, hxy⟩ | h
      · exact Or.inl ⟨x, hx, y, hy, by rwa [← hcg hx, ← hcg hy]⟩
      · exact Or.inr h
    obtain ⟨u0, hu0, hu0pos, hform⟩ := hderiv d hd
    have hpos := integral_pos_of_nonconst hΩ hg hp0n hd hu0 hu0pos hcond'
    have hPd := hP d u0 hu0.1 hu0pos
    rw [← hform] at hpos
    exact pos_of_mul_pos_left hpos (mul_pos hd hPd).le

end ReactionDiffusionLib.LamLou.Internal.DiffusionDependence

end
