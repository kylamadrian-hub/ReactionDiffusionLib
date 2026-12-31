/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.GreenDual
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225If
import ReactionDiffusionLib.LamLou.Internal.Ch02Freq.Rem2215Le
import Mathlib.Analysis.Calculus.Deriv.Inv
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongMollify

/-!
# The ground state substitution (internal)

Lam–Lou, Remark 2.2.15 (p. 50), first part. The principal eigenfunction `ψ₁ > 0` of the
Neumann problem `−Δψ₁ − ĉ ψ₁ = μ₁ ψ₁` is regarded as a time-independent periodic solution
(`exists_ground`: `PerData` and `Δψ₁ = −(ĉ + μ₁) ψ₁` a.e.). For any `ψ` with continuous classical
spatial gradient, Green's identity with the multiplier `ψ² / ψ₁` gives
`∫∫ ∇ψ₁ · ∇(ψ² / ψ₁) = ∫∫ (ĉ + μ₁) ψ²` (`ground_identity`), and pointwise
`|∇ψ|² − ∇ψ₁ · ∇(ψ² / ψ₁) = |∇ψ − (ψ / ψ₁) ∇ψ₁|² ≥ 0` (`ground_pointwise`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Lim

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- **The elliptic eigenfunction as a time-independent periodic solution**: `PerData` for
`(x, t) ↦ ψ₁(x)` and `Δψ₁ = −(ĉ + μ₁) ψ₁` a.e. on `Ω × (0, 1)`. -/
theorem exists_ground {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {ĉ : E → ℝ} {mu1 : ℝ}
    {ψ₁ : E → ℝ}
    (hψ₁ : IsObliqueStrongSolution Ω (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 ĉ
      (fun x => -inwardUnitNormal Ω x) 0 ψ₁ (fun x => mu1 * ψ₁ x)) :
    ∃ (Du : E × ℝ → E →L[ℝ] ℝ) (uxx : Fin N → Fin N → E × ℝ → ℝ) (ut : E × ℝ → ℝ),
      PerData Ω (cyl Ω hΩ.isOpen) (fun X => ψ₁ X.1) Du uxx ut ∧
      ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)), ∑ i, uxx i i X = -(ĉ X.1 + mu1) * ψ₁ X.1 := by
  have hΩo := hΩ.isOpen
  have hΩb := hΩ.isBounded
  have hψ₁' := Ch02Freq.obliqueStrong_smul (s := 1) (c' := ĉ) (f' := fun x => mu1 * ψ₁ x) hψ₁
    (fun x => (one_mul _).symm) (fun x => (one_mul _).symm)
  have hstr := isPeriodicParabolicStrongSolution_timeMul hΩo hΩb (b := fun _ => 0)
    (g := fun _ => 1) (c := fun X => ĉ X.1)
    (fun t => (hasDerivAt_const t (1 : ℝ)).congr_deriv (by simp)) continuous_const
    (fun X _ => by simp) rfl hψ₁'
  obtain ⟨Du, uxx, ut, huD, hueq⟩ := perData_of_strong hΩo hΩb hstr
  -- the time derivative vanishes
  obtain ⟨hψc, Du', D2u, hW, -, -, -⟩ := hψ₁
  have hW2 := hW (ENNReal.ofReal 2) (by norm_num) (by simp)
  have hS := isW21pSobolev_timeMul_const hΩo hΩb (p := 2) (by norm_num) hW2 hψc
    (g := fun _ => 1) (g' := fun _ => 0) (fun t => hasDerivAt_const t 1) continuous_const
  obtain ⟨-, -, -, -, -, -, hdt⟩ := Ch01KS.isW21pSobolev_re hS
  rw [opens_eq_cyl hΩo] at hdt
  have hut : ut =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 1)] fun X => 0 * ψ₁ X.1 :=
    huD.weak_t.ae_eq hdt
  have e1 : (fun X : E × ℝ => (fun _ => (1 : ℝ)) X.2 * ψ₁ X.1) = fun X => ψ₁ X.1 := by
    funext X; exact one_mul _
  rw [e1] at huD
  refine ⟨Du, uxx, ut, huD, ?_⟩
  filter_upwards [hueq, hut] with X hX hXt
  simp only [one_mul, hXt, zero_mul] at hX
  linear_combination -hX

/-- **The ground state identity**: `∫∫ ∇u · ∇(ψ² / u) = ∫∫ w ψ²` if `Δu = −w u`. -/
theorem ground_identity {Ω : Set E} {O : Opens (E × ℝ)} (hΩ : IsSmoothConnectedDomain Ω)
    {u : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ} {uxx : Fin N → Fin N → E × ℝ → ℝ}
    {ut : E × ℝ → ℝ} (hu : PerData Ω O u Du uxx ut)
    (hupos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) {w : E × ℝ → ℝ}
    (hlap : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)), ∑ i, uxx i i X = -w X * u X)
    {ψ : E × ℝ → ℝ} {Dψ : E × ℝ → E →L[ℝ] ℝ} (hψc : ContinuousOn ψ (closure Ω ×ˢ Icc 0 1))
    (hDψc : ContinuousOn Dψ (closure Ω ×ˢ Icc 0 1))
    (hψF : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 1, HasFDerivAt (fun y => ψ (y, X.2)) (Dψ X) X.1) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, Du X (EuclideanSpace.single i 1) *
        ((2 * ψ X / u X) * Dψ X (EuclideanSpace.single i 1) -
          (ψ X ^ 2 / u X ^ 2) * Du X (EuclideanSpace.single i 1)) =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, w X * ψ X ^ 2 := by
  have hune : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, u X ≠ 0 := fun X hX => (hupos X hX).ne'
  have hvc : ContinuousOn (fun X => ψ X ^ 2 / u X) (closure Ω ×ˢ Icc 0 1) :=
    (hψc.pow 2).div hu.cont hune
  have hDvc : ContinuousOn (fun X => (2 * ψ X / u X) • Dψ X - (ψ X ^ 2 / u X ^ 2) • Du X)
      (closure Ω ×ˢ Icc 0 1) :=
    ((continuousOn_const.mul hψc).div hu.cont hune).smul hDψc |>.sub
      (((hψc.pow 2).div (hu.cont.pow 2) fun X hX => pow_ne_zero 2 (hune X hX)).smul hu.contD)
  have hvF : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 1, HasFDerivAt (fun y => ψ (y, X.2) ^ 2 / u (y, X.2))
      ((2 * ψ X / u X) • Dψ X - (ψ X ^ 2 / u X ^ 2) • Du X) X.1 := by
    intro X hX
    have hX' : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 := ⟨subset_closure hX.1, hX.2⟩
    have hne := hune X hX'
    have hinv := (hasFDerivAt_inv (𝕜 := ℝ) hne).comp X.1 (hu.hasFDeriv X hX)
    have h := ((hψF X hX).mul (hψF X hX)).mul hinv
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · ext v
      simp only [add_apply, smul_apply,
        sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Function.comp_apply,
        Pi.mul_apply]
      field_simp
      ring
    · simp only [Function.comp_apply, Pi.mul_apply]
      field_simp
  have h := hu.integral_mul_lap_eq hΩ hvc hDvc hvF
  have hL : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψ X ^ 2 / u X * ∑ i, uxx i i X =
      -∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, w X * ψ X ^ 2 := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hlap, ae_restrict_mem (hΩ.isOpen.measurableSet.prod measurableSet_Ioo)]
      with X hX hXm
    have hne := hune X ⟨subset_closure hXm.1, Ioo_subset_Icc_self hXm.2⟩
    rw [hX]
    field_simp
  rw [hL] at h
  have h2 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, w X * ψ X ^ 2 =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i,
        ((2 * ψ X / u X) • Dψ X - (ψ X ^ 2 / u X ^ 2) • Du X) (EuclideanSpace.single i 1) *
          Du X (EuclideanSpace.single i 1) := by linarith
  rw [h2]
  congr 1
  funext X
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sub_apply, smul_apply, smul_eq_mul]
  ring

/-- **The ground state substitution, pointwise**: with `r = p / u`,
`|a|² − b · (2 r a − r² b) = |a − r b|² ≥ 0` and `|a|² ≤ 2 (|a|² − b · (2 r a − r² b)) + 2 K p²`
if `|b|² ≤ K u²`. -/
theorem ground_pointwise (a b : Fin N → ℝ) {p u K : ℝ} (hu : 0 < u)
    (hK : ∑ i, b i ^ 2 ≤ K * u ^ 2) :
    0 ≤ ∑ i, a i * a i - ∑ i, b i * ((2 * p / u) * a i - (p ^ 2 / u ^ 2) * b i) ∧
      ∑ i, a i * a i ≤
        2 * (∑ i, a i * a i - ∑ i, b i * ((2 * p / u) * a i - (p ^ 2 / u ^ 2) * b i)) +
          2 * K * p ^ 2 := by
  have hu0 : u ≠ 0 := hu.ne'
  have e : ∑ i, a i * a i - ∑ i, b i * ((2 * p / u) * a i - (p ^ 2 / u ^ 2) * b i) =
      ∑ i, (a i - p / u * b i) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
    ring
  rw [e]
  refine ⟨Finset.sum_nonneg fun i _ => sq_nonneg _, ?_⟩
  have h1 : ∀ i, a i * a i ≤ 2 * (a i - p / u * b i) ^ 2 + 2 * (p / u) ^ 2 * b i ^ 2 :=
    fun i => by nlinarith [sq_nonneg (a i - 2 * (p / u) * b i)]
  have h2 : (p / u) ^ 2 * ∑ i, b i ^ 2 ≤ K * p ^ 2 := by
    have : (p / u) ^ 2 * (K * u ^ 2) = K * p ^ 2 := by field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left hK (sq_nonneg _)
  calc ∑ i, a i * a i ≤ ∑ i, (2 * (a i - p / u * b i) ^ 2 + 2 * (p / u) ^ 2 * b i ^ 2) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = 2 * ∑ i, (a i - p / u * b i) ^ 2 + 2 * ((p / u) ^ 2 * ∑ i, b i ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ 2 * ∑ i, (a i - p / u * b i) ^ 2 + 2 * K * p ^ 2 := by linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Lim

end
