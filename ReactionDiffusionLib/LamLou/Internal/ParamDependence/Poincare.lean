/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.LargeDiffusion
public import TauCeti.Analysis.Sobolev.W1p.Basic
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.Drift1D
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

/-!
# The Poincaré–Wirtinger inequality for the strong class, from Tau Ceti's `W^{1,2}` form

Tau Ceti proves the Poincaré–Wirtinger inequality for `W^{1,p}` functions on bounded connected
Lipschitz domains and on bounded convex sets, in the form
`‖u − ⨍_Ω u‖_{L^p(Ω)} ≤ C ‖∇u‖_{L^p(Ω)}`. This file turns the `p = 2` form on `Ω` into
`PoincareWirtinger Ω C²` for the functions of the strong theory (`C¹` in `Ω`, continuous with
continuous gradient on `Ω̄`), using `W1p.exists_value_gradient_ae_eq_of_contDiffOn`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.W1pPoincare`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.poincareWirtinger_of_w1pPoincare`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.ParamDependence

open MeasureTheory Filter Set Topology TopologicalSpace TauCeti
  ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal ENNReal Gradient

variable {N : ℕ}

/-- Tau Ceti's Poincaré–Wirtinger inequality on `W^{1,2}(Ω)` with constant `C`. -/
@[expose] def W1pPoincare (Ω : Set (EuclideanSpace ℝ (Fin N))) (hΩ : IsOpen Ω) (C : ℝ) :
    Prop :=
  ∀ u : W1p volume (⟨Ω, hΩ⟩ : Opens (EuclideanSpace ℝ (Fin N))) 2,
    eLpNorm (fun x => W1p.value u x - ⨍ y in Ω, W1p.value u y) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal C * ‖W1p.gradient u‖ₑ

/-- From an `L²` bound `‖f‖₂ ≤ C ‖g‖₂` to `∫ f² ≤ C² ∫ ‖g‖²`. -/
theorem integral_sq_le_of_eLpNorm_le {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] {f : X → ℝ} {g : X → F} {C : ℝ} (hC : 0 ≤ C)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (h : eLpNorm f 2 μ ≤ ENNReal.ofReal C * eLpNorm g 2 μ) :
    ∫ x, f x ^ 2 ∂μ ≤ C ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ← ENNReal.ofReal_mul hC,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, ‖g x‖ ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  rw [← one_div, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have := mul_self_le_mul_self (Real.sqrt_nonneg A) h
  rw [Real.mul_self_sqrt hA] at this
  calc A ≤ C * √B * (C * √B) := this
    _ = C ^ 2 * (√B * √B) := by ring
    _ = C ^ 2 * B := by rw [Real.mul_self_sqrt hB]

/-- `PoincareWirtinger Ω C²` from Tau Ceti's `W^{1,2}` form with constant `C`. -/
theorem poincareWirtinger_of_w1pPoincare {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {C : ℝ} (hC : 0 ≤ C) (h : W1pPoincare Ω hΩ C) :
    PoincareWirtinger Ω (C ^ 2) := by
  intro u Du D2u hW huc hDuc
  have hW2 := hW 2 (by norm_num) (by norm_num)
  obtain ⟨hC1, hD⟩ := PrincipalEigen.contDiffOn_of_hasW2pWeakDerivs hΩ hW2
    (huc.mono subset_closure) fun i => (hDuc i).mono subset_closure
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hgrad : ∀ x ∈ Ω, ∀ i, (∇ u x) i = Du i x := fun x hx i => by
    rw [← fderiv_single_eq_gradient, hD x hx i]
  have hgn : ∀ x ∈ Ω, ‖∇ u x‖ ^ 2 = ∑ i, (Du i x) ^ 2 := fun x hx => by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [hgrad x hx i]
  have hu2 : MemLp u 2 (volume.restrict Ω) := hW2.2.1
  -- the gradient is bounded and continuous in `Ω`
  have hM : ∀ i, ∃ M : ℝ, ∀ x ∈ Ω, |Du i x| ≤ M := fun i => by
    obtain ⟨M, hM⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn (hDuc i)
    exact ⟨M, fun x hx => by simpa [Real.norm_eq_abs] using hM x (subset_closure hx)⟩
  choose M hMb using hM
  have hgc : ContinuousOn (∇ u) Ω := by
    have h1 := hC1.continuousOn_fderiv_of_isOpen hΩ le_rfl
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
      h1)
  have hg2 : MemLp (∇ u) 2 (volume.restrict Ω) := by
    refine MemLp.of_bound (hgc.aestronglyMeasurable hΩ.measurableSet) (√(∑ i, M i ^ 2))
      ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx => ?_))
    rw [← Real.sqrt_sq (norm_nonneg (∇ u x)), hgn x hx]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hMb i x hx) 2
  obtain ⟨U, hUv, hUg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (Omega := (⟨Ω, hΩ⟩ : Opens (EuclideanSpace ℝ (Fin N)))) (p := 2) hC1 hu2 hg2
  have hP := h U
  have hUv' : (W1p.value U : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω] u := hUv
  have hUg' : (W1p.gradient U : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict Ω] ∇ u := hUg
  have havg : ⨍ y in Ω, W1p.value U y = ⨍ y in Ω, u y := by
    rw [setAverage_eq, setAverage_eq, integral_congr_ae hUv']
  have e1 : eLpNorm (fun x => W1p.value U x - ⨍ y in Ω, W1p.value U y) 2 (volume.restrict Ω) =
      eLpNorm (fun x => u x - ⨍ y in Ω, u y) 2 (volume.restrict Ω) := by
    rw [havg]
    exact eLpNorm_congr_ae (hUv'.mono fun x hx => by simp only [hx])
  have e2 : ‖W1p.gradient U‖ₑ = eLpNorm (∇ u) 2 (volume.restrict Ω) := by
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae hUg'
  rw [e1, e2] at hP
  have hsq := integral_sq_le_of_eLpNorm_le hC (hu2.sub (memLp_const _)) hg2 hP
  rwa [setIntegral_congr_fun hΩ.measurableSet fun x hx => hgn x hx] at hsq

/-- **Poincaré–Wirtinger on a bounded convex open set** (Tau Ceti), in the form `W1pPoincare`. -/
theorem exists_w1pPoincare_of_convex {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ W1pPoincare Ω hΩ C := by
  have hS0 : volume Ω ≠ 0 := (hΩ.measure_pos volume hne).ne'
  refine ⟨volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
    Metric.diam Ω ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) + 1) / volume.real Ω,
    by positivity, fun u => ?_⟩
  exact W1p.eLpNorm_value_sub_setAverage_le_of_convex (Omega := ⟨Ω, hΩ⟩) (by norm_num) hconv
    hΩb hΩ.measurableSet.nullMeasurableSet subset_rfl hS0 u

/-- **Poincaré–Wirtinger on a bounded convex open set**, strong class. -/
theorem exists_poincareWirtinger_of_convex {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ PoincareWirtinger Ω C := by
  obtain ⟨C, hC, h⟩ := exists_w1pPoincare_of_convex hΩ hΩb hconv hne
  exact ⟨C ^ 2, sq_nonneg _, poincareWirtinger_of_w1pPoincare hΩ hΩb hC h⟩

/-- **Poincaré–Wirtinger on smooth bounded connected domains of dimension `N ≤ 1`** (an
interval, or a point). -/
theorem exists_poincareWirtinger_of_le_one (hN : N ≤ 1) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) : ∃ C : ℝ, 0 ≤ C ∧ PoincareWirtinger Ω C := by
  obtain ⟨hΩs, hΩc⟩ := TauCeti.PDE.isSmoothConnectedDomain_iff.1 hΩ
  refine exists_poincareWirtinger_of_convex hΩs.isOpen hΩs.isBounded ?_ hΩc.nonempty
  interval_cases N
  · exact (Set.subsingleton_of_subsingleton).convex
  · obtain ⟨a, b, -, rfl⟩ := eq_interval_of_isConnected hΩs.isOpen hΩs.isBounded hΩc
    have h1 : Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | a < x 0} :=
      convex_halfSpace_gt (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).isLinear a
    have h2 : Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | x 0 < b} :=
      convex_halfSpace_lt (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).isLinear b
    exact h1.inter h2

/-- **Lam–Lou, (1.51)** unconditionally in dimension `N ≤ 1`. -/
theorem tendsto_atTop_1_51_of_le_one (hN : N ≤ 1) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    {c : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω) (μ1 : ℝ → ℝ)
    (hμ1 : ∀ d : ℝ, 0 < d → LamLou.IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun x => -TauCeti.PDE.inwardUnitNormal Ω x) 0 (μ1 d)) :
    Tendsto μ1 atTop (𝓝 (-⨍ x in Ω, c x)) := by
  obtain ⟨C, hC, hPW⟩ := exists_poincareWirtinger_of_le_one hN hΩ
  exact tendsto_atTop_1_51_of_poincare hΩ hα hc hC hPW μ1 hμ1

end ReactionDiffusionLib.LamLou.Internal.ParamDependence

end
