/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Holder.Iterated
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import PaperLib.Analysis.EllipticPDE.MaximumPrinciple
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.Parabolic.Holder.DuhamelPotential.Basic
import TauCeti.Analysis.PDE.Parabolic.Holder.Trace

/-!
# Whole-space `C^{2,α}` resolvent `(Δ - 1)⁻¹`

Constructs the bounded linear inverse `wholeSpaceResolventL : C_b^{0,α}(ℝᵐ) →L[ℝ] C_b^{2,α}(ℝᵐ)`
of `Δ - 1` on `EuclideanSpace ℝ (Fin m)` for `0 < α < 1`, using the parabolic Duhamel heat
potential on the unit time slab `[0, 1]` and a contraction-mapping inversion of `I - e⁻¹ K_1⋆`.

## Main declarations

* `TauCeti.PDE.wholeSpaceResolventL`: bounded linear solution operator for `Δ u - u = g` on `ℝᵐ`.
* `TauCeti.PDE.laplacian_sub_wholeSpaceResolventL`: pointwise PDE identity `Δ u x - u x = g x`.
* `TauCeti.PDE.wholeSpaceResolventL_comp_linearIsometryEquiv_neg`: oddness under linear
  isometries is preserved by `wholeSpaceResolventL`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open MeasureTheory Set Filter Topology Real InnerProductSpace Laplacian
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped NNReal ENNReal Interval BoundedContinuousFunction Convolution

section WholeSpaceResolvent

variable {m : ℕ} {α : ℝ≥0}

/-! ### Exponential slab lift `h ↦ ((x, t) ↦ e^t h(x))` -/

private theorem abs_exp_sub_exp_le_of_mem_Icc {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    |Real.exp t - Real.exp s| ≤ Real.exp 1 * |t - s| := by
  have hconv : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc 0 1
  have hbound : ∀ u ∈ Icc (0 : ℝ) 1, ‖deriv Real.exp u‖ ≤ Real.exp 1 := fun u hu ↦ by
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
    exact Real.exp_le_exp.mpr hu.2
  have h := hconv.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ Real.differentiableAt_exp) hbound hs ht
  simpa only [Real.norm_eq_abs] using h

private theorem abs_sub_le_sqrt_rpow_of_mem_Icc (hα : 0 < α) (hα1 : α < 1)
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    |t - s| ≤ (√|t - s|) ^ (α : ℝ) := by
  have hts_nonneg : 0 ≤ |t - s| := abs_nonneg _
  have hts_le : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hts_nonneg]
  rcases hts_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by positivity)]
  · calc |t - s| = |t - s| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ |t - s| ^ ((1 / 2 : ℝ) * (α : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hpos hts_le (by
          have : (α : ℝ) < 1 := hα1
          linarith)

private theorem dist_space_le_parabolic {E : Type*} [PseudoMetricSpace E]
    (p q : ParabolicSpaceTime E) : dist p.space q.space ≤ dist p q := by
  rw [← ENNReal.ofReal_le_ofReal_iff dist_nonneg, ← edist_dist, ← edist_dist]
  exact edist_space_le p q

private theorem sqrt_abs_time_sub_le_parabolic {E : Type*} [PseudoMetricSpace E]
    (p q : ParabolicSpaceTime E) : √|p.time - q.time| ≤ dist p q := by
  have h := edist_time_rpow_le p q
  rw [edist_dist, edist_dist, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
    ENNReal.ofReal_le_ofReal_iff dist_nonneg, ← Real.sqrt_eq_rpow] at h
  exact h

private theorem holderWith_expLift (hα : 0 < α) (hα1 : α < 1)
    (h : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ) :
    HolderWith ((2 * Real.exp 1).toNNReal * ‖h‖₊) α
      (fun p : slab (E := EuclideanSpace ℝ (Fin m)) 0 ((1 : ℝ≥0) : ℝ) ↦
        Real.exp p.1.time * h p.1.space) := by
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun p _ q _ ↦ ?_
  have hp : p.1.time ∈ Icc (0 : ℝ) 1 := by simpa using mem_slab.mp p.2
  have hq : q.1.time ∈ Icc (0 : ℝ) 1 := by simpa using mem_slab.mp q.2
  have hd_space : dist p.1.space q.1.space ≤ dist p q := dist_space_le_parabolic p.1 q.1
  have hd_time : √|p.1.time - q.1.time| ≤ dist p q := sqrt_abs_time_sub_le_parabolic p.1 q.1
  have h1 : |h p.1.space - h q.1.space| ≤ ‖h‖ * dist p.1.space q.1.space ^ (α : ℝ) := by
    have hmono : nnHolderNorm α (h.toBoundedContinuousFunction : EuclideanSpace ℝ (Fin m) → ℝ) ≤
        ‖h‖₊ := by
      exact_mod_cast h.nnHolderNorm_le
    have hH := (h.memHolder.holderWith.mono hmono).dist_le p.1.space q.1.space
    simpa only [Real.dist_eq, HolderSpace.coe_toBoundedContinuousFunction, coe_nnNorm] using hH
  have h2 : |h q.1.space| ≤ ‖h‖ := by
    have hb := (h.toBoundedContinuousFunction.norm_coe_le_norm q.1.space).trans
      h.norm_toBoundedContinuousFunction_le
    simpa only [HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] using hb
  have hexp_p : Real.exp p.1.time ≤ Real.exp 1 := Real.exp_le_exp.mpr hp.2
  have hts : |p.1.time - q.1.time| ≤ dist p q ^ (α : ℝ) :=
    (abs_sub_le_sqrt_rpow_of_mem_Icc hα hα1 hp hq).trans
      (Real.rpow_le_rpow (Real.sqrt_nonneg _) hd_time α.coe_nonneg)
  have hsp : dist p.1.space q.1.space ^ (α : ℝ) ≤ dist p q ^ (α : ℝ) :=
    Real.rpow_le_rpow dist_nonneg hd_space α.coe_nonneg
  have hdiff : Real.exp p.1.time * h p.1.space - Real.exp q.1.time * h q.1.space =
      Real.exp p.1.time * (h p.1.space - h q.1.space) +
        (Real.exp p.1.time - Real.exp q.1.time) * h q.1.space := by ring
  rw [Real.dist_eq, hdiff]
  calc |Real.exp p.1.time * (h p.1.space - h q.1.space) +
          (Real.exp p.1.time - Real.exp q.1.time) * h q.1.space|
      ≤ |Real.exp p.1.time * (h p.1.space - h q.1.space)| +
          |(Real.exp p.1.time - Real.exp q.1.time) * h q.1.space| := abs_add_le _ _
    _ = Real.exp p.1.time * |h p.1.space - h q.1.space| +
          |Real.exp p.1.time - Real.exp q.1.time| * |h q.1.space| := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp 1 * (‖h‖ * dist p q ^ (α : ℝ)) +
          (Real.exp 1 * dist p q ^ (α : ℝ)) * ‖h‖ := by
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_left hsp (norm_nonneg h))
        · exact (abs_exp_sub_exp_le_of_mem_Icc hp hq).trans
            (mul_le_mul_of_nonneg_left hts (Real.exp_pos 1).le)
    _ = ↑((2 * Real.exp 1).toNNReal * ‖h‖₊) * dist p q ^ (α : ℝ) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), coe_nnNorm]
        ring

private def expLift (hα : 0 < α) (hα1 : α < 1)
    (h : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin m)) 0 ((1 : ℝ≥0) : ℝ)) ℝ :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := EuclideanSpace ℝ (Fin m)) 0 ((1 : ℝ≥0) : ℝ) ↦
        Real.exp p.1.time * h p.1.space)
      ((holderWith_expLift hα hα1 h).continuous hα)
      (Real.exp 1 * ‖h‖)
      (fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hb : |h p.1.space| ≤ ‖h‖ := by
          simpa [HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] using
            (h.toBoundedContinuousFunction.norm_coe_le_norm p.1.space).trans
              h.norm_toBoundedContinuousFunction_le
        have hp2 : p.1.time ≤ 1 := by simpa using (mem_slab.mp p.2).2
        exact mul_le_mul (Real.exp_le_exp.mpr hp2) hb
          (abs_nonneg _) (Real.exp_pos 1).le))
    (by
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      exact (holderWith_expLift hα hα1 h).memHolder)

private theorem expLift_apply (hα : 0 < α) (hα1 : α < 1)
    (h : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ)
    (p : slab (E := EuclideanSpace ℝ (Fin m)) 0 ((1 : ℝ≥0) : ℝ)) :
    expLift hα hα1 h p = Real.exp p.1.time * h p.1.space := by
  rw [expLift, HolderSpace.ofBoundedContinuousFunction_apply,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]

private theorem norm_expLift_le (hα : 0 < α) (hα1 : α < 1)
    (h : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ) :
    ‖expLift hα hα1 h‖ ≤ 3 * Real.exp 1 * ‖h‖ := by
  rw [HolderSpace.norm_def]
  have hB : ‖(expLift hα hα1 h).toBoundedContinuousFunction‖ ≤ Real.exp 1 * ‖h‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
    rw [HolderSpace.toBoundedContinuousFunction_apply, expLift_apply, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb : |h p.1.space| ≤ ‖h‖ := by
      simpa [HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] using
        (h.toBoundedContinuousFunction.norm_coe_le_norm p.1.space).trans
          h.norm_toBoundedContinuousFunction_le
    have hp2 : p.1.time ≤ 1 := by simpa using (mem_slab.mp p.2).2
    exact mul_le_mul (Real.exp_le_exp.mpr hp2) hb (abs_nonneg _) (Real.exp_pos 1).le
  have hH : (nnHolderNorm α ((expLift hα hα1 h).toBoundedContinuousFunction : _ → _) : ℝ) ≤
      2 * Real.exp 1 * ‖h‖ := by
    have hfun : ((expLift hα hα1 h).toBoundedContinuousFunction :
        slab (E := EuclideanSpace ℝ (Fin m)) 0 ((1 : ℝ≥0) : ℝ) → ℝ) =
        fun p ↦ Real.exp p.1.time * h p.1.space := by
      funext p
      rw [HolderSpace.toBoundedContinuousFunction_apply, expLift_apply]
    rw [hfun]
    have hle := (holderWith_expLift hα hα1 h).nnholderNorm_le
    have hle' : (nnHolderNorm α
        (fun p : slab (E := EuclideanSpace ℝ (Fin m)) 0 ((1 : ℝ≥0) : ℝ) ↦
          Real.exp p.1.time * h p.1.space) : ℝ) ≤ ↑((2 * Real.exp 1).toNNReal * ‖h‖₊) := by
      exact_mod_cast hle
    simpa [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * Real.exp 1),
      coe_nnNorm] using hle'
  linarith

private def expLiftL (hα : 0 < α) (hα1 : α < 1) :
    HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ →L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin m)) 0 ((1 : ℝ≥0) : ℝ)) ℝ :=
  LinearMap.mkContinuous
    { toFun := expLift hα hα1
      map_add' := fun f g ↦ by
        ext p
        simp only [HolderSpace.add_apply, expLift_apply]
        ring
      map_smul' := fun c f ↦ by
        ext p
        simp only [HolderSpace.smul_apply, expLift_apply, RingHom.id_apply, smul_eq_mul]
        ring }
    (3 * Real.exp 1) (norm_expLift_le hα hα1)

private theorem expLiftL_apply (hα : 0 < α) (hα1 : α < 1)
    (h : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ)
    (p : slab (E := EuclideanSpace ℝ (Fin m)) 0 ((1 : ℝ≥0) : ℝ)) :
    expLiftL hα hα1 h p = Real.exp p.1.time * h p.1.space :=
  expLift_apply hα hα1 h p

/-! ### Approximate resolvent via the unit-slab Duhamel potential -/

private theorem unit_pos : (0 : ℝ) < ((1 : ℝ≥0) : ℝ) := by norm_num

private def unitEndTime : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) :=
  ⟨1, right_mem_Icc.mpr unit_pos.le⟩

private def approxResolventL (hα : 0 < α) (hα1 : α < 1) :
    HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ →L[ℝ]
      CkHolderSpace 2 α (EuclideanSpace ℝ (Fin m)) ℝ :=
  (-(Real.exp 1)⁻¹) •
    ((ParabolicC2HolderSpace.spatialTraceL (α := α) (E := EuclideanSpace ℝ (Fin m))
      (F := ℝ) (hab := unit_pos) unitEndTime).comp
      ((heatDuhamelPotentialL (E := EuclideanSpace ℝ (Fin m)) (F := ℝ) (T := 1)
        hα hα1 unit_pos).comp (expLiftL hα hα1)))

private theorem exp_neg_mul_timeExtension_duhamel (hα : 0 < α) (hα1 : α < 1)
    (h : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ) (x : EuclideanSpace ℝ (Fin m))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)) :
    Real.exp (-t) * timeExtension unit_pos.le
        (heatDuhamelPotentialL (E := EuclideanSpace ℝ (Fin m)) (F := ℝ) (T := 1)
          hα hα1 unit_pos (expLiftL hα hα1 h)) x t =
      ∫ τ in (0 : ℝ)..t, Real.exp (-τ) *
        heatCauchyPotential (h : EuclideanSpace ℝ (Fin m) → ℝ) τ x := by
  set f := expLiftL hα hα1 h
  set w := heatDuhamelPotentialL (E := EuclideanSpace ℝ (Fin m)) (F := ℝ) (T := 1)
    hα hα1 unit_pos f
  have hwt : timeExtension unit_pos.le (w : slab (E := EuclideanSpace ℝ (Fin m)) 0
        ((1 : ℝ≥0) : ℝ) → ℝ) x t =
      ∫ s in (0 : ℝ)..t,
        (heatKernel (t - s) ⋆ fun y ↦ timeExtension (1 : ℝ≥0).coe_nonneg f y s) x := by
    have h1 := timeExtension_of_mem unit_pos.le
      (w : slab (E := EuclideanSpace ℝ (Fin m)) 0 ((1 : ℝ≥0) : ℝ) → ℝ) x ⟨t, ht⟩
    rw [h1, heatDuhamelPotentialL_apply, space_slabMk, time_slabMk, heatDuhamelPotential_def]
  rw [hwt, ← intervalIntegral.integral_const_mul]
  have hcongr : (∫ s in (0 : ℝ)..t, Real.exp (-t) *
        (heatKernel (t - s) ⋆ fun y ↦ timeExtension (1 : ℝ≥0).coe_nonneg f y s) x) =
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) *
        heatCauchyPotential (h : EuclideanSpace ℝ (Fin m) → ℝ) (t - s) x := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_mem : s ∈ Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hfun : (fun y ↦ timeExtension (1 : ℝ≥0).coe_nonneg f y s) =
        Real.exp s • (h : EuclideanSpace ℝ (Fin m) → ℝ) := by
      funext y
      have := timeExtension_of_mem (1 : ℝ≥0).coe_nonneg f y ⟨s, hs_mem⟩
      rw [this, expLiftL_apply, space_slabMk, time_slabMk, Pi.smul_apply, smul_eq_mul]
    rw [hfun, convolution_smul, Pi.smul_apply, smul_eq_mul,
      ← heatCauchyPotential_eq_convolution (h : EuclideanSpace ℝ (Fin m) → ℝ)
        (sub_pos.mpr hs.2) x,
      ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hcongr]
  simpa only [sub_self, sub_zero] using
    intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
      (fun τ ↦ Real.exp (-τ) * heatCauchyPotential (h : EuclideanSpace ℝ (Fin m) → ℝ) τ x) t

private theorem laplacian_sub_approxResolventL (hα : 0 < α) (hα1 : α < 1)
    (h : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    Δ (approxResolventL hα hα1 h : EuclideanSpace ℝ (Fin m) → ℝ) x -
        approxResolventL hα hα1 h x =
      h x - (Real.exp 1)⁻¹ * heatCauchyPotential (h : EuclideanSpace ℝ (Fin m) → ℝ) 1 x := by
  set f := expLiftL hα hα1 h
  set w := heatDuhamelPotentialL (E := EuclideanSpace ℝ (Fin m)) (F := ℝ) (T := 1)
    hα hα1 unit_pos f
  set φ : ℝ → ℝ := fun t ↦ Real.exp (-t) *
    timeExtension unit_pos.le (w : slab (E := EuclideanSpace ℝ (Fin m)) 0 ((1 : ℝ≥0) : ℝ) → ℝ) x t
  set ψ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t,
    Real.exp (-τ) * heatCauchyPotential (h : EuclideanSpace ℝ (Fin m) → ℝ) τ x
  have hEq : EqOn φ ψ (Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)) := fun t ht ↦
    exp_neg_mul_timeExtension_duhamel hα hα1 h x ht
  have hexp_deriv : HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-1))
      (Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)) 1 := by
    have h1 := ((hasDerivAt_neg (1 : ℝ)).exp).hasDerivWithinAt
      (s := Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ))
    simpa only [mul_neg, mul_one] using h1
  have hw_deriv : HasDerivWithinAt
      (timeExtension unit_pos.le (w : slab (E := EuclideanSpace ℝ (Fin m)) 0 ((1 : ℝ≥0) : ℝ) → ℝ) x)
      (timeDerivL w (slabMk x unitEndTime)) (Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)) 1 :=
    w.hasTimeDerivWithinAt x unitEndTime
  have hφ_deriv : HasDerivWithinAt φ
      (-Real.exp (-1) * timeExtension unit_pos.le
          (w : slab (E := EuclideanSpace ℝ (Fin m)) 0 ((1 : ℝ≥0) : ℝ) → ℝ) x 1 +
        Real.exp (-1) * timeDerivL w (slabMk x unitEndTime))
      (Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)) 1 :=
    hexp_deriv.mul hw_deriv
  have hcont_int : Continuous fun τ : ℝ ↦
      Real.exp (-τ) * heatCauchyPotential (h : EuclideanSpace ℝ (Fin m) → ℝ) τ x := by
    have hbdd : ∀ y : EuclideanSpace ℝ (Fin m), ‖(h : EuclideanSpace ℝ (Fin m) → ℝ) y‖ ≤ ‖h‖ :=
      fun y ↦ by
        simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
          (h.toBoundedContinuousFunction.norm_coe_le_norm y).trans
            h.norm_toBoundedContinuousFunction_le
    have hcp : Continuous fun τ : ℝ ↦
        heatCauchyPotential (h : EuclideanSpace ℝ (Fin m) → ℝ) τ x :=
      (continuous_heatCauchyPotential h.continuous hbdd).comp
        (continuous_id.prodMk continuous_const)
    exact (Real.continuous_exp.comp continuous_neg).mul hcp
  have hψ_deriv : HasDerivWithinAt ψ
      (Real.exp (-1) * heatCauchyPotential (h : EuclideanSpace ℝ (Fin m) → ℝ) 1 x)
      (Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)) 1 :=
    (intervalIntegral.integral_hasDerivAt_right
      (hcont_int.intervalIntegrable 0 1)
      (hcont_int.stronglyMeasurableAtFilter volume (𝓝 1))
      hcont_int.continuousAt).hasDerivWithinAt
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := unitEndTime.2
  have hφ_eq_ψ : HasDerivWithinAt φ
      (Real.exp (-1) * heatCauchyPotential (h : EuclideanSpace ℝ (Fin m) → ℝ) 1 x)
      (Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)) 1 :=
    hψ_deriv.congr (fun t ht ↦ hEq ht) (hEq h1_mem)
  have hderiv_eq : -Real.exp (-1) * timeExtension unit_pos.le
        (w : slab (E := EuclideanSpace ℝ (Fin m)) 0 ((1 : ℝ≥0) : ℝ) → ℝ) x 1 +
      Real.exp (-1) * timeDerivL w (slabMk x unitEndTime) =
      Real.exp (-1) * heatCauchyPotential (h : EuclideanSpace ℝ (Fin m) → ℝ) 1 x :=
    (hφ_deriv.derivWithin (uniqueDiffOn_Icc unit_pos 1 h1_mem)).symm.trans
      (hφ_eq_ψ.derivWithin (uniqueDiffOn_Icc unit_pos 1 h1_mem))
  have htime : timeDerivL w (slabMk x unitEndTime) =
      Δ (w.spatialTrace unitEndTime : EuclideanSpace ℝ (Fin m) → ℝ) x + Real.exp 1 * h x := by
    rw [timeDerivL_heatDuhamelPotentialL_eq_laplacian_add]
    simp only [space_slabMk, slabTime_slabMk, ParabolicC2HolderSpace.coe_spatialTrace]
    congr 1
    rw [expLiftL_apply]
    simp [unitEndTime]
  have hw1 : timeExtension unit_pos.le
      (w : slab (E := EuclideanSpace ℝ (Fin m)) 0 ((1 : ℝ≥0) : ℝ) → ℝ) x 1 =
      (w.spatialTrace unitEndTime : EuclideanSpace ℝ (Fin m) → ℝ) x := by
    have hte := timeExtension_of_mem unit_pos.le
      (w : slab (E := EuclideanSpace ℝ (Fin m)) 0 ((1 : ℝ≥0) : ℝ) → ℝ) x unitEndTime
    exact hte.trans (w.spatialTrace_apply unitEndTime x).symm
  have hu_fun : (approxResolventL hα hα1 h : EuclideanSpace ℝ (Fin m) → ℝ) =
      (-(Real.exp 1)⁻¹) • (w.spatialTrace unitEndTime : EuclideanSpace ℝ (Fin m) → ℝ) := by
    funext y
    simp only [approxResolventL, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ParabolicC2HolderSpace.spatialTraceL_apply, CkHolderSpace.coe_smul, Pi.smul_apply]
    rfl
  have hΔu : Δ (approxResolventL hα hα1 h : EuclideanSpace ℝ (Fin m) → ℝ) x =
      (-(Real.exp 1)⁻¹) * Δ (w.spatialTrace unitEndTime : EuclideanSpace ℝ (Fin m) → ℝ) x := by
    rw [hu_fun, laplacian_smul _ (w.spatialTrace unitEndTime).contDiff.contDiffAt, smul_eq_mul]
  have hu_val : approxResolventL hα hα1 h x =
      (-(Real.exp 1)⁻¹) * (w.spatialTrace unitEndTime : EuclideanSpace ℝ (Fin m) → ℝ) x := by
    have := congrFun hu_fun x
    simpa only [Pi.smul_apply, smul_eq_mul] using this
  rw [htime, hw1, Real.exp_neg] at hderiv_eq
  have hexp_cancel : (Real.exp 1)⁻¹ * (Real.exp 1 * h x) = h x := by
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos 1).ne', one_mul]
  rw [hΔu, hu_val]
  linarith

/-! ### Contraction inversion of `I - e⁻¹ K_1⋆` on `HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ` -/

private def cauchyOne (h : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ) :
    HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (heatCauchyPotential (h : EuclideanSpace ℝ (Fin m) → ℝ) 1)
      ((continuous_heatCauchyPotential h.continuous (fun y ↦ by
        simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
          (h.toBoundedContinuousFunction.norm_coe_le_norm y).trans
            h.norm_toBoundedContinuousFunction_le)).comp
        (continuous_const.prodMk continuous_id))
      ‖h.toBoundedContinuousFunction‖
      (fun x ↦ norm_heatCauchyPotential_le
        (fun y ↦ by
          simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
            h.toBoundedContinuousFunction.norm_coe_le_norm y) 1 x))
    (by
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      have hH := h.memHolder.holderWith
      rw [HolderSpace.coe_toBoundedContinuousFunction] at hH
      exact (hH.heatCauchyPotential h.continuous 1).memHolder)

private theorem cauchyOne_apply (h : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    cauchyOne h x = heatCauchyPotential (h : EuclideanSpace ℝ (Fin m) → ℝ) 1 x := by
  rw [cauchyOne, HolderSpace.ofBoundedContinuousFunction_apply,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]

private theorem norm_cauchyOne_le (h : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ) :
    ‖cauchyOne h‖ ≤ ‖h‖ := by
  rw [HolderSpace.norm_def, HolderSpace.norm_def]
  have hB : ‖(cauchyOne h).toBoundedContinuousFunction‖ ≤ ‖h.toBoundedContinuousFunction‖ := by
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ ?_
    rw [HolderSpace.toBoundedContinuousFunction_apply, cauchyOne_apply]
    exact norm_heatCauchyPotential_le
      (fun y ↦ by
        simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
          h.toBoundedContinuousFunction.norm_coe_le_norm y) 1 x
  have hH : (nnHolderNorm α ((cauchyOne h).toBoundedContinuousFunction : _ → _) : ℝ) ≤
      (nnHolderNorm α (h.toBoundedContinuousFunction : _ → _) : ℝ) := by
    have hfun : ((cauchyOne h).toBoundedContinuousFunction :
        EuclideanSpace ℝ (Fin m) → ℝ) =
        heatCauchyPotential (h : EuclideanSpace ℝ (Fin m) → ℝ) 1 := by
      funext x
      rw [HolderSpace.toBoundedContinuousFunction_apply, cauchyOne_apply]
    rw [hfun, HolderSpace.coe_toBoundedContinuousFunction]
    have hHw := h.memHolder.holderWith
    rw [HolderSpace.coe_toBoundedContinuousFunction] at hHw
    exact_mod_cast (hHw.heatCauchyPotential h.continuous 1).nnholderNorm_le
  linarith

private def cauchyOneL :
    HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ →L[ℝ]
      HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ :=
  LinearMap.mkContinuous
    { toFun := cauchyOne
      map_add' := fun f g ↦ by
        ext x
        have hfg : (⇑(f + g) : EuclideanSpace ℝ (Fin m) → ℝ) =
            (⇑f : EuclideanSpace ℝ (Fin m) → ℝ) + (⇑g : EuclideanSpace ℝ (Fin m) → ℝ) :=
          funext (HolderSpace.add_apply f g)
        rw [HolderSpace.add_apply, cauchyOne_apply, cauchyOne_apply, cauchyOne_apply, hfg]
        exact heatCauchyPotential_add f.continuous
          (fun y ↦ by
            simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
              (f.toBoundedContinuousFunction.norm_coe_le_norm y).trans
                f.norm_toBoundedContinuousFunction_le)
          g.continuous
          (fun y ↦ by
            simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
              (g.toBoundedContinuousFunction.norm_coe_le_norm y).trans
                g.norm_toBoundedContinuousFunction_le) 1 x
      map_smul' := fun c f ↦ by
        ext x
        have hcf : (⇑(c • f) : EuclideanSpace ℝ (Fin m) → ℝ) =
            c • (⇑f : EuclideanSpace ℝ (Fin m) → ℝ) :=
          funext (HolderSpace.smul_apply c f)
        rw [HolderSpace.smul_apply, cauchyOne_apply, cauchyOne_apply, RingHom.id_apply, hcf]
        exact heatCauchyPotential_smul c (f : EuclideanSpace ℝ (Fin m) → ℝ) 1 x }
    1 (fun h ↦ by rw [one_mul]; exact norm_cauchyOne_le h)

private theorem norm_expInv_cauchyOneL_le :
    ‖(Real.exp 1)⁻¹ • cauchyOneL (m := m) (α := α)‖ ≤ 1 / 2 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h2e
  calc ‖(Real.exp 1)⁻¹ • cauchyOneL (m := m) (α := α)‖
      = |(Real.exp 1)⁻¹| * ‖cauchyOneL (m := m) (α := α)‖ := norm_smul _ _
    _ ≤ (Real.exp 1)⁻¹ * 1 := by
        rw [abs_of_pos (inv_pos.mpr (Real.exp_pos 1))]
        gcongr
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ by
          rw [one_mul]
          exact norm_cauchyOne_le h
    _ ≤ 1 / 2 := by linarith

private theorem exists_unique_sub_expInv_cauchyOneL
    (g : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ) :
    ∃! h : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ,
      h - (Real.exp 1)⁻¹ • cauchyOneL h = g := by
  set R₁ := (Real.exp 1)⁻¹ • cauchyOneL (m := m) (α := α)
  have hR₁ : ‖R₁‖ ≤ 1 / 2 := norm_expInv_cauchyOneL_le
  set Φ : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ →
      HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ := fun h ↦ g + R₁ h
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : Φ h₁ - Φ h₂ = R₁ (h₁ - h₂) := by
      simp only [Φ, map_sub]
      abel
    rw [hsub]
    calc ‖R₁ (h₁ - h₂)‖ ≤ ‖R₁‖ * ‖h₁ - h₂‖ := R₁.le_opNorm _
      _ ≤ (1 / 2 : ℝ) * ‖h₁ - h₂‖ := by gcongr
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖h₁ - h₂‖ := by norm_num
  obtain ⟨h, hfix, -, -⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨h, ?_, fun h' hh' ↦ ?_⟩
  · have hfix_eq : g + (Real.exp 1)⁻¹ • cauchyOneL h = h := by
      change g + R₁ h = h at hfix
      simpa only [R₁, _root_.smul_apply] using hfix
    exact sub_eq_of_eq_add hfix_eq.symm
  · dsimp only at hh'
    have hfix' : Function.IsFixedPt Φ h' := by
      change g + R₁ h' = h'
      simp only [R₁, _root_.smul_apply]
      rw [← hh']
      abel
    exact (hcontr.fixedPoint_unique hfix').trans (hcontr.fixedPoint_unique hfix).symm

private def invSubCauchyL :
    HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ →L[ℝ]
      HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (exists_unique_sub_expInv_cauchyOneL g).choose
      map_add' := fun g₁ g₂ ↦ by
        set h₁ := (exists_unique_sub_expInv_cauchyOneL g₁).choose
        set h₂ := (exists_unique_sub_expInv_cauchyOneL g₂).choose
        have hh₁ : h₁ - (Real.exp 1)⁻¹ • cauchyOneL h₁ = g₁ :=
          (exists_unique_sub_expInv_cauchyOneL g₁).choose_spec.1
        have hh₂ : h₂ - (Real.exp 1)⁻¹ • cauchyOneL h₂ = g₂ :=
          (exists_unique_sub_expInv_cauchyOneL g₂).choose_spec.1
        refine ((exists_unique_sub_expInv_cauchyOneL (g₁ + g₂)).choose_spec.2 (h₁ + h₂) ?_).symm
        dsimp only
        rw [map_add, smul_add]
        calc (h₁ + h₂) - ((Real.exp 1)⁻¹ • cauchyOneL h₁ + (Real.exp 1)⁻¹ • cauchyOneL h₂)
            = (h₁ - (Real.exp 1)⁻¹ • cauchyOneL h₁) +
                (h₂ - (Real.exp 1)⁻¹ • cauchyOneL h₂) := by abel
          _ = g₁ + g₂ := by rw [hh₁, hh₂]
      map_smul' := fun c g ↦ by
        set h := (exists_unique_sub_expInv_cauchyOneL g).choose
        have hh : h - (Real.exp 1)⁻¹ • cauchyOneL h = g :=
          (exists_unique_sub_expInv_cauchyOneL g).choose_spec.1
        rw [RingHom.id_apply]
        refine ((exists_unique_sub_expInv_cauchyOneL (c • g)).choose_spec.2 (c • h) ?_).symm
        dsimp only
        rw [map_smul, smul_comm, ← smul_sub, hh] }
    2
    (fun g ↦ by
      set h := (exists_unique_sub_expInv_cauchyOneL g).choose
      have hh : h - (Real.exp 1)⁻¹ • cauchyOneL h = g :=
        (exists_unique_sub_expInv_cauchyOneL g).choose_spec.1
      have h1 : ‖h‖ ≤ ‖g‖ + ‖((Real.exp 1)⁻¹ • cauchyOneL) h‖ := by
        have heq : h = g + ((Real.exp 1)⁻¹ • cauchyOneL) h := by
          rw [← hh, _root_.smul_apply]
          abel
        conv_lhs => rw [heq]
        exact norm_add_le _ _
      have h2 : ‖((Real.exp 1)⁻¹ • cauchyOneL) h‖ ≤ (1 / 2) * ‖h‖ :=
        (((Real.exp 1)⁻¹ • cauchyOneL).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right norm_expInv_cauchyOneL_le (norm_nonneg h))
      change ‖h‖ ≤ 2 * ‖g‖
      linarith)

private theorem invSubCauchyL_spec (g : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ) :
    invSubCauchyL g - (Real.exp 1)⁻¹ • cauchyOneL (invSubCauchyL g) = g :=
  (exists_unique_sub_expInv_cauchyOneL g).choose_spec.1

/-! ### Whole-space resolvent `(Δ - 1)⁻¹` -/

/-- Bounded linear inverse `(Δ - 1)⁻¹ : C_b^{0,α}(ℝᵐ) →L[ℝ] C_b^{2,α}(ℝᵐ)` on `ℝᵐ`
for `0 < α < 1`. -/
def wholeSpaceResolventL (hα : 0 < α) (hα1 : α < 1) :
    HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ →L[ℝ]
      CkHolderSpace 2 α (EuclideanSpace ℝ (Fin m)) ℝ :=
  (approxResolventL hα hα1).comp invSubCauchyL

/-- `wholeSpaceResolventL hα hα1 g` solves `Δ u - u = g` everywhere on `ℝᵐ`. -/
theorem laplacian_sub_wholeSpaceResolventL (hα : 0 < α) (hα1 : α < 1)
    (g : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    Δ (wholeSpaceResolventL hα hα1 g : EuclideanSpace ℝ (Fin m) → ℝ) x -
      wholeSpaceResolventL hα hα1 g x = g x := by
  set h := invSubCauchyL g
  have h1 := laplacian_sub_approxResolventL hα hα1 h x
  have h2 := congrArg (fun k : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ ↦ k x)
    (invSubCauchyL_spec g)
  simp only [HolderSpace.sub_apply, HolderSpace.smul_apply, smul_eq_mul] at h2
  change h x - (Real.exp 1)⁻¹ * cauchyOne h x = g x at h2
  rw [cauchyOne_apply] at h2
  exact h1.trans h2

/-- Express the Laplacian on `EuclideanSpace ℝ (Fin m)` as the trace of the curried Hessian. -/
theorem laplacian_eq_sum_single (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    Δ u x = ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin m) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.iteratedFDeriv_two_apply]
  simp [EuclideanSpace.basisFun_apply]

/-- If `g` is odd under a linear isometry `l : ℝᵐ ≃ₗᵢ[ℝ] ℝᵐ`, then `wholeSpaceResolventL hα hα1 g`
is also odd under `l`. -/
theorem wholeSpaceResolventL_comp_linearIsometryEquiv_neg (hα : 0 < α) (hα1 : α < 1)
    (l : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    {g : HolderSpace α (EuclideanSpace ℝ (Fin m)) ℝ}
    (hodd : ∀ x, g (l x) = -g x) (x : EuclideanSpace ℝ (Fin m)) :
    wholeSpaceResolventL hα hα1 g (l x) = -wholeSpaceResolventL hα hα1 g x := by
  set u := wholeSpaceResolventL hα hα1 g
  set v : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ -u (l y)
  have hu_cd : ContDiff ℝ 2 (u : EuclideanSpace ℝ (Fin m) → ℝ) := u.contDiff
  have hv_cd : ContDiff ℝ 2 v := (hu_cd.comp l.toContinuousLinearEquiv.contDiff).neg
  have hbdd : Bornology.IsBounded (range ((u : EuclideanSpace ℝ (Fin m) → ℝ) - v)) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2 * ‖u‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Pi.sub_apply]
    calc ‖u y - v y‖ = ‖u y + u (l y)‖ := by simp [v]
      _ ≤ ‖u y‖ + ‖u (l y)‖ := norm_add_le _ _
      _ ≤ ‖u‖ + ‖u‖ := add_le_add (u.norm_apply_le y) (u.norm_apply_le (l y))
      _ = 2 * ‖u‖ := by ring
  have hΔv : ∀ y, Δ v y = -Δ (u : EuclideanSpace ℝ (Fin m) → ℝ) (l y) := fun y ↦ by
    have hv_eq : v = -((u : EuclideanSpace ℝ (Fin m) → ℝ) ∘ l) := rfl
    rw [hv_eq, laplacian_neg,
      laplacian_comp_linearIsometryEquiv_right l (u : EuclideanSpace ℝ (Fin m) → ℝ),
      Pi.neg_apply, Function.comp_apply]
  have hId_nonneg : ∀ (_ : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin m)),
      0 ≤ (1 : Matrix (Fin m) (Fin m) ℝ).toQuadraticForm' ξ := fun _ ξ ↦ by
    rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply', Matrix.one_mulVec]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ.ofLp i)
  have hId_tr : ∀ (_ : EuclideanSpace ℝ (Fin m)),
      (1 : Matrix (Fin m) (Fin m) ℝ).trace ≤ (m : ℝ) := fun _ ↦ by
    simp [Matrix.trace]
  have hOp : ∀ (w : EuclideanSpace ℝ (Fin m) → ℝ) (y : EuclideanSpace ℝ (Fin m)),
      ∑ i : Fin m, ∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) i j *
        fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ w y 0 - 1 * w y = Δ w y - w y := fun w y ↦ by
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, map_zero, add_zero, one_mul, laplacian_eq_sum_single]
  have heq := eq_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_bdd
    (a := fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ))
    (b := fun _ ↦ (0 : EuclideanSpace ℝ (Fin m)))
    (γ := fun _ ↦ (1 : ℝ))
    (γ₀ := 1) (β := 0) (T := (m : ℝ))
    one_pos hId_nonneg hId_tr (fun _ ↦ by simp) (fun _ ↦ le_rfl)
    hu_cd hv_cd hbdd
    (fun y ↦ by
      rw [hOp (u : EuclideanSpace ℝ (Fin m) → ℝ) y, hOp v y, hΔv y,
        laplacian_sub_wholeSpaceResolventL hα hα1 g y]
      have hly := laplacian_sub_wholeSpaceResolventL hα hα1 g (l y)
      have hgy := hodd y
      simp only [v]
      linarith)
  have hx := congrFun heq x
  simp only [v] at hx
  linarith

end WholeSpaceResolvent

end TauCeti.PDE
