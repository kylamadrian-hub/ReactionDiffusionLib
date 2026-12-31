/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.AverageCalc

/-!
# Time averages of a classical solution (Lam–Lou, Corollary 1.2.4, second part)

For a classical solution `u` of `u_t + L u = f(x, u, Du)` in `Ω × (0, ∞)` with
time-independent coefficients and `B u = 0` on `∂Ω × (0, ∞)` (classically, `u ∈ C^{1,0}`
up to `∂Ω`), the time average `w_t(x) = ∫_t^{t+1} u(x, s) ds`, `t > 0`, is a classical solution
of the elliptic problem `L w_t = g_t` in `Ω`, `B w_t = 0` on `∂Ω`, with
`g_t = ∫_t^{t+1} f(x, u, Du) ds − (u(·, t + 1) − u(·, t))` continuous on `Ω̄`:
`w_t ∈ C²(Ω)`, `w_t ∈ C(Ω̄)` and `D w_t = ∫_t^{t+1} Du ds` extends continuously to `Ω̄`.
Bounds: `|w_t| ≤ M` and `|g_t| ≤ M_f + 2M` on `Ω̄` when `|u| ≤ M` and `|f(x, u, Du)| ≤ M_f`.

## Main statements

* `average_classical`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open Filter Set Topology Metric MeasureTheory TauCeti.PDE InnerProductSpace
open scoped Interval

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E} {c p0 : E → ℝ}
  {f : E → ℝ → E → ℝ} {u : E × ℝ → ℝ}

/-- **Time averages** (proof of Lam–Lou, Corollary 1.2.4, second part). Under the hypotheses
of the corollary on `u` (continuity on `Ω̄ × [0, ∞)`, classical solution on `Ω_T` for every
`T > 0` with `B u = 0`), for `t > 0` the average `w_t(x) = ∫_t^{t+1} u(x, s) ds` is `C²` in `Ω`,
continuous on `Ω̄`, with derivative `Dw` continuous on `Ω̄`, `L w_t = g_t` in `Ω` and
`B w_t = 0` on `∂Ω`, where `g_t` is continuous on `Ω̄` and equals
`∫_t^{t+1} f(x, u, Du) ds − (u(x, t + 1) − u(x, t))` in `Ω`. Bounds on `Ω̄`: `|w_t| ≤ M` and
`|g_t| ≤ M_f + 2M` when `|u| ≤ M` for `s ≥ 0` and `|f(x, u, Du)| ≤ M_f` for `s ≥ t` in `Ω`. -/
theorem average_classical (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hf_cont : ContinuousOn (fun z : E × ℝ × E => f z.1 z.2.1 z.2.2) (closure Ω ×ˢ univ))
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Ici 0))
    (hu_sol : ∀ T : ℝ, 0 < T →
      IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T)
          (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
          (fun X s q => f X.1 s q) u ∧
        IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T)
          (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
          (fun X s q => f X.1 s q) u ∧
        IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T)
          (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) u ∧
        IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T)
          (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) u)
    {t : ℝ} (ht : 0 < t) :
    ∃ (Dw : E → E →L[ℝ] ℝ) (g : E → ℝ),
      ContDiffOn ℝ 2 (fun x => ∫ s in t..t + 1, u (x, s)) Ω ∧
      ContinuousOn (fun x => ∫ s in t..t + 1, u (x, s)) (closure Ω) ∧
      ContinuousOn Dw (closure Ω) ∧
      (∀ x ∈ Ω, HasFDerivAt (fun y => ∫ s in t..t + 1, u (y, s)) (Dw x) x) ∧
      (∀ x ∈ Ω, -nonDivergenceOp a b c (fun y => ∫ s in t..t + 1, u (y, s)) x = g x) ∧
      (∀ x ∈ frontier Ω, Dw x (p x) + p0 x * (∫ s in t..t + 1, u (x, s)) = 0) ∧
      ContinuousOn g (closure Ω) ∧
      (∀ x ∈ Ω, g x = (∫ s in t..t + 1, f x (u (x, s)) (gradient (fun y => u (y, s)) x)) -
        (u (x, t + 1) - u (x, t))) ∧
      (∀ M : ℝ, (∀ s : ℝ, 0 ≤ s → ∀ x ∈ Ω, |u (x, s)| ≤ M) →
        ∀ x ∈ closure Ω, |∫ s in t..t + 1, u (x, s)| ≤ M) ∧
      ∀ Mf M : ℝ, (∀ s : ℝ, t ≤ s → ∀ x ∈ Ω,
          |f x (u (x, s)) (gradient (fun y => u (y, s)) x)| ≤ Mf) →
        (∀ s : ℝ, 0 ≤ s → ∀ x ∈ Ω, |u (x, s)| ≤ M) → ∀ x ∈ closure Ω, |g x| ≤ Mf + 2 * M := by
  have hΩ : IsOpen Ω := (TauCeti.PDE.isSmoothConnectedDomain_iff.mp hset.1).1.isOpen
  have hT : (0 : ℝ) < t + 1 := by linarith
  obtain ⟨-, -, ⟨-, Du', hDuc', hDu', hBsub⟩, ⟨-, Du, hDuc, hDu, hBsup⟩⟩ := hu_sol (t + 1) hT
  have hC21 : IsC21On (Ω ×ˢ Ioi 0) u := isC21On_of_classical hΩ fun T hT => (hu_sol T hT).1
  have h1 : t ≤ t + 1 := by linarith
  have hI : Icc t (t + 1) ⊆ Ioc 0 (t + 1) := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hI' : Icc t (t + 1) ⊆ Ioi 0 := fun s hs => lt_of_lt_of_le ht hs.1
  have hI0 : Icc t (t + 1) ⊆ Ici 0 := fun s hs => le_of_lt (hI' hs)
  have hUI : uIcc t (t + 1) = Icc t (t + 1) := uIcc_of_le h1
  have hIoc : Ι t (t + 1) ⊆ Icc t (t + 1) := by
    rw [uIoc_of_le h1]
    exact Ioc_subset_Icc_self
  -- the two boundary derivatives agree
  have hDDu : EqOn Du Du' (closure Ω ×ˢ Ioc 0 (t + 1)) := by
    have h0 : EqOn Du Du' (Ω ×ˢ Ioc 0 (t + 1)) := fun X hX => (hDu X hX).unique (hDu' X hX)
    refine h0.of_subset_closure hDuc hDuc' (prod_mono subset_closure le_rfl) ?_
    rw [closure_prod_eq]
    exact prod_mono le_rfl subset_closure
  have hfd : ∀ x ∈ Ω, ∀ s ∈ Icc t (t + 1), fderiv ℝ (fun y => u (y, s)) x = Du (x, s) :=
    fun x hx s hs => (hDu (x, s) ⟨hx, hI hs⟩).fderiv
  -- continuity on `Ω̄ × [t, t + 1]`
  have hu_cI : ContinuousOn (fun z : E × ℝ => u (z.1, z.2)) (closure Ω ×ˢ Icc t (t + 1)) :=
    hu_cont.mono (prod_mono le_rfl hI0)
  have hDu_cI : ContinuousOn (fun z : E × ℝ => Du (z.1, z.2)) (closure Ω ×ˢ Icc t (t + 1)) :=
    hDuc.mono (prod_mono le_rfl hI)
  have hH_cI : ContinuousOn (fun z : E × ℝ => fderiv ℝ (fderiv ℝ (fun y => u (y, z.2))) z.1)
      (Ω ×ˢ Icc t (t + 1)) :=
    hC21.2.2.2.mono (prod_mono le_rfl hI')
  have hslice : ∀ x ∈ closure Ω, ∀ {G : Type} [TopologicalSpace G] {F : E × ℝ → G},
      ContinuousOn F (closure Ω ×ˢ Icc t (t + 1)) →
        ContinuousOn (fun s => F (x, s)) (Icc t (t + 1)) := fun x hx _ _ F hF =>
    hF.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hx, hs⟩
  -- the averages
  set w : E → ℝ := fun x => ∫ s in t..t + 1, u (x, s) with hw
  set Dw : E → E →L[ℝ] ℝ := fun x => ∫ s in t..t + 1, Du (x, s) with hDw
  set D2 : E → E →L[ℝ] E →L[ℝ] ℝ :=
    fun x => ∫ s in t..t + 1, fderiv ℝ (fderiv ℝ (fun y => u (y, s))) x with hD2
  set G : E → ℝ → ℝ := fun x s => f x (u (x, s)) ((toDual ℝ E).symm (Du (x, s))) with hG
  set g : E → ℝ := fun x => (∫ s in t..t + 1, G x s) - (u (x, t + 1) - u (x, t)) with hg
  have hwc : ContinuousOn w (closure Ω) :=
    continuousOn_intervalIntegral_of_continuousOn (F := fun x s => u (x, s)) h1 hu_cI
  have hDwc : ContinuousOn Dw (closure Ω) :=
    continuousOn_intervalIntegral_of_continuousOn (F := fun x s => Du (x, s)) h1 hDu_cI
  have hD2c : ContinuousOn D2 Ω :=
    continuousOn_intervalIntegral_of_continuousOn
      (F := fun x s => fderiv ℝ (fderiv ℝ (fun y => u (y, s))) x) h1 hH_cI
  have hw_der : ∀ x ∈ Ω, HasFDerivAt w (Dw x) x := fun x hx =>
    hasFDerivAt_intervalIntegral_of_continuousOn (F := fun x s => u (x, s))
      (F' := fun x s => Du (x, s)) hΩ h1 (hu_cI.mono (prod_mono subset_closure le_rfl))
      (hDu_cI.mono (prod_mono subset_closure le_rfl))
      (fun y hy s hs => hDu (y, s) ⟨hy, hI hs⟩) hx
  have hD_der : ∀ x ∈ Ω, HasFDerivAt Dw (D2 x) x := by
    intro x hx
    refine hasFDerivAt_intervalIntegral_of_continuousOn (F := fun x s => Du (x, s))
      (F' := fun x s => fderiv ℝ (fderiv ℝ (fun y => u (y, s))) x) hΩ h1
      (hDu_cI.mono (prod_mono subset_closure le_rfl)) hH_cI (fun y hy s hs => ?_) hx
    refine ((hC21.2.2.1 (y, s) ⟨hy, hI' hs⟩).hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [hΩ.mem_nhds hy] with z hz
    exact (hfd z hz s hs).symm
  have hw2 : ContDiffOn ℝ 2 w Ω := fun x hx => by
    refine ContDiffAt.contDiffWithinAt ?_
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
      contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨Dw, ⟨Ω, hΩ.mem_nhds hx, hw_der⟩, ?_⟩
    rw [Nat.cast_one, contDiffAt_one_iff]
    exact ⟨D2, Ω, hΩ.mem_nhds hx, hD2c, hD_der⟩
  -- continuity of `g`
  have hG_cI : ContinuousOn (fun z : E × ℝ => G z.1 z.2) (closure Ω ×ˢ Icc t (t + 1)) :=
    hf_cont.comp (continuousOn_fst.prodMk (hu_cI.prodMk
      ((toDual ℝ E).symm.continuous.comp_continuousOn hDu_cI))) fun z hz => ⟨hz.1, mem_univ _⟩
  have hut : ∀ r ∈ Ici (0 : ℝ), ContinuousOn (fun x => u (x, r)) (closure Ω) := fun r hr =>
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, hr⟩
  have hgc : ContinuousOn g (closure Ω) :=
    (continuousOn_intervalIntegral_of_continuousOn (F := G) h1 hG_cI).sub
      ((hut _ (hI0 ⟨h1, le_rfl⟩)).sub (hut _ (hI0 ⟨le_rfl, h1⟩)))
  have hg_eq : ∀ x ∈ Ω, g x = (∫ s in t..t + 1, f x (u (x, s))
      (gradient (fun y => u (y, s)) x)) - (u (x, t + 1) - u (x, t)) := by
    intro x hx
    simp only [hg]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [hUI] at hs
    simp only [hG, gradient, hfd x hx s hs]
  refine ⟨Dw, g, hw2, hwc, hDwc, hw_der, ?_, ?_, hgc, hg_eq, ?_, ?_⟩
  · -- the equation
    intro x hx
    have hxc : x ∈ closure Ω := subset_closure hx
    have hfw : fderiv ℝ w x = Dw x := (hw_der x hx).fderiv
    have hffw : fderiv ℝ (fderiv ℝ w) x = D2 x := by
      have hev : fderiv ℝ w =ᶠ[𝓝 x] Dw := by
        filter_upwards [hΩ.mem_nhds hx] with y hy using (hw_der y hy).fderiv
      rw [hev.fderiv_eq, (hD_der x hx).fderiv]
    have hcu : ContinuousOn (fun s => u (x, s)) (Icc t (t + 1)) := hslice x hxc hu_cI
    have hcD : ContinuousOn (fun s => Du (x, s)) (Icc t (t + 1)) := hslice x hxc hDu_cI
    have hcG : ContinuousOn (fun s => G x s) (Icc t (t + 1)) := hslice x hxc hG_cI
    have hcH : ContinuousOn (fun s => fderiv ℝ (fderiv ℝ (fun y => u (y, s))) x)
        (Icc t (t + 1)) :=
      hH_cI.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hx, hs⟩
    set H : ℝ → Fin N → Fin N → ℝ := fun s i j => fderiv ℝ (fderiv ℝ (fun y => u (y, s))) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) with hH
    have hcHij : ∀ i j, ContinuousOn (fun s => H s i j) (Icc t (t + 1)) := fun i j =>
      (hcH.clm_apply continuousOn_const).clm_apply continuousOn_const
    -- the time derivative
    have hfdu : ContinuousOn (fderiv ℝ u) (Ω ×ˢ Ioi 0) :=
      hC21.2.1.continuousOn_fderiv_of_isOpen hC21.1 le_rfl
    set ut : ℝ → ℝ := fun s => fderiv ℝ u (x, s) (0, 1) with hut_def
    have hut_der : ∀ s ∈ Icc t (t + 1), HasDerivAt (fun r => u (x, r)) (ut s) s := by
      intro s hs
      have hd : DifferentiableAt ℝ u (x, s) :=
        (hC21.2.1.contDiffAt (hC21.1.mem_nhds ⟨hx, hI' hs⟩)).differentiableAt one_ne_zero
      exact hd.hasFDerivAt.comp_hasDerivAt (x := s)
        ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
    have hcut : ContinuousOn ut (Icc t (t + 1)) :=
      (hfdu.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs => ⟨hx, hI' hs⟩).clm_apply continuousOn_const
    have hFTC : ∫ s in t..t + 1, ut s = u (x, t + 1) - u (x, t) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hut_der s (hUI ▸ hs))
        (hcut.intervalIntegrable_of_Icc h1)
    -- the pointwise equation
    have key : ∀ s ∈ Icc t (t + 1),
        ∑ i, ∑ j, a x i j * H s i j + Du (x, s) (b x) + c x * u (x, s) = ut s - G x s := by
      intro s hs
      have he := parabolicOp_eq_of_classical (a := fun X => a X.1) (b := fun X => b X.1)
        (c := fun X => c X.1) (f := fun X s q => f X.1 s q) hΩ (fun T hT => (hu_sol T hT).1)
        (fun T hT => (hu_sol T hT).2.1) (X := (x, s)) ⟨hx, hI' hs⟩
      simp only [parabolicOp, nonDivergenceOp_apply, gradient, hfd x hx s hs,
        (hut_der s hs).deriv] at he
      simp only [hG, hH]
      linarith
    -- the integral of the elliptic part
    have hD2ij : ∀ i j, D2 x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        ∫ s in t..t + 1, H s i j := by
      intro i j
      simp only [hD2, hH]
      rw [ContinuousLinearMap.intervalIntegral_apply (hcH.intervalIntegrable_of_Icc h1),
        ContinuousLinearMap.intervalIntegral_apply
          ((hcH.clm_apply continuousOn_const).intervalIntegrable_of_Icc h1)]
    have hDb : Dw x (b x) = ∫ s in t..t + 1, Du (x, s) (b x) :=
      ContinuousLinearMap.intervalIntegral_apply (hcD.intervalIntegrable_of_Icc h1) _
    have hcS : ContinuousOn (fun s => ∑ i, ∑ j, a x i j * H s i j) (Icc t (t + 1)) :=
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        continuousOn_const.mul (hcHij i j)
    have hsum : nonDivergenceOp a b c w x = ∫ s in t..t + 1,
        (∑ i, ∑ j, a x i j * H s i j + Du (x, s) (b x) + c x * u (x, s)) := by
      have hcDb : ContinuousOn (fun s => Du (x, s) (b x)) (Icc t (t + 1)) :=
        hcD.clm_apply continuousOn_const
      have hcCu : ContinuousOn (fun s => c x * u (x, s)) (Icc t (t + 1)) :=
        continuousOn_const.mul hcu
      have e1 := intervalIntegral.integral_add (μ := volume) (a := t) (b := t + 1)
        (f := fun s => ∑ i, ∑ j, a x i j * H s i j + Du (x, s) (b x))
        (g := fun s => c x * u (x, s)) ((hcS.add hcDb).intervalIntegrable_of_Icc h1)
        (hcCu.intervalIntegrable_of_Icc h1)
      have e2 := intervalIntegral.integral_add (μ := volume) (a := t) (b := t + 1)
        (f := fun s => ∑ i, ∑ j, a x i j * H s i j) (g := fun s => Du (x, s) (b x))
        (hcS.intervalIntegrable_of_Icc h1) (hcDb.intervalIntegrable_of_Icc h1)
      have e3 := intervalIntegral.integral_finsetSum (μ := volume) (a := t) (b := t + 1)
        (s := Finset.univ) (f := fun i s => ∑ j, a x i j * H s i j) fun i _ =>
          (continuousOn_finsetSum _ fun j _ =>
            continuousOn_const.mul (hcHij i j)).intervalIntegrable_of_Icc h1
      rw [e1, e2, e3, intervalIntegral.integral_const_mul, nonDivergenceOp_apply, hffw, hfw,
        hDb]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum (μ := volume) (a := t) (b := t + 1)
        (s := Finset.univ) (f := fun j s => a x i j * H s i j) fun j _ =>
          (continuousOn_const.mul (hcHij i j)).intervalIntegrable_of_Icc h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, hD2ij]
    rw [hsum, intervalIntegral.integral_congr (fun s hs => key s (hUI ▸ hs)),
      intervalIntegral.integral_sub (hcut.intervalIntegrable_of_Icc h1)
        (hcG.intervalIntegrable_of_Icc h1), hFTC]
    simp only [hg]
    ring
  · -- the boundary condition
    intro x hx
    have hxc : x ∈ closure Ω := frontier_subset_closure hx
    have hint : IntervalIntegrable (fun s => Du (x, s)) volume t (t + 1) :=
      (hslice x hxc hDu_cI).intervalIntegrable_of_Icc h1
    have hintu : IntervalIntegrable (fun s => u (x, s)) volume t (t + 1) :=
      (hslice x hxc hu_cI).intervalIntegrable_of_Icc h1
    have hint' : IntervalIntegrable (fun s => Du (x, s) (p x)) volume t (t + 1) :=
      ((hslice x hxc hDu_cI).clm_apply continuousOn_const).intervalIntegrable_of_Icc h1
    simp only [hDw]
    rw [ContinuousLinearMap.intervalIntegral_apply hint, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hint' (hintu.const_mul _)]
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans
      intervalIntegral.integral_zero
    rw [hUI] at hs
    have h1' := hBsup (x, s) ⟨hx, hI hs⟩
    have h2' := hBsub (x, s) ⟨hx, hI hs⟩
    rw [← hDDu ⟨hxc, hI hs⟩] at h2'
    exact le_antisymm h2' h1'
  · -- bound on `w`
    intro M hM
    refine le_on_closure (fun x hx => ?_) hwc.abs continuousOn_const
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + 1)
      (f := fun s => u (x, s)) (C := M) fun s hs => hM s (hI0 (hIoc hs)) x hx
    simpa [Real.norm_eq_abs] using this
  · -- bound on `g`
    intro Mf M hMf hM
    refine le_on_closure (fun x hx => ?_) hgc.abs continuousOn_const
    rw [hg_eq x hx]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + 1)
      (f := fun s => f x (u (x, s)) (gradient (fun y => u (y, s)) x)) (C := Mf)
      fun s hs => hMf s (hIoc hs).1 x hx
    simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_one, mul_one] at hi
    have h2 := hM (t + 1) hT.le x hx
    have h3 := hM t ht.le x hx
    have h4 := abs_sub (∫ s in t..t + 1, f x (u (x, s)) (gradient (fun y => u (y, s)) x))
      (u (x, t + 1) - u (x, t))
    have h5 := abs_sub (u (x, t + 1)) (u (x, t))
    linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
