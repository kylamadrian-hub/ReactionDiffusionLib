/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem228Smooth
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.TimeAverage

/-!
# Lam–Lou, Lemma 2.2.8: the lower half (internal)

Lam–Lou, Lemma 2.2.8 (p. 40), `liminf_{d→0} λ₁ ≥ −max_{Ω̄} ĉ`, by a comparison argument
(the argument differs from the book's blow-up argument). For `ε > 0` let `g` be smooth with
`|c − g| < ε/4` on `Ω̄ × [0, 1]` (`exists_smooth_approx`), `P(x, t) = ∫_0^t g(x, s) ds`,
`Ψ(x, t) = P(x, t) − t P(x, 1)` (so `Ψ(·, 0) = Ψ(·, 1) = 0` and `Ψ_t = g − ĝ`), `ρ` a smooth
defining function of `Ω` with `∇ρ = ν` (inward unit normal) on `∂Ω`, and
`V = exp(−μ t + Ψ − M ρ)`, `μ = −max ĉ − ε`, `M ≥ sup |∇Ψ|`. Then `n · ∇V ≥ 0` on `∂Ω`,
`V(·, 1) = e^{−μ} V(·, 0)`, and
`V_t − d ΔV − c V = V (−μ + g − ĝ − c − d (ΔΘ + |∇Θ|²)) ≥ 0` once `d ≤ ε / (2 sup |ΔΘ + |∇Θ|²|)`,
so `le_of_super` gives `λ₁(d) ≥ μ` (`lower_eventually`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti.PDE
open scoped ContDiff NNReal Gradient

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- A smooth function `ρ` with `Dρ(x) ν(x) = 1` on `∂Ω` (`N ≥ 1`). -/
theorem exists_inward_defining (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ ∀ x ∈ frontier Ω,
      fderiv ℝ ρ x (inwardUnitNormal Ω x) = 1 ∧ ‖inwardUnitNormal Ω x‖ = 1 := by
  obtain ⟨hΩs, hΩc⟩ := isSmoothConnectedDomain_iff.1 hΩ
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · obtain rfl : N = 1 := by omega
    obtain ⟨a, b, hab, rfl⟩ :=
      ParamDependence.eq_interval_of_isConnected hΩs.isOpen hΩs.isBounded hΩc
    set p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1) with hp
    have hba : 0 < b - a := sub_pos.2 hab
    refine ⟨fun w => (b - a)⁻¹ * ((p w - a) * (b - p w)),
      contDiff_const.mul ((p.contDiff.sub contDiff_const).mul (contDiff_const.sub p.contDiff)),
      fun x hx => ?_⟩
    have h0 : HasFDerivAt (fun w => (p w - a) * (b - p w))
        ((p x - a) • (-p) + (b - p x) • p) x :=
      (p.hasFDerivAt.sub_const a).mul (p.hasFDerivAt.const_sub b)
    have hd := h0.const_mul (b - a)⁻¹
    have hΩo : IsOpen {w : EuclideanSpace ℝ (Fin 1) | a < w 0 ∧ w 0 < b} :=
      (isOpen_lt continuous_const p.continuous).inter (isOpen_lt p.continuous continuous_const)
    have hfr : x 0 = a ∨ x 0 = b := by
      have hcl : closure {w : EuclideanSpace ℝ (Fin 1) | a < w 0 ∧ w 0 < b} ⊆
          {w : EuclideanSpace ℝ (Fin 1) | a ≤ w 0 ∧ w 0 ≤ b} :=
        closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
          ((isClosed_le continuous_const p.continuous).inter
            (isClosed_le p.continuous continuous_const))
      have h1 := hcl hx.1
      have h2 : x ∉ {w : EuclideanSpace ℝ (Fin 1) | a < w 0 ∧ w 0 < b} := fun h =>
        hx.2 (by rw [hΩo.interior_eq]; exact h)
      by_contra hne
      push Not at hne
      exact h2 ⟨lt_of_le_of_ne h1.1 (Ne.symm hne.1), lt_of_le_of_ne h1.2 hne.2⟩
    rw [hd.fderiv]
    rcases hfr with h | h
    · rw [inwardUnitNormal_slab_of_eq_left 0 hab h]
      refine ⟨?_, by simp⟩
      simp [hp, h]
      field_simp
    · rw [inwardUnitNormal_slab_of_eq_right 0 hab h]
      refine ⟨?_, by simp⟩
      simp [hp, h]
      field_simp
      ring
  · obtain ⟨ρ, hρ, -, -, -, hgr⟩ := exists_globalSmoothDefiningFunction hN2 hΩs
    refine ⟨ρ, hρ, fun x hx => ?_⟩
    have hn : inwardUnitNormal Ω x = gradient ρ x :=
      inwardUnitNormal_eq_of_unique (((hgr x hx).2 _).2 rfl) fun ν' h => ((hgr x hx).2 ν').1 h
    have h1 : ‖gradient ρ x‖ = 1 := (hgr x hx).1
    refine ⟨?_, by rw [hn, h1]⟩
    rw [hn, ← inner_gradient_left, real_inner_self_eq_norm_sq, h1, one_pow]

/-- **Lemma 2.2.8, lower half** (`N ≥ 1`): for `ε > 0`, `λ₁(d) ≥ −max ĉ − ε` for small `d`. -/
theorem lower_eventually (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c : E × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {lam1 : ℝ → ℝ}
    (hlam1 : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam1 d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d < d₀ →
      -sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω) - ε ≤ lam1 d := by
  obtain ⟨Kc, hKc⟩ := hc
  have hcU : ContinuousOn c (closure Ω ×ˢ univ) := hKc.continuousOn hα
  set K := closure Ω ×ˢ Icc (0 : ℝ) 1 with hKdef
  have hcc : ContinuousOn c K := hcU.mono (Set.prod_mono subset_rfl (subset_univ _))
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hKc' : IsCompact K := hΩb.isCompact_closure.prod isCompact_Icc
  -- the time average and its supremum
  set ĉ : E → ℝ := fun x => ∫ t in (0 : ℝ)..1, c (x, t) with hĉ
  have hĉc : ContinuousOn ĉ (closure Ω) := (Ch02Qual.holderOnWith_timeAvg hα hKc).continuousOn hα
  have hbdd : BddAbove (ĉ '' Ω) :=
    (hΩb.isCompact_closure.image_of_continuousOn hĉc).bddAbove.mono (image_mono subset_closure)
  set Smax := sSup (ĉ '' Ω) with hSmax
  have hĉle : ∀ x ∈ Ω, ĉ x ≤ Smax := fun x hx => le_csSup hbdd (mem_image_of_mem _ hx)
  -- smooth approximation
  obtain ⟨g, hg, hcg⟩ := exists_smooth_approx hKc' hcc (by positivity : 0 < ε / 4)
  set P : E × ℝ → ℝ := fun X => ∫ s in (0 : ℝ)..X.2, g (X.1, s) with hPdef
  have hP : ContDiff ℝ ∞ P :=
    intervalIntegral.contDiff_parametric_primitive_of_contDiff (f := fun x s => g (x, s))
      (n := ⊤) hg 0
  set Ψ : E × ℝ → ℝ := fun X => P X - X.2 * P (X.1, 1) with hΨdef
  have hΨ : ContDiff ℝ ∞ Ψ :=
    hP.sub (contDiff_snd.mul (hP.comp (contDiff_fst.prodMk contDiff_const)))
  obtain ⟨ρ, hρ, hρν⟩ := exists_inward_defining hN hΩ
  obtain ⟨B1, hB1⟩ := hKc'.exists_bound_of_continuousOn
    (hΨ.continuous_fderiv (by simp)).continuousOn
  set M : ℝ := max B1 0 with hM
  set μ : ℝ := -Smax - ε with hμ
  set Θ : E × ℝ → ℝ := fun X => -μ * X.2 + Ψ X - M * ρ X.1 with hΘdef
  have hΘ : ContDiff ℝ ∞ Θ :=
    ((contDiff_const.mul contDiff_snd).add hΨ).sub (contDiff_const.mul (hρ.comp contDiff_fst))
  set V : E × ℝ → ℝ := fun X => Real.exp (Θ X) with hVdef
  have hV : ContDiff ℝ ∞ V := Real.contDiff_exp.comp hΘ
  -- the derivative of `Θ`
  have hΘd : ∀ X : E × ℝ, HasFDerivAt Θ ((-μ) • ContinuousLinearMap.snd ℝ E ℝ + fderiv ℝ Ψ X -
      M • (fderiv ℝ ρ X.1).comp (ContinuousLinearMap.fst ℝ E ℝ)) X := fun X => by
    have h1 : HasFDerivAt (fun X : E × ℝ => -μ * X.2) ((-μ) • ContinuousLinearMap.snd ℝ E ℝ) X :=
      (hasFDerivAt_snd).const_mul (-μ)
    have h2 := ((hΨ.differentiable (by simp)) X).hasFDerivAt
    have h3 : HasFDerivAt (fun X : E × ℝ => M * ρ X.1)
        (M • (fderiv ℝ ρ X.1).comp (ContinuousLinearMap.fst ℝ E ℝ)) X :=
      ((((hρ.differentiable (by simp)) X.1).hasFDerivAt).comp X hasFDerivAt_fst).const_mul M
    exact (h1.add h2).sub h3
  -- `Ψ_t = g − ĝ`
  have hΨt : ∀ X : E × ℝ, tder Ψ X = g X - P (X.1, 1) := fun X => by
    have hgc : Continuous fun s => g (X.1, s) := hg.continuous.comp (continuous_const.prodMk
      continuous_id)
    have h1 : HasDerivAt (fun s => Ψ (X.1, s)) (g (X.1, X.2) - 1 * P (X.1, 1)) X.2 := by
      have hPs : HasDerivAt (fun s => P (X.1, s)) (g (X.1, X.2)) X.2 :=
        (hgc.integral_hasStrictDerivAt 0 X.2).hasDerivAt
      exact hPs.sub ((hasDerivAt_id X.2).mul_const (P (X.1, 1)))
    have h2 : HasDerivAt (fun s => Ψ (X.1, s)) (fderiv ℝ Ψ X ((0 : E), (1 : ℝ))) X.2 := by
      have h3 : HasDerivAt (fun s : ℝ => (X.1, s)) ((0 : E), (1 : ℝ)) X.2 :=
        (hasDerivAt_const X.2 X.1).prodMk (hasDerivAt_id X.2)
      exact ((hΨ.differentiable (by simp)) X).hasFDerivAt.comp_hasDerivAt X.2 h3
    change fderiv ℝ Ψ X ((0 : E), (1 : ℝ)) = _
    rw [h2.unique h1, one_mul]
  -- the second-order term and its bound
  set S : E × ℝ → ℝ := fun X => ∑ i, (xxder Θ i i X + xder Θ i X * xder Θ i X) with hSdef
  have hSc : Continuous S := continuous_finsetSum _ fun i _ =>
    (((contDiff_xder hΘ i).continuous_fderiv (by simp)).clm_apply continuous_const).add
      ((contDiff_xder hΘ i).continuous.mul (contDiff_xder hΘ i).continuous)
  obtain ⟨B2, hB2⟩ := hKc'.exists_bound_of_continuousOn hSc.continuousOn
  refine ⟨ε / (2 * (|B2| + 1)), by positivity, fun d hd hdd => ?_⟩
  refine le_of_super hN hΩ hcc hcper hd (hlam1 d hd) hV (fun X _ => Real.exp_pos _)
    (μ := μ) (fun x hx => ?_) (fun X hX => ?_) (fun X hX => ?_)
  · -- `V(·, 1) = e^{−μ} V(·, 0)`
    simp only [hVdef, hΘdef, hΨdef, hPdef, intervalIntegral.integral_same, one_mul, sub_self,
      mul_zero, zero_mul, add_zero, mul_one]
    rw [← Real.exp_add]
    ring_nf
  · -- the supersolution inequality
    have hXK : X ∈ K := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    have e1 : tder V X - d * ∑ i, xxder V i i X - c X * V X =
        V X * (tder Θ X - d * S X - c X) := by
      simp only [hVdef, tder_exp hΘ, xxder_exp hΘ, hSdef, ← Finset.mul_sum]
      ring
    have e2 : tder Θ X = -μ + (g X - P (X.1, 1)) := by
      have h3 := hΨt X
      simp only [tder] at h3 ⊢
      rw [(hΘd X).fderiv]
      simp [h3]
    have hgX : c X - ε / 4 < g X := by
      have := hcg X hXK
      rw [abs_lt] at this
      linarith
    have hP1 : P (X.1, 1) ≤ ĉ X.1 + ε / 4 := by
      have h1 : ∫ s in (0 : ℝ)..1, g (X.1, s) ≤ ∫ s in (0 : ℝ)..1, (c (X.1, s) + ε / 4) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hg.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
          ((((hcc.comp (continuousOn_const.prodMk continuousOn_id) fun s hs =>
            ⟨subset_closure hX.1, hs⟩).add continuousOn_const).intervalIntegrable_of_Icc
            zero_le_one)) fun s hs => ?_
        have := hcg (X.1, s) ⟨subset_closure hX.1, hs⟩
        rw [abs_lt] at this
        linarith
      have hci : IntervalIntegrable (fun s => c (X.1, s)) volume 0 1 :=
        (hcc.comp (continuousOn_const.prodMk continuousOn_id) fun s hs =>
          ⟨subset_closure hX.1, hs⟩).intervalIntegrable_of_Icc zero_le_one
      rw [intervalIntegral.integral_add (f := fun s => c (X.1, s)) (g := fun _ => ε / 4) hci
        intervalIntegrable_const] at h1
      simpa using h1
    have hSX : d * S X ≤ ε / 2 := by
      have h1 : |S X| ≤ |B2| := (by simpa using hB2 X hXK : |S X| ≤ B2).trans (le_abs_self _)
      have h2 : d * S X ≤ d * |B2| := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hd.le
      have h3 : d * |B2| ≤ ε / 2 := by
        have h4 : d * (|B2| + 1) ≤ ε / 2 := by
          rw [lt_div_iff₀ (by positivity)] at hdd
          linarith
        nlinarith [abs_nonneg B2]
      linarith
    rw [e1]
    refine mul_nonneg (Real.exp_pos _).le ?_
    rw [e2]
    have := hĉle X.1 hX.1
    simp only [hμ]
    linarith
  · -- the boundary condition
    obtain ⟨hρ1, hν1⟩ := hρν X.1 hX.1
    have hXK : X ∈ K := ⟨frontier_subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩
    have e1 : fderiv ℝ V X (-inwardUnitNormal Ω X.1, 0) =
        V X * (fderiv ℝ Ψ X (-inwardUnitNormal Ω X.1, 0) + M) := by
      rw [hVdef, fderiv_exp_apply hΘ, (hΘd X).fderiv]
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', map_neg, hρ1, smul_eq_mul]
      ring
    rw [e1]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have h1 : |fderiv ℝ Ψ X (-inwardUnitNormal Ω X.1, 0)| ≤ B1 := by
      refine ((fderiv ℝ Ψ X).le_opNorm _).trans ?_
      have hn : ‖((-inwardUnitNormal Ω X.1, (0 : ℝ)) : E × ℝ)‖ = 1 := by
        simp [Prod.norm_def, hν1]
      rw [hn, mul_one]
      simpa using hB1 X hXK
    have h2 : B1 ≤ M := le_max_left _ _
    linarith [neg_abs_le (fderiv ℝ Ψ X (-inwardUnitNormal Ω X.1, 0))]

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
