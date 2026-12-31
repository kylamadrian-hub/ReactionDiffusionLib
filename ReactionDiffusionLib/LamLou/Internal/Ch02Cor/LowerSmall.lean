/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem228Super
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.TimeInt
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lam–Lou, Lemma 2.2.8, lower half, for a continuous potential (internal)

The comparison argument of the internal `Ch02Reg.lower_eventually` (Lemma 2.2.8, lower half,
`N ≥ 1`) uses only the continuity of `c` on `Ω̄ × ℝ`: the smooth approximation `g` of `c` is
built from continuity alone (`exists_smooth_approx`). `lower_eventually_cont` is that proof with
the Hölder hypothesis replaced by continuity (the continuity of `ĉ` on `Ω̄` from
`continuousOn_timeInt`); it is used by Corollary 2.2.11, whose potential is only continuous.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Cor

open MeasureTheory Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou.Internal.Ch02Reg
open scoped ContDiff NNReal Gradient

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Lemma 2.2.8, lower half, continuous potential** (`N ≥ 1`): for `ε > 0`,
`λ₁(d) ≥ −max ĉ − ε` for small `d`. -/
theorem lower_eventually_cont (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c : E × ℝ → ℝ} (hcU : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {lam1 : ℝ → ℝ}
    (hlam1 : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam1 d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d < d₀ →
      -sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω) - ε ≤ lam1 d := by
  set K := closure Ω ×ˢ Icc (0 : ℝ) 1 with hKdef
  have hcc : ContinuousOn c K := hcU.mono (Set.prod_mono subset_rfl (subset_univ _))
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hKc' : IsCompact K := hΩb.isCompact_closure.prod isCompact_Icc
  -- the time average and its supremum
  set ĉ : E → ℝ := fun x => ∫ t in (0 : ℝ)..1, c (x, t) with hĉ
  have hĉc : ContinuousOn ĉ (closure Ω) := Ch02Reg.continuousOn_timeInt hΩb.isCompact_closure hcc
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

end ReactionDiffusionLib.LamLou.Internal.Ch02Cor

end
