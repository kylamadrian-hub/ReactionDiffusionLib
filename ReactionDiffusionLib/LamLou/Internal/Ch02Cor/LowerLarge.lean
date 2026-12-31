/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Est
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Aux
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.LogAvgOf
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Rem222
import ReactionDiffusionLib.LamLou.Internal.Ch02Cor.Upper

/-!
# Lam–Lou, Lemma 2.2.10, lower half, for a continuous potential (internal)

The estimate of the internal `Ch02Reg.lem_2_2_10` (Lemma 2.2.10: energy identity, Poincaré
inequality, mass ODE; `lem_2_2_10_est`) uses only the continuity of `c`, once the bound
`|λ₁(d)| ≤ sup |c|` is known. That bound comes from the lower bound of (2.7) (`lower_cont`) and
from an upper bound `λ₁(d) ≤ −(1/|Ω|) ∫_Ω ĉ`, taken here as a hypothesis (for Corollary 2.2.11 it
is `lt_of_hat_const`). Result: `λ₁(d) > −(1/|Ω|) ∫_Ω ĉ − δ` for all large `d`
(`lower_atTop_cont`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Cor

open MeasureTheory Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou.Internal.Ch02Reg
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Lemma 2.2.10, lower half, continuous potential**: given the upper bound
`λ₁(d) ≤ −⨍_Ω ĉ` for all `d > 0`, for every `δ > 0`, `−⨍_Ω ĉ − δ < λ₁(d)` for all large `d`. -/
theorem lower_atTop_cont {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hcU : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {lam1 : ℝ → ℝ}
    (hlam1 : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam1 d))
    (hup : ∀ d : ℝ, 0 < d → lam1 d ≤ -(⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ d in atTop, -(⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) - δ < lam1 d := by
  have hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    hcU.mono (Set.prod_mono subset_rfl (subset_univ _))
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  obtain ⟨M, hM'⟩ := (hΩb.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hcc
  have hM : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |c X| ≤ M := fun X hX => by
    simpa [Real.norm_eq_abs] using hM' X hX
  obtain ⟨CP, hCP0, hCP⟩ := exists_poincare_C1 hΩ
  set L : ℝ := -(⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) with hL
  -- `|λ₁| ≤ M`
  have hLb : |L| ≤ M := by
    have hĉ : ∀ x ∈ Ω, ‖∫ t in (0 : ℝ)..1, c (x, t)‖ ≤ M := fun x hx => by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M)
        (f := fun t => c (x, t)) fun t ht => by
          rw [uIoc_of_le zero_le_one] at ht
          exact hM' (x, t) ⟨subset_closure hx, Ioc_subset_Icc_self ht⟩
      simpa using h1
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) hΩb.measure_lt_top hĉ
    have hV : 0 < volume.real Ω := ENNReal.toReal_pos (hΩo.measure_ne_zero volume hΩ.nonempty)
      hΩb.measure_lt_top.ne
    rw [hL, abs_neg, setAverage_eq, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hV,
      inv_mul_le_iff₀ hV, mul_comm]
    simpa [Real.norm_eq_abs] using h1
  have hlow : ∀ d : ℝ, 0 < d → -M ≤ lam1 d := fun d hd => by
    have h1 := lower_cont hΩ hcc hcper hd (hlam1 d hd)
    have hsc := Ch02Qual.continuous_sSup_slice hΩb.isCompact_closure hΩ.nonempty hcU
    have h2 : ∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω) ≤ ∫ _ in (0 : ℝ)..1, M :=
      intervalIntegral.integral_mono_on zero_le_one (hsc.intervalIntegrable _ _)
        intervalIntegrable_const fun t ht =>
          csSup_le (hΩ.nonempty.image _) (forall_mem_image.2 fun x hx =>
            (le_abs_self _).trans (hM (x, t) ⟨subset_closure hx, ht⟩))
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h2
    linarith
  have hlam : ∀ d : ℝ, 0 < d → |lam1 d| ≤ M := fun d hd =>
    abs_le.2 ⟨hlow d hd, (hup d hd).trans ((le_abs_self _).trans hLb)⟩
  -- the lower estimate
  have hest : ∀ d : ℝ, 0 < d → lam1 d ≤ L - δ →
      d ≤ 2 * M * (CP * (1 + 4 * M ^ 2 *
        (Real.exp (2 * (2 * M)) * (1 / (Real.exp δ - 1) + 1)) ^ 2)) := by
    intro d hd hle
    obtain ⟨φ, hφ, hφpos, -⟩ := hlam1 d hd
    obtain ⟨Du, uxx, ut, h, hE, hB⟩ := logAvgHyp_of_strong hΩo hΩb hφ hφpos
    have hB' : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) 1, Du (x, t) (inwardUnitNormal Ω x) = 0 :=
      fun x hx t ht => by simpa [map_neg] using hB (x, t) ⟨hx, ht⟩
    exact lem_2_2_10_est hΩ h hB' hcc hd hE hM (hlam d hd) hCP0 hCP hδ
      (by rw [hL] at hle; linarith)
  filter_upwards [eventually_gt_atTop (max 0 (2 * M * (CP * (1 + 4 * M ^ 2 *
    (Real.exp (2 * (2 * M)) * (1 / (Real.exp δ - 1) + 1)) ^ 2))))] with d hd
  have hd0 : 0 < d := (le_max_left _ _).trans_lt hd
  by_contra hcon
  have h1 := hest d hd0 (by linarith [not_lt.1 hcon])
  linarith [(le_max_right _ _).trans_lt hd]

end ReactionDiffusionLib.LamLou.Internal.Ch02Cor

end
