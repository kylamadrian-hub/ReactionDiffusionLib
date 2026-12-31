/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225Main
import ReactionDiffusionLib.LamLou.Ch01.Thm1_3_6
import ReactionDiffusionLib.LamLou.Ch02.Rem2_2_6
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.TimeAverage

/-!
# Lam–Lou, Lemma 2.2.1: the upper bound (internal)

Lam–Lou, proof of Lemma 2.2.1 (p. 37), upper bound of (2.7): `λ₁ ≤ μ₁ ≤ −(1/|Ω|) ∫_Ω ĉ`, by
Lemma 2.2.5 (`lem_2_2_5`) and Remark 2.2.6 (`lamlou_rem_2_2_6`); the elliptic
principal eigenvalue `μ₁` exists by Theorem 1.3.6 (`ĉ` is Hölder continuous on `Ω̄`).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set TauCeti.PDE
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Lemma 2.2.1, upper bound** `λ₁ ≤ −(1/|Ω|) ∫_Ω ∫_0^1 c`. -/
theorem lem_2_2_1_upper {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d)
    {lam1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam1) :
    lam1 ≤ -(⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) := by
  obtain ⟨K, hK⟩ := hc
  have hĉc : ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (closure Ω) :=
    (Ch02Qual.holderOnWith_timeAvg hα hK).continuousOn hα
  obtain ⟨Ln, hLn⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  obtain ⟨μ, hμ⟩ := lamlou_thm_1_3_6 ⟨hΩ, continuousOn_const, continuousOn_const, hĉc,
    SmallDiffusion.ell_smul_one hd, SmallDiffusion.inner_normal_pos hΩ, fun _ _ => le_rfl⟩
    ⟨Ln, hLn⟩ ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
  exact (lem_2_2_5 hΩ hα ⟨K, hK⟩ hcper hd hlam1 hμ).1.trans
    (lamlou_rem_2_2_6 hΩ hα hα1 ⟨K, hK⟩ hcper hd hμ)

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
