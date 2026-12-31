/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225Le
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225Indep
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225If

/-!
# Lam–Lou, Lemma 2.2.5 (internal form)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 2.2.5
(p. 39). In the book: with `λ_1` the principal eigenvalue of (2.4), `λ_1 ≤ μ_1` for every
`d > 0`, with equality if and only if `c(x, t) − ĉ(x)` does not depend on `x`.

* `λ₁ ≤ μ₁` and `λ₁ = μ₁ ⇒` vanishing defect: `lem_2_2_5_data` (cross-multiplication of
  `w = exp ∫_0^1 log φ₁` with `ψ₁`, Green's identity);
* vanishing defect `⇒` `c − ĉ` independent of `x`: `LogAvgHyp.ae_dlog_eq`,
  `LogAvgHyp.ae_dt_log_eq`, `LogAvgHyp.indep_of_dt_log`;
* the converse: `lem_2_2_5_if` (explicit eigenfunction `e^{∫_0^t (c − ĉ)} ψ₁(x)`).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set TauCeti.PDE
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Lam–Lou, Lemma 2.2.5** (internal form, the statement of
`ReactionDiffusionLib.LamLou.lamlou_lem_2_2_5`). -/
theorem lem_2_2_5 {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ} {α : ℝ≥0}
    (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d)
    {lam1 mu1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam1)
    (hmu1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (fun x => -inwardUnitNormal Ω x) 0 mu1) :
    lam1 ≤ mu1 ∧
      (lam1 = mu1 ↔ ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ,
        c (x, t) - (∫ s in (0 : ℝ)..1, c (x, s)) = c (y, t) - ∫ s in (0 : ℝ)..1, c (y, s)) := by
  obtain ⟨K, hK⟩ := hc
  have hcU : ContinuousOn c (closure Ω ×ˢ univ) := hK.continuousOn hα
  have hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    hcU.mono (prod_mono subset_rfl (subset_univ _))
  obtain ⟨φ, Du, uxx, ut, h, heq, -, hle, hdef⟩ := lem_2_2_5_data hΩ hcc hd hlam1 hmu1
  refine ⟨hle, fun heq' => ?_, fun hind => lem_2_2_5_if hΩ hα ⟨K, hK⟩ hlam1 hmu1 hind⟩
  have hG := h.dlog_eq_of_ae (h.ae_dlog_eq hd hcc heq (hdef heq'))
  exact h.indep_of_dt_log (isSmoothConnectedDomain_iff.mp hΩ).2.isPreconnected hcU hcper hG
    (h.ae_dt_log_eq hcc heq hG)

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
