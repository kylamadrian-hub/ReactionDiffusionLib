/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225Le
public import Mathlib.MeasureTheory.Integral.Average
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225Indep
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.TimeInt
import ReactionDiffusionLib.LamLou.Ch01.Thm1_3_6
import ReactionDiffusionLib.LamLou.Ch01.Prop1_3_19
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Lem221Parts
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Rem222

/-!
# Lam–Lou, Corollary 2.2.11: bounds for a continuous potential (internal)

Corollary 2.2.11 (p. 44) has a potential `c ∈ C(Ω̄ × ℝ)` only. The parts of Lemmas 2.2.1 and
2.2.5 that it uses need continuity of `c` only:

* `lem_2_2_5_cont`: `λ₁ ≤ μ₁`, and `λ₁ = μ₁` forces `c − ĉ` to be independent of `x`
  (the proof of the internal `lem_2_2_5` without its converse part);
* `lower_cont`: the lower bound `−∫_0^1 max_x c(x, t) dt ≤ λ₁` of (2.7) (Remark 2.2.2);
* `lt_of_hat_const`: if `ĉ` is constant on `Ω` and `c` is nonconstant in `x`, then
  `λ₁ < −(1/|Ω|) ∫_Ω ĉ` (strict upper bound of (2.7));
* `sSup_eq_average_of_const`: for a function constant on `Ω`, `max = average`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Cor

open MeasureTheory Set TauCeti.PDE
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Lemma 2.2.5 for a continuous potential**: `λ₁ ≤ μ₁`, and `λ₁ = μ₁` forces
`c(x, t) − ĉ(x)` to be independent of `x`. -/
theorem lem_2_2_5_cont {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hcU : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d)
    {lam1 mu1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam1)
    (hmu1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (fun x => -inwardUnitNormal Ω x) 0 mu1) :
    lam1 ≤ mu1 ∧
      (lam1 = mu1 → ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ,
        c (x, t) - (∫ s in (0 : ℝ)..1, c (x, s)) = c (y, t) - ∫ s in (0 : ℝ)..1, c (y, s)) := by
  have hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    hcU.mono (prod_mono subset_rfl (subset_univ _))
  obtain ⟨φ, Du, uxx, ut, h, heq, -, hle, hdef⟩ := Ch02Reg.lem_2_2_5_data hΩ hcc hd hlam1 hmu1
  refine ⟨hle, fun heq' => ?_⟩
  have hG := h.dlog_eq_of_ae (h.ae_dlog_eq hd hcc heq (hdef heq'))
  exact h.indep_of_dt_log (isSmoothConnectedDomain_iff.mp hΩ).2.isPreconnected hcU hcper hG
    (h.ae_dt_log_eq hcc heq hG)

/-- **Lower bound of (2.7) for a continuous potential** (Remark 2.2.2). -/
theorem lower_cont {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d)
    {lam1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam1) :
    -(∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) ≤ lam1 :=
  (Ch02Qual.rem_2_2_2 (Ch02Qual.neumann_setting hΩ hd hcc)
    (fun x hx t => ⟨rfl, rfl, hcper x hx t⟩) hlam1).1

/-- For a function constant on the nonempty open bounded set `Ω`, the supremum over `Ω` equals
the average over `Ω`. -/
theorem sSup_eq_average_of_const {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {f : E → ℝ}
    (hf : ∀ x ∈ Ω, ∀ y ∈ Ω, f x = f y) : sSup (f '' Ω) = ⨍ x in Ω, f x := by
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have himg : f '' Ω = {f x₀} := by
    ext z
    simp only [mem_image, mem_singleton_iff]
    exact ⟨fun ⟨x, hx, hz⟩ => hz ▸ hf x hx x₀ hx₀, fun hz => ⟨x₀, hx₀, hz.symm⟩⟩
  have hV0 : volume Ω ≠ 0 := hΩ.isOpen.measure_ne_zero volume hΩ.nonempty
  have hVt : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  have hpos : 0 < volume.real Ω := ENNReal.toReal_pos hV0 hVt
  rw [himg, csSup_singleton, setAverage_eq,
    setIntegral_congr_fun hΩ.isOpen.measurableSet (fun x hx => hf x hx x₀ hx₀),
    setIntegral_const, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- **Strict upper bound for Corollary 2.2.11**: if `ĉ` is constant on `Ω` and `c` is
nonconstant in `x`, then `λ₁ < −(1/|Ω|) ∫_Ω ĉ`. -/
theorem lt_of_hat_const {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hcU : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    (hx : ∃ t : ℝ, ∃ x ∈ Ω, ∃ y ∈ Ω, c (x, t) ≠ c (y, t))
    (hhat : ∀ x ∈ Ω, ∀ y ∈ Ω, (∫ t in (0 : ℝ)..1, c (x, t)) = ∫ t in (0 : ℝ)..1, c (y, t))
    {d : ℝ} (hd : 0 < d) {lam1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam1) :
    lam1 < -(⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) := by
  have hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    hcU.mono (prod_mono subset_rfl (subset_univ _))
  have hĉc : ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (closure Ω) :=
    Ch02Reg.continuousOn_timeInt hΩ.isBounded.isCompact_closure hcc
  obtain ⟨Ln, hLn⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  obtain ⟨μ, hμ⟩ := lamlou_thm_1_3_6 ⟨hΩ, continuousOn_const, continuousOn_const, hĉc,
    SmallDiffusion.ell_smul_one hd, SmallDiffusion.inner_normal_pos hΩ, fun _ _ => le_rfl⟩
    ⟨Ln, hLn⟩ ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
  have hH : ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0)
      (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) Ω :=
    ⟨0, fun x hx y hy => by simp [hhat x hx y hy]⟩
  have hμle := ((lamlou_prop_1_3_19 hΩ (by norm_num) (by norm_num) hH).1 d hd μ hμ).2
  obtain ⟨hle, heq⟩ := lem_2_2_5_cont hΩ hcU hcper hd hlam1 hμ
  refine lt_of_lt_of_le (lt_of_le_of_ne hle fun h => ?_) hμle
  obtain ⟨t, x, hx, y, hy, hne⟩ := hx
  have h1 := heq h x hx y hy t
  rw [hhat x hx y hy] at h1
  exact hne (by linarith)

end ReactionDiffusionLib.LamLou.Internal.Ch02Cor

end
