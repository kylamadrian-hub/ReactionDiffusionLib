/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Lim.Step
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import Mathlib.Topology.MetricSpace.Holder
import ReactionDiffusionLib.LamLou.Internal.Ch02Freq.Rem2215Le

/-!
# Remark 2.2.15 (internal)

Lam–Lou, Remark 2.2.15 (p. 50): `lim_{τ→∞} λ(τ) = μ₁` and `λ(τ) ≤ μ₁` for all `τ > 0`
(Neumann conditions). The book quotes the limit from [24] (Liu–Lou–Peng–Zhou, Thm 1.3(ii),
whose proof refers to Nadin, Lemma 3.10). The Lean route (`tendsto_lam`): the lower bound
`μ₁ − λ(τ) ≤ 3 δ` for large `τ` (`Ch02Lim.sub_le_of_large`), obtained from the energy identity
of the adjoint eigenfunction `ψ_τ`, the ground state substitution with the elliptic
eigenfunction `ψ₁`, and the averaging of the fast time oscillation of `c − ĉ` through the
corrector of a smooth approximation of `c`; the upper bound is `Ch02Freq.rem_2_2_15_le`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Lim.tendsto_lam`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Lim.rem_2_2_15`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Lim

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **`λ(τ) → μ₁` as `τ → ∞`** (continuous periodic `c`, given `λ(τ) ≤ μ₁`). -/
theorem tendsto_lam {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {lam : ℝ → ℝ}
    (hlam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam τ)) {mu1 : ℝ}
    (hmu1 : IsObliquePrincipalEigenvalue Ω (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (fun x => -inwardUnitNormal Ω x) 0 mu1)
    (hle : ∀ τ : ℝ, 0 < τ → lam τ ≤ mu1) :
    Tendsto lam atTop (𝓝 mu1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / 6 with hδ
  have hδ0 : 0 < δ := by positivity
  set Kc : Set (E × ℝ) := closure Ω ×ˢ Icc (0 : ℝ) 1 with hKc
  have hKcomp : IsCompact Kc := hΩ.isBounded.isCompact_closure.prod isCompact_Icc
  have hcc : ContinuousOn c Kc := hc.mono (prod_mono subset_rfl (subset_univ _))
  obtain ⟨g, hg, hcg⟩ := exists_contDiff_near hKcomp hcc hδ0
  obtain ⟨ψ₁, hψ₁, hψ₁pos, -⟩ := hmu1
  obtain ⟨Du, uxx, ut, huD, hulap⟩ := exists_ground hΩ hψ₁
  have hupos : ∀ X ∈ Kc, 0 < ψ₁ X.1 := fun X hX => hψ₁pos X.1 hX.1
  -- the constants
  have hfc : ContinuousOn (fun X => (∑ i, Du X (EuclideanSpace.single i 1) ^ 2) / ψ₁ X.1 ^ 2)
      Kc :=
    (continuousOn_finsetSum _ fun i _ => (huD.contDi i).pow 2).div (huD.cont.pow 2)
      fun X hX => pow_ne_zero 2 (hupos X hX).ne'
  obtain ⟨K, hK⟩ := hKcomp.exists_bound_of_continuousOn hfc
  have hK' : ∀ X ∈ Kc, ∑ i, Du X (EuclideanSpace.single i 1) ^ 2 ≤ K * ψ₁ X.1 ^ 2 := by
    intro X hX
    have h := hK X hX
    rw [Real.norm_eq_abs] at h
    exact (div_le_iff₀ (pow_pos (hupos X hX) 2)).1 ((le_abs_self _).trans h)
  obtain ⟨C₀, hC₀⟩ := hKcomp.exists_bound_of_continuousOn
    (contDiff_corr hg).continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := hKcomp.exists_bound_of_continuousOn
    (continuous_dx (contDiff_corr hg)).continuousOn
  obtain ⟨Cc, hCc⟩ := hKcomp.exists_bound_of_continuousOn hcc
  set B₀ := max C₀ 0 with hB₀
  set B₁ := max C₁ 0 with hB₁
  have hB₀' : ∀ X ∈ Kc, |corr g X| ≤ B₀ := fun X hX =>
    (Real.norm_eq_abs _ ▸ hC₀ X hX).trans (le_max_left _ _)
  have hB₁' : ∀ X ∈ Kc, ∀ i, |dx (corr g) X (EuclideanSpace.single i 1)| ≤ B₁ := by
    intro X hX i
    have h := (dx (corr g) X).le_opNorm (EuclideanSpace.single i 1)
    rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
    exact h.trans ((hC₁ X hX).trans (le_max_left _ _))
  have hCc' : ∀ X ∈ Kc, |c X| ≤ Cc := fun X hX => Real.norm_eq_abs _ ▸ hCc X hX
  have hA : 0 ≤ 2 * B₀ + B₁ := by
    have := le_max_right C₀ 0
    have := le_max_right C₁ 0
    linarith
  set A := 2 * B₀ + B₁ with hAdef
  set Y := 2 * A * K + (N * B₁ + 2 * B₀ * (3 * Cc + |mu1|)) with hY
  refine ⟨max (2 * A + 1) (Y / δ + 1), fun τ hτ => ?_⟩
  have hτ1 : 2 * A + 1 ≤ τ := (le_max_left _ _).trans hτ
  have hτ2 : Y / δ + 1 ≤ τ := (le_max_right _ _).trans hτ
  have hτ0 : 0 < τ := by linarith
  have h1 : 2 * (τ⁻¹ * A) ≤ 1 := by
    rw [← mul_assoc, mul_comm 2, mul_assoc, inv_mul_le_iff₀ hτ0]
    linarith
  have h2 : τ⁻¹ * Y ≤ δ := by
    rw [inv_mul_le_iff₀ hτ0]
    have : Y / δ < τ := by linarith
    rw [div_lt_iff₀ hδ0] at this
    linarith
  have hsub := sub_le_of_large hΩ hc hcper hlam hle huD hupos hulap hK' hg
    (fun X hX => (hcg X hX).le) hB₀' hB₁' hCc' hA hτ0 h1 h2
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hle τ hτ0))]
  linarith

/-- **Lam–Lou, Remark 2.2.15** (internal form of the statement). -/
theorem rem_2_2_15 {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ} {α : ℝ≥0}
    (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {lam : ℝ → ℝ}
    (hlam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam τ)) {mu1 : ℝ}
    (hmu1 : IsObliquePrincipalEigenvalue Ω (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (fun x => -inwardUnitNormal Ω x) 0 mu1) :
    Tendsto lam atTop (𝓝 mu1) ∧ ∀ τ : ℝ, 0 < τ → lam τ ≤ mu1 := by
  have hle : ∀ τ : ℝ, 0 < τ → lam τ ≤ mu1 := fun τ hτ =>
    Ch02Freq.rem_2_2_15_le hΩ hα hc hcper hlam hmu1 hτ
  obtain ⟨K, hK⟩ := hc
  exact ⟨tendsto_lam hΩ (hK.continuousOn hα) hcper hlam hmu1 hle, hle⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Lim

end
