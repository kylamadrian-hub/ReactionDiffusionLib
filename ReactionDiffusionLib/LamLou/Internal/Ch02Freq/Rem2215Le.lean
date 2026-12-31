/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Freq.EigenScale
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.LamLou.Internal.Ch02Cor.Upper
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.TimeInt
import ReactionDiffusionLib.LamLou.Ch01.Thm1_3_6
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz

/-!
# Lam–Lou, Remark 2.2.15, second part (internal)

Lam–Lou, Remark 2.2.15 (p. 50): "`λ(τ) ≤ μ_1` holds for all `τ > 0`; i.e. this gives another
proof of Lemma 2.2.5." Here `λ(τ)` is the principal eigenvalue of
`∂_t u − Δu − c(x, τ t) u = λ u` with period `1/τ` and zero Neumann condition, `μ_1` that of
`−Δ − ĉ`. The book obtains the inequality from Theorem 2.2.13 and the limit `τ → ∞`; here it is
obtained, as the book's "i.e." indicates, from Lemma 2.2.5 after the change of variable
`t ↦ τ t`: by `principal_tscale` (`κ = τ⁻¹`), `τ⁻¹ λ(τ)` is the principal eigenvalue of the
period-`1` problem with diffusion `τ⁻¹` and potential `τ⁻¹ c`; Lemma 2.2.5 (continuous form
`lem_2_2_5_cont`) bounds it by the elliptic eigenvalue for `τ⁻¹ Δ + τ⁻¹ ĉ`, which is `τ⁻¹ μ_1`
(item 4 of the principal eigenvalue applied to the eigenfunction of `μ_1`;
`obliqueStrong_smul`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Freq

open MeasureTheory Set TauCeti.PDE
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Multiplying the elliptic Neumann problem `−Δu − c u = f` by `s`. -/
theorem obliqueStrong_smul {Ω : Set E} {s : ℝ} {p : E → E} {c c' u f f' : E → ℝ}
    (h : IsObliqueStrongSolution Ω (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c p 0 u f)
    (hc : ∀ x, c' x = s * c x) (hf : ∀ x, f' x = s * f x) :
    IsObliqueStrongSolution Ω (fun _ => s • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c' p 0 u f' := by
  obtain ⟨hcont, Du, D2u, hW, hDc, hae, hbc⟩ := h
  refine ⟨hcont, Du, D2u, hW, hDc, ?_, hbc⟩
  filter_upwards [hae] with x hx
  simp only [GilbargTrudinger.strongOp, Matrix.smul_apply, smul_eq_mul] at hx ⊢
  rw [hf, hc, ← hx]
  simp only [Pi.zero_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [mul_neg, mul_add, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  ring_nf

/-- **The frequency problem rescaled to period `1`**: if `λ` is the principal eigenvalue of
`∂_t u − Δu − c(x, τ t) u = λ u` with period `1/τ`, then `τ⁻¹ λ` is that of
`∂_t u − τ⁻¹ Δu − τ⁻¹ c u` with period `1` (Neumann). -/
theorem principal_freq_rescale {Ω : Set E} (hΩ : IsOpen Ω) {c : E × ℝ → ℝ} {τ : ℝ}
    (hτ : 0 < τ) {lam : ℝ}
    (h : IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 lam) :
    IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => τ⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => τ⁻¹ * c X)
      (fun X => -inwardUnitNormal Ω X.1) 0 (τ⁻¹ * lam) := by
  have hτi : 0 < τ⁻¹ := inv_pos.2 hτ
  have hT : τ⁻¹ * 1 = 1 / τ := by rw [mul_one, one_div]
  refine principal_tscale (a := fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) (b := 0)
    (c := fun X => c (X.1, τ * X.2)) (p := fun X => -inwardUnitNormal Ω X.1) (p0 := 0)
    hΩ hτi hT (fun _ => rfl) (fun _ => ?_) (fun X => ?_) (fun _ => rfl) (fun _ => rfl) h
  · simp only [Pi.zero_apply, smul_zero]
  · change τ⁻¹ * c X = τ⁻¹ * c (X.1, τ * (τ⁻¹ * X.2))
    rw [mul_inv_cancel_left₀ hτ.ne']

/-- **Remark 2.2.15, second part**: `λ(τ) ≤ μ₁` for every `τ > 0`. -/
theorem rem_2_2_15_le {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ} {α : ℝ≥0}
    (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    {lam : ℝ → ℝ}
    (hlam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam τ)) {mu1 : ℝ}
    (hmu1 : IsObliquePrincipalEigenvalue Ω (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (fun x => -inwardUnitNormal Ω x) 0 mu1)
    {τ : ℝ} (hτ : 0 < τ) : lam τ ≤ mu1 := by
  obtain ⟨K, hK⟩ := hc
  have hτi : 0 < τ⁻¹ := inv_pos.2 hτ
  have hτ0 : τ ≠ 0 := hτ.ne'
  set c' : E × ℝ → ℝ := fun X => τ⁻¹ * c X with hc'
  -- the period-`1` problem with diffusion `τ⁻¹` and potential `τ⁻¹ c`
  have hP : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => τ⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c'
      (fun X => -inwardUnitNormal Ω X.1) 0 (τ⁻¹ * lam τ) :=
    principal_freq_rescale hΩ.isOpen hτ (hlam τ hτ)
  have hcU : ContinuousOn c' (closure Ω ×ˢ univ) := continuousOn_const.mul (hK.continuousOn hα)
  have hcper' : ∀ x ∈ closure Ω, ∀ t : ℝ, c' (x, t + 1) = c' (x, t) := fun x hx t => by
    simp only [hc', hcper x hx t]
  -- the elliptic eigenvalue for `τ⁻¹ Δ + τ⁻¹ ĉ`
  have hcc : ContinuousOn c' (closure Ω ×ˢ Icc 0 1) :=
    hcU.mono (prod_mono subset_rfl (subset_univ _))
  have hĉc : ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, c' (x, t)) (closure Ω) :=
    Ch02Reg.continuousOn_timeInt hΩ.isBounded.isCompact_closure hcc
  obtain ⟨Ln, hLn⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  obtain ⟨μ, hμ⟩ := lamlou_thm_1_3_6 ⟨hΩ, continuousOn_const, continuousOn_const, hĉc,
    SmallDiffusion.ell_smul_one hτi, SmallDiffusion.inner_normal_pos hΩ, fun _ _ => le_rfl⟩
    ⟨Ln, hLn⟩ ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
  have hle := (Ch02Cor.lem_2_2_5_cont hΩ hcU hcper' hτi hP hμ).1
  obtain ⟨ψ, hψ, hψpos, -⟩ := hmu1
  obtain ⟨-, -, -, -, -, -, h4⟩ := hμ
  have hψ' := obliqueStrong_smul (s := τ⁻¹) (c' := fun x => ∫ t in (0 : ℝ)..1, c' (x, t))
    (f' := fun x => (τ⁻¹ * mu1) * ψ x) hψ
    (fun x => by simp only [hc']; exact intervalIntegral.integral_const_mul _ _)
    (fun x => by ring)
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hμe : τ⁻¹ * mu1 = μ := h4 _ ψ hψ' (fun x hx => (hψpos x hx).le)
    ⟨x₀, hx₀, (hψpos x₀ (subset_closure hx₀)).ne'⟩
  rw [← hμe] at hle
  exact le_of_mul_le_mul_left hle hτi

end ReactionDiffusionLib.LamLou.Internal.Ch02Freq

end
