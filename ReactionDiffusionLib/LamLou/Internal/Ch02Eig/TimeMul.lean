/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.TimeCutoff
import TauCeti.Analysis.Sobolev.Leibniz

/-!
# Multiplication of strong solutions by smooth functions of time (internal)

* `isW21pSobolev_timeMul`: for `m ∈ C^∞(ℝ)` and `Q ⊆ ℝ^N × [t₁, t₂]`, `m(t) u ∈ W^{2,1}_p(Q)`
  with `D_t = m u_t + m' u`, `D_i = m D_i u`, `D_j D_i = m D_j D_i u` (the pattern of
  `Ch01KS.isW21pSobolev_exp_mul`, for a general time factor).
* `strongSol_timeMul`: if `u_t − a D²u − b Du − c u = f` a.e. in the strong sense, then
  `m(t) u` solves the same equation with right side `m f + m' u`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter TauCeti ReactionDiffusionLib.ParabolicEmbedding
open scoped ContDiff

variable {N : ℕ}

/-- **Leibniz rule for `m(t) u`** (see the module docstring). -/
theorem isW21pSobolev_timeMul {p : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)} {t₁ t₂ : ℝ}
    (hQ : Q ⊆ univ ×ˢ Icc t₁ t₂) {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m)
    {u ut : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {ux : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : IsW21pSobolev p Q (fun X => (u X : ℂ)) (fun X => (ut X : ℂ)) (fun i X => (ux i X : ℂ))
      (fun i j X => (uxx i j X : ℂ))) :
    IsW21pSobolev p Q (fun X => ((m X.2 * u X : ℝ) : ℂ))
      (fun X => ((m X.2 * ut X + deriv m X.2 * u X : ℝ) : ℂ))
      (fun i X => ((m X.2 * ux i X : ℝ) : ℂ))
      (fun i j X => ((m X.2 * uxx i j X : ℝ) : ℂ)) := by
  obtain ⟨hu, hux, huxx, hut, hdx, hdxx, hdt⟩ := h
  have hψc : ContDiff ℝ ∞ (fun X : EuclideanSpace ℝ (Fin N) × ℝ => m X.2) := hm.comp contDiff_snd
  have hη : Differentiable ℝ m := hm.differentiable (by simp)
  have hm'c : Continuous (deriv m) := hm.continuous_deriv (by simp)
  have hsp (i : Fin N) (X : EuclideanSpace ℝ (Fin N) × ℝ) :
      fderiv ℝ (fun X : EuclideanSpace ℝ (Fin N) × ℝ => m X.2) X
        ((EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) = 0 := by
    rw [Bounded.fderiv_comp_snd_apply hη]; simp
  have htm (X : EuclideanSpace ℝ (Fin N) × ℝ) :
      fderiv ℝ (fun X : EuclideanSpace ℝ (Fin N) × ℝ => m X.2) X
        (((0 : EuclideanSpace ℝ (Fin N)), (1 : ℝ))) = deriv m X.2 := by
    rw [Bounded.fderiv_comp_snd_apply hη]; simp
  have hbd : ∀ g : ℝ → ℝ, Continuous g → ∃ M, ∀ᵐ X ∂(volume.restrict Q), ‖g X.2‖ ≤ M := by
    intro g hg
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc t₁ t₂) hg.continuousOn
    refine ⟨M, ae_restrict_of_ae_restrict_of_subset hQ ?_⟩
    exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)).mono fun X hX => hM _ hX.2
  have hL {g : ℝ → ℝ} (hg : Continuous g) {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
      (hf : MemLp (fun X => (f X : ℂ)) (ENNReal.ofReal p) (volume.restrict Q)) :
      MemLp (fun X => ((g X.2 * f X : ℝ) : ℂ)) (ENNReal.ofReal p) (volume.restrict Q) := by
    obtain ⟨M, hM⟩ := hbd g hg
    refine hf.of_le_mul (c := M) ?_ ?_
    · have hψm : AEStronglyMeasurable (fun X : EuclideanSpace ℝ (Fin N) × ℝ =>
          ((g X.2 : ℝ) : ℂ)) (volume.restrict Q) :=
        (Complex.continuous_ofReal.comp (hg.comp continuous_snd)).aestronglyMeasurable
      have := hψm.mul hf.aestronglyMeasurable
      refine this.congr (Eventually.of_forall fun X => ?_)
      simp
    · filter_upwards [hM] with X hX
      rw [Complex.ofReal_mul, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right hX (norm_nonneg _)
  have hcongr (g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
      (fun X => ((m X.2 * g X : ℝ) : ℂ)) = fun X => m X.2 • (g X : ℂ) := by
    funext X; rw [Complex.real_smul, Complex.ofReal_mul]
  have htime : (fun X : EuclideanSpace ℝ (Fin N) × ℝ =>
      ((m X.2 * ut X + deriv m X.2 * u X : ℝ) : ℂ)) =
      (fun X => ((m X.2 * ut X : ℝ) : ℂ)) + fun X => ((deriv m X.2 * u X : ℝ) : ℂ) := by
    funext X; simp only [Pi.add_apply]; push_cast; ring
  have hmc := hm.continuous
  refine ⟨hL hmc hu, fun i => hL hmc (hux i), fun i j => hL hmc (huxx i j), ?_, fun i => ?_,
    fun i j => ?_, ?_⟩
  · rw [htime]
    exact (hL hmc hut).add (hL hm'c hu)
  · beta_reduce
    rw [hcongr u, hcongr (ux i)]
    refine ((hdx i).contDiff_smul hψc).congr_ae_deriv (Eventually.of_forall fun X => ?_)
    beta_reduce
    rw [hsp i X, zero_smul, add_zero]
  · beta_reduce
    rw [hcongr (ux i), hcongr (uxx i j)]
    refine ((hdxx i j).contDiff_smul hψc).congr_ae_deriv (Eventually.of_forall fun X => ?_)
    beta_reduce
    rw [hsp j X, zero_smul, add_zero]
  · rw [hcongr u]
    refine (hdt.contDiff_smul hψc).congr_ae_deriv (Eventually.of_forall fun X => ?_)
    beta_reduce
    rw [htm X, Complex.real_smul, Complex.real_smul]
    push_cast
    ring

/-- **Time factor in the equation**: `m(t) u` solves the equation with right side
`m f + m' u`. -/
theorem strongSol_timeMul {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)} {t₁ t₂ : ℝ}
    (hQ : Q ⊆ univ ×ˢ Icc t₁ t₂) {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : LamLou.IsParabolicStrongSolution q Q a b c f u) :
    LamLou.IsParabolicStrongSolution q Q a b c (fun X => m X.2 * f X + deriv m X.2 * u X)
      (fun X => m X.2 * u X) := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h
  refine ⟨fun X => m X.2 * ut X + deriv m X.2 * u X, fun i X => m X.2 * ux i X,
    fun i j X => m X.2 * uxx i j X, isW21pSobolev_timeMul hQ hm hW, ?_⟩
  filter_upwards [heq] with X hX
  have h1 : ∑ i, ∑ j, a X i j * (m X.2 * uxx i j X) = m X.2 * ∑ i, ∑ j, a X i j * uxx i j X := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, b X i * (m X.2 * ux i X) = m X.2 * ∑ i, b X i * ux i X := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, ← hX]
  ring

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig
