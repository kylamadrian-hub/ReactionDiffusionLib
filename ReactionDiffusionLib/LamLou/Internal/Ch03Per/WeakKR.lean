/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.KRApply
import ReactionDiffusionLib.LamLou.Internal.AppB.ConeBridge
import ReactionDiffusionLib.LamLou.Internal.AppB.KreinRutmanGap
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Spectral

/-!
# Krein–Rutman for positive compact operators on `X ⊆ C(S)` (weak form, internal)

Let `X = absSpace E ⊆ C(S)` (`S` compact) contain a strictly positive element, and let
`P : X →L[ℝ] X` be compact and positive with `P x ≥ δ x` for some `x ≥ 0`, `x ≠ 0`, `δ > 0`.
Then the nonnegative cone of `X` is total (`isTotalCone_nnCone`), `r = r(P) ≥ δ > 0`, there is
a nonnegative eigenvector `u ≠ 0` with `P u = r u`, and every complex eigenvalue `z` of `P`
(eigenpair `(x, y)` of real and imaginary parts) has `|z| ≤ r` (`exists_nonneg_eigen`; weak
Krein–Rutman theorem `exists_eigenvector_gelfandRadius_of_isTotalCone`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.isTotalCone_nnCone`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.exists_nonneg_eigen`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open Set Filter Topology ReactionDiffusionLib.LamLou.Internal.Ch02Evol
  ReactionDiffusionLib.LamLou.Internal.Ch02Eig

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] {E : Submodule ℝ C(S, ℝ)}

/-- The nonnegative cone of `X = absSpace E` (as `Ch02Eig.posCone`, with an exposed body). -/
@[expose] def nnCone (E : Submodule ℝ C(S, ℝ)) : Set (absSpace E) :=
  {y | ∀ x, 0 ≤ (y : C(S, ℝ)) x}

theorem mem_nnCone {y : absSpace E} : y ∈ nnCone E ↔ ∀ x, 0 ≤ (y : C(S, ℝ)) x := Iff.rfl

/-- Positive elements are interior points of the cone. -/
theorem mem_interior_nnCone {y : absSpace E} (hy : ∀ x, 0 < (y : C(S, ℝ)) x) :
    y ∈ interior (nnCone E) := by
  obtain ⟨ε, hε, hεy⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ (y : C(S, ℝ)) x := by
    rcases isEmpty_or_nonempty S with hS | hS
    · exact ⟨1, one_pos, fun x => isEmptyElim x⟩
    · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
        (y : C(S, ℝ)).continuous.continuousOn
      exact ⟨(y : C(S, ℝ)) x₀, hy x₀, fun x => hx₀ (mem_univ x)⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ε, hε, fun g hg x => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hg
  have h1 := norm_le_of_absSpace (g - y) x
  simp only [Submodule.coe_sub, ContinuousMap.sub_apply] at h1
  have := (abs_le.1 (h1.trans hg.le)).1
  linarith [hεy x]

theorem isProperConvexCone_nnCone : IsProperConvexCone (nnCone E) := by
  refine ⟨?_, ?_, fun _ => le_rfl, fun c hc y hy x => ?_, fun y hy hny => ?_⟩
  · have heq : nnCone E = ⋂ x : S, {y : absSpace E | 0 ≤ (y : C(S, ℝ)) x} := by
      ext y; simp [nnCone]
    rw [heq]
    refine isClosed_iInter fun x => isClosed_le continuous_const ?_
    exact (continuous_eval_const x).comp continuous_subtype_val
  · intro f hf g hg a b ha hb _ x
    simp only [Submodule.coe_add, Submodule.coe_smul, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hf x)) (mul_nonneg hb (hg x))
  · simp only [Submodule.coe_smul, ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_nonneg hc (hy x)
  · ext1; ext1 x
    have h2 := hny x
    simp only [Submodule.coe_neg, ContinuousMap.neg_apply, neg_nonneg] at h2
    exact le_antisymm h2 (hy x)

theorem smul_mem_nnCone {y : absSpace E} (hy : y ∈ nnCone E) {t : ℝ} (ht : 0 ≤ t) :
    t • y ∈ nnCone E := fun x => by
  simp only [Submodule.coe_smul, ContinuousMap.smul_apply, smul_eq_mul]
  exact mul_nonneg ht (hy x)

/-- **The cone is total** if `X` contains a strictly positive element. -/
theorem isTotalCone_nnCone {e : absSpace E} (he : ∀ x, 0 < (e : C(S, ℝ)) x) :
    LamLou.IsTotalCone (nnCone E) := by
  refine ⟨LamLou.IsCone.of_isProperConvexCone isProperConvexCone_nnCone, ?_⟩
  have huniv : {z : absSpace E | ∃ x ∈ nnCone E, ∃ y ∈ nnCone E, z = x - y} = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (mem_interior_iff_mem_nhds.1 (mem_interior_nnCone he))
    set t : ℝ := ε / (2 * (‖z‖ + 1)) with ht
    have ht0 : 0 < t := by positivity
    have htz : ‖t • z‖ < ε := by
      change ‖t • (z : C(S, ℝ))‖ < ε
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ht]
      change ε / (2 * (‖(z : C(S, ℝ))‖ + 1)) * ‖(z : C(S, ℝ))‖ < ε
      have h1 : ‖(z : C(S, ℝ))‖ < ‖(z : C(S, ℝ))‖ + 1 := by linarith
      calc ε / (2 * (‖(z : C(S, ℝ))‖ + 1)) * ‖(z : C(S, ℝ))‖ ≤
            ε / (2 * (‖(z : C(S, ℝ))‖ + 1)) * (‖(z : C(S, ℝ))‖ + 1) :=
            mul_le_mul_of_nonneg_left h1.le (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
    have hm : e + t • z ∈ nnCone E := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact htz)
    refine ⟨t⁻¹ • (e + t • z), smul_mem_nnCone hm (inv_nonneg.2 ht0.le), t⁻¹ • e,
      smul_mem_nnCone (fun x => (he x).le) (inv_nonneg.2 ht0.le), ?_⟩
    apply Subtype.ext
    simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_add]
    rw [← smul_sub, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  rw [huniv]
  exact dense_univ

/-- **Weak Krein–Rutman on `X ⊆ C(S)`.** See the module docstring. -/
theorem exists_nonneg_eigen (P : absSpace E →L[ℝ] absSpace E) (hP : IsCompactOperator P)
    (hpos : ∀ y : absSpace E, (∀ x, 0 ≤ (y : C(S, ℝ)) x) → ∀ x, 0 ≤ (P y : C(S, ℝ)) x)
    (he : ∃ e : absSpace E, ∀ x, 0 < (e : C(S, ℝ)) x)
    (hr : ∃ y : absSpace E, (∀ x, 0 ≤ (y : C(S, ℝ)) x) ∧ y ≠ 0 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ * (y : C(S, ℝ)) x ≤ (P y : C(S, ℝ)) x) :
    ∃ r : ℝ, 0 < r ∧
      (∃ u : absSpace E, (∀ x, 0 ≤ (u : C(S, ℝ)) x) ∧ u ≠ 0 ∧ P u = r • u) ∧
      ∀ z : ℂ, (∃ x y : absSpace E, (x ≠ 0 ∨ y ≠ 0) ∧
          P x = z.re • x - z.im • y ∧ P y = z.im • x + z.re • y) → ‖z‖ ≤ r := by
  obtain ⟨e, he⟩ := he
  obtain ⟨y, hy, hy0, δ, hδ, hPy⟩ := hr
  have : CompleteSpace (absSpace E) :=
    (Submodule.isClosed_topologicalClosure E).completeSpace_coe
  have hK : LamLou.IsCone (nnCone E) :=
    LamLou.IsCone.of_isProperConvexCone isProperConvexCone_nnCone
  have hnorm : ∀ x y : absSpace E, x ∈ nnCone E → y - x ∈ nnCone E → ‖x‖ ≤ ‖y‖ := by
    intro x y hx hyx
    change ‖(x : C(S, ℝ))‖ ≤ ‖(y : C(S, ℝ))‖
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s => ?_
    have h1 := hyx s
    simp only [Submodule.coe_sub, ContinuousMap.sub_apply, sub_nonneg] at h1
    have h2 := norm_le_of_absSpace y s
    rw [Real.norm_eq_abs, abs_of_nonneg (hx s)]
    exact h1.trans ((le_abs_self _).trans h2)
  have hr0 := hδ.trans_le (Ch03Sys.le_gelfandRadius_of_sub_mem hK hnorm
    (fun x hx => hpos x hx) hy hy0 hδ.le (fun s => by
      simp only [Submodule.coe_sub, Submodule.coe_smul, ContinuousMap.sub_apply,
        ContinuousMap.smul_apply, smul_eq_mul, sub_nonneg]
      exact hPy s))
  obtain ⟨u, ⟨huK, hu0⟩, -, -, hPu, -⟩ := LamLou.exists_eigenvector_gelfandRadius_of_isTotalCone
    hP (by rintro _ ⟨x, hx, rfl⟩; exact hpos x hx) hr0 (isTotalCone_nnCone he)
  refine ⟨_, hr0, ⟨u, huK, hu0, hPu⟩, fun z ⟨x, y, hxy, hx, hy⟩ => ?_⟩
  obtain ⟨-, hTw, hw⟩ := LamLou.hasEigenvalue_complexify_of_eigenpair hxy hx hy
  exact ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify hw hTw

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
