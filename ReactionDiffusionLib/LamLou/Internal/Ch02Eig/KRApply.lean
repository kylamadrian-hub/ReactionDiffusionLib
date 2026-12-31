/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.ExtendDense
public import PaperLib.Analysis.Normed.KreinRutman.Theorem
public import ReactionDiffusionLib.LamLou.Internal.AppB.KreinRutmanGap
public import ReactionDiffusionLib.LamLou.Internal.AppB.ConeBridge

/-!
# Krein–Rutman on a closed subspace of `C(S)` (internal)

For a closed subspace `X = absSpace E` of `C(S)` (`S` compact) with the cone
`K = {y ∈ X | y ≥ 0}`: an element `y > 0` lies in the interior of `K` (`mem_interior_posCone`),
`K` is solid once some `y ∈ K \ {0}` is mapped into `{> 0}` (`isSolidCone_posCone`), and a compact
operator `P : X → X` mapping `K \ {0}` into `{> 0}` has a principal eigenvalue `r > 0` with a
positive eigenvector, unique up to scaling among nonnegative eigenvectors, and a uniform spectral
gap (`exists_pos_eigen`, from PaperLib's `ContinuousLinearMap.kreinRutman_stronglyPositive` and
`ReactionDiffusionLib.LamLou.kreinRutman_strong_gap`). The cone lemmas follow the proof of
PaperLib's `nonnegCone_continuousMap_isSolidCone`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open Set Filter Topology ReactionDiffusionLib.LamLou.Internal.Ch02Evol

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] {E : Submodule ℝ C(S, ℝ)}

/-- The nonnegative cone of `X = absSpace E`. -/
def posCone (E : Submodule ℝ C(S, ℝ)) : Set (absSpace E) :=
  {y | ∀ x, 0 ≤ (y : C(S, ℝ)) x}

theorem norm_le_of_absSpace (y : absSpace E) (x : S) : |(y : C(S, ℝ)) x| ≤ ‖y‖ := by
  rw [← Real.norm_eq_abs]
  exact (y : C(S, ℝ)).norm_coe_le_norm x

/-- **Positive elements are interior points of the cone.** -/
theorem mem_interior_posCone {y : absSpace E} (hy : ∀ x, 0 < (y : C(S, ℝ)) x) :
    y ∈ interior (posCone E) := by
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

theorem isProperConvexCone_posCone : IsProperConvexCone (posCone E) := by
  refine ⟨?_, ?_, fun _ => le_rfl, fun c hc y hy x => ?_, fun y hy hny => ?_⟩
  · have heq : posCone E = ⋂ x : S, {y : absSpace E | 0 ≤ (y : C(S, ℝ)) x} := by
      ext y; simp [posCone]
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

/-- A nonzero element of `X` is nonzero at some point. -/
theorem exists_ne_zero_of_ne_zero {y : absSpace E} (hy : y ≠ 0) :
    ∃ x, (y : C(S, ℝ)) x ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hy (Subtype.ext (ContinuousMap.ext fun x => by simpa using h x))

/-- **Krein–Rutman for strongly positive compact operators on `X`**: a principal eigenvalue
`r = r(P) > 0` with a positive eigenvector, unique up to scaling among nonnegative eigenvectors,
and the uniform spectral gap (`LamLou.kreinRutman_strong_gap`): every complex eigenvalue
`z ≠ r` of `P` (eigenpair `(x, y)` of real and imaginary parts) has `|z| < r − ε`. -/
theorem exists_pos_eigen (P : absSpace E →L[ℝ] absSpace E) (hP : IsCompactOperator P)
    (hpos : ∀ y : absSpace E, (∀ x, 0 ≤ (y : C(S, ℝ)) x) → (∃ x, (y : C(S, ℝ)) x ≠ 0) →
      ∀ x, 0 < (P y : C(S, ℝ)) x)
    (hne : ∃ y : absSpace E, (∀ x, 0 ≤ (y : C(S, ℝ)) x) ∧ ∃ x, (y : C(S, ℝ)) x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      (∃ u : absSpace E, (∀ x, 0 < (u : C(S, ℝ)) x) ∧ P u = r • u ∧
        ∀ (μ : ℝ) (v : absSpace E), (∀ x, 0 ≤ (v : C(S, ℝ)) x) → v ≠ 0 → P v = μ • v →
          μ = r ∧ ∃ c : ℝ, 0 < c ∧ v = c • u) ∧
      ∃ ε > 0, ∀ z : ℂ,
        (∃ x y : absSpace E, (x ≠ 0 ∨ y ≠ 0) ∧
          P x = z.re • x - z.im • y ∧ P y = z.im • x + z.re • y) →
        z ≠ (r : ℂ) → ‖z‖ < r - ε := by
  obtain ⟨y₀, hy₀, hy₀ne⟩ := hne
  have hsolid : _root_.IsSolidCone (posCone E) :=
    ⟨isProperConvexCone_posCone, ⟨P y₀, mem_interior_posCone (hpos y₀ hy₀ hy₀ne)⟩⟩
  have hnt : Nontrivial (absSpace E) := by
    refine ⟨⟨y₀, 0, fun h => ?_⟩⟩
    obtain ⟨x, hx⟩ := hy₀ne
    exact hx (by rw [h]; rfl)
  have hsp : IsStronglyPositiveOp (posCone E) P := fun y hy hy0 =>
    mem_interior_posCone (hpos y hy (exists_ne_zero_of_ne_zero hy0))
  have : CompleteSpace (absSpace E) :=
    (Submodule.isClosed_topologicalClosure E).completeSpace_coe
  have hsolid' : ReactionDiffusionLib.LamLou.IsSolidCone (posCone E) :=
    ⟨ReactionDiffusionLib.LamLou.IsCone.of_isProperConvexCone isProperConvexCone_posCone,
      ⟨P y₀, mem_interior_posCone (hpos y₀ hy₀ hy₀ne)⟩⟩
  have hgap := ReactionDiffusionLib.LamLou.kreinRutman_strong_gap hsolid' hP (by
    rintro _ ⟨y, ⟨hy, hy0⟩, rfl⟩
    exact mem_interior_posCone (hpos y hy (exists_ne_zero_of_ne_zero hy0)))
  obtain ⟨hr, ⟨u, hu, hPu, -, huniq⟩, -⟩ :=
    ContinuousLinearMap.kreinRutman_stronglyPositive hsolid hP hsp
  refine ⟨_, hr, ⟨u, fun x => ?_, hPu, fun μ v hv hv0 hPv => huniq μ v hv hv0 hPv⟩, hgap⟩
  -- `u = r⁻¹ P u` with `u ∈ K \ {0}`
  have hu0 : u ≠ 0 := fun h => hsolid.1.zero_notMem_interior (h ▸ hu)
  have huK : u ∈ posCone E := interior_subset hu
  have h1 := hpos u huK (exists_ne_zero_of_ne_zero hu0) x
  rw [hPu] at h1
  simp only [Submodule.coe_smul, ContinuousMap.smul_apply, smul_eq_mul] at h1
  exact pos_of_mul_pos_right h1 hr.le

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
