/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Second-Order Semijets, Touching Test Functions, Stability, and Monotone Change of Variable

Foundational second-order viscosity calculus on real inner product and proper metric spaces:
symmetric rank-one operators, upper and lower second-order semijets and their closures, smooth
touching test functions, viscosity subsolution and supersolution equivalences, the Crandall–Lions
stability lemma, and monotone $C^2$ changes of variable on semijets.

## Main declarations

* `TauCeti.PDE.symmRankOne`, `TauCeti.PDE.IsDegenerateElliptic`, Loewner order helpers.
* `TauCeti.PDE.upperSemijet`, `TauCeti.PDE.lowerSemijet`, `TauCeti.PDE.closedUpperSemijet`,
  `TauCeti.PDE.closedLowerSemijet` with duality, monotonicity, shift, and positive scaling APIs.
* `TauCeti.PDE.TouchesFromAboveOn`, `TauCeti.PDE.TouchesFromBelowOn`,
  `TauCeti.PDE.StrictTouchesFromAboveOn`, `TauCeti.PDE.StrictTouchesFromBelowOn`, forward and
  quadratic realization bridges, `tfae_viscositySubsolution`, `tfae_viscositySupersolution`,
  and classical $C^2$ equivalences.
* `TauCeti.PDE.exists_touchesFromAboveOn_of_tendstoLocallyUniformlyOn` and
  `TauCeti.PDE.exists_touchesFromBelowOn_of_tendstoLocallyUniformlyOn`.
* `TauCeti.PDE.mem_upperSemijet_of_comp`, `TauCeti.PDE.mem_lowerSemijet_of_comp`,
  `TauCeti.PDE.mem_closedUpperSemijet_of_comp`, `TauCeti.PDE.mem_closedLowerSemijet_of_comp`.
* Non-vacuity and sharpness witnesses on $\mathbb{R}$.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace TauCeti.PDE

/-! ### Section 1: Symmetric Rank-One Operator and Loewner Order Helpers -/

section RankOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Symmetric rank-one continuous linear endomorphism
$p \otimes p : v \mapsto \langle p, v\rangle p$ on a real inner product space `E`. -/
def symmRankOne (p : E) : E →L[ℝ] E := (innerSL ℝ p).smulRight p

/-- Definitional unfolding of `symmRankOne`. -/
theorem symmRankOne_def (p : E) : symmRankOne p = (innerSL ℝ p).smulRight p := by rw [symmRankOne]

@[simp, grind =]
theorem symmRankOne_apply (p v : E) : symmRankOne p v = ⟪p, v⟫_ℝ • p := by rw [symmRankOne_def]; rfl

@[simp]
theorem symmRankOne_zero : symmRankOne (0 : E) = 0 := by ext v; simp

theorem symmRankOne_neg (p : E) : symmRankOne (-p) = symmRankOne p := by ext v; simp

theorem symmRankOne_smul (c : ℝ) (p : E) : symmRankOne (c • p) = (c ^ 2) • symmRankOne p := by
  ext v; simp only [symmRankOne_apply, real_inner_smul_left, FunLike.coe_smul, Pi.smul_apply,
    smul_smul]; ring_nf

/-- Every symmetric rank-one operator $p \otimes p$ is symmetric. -/
theorem isSymmetric_symmRankOne (p : E) : (symmRankOne p).IsSymmetric := fun v w ↦ by
  simp only [ContinuousLinearMap.coe_coe, symmRankOne_apply, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm v p]; ring

/-- Quadratic form of the rank-one operator `symmRankOne p`: `⟪(p ⊗ p) v, v⟫ = ⟪p, v⟫ ^ 2`. -/
theorem inner_symmRankOne_self (p v : E) : ⟪symmRankOne p v, v⟫_ℝ = ⟪p, v⟫_ℝ ^ 2 := by
  rw [symmRankOne_apply, real_inner_smul_left, sq]

/-- Every symmetric rank-one operator $p \otimes p$ is positive semidefinite. -/
theorem isPositive_symmRankOne (p : E) : (symmRankOne p).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  exact ⟨isSymmetric_symmRankOne p, fun v ↦ by rw [inner_symmRankOne_self]; exact sq_nonneg _⟩

/-- The operator norm of `symmRankOne p` equals `‖p‖ ^ 2`. -/
theorem norm_symmRankOne (p : E) : ‖symmRankOne p‖ = ‖p‖ ^ 2 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦ ?_) ?_
  · rw [symmRankOne_apply, norm_smul, Real.norm_eq_abs]
    calc |⟪p, v⟫_ℝ| * ‖p‖ ≤ ‖p‖ * ‖v‖ * ‖p‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm p v) (norm_nonneg p)
      _ = ‖p‖ ^ 2 * ‖v‖ := by ring
  · by_cases hp : p = 0
    · simp [hp]
    · have h1 : ‖symmRankOne p p‖ ≤ ‖symmRankOne p‖ * ‖p‖ := (symmRankOne p).le_opNorm p
      rw [symmRankOne_apply, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)] at h1
      exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hp)

/-- The map `p ↦ symmRankOne p` is continuous from `E` to `E →L[ℝ] E`. -/
theorem continuous_symmRankOne : Continuous (symmRankOne : E → E →L[ℝ] E) := by
  rw [show (symmRankOne : E → E →L[ℝ] E) =
    fun p ↦ ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ p) p from funext symmRankOne_def]
  exact ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp (innerSL ℝ).continuous).clm_apply
    continuous_id

/-- Loewner order characterization for symmetric operators: `Y - X` is positive semidefinite if
and only if `⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ` for every `v : E`. -/
theorem isPositive_sub_iff_of_isSymmetric {X Y : E →L[ℝ] E} (hX : X.IsSymmetric)
    (hY : Y.IsSymmetric) :
    (Y - X).IsPositive ↔ ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ := by
  rw [ContinuousLinearMap.isPositive_iff]
  have hsymm : (Y - X).IsSymmetric := by
    simpa [ContinuousLinearMap.toLinearMap_sub] using hY.sub hX
  simp only [hsymm, true_and, FunLike.coe_sub, Pi.sub_apply, inner_sub_left, sub_nonneg]

/-- Symmetry of continuous linear operators is closed under operator-norm limits. -/
theorem isSymmetric_of_tendsto {Xs : ℕ → E →L[ℝ] E} {X : E →L[ℝ] E}
    (hXs : ∀ k, (Xs k).IsSymmetric) (hlim : Tendsto Xs atTop (𝓝 X)) : X.IsSymmetric := fun v w ↦ by
  have h1 : Tendsto (fun k ↦ ⟪Xs k v, w⟫_ℝ) atTop (𝓝 ⟪X v, w⟫_ℝ) :=
    (((ContinuousLinearMap.apply ℝ E v).continuous.tendsto X).comp hlim).inner tendsto_const_nhds
  have h2 : Tendsto (fun k ↦ ⟪v, Xs k w⟫_ℝ) atTop (𝓝 ⟪v, X w⟫_ℝ) :=
    tendsto_const_nhds.inner (((ContinuousLinearMap.apply ℝ E w).continuous.tendsto X).comp hlim)
  have heq : (fun k ↦ ⟪Xs k v, w⟫_ℝ) = (fun k ↦ ⟪v, Xs k w⟫_ℝ) := funext fun k ↦ hXs k v w
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- A second-order operator `F(x, r, p, X)` is **degenerate elliptic** if it is antitone in the
symmetric operator slot `X` with respect to the Loewner order (Crandall–Ishii–Lions convention). -/
def IsDegenerateElliptic (F : E → ℝ → E → (E →L[ℝ] E) → ℝ) : Prop :=
  ∀ x r p (X Y : E →L[ℝ] E), X.IsSymmetric → Y.IsSymmetric →
    (∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → F x r p Y ≤ F x r p X

/-- Definitional unfolding of `IsDegenerateElliptic`. -/
theorem isDegenerateElliptic_def (F : E → ℝ → E → (E →L[ℝ] E) → ℝ) :
    IsDegenerateElliptic F =
      (∀ x r p (X Y : E →L[ℝ] E), X.IsSymmetric → Y.IsSymmetric →
        (∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → F x r p Y ≤ F x r p X) := by
  rw [IsDegenerateElliptic]

@[simp, grind =]
theorem isDegenerateElliptic_iff {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} :
    IsDegenerateElliptic F ↔
      ∀ x r p (X Y : E →L[ℝ] E), X.IsSymmetric → Y.IsSymmetric →
        (∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → F x r p Y ≤ F x r p X := by
  rw [isDegenerateElliptic_def]

end RankOne

/-! ### Section 2: Second-Order Semijets and Closed Semijets -/

section Semijets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second-order upper semijet (superjet) $J^{2,+}_\Omega u(x)$ of `u` at `x` relative to `Ω`. -/
def upperSemijet (Ω : Set E) (u : E → ℝ) (x : E) : Set (E × (E →L[ℝ] E)) :=
  {q | x ∈ Ω ∧ q.2.IsSymmetric ∧
    ∀ ε > 0, ∀ᶠ y in 𝓝[Ω] x,
      u y ≤ u x + ⟪q.1, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪q.2 (y - x), y - x⟫_ℝ + ε * ‖y - x‖ ^ 2}

/-- Second-order lower semijet (subjet) $J^{2,-}_\Omega u(x)$ of `u` at `x` relative to `Ω`. -/
def lowerSemijet (Ω : Set E) (u : E → ℝ) (x : E) : Set (E × (E →L[ℝ] E)) :=
  {q | x ∈ Ω ∧ q.2.IsSymmetric ∧
    ∀ ε > 0, ∀ᶠ y in 𝓝[Ω] x,
      u x + ⟪q.1, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪q.2 (y - x), y - x⟫_ℝ - ε * ‖y - x‖ ^ 2 ≤ u y}

/-- Closure $\overline{J}^{2,+}_\Omega u(x)$ of the second-order upper semijet of `u` at `x`. -/
def closedUpperSemijet (Ω : Set E) (u : E → ℝ) (x : E) : Set (E × (E →L[ℝ] E)) :=
  {q | x ∈ Ω ∧ q.2.IsSymmetric ∧
    ∃ (xs : ℕ → E) (ps : ℕ → E) (Xs : ℕ → E →L[ℝ] E),
      (∀ k, (ps k, Xs k) ∈ upperSemijet Ω u (xs k)) ∧
      Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun k ↦ u (xs k)) atTop (𝓝 (u x)) ∧
      Tendsto ps atTop (𝓝 q.1) ∧ Tendsto Xs atTop (𝓝 q.2)}

/-- Closure $\overline{J}^{2,-}_\Omega u(x)$ of the second-order lower semijet of `u` at `x`. -/
def closedLowerSemijet (Ω : Set E) (u : E → ℝ) (x : E) : Set (E × (E →L[ℝ] E)) :=
  {q | x ∈ Ω ∧ q.2.IsSymmetric ∧
    ∃ (xs : ℕ → E) (ps : ℕ → E) (Xs : ℕ → E →L[ℝ] E),
      (∀ k, (ps k, Xs k) ∈ lowerSemijet Ω u (xs k)) ∧
      Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun k ↦ u (xs k)) atTop (𝓝 (u x)) ∧
      Tendsto ps atTop (𝓝 q.1) ∧ Tendsto Xs atTop (𝓝 q.2)}

/-- Definitional unfolding of `upperSemijet`. -/
theorem upperSemijet_def (Ω : Set E) (u : E → ℝ) (x : E) :
    upperSemijet Ω u x = {q | x ∈ Ω ∧ q.2.IsSymmetric ∧ ∀ ε > 0, ∀ᶠ y in 𝓝[Ω] x,
      u y ≤ u x + ⟪q.1, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪q.2 (y - x), y - x⟫_ℝ + ε * ‖y - x‖ ^ 2} := by
  rw [upperSemijet]

/-- Definitional unfolding of `lowerSemijet`. -/
theorem lowerSemijet_def (Ω : Set E) (u : E → ℝ) (x : E) :
    lowerSemijet Ω u x = {q | x ∈ Ω ∧ q.2.IsSymmetric ∧ ∀ ε > 0, ∀ᶠ y in 𝓝[Ω] x,
      u x + ⟪q.1, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪q.2 (y - x), y - x⟫_ℝ - ε * ‖y - x‖ ^ 2 ≤ u y} := by
  rw [lowerSemijet]

/-- Definitional unfolding of `closedUpperSemijet`. -/
theorem closedUpperSemijet_def (Ω : Set E) (u : E → ℝ) (x : E) :
    closedUpperSemijet Ω u x = {q | x ∈ Ω ∧ q.2.IsSymmetric ∧
      ∃ (xs : ℕ → E) (ps : ℕ → E) (Xs : ℕ → E →L[ℝ] E),
        (∀ k, (ps k, Xs k) ∈ upperSemijet Ω u (xs k)) ∧
        Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun k ↦ u (xs k)) atTop (𝓝 (u x)) ∧
        Tendsto ps atTop (𝓝 q.1) ∧ Tendsto Xs atTop (𝓝 q.2)} := by
  rw [closedUpperSemijet]

/-- Definitional unfolding of `closedLowerSemijet`. -/
theorem closedLowerSemijet_def (Ω : Set E) (u : E → ℝ) (x : E) :
    closedLowerSemijet Ω u x = {q | x ∈ Ω ∧ q.2.IsSymmetric ∧
      ∃ (xs : ℕ → E) (ps : ℕ → E) (Xs : ℕ → E →L[ℝ] E),
        (∀ k, (ps k, Xs k) ∈ lowerSemijet Ω u (xs k)) ∧
        Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun k ↦ u (xs k)) atTop (𝓝 (u x)) ∧
        Tendsto ps atTop (𝓝 q.1) ∧ Tendsto Xs atTop (𝓝 q.2)} := by
  rw [closedLowerSemijet]

@[simp, grind =]
theorem mem_upperSemijet_iff {Ω : Set E} {u : E → ℝ} {x p : E} {X : E →L[ℝ] E} :
    (p, X) ∈ upperSemijet Ω u x ↔ x ∈ Ω ∧ X.IsSymmetric ∧ ∀ ε > 0, ∀ᶠ y in 𝓝[Ω] x,
      u y ≤ u x + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪X (y - x), y - x⟫_ℝ + ε * ‖y - x‖ ^ 2 := by
  rw [upperSemijet_def]; rfl

@[simp, grind =]
theorem mem_lowerSemijet_iff {Ω : Set E} {u : E → ℝ} {x p : E} {X : E →L[ℝ] E} :
    (p, X) ∈ lowerSemijet Ω u x ↔ x ∈ Ω ∧ X.IsSymmetric ∧ ∀ ε > 0, ∀ᶠ y in 𝓝[Ω] x,
      u x + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪X (y - x), y - x⟫_ℝ - ε * ‖y - x‖ ^ 2 ≤ u y := by
  rw [lowerSemijet_def]; rfl

@[simp, grind =]
theorem mem_closedUpperSemijet_iff {Ω : Set E} {u : E → ℝ} {x p : E} {X : E →L[ℝ] E} :
    (p, X) ∈ closedUpperSemijet Ω u x ↔ x ∈ Ω ∧ X.IsSymmetric ∧
      ∃ (xs : ℕ → E) (ps : ℕ → E) (Xs : ℕ → E →L[ℝ] E),
        (∀ k, (ps k, Xs k) ∈ upperSemijet Ω u (xs k)) ∧
        Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun k ↦ u (xs k)) atTop (𝓝 (u x)) ∧
        Tendsto ps atTop (𝓝 p) ∧ Tendsto Xs atTop (𝓝 X) := by
  rw [closedUpperSemijet_def]; rfl

@[simp, grind =]
theorem mem_closedLowerSemijet_iff {Ω : Set E} {u : E → ℝ} {x p : E} {X : E →L[ℝ] E} :
    (p, X) ∈ closedLowerSemijet Ω u x ↔ x ∈ Ω ∧ X.IsSymmetric ∧
      ∃ (xs : ℕ → E) (ps : ℕ → E) (Xs : ℕ → E →L[ℝ] E),
        (∀ k, (ps k, Xs k) ∈ lowerSemijet Ω u (xs k)) ∧
        Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun k ↦ u (xs k)) atTop (𝓝 (u x)) ∧
        Tendsto ps atTop (𝓝 p) ∧ Tendsto Xs atTop (𝓝 X) := by
  rw [closedLowerSemijet_def]; rfl

private lemma isSymmetric_neg_iff {X : E →L[ℝ] E} : (-X).IsSymmetric ↔ X.IsSymmetric :=
  ⟨fun h v w ↦ by simpa [ContinuousLinearMap.coe_coe] using h v w,
   fun h v w ↦ by simpa [ContinuousLinearMap.coe_coe] using h v w⟩

private lemma isSymmetric_smul_iff {c : ℝ} (hc : c ≠ 0) {X : E →L[ℝ] E} :
    (c • X).IsSymmetric ↔ X.IsSymmetric :=
  ⟨fun h v w ↦ mul_left_cancel₀ hc (by
      simpa [ContinuousLinearMap.coe_coe, real_inner_smul_left, real_inner_smul_right] using h v w),
   fun h v w ↦ by
      simp only [ContinuousLinearMap.coe_coe, FunLike.coe_smul, Pi.smul_apply,
        real_inner_smul_left, real_inner_smul_right]
      exact congrArg (c * ·) (h v w)⟩

/-- Exact duality between lower and upper semijets under negation. -/
theorem mem_lowerSemijet_iff_neg_mem_upperSemijet {Ω : Set E} {u : E → ℝ} {x p : E}
    {X : E →L[ℝ] E} : (p, X) ∈ lowerSemijet Ω u x ↔ (-p, -X) ∈ upperSemijet Ω (-u) x := by
  simp only [mem_lowerSemijet_iff, mem_upperSemijet_iff, isSymmetric_neg_iff, Pi.neg_apply,
    inner_neg_left, neg_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    eventually_congr (.of_forall fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

/-- Exact duality between upper and lower semijets under negation. -/
theorem mem_upperSemijet_iff_neg_mem_lowerSemijet {Ω : Set E} {u : E → ℝ} {x p : E}
    {X : E →L[ℝ] E} : (p, X) ∈ upperSemijet Ω u x ↔ (-p, -X) ∈ lowerSemijet Ω (-u) x := by
  rw [mem_lowerSemijet_iff_neg_mem_upperSemijet, neg_neg, neg_neg, neg_neg]

/-- Exact duality between closed lower and closed upper semijets under negation. -/
theorem mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet {Ω : Set E} {u : E → ℝ} {x p : E}
    {X : E →L[ℝ] E} :
    (p, X) ∈ closedLowerSemijet Ω u x ↔ (-p, -X) ∈ closedUpperSemijet Ω (-u) x := by
  simp only [mem_closedLowerSemijet_iff, mem_closedUpperSemijet_iff, isSymmetric_neg_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨xs, ps, Xs, hmem, hxs, hus, hps, hXs⟩
    exact ⟨xs, fun k ↦ -ps k, fun k ↦ -Xs k,
      fun k ↦ mem_lowerSemijet_iff_neg_mem_upperSemijet.mp (hmem k),
      hxs, hus.neg, hps.neg, hXs.neg⟩
  · rintro ⟨xs, ps, Xs, hmem, hxs, hus, hps, hXs⟩
    exact ⟨xs, fun k ↦ -ps k, fun k ↦ -Xs k,
      fun k ↦ by rw [mem_lowerSemijet_iff_neg_mem_upperSemijet, neg_neg, neg_neg]; exact hmem k,
      hxs, by simpa using hus.neg, by simpa using hps.neg, by simpa using hXs.neg⟩

/-- Exact duality between closed upper and closed lower semijets under negation. -/
theorem mem_closedUpperSemijet_iff_neg_mem_closedLowerSemijet {Ω : Set E} {u : E → ℝ} {x p : E}
    {X : E →L[ℝ] E} :
    (p, X) ∈ closedUpperSemijet Ω u x ↔ (-p, -X) ∈ closedLowerSemijet Ω (-u) x := by
  rw [mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet, neg_neg, neg_neg, neg_neg]

/-- Every element of `upperSemijet Ω u x` belongs to `closedUpperSemijet Ω u x`. -/
theorem upperSemijet_subset_closedUpperSemijet (Ω : Set E) (u : E → ℝ) (x : E) :
    upperSemijet Ω u x ⊆ closedUpperSemijet Ω u x := fun ⟨p, X⟩ h ↦ by
  rw [mem_upperSemijet_iff] at h; rw [mem_closedUpperSemijet_iff]
  exact ⟨h.1, h.2.1, fun _ ↦ x, fun _ ↦ p, fun _ ↦ X, fun _ ↦ mem_upperSemijet_iff.mpr h,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

/-- Every element of `lowerSemijet Ω u x` belongs to `closedLowerSemijet Ω u x`. -/
theorem lowerSemijet_subset_closedLowerSemijet (Ω : Set E) (u : E → ℝ) (x : E) :
    lowerSemijet Ω u x ⊆ closedLowerSemijet Ω u x := fun ⟨p, X⟩ h ↦ by
  rw [mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet]
  exact upperSemijet_subset_closedUpperSemijet Ω (-u) x
    (mem_lowerSemijet_iff_neg_mem_upperSemijet.mp h)

/-- Upper semijets are upward closed in the Loewner order on symmetric operators. -/
theorem upperSemijet_mono_right {Ω : Set E} {u : E → ℝ} {x p : E} {X Y : E →L[ℝ] E}
    (h : (p, X) ∈ upperSemijet Ω u x) (hY : Y.IsSymmetric)
    (hXY : ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) : (p, Y) ∈ upperSemijet Ω u x := by
  rw [mem_upperSemijet_iff] at h ⊢
  exact ⟨h.1, hY, fun ε hε ↦ (h.2.2 ε hε).mono fun y hy ↦ by linarith [hXY (y - x)]⟩

/-- Lower semijets are downward closed in the Loewner order on symmetric operators. -/
theorem lowerSemijet_mono_right {Ω : Set E} {u : E → ℝ} {x p : E} {X Y : E →L[ℝ] E}
    (h : (p, X) ∈ lowerSemijet Ω u x) (hY : Y.IsSymmetric)
    (hYX : ∀ v : E, ⟪Y v, v⟫_ℝ ≤ ⟪X v, v⟫_ℝ) : (p, Y) ∈ lowerSemijet Ω u x := by
  rw [mem_lowerSemijet_iff_neg_mem_upperSemijet] at h ⊢
  exact upperSemijet_mono_right h (isSymmetric_neg_iff.mpr hY) fun v ↦ by
    simpa [neg_apply, inner_neg_left] using hYX v

/-- Closed upper semijets are upward closed in the Loewner order on symmetric operators. -/
theorem closedUpperSemijet_mono_right {Ω : Set E} {u : E → ℝ} {x p : E} {X Y : E →L[ℝ] E}
    (h : (p, X) ∈ closedUpperSemijet Ω u x) (hY : Y.IsSymmetric)
    (hXY : ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) : (p, Y) ∈ closedUpperSemijet Ω u x := by
  rw [mem_closedUpperSemijet_iff] at h ⊢
  rcases h with ⟨hx, hX, xs, ps, Xs, hmem, hxs, hus, hps, hXs⟩
  refine ⟨hx, hY, xs, ps, fun k ↦ Xs k + (Y - X), fun k ↦ ?_, hxs, hus, hps,
    by simpa using hXs.add (tendsto_const_nhds (x := Y - X))⟩
  refine upperSemijet_mono_right (hmem k) ?_ fun v ↦ ?_
  · simpa [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub] using
      (mem_upperSemijet_iff.mp (hmem k)).2.1.add (hY.sub hX)
  · simp only [FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply, inner_add_left,
      inner_sub_left]; linarith [hXY v]

/-- Closed lower semijets are downward closed in the Loewner order on symmetric operators. -/
theorem closedLowerSemijet_mono_right {Ω : Set E} {u : E → ℝ} {x p : E} {X Y : E →L[ℝ] E}
    (h : (p, X) ∈ closedLowerSemijet Ω u x) (hY : Y.IsSymmetric)
    (hYX : ∀ v : E, ⟪Y v, v⟫_ℝ ≤ ⟪X v, v⟫_ℝ) : (p, Y) ∈ closedLowerSemijet Ω u x := by
  rw [mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet] at h ⊢
  exact closedUpperSemijet_mono_right h (isSymmetric_neg_iff.mpr hY) fun v ↦ by
    simpa [neg_apply, inner_neg_left] using hYX v

/-- Adding a constant `c : ℝ` to `u` does not change `upperSemijet`. -/
theorem mem_upperSemijet_add_const_iff {Ω : Set E} {u : E → ℝ} {x p : E} {X : E →L[ℝ] E} (c : ℝ) :
    (p, X) ∈ upperSemijet Ω (fun y ↦ u y + c) x ↔ (p, X) ∈ upperSemijet Ω u x := by
  simp only [mem_upperSemijet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    eventually_congr (.of_forall fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

/-- Adding a constant `c : ℝ` to `u` does not change `lowerSemijet`. -/
theorem mem_lowerSemijet_add_const_iff {Ω : Set E} {u : E → ℝ} {x p : E} {X : E →L[ℝ] E} (c : ℝ) :
    (p, X) ∈ lowerSemijet Ω (fun y ↦ u y + c) x ↔ (p, X) ∈ lowerSemijet Ω u x := by
  rw [mem_lowerSemijet_iff_neg_mem_upperSemijet, mem_lowerSemijet_iff_neg_mem_upperSemijet,
    show (-(fun y ↦ u y + c)) = fun y ↦ (-u) y + (-c) by ext y; simp; ring,
    mem_upperSemijet_add_const_iff]

/-- Adding a constant `c : ℝ` to `u` does not change `closedUpperSemijet`. -/
theorem mem_closedUpperSemijet_add_const_iff {Ω : Set E} {u : E → ℝ} {x p : E} {X : E →L[ℝ] E}
    (c : ℝ) :
    (p, X) ∈ closedUpperSemijet Ω (fun y ↦ u y + c) x ↔ (p, X) ∈ closedUpperSemijet Ω u x := by
  simp only [mem_closedUpperSemijet_iff, mem_upperSemijet_add_const_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists₃_congr fun _ _ _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
      ⟨fun h ↦ by simpa using h.sub (tendsto_const_nhds (x := c)), fun h ↦ h.add tendsto_const_nhds⟩

/-- Adding a constant `c : ℝ` to `u` does not change `closedLowerSemijet`. -/
theorem mem_closedLowerSemijet_add_const_iff {Ω : Set E} {u : E → ℝ} {x p : E} {X : E →L[ℝ] E}
    (c : ℝ) :
    (p, X) ∈ closedLowerSemijet Ω (fun y ↦ u y + c) x ↔ (p, X) ∈ closedLowerSemijet Ω u x := by
  rw [mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet,
    mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet,
    show (-(fun y ↦ u y + c)) = fun y ↦ (-u) y + (-c) by ext y; simp; ring,
    mem_closedUpperSemijet_add_const_iff]

/-- Positive scaling invariance of `upperSemijet`. -/
theorem mem_upperSemijet_smul_iff {Ω : Set E} {u : E → ℝ} {x p : E} {X : E →L[ℝ] E}
    {c : ℝ} (hc : 0 < c) :
    (c • p, c • X) ∈ upperSemijet Ω (fun y ↦ c * u y) x ↔ (p, X) ∈ upperSemijet Ω u x := by
  simp only [mem_upperSemijet_iff, isSymmetric_smul_iff hc.ne']
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h ε hε
    refine (h (c * ε) (mul_pos hc hε)).mono fun y hy ↦ ?_
    simp only [real_inner_smul_left, FunLike.coe_smul, Pi.smul_apply] at hy
    exact le_of_mul_le_mul_left (by linarith) hc
  · intro h ε hε
    refine (h (ε / c) (div_pos hε hc)).mono fun y hy ↦ ?_
    simp only [real_inner_smul_left, FunLike.coe_smul, Pi.smul_apply]
    have hmul := mul_le_mul_of_nonneg_left hy hc.le
    have hcancel : c * (ε / c * ‖y - x‖ ^ 2) = ε * ‖y - x‖ ^ 2 := by
      rw [← mul_assoc, mul_div_cancel₀ ε hc.ne']
    linarith

/-- Positive scaling invariance of `lowerSemijet`. -/
theorem mem_lowerSemijet_smul_iff {Ω : Set E} {u : E → ℝ} {x p : E} {X : E →L[ℝ] E}
    {c : ℝ} (hc : 0 < c) :
    (c • p, c • X) ∈ lowerSemijet Ω (fun y ↦ c * u y) x ↔ (p, X) ∈ lowerSemijet Ω u x := by
  rw [mem_lowerSemijet_iff_neg_mem_upperSemijet, mem_lowerSemijet_iff_neg_mem_upperSemijet,
    show (-(fun y ↦ c * u y)) = fun y ↦ c * (-u) y by ext y; simp,
    ← smul_neg, ← smul_neg, mem_upperSemijet_smul_iff hc]

/-- Positive scaling invariance of `closedUpperSemijet`. -/
theorem mem_closedUpperSemijet_smul_iff {Ω : Set E} {u : E → ℝ} {x p : E} {X : E →L[ℝ] E}
    {c : ℝ} (hc : 0 < c) :
    (c • p, c • X) ∈ closedUpperSemijet Ω (fun y ↦ c * u y) x ↔
      (p, X) ∈ closedUpperSemijet Ω u x := by
  simp only [mem_closedUpperSemijet_iff, isSymmetric_smul_iff hc.ne']
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨xs, ps, Xs, hmem, hxs, hus, hps, hXs⟩
    exact ⟨xs, fun k ↦ c⁻¹ • ps k, fun k ↦ c⁻¹ • Xs k, fun k ↦ by
      rw [← mem_upperSemijet_smul_iff hc, smul_inv_smul₀ hc.ne', smul_inv_smul₀ hc.ne']
      exact hmem k,
      hxs, by simpa [inv_mul_cancel_left₀ hc.ne'] using hus.const_mul c⁻¹,
      by simpa [inv_smul_smul₀ hc.ne'] using hps.const_smul c⁻¹,
      by simpa [inv_smul_smul₀ hc.ne'] using hXs.const_smul c⁻¹⟩
  · rintro ⟨xs, ps, Xs, hmem, hxs, hus, hps, hXs⟩
    exact ⟨xs, fun k ↦ c • ps k, fun k ↦ c • Xs k,
      fun k ↦ (mem_upperSemijet_smul_iff hc).mpr (hmem k),
      hxs, hus.const_mul c, hps.const_smul c, hXs.const_smul c⟩

/-- Positive scaling invariance of `closedLowerSemijet`. -/
theorem mem_closedLowerSemijet_smul_iff {Ω : Set E} {u : E → ℝ} {x p : E} {X : E →L[ℝ] E}
    {c : ℝ} (hc : 0 < c) :
    (c • p, c • X) ∈ closedLowerSemijet Ω (fun y ↦ c * u y) x ↔
      (p, X) ∈ closedLowerSemijet Ω u x := by
  rw [mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet,
    mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet,
    show (-(fun y ↦ c * u y)) = fun y ↦ c * (-u) y by ext y; simp,
    ← smul_neg, ← smul_neg, mem_closedUpperSemijet_smul_iff hc]

end Semijets

/-! ### Section 3: Touching Test Functions -/

section Touching

variable {E : Type*} [TopologicalSpace E]

/-- `φ` touches `u` from above at `x` relative to `Ω`. -/
def TouchesFromAboveOn (Ω : Set E) (u φ : E → ℝ) (x : E) : Prop :=
  x ∈ Ω ∧ u x = φ x ∧ ∀ᶠ y in 𝓝[Ω] x, u y ≤ φ y

/-- `φ` touches `u` from below at `x` relative to `Ω`. -/
def TouchesFromBelowOn (Ω : Set E) (u φ : E → ℝ) (x : E) : Prop :=
  x ∈ Ω ∧ u x = φ x ∧ ∀ᶠ y in 𝓝[Ω] x, φ y ≤ u y

/-- `φ` strictly touches `u` from above at `x` relative to `Ω`. -/
def StrictTouchesFromAboveOn (Ω : Set E) (u φ : E → ℝ) (x : E) : Prop :=
  x ∈ Ω ∧ u x = φ x ∧ ∀ᶠ y in 𝓝[Ω] x, y ≠ x → u y < φ y

/-- `φ` strictly touches `u` from below at `x` relative to `Ω`. -/
def StrictTouchesFromBelowOn (Ω : Set E) (u φ : E → ℝ) (x : E) : Prop :=
  x ∈ Ω ∧ u x = φ x ∧ ∀ᶠ y in 𝓝[Ω] x, y ≠ x → φ y < u y

/-- Definitional unfolding of `TouchesFromAboveOn`. -/
theorem touchesFromAboveOn_def (Ω : Set E) (u φ : E → ℝ) (x : E) :
    TouchesFromAboveOn Ω u φ x = (x ∈ Ω ∧ u x = φ x ∧ ∀ᶠ y in 𝓝[Ω] x, u y ≤ φ y) := by
  rw [TouchesFromAboveOn]

/-- Definitional unfolding of `TouchesFromBelowOn`. -/
theorem touchesFromBelowOn_def (Ω : Set E) (u φ : E → ℝ) (x : E) :
    TouchesFromBelowOn Ω u φ x = (x ∈ Ω ∧ u x = φ x ∧ ∀ᶠ y in 𝓝[Ω] x, φ y ≤ u y) := by
  rw [TouchesFromBelowOn]

/-- Definitional unfolding of `StrictTouchesFromAboveOn`. -/
theorem strictTouchesFromAboveOn_def (Ω : Set E) (u φ : E → ℝ) (x : E) :
    StrictTouchesFromAboveOn Ω u φ x =
      (x ∈ Ω ∧ u x = φ x ∧ ∀ᶠ y in 𝓝[Ω] x, y ≠ x → u y < φ y) := by
  rw [StrictTouchesFromAboveOn]

/-- Definitional unfolding of `StrictTouchesFromBelowOn`. -/
theorem strictTouchesFromBelowOn_def (Ω : Set E) (u φ : E → ℝ) (x : E) :
    StrictTouchesFromBelowOn Ω u φ x =
      (x ∈ Ω ∧ u x = φ x ∧ ∀ᶠ y in 𝓝[Ω] x, y ≠ x → φ y < u y) := by
  rw [StrictTouchesFromBelowOn]

@[simp, grind =]
theorem touchesFromAboveOn_iff {Ω : Set E} {u φ : E → ℝ} {x : E} :
    TouchesFromAboveOn Ω u φ x ↔ x ∈ Ω ∧ u x = φ x ∧ ∀ᶠ y in 𝓝[Ω] x, u y ≤ φ y := by
  rw [touchesFromAboveOn_def]

@[simp, grind =]
theorem touchesFromBelowOn_iff {Ω : Set E} {u φ : E → ℝ} {x : E} :
    TouchesFromBelowOn Ω u φ x ↔ x ∈ Ω ∧ u x = φ x ∧ ∀ᶠ y in 𝓝[Ω] x, φ y ≤ u y := by
  rw [touchesFromBelowOn_def]

@[simp, grind =]
theorem strictTouchesFromAboveOn_iff {Ω : Set E} {u φ : E → ℝ} {x : E} :
    StrictTouchesFromAboveOn Ω u φ x ↔ x ∈ Ω ∧ u x = φ x ∧ ∀ᶠ y in 𝓝[Ω] x, y ≠ x → u y < φ y := by
  rw [strictTouchesFromAboveOn_def]

@[simp, grind =]
theorem strictTouchesFromBelowOn_iff {Ω : Set E} {u φ : E → ℝ} {x : E} :
    StrictTouchesFromBelowOn Ω u φ x ↔ x ∈ Ω ∧ u x = φ x ∧ ∀ᶠ y in 𝓝[Ω] x, y ≠ x → φ y < u y := by
  rw [strictTouchesFromBelowOn_def]

/-- Characterization of `StrictTouchesFromAboveOn` via the punctured filter `𝓝[Ω \ {x}] x`. -/
theorem strictTouchesFromAboveOn_iff_nhdsWithin_diff {Ω : Set E} {u φ : E → ℝ} {x : E} :
    StrictTouchesFromAboveOn Ω u φ x ↔ x ∈ Ω ∧ u x = φ x ∧ ∀ᶠ y in 𝓝[Ω \ {x}] x, u y < φ y := by
  simp only [strictTouchesFromAboveOn_iff, eventually_nhdsWithin_iff, Set.mem_sdiff,
    mem_singleton_iff, and_imp]

/-- Characterization of `StrictTouchesFromBelowOn` via the punctured filter `𝓝[Ω \ {x}] x`. -/
theorem strictTouchesFromBelowOn_iff_nhdsWithin_diff {Ω : Set E} {u φ : E → ℝ} {x : E} :
    StrictTouchesFromBelowOn Ω u φ x ↔ x ∈ Ω ∧ u x = φ x ∧ ∀ᶠ y in 𝓝[Ω \ {x}] x, φ y < u y := by
  simp only [strictTouchesFromBelowOn_iff, eventually_nhdsWithin_iff, Set.mem_sdiff,
    mem_singleton_iff, and_imp]

/-- Strict touching from above implies non-strict touching from above. -/
theorem StrictTouchesFromAboveOn.touchesFromAboveOn {Ω : Set E} {u φ : E → ℝ} {x : E}
    (h : StrictTouchesFromAboveOn Ω u φ x) : TouchesFromAboveOn Ω u φ x := by
  rw [strictTouchesFromAboveOn_iff] at h; rw [touchesFromAboveOn_iff]
  exact ⟨h.1, h.2.1, h.2.2.mono fun y hy ↦ (eq_or_ne y x).elim (· ▸ h.2.1.le) fun n ↦ (hy n).le⟩

/-- Strict touching from below implies non-strict touching from below. -/
theorem StrictTouchesFromBelowOn.touchesFromBelowOn {Ω : Set E} {u φ : E → ℝ} {x : E}
    (h : StrictTouchesFromBelowOn Ω u φ x) : TouchesFromBelowOn Ω u φ x := by
  rw [strictTouchesFromBelowOn_iff] at h; rw [touchesFromBelowOn_iff]
  exact ⟨h.1, h.2.1, h.2.2.mono fun y hy ↦ (eq_or_ne y x).elim (· ▸ h.2.1.ge) fun n ↦ (hy n).le⟩

/-- Negation duality between `TouchesFromBelowOn` and `TouchesFromAboveOn`. -/
theorem touchesFromBelowOn_iff_neg {Ω : Set E} {u φ : E → ℝ} {x : E} :
    TouchesFromBelowOn Ω u φ x ↔ TouchesFromAboveOn Ω (-u) (-φ) x := by
  simp only [touchesFromBelowOn_iff, touchesFromAboveOn_iff, Pi.neg_apply, neg_inj, neg_le_neg_iff]

/-- Negation duality between `StrictTouchesFromBelowOn` and `StrictTouchesFromAboveOn`. -/
theorem strictTouchesFromBelowOn_iff_neg {Ω : Set E} {u φ : E → ℝ} {x : E} :
    StrictTouchesFromBelowOn Ω u φ x ↔ StrictTouchesFromAboveOn Ω (-u) (-φ) x := by
  simp only [strictTouchesFromBelowOn_iff, strictTouchesFromAboveOn_iff, Pi.neg_apply, neg_inj,
    neg_lt_neg_iff]

end Touching

/-! ### Section 4: Smooth Touching Bridges and Degenerate-Elliptic Equivalence -/

section ViscosityEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiff_quadraticForm (c : ℝ) (x p : E) (A : E →L[ℝ] E) :
    ContDiff ℝ ⊤ (fun y : E ↦ c + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪A (y - x), y - x⟫_ℝ) := by
  have hsub : ContDiff ℝ ⊤ (fun y : E ↦ y - x) := contDiff_id.sub contDiff_const
  exact (contDiff_const.add ((innerSL ℝ p).contDiff.comp hsub)).add
    (contDiff_const.mul ((A.contDiff.comp hsub).inner ℝ hsub))

variable [CompleteSpace E]

private theorem contDiffAt_two_taylor_isLittleO {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ x) :
    ∀ ε > 0, ∀ᶠ y in 𝓝 x,
      |φ y - (φ x + ⟪∇ φ x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪hessianOperator φ x (y - x), y - x⟫_ℝ)| ≤ ε * ‖y - x‖ ^ 2 := by
  intro ε hε
  have hcont2 : ContinuousAt (iteratedFDeriv ℝ 2 φ) x :=
    (hφ.iteratedFDeriv_right (i := 2) (m := 0) (by simp)).continuousAt
  have hclose_ev : ∀ᶠ z in 𝓝 x, ‖iteratedFDeriv ℝ 2 φ z - iteratedFDeriv ℝ 2 φ x‖ ≤ 2 * ε :=
    (hcont2.eventually (Metric.ball_mem_nhds (iteratedFDeriv ℝ 2 φ x)
      (by positivity : (0 : ℝ) < 2 * ε))).mono
      fun z hz ↦ le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ((hφ.eventually (by simp)).and hclose_ev)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  set v : E := y - x
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (x + t • v) x < r := fun t ht ↦ by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht.2)
      (by simpa [v, dist_eq_norm] using hy)
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (f := φ) (x := x) (y := v) (n := 1)
    fun t ht ↦ (hball (hseg t ht)).1
  have hv1 : iteratedFDeriv ℝ 1 φ x (fun _ ↦ v) = ⟪∇ φ x, v⟫_ℝ := by
    rw [iteratedFDeriv_one_apply, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  have hv2 : iteratedFDeriv ℝ 2 φ x (fun _ ↦ v) = ⟪hessianOperator φ x v, v⟫_ℝ := by
    rw [iteratedFDeriv_two_apply, inner_hessianOperator_left]
  have h12 : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun t : ℝ ↦ t - t ^ 2 / 2) (f' := fun t : ℝ ↦ 1 - t)
      (fun t _ ↦ by
        have h := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
        have heq : (1 : ℝ) - (2 : ℕ) * t ^ (2 - 1) / 2 = 1 - t := by norm_num
        exact heq ▸ h)
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
    rw [hftc]; norm_num
  have hcont_seg : ContinuousOn (fun t : ℝ ↦ (1 - t) * iteratedFDeriv ℝ 2 φ (x + t • v) (fun _ ↦ v))
      (Set.uIcc 0 1) := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hc2 : ContinuousAt (iteratedFDeriv ℝ 2 φ) (x + t • v) :=
      ((hball (hseg t ht)).1.iteratedFDeriv_right (i := 2) (m := 0) (by simp)).continuousAt
    have hc2_line : ContinuousAt (fun s : ℝ ↦ iteratedFDeriv ℝ 2 φ (x + s • v)) t :=
      ContinuousAt.comp (g := iteratedFDeriv ℝ 2 φ) (f := fun s : ℝ ↦ x + s • v) hc2 (by fun_prop)
    exact ((continuousAt_const.sub continuousAt_id).mul
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ (fun _ ↦ v)).continuous.continuousAt
        |>.comp hc2_line)).continuousWithinAt
  have hrem : φ y - (φ x + ⟪∇ φ x, v⟫_ℝ + (1 / 2 : ℝ) * ⟪hessianOperator φ x v, v⟫_ℝ) =
      ∫ t in (0 : ℝ)..1, (1 - t) * (iteratedFDeriv ℝ 2 φ (x + t • v) (fun _ ↦ v) -
        iteratedFDeriv ℝ 2 φ x (fun _ ↦ v)) := by
    have hci : ∫ t in (0 : ℝ)..1, (1 - t) * iteratedFDeriv ℝ 2 φ x (fun _ ↦ v) =
        (1 / 2 : ℝ) * ⟪hessianOperator φ x v, v⟫_ℝ := by
      rw [intervalIntegral.integral_mul_const, hv2, h12]
    have hci_int : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) * iteratedFDeriv ℝ 2 φ x (fun _ ↦ v)) MeasureTheory.volume 0 1 :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
    rw [← add_sub_cancel x y, htaylor]
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply, pow_one, smul_eq_mul,
      hv1, one_mul, Nat.reduceAdd]
    rw [← hci, show ∀ a b c : ℝ, (a + b) - (a + c) = b - c from fun _ _ _ ↦ by ring,
      ← intervalIntegral.integral_sub hcont_seg.intervalIntegrable hci_int]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hrem, ← Real.norm_eq_abs]
  calc ‖∫ t in (0 : ℝ)..1, (1 - t) * (iteratedFDeriv ℝ 2 φ (x + t • v) (fun _ ↦ v) -
          iteratedFDeriv ℝ 2 φ x (fun _ ↦ v))‖
      ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (2 * ε) * ‖v‖ ^ 2 := by
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall fun t ht ↦ ?_)
          ((((continuous_const.sub continuous_id).mul continuous_const).mul
            continuous_const).intervalIntegrable _ _)
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht'.2)]
        have hdiff : |iteratedFDeriv ℝ 2 φ (x + t • v) (fun _ ↦ v) -
            iteratedFDeriv ℝ 2 φ x (fun _ ↦ v)| ≤ (2 * ε) * ‖v‖ ^ 2 := by
          rw [← sub_apply, ← Real.norm_eq_abs]
          calc ‖(iteratedFDeriv ℝ 2 φ (x + t • v) - iteratedFDeriv ℝ 2 φ x) (fun _ ↦ v)‖
              ≤ ‖iteratedFDeriv ℝ 2 φ (x + t • v) - iteratedFDeriv ℝ 2 φ x‖ *
                  ∏ _i : Fin 2, ‖v‖ := ContinuousMultilinearMap.le_opNorm _ _
            _ ≤ (2 * ε) * ‖v‖ ^ 2 := by
                simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                exact mul_le_mul_of_nonneg_right (hball (hseg t ht')).2 (sq_nonneg _)
        nlinarith [sub_nonneg.mpr ht'.2]
    _ = ε * ‖v‖ ^ 2 := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, h12]; ring

private lemma hessianOperator_neg (f : E → ℝ) (x : E) :
    hessianOperator (-f) x = -hessianOperator f x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (-f) = -∇ f from funext fun _ ↦ TauCeti.gradient_neg, fderiv_neg]

/-- **Forward bridge (upper semijet)**: if a $C^2$ test function `φ` touches `u` from above at `x`
on `Ω`, then `(∇ φ x, hessianOperator φ x)` belongs to `upperSemijet Ω u x`. -/
theorem mem_upperSemijet_of_touchesFromAboveOn {Ω : Set E} {u φ : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (ht : TouchesFromAboveOn Ω u φ x) :
    (∇ φ x, hessianOperator φ x) ∈ upperSemijet Ω u x := by
  rw [touchesFromAboveOn_iff] at ht; rw [mem_upperSemijet_iff]
  refine ⟨ht.1, hφ.isSelfAdjoint_hessianOperator.isSymmetric, fun ε hε ↦ ?_⟩
  have htay : ∀ᶠ y in 𝓝[Ω] x, |φ y - (φ x + ⟪∇ φ x, y - x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪hessianOperator φ x (y - x), y - x⟫_ℝ)| ≤ ε * ‖y - x‖ ^ 2 :=
    (contDiffAt_two_taylor_isLittleO hφ ε hε).filter_mono nhdsWithin_le_nhds
  filter_upwards [ht.2.2, htay] with y hy hty; linarith [(abs_le.mp hty).2, ht.2.1]

/-- **Forward bridge (lower semijet)**: if a $C^2$ test function `φ` touches `u` from below at `x`
on `Ω`, then `(∇ φ x, hessianOperator φ x)` belongs to `lowerSemijet Ω u x`. -/
theorem mem_lowerSemijet_of_touchesFromBelowOn {Ω : Set E} {u φ : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (ht : TouchesFromBelowOn Ω u φ x) :
    (∇ φ x, hessianOperator φ x) ∈ lowerSemijet Ω u x := by
  rw [mem_lowerSemijet_iff_neg_mem_upperSemijet, ← TauCeti.gradient_neg, ← hessianOperator_neg]
  exact mem_upperSemijet_of_touchesFromAboveOn hφ.neg (touchesFromBelowOn_iff_neg.mp ht)

private lemma gradient_quadraticForm (c : ℝ) (x p : E) {A : E →L[ℝ] E} (hA : A.IsSymmetric)
    (y : E) :
    ∇ (fun z : E ↦ c + ⟪p, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪A (z - x), z - x⟫_ℝ) y = p + A (y - x) := by
  have hsub : HasFDerivAt (fun z : E ↦ z - x) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const x
  have hlin : HasFDerivAt (fun z : E ↦ ⟪p, z - x⟫_ℝ) (innerSL ℝ p) y := by
    have h := (innerSL ℝ p).hasFDerivAt.comp y hsub; rwa [ContinuousLinearMap.comp_id] at h
  have hq1 : HasFDerivAt (fun z : E ↦ A (z - x)) A y := by
    have h := A.hasFDerivAt.comp y hsub; rwa [ContinuousLinearMap.comp_id] at h
  have hq : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ⟪A (z - x), z - x⟫_ℝ)
      (innerSL ℝ (A (y - x))) y := by
    refine ((hq1.inner ℝ hsub).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul]
    have hsym : ⟪A v, y - x⟫_ℝ = ⟪A (y - x), v⟫_ℝ :=
      (hA v (y - x)).trans (real_inner_comm _ _)
    rw [hsym]; ring
  have htot : HasFDerivAt (fun z : E ↦ c + ⟪p, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪A (z - x), z - x⟫_ℝ)
      (InnerProductSpace.toDual ℝ E (p + A (y - x))) y :=
    (((hasFDerivAt_const c y).add hlin).add hq).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply])
  exact (hasGradientAt_iff_hasFDerivAt.mpr htot).gradient

private lemma hessianOperator_quadraticForm (c : ℝ) (x p : E) {A : E →L[ℝ] E} (hA : A.IsSymmetric) :
    hessianOperator (fun z : E ↦ c + ⟪p, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪A (z - x), z - x⟫_ℝ) x = A := by
  rw [← TauCeti.fderiv_gradient,
    show ∇ (fun z : E ↦ c + ⟪p, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪A (z - x), z - x⟫_ℝ) =
      fun y ↦ p + A (y - x) from funext (gradient_quadraticForm c x p hA)]
  have h := (A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add p
  rw [ContinuousLinearMap.comp_id] at h; exact h.fderiv

/-- **Converse bridge (quadratic realization, upper)**: for `(p, X) ∈ upperSemijet Ω u x` and
`δ > 0`, the explicit smooth quadratic with Hessian `X + δ • id` is `C^∞`, strictly touches `u`
from above at `x` on `Ω`, and realizes `(p, X + δ • id)`. -/
theorem strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet {Ω : Set E} {u : E → ℝ} {x p : E}
    {X : E →L[ℝ] E} (hq : (p, X) ∈ upperSemijet Ω u x) {δ : ℝ} (hδ : 0 < δ) :
    let φ : E → ℝ := fun y ↦
      u x + ⟪p, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪(X + δ • ContinuousLinearMap.id ℝ E) (y - x), y - x⟫_ℝ
    ContDiff ℝ ⊤ φ ∧ StrictTouchesFromAboveOn Ω u φ x ∧ ∇ φ x = p ∧
      hessianOperator φ x = X + δ • ContinuousLinearMap.id ℝ E := by
  rw [mem_upperSemijet_iff] at hq
  rcases hq with ⟨hx, hX, hbound⟩
  set A : E →L[ℝ] E := X + δ • ContinuousLinearMap.id ℝ E
  have hA : A.IsSymmetric := by
    simpa [A, ContinuousLinearMap.toLinearMap_add] using
      hX.add ((isSymmetric_smul_iff (X := ContinuousLinearMap.id ℝ E) hδ.ne').mpr
        LinearMap.IsSymmetric.id)
  refine ⟨contDiff_quadraticForm (u x) x p A, ?_, ?_, hessianOperator_quadraticForm (u x) x p hA⟩
  · rw [strictTouchesFromAboveOn_iff]
    refine ⟨hx, by simp [A], (hbound (δ / 4) (by positivity)).mono fun y hy hne ↦ ?_⟩
    have hpos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hA_eval : ⟪A (y - x), y - x⟫_ℝ = ⟪X (y - x), y - x⟫_ℝ + δ * ‖y - x‖ ^ 2 := by
      simp only [A, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    change u y < u x + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪A (y - x), y - x⟫_ℝ
    rw [hA_eval]; nlinarith
  · simpa [A] using gradient_quadraticForm (u x) x p hA x

/-- **Converse bridge (quadratic realization, lower)**: for `(p, X) ∈ lowerSemijet Ω u x` and
`δ > 0`, the explicit smooth quadratic with Hessian `X - δ • id` is `C^∞`, strictly touches `u`
from below at `x` on `Ω`, and realizes `(p, X - δ • id)`. -/
theorem strictTouchesFromBelowOn_quadratic_of_mem_lowerSemijet {Ω : Set E} {u : E → ℝ} {x p : E}
    {X : E →L[ℝ] E} (hq : (p, X) ∈ lowerSemijet Ω u x) {δ : ℝ} (hδ : 0 < δ) :
    let φ : E → ℝ := fun y ↦
      u x + ⟪p, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪(X - δ • ContinuousLinearMap.id ℝ E) (y - x), y - x⟫_ℝ
    ContDiff ℝ ⊤ φ ∧ StrictTouchesFromBelowOn Ω u φ x ∧ ∇ φ x = p ∧
      hessianOperator φ x = X - δ • ContinuousLinearMap.id ℝ E := by
  rw [mem_lowerSemijet_iff] at hq
  rcases hq with ⟨hx, hX, hbound⟩
  set A : E →L[ℝ] E := X - δ • ContinuousLinearMap.id ℝ E
  have hA : A.IsSymmetric := by
    simpa [A, ContinuousLinearMap.toLinearMap_sub] using
      hX.sub ((isSymmetric_smul_iff (X := ContinuousLinearMap.id ℝ E) hδ.ne').mpr
        LinearMap.IsSymmetric.id)
  refine ⟨contDiff_quadraticForm (u x) x p A, ?_, ?_, hessianOperator_quadraticForm (u x) x p hA⟩
  · rw [strictTouchesFromBelowOn_iff]
    refine ⟨hx, by simp [A], (hbound (δ / 4) (by positivity)).mono fun y hy hne ↦ ?_⟩
    have hpos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hA_eval : ⟪A (y - x), y - x⟫_ℝ = ⟪X (y - x), y - x⟫_ℝ - δ * ‖y - x‖ ^ 2 := by
      rw [show A (y - x) = X (y - x) - δ • (y - x) by simp [A], inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    change u x + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪A (y - x), y - x⟫_ℝ < u y
    rw [hA_eval]; nlinarith
  · simpa [A] using gradient_quadraticForm (u x) x p hA x

/-- **Four-way equivalence of viscosity subsolutions**: for any continuous operator `F`, testing
`F ≤ 0` against (a) `C²` touching test functions from above, (b) `C^∞` strictly touching test
functions from above, (c) upper semijets, and (d) closed upper semijets are all equivalent. -/
theorem tfae_viscositySubsolution {Ω : Set E} {u : E → ℝ} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hF : Continuous (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    List.TFAE
      [ ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x → TouchesFromAboveOn Ω u φ x →
          F x (u x) (∇ φ x) (hessianOperator φ x) ≤ 0,
        ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ ⊤ φ → StrictTouchesFromAboveOn Ω u φ x →
          F x (u x) (∇ φ x) (hessianOperator φ x) ≤ 0,
        ∀ x ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ upperSemijet Ω u x → F x (u x) p X ≤ 0,
        ∀ x ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ closedUpperSemijet Ω u x →
          F x (u x) p X ≤ 0 ] := by
  tfae_have 1 → 2 := fun h x hx φ hφ ht ↦
    h x hx φ (hφ.contDiffAt.of_le (by simp)) ht.touchesFromAboveOn
  tfae_have 2 → 3 := fun h x hx p X hq ↦ by
    have hseq : ∀ n : ℕ,
        F x (u x) p (X + ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E) ≤ 0 := fun n ↦ by
      obtain ⟨hcd, hst, hgrad, hhess⟩ := strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet hq
        (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
      have hres := h x hx _ hcd hst; rwa [hgrad, hhess] at hres
    have hlim_δ : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim_X : Tendsto (fun n : ℕ ↦ X + ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E)
        atTop (𝓝 X) := by
      simpa using tendsto_const_nhds.add (hlim_δ.smul_const (ContinuousLinearMap.id ℝ E))
    have hlim_q : Tendsto
        (fun n : ℕ ↦ (x, u x, p, X + ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E))
        atTop (𝓝 (x, u x, p, X)) :=
      tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim_X))
    exact le_of_tendsto ((hF.tendsto (x, u x, p, X)).comp hlim_q) (.of_forall hseq)
  tfae_have 3 → 4 := fun h x _ p X hq ↦ by
    rw [mem_closedUpperSemijet_iff] at hq
    rcases hq with ⟨_, _, xs, ps, Xs, hmem, hxs, hus, hps, hXs⟩
    have hlim_q : Tendsto (fun k : ℕ ↦ (xs k, u (xs k), ps k, Xs k))
        atTop (𝓝 (x, u x, p, X)) :=
      hxs.prodMk_nhds (hus.prodMk_nhds (hps.prodMk_nhds hXs))
    exact le_of_tendsto ((hF.tendsto (x, u x, p, X)).comp hlim_q)
      (.of_forall fun k ↦ h (xs k) (mem_upperSemijet_iff.mp (hmem k)).1 (ps k) (Xs k) (hmem k))
  tfae_have 4 → 1 := fun h x hx φ hφ ht ↦
    h x hx (∇ φ x) (hessianOperator φ x)
      (upperSemijet_subset_closedUpperSemijet Ω u x (mem_upperSemijet_of_touchesFromAboveOn hφ ht))
  tfae_finish

/-- **Four-way equivalence of viscosity supersolutions**: exact dual of
`tfae_viscositySubsolution` for `F ≥ 0`, touching from below, and lower semijets. -/
theorem tfae_viscositySupersolution {Ω : Set E} {u : E → ℝ} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hF : Continuous (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    List.TFAE
      [ ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x → TouchesFromBelowOn Ω u φ x →
          0 ≤ F x (u x) (∇ φ x) (hessianOperator φ x),
        ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ ⊤ φ → StrictTouchesFromBelowOn Ω u φ x →
          0 ≤ F x (u x) (∇ φ x) (hessianOperator φ x),
        ∀ x ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ lowerSemijet Ω u x → 0 ≤ F x (u x) p X,
        ∀ x ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ closedLowerSemijet Ω u x →
          0 ≤ F x (u x) p X ] := by
  tfae_have 1 → 2 := fun h x hx φ hφ ht ↦
    h x hx φ (hφ.contDiffAt.of_le (by simp)) ht.touchesFromBelowOn
  tfae_have 2 → 3 := fun h x hx p X hq ↦ by
    have hseq : ∀ n : ℕ,
        0 ≤ F x (u x) p (X - ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E) := fun n ↦ by
      obtain ⟨hcd, hst, hgrad, hhess⟩ := strictTouchesFromBelowOn_quadratic_of_mem_lowerSemijet hq
        (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
      have hres := h x hx _ hcd hst; rwa [hgrad, hhess] at hres
    have hlim_δ : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim_X : Tendsto (fun n : ℕ ↦ X - ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E)
        atTop (𝓝 X) := by
      simpa using tendsto_const_nhds.sub (hlim_δ.smul_const (ContinuousLinearMap.id ℝ E))
    exact ge_of_tendsto ((hF.tendsto (x, u x, p, X)).comp (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim_X)))) (.of_forall hseq)
  tfae_have 3 → 4 := fun h x _ p X hq ↦ by
    rw [mem_closedLowerSemijet_iff] at hq
    rcases hq with ⟨_, _, xs, ps, Xs, hmem, hxs, hus, hps, hXs⟩
    exact ge_of_tendsto ((hF.tendsto (x, u x, p, X)).comp
      (hxs.prodMk_nhds (hus.prodMk_nhds (hps.prodMk_nhds hXs))))
      (.of_forall fun k ↦ h (xs k) (mem_lowerSemijet_iff.mp (hmem k)).1 (ps k) (Xs k) (hmem k))
  tfae_have 4 → 1 := fun h x hx φ hφ ht ↦
    h x hx (∇ φ x) (hessianOperator φ x)
      (lowerSemijet_subset_closedLowerSemijet Ω u x (mem_lowerSemijet_of_touchesFromBelowOn hφ ht))
  tfae_finish

/-- At a point `x` of an open set `Ω` where `u` is `C²`, every `(p, X) ∈ upperSemijet Ω u x`
satisfies `p = ∇ u x` and `⟪hessianOperator u x v, v⟫_ℝ ≤ ⟪X v, v⟫_ℝ` for all `v : E`. -/
theorem eq_gradient_and_le_hessianOperator_of_mem_upperSemijet {Ω : Set E} {u : E → ℝ} {x p : E}
    {X : E →L[ℝ] E} (hΩ : IsOpen Ω) (hu : ContDiffAt ℝ 2 u x)
    (hq : (p, X) ∈ upperSemijet Ω u x) :
    p = ∇ u x ∧ ∀ v : E, ⟪hessianOperator u x v, v⟫_ℝ ≤ ⟪X v, v⟫_ℝ := by
  rw [mem_upperSemijet_iff] at hq
  rcases hq with ⟨hx, _, hbound⟩
  have hnhds : 𝓝[Ω] x = 𝓝 x := nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx)
  have hcomb : ∀ ε > 0, ∀ᶠ y in 𝓝 x,
      ⟪∇ u x - p, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪(hessianOperator u x - X) (y - x), y - x⟫_ℝ ≤ ε * ‖y - x‖ ^ 2 := by
    intro ε hε
    have hb := hbound (ε / 2) (by positivity); rw [hnhds] at hb
    filter_upwards [hb, contDiffAt_two_taylor_isLittleO hu (ε / 2) (by positivity)] with y hy htay
    simp only [inner_sub_left, FunLike.coe_sub, Pi.sub_apply]; linarith [(abs_le.mp htay).1]
  have hline_tendsto : ∀ v : E, Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := fun v ↦ by
    have hc : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
    have hc0 : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by simpa using hc.tendsto 0
    exact hc0.mono_left nhdsWithin_le_nhds
  have hgrad_le : ∀ v : E, ⟪∇ u x - p, v⟫_ℝ ≤ 0 := fun v ↦ by
    have hray : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ⟪∇ u x - p, v⟫_ℝ +
          t * ((1 / 2 : ℝ) * ⟪(hessianOperator u x - X) v, v⟫_ℝ - ‖v‖ ^ 2) ≤ 0 := by
      filter_upwards [(hline_tendsto v).eventually (hcomb 1 one_pos), self_mem_nhdsWithin] with
          t ht ht_pos
      have ht0 : (0 : ℝ) < t := ht_pos
      simp only [add_sub_cancel_left, real_inner_smul_right, map_smul, real_inner_smul_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow, one_mul] at ht
      exact nonpos_of_mul_nonpos_right (by linarith) ht0
    have hc : Continuous (fun t : ℝ ↦ ⟪∇ u x - p, v⟫_ℝ +
        t * ((1 / 2 : ℝ) * ⟪(hessianOperator u x - X) v, v⟫_ℝ - ‖v‖ ^ 2)) := by fun_prop
    have hc0 : Tendsto (fun t : ℝ ↦ ⟪∇ u x - p, v⟫_ℝ +
        t * ((1 / 2 : ℝ) * ⟪(hessianOperator u x - X) v, v⟫_ℝ - ‖v‖ ^ 2))
        (𝓝 (0 : ℝ)) (𝓝 ⟪∇ u x - p, v⟫_ℝ) := by simpa using hc.tendsto 0
    exact le_of_tendsto (hc0.mono_left nhdsWithin_le_nhds) hray
  have hp_eq : p = ∇ u x := by
    have hnorm : ‖∇ u x - p‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]; exact hgrad_le (∇ u x - p)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hnorm (sq_nonneg _))))).symm
  refine ⟨hp_eq, fun v ↦ ?_⟩
  have hle_eps : ∀ ε > 0, (1 / 2 : ℝ) * ⟪(hessianOperator u x - X) v, v⟫_ℝ ≤ ε * ‖v‖ ^ 2 := by
    intro ε hε
    obtain ⟨t, ht, ht_pos⟩ := (((hline_tendsto v).eventually (hcomb ε hε)).and
      self_mem_nhdsWithin).exists
    have ht0 : (0 : ℝ) < t := ht_pos
    simp only [hp_eq, sub_self, inner_zero_left, zero_add, add_sub_cancel_left, map_smul,
      real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
      mul_pow] at ht
    exact le_of_mul_le_mul_left (by linarith) (sq_pos_of_pos ht0)
  have hnonpos : (1 / 2 : ℝ) * ⟪(hessianOperator u x - X) v, v⟫_ℝ ≤ 0 := by
    set c : ℝ := (1 / 2 : ℝ) * ⟪(hessianOperator u x - X) v, v⟫_ℝ
    by_contra hlt; push Not at hlt
    by_cases hv : v = 0
    · simp [c, hv] at hlt
    · have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      have hbad : c ≤ c / (2 * ‖v‖ ^ 2) * ‖v‖ ^ 2 := hle_eps (c / (2 * ‖v‖ ^ 2)) (by positivity)
      have hhalf : c / (2 * ‖v‖ ^ 2) * ‖v‖ ^ 2 = c / 2 := by field_simp
      linarith
  simp only [FunLike.coe_sub, Pi.sub_apply, inner_sub_left] at hnonpos; linarith

/-- At a point `x` of an open set `Ω` where `u` is `C²`, every `(p, X) ∈ lowerSemijet Ω u x`
satisfies `p = ∇ u x` and `⟪X v, v⟫_ℝ ≤ ⟪hessianOperator u x v, v⟫_ℝ` for all `v : E`. -/
theorem eq_gradient_and_hessianOperator_le_of_mem_lowerSemijet {Ω : Set E} {u : E → ℝ} {x p : E}
    {X : E →L[ℝ] E} (hΩ : IsOpen Ω) (hu : ContDiffAt ℝ 2 u x)
    (hq : (p, X) ∈ lowerSemijet Ω u x) :
    p = ∇ u x ∧ ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪hessianOperator u x v, v⟫_ℝ := by
  have hneg := eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hΩ
    (show ContDiffAt ℝ 2 (-u) x from hu.neg) (mem_lowerSemijet_iff_neg_mem_upperSemijet.mp hq)
  have h1 := hneg.1; rw [TauCeti.gradient_neg] at h1
  refine ⟨neg_inj.mp h1, fun v ↦ ?_⟩
  have h2 := hneg.2 v; rw [hessianOperator_neg] at h2
  simpa [neg_apply, inner_neg_left] using h2

/-- **Classical equivalence for viscosity subsolutions** on open `Ω` for `C²` `u` and
degenerate-elliptic `F`. -/
theorem viscositySubsolution_iff_classical {Ω : Set E} {u : E → ℝ}
    {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hF : IsDegenerateElliptic F) :
    (∀ x ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ upperSemijet Ω u x → F x (u x) p X ≤ 0) ↔
      ∀ x ∈ Ω, F x (u x) (∇ u x) (hessianOperator u x) ≤ 0 := by
  refine ⟨fun h x hx ↦ h x hx _ _ (mem_upperSemijet_of_touchesFromAboveOn
    (hu.contDiffAt (hΩ.mem_nhds hx))
    (touchesFromAboveOn_iff.mpr ⟨hx, rfl, .of_forall fun _ ↦ le_rfl⟩)),
    fun h x hx p X hq ↦ ?_⟩
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
  obtain ⟨rfl, hle⟩ := eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hΩ hu_at hq
  exact (isDegenerateElliptic_iff.mp hF x (u x) (∇ u x) (hessianOperator u x) X
    hu_at.isSelfAdjoint_hessianOperator.isSymmetric (mem_upperSemijet_iff.mp hq).2.1 hle).trans
    (h x hx)

/-- **Classical equivalence for viscosity supersolutions** on open `Ω` for `C²` `u` and
degenerate-elliptic `F`. -/
theorem viscositySupersolution_iff_classical {Ω : Set E} {u : E → ℝ}
    {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hF : IsDegenerateElliptic F) :
    (∀ x ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ lowerSemijet Ω u x → 0 ≤ F x (u x) p X) ↔
      ∀ x ∈ Ω, 0 ≤ F x (u x) (∇ u x) (hessianOperator u x) := by
  refine ⟨fun h x hx ↦ h x hx _ _ (mem_lowerSemijet_of_touchesFromBelowOn
    (hu.contDiffAt (hΩ.mem_nhds hx))
    (touchesFromBelowOn_iff.mpr ⟨hx, rfl, .of_forall fun _ ↦ le_rfl⟩)),
    fun h x hx p X hq ↦ ?_⟩
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
  obtain ⟨rfl, hle⟩ := eq_gradient_and_hessianOperator_le_of_mem_lowerSemijet hΩ hu_at hq
  exact (h x hx).trans (isDegenerateElliptic_iff.mp hF x (u x) (∇ u x) X (hessianOperator u x)
    (mem_lowerSemijet_iff.mp hq).2.1 hu_at.isSelfAdjoint_hessianOperator.isSymmetric hle)

end ViscosityEquivalence

/-! ### Section 5: Crandall–Lions Stability Lemma -/

section Stability

variable {E : Type*} [MetricSpace E] [ProperSpace E]

/-- **Crandall–Lions stability lemma (touching from above)**: if continuous functions `us k` on an
open subset `Ω` of a proper metric space converge locally uniformly to `u`, and `φ` (continuous near
`x₀`) strictly touches `u` from above at `x₀ ∈ Ω`, then there exist `N : ℕ` and `xs : ℕ → E` with
`xs k → x₀` such that for all `k ≥ N`, `xs k ∈ Ω` and `y ↦ φ y + (us k (xs k) - φ (xs k))` touches
`us k` from above at `xs k`. -/
theorem exists_touchesFromAboveOn_of_tendstoLocallyUniformlyOn {Ω : Set E} {us : ℕ → E → ℝ}
    {u φ : E → ℝ} {x₀ : E} (hΩ : IsOpen Ω) (hus : ∀ k, ContinuousOn (us k) Ω)
    (hconv : TendstoLocallyUniformlyOn us u atTop Ω)
    (hφ : ∀ᶠ x in 𝓝 x₀, ContinuousAt φ x) (ht : StrictTouchesFromAboveOn Ω u φ x₀) :
    ∃ (N : ℕ) (xs : ℕ → E), Tendsto xs atTop (𝓝 x₀) ∧
      ∀ k ≥ N, xs k ∈ Ω ∧
        TouchesFromAboveOn Ω (us k) (fun y ↦ φ y + (us k (xs k) - φ (xs k))) (xs k) := by
  rw [strictTouchesFromAboveOn_iff] at ht
  rcases ht with ⟨hx₀, heq, hlt⟩
  rw [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx₀)] at hlt
  have hΩ_ev : ∀ᶠ y in 𝓝 x₀, y ∈ Ω := hΩ.mem_nhds hx₀
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.eventually_nhds_iff.mp (hΩ_ev.and (hφ.and hlt))
  set r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  set K : Set E := Metric.closedBall x₀ r
  have hK_sub : ∀ y ∈ K, y ∈ Ω ∧ ContinuousAt φ y ∧ (y ≠ x₀ → u y < φ y) := fun y hy ↦
    hr₀_sub (lt_of_le_of_lt hy (half_lt_self hr₀))
  have hK_Ω : K ⊆ Ω := fun y hy ↦ (hK_sub y hy).1
  have hK_compact : IsCompact K := isCompact_closedBall x₀ r
  have hφ_cont : ContinuousOn φ K := fun y hy ↦ (hK_sub y hy).2.1.continuousWithinAt
  have hunif : TendstoUniformlyOn us u atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_compact).mp (hconv.mono hK_Ω)
  have hu_cont : ContinuousOn u K := hunif.continuousOn (.of_forall fun k ↦ (hus k).mono hK_Ω)
  choose xs hxs_mem hxs_max using fun k : ℕ ↦
    hK_compact.exists_isMaxOn ⟨x₀, Metric.mem_closedBall_self hr.le⟩
      (((hus k).mono hK_Ω).sub hφ_cont)
  have hxs_tendsto : Tendsto xs atTop (𝓝 x₀) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    set A : Set E := K \ Metric.ball x₀ ε
    by_cases hA : A.Nonempty
    · obtain ⟨y₁, hy₁_A, hy₁_max⟩ := (hK_compact.diff Metric.isOpen_ball).exists_isMaxOn hA
        ((hu_cont.sub hφ_cont).mono Set.sdiff_subset)
      set m : ℝ := φ y₁ - u y₁
      have hm : 0 < m := sub_pos.mpr
        ((hK_sub y₁ hy₁_A.1).2.2 fun h ↦ hy₁_A.2 (h ▸ mem_ball_self hε))
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (m / 2) (half_pos hm)] with k hk
      by_contra hnot
      have h1 : |u x₀ - us k x₀| < m / 2 := by
        simpa [Real.dist_eq] using hk x₀ (Metric.mem_closedBall_self hr.le)
      have h2 : |u (xs k) - us k (xs k)| < m / 2 := by
        simpa [Real.dist_eq] using hk (xs k) (hxs_mem k)
      have h3 : u (xs k) - φ (xs k) ≤ u y₁ - φ y₁ := hy₁_max ⟨hxs_mem k, hnot⟩
      have h4 : us k x₀ - φ x₀ ≤ us k (xs k) - φ (xs k) :=
        hxs_max k (Metric.mem_closedBall_self hr.le)
      linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]
    · rw [Set.not_nonempty_iff_eq_empty] at hA
      exact .of_forall fun k ↦ by_contra fun hnot ↦ by
        have : xs k ∈ A := ⟨hxs_mem k, hnot⟩; rwa [hA] at this
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hxs_tendsto.eventually (Metric.ball_mem_nhds x₀ hr))
  refine ⟨N, xs, hxs_tendsto, fun k hk ↦ ?_⟩
  have hball_mem : xs k ∈ Metric.ball x₀ r := hN k hk
  have hxs_Ω : xs k ∈ Ω := hK_Ω (Metric.ball_subset_closedBall hball_mem)
  refine ⟨hxs_Ω, touchesFromAboveOn_iff.mpr ⟨hxs_Ω, by ring, ?_⟩⟩
  filter_upwards [nhdsWithin_le_nhds (s := Ω) (Metric.isOpen_ball.mem_nhds hball_mem)] with y hy
  have hmax_y : us k y - φ y ≤ us k (xs k) - φ (xs k) :=
    hxs_max k (Metric.ball_subset_closedBall hy)
  linarith

/-- **Crandall–Lions stability lemma (touching from below)**: exact dual of
`exists_touchesFromAboveOn_of_tendstoLocallyUniformlyOn` for `StrictTouchesFromBelowOn`. -/
theorem exists_touchesFromBelowOn_of_tendstoLocallyUniformlyOn {Ω : Set E} {us : ℕ → E → ℝ}
    {u φ : E → ℝ} {x₀ : E} (hΩ : IsOpen Ω) (hus : ∀ k, ContinuousOn (us k) Ω)
    (hconv : TendstoLocallyUniformlyOn us u atTop Ω)
    (hφ : ∀ᶠ x in 𝓝 x₀, ContinuousAt φ x) (ht : StrictTouchesFromBelowOn Ω u φ x₀) :
    ∃ (N : ℕ) (xs : ℕ → E), Tendsto xs atTop (𝓝 x₀) ∧
      ∀ k ≥ N, xs k ∈ Ω ∧
        TouchesFromBelowOn Ω (us k) (fun y ↦ φ y + (us k (xs k) - φ (xs k))) (xs k) := by
  obtain ⟨N, xs, hlim, htouch⟩ := exists_touchesFromAboveOn_of_tendstoLocallyUniformlyOn hΩ
    (fun k ↦ (hus k).neg) (uniformContinuous_neg.comp_tendstoLocallyUniformlyOn hconv)
    (hφ.mono fun _ hx ↦ hx.neg) (strictTouchesFromBelowOn_iff_neg.mp ht)
  refine ⟨N, xs, hlim, fun k hk ↦ ⟨(htouch k hk).1, ?_⟩⟩
  rw [touchesFromBelowOn_iff_neg, show (-(fun y ↦ φ y + (us k (xs k) - φ (xs k)))) =
    fun y ↦ (-φ) y + (-us k (xs k) - (-φ) (xs k)) by ext y; simp; ring]
  exact (htouch k hk).2

end Stability

/-! ### Section 6: Monotone $C^2$ Change of Variable on Semijets -/

section ChangeOfVariable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiffAt_deriv {f : ℝ → ℝ} {t : ℝ} {m : ℕ} (hf : ContDiffAt ℝ (m + 1) f t) :
    ContDiffAt ℝ m (deriv f) t := by
  have h : deriv f = fun s ↦ fderiv ℝ f s 1 := funext fun _ ↦ rfl
  rw [h]; exact (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

private lemma contDiffAt_two_real_taylor {g : ℝ → ℝ} {s₀ : ℝ} (hg : ContDiffAt ℝ 2 g s₀) :
    ∀ η > 0, ∀ᶠ s in 𝓝 s₀,
      |g s - (g s₀ + deriv g s₀ * (s - s₀) + (1 / 2 : ℝ) * iteratedDeriv 2 g s₀ * (s - s₀) ^ 2)| ≤
        η * (s - s₀) ^ 2 := by
  intro η hη
  filter_upwards [contDiffAt_two_taylor_isLittleO (E := ℝ) hg η hη] with s hs
  have hgrad : ⟪∇ g s₀, s - s₀⟫_ℝ = deriv g s₀ * (s - s₀) := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient,
      (hg.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.fderiv]; simp [mul_comm]
  have hhess : ⟪hessianOperator g s₀ (s - s₀), s - s₀⟫_ℝ =
      iteratedDeriv 2 g s₀ * (s - s₀) ^ 2 := by
    rw [inner_hessianOperator_left, TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv]
    simp only [smul_eq_mul]; ring
  rw [hgrad, hhess, Real.norm_eq_abs, sq_abs] at hs
  simpa [mul_assoc] using hs

private lemma exists_local_c2_monotone_inverse {ψ : ℝ → ℝ} {t₀ : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ t₀) (ha : 0 < deriv ψ t₀) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ 2 g (ψ t₀) ∧ g (ψ t₀) = t₀ ∧
      (∀ᶠ t in 𝓝 t₀, g (ψ t) = t) ∧ (∃ ρ > 0, MonotoneOn g (Metric.ball (ψ t₀) ρ)) ∧
      deriv g (ψ t₀) = (deriv ψ t₀)⁻¹ ∧
      iteratedDeriv 2 g (ψ t₀) = -iteratedDeriv 2 ψ t₀ / (deriv ψ t₀) ^ 3 := by
  set a : ℝ := deriv ψ t₀
  have hsd : HasStrictDerivAt ψ a t₀ := by
    simpa [a] using (hψ.hasStrictFDerivAt
      ((hψ.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt) (by norm_num)).hasStrictDerivAt
  have hf' : HasFDerivAt ψ
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha.ne') : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) t₀ :=
    (hsd.hasStrictFDerivAt_equiv ha.ne').hasFDerivAt
  set g : ℝ → ℝ := hψ.localInverse hf' (by norm_num)
  have hg_cd : ContDiffAt ℝ 2 g (ψ t₀) := hψ.to_localInverse hf' (by norm_num)
  have hg_left : ∀ᶠ t in 𝓝 t₀, g (ψ t) = t :=
    (hψ.hasStrictFDerivAt hf' (by norm_num)).eventually_left_inverse
  have hg_deriv : deriv g (ψ t₀) = a⁻¹ :=
    (hsd.to_local_left_inverse ha.ne' hg_left).hasDerivAt.deriv
  have hg_d1 : ContDiffAt ℝ 1 (deriv g) (ψ t₀) := contDiffAt_deriv (m := 1) hg_cd
  have hψ_d1 : ContDiffAt ℝ 1 (deriv ψ) t₀ := contDiffAt_deriv (m := 1) hψ
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
    (((hg_cd.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)).and
      (hg_d1.continuousAt.eventually (Ioi_mem_nhds (by rw [hg_deriv]; exact inv_pos.mpr ha))))
  have hmono : MonotoneOn g (Metric.ball (ψ t₀) ρ) :=
    monotoneOn_of_deriv_nonneg (convex_ball (ψ t₀) ρ)
      (fun _ hs ↦ (hball hs).1.continuousAt.continuousWithinAt)
      (fun _ hs ↦ (hball (interior_subset hs)).1.differentiableWithinAt)
      (fun _ hs ↦ (hball (interior_subset hs)).2.le)
  have hg_deriv2 : iteratedDeriv 2 g (ψ t₀) = -iteratedDeriv 2 ψ t₀ / a ^ 3 := by
    have hprod_ev : ∀ᶠ t in 𝓝 t₀, deriv g (ψ t) * deriv ψ t = 1 := by
      have hψ_d := (hψ.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)
      have hg_d := hψ.continuousAt.eventually
        ((hg_cd.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num))
      have hcomp_d : ∀ᶠ t in 𝓝 t₀, deriv (fun s ↦ g (ψ s)) t = 1 :=
        (eventually_eventually_nhds.mpr hg_left).mono fun t ht ↦ by
          simpa using Filter.EventuallyEq.deriv_eq ht
      filter_upwards [hψ_d, hg_d, hcomp_d] with t ht1 ht2 ht3
      rwa [← deriv_comp t ht2 ht1]
    have h1 : HasDerivAt (fun t ↦ deriv g (ψ t)) (iteratedDeriv 2 g (ψ t₀) * a) t₀ := by
      have hdg : HasDerivAt (deriv g) (iteratedDeriv 2 g (ψ t₀)) (ψ t₀) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hg_d1.differentiableAt one_ne_zero).hasDerivAt
      exact hdg.comp t₀ (hψ.differentiableAt (by norm_num)).hasDerivAt
    have h2 : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ t₀) t₀ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hψ_d1.differentiableAt one_ne_zero).hasDerivAt
    have heq := (h1.mul h2).unique ((hasDerivAt_const t₀ (1 : ℝ)).congr_of_eventuallyEq hprod_ev)
    rw [hg_deriv] at heq; field_simp [ha.ne'] at heq ⊢; linarith
  exact ⟨g, hg_cd, hψ.localInverse_apply_image hf' (by norm_num), hg_left, ⟨ρ, hρ, hmono⟩,
    hg_deriv, hg_deriv2⟩

private lemma change_of_var_quad_bound {a b ε δ M C η L R s : ℝ} (hε : 0 < ε)
    (hδb : a⁻¹ * (δ / 2) ≤ ε / 3) (hM : 0 < M) (hη : η = ε / (3 * M ^ 2)) (hs0 : 0 ≤ s)
    (hsr : s ≤ ε / (3 * (|b / (2 * a ^ 3)| * C + 1))) (hC : 0 ≤ C)
    (habs : |L + R| ≤ M * s) (hsq : |(L + R) ^ 2 - L ^ 2| ≤ C * s ^ 3) :
    a⁻¹ * (δ / 2) * s ^ 2 + (1 / 2 : ℝ) * (-b / a ^ 3) * ((L + R) ^ 2 - L ^ 2) +
      η * (L + R) ^ 2 ≤ ε * s ^ 2 := by
  have h1 : a⁻¹ * (δ / 2) * s ^ 2 ≤ (ε / 3) * s ^ 2 := mul_le_mul_of_nonneg_right hδb (sq_nonneg _)
  have h2 : η * (L + R) ^ 2 ≤ (ε / 3) * s ^ 2 := by
    have hsq1 : (L + R) ^ 2 ≤ (M * s) ^ 2 := by
      rw [← sq_abs (L + R)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc η * (L + R) ^ 2 ≤ η * (M * s) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq1 (by rw [hη]; positivity)
      _ = (ε / 3) * s ^ 2 := by rw [hη]; field_simp [hM.ne']
  have h3 : (1 / 2 : ℝ) * (-b / a ^ 3) * ((L + R) ^ 2 - L ^ 2) ≤ (ε / 3) * s ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, show (1 / 2 : ℝ) * (-b / a ^ 3) = -(b / (2 * a ^ 3)) by ring, abs_neg]
    have hpos : (|b / (2 * a ^ 3)| * C + 1) ≠ 0 := by positivity
    calc |b / (2 * a ^ 3)| * |(L + R) ^ 2 - L ^ 2|
        ≤ |b / (2 * a ^ 3)| * (C * s ^ 3) := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      _ = (|b / (2 * a ^ 3)| * C) * s * s ^ 2 := by ring
      _ ≤ (|b / (2 * a ^ 3)| * C + 1) * s * s ^ 2 := by gcongr; linarith
      _ ≤ (|b / (2 * a ^ 3)| * C + 1) * (ε / (3 * (|b / (2 * a ^ 3)| * C + 1))) * s ^ 2 := by gcongr
      _ = (ε / 3) * s ^ 2 := by field_simp [hpos]
  linarith

private lemma neg_comp_neg_derivs {ψ : ℝ → ℝ} {t₀ : ℝ} (hψ : ContDiffAt ℝ 2 ψ t₀) :
    ContDiffAt ℝ 2 (fun t ↦ -ψ (-t)) (-t₀) ∧
      deriv (fun t ↦ -ψ (-t)) (-t₀) = deriv ψ t₀ ∧
      iteratedDeriv 2 (fun t ↦ -ψ (-t)) (-t₀) = -iteratedDeriv 2 ψ t₀ := by
  have hψ' : ContDiffAt ℝ 2 (fun t ↦ -ψ (-t)) (-t₀) :=
    ((by simpa using hψ : ContDiffAt ℝ 2 ψ (-(-t₀))).comp (-t₀) contDiffAt_id.neg).neg
  have hhas : ∀ s, DifferentiableAt ℝ ψ (-s) → HasDerivAt (fun t ↦ -ψ (-t)) (deriv ψ (-s)) s :=
    fun s hs ↦ by
      have h := (hs.hasDerivAt.comp s (hasDerivAt_id s).fun_neg).fun_neg
      have heq : -(deriv ψ (-s) * -1) = deriv ψ (-s) := by ring
      exact heq ▸ h
  have hd1 : deriv (fun t ↦ -ψ (-t)) (-t₀) = deriv ψ t₀ := by
    simpa using (hhas (-t₀) (by simpa using hψ.differentiableAt (by norm_num))).deriv
  have hev : ∀ᶠ t in 𝓝 (-t₀), deriv (fun s ↦ -ψ (-s)) t = deriv ψ (-t) :=
    (continuousAt_id.neg.eventually
      ((by simpa using hψ.eventually (by simp) : ∀ᶠ s in 𝓝 (-(-t₀)), ContDiffAt ℝ 2 ψ s).mono
        fun _ hs ↦ hs.differentiableAt (by norm_num))).mono fun t ht ↦ (hhas t ht).deriv
  have hd2 : iteratedDeriv 2 (fun t ↦ -ψ (-t)) (-t₀) = -iteratedDeriv 2 ψ t₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      Filter.EventuallyEq.deriv_eq hev]
    have hdψ : HasDerivAt (deriv ψ) (deriv (deriv ψ) t₀) (-(-t₀)) := by
      simpa using ((contDiffAt_deriv (m := 1) hψ).differentiableAt one_ne_zero).hasDerivAt
    simpa [Function.comp_def] using (hdψ.comp (-t₀) (hasDerivAt_id (-t₀)).neg).deriv
  exact ⟨hψ', hd1, hd2⟩

private lemma neg_change_of_var_op (a b : ℝ) (p : E) (X : E →L[ℝ] E) :
    -(a⁻¹ • (X - (b / a ^ 2) • symmRankOne p)) =
      a⁻¹ • (-X - ((-b) / a ^ 2) • symmRankOne p) := by
  ext v
  simp only [neg_apply, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, neg_div]
  module

/-- **Monotone $C^2$ change of variable on upper semijets**: if `ψ : ℝ → ℝ` is $C^2$ at `u x` with
`0 < deriv ψ (u x)` and `u` is continuous at `x` within `Ω`, then every `(p, X)` in
`upperSemijet Ω (ψ ∘ u) x` pulls back to `upperSemijet Ω u x`. -/
theorem mem_upperSemijet_of_comp {Ω : Set E} {u : E → ℝ} {ψ : ℝ → ℝ} {x p : E} {X : E →L[ℝ] E}
    (hψ : ContDiffAt ℝ 2 ψ (u x)) (hderiv : 0 < deriv ψ (u x))
    (hu : ContinuousWithinAt u Ω x) (hq : (p, X) ∈ upperSemijet Ω (ψ ∘ u) x) :
    ((deriv ψ (u x))⁻¹ • p,
      (deriv ψ (u x))⁻¹ •
        (X - (iteratedDeriv 2 ψ (u x) / (deriv ψ (u x)) ^ 2) • symmRankOne p)) ∈
      upperSemijet Ω u x := by
  set a : ℝ := deriv ψ (u x)
  set b : ℝ := iteratedDeriv 2 ψ (u x)
  rw [mem_upperSemijet_iff] at hq ⊢
  rcases hq with ⟨hx, hX, hbound⟩
  obtain ⟨g, hg_cd, hg_at, hg_left, ⟨ρ, hρ, hg_mono⟩, hg_d1, hg_d2⟩ :=
    exists_local_c2_monotone_inverse hψ hderiv
  set Y : E →L[ℝ] E := a⁻¹ • (X - (b / a ^ 2) • symmRankOne p)
  have hY : Y.IsSymmetric := (isSymmetric_smul_iff (inv_ne_zero hderiv.ne')).mpr (by
    simpa [ContinuousLinearMap.toLinearMap_sub] using hX.sub (by
      simpa [ContinuousLinearMap.toLinearMap_smul] using
        (isSymmetric_symmRankOne p).smul (c := b / a ^ 2) rfl))
  refine ⟨hx, hY, fun ε hε ↦ ?_⟩
  set δ : ℝ := min 1 (2 * a * ε / 3)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ_bound : a⁻¹ * (δ / 2) ≤ ε / 3 := by
    calc a⁻¹ * (δ / 2) ≤ a⁻¹ * (2 * a * ε / 3 / 2) := by gcongr; exact min_le_right _ _
      _ = ε / 3 := by field_simp [hderiv.ne']
  set M : ℝ := ‖p‖ + (1 / 2 : ℝ) * (‖X‖ + 1) + 1
  set η : ℝ := ε / (3 * M ^ 2)
  set Q : E → ℝ := fun y ↦
    ψ (u x) + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪X (y - x), y - x⟫_ℝ + (δ / 2) * ‖y - x‖ ^ 2
  have hQ_cont : ContinuousAt Q x := by
    have h1 : Continuous (fun y : E ↦ y - x) := continuous_id.sub continuous_const
    exact (((continuous_const.add (continuous_const.inner h1)).add
      (continuous_const.mul ((X.continuous.comp h1).inner h1))).add
      (continuous_const.mul (h1.norm.pow 2))).continuousAt
  have hQ_x : Q x = ψ (u x) := by simp [Q]
  have hball_Q : ∀ᶠ y in 𝓝[Ω] x, Q y ∈ Metric.ball (ψ (u x)) ρ :=
    (hQ_cont.eventually (by rw [hQ_x]; exact Metric.ball_mem_nhds _ hρ)).filter_mono
      nhdsWithin_le_nhds
  have hball_ψu : ∀ᶠ y in 𝓝[Ω] x, ψ (u y) ∈ Metric.ball (ψ (u x)) ρ :=
    (hψ.continuousAt.comp_continuousWithinAt hu).eventually (Metric.ball_mem_nhds _ hρ)
  have htay_Q : ∀ᶠ y in 𝓝[Ω] x,
      |g (Q y) - (g (ψ (u x)) + a⁻¹ * (Q y - ψ (u x)) +
        (1 / 2 : ℝ) * (-b / a ^ 3) * (Q y - ψ (u x)) ^ 2)| ≤ η * (Q y - ψ (u x)) ^ 2 := by
    have ht := contDiffAt_two_real_taylor hg_cd η (by positivity)
    rw [hg_d1, hg_d2] at ht
    exact (hQ_cont.eventually (by rw [hQ_x]; exact ht)).filter_mono nhdsWithin_le_nhds
  set C : ℝ := ((1 / 2 : ℝ) * (‖X‖ + 1)) * (2 * ‖p‖ + (1 / 2 : ℝ) * (‖X‖ + 1))
  set r₁ : ℝ := min 1 (ε / (3 * (|b / (2 * a ^ 3)| * C + 1)))
  have hball_r₁ : ∀ᶠ y in 𝓝[Ω] x, y ∈ Metric.ball x r₁ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x (lt_min one_pos (by positivity)))
  have hsmall : ∀ᶠ y in 𝓝[Ω] x, ‖y - x‖ ≤ r₁ :=
    hball_r₁.mono fun y hy ↦ (dist_eq_norm y x ▸ Metric.mem_ball.mp hy).le
  filter_upwards [hball_Q, hball_ψu, hu.eventually hg_left, hbound (δ / 2) (half_pos hδ), htay_Q,
    hsmall] with y hyQ hyψ hgy hy_le hty hy_norm
  have hu_le_gQ : u y ≤ g (Q y) := by
    rw [← hgy]; exact hg_mono hyψ hyQ (by simpa [Q, Function.comp_apply] using hy_le)
  set v : E := y - x
  set L : ℝ := ⟪p, v⟫_ℝ
  set R : ℝ := (1 / 2 : ℝ) * ⟪X v, v⟫_ℝ + (δ / 2) * ‖v‖ ^ 2
  have hv1 : ‖v‖ ≤ 1 := hy_norm.trans (min_le_left _ _)
  have hΔQ : Q y - ψ (u x) = L + R := by dsimp [Q, L, R, v]; ring
  have hL_abs : |L| ≤ ‖p‖ * ‖v‖ := abs_real_inner_le_norm p v
  have hR_abs : |R| ≤ (1 / 2 : ℝ) * (‖X‖ + 1) * ‖v‖ ^ 2 := by
    have hXv : |⟪X v, v⟫_ℝ| ≤ ‖X‖ * ‖v‖ ^ 2 := by
      calc |⟪X v, v⟫_ℝ| ≤ ‖X v‖ * ‖v‖ := abs_real_inner_le_norm (X v) v
        _ ≤ ‖X‖ * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (X.le_opNorm v) (norm_nonneg v)
        _ = ‖X‖ * ‖v‖ ^ 2 := by ring
    have hδ1 : δ ≤ 1 := min_le_left _ _
    calc |R| ≤ |(1 / 2 : ℝ) * ⟪X v, v⟫_ℝ| + |(δ / 2) * ‖v‖ ^ 2| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |⟪X v, v⟫_ℝ| + (δ / 2) * ‖v‖ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul,
            abs_of_nonneg (half_pos hδ).le, abs_of_nonneg (sq_nonneg ‖v‖)]
      _ ≤ (1 / 2 : ℝ) * (‖X‖ * ‖v‖ ^ 2) + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by gcongr
      _ = (1 / 2 : ℝ) * (‖X‖ + 1) * ‖v‖ ^ 2 := by ring
  have hv2 : ‖v‖ ^ 2 ≤ ‖v‖ := by nlinarith [norm_nonneg v]
  have hX1 : 0 ≤ (1 / 2 : ℝ) * (‖X‖ + 1) := by positivity
  have hΔQ_abs : |L + R| ≤ M * ‖v‖ := by
    calc |L + R| ≤ |L| + |R| := abs_add_le L R
      _ ≤ ‖p‖ * ‖v‖ + (1 / 2 : ℝ) * (‖X‖ + 1) * ‖v‖ ^ 2 := add_le_add hL_abs hR_abs
      _ ≤ (‖p‖ + (1 / 2 : ℝ) * (‖X‖ + 1)) * ‖v‖ := by nlinarith
      _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg v)
  have hsq_diff : |(L + R) ^ 2 - L ^ 2| ≤ C * ‖v‖ ^ 3 := by
    rw [show (L + R) ^ 2 - L ^ 2 = R * (2 * L + R) by ring, abs_mul]
    have h2LR : |2 * L + R| ≤ (2 * ‖p‖ + (1 / 2 : ℝ) * (‖X‖ + 1)) * ‖v‖ := by
      calc |2 * L + R| ≤ 2 * |L| + |R| := by
            simpa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using abs_add_le (2 * L) R
        _ ≤ 2 * (‖p‖ * ‖v‖) + (1 / 2 : ℝ) * (‖X‖ + 1) * ‖v‖ ^ 2 := by gcongr
        _ ≤ (2 * ‖p‖ + (1 / 2 : ℝ) * (‖X‖ + 1)) * ‖v‖ := by nlinarith
    calc |R| * |2 * L + R|
        ≤ ((1 / 2 : ℝ) * (‖X‖ + 1) * ‖v‖ ^ 2) * ((2 * ‖p‖ + (1 / 2 : ℝ) * (‖X‖ + 1)) * ‖v‖) :=
          mul_le_mul hR_abs h2LR (abs_nonneg _) (by positivity)
      _ = C * ‖v‖ ^ 3 := by dsimp [C]; ring
  have herr := change_of_var_quad_bound hε hδ_bound (by positivity) rfl (norm_nonneg v)
    (hy_norm.trans (min_le_right _ _)) (by positivity) hΔQ_abs hsq_diff
  have hty_ub := (abs_le.mp hty).2; rw [hg_at, hΔQ] at hty_ub
  have hY_eval : ⟪Y v, v⟫_ℝ = a⁻¹ * (⟪X v, v⟫_ℝ - (b / a ^ 2) * L ^ 2) := by
    simp only [Y, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      real_inner_smul_left, inner_sub_left, inner_symmRankOne_self, L]
  have hid : a⁻¹ * (L + R) + (1 / 2 : ℝ) * (-b / a ^ 3) * (L + R) ^ 2 =
      ⟪a⁻¹ • p, v⟫_ℝ + (1 / 2 : ℝ) * ⟪Y v, v⟫_ℝ +
        a⁻¹ * (δ / 2) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * (-b / a ^ 3) * ((L + R) ^ 2 - L ^ 2) := by
    rw [real_inner_smul_left, hY_eval]; dsimp [L, R]; field_simp [hderiv.ne']; ring
  linarith

/-- **Monotone $C^2$ change of variable on lower semijets**: exact dual of
`mem_upperSemijet_of_comp` for `lowerSemijet`. -/
theorem mem_lowerSemijet_of_comp {Ω : Set E} {u : E → ℝ} {ψ : ℝ → ℝ} {x p : E} {X : E →L[ℝ] E}
    (hψ : ContDiffAt ℝ 2 ψ (u x)) (hderiv : 0 < deriv ψ (u x))
    (hu : ContinuousWithinAt u Ω x) (hq : (p, X) ∈ lowerSemijet Ω (ψ ∘ u) x) :
    ((deriv ψ (u x))⁻¹ • p,
      (deriv ψ (u x))⁻¹ •
        (X - (iteratedDeriv 2 ψ (u x) / (deriv ψ (u x)) ^ 2) • symmRankOne p)) ∈
      lowerSemijet Ω u x := by
  obtain ⟨hψ', hd1, hd2⟩ := neg_comp_neg_derivs hψ
  have hq' : (-p, -X) ∈ upperSemijet Ω ((fun t ↦ -ψ (-t)) ∘ (-u)) x := by
    rw [show (fun t ↦ -ψ (-t)) ∘ (-u) = -(ψ ∘ u) by ext y; simp]
    exact mem_lowerSemijet_iff_neg_mem_upperSemijet.mp hq
  have hres := mem_upperSemijet_of_comp (u := -u) (ψ := fun t ↦ -ψ (-t))
    (by simpa using hψ') (by simpa [hd1] using hderiv) hu.neg hq'
  simp only [Pi.neg_apply, hd1, hd2, symmRankOne_neg] at hres
  rw [mem_lowerSemijet_iff_neg_mem_upperSemijet, ← smul_neg, neg_change_of_var_op]
  exact hres

/-- **Monotone $C^2$ change of variable on closed upper semijets**: if `ψ` is $C^2$ at `u x` with
`0 < deriv ψ (u x)` and `u` is continuous on `Ω`, then every `(p, X)` in
`closedUpperSemijet Ω (ψ ∘ u) x` pulls back to `closedUpperSemijet Ω u x`. -/
theorem mem_closedUpperSemijet_of_comp {Ω : Set E} {u : E → ℝ} {ψ : ℝ → ℝ} {x p : E}
    {X : E →L[ℝ] E} (hψ : ContDiffAt ℝ 2 ψ (u x)) (hderiv : 0 < deriv ψ (u x))
    (hu : ContinuousOn u Ω) (hq : (p, X) ∈ closedUpperSemijet Ω (ψ ∘ u) x) :
    ((deriv ψ (u x))⁻¹ • p,
      (deriv ψ (u x))⁻¹ •
        (X - (iteratedDeriv 2 ψ (u x) / (deriv ψ (u x)) ^ 2) • symmRankOne p)) ∈
      closedUpperSemijet Ω u x := by
  set a : ℝ := deriv ψ (u x)
  set b : ℝ := iteratedDeriv 2 ψ (u x)
  rw [mem_closedUpperSemijet_iff] at hq ⊢
  rcases hq with ⟨hx, hX, xs, ps, Xs, hmem, hxs, _, hps, hXs⟩
  have hxs_Ω : ∀ k, xs k ∈ Ω := fun k ↦ (mem_upperSemijet_iff.mp (hmem k)).1
  have hu_lim : Tendsto (fun k ↦ u (xs k)) atTop (𝓝 (u x)) :=
    (hu x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxs
      (.of_forall hxs_Ω))
  have hψ_d1 : ContDiffAt ℝ 1 (deriv ψ) (u x) := contDiffAt_deriv (m := 1) hψ
  have hψ_d2 : ContDiffAt ℝ 0 (iteratedDeriv 2 ψ) (u x) := by
    have h := contDiffAt_deriv (m := 0) hψ_d1
    rwa [show deriv (deriv ψ) = iteratedDeriv 2 ψ from funext fun s ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_lim.eventually
    ((hψ.eventually (by simp)).and (hψ_d1.continuousAt.eventually (Ioi_mem_nhds hderiv))))
  have hY_symm : (a⁻¹ • (X - (b / a ^ 2) • symmRankOne p)).IsSymmetric :=
    (isSymmetric_smul_iff (inv_ne_zero hderiv.ne')).mpr (by
      simpa [ContinuousLinearMap.toLinearMap_sub] using hX.sub (by
        simpa [ContinuousLinearMap.toLinearMap_smul] using
          (isSymmetric_symmRankOne p).smul (c := b / a ^ 2) rfl))
  have hshift : Tendsto (fun k : ℕ ↦ k + N) atTop atTop := tendsto_add_atTop_nat N
  have hu'_lim : Tendsto (fun k ↦ u (xs (k + N))) atTop (𝓝 (u x)) := hu_lim.comp hshift
  have hps_s : Tendsto (fun k ↦ ps (k + N)) atTop (𝓝 p) := hps.comp hshift
  have hd1_lim : Tendsto (fun k ↦ deriv ψ (u (xs (k + N)))) atTop (𝓝 a) :=
    hψ_d1.continuousAt.tendsto.comp hu'_lim
  have hd2_lim : Tendsto (fun k ↦ iteratedDeriv 2 ψ (u (xs (k + N)))) atTop (𝓝 b) :=
    hψ_d2.continuousAt.tendsto.comp hu'_lim
  refine ⟨hx, hY_symm, fun k ↦ xs (k + N),
    fun k ↦ (deriv ψ (u (xs (k + N))))⁻¹ • ps (k + N),
    fun k ↦ (deriv ψ (u (xs (k + N))))⁻¹ •
      (Xs (k + N) - (iteratedDeriv 2 ψ (u (xs (k + N))) / (deriv ψ (u (xs (k + N)))) ^ 2) •
        symmRankOne (ps (k + N))),
    fun k ↦ ?_, hxs.comp hshift, hu'_lim, (hd1_lim.inv₀ hderiv.ne').smul hps_s,
    (hd1_lim.inv₀ hderiv.ne').smul ((hXs.comp hshift).sub
      ((hd2_lim.div (hd1_lim.pow 2) (pow_ne_zero 2 hderiv.ne')).smul
        ((continuous_symmRankOne.tendsto p).comp hps_s)))⟩
  have hk := hN (k + N) (Nat.le_add_left N k)
  exact mem_upperSemijet_of_comp hk.1 hk.2 (hu _ (hxs_Ω (k + N))) (hmem (k + N))

/-- **Monotone $C^2$ change of variable on closed lower semijets**: exact dual of
`mem_closedUpperSemijet_of_comp` for `closedLowerSemijet`. -/
theorem mem_closedLowerSemijet_of_comp {Ω : Set E} {u : E → ℝ} {ψ : ℝ → ℝ} {x p : E}
    {X : E →L[ℝ] E} (hψ : ContDiffAt ℝ 2 ψ (u x)) (hderiv : 0 < deriv ψ (u x))
    (hu : ContinuousOn u Ω) (hq : (p, X) ∈ closedLowerSemijet Ω (ψ ∘ u) x) :
    ((deriv ψ (u x))⁻¹ • p,
      (deriv ψ (u x))⁻¹ •
        (X - (iteratedDeriv 2 ψ (u x) / (deriv ψ (u x)) ^ 2) • symmRankOne p)) ∈
      closedLowerSemijet Ω u x := by
  obtain ⟨hψ', hd1, hd2⟩ := neg_comp_neg_derivs hψ
  have hq' : (-p, -X) ∈ closedUpperSemijet Ω ((fun t ↦ -ψ (-t)) ∘ (-u)) x := by
    rw [show (fun t ↦ -ψ (-t)) ∘ (-u) = -(ψ ∘ u) by ext y; simp]
    exact mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mp hq
  have hres := mem_closedUpperSemijet_of_comp (u := -u) (ψ := fun t ↦ -ψ (-t))
    (by simpa using hψ') (by simpa [hd1] using hderiv) hu.neg hq'
  simp only [Pi.neg_apply, hd1, hd2, symmRankOne_neg] at hres
  rw [mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet, ← smul_neg, neg_change_of_var_op]
  exact hres

end ChangeOfVariable

/-! ### Section 7: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `ℝ`: `(0, 0)` belongs to `upperSemijet univ (fun x ↦ -|x|) 0`. -/
theorem zero_mem_upperSemijet_neg_abs :
    ((0 : ℝ), (0 : ℝ →L[ℝ] ℝ)) ∈ upperSemijet Set.univ (fun x : ℝ ↦ -|x|) 0 := by
  rw [mem_upperSemijet_iff]
  refine ⟨Set.mem_univ 0, LinearMap.IsSymmetric.zero, fun ε hε ↦ .of_forall fun y ↦ ?_⟩
  simp only [abs_zero, neg_zero, sub_zero, inner_zero_left, add_zero, zero_apply, mul_zero,
    zero_add, Real.norm_eq_abs, sq_abs]
  linarith [abs_nonneg y, mul_nonneg hε.le (sq_nonneg y)]

/-- Sharpness negative witness on `ℝ`: `(2, 0)` does not belong to
`upperSemijet univ (fun x ↦ -|x|) 0`. -/
theorem two_notMem_upperSemijet_neg_abs :
    ((2 : ℝ), (0 : ℝ →L[ℝ] ℝ)) ∉ upperSemijet Set.univ (fun x : ℝ ↦ -|x|) 0 := by
  intro h; rw [mem_upperSemijet_iff] at h
  have hev := h.2.2 1 one_pos; rw [nhdsWithin_univ] at hev
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set y : ℝ := -min (r / 2) (1 / 2)
  have hy_neg : y < 0 := by linarith [lt_min (half_pos hr) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hle := hball (show dist y 0 < r by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_neg hy_neg]
    dsimp [y]; linarith [min_le_left (r / 2) (1 / 2)])
  simp only [abs_zero, neg_zero, sub_zero, zero_apply, mul_zero, add_zero, zero_add,
    Real.norm_eq_abs, sq_abs, one_mul, RCLike.inner_apply, conj_trivial] at hle
  rw [abs_of_neg hy_neg] at hle
  have hy_ge : -(1 / 2 : ℝ) ≤ y := by dsimp [y]; linarith [min_le_right (r / 2) (1 / 2)]
  nlinarith

/-- Sharpness emptiness witness on `ℝ`: `lowerSemijet univ (fun x ↦ -|x|) 0 = ∅`. -/
theorem lowerSemijet_neg_abs_eq_empty :
    lowerSemijet Set.univ (fun x : ℝ ↦ -|x|) 0 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨p, X⟩ h
  rw [mem_lowerSemijet_iff] at h
  have hev := h.2.2 1 one_pos; rw [nhdsWithin_univ] at hev
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set c : ℝ := |(1 / 2 : ℝ) * X 1 - 1| + 1
  have hc : 0 < c := by positivity
  set t : ℝ := min (r / 2) (1 / (2 * c))
  have ht : 0 < t := lt_min (half_pos hr) (by positivity)
  have ht_r : t < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hpos := hball (by rwa [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht])
  have hneg := hball (by rwa [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos ht])
  have hXt : X t = t * X 1 := by simpa [smul_eq_mul] using map_smul X t (1 : ℝ)
  have hXnt : X (-t) = -(t * X 1) := by rw [map_neg, hXt]
  simp only [abs_zero, neg_zero, sub_zero, zero_add, Real.norm_eq_abs, one_mul,
    RCLike.inner_apply, conj_trivial, hXt, hXnt, abs_neg, abs_of_pos ht] at hpos hneg
  have hdiv : t * (X 1 - 2) ≤ -2 := le_of_mul_le_mul_left (by nlinarith) ht
  have habs_le : |t * (X 1 - 2)| ≤ 1 := by
    rw [abs_mul, abs_of_pos ht]
    have h1 : |X 1 - 2| ≤ 2 * c := by
      have : |(1 / 2 : ℝ) * X 1 - 1| = |X 1 - 2| / 2 := by
        rw [show (1 / 2 : ℝ) * X 1 - 1 = (X 1 - 2) / 2 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp [c]; linarith
    calc t * |X 1 - 2| ≤ (1 / (2 * c)) * (2 * c) :=
          mul_le_mul (min_le_right _ _) h1 (abs_nonneg _) (by positivity)
      _ = 1 := by field_simp [hc.ne']
  linarith [(abs_le.mp habs_le).1]

/-- Positive witness for `IsDegenerateElliptic` on `ℝ`: `F _ _ _ X := -⟪X 1, 1⟫_ℝ`. -/
theorem isDegenerateElliptic_neg_eval_one :
    IsDegenerateElliptic (E := ℝ) (fun _ _ _ X ↦ -⟪X 1, 1⟫_ℝ) :=
  isDegenerateElliptic_iff.mpr fun _ _ _ _ _ _ _ hle ↦ by linarith [hle 1]

/-- Negative witness for `IsDegenerateElliptic` on `ℝ`: `F _ _ _ X := ⟪X 1, 1⟫_ℝ` fails
degenerate ellipticity. -/
theorem not_isDegenerateElliptic_eval_one :
    ¬ IsDegenerateElliptic (E := ℝ) (fun _ _ _ X ↦ ⟪X 1, 1⟫_ℝ) := fun h ↦ by
  have hbad := isDegenerateElliptic_iff.mp h 0 0 0 0 (ContinuousLinearMap.id ℝ ℝ)
    LinearMap.IsSymmetric.zero LinearMap.IsSymmetric.id fun v ↦ by simp [sq_nonneg]
  norm_num at hbad

/-- Positive witness for `StrictTouchesFromAboveOn` on `ℝ`: `φ(x) = x ^ 2` strictly touches
`u(x) = -|x|` from above at `0`. -/
theorem strictTouchesFromAboveOn_sq_neg_abs :
    StrictTouchesFromAboveOn Set.univ (fun x : ℝ ↦ -|x|) (fun x : ℝ ↦ x ^ 2) 0 :=
  strictTouchesFromAboveOn_iff.mpr ⟨Set.mem_univ 0, by simp, .of_forall fun y hy ↦ by
    linarith [sq_pos_of_ne_zero hy, abs_nonneg y]⟩

/-- Negative witness for `TouchesFromAboveOn` on `ℝ`: `φ(x) = -2 * |x|` does not touch
`u(x) = -|x|` from above at `0`. -/
theorem not_touchesFromAboveOn_neg_two_abs :
    ¬ TouchesFromAboveOn Set.univ (fun x : ℝ ↦ -|x|) (fun x : ℝ ↦ -2 * |x|) 0 := by
  intro h; rw [touchesFromAboveOn_iff, nhdsWithin_univ] at h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h.2.2
  have hbad := hball (show dist (r / 2) 0 < r by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
  rw [abs_of_pos (half_pos hr)] at hbad; linarith

end Witnesses

end TauCeti.PDE
