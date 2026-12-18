module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Regular `C^{1,1}` and `C^{2,α}` Bounded Open Domains in `ℝⁿ`

This module defines canonical `C^{1,1}` (`TauCeti.PDE.IsC11Domain`) and `C^{2,α}`
(`TauCeti.PDE.IsC2AlphaDomain`) bounded open domains in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) via
local boundary-flattening diffeomorphisms, following Gilbarg–Trudinger §6.2. It develops their
core projection API, proves that every `C^{2,α}` domain is `C^{1,1}` and that every `C^{1,1}` (and
hence `C^{2,α}`) domain satisfies `interior (closure Ω) = Ω`, and provides explicit (Lean with
standard axioms)
positive witnesses (Euclidean balls in all dimensions `n ≥ 1` and open intervals in `ℝ¹`) as well
as negative witnesses (`Set.univ` and `∅`).

## Main declarations

* `TauCeti.PDE.IsC11Domain`: bounded nonempty open domain in `ℝⁿ` (`n ≥ 1`) admitting local
  `C^{1,1}` boundary-flattening diffeomorphisms at every boundary point.
* `TauCeti.PDE.IsC2AlphaDomain`: bounded nonempty open domain in `ℝⁿ` (`n ≥ 1`) admitting local
  `C^{2,α}` boundary-flattening diffeomorphisms at every boundary point.
* `TauCeti.PDE.IsC11Domain.interior_closure_eq`,
  `TauCeti.PDE.IsC2AlphaDomain.interior_closure_eq`: regular domains satisfy
  `interior (closure Ω) = Ω`.
* `TauCeti.PDE.IsC2AlphaDomain.isC11Domain`: every `C^{2,α}` domain is a `C^{1,1}` domain.
* `TauCeti.PDE.isC2AlphaDomain_ball`, `TauCeti.PDE.isC11Domain_ball`,
  `TauCeti.PDE.isC2AlphaDomain_Ioo_oneDim`: positive witnesses for Euclidean balls and `1D`
  open intervals.
* `TauCeti.PDE.not_isC11Domain_univ`, `TauCeti.PDE.not_isC2AlphaDomain_univ`,
  `TauCeti.PDE.not_isC11Domain_empty`, `TauCeti.PDE.not_isC2AlphaDomain_empty`: negative
  witnesses for unbounded and empty sets.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Metric Set
open scoped NNReal ENNReal

/-! ### Private analytic helpers -/

section Helpers

/-- A `C¹` map on an open set containing `closedBall x r` is Lipschitz on `ball x r`. -/
private lemma exists_lipschitzOnWith_ball_of_contDiffOn_one
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {s : Set E} {x : E} {r : ℝ}
    (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) (hsub : closedBall x r ⊆ s) :
    ∃ K : ℝ≥0, LipschitzOnWith K g (ball x r) := by
  have hcont : ContinuousOn (fun y ↦ ‖fderiv ℝ g y‖) (closedBall x r) :=
    ((hg.fderiv_of_isOpen hs (m := 0) (by norm_num)).continuousOn.mono hsub).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hcont
  refine ⟨M.toNNReal, Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun y hy ↦ (hg.contDiffAt (hs.mem_nhds (hsub (ball_subset_closedBall hy)))).differentiableAt
      one_ne_zero)
    (fun y hy ↦ ?_) (convex_ball x r)⟩
  have hle : ‖fderiv ℝ g y‖ ≤ M := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      hM y (ball_subset_closedBall hy)
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact hle.trans (Real.le_coe_toNNReal M)

/-- A `C³` map on an open set containing `closedBall x r` has `α`-Hölder second Fréchet
derivative on `ball x r` for every `α ≤ 1`. -/
private lemma exists_holderOnWith_iteratedFDeriv_two_ball_of_contDiffOn_three
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} {x : E} {r : ℝ} {α : ℝ≥0}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 3 f s) (hsub : closedBall x r ⊆ s) (hα : α ≤ 1) :
    ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 f) (ball x r) := by
  have hf2 : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 2 f) s := fun y hy ↦ by
    have h3 : ContDiffAt ℝ (1 + 2 : ℕ) f y := by
      simpa using hf.contDiffAt (hs.mem_nhds hy)
    exact (h3.iteratedFDeriv_right (m := 1) le_rfl).contDiffWithinAt
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_ball_of_contDiffOn_one hs hf2 hsub
  refine ⟨L * ((2 * r).toNNReal) ^ ((1 : ℝ≥0) - α : ℝ), ?_⟩
  refine hL.holderOnWith.of_le (D := (2 * r).toNNReal) (fun y hy z hz ↦ ?_) hα
  rw [edist_dist]
  have hdist : dist y z ≤ 2 * r := by
    calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ = dist y x + dist z x := by rw [dist_comm x z]
      _ ≤ r + r := add_le_add (mem_ball.mp hy).le (mem_ball.mp hz).le
      _ = 2 * r := by ring
  calc ENNReal.ofReal (dist y z)
      ≤ ENNReal.ofReal ((2 * r).toNNReal : ℝ) :=
        ENNReal.ofReal_le_ofReal (hdist.trans (Real.le_coe_toNNReal _))
    _ = ((2 * r).toNNReal : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- Shrinking a local diffeomorphism `(U, V, Φ, Ψ)` around `x₀ ∈ U` into open sub-neighborhoods
`U' ⊆ ball x₀ r` and `V' ⊆ ball (Φ x₀) ρ`. -/
private lemma shrink_chart_to_balls
    {E : Type*} [NormedAddCommGroup E]
    {U V : Set E} {Φ Ψ : E → E} {x₀ : E} {r ρ : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hr : 0 < r) (hρ : 0 < ρ)
    (hsubU : ball x₀ r ⊆ U) (hsubV : ball (Φ x₀) ρ ⊆ V)
    (hΦc : ContinuousOn Φ U) (hΨc : ContinuousOn Ψ V)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V) :
    ∃ U' V' : Set E,
      IsOpen U' ∧ IsOpen V' ∧ x₀ ∈ U' ∧ U' ⊆ ball x₀ r ∧ V' ⊆ ball (Φ x₀) ρ ∧
      MapsTo Φ U' V' ∧ MapsTo Ψ V' U' ∧ LeftInvOn Ψ Φ U' ∧ RightInvOn Ψ Φ V' := by
  let U' : Set E := ball x₀ r ∩ Φ ⁻¹' ball (Φ x₀) ρ
  let V' : Set E := ball (Φ x₀) ρ ∩ Ψ ⁻¹' U'
  have hU'_open : IsOpen U' := by
    have heq : U' = ball x₀ r ∩ (U ∩ Φ ⁻¹' ball (Φ x₀) ρ) :=
      Subset.antisymm (fun _ hx ↦ ⟨hx.1, hsubU hx.1, hx.2⟩) (fun _ hx ↦ ⟨hx.1, hx.2.2⟩)
    rw [heq]
    exact isOpen_ball.inter (hΦc.isOpen_inter_preimage hU isOpen_ball)
  have hV'_open : IsOpen V' := by
    have heq : V' = ball (Φ x₀) ρ ∩ (V ∩ Ψ ⁻¹' U') :=
      Subset.antisymm (fun _ hy ↦ ⟨hy.1, hsubV hy.1, hy.2⟩) (fun _ hy ↦ ⟨hy.1, hy.2.2⟩)
    rw [heq]
    exact isOpen_ball.inter (hΨc.isOpen_inter_preimage hV hU'_open)
  refine ⟨U', V', hU'_open, hV'_open, ⟨mem_ball_self hr, mem_ball_self hρ⟩,
    inter_subset_left, inter_subset_left, ?_, fun _ hy ↦ hy.2,
    hL.mono (inter_subset_left.trans hsubU), hR.mono (inter_subset_left.trans hsubV)⟩
  intro x hx
  refine ⟨hx.2, ?_⟩
  simpa [Set.mem_preimage, hL (hsubU hx.1)] using hx

end Helpers

/-! ### `C^{1,1}` and `C^{2,α}` domain predicates -/

section Definitions

/-- A bounded nonempty open domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is of class `C^{1,1}` if every boundary
point `x₀ ∈ frontier Ω` admits a local `C^{1,1}` boundary-flattening diffeomorphism `(Φ, Ψ)`
between open neighborhoods `U ∋ x₀` and `V` mapping `Ω ∩ U` onto `{y ∈ V | 0 < y₀}`. -/
def IsC11Domain {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
        IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
        LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
        ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧
        LipschitzOnWith K (fderiv ℝ Φ) U ∧ LipschitzOnWith K (fderiv ℝ Ψ) V ∧
        ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩

/-- Unfolding equality for `TauCeti.PDE.IsC11Domain`. -/
theorem isC11Domain_def {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC11Domain hn Ω =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
            (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
            IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
            LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
            ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧
            LipschitzOnWith K (fderiv ℝ Φ) U ∧ LipschitzOnWith K (fderiv ℝ Ψ) V ∧
            ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩) := by
  rw [IsC11Domain]

/-- Logical equivalence characterization of `TauCeti.PDE.IsC11Domain`. -/
theorem isC11Domain_iff {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC11Domain hn Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
            (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
            IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
            LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
            ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧
            LipschitzOnWith K (fderiv ℝ Φ) U ∧ LipschitzOnWith K (fderiv ℝ Ψ) V ∧
            ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩ := by
  rw [IsC11Domain]

/-- Every `C^{1,1}` domain is open. -/
theorem IsC11Domain.isOpen {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn Ω) : IsOpen Ω :=
  hΩ.1

/-- Every `C^{1,1}` domain is bounded. -/
theorem IsC11Domain.isBounded {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn Ω) : Bornology.IsBounded Ω :=
  hΩ.2.1

/-- Every `C^{1,1}` domain is nonempty. -/
theorem IsC11Domain.nonempty {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn Ω) : Ω.Nonempty :=
  hΩ.2.2.1

/-- The closure of every `C^{1,1}` domain is compact. -/
theorem IsC11Domain.isCompact_closure {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn Ω) : IsCompact (closure Ω) :=
  hΩ.isBounded.isCompact_closure

/-- A bounded nonempty open domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is of class `C^{2,α}` if every boundary
point `x₀ ∈ frontier Ω` admits a local `C^{2,α}` boundary-flattening diffeomorphism `(Φ, Ψ)`
between open neighborhoods `U ∋ x₀` and `V` mapping `Ω ∩ U` onto `{y ∈ V | 0 < y₀}`. -/
def IsC2AlphaDomain {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ≥0) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
        IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
        LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
        ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
        HolderOnWith K α (iteratedFDeriv ℝ 2 Φ) U ∧ HolderOnWith K α (iteratedFDeriv ℝ 2 Ψ) V ∧
        ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩

/-- Unfolding equality for `TauCeti.PDE.IsC2AlphaDomain`. -/
theorem isC2AlphaDomain_def {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ≥0) :
    IsC2AlphaDomain hn Ω α =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
            (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
            IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
            LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
            ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
            HolderOnWith K α (iteratedFDeriv ℝ 2 Φ) U ∧
            HolderOnWith K α (iteratedFDeriv ℝ 2 Ψ) V ∧
            ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩) := by
  rw [IsC2AlphaDomain]

/-- Logical equivalence characterization of `TauCeti.PDE.IsC2AlphaDomain`. -/
theorem isC2AlphaDomain_iff {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ≥0) :
    IsC2AlphaDomain hn Ω α ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
            (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
            IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
            LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
            ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
            HolderOnWith K α (iteratedFDeriv ℝ 2 Φ) U ∧
            HolderOnWith K α (iteratedFDeriv ℝ 2 Ψ) V ∧
            ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩ := by
  rw [IsC2AlphaDomain]

/-- Every `C^{2,α}` domain is open. -/
theorem IsC2AlphaDomain.isOpen {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) : IsOpen Ω :=
  hΩ.1

/-- Every `C^{2,α}` domain is bounded. -/
theorem IsC2AlphaDomain.isBounded {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) : Bornology.IsBounded Ω :=
  hΩ.2.1

/-- Every `C^{2,α}` domain is nonempty. -/
theorem IsC2AlphaDomain.nonempty {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) : Ω.Nonempty :=
  hΩ.2.2.1

/-- The closure of every `C^{2,α}` domain is compact. -/
theorem IsC2AlphaDomain.isCompact_closure {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) : IsCompact (closure Ω) :=
  hΩ.isBounded.isCompact_closure

end Definitions

/-! ### Structural properties of regular domains -/

section StructuralProperties

/-- Every `C^{1,1}` domain is regular open, i.e., `interior (closure Ω) = Ω`. -/
theorem IsC11Domain.interior_closure_eq {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn Ω) : interior (closure Ω) = Ω := by
  refine Subset.antisymm (fun x₀ hx₀ ↦ ?_) (interior_maximal subset_closure hΩ.isOpen)
  by_contra hx₀_not
  have hx₀_front : x₀ ∈ frontier Ω := ⟨interior_subset hx₀, by rwa [hΩ.isOpen.interior_eq]⟩
  obtain ⟨U, V, Φ, Ψ, _, hU, hV, hx₀U, hΦUV, _, hL, hR, hΦcd, hΨcd, _, _, hchart⟩ :=
    hΩ.2.2.2 x₀ hx₀_front
  have hy₀_le : Φ x₀ ⟨0, hn⟩ ≤ 0 := not_lt.mp ((hchart x₀ hx₀U).not.mp hx₀_not)
  have hy₀V : Φ x₀ ∈ V := hΦUV hx₀U
  have hΨ_contAt : ContinuousAt Ψ (Φ x₀) := hΨcd.continuousOn.continuousAt (hV.mem_nhds hy₀V)
  have hnhds : V ∩ Ψ ⁻¹' (interior (closure Ω) ∩ U) ∈ nhds (Φ x₀) := by
    refine Filter.inter_mem (hV.mem_nhds hy₀V)
      (hΨ_contAt.preimage_mem_nhds ((isOpen_interior.inter hU).mem_nhds ?_))
    rw [hL hx₀U]
    exact ⟨hx₀, hx₀U⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let y₁ : EuclideanSpace ℝ (Fin n) := Φ x₀ - (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hy₁_ball : y₁ ∈ ball (Φ x₀) ε := by
    rw [mem_ball, dist_eq_norm]
    have hsub : y₁ - Φ x₀ = -((ε / 2) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) := by simp [y₁]
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2),
      PiLp.norm_single, norm_one, mul_one]
    linarith
  obtain ⟨hy₁V, hΨy₁_int, hΨy₁_U⟩ := hball hy₁_ball
  have hy₁_neg : y₁ ⟨0, hn⟩ < 0 := by
    have hcoord : y₁ ⟨0, hn⟩ = Φ x₀ ⟨0, hn⟩ - ε / 2 := by simp [y₁]
    linarith
  let W : Set (EuclideanSpace ℝ (Fin n)) := U ∩ (fun x ↦ Φ x ⟨0, hn⟩) ⁻¹' Iio 0
  have hW_open : IsOpen W :=
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp_continuousOn
      hΦcd.continuousOn).isOpen_inter_preimage hU isOpen_Iio
  have hΨy₁_W : Ψ y₁ ∈ W := ⟨hΨy₁_U, by simpa [Set.mem_preimage, hR hy₁V] using hy₁_neg⟩
  obtain ⟨z, hzW, hzΩ⟩ := mem_closure_iff.mp (interior_subset hΨy₁_int) W hW_open hΨy₁_W
  linarith [(hchart z hzW.1).mp hzΩ, show Φ z ⟨0, hn⟩ < 0 from hzW.2]

/-- Every `C^{2,α}` domain is a `C^{1,1}` domain. -/
theorem IsC2AlphaDomain.isC11Domain {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) : IsC11Domain hn Ω := by
  refine ⟨hΩ.isOpen, hΩ.isBounded, hΩ.nonempty, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨U, V, Φ, Ψ, _, hU, hV, hx₀U, hΦUV, _, hL, hR, hΦcd, hΨcd, _, _, hchart⟩ :=
    hΩ.2.2.2 x₀ hx₀
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.isOpen_iff.mp hV (Φ x₀) (hΦUV hx₀U)
  have hcU : closedBall x₀ (δ₁ / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hδ₁)).trans hB₁
  have hcV : closedBall (Φ x₀) (δ₂ / 2) ⊆ V :=
    (closedBall_subset_ball (half_lt_self hδ₂)).trans hB₂
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzOnWith_ball_of_contDiffOn_one hU
    (hΦcd.fderiv_of_isOpen hU (m := 1) (by norm_num)) hcU
  obtain ⟨K₂, hK₂⟩ := exists_lipschitzOnWith_ball_of_contDiffOn_one hV
    (hΨcd.fderiv_of_isOpen hV (m := 1) (by norm_num)) hcV
  obtain ⟨U', V', hU', hV', hx₀U', hU'sub, hV'sub, hΦ', hΨ', hL', hR'⟩ :=
    shrink_chart_to_balls hU hV (half_pos hδ₁) (half_pos hδ₂)
      (ball_subset_closedBall.trans hcU) (ball_subset_closedBall.trans hcV)
      hΦcd.continuousOn hΨcd.continuousOn hL hR
  refine ⟨U', V', Φ, Ψ, max K₁ K₂, hU', hV', hx₀U', hΦ', hΨ', hL', hR',
    (hΦcd.of_le (by norm_num)).mono (hU'sub.trans (ball_subset_closedBall.trans hcU)),
    (hΨcd.of_le (by norm_num)).mono (hV'sub.trans (ball_subset_closedBall.trans hcV)),
    (hK₁.mono hU'sub).weaken (le_max_left K₁ K₂),
    (hK₂.mono hV'sub).weaken (le_max_right K₁ K₂),
    fun x hx ↦ hchart x (hcU (ball_subset_closedBall (hU'sub hx)))⟩

/-- Every `C^{2,α}` domain is regular open, i.e., `interior (closure Ω) = Ω`. -/
theorem IsC2AlphaDomain.interior_closure_eq {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) :
    interior (closure Ω) = Ω :=
  hΩ.isC11Domain.interior_closure_eq

end StructuralProperties

/-! ### Positive and negative witnesses -/

section Witnesses

/-- `ContDiffOn` into `EuclideanSpace ℝ (Fin n)` reduces to coordinatewise `ContDiffOn`. -/
private lemma contDiffOn_euclideanSpace_iff {n : ℕ} {m : WithTop ℕ∞}
    {s : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    ContDiffOn ℝ m f s ↔ ∀ i : Fin n, ContDiffOn ℝ m (fun x ↦ f x i) s := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  refine ⟨fun hf i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff
    |>.comp_contDiffOn (e.toContinuousLinearMap.contDiff.comp_contDiffOn hf), fun hcoord ↦ ?_⟩
  have heq : f = fun x ↦ e.symm (fun i ↦ f x i) := by ext x i; rfl
  rw [heq]
  exact e.symm.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hcoord)

/-- Squared Euclidean norm equals the sum of squared coordinates. -/
private lemma euclideanSpace_norm_sq_eq_sum {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Reindexing a sum over `Finset.univ.erase i₀` via `Equiv.swap i₀ k`. -/
private lemma sum_erase_swap {n : ℕ} (i₀ k : Fin n) (f : Fin n → ℝ) :
    ∑ j ∈ Finset.univ.erase i₀, f (Equiv.swap i₀ k j) = ∑ i ∈ Finset.univ.erase k, f i := by
  let σ := Equiv.swap i₀ k
  refine Finset.sum_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  · refine Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 ?_, Finset.mem_univ _⟩
    have := congrArg σ h; simpa [σ] using this
  · refine ⟨σ i, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hi).1 ?_, Finset.mem_univ _⟩,
      Equiv.swap_apply_self i₀ k i⟩
    have := congrArg σ h; simpa [σ] using this

/-- Every open Euclidean ball of positive radius in `ℝⁿ` (`n ≥ 1`) is a `C^{2,α}` domain for all
`α ≤ 1`. -/
theorem isC2AlphaDomain_ball {n : ℕ} (hn : 0 < n) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) {α : ℝ≥0} (hα : α ≤ 1) :
    IsC2AlphaDomain hn (ball c R) α := by
  refine ⟨isOpen_ball, isBounded_ball, ⟨c, mem_ball_self hR⟩, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_norm : ‖x₀ - c‖ = R := by
    have hfront : frontier (ball c R) = sphere c R := by
      rw [frontier, closure_ball c hR.ne', isOpen_ball.interior_eq, closedBall_sdiff_ball]
    rwa [hfront, mem_sphere, dist_eq_norm] at hx₀
  have hk_ex : ∃ k : Fin n, (x₀ - c) k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : x₀ - c = 0 := by ext i; exact hall i
    rw [h0, norm_zero] at hx₀_norm
    linarith
  obtain ⟨k, hk⟩ := hk_ex
  let i₀ : Fin n := ⟨0, hn⟩
  let s : ℝ := if 0 < (x₀ - c) k then 1 else -1
  have hs_sq : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
  have hs_pos : 0 < s * (x₀ k - c k) := by
    by_cases hpos : 0 < (x₀ - c) k
    · simp only [s, hpos, ↓reduceIte, one_mul]; exact hpos
    · have hneg : x₀ k - c k < 0 := lt_of_le_of_ne (not_lt.mp hpos) hk
      simp only [s, hpos, ↓reduceIte, neg_one_mul]; linarith
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ k
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    WithLp.toLp 2 fun j ↦ if j = i₀ then R ^ 2 - ‖x - c‖ ^ 2 else x (σ j)
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    R ^ 2 - y i₀ - ∑ j ∈ Finset.univ.erase i₀, (y j - c (σ j)) ^ 2
  let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
    WithLp.toLp 2 fun i ↦ if i = k then c k + s * Real.sqrt (q y) else y (σ i)
  have hΦ_i₀ : ∀ x, Φ x i₀ = R ^ 2 - ‖x - c‖ ^ 2 := fun x ↦ by simp [Φ]
  have hΦ_ne : ∀ x {j}, j ≠ i₀ → Φ x j = x (σ j) := fun x _ hj ↦ by simp [Φ, hj]
  have hΨ_k : ∀ y, Ψ y k = c k + s * Real.sqrt (q y) := fun y ↦ by simp [Ψ]
  have hΨ_ne : ∀ y {i}, i ≠ k → Ψ y i = y (σ i) := fun y _ hi ↦ by simp [Ψ, hi]
  have hσ_ne_k : ∀ {m}, m ≠ i₀ → σ m ≠ k := fun hm h ↦
    hm (by have := congrArg σ h; simpa [σ] using this)
  have hσ_ne_i₀ : ∀ {i}, i ≠ k → σ i ≠ i₀ := fun hi h ↦
    hi (by have := congrArg σ h; simpa [σ] using this)
  have hq_Φ : ∀ x, q (Φ x) = (x k - c k) ^ 2 := fun x ↦ by
    have hsum : ∑ j ∈ Finset.univ.erase i₀, (Φ x j - c (σ j)) ^ 2 =
        ∑ i ∈ Finset.univ.erase k, (x i - c i) ^ 2 := by
      rw [← sum_erase_swap i₀ k (fun i ↦ (x i - c i) ^ 2)]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hΦ_ne x (Finset.mem_erase.mp hj).1]
    have hnorm : ‖x - c‖ ^ 2 = (x k - c k) ^ 2 + ∑ i ∈ Finset.univ.erase k, (x i - c i) ^ 2 := by
      rw [euclideanSpace_norm_sq_eq_sum]
      exact (Finset.add_sum_erase Finset.univ (fun i ↦ (x i - c i) ^ 2) (Finset.mem_univ k)).symm
    simp only [q, hΦ_i₀, hsum, hnorm]; ring
  have hL_pt : ∀ x, 0 ≤ s * (x k - c k) → Ψ (Φ x) = x := fun x hx ↦ by
    ext i
    by_cases hi : i = k
    · subst hi
      rw [hΨ_k, hq_Φ]
      have hsq : (x i - c i) ^ 2 = (s * (x i - c i)) ^ 2 := by rw [mul_pow, hs_sq, one_mul]
      rw [hsq, Real.sqrt_sq hx]
      calc c i + s * (s * (x i - c i)) = c i + s ^ 2 * (x i - c i) := by ring
        _ = x i := by rw [hs_sq]; ring
    · rw [hΨ_ne _ hi, hΦ_ne _ (hσ_ne_i₀ hi)]; simp [σ]
  have hR_pt : ∀ y, 0 ≤ q y → Φ (Ψ y) = y := fun y hy ↦ by
    ext j
    by_cases hj : j = i₀
    · subst hj
      rw [hΦ_i₀]
      have hnorm : ‖Ψ y - c‖ ^ 2 = R ^ 2 - y i₀ := by
        rw [euclideanSpace_norm_sq_eq_sum,
          ← Finset.add_sum_erase Finset.univ (fun i ↦ ((Ψ y - c) i) ^ 2) (Finset.mem_univ k)]
        have hk_term : ((Ψ y - c) k) ^ 2 = q y := by
          have : (Ψ y - c) k = s * Real.sqrt (q y) := by
            change Ψ y k - c k = s * Real.sqrt (q y); rw [hΨ_k]; ring
          rw [this, mul_pow, hs_sq, one_mul, Real.sq_sqrt hy]
        have hrest : ∑ i ∈ Finset.univ.erase k, ((Ψ y - c) i) ^ 2 =
            ∑ m ∈ Finset.univ.erase i₀, (y m - c (σ m)) ^ 2 := by
          rw [← sum_erase_swap i₀ k (fun i ↦ ((Ψ y - c) i) ^ 2)]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          change (Ψ y (σ m) - c (σ m)) ^ 2 = (y m - c (σ m)) ^ 2
          rw [hΨ_ne _ (hσ_ne_k (Finset.mem_erase.mp hm).1)]; simp [σ]
        rw [hk_term, hrest]; simp only [q]; ring
      rw [hnorm]; ring
    · rw [hΦ_ne _ hj, hΨ_ne _ (hσ_ne_k hj)]; simp [σ]
  have hcoord : ∀ m : Fin n, ContDiff ℝ 3 (fun y : EuclideanSpace ℝ (Fin n) ↦ y m) := fun m ↦
    ((ContinuousLinearMap.proj (R := ℝ) m).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).contDiff
  have hΦ_cd3 : ContDiffOn ℝ 3 Φ univ := by
    rw [contDiffOn_euclideanSpace_iff]
    intro j
    by_cases hj : j = i₀
    · subst hj
      rw [show (fun x ↦ Φ x i₀) = fun x ↦ R ^ 2 - ‖x - c‖ ^ 2 from funext hΦ_i₀]
      exact (contDiff_const.sub
        ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).contDiffOn
    · rw [show (fun x ↦ Φ x j) = fun x ↦ x (σ j) from funext fun x ↦ hΦ_ne x hj]
      exact (hcoord (σ j)).contDiffOn
  have hq_cd : ContDiff ℝ 3 q :=
    (contDiff_const.sub (hcoord i₀)).sub
      (ContDiff.sum fun j _ ↦ ((hcoord j).sub contDiff_const).pow 2)
  let S₀ : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < s * (x k - c k)}
  let W₀ : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < q y}
  have hS₀_open : IsOpen S₀ :=
    isOpen_lt continuous_const
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).sub continuous_const))
  have hW₀_open : IsOpen W₀ := isOpen_lt continuous_const hq_cd.continuous
  have hΨ_cd3 : ContDiffOn ℝ 3 Ψ W₀ := by
    rw [contDiffOn_euclideanSpace_iff]
    intro i
    by_cases hi : i = k
    · subst hi
      rw [show (fun y ↦ Ψ y i) = fun y ↦ c i + s * Real.sqrt (q y) from funext hΨ_k]
      exact contDiffOn_const.add
        (contDiffOn_const.mul (hq_cd.contDiffOn.sqrt fun y hy ↦ ne_of_gt hy))
    · rw [show (fun y ↦ Ψ y i) = fun y ↦ y (σ i) from funext fun y ↦ hΨ_ne y hi]
      exact (hcoord (σ i)).contDiffOn
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp hS₀_open x₀ hs_pos
  have hΦx₀_W₀ : Φ x₀ ∈ W₀ := by
    change 0 < q (Φ x₀)
    rw [hq_Φ]
    exact sq_pos_of_ne_zero hk
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.isOpen_iff.mp hW₀_open (Φ x₀) hΦx₀_W₀
  have hcU : closedBall x₀ (δ₁ / 2) ⊆ S₀ := (closedBall_subset_ball (half_lt_self hδ₁)).trans hB₁
  have hcV : closedBall (Φ x₀) (δ₂ / 2) ⊆ W₀ :=
    (closedBall_subset_ball (half_lt_self hδ₂)).trans hB₂
  obtain ⟨K₁, hK₁⟩ := exists_holderOnWith_iteratedFDeriv_two_ball_of_contDiffOn_three
    isOpen_univ hΦ_cd3 (subset_univ _) hα
  obtain ⟨K₂, hK₂⟩ := exists_holderOnWith_iteratedFDeriv_two_ball_of_contDiffOn_three
    hW₀_open hΨ_cd3 hcV hα
  obtain ⟨U, V, hU, hV, hx₀U, hUsub, hVsub, hΦUV, hΨVU, hLU, hRV⟩ :=
    shrink_chart_to_balls hS₀_open hW₀_open (half_pos hδ₁) (half_pos hδ₂)
      (ball_subset_closedBall.trans hcU) (ball_subset_closedBall.trans hcV)
      (hΦ_cd3.continuousOn.mono (subset_univ _)) hΨ_cd3.continuousOn
      (fun x hx ↦ hL_pt x (le_of_lt hx)) (fun y hy ↦ hR_pt y (le_of_lt hy))
  refine ⟨U, V, Φ, Ψ, max K₁ K₂, hU, hV, hx₀U, hΦUV, hΨVU, hLU, hRV,
    (hΦ_cd3.of_le (by norm_num)).mono (subset_univ _),
    (hΨ_cd3.of_le (by norm_num)).mono (hVsub.trans (ball_subset_closedBall.trans hcV)),
    (hK₁.mono hUsub).mono_const (le_max_left K₁ K₂),
    (hK₂.mono hVsub).mono_const (le_max_right K₁ K₂), fun x _ ↦ ?_⟩
  rw [mem_ball, dist_eq_norm, hΦ_i₀, sub_pos]
  exact ⟨fun hlt ↦ sq_lt_sq' (by linarith [norm_nonneg (x - c)]) hlt,
    fun hsq ↦ by nlinarith [norm_nonneg (x - c)]⟩

/-- Every open Euclidean ball of positive radius in `ℝⁿ` (`n ≥ 1`) is a `C^{1,1}` domain. -/
theorem isC11Domain_ball {n : ℕ} (hn : 0 < n) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) :
    IsC11Domain hn (ball c R) :=
  (isC2AlphaDomain_ball hn c hR le_rfl).isC11Domain

/-- Every nonempty bounded open interval `(a, b) ⊆ ℝ¹` is a `C^{2,α}` domain for all `α ≤ 1`. -/
theorem isC2AlphaDomain_Ioo_oneDim {a b : ℝ} (hab : a < b) {α : ℝ≥0} (hα : α ≤ 1) :
    IsC2AlphaDomain zero_lt_one {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} α := by
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (a + b) / 2
  have hR : 0 < (b - a) / 2 := by linarith
  have heq : {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} = ball c ((b - a) / 2) := by
    ext x
    rw [mem_ofPred_eq, mem_ball, dist_eq_norm]
    have hnorm : ‖x - c‖ = |x 0 - (a + b) / 2| := by
      have hsq : ‖x - c‖ ^ 2 = |x 0 - (a + b) / 2| ^ 2 := by
        rw [euclideanSpace_norm_sq_eq_sum, Fin.sum_univ_one, sq_abs]
        rfl
      nlinarith [norm_nonneg (x - c), abs_nonneg (x 0 - (a + b) / 2)]
    rw [hnorm, abs_lt]
    constructor <;> intro h <;> constructor <;> linarith
  rw [heq]
  exact isC2AlphaDomain_ball zero_lt_one c hR hα

/-- The whole space `ℝⁿ` (`n ≥ 1`) is not a `C^{1,1}` domain (it is unbounded). -/
@[simp]
theorem not_isC11Domain_univ {n : ℕ} (hn : 0 < n) :
    ¬ IsC11Domain hn (univ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro h
  obtain ⟨C, hC⟩ := h.isBounded.subset_closedBall 0
  let x : EuclideanSpace ℝ (Fin n) := (max C 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hx : ‖x‖ ≤ C := by simpa [mem_closedBall, dist_zero_right] using hC (mem_univ x)
  have hnx : ‖x‖ = max C 0 + 1 := by
    simp only [x, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ max C 0 + 1)]
  linarith [le_max_left C 0]

/-- The whole space `ℝⁿ` (`n ≥ 1`) is not a `C^{2,α}` domain (it is unbounded). -/
@[simp]
theorem not_isC2AlphaDomain_univ {n : ℕ} (hn : 0 < n) (α : ℝ≥0) :
    ¬ IsC2AlphaDomain hn (univ : Set (EuclideanSpace ℝ (Fin n))) α :=
  fun h ↦ not_isC11Domain_univ hn h.isC11Domain

/-- The empty set is not a `C^{1,1}` domain. -/
@[simp]
theorem not_isC11Domain_empty {n : ℕ} (hn : 0 < n) :
    ¬ IsC11Domain hn (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun h ↦ by simpa using h.nonempty

/-- The empty set is not a `C^{2,α}` domain. -/
@[simp]
theorem not_isC2AlphaDomain_empty {n : ℕ} (hn : 0 < n) (α : ℝ≥0) :
    ¬ IsC2AlphaDomain hn (∅ : Set (EuclideanSpace ℝ (Fin n))) α :=
  fun h ↦ by simpa using h.nonempty

end Witnesses

end TauCeti.PDE
