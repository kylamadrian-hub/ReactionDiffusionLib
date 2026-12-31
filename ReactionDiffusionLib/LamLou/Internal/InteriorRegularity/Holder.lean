/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Analysis.EllipticPDE.DomainInterpolation
import TauCeti.Topology.MetricSpace.Holder

/-!
# Bounded Hölder functions on a set

`IsBddHolderOn α s f`: `f` is bounded on `s` and `α`-Hölder on `s`. The class is closed under
sums, products and finite sums, contains the constants, and contains the restrictions to a ball of
`C¹` functions defined on a neighbourhood of the closed ball (`α ≤ 1`). These are the facts used to
see that the right-hand side of the localized equation in the interior regularity argument is
`α`-Hölder (Gilbarg–Trudinger, §4.1, (4.7)).

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, §4.1.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.InteriorRegularity

open Metric Set
open scoped NNReal

/-- `f` is bounded and `α`-Hölder on `s`, with one constant `C ≥ 0` for both. -/
@[expose] def IsBddHolderOn {X : Type*} [PseudoMetricSpace X] (α : ℝ≥0) (s : Set X)
    (f : X → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ s, |f x| ≤ C) ∧ HolderOnWith C.toNNReal α f s

namespace IsBddHolderOn

variable {X : Type*} [PseudoMetricSpace X] {α : ℝ≥0} {s t : Set X} {f g : X → ℝ}

/-- Bounded and Hölder with possibly different constants. -/
theorem of_bound {A : ℝ} {K : ℝ≥0} (hA : ∀ x ∈ s, |f x| ≤ A) (hK : HolderOnWith K α f s) :
    IsBddHolderOn α s f := by
  refine ⟨max (max A 0) K, by positivity, fun x hx => (hA x hx).trans
    ((le_max_left _ _).trans (le_max_left _ _)), hK.mono_const ?_⟩
  exact (Real.toNNReal_coe (r := K)).symm.le.trans
    (Real.toNNReal_le_toNNReal (le_max_right (max A 0) (K : ℝ)))

theorem congr (h : IsBddHolderOn α s f) (hfg : ∀ x, f x = g x) : IsBddHolderOn α s g := by
  rwa [show g = f from (funext hfg).symm]

theorem mono (h : IsBddHolderOn α s f) (hts : t ⊆ s) : IsBddHolderOn α t f := by
  obtain ⟨C, hC, hb, hh⟩ := h
  exact ⟨C, hC, fun x hx => hb x (hts hx), hh.mono hts⟩

theorem const (k : ℝ) : IsBddHolderOn α s fun _ => k :=
  of_bound (A := |k|) (K := 0) (fun _ _ => le_rfl)
    (HolderOnWith.of_dist_le fun x _ y _ => by simp)

theorem add (hf : IsBddHolderOn α s f) (hg : IsBddHolderOn α s g) :
    IsBddHolderOn α s fun x => f x + g x := by
  obtain ⟨C, hC, hb, hh⟩ := hf
  obtain ⟨D, hD, hb', hh'⟩ := hg
  exact of_bound (A := C + D) (fun x hx => (abs_add_le _ _).trans (add_le_add (hb x hx)
    (hb' x hx))) (hh.add hh')

theorem mul (hf : IsBddHolderOn α s f) (hg : IsBddHolderOn α s g) :
    IsBddHolderOn α s fun x => f x * g x := by
  obtain ⟨C, hC, hb, hh⟩ := hf
  obtain ⟨D, hD, hb', hh'⟩ := hg
  refine of_bound (A := C * D) (fun x hx => ?_)
    (TauCeti.PDE.holderOnWith_mul_of_le hC hC hD hD hb hh hb' hh')
  rw [abs_mul]
  exact mul_le_mul (hb x hx) (hb' x hx) (abs_nonneg _) hC

theorem sum {ι : Type*} (u : Finset ι) {F : ι → X → ℝ}
    (hF : ∀ i ∈ u, IsBddHolderOn α s (F i)) : IsBddHolderOn α s fun x => ∑ i ∈ u, F i x := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using const (α := α) (s := s) 0
  | insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

end IsBddHolderOn

variable {n : ℕ}

/-- A coordinate of an `α`-Hölder map into `ℝⁿ` is `α`-Hölder with the same constant. -/
theorem holderOnWith_apply_coord {X : Type*} [PseudoMetricSpace X] {K α : ℝ≥0}
    {s : Set X} {b : X → EuclideanSpace ℝ (Fin n)} (hb : HolderOnWith K α b s) (i : Fin n) :
    HolderOnWith K α (fun x => b x i) s :=
  HolderOnWith.of_dist_le fun x hx y hy =>
    (PiLp.dist_apply_le (b x) (b y) i).trans (hb.dist_le hx hy)

/-- **`C¹` functions are bounded Hölder on balls.** If `f` is `C¹` on an open set `U` containing
the closed ball `B̄_R(x₀)`, then `f` is bounded and `α`-Hölder on `B_R(x₀)` for every `α ≤ 1`. -/
theorem isBddHolderOn_ball_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hRU : closedBall x₀ R ⊆ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 1 f U) {α : ℝ≥0} (hα : α ≤ 1) :
    IsBddHolderOn α (ball x₀ R) f := by
  have hK : IsCompact (closedBall x₀ R) := isCompact_closedBall x₀ R
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hRU)
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hRU)
  have hdiff : ∀ x ∈ closedBall x₀ R, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn (by norm_num) x (hRU hx)).differentiableAt (hU.mem_nhds (hRU hx))
  have hLip : LipschitzOnWith L.toNNReal f (closedBall x₀ R) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le hdiff (fun x hx => by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
      exact (hL x hx).trans (le_max_left _ _)) (convex_closedBall x₀ R)
  have hH := hLip.holderOnWith_of_norm_le (M := A.toNNReal) (fun x hx => by
    rw [Real.coe_toNNReal']
    exact (hA x hx).trans (le_max_left _ _)) hα
  exact IsBddHolderOn.of_bound (A := A) (fun x hx => by
    rw [← Real.norm_eq_abs]; exact hA x (ball_subset_closedBall hx))
    (hH.mono ball_subset_closedBall)

end ReactionDiffusionLib.LamLou.Internal.InteriorRegularity
