/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Statement
public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.C1Space
public import ReactionDiffusionLib.ObliqueProblem.Internal.ChartPullback.C1Alpha
import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Entries
import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Helpers

/-!
# The a priori estimate `‖u‖_{2,α} ≤ C (|L u|_{0,α} + |N u|_{1,α;∂Ω})`

Gilbarg–Trudinger, proof of Theorem 6.31 (p. 129), estimate (6.81): for `u ∈ C^{2,α}(Ω̄)`,
`‖u‖_{𝔅₁} ≤ C ‖(L u, N u)‖_{𝔅₂}`, from the global estimate (6.77) (Theorem 6.30, the hypothesis
`h630`) and a bound `sup |u| ≤ C₀ (sup |L u| + sup_{∂Ω} |N u|)`, which is a hypothesis here (it
is supplied by a maximum principle along each path of operators). The constant depends only on
`n, α, Ω, λ, Λ, κ, C₀`, so it is uniform along a path whose coefficients satisfy common bounds.
The boundary norm is the quotient norm of `C^{1,α}(Ω̄) ⧸ {φ = 0 on ∂Ω}` (GT p. 94: the infimum
over extensions).

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Thm631.norm_le_of_entries`: the norm of
  `ObliqueC2AlphaSpace` is bounded by bounds on the coordinate entries of `u, Du, D²u, [D²u]_α`.
* `ReactionDiffusionLib.ObliqueProblem.Thm631.exists_norm_le_of_thm_6_30`: the estimate.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm631

open Set TauCeti TauCeti.PDE
open scoped NNReal InnerProductSpace

variable {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {γX : EuclideanSpace ℝ (Fin n) → ℝ} {βX : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

/-- Hölder bounds on the entries of a field of bilinear maps give a Hölder bound on the field. -/
private lemma dist_le_sum_entries (A B : Eₙ →L[ℝ] Eₙ →L[ℝ] ℝ) :
    dist A B ≤ ∑ k, ∑ l, |A (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) -
      B (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)| := by
  rw [dist_eq_norm]
  exact (Thm630.norm_le_sum_abs_apply_single_single _).trans (le_of_eq (by simp))

/-- **Norm from entry bounds.** If `|u| ≤ B` on `Ω̄` and the entries `Dᵢ u`, `Dᵢⱼ u` are bounded
by `B` and `α`-Hölder with constant `B` in `Ω`, then `‖u‖ ≤ (2 n² + n + 1) B`. -/
theorem norm_le_of_entries {hU : IsOpen Ω} (u : ObliqueC2AlphaSpace α hU γX βX) {B : ℝ}
    (hB : 0 ≤ B) (h0 : ∀ x ∈ closure Ω, |u.toFun x| ≤ B)
    (h1 : ∀ i, ∀ x ∈ Ω, |fderiv ℝ u.toFun x (EuclideanSpace.single i 1)| ≤ B)
    (h2 : ∀ i j, (∀ x ∈ Ω, |iteratedFDeriv ℝ 2 u.toFun x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ B) ∧
      HolderOnWith B.toNNReal α (fun x ↦ iteratedFDeriv ℝ 2 u.toFun x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) Ω) :
    ‖u‖ ≤ (2 * (n : ℝ) ^ 2 + n + 1) * B := by
  have hentry : ∀ x (hx : x ∈ Ω), ∀ i j, u.hess ⟨x, hx⟩ (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = iteratedFDeriv ℝ 2 u.toFun x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := fun x hx i j ↦ by
    rw [iteratedFDeriv_two_apply, ← u.fderiv_fderiv_eq hx]
    simp
  have hsum : ∀ c : ℝ, ∑ _k : Fin n, ∑ _l : Fin n, c = (n : ℝ) ^ 2 * c := fun c ↦ by
    simp; ring
  rw [ObliqueC2AlphaSpace.norm_eq_max]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine max_le ?_ (max_le ?_ ?_)
  · refine ((BoundedContinuousFunction.norm_le hB).2 fun x ↦ ?_).trans (by nlinarith)
    rw [Real.norm_eq_abs, ← u.toFun_apply x.2]
    exact h0 x.1 x.2
  · have hΩb : ∀ x ∈ Ω, ‖u.gradExt x‖ ≤ n * B := fun x hx ↦ by
      rw [u.gradExt_apply (subset_closure hx), ← u.gradExt_apply (subset_closure hx),
        ← u.fderiv_eq hx]
      refine (Thm630.norm_le_sum_norm_apply_single _).trans ?_
      calc ∑ k, ‖fderiv ℝ u.toFun x (EuclideanSpace.single k 1)‖ ≤ ∑ _k : Fin n, B :=
            Finset.sum_le_sum fun k _ ↦ by rw [Real.norm_eq_abs]; exact h1 k x hx
        _ = n * B := by simp
    refine ((BoundedContinuousFunction.norm_le (C := n * B) (by positivity)).2
      fun x ↦ ?_).trans (by nlinarith)
    rw [← u.gradExt_apply x.2]
    exact le_on_closure hΩb (continuous_norm.comp_continuousOn u.continuousOn_gradExt)
      continuousOn_const x.2
  · have hK : HolderWith ((n : ℝ) ^ 2 * B).toNNReal α u.hess := by
      rw [← holderOnWith_univ]
      refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
      refine (dist_le_sum_entries _ _).trans ?_
      rw [Real.coe_toNNReal _ (by positivity), ← hsum, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [hentry x.1 x.2, hentry y.1 y.2, ← Real.dist_eq]
      have h := ((h2 k l).2.dist_le x.2 y.2)
      rw [Real.coe_toNNReal _ hB] at h
      exact h
    refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := (n : ℝ) ^ 2 * B)
      (by positivity) (fun x ↦ ?_) hK).trans ?_
    · refine (Thm630.norm_le_sum_abs_apply_single_single _).trans ?_
      rw [← hsum]
      exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ by
        rw [hentry x.1 x.2]; exact (h2 k l).1 x.1 x.2
    · rw [Real.coe_toNNReal _ (by positivity)]
      nlinarith

/-- **GT (6.81): the uniform estimate.** Given `λ > 0`, `Λ ≥ 0`, `κ > 0` and `C₀ ≥ 0` there is
`C > 0` such that the following holds. Let `L` satisfy (6.2) with `λ`, with `|aⁱʲ|, ‖b‖, |c| ≤ Λ`
and `α`-Hölder constant `Λ` in `Ω`; let `β, γ ∈ C^{1,α}` with bound `Λ`, `β, γ` continuous on
`Ω̄`, and `|β · ν| ≥ κ` on `∂Ω`. If `u ∈ C^{2,α}(Ω̄)`, `g = L u` in `Ω`, `ψ = γ u + β · Du` on
`∂Ω`, and `sup |u| ≤ C₀ (sup |L u| + sup_{∂Ω} |N u|)`, then
`‖u‖ ≤ C (‖g‖_{0,α} + ‖[ψ]‖_{C^{1,α}(∂Ω)})`. -/
theorem exists_norm_le_of_thm_6_30 (h630 : Statement630) {hn : 0 < n} (hα : 0 < α)
    (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α) {lam Lam κ C₀ : ℝ} (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Eₙ → Matrix (Fin n) (Fin n) ℝ} {b β : Eₙ → Eₙ} {c γ : Eₙ → ℝ}
      (u : ObliqueC2AlphaSpace α hΩ.isOpen γX βX) (g : HolderSpace α Ω ℝ)
      (ψ : C1AlphaSpace α Ω),
      (∀ x ∈ Ω, ∀ ξ : Eₙ, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ a x i j) Ω) →
      ((∀ x ∈ Ω, ‖b x‖ ≤ Lam) ∧ HolderOnWith Lam.toNNReal α b Ω) →
      ((∀ x ∈ Ω, |c x| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α c Ω) →
      ContinuousOn β (closure Ω) → C1AlphaBoundOn α Lam β Ω →
      ContinuousOn γ (closure Ω) → C1AlphaBoundOn α Lam γ Ω →
      (∀ z ∈ frontier Ω, κ ≤ |⟪β z, -inwardUnitNormal Ω z⟫_ℝ|) →
      (∀ x : Ω, g x = nonDivergenceOp a b c u.toFun x) →
      (∀ z ∈ frontier Ω, ψ.toFun z = γ z * u.toFun z + u.gradExt z (β z)) →
      (∀ F Φ : ℝ, 0 ≤ F → 0 ≤ Φ → (∀ x : Ω, |g x| ≤ F) →
        (∀ z ∈ frontier Ω, |ψ.toFun z| ≤ Φ) → ∀ x ∈ closure Ω, |u.toFun x| ≤ C₀ * (F + Φ)) →
      ‖u‖ ≤ C * (‖g‖ + ‖(Submodule.Quotient.mk ψ : C1AlphaSpace α Ω ⧸ boundaryZero α Ω)‖) := by
  obtain ⟨C₁, hC₁, h1⟩ := h630 hn hα hα1 hΩ hlam hLam hκ
  set D : ℝ := 2 * (n : ℝ) ^ 2 + n + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D * (C₁ * (C₀ + 2) + C₀ + 1), by positivity, ?_⟩
  intro a b β c γ u g ψ hell ha hb hc hβc hβ hγc hγ hobl hg hψ hsup
  set Q : ℝ := ‖(Submodule.Quotient.mk ψ : C1AlphaSpace α Ω ⧸ boundaryZero α Ω)‖
  have hΩo := hΩ.isOpen
  -- reduce to a bound with an arbitrary representative `ψ'` of the boundary datum
  suffices H : ∀ ψ' : C1AlphaSpace α Ω,
      (Submodule.Quotient.mk ψ' : C1AlphaSpace α Ω ⧸ boundaryZero α Ω) =
        Submodule.Quotient.mk ψ →
      ‖u‖ ≤ D * (C₁ * (C₀ + 2) + C₀ + 1) * (‖g‖ + ‖ψ'‖) by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hK : 0 < D * (C₁ * (C₀ + 2) + C₀ + 1) := by positivity
    obtain ⟨ψ', hψ', hlt⟩ := Submodule.Quotient.norm_mk_lt
      (Submodule.Quotient.mk ψ : C1AlphaSpace α Ω ⧸ boundaryZero α Ω)
      (div_pos hε hK)
    have := H ψ' hψ'
    calc ‖u‖ ≤ D * (C₁ * (C₀ + 2) + C₀ + 1) * (‖g‖ + ‖ψ'‖) := this
      _ < D * (C₁ * (C₀ + 2) + C₀ + 1) * (‖g‖ + (Q + ε / (D * (C₁ * (C₀ + 2) + C₀ + 1)))) := by
          gcongr
      _ = D * (C₁ * (C₀ + 2) + C₀ + 1) * (‖g‖ + Q) + ε := by field_simp; ring
  intro ψ' hψ'
  have hbd : ∀ z ∈ frontier Ω, ψ'.toFun z = γ z * u.toFun z + u.gradExt z (β z) :=
    fun z hz ↦ ((mk_eq_mk_iff.1 hψ') z hz).trans (hψ z hz)
  set F : ℝ := ‖g‖
  set P : ℝ := ‖ψ'‖
  have hF0 : 0 ≤ F := norm_nonneg _
  have hP0 : 0 ≤ P := norm_nonneg _
  -- the sup bound
  have hu0 : ∀ x ∈ closure Ω, |u.toFun x| ≤ C₀ * (F + P) :=
    hsup F P hF0 hP0 (fun x ↦ by rw [← Real.norm_eq_abs]; exact g.norm_apply_le x)
      (fun z hz ↦ by
        rw [hψ z hz, ← hbd z hz]; exact ψ'.abs_le_norm (frontier_subset_closure hz))
  -- the global Schauder estimate (6.77)
  have hLu : ∀ x (hx : x ∈ Ω), nonDivergenceOp a b c u.toFun x = g ⟨x, hx⟩ := fun x hx ↦
    (hg ⟨x, hx⟩).symm
  have hφd : ∀ j, (∀ x ∈ Ω, |fderiv ℝ ψ'.toFun x (EuclideanSpace.single j 1)| ≤ P) ∧
      HolderOnWith P.toNNReal α (fun x ↦ fderiv ℝ ψ'.toFun x (EuclideanSpace.single j 1)) Ω :=
    fun j ↦ ⟨fun x hx ↦ (Thm630.abs_apply_single_le_norm _ j).trans
        (ψ'.norm_fderiv_le_norm hx),
      HolderOnWith.of_dist_le fun x hx y hy ↦ by
        rw [Real.coe_toNNReal _ hP0, Real.dist_eq, ← sub_apply]
        refine (Thm630.abs_apply_single_le_norm _ j).trans ?_
        rw [← dist_eq_norm]
        exact ψ'.holderOnWith_fderiv.dist_le hx hy⟩
  have hβ' := Thm630.components_of_c1AlphaBoundOn hΩo hLam hβ
  have hγ' := Thm630.scalar_of_c1AlphaBoundOn hLam hγ
  obtain ⟨hD1, hD2⟩ := h1 hell ha (fun i ↦ Thm630.components_of_norm_holder hb.1 hb.2 i) hc
    hβc hβ.1 hβ' hγc hγ.1 hγ'.1 hγ'.2 hobl (by positivity) hP0 hF0 u.continuousOn_toFun
    u.contDiffOn_two ⟨_, u.holderOnWith_iteratedFDeriv_two⟩ u.continuousOn_gradExt
    u.eqOn_gradExt_fderiv (fun x hx ↦ hu0 x (subset_closure hx)) ψ'.continuousOn_toFun
    (ψ'.contDiffOn_one hΩo) (fun x hx ↦ ψ'.abs_le_norm (subset_closure hx)) hφd
    (fun z hz ↦ (hbd z hz).symm)
    (fun x hx ↦ by rw [hLu x hx, ← Real.norm_eq_abs]; exact g.norm_apply_le _)
    (HolderOnWith.of_dist_le fun x hx y hy ↦ by
      rw [hLu x hx, hLu y hy, Real.coe_toNNReal _ hF0]
      exact (HolderWith.dist_le (g.holderWith_nnnorm) ⟨x, hx⟩ ⟨y, hy⟩))
  -- assemble
  set B : ℝ := C₁ * (C₀ * (F + P) + P + F) + C₀ * (F + P)
  have hB0 : 0 ≤ B := by positivity
  have hB : ‖u‖ ≤ D * B := norm_le_of_entries u hB0
    (fun x hx ↦ (hu0 x hx).trans (le_add_of_nonneg_left (by positivity)))
    (fun i x hx ↦ (hD1 i x hx).trans (le_add_of_nonneg_right (by positivity)))
    (fun i j ↦ ⟨fun x hx ↦ ((hD2 i j).1 x hx).trans (le_add_of_nonneg_right (by positivity)),
      (hD2 i j).2.mono_const (Real.toNNReal_le_toNNReal
        (le_add_of_nonneg_right (by positivity)))⟩)
  refine hB.trans ?_
  have : B ≤ (C₁ * (C₀ + 2) + C₀ + 1) * (F + P) := by
    simp only [B]; nlinarith [mul_nonneg hC₁.le hF0, mul_nonneg hC₁.le hP0]
  calc D * B ≤ D * ((C₁ * (C₀ + 2) + C₀ + 1) * (F + P)) := by gcongr
    _ = _ := by ring

end ReactionDiffusionLib.ObliqueProblem.Thm631
