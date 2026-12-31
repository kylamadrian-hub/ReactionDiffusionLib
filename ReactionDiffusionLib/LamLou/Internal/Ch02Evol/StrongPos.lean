/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolOp
public import ReactionDiffusionLib.LamLou.Huska06.Huska_L3_2_pos

/-!
# Strong positivity of the evolution operator (internal)

A class solution `u ∈ IsEvolSol Ω a b p c p0 0 T` with `u(·, 0) ≥ 0`, `u(·, 0) ≢ 0` on `Ω̄` is
strictly positive on `Ω̄ × (0, T]` (`IsEvolSol.pos`), under the hypotheses of
`huska_lem_3_2_pos` (smooth connected domain, uniform obliqueness with a modulus of continuity
of `p`, `p⁰`, `0 ≤ p⁰ ≤ Λ p · n`, bounded measurable coefficients). Consequently the evolution
operator is strongly positive on the initial values (`evolLin_pos`).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open scoped RealInnerProductSpace

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- A function continuous on `Ω̄` and not identically zero on `Ω̄` is nonzero somewhere in
`Ω`. -/
theorem exists_mem_ne_zero {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f (closure Ω))
    (h : ∃ x ∈ closure Ω, f x ≠ 0) : ∃ x ∈ Ω, f x ≠ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨x, hx, hfx⟩ := h
  exact hfx ((show EqOn f (fun _ => 0) Ω from hne).of_subset_closure hf continuousOn_const
    subset_closure subset_rfl hx)

/-- **Strong positivity of class solutions** (via `huska_lem_3_2_pos`). -/
theorem IsEvolSol.pos (hΩ : IsSmoothConnectedDomain Ω) {T lam0 Λ κ : ℝ} (hT : 0 < T)
    (hlam0 : 0 < lam0)
    (hκ : 0 < κ) (ω : ℝ → ℝ) (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (hell : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (hbd : ∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ)
    (ham : ∀ i j, AEStronglyMeasurable (fun X => a X i j) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hbm : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hcm : AEStronglyMeasurable c (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hobl : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
      κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
        0 ≤ p0 X ∧ p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1))
    (hmod : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, ∀ Y ∈ frontier Ω ×ˢ Ioc 0 T,
      ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y))
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsEvolSol Ω a b p c p0 0 T u)
    (h0 : ∀ x ∈ closure Ω, 0 ≤ u (x, 0)) (h0ne : ∃ x ∈ closure Ω, u (x, 0) ≠ 0) :
    ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < u (x, t) := by
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  have hsub : LamLou.IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) p p0
      (fun _ => 0) u :=
    ⟨hu.cont.mono (prod_mono subset_rfl Ioc_subset_Icc_self), Du, hDc, hDd,
      fun X hX => (hBc X hX).le⟩
  have hsup : LamLou.IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) p p0
      (fun _ => 0) u :=
    ⟨hu.cont.mono (prod_mono subset_rfl Ioc_subset_Icc_self), Du, hDc, hDd,
      fun X hX => (hBc X hX).ge⟩
  have hc0 : ContinuousOn (fun x => u (x, 0)) (closure Ω) :=
    hu.cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx =>
      ⟨hx, le_rfl, hT.le⟩
  exact LamLou.huska_lem_3_2_pos hΩ T lam0 Λ κ hlam0 hκ ω hω a b p c p0 hell hbd ham hbm hcm
    hobl hmod u hu.cont hu.strong hsub hsup (fun x hx => h0 x (subset_closure hx))
    (exists_mem_ne_zero hc0 h0ne)

/-- **Strong positivity of the evolution operator on initial values.** -/
theorem evolLin_pos {lam Λ' k : ℝ} (H : EvolHyp Ω lam Λ' k a b p c p0)
    (hΩ : IsSmoothConnectedDomain Ω) {T lam0 Λ κ : ℝ} (hT : 0 < T) (hlam0 : 0 < lam0)
    (hκ : 0 < κ) (ω : ℝ → ℝ) (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (hell : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (hbd : ∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ)
    (ham : ∀ i j, AEStronglyMeasurable (fun X => a X i j) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hbm : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hcm : AEStronglyMeasurable c (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hobl : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
      κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
        0 ≤ p0 X ∧ p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1))
    (hmod : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, ∀ Y ∈ frontier Ω ×ˢ Ioc 0 T,
      ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y))
    (u₀ : initSet Ω a b p c p0 0 T) (h0 : ∀ x, 0 ≤ (u₀ : C(closure Ω, ℝ)) x)
    (h0ne : ∃ x, (u₀ : C(closure Ω, ℝ)) x ≠ 0) (x : closure Ω) :
    0 < evolLin H hT.le u₀ x := by
  obtain ⟨u, hu, hu0⟩ := u₀.2
  rw [evolLin_apply H hT.le u₀ hu hu0]
  obtain ⟨y, hy⟩ := h0ne
  refine hu.pos hΩ hT hlam0 hκ ω hω hell hbd ham hbm hcm hobl hmod
    (fun z hz => by rw [hu0 ⟨z, hz⟩]; exact h0 _) ⟨y, y.2, by rw [hu0 y]; exact hy⟩ x x.2 T
    ⟨hT, le_rfl⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end
