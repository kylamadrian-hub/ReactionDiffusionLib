/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.NearBoundary.Hyps
public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Transport
public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Helpers
public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Composition

/-!
# The interior estimate on a ball

Let `ball p (2r) ⊆ Ω`. Lemma 6.29 with an empty flat portion, applied (in the shifted form
`lemma629_shift`) to `B = ball p (2r)` and the restriction of the data, gives the weighted
interior estimate with weight `d_x = dist (x, ∂B)`; on `ball p r` this weight is at least `r`,
whence `|Du|, |D²u| ≤ C (M₀ + Mφ + Mf)` and `[D²u]_{α; ball p r} ≤ C (M₀ + Mφ + Mf)`
(`exists_ball_estimate`). This is `Thm630.exists_interior_estimate` on a ball.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.NearBoundary

open Set Metric Filter Topology TauCeti.PDE ReactionDiffusionLib.ObliqueProblem.Thm630
open scoped NNReal

variable {m : ℕ} {α : ℝ≥0} {Ω T : Set (EuclideanSpace ℝ (Fin (m + 1)))}

local notation "Eₘ" => EuclideanSpace ℝ (Fin (m + 1))

/-- On `ball p r`, the distance to the boundary of `ball p (2r)` is at least `r`. -/
theorem le_infDist_frontier_ball {p x : Eₘ} {r : ℝ} (hr : 0 < r) (hx : x ∈ ball p r) :
    r ≤ infDist x (frontier (ball p (2 * r))) := by
  rw [frontier_ball p (by positivity : (2 * r) ≠ 0),
    le_infDist (NormedSpace.sphere_nonempty.2 (by positivity))]
  intro y hy
  rw [mem_sphere] at hy
  rw [mem_ball] at hx
  linarith [dist_triangle y x p, dist_comm x y]

/-- **The interior estimate on a ball.** If `ball p (2r) ⊆ Ω`, then under the hypotheses
`NearBoundary.Hyps`, `|Du|, |D²u| ≤ C (M₀ + Mφ + Mf)` on `ball p r ∩ Ω` and `D²u` is `α`-Hölder
there with constant `C (M₀ + Mφ + Mf)`, where `C` depends only on `m, α, λ, M_coeff, r`. -/
theorem exists_ball_estimate (h629 : Lemma629) (hα : 0 < α) (hα1 : α < 1) {p : Eₘ} {r : ℝ}
    (hr : 0 < r) (hball : ball p (2 * r) ⊆ Ω) {lam Lam M_coeff κ : ℝ} (hlam : 0 < lam)
    (hM : 0 ≤ M_coeff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : Eₘ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {b β : Eₘ → Eₘ} {c γ u φ : Eₘ → ℝ}
        {Du : Eₘ → Eₘ →L[ℝ] ℝ} {M₀ Mφ Mf : ℝ},
        Hyps Ω T α lam Lam M_coeff κ a b β c γ u φ Du M₀ Mφ Mf →
        (∀ x ∈ ball p r ∩ Ω, ‖fderiv ℝ u x‖ ≤ C * (M₀ + Mφ + Mf) ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + Mφ + Mf)) ∧
        HolderOnWith (C * (M₀ + Mφ + Mf)).toNNReal α (iteratedFDeriv ℝ 2 u) (ball p r ∩ Ω) := by
  set B : Set Eₘ := ball p (2 * r) with hB
  set v : Eₘ := p - (2 * r) • EuclideanSpace.single 0 1 with hv
  obtain ⟨C, hC, hest⟩ := lemma629_shift h629 hα hα1 (lam := lam) (Lam := M_coeff)
    (κ := 1) (d := diam B) hlam hM one_pos v
  refine ⟨(r⁻¹ + 1) ^ 3 * C, by positivity, ?_⟩
  intro a b β c γ u φ Du M₀ Mφ Mf H
  have hBv : B ⊆ {x : Eₘ | v 0 < x 0} := fun z hz ↦ by
    have h1 : |z 0 - p 0| ≤ dist z p := by
      rw [dist_eq_norm, ← PiLp.sub_apply]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - p) 0
    have h2 : dist z p < 2 * r := hz
    have h3 : v 0 = p 0 - 2 * r := by simp [hv]
    change v 0 < z 0
    rw [h3]
    linarith [neg_abs_le (z 0 - p 0)]
  have hsub : B ∪ shiftFlat m v '' ∅ = B := by rw [image_empty, union_empty]
  have hBΩT : B ⊆ Ω ∪ T := hball.trans subset_union_left
  have hEll := (uniformlyEllipticOn_iff.1 H.hell).2.2
  have key := @hest B ∅ a b c u (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) Du M₀ 0 Mf isOpen_ball
    isBounded_ball rfl hBv isOpen_empty (by simp)
    (fun x hx ξ ↦ by have := (hEll (hball hx)).1 ξ; rwa [toQuadraticForm'_eq_sum] at this)
    (fun i j ↦ ⟨fun x hx ↦ (H.ha i j).1 x (hball hx), (H.ha i j).2.mono hball⟩)
    (fun i ↦ components_of_norm_holder (fun x hx ↦ H.hb.1 x (hball hx)) (H.hb.2.mono hball) i)
    ⟨fun x hx ↦ H.hc.1 x (hball hx), H.hc.2.mono hball⟩ contDiffOn_empty
    (fun i ↦ ⟨fun x' hx' ↦ hx'.elim, fun j ↦ ⟨fun x' hx' ↦ hx'.elim, fun x' hx' ↦ hx'.elim⟩⟩)
    contDiffOn_empty (fun x' hx' ↦ hx'.elim)
    (fun j ↦ ⟨fun x' hx' ↦ hx'.elim, fun x' hx' ↦ hx'.elim⟩) (fun x' hx' ↦ hx'.elim)
    H.hM₀ le_rfl H.hMf (by rw [hsub]; exact H.hu2.continuousOn.mono hball) (H.hu2.mono hball)
    (fun K hK hKc ↦ by
      rw [hsub] at hK
      obtain ⟨Ku, h⟩ := H.huh K (hK.trans hBΩT) hKc
      exact ⟨Ku, h.mono fun x hx ↦ ⟨hx.1, hball hx.2⟩⟩)
    (by rw [hsub]; exact H.hDuc.mono hBΩT) (H.hDu.mono hball)
    (fun x hx ↦ H.hu0 x (hball hx)) contDiffOn_empty (fun x' hx' ↦ hx'.elim)
    (fun j ↦ ⟨fun x' hx' ↦ hx'.elim, fun x' hx' ↦ hx'.elim⟩) (fun x' hx' ↦ hx'.elim)
    (fun x hx ↦ H.hf0 x (hball hx)) (H.hfh.mono hball)
  have hfd : ∀ z, flatDist B ∅ v z = infDist z (frontier B) := fun z ↦ by
    simp [flatDist]
  have hQ0 : 0 ≤ M₀ + Mφ + Mf := by have := H.hM₀; have := H.hMφ; have := H.hMf; positivity
  have hQ : C * (M₀ + 0 + Mf) ≤ C * (M₀ + Mφ + Mf) :=
    mul_le_mul_of_nonneg_left (by linarith [H.hMφ]) hC.le
  have hfin : ∀ X : ℝ, X ≤ (r⁻¹ + 1) ^ 3 * (C * (M₀ + 0 + Mf)) →
      X ≤ (r⁻¹ + 1) ^ 3 * C * (M₀ + Mφ + Mf) := fun X hX ↦ by
    refine hX.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hQ (by positivity)
  have hδ : ∀ x ∈ ball p r ∩ Ω, x ∈ B ∧ r ≤ flatDist B ∅ v x := fun x hx ↦
    ⟨ball_subset_ball (by linarith) hx.1, by rw [hfd]; exact le_infDist_frontier_ball hr hx.1⟩
  refine ⟨fun x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · obtain ⟨hxB, hxδ⟩ := hδ x hx
    obtain ⟨k1, k2, -⟩ := key x hxB
    exact ⟨hfin _ (le_of_rpow_mul_le hr hxδ zero_le_one (by norm_num) (norm_nonneg _)
        (by rwa [Real.rpow_one])), hfin _ (le_of_rpow_mul_le hr hxδ zero_le_two (by norm_num)
        (norm_nonneg _) (by rwa [Real.rpow_two]))⟩
  · obtain ⟨hxB, hxδ⟩ := hδ x hx
    obtain ⟨hyB, hyδ⟩ := hδ y hy
    have h := le_of_rpow_mul_le hr (le_min hxδ hyδ) (by positivity)
      (by linarith [show (α : ℝ) < 1 from hα1]) (norm_nonneg _) ((key x hxB).2.2 y hyB)
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    refine h.trans ?_
    calc (r⁻¹ + 1) ^ 3 * (C * (M₀ + 0 + Mf) * dist x y ^ (α : ℝ))
        ≤ (r⁻¹ + 1) ^ 3 * (C * (M₀ + Mφ + Mf) * dist x y ^ (α : ℝ)) := by gcongr
      _ = (r⁻¹ + 1) ^ 3 * C * (M₀ + Mφ + Mf) * dist x y ^ (α : ℝ) := by ring

end ReactionDiffusionLib.ObliqueProblem.NearBoundary
