/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.HalfSpaceGeometry
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Topology.MetricSpace.Holder

/-!
# Extensions used to remove the right-hand side near a flat boundary

Two extension devices on `ℝ^{m+1}`, written with the half-space `{x | 0 < x 0}` of `TauCeti.PDE`.

* A bounded `α`-Hölder function on the unit half-ball `B₁ ∩ {x 0 > 0}` extends to a bounded
  `α`-Hölder function on the whole half-space, with the same sup bound and twice the Hölder
  constant (`exists_holder_extension_halfSpace`). The extension is the continuous extension to
  the closed half-ball composed with the radial retraction onto the closed unit ball.
* The odd extension `oddExt u` across `{x 0 = 0}` of a function `u` that vanishes there is
  Lipschitz on the whole space with the Lipschitz constant of `u` on the closed half-space
  (`lipschitzWith_oddExt`), and it is odd under the reflection (`oddExt_reflectZero`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.DirichletRemoval

open Set Metric Filter Topology TauCeti.PDE
open scoped NNReal ENNReal

variable {m : ℕ}

/-- The open unit half-ball `B₁(0) ∩ {x 0 > 0}` in `ℝ^{m+1}`. -/
def halfBallZero (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  ball 0 1 ∩ HalfSpace m

theorem mem_halfBallZero {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ halfBallZero m ↔ x ∈ ball 0 1 ∧ 0 < x 0 := by
  rw [halfBallZero, mem_inter_iff, mem_sdHalf]

theorem isOpen_halfBallZero (m : ℕ) : IsOpen (halfBallZero m) :=
  isOpen_ball.inter (isOpen_sdHalf m)

theorem halfBallZero_subset_halfSpace (m : ℕ) : halfBallZero m ⊆ HalfSpace m :=
  inter_subset_right

theorem halfBallZero_subset_ball (m : ℕ) : halfBallZero m ⊆ ball 0 1 :=
  inter_subset_left

/-- Every point of the closed unit ball in the open half-space is a limit of points of the open
half-ball. -/
theorem closedBall_inter_halfSpace_subset_closure (m : ℕ) :
    closedBall 0 1 ∩ HalfSpace m ⊆ closure (halfBallZero m) := by
  intro y ⟨hy1, hy0⟩
  have hy1' : ‖y‖ ≤ 1 := by simpa using hy1
  have hy0' : 0 < y 0 := mem_sdHalf.mp hy0
  have hlim : Tendsto (fun t : ℝ ↦ t • y) (𝓝[<] 1) (𝓝 y) := by
    have h : Tendsto (fun t : ℝ ↦ t • y) (𝓝 1) (𝓝 ((1 : ℝ) • y)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  have hpos : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds one_pos)
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht0 ht1
  have ht1' : t < 1 := ht1
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖y‖ ≤ t * 1 := by gcongr
      _ < 1 := by linarith
  · rw [mem_sdHalf, PiLp.smul_apply, smul_eq_mul]
    positivity

/-- **Hölder extension from the unit half-ball to the half-space.** A function bounded by `M` and
`α`-Hölder with constant `M` on `B₁(0) ∩ {x 0 > 0}` agrees there with a function bounded by `M`
and `α`-Hölder with constant `2 M` on `{x 0 > 0}` (`0 < α ≤ 1`). -/
theorem exists_holder_extension_halfSpace {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M : ℝ}
    (hf_bdd : ∀ x ∈ halfBallZero m, |f x| ≤ M)
    (hf_hol : HolderOnWith M.toNNReal α f (halfBallZero m)) :
    ∃ F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, EqOn F f (halfBallZero m) ∧
      (∀ x ∈ HalfSpace m, |F x| ≤ M) ∧ HolderOnWith (2 * M).toNNReal α F (HalfSpace m) := by
  classical
  set U := halfBallZero m
  set S := closure U
  -- Step 1: continuous extension to the closure, by density.
  let f₀ : S → ℝ := fun p ↦ f p
  let s : Set S := {p | (p : EuclideanSpace ℝ (Fin (m + 1))) ∈ U}
  have hf₀ : HolderOnWith M.toNNReal α f₀ s := fun p hp q hq ↦ hf_hol p hp q hq
  have hs : Dense s := by
    rw [Subtype.dense_iff]
    intro x hx
    refine closure_mono (fun y (hy : y ∈ U) ↦ ?_) hx
    exact ⟨⟨y, subset_closure hy⟩, hy, rfl⟩
  obtain ⟨g, hg_hol, hg_eq⟩ := hf₀.extend_of_dense hs
  let gbar : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ if h : x ∈ S then g ⟨x, h⟩ else 0
  have hgbar_hol : HolderOnWith M.toNNReal α gbar S := by
    intro x hx y hy
    simp only [gbar, hx, hy, ↓reduceDIte]
    exact hg_hol ⟨x, hx⟩ ⟨y, hy⟩
  have hgbar_eq : EqOn gbar f U := by
    intro x hx
    have hxS : x ∈ S := subset_closure hx
    simp only [gbar, hxS, ↓reduceDIte]
    exact (hg_eq (show (⟨x, subset_closure hx⟩ : S) ∈ s from hx)).symm
  have hgbar_bdd : ∀ x ∈ S, |gbar x| ≤ M := by
    have hcl : IsClosed (S ∩ gbar ⁻¹' Icc (-M) M) :=
      (hgbar_hol.continuousOn hα).preimage_isClosed_of_isClosed isClosed_closure isClosed_Icc
    have hsub : U ⊆ S ∩ gbar ⁻¹' Icc (-M) M := fun x hx ↦
      ⟨subset_closure hx, by rw [mem_preimage, hgbar_eq hx]; exact abs_le.mp (hf_bdd x hx)⟩
    intro x hx
    exact abs_le.mpr (closure_minimal hsub hcl hx).2
  -- Step 2: compose with the radial retraction onto the closed unit ball.
  let r : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    TauCeti.radialRetraction 1
  have hr_maps : MapsTo r (HalfSpace m) S := by
    intro x hx
    have hx0 : 0 < x 0 := mem_sdHalf.mp hx
    refine closedBall_inter_halfSpace_subset_closure m ⟨?_, ?_⟩
    · exact TauCeti.radialRetraction_mem_closedBall zero_le_one x
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr (fun h ↦ by simp [h] at hx0)
      rw [mem_sdHalf, show r x = TauCeti.radialRetraction 1 x from rfl,
        TauCeti.radialRetraction_def, PiLp.smul_apply, smul_eq_mul]
      exact mul_pos (lt_min one_pos (by positivity)) hx0
  have hr_hol : HolderOnWith 2 1 r (HalfSpace m) := by
    have := (TauCeti.lipschitzWith_radialRetraction (E := EuclideanSpace ℝ (Fin (m + 1)))
      zero_le_one).holderWith
    exact this.holderOnWith _
  have hcomp := hgbar_hol.comp hr_hol hr_maps
  rw [mul_one] at hcomp
  refine ⟨gbar ∘ r, fun x hx ↦ ?_, fun x hx ↦ hgbar_bdd _ (hr_maps hx), ?_⟩
  · have hxn : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp (halfBallZero_subset_ball m hx)).le
    simp only [Function.comp_apply, r, TauCeti.radialRetraction_of_norm_le hxn]
    exact hgbar_eq hx
  · refine hcomp.mono_const ?_
    have h2 : (2 : ℝ≥0) ^ (α : ℝ) ≤ 2 := by
      calc (2 : ℝ≥0) ^ (α : ℝ) ≤ (2 : ℝ≥0) ^ (1 : ℝ) :=
            NNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hα1)
        _ = 2 := NNReal.rpow_one 2
    calc M.toNNReal * 2 ^ (α : ℝ) ≤ M.toNNReal * 2 := by gcongr
      _ = (2 * M).toNNReal := by
        rw [Real.toNNReal_mul (by norm_num), mul_comm]
        simp

/-- The odd extension of `u` across `{x 0 = 0}`: `u x` for `x 0 ≥ 0`, and `-u (x*)` otherwise,
where `x*` is the reflection of `x`. -/
def oddExt (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  if 0 ≤ x 0 then u x else -u (reflectZero m x)

theorem oddExt_of_nonneg (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : 0 ≤ x 0) : oddExt u x = u x := by
  simp [oddExt, hx]

theorem oddExt_of_neg (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x 0 < 0) :
    oddExt u x = -u (reflectZero m x) := by
  simp [oddExt, not_le.mpr hx]

/-- The odd extension is odd under the reflection, if `u` vanishes on `{x 0 = 0}`. -/
theorem oddExt_reflectZero {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h0 : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 = 0 → u x = 0)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : oddExt u (reflectZero m x) = -oddExt u x := by
  rcases lt_trichotomy (x 0) 0 with hx | hx | hx
  · rw [oddExt_of_nonneg _ (by rw [reflectZero_apply_zero]; linarith), oddExt_of_neg _ hx,
      neg_neg]
  · rw [reflectZero_eq_self_of_zero hx, oddExt_of_nonneg _ hx.ge, h0 x hx, neg_zero]
  · rw [oddExt_of_neg _ (by rw [reflectZero_apply_zero]; linarith), reflectZero_involutive,
      oddExt_of_nonneg _ hx.le]

theorem abs_oddExt_le {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M : ℝ}
    (hu : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), 0 ≤ x 0 → |u x| ≤ M)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : |oddExt u x| ≤ M := by
  by_cases hx : 0 ≤ x 0
  · rw [oddExt_of_nonneg _ hx]; exact hu x hx
  · rw [oddExt_of_neg _ (not_le.mp hx), abs_neg]
    exact hu _ (by rw [reflectZero_apply_zero]; linarith [not_le.mp hx])

/-- The key estimate across the hyperplane: for `x 0 ≥ 0 > y 0`. -/
private theorem dist_oddExt_le_of_nonneg_of_neg {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {N : ℝ≥0} (hu : LipschitzOnWith N u {x | 0 ≤ x 0})
    (h0 : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 = 0 → u x = 0)
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : 0 ≤ x 0) (hy : y 0 < 0) :
    dist (oddExt u x) (oddExt u y) ≤ N * dist x y := by
  rw [oddExt_of_nonneg _ hx, oddExt_of_neg _ hy]
  set t : ℝ := x 0 / (x 0 - y 0)
  have hden : 0 < x 0 - y 0 := by linarith
  have ht0 : 0 ≤ t := div_nonneg hx hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  set p := x + t • (y - x)
  have hp0 : p 0 = 0 := by
    simp only [p, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, t]
    field_simp
    ring
  have hxp : dist x p = t * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, show x - p = -(t • (y - x)) by simp [p],
      norm_neg, norm_smul, Real.norm_of_nonneg ht0, ← norm_neg (y - x), neg_sub]
  have hpy : dist p y = (1 - t) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, show p - y = (1 - t) • (x - y) by
      simp only [p, sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg (by linarith)]
  have hpx_mem : (0 : ℝ) ≤ p 0 := hp0.ge
  have hys : (0 : ℝ) ≤ (reflectZero m y) 0 := by rw [reflectZero_apply_zero]; linarith
  have h1 : dist (u x) (u p) ≤ N * dist x p := hu.dist_le_mul x hx p hpx_mem
  have h2 : dist (u (reflectZero m y)) (u p) ≤ N * dist y p := by
    have := hu.dist_le_mul _ hys p hpx_mem
    rwa [← reflectZero_eq_self_of_zero hp0, LinearIsometryEquiv.dist_map,
      reflectZero_eq_self_of_zero hp0] at this
  rw [h0 p hp0] at h1 h2
  rw [Real.dist_eq, sub_neg_eq_add]
  rw [Real.dist_eq, sub_zero] at h1 h2
  calc |u x + u (reflectZero m y)| ≤ |u x| + |u (reflectZero m y)| := abs_add_le _ _
    _ ≤ N * dist x p + N * dist y p := add_le_add h1 h2
    _ = N * dist x y := by rw [dist_comm y p, hxp, hpy]; ring

/-- **The odd extension is Lipschitz.** If `u` vanishes on `{x 0 = 0}` and is `N`-Lipschitz on
`{x 0 ≥ 0}`, then its odd extension is `N`-Lipschitz on the whole space. -/
theorem lipschitzWith_oddExt {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {N : ℝ≥0}
    (hu : LipschitzOnWith N u {x | 0 ≤ x 0})
    (h0 : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 = 0 → u x = 0) :
    LipschitzWith N (oddExt u) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  by_cases hx : 0 ≤ x 0 <;> by_cases hy : 0 ≤ y 0
  · rw [oddExt_of_nonneg _ hx, oddExt_of_nonneg _ hy]
    exact hu.dist_le_mul x hx y hy
  · exact dist_oddExt_le_of_nonneg_of_neg hu h0 hx (not_le.mp hy)
  · rw [dist_comm, dist_comm x]
    exact dist_oddExt_le_of_nonneg_of_neg hu h0 hy (not_le.mp hx)
  · rw [oddExt_of_neg _ (not_le.mp hx), oddExt_of_neg _ (not_le.mp hy), dist_neg_neg]
    have hx' : (0 : ℝ) ≤ (reflectZero m x) 0 := by
      rw [reflectZero_apply_zero]; linarith [not_le.mp hx]
    have hy' : (0 : ℝ) ≤ (reflectZero m y) 0 := by
      rw [reflectZero_apply_zero]; linarith [not_le.mp hy]
    simpa only [LinearIsometryEquiv.dist_map] using hu.dist_le_mul _ hx' _ hy'

end ReactionDiffusionLib.ObliqueProblem.DirichletRemoval
