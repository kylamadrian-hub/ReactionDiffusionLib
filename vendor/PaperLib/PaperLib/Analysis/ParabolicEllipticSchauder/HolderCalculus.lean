module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Hölder and Lipschitz Calculus Utilities

This module collects reusable Hölder and Lipschitz regularity lemmas on bounded and compact sets
used across the elliptic Neumann Schauder regularity proof (`ConormalChart`, `EvenReflection`,
`LocalGradientHolder`, `LocalSchauderLift`, and `NeumannRegularity`).

## Main declarations

* `TauCeti.PDE.holderOnWith_congr`, `TauCeti.PDE.scr_holderOnWith_comp_lipOnWith`,
  `TauCeti.PDE.holderOnWith_of_lipschitzOnWith`, `TauCeti.PDE.holderOnWith_of_norm_sub_le`,
  `TauCeti.PDE.holderOnWith_add`, `TauCeti.PDE.holderOnWith_neg`,
  `TauCeti.PDE.holderOnWith_clm_comp`, `TauCeti.PDE.holderOnWith_bilinear`: algebraic and
  compositional stability of `HolderOnWith`.
* `TauCeti.PDE.exists_lipschitzOnWith_of_contDiffOn_convex_isCompact`,
  `TauCeti.PDE.exists_lipschitzOnWith_of_contDiffOn_isCompact`: local and global Lipschitz bounds
  for $C^1$ maps on compact sets (without requiring convexity).
* `TauCeti.PDE.forall_pos_or_forall_neg_of_continuousOn_ne_zero`: sign constancy for nonvanishing
  continuous functions on preconnected sets.
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.PDE

section HolderCalculus

variable {X Y Z W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
/-- Pointwise congruence for `HolderOnWith`. -/
theorem holderOnWith_congr {C α : ℝ≥0} {f g : X → Y} {s : Set X}
    (hf : HolderOnWith C α f s) (hfg : ∀ x ∈ s, g x = f x) :
    HolderOnWith C α g s := by
  intro x hx y hy
  rw [hfg x hx, hfg y hy]
  exact hf x hx y hy

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z] in
/-- Composition of a Hölder map with a Lipschitz map is Hölder with the same exponent. -/
theorem scr_holderOnWith_comp_lipOnWith {Cf Lg α : ℝ≥0} {f : Y → Z} {g : X → Y}
    {s : Set X} {t : Set Y}
    (hf : HolderOnWith Cf α f t) (hg : LipschitzOnWith Lg g s) (hm : MapsTo g s t) :
    HolderOnWith (Cf * Lg ^ (α : ℝ)) α (f ∘ g) s := by
  intro x hx y hy
  have h1 := hf (g x) (hm hx) (g y) (hm hy)
  have h2 := hg hx hy
  have hα : (0 : ℝ) ≤ (α : ℝ) := α.coe_nonneg
  calc edist (f (g x)) (f (g y))
      ≤ Cf * edist (g x) (g y) ^ (α : ℝ) := h1
    _ ≤ Cf * (Lg * edist x y) ^ (α : ℝ) := by gcongr
    _ = Cf * ((Lg : ℝ≥0∞) ^ (α : ℝ) * edist x y ^ (α : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg (Lg : ℝ≥0∞) (edist x y) hα]
    _ = ((Cf * Lg ^ (α : ℝ) : ℝ≥0) : ℝ≥0∞) * edist x y ^ (α : ℝ) := by
        rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg Lg hα, mul_assoc]

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
/-- Norm-difference characterization of `HolderOnWith`. -/
theorem holderOnWith_of_norm_sub_le {C : ℝ} {α : ℝ≥0} {f : X → Y} {s : Set X}
    (hC : 0 ≤ C)
    (hf : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ (α : ℝ)) :
    HolderOnWith C.toNNReal α f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := x) (y := y)) α.coe_nonneg]
  change ENNReal.ofReal (dist (f x) (f y)) ≤
    ENNReal.ofReal C * ENNReal.ofReal (dist x y ^ (α : ℝ))
  rw [← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact hf x hx y hy

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
/-- A Lipschitz map on a bounded set is `α`-Hölder for every `α ≤ 1`. -/
theorem holderOnWith_of_lipschitzOnWith {L α : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : LipschitzOnWith L f s) (hs : Bornology.IsBounded s) (hα : α ≤ 1) :
    ∃ C : ℝ≥0, HolderOnWith C α f s := by
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hs
  set D₀ : ℝ := max D 1
  have hD₀ : 1 ≤ D₀ := le_max_right D 1
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le zero_lt_one hD₀
  have h1α : 0 ≤ (1 : ℝ) - α := sub_nonneg.mpr (by exact_mod_cast hα)
  have hC_nn : 0 ≤ (L : ℝ) * D₀ ^ ((1 : ℝ) - α) := by positivity
  refine ⟨((L : ℝ) * D₀ ^ ((1 : ℝ) - α)).toNNReal,
    holderOnWith_of_norm_sub_le hC_nn fun x hx y hy ↦ ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm]
  have hlip : dist (f x) (f y) ≤ L * dist x y := hf.dist_le_mul x hx y hy
  by_cases hxy : dist x y = 0
  · rw [hxy, mul_zero] at hlip
    exact hlip.trans (by positivity)
  · have hxy_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    have hxy_le : dist x y ≤ D₀ := (hD hx hy).trans (le_max_left D 1)
    have hsplit : dist x y = dist x y ^ ((1 : ℝ) - α) * dist x y ^ (α : ℝ) := by
      rw [← Real.rpow_add hxy_pos, sub_add_cancel, Real.rpow_one]
    calc dist (f x) (f y) ≤ L * dist x y := hlip
      _ = L * (dist x y ^ ((1 : ℝ) - α) * dist x y ^ (α : ℝ)) := by rw [← hsplit]
      _ ≤ L * (D₀ ^ ((1 : ℝ) - α) * dist x y ^ (α : ℝ)) := by gcongr
      _ = L * D₀ ^ ((1 : ℝ) - α) * dist x y ^ (α : ℝ) := by ring

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
/-- Sum of two `HolderOnWith` maps is `HolderOnWith`. -/
theorem holderOnWith_add {C₁ C₂ α : ℝ≥0} {f₁ f₂ : X → Y} {s : Set X}
    (h₁ : HolderOnWith C₁ α f₁ s) (h₂ : HolderOnWith C₂ α f₂ s) :
    HolderOnWith (C₁ + C₂) α (fun x ↦ f₁ x + f₂ x) s := by
  have hnn : ((C₁ : ℝ) + C₂).toNNReal = C₁ + C₂ := by
    ext
    simp
  rw [← hnn]
  refine holderOnWith_of_norm_sub_le (C := (C₁ : ℝ) + C₂) (by positivity) fun x hx y hy ↦ ?_
  have heq : (f₁ x + f₂ x) - (f₁ y + f₂ y) =
      (f₁ x - f₁ y) + (f₂ x - f₂ y) := by abel
  rw [heq]
  calc ‖(f₁ x - f₁ y) + (f₂ x - f₂ y)‖
      ≤ ‖f₁ x - f₁ y‖ + ‖f₂ x - f₂ y‖ := norm_add_le _ _
    _ ≤ C₁ * ‖x - y‖ ^ (α : ℝ) + C₂ * ‖x - y‖ ^ (α : ℝ) := by
        refine add_le_add ?_ ?_
        · simpa only [dist_eq_norm] using h₁.dist_le hx hy
        · simpa only [dist_eq_norm] using h₂.dist_le hx hy
    _ = ((C₁ : ℝ) + C₂) * ‖x - y‖ ^ (α : ℝ) := by ring

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
/-- Negation of a `HolderOnWith` map is `HolderOnWith`. -/
theorem holderOnWith_neg {C α : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith C α f s) :
    HolderOnWith C α (fun x ↦ -f x) s := by
  intro x hx y hy
  simpa only [edist_neg_neg] using hf x hx y hy

omit [NormedSpace ℝ X] in
/-- Post-composition of a `HolderOnWith` map with a continuous linear map is `HolderOnWith`. -/
theorem holderOnWith_clm_comp {C α : ℝ≥0} {f : X → Y} {s : Set X}
    (L : Y →L[ℝ] Z) (hf : HolderOnWith C α f s) :
    HolderOnWith (‖L‖₊ * C) α (fun x ↦ L (f x)) s := by
  have hnn : (‖L‖ * (C : ℝ)).toNNReal = ‖L‖₊ * C := by
    ext
    simp only [Real.coe_toNNReal', NNReal.coe_mul, coe_nnNorm, max_eq_left_iff]
    exact mul_nonneg (norm_nonneg _) C.2
  rw [← hnn]
  refine holderOnWith_of_norm_sub_le (mul_nonneg (norm_nonneg _) C.2) fun x hx y hy ↦ ?_
  rw [← map_sub]
  calc ‖L (f x - f y)‖ ≤ ‖L‖ * ‖f x - f y‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * ‖x - y‖ ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hf.dist_le hx hy)
          (norm_nonneg _)
    _ = ‖L‖ * C * ‖x - y‖ ^ (α : ℝ) := by ring

omit [NormedSpace ℝ X] in
/-- Continuous bilinear combination of two bounded `HolderOnWith` maps is `HolderOnWith`. -/
theorem holderOnWith_bilinear {C₁ C₂ α : ℝ≥0} {M₁ M₂ : ℝ} {f₁ : X → Y}
    {f₂ : X → Z} {s : Set X} (B : Y →L[ℝ] Z →L[ℝ] W)
    (h₁_bd : ∀ x ∈ s, ‖f₁ x‖ ≤ M₁) (h₁ : HolderOnWith C₁ α f₁ s)
    (h₂_bd : ∀ x ∈ s, ‖f₂ x‖ ≤ M₂) (h₂ : HolderOnWith C₂ α f₂ s) :
    ∃ C : ℝ≥0, HolderOnWith C α (fun x ↦ B (f₁ x) (f₂ x)) s := by
  set M₁' := max M₁ 0
  set M₂' := max M₂ 0
  have hC_nn : 0 ≤ ‖B‖ * (C₁ * M₂' + M₁' * C₂) := by positivity
  refine ⟨(‖B‖ * (C₁ * M₂' + M₁' * C₂)).toNNReal,
    holderOnWith_of_norm_sub_le hC_nn fun x hx y hy ↦ ?_⟩
  have hsplit : B (f₁ x) (f₂ x) - B (f₁ y) (f₂ y) =
      B (f₁ x - f₁ y) (f₂ x) + B (f₁ y) (f₂ x - f₂ y) := by
    simp only [map_sub, sub_apply]
    abel
  rw [hsplit]
  have h1 : ‖B (f₁ x - f₁ y) (f₂ x)‖ ≤
      ‖B‖ * (C₁ * M₂') * ‖x - y‖ ^ (α : ℝ) := by
    calc ‖B (f₁ x - f₁ y) (f₂ x)‖
        ≤ ‖B (f₁ x - f₁ y)‖ * ‖f₂ x‖ := (B (f₁ x - f₁ y)).le_opNorm _
      _ ≤ (‖B‖ * ‖f₁ x - f₁ y‖) * M₂' :=
          mul_le_mul (B.le_opNorm _) ((h₂_bd x hx).trans (le_max_left _ _))
            (norm_nonneg _) (by positivity)
      _ ≤ (‖B‖ * (C₁ * ‖x - y‖ ^ (α : ℝ))) * M₂' := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using h₁.dist_le hx hy)
              (norm_nonneg _)) (le_max_right _ _)
      _ = ‖B‖ * (C₁ * M₂') * ‖x - y‖ ^ (α : ℝ) := by ring
  have h2 : ‖B (f₁ y) (f₂ x - f₂ y)‖ ≤
      ‖B‖ * (M₁' * C₂) * ‖x - y‖ ^ (α : ℝ) := by
    calc ‖B (f₁ y) (f₂ x - f₂ y)‖
        ≤ ‖B (f₁ y)‖ * ‖f₂ x - f₂ y‖ := (B (f₁ y)).le_opNorm _
      _ ≤ (‖B‖ * M₁') * (C₂ * ‖x - y‖ ^ (α : ℝ)) :=
          mul_le_mul ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((h₁_bd y hy).trans (le_max_left _ _)) (norm_nonneg _)))
            (by simpa only [dist_eq_norm] using h₂.dist_le hx hy) (norm_nonneg _) (by positivity)
      _ = ‖B‖ * (M₁' * C₂) * ‖x - y‖ ^ (α : ℝ) := by ring
  calc ‖B (f₁ x - f₁ y) (f₂ x) + B (f₁ y) (f₂ x - f₂ y)‖
      ≤ ‖B (f₁ x - f₁ y) (f₂ x)‖ + ‖B (f₁ y) (f₂ x - f₂ y)‖ := norm_add_le _ _
    _ ≤ ‖B‖ * (C₁ * M₂') * ‖x - y‖ ^ (α : ℝ) +
        ‖B‖ * (M₁' * C₂) * ‖x - y‖ ^ (α : ℝ) := add_le_add h1 h2
    _ = ‖B‖ * (C₁ * M₂' + M₁' * C₂) * ‖x - y‖ ^ (α : ℝ) := by ring

/-- Every $C^1$ map on an open set is Lipschitz on every compact convex subset. -/
theorem exists_lipschitzOnWith_of_contDiffOn_convex_isCompact {f : X → Y} {u K : Set X}
    (hf : ContDiffOn ℝ 1 f u) (hu : IsOpen u) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKu : K ⊆ u) : ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  have hfd_cont : ContinuousOn (fderiv ℝ f) K :=
    (hf.continuousOn_fderiv_of_isOpen hu le_rfl).mono hKu
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hfd_cont
  set M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  refine ⟨M₀.toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal _ hM₀, dist_eq_norm, dist_eq_norm]
  exact hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ ((hf.differentiableOn one_ne_zero).differentiableAt (hu.mem_nhds (hKu hz))))
    (fun z hz ↦ (hM z hz).trans (le_max_left M 0)) hy hx

/-- Every $C^1$ map on an open set is Lipschitz on every compact subset (without convexity). -/
theorem exists_lipschitzOnWith_of_contDiffOn_isCompact [ProperSpace X] {f : X → Y} {u K : Set X}
    (hf : ContDiffOn ℝ 1 f u) (hu : IsOpen u) (hK : IsCompact K) (hKu : K ⊆ u) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, by simp [LipschitzOnWith]⟩
  have hloc : ∀ x : K, ∃ r : ℝ, 0 < r ∧ closedBall x.1 (2 * r) ⊆ u ∧
      ∃ Lx : ℝ≥0, LipschitzOnWith Lx f (closedBall x.1 (2 * r)) := fun x ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu x.1 (hKu x.2)
    have hsub : closedBall x.1 (2 * (ε / 3)) ⊆ u := fun y hy ↦ by
      rw [mem_closedBall] at hy
      exact hball (mem_ball.mpr (by linarith))
    obtain ⟨Lx, hLx⟩ := exists_lipschitzOnWith_of_contDiffOn_convex_isCompact hf hu
      (isCompact_closedBall x.1 _) (convex_closedBall x.1 _) hsub
    exact ⟨ε / 3, by linarith, hsub, Lx, hLx⟩
  choose r hr_pos hr_sub Lx hLx using hloc
  have hcov : K ⊆ ⋃ x : K, ball x.1 (r x) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨F, hFcov⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (r x))
    (fun _ ↦ isOpen_ball) hcov
  have hFne : F.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKne
    obtain ⟨y, hyF, _⟩ := mem_iUnion₂.mp (hFcov hx₀)
    exact ⟨y, hyF⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKu)
  set M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  let r_min : ℝ := F.inf' hFne r
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff hFne).mpr fun x _ ↦ hr_pos x
  let L_max : ℝ := F.sup' hFne fun x ↦ (Lx x : ℝ)
  have hL_max_nn : 0 ≤ L_max := by
    obtain ⟨x₀, hx₀⟩ := hFne
    exact le_trans (Lx x₀).2 (Finset.le_sup' (f := fun x : K ↦ (Lx x : ℝ)) hx₀)
  set L_tot : ℝ := max L_max (2 * M₀ / r_min)
  have hL_tot_nn : 0 ≤ L_tot := le_trans hL_max_nn (le_max_left _ _)
  refine ⟨L_tot.toNNReal, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  rw [Real.coe_toNNReal _ hL_tot_nn]
  by_cases hclose : dist a b < r_min
  · obtain ⟨x, hxF, hax⟩ := mem_iUnion₂.mp (hFcov ha)
    have hrx_ge : r_min ≤ r x := Finset.inf'_le r hxF
    have ha_cb : a ∈ closedBall x.1 (2 * r x) := by
      rw [mem_closedBall]; rw [mem_ball] at hax; linarith [hr_pos x]
    have hb_cb : b ∈ closedBall x.1 (2 * r x) := by
      rw [mem_closedBall]; rw [mem_ball] at hax
      calc dist b x.1 ≤ dist b a + dist a x.1 := dist_triangle b a x.1
        _ = dist a b + dist a x.1 := by rw [dist_comm b a]
        _ ≤ r_min + r x := add_le_add hclose.le hax.le
        _ ≤ 2 * r x := by linarith
    have hLx_le : (Lx x : ℝ) ≤ L_max :=
      Finset.le_sup' (f := fun y : K ↦ (Lx y : ℝ)) hxF
    calc dist (f a) (f b) ≤ (Lx x : ℝ) * dist a b := (hLx x).dist_le_mul a ha_cb b hb_cb
      _ ≤ L_max * dist a b := mul_le_mul_of_nonneg_right hLx_le dist_nonneg
      _ ≤ L_tot * dist a b := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  · push Not at hclose
    calc dist (f a) (f b) = ‖f a - f b‖ := dist_eq_norm _ _
      _ ≤ ‖f a‖ + ‖f b‖ := norm_sub_le _ _
      _ ≤ M₀ + M₀ := add_le_add ((hM a ha).trans (le_max_left _ _))
          ((hM b hb).trans (le_max_left _ _))
      _ = (2 * M₀ / r_min) * r_min := by field_simp; ring
      _ ≤ (2 * M₀ / r_min) * dist a b :=
          mul_le_mul_of_nonneg_left hclose (div_nonneg (by linarith) hr_min_pos.le)
      _ ≤ L_tot * dist a b := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

omit [NormedSpace ℝ X] in
/-- A continuous nonvanishing real-valued function on a preconnected set has constant sign. -/
theorem forall_pos_or_forall_neg_of_continuousOn_ne_zero {f : X → ℝ} {s : Set X}
    (hs : IsPreconnected s) (hf : ContinuousOn f s) (hne : ∀ x ∈ s, f x ≠ 0) :
    (∀ x ∈ s, 0 < f x) ∨ (∀ x ∈ s, f x < 0) := by
  have himg : IsPreconnected (f '' s) := hs.image f hf
  by_contra h
  push Not at h
  obtain ⟨⟨x₁, hx₁, hfx₁⟩, ⟨x₂, hx₂, hfx₂⟩⟩ := h
  have h1 : f x₁ < 0 := lt_of_le_of_ne hfx₁ (hne x₁ hx₁)
  have h2 : 0 < f x₂ := lt_of_le_of_ne hfx₂ (hne x₂ hx₂).symm
  have h0_mem : (0 : ℝ) ∈ f '' s :=
    himg.Icc_subset (mem_image_of_mem f hx₁) (mem_image_of_mem f hx₂) ⟨h1.le, h2.le⟩
  obtain ⟨x₀, hx₀, hfx₀⟩ := h0_mem
  exact hne x₀ hx₀ hfx₀

end HolderCalculus

end TauCeti.PDE
