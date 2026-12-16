/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm626.Scaling
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The lifted domain for the reduction of GT Lemma 6.28 to GT Lemma 6.27

Let `G : ℝ^{m+3} → ℝ^{m+1}` and `V : ℝ^{m+1} → ℝ^{m+3}` be linear with `G ∘ V = id`,
`(G y)ₙ = c y_{m+3}` (`c > 0`) and `G e₀ = 0`, and let `ρ > 0`. For a domain `Ω ⊆ ℝ^{m+1}`
with boundary portion `T` on `xₙ = 0` we set

* `Ω̃ = {y : G y ∈ Ω, |y - V G y| < ρ}` (`liftDomain`),
* `T̃ = {z : Γ z ∈ T, |ι z - V G ι z| < ρ}` (`liftPortion`), where `Γ z = (G ι z)'`
  (`tangMap`) and `ι z = (z, 0)`.

Then `Ω̃` is a bounded open subset of the half-space `{y_{m+3} > 0}`, `T̃` is open, `ι(T̃)` lies on
`∂Ω̃`, and the distance `d_x = dist (x, ∂Ω - T)` of GT (4.29) is controlled by the corresponding
distance of `V x` in `Ω̃` (`infDist_le_mul_infDist_lift`).
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma628

open Set Metric
open ReactionDiffusionLib.ObliqueProblem.Thm626 (flatEmb flatProj flatEmb_flatProj)

variable {m : ℕ}

/-- The hypotheses on the pair `G`, `V` (see the module docstring), with norm bounds `g`, `w`. -/
structure Adapted (G : EuclideanSpace ℝ (Fin (m + 2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (V : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2 + 1)))
    (c g w : ℝ) : Prop where
  gv : ∀ x, G (V x) = x
  last : ∀ y, G y (Fin.last m) = c * y (Fin.last (m + 2))
  zero : G (EuclideanSpace.single 0 1) = 0
  v0 : ∀ x, V x 0 = 0
  c_pos : 0 < c
  g_pos : 0 < g
  w_nonneg : 0 ≤ w
  normG : ∀ y, ‖G y‖ ≤ g * ‖y‖
  normV : ∀ x, ‖V x‖ ≤ w * ‖x‖

variable {G : EuclideanSpace ℝ (Fin (m + 2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
  {V : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2 + 1))} {c g w ρ : ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}

/-- The lifted domain `Ω̃ = {y : G y ∈ Ω, |y - V G y| < ρ}`. -/
@[expose] def liftDomain
    (G : EuclideanSpace ℝ (Fin (m + 2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (V : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2 + 1))) (ρ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) : Set (EuclideanSpace ℝ (Fin (m + 2 + 1))) :=
  {y | G y ∈ Ω ∧ ‖y - V (G y)‖ < ρ}

/-- The tangential map `Γ z = (G (z, 0))'`. -/
@[expose] noncomputable def tangMap
    (G : EuclideanSpace ℝ (Fin (m + 2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (flatProj m).comp (G.comp (flatEmb (m + 2)))

/-- The lifted boundary portion `T̃ = {z : Γ z ∈ T, |ι z - V G ι z| < ρ}`. -/
@[expose] def liftPortion
    (G : EuclideanSpace ℝ (Fin (m + 2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (V : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2 + 1))) (ρ : ℝ)
    (T : Set (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin (m + 2))) :=
  {z | tangMap G z ∈ T ∧ ‖flatEmb (m + 2) z - V (G (flatEmb (m + 2) z))‖ < ρ}

theorem Adapted.G_flatEmb (h : Adapted G V c g w) (z : EuclideanSpace ℝ (Fin (m + 2))) :
    G (flatEmb (m + 2) z) = flatEmb m (tangMap G z) :=
  (flatEmb_flatProj (by rw [h.last]; simp)).symm

theorem Adapted.sub_V_G (h : Adapted G V c g w) (y y' : EuclideanSpace ℝ (Fin (m + 2 + 1))) :
    ‖(y' - V (G y')) - (y - V (G y))‖ ≤ (1 + w * g) * dist y' y := by
  have : (y' - V (G y')) - (y - V (G y)) = (y' - y) - V (G (y' - y)) := by simp; abel
  rw [this, dist_eq_norm]
  calc ‖(y' - y) - V (G (y' - y))‖ ≤ ‖y' - y‖ + ‖V (G (y' - y))‖ := norm_sub_le _ _
    _ ≤ ‖y' - y‖ + w * (g * ‖y' - y‖) :=
        add_le_add le_rfl ((h.normV _).trans (mul_le_mul_of_nonneg_left (h.normG _) h.w_nonneg))
    _ = _ := by ring

theorem isOpen_liftDomain (hΩ : IsOpen Ω) : IsOpen (liftDomain G V ρ Ω) :=
  (hΩ.preimage G.continuous).inter
    (isOpen_lt (continuous_id.sub (V.continuous.comp G.continuous)).norm continuous_const)

theorem Adapted.isBounded_liftDomain (h : Adapted G V c g w)
    (hb : Bornology.IsBounded Ω) : Bornology.IsBounded (liftDomain G V ρ Ω) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
  refine isBounded_iff_forall_norm_le.2 ⟨ρ + w * R, fun y hy ↦ ?_⟩
  calc ‖y‖ = ‖(y - V (G y)) + V (G y)‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - V (G y)‖ + ‖V (G y)‖ := norm_add_le _ _
    _ ≤ ρ + w * R := add_le_add hy.2.le
        ((h.normV _).trans (mul_le_mul_of_nonneg_left (hR _ hy.1) h.w_nonneg))

theorem Adapted.liftDomain_subset (h : Adapted G V c g w)
    (hΩ : Ω ⊆ {x | 0 < x (Fin.last m)}) :
    liftDomain G V ρ Ω ⊆ {y | 0 < y (Fin.last (m + 2))} := fun y hy ↦ by
  have : 0 < G y (Fin.last m) := hΩ hy.1
  change 0 < y (Fin.last (m + 2))
  rw [h.last] at this
  exact pos_of_mul_pos_right this h.c_pos.le

theorem isOpen_liftPortion (hT : IsOpen T) : IsOpen (liftPortion G V ρ T) :=
  (hT.preimage (tangMap G).continuous).inter
    (isOpen_lt ((flatEmb (m + 2)).continuous.sub
      (V.continuous.comp (G.continuous.comp (flatEmb (m + 2)).continuous))).norm
      continuous_const)

theorem Adapted.V_mem_liftDomain (h : Adapted G V c g w) (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) : V x ∈ liftDomain G V ρ Ω := by
  refine ⟨by rwa [h.gv], ?_⟩
  rwa [h.gv, sub_self, norm_zero]

/-- The closure of `Ω̃` lies in `{y : G y ∈ Ω̄, |y - V G y| ≤ ρ}`. -/
theorem closure_liftDomain_subset :
    closure (liftDomain G V ρ Ω) ⊆ {y | G y ∈ closure Ω ∧ ‖y - V (G y)‖ ≤ ρ} := by
  refine (IsClosed.closure_subset_iff ?_).2 fun y hy ↦ ⟨subset_closure hy.1, hy.2.le⟩
  exact (isClosed_closure.preimage G.continuous).inter
    (isClosed_le (continuous_id.sub (V.continuous.comp G.continuous)).norm continuous_const)

/-- Points `y` with `G y ∈ Ω̄` and `|y - V G y| < ρ` lie in the closure of `Ω̃`. -/
theorem Adapted.mem_closure_liftDomain (h : Adapted G V c g w)
    {y : EuclideanSpace ℝ (Fin (m + 2 + 1))} (hy : G y ∈ closure Ω) (hyρ : ‖y - V (G y)‖ < ρ) :
    y ∈ closure (liftDomain G V ρ Ω) := by
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.1 hy (ε / (w + 1)) (by
    have := h.w_nonneg; positivity)
  refine ⟨y + V (x - G y), ⟨?_, ?_⟩, ?_⟩
  · simp [h.gv, hx]
  · have : y + V (x - G y) - V (G (y + V (x - G y))) = y - V (G y) := by
      simp only [map_add, map_sub, h.gv]; abel
    rwa [this]
  · have hw := h.w_nonneg
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
    calc ‖V (x - G y)‖ ≤ w * ‖x - G y‖ := h.normV _
      _ ≤ w * (ε / (w + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hw
          rw [← dist_eq_norm, dist_comm]; exact hxy.le
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

theorem Adapted.flatEmb_image_subset_frontier (h : Adapted G V c g w) (hΩ : IsOpen Ω)
    (hT : flatEmb m '' T ⊆ frontier Ω) :
    flatEmb (m + 2) '' liftPortion G V ρ T ⊆ frontier (liftDomain G V ρ Ω) := by
  rintro _ ⟨z, hz, rfl⟩
  have hG : G (flatEmb (m + 2) z) ∈ frontier Ω := by
    rw [h.G_flatEmb]; exact hT ⟨_, hz.1, rfl⟩
  rw [(isOpen_liftDomain hΩ).frontier_eq]
  rw [hΩ.frontier_eq] at hG
  exact ⟨h.mem_closure_liftDomain hG.1 hz.2, fun hy ↦ hG.2 hy.1⟩

/-- **Distances to the non-flat boundary.** For `x ∈ Ω`,
`d_x ≤ (g + diam Ω (1 + w g) / ρ) d̃_{V x}`. -/
theorem Adapted.infDist_le_mul_infDist_lift (h : Adapted G V c g w) (hρ : 0 < ρ)
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ Ω) :
    infDist x (frontier Ω \ flatEmb m '' T) ≤ (g + diam Ω * (1 + w * g) / ρ) *
      infDist (V x) (frontier (liftDomain G V ρ Ω) \ flatEmb (m + 2) '' liftPortion G V ρ T) := by
  have hg := h.g_pos
  have hw := h.w_nonneg
  have hd : 0 ≤ diam Ω := diam_nonneg
  have hκ : 0 ≤ g + diam Ω * (1 + w * g) / ρ := by positivity
  rcases (frontier Ω \ flatEmb m '' T).eq_empty_or_nonempty with hS | ⟨z₀, hz₀⟩
  · rw [hS, infDist_empty]; exact mul_nonneg hκ infDist_nonneg
  have hδd : infDist x (frontier Ω \ flatEmb m '' T) ≤ diam Ω := by
    refine (infDist_le_dist_of_mem hz₀).trans ?_
    rw [← diam_closure]
    exact dist_le_diam_of_mem hb.closure (subset_closure hx) (frontier_subset_closure hz₀.1)
  set δ := infDist x (frontier Ω \ flatEmb m '' T)
  set y := V x
  have hGy : G y = x := h.gv x
  have hyy : y - V (G y) = 0 := by rw [hGy, sub_self]
  -- The lifted non-flat boundary is nonempty.
  set e₀ : EuclideanSpace ℝ (Fin (m + 2 + 1)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hGe : ∀ t : ℝ, G (y + t • e₀) = x := fun t ↦ by simp [e₀, h.zero, hGy]
  have hVe : ∀ t : ℝ, y + t • e₀ - V (G (y + t • e₀)) = t • e₀ := fun t ↦ by
    rw [hGe]; simp [y]
  have hne : (frontier (liftDomain G V ρ Ω) \ flatEmb (m + 2) '' liftPortion G V ρ T).Nonempty := by
    refine ⟨y + ρ • e₀, ?_, ?_⟩
    · rw [(isOpen_liftDomain hΩ).frontier_eq]
      refine ⟨Metric.mem_closure_iff.2 fun ε hε ↦ ?_, fun hy ↦ ?_⟩
      · obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ρ - min ε ρ / 2 := ⟨_, rfl⟩
        have h1 : 0 < min ε ρ := lt_min hε hρ
        have h2 : min ε ρ ≤ ρ := min_le_right _ _
        have h3 : min ε ρ ≤ ε := min_le_left _ _
        refine ⟨y + t • e₀, ⟨by rw [hGe]; exact hx, ?_⟩, ?_⟩
        · rw [hVe, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          linarith
        · rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he₀, mul_one,
            Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          linarith
      · have := hy.2
        rw [hVe, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos hρ] at this
        exact lt_irrefl _ this
    · rintro ⟨z, hz, hzy⟩
      have := hz.2
      rw [hzy, hVe, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos hρ] at this
      exact lt_irrefl _ this
  -- Lower bound for the lifted distance.
  have hlow : min (δ / g) (ρ / (1 + w * g)) ≤
      infDist y (frontier (liftDomain G V ρ Ω) \ flatEmb (m + 2) '' liftPortion G V ρ T) := by
    refine (isGLB_infDist hne).2 ?_
    rintro _ ⟨y', ⟨hy'f, hy'T⟩, rfl⟩
    rw [(isOpen_liftDomain hΩ).frontier_eq] at hy'f
    obtain ⟨hcl, hρ'⟩ := closure_liftDomain_subset hy'f.1
    rcases hρ'.lt_or_eq with hlt | heq
    · -- `G y'` lies on the non-flat part of `∂Ω`.
      refine (min_le_left _ _).trans ?_
      have hGy' : G y' ∉ Ω := fun hm ↦ hy'f.2 ⟨hm, hlt⟩
      have hS : G y' ∈ frontier Ω \ flatEmb m '' T := by
        refine ⟨by rw [hΩ.frontier_eq]; exact ⟨hcl, hGy'⟩, ?_⟩
        rintro ⟨x', hx', hx'y⟩
        have hlast : y' (Fin.last (m + 2)) = 0 := by
          have := congrArg (fun v ↦ v (Fin.last m)) hx'y
          simp only [Thm626.flatEmb_last, h.last] at this
          exact (mul_eq_zero.1 this.symm).resolve_left h.c_pos.ne'
        have hy'e : flatEmb (m + 2) (flatProj (m + 2) y') = y' := flatEmb_flatProj hlast
        refine hy'T ⟨flatProj (m + 2) y', ⟨?_, ?_⟩, hy'e⟩
        · simp only [tangMap, ContinuousLinearMap.comp_apply, hy'e, ← hx'y,
            Thm626.flatProj_flatEmb, hx']
        · rwa [hy'e]
      have := infDist_le_dist_of_mem (x := x) hS
      rw [div_le_iff₀ hg]
      calc δ ≤ dist x (G y') := this
        _ = ‖G (y - y')‖ := by rw [dist_eq_norm, map_sub, hGy]
        _ ≤ g * ‖y - y'‖ := h.normG _
        _ = dist y y' * g := by rw [dist_eq_norm, mul_comm]
    · refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have := h.sub_V_G y y'
      rw [hyy, sub_zero, heq, dist_comm] at this
      linarith
  -- Conclusion.
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow hκ)
  rcases le_total (δ / g) (ρ / (1 + w * g)) with hm | hm
  · rw [min_eq_left hm]
    have : δ = g * (δ / g) := by field_simp
    nth_rw 1 [this]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (div_nonneg infDist_nonneg hg.le)
  · rw [min_eq_right hm]
    calc δ ≤ diam Ω := hδd
      _ = diam Ω * (1 + w * g) / ρ * (ρ / (1 + w * g)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hg.le) (by positivity)

end ReactionDiffusionLib.ObliqueProblem.Lemma628

end
