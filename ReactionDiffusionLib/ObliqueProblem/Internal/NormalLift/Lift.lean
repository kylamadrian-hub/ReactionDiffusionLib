/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.LiftB
public import ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Composition
public import ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Partition
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Holder.Localization

/-!
# The normal lift in one boundary chart

Let `C` be a `C^{2,α}` boundary graph chart of `Ω` on the cylinder of radius `r₀`, with chart
coordinates `Ψ(x) = (y'(x), t(x))` (`chartCoordMap`, `t` the height above the graph). For
`g ∈ C^{1,α}` on the tangential space, with value, derivative and Hölder constant of the
derivative bounded by `B`, the function `V = Φ(g) ∘ Ψ` (`Φ = normalLiftE`) is `C²` and, on the
ball `B(C.center, r₀)`, its derivatives of order `≤ 2` are bounded by, and its second derivative is
`α`-Hölder with constant, a multiple of `B` (`exists_chart_lift_bounds`). Multiplied by a smooth
cutoff `χ` supported in `B(C.center, r₀/2)`, it gives a global `C^{2,α}` function `χ V` whose
normal derivative on `∂Ω` is `-χ ‖N_C‖ g` (`exists_chart_lift`), since `Φ(g)` vanishes on
`{t = 0}` with `∂_t Φ(g) = g` there and `Dt · ν = ⟪N_C, ν⟫ = -‖N_C‖`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti.PDE
open scoped NNReal Gradient InnerProductSpace

namespace ReactionDiffusionLib.ObliqueProblem.NormalLift

variable {n : ℕ}

/-- Lipschitz maps on a set of diameter at most `D` are `α`-Hölder there (real constants). -/
theorem holderOnWith_of_lipschitz_real {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {s : Set X} {L D : ℝ} {α : ℝ≥0} (hL : 0 ≤ L) (hD : 0 ≤ D) (hα : α ≤ 1)
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ L * dist x y)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    HolderOnWith (L * D ^ (1 - (α : ℝ))).toNNReal α f s := by
  have hl : LipschitzOnWith L.toNNReal f s := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Real.coe_toNNReal _ hL]; exact hf x hx y hy
  simpa [Real.coe_toNNReal _ hL] using holderOnWith_of_lipschitzOnWith_of_diam hl hD hdiam hα

/-- **The lift in one chart: bounds on the ball.** -/
theorem exists_chart_lift_bounds (hn : 0 < n) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (C : BoundaryGraphChart n)
    (hprof_c2 : ContDiff ℝ 2 C.profile)
    (hprof_bd : ∀ m ≤ 2, ∀ y' : Tang n, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M)
    (hprof_hold : ∀ a b : Tang n,
      ‖iteratedFDeriv ℝ 2 C.profile a - iteratedFDeriv ℝ 2 C.profile b‖ ≤
        M * ‖a - b‖ ^ (α : ℝ)) :
    ∃ cM cH : ℝ, 0 ≤ cM ∧ 0 ≤ cH ∧ ∀ {g : Tang n → ℝ} {B : ℝ}, 0 ≤ B → ContDiff ℝ 1 g →
      (∀ y, |g y| ≤ B) → (∀ y, ‖fderiv ℝ g y‖ ≤ B) →
      (∀ a b, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ B * ‖a - b‖ ^ (α : ℝ)) →
      ContDiff ℝ 2 (fun x ↦ normalLiftE g (chartCoordMap C x)) ∧
      (∀ i ≤ 2, ∀ x ∈ ball C.center r₀,
        ‖iteratedFDeriv ℝ i (fun x ↦ normalLiftE g (chartCoordMap C x)) x‖ ≤ cM * B) ∧
      HolderOnWith (cH * B).toNNReal α
        (iteratedFDeriv ℝ 2 (fun x ↦ normalLiftE g (chartCoordMap C x))) (ball C.center r₀) := by
  set θ : ℝ := (α : ℝ)
  have hθ0 : 0 < θ := hα0
  have hθ1 : θ < 1 := by exact_mod_cast hα1
  obtain ⟨cN, hcN, hNL⟩ := normalLiftE_c2_uniform (n - 1) hθ0
  obtain ⟨-, -, -, ⟨KΨ, hKΨ, -, hΨ1⟩, hC2h⟩ :=
    chart_geometry_bounds hn hθ0 hθ1 hM C hprof_c2 hprof_bd hprof_hold
  set K₀ := closedBall C.center r₀
  obtain ⟨hΨc2, CΨ, hCΨ, hΨh⟩ :=
    isC2HolderOn_iff.mp (hC2h K₀ (isCompact_closedBall _ _) (convex_closedBall _ _)).2
  set Ψ := chartCoordMap C with hΨdef
  obtain ⟨M2', hM2'⟩ := (isCompact_closedBall C.center r₀).exists_bound_of_continuousOn
    (hΨc2.continuous_iteratedFDeriv (m := 2) le_rfl).continuousOn
  obtain ⟨H', hH'⟩ := (isCompact_closedBall C.center r₀).exists_bound_of_continuousOn
    (continuous_snd.comp hΨc2.continuous).continuousOn
  set M2 := max M2' 0
  set H := max H' 0
  set s := ball C.center r₀
  have hsK : s ⊆ K₀ := ball_subset_closedBall
  have hM2 : ∀ x ∈ s, ‖iteratedFDeriv ℝ 2 Ψ x‖ ≤ M2 := fun x hx ↦
    (hM2' x (hsK hx)).trans (le_max_left _ _)
  have hH : ∀ x ∈ s, |(Ψ x).2| ≤ H := fun x hx ↦ by
    have h : |(Ψ x).2| ≤ H' := by simpa [Real.norm_eq_abs] using hH' x (hsK hx)
    exact h.trans (le_max_left _ _)
  have hM20 : 0 ≤ M2 := le_max_right _ _
  have hH0 : 0 ≤ H := le_max_right _ _
  have hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2 * r₀ := fun x hx y hy ↦
    (dist_triangle_right x y C.center).trans (by linarith [mem_ball.1 hx, mem_ball.1 hy])
  have hΨd : Differentiable ℝ Ψ := hΨc2.differentiable (by norm_num)
  have hΨlip : LipschitzWith KΨ.toNNReal Ψ := lipschitzWith_of_nnNorm_fderiv_le hΨd fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hKΨ]; exact hΨ1 x
  have hdΨ : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ Ψ) x‖ ≤ M2 := fun x hx ↦ by
    rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]; exact hM2 x hx
  have hDΨlip : ∀ x ∈ s, ∀ y ∈ s, dist (fderiv ℝ Ψ x) (fderiv ℝ Ψ y) ≤ M2 * dist x y :=
    fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ ((hΨc2.fderiv_right (m := 1) (by norm_num)).differentiable
          one_ne_zero) z) (fun z hz ↦ hdΨ z hz) hy hx
  -- constants
  set D : ℝ := 1 + KΨ + M2
  have hD1 : 1 ≤ D := by linarith
  set cM : ℝ := H + (1 + 2 * H) * KΨ + 2 * (H + (1 + 2 * H) + 2 * cN) * D ^ 2
  set Kf1 : ℝ := M2 * (2 * r₀) ^ (1 - θ)
  set cH : ℝ := (2 * cN * KΨ ^ θ) * KΨ ^ 2 + 2 * (2 * cN) * KΨ * Kf1 +
    (2 * cN * KΨ * (2 * r₀) ^ (1 - θ)) * M2 + (1 + 2 * H) * CΨ
  have hKf1 : 0 ≤ Kf1 := by positivity
  refine ⟨cM, cH, by positivity, by positivity, ?_⟩
  intro g B hB hg hg0 hg1 hg2
  obtain ⟨hNc2, hN2, hN2h⟩ := hNL hB hB hB hg hg0 hg1 hg2
  set NL := normalLiftE g
  have hcomp : ContDiff ℝ 2 (fun x ↦ NL (Ψ x)) := hNc2.comp hΨc2
  have hN1 : ∀ p : Tang n × ℝ, |p.2| ≤ H → ‖fderiv ℝ NL p‖ ≤ (1 + 2 * H) * B := fun p hp ↦
    (norm_fderiv_normalLiftE_le hB hB hg hg0 hg1 p).trans (by nlinarith)
  have hN2' : ∀ p, ‖iteratedFDeriv ℝ 2 NL p‖ ≤ 2 * cN * B := fun p ↦ by
    rw [← norm_fderiv_fderiv_eq_iteratedFDeriv_two]; linarith [hN2 p]
  -- bounds of the jets
  have hjets : ∀ i ≤ 2, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (fun x ↦ NL (Ψ x)) x‖ ≤ cM * B := by
    intro i hi x hx
    have hC : ∀ j, j ≤ 2 → ‖iteratedFDeriv ℝ j NL (Ψ x)‖ ≤ (H + (1 + 2 * H) + 2 * cN) * B := by
      intro j hj
      interval_cases j
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        refine (abs_normalLiftE_le hg0 _).trans ?_
        nlinarith [hH x hx, abs_nonneg (Ψ x).2]
      · rw [norm_iteratedFDeriv_one]; nlinarith [hN1 _ (hH x hx)]
      · nlinarith [hN2' (Ψ x)]
    have hDb : ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j Ψ x‖ ≤ D ^ j := by
      intro j hj1 hj2
      interval_cases j
      · rw [norm_iteratedFDeriv_one, pow_one]; linarith [hΨ1 x]
      · nlinarith [hM2 x hx]
    have h2 := norm_iteratedFDeriv_comp_le hNc2 hΨc2 le_rfl x hC hDb
    interval_cases i
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      refine (abs_normalLiftE_le hg0 _).trans ?_
      nlinarith [hH x hx, abs_nonneg (Ψ x).2, mul_nonneg (mul_nonneg (by positivity :
        (0 : ℝ) ≤ 1 + 2 * H) hKΨ) hB, mul_nonneg (by positivity :
          (0 : ℝ) ≤ 2 * (H + (1 + 2 * H) + 2 * cN) * D ^ 2) hB]
    · rw [norm_iteratedFDeriv_one]
      have hfd : fderiv ℝ (fun x ↦ NL (Ψ x)) x = (fderiv ℝ NL (Ψ x)).comp (fderiv ℝ Ψ x) :=
        ((hNc2.differentiable (by norm_num) _).hasFDerivAt.comp x
          (hΨd x).hasFDerivAt).fderiv
      rw [hfd]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have := mul_le_mul (hN1 _ (hH x hx)) (hΨ1 x) (norm_nonneg _) (by positivity)
      nlinarith [mul_nonneg hH0 hB, mul_nonneg (by positivity :
          (0 : ℝ) ≤ 2 * (H + (1 + 2 * H) + 2 * cN) * D ^ 2) hB]
    · have hf2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [hf2] at h2
      refine h2.trans ?_
      nlinarith [mul_nonneg hH0 hB, mul_nonneg (mul_nonneg (by positivity :
        (0 : ℝ) ≤ 1 + 2 * H) hKΨ) hB, sq_nonneg D,
        mul_nonneg (by positivity : (0 : ℝ) ≤ H + (1 + 2 * H) + 2 * cN) hB]
  -- Hölder bound of the second derivative
  have hg1_h : HolderOnWith (2 * cN * B * KΨ * (2 * r₀) ^ (1 - θ)).toNNReal α
      (fun x ↦ fderiv ℝ NL (Ψ x)) s := by
    refine holderOnWith_of_lipschitz_real (by positivity) (by positivity) hα1.le
      (fun x _ y _ ↦ ?_) hdiam
    rw [dist_eq_norm]
    have h1 : ‖fderiv ℝ NL (Ψ x) - fderiv ℝ NL (Ψ y)‖ ≤ 2 * cN * B * ‖Ψ x - Ψ y‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hNc2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
        (fun z _ ↦ by linarith [hN2 z]) (mem_univ _) (mem_univ _)
    have h2 : ‖Ψ x - Ψ y‖ ≤ KΨ * dist x y := by
      have := hΨlip.dist_le_mul x y
      rwa [Real.coe_toNNReal _ hKΨ, dist_eq_norm] at this
    calc _ ≤ 2 * cN * B * (KΨ * dist x y) := h1.trans (by gcongr)
      _ = _ := by ring
  have hN2H : HolderWith (2 * cN * B).toNNReal α (iteratedFDeriv ℝ 2 NL) := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, ← TauCeti.norm_fderiv_fderiv_sub,
      Real.coe_toNNReal _ (by positivity)]
    linarith [hN2h p q]
  have hg2_h : HolderOnWith (2 * cN * B * KΨ ^ θ).toNNReal α
      (fun x ↦ iteratedFDeriv ℝ 2 NL (Ψ x)) s := by
    have h := (hN2H.comp hΨlip.holderWith).holderOnWith s
    rw [mul_one] at h
    convert h using 1
    all_goals first
      | rfl
      | rw [Real.toNNReal_mul (by positivity), Real.toNNReal_rpow_of_nonneg hKΨ]
  have hf1_h : HolderOnWith Kf1.toNNReal α (fderiv ℝ Ψ) s :=
    holderOnWith_of_lipschitz_real hM20 (by positivity) hα1.le hDΨlip hdiam
  have hf2_h : HolderOnWith CΨ.toNNReal α (iteratedFDeriv ℝ 2 Ψ) s := by
    rw [← TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two]
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hCΨ]
    exact hΨh x (hsK hx) y (hsK hy)
  have hH2 := holderOnWith_iteratedFDeriv_two_comp' (s := s) (t := {p | |p.2| ≤ H})
    (by positivity : 0 ≤ (1 + 2 * H) * B) (by positivity : 0 ≤ 2 * cN * B)
    (by positivity : 0 ≤ 2 * cN * B * KΨ * (2 * r₀) ^ (1 - θ))
    (by positivity : 0 ≤ 2 * cN * B * KΨ ^ θ) hKΨ hM20 hKf1 hCΨ
    (fun x hx ↦ hH x hx) (fun x _ ↦ ⟨hNc2.contDiffAt, hΨc2.contDiffAt⟩)
    (fun p hp ↦ ⟨hN1 p hp, hN2' p⟩) hg1_h hg2_h (fun x hx ↦ ⟨hΨ1 x, hM2 x hx⟩) hf1_h hf2_h
  refine ⟨hcomp, hjets, hH2.mono_const ?_⟩
  refine Real.toNNReal_le_toNNReal ?_
  simp only [cH]
  apply le_of_eq
  ring

/-- `⟪∇f(x), v⟫ = Df(x) v`. -/
theorem inner_gradient_eq_fderiv' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x v : E) : ⟪∇ f x, v⟫_ℝ = fderiv ℝ f x v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

/-- **The lift in one chart.** -/
theorem exists_chart_lift (hn : 0 < n) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) {Ω : Set (Amb n)} (C : BoundaryGraphChart n)
    (hprof_c2 : ContDiff ℝ 2 C.profile)
    (hprof_bd : ∀ m ≤ 2, ∀ y' : Tang n, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M)
    (hprof_hold : ∀ a b : Tang n,
      ‖iteratedFDeriv ℝ 2 C.profile a - iteratedFDeriv ℝ 2 C.profile b‖ ≤
        M * ‖a - b‖ ^ (α : ℝ))
    (hmatch : C.MatchesCylinder r₀ M Ω) {χ : Amb n → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : tsupport χ ⊆ ball C.center (r₀ / 2)) {ν : Amb n → Amb n}
    (hν : ∀ z ∈ ball C.center r₀ ∩ frontier Ω,
      ν z = C.unitOutwardNormal (tangentialCoord (C.toCoord z))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {g : Tang n → ℝ} {B : ℝ}, 0 ≤ B → ContDiff ℝ 1 g →
      (∀ y, |g y| ≤ B) → (∀ y, ‖fderiv ℝ g y‖ ≤ B) →
      (∀ a b, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ B * ‖a - b‖ ^ (α : ℝ)) →
      ∃ w : Amb n → ℝ, ContDiff ℝ 2 w ∧ (∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i w x‖ ≤ K * B) ∧
        (∀ x y, ‖iteratedFDeriv ℝ 2 w x - iteratedFDeriv ℝ 2 w y‖ ≤
          K * B * ‖x - y‖ ^ (α : ℝ)) ∧
        ∀ z ∈ frontier Ω, fderiv ℝ w z (ν z) =
          -(χ z * (‖C.inwardNormal (tangentialCoord (C.toCoord z))‖ *
            g (tangentialCoord (C.toCoord z)))) := by
  obtain ⟨cM, cH, hcM, hcH, hV⟩ :=
    exists_chart_lift_bounds hn hα0 hα1 hr₀ hM C hprof_c2 hprof_bd hprof_hold
  obtain ⟨-, -, -, -, hC2h⟩ := chart_geometry_bounds hn (α.coe_pos.2 hα0)
    (by exact_mod_cast hα1) hM C hprof_c2 hprof_bd hprof_hold
  have hΨc2 : ContDiff ℝ 2 (chartCoordMap C) :=
    (isC2HolderOn_iff.mp (hC2h {0} isCompact_singleton (convex_singleton 0)).2).1
  have hsub : tsupport χ ⊆ ball C.center r₀ :=
    hχs.trans (ball_subset_ball (by linarith))
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall C.center r₀)
      (subset_tsupport _ |>.trans (hsub.trans ball_subset_closedBall))
  have hbd : ∀ i ≤ 3, ∃ c, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ c := fun i hi ↦ by
    obtain ⟨c, -, hc⟩ := exists_global_bound_of_compactSupport
      (hχ.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)) (hχc.iteratedFDeriv i)
    exact ⟨c, hc⟩
  obtain ⟨Nχ', hNχ'⟩ := TauCeti.exists_forall_norm_iteratedFDeriv_le_of_forall_exists hbd
  set Nχ : ℝ := max Nχ' 0
  have hNχ : ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Nχ := fun i hi x ↦
    (hNχ' i hi x).trans (le_max_left _ _)
  refine ⟨4 * Nχ * (cH + 6 * cM) + 4 * Nχ * cM, by positivity, ?_⟩
  intro g B hB hg hg0 hg1 hg2
  obtain ⟨hVc, hVj, hVH⟩ := hV hB hg hg0 hg1 hg2
  set V := fun x ↦ normalLiftE g (chartCoordMap C x)
  have hχ3 : ContDiff ℝ (2 + 1) χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  have hfb : ∀ i ≤ 2, ∀ x ∈ ball C.center r₀, ‖iteratedFDeriv ℝ i V x‖ ≤ (cM * B).toNNReal :=
    fun i hi x hx ↦ by rw [Real.coe_toNNReal _ (by positivity)]; exact hVj i hi x hx
  have hχb : ∀ i ≤ 2 + 1, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Nχ.toNNReal := fun i hi x ↦ by
    rw [Real.coe_toNNReal _ (le_max_right _ _)]; exact hNχ i hi x
  have hHol := TauCeti.holderWith_iteratedFDeriv_cutoff_smul hVc.contDiffOn hχ3 isOpen_ball
    (convex_ball _ _) hsub hα1.le hfb hχb hVH
  set w : Amb n → ℝ := fun x ↦ χ x • V x
  have hwc : ContDiff ℝ 2 w :=
    hVc.contDiffOn.contDiff_smul_of_tsupport_subset isOpen_ball
      (hχ.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn hsub
  have hcoe : (((2 : ℝ≥0) ^ 2 * Nχ.toNNReal * ((cH * B).toNNReal + 6 * (cM * B).toNNReal) :
      ℝ≥0) : ℝ) = 4 * Nχ * (cH * B + 6 * (cM * B)) := by
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add, NNReal.coe_ofNat,
      Real.coe_toNNReal _ (show 0 ≤ Nχ from le_max_right _ _),
      Real.coe_toNNReal _ (show 0 ≤ cH * B by positivity),
      Real.coe_toNNReal _ (show 0 ≤ cM * B by positivity)]
    ring
  refine ⟨w, hwc, fun i hi x ↦ ?_, fun x y ↦ ?_, ?_⟩
  · have h := TauCeti.norm_iteratedFDeriv_cutoff_smul_le (k := 2) hVc.contDiffOn
      (hχ.of_le (WithTop.coe_le_coe.2 le_top)) isOpen_ball hsub hi hfb
      (fun i' hi' x ↦ hχb i' (by omega) x) x
    rw [Real.coe_toNNReal _ (le_max_right _ _), Real.coe_toNNReal _ (by positivity)] at h
    refine h.trans ?_
    have h4 : (2 : ℝ) ^ i ≤ 4 := by
      calc (2 : ℝ) ^ i ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hi
        _ = 4 := by norm_num
    have : 0 ≤ Nχ * (cM * B) := by positivity
    nlinarith [mul_nonneg (mul_nonneg (le_max_right Nχ' 0) hcH) hB]
  · have h := hHol.dist_le x y
    rw [hcoe, dist_eq_norm, dist_eq_norm] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith [mul_nonneg (mul_nonneg (le_max_right Nχ' 0) hcM) hB]
  · intro z hz
    by_cases hzb : z ∈ ball C.center (r₀ / 2)
    · have hzr : z ∈ ball C.center r₀ := ball_subset_ball (by linarith) hzb
      set y' : Tang n := tangentialCoord (C.toCoord z)
      have hfr : z ∈ ball C.center r₀ ∩ frontier Ω := ⟨hzr, hz⟩
      have hprof_eq : verticalCoord (C.toCoord z) = C.profile y' := by
        have h := hfr
        rw [C.inter_ball_frontier_eq hmatch hr₀ hM, mem_ofPred_eq] at h
        exact h.2
      have hcoord : chartCoordMap C z = (y', 0) := by
        simp only [chartCoordMap, BoundaryGraphChart.height_apply, hprof_eq, sub_self, y']
      have hΨd := (hΨc2.differentiable (by norm_num) z).hasFDerivAt
      have hV0 : V z = 0 := by simp only [V, hcoord, normalLiftE_zero]
      have hVd : HasFDerivAt V ((fderiv ℝ (normalLiftE g) (y', 0)).comp
          (fderiv ℝ (chartCoordMap C) z)) z := by
        have h2 : HasFDerivAt (normalLiftE g) (fderiv ℝ (normalLiftE g) (y', 0))
            (chartCoordMap C z) := by
          rw [hcoord]
          exact (hasFDerivAt_normalLiftE hB hB hg hg0 hg1 (y', 0)).differentiableAt.hasFDerivAt
        exact h2.comp z hΨd
      have hwd : fderiv ℝ w z = χ z • fderiv ℝ V z := by
        change fderiv ℝ (fun y ↦ χ y • V y) z = _
        rw [(((hχ.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 1 χ).differentiable
          one_ne_zero z).hasFDerivAt.fun_smul
          hVd).fderiv, hVd.fderiv, hV0]
        ext v
        simp
      have hsnd : (fderiv ℝ (chartCoordMap C) z (ν z)).2 = fderiv ℝ C.height z (ν z) := by
        have hh : HasFDerivAt C.height ((ContinuousLinearMap.snd ℝ (Tang n) ℝ).comp
            (fderiv ℝ (chartCoordMap C) z)) z :=
          (ContinuousLinearMap.snd ℝ (Tang n) ℝ).hasFDerivAt.comp z hΨd
        rw [hh.fderiv]; rfl
      have hheight : fderiv ℝ C.height z (ν z) = -‖C.inwardNormal y'‖ := by
        rw [← inner_gradient_eq_fderiv', C.gradient_height_eq hn (hprof_c2.of_le (by norm_num)) z,
          hν z hfr]
        exact C.inner_inwardNormal_unitOutwardNormal hn y'
      have hf0 := fderiv_normalLiftE_zero hB hB hg hg0 hg1 y'
        (fderiv ℝ (chartCoordMap C) z (ν z)).1 (fderiv ℝ (chartCoordMap C) z (ν z)).2
      rw [Prod.mk.eta] at hf0
      rw [hwd, smul_apply, hVd.fderiv, ContinuousLinearMap.comp_apply, hf0,
        hsnd, hheight, smul_eq_mul]
      ring
    · have hzt : z ∉ tsupport χ := fun h ↦ hzb (hχs h)
      have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzt
      have hev : w =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hzt] with x hx
        simp [w, image_eq_zero_of_notMem_tsupport hx]
      rw [hev.fderiv_eq, fderiv_const_apply, zero_apply, hχ0, zero_mul,
        neg_zero]

end ReactionDiffusionLib.ObliqueProblem.NormalLift

end
