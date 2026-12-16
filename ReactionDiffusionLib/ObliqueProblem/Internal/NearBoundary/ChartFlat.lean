/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.NearBoundary.Chart
public import ReactionDiffusionLib.ObliqueProblem.Internal.NearBoundary.Hyps
public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.ChartInput
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# The oblique estimate in a chart at a point of a boundary portion

Let `ch` be a standardized `C^{2,α}` chart of `Ω` whose domain `U` meets `∂Ω` only in the
boundary portion `T` (`exists_c2AlphaChart_of_portion`), and let the data satisfy the hypotheses
`NearBoundary.Hyps`. As in `Thm630.exists_chart_flat_estimate`, the pulled-back problem for
`v = u ∘ Ψ` on the half ball `S = ball 0 (2ρ) ∩ {y₀ > 0}` with flat portion
`ball 0 (2ρ) ∩ {y₀ = 0}` satisfies the hypotheses of Lemma 6.29 (`lemma629_shift`), with
constants depending only on the chart and on `n, λ, M_coeff, κ`. All hypotheses on the data are
used only on `U ∩ Ω̄ ⊆ Ω ∪ T`; the qualitative Hölder continuity of `D²v` on compact parts of
`S ∪ {y₀ = 0}` comes from that of `D²u` on compact subsets of `Ω ∪ T`
(`exists_holderOnWith_iteratedFDeriv_comp_chart_ball`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.NearBoundary

open Set Metric Filter Topology TauCeti.PDE ReactionDiffusionLib.ObliqueProblem.Thm630
open scoped NNReal RealInnerProductSpace

variable {m : ℕ} {α : ℝ≥0} {Ω T : Set (EuclideanSpace ℝ (Fin (m + 1)))}

local notation "Eₘ" => EuclideanSpace ℝ (Fin (m + 1))

/-- The chart inverse maps the closed half ball into `U ∩ Ω̄`, hence into `Ω ∪ T`. -/
theorem mapsTo_chart_Ψ_union (hΩo : IsOpen Ω) (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (hUT : ch.U ∩ frontier Ω ⊆ T) :
    MapsTo ch.Ψ (ball (0 : Eₘ) (2 * ch.ρ) ∩ {y | 0 ≤ y 0}) (Ω ∪ T) := fun _ hy ↦
  chart_inter_closure_subset hΩo ch hUT ⟨ch.hΨ_maps hy.1, (ch.mem_closure_iff_nonneg hy.1).2 hy.2⟩

/-- A function continuous on `Ω ∪ T` is continuous in the chart on the closed half ball. -/
theorem continuousOn_comp_chart_union {F : Type*} [TopologicalSpace F] (hΩo : IsOpen Ω)
    (ch : C2AlphaChart (Nat.succ_pos m) Ω α) (hUT : ch.U ∩ frontier Ω ⊆ T) {g : Eₘ → F}
    (hg : ContinuousOn g (Ω ∪ T)) :
    ContinuousOn (g ∘ ch.Ψ) (ball 0 (2 * ch.ρ) ∩ {y | 0 ≤ y 0}) :=
  hg.comp (ch.hΨ_cd.continuousOn.mono inter_subset_left) (mapsTo_chart_Ψ_union hΩo ch hUT)

/-- If `Du*` is continuous on `Ω ∪ T`, then `Dv*` is continuous on `ball 0 (2ρ) ∩ {y₀ ≥ 0}`. -/
theorem continuousOn_pullbackDu_union (hΩo : IsOpen Ω) (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (hUT : ch.U ∩ frontier Ω ⊆ T) {Du : Eₘ → Eₘ →L[ℝ] ℝ} (hDu : ContinuousOn Du (Ω ∪ T)) :
    ContinuousOn (pullbackDu ch Du) (ball 0 (2 * ch.ρ) ∩ {y | 0 ≤ y 0}) := by
  have h2 : ContinuousOn (fderiv ℝ ch.Ψ) (ball 0 (2 * ch.ρ) ∩ {y : Eₘ | 0 ≤ y 0}) :=
    (ch.hΨ_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono inter_subset_left
  exact (continuousOn_comp_chart_union hΩo ch hUT hDu).clm_comp h2

/-- The pulled-back function `u ∘ Ψ` has a uniformly `α`-Hölder second derivative on each half
ball `ball 0 r ∩ {y₀ > 0}`, `r < 2ρ`. -/
theorem exists_holderOnWith_iteratedFDeriv_comp_chart_ball (hα1 : α ≤ 1) (hΩo : IsOpen Ω)
    (ch : C2AlphaChart (Nat.succ_pos m) Ω α) (hUT : ch.U ∩ frontier Ω ⊆ T) {u : Eₘ → ℝ}
    {Du : Eₘ → Eₘ →L[ℝ] ℝ} (hu2 : ContDiffOn ℝ 2 u Ω)
    (huh : ∀ K ⊆ Ω ∪ T, IsCompact K →
      ∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) (K ∩ Ω))
    (hDuc : ContinuousOn Du (Ω ∪ T)) (hDu : EqOn Du (fderiv ℝ u) Ω) {r : ℝ}
    (hr : r < 2 * ch.ρ) :
    ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 (u ∘ ch.Ψ)) (ball 0 r ∩ HalfSpace m) := by
  set Kc : Set Eₘ := closedBall 0 r ∩ {y | 0 ≤ y 0} with hKcdef
  have hKc : IsCompact Kc := (isCompact_closedBall 0 r).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous)
  have hKc2 : Kc ⊆ ball 0 (2 * ch.ρ) ∩ {y | 0 ≤ y 0} := fun y hy ↦
    ⟨closedBall_subset_ball hr hy.1, hy.2⟩
  set K : Set Eₘ := ch.Ψ '' Kc with hKdef
  have hKcpt : IsCompact K :=
    hKc.image_of_continuousOn (ch.hΨ_cd.continuousOn.mono fun y hy ↦ (hKc2 hy).1)
  have hKsub : K ⊆ Ω ∪ T := by
    rintro _ ⟨y, hy, rfl⟩
    exact mapsTo_chart_Ψ_union hΩo ch hUT (hKc2 hy)
  obtain ⟨K_u, hKu⟩ := huh K hKsub hKcpt
  obtain ⟨B2, hB2, hB2b⟩ := exists_norm_le_of_holderOnWith hKu
    (hKcpt.isBounded.subset inter_subset_left)
  obtain ⟨B1, hB1b⟩ := hKcpt.exists_bound_of_continuousOn (hDuc.mono hKsub)
  set S := ball (0 : Eₘ) r ∩ HalfSpace m with hS
  have hSc : Convex ℝ S := (convex_ball 0 _).inter (convex_sdHalf m)
  have hS2 : ∀ y ∈ S, y ∈ ball (0 : Eₘ) (2 * ch.ρ) := fun y hy ↦ ball_subset_ball hr.le hy.1
  have hmaps : MapsTo ch.Ψ S (K ∩ Ω) := fun y hy ↦
    ⟨⟨y, ⟨ball_subset_closedBall hy.1, le_of_lt (mem_sdHalf.1 hy.2)⟩, rfl⟩,
      (ch.mem_Ω_iff_pos (hS2 y hy)).mpr (by simpa [mem_sdHalf] using hy.2)⟩
  have hM0 : 0 ≤ ch.M := by linarith [ch.hM]
  have hd1 : ∀ x ∈ K ∩ Ω, ‖fderiv ℝ u x‖ ≤ max B1 0 := fun x hx ↦ by
    rw [← hDu hx.2]; exact (hB1b x hx.1).trans (le_max_left _ _)
  have hcdu : ∀ y ∈ S, ContDiffAt ℝ 2 u (ch.Ψ y) := fun y hy ↦
    hu2.contDiffAt (hΩo.mem_nhds (hmaps hy).2)
  have hcdΨ : ∀ y ∈ S, ContDiffAt ℝ 2 ch.Ψ y := fun y hy ↦
    ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds (hS2 y hy))
  have hderiv : ∀ y ∈ S, HasFDerivAt (fun y ↦ fderiv ℝ u (ch.Ψ y))
      ((fderiv ℝ (fderiv ℝ u) (ch.Ψ y)).comp (fderiv ℝ ch.Ψ y)) y := fun y hy ↦
    ((hcdu y hy).hasFDerivAt_fderiv le_rfl).comp y
      ((hcdΨ y hy).differentiableAt two_ne_zero).hasFDerivAt
  have hg1 : HolderOnWith (B2 * ch.M + 2 * max B1 0).toNNReal α
      (fun y ↦ fderiv ℝ u (ch.Ψ y)) S := by
    refine holderOnWith_of_norm_le_of_norm_fderiv_le hSc
      (fun y hy ↦ (hderiv y hy).differentiableAt) (le_max_right _ _) (by positivity)
      (fun y hy ↦ hd1 _ (hmaps hy)) (fun y hy ↦ ?_) hα1
    rw [(hderiv y hy).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ?_ (ch.hΨ_d1 y (hS2 y hy)) (norm_nonneg _) hB2)
    rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]
    exact hB2b _ (hmaps hy)
  have hg2 : HolderOnWith (((K_u * ch.M.toNNReal ^ (α : ℝ) : ℝ≥0) : ℝ)).toNNReal α
      (fun y ↦ iteratedFDeriv ℝ 2 u (ch.Ψ y)) S := by
    rw [Real.toNNReal_coe]
    exact Thm630.holderOnWith_comp_lipschitzOnWith hKu (ch.hΨ_lip.mono hS2) hmaps
  have hf1 : HolderOnWith (ch.M + 2 * ch.M).toNNReal α (fderiv ℝ ch.Ψ) S :=
    holderOnWith_of_norm_le_of_norm_fderiv_le hSc
      (fun y hy ↦ ((ch.hΨ_cd.fderiv_of_isOpen isOpen_ball (by norm_num)).contDiffAt
        (isOpen_ball.mem_nhds (hS2 y hy))).differentiableAt one_ne_zero) hM0 hM0
      (fun y hy ↦ ch.hΨ_d1 y (hS2 y hy))
      (fun y hy ↦ by
        rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]; exact ch.hΨ_d2 y (hS2 y hy)) hα1
  have hf2 : HolderOnWith ((ch.K : ℝ)).toNNReal α (iteratedFDeriv ℝ 2 ch.Ψ) S := by
    rw [Real.toNNReal_coe]
    exact ch.hΨ_hol.mono hS2
  exact ⟨_, holderOnWith_iteratedFDeriv_two_comp (le_max_right B1 0) hB2 (by positivity)
    (by positivity) hM0 hM0 (by positivity) ch.K.coe_nonneg hmaps
    (fun y hy ↦ ⟨hcdu y hy, hcdΨ y hy⟩) (fun x hx ↦ ⟨hd1 x hx, hB2b x hx⟩) hg1 hg2
    (fun y hy ↦ ⟨ch.hΨ_d1 y (hS2 y hy), ch.hΨ_d2 y (hS2 y hy)⟩) hf1 hf2⟩

/-- **The oblique estimate in a chart at a point of a boundary portion.** Under the hypotheses
`NearBoundary.Hyps`, `v = u ∘ Ψ` satisfies `|Dv|, |D²v| ≤ C (M₀ + Mφ + Mf)` and
`|D²v(y) - D²v(y')| ≤ C (M₀ + Mφ + Mf) |y - y'|^α` on `ball 0 ρ ∩ {y₀ > 0}`, with `C` depending
only on the chart and on `m, α, λ, M_coeff, κ`. -/
theorem exists_chart_flat_estimate_portion (h629 : Lemma629) (hα : 0 < α) (hα1 : α < 1)
    (hΩo : IsOpen Ω) (ch : C2AlphaChart (Nat.succ_pos m) Ω α) (hUT : ch.U ∩ frontier Ω ⊆ T)
    {lam Lam M_coeff κ : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M_coeff) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : Eₘ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {b β : Eₘ → Eₘ} {c γ u φ : Eₘ → ℝ}
        {Du : Eₘ → Eₘ →L[ℝ] ℝ} {M₀ Mφ Mf : ℝ},
        Hyps Ω T α lam Lam M_coeff κ a b β c γ u φ Du M₀ Mφ Mf →
        ∀ y ∈ ball (0 : Eₘ) ch.ρ ∩ HalfSpace m,
          ‖fderiv ℝ (u ∘ ch.Ψ) y‖ ≤ C * (M₀ + Mφ + Mf) ∧
          ‖iteratedFDeriv ℝ 2 (u ∘ ch.Ψ) y‖ ≤ C * (M₀ + Mφ + Mf) ∧
          ∀ y' ∈ ball (0 : Eₘ) ch.ρ ∩ HalfSpace m,
            ‖iteratedFDeriv ℝ 2 (u ∘ ch.Ψ) y - iteratedFDeriv ℝ 2 (u ∘ ch.Ψ) y'‖ ≤
              C * (M₀ + Mφ + Mf) * dist y y' ^ (α : ℝ) := by
  have hM1 : 1 ≤ ch.M := ch.hM
  have hM0 : 0 < ch.M := by linarith
  have hK0 : (0 : ℝ) ≤ ch.K := ch.K.coe_nonneg
  have hρ : 0 < ch.ρ := ch.hρ
  obtain ⟨Mpb, hMpb1, hpb⟩ := exists_pullback_coeff_bounds hα1.le ch hM
  set Bβ : ℝ := 128 * ch.M ^ 4 * (ch.M + ch.K) * M_coeff with hBβ
  set Bγ : ℝ := 4 * ch.M ^ 2 * M_coeff with hBγ
  set Lam' : ℝ := Mpb + Bβ + Bγ with hLam'
  have hBβ0 : 0 ≤ Bβ := by positivity
  have hBγ0 : 0 ≤ Bγ := by positivity
  have hMpbL : Mpb ≤ Lam' := by linarith
  have hBβL : Bβ ≤ Lam' := by linarith
  have hBγL : Bγ ≤ Lam' := by linarith
  have hLam'0 : 0 ≤ Lam' := by linarith
  set S := ball (0 : Eₘ) (2 * ch.ρ) ∩ HalfSpace m with hS
  set T' := ball (0 : EuclideanSpace ℝ (Fin m)) (2 * ch.ρ) with hT'
  obtain ⟨C₁, hC₁, hest⟩ := lemma629_shift h629 hα hα1 (lam := lam / ch.M ^ 2) (Lam := Lam')
    (κ := κ / ch.M) (d := diam S) (by positivity) hLam'0 (by positivity) (0 : Eₘ)
  set A : ℝ := 1 + 4 * ch.M ^ 2 + ch.M with hA
  refine ⟨(ch.ρ⁻¹ + 1) ^ 3 * (C₁ * A), by positivity, ?_⟩
  intro a b β c γ u φ Du M₀ Mφ Mf H
  have hM₀0 := H.hM₀
  have hMφ0 := H.hMφ
  have hMf0 := H.hMf
  have hSo : IsOpen S := isOpen_ball.inter (isOpen_sdHalf m)
  have hmaps : MapsTo ch.Ψ S Ω := fun y hy ↦
    (ch.mem_Ω_iff_pos hy.1).mpr (by simpa [mem_sdHalf] using hy.2)
  have hsub : S ∪ shiftFlat m 0 '' T' ⊆ ball 0 (2 * ch.ρ) ∩ {y : Eₘ | 0 ≤ y 0} := by
    rintro y (hy | ⟨x', hx', rfl⟩)
    · exact ⟨hy.1, le_of_lt (mem_sdHalf.1 hy.2)⟩
    · refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, ← flatEmbed_apply, norm_flatEmbed]; exact mem_ball_zero_iff.1 hx'
      · simp [← flatEmbed_apply, flatEmbed_apply_zero]
  -- operator coefficients
  have hEll := pullbackA_uniformlyElliptic ch H.hell
  have hpb' := hpb (a := a) (b := b) (c := c) H.ha H.hb H.hc
  simp only at hpb'
  obtain ⟨hpa, ⟨hpbb, hpbh⟩, hpc⟩ := hpb'
  -- boundary coefficients
  have hβS := c1AlphaBoundOn_pullbackBeta hα1.le hΩo ch hM
    ⟨H.hβ1, fun x hx ↦ (H.hβb x hx).1, fun x hx ↦ (H.hβb x hx).2, H.hβh⟩
  have hβcont : ContinuousOn (pullbackBeta ch β) (ball 0 (2 * ch.ρ) ∩ {y | 0 ≤ y 0}) := by
    have h2 : ContinuousOn (fun y ↦ fderiv ℝ ch.Φ (ch.Ψ y))
        (ball 0 (2 * ch.ρ) ∩ {y : Eₘ | 0 ≤ y 0}) :=
      (ch.hΦ_cd.continuousOn_fderiv_of_isOpen ch.hU (by norm_num)).comp
        (ch.hΨ_cd.continuousOn.mono inter_subset_left) fun y hy ↦ ch.hΨ_maps hy.1
    exact h2.clm_apply (continuousOn_comp_chart_union hΩo ch hUT H.hβc)
  have hβT := components_of_c1AlphaBoundOn isOpen_ball hLam'0
    ((c1AlphaBoundOn_comp_flatEmbed hα hBβ0 hβS hβcont).mono hBβL)
  have hpC : ∀ g : Eₘ → ℝ, pullbackC ch g = g ∘ ch.Ψ := fun g ↦
    funext fun y ↦ pullbackC_apply ch g y
  have hγS := c1AlphaBoundOn_pullbackC hα1.le hΩo ch hM
    ⟨H.hγ1, fun x hx ↦ by rw [Real.norm_eq_abs]; exact (H.hγb x hx).1,
      fun x hx ↦ (H.hγb x hx).2, H.hγh⟩
  have hγT' := (c1AlphaBoundOn_comp_flatEmbed hα hBγ0 hγS
    (by rw [hpC]; exact continuousOn_comp_chart_union hΩo ch hUT H.hγc)).mono hBγL
  have hγT := scalar_of_c1AlphaBoundOn hLam'0 hγT'
  have hφS := c1AlphaBoundOn_pullbackC hα1.le hΩo ch H.hMφ
    ⟨H.hφ1, fun x hx ↦ by rw [Real.norm_eq_abs]; exact (H.hφb x hx).1,
      fun x hx ↦ (H.hφb x hx).2, H.hφh⟩
  have hφT' := c1AlphaBoundOn_comp_flatEmbed hα (by positivity) hφS
    (by rw [hpC]; exact continuousOn_comp_chart_union hΩo ch hUT H.hφc)
  have hφT := scalar_of_c1AlphaBoundOn (by positivity) hφT'
  have hflat : ∀ x' ∈ T', flatEmbed m x' ∈ ball (0 : Eₘ) (2 * ch.ρ) := fun x' hx' ↦ by
    rw [mem_ball_zero_iff, norm_flatEmbed]; exact mem_ball_zero_iff.1 hx'
  have hflatT : ∀ x' ∈ T', ch.Ψ (flatEmbed m x') ∈ frontier Ω ∩ ch.U := fun x' hx' ↦
    ⟨(chart_Ψ_mem_frontier_iff hΩo ch (hflat x' hx')).2 (flatEmbed_apply_zero x'),
      ch.hΨ_maps (hflat x' hx')⟩
  have hκT : ∀ x' ∈ T', κ / ch.M ≤ |pullbackBeta ch β (flatEmbed m x') 0| := by
    intro x' hx'
    refine le_abs_pullbackBeta_apply_zero hΩo ch β hκ.le (hflat x' hx')
      (flatEmbed_apply_zero x') ?_
    have := H.hobl _ (hUT ⟨(hflatT x' hx').2, (hflatT x' hx').1⟩)
    rwa [inner_neg_right, abs_neg] at this
  -- the pulled-back problem
  have hpu2 : ContDiffOn ℝ 2 (u ∘ ch.Ψ) S := H.hu2.comp (ch.hΨ_cd.mono inter_subset_left) hmaps
  have hpL : ∀ y ∈ S, nonDivergenceOp (pullbackA ch a) (pullbackB ch a b) (pullbackC ch c)
      (u ∘ ch.Ψ) y = nonDivergenceOp a b c u (ch.Ψ y) := fun y hy ↦
    pullback_nonDivergenceOp_eq ch hΩo H.hu2 hy
  have hpDu := pullbackDu_eqOn_fderiv hΩo ch (H.hu2.differentiableOn two_ne_zero) H.hDu
  have hpDuc := continuousOn_pullbackDu_union hΩo ch hUT H.hDuc
  have hpbc : ∀ y ∈ ball (0 : Eₘ) (2 * ch.ρ), y 0 = 0 →
      pullbackDu ch Du y (pullbackBeta ch β y) + pullbackC ch γ y * (u ∘ ch.Ψ) y =
        pullbackC ch φ y := fun y hy hy0 ↦
    pullback_oblique_boundary_eq hΩo ch (fun x hx ↦ H.hbc x (hUT ⟨hx.2, hx.1⟩)) hy hy0
  have hfS0 : ∀ y ∈ S, |nonDivergenceOp (pullbackA ch a) (pullbackB ch a b) (pullbackC ch c)
      (u ∘ ch.Ψ) y| ≤ ch.M * Mf := fun y hy ↦ by
    rw [hpL y hy]
    exact (H.hf0 _ (hmaps hy)).trans (le_mul_of_one_le_left H.hMf hM1)
  have hfSh : HolderOnWith (ch.M * Mf).toNNReal α (nonDivergenceOp (pullbackA ch a)
      (pullbackB ch a b) (pullbackC ch c) (u ∘ ch.Ψ)) S := by
    refine HolderOnWith.of_dist_le fun y hy y' hy' ↦ ?_
    rw [hpL y hy, hpL y' hy', Real.coe_toNNReal _ (by positivity)]
    have h1 := H.hfh.dist_le (hmaps hy) (hmaps hy')
    rw [Real.coe_toNNReal _ H.hMf] at h1
    have h2 := (ch.hΨ_lip.mono inter_subset_left).dist_le_mul y hy y' hy'
    rw [Real.coe_toNNReal _ hM0.le] at h2
    have h3 : dist (ch.Ψ y) (ch.Ψ y') ^ (α : ℝ) ≤ ch.M * dist y y' ^ (α : ℝ) := by
      refine (Real.rpow_le_rpow dist_nonneg h2 α.coe_nonneg).trans ?_
      rw [Real.mul_rpow hM0.le dist_nonneg]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc ch.M ^ (α : ℝ) ≤ ch.M ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hM1 (by exact_mod_cast hα1.le)
        _ = ch.M := Real.rpow_one _
    calc _ ≤ Mf * dist (ch.Ψ y) (ch.Ψ y') ^ (α : ℝ) := h1
      _ ≤ Mf * (ch.M * dist y y' ^ (α : ℝ)) := mul_le_mul_of_nonneg_left h3 H.hMf
      _ = ch.M * Mf * dist y y' ^ (α : ℝ) := by ring
  have hEll' := (uniformlyEllipticOn_iff.1 hEll).2.2
  have key := @hest S T' (pullbackA ch a) (pullbackB ch a b) (pullbackC ch c) (u ∘ ch.Ψ)
    (fun x' ↦ pullbackBeta ch β (flatEmbed m x')) (fun x' ↦ pullbackC ch γ (flatEmbed m x'))
    (fun x' ↦ pullbackC ch φ (flatEmbed m x')) (pullbackDu ch Du) M₀
    (4 * ch.M ^ 2 * Mφ) (ch.M * Mf)
    hSo (isBounded_ball.subset inter_subset_left) rfl
    (fun y hy ↦ by simpa [mem_sdHalf] using hy.2) isOpen_ball
    flatEmbed_image_subset_frontier
    (fun y hy ξ ↦ by have := (hEll' hy).1 ξ; rwa [toQuadraticForm'_eq_sum] at this)
    (fun p q ↦ ⟨fun y hy ↦ ((hpa p q).1 y hy).trans hMpbL,
      (hpa p q).2.mono_const (Real.toNNReal_le_toNNReal hMpbL)⟩)
    (fun i ↦ ⟨fun y hy ↦ ((components_of_norm_holder hpbb hpbh i).1 y hy).trans hMpbL,
      (components_of_norm_holder hpbb hpbh i).2.mono_const (Real.toNNReal_le_toNNReal hMpbL)⟩)
    ⟨fun y hy ↦ (hpc.1 y hy).trans hMpbL, hpc.2.mono_const (Real.toNNReal_le_toNNReal hMpbL)⟩
    (c1AlphaBoundOn_comp_flatEmbed hα hBβ0 hβS hβcont).1 hβT
    hγT'.1 hγT.1 hγT.2 hκT H.hM₀ (by positivity) (by positivity)
    ((continuousOn_comp_chart_union hΩo ch hUT H.huc).mono hsub) hpu2
    (fun K hK hKc ↦ by
      obtain ⟨r', hr', hKr'⟩ := exists_lt_subset_ball hKc.isClosed
        (hK.trans (hsub.trans inter_subset_left))
      obtain ⟨K', hK'⟩ := exists_holderOnWith_iteratedFDeriv_comp_chart_ball hα1.le hΩo ch hUT
        H.hu2 H.huh H.hDuc H.hDu hr'
      exact ⟨K', hK'.mono fun y hy ↦ ⟨hKr' hy.1, hy.2.2⟩⟩)
    (hpDuc.mono hsub) hpDu (fun y hy ↦ H.hu0 _ (hmaps hy)) hφT'.1 hφT.1 hφT.2
    (fun x' hx' ↦ by
      rw [add_comm]
      exact hpbc _ (hflat x' hx') (flatEmbed_apply_zero x'))
    hfS0 hfSh
  -- conclusion on the smaller half ball
  set Q := M₀ + Mφ + Mf with hQ
  have hS'Q : M₀ + 4 * ch.M ^ 2 * Mφ + ch.M * Mf ≤ A * Q := by
    have h1 : 0 ≤ (4 * ch.M ^ 2 + ch.M) * M₀ := by positivity
    have h2 : 0 ≤ (1 + ch.M) * Mφ := by positivity
    have h3 : 0 ≤ (1 + 4 * ch.M ^ 2) * Mf := by positivity
    have : A * Q - (M₀ + 4 * ch.M ^ 2 * Mφ + ch.M * Mf) =
        (4 * ch.M ^ 2 + ch.M) * M₀ + (1 + ch.M) * Mφ + (1 + 4 * ch.M ^ 2) * Mf := by
      rw [hA, hQ]; ring
    linarith
  have hfin : ∀ X : ℝ, X ≤ (ch.ρ⁻¹ + 1) ^ 3 * (C₁ * (M₀ + 4 * ch.M ^ 2 * Mφ + ch.M * Mf)) →
      X ≤ (ch.ρ⁻¹ + 1) ^ 3 * (C₁ * A) * Q := fun X hX ↦ by
    refine hX.trans ?_
    calc (ch.ρ⁻¹ + 1) ^ 3 * (C₁ * (M₀ + 4 * ch.M ^ 2 * Mφ + ch.M * Mf))
        ≤ (ch.ρ⁻¹ + 1) ^ 3 * (C₁ * (A * Q)) := by gcongr
      _ = (ch.ρ⁻¹ + 1) ^ 3 * (C₁ * A) * Q := by ring
  have hδ : ∀ y ∈ ball (0 : Eₘ) ch.ρ ∩ HalfSpace m, y ∈ S ∧ ch.ρ ≤ flatDist S T' 0 y := by
    intro y hy
    have hyρ := mem_ball_zero_iff.1 hy.1
    refine ⟨⟨mem_ball_zero_iff.2 (by linarith), hy.2⟩, ?_⟩
    have := le_flatDist_halfBall (m := m) (by positivity : 0 < 2 * ch.ρ)
      (show ‖y‖ < 2 * ch.ρ / 2 by linarith)
    rwa [show 2 * ch.ρ / 2 = ch.ρ by ring] at this
  intro y hy
  obtain ⟨hyS, hyδ⟩ := hδ y hy
  obtain ⟨k1, k2, k3⟩ := key y hyS
  refine ⟨hfin _ (le_of_rpow_mul_le hρ hyδ zero_le_one (by norm_num) (norm_nonneg _)
      (by rwa [Real.rpow_one])), hfin _ (le_of_rpow_mul_le hρ hyδ zero_le_two
      (by norm_num) (norm_nonneg _) (by rwa [Real.rpow_two])), fun y' hy' ↦ ?_⟩
  obtain ⟨hy'S, hy'δ⟩ := hδ y' hy'
  have h := le_of_rpow_mul_le hρ (le_min hyδ hy'δ) (by positivity)
    (by linarith [show (α : ℝ) < 1 from hα1]) (norm_nonneg _) (k3 y' hy'S)
  refine h.trans ?_
  calc (ch.ρ⁻¹ + 1) ^ 3 * (C₁ * (M₀ + 4 * ch.M ^ 2 * Mφ + ch.M * Mf) * dist y y' ^ (α : ℝ))
      ≤ (ch.ρ⁻¹ + 1) ^ 3 * (C₁ * (A * Q) * dist y y' ^ (α : ℝ)) := by gcongr
    _ = (ch.ρ⁻¹ + 1) ^ 3 * (C₁ * A) * Q * dist y y' ^ (α : ℝ) := by ring

end ReactionDiffusionLib.ObliqueProblem.NearBoundary
