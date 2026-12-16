/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.FlatGeometry
public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Helpers
public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Composition
public import ReactionDiffusionLib.ObliqueProblem.Internal.ChartPullback.Problem

/-!
# The oblique estimate in a boundary chart

Let `ch` be a `C^{2,α}` boundary chart of `Ω` (PaperLib's `C2AlphaChart`, flattening `∂Ω` to
`{y₀ = 0}` on `ball 0 (2ρ)`), and let the data satisfy the hypotheses of Gilbarg–Trudinger
Theorem 6.30 (`Hyps630`). The pulled-back problem for `v = u ∘ Ψ` on the half ball
`S = ball 0 (2ρ) ∩ {y₀ > 0}`, with flat portion `ball 0 (2ρ) ∩ {y₀ = 0}`, satisfies the
hypotheses of Lemma 6.29 (in the zeroth-coordinate form `lemma629_shift`) with constants
depending only on the chart and on `n, λ, Λ, κ`:

* ellipticity and coefficient bounds from PaperLib's `pullbackA_uniformlyElliptic` and
  `exists_pullback_coeff_bounds`;
* the boundary coefficients `β̃ = DΦ(Ψ) β(Ψ)`, `γ ∘ Ψ`, `φ ∘ Ψ` restricted to the flat portion,
  with their `C^{1,α}` bounds (`c1AlphaBoundOn_pullbackBeta`, `c1AlphaBoundOn_pullbackC` and the
  trace lemma `c1AlphaBoundOn_comp_flatEmbed`);
* obliqueness `|β̃₀| ≥ κ / M` (`le_abs_pullbackBeta_apply_zero`).

Lemma 6.29 then bounds `Dv`, `D²v` and the Hölder quotient of `D²v` on the smaller half ball
`ball 0 ρ ∩ {y₀ > 0}`, where the distance to the curved part of the boundary is at least `ρ`
(`exists_chart_flat_estimate`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm630

open Set Metric Filter Topology TauCeti.PDE
open scoped NNReal RealInnerProductSpace

variable {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}

local notation "Eₘ" => EuclideanSpace ℝ (Fin (m + 1))

/-- The pulled-back function `u ∘ Ψ` has a uniformly `α`-Hölder second derivative on the half
ball. -/
theorem exists_holderOnWith_iteratedFDeriv_comp_chart (hα1 : α ≤ 1) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (ch : C2AlphaChart (Nat.succ_pos m) Ω α) {u : Eₘ → ℝ}
    {Du : Eₘ → Eₘ →L[ℝ] ℝ} (hu2 : ContDiffOn ℝ 2 u Ω)
    (huh : ∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω)
    (hDuc : ContinuousOn Du (closure Ω)) (hDu : EqOn Du (fderiv ℝ u) Ω) :
    ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 (u ∘ ch.Ψ))
      (ball 0 (2 * ch.ρ) ∩ HalfSpace m) := by
  obtain ⟨K_u, hKu⟩ := huh
  obtain ⟨B2, hB2, hB2b⟩ := exists_norm_le_of_holderOnWith hKu hΩb
  obtain ⟨B1, hB1b⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hDuc
  set S := ball (0 : Eₘ) (2 * ch.ρ) ∩ HalfSpace m with hS
  have hSc : Convex ℝ S := (convex_ball 0 _).inter (convex_sdHalf m)
  have hmaps : MapsTo ch.Ψ S Ω := fun y hy ↦
    (ch.mem_Ω_iff_pos hy.1).mpr (by simpa [mem_sdHalf] using hy.2)
  have hM0 : 0 ≤ ch.M := by linarith [ch.hM]
  have hd1 : ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ max B1 0 := fun x hx ↦ by
    rw [← hDu hx]; exact (hB1b x (subset_closure hx)).trans (le_max_left _ _)
  have hcdu : ∀ y ∈ S, ContDiffAt ℝ 2 u (ch.Ψ y) := fun y hy ↦
    hu2.contDiffAt (hΩo.mem_nhds (hmaps hy))
  have hcdΨ : ∀ y ∈ S, ContDiffAt ℝ 2 ch.Ψ y := fun y hy ↦
    ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds hy.1)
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
      (mul_le_mul ?_ (ch.hΨ_d1 y hy.1) (norm_nonneg _) hB2)
    rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]
    exact hB2b _ (hmaps hy)
  have hg2 : HolderOnWith (((K_u * ch.M.toNNReal ^ (α : ℝ) : ℝ≥0) : ℝ)).toNNReal α
      (fun y ↦ iteratedFDeriv ℝ 2 u (ch.Ψ y)) S := by
    rw [Real.toNNReal_coe]
    exact holderOnWith_comp_lipschitzOnWith hKu (ch.hΨ_lip.mono inter_subset_left) hmaps
  have hf1 : HolderOnWith (ch.M + 2 * ch.M).toNNReal α (fderiv ℝ ch.Ψ) S :=
    holderOnWith_of_norm_le_of_norm_fderiv_le hSc
      (fun y hy ↦ ((ch.hΨ_cd.fderiv_of_isOpen isOpen_ball (by norm_num)).contDiffAt
        (isOpen_ball.mem_nhds hy.1)).differentiableAt one_ne_zero) hM0 hM0
      (fun y hy ↦ ch.hΨ_d1 y hy.1)
      (fun y hy ↦ by rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]; exact ch.hΨ_d2 y hy.1) hα1
  have hf2 : HolderOnWith ((ch.K : ℝ)).toNNReal α (iteratedFDeriv ℝ 2 ch.Ψ) S := by
    rw [Real.toNNReal_coe]
    exact ch.hΨ_hol.mono inter_subset_left
  exact ⟨_, holderOnWith_iteratedFDeriv_two_comp (le_max_right B1 0) hB2 (by positivity)
    (by positivity) hM0 hM0 (by positivity) ch.K.coe_nonneg hmaps
    (fun y hy ↦ ⟨hcdu y hy, hcdΨ y hy⟩) (fun x hx ↦ ⟨hd1 x hx, hB2b x hx⟩) hg1 hg2
    (fun y hy ↦ ⟨ch.hΨ_d1 y hy.1, ch.hΨ_d2 y hy.1⟩) hf1 hf2⟩

/-- **The oblique estimate near a boundary point, in the chart.** Under the hypotheses of
Theorem 6.30, `v = u ∘ Ψ` satisfies `|Dv|, |D²v| ≤ C (M₀ + Mφ + Mf)` and
`|D²v(y) - D²v(y')| ≤ C (M₀ + Mφ + Mf) |y - y'|^α` on `ball 0 ρ ∩ {y₀ > 0}`, with `C` depending
only on the chart and on `m, α, λ, Λ, κ`. -/
theorem exists_chart_flat_estimate (h629 : Lemma629) (hα : 0 < α) (hα1 : α < 1)
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {lam Lam κ : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : Eₘ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {b β : Eₘ → Eₘ} {c γ u φ : Eₘ → ℝ}
        {Du : Eₘ → Eₘ →L[ℝ] ℝ} {M₀ Mφ Mf : ℝ},
        Hyps630 Ω α lam Lam κ a b β c γ u φ Du M₀ Mφ Mf →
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
  set n1 : ℝ := ((m + 1 : ℕ) : ℝ) with hn1
  have hn1_1 : 1 ≤ n1 := by rw [hn1]; push_cast; linarith [m.cast_nonneg (α := ℝ)]
  have hLamMco : Lam ≤ n1 * Lam := le_mul_of_one_le_left hLam hn1_1
  obtain ⟨Mpb, hMpb1, hpb⟩ :=
    exists_pullback_coeff_bounds hα1.le ch (show 0 ≤ n1 * Lam by positivity)
  set Bβ : ℝ := 128 * ch.M ^ 4 * (ch.M + ch.K) * (n1 * (n1 + 1) * Lam) with hBβ
  set Bγ : ℝ := 4 * ch.M ^ 2 * ((n1 + 1) * Lam) with hBγ
  set Lam' : ℝ := Mpb + Bβ + Bγ with hLam'
  have hBβ0 : 0 ≤ Bβ := by positivity
  have hBγ0 : 0 ≤ Bγ := by positivity
  have hMpbL : Mpb ≤ Lam' := by linarith
  have hBβL : Bβ ≤ Lam' := by linarith
  have hBγL : Bγ ≤ Lam' := by linarith
  set S := ball (0 : Eₘ) (2 * ch.ρ) ∩ HalfSpace m with hS
  set T := ball (0 : EuclideanSpace ℝ (Fin m)) (2 * ch.ρ) with hT
  obtain ⟨C₁, hC₁, hest⟩ := lemma629_shift h629 hα hα1 (lam := lam / ch.M ^ 2) (Lam := Lam')
    (κ := κ / ch.M) (d := diam S) (by positivity) (by positivity) (by positivity) (0 : Eₘ)
  set A : ℝ := 1 + 4 * ch.M ^ 2 * (n1 + 1) + ch.M with hA
  refine ⟨(ch.ρ⁻¹ + 1) ^ 3 * (C₁ * A), by positivity, ?_⟩
  intro a b β c γ u φ Du M₀ Mφ Mf H
  have hM₀0 := H.hM₀
  have hMφ0 := H.hMφ
  have hMf0 := H.hMf
  have hSo : IsOpen S := isOpen_ball.inter (isOpen_sdHalf m)
  have hmaps : MapsTo ch.Ψ S Ω := fun y hy ↦
    (ch.mem_Ω_iff_pos hy.1).mpr (by simpa [mem_sdHalf] using hy.2)
  have hsub : S ∪ shiftFlat m 0 '' T ⊆ ball 0 (2 * ch.ρ) ∩ {y : Eₘ | 0 ≤ y 0} := by
    rintro y (hy | ⟨x', hx', rfl⟩)
    · exact ⟨hy.1, le_of_lt (mem_sdHalf.1 hy.2)⟩
    · refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, ← flatEmbed_apply, norm_flatEmbed]; exact mem_ball_zero_iff.1 hx'
      · simp [← flatEmbed_apply, flatEmbed_apply_zero]
  -- operator coefficients
  have hEll := pullbackA_uniformlyElliptic ch
    (uniformlyEllipticOn_of_entries hlam hLam H.hell fun i j x hx ↦ (H.ha i j).1 x hx)
  have hbn := norm_holder_of_components (α := α) hLam H.hb
  have hpb' := hpb (a := a) (b := b) (c := c)
    (fun i j ↦ ⟨fun x hx ↦ ((H.ha i j).1 x hx).trans hLamMco,
      (H.ha i j).2.mono_const (Real.toNNReal_le_toNNReal hLamMco)⟩) hbn
    ⟨fun x hx ↦ (H.hc.1 x hx).trans hLamMco, H.hc.2.mono_const (Real.toNNReal_le_toNNReal hLamMco)⟩
  simp only at hpb'
  obtain ⟨hpa, ⟨hpbb, hpbh⟩, hpc⟩ := hpb'
  -- boundary coefficients
  have hβS := c1AlphaBoundOn_pullbackBeta hα1.le hΩo ch (by positivity)
    (c1AlphaBoundOn_of_components hΩo hLam H.hβ1 H.hβ)
  have hβcont : ContinuousOn (pullbackBeta ch β) (ball 0 (2 * ch.ρ) ∩ {y | 0 ≤ y 0}) := by
    have h1 : ContinuousOn (fun y ↦ β (ch.Ψ y)) (ball 0 (2 * ch.ρ) ∩ {y : Eₘ | 0 ≤ y 0}) :=
      H.hβc.comp (ch.hΨ_cd.continuousOn.mono inter_subset_left)
        fun y hy ↦ (ch.mem_closure_iff_nonneg hy.1).2 hy.2
    have h2 : ContinuousOn (fun y ↦ fderiv ℝ ch.Φ (ch.Ψ y))
        (ball 0 (2 * ch.ρ) ∩ {y : Eₘ | 0 ≤ y 0}) :=
      (ch.hΦ_cd.continuousOn_fderiv_of_isOpen ch.hU (by norm_num)).comp
        (ch.hΨ_cd.continuousOn.mono inter_subset_left) fun y hy ↦ ch.hΨ_maps hy.1
    exact h2.clm_apply h1
  have hβT := components_of_c1AlphaBoundOn isOpen_ball (by positivity)
    ((c1AlphaBoundOn_comp_flatEmbed hα hBβ0 hβS hβcont).mono hBβL)
  have hpC : ∀ g : Eₘ → ℝ, pullbackC ch g = g ∘ ch.Ψ := fun g ↦
    funext fun y ↦ pullbackC_apply ch g y
  have hγS := c1AlphaBoundOn_pullbackC hα1.le hΩo ch (by positivity)
    (c1AlphaBoundOn_of_scalar hLam H.hγ1 H.hγ0 H.hγd)
  have hγT' := (c1AlphaBoundOn_comp_flatEmbed hα hBγ0 hγS
    (by rw [hpC]; exact continuousOn_comp_chart ch H.hγc)).mono hBγL
  have hγT := scalar_of_c1AlphaBoundOn (by positivity) hγT'
  have hφS := c1AlphaBoundOn_pullbackC hα1.le hΩo ch (by positivity)
    (c1AlphaBoundOn_of_scalar H.hMφ H.hφ1 H.hφ0 H.hφd)
  have hφT' := c1AlphaBoundOn_comp_flatEmbed hα (by positivity) hφS
    (by rw [hpC]; exact continuousOn_comp_chart ch H.hφc)
  have hφT := scalar_of_c1AlphaBoundOn (by positivity) hφT'
  have hflat : ∀ x' ∈ T, flatEmbed m x' ∈ ball (0 : Eₘ) (2 * ch.ρ) := fun x' hx' ↦ by
    rw [mem_ball_zero_iff, norm_flatEmbed]; exact mem_ball_zero_iff.1 hx'
  have hκT : ∀ x' ∈ T, κ / ch.M ≤ |pullbackBeta ch β (flatEmbed m x') 0| := by
    intro x' hx'
    refine le_abs_pullbackBeta_apply_zero hΩo ch β hκ.le (hflat x' hx')
      (flatEmbed_apply_zero x') ?_
    have := H.hobl _ ((chart_Ψ_mem_frontier_iff hΩo ch (hflat x' hx')).2
      (flatEmbed_apply_zero x'))
    rwa [inner_neg_right, abs_neg] at this
  -- the pulled-back problem
  obtain ⟨hpu2, hpL, hpDu, hpDuc, hpbc⟩ := pullback_obliqueProblem hΩo ch
    (f := nonDivergenceOp a b c u) (ψ := φ) H.hu2 (fun x _ ↦ rfl) H.hDu H.hDuc
    (fun x hx ↦ by rw [add_comm]; exact H.hbc x hx.1)
  have hfS0 : ∀ y ∈ S, |nonDivergenceOp (pullbackA ch a) (pullbackB ch a b) (pullbackC ch c)
      (u ∘ ch.Ψ) y| ≤ ch.M * Mf := fun y hy ↦ by
    rw [hpL y hy, pullbackC_apply]
    exact (H.hf0 _ (hmaps hy)).trans (le_mul_of_one_le_left H.hMf hM1)
  have hfSh : HolderOnWith (ch.M * Mf).toNNReal α (nonDivergenceOp (pullbackA ch a)
      (pullbackB ch a b) (pullbackC ch c) (u ∘ ch.Ψ)) S := by
    refine HolderOnWith.of_dist_le fun y hy y' hy' ↦ ?_
    rw [hpL y hy, hpL y' hy', pullbackC_apply, pullbackC_apply,
      Real.coe_toNNReal _ (by positivity)]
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
  have key := @hest S T (pullbackA ch a) (pullbackB ch a b) (pullbackC ch c) (u ∘ ch.Ψ)
    (fun x' ↦ pullbackBeta ch β (flatEmbed m x')) (fun x' ↦ pullbackC ch γ (flatEmbed m x'))
    (fun x' ↦ pullbackC ch φ (flatEmbed m x')) (pullbackDu ch Du) M₀
    (4 * ch.M ^ 2 * ((n1 + 1) * Mφ)) (ch.M * Mf)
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
    ((continuousOn_comp_chart ch H.huc).mono hsub) hpu2
    (fun K _ _ ↦ by
      obtain ⟨K', hK'⟩ := exists_holderOnWith_iteratedFDeriv_comp_chart hα1.le hΩo hΩb ch H.hu2
        H.huh H.hDuc H.hDu
      exact ⟨K', hK'.mono inter_subset_right⟩)
    (hpDuc.mono hsub) hpDu (fun y hy ↦ H.hu0 _ (hmaps hy)) hφT'.1 hφT.1 hφT.2
    (fun x' hx' ↦ by
      rw [add_comm]
      exact hpbc _ (hflat x' hx') (flatEmbed_apply_zero x'))
    hfS0 hfSh
  -- conclusion on the smaller half ball
  set Q := M₀ + Mφ + Mf with hQ
  have hQ0 : 0 ≤ Q := by have := H.hM₀; have := H.hMφ; have := H.hMf; positivity
  have hS'Q : M₀ + 4 * ch.M ^ 2 * ((n1 + 1) * Mφ) + ch.M * Mf ≤ A * Q := by
    have h1 : 0 ≤ (4 * ch.M ^ 2 * (n1 + 1) + ch.M) * M₀ := by have := H.hM₀; positivity
    have h2 : 0 ≤ (1 + ch.M) * Mφ := by have := H.hMφ; positivity
    have h3 : 0 ≤ (1 + 4 * ch.M ^ 2 * (n1 + 1)) * Mf := by have := H.hMf; positivity
    have : A * Q - (M₀ + 4 * ch.M ^ 2 * ((n1 + 1) * Mφ) + ch.M * Mf) =
        (4 * ch.M ^ 2 * (n1 + 1) + ch.M) * M₀ + (1 + ch.M) * Mφ +
          (1 + 4 * ch.M ^ 2 * (n1 + 1)) * Mf := by rw [hA, hQ]; ring
    linarith
  have hfin : ∀ X : ℝ, X ≤ (ch.ρ⁻¹ + 1) ^ 3 *
      (C₁ * (M₀ + 4 * ch.M ^ 2 * ((n1 + 1) * Mφ) + ch.M * Mf)) →
      X ≤ (ch.ρ⁻¹ + 1) ^ 3 * (C₁ * A) * Q := fun X hX ↦ by
    refine hX.trans ?_
    calc (ch.ρ⁻¹ + 1) ^ 3 * (C₁ * (M₀ + 4 * ch.M ^ 2 * ((n1 + 1) * Mφ) + ch.M * Mf))
        ≤ (ch.ρ⁻¹ + 1) ^ 3 * (C₁ * (A * Q)) := by gcongr
      _ = (ch.ρ⁻¹ + 1) ^ 3 * (C₁ * A) * Q := by ring
  have hδ : ∀ y ∈ ball (0 : Eₘ) ch.ρ ∩ HalfSpace m, y ∈ S ∧ ch.ρ ≤ flatDist S T 0 y := by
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
  calc (ch.ρ⁻¹ + 1) ^ 3 * (C₁ * (M₀ + 4 * ch.M ^ 2 * ((n1 + 1) * Mφ) + ch.M * Mf) *
        dist y y' ^ (α : ℝ))
      ≤ (ch.ρ⁻¹ + 1) ^ 3 * (C₁ * (A * Q) * dist y y' ^ (α : ℝ)) := by gcongr
    _ = (ch.ρ⁻¹ + 1) ^ 3 * (C₁ * A) * Q * dist y y' ^ (α : ℝ) := by ring

end ReactionDiffusionLib.ObliqueProblem.Thm630
