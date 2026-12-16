/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.ChartInput

/-!
# The oblique estimate near a boundary point

Pushing the chart estimate `exists_chart_flat_estimate` forward through `Φ`
(`u = (u ∘ Ψ) ∘ Φ` on the chart domain `U`), we obtain bounds on `Du`, `D²u` and the Hölder
seminorm of `D²u` on `ch.subDomain ρ ∩ Ω = U ∩ Φ⁻¹(ball 0 ρ) ∩ Ω`, a relative neighbourhood of
the chart centre in `Ω` (`exists_chart_local_estimate`). This is the boundary part of the proof
of Gilbarg–Trudinger Theorem 6.30 ("a repetition of the arguments in Lemma 6.5").
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm630

open Set Metric Filter Topology TauCeti.PDE
open scoped NNReal

variable {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}

local notation "Eₘ" => EuclideanSpace ℝ (Fin (m + 1))

/-- A bounded function that is Lipschitz on `s` is `α`-Hölder on `s` (`α ≤ 1`). -/
theorem holderOnWith_of_lipschitz_bound {X Y : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup Y] {f : X → Y} {s : Set X} {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hα1 : α ≤ 1) (hlip : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ L * dist x y)
    (hb : ∀ x ∈ s, ‖f x‖ ≤ B) : HolderOnWith (L + 2 * B).toNNReal α f s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  have hd := dist_nonneg (x := x) (y := y)
  rcases le_or_gt (dist x y) 1 with h1 | h1
  · have hp : dist x y ≤ dist x y ^ (α : ℝ) := by
      rcases hd.lt_or_eq with hpos | hzero
      · simpa using Real.rpow_le_rpow_of_exponent_ge hpos h1
          (show (α : ℝ) ≤ 1 by exact_mod_cast hα1)
      · rw [← hzero]; exact Real.rpow_nonneg le_rfl _
    have : 0 ≤ 2 * B * dist x y ^ (α : ℝ) := by positivity
    nlinarith [hlip x hx y hy, mul_le_mul_of_nonneg_left hp hL]
  · have hp : 1 ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow h1.le α.coe_nonneg
    have h2 : dist (f x) (f y) ≤ 2 * B := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb x hx, hb y hy])
    have : 0 ≤ L * dist x y ^ (α : ℝ) := by positivity
    nlinarith

/-- `DΦ` is Lipschitz on the chart domain, with constant `M³`. -/
theorem dist_fderiv_chart_Φ_le (ch : C2AlphaChart (Nat.succ_pos m) Ω α) {x y : Eₘ}
    (hx : x ∈ ch.U) (hy : y ∈ ch.U) :
    dist (fderiv ℝ ch.Φ x) (fderiv ℝ ch.Φ y) ≤ ch.M ^ 3 * dist x y := by
  have hM0 : 0 ≤ ch.M := by linarith [ch.hM]
  have hdiff : ∀ z ∈ ball (0 : Eₘ) (2 * ch.ρ), HasFDerivAt (fun z ↦ fderiv ℝ ch.Φ (ch.Ψ z))
      ((fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ z)).comp (fderiv ℝ ch.Ψ z)) z := fun z hz ↦
    ((ch.hΦ_cd.contDiffAt (ch.hU.mem_nhds (ch.hΨ_maps hz))).hasFDerivAt_fderiv le_rfl).comp z
      ((ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt two_ne_zero).hasFDerivAt
  have hb : ∀ z ∈ ball (0 : Eₘ) (2 * ch.ρ),
      ‖fderiv ℝ (fun z ↦ fderiv ℝ ch.Φ (ch.Ψ z)) z‖ ≤ ch.M ^ 2 := fun z hz ↦ by
    rw [(hdiff z hz).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two, sq]
    exact mul_le_mul (ch.hΦ_d2 _ (ch.hΨ_maps hz)) (ch.hΨ_d1 z hz) (norm_nonneg _) hM0
  have h1 := (convex_ball (0 : Eₘ) (2 * ch.ρ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hdiff z hz).differentiableAt) hb (ch.hΦ_maps hy) (ch.hΦ_maps hx)
  rw [ch.hLeft hx, ch.hLeft hy] at h1
  have h2 := ch.hΦ_lip.dist_le_mul x hx y hy
  rw [Real.coe_toNNReal _ hM0] at h2
  rw [dist_eq_norm]
  refine h1.trans ?_
  rw [← dist_eq_norm]
  calc ch.M ^ 2 * dist (ch.Φ x) (ch.Φ y) ≤ ch.M ^ 2 * (ch.M * dist x y) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ch.M ^ 3 * dist x y := by ring

/-- **The oblique estimate near a boundary point.** Under the hypotheses of Theorem 6.30, on
`W = ch.subDomain ρ ∩ Ω`: `|Du|, |D²u| ≤ C (M₀ + Mφ + Mf)` and `D²u` is `α`-Hölder with constant
`C (M₀ + Mφ + Mf)`, where `C` depends only on the chart and on `m, α, λ, Λ, κ`. -/
theorem exists_chart_local_estimate (h629 : Lemma629) (hα : 0 < α) (hα1 : α < 1)
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {lam Lam κ : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : Eₘ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {b β : Eₘ → Eₘ} {c γ u φ : Eₘ → ℝ}
        {Du : Eₘ → Eₘ →L[ℝ] ℝ} {M₀ Mφ Mf : ℝ},
        Hyps630 Ω α lam Lam κ a b β c γ u φ Du M₀ Mφ Mf →
        (∀ x ∈ ch.subDomain ch.ρ ∩ Ω, ‖fderiv ℝ u x‖ ≤ C * (M₀ + Mφ + Mf) ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + Mφ + Mf)) ∧
        HolderOnWith (C * (M₀ + Mφ + Mf)).toNNReal α (iteratedFDeriv ℝ 2 u)
          (ch.subDomain ch.ρ ∩ Ω) := by
  obtain ⟨C₂, hC₂, hfl⟩ := exists_chart_flat_estimate h629 hα hα1 hΩo hΩb ch hlam hLam hκ
  have hM1 : 1 ≤ ch.M := ch.hM
  have hM0 : 0 ≤ ch.M := by linarith
  have hK0 : (0 : ℝ) ≤ ch.K := ch.K.coe_nonneg
  have hρ : 0 < ch.ρ := ch.hρ
  set Bc : ℝ := ch.M * ch.M ^ 2 + 2 * ch.M * (ch.M ^ 3 + 2 * ch.M) + (ch.M + 2) * ch.M + ch.K
    with hBc
  refine ⟨C₂ * (ch.M ^ 2 + ch.M + Bc), by positivity, ?_⟩
  intro a b β c γ u φ Du M₀ Mφ Mf H
  have hQ0 : 0 ≤ M₀ + Mφ + Mf := by have := H.hM₀; have := H.hMφ; have := H.hMf; positivity
  set Q := C₂ * (M₀ + Mφ + Mf) with hQ
  have hQ0' : 0 ≤ Q := by positivity
  set v := u ∘ ch.Ψ with hv
  set Sρ := ball (0 : Eₘ) ch.ρ ∩ HalfSpace m with hSρ
  set W := ch.subDomain ch.ρ ∩ Ω with hW
  have hSρc : Convex ℝ Sρ := (convex_ball 0 _).inter (convex_sdHalf m)
  have hSρ2 : ∀ y ∈ Sρ, y ∈ ball (0 : Eₘ) (2 * ch.ρ) ∩ HalfSpace m := fun y hy ↦
    ⟨ball_subset_ball (by linarith) hy.1, hy.2⟩
  have hvS : ∀ y ∈ ball (0 : Eₘ) (2 * ch.ρ) ∩ HalfSpace m, ContDiffAt ℝ 2 v y := fun y hy ↦
    (H.hu2.contDiffAt (hΩo.mem_nhds ((ch.mem_Ω_iff_pos hy.1).mpr
      (by simpa [mem_sdHalf] using hy.2)))).comp y
      (ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds hy.1))
  have hWU : ∀ x ∈ W, x ∈ ch.U := fun x hx ↦ ch.subDomain_subset _ hx.1
  have hΦW : MapsTo ch.Φ W Sρ := fun x hx ↦
    ⟨ch.mapsTo_Φ_subDomain _ hx.1, mem_sdHalf.2 ((ch.hmem x (hWU x hx)).1 hx.2)⟩
  have hcdΦ : ∀ x ∈ W, ContDiffAt ℝ 2 ch.Φ x := fun x hx ↦
    ch.hΦ_cd.contDiffAt (ch.hU.mem_nhds (hWU x hx))
  have hev : ∀ x ∈ W, u =ᶠ[𝓝 x] v ∘ ch.Φ := fun x hx ↦
    Filter.eventually_of_mem (ch.hU.mem_nhds (hWU x hx)) fun z hz ↦ by
      simp only [hv, Function.comp_apply, ch.hLeft hz]
  -- bounds for `v` on the small half ball
  have hb1 : ∀ y ∈ Sρ, ‖fderiv ℝ v y‖ ≤ Q := fun y hy ↦ (hfl H y hy).1
  have hb2 : ∀ y ∈ Sρ, ‖iteratedFDeriv ℝ 2 v y‖ ≤ Q := fun y hy ↦ (hfl H y hy).2.1
  -- first derivative and second derivative bounds on `W`
  have hD1 : ∀ x ∈ W, fderiv ℝ u x = (fderiv ℝ v (ch.Φ x)).comp (fderiv ℝ ch.Φ x) := by
    intro x hx
    rw [(hev x hx).fderiv_eq]
    exact fderiv_comp x ((hvS _ (hSρ2 _ (hΦW hx))).differentiableAt two_ne_zero)
      ((hcdΦ x hx).differentiableAt two_ne_zero)
  have hD2 : ∀ x ∈ W, iteratedFDeriv ℝ 2 u x = iteratedFDeriv ℝ 2 (v ∘ ch.Φ) x := fun x hx ↦
    ((hev x hx).iteratedFDeriv ℝ 2).eq_of_nhds
  have hΦb : ∀ x ∈ W, ‖fderiv ℝ ch.Φ x‖ ≤ ch.M ∧ ‖iteratedFDeriv ℝ 2 ch.Φ x‖ ≤ ch.M :=
    fun x hx ↦ ⟨ch.hΦ_d1 x (hWU x hx), ch.hΦ_d2 x (hWU x hx)⟩
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hD1 x hx]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderiv ℝ v (ch.Φ x)‖ * ‖fderiv ℝ ch.Φ x‖ ≤ Q * ch.M :=
          mul_le_mul (hb1 _ (hΦW hx)) (hΦb x hx).1 (norm_nonneg _) hQ0'
      _ ≤ C₂ * (ch.M ^ 2 + ch.M + Bc) * (M₀ + Mφ + Mf) := by
          rw [hQ]
          have : 0 ≤ C₂ * (ch.M ^ 2 + Bc) * (M₀ + Mφ + Mf) := by positivity
          nlinarith
  · rw [hD2 x hx]
    refine (norm_iteratedFDeriv_two_comp_le (hvS _ (hSρ2 _ (hΦW hx))) (hcdΦ x hx) hQ0' hQ0' hM0
      (hb1 _ (hΦW hx)) (hb2 _ (hΦW hx)) (hΦb x hx).1 (hΦb x hx).2).trans ?_
    rw [hQ]
    have : 0 ≤ C₂ * Bc * (M₀ + Mφ + Mf) := by positivity
    nlinarith
  -- the Hölder bound
  have hlipDv : ∀ y ∈ Sρ, ∀ y' ∈ Sρ, dist (fderiv ℝ v y) (fderiv ℝ v y') ≤ Q * dist y y' := by
    intro y hy y' hy'
    have hd : ∀ z ∈ Sρ, DifferentiableAt ℝ (fderiv ℝ v) z := fun z hz ↦
      ((hvS z (hSρ2 z hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h := hSρc.norm_image_sub_le_of_norm_fderiv_le hd
      (fun z hz ↦ by rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]; exact hb2 z hz) hy' hy
    rw [dist_eq_norm, dist_eq_norm]
    exact h
  have hΦlip : ∀ x ∈ W, ∀ x' ∈ W, dist (ch.Φ x) (ch.Φ x') ≤ ch.M * dist x x' := by
    intro x hx x' hx'
    have h := ch.hΦ_lip.dist_le_mul x (hWU x hx) x' (hWU x' hx')
    rwa [Real.coe_toNNReal _ hM0] at h
  have hg1 : HolderOnWith (Q * ch.M + 2 * Q).toNNReal α (fun x ↦ fderiv ℝ v (ch.Φ x)) W :=
    holderOnWith_of_lipschitz_bound (by positivity) hQ0' hα1.le
      (fun x hx x' hx' ↦ (hlipDv _ (hΦW hx) _ (hΦW hx')).trans (le_of_le_of_eq
        (mul_le_mul_of_nonneg_left (hΦlip x hx x' hx') hQ0') (mul_assoc Q ch.M _).symm))
      fun x hx ↦ hb1 _ (hΦW hx)
  have hg2 : HolderOnWith (Q * ch.M).toNNReal α (fun x ↦ iteratedFDeriv ℝ 2 v (ch.Φ x)) W := by
    refine HolderOnWith.of_dist_le fun x hx x' hx' ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    refine ((hfl H _ (hΦW hx)).2.2 _ (hΦW hx')).trans ?_
    have h3 : dist (ch.Φ x) (ch.Φ x') ^ (α : ℝ) ≤ ch.M * dist x x' ^ (α : ℝ) := by
      refine (Real.rpow_le_rpow dist_nonneg (hΦlip x hx x' hx') α.coe_nonneg).trans ?_
      rw [Real.mul_rpow hM0 dist_nonneg]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc ch.M ^ (α : ℝ) ≤ ch.M ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hM1 (by exact_mod_cast hα1.le)
        _ = ch.M := Real.rpow_one _
    calc Q * dist (ch.Φ x) (ch.Φ x') ^ (α : ℝ) ≤ Q * (ch.M * dist x x' ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 hQ0'
      _ = Q * ch.M * dist x x' ^ (α : ℝ) := by ring
  have hf1 : HolderOnWith (ch.M ^ 3 + 2 * ch.M).toNNReal α (fderiv ℝ ch.Φ) W :=
    holderOnWith_of_lipschitz_bound (by positivity) hM0 hα1.le
      (fun x hx x' hx' ↦ dist_fderiv_chart_Φ_le ch (hWU x hx) (hWU x' hx'))
      fun x hx ↦ (hΦb x hx).1
  have hf2 : HolderOnWith ((ch.K : ℝ)).toNNReal α (iteratedFDeriv ℝ 2 ch.Φ) W := by
    rw [Real.toNNReal_coe]
    exact ch.hΦ_hol.mono fun x hx ↦ hWU x hx
  have hcomp := holderOnWith_iteratedFDeriv_two_comp hQ0' hQ0' (by positivity) (by positivity)
    hM0 hM0 (by positivity) hK0 hΦW
    (fun x hx ↦ ⟨hvS _ (hSρ2 _ (hΦW hx)), hcdΦ x hx⟩) (fun y hy ↦ ⟨hb1 y hy, hb2 y hy⟩)
    hg1 hg2 hΦb hf1 hf2
  refine holderOnWith_congr_eqOn (hcomp.mono_const (Real.toNNReal_le_toNNReal ?_))
    fun x hx ↦ (hD2 x hx).symm
  rw [hQ, hBc]
  have : 0 ≤ C₂ * (ch.M ^ 2 + ch.M) * (M₀ + Mφ + Mf) := by positivity
  nlinarith

end ReactionDiffusionLib.ObliqueProblem.Thm630
