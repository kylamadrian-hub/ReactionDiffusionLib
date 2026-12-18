/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.HalfSpaceReflection
public import PaperLib.Analysis.EllipticPDE.RegularDomains
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Topology.MetricSpace.Holder

/-!
# Centered `C^{2,α}` boundary charts and global domain interpolation

This file develops the geometric and analytic infrastructure on a bounded `C^{2,α}` domain
`Ω ⊆ ℝ^{m + 1}` (`IsC2AlphaDomain`):

* Hölder algebra helpers for products, continuous linear map applications, and finite sums;
* **Part A**: centered, shrunk `C^{2,α}` boundary-flattening charts with uniform derivative,
  Lipschitz, Hölder, and interior-ball margin controls (`exists_centered_c2alpha_chart`);
* **Part B**: domain-wide `C¹ → C^{0,α}` transfer
  (`exists_holderOnWith_of_norm_le_of_norm_fderiv_le_on_c2alphaDomain`) and global `C^{2,α}`
  interpolation (`exists_norm_fderiv_and_iteratedFDeriv_two_le_on_c2alphaDomain`) with arbitrary
  `ε > 0`.
-/

public section

noncomputable section

open Metric Set Filter Topology InnerProductSpace
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace TauCeti.PDE

/-! ### Private analytic helpers -/

theorem norm_fderiv_fderiv_eq_iteratedFDeriv_two {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  have h := TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) f x
  simpa [h] using (TauCeti.continuousMultilinearCurryFin2 ℝ E F).norm_map (iteratedFDeriv ℝ 2 f x)

theorem holderOnWith_of_lipschitzOnWith_of_diam {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {s : Set X} {L : ℝ≥0} {D : ℝ} {α : ℝ≥0}
    (hf : LipschitzOnWith L f s) (hD : 0 ≤ D) (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    (hα : α ≤ 1) :
    HolderOnWith ((L : ℝ) * D ^ (1 - (α : ℝ))).toNNReal α f s := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  have h1 := hf.dist_le_mul x hx y hy
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
  · rw [← hd0] at h1 ⊢
    simp only [mul_zero] at h1
    exact h1.trans (by positivity)
  · calc dist (f x) (f y) ≤ (L : ℝ) * dist x y := h1
      _ = (L : ℝ) * (dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
          rw [← Real.rpow_add hdpos, sub_add_cancel, Real.rpow_one]
      _ ≤ (L : ℝ) * (D ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
          have hsub : (0 : ℝ) ≤ 1 - (α : ℝ) := by
            have hα' : (α : ℝ) ≤ 1 := hα
            linarith
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow dist_nonneg (hdiam x hx y hy) hsub) (by positivity))
            L.coe_nonneg
      _ = (L : ℝ) * D ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by ring

theorem holderOnWith_comp_lipschitzOnWith {X Y Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] {g : Y → Z} {f : X → Y} {s : Set X} {t : Set Y}
    {K L α : ℝ≥0} (hg : HolderOnWith K α g t) (hf : LipschitzOnWith L f s) (hst : MapsTo f s t) :
    HolderOnWith (K * L ^ (α : ℝ)) α (g ∘ f) s := by
  have h := hg.comp hf.holderOnWith hst
  rwa [mul_one] at h

theorem holderOnWith_mul_of_le {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {f g : X → ℝ} {A Af B Bg : ℝ} {α : ℝ≥0}
    (hA : 0 ≤ A) (hAf : 0 ≤ Af) (hB : 0 ≤ B) (hBg : 0 ≤ Bg)
    (hf_b : ∀ x ∈ s, |f x| ≤ A) (hf_h : HolderOnWith Af.toNNReal α f s)
    (hg_b : ∀ x ∈ s, |g x| ≤ B) (hg_h : HolderOnWith Bg.toNNReal α g s) :
    HolderOnWith (A * Bg + Af * B).toNNReal α (fun x => f x * g x) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have h1 : |f x - f y| ≤ Af * dist x y ^ (α : ℝ) := by
    simpa [Real.dist_eq, Real.coe_toNNReal _ hAf] using hf_h.dist_le hx hy
  have h2 : |g x - g y| ≤ Bg * dist x y ^ (α : ℝ) := by
    simpa [Real.dist_eq, Real.coe_toNNReal _ hBg] using hg_h.dist_le hx hy
  have hsplit : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [hsplit]
  calc |f x * (g x - g y) + (f x - f y) * g y|
      ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
        simpa [abs_mul] using abs_add_le (f x * (g x - g y)) ((f x - f y) * g y)
    _ ≤ A * (Bg * dist x y ^ (α : ℝ)) + (Af * dist x y ^ (α : ℝ)) * B :=
        add_le_add (mul_le_mul (hf_b x hx) h2 (abs_nonneg _) hA)
          (mul_le_mul h1 (hg_b y hy) (abs_nonneg _) (by positivity))
    _ = (A * Bg + Af * B) * dist x y ^ (α : ℝ) := by ring

theorem holderOnWith_clm_apply_of_le {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set X} {L : X → E →L[ℝ] F} {v : X → E} {A AL B Bv : ℝ} {α : ℝ≥0}
    (hA : 0 ≤ A) (hAL : 0 ≤ AL) (hB : 0 ≤ B) (hBv : 0 ≤ Bv)
    (hL_b : ∀ x ∈ s, ‖L x‖ ≤ A) (hL_h : HolderOnWith AL.toNNReal α L s)
    (hv_b : ∀ x ∈ s, ‖v x‖ ≤ B) (hv_h : HolderOnWith Bv.toNNReal α v s) :
    HolderOnWith (A * Bv + AL * B).toNNReal α (fun x => L x (v x)) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have h1 : ‖L x - L y‖ ≤ AL * dist x y ^ (α : ℝ) := by
    simpa [dist_eq_norm, Real.coe_toNNReal _ hAL] using hL_h.dist_le hx hy
  have h2 : ‖v x - v y‖ ≤ Bv * dist x y ^ (α : ℝ) := by
    simpa [dist_eq_norm, Real.coe_toNNReal _ hBv] using hv_h.dist_le hx hy
  have hsplit : L x (v x) - L y (v y) = L x (v x - v y) + (L x - L y) (v y) := by
    simp [map_sub, sub_apply]
  rw [hsplit]
  calc ‖L x (v x - v y) + (L x - L y) (v y)‖
      ≤ ‖L x (v x - v y)‖ + ‖(L x - L y) (v y)‖ := norm_add_le _ _
    _ ≤ ‖L x‖ * ‖v x - v y‖ + ‖L x - L y‖ * ‖v y‖ :=
        add_le_add ((L x).le_opNorm _) ((L x - L y).le_opNorm _)
    _ ≤ A * (Bv * dist x y ^ (α : ℝ)) + (AL * dist x y ^ (α : ℝ)) * B :=
        add_le_add (mul_le_mul (hL_b x hx) h2 (norm_nonneg _) hA)
          (mul_le_mul h1 (hv_b y hy) (norm_nonneg _) (by positivity))
    _ = (A * Bv + AL * B) * dist x y ^ (α : ℝ) := by ring

theorem holderOnWith_sum_of_le {ι X : Type*} [PseudoMetricSpace X] {s : Finset ι}
    {t : Set X} {f : ι → X → ℝ} {C : ι → ℝ} {α : ℝ≥0}
    (hC : ∀ i ∈ s, 0 ≤ C i) (hf : ∀ i ∈ s, HolderOnWith (C i).toNNReal α (f i) t) :
    HolderOnWith (∑ i ∈ s, C i).toNNReal α (fun x => ∑ i ∈ s, f i x) t := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (Finset.sum_nonneg hC), ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  simpa [Real.dist_eq, Real.coe_toNNReal _ (hC i hi)] using (hf i hi).dist_le hx hy

/-! ### Part A: Centered shrunk `C^{2,α}` boundary-flattening charts -/

/-- Around every boundary point `x₀ ∈ frontier Ω` of a `C^{2,α}` domain in `ℝ^{m + 1}`, there is a
centered shrunk `C^{2,α}` chart `(Φ, Ψ)` between an open neighborhood `W ∋ x₀` and `ball 0 R`
mapping `W ∩ Ω` onto `halfSpace m ∩ ball 0 R`, with uniform bounds on derivatives, Lipschitz and
Hölder constants, inverse derivative identities, and a positive interior margin around
`Ψ '' closedBall 0 (3 * R / 4)`. -/
theorem exists_centered_c2alpha_chart {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (U V W : Set (EuclideanSpace ℝ (Fin (m + 1))))
      (Φ Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
      (R M_c r_W : ℝ),
      0 < R ∧ 1 ≤ M_c ∧ 0 < r_W ∧
      IsOpen U ∧ IsOpen V ∧ IsOpen W ∧ x₀ ∈ W ∧ Φ x₀ = 0 ∧ W ⊆ U ∧ closedBall 0 R ⊆ V ∧
      MapsTo Φ W (ball 0 R) ∧ MapsTo Ψ (ball 0 R) W ∧
      LeftInvOn Ψ Φ W ∧ RightInvOn Ψ Φ (ball 0 R) ∧
      ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
      (∀ y ∈ ball 0 R, Ψ y ∈ Ω ↔ y ∈ halfSpace m) ∧
      (∀ y ∈ ball 0 R, Ψ y ∈ closure Ω ↔ y ∈ closure (halfSpace m)) ∧
      (∀ y ∈ ball 0 R, Ψ y ∈ frontier Ω ↔ y ∈ frontier (halfSpace m)) ∧
      (∀ x ∈ W, ‖fderiv ℝ Φ x‖ ≤ M_c ∧ ‖iteratedFDeriv ℝ 2 Φ x‖ ≤ M_c) ∧
      (∀ y ∈ ball 0 R, ‖fderiv ℝ Ψ y‖ ≤ M_c ∧ ‖iteratedFDeriv ℝ 2 Ψ y‖ ≤ M_c) ∧
      (∀ y ∈ ball 0 R,
        (fderiv ℝ Ψ y).comp (fderiv ℝ Φ (Ψ y)) = ContinuousLinearMap.id ℝ _ ∧
        (fderiv ℝ Φ (Ψ y)).comp (fderiv ℝ Ψ y) = ContinuousLinearMap.id ℝ _) ∧
      LipschitzOnWith M_c.toNNReal Φ W ∧ LipschitzOnWith M_c.toNNReal (fderiv ℝ Φ) W ∧
      LipschitzOnWith M_c.toNNReal Ψ (ball 0 R) ∧
      LipschitzOnWith M_c.toNNReal (fderiv ℝ Ψ) (ball 0 R) ∧
      HolderOnWith M_c.toNNReal α (iteratedFDeriv ℝ 2 Φ) W ∧
      HolderOnWith M_c.toNNReal α (iteratedFDeriv ℝ 2 Ψ) (ball 0 R) ∧
      (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R / 4),
        closedBall (Ψ z) r_W ⊆ W) := by
  obtain ⟨U, V₀, Φ₀, Ψ₀, K₀, hU, hV₀, hx₀U, hΦ₀UV, hΨ₀VU, hL₀, hR₀, hΦ₀cd, hΨ₀cd,
    hΦ₀hol, hΨ₀hol, hchart₀⟩ := ((isC2AlphaDomain_iff _ _ _).1 hΩ).2.2.2 x₀ hx₀
  -- Step 1: Prove `Φ₀ x₀ 0 = 0` since `x₀ ∈ frontier Ω`.
  have hΦ₀_zero : Φ₀ x₀ 0 = 0 := by
    have hx₀_notΩ : x₀ ∉ Ω := by
      have := hx₀.2
      rwa [hΩ.isOpen.interior_eq] at this
    have hle : Φ₀ x₀ 0 ≤ 0 := not_lt.mp ((hchart₀ x₀ hx₀U).not.mp hx₀_notΩ)
    by_contra hne
    have hlt : Φ₀ x₀ 0 < 0 := lt_of_le_of_ne hle hne
    let O : Set (EuclideanSpace ℝ (Fin (m + 1))) := U ∩ (fun x => Φ₀ x 0) ⁻¹' Iio 0
    have hO_open : IsOpen O :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.comp_continuousOn
        hΦ₀cd.continuousOn).isOpen_inter_preimage hU isOpen_Iio
    obtain ⟨z, hzO, hzΩ⟩ := mem_closure_iff.mp hx₀.1 O hO_open ⟨hx₀U, hlt⟩
    exact absurd ((hchart₀ z hzO.1).mp hzΩ) (not_lt.mpr (le_of_lt hzO.2))
  -- Step 2: Translate `Φ₀, Ψ₀` so `Φ x₀ = 0` and `Ψ 0 = x₀`.
  let y₀ := Φ₀ x₀
  let Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := fun x => Φ₀ x - y₀
  let Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := fun y => Ψ₀ (y + y₀)
  let V : Set (EuclideanSpace ℝ (Fin (m + 1))) := (· + y₀) ⁻¹' V₀
  have hV : IsOpen V := hV₀.preimage (continuous_id.add continuous_const)
  have h0V : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ V := by
    simpa [V, y₀] using hΦ₀UV hx₀U
  have hΦUV : MapsTo Φ U V := fun x hx => by
    simpa [V, Φ] using hΦ₀UV hx
  have hΨVU : MapsTo Ψ V U := fun y hy => hΨ₀VU hy
  have hL : LeftInvOn Ψ Φ U := fun x hx => by
    simp [Ψ, Φ, hL₀ hx]
  have hR : RightInvOn Ψ Φ V := fun y hy => by
    simp [Ψ, Φ, hR₀ hy]
  have hΦcd : ContDiffOn ℝ 2 Φ U := hΦ₀cd.sub contDiffOn_const
  have hΨcd : ContDiffOn ℝ 2 Ψ V :=
    hΨ₀cd.comp (contDiffOn_id.add contDiffOn_const) (fun _ hy => hy)
  have hΦ_d2 : ∀ x ∈ U, iteratedFDeriv ℝ 2 Φ x = iteratedFDeriv ℝ 2 Φ₀ x := fun x hx => by
    have hΦ_eq : Φ = Φ₀ - fun _ => y₀ := rfl
    rw [hΦ_eq, iteratedFDeriv_sub_apply (hΦ₀cd.contDiffAt (hU.mem_nhds hx))
      (contDiffAt_const (c := y₀)),
      iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0), Pi.zero_apply, sub_zero]
  have hΨ_d2 : ∀ y ∈ V, iteratedFDeriv ℝ 2 Ψ y = iteratedFDeriv ℝ 2 Ψ₀ (y + y₀) := fun y _ =>
    iteratedFDeriv_comp_add_right (𝕜 := ℝ) 2 y₀ y
  have hΦhol : HolderOnWith K₀ α (iteratedFDeriv ℝ 2 Φ) U :=
    HolderOnWith.of_dist_le fun x hx y hy => by
      rw [hΦ_d2 x hx, hΦ_d2 y hy]
      exact hΦ₀hol.dist_le hx hy
  have hΨhol : HolderOnWith K₀ α (iteratedFDeriv ℝ 2 Ψ) V := by
    refine HolderOnWith.of_dist_le fun y hy z hz => ?_
    rw [hΨ_d2 y hy, hΨ_d2 z hz]
    simpa [dist_add_right] using hΨ₀hol.dist_le hy hz
  have hchart : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x 0 := fun x hx => by
    simpa [Φ, y₀, hΦ₀_zero] using hchart₀ x hx
  -- Step 3: Pick convex `closedBall x₀ δ ⊆ U`, then `closedBall 0 R ⊆ V` with
  -- `Ψ '' closedBall 0 R ⊆ ball x₀ δ`.
  obtain ⟨δ, hδ, hBδ_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  have hclδ : closedBall x₀ (δ / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hδ)).trans hBδ_sub
  have hΨ0 : Ψ 0 = x₀ := by simpa [Ψ, y₀] using hL₀ hx₀U
  have hΨ_cont0 : ContinuousAt Ψ 0 := hΨcd.continuousOn.continuousAt (hV.mem_nhds h0V)
  have hnhds0 : V ∩ Ψ ⁻¹' ball x₀ (δ / 2) ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin (m + 1))) :=
    Filter.inter_mem (hV.mem_nhds h0V)
      (hΨ_cont0.preimage_mem_nhds
        (isOpen_ball.mem_nhds (by rw [hΨ0]; exact mem_ball_self (half_pos hδ))))
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.mem_nhds_iff.mp hnhds0
  let R : ℝ := R₀ / 2
  have hR_pos : 0 < R := half_pos hR₀_pos
  have hclR_sub : closedBall 0 R ⊆ V := fun y hy =>
    (hR₀_sub (closedBall_subset_ball (half_lt_self hR₀_pos) hy)).1
  have hΨclR_sub : MapsTo Ψ (closedBall 0 R) (ball x₀ (δ / 2)) := fun y hy =>
    (hR₀_sub (closedBall_subset_ball (half_lt_self hR₀_pos) hy)).2
  let W : Set (EuclideanSpace ℝ (Fin (m + 1))) := U ∩ Φ ⁻¹' ball 0 R
  have hW_open : IsOpen W := hΦcd.continuousOn.isOpen_inter_preimage hU isOpen_ball
  have hx₀W : x₀ ∈ W := ⟨hx₀U, by simp [Φ, y₀, hR_pos]⟩
  have hW_sub_U : W ⊆ U := inter_subset_left
  have hΦW : MapsTo Φ W (ball 0 R) := fun _ hx => hx.2
  have hΨW : MapsTo Ψ (ball 0 R) W := fun y hy =>
    ⟨hΨVU (hclR_sub (ball_subset_closedBall hy)), by
      rw [mem_preimage, hR (hclR_sub (ball_subset_closedBall hy))]; exact hy⟩
  have hW_sub_Bδ : W ⊆ ball x₀ (δ / 2) := fun x hx => by
    have h1 := hΨclR_sub (ball_subset_closedBall hx.2)
    rwa [hL hx.1] at h1
  -- Step 4: Uniform derivative bounds on compact `closedBall x₀ (δ / 2)` and `closedBall 0 R`.
  have hΦ1_cont : ContinuousOn (fderiv ℝ Φ) (closedBall x₀ (δ / 2)) :=
    (hΦcd.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono hclδ
  have hΦ2_cont : ContinuousOn (iteratedFDeriv ℝ 2 Φ) (closedBall x₀ (δ / 2)) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hΦcd hU le_rfl).mono hclδ
  have hΨ1_cont : ContinuousOn (fderiv ℝ Ψ) (closedBall 0 R) :=
    (hΨcd.continuousOn_fderiv_of_isOpen hV (by norm_num)).mono hclR_sub
  have hΨ2_cont : ContinuousOn (iteratedFDeriv ℝ 2 Ψ) (closedBall 0 R) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hΨcd hV le_rfl).mono hclR_sub
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall x₀ (δ / 2)).exists_bound_of_continuousOn hΦ1_cont
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall x₀ (δ / 2)).exists_bound_of_continuousOn hΦ2_cont
  obtain ⟨M3, hM3⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn hΨ1_cont
  obtain ⟨M4, hM4⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn hΨ2_cont
  let M_c : ℝ := max 1 (max (K₀ : ℝ) (max (max M1 M2) (max M3 M4)))
  have hMc1 : 1 ≤ M_c := le_max_left _ _
  have hMc_nonneg : 0 ≤ M_c := by linarith
  have hK0_le : (K₀ : ℝ) ≤ M_c := (le_max_left _ _).trans (le_max_right _ _)
  have hM1_le : M1 ≤ M_c :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM2_le : M2 ≤ M_c :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM3_le : M3 ≤ M_c :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM4_le : M4 ≤ M_c :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  -- Step 5: Interior ball margin around compact `Ψ '' closedBall 0 (3 * R / 4) ⊆ W`.
  have hK_comp : IsCompact (Ψ '' closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R / 4)) :=
    (isCompact_closedBall 0 (3 * R / 4)).image_of_continuousOn
      (hΨcd.continuousOn.mono ((closedBall_subset_closedBall (by linarith)).trans hclR_sub))
  have hK_sub_W : Ψ '' closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R / 4) ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact hΨW (closedBall_subset_ball (by linarith : 3 * R / 4 < R) hz)
  obtain ⟨r_W, hrW_pos, hrW_sub⟩ : ∃ r_W > 0,
      ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R / 4),
        closedBall (Ψ z) r_W ⊆ W := by
    obtain ⟨δ_leb, hδ_leb, hleb⟩ := lebesgue_number_lemma_of_metric hK_comp
      (c := fun _ : Unit => W) (fun _ => hW_open) (by rw [iUnion_const]; exact hK_sub_W)
    refine ⟨δ_leb / 2, half_pos hδ_leb, fun z hz => ?_⟩
    obtain ⟨_, hsub⟩ := hleb (Ψ z) (mem_image_of_mem Ψ hz)
    exact (closedBall_subset_ball (half_lt_self hδ_leb)).trans hsub
  -- Step 6: Set equivalences for `Ω`, `closure Ω`, `frontier Ω`.
  have hΩ_iff : ∀ y ∈ ball 0 R, Ψ y ∈ Ω ↔ y ∈ halfSpace m := fun y hy => by
    rw [hchart (Ψ y) (hΨVU (hclR_sub (ball_subset_closedBall hy))),
      hR (hclR_sub (ball_subset_closedBall hy)), mem_halfSpace]
  have hcl_iff : ∀ y ∈ ball 0 R, Ψ y ∈ closure Ω ↔ y ∈ closure (halfSpace m) := fun y hy => by
    constructor
    · intro hcl
      rw [Metric.mem_closure_iff]
      intro ε hε
      let O := W ∩ Φ ⁻¹' ball y ε
      have hO_open : IsOpen O :=
        (hΦcd.continuousOn.mono hW_sub_U).isOpen_inter_preimage hW_open isOpen_ball
      have hΨy_O : Ψ y ∈ O := ⟨hΨW hy, by
        rw [mem_preimage, hR (hclR_sub (ball_subset_closedBall hy))]; exact mem_ball_self hε⟩
      obtain ⟨x, hxO, hxΩ⟩ := mem_closure_iff.mp hcl O hO_open hΨy_O
      refine ⟨Φ x, ?_, by rw [dist_comm]; exact mem_ball.1 hxO.2⟩
      rw [mem_halfSpace]
      exact (hchart x (hW_sub_U hxO.1)).mp hxΩ
    · intro hcl
      rw [Metric.mem_closure_iff]
      intro ε hε
      let O := ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ Ψ ⁻¹' ball (Ψ y) ε
      have hO_open : IsOpen O :=
        (hΨcd.continuousOn.mono (ball_subset_closedBall.trans hclR_sub)).isOpen_inter_preimage
          isOpen_ball isOpen_ball
      have hyO : y ∈ O := ⟨hy, by rw [mem_preimage]; exact mem_ball_self hε⟩
      obtain ⟨z, hzO, hzH⟩ := mem_closure_iff.mp hcl O hO_open hyO
      exact ⟨Ψ z, (hΩ_iff z hzO.1).2 hzH, by rw [dist_comm]; exact mem_ball.1 hzO.2⟩
  have hfr_iff : ∀ y ∈ ball 0 R, Ψ y ∈ frontier Ω ↔ y ∈ frontier (halfSpace m) := fun y hy => by
    rw [frontier, frontier, hΩ.isOpen.interior_eq, (isOpen_halfSpace m).interior_eq,
      Set.mem_sdiff, Set.mem_sdiff, hcl_iff y hy, hΩ_iff y hy]
  -- Step 7: Inverse derivative identities on `ball 0 R`.
  have hinv_deriv : ∀ y ∈ ball 0 R,
      (fderiv ℝ Ψ y).comp (fderiv ℝ Φ (Ψ y)) = ContinuousLinearMap.id ℝ _ ∧
      (fderiv ℝ Φ (Ψ y)).comp (fderiv ℝ Ψ y) = ContinuousLinearMap.id ℝ _ := fun y hy => by
    have hΨyW : Ψ y ∈ W := hΨW hy
    have hcdΦ := hΦcd.contDiffAt (hU.mem_nhds (hW_sub_U hΨyW))
    have hcdΨ := hΨcd.contDiffAt (hV.mem_nhds (hclR_sub (ball_subset_closedBall hy)))
    have h1 : Ψ ∘ Φ =ᶠ[𝓝 (Ψ y)] id :=
      Filter.eventually_of_mem (hW_open.mem_nhds hΨyW) fun x hx => hL (hW_sub_U hx)
    have h2 : Φ ∘ Ψ =ᶠ[𝓝 y] id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz =>
        hR (hclR_sub (ball_subset_closedBall hz))
    have hd1 : HasFDerivAt (Ψ ∘ Φ) ((fderiv ℝ Ψ y).comp (fderiv ℝ Φ (Ψ y))) (Ψ y) := by
      have hR_eq : Φ (Ψ y) = y := hR (hclR_sub (ball_subset_closedBall hy))
      have hcdΨ' : ContDiffAt ℝ 2 Ψ (Φ (Ψ y)) := by rwa [hR_eq]
      have hcomp := (hcdΨ'.differentiableAt (by norm_num)).hasFDerivAt.comp (Ψ y)
        (hcdΦ.differentiableAt (by norm_num)).hasFDerivAt
      rwa [hR_eq] at hcomp
    have hd2 : HasFDerivAt (Φ ∘ Ψ) ((fderiv ℝ Φ (Ψ y)).comp (fderiv ℝ Ψ y)) y :=
      (hcdΦ.differentiableAt (by norm_num)).hasFDerivAt.comp y
        (hcdΨ.differentiableAt (by norm_num)).hasFDerivAt
    exact ⟨(hd1.congr_of_eventuallyEq h1.symm).unique (hasFDerivAt_id (Ψ y)),
      (hd2.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_id y)⟩
  -- Step 8: Lipschitz bounds on convex `ball x₀ (δ / 2)` (hence `W`) and `ball 0 R`.
  have hΦ_lip : LipschitzOnWith M_c.toNNReal Φ W :=
    ((convex_ball x₀ (δ / 2)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx => (hΦcd.contDiffAt (hU.mem_nhds (hclδ (ball_subset_closedBall hx)))
        ).differentiableAt (by norm_num))
      (fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hMc_nonneg]
        exact (hM1 x (ball_subset_closedBall hx)).trans hM1_le)).mono hW_sub_Bδ
  have hΦ1_lip : LipschitzOnWith M_c.toNNReal (fderiv ℝ Φ) W :=
    ((convex_ball x₀ (δ / 2)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx => ((hΦcd.contDiffAt (hU.mem_nhds (hclδ (ball_subset_closedBall hx)))
        ).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      (fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hMc_nonneg,
          norm_fderiv_fderiv_eq_iteratedFDeriv_two]
        exact (hM2 x (ball_subset_closedBall hx)).trans hM2_le)).mono hW_sub_Bδ
  have hΨ_lip : LipschitzOnWith M_c.toNNReal Ψ (ball 0 R) :=
    (convex_ball 0 R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy => (hΨcd.contDiffAt (hV.mem_nhds (hclR_sub (ball_subset_closedBall hy)))
        ).differentiableAt (by norm_num))
      (fun y hy => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hMc_nonneg]
        exact (hM3 y (ball_subset_closedBall hy)).trans hM3_le)
  have hΨ1_lip : LipschitzOnWith M_c.toNNReal (fderiv ℝ Ψ) (ball 0 R) :=
    (convex_ball 0 R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy => ((hΨcd.contDiffAt (hV.mem_nhds (hclR_sub (ball_subset_closedBall hy)))
        ).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      (fun y hy => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hMc_nonneg,
          norm_fderiv_fderiv_eq_iteratedFDeriv_two]
        exact (hM4 y (ball_subset_closedBall hy)).trans hM4_le)
  have hΦ2_hol : HolderOnWith M_c.toNNReal α (iteratedFDeriv ℝ 2 Φ) W :=
    (hΦhol.mono hW_sub_U).mono_const (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hMc_nonneg]; exact hK0_le)
  have hΨ2_hol : HolderOnWith M_c.toNNReal α (iteratedFDeriv ℝ 2 Ψ) (ball 0 R) :=
    (hΨhol.mono (ball_subset_closedBall.trans hclR_sub)).mono_const (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hMc_nonneg]; exact hK0_le)
  exact ⟨U, V, W, Φ, Ψ, R, M_c, r_W, hR_pos, hMc1, hrW_pos, hU, hV, hW_open, hx₀W,
    sub_self (Φ₀ x₀), hW_sub_U,
    hclR_sub, hΦW, hΨW, hL.mono hW_sub_U, hR.mono (ball_subset_closedBall.trans hclR_sub),
    hΦcd, hΨcd, hΩ_iff, hcl_iff, hfr_iff,
    fun x hx => ⟨(hM1 x (ball_subset_closedBall (hW_sub_Bδ hx))).trans hM1_le,
      (hM2 x (ball_subset_closedBall (hW_sub_Bδ hx))).trans hM2_le⟩,
    fun y hy => ⟨(hM3 y (ball_subset_closedBall hy)).trans hM3_le,
      (hM4 y (ball_subset_closedBall hy)).trans hM4_le⟩,
    hinv_deriv, hΦ_lip, hΦ1_lip, hΨ_lip, hΨ1_lip, hΦ2_hol, hΨ2_hol, hrW_sub⟩

/-! ### Part B: Domain Hölder-from-`C¹` transfer and global `C^{2,α}` interpolation on `Ω` -/

/-- On a bounded `C^{2,α}` domain `Ω ⊆ ℝ^{m + 1}`, every `C¹` map `g : E → F` with `‖g‖ ≤ A` and
`‖Dg‖ ≤ B` on `Ω` is `α`-Hölder on `Ω` with constant `C_Ω * (A + B)`, where `C_Ω > 0` depends
only on `Ω` and `α`. -/
theorem exists_holderOnWith_of_norm_le_of_norm_fderiv_le_on_c2alphaDomain.{u}
    {m : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α) :
    ∃ C_Ω : ℝ, 0 < C_Ω ∧
      ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {g : EuclideanSpace ℝ (Fin (m + 1)) → F} {A B : ℝ},
        0 ≤ A → 0 ≤ B → ContDiffOn ℝ 1 g Ω →
        (∀ x ∈ Ω, ‖g x‖ ≤ A) → (∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ B) →
        HolderOnWith (C_Ω * (A + B)).toNNReal α g Ω := by
  -- Build a local open neighborhood `O x` around every `x ∈ closure Ω` on which `g` is
  -- `(M x * B)`-Lipschitz on `O x ∩ Ω`.
  have hloc : ∀ x ∈ closure Ω,
      ∃ (O : Set (EuclideanSpace ℝ (Fin (m + 1)))) (M : ℝ),
        IsOpen O ∧ x ∈ O ∧ 1 ≤ M ∧
        ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
          {g : EuclideanSpace ℝ (Fin (m + 1)) → F} {B : ℝ},
          0 ≤ B → ContDiffOn ℝ 1 g Ω → (∀ z ∈ Ω, ‖fderiv ℝ g z‖ ≤ B) →
          LipschitzOnWith (M * B).toNNReal g (O ∩ Ω) := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨ρ, hρ, hBρ⟩ := Metric.isOpen_iff.mp hΩ.isOpen x hxΩ
      refine ⟨ball x ρ, 1, isOpen_ball, mem_ball_self hρ, le_rfl, fun hB hg hDg => ?_⟩
      have heq : ball x ρ ∩ Ω = ball x ρ := inter_eq_left.2 hBρ
      rw [heq]
      refine (convex_ball x ρ).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun z hz => (hg.contDiffAt (hΩ.isOpen.mem_nhds (hBρ hz))).differentiableAt one_ne_zero)
        fun z hz => ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity), one_mul]
      exact hDg z (hBρ hz)
    · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.isOpen.interior_eq]⟩
      obtain ⟨U, V, W, Φ, Ψ, R, M_c, -, -, hMc1, -, hU, hV, hW, hxW, -, hWU, hclR,
        hΦW, hΨW, hL, hR, -, hΨcd, hΩ_iff, -, -, -, hΨ_b, -, hΦ_lip, -, -, -, -, -, -⟩ :=
        exists_centered_c2alpha_chart hΩ hxfr
      refine ⟨W, M_c ^ 2, hW, hxW, by nlinarith, ?_⟩
      intro F _ _ g B hB hg hDg
      let HBR := halfSpace m ∩ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R
      have hHBR_conv : Convex ℝ HBR := (convex_halfSpace m).inter (convex_ball 0 R)
      have hΨ_maps : MapsTo Ψ HBR Ω := fun y hy => (hΩ_iff y hy.2).2 hy.1
      have hΦ_maps : MapsTo Φ (W ∩ Ω) HBR := fun z hz =>
        ⟨(hΩ_iff (Φ z) (hΦW hz.1)).1 (by rw [hL hz.1]; exact hz.2), hΦW hz.1⟩
      have hcomp_lip : LipschitzOnWith (M_c * B).toNNReal (g ∘ Ψ) HBR := by
        refine hHBR_conv.lipschitzOnWith_of_nnNorm_fderiv_le
          (fun y hy =>
            ((hg.contDiffAt (hΩ.isOpen.mem_nhds (hΨ_maps hy))).differentiableAt one_ne_zero
              ).comp y ((hΨcd.contDiffAt (hV.mem_nhds (hclR (ball_subset_closedBall hy.2)))
                ).differentiableAt (by norm_num)))
          fun y hy => ?_
        have hd : fderiv ℝ (g ∘ Ψ) y = (fderiv ℝ g (Ψ y)).comp (fderiv ℝ Ψ y) :=
          fderiv_comp y
            ((hg.contDiffAt (hΩ.isOpen.mem_nhds (hΨ_maps hy))).differentiableAt one_ne_zero)
            ((hΨcd.contDiffAt (hV.mem_nhds (hclR (ball_subset_closedBall hy.2)))
              ).differentiableAt (by norm_num))
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity), hd]
        calc ‖(fderiv ℝ g (Ψ y)).comp (fderiv ℝ Ψ y)‖
            ≤ ‖fderiv ℝ g (Ψ y)‖ * ‖fderiv ℝ Ψ y‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ B * M_c := mul_le_mul (hDg _ (hΨ_maps hy)) (hΨ_b y hy.2).1 (norm_nonneg _) hB
          _ = M_c * B := mul_comm _ _
      refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ => ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      have h1 := hcomp_lip.dist_le_mul (Φ z₁) (hΦ_maps hz₁) (Φ z₂) (hΦ_maps hz₂)
      have h2 := hΦ_lip.dist_le_mul z₁ hz₁.1 z₂ hz₂.1
      rw [Function.comp_apply, Function.comp_apply, hL hz₁.1, hL hz₂.1,
        Real.coe_toNNReal _ (by positivity)] at h1
      rw [Real.coe_toNNReal _ (by linarith)] at h2
      calc dist (g z₁) (g z₂) ≤ M_c * B * dist (Φ z₁) (Φ z₂) := h1
        _ ≤ M_c * B * (M_c * dist z₁ z₂) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = M_c ^ 2 * B * dist z₁ z₂ := by ring
  choose O M hO_open hO_mem hM1 hO_lip using fun p : closure Ω => hloc p.1 p.2
  obtain ⟨s, hs⟩ := hΩ.isCompact_closure.elim_finite_subcover O hO_open
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hO_mem ⟨x, hx⟩⟩)
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hΩ.isCompact_closure
    (c := fun i : s => O i.1) (fun i => hO_open i.1) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hs hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  let M_max : ℝ := 1 + ∑ i ∈ s, M i
  have hM_max_pos : 0 < M_max := by
    have : 0 ≤ ∑ i ∈ s, M i := Finset.sum_nonneg fun i _ => by linarith [hM1 i]
    linarith
  have hM_le : ∀ i ∈ s, M i ≤ M_max := fun i hi => by
    have h1 : M i ≤ ∑ j ∈ s, M j :=
      Finset.single_le_sum (fun j _ => by linarith [hM1 j]) hi
    linarith
  let C_Ω : ℝ := max (M_max * δ ^ (1 - (α : ℝ))) (2 * δ ^ (-(α : ℝ)))
  have hC_pos : 0 < C_Ω := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_Ω, hC_pos, ?_⟩
  intro F _ _ g A B hA hB hg hA_b hB_b
  have hnear : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < (δ.toNNReal : ℝ) →
      dist (g x) (g y) ≤ ((M_max * B).toNNReal : ℝ) * dist x y ^ ((1 : ℝ≥0) : ℝ) := by
    intro x hx y hy hxy
    rw [Real.coe_toNNReal _ hδ_pos.le] at hxy
    obtain ⟨i, hi_sub⟩ := hleb x (subset_closure hx)
    have hxO : x ∈ O i.1 ∩ Ω := ⟨hi_sub (mem_ball_self hδ_pos), hx⟩
    have hyO : y ∈ O i.1 ∩ Ω := ⟨hi_sub (by rwa [mem_ball, dist_comm]), hy⟩
    have h1 := (hO_lip i.1 hB hg hB_b).dist_le_mul x hxO y hyO
    rw [Real.coe_toNNReal _ (by have := hM1 i.1; positivity)] at h1
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_one, Real.rpow_one]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM_le i.1 i.2) hB) dist_nonneg)
  have hdiam : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (g x) (g y) ≤ ((2 * A).toNNReal : ℝ) := fun x hx y hy => by
    rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact (norm_sub_le _ _).trans (by linarith [hA_b x hx, hA_b y hy])
  have hhol := HolderOnWith.of_le_of_dist_le hnear hdiam hα1
    (show (0 : ℝ≥0) < δ.toNNReal from Real.toNNReal_pos.2 hδ_pos)
  refine hhol.mono_const ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal (M_max * B) (by positivity), Real.coe_toNNReal δ hδ_pos.le,
    Real.coe_toNNReal (2 * A) (by positivity), Real.coe_toNNReal (C_Ω * (A + B)) (by positivity)]
  have h1 : M_max * B * δ ^ (1 - (α : ℝ)) ≤ C_Ω * B := by
    calc M_max * B * δ ^ (1 - (α : ℝ)) = (M_max * δ ^ (1 - (α : ℝ))) * B := by ring
      _ ≤ C_Ω * B := mul_le_mul_of_nonneg_right (le_max_left _ _) hB
  have h2 : 2 * A * δ ^ (-(α : ℝ)) ≤ C_Ω * A := by
    calc 2 * A * δ ^ (-(α : ℝ)) = (2 * δ ^ (-(α : ℝ))) * A := by ring
      _ ≤ C_Ω * A := mul_le_mul_of_nonneg_right (le_max_right _ _) hA
  linarith

/-- **Global `C^{2,α}` interpolation inequality on a bounded `C^{2,α}` domain.** For every `ε > 0`,
there exists `C_ε > 0` depending only on `Ω`, `α`, and `ε` such that every `C²(Ω)` function with
`|u| ≤ M₀` and `[D²u]_α ≤ H` satisfies `‖Du(x)‖ ≤ C_ε M₀ + ε H` and `‖D²u(x)‖ ≤ C_ε M₀ + ε H`
for all `x ∈ Ω`. -/
theorem exists_norm_fderiv_and_iteratedFDeriv_two_le_on_c2alphaDomain
    {m : ℕ} {α : ℝ≥0} (hα : 0 < α)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M₀ : ℝ} {H : ℝ≥0},
        0 ≤ M₀ → ContDiffOn ℝ 2 u Ω → (∀ x ∈ Ω, |u x| ≤ M₀) →
        HolderOnWith H α (iteratedFDeriv ℝ 2 u) Ω →
        ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ C_ε * M₀ + ε * (H : ℝ) ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ C_ε * M₀ + ε * (H : ℝ) := by
  have hα_pos : (0 : ℝ) < α := hα
  -- Around every `p ∈ closure Ω`, produce an open neighborhood `O p` and `C_p > 0` giving the
  -- interpolation bound at every `x ∈ O p ∩ Ω`.
  have hloc : ∀ p ∈ closure Ω,
      ∃ (O : Set (EuclideanSpace ℝ (Fin (m + 1)))) (C_p : ℝ),
        IsOpen O ∧ p ∈ O ∧ 0 < C_p ∧
        ∀ {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M₀ : ℝ} {H : ℝ≥0},
          0 ≤ M₀ → ContDiffOn ℝ 2 u Ω → (∀ z ∈ Ω, |u z| ≤ M₀) →
          HolderOnWith H α (iteratedFDeriv ℝ 2 u) Ω →
          ∀ x ∈ O ∩ Ω, ‖fderiv ℝ u x‖ ≤ C_p * M₀ + ε * (H : ℝ) ∧
            ‖iteratedFDeriv ℝ 2 u x‖ ≤ C_p * M₀ + ε * (H : ℝ) := by
    intro p hp
    by_cases hpΩ : p ∈ Ω
    · obtain ⟨ρ, hρ, hBρ⟩ := Metric.isOpen_iff.mp hΩ.isOpen p hpΩ
      let δ : ℝ := min (ρ / 4) (min 1 ((ε / 3) ^ (α : ℝ)⁻¹))
      have hδ : 0 < δ :=
        lt_min (by positivity) (lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _))
      have hδ_le1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have h3δα : 3 * δ ^ (α : ℝ) ≤ ε := by
        have h1 : δ ≤ (ε / 3) ^ (α : ℝ)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
        have h2 : δ ^ (α : ℝ) ≤ ε / 3 :=
          (Real.rpow_le_rpow hδ.le h1 α.coe_nonneg).trans_eq (by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one])
        linarith
      have hδα1 : δ ^ (1 + (α : ℝ)) ≤ ε := by
        rw [Real.rpow_add hδ, Real.rpow_one]
        have hle : δ * δ ^ (α : ℝ) ≤ 1 * δ ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right hδ_le1 (by positivity)
        linarith [Real.rpow_nonneg hδ.le (α : ℝ)]
      refine ⟨ball p (ρ / 2), max (1 / δ) (2 / δ ^ 2), isOpen_ball, mem_ball_self (half_pos hρ),
        lt_of_lt_of_le (by positivity) (le_max_left _ _),
        fun {u M₀ H} hM₀ hu hM₀_b hH x hx => ?_⟩
      have hcl2δ : closedBall x (2 * δ) ⊆ Ω := fun z hz => by
        apply hBρ
        rw [mem_ball]
        have hdx : dist x p < ρ / 2 := mem_ball.1 hx.1
        have hdz : dist z x ≤ 2 * δ := mem_closedBall.1 hz
        have hδρ : δ ≤ ρ / 4 := min_le_left _ _
        linarith [dist_triangle z x p]
      have hclδ : closedBall x δ ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hcl2δ
      have h1 := hH.norm_fderiv_le_of_contDiffOn hΩ.isOpen hu subset_rfl
        (fun z hz => by simpa [Real.norm_eq_abs] using hM₀_b z hz) hδ hclδ
      have h2 := hH.norm_iteratedFDeriv_two_le_of_contDiffOn hΩ.isOpen hu subset_rfl
        (fun z hz => by simpa [Real.norm_eq_abs] using hM₀_b z hz) hδ hcl2δ
      refine ⟨?_, ?_⟩
      · calc ‖fderiv ℝ u x‖ ≤ M₀ / δ + (H : ℝ) * δ ^ (1 + (α : ℝ)) := h1
          _ ≤ (1 / δ) * M₀ + ε * (H : ℝ) := by
              rw [one_div, inv_mul_eq_div, mul_comm ε]
              gcongr
          _ ≤ max (1 / δ) (2 / δ ^ 2) * M₀ + ε * (H : ℝ) := by gcongr; exact le_max_left _ _
      · calc ‖iteratedFDeriv ℝ 2 u x‖ ≤ 2 * M₀ / δ ^ 2 + 3 * (H : ℝ) * δ ^ (α : ℝ) := h2
          _ ≤ (2 / δ ^ 2) * M₀ + ε * (H : ℝ) := by
              have h3 : 3 * (H : ℝ) * δ ^ (α : ℝ) = (H : ℝ) * (3 * δ ^ (α : ℝ)) := by ring
              have h4 : 2 * M₀ / δ ^ 2 = (2 / δ ^ 2) * M₀ := by ring
              rw [h3, h4]
              nlinarith [H.coe_nonneg]
          _ ≤ max (1 / δ) (2 / δ ^ 2) * M₀ + ε * (H : ℝ) := by gcongr; exact le_max_right _ _
    · have hpfr : p ∈ frontier Ω := ⟨hp, by rwa [hΩ.isOpen.interior_eq]⟩
      obtain ⟨U, V, W, Φ, Ψ, R, M_c, r_W, hR, hMc1, hrW, hU, hV, hW, hpW, hΦp0, hWU, hclR,
        hΦW, hΨW, hL, hR_inv, hΦcd, hΨcd, hΩ_iff, -, -, -, hΨ_b, -, hΦ_lip, -, hΨ_lip, -, -, -,
        hrW_sub⟩ := exists_centered_c2alpha_chart hΩ hpfr
      let O : Set (EuclideanSpace ℝ (Fin (m + 1))) := W ∩ Φ ⁻¹' ball 0 (R / 2)
      have hO_open : IsOpen O :=
        (hΦcd.continuousOn.mono hWU).isOpen_inter_preimage hW isOpen_ball
      have hpO : p ∈ O := ⟨hpW, by rw [mem_preimage, hΦp0]; exact mem_ball_self (half_pos hR)⟩
      let K_fac : ℝ := 1 + (4 * M_c ^ 2 + 1) * (3 + (4 * M_c ^ 2) ^ (α : ℝ))
      have hK_pos : 0 < K_fac := by positivity
      let δ : ℝ := min (min (R / (32 * M_c)) (r_W / 2)) (min 1 ((ε / K_fac) ^ (α : ℝ)⁻¹))
      have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity))
        (lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _))
      have hδ_le1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ_rW : 2 * δ ≤ r_W := by
        have h1 : δ ≤ r_W / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      have hKδα : K_fac * δ ^ (α : ℝ) ≤ ε := by
        have h1 : δ ≤ (ε / K_fac) ^ (α : ℝ)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
        have h2 : δ ^ (α : ℝ) ≤ ε / K_fac :=
          (Real.rpow_le_rpow hδ.le h1 α.coe_nonneg).trans_eq (by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one])
        have h3 := mul_le_mul_of_nonneg_left h2 hK_pos.le
        rwa [mul_div_cancel₀ _ hK_pos.ne'] at h3
      let t : ℝ := 4 * M_c * δ
      have ht_pos : 0 < t := by positivity
      have ht_small : t < R / 4 := by
        have h1 : δ ≤ R / (32 * M_c) := (min_le_left _ _).trans (min_le_left _ _)
        have h2 : 4 * M_c * δ ≤ 4 * M_c * (R / (32 * M_c)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : 4 * M_c * (R / (32 * M_c)) = R / 8 := by field_simp; ring
        linarith
      let C_p : ℝ := max ((1 + 8 * M_c ^ 2) / δ) (2 / δ ^ 2)
      refine ⟨O, C_p, hO_open, hpO, lt_of_lt_of_le (by positivity) (le_max_left _ _),
        fun {u M₀ H} hM₀ hu hM₀_b hH x hx => ?_⟩
      let y : EuclideanSpace ℝ (Fin (m + 1)) := Φ x
      have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (R / 2) := hx.1.2
      have hΨy_eq : Ψ y = x := hL hx.1.1
      have hy_H : y ∈ halfSpace m :=
        (hΩ_iff y (ball_subset_ball (by linarith) hy_ball)).1 (by rw [hΨy_eq]; exact hx.2)
      let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
      let γ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun s => Ψ (y + s • e₀)
      have hγ_ball : ∀ s ∈ Icc (0 : ℝ) t, y + s • e₀ ∈ ball 0 (3 * R / 4) := fun s hs => by
        rw [mem_ball_zero_iff]
        calc ‖y + s • e₀‖ ≤ ‖y‖ + ‖s • e₀‖ := norm_add_le _ _
          _ = ‖y‖ + s := by
              rw [norm_smul, Real.norm_of_nonneg hs.1]
              simp [e₀]
          _ < R / 2 + R / 4 := by linarith [mem_ball_zero_iff.1 hy_ball, hs.2]
          _ = 3 * R / 4 := by ring
      have hγ_H : ∀ s ∈ Icc (0 : ℝ) t, y + s • e₀ ∈ halfSpace m := fun s hs => by
        rw [mem_halfSpace]
        have h0 : (y + s • e₀) 0 = y 0 + s := by simp [e₀]
        rw [h0]
        linarith [mem_halfSpace.1 hy_H, hs.1]
      have hγ_Ω : ∀ s ∈ Icc (0 : ℝ) t, γ s ∈ Ω := fun s hs =>
        (hΩ_iff _ (ball_subset_ball (by linarith) (hγ_ball s hs))).2 (hγ_H s hs)
      let x_t : EuclideanSpace ℝ (Fin (m + 1)) := γ t
      have hxt_Ω : x_t ∈ Ω := hγ_Ω t (right_mem_Icc.2 ht_pos.le)
      -- Closed ball `closedBall x_t (2 * δ)` lies inside `Ω`.
      have hcl2δ : closedBall x_t (2 * δ) ⊆ Ω := by
        intro z hz
        have hzW : z ∈ W :=
          hrW_sub (y + t • e₀) (ball_subset_closedBall (hγ_ball t (right_mem_Icc.2 ht_pos.le)))
            (closedBall_subset_closedBall hδ_rW hz)
        have hΦz_ball : Φ z ∈ ball 0 R := hΦW hzW
        have hΦxt : Φ x_t = y + t • e₀ :=
          hR_inv (ball_subset_ball (by linarith) (hγ_ball t (right_mem_Icc.2 ht_pos.le)))
        have hdist_Φ : dist (Φ z) (y + t • e₀) ≤ t / 2 := by
          rw [← hΦxt]
          have h1 := hΦ_lip.dist_le_mul z hzW x_t
            (hΨW (ball_subset_ball (by linarith) (hγ_ball t (right_mem_Icc.2 ht_pos.le))))
          rw [Real.coe_toNNReal _ (by linarith)] at h1
          have h2 : dist z x_t ≤ 2 * δ := mem_closedBall.1 hz
          calc dist (Φ z) (Φ x_t) ≤ M_c * dist z x_t := h1
            _ ≤ M_c * (2 * δ) := mul_le_mul_of_nonneg_left h2 (by linarith)
            _ = t / 2 := by dsimp [t]; ring
        have hΦz_H : Φ z ∈ halfSpace m := by
          rw [mem_halfSpace]
          have hcoord : |(Φ z) 0 - (y 0 + t)| ≤ t / 2 := by
            have h1 : |(Φ z) 0 - (y + t • e₀) 0| ≤ dist (Φ z) (y + t • e₀) := by
              rw [dist_eq_norm, ← Real.norm_eq_abs]
              simpa using PiLp.norm_apply_le (Φ z - (y + t • e₀)) 0
            have h2 : (y + t • e₀) 0 = y 0 + t := by simp [e₀]
            rw [h2] at h1
            exact h1.trans hdist_Φ
          linarith [(abs_le.1 hcoord).1, mem_halfSpace.1 hy_H, ht_pos]
        have hΨΦz := (hΩ_iff (Φ z) hΦz_ball).2 hΦz_H
        rwa [hL hzW] at hΨΦz
      have hclδ : closedBall x_t δ ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hcl2δ
      have h1_xt := hH.norm_fderiv_le_of_contDiffOn hΩ.isOpen hu subset_rfl
        (fun z hz => by simpa [Real.norm_eq_abs] using hM₀_b z hz) hδ hclδ
      have h2_xt := hH.norm_iteratedFDeriv_two_le_of_contDiffOn hΩ.isOpen hu subset_rfl
        (fun z hz => by simpa [Real.norm_eq_abs] using hM₀_b z hz) hδ hcl2δ
      -- Uniform `D²u` bound along the curve `γ([0, t])`.
      have hD2_curve : ∀ s ∈ Icc (0 : ℝ) t,
          ‖iteratedFDeriv ℝ 2 u (γ s)‖ ≤
            2 * M₀ / δ ^ 2 + (3 + (4 * M_c ^ 2) ^ (α : ℝ)) * (H : ℝ) * δ ^ (α : ℝ) := by
        intro s hs
        have hdist_γ : dist (γ s) x_t ≤ 4 * M_c ^ 2 * δ := by
          have h1 := hΨ_lip.dist_le_mul (y + s • e₀)
            (ball_subset_ball (by linarith) (hγ_ball s hs)) (y + t • e₀)
            (ball_subset_ball (by linarith) (hγ_ball t (right_mem_Icc.2 ht_pos.le)))
          rw [Real.coe_toNNReal _ (by linarith)] at h1
          have h2 : dist (y + s • e₀) (y + t • e₀) = t - s := by
            rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
              abs_of_nonpos (sub_nonpos.2 hs.2), neg_sub]
            simp [e₀]
          rw [h2] at h1
          have hts : t - s ≤ t := by linarith [hs.1]
          calc dist (γ s) x_t ≤ M_c * (t - s) := h1
            _ ≤ M_c * t := mul_le_mul_of_nonneg_left hts (by linarith)
            _ = 4 * M_c ^ 2 * δ := by dsimp [t]; ring
        have hdiff : ‖iteratedFDeriv ℝ 2 u (γ s) - iteratedFDeriv ℝ 2 u x_t‖ ≤
            (H : ℝ) * (4 * M_c ^ 2) ^ (α : ℝ) * δ ^ (α : ℝ) := by
          have hd := hH.dist_le (hγ_Ω s hs) hxt_Ω
          rw [dist_eq_norm] at hd
          calc ‖iteratedFDeriv ℝ 2 u (γ s) - iteratedFDeriv ℝ 2 u x_t‖
              ≤ (H : ℝ) * dist (γ s) x_t ^ (α : ℝ) := hd
            _ ≤ (H : ℝ) * (4 * M_c ^ 2 * δ) ^ (α : ℝ) := by gcongr
            _ = (H : ℝ) * (4 * M_c ^ 2) ^ (α : ℝ) * δ ^ (α : ℝ) := by
                rw [Real.mul_rpow (by positivity) hδ.le]; ring
        have htri : ‖iteratedFDeriv ℝ 2 u (γ s)‖ ≤
            ‖iteratedFDeriv ℝ 2 u x_t‖ +
              ‖iteratedFDeriv ℝ 2 u (γ s) - iteratedFDeriv ℝ 2 u x_t‖ := by
          simpa [sub_add_cancel] using
            norm_add_le (iteratedFDeriv ℝ 2 u (γ s) - iteratedFDeriv ℝ 2 u x_t)
              (iteratedFDeriv ℝ 2 u x_t) |>.trans_eq (add_comm _ _)
        linarith
      -- Bound `‖D²u x‖` from `s = 0`.
      have hD2_x : ‖iteratedFDeriv ℝ 2 u x‖ ≤ C_p * M₀ + ε * (H : ℝ) := by
        have h0 := hD2_curve 0 (left_mem_Icc.2 ht_pos.le)
        have hγ0 : γ 0 = x := by simp [γ, hΨy_eq]
        rw [hγ0] at h0
        have hK_le : 3 + (4 * M_c ^ 2) ^ (α : ℝ) ≤ K_fac := by
          dsimp only [K_fac]
          nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 4 * M_c ^ 2) (α : ℝ)]
        have hH_le : (3 + (4 * M_c ^ 2) ^ (α : ℝ)) * (H : ℝ) * δ ^ (α : ℝ) ≤ ε * (H : ℝ) := by
          have h1 : (3 + (4 * M_c ^ 2) ^ (α : ℝ)) * δ ^ (α : ℝ) ≤ K_fac * δ ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
          have h2 := mul_le_mul_of_nonneg_right (h1.trans hKδα) H.coe_nonneg
          linarith
        have hM_le : 2 * M₀ / δ ^ 2 ≤ C_p * M₀ := by
          rw [show 2 * M₀ / δ ^ 2 = (2 / δ ^ 2) * M₀ by ring]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hM₀
        linarith
      -- Bound `‖Du x‖` via 1D MVT along `γ([0, t])`.
      have hD1_x : ‖fderiv ℝ u x‖ ≤ C_p * M₀ + ε * (H : ℝ) := by
        let g : ℝ → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) := fun s => fderiv ℝ u (γ s)
        let g' : ℝ → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) := fun s =>
          fderiv ℝ (fderiv ℝ u) (γ s) (fderiv ℝ Ψ (y + s • e₀) e₀)
        have hg_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt g (g' s) (Icc 0 t) s := fun s hs => by
          have hline : HasDerivAt (fun r : ℝ => y + r • e₀) e₀ s := by
            simpa using ((hasDerivAt_id s).smul_const e₀).const_add y
          have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (y + s • e₀)) (y + s • e₀) :=
            (hΨcd.contDiffAt (hV.mem_nhds (hclR (ball_subset_closedBall
              (ball_subset_ball (by linarith) (hγ_ball s hs)))))).differentiableAt
              (by norm_num) |>.hasFDerivAt
          have hγd : HasDerivAt γ (fderiv ℝ Ψ (y + s • e₀) e₀) s := hΨd.comp_hasDerivAt s hline
          have hud : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (γ s)) (γ s) :=
            (hu.contDiffAt (hΩ.isOpen.mem_nhds (hγ_Ω s hs))).hasFDerivAt_fderiv le_rfl
          exact (hud.comp_hasDerivAt s hγd).hasDerivWithinAt
        let B_cur : ℝ :=
          (2 * M₀ / δ ^ 2 + (3 + (4 * M_c ^ 2) ^ (α : ℝ)) * (H : ℝ) * δ ^ (α : ℝ)) * M_c
        have hg'_bound : ∀ s ∈ Icc (0 : ℝ) t, ‖g' s‖ ≤ B_cur := fun s hs => by
          have h1 := (fderiv ℝ (fderiv ℝ u) (γ s)).le_opNorm (fderiv ℝ Ψ (y + s • e₀) e₀)
          rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two] at h1
          have h2 : ‖fderiv ℝ Ψ (y + s • e₀) e₀‖ ≤ M_c := by
            have he₀ : ‖e₀‖ = 1 := by simp [e₀]
            calc ‖fderiv ℝ Ψ (y + s • e₀) e₀‖
                ≤ ‖fderiv ℝ Ψ (y + s • e₀)‖ * ‖e₀‖ := (fderiv ℝ Ψ (y + s • e₀)).le_opNorm e₀
              _ = ‖fderiv ℝ Ψ (y + s • e₀)‖ := by rw [he₀, mul_one]
              _ ≤ M_c := (hΨ_b (y + s • e₀) (ball_subset_ball (by linarith) (hγ_ball s hs))).1
          exact h1.trans (mul_le_mul (hD2_curve s hs) h2 (norm_nonneg _) (by positivity))
        have hmvt := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
          hg_deriv hg'_bound (right_mem_Icc.2 ht_pos.le) (left_mem_Icc.2 ht_pos.le)
        have hγ0 : γ 0 = x := by simp [γ, hΨy_eq]
        have hdiff_D1 : ‖fderiv ℝ u x - fderiv ℝ u x_t‖ ≤ B_cur * t := by
          simpa [g, hγ0, x_t, Real.norm_eq_abs, abs_of_pos ht_pos] using hmvt
        have htri : ‖fderiv ℝ u x‖ ≤ ‖fderiv ℝ u x_t‖ + ‖fderiv ℝ u x - fderiv ℝ u x_t‖ := by
          simpa [sub_add_cancel] using
            norm_add_le (fderiv ℝ u x - fderiv ℝ u x_t) (fderiv ℝ u x_t) |>.trans_eq (add_comm _ _)
        have hδα1_le : δ ^ (1 + (α : ℝ)) ≤ δ ^ (α : ℝ) := by
          rw [Real.rpow_add hδ, Real.rpow_one]
          nlinarith [Real.rpow_nonneg hδ.le (α : ℝ)]
        have hBcur_t : B_cur * t =
            (8 * M_c ^ 2 / δ) * M₀ +
              4 * M_c ^ 2 * (3 + (4 * M_c ^ 2) ^ (α : ℝ)) * (H : ℝ) * (δ * δ ^ (α : ℝ)) := by
          dsimp only [B_cur, t]
          field_simp
          ring
        have hδmul : δ * δ ^ (α : ℝ) ≤ δ ^ (α : ℝ) := by
          nlinarith [Real.rpow_nonneg hδ.le (α : ℝ)]
        have hH_comb : (H : ℝ) * δ ^ (1 + (α : ℝ)) +
            4 * M_c ^ 2 * (3 + (4 * M_c ^ 2) ^ (α : ℝ)) * (H : ℝ) * (δ * δ ^ (α : ℝ)) ≤
            ε * (H : ℝ) := by
          have h1 : (H : ℝ) * δ ^ (1 + (α : ℝ)) ≤ (H : ℝ) * δ ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left hδα1_le H.coe_nonneg
          have h2 : 4 * M_c ^ 2 * (3 + (4 * M_c ^ 2) ^ (α : ℝ)) * (H : ℝ) * (δ * δ ^ (α : ℝ)) ≤
              4 * M_c ^ 2 * (3 + (4 * M_c ^ 2) ^ (α : ℝ)) * (H : ℝ) * δ ^ (α : ℝ) := by
            gcongr
          have h3 : (1 + 4 * M_c ^ 2 * (3 + (4 * M_c ^ 2) ^ (α : ℝ))) * δ ^ (α : ℝ) ≤
              K_fac * δ ^ (α : ℝ) := by
            gcongr
            dsimp only [K_fac]
            nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 4 * M_c ^ 2) (α : ℝ)]
          have h4 := mul_le_mul_of_nonneg_right (h3.trans hKδα) H.coe_nonneg
          linarith
        have hM_comb : M₀ / δ + (8 * M_c ^ 2 / δ) * M₀ ≤ C_p * M₀ := by
          have heq : M₀ / δ + (8 * M_c ^ 2 / δ) * M₀ = ((1 + 8 * M_c ^ 2) / δ) * M₀ := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hM₀
        linarith
      exact ⟨hD1_x, hD2_x⟩
  choose O C_p hO_open hO_mem hC_pos hO_est using fun p : closure Ω => hloc p.1 p.2
  obtain ⟨s, hs⟩ := hΩ.isCompact_closure.elim_finite_subcover O hO_open
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hO_mem ⟨x, hx⟩⟩)
  let C_ε : ℝ := 1 + ∑ i ∈ s, C_p i
  have hCε_pos : 0 < C_ε := by
    have : 0 ≤ ∑ i ∈ s, C_p i := Finset.sum_nonneg fun i _ => (hC_pos i).le
    linarith
  refine ⟨C_ε, hCε_pos, fun {u M₀ H} hM₀ hu hM₀_b hH x hx => ?_⟩
  obtain ⟨i, hi_s, hxi⟩ := mem_iUnion₂.1 (hs (subset_closure hx))
  have hCi_le : C_p i ≤ C_ε := by
    have h1 : C_p i ≤ ∑ j ∈ s, C_p j := Finset.single_le_sum (fun j _ => (hC_pos j).le) hi_s
    linarith
  obtain ⟨h1, h2⟩ := hO_est i hM₀ hu hM₀_b hH x ⟨hxi, hx⟩
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩


end TauCeti.PDE
