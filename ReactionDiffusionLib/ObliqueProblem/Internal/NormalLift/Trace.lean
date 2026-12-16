/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Geometry
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# The trace of a `C^{1,α}` function on a boundary graph

Let `C` be a boundary graph chart of an open set `Ω` (`C.MatchesCylinder r₀ M Ω`) whose graph map
`G = C.graphPoint` has derivative bounded by `K` and `θ`-Hölder with constant `K`, and let `φ` be
continuous on `Ω̄`, `C¹` in `Ω`, with `|φ|, ‖Dφ‖ ≤ M_φ` and `Dφ` `(M_φ, α)`-Hölder in `Ω`. Then
`y' ↦ φ (G y')` is `C¹` on the ball `B(0, r₀)` of the tangential space, with value bounded by
`M_φ`, derivative bounded by `K M_φ` and `α`-Hölder with constant `(K^α K + K) M_φ`
(`trace_graphPoint_bounds`).

The points `G y' + t v` (`v` the chart's vertical direction, `0 < t < r₀`) lie in `Ω`; the
derivative of the trace is `L(y') ∘ DG(y')` with `L(y') = lim_{t → 0⁺} Dφ(G y' + t v)`, which
exists because `Dφ` is uniformly Hölder, and it is identified through the uniform convergence of
derivatives (`hasFDerivAt_of_tendstoUniformlyOnFilter`), as in
`ReactionDiffusionLib.ObliqueProblem.Thm630.c1AlphaBoundOn_comp_flatEmbed`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti.PDE
open scoped NNReal

namespace ReactionDiffusionLib.ObliqueProblem.NormalLift

variable {n : ℕ}

/-- The points `G y' + t v` above the graph lie in `Ω` for `‖y'‖ < r₀` and `0 < t < r₀`. -/
theorem graphPoint_add_mem {r₀ M : ℝ} (hn : 0 < n) (hM : 0 ≤ M) {Ω : Set (Amb n)}
    (C : BoundaryGraphChart n) (hmatch : C.MatchesCylinder r₀ M Ω)
    (hlip : ∀ y' : Tang n, |C.profile y'| ≤ M * ‖y'‖) {y' : Tang n} {t : ℝ}
    (hy' : ‖y'‖ < r₀) (ht0 : 0 < t) (ht : t < r₀) :
    C.graphPoint y' + t • C.rotation.symm (@euclideanSplitJoin n 0 1) ∈ Ω := by
  have hcoord : C.toCoord (C.graphPoint y' + t • C.rotation.symm (@euclideanSplitJoin n 0 1)) =
      @euclideanSplitJoin n y' (C.profile y' + t) := by
    have h : C.graphPoint y' + t • C.rotation.symm (@euclideanSplitJoin n 0 1) - C.center =
        C.rotation.symm (@euclideanSplitJoin n y' (C.profile y') +
          t • @euclideanSplitJoin n 0 1) := by
      rw [BoundaryGraphChart.graphPoint_apply, BoundaryGraphChart.fromCoord_apply, map_add,
        map_smul]
      abel
    rw [BoundaryGraphChart.toCoord_apply, h, LinearIsometryEquiv.apply_symm_apply]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, euclideanSplitJoin_apply, smul_eq_mul]
    split_ifs <;> simp
  have hcyl : @euclideanSplitJoin n y' (C.profile y' + t) ∈ boundaryCylinder n r₀ M := by
    rw [mem_boundaryCylinder, tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin hn]
    refine ⟨hy', (abs_add_le _ _).trans_lt ?_⟩
    have h1 : M * ‖y'‖ ≤ M * r₀ := mul_le_mul_of_nonneg_left hy'.le hM
    rw [abs_of_pos ht0]
    nlinarith [hlip y', norm_nonneg y']
  have hmem : @euclideanSplitJoin n y' (C.profile y' + t) ∈ C.toCoord '' Ω := by
    have h : @euclideanSplitJoin n y' (C.profile y' + t) ∈
        {y | y ∈ boundaryCylinder n r₀ M ∧ C.profile (tangentialCoord y) < verticalCoord y} := by
      refine ⟨hcyl, ?_⟩
      rw [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hn]
      linarith
    rw [← (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1] at h
    exact h.1
  rw [← hcoord, C.mem_image_toCoord, C.fromCoord_toCoord] at hmem
  exact hmem

/-- **Trace on a boundary graph.** Bounds for `y' ↦ φ (C.graphPoint y')` on `B(0, r₀)`. -/
theorem trace_graphPoint_bounds {r₀ M K Mφ : ℝ} {α : ℝ≥0} (hn : 0 < n) (hα : 0 < α)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hMφ : 0 ≤ Mφ) {Ω : Set (Amb n)} (hΩ : IsOpen Ω)
    (C : BoundaryGraphChart n) (hmatch : C.MatchesCylinder r₀ M Ω)
    (hlip : ∀ y' : Tang n, |C.profile y'| ≤ M * ‖y'‖)
    (hGfr : ∀ y' : Tang n, ‖y'‖ < r₀ → C.graphPoint y' ∈ closure Ω)
    (hGd : Differentiable ℝ C.graphPoint) (hG1 : ∀ y', ‖fderiv ℝ C.graphPoint y'‖ ≤ K)
    (hG2 : ∀ a b : Tang n,
      ‖fderiv ℝ C.graphPoint a - fderiv ℝ C.graphPoint b‖ ≤ K * ‖a - b‖ ^ (α : ℝ))
    {φ : Amb n → ℝ} (hφc : ContinuousOn φ (closure Ω)) (hφd : ContDiffOn ℝ 1 φ Ω)
    (hφb : ∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ)
    (hφh : HolderOnWith Mφ.toNNReal α (fderiv ℝ φ) Ω) :
    ContDiffOn ℝ 1 (fun y' ↦ φ (C.graphPoint y')) (ball 0 r₀) ∧
      (∀ y' ∈ ball (0 : Tang n) r₀, |φ (C.graphPoint y')| ≤ Mφ ∧
        ‖fderiv ℝ (fun y' ↦ φ (C.graphPoint y')) y'‖ ≤ K * Mφ) ∧
      ∀ a ∈ ball (0 : Tang n) r₀, ∀ b ∈ ball (0 : Tang n) r₀,
        ‖fderiv ℝ (fun y' ↦ φ (C.graphPoint y')) a -
          fderiv ℝ (fun y' ↦ φ (C.graphPoint y')) b‖ ≤
          ((K ^ (α : ℝ) * K + K) * Mφ) * ‖a - b‖ ^ (α : ℝ) := by
  set G := C.graphPoint with hGdef
  set v : Amb n := C.rotation.symm (@euclideanSplitJoin n 0 1) with hv
  have hv1 : ‖v‖ = 1 := by
    rw [hv, LinearIsometryEquiv.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      norm_sq_euclideanSplitJoin hn]
    simp
  set p : ℝ → Tang n → Amb n := fun t y' ↦ G y' + t • v with hp
  have hpΩ : ∀ y' t, ‖y'‖ < r₀ → 0 < t → t < r₀ → p t y' ∈ Ω := fun y' t hy ht0 ht ↦
    graphPoint_add_mem hn hM C hmatch hlip hy ht0 ht
  have hGlip : ∀ a b, ‖G a - G b‖ ≤ K * ‖a - b‖ := fun a b ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hGd z) (fun z _ ↦ hG1 z)
      (mem_univ b) (mem_univ a)
  have hpdist : ∀ t a b, dist (p t a) (p t b) ≤ K * ‖a - b‖ := fun t a b ↦ by
    rw [dist_eq_norm]
    simpa [hp] using hGlip a b
  have hpdist' : ∀ t s y', dist (p t y') (p s y') = dist t s := by
    intro t s y'
    rw [dist_eq_norm, hp]
    simp only [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hv1, mul_one, Real.dist_eq,
      Real.norm_eq_abs]
  have hDh : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ Mφ * dist x y ^ (α : ℝ) :=
    fun x hx y hy ↦ by simpa [dist_eq_norm, Real.coe_toNNReal _ hMφ] using hφh.dist_le hx hy
  have hrpow_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a ^ (α : ℝ) ≤ b ^ (α : ℝ) := fun ha hab ↦
    Real.rpow_le_rpow ha hab α.coe_nonneg
  -- existence of the boundary limit of `Dφ`
  have hlim : ∀ y' ∈ ball (0 : Tang n) r₀, ∃ L,
      Tendsto (fun t ↦ fderiv ℝ φ (p t y')) (𝓝[>] 0) (𝓝 L) := by
    intro y' hy'
    have hy'r : ‖y'‖ < r₀ := mem_ball_zero_iff.1 hy'
    have hr : 0 < r₀ := (norm_nonneg _).trans_lt hy'r
    have hhol : HolderOnWith Mφ.toNNReal α (fun t ↦ fderiv ℝ φ (p t y')) (Ioo 0 r₀) := by
      refine HolderOnWith.of_dist_le fun s hs t ht ↦ ?_
      rw [Real.coe_toNNReal _ hMφ, dist_eq_norm, ← hpdist' s t y']
      exact hDh _ (hpΩ y' s hy'r hs.1 hs.2) _ (hpΩ y' t hy'r ht.1 ht.2)
    have hF : 𝓝[Ioo 0 r₀] (0 : ℝ) = 𝓝[>] 0 := nhdsWithin_Ioo_eq_nhdsGT hr
    have hc : Cauchy (map (fun t ↦ fderiv ℝ φ (p t y')) (𝓝[>] (0 : ℝ))) := by
      rw [← hF]
      have : (𝓝[Ioo 0 r₀] (0 : ℝ)).NeBot := by rw [hF]; infer_instance
      exact (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le
        (hhol.uniformContinuousOn hα) inf_le_right
    exact cauchy_map_iff_exists_tendsto.1 hc
  choose! L hL using hlim
  have hev : ∀ y' ∈ ball (0 : Tang n) r₀, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < r₀ := by
    intro y' hy'
    have hr : 0 < r₀ := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 hy')
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    exact ht
  have hrate : ∀ y' ∈ ball (0 : Tang n) r₀, ∀ t, 0 < t → t < r₀ →
      ‖fderiv ℝ φ (p t y') - L y'‖ ≤ Mφ * t ^ (α : ℝ) := by
    intro y' hy' t ht htr
    have hy'r := mem_ball_zero_iff.1 hy'
    refine le_of_tendsto ((tendsto_const_nhds.sub (hL y' hy')).norm) ?_
    filter_upwards [hev y' hy', Ioo_mem_nhdsGT ht] with s hs hst
    refine (hDh _ (hpΩ y' t hy'r ht htr) _ (hpΩ y' s hy'r hs.1 hs.2)).trans ?_
    rw [hpdist', Real.dist_eq, abs_of_pos (by linarith [hst.2])]
    gcongr
    · exact sub_nonneg.2 (by linarith [hst.2])
    · linarith [hst.1]
  have hLb : ∀ y' ∈ ball (0 : Tang n) r₀, ‖L y'‖ ≤ Mφ := fun y' hy' ↦
    le_of_tendsto (hL y' hy').norm (by
      filter_upwards [hev y' hy'] with t ht
      exact (hφb _ (hpΩ y' t (mem_ball_zero_iff.1 hy') ht.1 ht.2)).2)
  have hLh : ∀ a ∈ ball (0 : Tang n) r₀, ∀ b ∈ ball (0 : Tang n) r₀,
      ‖L a - L b‖ ≤ Mφ * (K * ‖a - b‖) ^ (α : ℝ) := fun a ha b hb ↦
    le_of_tendsto (((hL a ha).sub (hL b hb)).norm) (by
      filter_upwards [hev a ha, hev b hb] with t ht ht'
      refine (hDh _ (hpΩ a t (mem_ball_zero_iff.1 ha) ht.1 ht.2) _
        (hpΩ b t (mem_ball_zero_iff.1 hb) ht'.1 ht'.2)).trans ?_
      exact mul_le_mul_of_nonneg_left (hrpow_mono dist_nonneg (hpdist t a b)) hMφ)
  -- boundary values
  have hval : ∀ y' ∈ ball (0 : Tang n) r₀,
      Tendsto (fun t ↦ φ (p t y')) (𝓝[>] 0) (𝓝 (φ (G y'))) := by
    intro y' hy'
    refine (hφc _ (hGfr y' (mem_ball_zero_iff.1 hy'))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hc : Continuous fun t : ℝ ↦ p t y' := by fun_prop
      have h0 : p 0 y' = G y' := by simp [hp]
      rw [← h0]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev y' hy'] with t ht
      exact subset_closure (hpΩ y' t (mem_ball_zero_iff.1 hy') ht.1 ht.2)
  -- the derivative
  have hderiv : ∀ x ∈ ball (0 : Tang n) r₀,
      HasFDerivAt (fun y' ↦ φ (G y')) ((L x).comp (fderiv ℝ G x)) x := by
    intro x hx
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ ball (0 : Tang n) r₀ := isOpen_ball.mem_nhds hx
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[>] (0 : ℝ))
      (f := fun t y ↦ φ (p t y)) (f' := fun t y ↦ (fderiv ℝ φ (p t y)).comp (fderiv ℝ G y))
      (g := fun y' ↦ φ (G y')) (g' := fun y ↦ (L y).comp (fderiv ℝ G y)) ?_ ?_ ?_
    · rw [Metric.tendstoUniformlyOnFilter_iff]
      intro ε hε
      have hpow : Tendsto (fun t : ℝ ↦ Mφ * t ^ (α : ℝ) * K) (𝓝[>] 0) (𝓝 0) := by
        have h := (((Real.continuousAt_rpow_const 0 (α : ℝ) (Or.inr α.coe_nonneg)).tendsto
          ).const_mul Mφ).mul_const K
        rw [Real.zero_rpow (by exact_mod_cast hα.ne'), mul_zero, zero_mul] at h
        exact h.mono_left nhdsWithin_le_nhds
      filter_upwards [((hev x hx).and (hpow.eventually (gt_mem_nhds hε))).prod_mk hnear]
        with q hq
      obtain ⟨⟨⟨ht0, htr⟩, htε⟩, hy⟩ := hq
      rw [dist_eq_norm, ← ContinuousLinearMap.sub_comp]
      calc ‖(L q.2 - fderiv ℝ φ (p q.1 q.2)).comp (fderiv ℝ G q.2)‖
          ≤ ‖L q.2 - fderiv ℝ φ (p q.1 q.2)‖ * ‖fderiv ℝ G q.2‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (Mφ * q.1 ^ (α : ℝ)) * K := by
            rw [norm_sub_rev]
            exact mul_le_mul (hrate _ hy _ ht0 htr) (hG1 _) (norm_nonneg _) (by positivity)
        _ < ε := htε
    · filter_upwards [(hev x hx).prod_mk hnear] with q hq
      obtain ⟨⟨ht0, htr⟩, hy⟩ := hq
      have hS := hpΩ q.2 q.1 (mem_ball_zero_iff.1 hy) ht0 htr
      have hφd' : HasFDerivAt φ (fderiv ℝ φ (p q.1 q.2)) (p q.1 q.2) :=
        ((hφd.contDiffAt (hΩ.mem_nhds hS)).differentiableAt one_ne_zero).hasFDerivAt
      have hpd : HasFDerivAt (fun y ↦ p q.1 y) (fderiv ℝ G q.2) q.2 :=
        (hGd q.2).hasFDerivAt.add_const _
      exact hφd'.comp q.2 hpd
    · filter_upwards [hnear] with y hy
      exact hval y hy
  have hfd : ∀ x ∈ ball (0 : Tang n) r₀,
      fderiv ℝ (fun y' ↦ φ (G y')) x = (L x).comp (fderiv ℝ G x) :=
    fun x hx ↦ (hderiv x hx).fderiv
  have hhol : ∀ a ∈ ball (0 : Tang n) r₀, ∀ b ∈ ball (0 : Tang n) r₀,
      ‖(L a).comp (fderiv ℝ G a) - (L b).comp (fderiv ℝ G b)‖ ≤
        ((K ^ (α : ℝ) * K + K) * Mφ) * ‖a - b‖ ^ (α : ℝ) := by
    intro a ha b hb
    have hsplit : (L a).comp (fderiv ℝ G a) - (L b).comp (fderiv ℝ G b) =
        (L a - L b).comp (fderiv ℝ G a) + (L b).comp (fderiv ℝ G a - fderiv ℝ G b) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
    rw [hsplit]
    have h1 := hLh a ha b hb
    rw [Real.mul_rpow hK (norm_nonneg _)] at h1
    calc _ ≤ ‖L a - L b‖ * ‖fderiv ℝ G a‖ + ‖L b‖ * ‖fderiv ℝ G a - fderiv ℝ G b‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _))
      _ ≤ (Mφ * (K ^ (α : ℝ) * ‖a - b‖ ^ (α : ℝ))) * K + Mφ * (K * ‖a - b‖ ^ (α : ℝ)) :=
          add_le_add (mul_le_mul h1 (hG1 a) (norm_nonneg _) (by positivity))
            (mul_le_mul (hLb b hb) (hG2 a b) (norm_nonneg _) hMφ)
      _ = ((K ^ (α : ℝ) * K + K) * Mφ) * ‖a - b‖ ^ (α : ℝ) := by ring
  have hcont : ContinuousOn (fun x ↦ (L x).comp (fderiv ℝ G x)) (ball (0 : Tang n) r₀) := by
    have hH : HolderOnWith ((K ^ (α : ℝ) * K + K) * Mφ).toNNReal α
        (fun x ↦ (L x).comp (fderiv ℝ G x)) (ball (0 : Tang n) r₀) := by
      refine HolderOnWith.of_dist_le fun a ha b hb ↦ ?_
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
      exact hhol a ha b hb
    exact hH.continuousOn hα
  refine ⟨?_, fun x hx ↦ ⟨?_, ?_⟩, fun a ha b hb ↦ ?_⟩
  · refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_ball).2
      ⟨fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hcont.congr hfd
  · exact le_of_tendsto (hval x hx).abs (by
      filter_upwards [hev x hx] with t ht
      exact (hφb _ (hpΩ x t (mem_ball_zero_iff.1 hx) ht.1 ht.2)).1)
  · rw [hfd x hx]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hLb x hx) (hG1 x) (norm_nonneg _) hMφ).trans_eq (mul_comm _ _))
  · rw [hfd a ha, hfd b hb]
    exact hhol a ha b hb

end ReactionDiffusionLib.ObliqueProblem.NormalLift

end
