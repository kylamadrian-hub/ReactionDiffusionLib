/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Trace
public import ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Partition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Holder.JetBounds
import TauCeti.Analysis.Holder.Leibniz
import TauCeti.Analysis.Holder.Localization

/-!
# The boundary datum of the normal lift in one chart

For a `C^{2,α}` boundary graph chart `C` of `Ω` and `φ ∈ C(Ω̄) ∩ C¹(Ω)` with
`|φ|, ‖Dφ‖ ≤ M_φ` and `Dφ` `(M_φ, α)`-Hölder in `Ω`, the function
`g(y') = -θ(y') ‖N_C(y')‖⁻¹ φ(C.graphPoint y')`, with `θ` a smooth cutoff equal to `1` on
`B(0, r₀/2)` and supported in `B(0, r₀)`, is a global `C^{1,α}` function on the tangential space
whose value, derivative and Hölder constant of the derivative are at most `c M_φ`, with `c`
independent of `φ` (`exists_chart_datum`). The factor `φ ∘ C.graphPoint` is the trace of
`trace_graphPoint_bounds`; the product with the supported `C^{1,α}` factor `θ ‖N_C‖⁻¹` is
estimated by TauCeti's Leibniz bounds.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti.PDE
open scoped NNReal ContDiff

namespace ReactionDiffusionLib.ObliqueProblem.NormalLift

variable {n : ℕ}

/-- A smooth compactly supported function is globally `C^{1,θ}`. -/
theorem isGlobalC1Holder_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : IsGlobalC1Holder θ f := by
  have hd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  obtain ⟨B0, hB0, h0⟩ := exists_global_bound_of_compactSupport hf.continuous hc
  obtain ⟨B1, hB1, h1⟩ := exists_global_bound_of_compactSupport
    (hf.continuous_fderiv (by norm_num)) (hc.fderiv (𝕜 := ℝ))
  obtain ⟨B2, hB2, h2⟩ := exists_global_bound_of_compactSupport
    (hd1.continuous_fderiv (by norm_num)) ((hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  have hlip : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ B2 * ‖x - y‖ := fun x y ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hd1.differentiable one_ne_zero z) (fun z _ ↦ h2 z) (mem_univ y) (mem_univ x)
  have hh := holder_of_bounded_and_lipschitz hθ0 hθ1 hB1 hB2 h1 hlip
  refine isGlobalC1Holder_iff.mpr ⟨hf.of_le (by norm_num), B0 + B1 + max B2 (2 * B1),
    by positivity, fun x ↦ (h0 x).trans (by linarith [le_max_right B2 (2 * B1)]),
    fun x ↦ (h1 x).trans (by linarith [le_max_right B2 (2 * B1)]), fun x y ↦ (hh x y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) θ)

/-- **The boundary datum in one chart.** -/
theorem exists_chart_datum (hn : 0 < n) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) {Ω : Set (Amb n)} (hΩ : IsOpen Ω)
    (C : BoundaryGraphChart n) (h0 : C.profile 0 = 0) (hprof_c2 : ContDiff ℝ 2 C.profile)
    (hprof_bd : ∀ m ≤ 2, ∀ y' : Tang n, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M)
    (hprof_hold : ∀ a b : Tang n,
      ‖iteratedFDeriv ℝ 2 C.profile a - iteratedFDeriv ℝ 2 C.profile b‖ ≤
        M * ‖a - b‖ ^ (α : ℝ))
    (hmatch : C.MatchesCylinder r₀ M Ω) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {φ : Amb n → ℝ} {Mφ : ℝ}, 0 ≤ Mφ →
      ContinuousOn φ (closure Ω) → ContDiffOn ℝ 1 φ Ω →
      (∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ) →
      HolderOnWith Mφ.toNNReal α (fderiv ℝ φ) Ω →
      ∃ g : Tang n → ℝ, ContDiff ℝ 1 g ∧ (∀ y, |g y| ≤ c * Mφ) ∧
        (∀ y, ‖fderiv ℝ g y‖ ≤ c * Mφ) ∧
        (∀ a b, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ c * Mφ * ‖a - b‖ ^ (α : ℝ)) ∧
        ∀ y' : Tang n, ‖y'‖ < r₀ / 2 →
          g y' = -(‖C.inwardNormal y'‖⁻¹ * φ (C.graphPoint y')) := by
  set θ : ℝ := (α : ℝ)
  have hθ0 : 0 < θ := hα0
  have hθ1 : θ < 1 := by exact_mod_cast hα1
  obtain ⟨hG2, ⟨Kg, hKg, hG1, hGh⟩, hq, -, -⟩ :=
    chart_geometry_bounds hn hθ0 hθ1 hM C hprof_c2 hprof_bd hprof_hold
  have hD1 : ∀ y' : Tang n, ‖fderiv ℝ C.profile y'‖ ≤ M := fun y' ↦ by
    simpa [norm_iteratedFDeriv_one] using hprof_bd 1 (by norm_num) y'
  have hlip2 : ∀ a b : Tang n, |C.profile a - C.profile b| ≤ M * ‖a - b‖ := fun a b ↦ by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hprof_c2.differentiable (by norm_num) z) (fun z _ ↦ hD1 z)
      (mem_univ b) (mem_univ a)
  have hlip : ∀ y' : Tang n, |C.profile y'| ≤ M * ‖y'‖ := fun y' ↦ by
    simpa [h0] using hlip2 y' 0
  have hGfr : ∀ y' : Tang n, ‖y'‖ < r₀ → C.graphPoint y' ∈ closure Ω := fun y' hy' ↦ by
    rw [BoundaryGraphChart.graphPoint_apply]
    exact frontier_subset_closure (C.graphPoint_mem_frontier hn hr₀ hM h0 hlip2 hmatch hy')
  -- the cutoff and the supported factor `w₂ = θ ‖N‖⁻¹`
  obtain ⟨_, _, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := Tang n)
  obtain ⟨ψc, hψc, hψr, hψ1, hψs, -, -⟩ :=
    hcut 0 (r := r₀ / 2) (R := 3 * r₀ / 4) (by positivity) (by linarith)
  have hψc2 : ContDiff ℝ 2 ψc := hψc.of_le (WithTop.coe_le_coe.2 le_top)
  have hψcs : HasCompactSupport ψc :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 * r₀ / 4))
      ((subset_tsupport _).trans hψs)
  have hψg := isGlobalC1Holder_of_hasCompactSupport hθ0 hθ1.le hψc2 hψcs
  set w₂ : Tang n → ℝ := fun y ↦ ψc y * ‖C.inwardNormal y‖⁻¹
  have hw₂ : IsGlobalC1Holder θ w₂ := by
    simpa [w₂] using hψg.bilinear hθ0 hθ1.le (ContinuousLinearMap.mul ℝ ℝ) hq
  obtain ⟨Kw, hKw, hw₂h⟩ := hw₂.holder hθ0 hθ1.le
  obtain ⟨hw₂c, Bw, hBw, hw₂0, hw₂1, hw₂2⟩ := isGlobalC1Holder_iff.mp hw₂
  set s : Set (Tang n) := ball 0 r₀
  have hsupp : tsupport w₂ ⊆ s := by
    refine (closure_mono fun y hy ↦ ?_).trans (hψs.trans (closedBall_subset_ball (by linarith)))
    by_contra h0'
    exact hy (by simp [w₂, show ψc y = 0 by simpa using h0'])
  -- constants
  set Ht : ℝ := Kg ^ θ * Kg + Kg
  set L := ContinuousLinearMap.mul ℝ ℝ
  set c : ℝ := 2 * Bw * (1 + Kg) +
    2 * ‖L‖ * ((1 + Kg) * (Kw + Bw) + Bw * (3 * (1 + Kg) + Ht))
  refine ⟨c, by positivity, ?_⟩
  intro φ Mφ hMφ hφc hφd hφb hφh
  obtain ⟨hfc, hfb, hfh⟩ := trace_graphPoint_bounds hn hα0 hM hKg hMφ hΩ C hmatch hlip hGfr
    (hG2.differentiable (by norm_num)) hG1 hGh hφc hφd hφb hφh
  set f : Tang n → ℝ := fun y' ↦ φ (C.graphPoint y')
  set Mf : ℝ≥0 := ((1 + Kg) * Mφ).toNNReal
  have hMf : (Mf : ℝ) = (1 + Kg) * Mφ := Real.coe_toNNReal _ (by positivity)
  set Nw : ℝ≥0 := Bw.toNNReal
  have hNw : (Nw : ℝ) = Bw := Real.coe_toNNReal _ hBw
  have hfj : ∀ j ≤ 1, ∀ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ ≤ Mf := by
    intro j hj x hx
    rw [hMf]
    interval_cases j
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; nlinarith [(hfb x hx).1]
    · rw [norm_iteratedFDeriv_one]; nlinarith [(hfb x hx).2]
  have hwj : ∀ j ≤ 1, ∀ x, ‖iteratedFDeriv ℝ j w₂ x‖ ≤ Nw := by
    intro j hj x
    rw [hNw]
    interval_cases j
    · rw [norm_iteratedFDeriv_zero]; exact hw₂0 x
    · rw [norm_iteratedFDeriv_one]; exact hw₂1 x
  have hfH : ∀ j ≤ 1, HolderOnWith (Mf + 2 * Mf + (Ht * Mφ).toNNReal) α
      (iteratedFDeriv ℝ j f) s := by
    intro j hj
    interval_cases j
    · exact (hfc.holderOnWith_iteratedFDeriv_of_lt isOpen_ball (convex_ball _ _)
        (by norm_num) hα1.le (hfj 0 (by norm_num)) (hfj 1 le_rfl)).mono_const le_self_add
    · rw [TauCeti.holderOnWith_iteratedFDeriv_succ_iff,
        TauCeti.holderOnWith_iteratedFDeriv_zero_iff]
      refine (HolderOnWith.of_dist_le fun a ha b hb ↦ ?_).mono_const le_add_self
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact (hfh a ha b hb).trans_eq (by ring)
  have hwH : ∀ j ≤ 1, HolderWith (Kw.toNNReal + Nw) α (iteratedFDeriv ℝ j w₂) := by
    intro j hj
    rw [← holderOnWith_univ]
    interval_cases j
    · rw [TauCeti.holderOnWith_iteratedFDeriv_zero_iff]
      refine (HolderOnWith.of_dist_le fun a _ b _ ↦ ?_).mono_const le_self_add
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hKw]; exact hw₂h a b
    · rw [TauCeti.holderOnWith_iteratedFDeriv_succ_iff,
        TauCeti.holderOnWith_iteratedFDeriv_zero_iff]
      refine (HolderOnWith.of_dist_le fun a _ b _ ↦ ?_).mono_const le_add_self
      rw [dist_eq_norm, dist_eq_norm, hNw]; exact hw₂2 a b
  have hLeib := L.holderWith_iteratedFDeriv_of_tsupport_subset_right (k := 1)
    hfc hw₂c isOpen_ball hsupp hfj hwj hfH hwH
  have hprod : (fun x ↦ L (f x) (w₂ x)) = fun x ↦ w₂ x • f x := by
    funext x; simp [L, mul_comm]
  rw [hprod] at hLeib
  have hgc : ContDiff ℝ 1 (fun x ↦ w₂ x • f x) :=
    hfc.contDiff_smul_of_tsupport_subset isOpen_ball hw₂c.contDiffOn hsupp
  have hjet := fun (j : ℕ) (hj : j ≤ 1) (x : Tang n) ↦
    TauCeti.norm_iteratedFDeriv_cutoff_smul_le (k := 1) hfc hw₂c isOpen_ball hsupp hj hfj hwj x
  have hjet' : ∀ j ≤ 1, ∀ x, ‖iteratedFDeriv ℝ j (fun x ↦ w₂ x • f x) x‖ ≤ c * Mφ := by
    intro j hj x
    refine (hjet j hj x).trans ?_
    rw [hNw, hMf]
    have h2 : (2 : ℝ) ^ j ≤ 2 := by
      calc (2 : ℝ) ^ j ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) hj
        _ = 2 := by norm_num
    have hrest : 0 ≤ 2 * ‖L‖ * ((1 + Kg) * (Kw + Bw) + Bw * (3 * (1 + Kg) + Ht)) * Mφ := by
      positivity
    nlinarith [mul_nonneg (mul_nonneg hBw (by positivity : (0 : ℝ) ≤ 1 + Kg)) hMφ]
  refine ⟨fun y ↦ -(w₂ y • f y), hgc.neg, fun y ↦ ?_, fun y ↦ ?_, fun a b ↦ ?_, ?_⟩
  · simpa [norm_iteratedFDeriv_zero, abs_neg] using hjet' 0 (by norm_num) y
  · rw [fderiv_fun_neg, norm_neg, ← norm_iteratedFDeriv_one]; exact hjet' 1 le_rfl y
  · rw [fderiv_fun_neg, fderiv_fun_neg, neg_sub_neg, norm_sub_rev]
    have h := holderOnWith_univ.mpr hLeib
    rw [TauCeti.holderOnWith_iteratedFDeriv_succ_iff,
      TauCeti.holderOnWith_iteratedFDeriv_zero_iff] at h
    have h' := h.dist_le (mem_univ a) (mem_univ b)
    rw [dist_eq_norm, dist_eq_norm] at h'
    refine h'.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
    simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_pow, NNReal.coe_ofNat, coe_nnNorm,
      hMf, hNw, Real.coe_toNNReal _ hKw, Real.coe_toNNReal _ (show 0 ≤ Ht * Mφ by positivity)]
    have hrest : 0 ≤ 2 * Bw * (1 + Kg) * Mφ := by positivity
    nlinarith [mul_nonneg (norm_nonneg L) hMφ]
  · intro y' hy'
    have h1 : ψc y' = 1 := hψ1 (mem_closedBall_zero_iff.2 hy'.le)
    simp [w₂, f, h1]

end ReactionDiffusionLib.ObliqueProblem.NormalLift

end
