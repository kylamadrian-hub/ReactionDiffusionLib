/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Chart

/-!
# Globalising a local `C^{1,1}` map with invertible derivative

Flattening layer of the bounded-domain assembly. A map `f` defined
near `y₀`, with `K'`-Lipschitz derivative and `‖v‖ ≤ a ‖Df(y₀) v‖`, agrees on a small ball
`B_r(y₀)` (any `r ≤ ρ` small enough) with a global map `F : ℝ^d → ℝ^d` that has a Lipschitz,
bounded derivative and is antilipschitz (`exists_global_ext`). This is the construction used
in `exists_flat_chart` for the chart inverse `Ψ`; it applies equally to the chart `Φ` itself
(needed for the reverse transport from the half-space back to the domain).

## References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open Filter Topology Set Function Metric
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped NNReal

variable {d : ℕ}

/-- **Global extension of a local `C^{1,1}` map with invertible derivative.** -/
theorem exists_global_ext {f : (Fin d → ℝ) → Fin d → ℝ}
    {Df : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {V : Set (Fin d → ℝ)} (hV : IsOpen V)
    {y₀ : Fin d → ℝ} (hy₀ : y₀ ∈ V) (hf : ∀ y ∈ V, HasFDerivAt f (Df y) y) {K' : ℝ}
    (hK'0 : 0 ≤ K') (hlip : ∀ y ∈ V, ∀ y' ∈ V, ‖Df y - Df y'‖ ≤ K' * ‖y - y'‖) {a : ℝ}
    (ha0 : 0 ≤ a) (hA : ∀ v, ‖v‖ ≤ a * ‖Df y₀ v‖) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (r : ℝ) (F : (Fin d → ℝ) → Fin d → ℝ) (DF : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
      (K L : ℝ≥0) (M : ℝ), 0 < r ∧ r ≤ ρ ∧ ball y₀ r ⊆ V ∧ (∀ y, HasFDerivAt F (DF y) y) ∧
      LipschitzWith K DF ∧ (∀ y, ‖DF y‖ ≤ M) ∧ AntilipschitzWith L F ∧
      ∀ y ∈ ball y₀ r, F y = f y := by
  obtain ⟨C, hC0, hC1, hC2⟩ := exists_unitBump_bounds (d := d)
  obtain ⟨ρ0, hρ0, hball⟩ := Metric.isOpen_iff.1 hV y₀ hy₀
  set D : ℝ := 12 * (a + 1) * (1 + 3 * C) * (K' + 1) with hD
  have hD0 : 0 < D := by positivity
  set r : ℝ := min (min (ρ0 / 4) (1 / D)) ρ with hr
  have hr0 : 0 < r := lt_min (lt_min (by positivity) (by positivity)) hρ
  have hr1 : r ≤ ρ0 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ 1 / D := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ ρ := min_le_right _ _
  have h3r : ball y₀ (3 * r) ⊆ V := (ball_subset_ball (by linarith)).trans hball
  set ε : ℝ := K' * (3 * r) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hsmall : a * ((1 + 3 * C) * ε) < 1 := by
    have hrD : r * D ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hr2 hD0.le
      rwa [one_div, inv_mul_cancel₀ hD0.ne'] at this
    have h1 : a * ((1 + 3 * C) * ε) ≤ (a + 1) * ((1 + 3 * C) * ((K' + 1) * (3 * r))) := by
      rw [hε]
      have h2 : K' * (3 * r) ≤ (K' + 1) * (3 * r) := by nlinarith
      have h3 : (1 + 3 * C) * (K' * (3 * r)) ≤ (1 + 3 * C) * ((K' + 1) * (3 * r)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      exact mul_le_mul (by linarith) h3 (by positivity) (by positivity)
    have h4 : (a + 1) * ((1 + 3 * C) * ((K' + 1) * (3 * r))) = r * D / 4 := by
      rw [hD]; ring
    linarith
  set f' : (Fin d → ℝ) → Fin d → ℝ := fun y => f y - f y₀ + y₀ with hf'
  have hfam := isC11Family_globalExt hC0 hC1 hC2 (x₀ := y₀) hr0 (Φ := fun _ => f')
    (Φt := fun _ _ => 0) (DΦ := fun _ => Df) (A := Df y₀) ha0 hε0 hK'0 le_rfl hA
    (fun _ x hx => ((hf x (h3r hx)).sub_const (f y₀)).add_const y₀)
    (fun _ x hx => by
      have := hlip x (h3r hx) y₀ hy₀
      refine this.trans (mul_le_mul_of_nonneg_left ?_ hK'0)
      rw [← dist_eq_norm]; exact (mem_ball.1 hx).le)
    (fun _ x hx y hy => hlip x (h3r hx) y (h3r hy))
    (by
      have hl : LipschitzOnWith K'.toNNReal Df (ball y₀ (3 * r)) :=
        LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
          rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK'0]
          exact hlip x (h3r hx) y (h3r hy)
      exact hl.continuousOn.comp continuous_snd.continuousOn fun z hz => hz)
    (fun _ => by simp [hf'])
    (fun _ _ _ _ => by simp)
    (Eventually.of_forall fun z _ => hasDerivAt_const _ _) measurable_const
    (fun _ _ _ => by simp) hsmall
  refine ⟨r, fun y => globalExt (fun _ => f') (Df y₀) y₀ r 0 y + (f y₀ - y₀),
    fun y => globalExtD (fun _ => f') (fun _ => Df) (Df y₀) y₀ r 0 y, _, _, _, hr0, hr3,
    (ball_subset_ball (by linarith)).trans h3r, fun y => (hfam.hasFDerivAt 0 y).add_const _,
    hfam.lipschitz_deriv 0, hfam.norm_deriv_le 0,
    antilipschitzWith_add_const (hfam.antilipschitz 0) _, fun y hy => ?_⟩
  simp only [globalExt_eq hr0 0 (mem_ball.1 hy).le, hf']
  abel

/-- The conjugated derivative of a `C^{1,1}` chart piece is Lipschitz on the preimage. -/
theorem conjL_fderiv_lip {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0} (hlip : LipschitzOnWith K (fderiv ℝ g) U)
    (y : Fin d → ℝ) (hy : (euc d).symm y ∈ U) (y' : Fin d → ℝ) (hy' : (euc d).symm y' ∈ U) :
    ‖conjL (fderiv ℝ g ((euc d).symm y)) - conjL (fderiv ℝ g ((euc d).symm y'))‖ ≤
      ‖(euc d).toContinuousLinearMap‖ * K * ‖(euc d).symm.toContinuousLinearMap‖ *
        ‖(euc d).symm.toContinuousLinearMap‖ * ‖y - y'‖ := by
  rw [conjL_sub]
  refine (norm_conjL_le _).trans ?_
  have h1 : ‖fderiv ℝ g ((euc d).symm y) - fderiv ℝ g ((euc d).symm y')‖ ≤
      K * ‖(euc d).symm y - (euc d).symm y'‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact hlip.dist_le_mul _ hy _ hy'
  have h2 : ‖(euc d).symm y - (euc d).symm y'‖ ≤
      ‖(euc d).symm.toContinuousLinearMap‖ * ‖y - y'‖ := by
    rw [← map_sub]; exact (euc d).symm.toContinuousLinearMap.le_opNorm _
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
  calc ‖(euc d).toContinuousLinearMap‖ *
        ‖fderiv ℝ g ((euc d).symm y) - fderiv ℝ g ((euc d).symm y')‖ *
        ‖(euc d).symm.toContinuousLinearMap‖
      ≤ ‖(euc d).toContinuousLinearMap‖ * (K * (‖(euc d).symm.toContinuousLinearMap‖ *
          ‖y - y'‖)) * ‖(euc d).symm.toContinuousLinearMap‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
          (norm_nonneg _)
    _ = _ := by ring

/-- Left inverse from a one-sided composition identity near a point. -/
theorem norm_le_of_comp_eq_id {f g : (Fin d → ℝ) → Fin d → ℝ} {A B : (Fin d → ℝ) →L[ℝ]
    (Fin d → ℝ)} {y : Fin d → ℝ} (hf : HasFDerivAt f A y) (hg : HasFDerivAt g B (f y))
    (hev : (g ∘ f) =ᶠ[𝓝 y] id) (v : Fin d → ℝ) : ‖v‖ ≤ ‖B‖ * ‖A v‖ := by
  have hcomp : B.comp A = ContinuousLinearMap.id ℝ (Fin d → ℝ) :=
    ((hg.comp y hf).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id y)
  have e1 : v = B (A v) := by
    have := congrArg (fun T => T v) hcomp
    simpa using this.symm
  calc ‖v‖ = ‖B (A v)‖ := by rw [← e1]
    _ ≤ ‖B‖ * ‖A v‖ := ContinuousLinearMap.le_opNorm _ _

/-- **A pair of global charts.** For a `C^{1,1}` domain `Ω` and
`x₀ ∈ ∂Ω` there are global `C^{1,1}` antilipschitz maps `Ψ` (flat → curved) and `Φ`
(curved → flat), a point `y₀` with `Ψ y₀ = x₀` and a radius `r > 0` with
`Ψ y ∈ Ω ↔ y_0 > 0` and `Φ (Ψ y) = y` for `y ∈ B_r(y₀)`, and an open neighbourhood `W` of `x₀`
with `Ψ y ∈ W → y ∈ B_{r/4}(y₀)` and `Ψ (Φ x) = x` for `x ∈ W`. -/
theorem exists_flat_chart_pair (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd Ω) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (Ψ : (Fin d → ℝ) → Fin d → ℝ) (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
      (KΨ LΨ : ℝ≥0) (MΨ : ℝ) (Φ : (Fin d → ℝ) → Fin d → ℝ)
      (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (KΦ LΦ : ℝ≥0) (MΦ : ℝ)
      (y₀ : Fin d → ℝ) (r : ℝ) (W : Set (EuclideanSpace ℝ (Fin d))),
      0 < r ∧ (∀ y, HasFDerivAt Ψ (DΨ y) y) ∧ LipschitzWith KΨ DΨ ∧ (∀ y, ‖DΨ y‖ ≤ MΨ) ∧
      AntilipschitzWith LΨ Ψ ∧ (∀ x, HasFDerivAt Φ (DΦ x) x) ∧ LipschitzWith KΦ DΦ ∧
      (∀ x, ‖DΦ x‖ ≤ MΦ) ∧ AntilipschitzWith LΦ Φ ∧ WithLp.toLp 2 (Ψ y₀) = x₀ ∧
      (∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩) ∧
      (∀ y ∈ ball y₀ r, Φ (Ψ y) = y) ∧
      IsOpen W ∧ x₀ ∈ W ∧ (∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4)) ∧
      ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x := by
  obtain ⟨-, -, -, hch⟩ := (TauCeti.PDE.isC11Domain_iff hd Ω).1 hΩ
  obtain ⟨U, V, Φe, Ψe, K, hU, hV, hx₀U, hΦmaps, hΨmaps, hL, hR, hΦcd, hΨcd, hΦlip, hΨlip,
    hmem⟩ := hch x₀ hx₀
  set e := euc d with he
  set ψ : (Fin d → ℝ) → Fin d → ℝ := conjE Ψe with hψ
  set φ : (Fin d → ℝ) → Fin d → ℝ := conjE Φe with hφ
  set Vf : Set (Fin d → ℝ) := e.symm ⁻¹' V with hVfdef
  set Uf : Set (Fin d → ℝ) := e.symm ⁻¹' U with hUfdef
  set y₀ : Fin d → ℝ := e (Φe x₀) with hy₀def
  set x₀f : Fin d → ℝ := e x₀ with hx₀fdef
  have hVf : IsOpen Vf := hV.preimage e.symm.continuous
  have hUf : IsOpen Uf := hU.preimage e.symm.continuous
  have hy₀ : y₀ ∈ Vf := by
    simp only [hVfdef, hy₀def, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact hΦmaps hx₀U
  have hx₀f : x₀f ∈ Uf := by
    simp only [hUfdef, hx₀fdef, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact hx₀U
  have hΨd : ∀ x ∈ V, HasFDerivAt Ψe (fderiv ℝ Ψe x) x := fun x hx =>
    ((hΨcd.differentiableOn one_ne_zero x hx).differentiableAt (hV.mem_nhds hx)).hasFDerivAt
  have hΦd : ∀ x ∈ U, HasFDerivAt Φe (fderiv ℝ Φe x) x := fun x hx =>
    ((hΦcd.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hψd : ∀ y ∈ Vf, HasFDerivAt ψ (conjL (fderiv ℝ Ψe (e.symm y))) y := fun y hy =>
    hasFDerivAt_conjE (hΨd _ hy)
  have hφd : ∀ x ∈ Uf, HasFDerivAt φ (conjL (fderiv ℝ Φe (e.symm x))) x := fun x hx =>
    hasFDerivAt_conjE (hΦd _ hx)
  have hψy₀ : ψ y₀ = x₀f := by
    change (euc d) (Ψe ((euc d).symm ((euc d) (Φe x₀)))) = (euc d) x₀
    rw [ContinuousLinearEquiv.symm_apply_apply, hL hx₀U]
  have hφx₀ : φ x₀f = y₀ := by
    change (euc d) (Φe ((euc d).symm ((euc d) x₀))) = (euc d) (Φe x₀)
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hφψ : ∀ y ∈ Vf, φ (ψ y) = y := fun y hy => by
    change (euc d) (Φe ((euc d).symm ((euc d) (Ψe ((euc d).symm y))))) = y
    rw [ContinuousLinearEquiv.symm_apply_apply, hR hy, ContinuousLinearEquiv.apply_symm_apply]
  have hψφ : ∀ x ∈ Uf, ψ (φ x) = x := fun x hx => by
    change (euc d) (Ψe ((euc d).symm ((euc d) (Φe ((euc d).symm x))))) = x
    rw [ContinuousLinearEquiv.symm_apply_apply, hL hx, ContinuousLinearEquiv.apply_symm_apply]
  -- the forward chart `Φ`, globalised at `x₀f`
  have hAφ := norm_le_of_comp_eq_id (hφd x₀f hx₀f)
    (by rw [hφx₀]; exact hψd y₀ hy₀)
    (by filter_upwards [hUf.mem_nhds hx₀f] with x hx using hψφ x hx)
  obtain ⟨rΦ, Φt, DΦt, KΦ, LΦ, MΦ, hrΦ, -, hrΦU, hΦt, hDΦt, hMΦ, hantiΦ, hΦagree⟩ :=
    exists_global_ext hUf hx₀f hφd (by positivity)
      (fun x hx x' hx' => conjL_fderiv_lip hΦlip x hx x' hx') (norm_nonneg _) hAφ one_pos
  -- the inverse chart `Ψ`, globalised at `y₀` on a ball mapped into `B_{rΦ}(x₀f)`
  obtain ⟨δ, hδ, hδψ⟩ := Metric.continuousAt_iff.1 (hψd y₀ hy₀).continuousAt rΦ hrΦ
  have hAψ := norm_le_of_comp_eq_id (hψd y₀ hy₀)
    (by rw [hψy₀]; exact hφd x₀f hx₀f)
    (by filter_upwards [hVf.mem_nhds hy₀] with y hy using hφψ y hy)
  obtain ⟨r, Ψt, DΨt, KΨ, LΨ, MΨ, hr, hrδ, hrV, hΨt, hDΨt, hMΨ, hantiΨ, hΨagree⟩ :=
    exists_global_ext hVf hy₀ hψd (by positivity)
      (fun y hy y' hy' => conjL_fderiv_lip hΨlip y hy y' hy') (norm_nonneg _) hAψ hδ
  have hψball : ∀ y ∈ ball y₀ r, ψ y ∈ ball x₀f rΦ := fun y hy => by
    have := hδψ (lt_of_lt_of_le (mem_ball.1 hy) hrδ)
    rw [hψy₀] at this
    exact this
  -- the neighbourhood
  set W : Set (EuclideanSpace ℝ (Fin d)) :=
    (U ∩ (fun x => e (Φe x)) ⁻¹' ball y₀ (r / 4)) ∩ e ⁻¹' ball x₀f rΦ with hW
  have hWo : IsOpen W :=
    ((e.continuous.comp_continuousOn hΦcd.continuousOn).isOpen_inter_preimage hU
      isOpen_ball).inter (isOpen_ball.preimage e.continuous)
  refine ⟨Ψt, DΨt, KΨ, LΨ, MΨ, Φt, DΦt, KΦ, LΦ, MΦ, y₀, r, W, hr, hΨt, hDΨt, hMΨ, hantiΨ,
    hΦt, hDΦt, hMΦ, hantiΦ, ?_, ?_, ?_, hWo, ?_, ?_, ?_⟩
  · rw [hΨagree y₀ (mem_ball_self hr), hψy₀, hx₀fdef]
    exact (euc d).symm_apply_apply x₀
  · intro y hy
    rw [hΨagree y hy, ← euc_symm_apply]
    have hyV : e.symm y ∈ V := hrV hy
    have e1 : e.symm (ψ y) = Ψe (e.symm y) := (euc d).symm_apply_apply _
    rw [e1, hmem _ (hΨmaps hyV), hR hyV, euc_symm_apply]
  · intro y hy
    rw [hΨagree y hy, hΦagree _ (hψball y hy), hφψ y (hrV hy)]
  · refine ⟨⟨hx₀U, ?_⟩, ?_⟩
    · simp only [mem_preimage, ← hy₀def]
      exact mem_ball_self (by linarith)
    · simp only [mem_preimage, ← hx₀fdef]
      exact mem_ball_self hrΦ
  · intro y hy
    obtain ⟨⟨hyU, hyB⟩, -⟩ := hy
    simp only [mem_preimage] at hyB
    set y' := e (Φe (WithLp.toLp 2 (Ψt y))) with hy'
    have hy'r : y' ∈ ball y₀ r := ball_subset_ball (by linarith) hyB
    have e2 : Ψt y' = Ψt y := by
      rw [hΨagree y' hy'r]
      change (euc d) (Ψe ((euc d).symm ((euc d) (Φe (WithLp.toLp 2 (Ψt y)))))) = Ψt y
      rw [ContinuousLinearEquiv.symm_apply_apply, hL hyU]
      rfl
    rw [← hantiΨ.injective e2]
    exact hyB
  · intro x hx
    obtain ⟨⟨hxU, hxB⟩, hxB'⟩ := hx
    simp only [mem_preimage] at hxB hxB'
    have h1 : Φt (WithLp.ofLp x) = e (Φe x) := by
      rw [← euc_apply, hΦagree _ hxB']
      change (euc d) (Φe ((euc d).symm ((euc d) x))) = (euc d) (Φe x)
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [h1, hΨagree _ (ball_subset_ball (by linarith) hxB)]
    change (euc d) (Ψe ((euc d).symm ((euc d) (Φe x)))) = (euc d) x
    rw [ContinuousLinearEquiv.symm_apply_apply, hL hxU]

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
