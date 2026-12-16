/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.GlobalExtensionFamily

/-!
# Global flattening charts of a `C^{1,1}` domain

Flattening layer of the bounded-domain assembly. A `C^{1,1}`
domain `Ω ⊆ ℝ^d` (`TauCeti.PDE.IsC11Domain`, Euclidean coordinates) has at each boundary point
`x₀` a local `C^{1,1}` diffeomorphism `Ψ : V → U` with `Ψ(V ∩ {y₀ > 0}) = U ∩ Ω`. The
change-of-variables theory (`ChangeOfVariables`) works in Krylov's coordinates `Fin d → ℝ` and
needs a *global* map with Lipschitz derivative, bounded derivative and an antilipschitz bound.

`exists_flat_chart` produces such a global map `Ψ̃ : (Fin d → ℝ) → (Fin d → ℝ)`:
- conjugate the chart by `EuclideanSpace.equiv`;
- modify it outside a small ball `B_r(y₀)` into its affine part
  `y ↦ Ψ(y₀) + DΨ(y₀)(y − y₀)` with the cut-off of `ChangeOfVariables.globalExt`;
  for `r` small the modification is a small Lipschitz perturbation of an invertible linear
  map, hence globally antilipschitz (`ChangeOfVariables.isC11Family_globalExt`);
- on `B_r(y₀)` it agrees with the chart, so it flattens `Ω`:
  `Ψ̃ y ∈ Ω ↔ y_0 > 0` for `y ∈ B_r(y₀)`;
- a neighbourhood `W` of `x₀` is covered: `Ψ̃ y ∈ W ⇒ y ∈ B_{r/4}(y₀)` (supports of cut-offs
  near `x₀` pull back into the quarter ball).

## References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 (domains of class `C^{k,α}`, flattening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open Filter Topology Set Function Metric
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped NNReal

variable {d : ℕ}

/-- `EuclideanSpace ℝ (Fin d) ≃L (Fin d → ℝ)`. -/
noncomputable abbrev euc (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  EuclideanSpace.equiv (Fin d) ℝ

theorem euc_symm_apply (y : Fin d → ℝ) : (euc d).symm y = WithLp.toLp 2 y := rfl

theorem euc_apply (x : EuclideanSpace ℝ (Fin d)) : euc d x = WithLp.ofLp x := rfl

/-- Conjugation of a map on `EuclideanSpace` to `Fin d → ℝ`. -/
noncomputable def conjE (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (Fin d → ℝ) → Fin d → ℝ :=
  fun y => euc d (f ((euc d).symm y))

/-- Conjugation of a linear map. -/
noncomputable def conjL (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  (euc d).toContinuousLinearMap.comp (A.comp (euc d).symm.toContinuousLinearMap)

theorem conjL_apply (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) : conjL A v = euc d (A ((euc d).symm v)) := rfl

theorem hasFDerivAt_conjE {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {y : Fin d → ℝ}
    (h : HasFDerivAt f A ((euc d).symm y)) : HasFDerivAt (conjE f) (conjL A) y :=
  (euc d).hasFDerivAt.comp y (h.comp y (euc d).symm.hasFDerivAt)

theorem norm_conjL_le (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖conjL A‖ ≤ ‖(euc d).toContinuousLinearMap‖ * ‖A‖ *
      ‖(euc d).symm.toContinuousLinearMap‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)

theorem conjL_sub (A B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    conjL A - conjL B = conjL (A - B) := by
  ext v i
  simp [conjL_apply]

/-- A translate of an antilipschitz map is antilipschitz. -/
theorem antilipschitzWith_add_const {L : ℝ≥0} {f : (Fin d → ℝ) → Fin d → ℝ}
    (hf : AntilipschitzWith L f) (c : Fin d → ℝ) : AntilipschitzWith L fun y => f y + c :=
  AntilipschitzWith.of_le_mul_dist fun x y => by
    rw [dist_add_right]; exact hf.le_mul_dist x y

/-- **Global flattening chart at a boundary point.** For a `C^{1,1}` domain `Ω` and
`x₀ ∈ ∂Ω` there are a global map `Ψ : (Fin d → ℝ) → (Fin d → ℝ)` with `K`-Lipschitz,
`M`-bounded derivative `DΨ`, `L`-antilipschitz, a point `y₀` with `Ψ y₀ = x₀`, a radius `r > 0`
such that `Ψ y ∈ Ω ↔ y_0 > 0` for `y ∈ B_r(y₀)`, and an open neighbourhood `W` of `x₀` whose
preimage lies in `B_{r/4}(y₀)`. -/
theorem exists_flat_chart (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd Ω) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (Ψ : (Fin d → ℝ) → Fin d → ℝ) (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
      (K L : ℝ≥0) (M : ℝ) (y₀ : Fin d → ℝ) (r : ℝ) (W : Set (EuclideanSpace ℝ (Fin d))),
      0 < r ∧ (∀ y, HasFDerivAt Ψ (DΨ y) y) ∧ LipschitzWith K DΨ ∧ (∀ y, ‖DΨ y‖ ≤ M) ∧
      AntilipschitzWith L Ψ ∧ WithLp.toLp 2 (Ψ y₀) = x₀ ∧
      (∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩) ∧
      IsOpen W ∧ x₀ ∈ W ∧ ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4) := by
  obtain ⟨-, -, -, hch⟩ := (TauCeti.PDE.isC11Domain_iff hd Ω).1 hΩ
  obtain ⟨U, V, Φe, Ψe, K, hU, hV, hx₀U, hΦmaps, hΨmaps, hL, hR, hΦcd, hΨcd, -, hΨlip,
    hmem⟩ := hch x₀ hx₀
  set e := euc d with he
  set ψ : (Fin d → ℝ) → Fin d → ℝ := conjE Ψe with hψ
  set φ : (Fin d → ℝ) → Fin d → ℝ := conjE Φe with hφ
  set Vf : Set (Fin d → ℝ) := e.symm ⁻¹' V with hVfdef
  set y₀ : Fin d → ℝ := e (Φe x₀) with hy₀def
  have hVf : IsOpen Vf := hV.preimage e.symm.continuous
  have hy₀ : y₀ ∈ Vf := by
    simp only [hVfdef, hy₀def, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact hΦmaps hx₀U
  have hΨd : ∀ x ∈ V, HasFDerivAt Ψe (fderiv ℝ Ψe x) x := fun x hx =>
    ((hΨcd.differentiableOn one_ne_zero x hx).differentiableAt (hV.mem_nhds hx)).hasFDerivAt
  have hΦd : ∀ x ∈ U, HasFDerivAt Φe (fderiv ℝ Φe x) x := fun x hx =>
    ((hΦcd.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  set Dψ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := fun y =>
    conjL (fderiv ℝ Ψe (e.symm y)) with hDψ
  have hψd : ∀ y ∈ Vf, HasFDerivAt ψ (Dψ y) y := fun y hy => hasFDerivAt_conjE (hΨd _ hy)
  set ce : ℝ := ‖e.toContinuousLinearMap‖ with hce
  set cs : ℝ := ‖e.symm.toContinuousLinearMap‖ with hcs
  have hce0 : 0 ≤ ce := norm_nonneg _
  have hcs0 : 0 ≤ cs := norm_nonneg _
  set K' : ℝ := ce * K * cs * cs with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hDψlip : ∀ y ∈ Vf, ∀ y' ∈ Vf, ‖Dψ y - Dψ y'‖ ≤ K' * ‖y - y'‖ := by
    intro y hy y' hy'
    simp only [hDψ]
    rw [conjL_sub]
    refine (norm_conjL_le _).trans ?_
    have h1 : ‖fderiv ℝ Ψe (e.symm y) - fderiv ℝ Ψe (e.symm y')‖ ≤
        K * ‖e.symm y - e.symm y'‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]; exact hΨlip.dist_le_mul _ hy _ hy'
    have h2 : ‖e.symm y - e.symm y'‖ ≤ cs * ‖y - y'‖ := by
      rw [← map_sub]; exact e.symm.toContinuousLinearMap.le_opNorm _
    have h3 : ‖fderiv ℝ Ψe (e.symm y) - fderiv ℝ Ψe (e.symm y')‖ ≤ K * (cs * ‖y - y'‖) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
    calc ce * ‖fderiv ℝ Ψe (e.symm y) - fderiv ℝ Ψe (e.symm y')‖ * cs
        ≤ ce * (K * (cs * ‖y - y'‖)) * cs :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hce0) hcs0
      _ = K' * ‖y - y'‖ := by rw [hK']; ring
  -- invertibility of `A = Dψ y₀`
  set A := Dψ y₀ with hA
  have hψy₀ : e.symm (ψ y₀) = x₀ := by
    simp only [hψ, conjE, hy₀def]
    exact hL hx₀U
  have hφd : HasFDerivAt φ (conjL (fderiv ℝ Φe x₀)) (ψ y₀) :=
    hasFDerivAt_conjE (by rw [hψy₀]; exact hΦd x₀ hx₀U)
  have hcomp : (conjL (fderiv ℝ Φe x₀)).comp A = ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
    have h1 : HasFDerivAt (φ ∘ ψ) ((conjL (fderiv ℝ Φe x₀)).comp A) y₀ :=
      hφd.comp y₀ (hψd y₀ hy₀)
    have hev : (φ ∘ ψ) =ᶠ[𝓝 y₀] id := by
      filter_upwards [hVf.mem_nhds hy₀] with y hy
      simp only [comp_apply, hφ, hψ, conjE, ContinuousLinearEquiv.symm_apply_apply, id]
      rw [hR hy, ContinuousLinearEquiv.apply_symm_apply]
    exact (h1.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id y₀)
  set a : ℝ := ce * ‖fderiv ℝ Φe x₀‖ * cs with ha
  have ha0 : 0 ≤ a := by positivity
  have hAinv : ∀ v, ‖v‖ ≤ a * ‖A v‖ := fun v => by
    have e1 : v = (conjL (fderiv ℝ Φe x₀)) (A v) := by
      have := congrArg (fun T => T v) hcomp
      simpa using this.symm
    calc ‖v‖ = ‖(conjL (fderiv ℝ Φe x₀)) (A v)‖ := by rw [← e1]
      _ ≤ ‖conjL (fderiv ℝ Φe x₀)‖ * ‖A v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ a * ‖A v‖ := mul_le_mul_of_nonneg_right (norm_conjL_le _) (norm_nonneg _)
  -- the radius
  obtain ⟨C, hC0, hC1, hC2⟩ := exists_unitBump_bounds (d := d)
  obtain ⟨ρ0, hρ0, hball⟩ := Metric.isOpen_iff.1 hVf y₀ hy₀
  set D : ℝ := 12 * (a + 1) * (1 + 3 * C) * (K' + 1) with hD
  have hD0 : 0 < D := by positivity
  set r : ℝ := min (ρ0 / 4) (1 / D) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hr1 : r ≤ ρ0 / 4 := min_le_left _ _
  have hr2 : r ≤ 1 / D := min_le_right _ _
  have h3r : ball y₀ (3 * r) ⊆ Vf := (ball_subset_ball (by linarith)).trans hball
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
  -- the translated chart and its global extension
  set ψ' : (Fin d → ℝ) → Fin d → ℝ := fun y => ψ y - ψ y₀ + y₀ with hψ'
  have hfam := isC11Family_globalExt hC0 hC1 hC2 (x₀ := y₀) hr0 (Φ := fun _ => ψ')
    (Φt := fun _ _ => 0) (DΦ := fun _ => Dψ) (A := A) ha0 hε0 hK'0 le_rfl hAinv
    (fun _ x hx => ((hψd x (h3r hx)).sub_const (ψ y₀)).add_const y₀)
    (fun _ x hx => by
      have := hDψlip x (h3r hx) y₀ hy₀
      refine this.trans (mul_le_mul_of_nonneg_left ?_ hK'0)
      rw [← dist_eq_norm]; exact (mem_ball.1 hx).le)
    (fun _ x hx y hy => hDψlip x (h3r hx) y (h3r hy))
    (by
      have hlip : LipschitzOnWith K'.toNNReal Dψ (ball y₀ (3 * r)) :=
        LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
          rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK'0]
          exact hDψlip x (h3r hx) y (h3r hy)
      exact hlip.continuousOn.comp continuous_snd.continuousOn fun z hz => hz)
    (fun _ => by simp [hψ'])
    (fun _ _ _ _ => by simp)
    (Eventually.of_forall fun z _ => hasDerivAt_const _ _) measurable_const
    (fun _ _ _ => by simp) hsmall
  set Ψt : (Fin d → ℝ) → Fin d → ℝ := fun y =>
    globalExt (fun _ => ψ') A y₀ r 0 y + (ψ y₀ - y₀) with hΨt
  have hagree : ∀ y ∈ ball y₀ r, Ψt y = ψ y := fun y hy => by
    simp only [hΨt, globalExt_eq hr0 0 (mem_ball.1 hy).le, hψ']
    abel
  have hanti : AntilipschitzWith _ Ψt := antilipschitzWith_add_const (hfam.antilipschitz 0) _
  -- the neighbourhood
  set W : Set (EuclideanSpace ℝ (Fin d)) := U ∩ (fun x => e (Φe x)) ⁻¹' ball y₀ (r / 4)
    with hW
  have hWo : IsOpen W :=
    (e.continuous.comp_continuousOn hΦcd.continuousOn).isOpen_inter_preimage hU isOpen_ball
  refine ⟨Ψt, fun y => globalExtD (fun _ => ψ') (fun _ => Dψ) A y₀ r 0 y, _, _, _, y₀, r, W,
    hr0, fun y => (hfam.hasFDerivAt 0 y).add_const _, hfam.lipschitz_deriv 0,
    hfam.norm_deriv_le 0, hanti, ?_, ?_, hWo, ?_, ?_⟩
  · rw [hagree y₀ (mem_ball_self hr0), ← euc_symm_apply]
    exact hψy₀
  · intro y hy
    rw [hagree y hy, ← euc_symm_apply]
    have hyV : e.symm y ∈ V := h3r (ball_subset_ball (by linarith) hy)
    have e1 : e.symm (ψ y) = Ψe (e.symm y) := (euc d).symm_apply_apply _
    rw [e1, hmem _ (hΨmaps hyV), hR hyV, euc_symm_apply]
  · refine ⟨hx₀U, ?_⟩
    simp only [mem_preimage, ← hy₀def]
    exact mem_ball_self (by linarith)
  · intro y hy
    obtain ⟨hyU, hyB⟩ := hy
    simp only [mem_preimage] at hyB
    set y' := e (Φe (WithLp.toLp 2 (Ψt y))) with hy'
    have hy'r : y' ∈ ball y₀ r := ball_subset_ball (by linarith) hyB
    have e2 : Ψt y' = Ψt y := by
      rw [hagree y' hy'r]
      change (euc d) (Ψe ((euc d).symm ((euc d) (Φe (WithLp.toLp 2 (Ψt y)))))) = Ψt y
      rw [ContinuousLinearEquiv.symm_apply_apply, hL hyU]
      rfl
    rw [← hanti.injective e2]
    exact hyB

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
