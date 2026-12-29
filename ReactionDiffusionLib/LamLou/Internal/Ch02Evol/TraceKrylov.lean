/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.TraceCyl
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Coord
public import ReactionDiffusionLib.ParabolicOblique.IsW01pZero
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ExteriorBall
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# The boundary condition `B u − g ∈ W̊^{0,1}_q` holds pointwise (internal)

The sealed oblique parabolic theory (`ParabolicOblique.parabolic_obliqueRobin_ivp`) states the
boundary condition as `B u − g ∈ W̊^{0,1}_q((0, T) × Ω)` (`ParabolicOblique.IsW01pZero`, Krylov's
time-first coordinates). This file shows: if `h ∈ W̊^{0,1}_q((0, T) × Ω)`, `q > N + 1`, has a
representative continuous on `Ω̄ × (0, T)` (space first), then that representative vanishes on
`∂Ω × (0, T)` (`eqOn_lateral_zero_of_isW01pZero`, for `C^{2,α}` domains). A function that agrees
a.e. with an element of `W̊^{0,1}_q` is again in `W̊^{0,1}_q` (`IsW01pZero.congr_ae`), so `h` may
be any a.e. representative (e.g. `B u − g` written with the continuous gradient from the Sobolev
embedding). This is the parabolic analogue of `PrincipalEigen.eqOn_frontier_zero_of_isW1pZeroOn`
(Lam–Lou, p. 15), item MI-1(b) of the Ch. 2–3 plan.

## Main statements

* `IsW01pZero.congr_ae`
* `eq_zero_of_isW01pZero_of_balls`
* `eqOn_lateral_zero_of_isW01pZero`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology Metric TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal NNReal

variable {n : ℕ}

/-- `W̊^{0,1}_p` is invariant under a.e. modification. -/
theorem _root_.ReactionDiffusionLib.ParabolicOblique.IsW01pZero.congr_ae {p : ℝ≥0∞}
    {Q : Set (ℝ × (Fin n → ℝ))} {h h' : ℝ × (Fin n → ℝ) → ℂ} (hW : IsW01pZero p Q h)
    (he : h =ᵐ[volume.restrict Q] h') : IsW01pZero p Q h' := by
  obtain ⟨hh, hx, φ, hhx, hφ, h0, h1⟩ := hW
  refine ⟨hh.ae_eq he, hx, φ, hhx, hφ, ?_, h1⟩
  refine h0.congr fun k => eLpNorm_congr_ae ?_
  filter_upwards [he] with z hz
  simp [hz]

/-- `toTimeFirst` as a continuous linear map. -/
def toTimeFirstL : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] (ℝ × (Fin n → ℝ)) :=
  (ContinuousLinearMap.snd ℝ _ ℝ).prod
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ) : _ →L[ℝ] _).comp
      (ContinuousLinearMap.fst ℝ _ ℝ))

theorem coe_toTimeFirstL : ⇑(toTimeFirstL (n := n)) = toTimeFirst := rfl

/-- The spatial derivative of `φ ∘ toTimeFirst`. -/
theorem fderiv_comp_toTimeFirst {φ : ℝ × (Fin n → ℝ) → ℂ} (hφ : Differentiable ℝ φ)
    (X : EuclideanSpace ℝ (Fin n) × ℝ) (i : Fin n) :
    fderiv ℝ (φ ∘ toTimeFirst) X (EuclideanSpace.single i 1, 0) =
      fderiv ℝ φ (toTimeFirst X) (0, Pi.single i 1) := by
  rw [← coe_toTimeFirstL, fderiv_comp X (hφ _) toTimeFirstL.differentiableAt,
    ContinuousLinearMap.fderiv]
  simp only [toTimeFirstL, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    ContinuousLinearEquiv.coe_coe, PiLp.coe_continuousLinearEquiv]
  simp

/-- **Krylov form of the lateral trace.** If `h ∈ W̊^{0,1}_q((0, T) × Ω)`, `N + 1 < q < ∞`, and
`h ∘ toTimeFirst` is continuous at `(x₀, t₀)` within `Ω × (0, T)`, `t₀ ∈ (0, T)`, where `Ω` has an
interior and an exterior ball at `x₀`, then `h (t₀, x₀) = 0`. -/
theorem eq_zero_of_isW01pZero_of_balls {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {T : ℝ} {q : ℝ≥0∞} (hqN : (n : ℝ≥0∞) + 1 < q) (hqt : q ≠ ∞)
    {h : ℝ × (Fin n → ℝ) → ℂ} (hW : IsW01pZero q (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) h)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (hcont : ContinuousWithinAt (h ∘ toTimeFirst) (Ω ×ˢ Ioo 0 T) (x₀, t₀))
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R)
    (hin : ball (x₀ + R • ν) R ⊆ Ω) (hout : ∀ x ∈ ball (x₀ - R • ν) R, x ∉ Ω) :
    h (t₀, WithLp.ofLp x₀) = 0 := by
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin n → ℝ) | z.1 < T} with hQdef
  have hQ : MeasurableSet Q := measurableSet_cyl hΩ T
  have hpre : toTimeFirst ⁻¹' Q = Ω ×ˢ Ioo 0 T := preimage_toTimeFirst_cyl Ω T
  obtain ⟨hh, hx, φ, hhx, hφ, h0, h1⟩ := hW
  have hML : ∀ {f : ℝ × (Fin n → ℝ) → ℂ}, MemLp f q (volume.restrict Q) →
      MemLp (f ∘ toTimeFirst) q (volume.restrict (Ω ×ˢ Ioo 0 T)) := fun hf => by
    rw [← hpre]; exact memLp_comp_toTimeFirst hQ hf
  have hEL : ∀ {f : ℝ × (Fin n → ℝ) → ℂ}, AEStronglyMeasurable f (volume.restrict Q) →
      eLpNorm (f ∘ toTimeFirst) q (volume.restrict (Ω ×ˢ Ioo 0 T)) =
        eLpNorm f q (volume.restrict Q) := fun hf => by
    rw [← hpre]; exact eLpNorm_comp_toTimeFirst hQ hf
  have hφd : ∀ k, Differentiable ℝ (φ k) := fun k => (hφ k).1.differentiable (by simp)
  have hφc1 : ∀ k, ContDiff ℝ 1 (φ k) := fun k => (hφ k).1.of_le (by exact_mod_cast le_top)
  have key := eq_zero_of_cyl_of_balls (h := h ∘ toTimeFirst) (Dh := fun i => hx i ∘ toTimeFirst)
    (φ := fun k => φ k ∘ toTimeFirst) hΩ isOpen_Ioo hqN hqt (hML hh) (fun i => hML (hhx i))
    (fun k => ⟨(hφc1 k).comp toTimeFirstL.contDiff, by
      refine (tsupport_comp_subset_preimage _ continuous_toTimeFirst).trans ?_
      rw [← hpre]; exact preimage_mono (hφ k).2.2⟩) ?_ (fun i => ?_) ht₀ hcont hν hR hin hout
  · exact key
  · refine h0.congr fun k => ?_
    rw [← hEL ((hφ k).1.continuous.aestronglyMeasurable.sub hh.aestronglyMeasurable)]
    rfl
  · refine (h1 i).congr fun k => ?_
    have hm : AEStronglyMeasurable (fun z => fderiv ℝ (φ k) z (0, Pi.single i 1) - hx i z)
        (volume.restrict Q) :=
      ((((hφ k).1.continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable).sub (hhx i).aestronglyMeasurable
    rw [← hEL hm]
    congr 1
    funext X
    simp only [Function.comp_apply, fderiv_comp_toTimeFirst (hφd k)]

/-- **The boundary condition holds pointwise on the lateral boundary** (`C^{2,α}` domains).
If `h ∈ W̊^{0,1}_q((0, T) × Ω)`, `N + 1 < q < ∞`, and `h ∘ toTimeFirst` is continuous on
`Ω̄ × (0, T)`, then `h (t, x) = 0` for `x ∈ ∂Ω`, `0 < t < T`. -/
theorem eqOn_lateral_zero_of_isW01pZero {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) {T : ℝ} {q : ℝ≥0∞} (hqN : (n : ℝ≥0∞) + 1 < q)
    (hqt : q ≠ ∞) {h : ℝ × (Fin n → ℝ) → ℂ}
    (hW : IsW01pZero q (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) h)
    (hc : ContinuousOn (h ∘ toTimeFirst) (closure Ω ×ˢ Ioo 0 T)) :
    ∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T, h (t, WithLp.ofLp x) = 0 := by
  intro x hx t ht
  obtain ⟨hν, R₁, hR₁, hin⟩ := ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain hΩ hx
  obtain ⟨R₂, hR₂, hout⟩ := PrincipalEigen.exists_ball_disjoint_of_isC2AlphaDomain hΩ hx
  set ν := inwardUnitNormal Ω x
  set R := min R₁ R₂ with hR
  have hRpos : 0 < R := lt_min hR₁ hR₂
  have hdist : ∀ R' : ℝ, R ≤ R' → ∀ s : ℝ, s = 1 ∨ s = -1 →
      dist (x + (s * R) • ν) (x + (s * R') • ν) + R ≤ R' := by
    intro R' hRR' s hs
    rw [dist_eq_norm, show x + (s * R) • ν - (x + (s * R') • ν) = (s * (R - R')) • ν by
      rw [mul_sub, sub_smul]; abel, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_mul]
    rcases hs with rfl | rfl <;> simp [abs_of_nonpos (sub_nonpos.mpr hRR')]
  have hin' : ball (x + R • ν) R ⊆ Ω := by
    refine (ball_subset_ball' ?_).trans hin
    rw [add_comm]
    simpa using hdist R₁ (min_le_left _ _) 1 (Or.inl rfl)
  have hout' : ∀ y ∈ ball (x - R • ν) R, y ∉ Ω := by
    intro y hy
    refine hout y (ball_subset_ball' ?_ hy)
    have := hdist R₂ (min_le_right _ _) (-1) (Or.inr rfl)
    rw [add_comm]
    simpa [sub_eq_add_neg, neg_smul] using this
  exact eq_zero_of_isW01pZero_of_balls hΩ.isOpen hqN hqt hW ht
    ((hc _ ⟨frontier_subset_closure hx, ht⟩).mono (prod_mono subset_closure le_rfl)) hν hRpos
    hin' hout'

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end

end
