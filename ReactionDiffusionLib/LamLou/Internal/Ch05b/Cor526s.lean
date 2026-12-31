/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05b.Cor526
import ReactionDiffusionLib.LamLou.Internal.Ch05b.Green
import ReactionDiffusionLib.LamLou.Internal.Ch05.Bridge
import ReactionDiffusionLib.LamLou.Internal.Ch05.Existence
import ReactionDiffusionLib.LamLou.Internal.Ch05.Neumann
import ReactionDiffusionLib.LamLou.Internal.Ch05.Prop521
import ReactionDiffusionLib.LamLou.Internal.Ch05.Strong
import ReactionDiffusionLib.LamLou.Internal.Ch05.Uniqueness
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.Monotone
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.RobinGreen
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Ch01.Prop1_3_19
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Towards Lam–Lou, Corollary 5.2.6: `∫_Ω θ_d > ∫_Ω m`

For a positive equilibrium `θ` of (5.11) with `m` nonconstant: Green's identity with the
multiplier `1/θ` (`Ch05b.integral_flux_eq_zero_of_definingFunction_C1`) and the equation
`dΔθ = θ(θ − m)` give `∫_Ω (θ − m) = d ∫_Ω |∇θ|²/θ²`, which is positive unless `θ` is constant,
and then `m = θ` is constant. The `W^{2,2}` data of `θ` come from the strong solution of
`Ch05.exists_strong_logistic_of_principalEigenvalue_neg`, which coincides with `θ`
(`Ch05.eq_of_isEquilibrium`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.integral_lt_integral_equilibrium`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology Metric MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E}

/-- `∫_Ω f > 0` for `f ≥ 0` continuous on `Ω̄`, `f ≢ 0` in `Ω`. -/
theorem integral_pos_of_continuousOn (hΩ : IsSmoothConnectedDomain Ω) {f : E → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hf_nonneg : ∀ x ∈ Ω, 0 ≤ f x)
    (hf_ne : ∃ x ∈ Ω, f x ≠ 0) : 0 < ∫ x in Ω, f x := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo : IsOpen Ω := hΩb.isOpen
  have hint : IntegrableOn f Ω :=
    ParamDependence.integrableOn_of_continuousOn_closure hΩb.isBounded hf
  obtain ⟨x₁, hx₁, hne⟩ := hf_ne
  have hpos : 0 < f x₁ := lt_of_le_of_ne (hf_nonneg x₁ hx₁) (Ne.symm hne)
  have hfc : ContinuousAt f x₁ := hf.continuousAt (mem_of_superset (hΩo.mem_nhds hx₁)
    subset_closure)
  obtain ⟨ρ₀, hρ₀, hρ₀m⟩ := Metric.continuousAt_iff.1 hfc (f x₁ / 2) (by positivity)
  obtain ⟨ρ₁, hρ₁, hρ₁Ω⟩ := Metric.isOpen_iff.1 hΩo x₁ hx₁
  set ρ := min ρ₀ ρ₁ with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  have hbΩ : ball x₁ ρ ⊆ Ω := (ball_subset_ball (min_le_right _ _)).trans hρ₁Ω
  have hge : ∀ x ∈ ball x₁ ρ, f x₁ / 2 ≤ f x := fun x hx => by
    have := hρ₀m (lt_of_lt_of_le (mem_ball.1 hx) (min_le_left _ _))
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).1]
  have h1 : volume.real (ball x₁ ρ) • (f x₁ / 2) ≤ ∫ x in ball x₁ ρ, f x :=
    setIntegral_ge_of_const_le measurableSet_ball measure_ball_lt_top.ne hge (hint.mono_set hbΩ)
  have h2 : ∫ x in ball x₁ ρ, f x ≤ ∫ x in Ω, f x :=
    setIntegral_mono_set hint ((ae_restrict_iff' hΩo.measurableSet).2
      (Eventually.of_forall hf_nonneg)) (Eventually.of_forall hbΩ)
  have h3 : 0 < volume.real (ball x₁ ρ) :=
    ENNReal.toReal_pos (measure_ball_pos volume x₁ hρ).ne' measure_ball_lt_top.ne
  have : 0 < volume.real (ball x₁ ρ) • (f x₁ / 2) := by rw [smul_eq_mul]; positivity
  linarith

/-- **`∫_Ω m < ∫_Ω θ`** for the positive equilibrium `θ` of (5.11) with `m` nonconstant
(`μ_1 < 0` the principal eigenvalue of (5.12)). -/
theorem integral_lt_integral_equilibrium (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {m : E → ℝ} (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y) {d : ℝ} (hd : 0 < d) {μ1 : ℝ}
    (hμ1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 m
      (fun x => -inwardUnitNormal Ω x) 0 μ1) (hneg : μ1 < 0) {θ : E → ℝ}
    (hθ : IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ ∧
      IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ)
    (hθpos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ x) :
    (∫ x in Ω, m x) < ∫ x in Ω, θ x := by
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    obtain ⟨x, -, y, -, hxy⟩ := hm_nc
    exact absurd (congrArg m (Subsingleton.elim x y)) hxy
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo : IsOpen Ω := hΩb.isOpen
  have hΩc : IsConnected Ω := (isSmoothConnectedDomain_iff.mp hΩ).2
  obtain ⟨m', hm'c, hm'm⟩ := Ch05.exists_continuousOn_closure_eqOn_of_holderOnWith hα hm
  obtain ⟨Km, hKm⟩ := hm
  have hm'H : ∃ K : ℝ≥0, HolderOnWith K α m' Ω := ⟨Km, Ch05.holderOnWith_congr hm'm hKm⟩
  have hsetN := Ch05.isObliqueEllipticSetting_neumann hΩ hd hm'c
  obtain ⟨hθcl, hθpos'⟩ := equilibrium_classical hm'm hθ hθpos
  have hμ1' := DiffusionDependence.isObliquePrincipalEigenvalue_congr_c hΩo hm'm.symm hμ1
  obtain ⟨Ln, hLn⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  obtain ⟨θs, hθs, hθspos⟩ := Ch05.exists_strong_logistic_of_principalEigenvalue_neg hsetN hN
    ⟨Ln, hLn⟩ (g := fun _ => 1) continuousOn_const (fun _ _ => one_pos) hμ1' hneg
  have hθscl := Ch05.classical_of_strong_logistic hsetN hα hα1
    (fun i j => ⟨0, Ch05.holderOnWith_const _ _⟩) ⟨0, Ch05.holderOnWith_const _ _⟩ hm'H
    continuousOn_const ⟨0, Ch05.holderOnWith_const _ _⟩ hθs
  obtain ⟨x₀, hx₀⟩ := hΩc.nonempty
  have heq := Ch05.eq_of_isEquilibrium hsetN continuousOn_const (fun _ _ => one_pos) hθscl hθcl
    (fun x hx => (hθspos x hx).le) ⟨x₀, subset_closure hx₀, (hθspos x₀ (subset_closure hx₀)).ne'⟩
    (fun x hx => (hθpos' x hx).le) ⟨x₀, subset_closure hx₀, (hθpos' x₀ (subset_closure hx₀)).ne'⟩
  obtain ⟨hθsc, D, D2, hW, hDc, hL, hB⟩ := hθs
  have hW2 := hW 2 (by norm_num) (by norm_num)
  obtain ⟨hC1, hDeq⟩ := PrincipalEigen.contDiffOn_of_hasW2pWeakDerivs hΩo hW2
    (hθsc.mono subset_closure) fun i => (hDc i).mono subset_closure
  have hne0 : ∀ x ∈ closure Ω, θs x ≠ 0 := fun x hx => (hθspos x hx).ne'
  -- the multiplier `1/θ`
  set g : E → ℝ := fun x => (θs x)⁻¹ with hgdef
  set Dg : Fin N → E → ℝ := fun i x => -(D i x) / θs x ^ 2 with hDgdef
  have hgC : ContDiffOn ℝ 1 g Ω := hC1.inv fun x hx => hne0 x (subset_closure hx)
  have hgD : ∀ x ∈ Ω, ∀ i, fderiv ℝ g x (EuclideanSpace.single i 1) = Dg i x := by
    intro x hx i
    have hθd : HasFDerivAt θs (fderiv ℝ θs x) x :=
      ((hC1.differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
    have h := (hasFDerivAt_inv (𝕜 := ℝ) (hne0 x (subset_closure hx))).comp x hθd
    rw [show g = (fun t : ℝ => t⁻¹) ∘ θs from rfl, h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, hDeq x hx i, hDgdef]
    ring
  have hgc : ContinuousOn g (closure Ω) := hθsc.inv₀ hne0
  have hDgc : ∀ i, ContinuousOn (Dg i) (closure Ω) := fun i =>
    ((hDc i).neg).div (hθsc.pow 2) fun x hx => pow_ne_zero 2 (hne0 x hx)
  -- the flux condition
  obtain ⟨ρ, hρ, hin, hout, hgrad, hnormal⟩ :=
    ParamDependence.hasDefiningFunction_of_isSmoothConnectedDomain hΩ
  have hflux : ∀ x ∈ frontier Ω,
      ∑ i, D i x * fderiv ℝ ρ x (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    obtain ⟨k, -, hk⟩ := hnormal x hx
    have h := hB x hx
    simp only [hk]
    simp only [PiLp.neg_apply, Pi.zero_apply, zero_mul, add_zero, neg_mul,
      Finset.sum_neg_distrib, neg_eq_zero] at h
    calc ∑ i, D i x * (k * inwardUnitNormal Ω x i) =
        k * ∑ i, inwardUnitNormal Ω x i * D i x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h, mul_zero]
  have hid := integral_flux_eq_zero_of_definingFunction_C1 hΩo hΩb.isBounded hρ hin hout hgrad
    hW2 hDc hflux hgC hgD hgc hDgc
  -- the equation `d Δθ = θ (θ − m)`
  set S : E → ℝ := fun x => ∑ i, D i x ^ 2 / θs x ^ 2 with hSdef
  have hae : ∀ᵐ x ∂(volume.restrict Ω), g x * ∑ i, D2 i i x + ∑ i, Dg i x * D i x =
      (θs x - m' x) / d - S x := by
    filter_upwards [hL, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
    have hθx := hne0 x (subset_closure hxΩ)
    simp only [strongOp, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Pi.zero_apply, WithLp.ofLp_zero, Finset.sum_const_zero, add_zero, one_mul] at hx
    have h1 : ∑ i, D2 i i x = (θs x ^ 2 - m' x * θs x) / d := by
      rw [eq_div_iff hd.ne', Finset.sum_mul]
      have : ∑ i, D2 i i x * d = ∑ i, d * D2 i i x :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this]
      linarith
    have h2 : ∑ i, Dg i x * D i x = -∑ i, D i x ^ 2 / θs x ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [hDgdef]; ring
    rw [h1, h2]
    simp only [hgdef, hSdef]
    field_simp
    ring
  have hSc : ContinuousOn S (closure Ω) :=
    continuousOn_finsetSum _ fun i _ => ((hDc i).pow 2).div (hθsc.pow 2)
      fun x hx => pow_ne_zero 2 (hne0 x hx)
  have iθ := ParamDependence.integrableOn_of_continuousOn_closure hΩb.isBounded hθsc
  have im := ParamDependence.integrableOn_of_continuousOn_closure hΩb.isBounded hm'c
  have iS := ParamDependence.integrableOn_of_continuousOn_closure hΩb.isBounded hSc
  have hint_eq : ∫ x in Ω, ((θs x - m' x) / d - S x) = 0 :=
    (integral_congr_ae hae).symm.trans hid
  rw [integral_sub (f := fun x => (θs x - m' x) / d) (g := S) ((iθ.sub im).div_const d) iS,
    integral_div, integral_sub iθ im] at hint_eq
  -- `∫ |∇θ|²/θ² > 0`
  have hSne : ∃ x ∈ Ω, S x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hD0 : ∀ x ∈ Ω, ∀ i, D i x = 0 := by
      intro x hx i
      have h0 := hcon x hx
      have hθx2 : 0 < θs x ^ 2 := by have := hθspos x (subset_closure hx); positivity
      have hnn : ∀ j ∈ Finset.univ, 0 ≤ D j x ^ 2 / θs x ^ 2 := fun j _ => by positivity
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 i (Finset.mem_univ _)
      rcases div_eq_zero_iff.1 h1 with h | h
      · exact pow_eq_zero_iff two_ne_zero |>.1 h
      · exact absurd h hθx2.ne'
    have hfd0 : EqOn (fderiv ℝ θs) 0 Ω := by
      intro x hx
      have hgr : gradient θs x = 0 := by
        ext i
        rw [← ParamDependence.fderiv_single_eq_gradient, hDeq x hx i, hD0 x hx i]
        rfl
      have e : fderiv ℝ θs x = InnerProductSpace.toDual ℝ E (gradient θs x) := by
        simp [gradient]
      rw [e, hgr, map_zero]
      rfl
    have hconst : ∀ x ∈ Ω, θs x = θs x₀ := fun x hx =>
      hΩo.is_const_of_fderiv_eq_zero hΩc.isPreconnected (hC1.differentiableOn one_ne_zero) hfd0 hx
        hx₀
    have hmk : ∀ x ∈ Ω, m x = θs x₀ := by
      intro x hx
      have hev : θs =ᶠ[𝓝 x] fun _ => θs x₀ :=
        Filter.eventuallyEq_of_mem (hΩo.mem_nhds hx) hconst
      have h1 : fderiv ℝ θs x = 0 := by rw [hev.fderiv_eq]; simp
      have h2 : fderiv ℝ (fderiv ℝ θs) x = 0 := by rw [hev.fderiv.fderiv_eq]; simp
      obtain ⟨-, -, -, -, -, hLcl, -⟩ := hθscl
      have h3 := hLcl x hx
      rw [nonDivergenceOp_def] at h3
      simp only [h1, h2, zero_apply, mul_zero, Finset.sum_const_zero,
        zero_add, zero_mul] at h3
      have hpos := hθspos x (subset_closure hx)
      have h4 : m' x = θs x := by
        have : (m' x - 1 * θs x) * θs x = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact absurd h hpos.ne'
      rw [← hm'm hx, h4, hconst x hx]
    obtain ⟨x, hx, y, hy, hxy⟩ := hm_nc
    exact hxy (by rw [hmk x hx, hmk y hy])
  have hSpos : 0 < ∫ x in Ω, S x := integral_pos_of_continuousOn hΩ hSc
    (fun x hx => Finset.sum_nonneg fun i _ => by positivity) hSne
  have h5 : 0 < ((∫ x in Ω, θs x) - ∫ x in Ω, m' x) / d := by linarith
  have h6 : (∫ x in Ω, m' x) < ∫ x in Ω, θs x := by
    have := (div_pos_iff_of_pos_right hd).1 h5
    linarith
  have e1 : ∫ x in Ω, m' x = ∫ x in Ω, m x := setIntegral_congr_fun hΩo.measurableSet hm'm
  have e2 : ∫ x in Ω, θs x = ∫ x in Ω, θ x :=
    setIntegral_congr_fun hΩo.measurableSet fun x hx => heq x (subset_closure hx)
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
