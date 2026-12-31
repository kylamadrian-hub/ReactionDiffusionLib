/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05Par.Barrier
public import ReactionDiffusionLib.LamLou.Internal.Ch05Par.Positivity
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Convergence to the positive equilibrium (Lam–Lou, Theorem 5.2.2(2), stability part)

Let `θ ∈ C²(Ω) ∩ C¹(Ω̄)` be a positive classical equilibrium of the logistic problem
`u_t − aⁱʲDᵢⱼu − bⁱDᵢu = u (m − g u)`, `Bu = 0` (general operators of Remark 5.2.3,
heterogeneous `g > 0`), and let `u` be a classical solution on `Ω̄ × [0, ∞)` with
`u(·, 0) ≥ 0`, `u(·, 0) ≢ 0`. Then `u(·, t) → θ` uniformly on `Ω̄`, exponentially fast.

Route (it needs no existence theorem for the parabolic problem, and no monotone solutions): with
`κ = min g · min θ`, the separable functions
* `(1 + A e^{−κt}) θ(x)` (supersolution, `A = max u(·, 0) / min θ`),
* `(1 − (1 − ε) e^{−εκt}) θ(x)` (subsolution, `ε θ ≤ u(·, 1)`, using `u(·, 1) > 0` on `Ω̄`),
are compared with `u` and with `u(·, · + 1)` (`le_of_logistic`). The book's proof (p. 102) uses
the monotone solutions from `M` and `εφ_1` (Corollary 1.2.4) and the existence theorem 5.1.2.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.tendstoUniformlyOn_of_equilibrium`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05Par

open Filter Set Topology Metric TauCeti.PDE ReactionDiffusionLib.LamLou

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- A positive continuous function on a compact set has a positive lower bound. -/
theorem exists_pos_le_of_continuousOn {K : Set E} (hK : IsCompact K) {f : E → ℝ}
    (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ f x := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn h hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

/-- A continuous function on a compact set has a positive upper bound. -/
theorem exists_pos_ge_of_continuousOn {K : Set E} (hK : IsCompact K) {f : E → ℝ}
    (hf : ContinuousOn f K) : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, f x ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨max C 1, by positivity, fun x hx => ?_⟩
  have h := hC x hx
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (le_max_left _ _))

/-- The derivative of `t ↦ 1 + A e^{−κt}`. -/
theorem hasDerivAt_one_add_mul_exp (A κ t : ℝ) :
    HasDerivAt (fun t => 1 + A * Real.exp (-(κ * t))) (A * (Real.exp (-(κ * t)) * -κ)) t := by
  have h := ((((hasDerivAt_id' t).const_mul κ).neg).exp.const_mul A).const_add 1
  simpa using h

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E} {p0 m g : E → ℝ}

/-- **Convergence to a positive equilibrium**, uniformly on `Ω̄`, for every classical solution
`u` on `Ω̄ × [0, ∞)` with `u(·, 0) ≥ 0`, `u(·, 0) ≢ 0` in `Ω`. -/
theorem tendstoUniformlyOn_of_equilibrium
    (hset : IsObliqueEllipticSetting Ω a b (fun _ => 0) p p0)
    (hm : ContinuousOn m (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hg_pos : ∀ x ∈ closure Ω, 0 < g x) {θ : E → ℝ}
    (hθ : IsObliqueClassicalSolution Ω a b (fun x => m x - g x * θ x) p p0 0 θ)
    (hθ_pos : ∀ x ∈ closure Ω, 0 < θ x)
    {u : E × ℝ → ℝ} (hu_c : ContinuousOn u (closure Ω ×ˢ Ici 0))
    (hu : ∀ T : ℝ, 0 < T →
      IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
        (fun _ => 0) (fun X s _ => s * (m X.1 - g X.1 * s)) u ∧
      IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
        (fun _ => 0) (fun X s _ => s * (m X.1 - g X.1 * s)) u ∧
      IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
        (fun X => p0 X.1) (fun _ => 0) u ∧
      IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
        (fun X => p0 X.1) (fun _ => 0) u)
    (h0 : ∀ x ∈ Ω, 0 ≤ u (x, 0)) (hne : ∃ x ∈ Ω, u (x, 0) ≠ 0) :
    TendstoUniformlyOn (fun t x => u (x, t)) θ atTop (closure Ω) := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hset.1).1
  have hΩo : IsOpen Ω := hΩb.isOpen
  have hΩc : IsCompact (closure Ω) := hΩb.isBounded.isCompact_closure
  have hθc : ContinuousOn θ (closure Ω) := hθ.2.1
  obtain ⟨θ₀, hθ₀, hθ₀le⟩ := exists_pos_le_of_continuousOn hΩc hθc hθ_pos
  obtain ⟨Θ, hΘ, hΘle⟩ := exists_pos_ge_of_continuousOn hΩc hθc
  obtain ⟨g₀, hg₀, hg₀le⟩ := exists_pos_le_of_continuousOn hΩc hg hg_pos
  set κ := g₀ * θ₀ with hκdef
  have hκ : 0 < κ := mul_pos hg₀ hθ₀
  have hgθ : ∀ x ∈ closure Ω, κ ≤ g x * θ x := fun x hx =>
    mul_le_mul (hg₀le x hx) (hθ₀le x hx) hθ₀.le (hg_pos x hx).le
  have hu0c : ContinuousOn (fun x => u (x, 0)) (closure Ω) :=
    hu_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx =>
      ⟨hx, mem_Ici.2 le_rfl⟩
  obtain ⟨M₀, hM₀, hM₀le⟩ := exists_pos_ge_of_continuousOn hΩc hu0c
  set A := M₀ / θ₀ with hAdef
  have hA : 0 ≤ A := div_nonneg hM₀.le hθ₀.le
  have hAθ₀ : A * θ₀ = M₀ := by rw [hAdef]; field_simp
  have hcIcc : ∀ T : ℝ, ContinuousOn u (closure Ω ×ˢ Icc 0 T) := fun T =>
    hu_c.mono (prod_mono subset_rfl Icc_subset_Ici_self)
  /- the upper barrier `(1 + A e^{−κt}) θ` -/
  set φu : ℝ → ℝ := fun t => 1 + A * Real.exp (-(κ * t)) with hφu
  have hφu1 : ContDiff ℝ 1 φu := by fun_prop
  have hup : ∀ T : ℝ, 0 < T → ∀ X ∈ closure Ω ×ˢ Icc 0 T, u X ≤ φu X.2 * θ X.1 := by
    intro T hT
    obtain ⟨hsub, -, hsubB, -⟩ := hu T hT
    have hB := isParabolicClassicalBoundary_sep hΩo hθ hφu1.continuous (Ioc 0 T)
    have hBc := (isParabolicClassicalBoundary_sep hΩo hθ hφu1.continuous (Icc 0 T)).1.1
    refine le_of_logistic hset hm hg hT.le (hcIcc T) hBc hsub hsubB ?_ hB.2 ?_
    · refine isParabolicClassicalSupersolution_sep hΩo hθ hφu1 fun x hx t _ => ?_
      have hxc := subset_closure hx
      rw [(hasDerivAt_one_add_mul_exp A κ t).deriv]
      have he : 0 < Real.exp (-(κ * t)) := Real.exp_pos _
      have key : A * (Real.exp (-(κ * t)) * -κ) * θ x +
          φu t * ((0 + (m x - g x * θ x)) * θ x) -
          φu t * θ x * (m x - g x * (φu t * θ x)) =
          θ x * (A * Real.exp (-(κ * t))) *
            ((1 + A * Real.exp (-(κ * t))) * (g x * θ x) - κ) := by
        simp only [hφu]
        ring
      have hAe : 0 ≤ A * Real.exp (-(κ * t)) := mul_nonneg hA he.le
      have h1 : 0 ≤ (1 + A * Real.exp (-(κ * t))) * (g x * θ x) - κ := by
        have := mul_nonneg hAe (mul_pos (hg_pos x hxc) (hθ_pos x hxc)).le
        nlinarith [hgθ x hxc]
      have h2 := mul_nonneg (mul_nonneg (hθ_pos x hxc).le hAe) h1
      linarith
    · intro x hx
      have hxc := subset_closure hx
      change u (x, 0) ≤ φu 0 * θ x
      simp only [hφu, mul_zero, neg_zero, Real.exp_zero, mul_one]
      have h1 := mul_le_mul_of_nonneg_left (hθ₀le x hxc) hA
      nlinarith [hM₀le x hxc, hθ_pos x hxc]
  /- positivity at `t = 1` and the lower barrier `(1 − (1 − ε) e^{−εκt}) θ` -/
  obtain ⟨-, hsup1, -, hsupB1⟩ := hu 1 one_pos
  have hpos1 := pos_of_logistic hset hm hg one_pos (hcIcc 1) hsup1 hsupB1 h0 hne
  have hu1c : ContinuousOn (fun x => u (x, 1)) (closure Ω) :=
    hu_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx =>
      ⟨hx, mem_Ici.2 zero_le_one⟩
  obtain ⟨δ₁, hδ₁, hδ₁le⟩ := exists_pos_le_of_continuousOn hΩc hu1c fun x hx =>
    hpos1 (x, 1) ⟨hx, one_pos, le_rfl⟩
  set ε := min (1 / 2) (δ₁ / Θ) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hδ₁ hΘ)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεΘ : ε * Θ ≤ δ₁ := by
    have := min_le_right (1 / 2 : ℝ) (δ₁ / Θ)
    rw [← hεdef, le_div_iff₀ hΘ] at this
    exact this
  set B := 1 - ε with hBdef
  set κ' := ε * κ with hκ'def
  have hκ' : 0 < κ' := mul_pos hε hκ
  set φl : ℝ → ℝ := fun t => 1 + (-B) * Real.exp (-(κ' * t)) with hφl
  have hφl1 : ContDiff ℝ 1 φl := by fun_prop
  have hlow : ∀ T : ℝ, 0 ≤ T → ∀ X ∈ closure Ω ×ˢ Icc 0 T,
      φl X.2 * θ X.1 ≤ u (X.1, X.2 + 1) := by
    intro T hT
    obtain ⟨-, hsup, -, hsupB⟩ := hu (T + 1) (by linarith)
    have hB := isParabolicClassicalBoundary_sep hΩo hθ hφl1.continuous (Ioc 0 T)
    have hBc := (isParabolicClassicalBoundary_sep hΩo hθ hφl1.continuous (Icc 0 T)).1.1
    have hsc : ContinuousOn (fun X : E × ℝ => u (X.1, X.2 + 1)) (closure Ω ×ˢ Icc 0 T) :=
      hu_c.comp (Continuous.continuousOn (by fun_prop)) fun X hX =>
        ⟨hX.1, mem_Ici.2 (by linarith [hX.2.1])⟩
    refine le_of_logistic hset hm hg hT hBc hsc ?_ hB.1
      (isParabolicClassicalSupersolution_shift (c := fun _ => 0)
        (f := fun x s _ => s * (m x - g x * s)) hsup zero_le_one le_rfl)
      (isParabolicClassicalBoundarySupersolution_shift hsupB zero_le_one le_rfl) ?_
    · refine isParabolicClassicalSubsolution_sep hΩo hθ hφl1 fun x hx t ht => ?_
      have hxc := subset_closure hx
      rw [(hasDerivAt_one_add_mul_exp (-B) κ' t).deriv]
      have he : 0 < Real.exp (-(κ' * t)) := Real.exp_pos _
      have he1 : Real.exp (-(κ' * t)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [ht.1])
      have key : -B * (Real.exp (-(κ' * t)) * -κ') * θ x +
          φl t * ((0 + (m x - g x * θ x)) * θ x) -
          φl t * θ x * (m x - g x * (φl t * θ x)) =
          θ x * (B * Real.exp (-(κ' * t))) *
            (κ' - (1 - B * Real.exp (-(κ' * t))) * (g x * θ x)) := by
        simp only [hφl]
        ring
      have hB0 : 0 ≤ B := by rw [hBdef]; linarith
      have hBe : 0 ≤ B * Real.exp (-(κ' * t)) := mul_nonneg hB0 he.le
      have hBe1 : ε ≤ 1 - B * Real.exp (-(κ' * t)) := by
        have := mul_le_mul_of_nonneg_left he1 hB0
        rw [hBdef] at this ⊢
        linarith
      have h1 : κ' - (1 - B * Real.exp (-(κ' * t))) * (g x * θ x) ≤ 0 := by
        have := mul_le_mul hBe1 (hgθ x hxc) hκ.le (by linarith)
        rw [hκ'def]
        linarith
      have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hθ_pos x hxc).le hBe) h1
      linarith
    · intro x hx
      have hxc := subset_closure hx
      change φl 0 * θ x ≤ u (x, 0 + 1)
      simp only [hφl, mul_zero, neg_zero, Real.exp_zero, mul_one, zero_add]
      have h1 : (1 + -B) * θ x = ε * θ x := by rw [hBdef]; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left (hΘle x hxc) hε.le
      linarith [hδ₁le x hxc]
  /- the estimate -/
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hlim : Tendsto (fun t : ℝ => Θ * (A + 1) * Real.exp (-(κ' * (t - 1)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => κ' * (t - 1)) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-1) tendsto_id).const_mul_atTop hκ' |>.congr
        fun t => by simp [sub_eq_add_neg]
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (Θ * (A + 1))
  filter_upwards [hlim.eventually (gt_mem_nhds hη), eventually_ge_atTop (1 : ℝ)] with t ht ht1
  intro x hx
  have hU := hup t (by linarith) (x, t) ⟨hx, by linarith, le_rfl⟩
  have hL := hlow (t - 1) (by linarith) (x, t - 1) ⟨hx, by linarith, le_rfl⟩
  simp only [hφu, hφl, sub_add_cancel] at hU hL
  set e1 := Real.exp (-(κ * t)) with he1def
  set e2 := Real.exp (-(κ' * (t - 1))) with he2def
  have he2 : 0 < e2 := Real.exp_pos _
  have he12 : e1 ≤ e2 := by
    rw [he1def, he2def, Real.exp_le_exp]
    have : κ' ≤ κ := by rw [hκ'def]; nlinarith
    nlinarith
  have hθx := hθ_pos x hx
  have hΘx := hΘle x hx
  have hB0 : 0 ≤ B := by rw [hBdef]; linarith
  have hB1 : B ≤ 1 := by rw [hBdef]; linarith
  have h1 : A * e1 * θ x ≤ A * e2 * Θ :=
    mul_le_mul (mul_le_mul_of_nonneg_left he12 hA) hΘx hθx.le (mul_nonneg hA he2.le)
  have h2 : B * e2 * θ x ≤ e2 * Θ := by
    have := mul_le_mul (mul_le_of_le_one_left he2.le hB1) hΘx hθx.le he2.le
    linarith
  have h3 : Θ * (A + 1) * e2 = A * e2 * Θ + e2 * Θ := by ring
  have h4 : 0 ≤ A * e2 * Θ := mul_nonneg (mul_nonneg hA he2.le) hΘ.le
  have h5 : 0 ≤ e2 * Θ := mul_nonneg he2.le hΘ.le
  have e3 : (1 + A * e1) * θ x = θ x + A * e1 * θ x := by ring
  have e4 : (1 + -B * e2) * θ x = θ x - B * e2 * θ x := by ring
  have hU' : u (x, t) ≤ θ x + A * e1 * θ x := by linarith
  have hL' : θ x - B * e2 * θ x ≤ u (x, t) := by linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

end ReactionDiffusionLib.LamLou.Internal.Ch05Par

end
