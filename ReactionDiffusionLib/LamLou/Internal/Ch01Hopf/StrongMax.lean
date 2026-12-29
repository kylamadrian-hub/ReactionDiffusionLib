/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.BoundaryPoint
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The strong maximum principle with an oblique boundary condition

Lam–Lou, Theorem 1.1.9, for generalized subsolutions: `u_t + L u ≤ 0` in `Ω_T`, `B u ≤ 0` on
`SΩ_T`, `u(·, 0) ≤ 0`.

* `nonpos_of_isParabolicObliqueSetting` (part 1): `u ≤ 0` on `Ω̄ × [0, T]`. A positive maximum of
  `e^{−μt} u` is excluded in `Ω_T` by touching and on `SΩ_T` by the boundary point lemma with
  `β = p`.
* `eq_zero_of_isParabolicObliqueSetting` (part 2): a zero at `(x₀, t₀) ∈ Ω̄ × (0, T]` forces
  `u ≡ 0` on `Ω̄ × (0, t₀]`. Interior zeros propagate by the growth lemma (as in G. M. Lieberman,
  *Second Order Parabolic Differential Equations*, 1996, Theorem 2.7); a boundary zero with
  `u(·, t₀) < 0` in `Ω` contradicts the boundary point lemma.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

open Filter Set Topology Metric ReactionDiffusionLib.LamLou TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- For `|x₁ − y| = R` and `⟪β, x₁ − y⟫ > 0`, the points `x₁ − hβ` lie in `B_R(y)` for small
`h > 0`. -/
theorem eventually_sub_smul_mem_ball {x₁ y β : E} {R : ℝ} (hR : 0 < R) (hx₁ : ‖x₁ - y‖ = R)
    (hβ : 0 < ⟪β, x₁ - y⟫) : ∀ᶠ h in 𝓝[>] (0 : ℝ), x₁ - h • β ∈ ball y R := by
  have hβne : 0 < ‖β‖ ^ 2 := by
    have : β ≠ 0 := by rintro rfl; simp at hβ
    positivity
  have hβ' : 0 < ⟪x₁ - y, β⟫ := by rwa [real_inner_comm]
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * ⟪x₁ - y, β⟫ / ‖β‖ ^ 2 by positivity)]
    with h hh
  rw [mem_ball, dist_eq_norm]
  have hexp : ‖x₁ - h • β - y‖ ^ 2 = R ^ 2 - 2 * h * ⟪x₁ - y, β⟫ + h ^ 2 * ‖β‖ ^ 2 := by
    rw [show x₁ - h • β - y = (x₁ - y) - h • β by abel, norm_sub_sq_real, hx₁,
      inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h2 : h * ‖β‖ ^ 2 < 2 * ⟪x₁ - y, β⟫ := by
    have := hh.2; rwa [lt_div_iff₀ hβne] at this
  have : ‖x₁ - h • β - y‖ ^ 2 < R ^ 2 := by rw [hexp]; nlinarith [hh.1]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 this

/-- **From a one-sided difference quotient to the derivative of a touching function.** If
`g θ ≤ w` along `x₁ − hβ` (small `h > 0`, time `s`), `w = g θ` at `(x₁, s)`, `g > 0`, and
`δ ≤ (w(x₁, s) − w(x₁ − hβ, s))/h` eventually, then `D_x θ(x₁, s) β > 0`. -/
theorem fderiv_slice_pos_of_touch {V : Set (E × ℝ)} {θ w : E × ℝ → ℝ} (hθ : IsC21On V θ)
    {x₁ : E} {s : ℝ} (hX : (x₁, s) ∈ V) {β : E} {g δ : ℝ} (hg : 0 < g) (hδ : 0 < δ)
    (hle : ∀ᶠ h in 𝓝[>] (0 : ℝ), g * θ (x₁ - h • β, s) ≤ w (x₁ - h • β, s))
    (heq : w (x₁, s) = g * θ (x₁, s))
    (hq : ∀ᶠ h in 𝓝[>] (0 : ℝ), δ ≤ (w (x₁, s) - w (x₁ - h • β, s)) / h) :
    0 < fderiv ℝ (fun y => θ (y, s)) x₁ β := by
  have hd : DifferentiableAt ℝ (fun y => θ (y, s)) x₁ :=
    IsC21On.differentiableAt_slice hθ (X := (x₁, s)) hX
  have hl : HasDerivAt (fun h : ℝ => x₁ - h • β) (-β) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const β).const_sub x₁
  have hc : HasDerivAt (fun h : ℝ => θ (x₁ - h • β, s))
      (fderiv ℝ (fun y => θ (y, s)) x₁ (-β)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have ht := (hasDerivAt_iff_tendsto_slope.1 hc).mono_left
    (nhdsWithin_mono _ (fun h (hh : h ∈ Ioi (0 : ℝ)) =>
      mem_compl_singleton_iff.2 (ne_of_gt hh)))
  have hlim : δ / g ≤ -fderiv ℝ (fun y => θ (y, s)) x₁ (-β) := by
    refine ge_of_tendsto ht.neg ?_
    filter_upwards [hle, hq, self_mem_nhdsWithin] with h h1 h2 hpos
    have hpos' : (0 : ℝ) < h := hpos
    rw [slope_def_field]
    simp only [zero_smul, sub_zero]
    rw [div_le_iff₀ hg]
    rw [le_div_iff₀ hpos'] at h2
    have : δ * h ≤ g * (θ (x₁, s) - θ (x₁ - h • β, s)) := by
      rw [heq] at h2
      have e : g * (θ (x₁, s) - θ (x₁ - h • β, s)) = g * θ (x₁, s) - g * θ (x₁ - h • β, s) := by
        ring
      linarith
    have hh : -((θ (x₁ - h • β, s) - θ (x₁, s)) / h) * g = g * (θ (x₁, s) -
        θ (x₁ - h • β, s)) / h := by ring
    rw [hh, le_div_iff₀ hpos']
    linarith
  rw [map_neg, neg_neg] at hlim
  exact lt_of_lt_of_le (by positivity) hlim

variable {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}

/-- Interior balls tangent at a boundary point, of every small radius. -/
theorem exists_small_ball_at_frontier {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {x : E}
    (hx : x ∈ frontier Ω) {r : ℝ} (hr : 0 < r) :
    ∃ R, 0 < R ∧ R ≤ r ∧ ball (x + R • inwardUnitNormal Ω x) R ⊆ Ω ∧
      ‖inwardUnitNormal Ω x‖ = 1 := by
  obtain ⟨hν, R₀, hR₀, hball⟩ := exists_ball_subset_of_isSmoothBoundedDomain hΩ hx
  refine ⟨min R₀ r, lt_min hR₀ hr, min_le_right _ _, ?_, hν⟩
  exact (ball_add_smul_subset hν (min_le_left _ _)).trans hball

/-- The lower paraboloid of radius `R` under `(y, s)` with `ball y R ⊆ Ω`, `R² < s − t*`,
`s ≤ T`, `t* ≥ 0` lies in `Ω × (t*, T]`, and its closure in `Ω̄ × [0, T]`. -/
theorem paraboloid_subset {Ω : Set E} {y : E} {R s T tstar : ℝ} (hR : 0 < R)
    (hball : ball y R ⊆ Ω) (hRs : R ^ 2 < s - tstar) (hsT : s ≤ T) (ht : 0 ≤ tstar) :
    {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s} ⊆ Ω ×ˢ Ioc tstar T ∧
      closure {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s} ⊆
        closure Ω ×ˢ Icc 0 T := by
  constructor
  · intro X hX
    have h1 : ‖X.1 - y‖ ^ 2 < R ^ 2 := by nlinarith [hX.1, hX.2]
    refine ⟨hball ?_, ?_, hX.2.le.trans hsT⟩
    · rw [mem_ball, dist_eq_norm]
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 h1
    · nlinarith [sq_nonneg ‖X.1 - y‖, hX.1]
  · have hsub : {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s} ⊆
        closedBall y R ×ˢ Icc 0 T := by
      intro X hX
      have h1 : ‖X.1 - y‖ ^ 2 < R ^ 2 := by nlinarith [hX.1, hX.2]
      refine ⟨?_, ?_, hX.2.le.trans hsT⟩
      · rw [mem_closedBall, dist_eq_norm]
        exact ((pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 h1).le
      · nlinarith [sq_nonneg ‖X.1 - y‖, hX.1]
    refine (closure_minimal hsub (isClosed_closedBall.prod isClosed_Icc)).trans ?_
    refine prod_mono ?_ le_rfl
    rw [← closure_ball y hR.ne']
    exact closure_mono hball

variable {Ω : Set E} {T : ℝ} {p : E × ℝ → E} {p0 : E × ℝ → ℝ} {u : E × ℝ → ℝ}

/-- **Lam–Lou, Theorem 1.1.9, part 1** (internal): `u ≤ 0` on `Ω̄ × [0, T]`. -/
theorem nonpos_of_isParabolicObliqueSetting (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hB : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T) (closure Ω ×ˢ Icc 0 T) p p0
      (fun _ => 0) u)
    (h0 : ∀ x ∈ Ω, u (x, 0) ≤ 0) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 T, u X ≤ 0 := by
  obtain ⟨⟨hΩsc, hT, ha, hbc, hcc, lam0, hlam0, hell⟩, hobl, hp0⟩ := hset
  rw [isSmoothConnectedDomain_def] at hΩsc
  obtain ⟨hΩs, hΩc⟩ := hΩsc
  obtain ⟨hΩo, hΩb, -⟩ := isSmoothBoundedDomain_iff.1 hΩs
  set K := closure Ω ×ˢ Icc 0 T with hK
  have hKc : IsCompact K :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure).prod isCompact_Icc
  obtain ⟨Λ, Λ₁, Λ₂, hΛ₁, hΛ₂, hbd⟩ := exists_coeff_bounds hKc ha hbc hcc
  set μ := Λ₂ + 1 with hμ
  set W : E × ℝ → ℝ := fun X => Real.exp (-μ * X.2) * u X with hW
  have hΩT : Ω ×ˢ Ioc 0 T ⊆ K := prod_mono subset_closure Ioc_subset_Icc_self
  -- interior points are never positive weighted maxima
  have hint : ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 < u X → (∀ Y ∈ K, W Y ≤ W X) → False := by
    intro X hX hpos hmax
    obtain ⟨V, hXV, θ, hθ, hle, heq, hop⟩ := hu X hX
    have hA : ∀ ξ : E, 0 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j := fun ξ =>
      le_trans (by positivity) (hell X hX ξ)
    have hcore := sub_mul_le_parabolicOp_of_isMaxOn_exp (a := a) (b := b) (c := c) (w := u) μ
      hθ hXV (prod_Ioc_mem_nhdsWithin_past hΩo hX) hle heq (fun Y hY => hmax Y (hΩT hY)) hA
    have hcX : c X ≤ Λ₂ := (le_abs_self _).trans (hbd X (hΩT hX)).2.2
    simp only at hop
    rw [heq] at hcore
    nlinarith
  by_contra hcon
  push Not at hcon
  obtain ⟨X₀, hX₀K, hX₀pos⟩ := hcon
  have hWc : ContinuousOn W K :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul hu_cont
  obtain ⟨X₁, hX₁K, hX₁max⟩ := hKc.exists_isMaxOn ⟨X₀, hX₀K⟩ hWc
  have hM : 0 < W X₁ := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hX₀pos) (hX₁max hX₀K)
  have hu₁ : 0 < u X₁ := pos_of_mul_pos_right hM (Real.exp_pos _).le
  -- `t₁ > 0`
  have ht₁ : 0 < X₁.2 := by
    rcases lt_or_eq_of_le hX₁K.2.1 with h | h
    · exact h
    · exfalso
      have hx : X₁.1 ∈ closure Ω := hX₁K.1
      have hcs : ContinuousOn (fun x => u (x, 0)) (closure Ω) :=
        hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx => ⟨hx, le_rfl, hT.le⟩
      have := ContinuousWithinAt.closure_le hx ((hcs X₁.1 hx).mono subset_closure)
        continuousWithinAt_const h0
      have hX₁eq : X₁ = (X₁.1, 0) := by rw [h]
      rw [hX₁eq] at hu₁
      linarith
  have hX₁T : X₁ ∈ closure Ω ×ˢ Ioc 0 T := ⟨hX₁K.1, ht₁, hX₁K.2.2⟩
  by_cases hx₁ : X₁.1 ∈ Ω
  · exact hint X₁ ⟨hx₁, ht₁, hX₁K.2.2⟩ hu₁ fun Y hY => hX₁max hY
  -- boundary maximum
  have hfr : X₁.1 ∈ frontier Ω := ⟨hX₁K.1, by rwa [hΩo.interior_eq]⟩
  obtain ⟨R, hR, hRle, hball, hν⟩ := exists_small_ball_at_frontier hΩs hfr
    (show (0 : ℝ) < min 1 (X₁.2 / 2) by positivity)
  set ν := inwardUnitNormal Ω X₁.1 with hνdef
  set y := X₁.1 + R • ν with hy
  have hR1 : R ≤ 1 := hRle.trans (min_le_left _ _)
  have hR2 : R ^ 2 < X₁.2 - 0 := by
    have : R ≤ X₁.2 / 2 := hRle.trans (min_le_right _ _)
    nlinarith
  obtain ⟨hPsub, hPcl⟩ := paraboloid_subset hR hball hR2 hX₁K.2.2 le_rfl
  set P := {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (X₁.2 - X.2) < R ^ 2 ∧ X.2 < X₁.2} with hP
  have hPK : P ⊆ K := hPsub.trans hΩT
  have hx₁y : ‖X₁.1 - y‖ = R := by
    rw [hy, sub_add_cancel_left, norm_neg, norm_smul, hν, Real.norm_eq_abs, abs_of_pos hR,
      mul_one]
  have hβ : 0 < ⟪p X₁, X₁.1 - y⟫ := by
    have h1 := hobl X₁ ⟨hfr, hX₁K.2⟩
    rw [hy, sub_add_cancel_left, ← neg_smul, inner_smul_right]
    have : ⟪p X₁, -ν⟫ = -⟪p X₁, ν⟫ := inner_neg_right _ _
    rw [this] at h1
    nlinarith
  -- `W` is a generalized subsolution for `c − μ`
  have hWsub : IsParabolicGenSubsolution P a b (fun X => c X + -μ) (fun _ _ _ => 0) W := by
    intro X hX
    obtain ⟨V, hXV, θ, hθ, hle, heq, hop⟩ := hu X (hPsub hX)
    have hg : ContDiff ℝ 1 (fun t : ℝ => Real.exp (-μ * t)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    refine ⟨V, hXV, fun Y => Real.exp (-μ * Y.2) * θ Y, IsC21On.time_mul hθ hg, ?_, ?_, ?_⟩
    · intro Y hY
      have := hle Y ⟨hY.1, (hPsub hY.2)⟩
      exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    · simp only [hW, heq]
    · simp only at hop ⊢
      rw [parabolicOp_add_c, parabolicOp_time_mul hθ hXV ((hg.differentiable one_ne_zero) X.2)]
      have hder : deriv (fun t : ℝ => Real.exp (-μ * t)) X.2 = -μ * Real.exp (-μ * X.2) := by
        have := ((hasDerivAt_id X.2).const_mul (-μ)).exp
        simp only [mul_one, id] at this
        rw [this.deriv]; ring
      rw [hder]
      have := Real.exp_pos (-μ * X.2)
      nlinarith
  have hWmax : ∀ X ∈ P, W X < W X₁ := by
    intro X hX
    refine lt_of_le_of_ne (hX₁max (hPK hX)) fun heq => ?_
    have hWX : 0 < W X := heq ▸ hM
    exact hint X (hPsub hX)
      (pos_of_mul_pos_right hWX (Real.exp_pos _).le) fun Y hY => heq ▸ hX₁max hY
  obtain ⟨δ, hδ, hq⟩ := boundary_point_lemma (a := a) (b := b) (c := fun X => c X + -μ)
    (lam := lam0) (Λ := Λ) (Λ₁ := Λ₁) (Λ₂ := Λ₂ + μ) hR y X₁.2 hlam0 hΛ₁ (by positivity)
    (fun X hX => hell X (hPsub hX))
    (fun X hX => (hbd X (hPK hX)).1) (fun X hX => (hbd X (hPK hX)).2.1)
    (fun X hX => by
      have := (hbd X (hPK hX)).2.2
      calc |c X + -μ| ≤ |c X| + |-μ| := abs_add_le _ _
        _ ≤ Λ₂ + μ := by rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < μ)]; linarith)
    (hWc.mono hPcl) hWsub X₁.1 hx₁y hWmax
    (fun X hX => by
      have := (hbd X (hPK hX)).2.2
      have hc' : c X + -μ < 0 := by linarith [le_abs_self (c X)]
      exact mul_nonpos_of_nonpos_of_nonneg hc'.le hM.le)
    (p X₁) hβ
  -- the boundary touching function
  obtain ⟨V, hX₁V, θ, hθ, hle, heq, hBθ⟩ := hB X₁ ⟨hfr, ht₁, hX₁K.2.2⟩
  have hseg : ∀ᶠ h in 𝓝[>] (0 : ℝ), (X₁.1 - h • p X₁, X₁.2) ∈ V ∩ K := by
    have hcont : Continuous fun h : ℝ => (X₁.1 - h • p X₁, X₁.2) :=
      (continuous_const.sub (continuous_id.smul continuous_const)).prodMk continuous_const
    have hV : ∀ᶠ h in 𝓝 (0 : ℝ), (X₁.1 - h • p X₁, X₁.2) ∈ V := by
      refine (hcont.continuousAt (x := 0)).preimage_mem_nhds ?_
      rw [zero_smul, sub_zero]
      exact (IsC21On.isOpen hθ).mem_nhds hX₁V
    filter_upwards [hV.filter_mono nhdsWithin_le_nhds,
      eventually_sub_smul_mem_ball hR hx₁y hβ] with h h1 h2
    exact ⟨h1, subset_closure (hball h2), hX₁K.2⟩
  have hX₁eq : (X₁.1, X₁.2) = X₁ := rfl
  have hpos := fderiv_slice_pos_of_touch (w := W) hθ (x₁ := X₁.1) (s := X₁.2) hX₁V
    (Real.exp_pos (-μ * X₁.2)) hδ
    (by
      filter_upwards [hseg] with h hh
      exact mul_le_mul_of_nonneg_left (hle _ hh) (Real.exp_pos _).le)
    (by rw [hW]; dsimp only; rw [heq])
    hq
  have hBθ' : fderiv ℝ (fun y => θ (y, X₁.2)) X₁.1 (p X₁) + p0 X₁ * θ X₁ ≤ 0 := hBθ
  have hp0X := hp0 X₁ ⟨hfr, hX₁K.2⟩
  rw [heq] at hBθ'
  have := mul_nonneg hp0X hu₁.le
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

end
