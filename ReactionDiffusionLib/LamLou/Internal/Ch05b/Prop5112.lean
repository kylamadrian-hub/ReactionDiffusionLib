/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import ReactionDiffusionLib.LamLou.Ch01.ParabolicOp
public import ReactionDiffusionLib.LamLou.Ch04.IsC21UpToBoundary
import ReactionDiffusionLib.LamLou.Internal.Ch05b.Stab
import ReactionDiffusionLib.LamLou.Internal.Ch05b.Stationary
import ReactionDiffusionLib.LamLou.Internal.Ch05Par.Barrier
import ReactionDiffusionLib.LamLou.Internal.Ch03Max.WeakMax
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.C21
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Operator
import ReactionDiffusionLib.LamLou.Ch01.Rem1_2_3
import ReactionDiffusionLib.LamLou.Internal.Ch05.Necessity

/-!
# Lam–Lou, Proposition 5.1.12 (internal proof in the form of the statement)

In the book: if an equilibrium `θ` of (5.1) is linearly stable, then for some `δ > 0` the
solution `u(x, t)` of (5.1) converges to `θ(x)` whenever `‖u(x, 0) − θ(x)‖ < δ`; in particular
`θ` is an isolated equilibrium.

`lamlou_prop_5_1_12_internal` has the binders and the statement of
`ReactionDiffusionLib.LamLou.lamlou_prop_5_1_12` (not imported). Route: `F_u(·, θ)` is only
continuous, so the principal eigenfunction of (5.8) need not be `C²`. `Ch05b.exists_classical_super`
gives a Hölder `q̃` with `F_u(·, θ) − μ_1/4 ≤ q̃ ≤ F_u(·, θ)` and a positive classical
eigenfunction `ψ` of `ℒ − q̃` with eigenvalue `μ̃ ≥ μ_1`. Then
`w^± = θ ± ε e^{−μ_1 t/4} ψ` are classical super/subsolutions for `ε` small (first-order
expansion of `F` with the modulus of continuity of `F_u`, `Ch05b.exists_mvt_modulus`),
`ℬw^± = 0`, and the comparison core `Ch05b.le_of_data_autonomous_indep` gives
`|u − θ| ≤ ε e^{−μ_1 t/4} ψ` when `|u(·, 0) − θ| < ε min ψ`. Isolatedness: apply this to the
stationary solution `θ'`. (5.4) is not used (`F` is `C¹` in `u`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.lamlou_prop_5_1_12_internal`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Cmp
open scoped NNReal

/-- **Lam–Lou, Proposition 5.1.12** (p. 99), in the form of the statement
`lamlou_prop_5_1_12`. -/
theorem lamlou_prop_5_1_12_internal {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (ha : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K α (fun x => a x i j) Ω)
    (hb : ∃ K : ℝ≥0, HolderOnWith K α b Ω) (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (hp : ContinuousOn p (closure Ω) ∧ ContDiffOn ℝ 1 p Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p) Ω)
    (hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p0 x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p0) Ω)
    {F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {β : ℝ} (_hβ : 0 < β ∧ β < 1)
    (_hF : ∀ R : ℝ, ∃ C₁ : ℝ, ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ∀ s₁ ∈ Icc 0 R, ∀ s₂ ∈ Icc 0 R,
      |F x₁ s₁ - F x₂ s₂| ≤ C₁ * (‖x₁ - x₂‖ ^ β + |s₁ - s₂|))
    (hF_diff : ∀ x ∈ closure Ω, Differentiable ℝ (F x))
    (hF_C1 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ => deriv (F z.1) z.2) (closure Ω ×ˢ
        univ))
    {θ : EuclideanSpace ℝ (Fin N) → ℝ} (hθ : (IsObliqueClassicalSubequilibrium Ω a b c p p0 (fun x s
        _ => F x s) θ ∧
        IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) θ))
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b (fun x => c x + deriv (F x) (θ x)) p p0 μ1)
    (hstab : 0 < μ1) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 < T
          →
          IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X =>
              c X.1) (fun X s _ => F X.1 s) u ∧
          IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X
              => c X.1) (fun X s _ => F X.1 s) u ∧
          IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
              p0 X.1) (fun _ => 0) u ∧
          IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
              p0 X.1) (fun _ => 0) u) →
        (∀ x ∈ Ω, |u (x, 0) - θ x| < δ) →
        ∀ x ∈ Ω, Tendsto (fun t => u (x, t)) atTop (𝓝 (θ x))) ∧
      ∀ θ' : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω a b c p p0 (fun x s _
          => F x s) θ' ∧
        IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) θ') →
        (∀ x ∈ Ω, |θ' x - θ x| < δ) → ∀ x ∈ Ω, θ' x = θ x := by
  have hΩ := hset.1
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo : IsOpen Ω := hΩb.isOpen
  have hcpt : IsCompact (closure Ω) := hΩb.isBounded.isCompact_closure
  have hne : (closure Ω).Nonempty := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty.closure
  obtain ⟨⟨hθ2, hθc, Dθ₁, hDθ₁c, hDθ₁, hθsub, hθB₁⟩, ⟨-, -, Dθ₂, hDθ₂c, hDθ₂, hθsup, hθB₂⟩⟩ :=
    hθ
  have hqc : ContinuousOn (fun x => deriv (F x) (θ x)) (closure Ω) :=
    hF_C1.comp (continuousOn_id.prodMk hθc) fun x hx => ⟨hx, mem_univ _⟩
  obtain ⟨ψ, q', μ, hψ, hψpos, hμ, hq'q⟩ :=
    exists_classical_super hset hα hα1 ha hb hc hp hp0 hqc hμ1 (show 0 < μ1 / 4 by linarith)
  obtain ⟨hψ2, hψc, Dψ, hDψc, hDψ, hψL, hψB⟩ := hψ
  obtain ⟨xm, hxm, hmin⟩ := hcpt.exists_isMinOn hne hψc
  have hψmin : 0 < ψ xm := hψpos xm hxm
  obtain ⟨Ψ, hΨ⟩ := hcpt.exists_bound_of_continuousOn hψc
  obtain ⟨Θ, hΘ⟩ := hcpt.exists_bound_of_continuousOn hθc
  obtain ⟨ρ, hρ, -, hmod⟩ := exists_mvt_modulus hcpt hF_diff hF_C1 Θ (ω := μ1 / 2) (by linarith)
  have hlip := exists_onesided_lip hcpt hF_diff hF_C1
  set Ψ' : ℝ := max Ψ 1 with hΨ'def
  have hΨ'pos : 0 < Ψ' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε : ℝ := ρ / Ψ' with hεdef
  have hε : 0 < ε := div_pos hρ hΨ'pos
  have hψle : ∀ x ∈ closure Ω, ψ x ≤ Ψ' := fun x hx =>
    (le_abs_self _).trans ((hΨ x hx).trans (le_max_left _ _))
  set γ : ℝ := μ1 / 4 with hγdef
  have hγ : 0 < γ := by positivity
  set φ : ℝ → ℝ := fun t => ε * Real.exp (-γ * t) with hφdef
  have hφ2 : ContDiff ℝ 2 φ := Ch03Max.contDiff_expBarrier ε (-γ)
  have hφ1 : ContDiff ℝ 1 φ := hφ2.of_le (by norm_num)
  have hφd : ∀ t, deriv φ t = -γ * φ t := fun t => Ch03Max.deriv_expBarrier ε (-γ) t
  have hφpos : ∀ t, 0 < φ t := fun t => mul_pos hε (Real.exp_pos _)
  have hφle : ∀ t, 0 ≤ t → φ t ≤ ε := fun t ht => by
    have : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    simpa [hφdef] using mul_le_mul_of_nonneg_left this hε.le
  have hφ0 : φ 0 = ε := by simp [hφdef]
  have hh : ∀ x ∈ closure Ω, ∀ t, 0 ≤ t → 0 ≤ φ t * ψ x ∧ φ t * ψ x ≤ ρ := by
    intro x hx t ht
    refine ⟨(mul_pos (hφpos t) (hψpos x hx)).le, ?_⟩
    calc φ t * ψ x ≤ ε * Ψ' :=
          mul_le_mul (hφle t ht) (hψle x hx) (hψpos x hx).le hε.le
      _ = ρ := by rw [hεdef]; field_simp
  -- the barriers
  set Wp : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun X => θ X.1 + φ X.2 * ψ X.1 with hWpdef
  set Wm : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun X => θ X.1 - φ X.2 * ψ X.1 with hWmdef
  have hθC := Ch01Gen.isC21On_comp_fst hΩo hθ2
  have hψC := Ch01Gen.isC21On_comp_fst hΩo hψ2
  have hφψC := Ch05Par.isC21On_sep hΩo hψ2 hφ1
  have hWpC : IsC21On (Ω ×ˢ univ) Wp := Ch01Gen.IsC21On.add hθC hφψC
  have hWmC : IsC21On (Ω ×ˢ univ) Wm := Ch01Gen.IsC21On.sub hθC hφψC
  have hLψ : ∀ x ∈ Ω, -nonDivergenceOp a b c ψ x = (μ + q' x) * ψ x := fun x hx => by
    have h1 := Ch05.nonDivergenceOp_change_c a b c (fun x => c x + q' x) ψ x
    have h2 := hψL x hx
    linarith
  have hparψ : ∀ X : EuclideanSpace ℝ (Fin N) × ℝ, X.1 ∈ Ω →
      parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
        (fun Y => φ Y.2 * ψ Y.1) X = φ X.2 * ((μ + q' X.1) * ψ X.1) - γ * φ X.2 * ψ X.1 := by
    intro X hX
    rw [Ch01Gen.parabolicOp_time_mul hψC ⟨hX, mem_univ _⟩ (hφ1.differentiable one_ne_zero X.2),
      Ch01Gen.parabolicOp_comp_fst, hLψ X.1 hX, hφd]
    ring
  have hparWp : ∀ X : EuclideanSpace ℝ (Fin N) × ℝ, X.1 ∈ Ω →
      parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1) Wp X =
        -nonDivergenceOp a b c θ X.1 + (φ X.2 * ((μ + q' X.1) * ψ X.1) - γ * φ X.2 * ψ X.1) := by
    intro X hX
    rw [hWpdef, Ch01Gen.parabolicOp_add hθC hφψC ⟨hX, mem_univ _⟩, Ch01Gen.parabolicOp_comp_fst,
      hparψ X hX]
  have hparWm : ∀ X : EuclideanSpace ℝ (Fin N) × ℝ, X.1 ∈ Ω →
      parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1) Wm X =
        -nonDivergenceOp a b c θ X.1 - (φ X.2 * ((μ + q' X.1) * ψ X.1) - γ * φ X.2 * ψ X.1) := by
    intro X hX
    rw [hWmdef, Ch01Gen.parabolicOp_sub hθC hφψC ⟨hX, mem_univ _⟩, Ch01Gen.parabolicOp_comp_fst,
      hparψ X hX]
  have hcoef : ∀ x ∈ closure Ω, deriv (F x) (θ x) + μ1 / 2 ≤ μ + q' x - γ := fun x hx => by
    have := (hq'q x hx).1
    linarith
  have hsupW : ∀ T : ℝ, IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1)
      (fun X => b X.1) (fun X => c X.1) (fun X s _ => F X.1 s) Wp := by
    intro T X₀ hX₀
    refine ⟨Ω ×ˢ univ, ⟨hX₀.1, mem_univ _⟩, Wp, hWpC, fun _ _ => rfl, ?_⟩
    rw [hparWp X₀ hX₀.1]
    have hx := subset_closure hX₀.1
    obtain ⟨h0, h1⟩ := hh X₀.1 hx X₀.2 hX₀.2.1.le
    have hθR : θ X₀.1 ∈ Icc (-Θ) Θ := abs_le.1 (by simpa [Real.norm_eq_abs] using hΘ X₀.1 hx)
    have hm := (hmod X₀.1 hx (θ X₀.1) hθR _ ⟨h0, h1⟩).1
    have hs := hθsup X₀.1 hX₀.1
    have hc := mul_le_mul_of_nonneg_right (hcoef X₀.1 hx) h0
    change F X₀.1 (θ X₀.1 + φ X₀.2 * ψ X₀.1) ≤ _
    dsimp only at hs
    nlinarith
  have hsubW : ∀ T : ℝ, IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1)
      (fun X => b X.1) (fun X => c X.1) (fun X s _ => F X.1 s) Wm := by
    intro T X₀ hX₀
    refine ⟨Ω ×ˢ univ, ⟨hX₀.1, mem_univ _⟩, Wm, hWmC, fun _ _ => rfl, ?_⟩
    rw [hparWm X₀ hX₀.1]
    have hx := subset_closure hX₀.1
    obtain ⟨h0, h1⟩ := hh X₀.1 hx X₀.2 hX₀.2.1.le
    have hθR : θ X₀.1 ∈ Icc (-Θ) Θ := abs_le.1 (by simpa [Real.norm_eq_abs] using hΘ X₀.1 hx)
    have hm := (hmod X₀.1 hx (θ X₀.1) hθR _ ⟨h0, h1⟩).2
    have hs := hθsub X₀.1 hX₀.1
    have hc := mul_le_mul_of_nonneg_right (hcoef X₀.1 hx) h0
    change _ ≤ F X₀.1 (θ X₀.1 - φ X₀.2 * ψ X₀.1)
    dsimp only at hs
    nlinarith
  have hDW : ∀ (D : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ),
      Set.EqOn D (fderiv ℝ θ) Ω → ∀ (σ : ℝ) (X : EuclideanSpace ℝ (Fin N) × ℝ), X.1 ∈ Ω →
      HasFDerivAt (fun y => θ y + σ * (φ X.2 * ψ y)) (D X.1 + (σ * φ X.2) • Dψ X.1) X.1 := by
    intro D hD σ X hX
    have hθd : HasFDerivAt θ (D X.1) X.1 := by
      rw [hD hX]
      exact ((hθ2.differentiableOn (by norm_num) X.1 hX).differentiableAt
        (hΩo.mem_nhds hX)).hasFDerivAt
    have hψd : HasFDerivAt ψ (Dψ X.1) X.1 := by
      rw [hDψ hX]
      exact ((hψ2.differentiableOn (by norm_num) X.1 hX).differentiableAt
        (hΩo.mem_nhds hX)).hasFDerivAt
    have := hθd.add (hψd.const_mul (σ * φ X.2))
    have e : (fun y => θ y + σ * (φ X.2 * ψ y)) = fun y => θ y + σ * φ X.2 * ψ y := by
      funext y
      ring
    rw [e]
    exact this
  have hDWp : ∀ X : EuclideanSpace ℝ (Fin N) × ℝ, X.1 ∈ Ω →
      HasFDerivAt (fun y => Wp (y, X.2)) (Dθ₂ X.1 + (1 * φ X.2) • Dψ X.1) X.1 := by
    intro X hX
    have e : (fun y => Wp (y, X.2)) = fun y => θ y + 1 * (φ X.2 * ψ y) := by
      funext y
      simp only [hWpdef]
      ring
    rw [e]
    exact hDW Dθ₂ hDθ₂ 1 X hX
  have hDWm : ∀ X : EuclideanSpace ℝ (Fin N) × ℝ, X.1 ∈ Ω →
      HasFDerivAt (fun y => Wm (y, X.2)) (Dθ₁ X.1 + (-1 * φ X.2) • Dψ X.1) X.1 := by
    intro X hX
    have e : (fun y => Wm (y, X.2)) = fun y => θ y + -1 * (φ X.2 * ψ y) := by
      funext y
      simp only [hWmdef]
      ring
    rw [e]
    exact hDW Dθ₁ hDθ₁ (-1) X hX
  have hWpc : ContinuousOn Wp (closure Ω ×ˢ univ) :=
    (hθc.comp continuousOn_fst fun X (hX : X ∈ closure Ω ×ˢ (univ : Set ℝ)) => hX.1).add
      ((hφ1.continuous.comp continuous_snd).continuousOn.mul
        (hψc.comp continuousOn_fst fun X (hX : X ∈ closure Ω ×ˢ (univ : Set ℝ)) => hX.1))
  have hWmc : ContinuousOn Wm (closure Ω ×ˢ univ) :=
    (hθc.comp continuousOn_fst fun X (hX : X ∈ closure Ω ×ˢ (univ : Set ℝ)) => hX.1).sub
      ((hφ1.continuous.comp continuous_snd).continuousOn.mul
        (hψc.comp continuousOn_fst fun X (hX : X ∈ closure Ω ×ˢ (univ : Set ℝ)) => hX.1))
  have hDc : ∀ D : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
      ContinuousOn D (closure Ω) → ∀ σ : ℝ, ContinuousOn
        (fun X : EuclideanSpace ℝ (Fin N) × ℝ => D X.1 + (σ * φ X.2) • Dψ X.1)
        (closure Ω ×ˢ univ) := fun D hD σ =>
    (hD.comp continuousOn_fst fun X (hX : X ∈ closure Ω ×ˢ (univ : Set ℝ)) => hX.1).add
      ((continuous_const.mul (hφ1.continuous.comp continuous_snd)).continuousOn.smul
        (hDψc.comp continuousOn_fst fun X (hX : X ∈ closure Ω ×ˢ (univ : Set ℝ)) => hX.1))
  have hBWp : ∀ I : Set ℝ, IsParabolicClassicalBoundarySupersolution Ω I I (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) Wp := by
    intro I
    refine ⟨hWpc.mono (prod_mono subset_rfl (subset_univ _)), _,
      (hDc Dθ₂ hDθ₂c 1).mono (prod_mono subset_rfl (subset_univ _)), fun X hX => ?_,
      fun X hX => ?_⟩
    · exact hDWp X hX.1
    · have h1 := hθB₂ X.1 hX.1
      have h2 := hψB X.1 hX.1
      simp only [hWpdef, add_apply, smul_apply, smul_eq_mul, one_mul]
      have e : φ X.2 * Dψ X.1 (p X.1) + p0 X.1 * (φ X.2 * ψ X.1) =
          φ X.2 * (Dψ X.1 (p X.1) + p0 X.1 * ψ X.1) := by ring
      linarith [show φ X.2 * (Dψ X.1 (p X.1) + p0 X.1 * ψ X.1) = 0 by rw [h2, mul_zero]]
  have hBWm : ∀ I : Set ℝ, IsParabolicClassicalBoundarySubsolution Ω I I (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) Wm := by
    intro I
    refine ⟨hWmc.mono (prod_mono subset_rfl (subset_univ _)), _,
      (hDc Dθ₁ hDθ₁c (-1)).mono (prod_mono subset_rfl (subset_univ _)), fun X hX => ?_,
      fun X hX => ?_⟩
    · exact hDWm X hX.1
    · have h1 := hθB₁ X.1 hX.1
      have h2 := hψB X.1 hX.1
      simp only [hWmdef, add_apply, smul_apply, smul_eq_mul]
      have e : -1 * φ X.2 * Dψ X.1 (p X.1) + p0 X.1 * (θ X.1 - φ X.2 * ψ X.1) =
          p0 X.1 * θ X.1 - φ X.2 * (Dψ X.1 (p X.1) + p0 X.1 * ψ X.1) := by ring
      linarith [show φ X.2 * (Dψ X.1 (p X.1) + p0 X.1 * ψ X.1) = 0 by rw [h2, mul_zero]]
  -- convergence
  have conv : ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧
      ∀ T : ℝ, 0 < T →
        IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
          (fun X => c X.1) (fun X s _ => F X.1 s) u ∧
        IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
          (fun X => c X.1) (fun X s _ => F X.1 s) u ∧
        IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
          (fun X => p0 X.1) (fun _ => 0) u ∧
        IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
          (fun X => p0 X.1) (fun _ => 0) u) →
      (∀ x ∈ Ω, |u (x, 0) - θ x| < ε * ψ xm) →
      ∀ x ∈ Ω, Tendsto (fun t => u (x, t)) atTop (𝓝 (θ x)) := by
    intro u ⟨hcont, hsol⟩ h0 x hx
    have hi : ∀ y ∈ Ω, θ y - ε * ψ y ≤ u (y, 0) ∧ u (y, 0) ≤ θ y + ε * ψ y := fun y hy => by
      have h1 := abs_lt.1 (h0 y hy)
      have h2 : ψ xm ≤ ψ y := hmin (subset_closure hy)
      have h3 := mul_le_mul_of_nonneg_left h2 hε.le
      constructor <;> linarith [h1.1, h1.2]
    have hbd : ∀ t : ℝ, 0 < t → Wm (x, t) ≤ u (x, t) ∧ u (x, t) ≤ Wp (x, t) := by
      intro t ht
      obtain ⟨hsub, hsup, hBsub, hBsup⟩ := hsol t ht
      have hcont' : ContinuousOn u (closure Ω ×ˢ Icc 0 t) :=
        hcont.mono (prod_mono subset_rfl Icc_subset_Ici_self)
      obtain ⟨-, Du, hDuc, hDu, -⟩ := id hBsub
      obtain ⟨-, Du', hDuc', hDu', -⟩ := id hBsup
      have hup := le_of_data_autonomous_indep (f := fun x s _ => F x s) hset
        (fun _ _ _ _ => rfl) hlip ht.le
        (w₁ := fun X => u (X.1, X.2 + 0)) (w₂ := fun X => Wp (X.1, X.2 + 0))
        (continuousOn_shift hcont' le_rfl (by simp))
        (continuousOn_shift (hWpc.mono (prod_mono subset_rfl (subset_univ (Icc (0 : ℝ) t)))) le_rfl
          (by simp))
        (fun y hy => by simpa [hWpdef, hφ0] using (hi y hy).2)
        (fun t₁ ht₁ => by
          obtain ⟨R, hR⟩ := exists_norm_le_of_continuousOn hΩ hDuc ht₁
          exact ⟨R, fun X₀ hX₀ ht' => ⟨True, False, Or.inl trivial,
            isIntSub_of_classical (f := fun x s _ => F x s) hΩo le_rfl (by simp) hsub hDu hX₀ True
              (fun _ => hR _ ⟨subset_closure hX₀.1, by simpa using ht', by simpa using hX₀.2.2⟩),
            isIntSuper_of_classical (f := fun x s _ => F x s) hΩo le_rfl (by simp) (hsupW t)
              (fun X hX => hDWp X hX.1) hX₀ False False.elim⟩⟩)
        (fun X₀ hX₀ => ⟨isBdrySub_of_classical hBsub hX₀.1 (s := X₀.2 + 0)
            (by simpa using hX₀.2),
          isBdrySuper_of_classical (hBWp (Ioc 0 t)) hX₀.1 (s := X₀.2 + 0)
            (by simpa using hX₀.2)⟩)
      have hlow := le_of_data_autonomous_indep (f := fun x s _ => F x s) hset
        (fun _ _ _ _ => rfl) hlip ht.le
        (w₁ := fun X => Wm (X.1, X.2 + 0)) (w₂ := fun X => u (X.1, X.2 + 0))
        (continuousOn_shift (hWmc.mono (prod_mono subset_rfl (subset_univ (Icc (0 : ℝ) t)))) le_rfl
          (by simp))
        (continuousOn_shift hcont' le_rfl (by simp))
        (fun y hy => by simpa [hWmdef, hφ0] using (hi y hy).1)
        (fun t₁ ht₁ => by
          obtain ⟨R, hR⟩ := exists_norm_le_of_continuousOn hΩ hDuc' ht₁
          exact ⟨R, fun X₀ hX₀ ht' => ⟨False, True, Or.inr trivial,
            isIntSub_of_classical (f := fun x s _ => F x s) hΩo le_rfl (by simp) (hsubW t)
              (fun X hX => hDWm X hX.1) hX₀ False False.elim,
            isIntSuper_of_classical (f := fun x s _ => F x s) hΩo le_rfl (by simp) hsup hDu' hX₀
              True
              (fun _ => hR _ ⟨subset_closure hX₀.1, by simpa using ht',
                by simpa using hX₀.2.2⟩)⟩⟩)
        (fun X₀ hX₀ => ⟨isBdrySub_of_classical (hBWm (Ioc 0 t)) hX₀.1 (s := X₀.2 + 0)
            (by simpa using hX₀.2),
          isBdrySuper_of_classical hBsup hX₀.1 (s := X₀.2 + 0) (by simpa using hX₀.2)⟩)
      have hX : (x, t) ∈ closure Ω ×ˢ Icc 0 t := ⟨subset_closure hx, ht.le, le_rfl⟩
      exact ⟨by simpa using hlow _ hX, by simpa using hup _ hX⟩
    have hφlim : Tendsto φ atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -γ * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa [hφdef] using (Real.tendsto_exp_atBot.comp h1).const_mul ε
    have hlo : Tendsto (fun t => Wm (x, t)) atTop (𝓝 (θ x)) := by
      simpa [hWmdef] using tendsto_const_nhds.sub (hφlim.mul_const (ψ x))
    have hhi : Tendsto (fun t => Wp (x, t)) atTop (𝓝 (θ x)) := by
      simpa [hWpdef] using tendsto_const_nhds.add (hφlim.mul_const (ψ x))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      ((eventually_gt_atTop 0).mono fun t ht => (hbd t ht).1)
      ((eventually_gt_atTop 0).mono fun t ht => (hbd t ht).2)
  refine ⟨ε * ψ xm, mul_pos hε hψmin, conv, fun θ' hθ' hclose x hx => ?_⟩
  have hu' : ContinuousOn (fun X : EuclideanSpace ℝ (Fin N) × ℝ => θ' X.1) (closure Ω ×ˢ Ici 0) ∧
      ∀ T : ℝ, 0 < T →
        IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
          (fun X => c X.1) (fun X s _ => F X.1 s) (fun X => θ' X.1) ∧
        IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
          (fun X => c X.1) (fun X s _ => F X.1 s) (fun X => θ' X.1) ∧
        IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
          (fun X => p0 X.1) (fun _ => 0) (fun X => θ' X.1) ∧
        IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
          (fun X => p0 X.1) (fun _ => 0) (fun X => θ' X.1) := by
    refine ⟨hθ'.1.2.1.comp continuousOn_fst fun X (hX : X ∈ closure Ω ×ˢ Ici (0 : ℝ)) => hX.1,
      fun T _ => ?_⟩
    obtain ⟨h1, h2⟩ := (lamlou_rem_1_2_3 hΩo T).1 hθ'.1
    obtain ⟨h3, h4⟩ := (lamlou_rem_1_2_3 hΩo T).2.1 hθ'.2
    exact ⟨h1, h3, isParabolicClassicalBoundarySubsolution_mono Ioc_subset_Icc_self h2,
      isParabolicClassicalBoundarySupersolution_mono Ioc_subset_Icc_self h4⟩
  have h := conv _ hu' (fun y hy => by simpa using hclose y hy) x hx
  exact tendsto_nhds_unique tendsto_const_nhds h

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
