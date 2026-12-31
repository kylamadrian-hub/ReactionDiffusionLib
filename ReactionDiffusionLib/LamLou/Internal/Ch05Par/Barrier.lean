/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05Par.Compare
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSolution

/-!
# Separable barriers `φ(t) θ(x)` for the logistic equation

Let `θ ∈ C²(Ω) ∩ C¹(Ω̄)` solve `−aⁱʲDᵢⱼθ − bⁱDᵢθ − c'θ = μθ` in `Ω`, `Bθ = 0` on `∂Ω`
(`IsObliqueClassicalSolution Ω a b c' p p0 μ θ`), and let `φ ∈ C¹(ℝ)`. Then `w = φ(t) θ(x)`
satisfies `Bw = 0` on `∂Ω × ℝ` and

`w_t − aⁱʲDᵢⱼw − bⁱDᵢw = φ'(t) θ(x) + φ(t) (μ + c'(x)) θ(x)`.

So `w` is a classical super- (sub-)solution of `w_t + Lw = w (m − g w)` as soon as the
corresponding pointwise inequality holds. Two cases are used: `θ` a positive equilibrium
(`c' = m − gθ`, `μ = 0`) and `θ` a principal eigenfunction (`c' = m`, `μ = μ_1`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.parabolicOp_sep`
* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.isParabolicClassicalSupersolution_sep`
* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.isParabolicClassicalSubsolution_sep`
* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.isParabolicClassicalBoundary_sep`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05Par

open Filter Set Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E} {p0 m g c' θ : E → ℝ}
  {μ : ℝ} {φ : ℝ → ℝ}

/-- `aⁱʲDᵢⱼθ + bⁱDᵢθ = −(μ + c') θ` in `Ω`. -/
theorem nonDivergenceOp_zero_of_classical (hθ : IsObliqueClassicalSolution Ω a b c' p p0 μ θ)
    {x : E} (hx : x ∈ Ω) :
    nonDivergenceOp a b (fun _ => 0) θ x = -((μ + c' x) * θ x) := by
  obtain ⟨-, -, -, -, -, hL, -⟩ := hθ
  have h := hL x hx
  simp only [nonDivergenceOp_def] at h ⊢
  linarith

/-- `φ(t) θ(x)` is `C^{2,1}` on `Ω × ℝ`. -/
theorem isC21On_sep (hΩo : IsOpen Ω) (hθ : ContDiffOn ℝ 2 θ Ω) (hφ : ContDiff ℝ 1 φ) :
    IsC21On (Ω ×ˢ univ) (fun X => φ X.2 * θ X.1) :=
  IsC21On.time_mul (isC21On_comp_fst hΩo hθ) hφ

/-- `w_t + Lw` for `w = φ(t) θ(x)`. -/
theorem parabolicOp_sep (hΩo : IsOpen Ω) (hθ : IsObliqueClassicalSolution Ω a b c' p p0 μ θ)
    (hφ : ContDiff ℝ 1 φ) {X : E × ℝ} (hX : X.1 ∈ Ω) :
    parabolicOp (fun X => a X.1) (fun X => b X.1) (fun _ => 0) (fun X => φ X.2 * θ X.1) X =
      deriv φ X.2 * θ X.1 + φ X.2 * ((μ + c' X.1) * θ X.1) := by
  have h1 := parabolicOp_time_mul (a := fun X => a X.1) (b := fun X => b X.1) (c := fun _ => 0)
    (isC21On_comp_fst hΩo hθ.1) (X := X) ⟨hX, mem_univ _⟩ (hφ.differentiable one_ne_zero X.2)
  have h2 : parabolicOp (fun X => a X.1) (fun X => b X.1) (fun _ => 0) (fun Y => θ Y.1) X =
      -nonDivergenceOp a b (fun _ => 0) θ X.1 := parabolicOp_comp_fst a b (fun _ => 0) θ X
  rw [h1, h2, nonDivergenceOp_zero_of_classical hθ hX]
  ring

/-- `φ(t) θ(x)` is a classical supersolution of `w_t + Lw = w (m − g w)` in `Ω × (0, T]` if
`φθ (m − gφθ) ≤ φ'θ + φ (μ + c') θ` there. -/
theorem isParabolicClassicalSupersolution_sep (hΩo : IsOpen Ω)
    (hθ : IsObliqueClassicalSolution Ω a b c' p p0 μ θ) (hφ : ContDiff ℝ 1 φ) {T : ℝ}
    (hineq : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, φ t * θ x * (m x - g x * (φ t * θ x)) ≤
      deriv φ t * θ x + φ t * ((μ + c' x) * θ x)) :
    IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun _ => 0) (fun X s _ => s * (m X.1 - g X.1 * s)) (fun X => φ X.2 * θ X.1) :=
  fun X₀ hX₀ => ⟨Ω ×ˢ univ, ⟨hX₀.1, mem_univ _⟩, _, isC21On_sep hΩo hθ.1 hφ, fun _ _ => rfl, by
    rw [parabolicOp_sep hΩo hθ hφ hX₀.1]
    exact hineq _ hX₀.1 _ hX₀.2⟩

/-- `φ(t) θ(x)` is a classical subsolution of `w_t + Lw = w (m − g w)` in `Ω × (0, T]` if
`φ'θ + φ (μ + c') θ ≤ φθ (m − gφθ)` there. -/
theorem isParabolicClassicalSubsolution_sep (hΩo : IsOpen Ω)
    (hθ : IsObliqueClassicalSolution Ω a b c' p p0 μ θ) (hφ : ContDiff ℝ 1 φ) {T : ℝ}
    (hineq : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, deriv φ t * θ x + φ t * ((μ + c' x) * θ x) ≤
      φ t * θ x * (m x - g x * (φ t * θ x))) :
    IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun _ => 0) (fun X s _ => s * (m X.1 - g X.1 * s)) (fun X => φ X.2 * θ X.1) :=
  fun X₀ hX₀ => ⟨Ω ×ˢ univ, ⟨hX₀.1, mem_univ _⟩, _, isC21On_sep hΩo hθ.1 hφ, fun _ _ => rfl, by
    rw [parabolicOp_sep hΩo hθ hφ hX₀.1]
    exact hineq _ hX₀.1 _ hX₀.2⟩

/-- `φ(t) θ(x)` is `C^{1,0}` up to `∂Ω` and satisfies `B(φθ) = 0` on `∂Ω` (both one-sided
classical boundary conditions). -/
theorem isParabolicClassicalBoundary_sep (hΩo : IsOpen Ω)
    (hθ : IsObliqueClassicalSolution Ω a b c' p p0 μ θ) (hφ : Continuous φ) (I : Set ℝ) :
    IsParabolicClassicalBoundarySubsolution Ω I I (fun X => p X.1) (fun X => p0 X.1)
        (fun _ => 0) (fun X => φ X.2 * θ X.1) ∧
      IsParabolicClassicalBoundarySupersolution Ω I I (fun X => p X.1) (fun X => p0 X.1)
        (fun _ => 0) (fun X => φ X.2 * θ X.1) := by
  obtain ⟨hθ2, hθc, Dθ, hDθc, hDθeq, -, hB⟩ := hθ
  have hc : ContinuousOn (fun X : E × ℝ => φ X.2 * θ X.1) (closure Ω ×ˢ I) :=
    (hφ.comp continuous_snd).continuousOn.mul (hθc.comp continuousOn_fst fun X hX => hX.1)
  have hDc : ContinuousOn (fun X : E × ℝ => φ X.2 • Dθ X.1) (closure Ω ×ˢ I) :=
    (hφ.comp continuous_snd).continuousOn.smul (hDθc.comp continuousOn_fst fun X hX => hX.1)
  have hD : ∀ X ∈ Ω ×ˢ I, HasFDerivAt (fun y => φ X.2 * θ y) (φ X.2 • Dθ X.1) X.1 := by
    intro X hX
    have hd : HasFDerivAt θ (fderiv ℝ θ X.1) X.1 :=
      ((hθ2.differentiableOn (by norm_num) X.1 hX.1).differentiableAt
        (hΩo.mem_nhds hX.1)).hasFDerivAt
    rw [hDθeq hX.1]
    exact hd.const_mul (φ X.2)
  have hBX : ∀ X ∈ frontier Ω ×ˢ I,
      (φ X.2 • Dθ X.1) (p X.1) + p0 X.1 * (φ X.2 * θ X.1) = 0 := by
    intro X hX
    have h := hB X.1 hX.1
    simp only [smul_apply, smul_eq_mul]
    linear_combination φ X.2 * h
  exact ⟨⟨hc, _, hDc, hD, fun X hX => (hBX X hX).le⟩,
    ⟨hc, _, hDc, hD, fun X hX => (hBX X hX).ge⟩⟩

end ReactionDiffusionLib.LamLou.Internal.Ch05Par

end
