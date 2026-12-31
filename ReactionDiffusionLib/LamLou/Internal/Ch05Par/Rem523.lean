/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05Par.Thm522
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.Monotone
import ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.Regularity
import TauCeti.Topology.MetricSpace.Holder

/-!
# Lam–Lou, Remark 5.2.3, first part (general `ℒ`, `ℬ`; extinction)

"The dichotomy of Theorem 5.2.2 holds for general elliptic operators `ℒ` and general oblique
boundary conditions `ℬ`." For `∂_t u + ℒu = u(m − u)`, `ℬu = 0`, with
`ℒ = −aⁱʲDᵢⱼ − bⁱDᵢ − c`, `ℬ = pⁱDᵢ + p⁰`: if the principal eigenvalue `μ_1` of
`ℒφ = mφ + μφ`, `ℬφ = 0` is `≥ 0`, every classical solution with `u(·, 0) ≥ 0` tends to `0`
uniformly. `lamlou_rem_5_2_3_part1_internal` has the binders of the statement
`lamlou_rem_5_2_3` and its first conjunct as conclusion.

The zeroth-order coefficient `c` of the parabolic operator is moved into the nonlinearity
(`isParabolicClassicalSubsolution_c_zero`): `θ_t + ℒθ = θ_t + ℒ₀θ − cθ` with `ℒ₀ = ℒ + c`, so the
problem is the logistic problem with `m` replaced by `c + m` and `g ≡ 1`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.lamlou_rem_5_2_3_part1_internal`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05Par

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Moving the zeroth-order coefficient into the nonlinearity (classical subsolutions). -/
theorem isParabolicClassicalSubsolution_c_zero {S : Set (E × ℝ)}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}
    {f f' : E × ℝ → ℝ → E → ℝ} (hff : ∀ X ∈ S, ∀ s ξ, f' X s ξ = f X s ξ + c X * s)
    {u : E × ℝ → ℝ} (h : IsParabolicClassicalSubsolution S a b c f u) :
    IsParabolicClassicalSubsolution S a b (fun _ => 0) f' u := fun X₀ hX₀ => by
  obtain ⟨V, hV, θ, hθ, heq, hineq⟩ := h X₀ hX₀
  refine ⟨V, hV, θ, hθ, heq, ?_⟩
  have e : parabolicOp a b (fun _ => 0) θ X₀ = parabolicOp a b c θ X₀ + c X₀ * θ X₀ := by
    simp only [parabolicOp_apply']
    ring
  rw [e, hff X₀ hX₀]
  linarith

/-- Moving the zeroth-order coefficient into the nonlinearity (classical supersolutions). -/
theorem isParabolicClassicalSupersolution_c_zero {S : Set (E × ℝ)}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}
    {f f' : E × ℝ → ℝ → E → ℝ} (hff : ∀ X ∈ S, ∀ s ξ, f' X s ξ = f X s ξ + c X * s)
    {u : E × ℝ → ℝ} (h : IsParabolicClassicalSupersolution S a b c f u) :
    IsParabolicClassicalSupersolution S a b (fun _ => 0) f' u := fun X₀ hX₀ => by
  obtain ⟨V, hV, θ, hθ, heq, hineq⟩ := h X₀ hX₀
  refine ⟨V, hV, θ, hθ, heq, ?_⟩
  have e : parabolicOp a b (fun _ => 0) θ X₀ = parabolicOp a b c θ X₀ + c X₀ * θ X₀ := by
    simp only [parabolicOp_apply']
    ring
  rw [e, hff X₀ hX₀]
  linarith

/-- **Lam–Lou, Remark 5.2.3, first part** (`μ_1 ≥ 0`), with the binders of the statement
`lamlou_rem_5_2_3`; the hypotheses `hp`, `hp0` are not used. -/
theorem lamlou_rem_5_2_3_part1_internal {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (ha : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K α (fun x => a x i j) Ω)
    (hb : ∃ K : ℝ≥0, HolderOnWith K α b Ω) (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (_hp : ContinuousOn p (closure Ω) ∧ ContDiffOn ℝ 1 p Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p) Ω)
    (_hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p0 x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p0) Ω)
    {m : EuclideanSpace ℝ (Fin N) → ℝ} (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b (fun x => c x + m x) p p0 μ1) :
    0 ≤ μ1 → ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T :
        ℝ, 0 < T →
          IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X =>
              c X.1) (fun X s _ => s * (m X.1 - s)) u ∧
          IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X
              => c X.1) (fun X s _ => s * (m X.1 - s)) u ∧
          IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
              p0 X.1) (fun _ => 0) u ∧
          IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
              p0 X.1) (fun _ => 0) u) →
        (∀ x ∈ closure Ω, 0 ≤ u (x, 0)) →
        TendstoUniformlyOn (fun t x => u (x, t)) (fun _ => 0) atTop Ω := by
  rintro hnn u ⟨hu_c, hu⟩ h0
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hset.1).1.isOpen
  obtain ⟨m', hm'c, hm'm⟩ := Ch05.exists_continuousOn_closure_eqOn_of_holderOnWith hα hm
  have hcc : ContinuousOn c (closure Ω) := hset.2.2.2.1
  set M : E → ℝ := fun x => c x + m' x with hMdef
  have hMc : ContinuousOn M (closure Ω) := hcc.add hm'c
  have hMm : EqOn (fun x => c x + m x) M Ω := fun x hx => by simp only [hMdef, hm'm hx]
  have hsetM := Ch05.isObliqueEllipticSetting_change_c hset hMc
  have hset0 := Ch05.isObliqueEllipticSetting_change_c (c' := fun _ => 0) hset continuousOn_const
  have hμ1' := DiffusionDependence.isObliquePrincipalEigenvalue_congr_c hΩo hMm hμ1
  obtain ⟨φ, hφ, hφpos, -⟩ := hμ1'
  obtain ⟨Kc, hKc⟩ := hc
  obtain ⟨Km, hKm⟩ := hm
  have hMh : ∃ K : ℝ≥0, HolderOnWith K α M Ω :=
    ⟨Kc + Km, Ch05.holderOnWith_congr (f := c + m) hMm.symm (hKc.add hKm)⟩
  have hφ2 := InteriorRegularity.contDiffOn_of_isObliqueStrongSolution hsetM hα hα1 ha hb hMh μ1
    φ hφ
  have hcl := Comparison.classical_of_eq_mul hsetM hφ hφ2 hφ.1 (s := 1)
    fun x _ => (one_mul _).symm
  have hff : ∀ T : ℝ, ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ (s : ℝ) (ξ : E),
      s * (M X.1 - (fun _ => (1 : ℝ)) X.1 * s) = s * (m X.1 - s) + c X.1 * s :=
    fun T X hX s ξ => by
      simp only [hMdef, hm'm hX.1]
      ring
  have h := tendstoUniformlyOn_zero_of_eigenfunction (g := fun _ => 1) hset0 hMc
    continuousOn_const (fun _ _ => one_pos) hnn hcl hφpos hu_c (fun T hT => ?_)
    (fun x hx => h0 x (subset_closure hx))
  · exact h.mono subset_closure
  obtain ⟨h1, h2, h3, h4⟩ := hu T hT
  exact ⟨isParabolicClassicalSupersolution_c_zero (hff T) h2, h4,
    isParabolicClassicalSubsolution_c_zero (hff T) h1, h3⟩

end ReactionDiffusionLib.LamLou.Internal.Ch05Par

end
