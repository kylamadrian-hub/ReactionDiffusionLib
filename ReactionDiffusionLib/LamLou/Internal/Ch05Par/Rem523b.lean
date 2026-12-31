/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05Par.Rem523
public import ReactionDiffusionLib.LamLou.Internal.Ch05Par.ObliqueEquilibrium
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.Monotone
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.DimZero
import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Lam–Lou, Remark 5.2.3, second part (general `ℒ`, `ℬ`; persistence)

For `∂_t u + ℒu = u(m − u)`, `ℬu = 0`, with `ℒ = −aⁱʲDᵢⱼ − bⁱDᵢ − c` and `ℬ = pⁱDᵢ + p⁰`
(`p⁰ ≥ 0`): if `μ_1 < 0`, there is a unique positive classical equilibrium, and it attracts every
classical solution with nonnegative nontrivial initial data, uniformly on `Ω`.
`lamlou_rem_5_2_3_part2_internal` has the binders of the statement `lamlou_rem_5_2_3`
and its second conjunct as conclusion; `lamlou_rem_5_2_3_internal` is the full statement.

Ingredients: existence for `p⁰ ≥ 0` (`exists_strong_logistic_of_principalEigenvalue_neg_oblique`,
with `p`, `p⁰` Lipschitz on `∂Ω` from their bounded derivatives,
`DiffusionDependence.exists_lipschitzOnWith_frontier`), regularity
(`Ch05.classical_of_strong_logistic`), uniqueness (`Ch05.eq_of_isEquilibrium`) and convergence
(`tendstoUniformlyOn_of_equilibrium`, with `c` moved into the nonlinearity).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.lamlou_rem_5_2_3_part2_internal`
* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.lamlou_rem_5_2_3_internal`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05Par

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- A vector field continuous on `Ω̄`, differentiable in `Ω` with bounded derivative, is Lipschitz
on `∂Ω` (bounded smooth connected domain), componentwise from
`DiffusionDependence.exists_lipschitzOnWith_frontier`. -/
theorem exists_lipschitzOnWith_frontier_vec {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {p : E → E} (hpc : ContinuousOn p (closure Ω)) (hpd : ∀ x ∈ Ω, DifferentiableAt ℝ p x)
    {K : ℝ} (hK : ∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ K) :
    ∃ L : ℝ≥0, LipschitzOnWith L p (frontier Ω) := by
  have hcomp : ∀ i : Fin N, ∃ L : ℝ≥0, LipschitzOnWith L (fun x => p x i) (frontier Ω) := by
    intro i
    set π : E →L[ℝ] ℝ := EuclideanSpace.proj i with hπ
    have hd : ∀ x ∈ Ω, HasFDerivAt (fun x => p x i) (π.comp (fderiv ℝ p x)) x := fun x hx =>
      π.hasFDerivAt.comp x (hpd x hx).hasFDerivAt
    refine DiffusionDependence.exists_lipschitzOnWith_frontier hΩ (K := ‖π‖ * K)
      (π.continuous.comp_continuousOn hpc) (fun x hx => (hd x hx).differentiableAt)
      fun x hx => ?_
    rw [(hd x hx).fderiv]
    exact (π.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hK x hx) (norm_nonneg _))
  choose L hL using hcomp
  refine ⟨∑ i, L i, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [EuclideanSpace.dist_eq]
  have h1 : ∀ i, dist (p x i) (p y i) ≤ L i * dist x y := fun i => (hL i).dist_le_mul x hx y hy
  calc √(∑ i, dist (p x i) (p y i) ^ 2) ≤ √((∑ i, (L i : ℝ) * dist x y) ^ 2) := by
        apply Real.sqrt_le_sqrt
        calc ∑ i, dist (p x i) (p y i) ^ 2 ≤ ∑ i, ((L i : ℝ) * dist x y) ^ 2 :=
              Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (h1 i) 2
          _ ≤ (∑ i, (L i : ℝ) * dist x y) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity
    _ = ∑ i, (L i : ℝ) * dist x y := Real.sqrt_sq (Finset.sum_nonneg fun i _ => by positivity)
    _ = ((∑ i, L i : ℝ≥0) : ℝ) * dist x y := by push_cast; rw [Finset.sum_mul]

/-- Classical equilibria of `ℒθ = θ(m − θ)`, `ℬθ = 0` (with the zeroth-order coefficient `c` in
`ℒ`), as sub- and superequilibria, are the classical solutions of `ℒ'θ = 0` with `ℒ'` the operator
with zeroth-order coefficient `c + m − θ`. -/
theorem subSuper_iff_classical_c {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E}
    {c m p0 θ : E → ℝ} :
    (IsObliqueClassicalSubequilibrium Ω a b c p p0 (fun x s _ => s * (m x - s)) θ ∧
      IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => s * (m x - s)) θ) ↔
      IsObliqueClassicalSolution Ω a b (fun x => c x + m x - θ x) p p0 0 θ := by
  have key : ∀ x, nonDivergenceOp a b (fun x => c x + m x - θ x) θ x =
      nonDivergenceOp a b c θ x + θ x * (m x - θ x) := fun x => by
    rw [Ch05.nonDivergenceOp_change_c a b _ c θ x]
    ring
  constructor
  · rintro ⟨⟨h2, hc, D1, hD1c, hD1eq, hL1, hB1⟩, ⟨-, -, D2, hD2c, hD2eq, hL2, hB2⟩⟩
    have hD : EqOn D1 D2 (closure Ω) :=
      (hD1eq.trans hD2eq.symm).of_subset_closure hD1c hD2c subset_closure subset_rfl
    refine ⟨h2, hc, D1, hD1c, hD1eq, fun x hx => ?_, fun x hx => ?_⟩
    · have h1 := hL1 x hx
      have h2' := hL2 x hx
      simp only at h1 h2'
      rw [key x]
      linarith
    · have h1 := hB1 x hx
      have h2' := hB2 x hx
      rw [← hD (frontier_subset_closure hx)] at h2'
      linarith
  · rintro ⟨h2, hc, D, hDc, hDeq, hL, hB⟩
    refine ⟨⟨h2, hc, D, hDc, hDeq, fun x hx => ?_, fun x hx => (hB x hx).le⟩,
      ⟨h2, hc, D, hDc, hDeq, fun x hx => ?_, fun x hx => (hB x hx).ge⟩⟩
    · have h := hL x hx
      rw [key x] at h
      simp only
      linarith
    · have h := hL x hx
      rw [key x] at h
      simp only
      linarith

/-- Existence of the positive strong logistic equilibrium, `p⁰ ≥ 0`, every dimension. -/
theorem exists_strong_logistic_oblique {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m g p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p p0)
    (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω))
    (hg : ContinuousOn g (closure Ω)) (hg_pos : ∀ x ∈ closure Ω, 0 < g x) {μ1 : ℝ}
    (hμ1 : IsObliquePrincipalEigenvalue Ω a b m p p0 μ1) (hneg : μ1 < 0) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsObliqueStrongSolution Ω a b m p p0 θ (fun x => -(g x * θ x ^ 2)) ∧
      ∀ x ∈ closure Ω, 0 < θ x := by
  rcases Nat.eq_zero_or_pos n with rfl | hN
  · have hΩ : Ω = univ := PrincipalEigen.eq_univ_dim_zero
      (isSmoothConnectedDomain_iff.mp hset.1).2.nonempty
    have h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ closure Ω := by
      rw [hΩ]; exact subset_closure trivial
    obtain ⟨φ1, hφ1, hφ1pos, -⟩ := hμ1
    have e1 := (PrincipalEigen.isObliqueStrongSolution_dim_zero_iff hΩ _ _).1 hφ1
    have hφ0 := hφ1pos 0 h0
    have hg0 := hg_pos 0 h0
    have hm0 : m 0 = -μ1 := by
      have : (m 0 + μ1) * φ1 0 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    refine ⟨fun _ => m 0 / g 0,
      (PrincipalEigen.isObliqueStrongSolution_dim_zero_iff hΩ _ _).2 ?_,
      fun x _ => div_pos (by linarith) hg0⟩
    field_simp
  · exact exists_strong_logistic_of_principalEigenvalue_neg_oblique hset hN hp hp0 hg hg_pos hμ1
      hneg

/-- **Lam–Lou, Remark 5.2.3, second part** (`μ_1 < 0`), with the binders of the statement
`lamlou_rem_5_2_3`. -/
theorem lamlou_rem_5_2_3_part2_internal {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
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
    {m : EuclideanSpace ℝ (Fin N) → ℝ} (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b (fun x => c x + m x) p p0 μ1) :
    μ1 < 0 → ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω a b c p p0
        (fun x s _ => s * (m x - s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => s * (m x - s)) θ) ∧ (∃ δ : ℝ,
            0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ x) ∧
      (∀ θ' : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω a b c p p0 (fun x s
          _ => s * (m x - s)) θ' ∧
        IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => s * (m x - s)) θ') →
        (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ' x) → ∀ x ∈ closure Ω, θ' x = θ x) ∧
      ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 < T
          →
            IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X
                => c X.1) (fun X s _ => s * (m X.1 - s)) u ∧
            IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun
                X => c X.1) (fun X s _ => s * (m X.1 - s)) u ∧
            IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
                p0 X.1) (fun _ => 0) u ∧
            IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X
                => p0 X.1) (fun _ => 0) u) →
        ((∀ x ∈ closure Ω, 0 ≤ u (x, 0)) ∧ ∃ x ∈ Ω, u (x, 0) ≠ 0) →
        TendstoUniformlyOn (fun t x => u (x, t)) θ atTop Ω := by
  intro hneg
  have hΩ := hset.1
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo : IsOpen Ω := hΩb.isOpen
  have hΩc : IsCompact (closure Ω) := hΩb.isBounded.isCompact_closure
  obtain ⟨x₀, hx₀⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  obtain ⟨m', hm'c, hm'm⟩ := Ch05.exists_continuousOn_closure_eqOn_of_holderOnWith hα hm
  have hcc : ContinuousOn c (closure Ω) := hset.2.2.2.1
  have hMc : ContinuousOn (fun x => c x + m' x) (closure Ω) := hcc.add hm'c
  have hMm : EqOn (fun x => c x + m x) (fun x => c x + m' x) Ω := fun x hx => by
    simp only [hm'm hx]
  have hsetM := Ch05.isObliqueEllipticSetting_change_c hset hMc
  have hset0 := Ch05.isObliqueEllipticSetting_change_c (c' := fun _ => 0) hset continuousOn_const
  have hμ1' := DiffusionDependence.isObliquePrincipalEigenvalue_congr_c hΩo hMm hμ1
  obtain ⟨Kc, hKc⟩ := hc
  obtain ⟨Km, hKm⟩ := hm
  have hMh : ∃ K : ℝ≥0, HolderOnWith K α (fun x => c x + m' x) Ω :=
    ⟨Kc + Km, Ch05.holderOnWith_congr (f := c + m) hMm.symm (hKc.add hKm)⟩
  -- `p`, `p⁰` are Lipschitz on `∂Ω`
  obtain ⟨hpc, hp1, Kp, hKp, -⟩ := hp
  obtain ⟨hp0c, hp01, Kp0, hKp0, -⟩ := hp0
  have hpL := exists_lipschitzOnWith_frontier_vec hΩ hpc
    (fun x hx => (hp1.differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)) hKp
  have hp0L := DiffusionDependence.exists_lipschitzOnWith_frontier hΩ hp0c
    (fun x hx => (hp01.differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)) hKp0
  -- existence and regularity
  obtain ⟨θ, hθs, hpos⟩ := exists_strong_logistic_oblique (g := fun _ => 1) hsetM hpL hp0L
    continuousOn_const (fun _ _ => one_pos) hμ1' hneg
  have hθg := Ch05.classical_of_strong_logistic hsetM hα hα1 ha hb hMh continuousOn_const
    ⟨0, Ch05.holderOnWith_const _ _⟩ hθs
  have hθ' : IsObliqueClassicalSolution Ω a b (fun x => c x + m' x - θ x) p p0 0 θ := by
    simpa only [one_mul] using hθg
  have hθm := Ch05.isObliqueClassicalSolution_congr_c
    (c' := fun x => c x + m x - θ x) (fun x hx => by simp only [hm'm hx]) hθ'
  have hθc : ContinuousOn θ (closure Ω) := hθg.2.1
  have hθ_nn : ∀ x ∈ closure Ω, 0 ≤ θ x := fun x hx => (hpos x hx).le
  have hθ_ne : ∃ x ∈ closure Ω, θ x ≠ 0 :=
    ⟨x₀, subset_closure hx₀, (hpos x₀ (subset_closure hx₀)).ne'⟩
  refine ⟨θ, subSuper_iff_classical_c.2 hθm, ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_of_continuousOn hΩc hθc hpos
    exact ⟨δ, hδ, fun x hx => hδle x (subset_closure hx)⟩
  · intro θ₂ h₂ ⟨δ₂, hδ₂, hδ₂le⟩
    have h₂m := subSuper_iff_classical_c.1 h₂
    have h₂' := Ch05.isObliqueClassicalSolution_congr_c
      (c' := fun x => c x + m' x - θ₂ x) (fun x hx => by simp only [hm'm hx]) h₂m
    have h₂g : IsObliqueClassicalSolution Ω a b
        (fun x => c x + m' x - (fun _ => (1 : ℝ)) x * θ₂ x) p p0 0 θ₂ := by
      simpa only [one_mul] using h₂'
    have h₂c : ContinuousOn θ₂ (closure Ω) := h₂m.2.1
    have h₂nn : ∀ x ∈ closure Ω, 0 ≤ θ₂ x := fun x hx =>
      le_on_closure (fun y hy => hδ₂.le.trans (hδ₂le y hy)) continuousOn_const h₂c hx
    have h₂ne : ∃ x ∈ closure Ω, θ₂ x ≠ 0 :=
      ⟨x₀, subset_closure hx₀, (hδ₂.trans_le (hδ₂le x₀ hx₀)).ne'⟩
    exact Ch05.eq_of_isEquilibrium hsetM continuousOn_const (fun _ _ => one_pos) h₂g hθg h₂nn
      h₂ne hθ_nn hθ_ne
  · rintro u ⟨hu_c, hu⟩ ⟨h0, hne⟩
    have hff : ∀ T : ℝ, ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ (s : ℝ) (ξ : E),
        s * ((c X.1 + m' X.1) - (fun _ => (1 : ℝ)) X.1 * s) =
          s * (m X.1 - s) + c X.1 * s := fun T X hX s ξ => by
      rw [hm'm hX.1]
      ring
    have h := tendstoUniformlyOn_of_equilibrium (m := fun x => c x + m' x) (g := fun _ => 1)
      hset0 hMc continuousOn_const (fun _ _ => one_pos) hθg hpos hu_c (fun T hT => ?_)
      (fun x hx => h0 x (subset_closure hx)) hne
    · exact h.mono subset_closure
    obtain ⟨h1, h2, h3, h4⟩ := hu T hT
    exact ⟨isParabolicClassicalSubsolution_c_zero (hff T) h1,
      isParabolicClassicalSupersolution_c_zero (hff T) h2, h3, h4⟩

/-- **Lam–Lou, Remark 5.2.3** (p. 102), the full statement `lamlou_rem_5_2_3`:
"The dichotomy of Theorem 5.2.2 holds for general elliptic operators
`ℒ` and general oblique boundary conditions `ℬ`." -/
theorem lamlou_rem_5_2_3_internal {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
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
    {m : EuclideanSpace ℝ (Fin N) → ℝ} (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b (fun x => c x + m x) p p0 μ1) :
    (0 ≤ μ1 → ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T :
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
        TendstoUniformlyOn (fun t x => u (x, t)) (fun _ => 0) atTop Ω) ∧
    (μ1 < 0 → ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω a b c p p0
        (fun x s _ => s * (m x - s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => s * (m x - s)) θ) ∧ (∃ δ : ℝ,
            0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ x) ∧
      (∀ θ' : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω a b c p p0 (fun x s
          _ => s * (m x - s)) θ' ∧
        IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => s * (m x - s)) θ') →
        (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ' x) → ∀ x ∈ closure Ω, θ' x = θ x) ∧
      ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 < T
          →
            IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X
                => c X.1) (fun X s _ => s * (m X.1 - s)) u ∧
            IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun
                X => c X.1) (fun X s _ => s * (m X.1 - s)) u ∧
            IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
                p0 X.1) (fun _ => 0) u ∧
            IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X
                => p0 X.1) (fun _ => 0) u) →
        ((∀ x ∈ closure Ω, 0 ≤ u (x, 0)) ∧ ∃ x ∈ Ω, u (x, 0) ≠ 0) →
        TendstoUniformlyOn (fun t x => u (x, t)) θ atTop Ω) :=
  ⟨lamlou_rem_5_2_3_part1_internal hset hα hα1 ha hb hc hp hp0 hm hμ1,
    lamlou_rem_5_2_3_part2_internal hset hα hα1 ha hb hc hp hp0 hm hμ1⟩

end ReactionDiffusionLib.LamLou.Internal.Ch05Par

end
