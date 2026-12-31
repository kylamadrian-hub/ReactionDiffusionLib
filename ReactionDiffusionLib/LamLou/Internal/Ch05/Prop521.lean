/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05.Bridge
public import ReactionDiffusionLib.LamLou.Internal.Ch05.Strong
public import ReactionDiffusionLib.LamLou.Internal.Ch05.Existence
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.Monotone
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.DimZero

/-!
# Lam–Lou, Proposition 5.2.1 (existence of a positive equilibrium iff `μ_1 < 0`)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Proposition 5.2.1 (p. 101): "Model (5.11) has a nonnegative, nontrivial equilibrium `θ` if and
only if `μ_1 < 0`."

* `exists_strong_logistic_of_principalEigenvalue_neg'`: the "if" part in strong form for every
  dimension (`N = 0`: `Ω` is the point, `θ = m/g`).
* `neumann_exists_equilibrium`: the "if" part for the Neumann problem `-dΔθ = θ(m - gθ)`,
  `n · ∇θ = 0`, classical and positive on `Ω̄` (heterogeneous `g > 0`, `α`-Hölder data).
* `lamlou_prop_5_2_1_internal`: the statement of
  `ReactionDiffusionLib.LamLou.lamlou_prop_5_2_1` (classical sub- and superequilibrium form,
  `g ≡ 1`, `m` `α`-Hölder on `Ω`).

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (5.11),
  (5.12), Proposition 5.2.1, pp. 100–101.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05

open Set TauCeti.PDE
open scoped NNReal

variable {n : ℕ}

/-- `exists_strong_logistic_of_principalEigenvalue_neg` in dimension zero. -/
theorem exists_strong_logistic_dim_zero {Ω : Set (EuclideanSpace ℝ (Fin 0))}
    {a : EuclideanSpace ℝ (Fin 0) → Matrix (Fin 0) (Fin 0) ℝ}
    {b p : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)}
    {m g : EuclideanSpace ℝ (Fin 0) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p 0)
    (hg_pos : ∀ x ∈ closure Ω, 0 < g x) {μ1 : ℝ}
    (hμ1 : IsObliquePrincipalEigenvalue Ω a b m p 0 μ1) (hneg : μ1 < 0) :
    ∃ θ : EuclideanSpace ℝ (Fin 0) → ℝ,
      IsObliqueStrongSolution Ω a b m p 0 θ (fun x => -(g x * θ x ^ 2)) ∧
      ∀ x ∈ closure Ω, 0 < θ x := by
  have hΩ : Ω = univ := PrincipalEigen.eq_univ_dim_zero
    (isSmoothConnectedDomain_iff.mp hset.1).2.nonempty
  have h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ closure Ω := by rw [hΩ]; exact subset_closure trivial
  obtain ⟨φ1, hφ1, hφ1pos, -⟩ := hμ1
  have e1 := (PrincipalEigen.isObliqueStrongSolution_dim_zero_iff hΩ _ _).1 hφ1
  have hφ0 := hφ1pos 0 h0
  have hg0 := hg_pos 0 h0
  have hm0 : m 0 = -μ1 := by
    have : (m 0 + μ1) * φ1 0 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  refine ⟨fun _ => m 0 / g 0, (PrincipalEigen.isObliqueStrongSolution_dim_zero_iff hΩ _ _).2 ?_,
    fun x _ => div_pos (by linarith) hg0⟩
  field_simp

/-- **Lam–Lou, Proposition 5.2.1, "if"** (strong form, every dimension; general oblique
`B = pⁱDᵢ` with `p` Lipschitz on `∂Ω`, heterogeneous `g > 0`). -/
theorem exists_strong_logistic_of_principalEigenvalue_neg' {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m g : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p 0)
    (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hg : ContinuousOn g (closure Ω)) (hg_pos : ∀ x ∈ closure Ω, 0 < g x) {μ1 : ℝ}
    (hμ1 : IsObliquePrincipalEigenvalue Ω a b m p 0 μ1) (hneg : μ1 < 0) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsObliqueStrongSolution Ω a b m p 0 θ (fun x => -(g x * θ x ^ 2)) ∧
      ∀ x ∈ closure Ω, 0 < θ x := by
  rcases Nat.eq_zero_or_pos n with rfl | hN
  · exact exists_strong_logistic_dim_zero hset hg_pos hμ1 hneg
  · exact exists_strong_logistic_of_principalEigenvalue_neg hset hN hp hg hg_pos hμ1 hneg

/-- A constant function is `α`-Hölder with constant `0`. -/
theorem holderOnWith_const {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {α : ℝ≥0} (y : Y) (s : Set X) : HolderOnWith 0 α (fun _ : X => y) s := by
  intro x _ x' _
  simp

/-- **Lam–Lou, Proposition 5.2.1, "if"** (Neumann, heterogeneous `g > 0`): if `μ_1 < 0`, then
`-dΔθ = θ(m - gθ)` in `Ω`, `n · ∇θ = 0` on `∂Ω` has a classical solution `θ > 0` on `Ω̄`. -/
theorem neumann_exists_equilibrium {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {d : ℝ} (hd : 0 < d)
    {m g : EuclideanSpace ℝ (Fin n) → ℝ} (hm_c : ContinuousOn m (closure Ω))
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω) (hg_c : ContinuousOn g (closure Ω))
    (hg : ∃ K : ℝ≥0, HolderOnWith K α g Ω) (hg_pos : ∀ x ∈ closure Ω, 0 < g x) {μ1 : ℝ}
    (hμ1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 m
      (fun x => -inwardUnitNormal Ω x) 0 μ1) (hneg : μ1 < 0) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsObliqueClassicalSolution Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x => m x - g x * θ x) (fun x => -inwardUnitNormal Ω x) 0 0 θ ∧
      ∀ x ∈ closure Ω, 0 < θ x := by
  have hset := isObliqueEllipticSetting_neumann hΩ hd hm_c
  obtain ⟨θ, hθ, hpos⟩ := exists_strong_logistic_of_principalEigenvalue_neg' hset
    (DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ) hg_c hg_pos hμ1 hneg
  refine ⟨θ, classical_of_strong_logistic hset hα hα1
    (fun i j => ⟨0, holderOnWith_const _ _⟩) ⟨0, holderOnWith_const _ _⟩ hm hg_c hg hθ, hpos⟩

/-- Hölder continuity on `Ω` only sees the values in `Ω`. -/
theorem holderOnWith_congr {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {K α : ℝ≥0} {f f' : X → Y} {s : Set X} (hff' : EqOn f' f s) (h : HolderOnWith K α f s) :
    HolderOnWith K α f' s := by
  intro x hx y hy
  rw [hff' hx, hff' hy]
  exact h x hx y hy

/-- **Lam–Lou, Proposition 5.2.1** (p. 101), in the exact form of the statement
`ReactionDiffusionLib.LamLou.lamlou_prop_5_2_1`: "Model (5.11) has a nonnegative, nontrivial
equilibrium `θ` if and only if `μ_1 < 0`." -/
theorem lamlou_prop_5_2_1_internal {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {m : EuclideanSpace ℝ (Fin N) → ℝ} (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    {d : ℝ} (hd : 0 < d) {μ1 : ℝ}
    (hμ1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 m
      (fun x => -inwardUnitNormal Ω x) 0 μ1) :
    (∃ θ : EuclideanSpace ℝ (Fin N) → ℝ,
      (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ) ∧
      (∀ x ∈ closure Ω, 0 ≤ θ x) ∧ ∃ x ∈ Ω, θ x ≠ 0) ↔ μ1 < 0 := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  refine neumann_subSuper_iff_of_existence hΩ hα hm hd hμ1 fun m' hm'c hm'm hneg => ?_
  obtain ⟨K, hK⟩ := hm
  obtain ⟨θ, hθ, hpos⟩ := neumann_exists_equilibrium (g := fun _ => 1) hΩ hα hα1 hd hm'c
    ⟨K, holderOnWith_congr hm'm hK⟩ continuousOn_const ⟨0, holderOnWith_const _ _⟩
    (fun _ _ => one_pos) (DiffusionDependence.isObliquePrincipalEigenvalue_congr_c hΩo
      hm'm.symm hμ1) hneg
  exact ⟨θ, by simpa only [one_mul] using hθ, hpos⟩

end ReactionDiffusionLib.LamLou.Internal.Ch05

end
