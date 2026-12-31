/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSuperequilibrium
public import ReactionDiffusionLib.LamLou.Internal.Ch05.Neumann
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.Monotone
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContRep

/-!
# Equilibria as sub- and superequilibria (Lam–Lou, Definition 5.1.5, Proposition 5.2.1)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Definition 5.1.5 and Proposition 5.2.1, pp. 98–101. A classical equilibrium of
`θ_t = -Lθ + θ(m - gθ)` is a function that is both a classical subequilibrium and a classical
superequilibrium (`IsObliqueClassicalSubequilibrium ∧ IsObliqueClassicalSuperequilibrium`, with
zeroth-order coefficient `0` and `f(x, s, ξ) = s(m(x) - g(x)s)`). This file shows that this is
the same as the linear classical encoding `IsObliqueClassicalSolution Ω a b (m - gθ) p p0 0 θ`
used in this folder, and derives the "only if" direction of Proposition 5.2.1 in the
sub/super form, for `m` only `α`-Hölder on `Ω` (its values on `∂Ω` play no role).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05.subSuper_iff_classical` (general `g`)
* `ReactionDiffusionLib.LamLou.Internal.Ch05.subSuper_iff_classical_one` (`g ≡ 1`)
* `ReactionDiffusionLib.LamLou.Internal.Ch05.isObliqueClassicalSolution_congr_c`
* `ReactionDiffusionLib.LamLou.Internal.Ch05.neumann_subSuper_principalEigenvalue_neg`
  (Proposition 5.2.1, "only if", in the sub/super form)
* `ReactionDiffusionLib.LamLou.Internal.Ch05.neumann_subSuper_iff_of_existence`
  (Proposition 5.2.1 in the sub/super form, from the existence half in the classical form)

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Definition 1.2.2 (p. 10), Definition 5.1.5 and Proposition 5.2.1 (pp. 98–101).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05

open Set TauCeti.PDE
open scoped NNReal

variable {n : ℕ}

/-- **Classical equilibria, two encodings.** `θ` is both a classical subequilibrium and a
classical superequilibrium of `-aⁱʲDᵢⱼθ - bⁱDᵢθ = θ(m - gθ)`, `Bθ = 0` (zeroth-order coefficient
`0`, `f(x, s, ξ) = s(m(x) - g(x)s)`) iff `θ` is a classical solution of the linear problem with
zeroth-order coefficient `m - gθ` and eigenvalue `0`. -/
theorem subSuper_iff_classical {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m g p0 θ : EuclideanSpace ℝ (Fin n) → ℝ} :
    (IsObliqueClassicalSubequilibrium Ω a b 0 p p0 (fun x s _ => s * (m x - g x * s)) θ ∧
      IsObliqueClassicalSuperequilibrium Ω a b 0 p p0 (fun x s _ => s * (m x - g x * s)) θ) ↔
      IsObliqueClassicalSolution Ω a b (fun x => m x - g x * θ x) p p0 0 θ := by
  have key : ∀ x, nonDivergenceOp a b (fun x => m x - g x * θ x) θ x =
      nonDivergenceOp a b 0 θ x + θ x * (m x - g x * θ x) := fun x => by
    rw [nonDivergenceOp_change_c a b _ 0 θ x, Pi.zero_apply]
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

/-- `subSuper_iff_classical` for `g ≡ 1`, i.e. `f(x, s, ξ) = s(m(x) - s)` (the book's (5.11)). -/
theorem subSuper_iff_classical_one {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m p0 θ : EuclideanSpace ℝ (Fin n) → ℝ} :
    (IsObliqueClassicalSubequilibrium Ω a b 0 p p0 (fun x s _ => s * (m x - s)) θ ∧
      IsObliqueClassicalSuperequilibrium Ω a b 0 p p0 (fun x s _ => s * (m x - s)) θ) ↔
      IsObliqueClassicalSolution Ω a b (fun x => m x - θ x) p p0 0 θ := by
  have h := subSuper_iff_classical (Ω := Ω) (a := a) (b := b) (p := p) (m := m)
    (g := fun _ => 1) (p0 := p0) (θ := θ)
  simpa only [one_mul] using h

/-- A classical solution only sees the zeroth-order coefficient in `Ω`. -/
theorem isObliqueClassicalSolution_congr_c {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c c' p0 w : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} (hcc : EqOn c c' Ω)
    (h : IsObliqueClassicalSolution Ω a b c p p0 μ w) :
    IsObliqueClassicalSolution Ω a b c' p p0 μ w := by
  obtain ⟨h2, hc, D, hDc, hDeq, hL, hB⟩ := h
  refine ⟨h2, hc, D, hDc, hDeq, fun x hx => ?_, hB⟩
  rw [nonDivergenceOp_change_c a b c' c w x, hcc hx, sub_self, zero_mul, add_zero]
  exact hL x hx

/-- A function `α`-Hölder on `Ω` agrees on `Ω` with a function continuous on `Ω̄`. -/
theorem exists_continuousOn_closure_eqOn_of_holderOnWith {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hα : 0 < α) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω) :
    ∃ m' : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn m' (closure Ω) ∧ EqOn m' m Ω := by
  obtain ⟨K, hK⟩ := hm
  refine PrincipalEigen.exists_continuousOn_closure_of_holder (M := K) (α := α)
    (by exact_mod_cast hα) fun x hx y hy => ?_
  rw [← Real.dist_eq]
  exact hK.dist_le hx hy

/-- **Lam–Lou, Proposition 5.2.1, "only if"**, in the sub/super form (Neumann, `g ≡ 1`, `m`
`α`-Hölder on `Ω`): if `θ ≥ 0` on `Ω̄`, `θ ≢ 0` in `Ω`, is a classical sub- and
superequilibrium of `-dΔθ = θ(m - θ)`, `n · ∇θ = 0`, then `μ_1 < 0`. -/
theorem neumann_subSuper_principalEigenvalue_neg {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω) {d : ℝ} (hd : 0 < d) {μ1 : ℝ}
    (hμ1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 m
      (fun x => -inwardUnitNormal Ω x) 0 μ1)
    (hθ : ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ,
      (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ) ∧
      (∀ x ∈ closure Ω, 0 ≤ θ x) ∧ ∃ x ∈ Ω, θ x ≠ 0) :
    μ1 < 0 := by
  obtain ⟨θ, hss, hθ_nonneg, x₀, hx₀, hθx₀⟩ := hθ
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨m', hm'c, hm'm⟩ := exists_continuousOn_closure_eqOn_of_holderOnWith hα hm
  have hμ1' := DiffusionDependence.isObliquePrincipalEigenvalue_congr_c hΩo hm'm.symm hμ1
  have hcl := isObliqueClassicalSolution_congr_c (c' := fun x => m' x - (fun _ => 1) x * θ x)
    (fun x hx => by simp only [hm'm hx, one_mul]) (subSuper_iff_classical_one.mp hss)
  exact neumann_principalEigenvalue_neg_of_equilibrium hΩ hd hm'c continuousOn_const
    (fun _ _ => one_pos) hμ1' hcl hθ_nonneg ⟨x₀, subset_closure hx₀, hθx₀⟩

/-- **Lam–Lou, Proposition 5.2.1**, in the sub/super form (Neumann, `g ≡ 1`, `m` `α`-Hölder on
`Ω`), from its existence half in the classical form: if, for every `m'` continuous on `Ω̄` and
agreeing with `m` on `Ω`, `μ_1 < 0` gives a classical solution `θ > 0` of
`-dΔθ = θ(m' - θ)`, `n · ∇θ = 0`, then the equivalence of Proposition 5.2.1 holds. -/
theorem neumann_subSuper_iff_of_existence {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω) {d : ℝ} (hd : 0 < d) {μ1 : ℝ}
    (hμ1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 m
      (fun x => -inwardUnitNormal Ω x) 0 μ1)
    (hex : ∀ m' : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn m' (closure Ω) → EqOn m' m Ω →
      μ1 < 0 → ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ,
        IsObliqueClassicalSolution Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
          (fun x => m' x - θ x) (fun x => -inwardUnitNormal Ω x) 0 0 θ ∧
        ∀ x ∈ closure Ω, 0 < θ x) :
    (∃ θ : EuclideanSpace ℝ (Fin n) → ℝ,
      (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ) ∧
      (∀ x ∈ closure Ω, 0 ≤ θ x) ∧ ∃ x ∈ Ω, θ x ≠ 0) ↔ μ1 < 0 := by
  refine ⟨neumann_subSuper_principalEigenvalue_neg hΩ hα hm hd hμ1, fun hneg => ?_⟩
  obtain ⟨m', hm'c, hm'm⟩ := exists_continuousOn_closure_eqOn_of_holderOnWith hα hm
  obtain ⟨θ, hθ, hθpos⟩ := hex m' hm'c hm'm hneg
  have hne : Ω.Nonempty := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨θ, subSuper_iff_classical_one.mpr (isObliqueClassicalSolution_congr_c
    (fun x hx => by simp only [hm'm hx]) hθ), fun x hx => (hθpos x hx).le,
    x₀, hx₀, (hθpos x₀ (subset_closure hx₀)).ne'⟩

end ReactionDiffusionLib.LamLou.Internal.Ch05

end
