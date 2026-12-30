/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution

/-!
# Strong `T`-periodic solutions of `u_t + L u = f`, `B u = 0` (Lam–Lou, §2.1)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §2.1
(p. 33): "In the following section, we will choose to work with eigenfunctions that satisfy the
PDE in the strong sense. [...] In such a case, the eigenfunctions for the parabolic problem
[...] belong to `∩_{p>1} W^{2,1}_p(Ω_T)`." The problem is (2.1): `φ_t + L φ = λ φ` in `Ω_T`,
`B φ = 0` on `SΩ_T`, `φ(x, 0) = φ(x, T)` for `x ∈ Ω`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsPeriodicParabolicStrongSolution`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §2.1,
  (2.1), p. 33; (3.9), p. 62.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, §2.1 (p. 33), strong sense of (2.1).** `u` is a strong solution of
`u_t + L u = f` in `Ω_T`, `B u = 0` on `SΩ_T`, `u(x, 0) = u(x, T)` for `x ∈ Ω`, where
`u_t + L u = u_t − a^{ij} D_{ij} u − b^i D_i u − c u` and `B u = p^i D_i u + p^0 u`:
* `u ∈ ∩_{1<q<∞} W^{2,1}_q(Ω_T)` and `u_t + L u = f` a.e. in `Ω_T = Ω × (0, T]`
  (`IsParabolicStrongSolution q` for every `q > 1`);
* `u ∈ C^{1,0}(Ω̄_T)` and `B u ≤ 0`, `B u ≥ 0` on `SΩ_T` in the classical sense
  (Definition 1.1.1(2), `IsParabolicClassicalBoundarySub/Supersolution` with `I = [0, T]`,
  `J = (0, T]`, `g = 0`), i.e. `B u = 0` at every point of `SΩ_T` for the continuous
  representatives of `u` and `D u`;
* `u(x, 0) = u(x, T)` for `x ∈ Ω`. -/
def IsPeriodicParabolicStrongSolution {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 u f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  (∀ q : ℝ, 1 < q → IsParabolicStrongSolution q (Ω ×ˢ Set.Ioc 0 T) a b c f u) ∧
    IsParabolicClassicalBoundarySubsolution Ω (Set.Icc 0 T) (Set.Ioc 0 T) p p0 (fun _ => 0) u ∧
    IsParabolicClassicalBoundarySupersolution Ω (Set.Icc 0 T) (Set.Ioc 0 T) p p0 (fun _ => 0)
      u ∧
    ∀ x ∈ Ω, u (x, 0) = u (x, T)

end ReactionDiffusionLib.LamLou

end
