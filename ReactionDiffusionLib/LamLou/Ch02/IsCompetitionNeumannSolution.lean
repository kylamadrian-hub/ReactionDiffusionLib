/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsC21On
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution

/-!
# Classical solutions of the competition model (2.35) (Lam–Lou, p. 51)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §2.3 (p. 51):
"(2.35) `τ ∂_t u − d_1 Δu = u(m(x, t) − u − v)`, `x ∈ Ω, t > 0`; `∂_t v − d_2 Δv = v(m(x, t) − u −
v)`, `x ∈ Ω, t > 0`; `n · ∇u = n · ∇v = 0`, `x ∈ ∂Ω, t > 0`; `u(x, 0) = u_0(x)`, `v(x, 0) = v_0(x)`,
`x ∈ Ω`".

## Main definitions

* `ReactionDiffusionLib.LamLou.IsCompetitionNeumannSolution`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §2.3, (2.35), p.
  51.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE

/-- **Lam–Lou, (2.35) (p. 51).** `(u, v)` is a classical solution of (2.35) for `t ≥ 0`, with
initial data `u_0 = u(·, 0)`, `v_0 = v(·, 0)`:
* `u`, `v` continuous on `Ω̄ × [0, ∞)` and of class `C^{2,1}` in `Ω × (0, ∞)` (`IsC21On`);
* `τ ∂_t u − d_1 Δu = u(m − u − v)` and `∂_t v − d_2 Δv = v(m − u − v)` at every point of
  `Ω × (0, ∞)` (`d Δ` is `nonDivergenceOp` with `a = d I`, `b = 0`, `c = 0`);
* `u, v ∈ C^{1,0}(Ω̄ × (0, ∞))` and `n · ∇u = n · ∇v = 0` on `∂Ω × (0, ∞)` (the
  Definition 1.1.1(2) encodings, `≤ 0` and `≥ 0`, with `p = n = −inwardUnitNormal Ω`, `p^0 = 0`).
No sign, regularity or periodicity of `m` and no condition on the data is built in. -/
def IsCompetitionNeumannSolution {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (τ d₁ d₂ : ℝ) (m u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ContinuousOn u (closure Ω ×ˢ Set.Ici 0) ∧ ContinuousOn v (closure Ω ×ˢ Set.Ici 0) ∧
    IsC21On (Ω ×ˢ Set.Ioi 0) u ∧ IsC21On (Ω ×ˢ Set.Ioi 0) v ∧
    (∀ X ∈ Ω ×ˢ Set.Ioi (0 : ℝ),
      τ * deriv (fun s => u (X.1, s)) X.2 -
          nonDivergenceOp (fun _ => d₁ • (1 : Matrix (Fin N) (Fin N) ℝ)) (fun _ => 0)
            (fun _ => 0) (fun y => u (y, X.2)) X.1 = u X * (m X - u X - v X) ∧
        deriv (fun s => v (X.1, s)) X.2 -
          nonDivergenceOp (fun _ => d₂ • (1 : Matrix (Fin N) (Fin N) ℝ)) (fun _ => 0)
            (fun _ => 0) (fun y => v (y, X.2)) X.1 = v X * (m X - u X - v X)) ∧
    IsParabolicClassicalBoundarySubsolution Ω (Set.Ioi 0) (Set.Ioi 0)
      (fun X => -inwardUnitNormal Ω X.1) 0 0 u ∧
    IsParabolicClassicalBoundarySupersolution Ω (Set.Ioi 0) (Set.Ioi 0)
      (fun X => -inwardUnitNormal Ω X.1) 0 0 u ∧
    IsParabolicClassicalBoundarySubsolution Ω (Set.Ioi 0) (Set.Ioi 0)
      (fun X => -inwardUnitNormal Ω X.1) 0 0 v ∧
    IsParabolicClassicalBoundarySupersolution Ω (Set.Ioi 0) (Set.Ioi 0)
      (fun X => -inwardUnitNormal Ω X.1) 0 0 v

end ReactionDiffusionLib.LamLou

end
