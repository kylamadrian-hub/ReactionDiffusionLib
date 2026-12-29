/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp

/-!
# Strong solutions of `L u = f` in `Ω`, `B u = 0` on `∂Ω` (Lam–Lou, §1.3)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, p. 14:
"In the following section, we will choose to work with eigenfunctions in the strong sense. [...]
Precisely, the eigenfunctions for the elliptic problem thus belong to `∩_{p>1} W^{2,p}(Ω)`."
p. 15: "Note that by Sobolev imbedding, `w` satisfies `B w ≥ 0` in the classical sense on `∂Ω`."
p. 16: "Given `f ∈ C(Ω̄)`, it is well-known that (1.25) has a unique solution
`v ∈ ∩_{p>1} W^{2,p}(Ω)`", (1.25): `L v = f` in `Ω`, `B v = 0` on `∂Ω`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsObliqueStrongSolution`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.3,
  pp. 14–16, (1.25).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., §7.5 (p. 153), Ch. 9 (p. 219).
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal

/-- **Lam–Lou, §1.3 (pp. 14–16).** `u` is a strong solution of `L u = f` in `Ω`, `B u = 0` on
`∂Ω`, with `L u = −a_{ij} D_{ij} u − b_i D_i u − c u` and `B u = p_i D_i u + p_0 u`:
* `u ∈ ∩_{1<q<∞} W^{2,q}(Ω)` with weak derivatives `Du`, `D2u` (`HasW2pWeakDerivs`, the same
  witnesses for every `q`);
* `u` and `Du` are the continuous representatives on `Ω̄` (they exist by Sobolev imbedding);
* `L u = f` almost everywhere in `Ω` (`L u = −strongOp a b c u Du D2u`);
* `B u = 0` at every point of `∂Ω` (the classical sense, p. 15). -/
def IsObliqueStrongSolution {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) → ℝ)
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 u f : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧
    ∃ (Du : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
      (D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q u Du D2u) ∧
      (∀ i, ContinuousOn (Du i) (closure Ω)) ∧
      (∀ᵐ x ∂(volume.restrict Ω), -strongOp a b c u Du D2u x = f x) ∧
      ∀ x ∈ frontier Ω, ∑ i, p x i * Du i x + p0 x * u x = 0

end ReactionDiffusionLib.LamLou

end
