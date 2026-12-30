/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary

/-!
# The standing setting of Lam–Lou, Chapter 1, for elliptic operators

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.1
(pp. 3–4), with coefficients independent of time (as in §1.3): "Let `Ω` be a bounded domain in
`ℝ^N` with smooth boundary `∂Ω`, and let `n = (n_i)` be the unit outward normal vector on `∂Ω`."
The operator is `L u = −a_{ij} D_{ij} u − b_i D_i u − c u` (1.1), the boundary operator is
`B u = p_i D_i u + p_0 u` (1.2), "for each `i`, `p_i` satisfies `p_i n_i > 0` and `p_0 ≥ 0` on
`∂Ω`"; "we assume `a_{ij}, b_i, c ∈ C^0(Ω̄_T)` and the uniform ellipticity condition; i.e. there
exists some constant `λ_0 > 0` such that `λ_0 |ξ|² ≤ a_{ij} ξ_i ξ_j` for all `ξ ∈ ℝ^N`" (1.3).

## Main definitions

* `ReactionDiffusionLib.LamLou.IsObliqueEllipticSetting`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.1,
  (1.1)–(1.3), pp. 3–4; §1.3, p. 16.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE

/-- **Lam–Lou, §1.1 (pp. 3–4), time-independent coefficients.** The standing setting of
Chapter 1 for the elliptic operator `L u = −a_{ij} D_{ij} u − b_i D_i u − c u` with the oblique
boundary operator `B u = p_i D_i u + p_0 u`:
* `Ω` is a bounded domain (open, connected) with smooth boundary (`IsSmoothConnectedDomain`);
* `a_{ij}, b_i, c ∈ C^0(Ω̄)`;
* uniform ellipticity (1.3): some `λ_0 > 0` with `λ_0 |ξ|² ≤ a_{ij}(x) ξ_i ξ_j` for `x ∈ Ω`;
* `p_i n_i > 0` on `∂Ω` (summation over `i`; `n = −inwardUnitNormal Ω` is the unit outward
  normal) and `p_0 ≥ 0` on `∂Ω`.
No regularity of `p`, `p_0` is stated in Chapter 1; it is not part of this definition. -/
def IsObliqueEllipticSetting {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) → ℝ)
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsSmoothConnectedDomain Ω ∧
    ContinuousOn a (closure Ω) ∧ ContinuousOn b (closure Ω) ∧ ContinuousOn c (closure Ω) ∧
    (∃ lam0 : ℝ, 0 < lam0 ∧ ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) ∧
    (∀ x ∈ frontier Ω, 0 < inner ℝ (p x) (-inwardUnitNormal Ω x)) ∧
    ∀ x ∈ frontier Ω, 0 ≤ p0 x

end ReactionDiffusionLib.LamLou

end
