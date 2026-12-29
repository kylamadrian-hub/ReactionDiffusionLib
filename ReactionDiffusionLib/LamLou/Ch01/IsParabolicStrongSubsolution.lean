/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev

/-!
# Strong subsolutions of `u_t + L u ≤ f` with `u ∈ W^{2,1}_p` (Lam–Lou, §1.2)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 1.2.7
(p. 13): "If `u ∈ W^{2,1}_{N+1}(Q(X_0, R))` satisfies `u_t + L u ≤ f` in `Q(X_0, R)` in the strong
sense"; Corollary 1.2.8: "Suppose `u ∈ W^{2,1}_{N+1}(Ω_T)` satisfies `u_t − Δu + b^i D_i u + c u ≤
f` in `Ω_T` in the strong sense".

## Main definitions

* `ReactionDiffusionLib.LamLou.IsParabolicStrongSubsolution`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorems
  1.2.5–1.2.7 and Corollary 1.2.8, pp. 11–13.
* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Definition 1.1, p. 16 (`W^{2,1}_p`, as in `IsW21pSobolev`).
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory ReactionDiffusionLib.ParabolicEmbedding

/-- **Lam–Lou, §1.2 (pp. 11–13), strong subsolution `u_t + L u ≤ f` in `Q`.**
`u ∈ W^{2,1}_p(Q)` with real weak
derivatives `u_t = ut`, `D_i u = ux i`, `D_j D_i u = uxx i j` (`IsW21pSobolev`, applied to the
complex-valued coercions; weak derivatives on the interior of `Q`), and
`u_t − a^{ij} D_{ij} u − b^i D_i u − c u ≤ f` almost everywhere in `Q`. For
`W^{2,1}_{N+1,loc}` the statements quantify over open `Q'` with compact closure in the cylinder. -/
def IsParabolicStrongSubsolution {N : ℕ} (q : ℝ) (Q : Set (EuclideanSpace ℝ (Fin N) × ℝ))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ∃ (ut : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (ux : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (uxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
    IsW21pSobolev q Q (fun X => (u X : ℂ)) (fun X => (ut X : ℂ)) (fun i X => (ux i X : ℂ))
      (fun i j X => (uxx i j X : ℂ)) ∧
    ∀ᵐ X ∂(volume.restrict Q),
      ut X - ∑ i, ∑ j, a X i j * uxx i j X - ∑ i, b X i * ux i X - c X * u X ≤ f X

end ReactionDiffusionLib.LamLou

end
