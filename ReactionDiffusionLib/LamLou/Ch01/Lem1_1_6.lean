/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import Mathlib.Topology.Order.LocalExtr
import ReactionDiffusionLib.Proof.LamLou_1_1_6

/-!
# No positive interior maximum when `c < 0` (Lam–Lou, Lemma 1.1.6)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 1.1.6
(p. 7). In the book: `Ω ⊂ ℝ^N` is a domain, possibly unbounded; `u` satisfies `u_t + L u ≤ 0`
in `Ω_T` in the generalized sense, with `a^{ij}, b^i, c ∈ C_loc(Ω_T)` and `a^{ij} ξ_i ξ_j > 0`
for `ξ = (ξ_i) ∈ ℝ^N`. If `c < 0` in `Ω_T` (not necessarily bounded below), then `u` has no
positive local maximum at an interior point.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_1_1_6`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Lemma 1.1.6, p. 7.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma 1.1.6** (p. 7). `Ω` a domain (open, connected; possibly unbounded), `T > 0`;
`a, b, c` continuous on `Ω_T`; `a^{ij} ξ_i ξ_j > 0` for `ξ ≠ 0` (for `ξ = 0` the sum
vanishes); `c < 0` in `Ω_T`; `u ∈ C(Ω̄_T)` (premise of Definition 1.1.1(3)) with
`u_t + L u ≤ 0` in `Ω_T` in the generalized sense. Conclusion: there is no `X_0 ∈ Ω_T` at which `u`
has a local maximum relative to `Ω_T` with `u(X_0) > 0` ("interior point" read as a point of `Ω_T`,
as in the proof). -/
theorem lamlou_lem_1_1_6 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩc : IsConnected Ω) {T : ℝ} (hT : 0 < T)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (ha : ContinuousOn a (Ω ×ˢ Ioc 0 T)) (hb : ContinuousOn b (Ω ×ˢ Ioc 0 T))
    (hc : ContinuousOn c (Ω ×ˢ Ioc 0 T))
    (hell : ∀ X ∈ (Ω ×ˢ Ioc 0 T), ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      0 < ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (hneg : ∀ X ∈ (Ω ×ˢ Ioc 0 T), c X < 0) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u) :
    ¬ ∃ X₀ ∈ (Ω ×ˢ Ioc 0 T), IsLocalMaxOn u (Ω ×ˢ Ioc 0 T) X₀ ∧ 0 < u X₀ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_1_1_6 hΩ hΩc hT ha hb hc hell hneg hu_cont hu
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
