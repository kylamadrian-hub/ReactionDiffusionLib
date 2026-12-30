/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsC12On
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.GenSuperSubDefs

/-!
# From `HasC21` to `IsC12On`

`isC12On_of_hasC21`: let `w : ℝ × ℝ → ℝ` be continuous on `(0, ∞) × ℝ` with
`HasC21 w wt wx wxx {t > 0}`, and let `W : ℝ → ℝ → ℝ` agree with `w` for `t > 0`. Then `W` is of
class `C^{1,2}` on `(0, ∞) × ℝ` in the sense of `ReactionDiffusionLib.Competition.IsC12On`, and
`deriv (fun s => W s x) t = wt (t, x)`, `deriv (deriv (W t)) x = wxx (t, x)` for `t > 0`.
-/

public section

open ReactionDiffusionLib.Competition ReactionDiffusionLib.Comparison

namespace ReactionDiffusionLib.Competition.Internal.Regularity

open Set Filter Topology

/-- `HasC21` on `{t > 0}` and continuity give `IsC12On` on `(0, ∞) × ℝ` for a curried function
that agrees with `w` for `t > 0`, with the `deriv` forms of the partial derivatives. -/
theorem isC12On_of_hasC21 {w wt wx wxx : ℝ × ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hC : HasC21 w wt wx wxx {p | 0 < p.1}) (hc : ContinuousOn w (Ioi 0 ×ˢ univ))
    (hW : ∀ t, 0 < t → ∀ x, W t x = w (t, x)) :
    IsC12On W (Ioi 0 ×ˢ univ) ∧ ∀ t, 0 < t → ∀ x,
      deriv (fun s => W s x) t = wt (t, x) ∧ deriv (deriv (W t)) x = wxx (t, x) := by
  have hWt : ∀ t, 0 < t → W t = fun y => w (t, y) := fun t ht => funext (hW t ht)
  have ht' : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => W s x) (wt (t, x)) t := fun t ht x =>
    (hC.hasDerivAt_t (t, x) ht).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds ht] with s hs using hW s hs x)
  have hx' : ∀ t, 0 < t → deriv (W t) = fun y => wx (t, y) := fun t ht => by
    rw [hWt t ht]
    exact funext fun y => (hC.hasDerivAt_x (t, y) ht).deriv
  have hxx' : ∀ t, 0 < t → ∀ x, HasDerivAt (deriv (W t)) (wxx (t, x)) x := fun t ht x => by
    rw [hx' t ht]
    exact hC.hasDerivAt_xx (t, x) ht
  have hQ : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), 0 < p.1 := fun p hp => hp.1
  have hsub : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ⊆ {p : ℝ × ℝ | 0 < p.1} := fun p hp => hp.1
  refine ⟨⟨fun p hp => ⟨(ht' p.1 (hQ p hp) p.2).differentiableAt, ?_,
    (hxx' p.1 (hQ p hp) p.2).differentiableAt⟩, ?_, ?_, ?_, ?_⟩,
    fun t ht x => ⟨(ht' t ht x).deriv, (hxx' t ht x).deriv⟩⟩
  · rw [hWt p.1 (hQ p hp)]
    exact (hC.hasDerivAt_x p (hQ p hp)).differentiableAt
  · exact hc.congr fun p hp => hW p.1 (hQ p hp) p.2
  · exact (hC.continuousOn_t.mono hsub).congr fun p hp => (ht' p.1 (hQ p hp) p.2).deriv
  · exact (hC.continuousOn_x.mono hsub).congr fun p hp => by rw [hx' p.1 (hQ p hp)]
  · exact (hC.continuousOn_xx.mono hsub).congr fun p hp => (hxx' p.1 (hQ p hp) p.2).deriv

end ReactionDiffusionLib.Competition.Internal.Regularity

end
