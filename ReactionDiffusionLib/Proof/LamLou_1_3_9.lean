/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubsolution
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.Lemma139

/-!
# Provider of Lam–Lou, Lemma 1.3.9

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_1_3_9`. Exports
`ReactionDiffusionLib.Proof.lamlou_lem_1_3_9` with exactly the type of that statement.

Proof (Lam–Lou, p. 18): with `M = max_{Ω̄'} u / w`, if `M < 0` then `u < 0` on `Ω̄'`; otherwise
`v = u - M w ≤ 0` is a generalized subsolution vanishing somewhere on `Ω̄'`. The strong maximum
principle and the Hopf boundary lemma for generalized subsolutions give `v ≡ 0` in `Ω'` or
`v < 0` in `Ω' ∪ ((∂Ω' ∩ ∂Ω) ∖ closure (∂Ω' ∩ Ω))`, and `u ≤ 0 < w` on `∂Ω' ∩ Ω` forces `M = 0`
(`LamLou.Internal.lemma139_main`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Lemma 1.3.9, p. 18.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Lemma 1.3.9** (provider): given a positive generalized supersolution `w` on
`Ω̄'`, a generalized subsolution `u ≤ 0` on `∂Ω' ∩ Ω` satisfies `u ≡ 0` in `Ω'` or `u < 0` in
`Ω' ∪ ((∂Ω' ∩ ∂Ω) ∖ closure (∂Ω' ∩ Ω))`. -/
theorem lamlou_lem_1_3_9 {N : ℕ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hΩ'_open : IsOpen Ω') (hΩ'_conn : IsConnected Ω') (hΩ'_sub : Ω' ⊆ Ω) (hΩ'_ne : Ω' ≠ Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cont : ContinuousOn w (closure Ω'))
    (hw_pos : ∀ x ∈ closure Ω', 0 < w x)
    (hw : IsObliqueGenSupersolution Ω Ω' a b c p p0 0 w)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu : IsObliqueGenSubsolution Ω Ω' a b c p p0 0 u)
    (hu_bdry : ∀ x ∈ frontier Ω' ∩ Ω, u x ≤ 0) :
    (∀ x ∈ Ω', u x = 0) ∨
      ∀ x ∈ Ω' ∪ ((frontier Ω' ∩ frontier Ω) \ closure (frontier Ω' ∩ Ω)), u x < 0 := by
  obtain ⟨hΩ, ha, hb, hc, hell, hp, -⟩ := hset
  exact Internal.lemma139_main hΩ ha hb hc hell hp hΩ'_open hΩ'_conn hΩ'_sub hΩ'_ne hw_cont
    hw_pos hw hu_cont hu hu_bdry

end ReactionDiffusionLib.Proof

end
