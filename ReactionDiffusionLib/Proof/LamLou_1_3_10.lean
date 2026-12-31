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
# Provider of Lam–Lou, Corollary 1.3.10

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_cor_1_3_10`. Exports
`ReactionDiffusionLib.Proof.lamlou_cor_1_3_10` with exactly the type of that statement.

Proof (Lam–Lou, p. 19, "repeat the proof of Lemma 1.3.9 with `Ω' = Ω`"): with
`M = max_{Ω̄} u / w`, either `M < 0` and `u < 0` on `Ω̄`, or `v = u - M w ≤ 0` vanishes at a
point of `Ω̄` and the strong maximum principle and Hopf lemma for generalized subsolutions give
`v ≡ 0`; then `u ≡ 0` (`M = 0`) or `u = M w` with `M > 0`, and `w = u / M` inherits the
generalized subsolution property (`LamLou.Internal.cor1310_main`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Corollary 1.3.10, p. 19.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Corollary 1.3.10** (provider): given a positive generalized supersolution `w` on
`Ω̄`, a generalized subsolution `u` satisfies `u < 0` in `Ω̄`, or `u ≡ 0` in `Ω̄`, or `u = k w`
in `Ω` with `k > 0` and `w` a generalized subsolution. -/
theorem lamlou_cor_1_3_10 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cont : ContinuousOn w (closure Ω))
    (hw_pos : ∀ x ∈ closure Ω, 0 < w x) (hw : IsObliqueGenSupersolution Ω Ω a b c p p0 0 w)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu : IsObliqueGenSubsolution Ω Ω a b c p p0 0 u) :
    (∀ x ∈ closure Ω, u x < 0) ∨ (∀ x ∈ closure Ω, u x = 0) ∨
      ∃ k : ℝ, 0 < k ∧ (∀ x ∈ Ω, u x = k * w x) ∧
        IsObliqueGenSubsolution Ω Ω a b c p p0 0 w := by
  obtain ⟨hΩ, ha, hb, hc, hell, hp, -⟩ := hset
  exact Internal.cor1310_main hΩ ha hb hc hell hp hw_cont hw_pos hw hu_cont hu

end ReactionDiffusionLib.Proof

end
