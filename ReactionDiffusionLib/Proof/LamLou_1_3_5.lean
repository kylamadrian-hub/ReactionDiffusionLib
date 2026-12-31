/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main

/-!
# Provider of Lam–Lou, Lemma 1.3.5

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_1_3_5`.
Exports `ReactionDiffusionLib.Proof.lamlou_lem_1_3_5` with exactly the type of that statement.

Proof (Lam–Lou, p. 15): by interior strong positivity (here from Gilbarg–Trudinger,
Theorem 9.22), `w ≡ 0` or `w > 0` in `Ω`; in the second case the minimum `0` of `w` over `Ω̄` is
attained at a boundary point, where the Hopf boundary lemma and `pⁱnᵢ > 0` contradict `B w ≥ 0`
(`LamLou.Internal.lemma135_main`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Lemma 1.3.5, p. 15.
-/

public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory ReactionDiffusionLib.GilbargTrudinger ReactionDiffusionLib.LamLou
open scoped ENNReal

/-- **Lam–Lou, Lemma 1.3.5** (provider): a nonnegative strong solution `w ∈ W^{2,p}(Ω)`,
`p > N`, of `L w ≥ 0` in `Ω`, `B w ≥ 0` on `∂Ω`, with `inf_Ω w = 0`, vanishes on `Ω̄`. -/
theorem lamlou_lem_1_3_5 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {q : ℝ≥0∞} (hq : (N : ℝ≥0∞) < q) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {Dw : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2w : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : HasW2pWeakDerivs Ω q w Dw D2w) (hw_cont : ContinuousOn w (closure Ω))
    (hDw_cont : ∀ i, ContinuousOn (Dw i) (closure Ω)) (hw_nonneg : ∀ x ∈ Ω, 0 ≤ w x)
    (hLw : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ -strongOp a b c w Dw D2w x)
    (hBw : ∀ x ∈ frontier Ω, 0 ≤ ∑ i, p x i * Dw i x + p0 x * w x)
    (hinf : sInf (w '' Ω) = 0) :
    ∀ x ∈ closure Ω, w x = 0 := by
  obtain ⟨hΩ, ha, hb, hc, hell, hp, -⟩ := hset
  exact Internal.lemma135_main hΩ ha hb hc hell hp hq hw hw_cont hDw_cont hw_nonneg hLw hBw hinf

end ReactionDiffusionLib.Proof

end
