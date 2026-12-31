/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenStrictSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubsolution
import ReactionDiffusionLib.LamLou.Internal.MaxPrinciple13.Basic
import ReactionDiffusionLib.Proof.LamLou_1_3_10

/-!
# Provider of Lam–Lou, Remark 1.3.11, first sentence

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_1_3_11_i`. Exports
`ReactionDiffusionLib.Proof.lamlou_rem_1_3_11_i` with exactly the type of that statement.

Proof (Lam–Lou, p. 19): a strict supersolution is a supersolution, so Corollary 1.3.10
(`ReactionDiffusionLib.Proof.lamlou_cor_1_3_10`) applies. In its first two alternatives `u ≤ 0`.
In the third, `w` would also be a generalized subsolution, which is impossible at any point of
`Ω` for a strict supersolution
(`LamLou.Internal.MaxPrinciple13.not_genSubsolution_of_genStrictSupersolution`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Corollary 1.3.10 and Remark 1.3.11, p. 19.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.MaxPrinciple13
open TauCeti.PDE

/-- **Lam–Lou, Remark 1.3.11, first sentence** (provider): a strict positive generalized
supersolution `w` gives the maximum principle `u ≤ 0` for generalized subsolutions `u`. -/
theorem lamlou_rem_1_3_11_i {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cont : ContinuousOn w (closure Ω))
    (hw_pos : ∀ x ∈ closure Ω, 0 < w x)
    (hw : IsObliqueGenStrictSupersolution Ω Ω a b c p p0 0 w)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu : IsObliqueGenSubsolution Ω Ω a b c p p0 0 u) :
    ∀ x ∈ closure Ω, u x ≤ 0 := by
  rcases lamlou_cor_1_3_10 hset hw_cont hw_pos (genSupersolution_of_genStrictSupersolution hw)
    hu_cont hu with h | h | ⟨k, -, -, hwsub⟩
  · exact fun x hx ↦ (h x hx).le
  · exact fun x hx ↦ (h x hx).le
  · obtain ⟨hΩ, -, -, -, ⟨lam0, hlam0, hell⟩, -, -⟩ := hset
    obtain ⟨hbd, hconn⟩ := isSmoothConnectedDomain_iff.mp hΩ
    obtain ⟨x₀, hx₀⟩ := hconn.nonempty
    refine (not_genSubsolution_of_genStrictSupersolution hbd.isOpen
      (fun x hx ξ ↦ (by positivity : (0 : ℝ) ≤ lam0 * ‖ξ‖ ^ 2).trans (hell x hx ξ))
      hx₀ hwsub hw).elim

end ReactionDiffusionLib.Proof

end
