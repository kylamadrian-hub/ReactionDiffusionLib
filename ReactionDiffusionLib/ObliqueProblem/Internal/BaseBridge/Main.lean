/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Statement
public import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Statement
import ReactionDiffusionLib.ObliqueProblem.Internal.BaseBridge.NormalField
import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Existence
import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblemOneDim.Main
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Main
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall

/-!
# The base problem of Gilbarg–Trudinger Theorem 6.31 from the Neumann problem

`Thm631.BaseProblem` asks, on every `C^{2,α}` domain, for a `C^{1,α}(Ω̄)` field `β₀` with
`⟪β₀, ν⟫ > 0` on `∂Ω` (`ν = -inwardUnitNormal Ω`) and solvability of `Δu - μu = f`,
`Du(β₀) = φ` for all large `μ`. Take for `β₀` the `C^{1,α}` extension of the outward unit normal
(`BaseBridge.exists_c1Alpha_eq_neg_inwardUnitNormal`): then `β₀ = ν` on `∂Ω`, and the problem is
the Neumann problem `BaseProblem.BaseProblemOn Ω α`, available for `n = 1`
(`BaseProblemOneDim.baseProblemOn_one`) and, for `n ≥ 2`, from the domain bridge and the normal
lift (`BaseProblem.baseProblemOn_of_bridge_of_lift`).

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.BaseBridge.baseProblemOn_of_normalLift`.
* `ReactionDiffusionLib.ObliqueProblem.BaseBridge.thm631BaseProblem_of_normalLift`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.BaseBridge

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace

/-- The base Neumann problem on every `C^{2,α}` domain (`0 < α < 1`), given the normal lift. -/
theorem baseProblemOn_of_normalLift (hL : BaseProblem.NormalLiftStatement) {n : ℕ} (hn : 0 < n)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) : BaseProblem.BaseProblemOn Ω α := by
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · exact BaseProblemOneDim.baseProblemOn_one hα hα1.le hΩ
  · exact BaseProblem.baseProblemOn_of_bridge_of_lift domainBridgeStatement hL hn h2 hα hα1 hΩ

/-- **The base problem of Theorem 6.31**, given the normal lift. -/
theorem thm631BaseProblem_of_normalLift (hL : BaseProblem.NormalLiftStatement) :
    Thm631.BaseProblem := by
  intro n hn α hα hα1 Ω hΩ
  obtain ⟨μ₀, -, hμ₀⟩ := baseProblemOn_of_normalLift hL hn hα hα1 hΩ
  obtain ⟨β₀, hβ, ⟨K, hKb, hKH⟩, hβν⟩ := exists_c1Alpha_eq_neg_inwardUnitNormal hα hα1.le hΩ
  refine ⟨β₀, hβ.continuous.continuousOn, hβ.contDiffOn, ⟨K, fun x _ ↦ hKb x, hKH.holderOnWith _⟩,
    fun z hz ↦ ?_, μ₀, ?_⟩
  · rw [hβν z hz, real_inner_self_eq_norm_sq, norm_neg,
      (exists_ball_subset_of_isC2AlphaDomain hΩ hz).1]
    norm_num
  intro μ hμ f φ hf hφ
  obtain ⟨C, -, hsol⟩ := hμ₀ μ hμ
  obtain ⟨Kf, hfb, hfH⟩ := hf
  obtain ⟨φ', Kφ, hφeq, hφc, hφ1, hφb, hφH⟩ := hφ
  obtain ⟨u, Du, ⟨hu, hu2, hDu, hDuEq, hb, hH, hLu, hN⟩, -⟩ :=
    hsol (Mf := Kf) (Mφ := Kφ) Kf.2 Kφ.2 hfb (by rwa [Real.toNNReal_coe]) hφc hφ1 hφb
      (by rwa [Real.toNNReal_coe])
  refine ⟨u, Du, hu, hu2, hDu, hDuEq, ⟨_, hb⟩, ⟨_, hH⟩, hLu, fun z hz ↦ ?_⟩
  rw [hβν z hz, ← hφeq hz]
  exact hN z hz

end ReactionDiffusionLib.ObliqueProblem.BaseBridge
