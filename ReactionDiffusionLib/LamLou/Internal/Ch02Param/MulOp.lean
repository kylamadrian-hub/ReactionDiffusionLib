/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Multiplication by a bounded potential on `L^q` (internal)

In the eigen-equation `φ = R(d)((λ + k)φ + cφ)` on `X = L^q(Ω × (0, 1))`
the potential `c` (only continuous in Lam–Lou, Corollary 2.2.11) acts as the bounded operator
`M_c f = c f`. It is Mathlib's Hölder map `ContinuousLinearMap.holderL` for the multiplication
`ℝ × ℝ → ℝ` and the Hölder triple `(∞, q, q)`, applied to `c ∈ L^∞`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.mulOp`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.coeFn_mulOp`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.norm_mulOp_apply_le`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.memLp_top_of_continuousOn`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- Multiplication by `c ∈ L^∞(μ)` as a bounded operator on `L^q(μ)`. -/
def mulOp (μ : Measure α) (q : ℝ≥0∞) [Fact (1 ≤ q)] {c : α → ℝ} (hc : MemLp c ∞ μ) :
    Lp ℝ q μ →L[ℝ] Lp ℝ q μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ q q (hc.toLp c)

/-- `M_c f = c f` almost everywhere. -/
theorem coeFn_mulOp {c : α → ℝ} (hc : MemLp c ∞ μ) (f : Lp ℝ q μ) :
    mulOp μ q hc f =ᵐ[μ] fun x => c x * f x := by
  have h1 := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := q) (hc.toLp c) f
  filter_upwards [h1, hc.coeFn_toLp] with x hx hx'
  simp only [mulOp, ContinuousLinearMap.holderL_apply_apply] at hx ⊢
  rw [hx, ContinuousLinearMap.mul_apply', hx']

/-- `‖M_c f‖_q ≤ ‖c‖_∞ ‖f‖_q`. -/
theorem norm_mulOp_apply_le {c : α → ℝ} (hc : MemLp c ∞ μ) (f : Lp ℝ q μ) :
    ‖mulOp μ q hc f‖ ≤ ‖hc.toLp c‖ * ‖f‖ := by
  have h := (ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le (r := q) (hc.toLp c) f
  have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  calc ‖mulOp μ q hc f‖ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖hc.toLp c‖ * ‖f‖ := h
    _ ≤ 1 * ‖hc.toLp c‖ * ‖f‖ := by gcongr
    _ = ‖hc.toLp c‖ * ‖f‖ := by ring

/-- A function continuous on a compact set `K ⊇ s` (`s` measurable) is in `L^∞(μ|_s)` (e.g. a
continuous potential on `Ω̄ × [0, 1]`, restricted to `Ω × (0, 1)`). -/
theorem memLp_top_of_continuousOn [TopologicalSpace α] [OpensMeasurableSpace α]
    [SecondCountableTopologyEither α ℝ] {c : α → ℝ} {K s : Set α} (hK : IsCompact K)
    (hc : ContinuousOn c K) (hs : MeasurableSet s) (hsK : s ⊆ K) : MemLp c ∞ (μ.restrict s) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine memLp_top_of_bound ((hc.mono hsK).aestronglyMeasurable hs) C ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  exact hC x (hsK hx)

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
