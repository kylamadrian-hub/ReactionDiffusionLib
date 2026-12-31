/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolClass
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux

/-!
# Strong solutions on a whole cylinder are class solutions (internal)

Glue between the output of `krylov_bridge_source` (a strong
solution on all of `Ω × (0, T]` with a continuous gradient and the classical boundary condition)
and the solution class `Ch02Evol.IsEvolSol` of the maximum principle, used for uniqueness of
periodic solutions with a source:

* `strongSol_sub_rhs`: the difference of strong solutions with right sides `f, f'` is a strong
  solution with right side `f − f'`;
* `isEvolSol_of_strong`: a function continuous on `Ω̄ × [0, T]`, strong solution in `W^{2,1}_q`,
  `q ≥ N + 1`, on `Ω × (0, T]` with right side `0` a.e., with a spatial gradient continuous on
  `Ω̄ × (0, T]` and `p · D u + p⁰ u = 0` on `∂Ω × (0, T]`, is in `IsEvolSol Ω a b p c p0 0 T`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.strongSol_sub_rhs`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.isEvolSol_of_strong`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter ReactionDiffusionLib.LamLou.Internal.Ch02Evol

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- The difference of two strong solutions solves the equation with the difference of the right
sides. -/
theorem strongSol_sub_rhs {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {f f' u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : LamLou.IsParabolicStrongSolution q Q a b c f u)
    (hv : LamLou.IsParabolicStrongSolution q Q a b c f' v) :
    LamLou.IsParabolicStrongSolution q Q a b c (fun X => f X - f' X) (fun X => u X - v X) := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := hu
  obtain ⟨vt, vx, vxx, hW', heq'⟩ := hv
  refine ⟨fun X => 1 * ut X - vt X, fun i X => 1 * ux i X - vx i X,
    fun i j X => 1 * uxx i j X - vxx i j X, ?_, ?_⟩
  · have h := Ch01KS.isW21pSobolev_comb 1 hW hW'
    simpa using h
  filter_upwards [heq, heq'] with X hX hX'
  have e : 1 * ut X - vt X - ∑ i, ∑ j, a X i j * (1 * uxx i j X - vxx i j X) -
      ∑ i, b X i * (1 * ux i X - vx i X) - c X * (u X - v X) =
      (ut X - ∑ i, ∑ j, a X i j * uxx i j X - ∑ i, b X i * ux i X - c X * u X) -
      (vt X - ∑ i, ∑ j, a X i j * vxx i j X - ∑ i, b X i * vx i X - c X * v X) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring_nf
  rw [e, hX, hX']

/-- **Whole-cylinder strong solutions are class solutions.** See the module docstring. -/
theorem isEvolSol_of_strong {q T : ℝ} (hq : (N : ℝ) + 1 ≤ q)
    {f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hc : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hs : LamLou.IsParabolicStrongSolution q (Ω ×ˢ Ioc 0 T) a b c f u)
    (hf : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc 0 T)), f X = 0)
    {Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ}
    (hDc : ContinuousOn Du (closure Ω ×ˢ Ioc 0 T))
    (hDd : ∀ X ∈ Ω ×ˢ Ioc 0 T, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1)
    (hB : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, Du X (p X) + p0 X * u X = 0) :
    IsEvolSol Ω a b p c p0 0 T u := by
  have hs0 : LamLou.IsParabolicStrongSolution q (Ω ×ˢ Ioc 0 T) a b c (fun _ => 0) u := by
    obtain ⟨ut, ux, uxx, hW, heq⟩ := hs
    refine ⟨ut, ux, uxx, hW, ?_⟩
    filter_upwards [heq, hf] with X hX hfX
    rw [hX, hfX]
  refine ⟨hc, fun Q' h1 h2 h3 => ?_, ⟨Du, hDc, hDd, hB⟩⟩
  exact strongSol_restrict ((subset_closure.trans h3).trans
    (prod_mono subset_rfl Ioo_subset_Ioc_self))
    ((measure_mono subset_closure).trans_lt h2.measure_lt_top).ne hq hs0

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
