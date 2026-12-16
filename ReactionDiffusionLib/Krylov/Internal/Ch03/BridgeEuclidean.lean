/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.CylMaximal
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.CylSharp
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.BallMaximal
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.BallSharp
public import ReactionDiffusionLib.Krylov.Internal.Ch03.ComplexEuclidean

/-!
# Bridges between the public and the internal balls and cylinders (Krylov, §3.3)

The ball `euclBall x r = {y : √(Σ (yᵢ − xᵢ)²) < r}` is the internal `euclBallL2 x r`
(defined through the `L²` norm of `EuclideanSpace`); hence the cylinders, maximal and
sharp functions `parabolicCylinder`, `cylMaximal`, `cylSharp`, `ballMaximal`, `ballSharp` are the
internal `parabolicCylinderL2`, `cylMaximalV`, `cylSharpV`, `ballMaximalV`, `ballSharpV` at
`E = ℂ`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

theorem euclBall_eq_euclBallL2 (x : Fin d → ℝ) (r : ℝ) : euclBall x r = euclBallL2 x r := by
  ext y
  simp only [euclBall, euclBallL2, Set.mem_ofPred_eq, EuclideanSpace.norm_eq, Real.norm_eq_abs,
    sq_abs]
  rfl

theorem parabolicCylinder_eq_parabolicCylinderL2 (r : ℝ) (z : ℝ × (Fin d → ℝ)) :
    parabolicCylinder r z = parabolicCylinderL2 r z := by
  rw [parabolicCylinder, parabolicCylinderL2, euclBall_eq_euclBallL2]

theorem cylMaximal_eq_cylMaximalV (g : ℝ × (Fin d → ℝ) → ℂ) : cylMaximal g = cylMaximalV g := by
  funext z
  simp only [cylMaximal, cylMaximalV, parabolicCylinder_eq_parabolicCylinderL2]

theorem cylSharp_eq_cylSharpV (g : ℝ × (Fin d → ℝ) → ℂ) : cylSharp g = cylSharpV g := by
  funext z
  simp only [cylSharp, cylSharpV, parabolicCylinder_eq_parabolicCylinderL2]

theorem ballMaximal_eq_ballMaximalV (f : (Fin d → ℝ) → ℂ) : ballMaximal f = ballMaximalV f := by
  funext x
  simp only [ballMaximal, ballMaximalV, euclBall_eq_euclBallL2]

theorem ballSharp_eq_ballSharpV (f : (Fin d → ℝ) → ℂ) : ballSharp f = ballSharpV f := by
  funext x
  simp only [ballSharp, ballSharpV, euclBall_eq_euclBallL2]

end ReactionDiffusionLib.Krylov

end
