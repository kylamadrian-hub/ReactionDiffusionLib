/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.C21FrechetDiff
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import ReactionDiffusionLib.Foundations.SharedDefs.IsClassicalC12

/-!
# Classical solutions, translates and differences in `HasC21` form

* `hasC21_of_classical`: a classical (`IsClassicalC12`) function is `HasC21` on `ℝ²` with its
  partial derivatives `deriv …` as the derivative functions;
* `hasC21_shift`: the space-time translate `w(t + α, y + β)`;
* `hasC21_sub`: differences.
-/

public section

namespace ReactionDiffusionLib.MaxPrin

open Set Comparison

private theorem hasDerivAt_shift {f : ℝ → ℝ} {f' x α : ℝ} (h : HasDerivAt f f' (x + α)) :
    HasDerivAt (fun s => f (s + α)) f' x :=
  h.comp_add_const x α

/-- A classical function is `HasC21` on `ℝ²`. -/
theorem hasC21_of_classical {w : ℝ × ℝ → ℝ} (h : IsClassicalC12 w) :
    HasC21 w (fun p => deriv (fun s => w (s, p.2)) p.1) (fun p => deriv (fun z => w (p.1, z)) p.2)
      (fun p => deriv (deriv (fun z => w (p.1, z))) p.2) univ := by
  obtain ⟨-, ht, hy, hyy, ct, cy, cyy⟩ := h
  exact ⟨fun p _ => (ht p.1 p.2).hasDerivAt, fun p _ => (hy p.1 p.2).hasDerivAt,
    fun p _ => (hyy p.1 p.2).hasDerivAt, ct.continuousOn, cy.continuousOn, cyy.continuousOn⟩

/-- The space-time translate of a `HasC21` function on `ℝ²`. -/
theorem hasC21_shift {w wt wx wxx : ℝ × ℝ → ℝ} (hw : HasC21 w wt wx wxx univ) (α β : ℝ) :
    HasC21 (fun p => w (p.1 + α, p.2 + β)) (fun p => wt (p.1 + α, p.2 + β))
      (fun p => wx (p.1 + α, p.2 + β)) (fun p => wxx (p.1 + α, p.2 + β)) univ := by
  have hs : Continuous fun p : ℝ × ℝ => (p.1 + α, p.2 + β) := by fun_prop
  refine ⟨fun p _ => ?_, fun p _ => ?_, fun p _ => ?_,
    (continuousOn_univ.1 hw.continuousOn_t).comp hs |>.continuousOn,
    (continuousOn_univ.1 hw.continuousOn_x).comp hs |>.continuousOn,
    (continuousOn_univ.1 hw.continuousOn_xx).comp hs |>.continuousOn⟩
  · exact hasDerivAt_shift (f := fun s => w (s, p.2 + β))
      (hw.hasDerivAt_t (p.1 + α, p.2 + β) trivial)
  · exact hasDerivAt_shift (f := fun y => w (p.1 + α, y))
      (hw.hasDerivAt_x (p.1 + α, p.2 + β) trivial)
  · exact hasDerivAt_shift (f := fun y => wx (p.1 + α, y))
      (hw.hasDerivAt_xx (p.1 + α, p.2 + β) trivial)

/-- Differences of `HasC21` functions. -/
theorem hasC21_sub {f ft fx fxx g gt gx gxx : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (hf : HasC21 f ft fx fxx O) (hg : HasC21 g gt gx gxx O) :
    HasC21 (fun p => f p - g p) (fun p => ft p - gt p) (fun p => fx p - gx p)
      (fun p => fxx p - gxx p) O :=
  ⟨fun p hp => (hf.hasDerivAt_t p hp).sub (hg.hasDerivAt_t p hp),
    fun p hp => (hf.hasDerivAt_x p hp).sub (hg.hasDerivAt_x p hp),
    fun p hp => (hf.hasDerivAt_xx p hp).sub (hg.hasDerivAt_xx p hp),
    hf.continuousOn_t.sub hg.continuousOn_t, hf.continuousOn_x.sub hg.continuousOn_x,
    hf.continuousOn_xx.sub hg.continuousOn_xx⟩

end ReactionDiffusionLib.MaxPrin
