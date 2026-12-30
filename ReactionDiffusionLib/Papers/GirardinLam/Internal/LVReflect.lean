/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Reflection of a classical solution (`lvClassical_reflect`)

`(t, x) ↦ (u, v)(t, −x)` is a classical solution of the Lotka–Volterra system with the reflected
data. Used to transfer one-sided spreading estimates (`SpreadingLower`).

## Main statements

* `deriv_deriv_comp_neg`, `isC12On_reflect`, `lvClassical_reflect`
-/

public section

namespace GirardinLam.Internal

open Set ReactionDiffusionLib ReactionDiffusionLib.Competition

/-- `(f(−·))'' = f''(−·)`. -/
theorem deriv_deriv_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    deriv (deriv fun y => f (-y)) x = deriv (deriv f) (-x) := by
  have e : (deriv fun y => f (-y)) = fun y => -deriv f (-y) := funext fun y => deriv_comp_neg f y
  rw [e, deriv.fun_neg, deriv_comp_neg, neg_neg]

/-- The reflection preserves `IsC12On` on `(0, ∞) × ℝ`. -/
theorem isC12On_reflect {w : ℝ → ℝ → ℝ} (h : IsC12On w (Ioi 0 ×ˢ univ)) :
    IsC12On (fun t x => w t (-x)) (Ioi 0 ×ˢ univ) := by
  obtain ⟨hd, hc, ht, hx, hxx⟩ := h
  have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1, -p.2)) (Ioi (0 : ℝ) ×ˢ univ) (Ioi 0 ×ˢ univ) :=
    fun p hp => ⟨hp.1, trivial⟩
  have hcont : Continuous fun p : ℝ × ℝ => (p.1, -p.2) := by fun_prop
  refine ⟨fun p hp => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (hd (p.1, -p.2) (hmaps hp)).1
  · exact ((hd (p.1, -p.2) (hmaps hp)).2.1).comp p.2 (differentiableAt_id.neg)
  · have e : (deriv fun y => w p.1 (-y)) = fun y => -deriv (w p.1) (-y) :=
      funext fun y => deriv_comp_neg (w p.1) y
    rw [e]
    exact (((hd (p.1, -p.2) (hmaps hp)).2.2).comp p.2 differentiableAt_id.neg).neg
  · exact hc.comp hcont.continuousOn hmaps
  · exact ht.comp hcont.continuousOn hmaps
  · have e : (fun p : ℝ × ℝ => deriv (fun y => w p.1 (-y)) p.2) =
        fun p => -(fun q : ℝ × ℝ => deriv (w q.1) q.2) (p.1, -p.2) :=
      funext fun p => deriv_comp_neg (w p.1) p.2
    rw [e]
    exact (hx.comp hcont.continuousOn hmaps).neg
  · have e : (fun p : ℝ × ℝ => deriv (deriv fun y => w p.1 (-y)) p.2) =
        fun p => (fun q : ℝ × ℝ => deriv (deriv (w q.1)) q.2) (p.1, -p.2) :=
      funext fun p => deriv_deriv_comp_neg (w p.1) p.2
    rw [e]
    exact hxx.comp hcont.continuousOn hmaps

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Reflection** `x ↦ −x` of a classical solution. -/
theorem lvClassical_reflect (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    IsLVClassicalSolution d r a b (fun x => u₀ (-x)) (fun x => v₀ (-x))
      (fun t x => u t (-x)) (fun t x => v t (-x)) := by
  obtain ⟨hcu, hcv, hu, hv, ⟨M, hM⟩, hinit, heq⟩ := hsol
  have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1, -p.2)) (Ici (0 : ℝ) ×ˢ univ) (Ici 0 ×ˢ univ) :=
    fun p hp => ⟨hp.1, trivial⟩
  have hcont : Continuous fun p : ℝ × ℝ => (p.1, -p.2) := by fun_prop
  refine ⟨hcu.comp hcont.continuousOn hmaps, hcv.comp hcont.continuousOn hmaps,
    isC12On_reflect hu, isC12On_reflect hv, ⟨M, fun t ht x => hM t ht (-x)⟩,
    fun x => hinit (-x), fun t ht x => ?_⟩
  obtain ⟨h1, h2⟩ := heq t ht (-x)
  rw [deriv_deriv_comp_neg (u t) x, deriv_deriv_comp_neg (v t) x]
  exact ⟨h1, h2⟩

end GirardinLam.Internal

end
