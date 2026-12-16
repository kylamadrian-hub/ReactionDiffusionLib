/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sup and Hölder bounds of sums and products

`BH α s f B H`: `|f| ≤ B` and `|f x - f y| ≤ H |x - y|^α` on `s`. The bounds of sums, products
and Lipschitz functions are those of GT (4.7) (p. 53).

## Main definitions

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.BH`
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X] {α : ℝ≥0} {s : Set X}

/-- Sup bound `B` and Hölder bound `H` on `s`. -/
@[expose] def BH (α : ℝ≥0) (s : Set X) (f : X → ℝ) (B H : ℝ) : Prop :=
  (∀ x ∈ s, |f x| ≤ B) ∧ ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ H * dist x y ^ (α : ℝ)

namespace BH

variable {f g : X → ℝ} {B H B' H' : ℝ}

theorem mono (h : BH α s f B H) (hB : B ≤ B') (hH : H ≤ H') : BH α s f B' H' :=
  ⟨fun x hx ↦ (h.1 x hx).trans hB, fun x hx y hy ↦
    (h.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hH (by positivity))⟩

theorem congr (h : BH α s f B H) (he : ∀ x ∈ s, f x = g x) : BH α s g B H :=
  ⟨fun x hx ↦ by rw [← he x hx]; exact h.1 x hx, fun x hx y hy ↦ by
    rw [← he x hx, ← he y hy]; exact h.2 x hx y hy⟩

theorem const (c : ℝ) : BH α s (fun _ ↦ c) |c| 0 :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ ↦ by simp⟩

theorem add (hf : BH α s f B H) (hg : BH α s g B' H') :
    BH α s (fun x ↦ f x + g x) (B + B') (H + H') :=
  ⟨fun x hx ↦ (abs_add_le _ _).trans (add_le_add (hf.1 x hx) (hg.1 x hx)), fun x hx y hy ↦ by
    have := abs_add_le (f x - f y) (g x - g y)
    have h1 := hf.2 x hx y hy
    have h2 := hg.2 x hx y hy
    calc |f x + g x - (f y + g y)| = |(f x - f y) + (g x - g y)| := by ring_nf
      _ ≤ (H + H') * dist x y ^ (α : ℝ) := by linarith⟩

theorem neg (hf : BH α s f B H) : BH α s (fun x ↦ -f x) B H :=
  ⟨fun x hx ↦ by rw [abs_neg]; exact hf.1 x hx, fun x hx y hy ↦ by
    rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]; exact hf.2 x hx y hy⟩

theorem sub (hf : BH α s f B H) (hg : BH α s g B' H') :
    BH α s (fun x ↦ f x - g x) (B + B') (H + H') :=
  (hf.add hg.neg).congr fun _ _ ↦ by ring

theorem mul (hf : BH α s f B H) (hg : BH α s g B' H') (hB : 0 ≤ B) :
    BH α s (fun x ↦ f x * g x) (B * B') (H * B' + B * H') := by
  refine ⟨fun x hx ↦ by
    rw [abs_mul]; exact mul_le_mul (hf.1 x hx) (hg.1 x hx) (abs_nonneg _) hB, fun x hx y hy ↦ ?_⟩
  have e : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
  rw [e]
  have h1 : |(f x - f y) * g x| ≤ H * dist x y ^ (α : ℝ) * B' := by
    rw [abs_mul]; exact mul_le_mul (hf.2 x hx y hy) (hg.1 x hx) (abs_nonneg _) (by
      have := hf.2 x hx y hy; have := abs_nonneg (f x - f y); linarith)
  have h2 : |f y * (g x - g y)| ≤ B * (H' * dist x y ^ (α : ℝ)) := by
    rw [abs_mul]; exact mul_le_mul (hf.1 y hy) (hg.2 x hx y hy) (abs_nonneg _) hB
  calc _ ≤ |(f x - f y) * g x| + |f y * (g x - g y)| := abs_add_le _ _
    _ ≤ _ := by nlinarith

theorem const_mul (hf : BH α s f B H) (c : ℝ) :
    BH α s (fun x ↦ c * f x) (|c| * B) (|c| * H) :=
  ⟨fun x hx ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf.1 x hx) (abs_nonneg _),
    fun x hx y hy ↦ by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf.2 x hx y hy) (abs_nonneg _)⟩

theorem sum {ι : Type*} (t : Finset ι) {F : ι → X → ℝ} {Bs Hs : ι → ℝ}
    (h : ∀ i ∈ t, BH α s (F i) (Bs i) (Hs i)) :
    BH α s (fun x ↦ ∑ i ∈ t, F i x) (∑ i ∈ t, Bs i) (∑ i ∈ t, Hs i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- A Lipschitz function on a set of diameter `≤ D` is `α`-Hölder (`α ≤ 1`). -/
theorem of_lip {L D : ℝ} (hα : (α : ℝ) ≤ 1) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hB : ∀ x ∈ s, |f x| ≤ B) (hlip : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ L * dist x y)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    BH α s f B (L * D ^ (1 - (α : ℝ))) := by
  refine ⟨hB, fun x hx y hy ↦ (hlip x hx y hy).trans ?_⟩
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    have : (0 : ℝ) ≤ D ^ (1 - (α : ℝ)) := Real.rpow_nonneg hD _
    have := Real.rpow_nonneg (le_refl (0 : ℝ)) (α : ℝ)
    positivity
  have e : dist x y = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
    rw [← Real.rpow_add hpos]; simp
  conv_lhs => rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hL) ?_
  · exact Real.rpow_le_rpow dist_nonneg (hdiam x hx y hy) (by linarith)
  · exact Real.rpow_nonneg dist_nonneg _

end BH

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
