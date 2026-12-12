/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.ClassicalUniformContinuity
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Limits on boxes

For sequences converging uniformly on every box `[−(j+1), j+1]²`:

* `continuous_of_box_limit`, `tendsto_of_box_limit`: the limit is continuous, and the sequence
  converges pointwise;
* `hasDerivAt_time_of_box_limit`, `hasDerivAt_space_of_box_limit`: derivatives pass to the
  limit;
* `isClassicalC12_of_box_limit`: if `u n` has `t`-derivative `ut n` and `x`-derivatives `ux n`,
  `uxx n`, all converging on boxes, the limit is `IsClassicalC12`, with the limits as its
  derivatives.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

theorem continuous_of_box_limit {u : ℕ → ℝ × ℝ → ℝ} {U : ℝ × ℝ → ℝ}
    (hc : ∀ n, Continuous (u n)) (h : ∀ j, TendstoUniformlyOn u U atTop (box j)) :
    Continuous U := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨j, hj⟩ := box_mem_nhds p
  exact ((h j).continuousOn (Eventually.of_forall (f := atTop) fun n =>
    (hc n).continuousOn).frequently).continuousAt hj

theorem tendsto_of_box_limit {u : ℕ → ℝ × ℝ → ℝ} {U : ℝ × ℝ → ℝ}
    (h : ∀ j, TendstoUniformlyOn u U atTop (box j)) (p : ℝ × ℝ) :
    Tendsto (fun n => u n p) atTop (𝓝 (U p)) := by
  obtain ⟨j, hj⟩ := box_mem_nhds p
  exact (h j).tendsto_at (mem_of_mem_nhds hj)

/-- A box containing `(t, y)` with an open interval of times and of positions around it. -/
theorem exists_box {t y : ℝ} : ∃ j : ℕ, |t| < (j : ℝ) + 1 ∧ |y| < (j : ℝ) + 1 := by
  obtain ⟨j, hj⟩ := exists_nat_gt (max (|t|) (|y|))
  exact ⟨j, by linarith [le_max_left (|t|) (|y|)], by linarith [le_max_right (|t|) (|y|)]⟩

theorem hasDerivAt_time_of_box_limit {u ut : ℕ → ℝ × ℝ → ℝ} {U Ut : ℝ × ℝ → ℝ}
    (hu : ∀ n t y, HasDerivAt (fun τ => u n (τ, y)) (ut n (t, y)) t)
    (h : ∀ j, TendstoUniformlyOn u U atTop (box j))
    (ht : ∀ j, TendstoUniformlyOn ut Ut atTop (box j)) (t y : ℝ) :
    HasDerivAt (fun τ => U (τ, y)) (Ut (t, y)) t := by
  obtain ⟨j, hjt, hjy⟩ := exists_box (t := t) (y := y)
  set S := Ioo (-((j : ℝ) + 1)) ((j : ℝ) + 1)
  have hS : ∀ τ ∈ S, (τ, y) ∈ box j := fun τ hτ =>
    ⟨⟨hτ.1.le, hτ.2.le⟩, ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩⟩
  have hu' : TendstoUniformlyOn (fun n τ => ut n (τ, y)) (fun τ => Ut (τ, y)) atTop S :=
    ((ht j).comp fun τ => (τ, y)).mono fun τ hτ => hS τ hτ
  refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hu'
    (Eventually.of_forall fun n τ _ => hu n τ y) (fun τ _ => tendsto_of_box_limit h (τ, y))
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

theorem hasDerivAt_space_of_box_limit {u ux : ℕ → ℝ × ℝ → ℝ} {U Ux : ℝ × ℝ → ℝ}
    (hu : ∀ n t y, HasDerivAt (fun z => u n (t, z)) (ux n (t, y)) y)
    (h : ∀ j, TendstoUniformlyOn u U atTop (box j))
    (hx : ∀ j, TendstoUniformlyOn ux Ux atTop (box j)) (t y : ℝ) :
    HasDerivAt (fun z => U (t, z)) (Ux (t, y)) y := by
  obtain ⟨j, hjt, hjy⟩ := exists_box (t := t) (y := y)
  set S := Ioo (-((j : ℝ) + 1)) ((j : ℝ) + 1)
  have hS : ∀ z ∈ S, (t, z) ∈ box j := fun z hz =>
    ⟨⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩, ⟨hz.1.le, hz.2.le⟩⟩
  have hu' : TendstoUniformlyOn (fun n z => ux n (t, z)) (fun z => Ux (t, z)) atTop S :=
    ((hx j).comp fun z => (t, z)).mono fun z hz => hS z hz
  refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hu'
    (Eventually.of_forall fun n z _ => hu n t z) (fun z _ => tendsto_of_box_limit h (t, z))
    ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩

/-- **The limit is classical.** -/
theorem isClassicalC12_of_box_limit {u ut ux uxx : ℕ → ℝ × ℝ → ℝ} {U Ut Ux Uxx : ℝ × ℝ → ℝ}
    (cu : ∀ n, Continuous (u n)) (cut : ∀ n, Continuous (ut n)) (cux : ∀ n, Continuous (ux n))
    (cuxx : ∀ n, Continuous (uxx n))
    (hut : ∀ n t y, HasDerivAt (fun τ => u n (τ, y)) (ut n (t, y)) t)
    (hux : ∀ n t y, HasDerivAt (fun z => u n (t, z)) (ux n (t, y)) y)
    (huxx : ∀ n t y, HasDerivAt (fun z => ux n (t, z)) (uxx n (t, y)) y)
    (h0 : ∀ j, TendstoUniformlyOn u U atTop (box j))
    (h1 : ∀ j, TendstoUniformlyOn ut Ut atTop (box j))
    (h2 : ∀ j, TendstoUniformlyOn ux Ux atTop (box j))
    (h3 : ∀ j, TendstoUniformlyOn uxx Uxx atTop (box j)) :
    IsClassicalC12 U ∧ (∀ t y, deriv (fun s => U (s, y)) t = Ut (t, y)) ∧
      (∀ t y, deriv (fun z => U (t, z)) y = Ux (t, y)) ∧
      (∀ t y, deriv (deriv fun z => U (t, z)) y = Uxx (t, y)) := by
  have dt := hasDerivAt_time_of_box_limit hut h0 h1
  have dx := hasDerivAt_space_of_box_limit hux h0 h2
  have dxx := hasDerivAt_space_of_box_limit huxx h2 h3
  have ex : ∀ t, deriv (fun z => U (t, z)) = fun z => Ux (t, z) := fun t =>
    funext fun z => (dx t z).deriv
  have et : ∀ t y, deriv (fun s => U (s, y)) t = Ut (t, y) := fun t y => (dt t y).deriv
  have exx : ∀ t y, deriv (deriv fun z => U (t, z)) y = Uxx (t, y) := fun t y => by
    rw [ex t]; exact (dxx t y).deriv
  have cU := continuous_of_box_limit cu h0
  have cUt := continuous_of_box_limit cut h1
  have cUx := continuous_of_box_limit cux h2
  have cUxx := continuous_of_box_limit cuxx h3
  refine ⟨⟨cU, fun t y => (dt t y).differentiableAt, fun t y => (dx t y).differentiableAt,
    fun t y => ?_, ?_, ?_, ?_⟩, et, fun t y => (dx t y).deriv, exx⟩
  · rw [ex t]; exact (dxx t y).differentiableAt
  · exact cUt.congr fun p => (et p.1 p.2).symm
  · exact cUx.congr fun p => ((dx p.1 p.2).deriv).symm
  · exact cUxx.congr fun p => (exx p.1 p.2).symm

end ReactionDiffusionLib.Heat
