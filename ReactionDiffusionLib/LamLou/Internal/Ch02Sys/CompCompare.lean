/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompSrc
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.Compare
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysMax

/-!
# Comparison, Lipschitz dependence and uniqueness for the competition system (internal)

Lam–Lou §2.3, system (2.35). For solutions in the source class (`IsCompSol`)
on `[s, t]`, with `|m|, |u_k|, |u'_k| ≤ B` on `Ω × (s, t)`:

* `IsCompSol.nonneg`: `u_k(·, s) ≥ 0` ⇒ `u_k ≥ 0` (the source is `κ u_k`,
  `κ = σ_k (m − u_0 − u_1)`);
* `IsCompSol.le_bound`: `u ≥ 0`, `m ≤ R`, `u_k(·, s) ≤ R` ⇒ `u_k ≤ R`
  (`F = κ (u_k − R) + σ_k R (m − u_{1−k} − R)`, `κ = σ_k (m − u_0 − u_1 − R)`);
* `IsCompSol.compete` (**competitive comparison**): if `u'_0 ≥ 0`, `u_1 ≥ 0`, `u'_0 ≤ u_0` and
  `u_1 ≤ u'_1` at time `s`, then also on `Ω̄ × [s, t]`;
* `IsCompSol.abs_sub_le` (**Lipschitz dependence**): for nonnegative solutions,
  `|u_k(·, s) − u'_k(·, s)| ≤ A` ⇒ `|u_k − u'_k| ≤ A e^{2 M (t' − s)}`,
  `M = (|σ_0| + |σ_1|) 4 B`; in particular uniqueness (`IsCompSol.eqOn`).

The pair `w = (u_0 − u'_0, u'_1 − u_1)` solves the linear cooperative system (`Ch03Per.IsSysSol`)
with the bounded coefficient matrix `compMat` (off-diagonal entries `σ_0 u'_0 ≥ 0`,
`σ_1 u_1 ≥ 0`; no measurability is needed), so `IsSysSol.nonneg` and `IsSysSol.abs_le_exp`
(weak maximum principle for cooperative systems, `wmp_system`) apply.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.compMat`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsCompSol.diff_isSysSol`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsCompSol.compete`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsCompSol.abs_sub_le`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys

open MeasureTheory Set Filter
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {σ : Fin 2 → ℝ}
  {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {s t lam Λ : ℝ}

/-- The coefficient matrix of the system for `(u_0 − u'_0, u'_1 − u_1)`. -/
def compMat (σ : Fin 2 → ℝ) (m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (u u' : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (X : EuclideanSpace ℝ (Fin N) × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![σ 0 * (m X - u 0 X - u 1 X - u' 0 X), σ 0 * u' 0 X;
    σ 1 * u 1 X, σ 1 * (m X - u' 0 X - u' 1 X - u 1 X)]

/-- The competitive difference `(u_0 − u'_0, u'_1 − u_1)`. -/
def compDiff (u u' : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
  ![fun X => u 0 X - u' 0 X, fun X => u' 1 X - u 1 X]

namespace IsCompSol

/-- **The competitive difference solves a cooperative linear system.** -/
theorem diff_isSysSol {u u' : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsCompSol Ω a b p p0 σ m s t u) (hu' : IsCompSol Ω a b p p0 σ m s t u') :
    IsSysSol Ω a b p p0 (compMat σ m u u') s t (compDiff u u') := by
  intro k
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · refine ((hu 0).sub (hu' 0)).congr_src fun X _ => ?_
    simp only [compSrc, compMat, compDiff, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    ring
  · refine ((hu' 1).sub (hu 1)).congr_src fun X _ => ?_
    simp only [compSrc, compMat, compDiff, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    ring

/-- Bound of the coefficient matrix. -/
theorem abs_compMat_le {u u' : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {X : EuclideanSpace ℝ (Fin N) × ℝ} {B : ℝ} (hm : |m X| ≤ B) (hu : ∀ k, |u k X| ≤ B)
    (hu' : ∀ k, |u' k X| ≤ B) (k l : Fin 2) :
    |compMat σ m u u' X k l| ≤ (|σ 0| + |σ 1|) * (4 * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hm
  have h4 : ∀ x y z w : ℝ, |x| ≤ B → |y| ≤ B → |z| ≤ B → |w| ≤ B → |x - y - z - w| ≤ 4 * B := by
    intro x y z w hx hy hz hw
    rw [abs_le] at hx hy hz hw ⊢
    constructor <;> linarith
  have h1 : ∀ x : ℝ, |x| ≤ B → |x| ≤ 4 * B := fun x hx => by linarith
  have hσ0 := abs_nonneg (σ 0)
  have hσ1 := abs_nonneg (σ 1)
  have key : ∀ (j : Fin 2) (x : ℝ), |x| ≤ 4 * B → |σ j * x| ≤ (|σ 0| + |σ 1|) * (4 * B) := by
    intro j x hx
    rw [abs_mul]
    have hσj : |σ j| ≤ |σ 0| + |σ 1| := by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · linarith
      · linarith
    exact mul_le_mul hσj hx (abs_nonneg _) (by positivity)
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  all_goals obtain rfl | rfl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
  all_goals simp only [compMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  · exact key 0 _ (h4 _ _ _ _ hm (hu 0) (hu 1) (hu' 0))
  · exact key 0 _ (h1 _ (hu' 0))
  · exact key 1 _ (h1 _ (hu 1))
  · exact key 1 _ (h4 _ _ _ _ hm (hu' 0) (hu' 1) (hu 1))

/-- **Competitive comparison.** See the module docstring. -/
theorem compete (hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k))
    {u u' : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsCompSol Ω a b p p0 σ m s t u) (hu' : IsCompSol Ω a b p p0 σ m s t u')
    (hσ : ∀ k, 0 ≤ σ k) {B : ℝ} (hB : ∀ X ∈ Ω ×ˢ Ioo s t,
      |m X| ≤ B ∧ (∀ k, |u k X| ≤ B) ∧ ∀ k, |u' k X| ≤ B)
    (hpos : ∀ X ∈ Ω ×ˢ Ioo s t, 0 ≤ u' 0 X ∧ 0 ≤ u 1 X)
    (h0 : ∀ x ∈ closure Ω, u' 0 (x, s) ≤ u 0 (x, s) ∧ u 1 (x, s) ≤ u' 1 (x, s)) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, u' 0 (x, t') ≤ u 0 (x, t') ∧ u 1 (x, t') ≤ u' 1 (x, t') := by
  have hsys := diff_isSysSol hu hu'
  have hM : 0 ≤ (|σ 0| + |σ 1|) * (4 * |B|) := by positivity
  have hCb : ∀ X ∈ Ω ×ˢ Ioo s t, ∀ k l,
      |compMat σ m u u' X k l| ≤ (|σ 0| + |σ 1|) * (4 * |B|) := by
    intro X hX k l
    obtain ⟨h1, h2, h3⟩ := hB X hX
    exact abs_compMat_le (h1.trans (le_abs_self B)) (fun k => (h2 k).trans (le_abs_self B))
      (fun k => (h3 k).trans (le_abs_self B)) k l
  have hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioo s t, 0 ≤ compMat σ m u u' X k l := by
    intro k l hkl X hX
    obtain ⟨h1, h2⟩ := hpos X hX
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    all_goals obtain rfl | rfl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
    all_goals simp only [ne_eq, not_true_eq_false] at hkl
    all_goals simp only [compMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    · exact mul_nonneg (hσ 0) h1
    · exact mul_nonneg (hσ 1) h2
  have hw := IsSysSol.nonneg hH hsys hM hCb hcoop (fun k x hx => by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · simp only [compDiff, Matrix.cons_val_zero]; linarith [(h0 x hx).1]
    · simp only [compDiff, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [(h0 x hx).2])
  intro x hx t' ht'
  have hw0 := hw 0 x hx t' ht'
  have hw1 := hw 1 x hx t' ht'
  simp only [compDiff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hw0 hw1
  exact ⟨by linarith, by linarith⟩

/-- **Lipschitz dependence on the data.** See the module docstring. -/
theorem abs_sub_le (hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k))
    {u u' : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsCompSol Ω a b p p0 σ m s t u) (hu' : IsCompSol Ω a b p p0 σ m s t u')
    (hσ : ∀ k, 0 ≤ σ k) {B : ℝ} (hB : ∀ X ∈ Ω ×ˢ Ioo s t,
      |m X| ≤ B ∧ (∀ k, |u k X| ≤ B) ∧ ∀ k, |u' k X| ≤ B)
    (hpos : ∀ X ∈ Ω ×ˢ Ioo s t, ∀ k, 0 ≤ u k X ∧ 0 ≤ u' k X) {A : ℝ} (hA : 0 ≤ A)
    (h0 : ∀ k, ∀ x ∈ closure Ω, |u k (x, s) - u' k (x, s)| ≤ A) :
    ∀ k, ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t,
      |u k (x, t') - u' k (x, t')| ≤
        A * Real.exp (2 * ((|σ 0| + |σ 1|) * (4 * |B|)) * (t' - s)) := by
  have hsys := diff_isSysSol hu hu'
  have hM : 0 ≤ (|σ 0| + |σ 1|) * (4 * |B|) := by positivity
  have hCb : ∀ X ∈ Ω ×ˢ Ioo s t, ∀ k l,
      |compMat σ m u u' X k l| ≤ (|σ 0| + |σ 1|) * (4 * |B|) := by
    intro X hX k l
    obtain ⟨h1, h2, h3⟩ := hB X hX
    exact abs_compMat_le (h1.trans (le_abs_self B)) (fun k => (h2 k).trans (le_abs_self B))
      (fun k => (h3 k).trans (le_abs_self B)) k l
  have hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioo s t, 0 ≤ compMat σ m u u' X k l := by
    intro k l hkl X hX
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    all_goals obtain rfl | rfl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
    all_goals simp only [ne_eq, not_true_eq_false] at hkl
    all_goals simp only [compMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    · exact mul_nonneg (hσ 0) (hpos X hX 0).2
    · exact mul_nonneg (hσ 1) (hpos X hX 1).1
  have hw := IsSysSol.abs_le_exp hH hsys hM hA hCb hcoop (fun k x hx => by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · simp only [compDiff, Matrix.cons_val_zero]; exact h0 0 x hx
    · simp only [compDiff, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [abs_sub_comm]; exact h0 1 x hx)
  intro k x hx t' ht'
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · have := hw 0 x hx t' ht'
    simp only [compDiff, Matrix.cons_val_zero, Nat.cast_ofNat] at this
    exact this
  · have := hw 1 x hx t' ht'
    simp only [compDiff, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_ofNat] at this
    rw [abs_sub_comm]; exact this

/-- **Uniqueness** for nonnegative bounded solutions with the same data. -/
theorem eqOn (hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k))
    {u u' : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsCompSol Ω a b p p0 σ m s t u) (hu' : IsCompSol Ω a b p p0 σ m s t u')
    (hσ : ∀ k, 0 ≤ σ k) {B : ℝ} (hB : ∀ X ∈ Ω ×ˢ Ioo s t,
      |m X| ≤ B ∧ (∀ k, |u k X| ≤ B) ∧ ∀ k, |u' k X| ≤ B)
    (hpos : ∀ X ∈ Ω ×ˢ Ioo s t, ∀ k, 0 ≤ u k X ∧ 0 ≤ u' k X)
    (h0 : ∀ k, ∀ x ∈ closure Ω, u k (x, s) = u' k (x, s)) :
    ∀ k, ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, u k (x, t') = u' k (x, t') := by
  intro k x hx t' ht'
  have h := abs_sub_le hH hu hu' hσ hB hpos le_rfl (fun l y hy => by simp [h0 l y hy]) k x hx
    t' ht'
  rw [zero_mul] at h
  linarith [abs_nonneg (u k (x, t') - u' k (x, t')), abs_le.1 h]

/-- **Positivity**: nonnegative data give nonnegative solutions. -/
theorem nonneg (hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k))
    {u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsCompSol Ω a b p p0 σ m s t u)
    {B : ℝ} (hB : ∀ X ∈ Ω ×ˢ Ioo s t, |m X| ≤ B ∧ ∀ k, |u k X| ≤ B)
    (h0 : ∀ k, ∀ x ∈ closure Ω, 0 ≤ u k (x, s)) :
    ∀ k, ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, 0 ≤ u k (x, t') := by
  intro k
  refine IsSrcSol.ge_of_lin (hH k) (hu k) (κ := fun X => σ k * (m X - u 0 X - u 1 X))
    (M := |σ k| * (3 * |B|)) (fun X hX => ?_) (fun X _ => ?_) le_rfl (h0 k)
  · obtain ⟨h1, h2⟩ := hB X hX
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := h2 0
    have := h2 1
    have hB' := le_abs_self B
    rw [abs_le] at *
    constructor <;> linarith
  · simp only [compSrc]
    linarith

/-- **Upper bound** `u_k ≤ R` for nonnegative solutions with `m ≤ R`. -/
theorem le_bound (hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k))
    {u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsCompSol Ω a b p p0 σ m s t u)
    (hσ : ∀ k, 0 ≤ σ k) {B R : ℝ} (hR : 0 ≤ R)
    (hB : ∀ X ∈ Ω ×ˢ Ioo s t, |m X| ≤ B ∧ ∀ k, |u k X| ≤ B)
    (hpos : ∀ X ∈ Ω ×ˢ Ioo s t, ∀ k, 0 ≤ u k X) (hmR : ∀ X ∈ Ω ×ˢ Ioo s t, m X ≤ R)
    (h0 : ∀ k, ∀ x ∈ closure Ω, u k (x, s) ≤ R) :
    ∀ k, ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, u k (x, t') ≤ R := by
  intro k
  refine IsSrcSol.le_of_lin (hH k) (hu k) (κ := fun X => σ k * (m X - u 0 X - u 1 X - R))
    (M := |σ k| * (3 * |B| + |R|)) (fun X hX => ?_) (fun X hX => ?_) hR (h0 k)
  · obtain ⟨h1, h2⟩ := hB X hX
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := h2 0
    have := h2 1
    have hB' := le_abs_self B
    have hR' := le_abs_self R
    rw [abs_le] at *
    constructor <;> linarith
  · have h0' := hpos X hX 0
    have h1' := hpos X hX 1
    have hm := hmR X hX
    have hσk := hσ k
    simp only [compSrc]
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · have : σ 0 * R * (m X - u 1 X - R) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hσk hR) (by linarith)
      nlinarith
    · have : σ 1 * R * (m X - u 0 X - R) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hσk hR) (by linarith)
      nlinarith

end IsCompSol

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys

end
