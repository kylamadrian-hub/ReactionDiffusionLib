/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib

/-!
# Existence between an ordered sub- and supersolution: the abstract monotone scheme

Setting: real functions on an arbitrary type `α` (the domain: an interval, a half-line, a
domain of `ℝⁿ`, …), ordered pointwise, and a map `T` on such functions (in applications, the
solution operator of a linear problem `(−L + K) w = f(·, u) + K u` with the boundary conditions
built in, so that the fixed points of `T` are the solutions of `−L u = f(·, u)`).

`MonotoneScheme P T lo hi` collects what the method needs:
* `lo ≤ hi`, `lo ≤ T lo` ("`lo` is a subsolution") and `T hi ≤ hi` ("`hi` is a supersolution");
* `T` is order preserving between `lo` and `hi`;
* `T` commutes with pointwise limits of monotone sequences between `lo` and `hi`;
* a class `P` of admissible functions (for instance measurable functions) that contains `lo`
  and `hi` and is stable under `T` and under pointwise limits of sequences. Monotonicity and the
  limit property are only required on `P`.

Results: `MonotoneScheme.exists_minimal` and `MonotoneScheme.exists_maximal`, the minimal and
the maximal fixed point of `T` between `lo` and `hi`, as limits of `Tⁿ lo` and `Tⁿ hi`.
No compactness and no topological degree is used.
-/

public section
namespace ReactionDiffusionLib.ODE.SubSuper

open Filter Topology Set

/-- The hypotheses of the monotone iteration method for `T` between `lo` and `hi`, with
admissible class `P`. See the file header. -/
structure MonotoneScheme {α : Type*} (P : (α → ℝ) → Prop) (T : (α → ℝ) → (α → ℝ))
    (lo hi : α → ℝ) : Prop where
  /-- The barriers are ordered. -/
  le : lo ≤ hi
  /-- `lo` is admissible. -/
  adm_lo : P lo
  /-- `hi` is admissible. -/
  adm_hi : P hi
  /-- `T` preserves admissibility between the barriers. -/
  adm_map : ∀ u, P u → lo ≤ u → u ≤ hi → P (T u)
  /-- Admissibility passes to pointwise limits of sequences. -/
  adm_lim : ∀ (u : ℕ → α → ℝ) (v : α → ℝ), (∀ n, P (u n)) →
    (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) → P v
  /-- `T` is order preserving between the barriers. -/
  mono : ∀ u v, P u → P v → lo ≤ u → u ≤ v → v ≤ hi → T u ≤ T v
  /-- `lo` is a subsolution: `lo ≤ T lo`. -/
  sub : lo ≤ T lo
  /-- `hi` is a supersolution: `T hi ≤ hi`. -/
  super : T hi ≤ hi
  /-- `T` commutes with pointwise limits of monotone sequences between the barriers. -/
  lim : ∀ (u : ℕ → α → ℝ) (v : α → ℝ), (∀ n, P (u n)) → (∀ n, lo ≤ u n ∧ u n ≤ hi) →
    (Monotone u ∨ Antitone u) → (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) →
    ∀ x, Tendsto (fun n => T (u n) x) atTop (𝓝 (T v x))

namespace MonotoneScheme

variable {α : Type*} {P : (α → ℝ) → Prop} {T : (α → ℝ) → (α → ℝ)} {lo hi : α → ℝ}

/-- `T` maps the order interval `[lo, hi]` (admissible functions) into itself. -/
lemma map_mem (h : MonotoneScheme P T lo hi) {u : α → ℝ} (hP : P u) (h1 : lo ≤ u)
    (h2 : u ≤ hi) : lo ≤ T u ∧ T u ≤ hi :=
  ⟨h.sub.trans (h.mono lo u h.adm_lo hP le_rfl h1 h2),
    (h.mono u hi hP h.adm_hi h1 h2 le_rfl).trans h.super⟩

/-- The iterates `Tⁿ w` of an admissible `w` between the barriers stay admissible and between
the barriers. -/
lemma iterate_mem (h : MonotoneScheme P T lo hi) {w : α → ℝ} (hP : P w) (h1 : lo ≤ w)
    (h2 : w ≤ hi) (n : ℕ) : P (T^[n] w) ∧ lo ≤ T^[n] w ∧ T^[n] w ≤ hi := by
  induction n with
  | zero => exact ⟨hP, h1, h2⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨h.adm_map _ ih.1 ih.2.1 ih.2.2, h.map_mem ih.1 ih.2.1 ih.2.2⟩

/-- `Tⁿ lo` is nondecreasing in `n`. -/
lemma iterate_lo_monotone (h : MonotoneScheme P T lo hi) : Monotone (fun n => T^[n] lo) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => simpa using h.sub
  | succ n ih =>
    have a := h.iterate_mem h.adm_lo le_rfl h.le n
    have b := h.iterate_mem h.adm_lo le_rfl h.le (n + 1)
    change T^[n + 1] lo ≤ T^[n + 1 + 1] lo
    rw [Function.iterate_succ_apply' T (n + 1), Function.iterate_succ_apply' T n]
    rw [Function.iterate_succ_apply' T n] at ih b
    exact h.mono _ _ a.1 b.1 a.2.1 ih b.2.2

/-- `Tⁿ hi` is nonincreasing in `n`. -/
lemma iterate_hi_antitone (h : MonotoneScheme P T lo hi) : Antitone (fun n => T^[n] hi) := by
  refine antitone_nat_of_succ_le fun n => ?_
  induction n with
  | zero => simpa using h.super
  | succ n ih =>
    have a := h.iterate_mem h.adm_hi h.le le_rfl n
    have b := h.iterate_mem h.adm_hi h.le le_rfl (n + 1)
    change T^[n + 1 + 1] hi ≤ T^[n + 1] hi
    rw [Function.iterate_succ_apply' T (n + 1), Function.iterate_succ_apply' T n]
    rw [Function.iterate_succ_apply' T n] at ih b
    exact h.mono _ _ b.1 a.1 b.2.1 ih a.2.2

/-- **Minimal solution.** Under `MonotoneScheme P T lo hi`, the sequence `Tⁿ lo` converges
pointwise to a fixed point `u` of `T` with `lo ≤ u ≤ hi`, admissible, and below every admissible
fixed point between the barriers. -/
theorem exists_minimal (h : MonotoneScheme P T lo hi) :
    ∃ u : α → ℝ, T u = u ∧ P u ∧ lo ≤ u ∧ u ≤ hi ∧
      (∀ x, Tendsto (fun n => T^[n] lo x) atTop (𝓝 (u x))) ∧
      ∀ w, P w → T w = w → lo ≤ w → w ≤ hi → u ≤ w := by
  have hmem := fun n => h.iterate_mem h.adm_lo le_rfl h.le n
  have hmono := h.iterate_lo_monotone
  have hbdd : ∀ x, BddAbove (range fun n => T^[n] lo x) := fun x =>
    ⟨hi x, by rintro _ ⟨n, rfl⟩; exact (hmem n).2.2 x⟩
  set u : α → ℝ := fun x => ⨆ n, T^[n] lo x with hu
  have htend : ∀ x, Tendsto (fun n => T^[n] lo x) atTop (𝓝 (u x)) := fun x =>
    tendsto_atTop_ciSup (fun m n hmn => hmono hmn x) (hbdd x)
  have hPu : P u := h.adm_lim _ u (fun n => (hmem n).1) htend
  have hlo : lo ≤ u := fun x => (le_ciSup (hbdd x) 0 : T^[0] lo x ≤ u x)
  have hhi : u ≤ hi := fun x => ciSup_le fun n => (hmem n).2.2 x
  refine ⟨u, ?_, hPu, hlo, hhi, htend, ?_⟩
  · funext x
    have h1 : Tendsto (fun n => T (T^[n] lo) x) atTop (𝓝 (T u x)) :=
      h.lim _ u (fun n => (hmem n).1) (fun n => (hmem n).2) (Or.inl hmono) htend x
    have h2 : Tendsto (fun n => T (T^[n] lo) x) atTop (𝓝 (u x)) := by
      have := (htend x).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, Function.iterate_succ_apply']
    exact tendsto_nhds_unique h1 h2
  · intro w hPw hw h1 h2 x
    have hn : ∀ n, T^[n] lo ≤ w := by
      intro n
      induction n with
      | zero => exact h1
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (h.mono _ _ (hmem n).1 hPw (hmem n).2.1 ih h2).trans (le_of_eq hw)
    exact ciSup_le fun n => hn n x

/-- **Maximal solution.** Under `MonotoneScheme P T lo hi`, the sequence `Tⁿ hi` converges
pointwise to a fixed point `u` of `T` with `lo ≤ u ≤ hi`, admissible, and above every admissible
fixed point between the barriers. -/
theorem exists_maximal (h : MonotoneScheme P T lo hi) :
    ∃ u : α → ℝ, T u = u ∧ P u ∧ lo ≤ u ∧ u ≤ hi ∧
      (∀ x, Tendsto (fun n => T^[n] hi x) atTop (𝓝 (u x))) ∧
      ∀ w, P w → T w = w → lo ≤ w → w ≤ hi → w ≤ u := by
  have hmem := fun n => h.iterate_mem h.adm_hi h.le le_rfl n
  have hanti := h.iterate_hi_antitone
  have hbdd : ∀ x, BddBelow (range fun n => T^[n] hi x) := fun x =>
    ⟨lo x, by rintro _ ⟨n, rfl⟩; exact (hmem n).2.1 x⟩
  set u : α → ℝ := fun x => ⨅ n, T^[n] hi x with hu
  have htend : ∀ x, Tendsto (fun n => T^[n] hi x) atTop (𝓝 (u x)) := fun x =>
    tendsto_atTop_ciInf (fun m n hmn => hanti hmn x) (hbdd x)
  have hPu : P u := h.adm_lim _ u (fun n => (hmem n).1) htend
  have hhi : u ≤ hi := fun x => (ciInf_le (hbdd x) 0 : u x ≤ T^[0] hi x)
  have hlo : lo ≤ u := fun x => le_ciInf fun n => (hmem n).2.1 x
  refine ⟨u, ?_, hPu, hlo, hhi, htend, ?_⟩
  · funext x
    have h1 : Tendsto (fun n => T (T^[n] hi) x) atTop (𝓝 (T u x)) :=
      h.lim _ u (fun n => (hmem n).1) (fun n => (hmem n).2) (Or.inr hanti) htend x
    have h2 : Tendsto (fun n => T (T^[n] hi) x) atTop (𝓝 (u x)) := by
      have := (htend x).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, Function.iterate_succ_apply']
    exact tendsto_nhds_unique h1 h2
  · intro w hPw hw h1 h2 x
    have hn : ∀ n, w ≤ T^[n] hi := by
      intro n
      induction n with
      | zero => exact h2
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (le_of_eq hw.symm).trans (h.mono _ _ hPw (hmem n).1 h1 ih (hmem n).2.2)
    exact le_ciInf fun n => hn n x

end MonotoneScheme

end ReactionDiffusionLib.ODE.SubSuper
