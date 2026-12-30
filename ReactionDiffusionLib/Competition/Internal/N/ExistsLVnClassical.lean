/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVnClassicalSolution
public import ReactionDiffusionLib.Competition.Internal.N.MildN
public import ReactionDiffusionLib.Competition.Internal.N.SystemN
public import ReactionDiffusionLib.Competition.Internal.Cauchy.InitialTrace
public import ReactionDiffusionLib.Competition.Internal.Regularity.ClassicalOfC21

/-!
# Existence of bounded classical solutions of the `n`-species competition system on `ℝ`

For `dᵢ > 0`, `rᵢ ≥ 0`, `Aᵢⱼ ≥ 0`, `Aᵢᵢ > 0` and continuous data in a box `∏ᵢ [0, Rᵢ]` with
`1 ≤ Aᵢᵢ Rᵢ`, the system `∂ₜuᵢ − dᵢ∂ₓₓuᵢ = rᵢuᵢ(1 − Σⱼ Aᵢⱼuⱼ)` has a bounded classical solution
in the sense of the definition `ReactionDiffusionLib.Competition.IsLVnClassicalSolution`,
with values in the same box.

* `exists_lvnClassical`: the mild solution of `exists_isLVnMild` is of class `C^{2,1}` for `t > 0`
  (`lvn_classical`), is continuous up to `t = 0` (`Cauchy.continuousOn_initialExtend`), and
  extended by the data for `t ≤ 0` it is a classical solution; it agrees for `t > 0` with a
  solution in the class `IsLVnMild`;
* `exists_isLVnClassicalSolution`: the smallest box, `Rᵢ = 1/Aᵢᵢ` (the unit box when `Aᵢᵢ = 1`).
-/

public section

open ReactionDiffusionLib.Cauchy ReactionDiffusionLib.Comparison ReactionDiffusionLib.Competition

namespace ReactionDiffusionLib.Competition.Internal.N

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Competition.Internal.Cauchy
  ReactionDiffusionLib.Competition.Internal.Regularity

variable {n : ℕ}

/-- **Existence of a bounded classical solution** of the `n`-species competition system for
continuous data with values in a box `∏ᵢ [0, Rᵢ]`, `1 ≤ Aᵢᵢ Rᵢ`: the solution takes values in the
same box and agrees for `t > 0` with a mild solution. -/
theorem exists_lvnClassical {d r R : Fin n → ℝ} {A : Fin n → Fin n → ℝ} {u₀ : Fin n → ℝ → ℝ}
    (hd : ∀ i, 0 < d i) (hr : ∀ i, 0 ≤ r i) (hA : ∀ i j, 0 ≤ A i j) (hAii : ∀ i, 0 < A i i)
    (hR1 : ∀ i, 1 ≤ A i i * R i) (hu₀ : ∀ i, Continuous (u₀ i))
    (hu₀I : ∀ i x, u₀ i x ∈ Icc 0 (R i)) :
    ∃ u : Fin n → ℝ → ℝ → ℝ, Competition.IsLVnClassicalSolution d r A u₀ u ∧
      (∀ i t, 0 ≤ t → ∀ x, u i t x ∈ Icc 0 (R i)) ∧
      ∃ U : Fin n → ℝ × ℝ → ℝ, IsLVnMild d r A u₀ U ∧
        ∀ i t, 0 < t → ∀ x, u i t x = U i (t, x) := by
  obtain ⟨U, hsol, hUR⟩ := exists_isLVnMild (r := r) hd hr hA hAii hR1
    (fun i => (hu₀ i).measurable) (fun i x => (hu₀I i x).1) (fun i x => (hu₀I i x).2)
  have hU0 : ∀ i t x, 0 < t → 0 ≤ U i (t, x) := fun i => (hsol i).2.1
  have hR : ∀ i, 0 ≤ R i := fun i => (hu₀I i 0).1.trans (hu₀I i 0).2
  have hu₀a : ∀ i x, |u₀ i x| ≤ ∑ j, R j := fun i x => by
    rw [abs_of_nonneg (hu₀I i x).1]
    exact (hu₀I i x).2.trans (Finset.single_le_sum (f := R) (fun j _ => hR j) (Finset.mem_univ i))
  have hreg := lvn_classical hd hsol (fun i => (hu₀ i).measurable) hu₀a
  choose hcU ut ux uxx hC heq using hreg
  have hF : ∀ i t z, 0 < t → |(fun q : ℝ × ℝ => r i * U i q * (1 - ∑ j, A i j * U j q)) (t, z)| ≤
      r i * R i * lvnG R A i := by
    intro i t z ht
    have hG := lvn_one_sub_abs_le (R := R) hA i (c := fun j => U j (t, z))
      (fun j => hU0 j t z ht) (fun j => hUR j t z ht)
    simp only
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hr i) (hU0 i t z ht))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hUR i t z ht) (hr i)) hG (abs_nonneg _)
      (mul_nonneg (hr i) (hR i))
  have hcu := fun i => continuousOn_initialExtend (hd i)
    (F := fun q => r i * U i q * (1 - ∑ j, A i j * U j q)) (hu₀ i) (hu₀a i) (hF i) (hcU i)
    (hsol i).2.2.2
  have huU : ∀ i t, 0 < t → ∀ x, (if t ≤ 0 then u₀ i x else U i (t, x)) = U i (t, x) :=
    fun i t ht x => by simp only [not_le.2 ht, ↓reduceIte]
  have hu0 : ∀ i x, (if (0 : ℝ) ≤ 0 then u₀ i x else U i (0, x)) = u₀ i x := fun i x => by
    simp only [le_refl, ↓reduceIte]
  have hC12 := fun i => isC12On_of_hasC21 (W := fun t x => if t ≤ 0 then u₀ i x else U i (t, x))
    (hC i) (hcU i) (huU i)
  have hrange : ∀ i t, 0 ≤ t → ∀ x,
      (if t ≤ 0 then u₀ i x else U i (t, x)) ∈ Icc 0 (R i) := by
    intro i t ht x
    rcases ht.eq_or_lt with rfl | ht
    · rw [hu0]; exact hu₀I i x
    · rw [huU i t ht]; exact ⟨hU0 i t x ht, hUR i t x ht⟩
  refine ⟨fun i t x => if t ≤ 0 then u₀ i x else U i (t, x), fun i => ⟨hcu i, (hC12 i).1,
    ⟨R i, fun t ht x => ?_⟩, hu0 i, fun t ht x => ?_⟩, hrange, U, hsol, huU⟩
  · rw [abs_of_nonneg (hrange i t ht x).1]; exact (hrange i t ht x).2
  · simp only
    rw [((hC12 i).2 t ht x).1, ((hC12 i).2 t ht x).2, heq i (t, x) ht]
    simp only [huU _ t ht]
    ring

/-- **Existence for the `n`-species competition system** with `dᵢ > 0`, `rᵢ ≥ 0`, `Aᵢⱼ ≥ 0`,
`Aᵢᵢ > 0` and continuous data with values in `[0, 1/Aᵢᵢ]`: a bounded classical solution exists,
and it takes values in `[0, 1/Aᵢᵢ]`. -/
theorem exists_isLVnClassicalSolution {d r : Fin n → ℝ} {A : Fin n → Fin n → ℝ}
    {u₀ : Fin n → ℝ → ℝ} (hd : ∀ i, 0 < d i) (hr : ∀ i, 0 ≤ r i) (hA : ∀ i j, 0 ≤ A i j)
    (hAii : ∀ i, 0 < A i i) (hu₀ : ∀ i, Continuous (u₀ i))
    (hu₀I : ∀ i x, u₀ i x ∈ Set.Icc (0 : ℝ) (A i i)⁻¹) :
    ∃ u : Fin n → ℝ → ℝ → ℝ, Competition.IsLVnClassicalSolution d r A u₀ u ∧
      ∀ i t, 0 ≤ t → ∀ x, u i t x ∈ Set.Icc (0 : ℝ) (A i i)⁻¹ := by
  obtain ⟨u, hsol, hrange, -⟩ := exists_lvnClassical (R := fun i => (A i i)⁻¹) hd hr hA hAii
    (fun i => (mul_inv_cancel₀ (hAii i).ne').ge) hu₀ hu₀I
  exact ⟨u, hsol, hrange⟩

end ReactionDiffusionLib.Competition.Internal.N

end
