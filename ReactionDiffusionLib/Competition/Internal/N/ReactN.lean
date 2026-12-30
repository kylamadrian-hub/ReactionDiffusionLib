/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Regularity.React
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The reaction terms of the `n`-species system on slabs

The reaction of the `i`-th equation is `ρ P (1 + Σⱼ aⱼ Vⱼ)` (`P` the own component, `V` the vector
of all components, `ρ = rᵢ`, `aⱼ = −Aᵢⱼ`). With the cut-off to `t > 0`,

    lvnSrc ρ a P V = 1_{t > 0} · ρ P (1 + Σⱼ aⱼ Vⱼ),
    lvnSrcX ρ a P V Px Vx = ρ Px (1 + Σⱼ aⱼ Vⱼ) + ρ P Σⱼ aⱼ Vxⱼ.

On a slab `I × ℝ` with `I ⊆ (0, ∞)`:
* `slabLip_lvnSrc`: `lvnSrc` is Lipschitz in `x` if `P`, `Vⱼ` are bounded and Lipschitz;
* `hasDerivAt_lvnSrc`: its `x`-derivative is `lvnSrcX`;
* `slabLip_lvnSrcX`, `continuousOn_lvnSrcX`, `continuousOn_lvnSrc`.
`slabLip_sum`, `slabBdd_sum` extend the slab algebra to finite sums.
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.N

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Competition.Internal.Regularity

/-! ### Finite sums -/

theorem slabLip_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × ℝ → ℝ} {I : Set ℝ}
    (h : ∀ j ∈ s, SlabLip (F j) I) : SlabLip (fun p => ∑ j ∈ s, F j p) I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact slabLip_const 0 I
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem slabBdd_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × ℝ → ℝ} {I : Set ℝ}
    (h : ∀ j ∈ s, SlabBdd (F j) I) : SlabBdd (fun p => ∑ j ∈ s, F j p) I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact slabBdd_const 0 I
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### The reaction terms -/

variable {n : ℕ}

/-- The reaction `ρ P (1 + Σⱼ aⱼ Vⱼ)`, cut off to `t > 0`. -/
@[expose] noncomputable def lvnSrc (ρ : ℝ) (a : Fin n → ℝ) (P : ℝ × ℝ → ℝ)
    (V : Fin n → ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (Ioi 0 ×ˢ univ).indicator fun p => ρ * P p * (1 + ∑ j, a j * V j p)

/-- Its `x`-derivative `ρ Px (1 + Σⱼ aⱼ Vⱼ) + ρ P Σⱼ aⱼ Vxⱼ`. -/
@[expose] noncomputable def lvnSrcX (ρ : ℝ) (a : Fin n → ℝ) (P : ℝ × ℝ → ℝ)
    (V : Fin n → ℝ × ℝ → ℝ) (Px : ℝ × ℝ → ℝ) (Vx : Fin n → ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ρ * Px p * (1 + ∑ j, a j * V j p) + ρ * P p * ∑ j, a j * Vx j p

variable {ρ : ℝ} {a : Fin n → ℝ} {P Px : ℝ × ℝ → ℝ} {V Vx : Fin n → ℝ × ℝ → ℝ}

theorem lvnSrc_of_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    lvnSrc ρ a P V (t, x) = ρ * P (t, x) * (1 + ∑ j, a j * V j (t, x)) :=
  Set.indicator_of_mem (show ((t, x) : ℝ × ℝ) ∈ Ioi 0 ×ˢ univ from ⟨ht, mem_univ _⟩) _

theorem measurable_lvnSrc (hP : Measurable P) (hV : ∀ j, Measurable (V j)) :
    Measurable (lvnSrc ρ a P V) := by
  unfold lvnSrc
  exact ((measurable_const.mul hP).mul (measurable_const.add
    (Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (hV j)))).indicator
    (measurableSet_Ioi.prod MeasurableSet.univ)

/-- A global bound for the cut-off reaction. -/
theorem abs_lvnSrc_le {M : ℝ} (hM : 0 ≤ M) (hP : ∀ t x, 0 < t → |P (t, x)| ≤ M)
    (hV : ∀ j t x, 0 < t → |V j (t, x)| ≤ M) (q : ℝ × ℝ) :
    |lvnSrc ρ a P V q| ≤ |ρ| * M * (1 + ∑ j, |a j| * M) := by
  have hS : 0 ≤ ∑ j, |a j| * M := Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) hM
  unfold lvnSrc
  by_cases hq : q ∈ Ioi 0 ×ˢ univ
  · rw [indicator_of_mem hq]
    have hq1 : 0 < q.1 := (mem_prod.1 hq).1
    rw [abs_mul, abs_mul]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hP q.1 q.2 hq1) (abs_nonneg _)) ?_
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) hM)
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_one]) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hV j q.1 q.2 hq1) (abs_nonneg _)
  · rw [indicator_of_notMem hq, abs_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) hM) (by linarith)

theorem slabLip_lvnSrc {I : Set ℝ} (hI : I ⊆ Ioi 0) (hPl : SlabLip P I)
    (hVl : ∀ j, SlabLip (V j) I) (hPb : SlabBdd P I) (hVb : ∀ j, SlabBdd (V j) I) :
    SlabLip (lvnSrc ρ a P V) I := by
  have hS : SlabLip (fun p => 1 + ∑ j, a j * V j p) I :=
    (slabLip_const 1 I).add (slabLip_sum _ fun j _ => (hVl j).const_mul (a j))
  have hSb : SlabBdd (fun p => 1 + ∑ j, a j * V j p) I :=
    (slabBdd_const 1 I).add (slabBdd_sum _ fun j _ => (hVb j).const_mul (a j))
  obtain ⟨L, hL, h⟩ := (hPl.const_mul ρ).mul hS (hPb.const_mul ρ) hSb
  exact ⟨L, hL, fun t ht x y => by
    rw [lvnSrc_of_pos (hI ht), lvnSrc_of_pos (hI ht)]; exact h t ht x y⟩

theorem hasDerivAt_lvnSrc {I : Set ℝ} (hI : I ⊆ Ioi 0)
    (hP : ∀ t ∈ I, ∀ x, HasDerivAt (fun y => P (t, y)) (Px (t, x)) x)
    (hV : ∀ j, ∀ t ∈ I, ∀ x, HasDerivAt (fun y => V j (t, y)) (Vx j (t, x)) x) :
    ∀ t ∈ I, ∀ x, HasDerivAt (fun y => lvnSrc ρ a P V (t, y))
      (lvnSrcX ρ a P V Px Vx (t, x)) x := by
  intro t ht x
  have e : (fun y => lvnSrc ρ a P V (t, y)) =
      fun y => ρ * P (t, y) * (1 + ∑ j, a j * V j (t, y)) :=
    funext fun y => lvnSrc_of_pos (hI ht) y
  rw [e]
  have h := ((hP t ht x).const_mul ρ).mul ((hasDerivAt_const x (1 : ℝ)).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hV j t ht x).const_mul (a j)))
  unfold lvnSrcX
  convert h using 1
  simp only [Pi.add_apply, zero_add]

theorem slabLip_lvnSrcX {I : Set ℝ} (hPl : SlabLip P I) (hVl : ∀ j, SlabLip (V j) I)
    (hPb : SlabBdd P I) (hVb : ∀ j, SlabBdd (V j) I) (hPxl : SlabLip Px I)
    (hVxl : ∀ j, SlabLip (Vx j) I) (hPxb : SlabBdd Px I) (hVxb : ∀ j, SlabBdd (Vx j) I) :
    SlabLip (lvnSrcX ρ a P V Px Vx) I ∧ SlabBdd (lvnSrcX ρ a P V Px Vx) I := by
  have hS : SlabLip (fun p => 1 + ∑ j, a j * V j p) I :=
    (slabLip_const 1 I).add (slabLip_sum _ fun j _ => (hVl j).const_mul (a j))
  have hSb : SlabBdd (fun p => 1 + ∑ j, a j * V j p) I :=
    (slabBdd_const 1 I).add (slabBdd_sum _ fun j _ => (hVb j).const_mul (a j))
  have hT : SlabLip (fun p => ∑ j, a j * Vx j p) I :=
    slabLip_sum _ fun j _ => (hVxl j).const_mul (a j)
  have hTb : SlabBdd (fun p => ∑ j, a j * Vx j p) I :=
    slabBdd_sum _ fun j _ => (hVxb j).const_mul (a j)
  exact ⟨((hPxl.const_mul ρ).mul hS (hPxb.const_mul ρ) hSb).add
      ((hPl.const_mul ρ).mul hT (hPb.const_mul ρ) hTb),
    ((hPxb.const_mul ρ).mul hSb).add ((hPb.const_mul ρ).mul hTb)⟩

theorem continuousOn_lvnSrcX {S : Set (ℝ × ℝ)} (hP : ContinuousOn P S)
    (hV : ∀ j, ContinuousOn (V j) S) (hPx : ContinuousOn Px S)
    (hVx : ∀ j, ContinuousOn (Vx j) S) : ContinuousOn (lvnSrcX ρ a P V Px Vx) S := by
  unfold lvnSrcX
  exact ((continuousOn_const.mul hPx).mul (continuousOn_const.add
    (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hV j)))).add
    ((continuousOn_const.mul hP).mul
      (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hVx j)))

theorem continuousOn_lvnSrc {I : Set ℝ} (hI : I ⊆ Ioi 0) (hP : ContinuousOn P (I ×ˢ univ))
    (hV : ∀ j, ContinuousOn (V j) (I ×ˢ univ)) :
    ContinuousOn (lvnSrc ρ a P V) (I ×ˢ univ) := by
  refine ContinuousOn.congr (f := fun p => ρ * P p * (1 + ∑ j, a j * V j p))
    ((continuousOn_const.mul hP).mul (continuousOn_const.add
      (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hV j)))) fun p hp => ?_
  have hp1 : 0 < p.1 := hI (mem_prod.1 hp).1
  exact lvnSrc_of_pos hp1 p.2

end ReactionDiffusionLib.Competition.Internal.N

end
