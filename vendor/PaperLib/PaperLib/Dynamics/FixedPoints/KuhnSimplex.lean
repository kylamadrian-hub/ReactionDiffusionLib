module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Kuhn Simplicial Subdivisions and Cubical Sperner Determinants

This module develops the $d$-dimensional combinatorial infrastructure of Kuhn simplicial
subdivisions of integer cubes, Sperner indicator vectors, facet and simplex determinants, the
cubical Sperner index, discrete divergence on cubes, the hybrid-labeling boundary principle,
dyadic cubical coarsening and refinement invariance, and unit-cube Sperner normalization.

## Main declarations

- `Dynamics.finset_sum_sub_shift`: telescoping cancellation for finite sums of shifted differences
  in an additive commutative group.
- `Dynamics.facetDet`, `Dynamics.simplexDet`, `Dynamics.spernerVec`: $d \times d$ facet
  determinants, alternating $(d + 1)$-simplex determinants, and Sperner indicator vectors.
- `Dynamics.kuhnVertex`, `Dynamics.InCubeVertices`, `Dynamics.cubeIndex`, `Dynamics.kuhnBotFacet`:
  Kuhn simplex vertices, unit-cube vertex sets, cubical Sperner index, and signed bottom facet
  weights.
- `Dynamics.cubeIndex_eq_sum_kuhnBotFacet_sub`, `Dynamics.sum_cubeIndex_eq_of_eq_outside`,
  `Dynamics.cubeNeighborhood`, `Dynamics.hybridLabeling`,
  `Dynamics.sum_cubeIndex_eq_of_boundary_zero`: discrete divergence on cubes, exterior locality of
  cubical index sums, $3^d$-cube neighborhoods, and the hybrid-labeling boundary principle.
- `Dynamics.coarsenVertex`, `Dynamics.subcubeIndex`, `Dynamics.cubicalRefine`,
  `Dynamics.sum_cubicalRefine_cubeIndex_comp_coarsenVertex`: coordinatewise dyadic coarsening,
  $2^d$ subcube indexing, and refinement invariance of cubical Sperner index sums.
- `Dynamics.stdKuhnLabel`, `Dynamics.stdKuhnMaxCoord`, `Dynamics.simplexDet_stdKuhnLabel`,
  `Dynamics.cubeIndex_eq_one_of_spernerVec_unit_cube`: combinatorial standard Kuhn labeling and
  unit-cube Sperner normalization.
-/

@[expose] public section

namespace Dynamics

open Function Set

section ShiftedTelescoping

/-- Telescoping cancellation for a finite sum of shifted differences `g (m + e) - g m` in an
additive commutative group $\beta$ with values in an additive commutative group $G$. -/
theorem finset_sum_sub_shift {β G : Type*} [AddCommGroup β] [AddCommGroup G]
    (g : β → G) (e : β) (M : Finset β) [DecidablePred (· ∈ M)] :
    ∑ m ∈ M, (g (m + e) - g m) =
      (∑ m ∈ M.filter (fun m ↦ m + e ∉ M), g (m + e)) -
      (∑ m ∈ M.filter (fun m ↦ m - e ∉ M), g m) := by
  rw [Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not M (fun m ↦ m + e ∉ M) (fun m ↦ g (m + e)),
    ← Finset.sum_filter_add_sum_filter_not M (fun m ↦ m - e ∉ M) g]
  have hmid : (∑ m ∈ M.filter (fun m ↦ ¬ m + e ∉ M), g (m + e)) =
      ∑ m ∈ M.filter (fun m ↦ ¬ m - e ∉ M), g m := by
    refine Finset.sum_bij (fun m _ ↦ m + e) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, not_not] at hm ⊢
      exact ⟨hm.2, by simpa using hm.1⟩
    · intro _ _ _ _ h; exact add_right_cancel h
    · intro m hm
      rw [Finset.mem_filter, not_not] at hm
      exact ⟨m - e, Finset.mem_filter.mpr ⟨hm.2, not_not.mpr (by simpa using hm.1)⟩,
        sub_add_cancel m e⟩
    · intro _ _; rfl
  rw [hmid]; abel

end ShiftedTelescoping

section KuhnSimplicialAndCubicalSpernerDeterminants

/-- The $d \times d$ determinant of a vertex-labeling `s : α → Fin d → ℤ` on a $d$-tuple of
vertices `w : Fin d → α`. -/
def facetDet {d : ℕ} {α : Type*} (s : α → Fin d → ℤ) (w : Fin d → α) : ℤ :=
  Matrix.det (Matrix.of fun q i : Fin d ↦ s (w q) i)
/-- Definitional equality for `Dynamics.facetDet`. -/
theorem facetDet_def {d : ℕ} {α : Type*} (s : α → Fin d → ℤ) :
    facetDet s = fun w ↦ Matrix.det (Matrix.of fun q i : Fin d ↦ s (w q) i) := rfl
/-- Pointwise evaluation formula for `Dynamics.facetDet`. -/
@[simp, grind =] theorem facetDet_apply {d : ℕ} {α : Type*} (s : α → Fin d → ℤ) (w : Fin d → α) :
    facetDet s w = Matrix.det (Matrix.of fun q i : Fin d ↦ s (w q) i) := rfl

/-- If two labelings $s_1, s_2$ agree on all vertices of $w$, then `facetDet s₁ w = facetDet s₂ w`.
-/
theorem facetDet_congr {d : ℕ} {α : Type*} {s₁ s₂ : α → Fin d → ℤ} {w : Fin d → α}
    (h : ∀ q : Fin d, s₁ (w q) = s₂ (w q)) : facetDet s₁ w = facetDet s₂ w := by
  rw [facetDet_apply, facetDet_apply]; congr 1; ext q i; simp [h q]

/-- The weight of a $d$-simplex `v : Fin (d + 1) → α`, defined as the alternating sum of
`facetDet s` over its $d + 1$ facets. -/
def simplexDet {d : ℕ} {α : Type*} (s : α → Fin d → ℤ) (v : Fin (d + 1) → α) : ℤ :=
  ∑ p : Fin (d + 1), (-1 : ℤ) ^ (p : ℕ) * facetDet s (v ∘ p.succAbove)
/-- Definitional equality for `Dynamics.simplexDet`. -/
theorem simplexDet_def {d : ℕ} {α : Type*} (s : α → Fin d → ℤ) :
    simplexDet s = fun v ↦ ∑ p : Fin (d + 1), (-1 : ℤ) ^ (p : ℕ) * facetDet s (v ∘ p.succAbove) :=
  rfl
/-- Pointwise evaluation formula for `Dynamics.simplexDet`. -/
@[simp, grind =] theorem simplexDet_apply {d : ℕ} {α : Type*} (s : α → Fin d → ℤ)
    (v : Fin (d + 1) → α) :
    simplexDet s v = ∑ p : Fin (d + 1), (-1 : ℤ) ^ (p : ℕ) * facetDet s (v ∘ p.succAbove) := rfl

/-- If two labelings $s_1, s_2$ agree on all vertices of $v$, then
`simplexDet s₁ v = simplexDet s₂ v`. -/
theorem simplexDet_congr {d : ℕ} {α : Type*} {s₁ s₂ : α → Fin d → ℤ} {v : Fin (d + 1) → α}
    (h : ∀ p : Fin (d + 1), s₁ (v p) = s₂ (v p)) : simplexDet s₁ v = simplexDet s₂ v :=
  Finset.sum_congr rfl fun p _ ↦
    congrArg _ (facetDet_congr (w := v ∘ p.succAbove) fun q ↦ h (p.succAbove q))

/-- Laplace column-$0$ identity expressing `simplexDet s v` as the determinant of the
$(d + 1) \times (d + 1)$ matrix with $1$s in column $0$ and $s(v(p))$ in the remaining columns. -/
theorem simplexDet_eq_det {d : ℕ} {α : Type*} (s : α → Fin d → ℤ) (v : Fin (d + 1) → α) :
    simplexDet s v =
      Matrix.det (Matrix.of fun p j : Fin (d + 1) ↦ Fin.cases (1 : ℤ) (s (v p)) j) := by
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.of_apply, Fin.cases_zero, mul_one, facetDet_apply, Function.comp_apply]
  refine congrArg _ (congrArg Matrix.det ?_)
  ext q i; simp

/-- If two distinct vertices $p_1 \ne p_2$ have the same label $s(v(p_1)) = s(v(p_2))$, then
`simplexDet s v = 0`. -/
theorem simplexDet_eq_zero_of_eq {d : ℕ} {α : Type*} {s : α → Fin d → ℤ}
    {v : Fin (d + 1) → α} {p₁ p₂ : Fin (d + 1)} (hne : p₁ ≠ p₂) (heq : s (v p₁) = s (v p₂)) :
    simplexDet s v = 0 := by
  rw [simplexDet_eq_det]
  refine Matrix.det_zero_of_row_eq hne ?_
  ext j; cases j using Fin.cases <;> simp [heq]

/-- If there exists a coordinate `i₀` with `s (v p) i₀ = 0` for all `p`, then
`simplexDet s v = 0`. -/
theorem simplexDet_eq_zero_of_column_eq_zero {d : ℕ} {α : Type*} {s : α → Fin d → ℤ}
    {v : Fin (d + 1) → α} (i₀ : Fin d) (hcol : ∀ p : Fin (d + 1), s (v p) i₀ = 0) :
    simplexDet s v = 0 :=
  Finset.sum_eq_zero fun p _ ↦ mul_eq_zero_of_right _
    (Matrix.det_eq_zero_of_column_eq_zero i₀ fun q ↦ by simp [hcol (p.succAbove q)])

/-- The Sperner indicator vector of `y : Fin d → ℝ`, equal to `Pi.single i 1` at the largest
coordinate `i : Fin d` with $0 < y_i$, and $0$ if $y_i \le 0$ for all $i$. -/
noncomputable def spernerVec {d : ℕ} (y : Fin d → ℝ) (i : Fin d) : ℤ := by
  classical exact if 0 < y i ∧ ∀ j : Fin d, i < j → y j ≤ 0 then 1 else 0

/-- Definitional evaluation formula for `Dynamics.spernerVec`. -/
theorem spernerVec_def {d : ℕ} (y : Fin d → ℝ) (i : Fin d)
    [Decidable (0 < y i ∧ ∀ j : Fin d, i < j → y j ≤ 0)] :
    spernerVec y i = if 0 < y i ∧ ∀ j : Fin d, i < j → y j ≤ 0 then 1 else 0 := by
  dsimp only [spernerVec]; split_ifs <;> rfl

/-- If `y i₀ ≤ 0`, then `spernerVec y i₀ = 0`. -/
@[simp, grind =] theorem spernerVec_eq_zero_of_nonpos {d : ℕ} {y : Fin d → ℝ} {i₀ : Fin d}
    (h : y i₀ ≤ 0) : spernerVec y i₀ = 0 := by
  classical rw [spernerVec_def]; exact ite_eq_right_iff.mpr fun ⟨hp, _⟩ ↦ absurd hp (not_lt.mpr h)

/-- If `0 < y i` and `y j ≤ 0` for all `j > i`, then `spernerVec y i = 1`. -/
@[simp, grind =] theorem spernerVec_eq_one {d : ℕ} {y : Fin d → ℝ} {i : Fin d}
    (hpos : 0 < y i) (hmax : ∀ j : Fin d, i < j → y j ≤ 0) : spernerVec y i = 1 := by
  classical rw [spernerVec_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hpos, hmax⟩ hn

/-- Characterization of when `Dynamics.spernerVec y i = 1`. -/
@[simp, grind =] theorem spernerVec_eq_one_iff {d : ℕ} {y : Fin d → ℝ} {i : Fin d} :
    spernerVec y i = 1 ↔ 0 < y i ∧ ∀ j : Fin d, i < j → y j ≤ 0 := by
  classical rw [spernerVec_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Characterization of when `Dynamics.spernerVec y i = 0`. -/
@[simp, grind =] theorem spernerVec_eq_zero_iff {d : ℕ} {y : Fin d → ℝ} {i : Fin d} :
    spernerVec y i = 0 ↔ ¬ (0 < y i ∧ ∀ j : Fin d, i < j → y j ≤ 0) := by
  classical rw [spernerVec_def]; split_ifs with h
  · exact iff_of_false (by decide) (not_not.mpr h)
  · exact iff_of_true rfl h

/-- The Sperner indicator vector of `0 : Fin d → ℝ` is `0`. -/
@[simp, grind =] theorem spernerVec_zero {d : ℕ} : spernerVec (0 : Fin d → ℝ) = 0 :=
  funext fun _ ↦ spernerVec_eq_zero_of_nonpos le_rfl

/-- If `0 < y i₀`, then `spernerVec y = Pi.single g 1` where $g$ is the largest index $j$ with
`0 < y j`. -/
theorem exists_spernerVec_eq_single_of_pos {d : ℕ} {y : Fin d → ℝ} {i₀ : Fin d} (h : 0 < y i₀) :
    ∃ g : Fin d, spernerVec y = Pi.single g 1 := by
  classical
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ 0 < y j
  have hne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, h⟩⟩
  let g : Fin d := S.max' hne
  have hg_mem : 0 < y g := (Finset.mem_filter.mp (S.max'_mem hne)).2
  have hg_max : ∀ j : Fin d, g < j → y j ≤ 0 := fun j hj ↦ by
    by_contra hpos
    exact not_le_of_gt hj (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hpos⟩))
  refine ⟨g, funext fun i ↦ ?_⟩
  by_cases hig : i = g
  · subst hig; rw [Pi.single_eq_same, spernerVec_eq_one hg_mem hg_max]
  · rw [Pi.single_eq_of_ne hig]
    rcases lt_or_gt_of_ne hig with hlt | hgt
    · exact spernerVec_eq_zero_iff.mpr fun ⟨_, hi_max⟩ ↦ not_lt_of_ge (hi_max g hlt) hg_mem
    · exact spernerVec_eq_zero_of_nonpos (hg_max i hgt)

/-- If $F(v(p))_{i_0} \le 0$ for all $p$ or $0 < F(v(p))_{i_0}$ for all $p$, then
`simplexDet (fun a ↦ spernerVec (F a)) v = 0`. -/
theorem simplexDet_spernerVec_eq_zero_of_const_coord {d : ℕ} {α : Type*}
    {F : α → Fin d → ℝ} {v : Fin (d + 1) → α} (i₀ : Fin d)
    (h : (∀ p : Fin (d + 1), F (v p) i₀ ≤ 0) ∨ (∀ p : Fin (d + 1), 0 < F (v p) i₀)) :
    simplexDet (fun a ↦ spernerVec (F a)) v = 0 := by
  rcases h with hle | hgt
  · exact simplexDet_eq_zero_of_column_eq_zero i₀ fun p ↦ spernerVec_eq_zero_of_nonpos (hle p)
  · choose g hg using fun p : Fin (d + 1) ↦ exists_spernerVec_eq_single_of_pos (hgt p)
    obtain ⟨p₁, p₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    exact simplexDet_eq_zero_of_eq hne (by rw [hg p₁, hg p₂, heq])

/-- The $r$-th vertex (`r : Fin (d + 1)`) of the Kuhn simplex `(m, σ)` in the unit cube at
`m : Fin d → ℤ` for `σ : Equiv.Perm (Fin d)`. -/
def kuhnVertex {d : ℕ} (m : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) (r : Fin (d + 1)) (i : Fin d) :
    ℤ := m i + if (σ.symm i : ℕ) < (r : ℕ) then 1 else 0
/-- Definitional equality for `Dynamics.kuhnVertex`. -/
theorem kuhnVertex_def {d : ℕ} (m : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    kuhnVertex m σ = fun (r : Fin (d + 1)) i ↦ m i + if (σ.symm i : ℕ) < (r : ℕ) then 1 else 0 :=
  rfl
/-- Pointwise coordinate evaluation formula for `Dynamics.kuhnVertex`. -/
@[simp, grind =] theorem kuhnVertex_apply {d : ℕ} (m : Fin d → ℤ) (σ : Equiv.Perm (Fin d))
    (r : Fin (d + 1)) (i : Fin d) :
    kuhnVertex m σ r i = m i + if (σ.symm i : ℕ) < (r : ℕ) then 1 else 0 := rfl

/-- Coordinate evaluation of `kuhnVertex m σ r i` when `(σ.symm i : ℕ) < (r : ℕ)`. -/
theorem kuhnVertex_of_lt {d : ℕ} (m : Fin d → ℤ) (σ : Equiv.Perm (Fin d))
    {r : Fin (d + 1)} {i : Fin d} (h : (σ.symm i : ℕ) < (r : ℕ)) :
    kuhnVertex m σ r i = m i + 1 := by simp [h]

/-- Coordinate evaluation of `kuhnVertex m σ r i` when `(r : ℕ) ≤ (σ.symm i : ℕ)`. -/
theorem kuhnVertex_of_le {d : ℕ} (m : Fin d → ℤ) (σ : Equiv.Perm (Fin d))
    {r : Fin (d + 1)} {i : Fin d} (h : (r : ℕ) ≤ (σ.symm i : ℕ)) :
    kuhnVertex m σ r i = m i := by simp [not_lt.mpr h]

/-- At $r = 0$, `kuhnVertex m σ 0 = m`. -/
@[simp, grind =] theorem kuhnVertex_zero {d : ℕ} (m : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    kuhnVertex m σ 0 = m := by ext i; simp

/-- At `r = Fin.last d`, `kuhnVertex m σ (Fin.last d) = fun i ↦ m i + 1`. -/
@[simp, grind =] theorem kuhnVertex_last {d : ℕ} (m : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    kuhnVertex m σ (Fin.last d) = fun i ↦ m i + 1 := by ext i; simp [(σ.symm i).isLt]

/-- Predicate asserting that `v : Fin d → ℤ` is one of the $2^d$ vertices of the unit cube at
`m : Fin d → ℤ`. -/
def InCubeVertices {d : ℕ} (m v : Fin d → ℤ) : Prop := ∀ i : Fin d, v i = m i ∨ v i = m i + 1
/-- Definitional equality for `Dynamics.InCubeVertices`. -/
theorem inCubeVertices_def {d : ℕ} (m v : Fin d → ℤ) :
    InCubeVertices m v = (∀ i : Fin d, v i = m i ∨ v i = m i + 1) := rfl
/-- Coordinatewise characterization of `Dynamics.InCubeVertices`. -/
@[simp, grind =] theorem inCubeVertices_iff {d : ℕ} (m v : Fin d → ℤ) :
    InCubeVertices m v ↔ ∀ i : Fin d, v i = m i ∨ v i = m i + 1 := Iff.rfl

/-- Every Kuhn simplex vertex `kuhnVertex m σ r` belongs to `InCubeVertices m`. -/
theorem inCubeVertices_kuhnVertex {d : ℕ} (m : Fin d → ℤ) (σ : Equiv.Perm (Fin d))
    (r : Fin (d + 1)) : InCubeVertices m (kuhnVertex m σ r) := fun i ↦ by
  rw [kuhnVertex_apply]; split_ifs <;> simp

/-- For `q : Fin n` ($d = n + 1$), every vertex `r ≠ q.castSucc.succ` of `kuhnVertex m σ` is
invariant under multiplying $\sigma$ on the right by `Equiv.swap q.castSucc q.succ`. -/
theorem kuhnVertex_swap_eq {n : ℕ} (m : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin (n + 1)))
    (q : Fin n) {r : Fin (n + 2)} (hr : r ≠ q.castSucc.succ) :
    kuhnVertex m (σ * Equiv.swap q.castSucc q.succ) r = kuhnVertex m σ r := by
  ext i
  simp only [kuhnVertex_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
  have hr_val : (r : ℕ) ≠ (q : ℕ) + 1 := Fin.val_ne_of_ne hr
  congr 1; refine if_congr ?_ rfl rfl
  by_cases h1 : σ.symm i = q.castSucc
  · rw [h1, Equiv.swap_apply_left, Fin.val_succ, Fin.val_castSucc]; omega
  · by_cases h2 : σ.symm i = q.succ
    · rw [h2, Equiv.swap_apply_right, Fin.val_castSucc, Fin.val_succ]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Cyclic shift identity relating the $p = 0$ facet (`r.succ`) of `(m, σ)` to the
`Fin.last (n + 1)` facet (`r.castSucc`) of `(m + Pi.single (σ 0) 1, σ * finRotate (n + 1))`. -/
theorem kuhnVertex_succ_eq_finRotate {n : ℕ} (m : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin (n + 1))) (r : Fin (n + 1)) :
    kuhnVertex m σ r.succ =
      kuhnVertex (m + Pi.single (σ 0) 1) (σ * finRotate (n + 1)) r.castSucc := by
  ext i
  by_cases hi : i = σ 0
  · subst hi
    have hrot : (finRotate (n + 1)).symm 0 = Fin.last n :=
      (finRotate (n + 1)).symm_apply_eq.mpr finRotate_last.symm
    have hL : (σ.symm (σ 0) : ℕ) < (r.succ : ℕ) := by
      rw [σ.symm_apply_apply, Fin.val_zero, Fin.val_succ]; omega
    have hR : (r.castSucc : ℕ) ≤ ((σ * finRotate (n + 1)).symm (σ 0) : ℕ) := by
      rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, σ.symm_apply_apply, hrot, Fin.val_last,
        Fin.val_castSucc]
      exact Nat.le_of_lt_succ r.isLt
    rw [kuhnVertex_of_lt m σ hL, kuhnVertex_of_le _ _ hR, Pi.add_apply, Pi.single_eq_same]
  · have hsymm : σ.symm i ≠ 0 := fun h ↦ hi (by rw [← h, σ.apply_symm_apply])
    have hrot := coe_finRotate_symm_of_ne_zero hsymm
    have hpos : 1 ≤ (σ.symm i : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hsymm)
    rw [kuhnVertex_apply, kuhnVertex_apply, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
    congr 1; refine if_congr ?_ rfl rfl
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hrot, Fin.val_succ, Fin.val_castSucc]; omega

/-- The cubical Sperner index of a vertex-labeling `s : (Fin d → ℤ) → (Fin d → ℤ)` on the unit
cube at `m : Fin d → ℤ`. -/
def cubeIndex {d : ℕ} (s : (Fin d → ℤ) → (Fin d → ℤ)) (m : Fin d → ℤ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℤ) * simplexDet s (kuhnVertex m σ)
/-- Definitional equality for `Dynamics.cubeIndex`. -/
theorem cubeIndex_def {d : ℕ} (s : (Fin d → ℤ) → (Fin d → ℤ)) :
    cubeIndex s =
      fun m ↦ ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℤ) * simplexDet s (kuhnVertex m σ) :=
  rfl
/-- Pointwise evaluation formula for `Dynamics.cubeIndex`. -/
@[simp, grind =] theorem cubeIndex_apply {d : ℕ} (s : (Fin d → ℤ) → (Fin d → ℤ)) (m : Fin d → ℤ) :
    cubeIndex s m =
      ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℤ) * simplexDet s (kuhnVertex m σ) := rfl

/-- If two labelings $s_1, s_2$ agree on all vertices of cube $m$, then
`cubeIndex s₁ m = cubeIndex s₂ m`. -/
theorem cubeIndex_congr {d : ℕ} {s₁ s₂ : (Fin d → ℤ) → (Fin d → ℤ)} {m : Fin d → ℤ}
    (h : ∀ v, InCubeVertices m v → s₁ v = s₂ v) : cubeIndex s₁ m = cubeIndex s₂ m :=
  Finset.sum_congr rfl fun σ _ ↦ by
    rw [simplexDet_congr fun r ↦ h _ (inCubeVertices_kuhnVertex m σ r)]

/-- The signed bottom facet weight of the Kuhn simplex $(m, \sigma)$ in dimension $d = n + 1$. -/
def kuhnBotFacet {n : ℕ} (s : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℤ))
    (m : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin (n + 1))) : ℤ :=
  (-1 : ℤ) ^ n * (Equiv.Perm.sign σ : ℤ) *
    facetDet s (kuhnVertex m σ ∘ (Fin.last (n + 1)).succAbove)
/-- Definitional equality for `Dynamics.kuhnBotFacet`. -/
theorem kuhnBotFacet_def {n : ℕ} (s : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℤ))
    (m : Fin (n + 1) → ℤ) :
    kuhnBotFacet s m = fun σ ↦ (-1 : ℤ) ^ n * (Equiv.Perm.sign σ : ℤ) *
      facetDet s (kuhnVertex m σ ∘ (Fin.last (n + 1)).succAbove) := rfl
/-- Pointwise evaluation formula for `Dynamics.kuhnBotFacet`. -/
@[simp, grind =] theorem kuhnBotFacet_apply {n : ℕ} (s : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℤ))
    (m : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin (n + 1))) :
    kuhnBotFacet s m σ = (-1 : ℤ) ^ n * (Equiv.Perm.sign σ : ℤ) *
      facetDet s (kuhnVertex m σ ∘ (Fin.last (n + 1)).succAbove) := rfl

/-- Every vertex of `kuhnBotFacet s m σ` belongs to
`InCubeVertices (m - Pi.single (σ (Fin.last n)) 1)`. -/
theorem inCubeVertices_sub_single_kuhnBotFacet {n : ℕ} (m : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin (n + 1))) (q : Fin (n + 1)) :
    InCubeVertices (m - Pi.single (σ (Fin.last n)) 1)
      (kuhnVertex m σ ((Fin.last (n + 1)).succAbove q)) := by
  intro i; rw [Fin.succAbove_last]
  by_cases hi : i = σ (Fin.last n)
  · subst hi
    have hle : (q.castSucc : ℕ) ≤ (σ.symm (σ (Fin.last n)) : ℕ) := by
      rw [σ.symm_apply_apply, Fin.val_last, Fin.val_castSucc]; exact Nat.le_of_lt_succ q.isLt
    rw [kuhnVertex_of_le m σ hle, Pi.sub_apply, Pi.single_eq_same]; omega
  · rw [kuhnVertex_apply, Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero]; split_ifs <;> omega

/-- Cancellation of each interior facet `q.castSucc.succ` (`q : Fin n`) when summed over all
permutations `σ : Equiv.Perm (Fin (n + 1))`. -/
theorem sum_perm_interior_facet_eq_zero {n : ℕ}
    (s : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℤ)) (m : Fin (n + 1) → ℤ) (q : Fin n) :
    (∑ σ : Equiv.Perm (Fin (n + 1)),
      (Equiv.Perm.sign σ : ℤ) * facetDet s (kuhnVertex m σ ∘ q.castSucc.succ.succAbove)) = 0 := by
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap q.castSucc q.succ
  have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne
  have hsum : (∑ σ : Equiv.Perm (Fin (n + 1)),
      (Equiv.Perm.sign σ : ℤ) * facetDet s (kuhnVertex m σ ∘ q.castSucc.succ.succAbove)) =
      -(∑ σ : Equiv.Perm (Fin (n + 1)),
      (Equiv.Perm.sign σ : ℤ) * facetDet s (kuhnVertex m σ ∘ q.castSucc.succ.succAbove)) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hcomp : kuhnVertex m (σ * τ) ∘ q.castSucc.succ.succAbove =
        kuhnVertex m σ ∘ q.castSucc.succ.succAbove := by
      ext r i; exact congrFun (kuhnVertex_swap_eq m σ q (Fin.succAbove_ne _ r)) i
    simp only [Equiv.coe_mulRight, map_mul, hτ_sign, Units.val_mul, Units.val_neg, Units.val_one,
      hcomp]
    ring
  linarith

/-- Reindexing identity for the $p = 0$ facet sum over `σ : Equiv.Perm (Fin (n + 1))` via
multiplication by `finRotate (n + 1)`. -/
theorem sum_perm_zero_facet_eq_sum_kuhnBotFacet {n : ℕ}
    (s : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℤ)) (m : Fin (n + 1) → ℤ) :
    (∑ σ : Equiv.Perm (Fin (n + 1)),
      (Equiv.Perm.sign σ : ℤ) * facetDet s (kuhnVertex m σ ∘ (0 : Fin (n + 2)).succAbove)) =
      ∑ σ : Equiv.Perm (Fin (n + 1)), kuhnBotFacet s (m + Pi.single (σ (Fin.last n)) 1) σ := by
  let ρ : Equiv.Perm (Fin (n + 1)) := finRotate (n + 1)
  have hρ_sign : (Equiv.Perm.sign ρ : ℤ) = (-1 : ℤ) ^ n := by simp [ρ, sign_finRotate]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight ρ)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcomp : kuhnVertex m σ ∘ (0 : Fin (n + 2)).succAbove =
      kuhnVertex (m + Pi.single ((σ * ρ) (Fin.last n)) 1) (σ * ρ) ∘
        (Fin.last (n + 1)).succAbove := by
    ext r i
    have hlast : (σ * ρ) (Fin.last n) = σ 0 := by simp [ρ, Equiv.Perm.mul_apply]
    rw [Function.comp_apply, Function.comp_apply, Fin.succAbove_zero, Fin.succAbove_last, hlast,
      kuhnVertex_succ_eq_finRotate]
  have hsign : (-1 : ℤ) ^ n * (Equiv.Perm.sign (σ * ρ) : ℤ) = (Equiv.Perm.sign σ : ℤ) := by
    rw [map_mul, Units.val_mul, hρ_sign, mul_comm (Equiv.Perm.sign σ : ℤ),
      ← mul_assoc, ← sq, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]
  simp only [Equiv.coe_mulRight, kuhnBotFacet_apply]
  rw [hcomp, hsign]

/-- Discrete divergence on a cube: in dimension $d = n + 1$, `cubeIndex s m` equals the sum over
`σ : Equiv.Perm (Fin (n + 1))` of
`kuhnBotFacet s (m + Pi.single (σ (Fin.last n)) 1) σ - kuhnBotFacet s m σ`. -/
theorem cubeIndex_eq_sum_kuhnBotFacet_sub {n : ℕ}
    (s : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℤ)) (m : Fin (n + 1) → ℤ) :
    cubeIndex s m = ∑ σ : Equiv.Perm (Fin (n + 1)),
      (kuhnBotFacet s (m + Pi.single (σ (Fin.last n)) 1) σ - kuhnBotFacet s m σ) := by
  rw [cubeIndex_apply]
  simp_rw [simplexDet_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hmid : (∑ x : Fin n, ∑ y : Equiv.Perm (Fin (n + 1)),
      (Equiv.Perm.sign y : ℤ) * ((-1 : ℤ) ^ (x.castSucc.succ : ℕ) *
        facetDet s (kuhnVertex m y ∘ x.castSucc.succ.succAbove))) = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have h0 := sum_perm_interior_facet_eq_zero s m q
    calc (∑ y : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign y : ℤ) *
        ((-1 : ℤ) ^ (q.castSucc.succ : ℕ) *
          facetDet s (kuhnVertex m y ∘ q.castSucc.succ.succAbove)))
      _ = (-1 : ℤ) ^ (q.castSucc.succ : ℕ) * ∑ y : Equiv.Perm (Fin (n + 1)),
          (Equiv.Perm.sign y : ℤ) * facetDet s (kuhnVertex m y ∘ q.castSucc.succ.succAbove) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = 0 := by rw [h0, mul_zero]
  rw [hmid, zero_add]
  have h0_eq : (∑ x : Equiv.Perm (Fin (n + 1)),
      (Equiv.Perm.sign x : ℤ) * ((-1 : ℤ) ^ ((0 : Fin (n + 2)) : ℕ) *
        facetDet s (kuhnVertex m x ∘ (0 : Fin (n + 2)).succAbove))) =
      ∑ σ : Equiv.Perm (Fin (n + 1)), kuhnBotFacet s (m + Pi.single (σ (Fin.last n)) 1) σ := by
    simp only [Fin.val_zero, pow_zero, one_mul]
    exact sum_perm_zero_facet_eq_sum_kuhnBotFacet s m
  rw [h0_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Fin.succ_last, Fin.val_last, Nat.succ_eq_add_one, pow_add, pow_one,
    kuhnBotFacet_apply]
  ring

/-- If two labelings $s_1, s_2$ agree on all vertices of all exterior cubes $m' \notin M$, then
their `cubeIndex` sums over $M$ are equal. -/
theorem sum_cubeIndex_eq_of_eq_outside {d : ℕ} {s₁ s₂ : (Fin d → ℤ) → (Fin d → ℤ)}
    {M : Finset (Fin d → ℤ)} (heq : ∀ m' ∉ M, ∀ v, InCubeVertices m' v → s₁ v = s₂ v) :
    ∑ m ∈ M, cubeIndex s₁ m = ∑ m ∈ M, cubeIndex s₂ m := by
  classical
  rcases d with _ | n
  · refine Finset.sum_congr rfl fun m _ ↦ cubeIndex_congr fun v _ ↦ ?_
    ext i; exact Fin.elim0 i
  · simp_rw [cubeIndex_eq_sum_kuhnBotFacet_sub]
    rw [Finset.sum_comm, Finset.sum_comm (s := M)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    let e : Fin (n + 1) → ℤ := Pi.single (σ (Fin.last n)) 1
    rw [finset_sum_sub_shift (fun m ↦ kuhnBotFacet s₁ m σ) e M,
      finset_sum_sub_shift (fun m ↦ kuhnBotFacet s₂ m σ) e M]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_filter] at hm; rw [kuhnBotFacet_apply, kuhnBotFacet_apply]
      rw [facetDet_congr (w := kuhnVertex (m + e) σ ∘ (Fin.last (n + 1)).succAbove)
        fun q ↦ heq (m + e) hm.2 _ (inCubeVertices_kuhnVertex (m + e) σ _)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_filter] at hm; rw [kuhnBotFacet_apply, kuhnBotFacet_apply]
      rw [facetDet_congr (w := kuhnVertex m σ ∘ (Fin.last (n + 1)).succAbove)
        fun q ↦ heq (m - e) hm.2 _ (inCubeVertices_sub_single_kuhnBotFacet m σ q)]

/-- The $3^d$-cube neighborhood $\{m' \in \mathbb{Z}^d \mid \forall i,\ m_i - 1 \le m'_i \le
m_i + 1\}$ of a cube index `m : Fin d → ℤ`. -/
def cubeNeighborhood {d : ℕ} (m : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (m i - 1) (m i + 1)
/-- Definitional unfolding of `cubeNeighborhood`. -/
theorem cubeNeighborhood_def {d : ℕ} (m : Fin d → ℤ) :
    cubeNeighborhood m = Fintype.piFinset fun i ↦ Finset.Icc (m i - 1) (m i + 1) := rfl

/-- Membership characterization for the $3^d$-cube neighborhood `cubeNeighborhood m`. -/
@[simp, grind =] theorem mem_cubeNeighborhood_iff {d : ℕ} {m m' : Fin d → ℤ} :
    m' ∈ cubeNeighborhood m ↔ ∀ i : Fin d, m i - 1 ≤ m' i ∧ m' i ≤ m i + 1 := by
  simp [cubeNeighborhood, Fintype.mem_piFinset]

/-- Every cube index $m$ belongs to `cubeNeighborhood m`. -/
theorem self_mem_cubeNeighborhood {d : ℕ} (m : Fin d → ℤ) :
    m ∈ cubeNeighborhood m :=
  mem_cubeNeighborhood_iff.mpr fun _ ↦ ⟨by omega, by omega⟩

/-- If cubes $m$ and $m'$ share a vertex $v$, then `m' ∈ cubeNeighborhood m`. -/
theorem mem_cubeNeighborhood_of_inCubeVertices {d : ℕ} {m m' v : Fin d → ℤ}
    (hm : InCubeVertices m v) (hm' : InCubeVertices m' v) : m' ∈ cubeNeighborhood m := by
  rw [mem_cubeNeighborhood_iff]
  intro i; rcases hm i with h1 | h1 <;> rcases hm' i with h2 | h2 <;> omega

/-- Hybrid vertex-labeling that equals $s_0(v)$ on every vertex $v$ belonging to some exterior cube
$m' \notin M$, and $s_1(v)$ on all strictly interior vertices of $M$. -/
noncomputable def hybridLabeling {d : ℕ} (M : Finset (Fin d → ℤ))
    (s₀ s₁ : (Fin d → ℤ) → (Fin d → ℤ)) (v : Fin d → ℤ) : Fin d → ℤ := by
  classical exact if ∃ m' ∉ M, InCubeVertices m' v then s₀ v else s₁ v

/-- Definitional unfolding of `hybridLabeling` with a given decidability instance. -/
theorem hybridLabeling_def {d : ℕ} (M : Finset (Fin d → ℤ))
    (s₀ s₁ : (Fin d → ℤ) → (Fin d → ℤ)) (v : Fin d → ℤ)
    [Decidable (∃ m' ∉ M, InCubeVertices m' v)] :
    hybridLabeling M s₀ s₁ v = if ∃ m' ∉ M, InCubeVertices m' v then s₀ v else s₁ v := by
  dsimp only [hybridLabeling]; split_ifs <;> rfl

/-- On any vertex `v` of an exterior cube `m' ∉ M`, `hybridLabeling M s₀ s₁ v = s₀ v`. -/
theorem hybridLabeling_of_notMem {d : ℕ} {M : Finset (Fin d → ℤ)}
    (s₀ s₁ : (Fin d → ℤ) → (Fin d → ℤ)) {m' v : Fin d → ℤ} (hm' : m' ∉ M)
    (hv : InCubeVertices m' v) : hybridLabeling M s₀ s₁ v = s₀ v := by
  classical rw [hybridLabeling_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨m', hm', hv⟩ hn

/-- On any vertex `v` belonging to no exterior cube `m' ∉ M`,
`hybridLabeling M s₀ s₁ v = s₁ v`. -/
@[grind =] theorem hybridLabeling_of_forall_not_inCubeVertices {d : ℕ}
    {M : Finset (Fin d → ℤ)} (s₀ s₁ : (Fin d → ℤ) → (Fin d → ℤ)) {v : Fin d → ℤ}
    (hv : ∀ m', m' ∉ M → ¬ InCubeVertices m' v) : hybridLabeling M s₀ s₁ v = s₁ v := by
  classical
  rw [hybridLabeling_def]
  exact ite_eq_right_iff.mpr fun ⟨m', hm', hv'⟩ ↦ False.elim (hv m' hm' hv')

/-- The hybrid labeling of a labeling `s` with itself is identically `s`. -/
@[simp, grind =] theorem hybridLabeling_self {d : ℕ} (M : Finset (Fin d → ℤ))
    (s : (Fin d → ℤ) → (Fin d → ℤ)) (v : Fin d → ℤ) : hybridLabeling M s s v = s v := by
  classical rw [hybridLabeling_def]; split_ifs <;> rfl

/-- Over the empty cube set, `hybridLabeling ∅ s₀ s₁` reduces to `s₀`. -/
@[simp, grind =] theorem hybridLabeling_empty {d : ℕ} (s₀ s₁ : (Fin d → ℤ) → (Fin d → ℤ))
    (v : Fin d → ℤ) : hybridLabeling ∅ s₀ s₁ v = s₀ v :=
  hybridLabeling_of_notMem s₀ s₁ (Finset.notMem_empty v) fun _ ↦ Or.inl rfl

/-- Post-composition of both branches of `hybridLabeling` commutes with `g`. -/
theorem hybridLabeling_comp {d : ℕ} {β : Type*} (M : Finset (Fin d → ℤ))
    (g : β → (Fin d → ℤ)) (f₀ f₁ : (Fin d → ℤ) → β) (v : Fin d → ℤ)
    [Decidable (∃ m' ∉ M, InCubeVertices m' v)] :
    hybridLabeling M (g ∘ f₀) (g ∘ f₁) v =
      g (if ∃ m' ∉ M, InCubeVertices m' v then f₀ v else f₁ v) := by
  rw [hybridLabeling_def]; split_ifs <;> rfl

/-- Hybrid-labeling boundary principle: if on every boundary cube $m \in M$ (having a neighbor
`m' ∈ cubeNeighborhood m` with $m' \notin M$), both `hybridLabeling M s₀ s₁` and `s₁` have zero
`cubeIndex`, then `∑ m ∈ M, cubeIndex s₀ m = ∑ m ∈ M, cubeIndex s₁ m`. -/
theorem sum_cubeIndex_eq_of_boundary_zero {d : ℕ} {s₀ s₁ : (Fin d → ℤ) → (Fin d → ℤ)}
    {M : Finset (Fin d → ℤ)} (hbdry : ∀ m ∈ M, (∃ m' ∈ cubeNeighborhood m, m' ∉ M) →
      cubeIndex (hybridLabeling M s₀ s₁) m = 0 ∧ cubeIndex s₁ m = 0) :
    ∑ m ∈ M, cubeIndex s₀ m = ∑ m ∈ M, cubeIndex s₁ m := by
  rw [sum_cubeIndex_eq_of_eq_outside fun _ hm' _ hv ↦
    (hybridLabeling_of_notMem s₀ s₁ hm' hv).symm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  by_cases h : ∃ m' ∈ cubeNeighborhood m, m' ∉ M
  · rw [(hbdry m hm h).1, (hbdry m hm h).2]
  · exact cubeIndex_congr fun _ hv ↦ hybridLabeling_of_forall_not_inCubeVertices s₀ s₁
      fun m' hm' hv' ↦ h ⟨m', mem_cubeNeighborhood_of_inCubeVertices hv hv', hm'⟩

end KuhnSimplicialAndCubicalSpernerDeterminants

section CubicalCoarseningAndUnitCubeNormalization

/-- Coordinatewise integer division by $2$, mapping scale-$(k + 1)$ integer coordinates to
scale-$k$ integer coordinates. -/
def coarsenVertex {d : ℕ} (v : Fin d → ℤ) (i : Fin d) : ℤ := v i / 2

/-- Definitional unfolding of `coarsenVertex`. -/
theorem coarsenVertex_def {d : ℕ} (v : Fin d → ℤ) : coarsenVertex v = fun i ↦ v i / 2 := rfl

/-- Coordinatewise evaluation of `coarsenVertex`. -/
@[simp, grind =] theorem coarsenVertex_apply {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    coarsenVertex v i = v i / 2 := rfl

/-- The subcube index $2m + \varepsilon$ for `ε : Fin d → Fin 2` of an integer cube `m`. -/
def subcubeIndex {d : ℕ} (m : Fin d → ℤ) (ε : Fin d → Fin 2) (i : Fin d) : ℤ :=
  2 * m i + (ε i : ℤ)

/-- Definitional unfolding of `subcubeIndex`. -/
theorem subcubeIndex_def {d : ℕ} (m : Fin d → ℤ) (ε : Fin d → Fin 2) :
    subcubeIndex m ε = fun i ↦ 2 * m i + (ε i : ℤ) := rfl

/-- Coordinatewise evaluation of `subcubeIndex`. -/
@[simp, grind =] theorem subcubeIndex_apply {d : ℕ} (m : Fin d → ℤ) (ε : Fin d → Fin 2)
    (i : Fin d) : subcubeIndex m ε i = 2 * m i + (ε i : ℤ) := rfl

/-- Coarsening any dyadic subcube `subcubeIndex m ε` recovers the parent cube `m`. -/
@[simp, grind =] theorem coarsenVertex_subcubeIndex {d : ℕ} (m : Fin d → ℤ) (ε : Fin d → Fin 2) :
    coarsenVertex (subcubeIndex m ε) = m := by
  ext i; rw [coarsenVertex_apply, subcubeIndex_apply]; have := (ε i).isLt; omega

/-- For fixed $m$, `subcubeIndex m` is injective in $\varepsilon$. -/
theorem subcubeIndex_injective {d : ℕ} (m : Fin d → ℤ) : Function.Injective (subcubeIndex m) := by
  intro ε₁ ε₂ h; ext i; have hi := congrFun h i
  rw [subcubeIndex_apply, subcubeIndex_apply] at hi; omega

/-- Every integer cube `m'` is a dyadic subcube of its coarsening `coarsenVertex m'`. -/
theorem exists_subcubeIndex_coarsenVertex {d : ℕ} (m' : Fin d → ℤ) :
    ∃ ε : Fin d → Fin 2, subcubeIndex (coarsenVertex m') ε = m' := by
  refine ⟨fun i ↦ ⟨(m' i % 2).toNat, by omega⟩, ?_⟩
  ext i; rw [subcubeIndex_apply, coarsenVertex_apply]; dsimp; omega

/-- Every integer vector `m'` equals `subcubeIndex (coarsenVertex m') ε` for a unique binary offset
`ε : Fin d → Fin 2`. -/
theorem existsUnique_subcubeIndex_coarsenVertex {d : ℕ} (m' : Fin d → ℤ) :
    ∃! ε : Fin d → Fin 2, subcubeIndex (coarsenVertex m') ε = m' := by
  obtain ⟨ε, hε⟩ := exists_subcubeIndex_coarsenVertex m'
  exact ⟨ε, hε, fun _ hε' ↦ subcubeIndex_injective (coarsenVertex m') (hε'.trans hε.symm)⟩

/-- Coordinatewise coarsening preserves unit-cube vertex membership `InCubeVertices`. -/
theorem inCubeVertices_coarsenVertex {d : ℕ} {m' v' : Fin d → ℤ} (h : InCubeVertices m' v') :
    InCubeVertices (coarsenVertex m') (coarsenVertex v') := by
  intro i; rw [coarsenVertex_apply, coarsenVertex_apply]; rcases h i with hi | hi <;> omega

/-- Coordinatewise coarsening preserves $3^d$-cube neighborhood membership `cubeNeighborhood`. -/
theorem mem_cubeNeighborhood_coarsenVertex {d : ℕ} {m' m'' : Fin d → ℤ}
    (h : m'' ∈ cubeNeighborhood m') :
    coarsenVertex m'' ∈ cubeNeighborhood (coarsenVertex m') := by
  rw [mem_cubeNeighborhood_iff] at h ⊢
  intro i; have hi := h i; rw [coarsenVertex_apply, coarsenVertex_apply]; omega

/-- When `ε i₀ = 0`, the two consecutive Kuhn vertices across coordinate `i₀` in
`subcubeIndex m ε` map to the same coarsened vertex. -/
theorem coarsenVertex_kuhnVertex_subcubeIndex_of_eq_zero {d : ℕ} (m : Fin d → ℤ)
    {ε : Fin d → Fin 2} {i₀ : Fin d} (hε : ε i₀ = 0) (σ : Equiv.Perm (Fin d)) :
    coarsenVertex (kuhnVertex (subcubeIndex m ε) σ (σ.symm i₀).castSucc) =
      coarsenVertex (kuhnVertex (subcubeIndex m ε) σ (σ.symm i₀).succ) := by
  ext i; simp only [coarsenVertex_apply, kuhnVertex_apply, subcubeIndex_apply]
  by_cases hi : i = i₀
  · subst hi; rw [hε]
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_castSucc, lt_irrefl, ↓reduceIte,
      Fin.val_succ, lt_add_one]
    omega
  · have hne : (σ.symm i : ℕ) ≠ (σ.symm i₀ : ℕ) := Fin.val_ne_of_ne (σ.symm.injective.ne hi)
    have hiff : ((σ.symm i : ℕ) < ((σ.symm i₀).castSucc : ℕ)) ↔
        ((σ.symm i : ℕ) < ((σ.symm i₀).succ : ℕ)) := by
      rw [Fin.val_castSucc, Fin.val_succ]; omega
    simp only [hiff]

/-- On every dyadic subcube with `ε ≠ fun _ ↦ 1`, the pulled-back labeling `s ∘ coarsenVertex`
has zero `cubeIndex`. -/
theorem cubeIndex_comp_coarsenVertex_subcubeIndex_of_ne_one {d : ℕ}
    (s : (Fin d → ℤ) → (Fin d → ℤ)) (m : Fin d → ℤ) {ε : Fin d → Fin 2} (hε : ε ≠ fun _ ↦ 1) :
    cubeIndex (s ∘ coarsenVertex) (subcubeIndex m ε) = 0 := by
  have hex : ∃ i₀ : Fin d, ε i₀ = 0 := by
    by_contra! hall; apply hε; ext i; have := hall i; have := (ε i).isLt; omega
  rcases hex with ⟨i₀, hi₀⟩
  refine Finset.sum_eq_zero fun σ _ ↦ mul_eq_zero_of_right _ ?_
  refine simplexDet_eq_zero_of_eq (p₁ := (σ.symm i₀).castSucc) (p₂ := (σ.symm i₀).succ)
    Fin.castSucc_lt_succ.ne ?_
  dsimp only [Function.comp_apply]
  rw [coarsenVertex_kuhnVertex_subcubeIndex_of_eq_zero m hi₀ σ]

/-- Coarsening a Kuhn vertex of the top-right subcube `subcubeIndex m (fun _ ↦ 1)` recovers the
corresponding Kuhn vertex of `m`. -/
@[simp, grind =] theorem coarsenVertex_kuhnVertex_subcubeIndex_one {d : ℕ} (m : Fin d → ℤ)
    (σ : Equiv.Perm (Fin d)) (r : Fin (d + 1)) :
    coarsenVertex (kuhnVertex (subcubeIndex m (fun _ ↦ 1)) σ r) = kuhnVertex m σ r := by
  ext i; simp only [coarsenVertex_apply, kuhnVertex_apply, subcubeIndex_apply, Fin.val_one,
    Nat.cast_one]
  split_ifs <;> omega

/-- Summing `cubeIndex (s ∘ coarsenVertex)` over all $2^d$ dyadic subcubes of `m` equals
`cubeIndex s m`. -/
theorem sum_subcubeIndex_cubeIndex_comp_coarsenVertex {d : ℕ}
    (s : (Fin d → ℤ) → (Fin d → ℤ)) (m : Fin d → ℤ) :
    (∑ ε : Fin d → Fin 2, cubeIndex (s ∘ coarsenVertex) (subcubeIndex m ε)) = cubeIndex s m := by
  rw [Finset.sum_eq_single (fun _ ↦ 1)]
  · rw [cubeIndex_apply, cubeIndex_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1; simp only [simplexDet_apply, facetDet_apply, Function.comp_apply]
    simp_rw [coarsenVertex_kuhnVertex_subcubeIndex_one]
  · exact fun _ _ hne ↦ cubeIndex_comp_coarsenVertex_subcubeIndex_of_ne_one s m hne
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Dyadic refinement of a finite set of cube indices $M$, replacing each $m \in M$ by its $2^d$
subcubes `subcubeIndex m ε`. -/
def cubicalRefine {d : ℕ} (M : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  M.biUnion fun m ↦ Finset.univ.image (subcubeIndex m)

/-- Definitional unfolding of `cubicalRefine`. -/
theorem cubicalRefine_def {d : ℕ} (M : Finset (Fin d → ℤ)) :
    cubicalRefine M = M.biUnion fun m ↦ Finset.univ.image (subcubeIndex m) := rfl

/-- Refining the empty cube set yields the empty cube set. -/
@[simp, grind =] theorem cubicalRefine_empty {d : ℕ} :
    cubicalRefine (∅ : Finset (Fin d → ℤ)) = ∅ := rfl

/-- A cube `m'` lies in `cubicalRefine M` iff its coarsening `coarsenVertex m'` lies in `M`. -/
@[simp, grind =] theorem mem_cubicalRefine_iff {d : ℕ} {M : Finset (Fin d → ℤ)}
    {m' : Fin d → ℤ} : m' ∈ cubicalRefine M ↔ coarsenVertex m' ∈ M := by
  simp only [cubicalRefine_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨m, hm, ε, hε⟩ ↦ hε ▸ by simpa using hm, fun hm ↦ ?_⟩
  obtain ⟨ε, hε⟩ := exists_subcubeIndex_coarsenVertex m'
  exact ⟨coarsenVertex m', hm, ε, hε⟩

/-- A cube `m'` lies in `cubicalRefine^[n] M` iff `coarsenVertex^[n] m'` lies in `M`. -/
@[simp, grind =] theorem mem_iterate_cubicalRefine_iff {d : ℕ} (M : Finset (Fin d → ℤ)) (n : ℕ)
    (m' : Fin d → ℤ) : m' ∈ cubicalRefine^[n] M ↔ coarsenVertex^[n] m' ∈ M := by
  induction n generalizing M with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (cubicalRefine M), mem_cubicalRefine_iff,
      Function.iterate_succ_apply' coarsenVertex n m']

/-- Summing `cubeIndex (s ∘ coarsenVertex)` over `cubicalRefine M` equals summing `cubeIndex s`
over $M$. -/
theorem sum_cubicalRefine_cubeIndex_comp_coarsenVertex {d : ℕ}
    (s : (Fin d → ℤ) → (Fin d → ℤ)) (M : Finset (Fin d → ℤ)) :
    ∑ m' ∈ cubicalRefine M, cubeIndex (s ∘ coarsenVertex) m' = ∑ m ∈ M, cubeIndex s m := by
  rw [cubicalRefine_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_image fun _ _ _ _ h ↦ subcubeIndex_injective m h,
      sum_subcubeIndex_cubeIndex_comp_coarsenVertex]
  · intro m₁ _ m₂ _ hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨ε₁, rfl⟩ ⟨ε₂, h₂⟩
    exact hne (by simpa using (congrArg coarsenVertex h₂).symm)

/-- If a vertex-labeling $s$ on cube $m$ agrees with `spernerVec ∘ F` for some $F$ with constant
sign ($\le 0$ or $> 0$) in coordinate $i_0$ on `InCubeVertices m`, then `cubeIndex s m = 0`. -/
theorem cubeIndex_eq_zero_of_spernerVec_const_sign {d : ℕ}
    {s : (Fin d → ℤ) → (Fin d → ℤ)} {m : Fin d → ℤ} (F : (Fin d → ℤ) → Fin d → ℝ) (i₀ : Fin d)
    (hs : ∀ v, InCubeVertices m v → s v = spernerVec (F v))
    (hsign : (∀ v, InCubeVertices m v → F v i₀ ≤ 0) ∨ (∀ v, InCubeVertices m v → 0 < F v i₀)) :
    cubeIndex s m = 0 := by
  rw [cubeIndex_congr hs, cubeIndex_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ mul_eq_zero_of_right _
    (simplexDet_spernerVec_eq_zero_of_const_coord i₀ ?_)
  exact hsign.imp (fun hle r ↦ hle _ (inCubeVertices_kuhnVertex m σ r))
    (fun hgt r ↦ hgt _ (inCubeVertices_kuhnVertex m σ r))

/-- Standard combinatorial Kuhn vertex-labeling on `Fin (d + 1)` associated to a permutation
`σ : Equiv.Perm (Fin d)`. -/
def stdKuhnLabel {d : ℕ} (σ : Equiv.Perm (Fin d)) (r : Fin (d + 1)) (i : Fin d) : ℤ :=
  if (σ.symm i : ℕ) < (r : ℕ) ∧ ∀ j : Fin d, i < j → ¬ ((σ.symm j : ℕ) < (r : ℕ)) then 1 else 0

/-- Definitional unfolding of `stdKuhnLabel`. -/
theorem stdKuhnLabel_def {d : ℕ} (σ : Equiv.Perm (Fin d)) (r : Fin (d + 1)) :
    stdKuhnLabel σ r = fun i ↦
      if (σ.symm i : ℕ) < (r : ℕ) ∧ ∀ j : Fin d, i < j → ¬ ((σ.symm j : ℕ) < (r : ℕ)) then 1
      else 0 := rfl

/-- Coordinatewise evaluation of `stdKuhnLabel`. -/
@[simp, grind =] theorem stdKuhnLabel_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (r : Fin (d + 1))
    (i : Fin d) : stdKuhnLabel σ r i =
      if (σ.symm i : ℕ) < (r : ℕ) ∧ ∀ j : Fin d, i < j → ¬ ((σ.symm j : ℕ) < (r : ℕ)) then 1
      else 0 := rfl

/-- The standard Kuhn label vanishes at vertex index `0`. -/
@[simp, grind =] theorem stdKuhnLabel_zero {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    stdKuhnLabel σ 0 = 0 := by ext i; simp

/-- For each `q : Fin d`, the maximum coordinate `j : Fin d` satisfying `(σ.symm j : ℕ) ≤ q`. -/
def stdKuhnMaxCoord {d : ℕ} (σ : Equiv.Perm (Fin d)) (q : Fin d) : Fin d :=
  (Finset.univ.filter fun j : Fin d ↦ (σ.symm j : ℕ) < (q.succ : ℕ)).max'
    ⟨σ q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.val_succ]⟩⟩

/-- Definitional unfolding of `stdKuhnMaxCoord`. -/
theorem stdKuhnMaxCoord_def {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    stdKuhnMaxCoord σ = fun q ↦
      (Finset.univ.filter fun j : Fin d ↦ (σ.symm j : ℕ) < (q.succ : ℕ)).max'
        ⟨σ q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.val_succ]⟩⟩ := rfl

/-- Pointwise evaluation of `stdKuhnMaxCoord`. -/
@[grind =] theorem stdKuhnMaxCoord_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (q : Fin d) :
    stdKuhnMaxCoord σ q =
      (Finset.univ.filter fun j : Fin d ↦ (σ.symm j : ℕ) < (q.succ : ℕ)).max'
        ⟨σ q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.val_succ]⟩⟩ := rfl

/-- At a nonzero Kuhn vertex `q.succ`, `stdKuhnLabel σ q.succ` is the unit vector at
`stdKuhnMaxCoord σ q`. -/
theorem stdKuhnLabel_succ_eq_single {d : ℕ} (σ : Equiv.Perm (Fin d)) (q : Fin d) :
    stdKuhnLabel σ q.succ = Pi.single (stdKuhnMaxCoord σ q) 1 := by
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ (σ.symm j : ℕ) < (q.succ : ℕ)
  have hne : S.Nonempty := ⟨σ q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.val_succ]⟩⟩
  have hg_mem : (σ.symm (stdKuhnMaxCoord σ q) : ℕ) < (q.succ : ℕ) :=
    (Finset.mem_filter.mp (S.max'_mem hne)).2
  have hg_max : ∀ j : Fin d, stdKuhnMaxCoord σ q < j → ¬ ((σ.symm j : ℕ) < (q.succ : ℕ)) :=
    fun j hj hlt ↦ not_le_of_gt hj (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩))
  ext i; rw [stdKuhnLabel_apply]
  by_cases hi : i = stdKuhnMaxCoord σ q
  · subst hi; rw [Pi.single_eq_same]
    exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hg_mem, hg_max⟩ hn
  · rw [Pi.single_eq_of_ne hi]
    refine ite_eq_right_iff.mpr fun ⟨hi_mem, hi_max⟩ ↦ ?_
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact False.elim (hi_max (stdKuhnMaxCoord σ q) hlt hg_mem)
    · exact False.elim (hg_max i hgt hi_mem)

/-- `stdKuhnMaxCoord σ` is monotone in `q : Fin d`. -/
theorem monotone_stdKuhnMaxCoord {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Monotone (stdKuhnMaxCoord σ) := fun _ _ hle ↦
  Finset.max'_subset _ fun _ hj ↦ by
    rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, lt_of_lt_of_le hj.2 (Nat.succ_le_succ hle)⟩

/-- `σ q` is bounded above by `stdKuhnMaxCoord σ q`. -/
theorem apply_le_stdKuhnMaxCoord {d : ℕ} (σ : Equiv.Perm (Fin d)) (q : Fin d) :
    σ q ≤ stdKuhnMaxCoord σ q :=
  Finset.le_max' _ (σ q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.val_succ]⟩)

/-- Pulling `stdKuhnMaxCoord σ q` back by `σ.symm` is at most `q`. -/
theorem symm_stdKuhnMaxCoord_le {d : ℕ} (σ : Equiv.Perm (Fin d)) (q : Fin d) :
    σ.symm (stdKuhnMaxCoord σ q) ≤ q :=
  Nat.le_of_lt_succ (Finset.mem_filter.mp
    (Finset.max'_mem (Finset.univ.filter fun j : Fin d ↦ (σ.symm j : ℕ) < (q.succ : ℕ))
      ⟨σ q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.val_succ]⟩⟩)).2

/-- For the identity permutation, `stdKuhnMaxCoord 1` is the identity on `Fin d`. -/
@[simp, grind =] theorem stdKuhnMaxCoord_one {d : ℕ} (q : Fin d) :
    stdKuhnMaxCoord (1 : Equiv.Perm (Fin d)) q = q :=
  le_antisymm (symm_stdKuhnMaxCoord_le 1 q) (apply_le_stdKuhnMaxCoord 1 q)

/-- If `stdKuhnMaxCoord σ` is injective, then `σ = 1`. -/
theorem eq_one_of_injective_stdKuhnMaxCoord {d : ℕ} {σ : Equiv.Perm (Fin d)}
    (hinj : Function.Injective (stdKuhnMaxCoord σ)) : σ = 1 := by
  have hid : stdKuhnMaxCoord σ = id :=
    ((monotone_stdKuhnMaxCoord σ).strictMono_of_injective hinj).eq_id
  ext q
  have h1 : σ q ≤ q := by simpa [hid] using apply_le_stdKuhnMaxCoord σ q
  have h2 : q ≤ σ q := by
    have := symm_stdKuhnMaxCoord_le σ (σ q)
    rwa [hid, id_eq, σ.symm_apply_apply] at this
  exact le_antisymm h1 h2

/-- `stdKuhnMaxCoord σ` is injective if and only if `σ = 1`. -/
@[simp, grind =] theorem injective_stdKuhnMaxCoord_iff {d : ℕ} {σ : Equiv.Perm (Fin d)} :
    Function.Injective (stdKuhnMaxCoord σ) ↔ σ = 1 :=
  ⟨eq_one_of_injective_stdKuhnMaxCoord, fun h ↦ by subst h; exact fun _ _ hq ↦ by simpa using hq⟩

/-- Evaluation of `simplexDet (stdKuhnLabel σ) id`: equal to $1$ if `σ = 1` and $0$ otherwise. -/
theorem simplexDet_stdKuhnLabel {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    simplexDet (stdKuhnLabel σ) id = if σ = 1 then 1 else 0 := by
  by_cases hσ : σ = 1
  · subst hσ; rw [ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn, simplexDet_apply, Fin.sum_univ_succ]
    have htail : (∑ q : Fin d, (-1 : ℤ) ^ (q.succ : ℕ) *
        facetDet (stdKuhnLabel 1) (id ∘ q.succ.succAbove)) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ mul_eq_zero_of_right _ ?_
      rw [facetDet_apply]
      let q₀ : Fin d := ⟨0, Nat.zero_lt_of_lt q.isLt⟩
      refine Matrix.det_eq_zero_of_row_eq_zero q₀ fun j ↦ ?_
      have hq₀ : q.succ.succAbove q₀ = 0 := by ext; simp [q₀, Fin.succAbove, Fin.lt_def]
      simp [hq₀]
    rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, facetDet_apply]
    have hmat : Matrix.of (fun q i : Fin d ↦ stdKuhnLabel 1 ((id ∘ Fin.succAbove 0) q) i) =
        (1 : Matrix (Fin d) (Fin d) ℤ) := by
      ext q i
      rw [Matrix.of_apply, Function.comp_apply, id_eq, Fin.succAbove_zero,
        stdKuhnLabel_succ_eq_single, stdKuhnMaxCoord_one]
      by_cases hqi : q = i
      · subst hqi; simp
      · rw [Pi.single_eq_of_ne (Ne.symm hqi), Matrix.one_apply_ne hqi]
    exact (congrArg Matrix.det hmat).trans Matrix.det_one
  · rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hσ]
    have hnot_inj : ¬ Function.Injective (stdKuhnMaxCoord σ) :=
      mt injective_stdKuhnMaxCoord_iff.mp hσ
    rcases Function.not_injective_iff.mp hnot_inj with ⟨q₁, q₂, heq, hne⟩
    refine simplexDet_eq_zero_of_eq (Fin.succ_injective _ |>.ne hne) ?_
    simp only [id_eq, stdKuhnLabel_succ_eq_single, heq]

/-- Under the unit-cube sign condition on `F`, the Sperner vector at `kuhnVertex m σ r` agrees
with `stdKuhnLabel σ r`. -/
theorem spernerVec_kuhnVertex_eq_stdKuhnLabel {d : ℕ} {m : Fin d → ℤ}
    {F : (Fin d → ℤ) → Fin d → ℝ}
    (hF : ∀ v, InCubeVertices m v → ∀ i : Fin d,
      (v i = m i → F v i ≤ 0) ∧ (v i = m i + 1 → 0 < F v i))
    (σ : Equiv.Perm (Fin d)) (r : Fin (d + 1)) :
    spernerVec (F (kuhnVertex m σ r)) = stdKuhnLabel σ r := by
  classical
  ext i; rw [spernerVec_def, stdKuhnLabel_apply]
  refine if_congr ⟨fun ⟨hpos, hmax⟩ ↦ ⟨?_, fun j hj hlt ↦ ?_⟩,
    fun ⟨hlt, hmax⟩ ↦ ⟨?_, fun j hj ↦ ?_⟩⟩ rfl rfl
  · by_contra hnot
    have h0 : kuhnVertex m σ r i = m i := kuhnVertex_of_le m σ (not_lt.mp hnot)
    exact not_lt_of_ge ((hF _ (inCubeVertices_kuhnVertex m σ r) i).1 h0) hpos
  · have h1 : kuhnVertex m σ r j = m j + 1 := kuhnVertex_of_lt m σ hlt
    exact not_lt_of_ge (hmax j hj) ((hF _ (inCubeVertices_kuhnVertex m σ r) j).2 h1)
  · have h1 : kuhnVertex m σ r i = m i + 1 := kuhnVertex_of_lt m σ hlt
    exact (hF _ (inCubeVertices_kuhnVertex m σ r) i).2 h1
  · have h0 : kuhnVertex m σ r j = m j := kuhnVertex_of_le m σ (not_lt.mp (hmax j hj))
    exact (hF _ (inCubeVertices_kuhnVertex m σ r) j).1 h0

/-- Unit-cube Sperner normalization: if on cube $m$, $F(v)_i \le 0$ whenever $v_i = m_i$ and
$0 < F(v)_i$ whenever $v_i = m_i + 1$, then `cubeIndex (fun v ↦ spernerVec (F v)) m = 1`. -/
theorem cubeIndex_eq_one_of_spernerVec_unit_cube {d : ℕ} {m : Fin d → ℤ}
    {F : (Fin d → ℤ) → Fin d → ℝ}
    (hF : ∀ v, InCubeVertices m v → ∀ i : Fin d,
      (v i = m i → F v i ≤ 0) ∧ (v i = m i + 1 → 0 < F v i)) :
    cubeIndex (fun v ↦ spernerVec (F v)) m = 1 := by
  have hdet : ∀ σ : Equiv.Perm (Fin d),
      simplexDet (fun v ↦ spernerVec (F v)) (kuhnVertex m σ) =
        simplexDet (stdKuhnLabel σ) id := fun σ ↦
    simplexDet_congr (s₁ := fun r ↦ spernerVec (F (kuhnVertex m σ r)))
      (s₂ := stdKuhnLabel σ) (v := id) (spernerVec_kuhnVertex_eq_stdKuhnLabel hF σ)
  rw [cubeIndex_apply]; simp_rw [hdet, simplexDet_stdKuhnLabel]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro σ _ hne; rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hne, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

end CubicalCoarseningAndUnitCubeNormalization

section CubeVertexWitnesses

/-- Satisfiability witness: $(1, 1)$ is a vertex of the unit cube at $0$ in dimension $2$. -/
theorem inCubeVertices_zero_one : InCubeVertices (0 : Fin 2 → ℤ) (fun _ ↦ 1) :=
  fun _ ↦ Or.inr rfl

/-- Non-tautology witness: $(2, 2)$ is not a vertex of the unit cube at $0$ in dimension $2$. -/
theorem not_inCubeVertices_zero_two :
    ¬ InCubeVertices (0 : Fin 2 → ℤ) (fun _ : Fin 2 ↦ (2 : ℤ)) := fun h ↦ by
  have h0 : (2 : ℤ) = 0 ∨ (2 : ℤ) = 0 + 1 := h 0; omega

end CubeVertexWitnesses

end Dynamics
