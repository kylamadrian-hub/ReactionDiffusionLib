module

public import PaperLib.Dynamics.FixedPoints.KuhnSimplex
public import PaperLib.Dynamics.FixedPoints.ProductDomain

/-!
# Product Multiplicativity of the Kuhn Cubical Sperner Index

This module proves that under `Fin.append` concatenation of grid vector fields
`F₁ : (Fin d₁ → ℤ) → (Fin d₁ → ℝ)` and `F₂ : (Fin d₂ → ℤ) → (Fin d₂ → ℝ)`, the Kuhn cubical Sperner
index `Dynamics.cubeIndex` on a product integer cube `Fin.append m₁ m₂` factors as the product of
the factor cube indices (`Dynamics.cubeIndex_spernerVec_finAppend`).

The proof decomposes non-degenerate $(d_1 + d_2)$-simplices in the Kuhn subdivision of
`Fin.append m₁ m₂` via the block-insertion permutations `Dynamics.insertBlockPerm k σ₁ σ₂`,
evaluates each block-inserted simplex determinant by lower-triangular block reindexing, and sums
over the insertion index `k : Fin (d₂ + 1)` using Laplace expansion along the unique zero row of
the second block.

## Main declarations

- `Dynamics.spernerVec_finAppend`, `Dynamics.spernerVec_finAppend_natAdd`: lexicographic block
  splitting of `Dynamics.spernerVec` on `Fin.append y₁ y₂`.
- `Dynamics.cubeIndex_dim_zero`: normalization `cubeIndex s m = 1` in dimension `0`.
- `Dynamics.kuhnVertex_insertBlockPerm_lt`, `Dynamics.kuhnVertex_insertBlockPerm_mid`,
  `Dynamics.kuhnVertex_insertBlockPerm_gt`: Kuhn simplex vertex decomposition under
  `Dynamics.insertBlockPerm`.
- `Dynamics.cubeIndex_spernerVec_finAppend`: product multiplicativity of the Kuhn cubical Sperner
  index across `Fin.append`.
- `Dynamics.exists_cubeIndex_spernerVec_finAppend_eq_neg_one`: concrete two-dimensional witness
  with factor cube indices `1` and `-1` multiplying to `-1`.
-/

@[expose] public section

namespace Dynamics

section ProductSpernerVectors

private lemma spernerVec_eq_zero_or_exists_single {d : ℕ} (y : Fin d → ℝ) :
    spernerVec y = 0 ∨ ∃ g : Fin d, spernerVec y = Pi.single g 1 := by
  by_cases hpos : ∃ i : Fin d, 0 < y i
  · rcases hpos with ⟨i, hi⟩
    exact Or.inr (exists_spernerVec_eq_single_of_pos hi)
  · push Not at hpos
    exact Or.inl (funext fun i ↦ spernerVec_eq_zero_of_nonpos (hpos i))

private lemma exists_max_pos_of_spernerVec_eq_single {d : ℕ} {y : Fin d → ℝ} {g : Fin d}
    (hg : spernerVec y = Pi.single g 1) :
    0 < y g ∧ ∀ j : Fin d, g < j → y j ≤ 0 := by
  classical
  have hg_pos : 0 < y g := by
    by_contra hle
    have h0 := spernerVec_eq_zero_of_nonpos (not_lt.mp hle)
    rw [hg, Pi.single_eq_same] at h0
    norm_num at h0
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ 0 < y j
  have hne : S.Nonempty := ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_pos⟩⟩
  let g_max : Fin d := S.max' hne
  have hmax_pos : 0 < y g_max := (Finset.mem_filter.mp (S.max'_mem hne)).2
  have hmax_hi : ∀ j : Fin d, g_max < j → y j ≤ 0 := fun j hj ↦ by
    by_contra hgt
    exact hj.not_ge (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩))
  have h1 : spernerVec y g_max = 1 := spernerVec_eq_one hmax_pos hmax_hi
  rw [hg] at h1
  have heq : g_max = g := by
    by_contra hne'
    rw [Pi.single_eq_of_ne hne'] at h1
    norm_num at h1
  exact ⟨hg_pos, heq ▸ hmax_hi⟩

/-- On a concatenated vector `Fin.append y₁ y₂`, `spernerVec` equals `Fin.append (spernerVec y₁) 0`
when `spernerVec y₂ = 0` and `Fin.append 0 (spernerVec y₂)` otherwise. -/
theorem spernerVec_finAppend {d₁ d₂ : ℕ} (y₁ : Fin d₁ → ℝ) (y₂ : Fin d₂ → ℝ)
    [Decidable (spernerVec y₂ = 0)] :
    spernerVec (Fin.append y₁ y₂) =
      if spernerVec y₂ = 0 then Fin.append (spernerVec y₁) 0
      else Fin.append 0 (spernerVec y₂) := by
  rcases spernerVec_eq_zero_or_exists_single y₂ with h0 | ⟨g₂, hg₂⟩
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h0 hnot]
    have hy₂ : ∀ j : Fin d₂, y₂ j ≤ 0 := fun j ↦ by
      by_contra hgt
      obtain ⟨g', hg'⟩ := exists_spernerVec_eq_single_of_pos (not_le.mp hgt)
      have := congrFun (h0.symm.trans hg') g'
      simp at this
    rcases spernerVec_eq_zero_or_exists_single y₁ with h0₁ | ⟨g₁, hg₁⟩
    · rw [h0₁]
      have hy₁ : ∀ i : Fin d₁, y₁ i ≤ 0 := fun i ↦ by
        by_contra hgt
        obtain ⟨g', hg'⟩ := exists_spernerVec_eq_single_of_pos (not_le.mp hgt)
        have := congrFun (h0₁.symm.trans hg') g'
        simp at this
      ext k
      rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective k with ⟨i | j, rfl⟩
      · have hle : Fin.append y₁ y₂ (Fin.castAdd d₂ i) ≤ 0 := by simp [hy₁ i]
        simpa using spernerVec_eq_zero_of_nonpos hle
      · have hle : Fin.append y₁ y₂ (Fin.natAdd d₁ j) ≤ 0 := by simp [hy₂ j]
        simpa using spernerVec_eq_zero_of_nonpos hle
    · obtain ⟨hg₁_pos, hg₁_max⟩ := exists_max_pos_of_spernerVec_eq_single hg₁
      have hg₁_pos' : 0 < Fin.append y₁ y₂ (Fin.castAdd d₂ g₁) := by simpa using hg₁_pos
      have h1 : spernerVec (Fin.append y₁ y₂) (Fin.castAdd d₂ g₁) = 1 := by
        refine spernerVec_eq_one hg₁_pos' fun k hk ↦ ?_
        rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective k with ⟨i | j, rfl⟩
        · simp only [finSumFinEquiv_apply_left, Fin.append_left] at hk ⊢
          exact hg₁_max i (by rw [Fin.lt_def] at hk ⊢; simpa using hk)
        · simp only [finSumFinEquiv_apply_right, Fin.append_right]
          exact hy₂ j
      obtain ⟨G, hG⟩ := exists_spernerVec_eq_single_of_pos hg₁_pos'
      have hGg : G = Fin.castAdd d₂ g₁ := by
        rw [hG] at h1
        by_contra hne'
        rw [Pi.single_eq_of_ne (Ne.symm hne')] at h1
        norm_num at h1
      rw [hG, hGg, hg₁]
      ext k
      rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective k with ⟨i | j, rfl⟩
      · simp [Pi.single_apply]
      · have hne_cast : Fin.natAdd d₁ j ≠ Fin.castAdd d₂ g₁ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne_cast]
  · have hne : spernerVec y₂ ≠ 0 := fun h0 ↦ by
      have := congrFun (hg₂.symm.trans h0) g₂
      simp at this
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne]
    obtain ⟨hg₂_pos, hg₂_max⟩ := exists_max_pos_of_spernerVec_eq_single hg₂
    have hg₂_pos' : 0 < Fin.append y₁ y₂ (Fin.natAdd d₁ g₂) := by simpa using hg₂_pos
    have h1 : spernerVec (Fin.append y₁ y₂) (Fin.natAdd d₁ g₂) = 1 := by
      refine spernerVec_eq_one hg₂_pos' fun k hk ↦ ?_
      rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective k with ⟨i | j, rfl⟩
      · have hk_val : d₁ + (g₂ : ℕ) < (i : ℕ) := by rw [Fin.lt_def] at hk; simpa using hk
        omega
      · simp only [finSumFinEquiv_apply_right, Fin.append_right] at hk ⊢
        exact hg₂_max j (by rw [Fin.lt_def] at hk ⊢; simpa using hk)
    obtain ⟨G, hG⟩ := exists_spernerVec_eq_single_of_pos hg₂_pos'
    have hGg : G = Fin.natAdd d₁ g₂ := by
      rw [hG] at h1
      by_contra hne'
      rw [Pi.single_eq_of_ne (Ne.symm hne')] at h1
      norm_num at h1
    rw [hG, hGg, hg₂]
    ext k
    rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective k with ⟨i | j, rfl⟩
    · have hne_cast : Fin.castAdd d₂ i ≠ Fin.natAdd d₁ g₂ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne_cast]
    · simp [Pi.single_apply, Fin.natAdd_inj]

/-- Evaluating `spernerVec (Fin.append y₁ y₂)` on a second-block coordinate `Fin.natAdd d₁ j`
agrees with `spernerVec y₂ j`. -/
@[simp, grind =]
theorem spernerVec_finAppend_natAdd {d₁ d₂ : ℕ} (y₁ : Fin d₁ → ℝ) (y₂ : Fin d₂ → ℝ)
    (j : Fin d₂) :
    spernerVec (Fin.append y₁ y₂) (Fin.natAdd d₁ j) = spernerVec y₂ j := by
  classical
  rw [spernerVec_finAppend]
  by_cases hz : spernerVec y₂ = 0 <;> simp [hz]

/-- In dimension `0`, the cubical Sperner index of any vertex labeling is `1`. -/
@[grind =]
theorem cubeIndex_dim_zero (s : (Fin 0 → ℤ) → (Fin 0 → ℤ)) (m : Fin 0 → ℤ) :
    cubeIndex s m = 1 := by
  rw [cubeIndex_apply, Finset.univ_unique, Finset.sum_singleton]
  have hd : (default : Equiv.Perm (Fin 0)) = 1 := Subsingleton.elim _ _
  rw [hd, Equiv.Perm.sign_one, Units.val_one, one_mul, simplexDet_apply, Fin.sum_univ_one,
    Fin.val_zero, pow_zero, one_mul, facetDet_apply]
  exact Matrix.det_isEmpty

end ProductSpernerVectors

section BlockPermutationVertices

/-- For vertex index `p < k`, `kuhnVertex (Fin.append m₁ m₂) (insertBlockPerm k σ₁ σ₂) p` keeps the
first block at `m₁` and advances the second block along `kuhnVertex m₂ σ₂`. -/
theorem kuhnVertex_insertBlockPerm_lt {d₁ d₂ : ℕ} (k : Fin (d₂ + 1))
    (σ₁ : Equiv.Perm (Fin d₁)) (σ₂ : Equiv.Perm (Fin d₂))
    (m₁ : Fin d₁ → ℤ) (m₂ : Fin d₂ → ℤ) {p : Fin (d₁ + d₂ + 1)} (hp : (p : ℕ) < (k : ℕ)) :
    kuhnVertex (Fin.append m₁ m₂) (insertBlockPerm k σ₁ σ₂) p =
      Fin.append m₁ (kuhnVertex m₂ σ₂ ⟨(p : ℕ), lt_trans hp k.isLt⟩) := by
  ext x
  rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective x with ⟨i | j, rfl⟩
  · have hle : (p : ℕ) ≤ ((insertBlockPerm k σ₁ σ₂).symm (Fin.castAdd d₂ i) : ℕ) := by
      rw [insertBlockPerm_symm_castAdd]; omega
    rw [finSumFinEquiv_apply_left, kuhnVertex_of_le _ _ hle, Fin.append_left, Fin.append_left]
  · simp only [finSumFinEquiv_apply_right, Fin.append_right, kuhnVertex_apply,
      insertBlockPerm_symm_natAdd]
    congr 1; refine if_congr ?_ rfl rfl
    split_ifs with hj <;> omega

/-- At intermediate vertex index `k + q` (`q : Fin (d₁ + 1)`),
`kuhnVertex (Fin.append m₁ m₂) (insertBlockPerm k σ₁ σ₂)` pairs `kuhnVertex m₁ σ₁ q` with the
frozen second-block vertex `kuhnVertex m₂ σ₂ k`. -/
theorem kuhnVertex_insertBlockPerm_mid {d₁ d₂ : ℕ} (k : Fin (d₂ + 1))
    (σ₁ : Equiv.Perm (Fin d₁)) (σ₂ : Equiv.Perm (Fin d₂))
    (m₁ : Fin d₁ → ℤ) (m₂ : Fin d₂ → ℤ) (q : Fin (d₁ + 1)) :
    kuhnVertex (Fin.append m₁ m₂) (insertBlockPerm k σ₁ σ₂)
      ⟨(k : ℕ) + (q : ℕ), by have := k.isLt; have := q.isLt; omega⟩ =
      Fin.append (kuhnVertex m₁ σ₁ q) (kuhnVertex m₂ σ₂ k) := by
  ext x
  rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective x with ⟨i | j, rfl⟩
  · simp only [finSumFinEquiv_apply_left, Fin.append_left, kuhnVertex_apply,
      insertBlockPerm_symm_castAdd]
    congr 1; refine if_congr ?_ rfl rfl; omega
  · simp only [finSumFinEquiv_apply_right, Fin.append_right, kuhnVertex_apply,
      insertBlockPerm_symm_natAdd]
    congr 1; refine if_congr ?_ rfl rfl
    have := q.isLt; split_ifs with hj <;> omega

/-- For `k < r`, `kuhnVertex (Fin.append m₁ m₂) (insertBlockPerm k σ₁ σ₂)` at `d₁ + r` saturates
the first block at `m₁ + 1` and advances the second block to `kuhnVertex m₂ σ₂ r`. -/
theorem kuhnVertex_insertBlockPerm_gt {d₁ d₂ : ℕ} (k : Fin (d₂ + 1))
    (σ₁ : Equiv.Perm (Fin d₁)) (σ₂ : Equiv.Perm (Fin d₂))
    (m₁ : Fin d₁ → ℤ) (m₂ : Fin d₂ → ℤ) {r : Fin (d₂ + 1)} (hr : (k : ℕ) < (r : ℕ)) :
    kuhnVertex (Fin.append m₁ m₂) (insertBlockPerm k σ₁ σ₂)
      ⟨d₁ + (r : ℕ), by have := r.isLt; omega⟩ =
      Fin.append (fun i ↦ m₁ i + 1) (kuhnVertex m₂ σ₂ r) := by
  ext x
  rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective x with ⟨i | j, rfl⟩
  · have hlt : ((insertBlockPerm k σ₁ σ₂).symm (Fin.castAdd d₂ i) : ℕ) <
        (⟨d₁ + (r : ℕ), by have := r.isLt; omega⟩ : Fin (d₁ + d₂ + 1)) := by
      rw [insertBlockPerm_symm_castAdd]; have := (σ₁.symm i).isLt; dsimp; omega
    rw [finSumFinEquiv_apply_left, kuhnVertex_of_lt _ _ hlt, Fin.append_left, Fin.append_left]
  · simp only [finSumFinEquiv_apply_right, Fin.append_right, kuhnVertex_apply,
      insertBlockPerm_symm_natAdd]
    congr 1; refine if_congr ?_ rfl rfl
    split_ifs with hj <;> omega

end BlockPermutationVertices

section SimplexDeterminantBlockFactorization

private lemma finAppend_comp_castAdd {α : Type*} {d₁ d₂ : ℕ} (u : Fin d₁ → α) (w : Fin d₂ → α) :
    Fin.append u w ∘ Fin.castAdd d₂ = u := by ext; simp
private lemma finAppend_comp_natAdd {α : Type*} {d₁ d₂ : ℕ} (u : Fin d₁ → α) (w : Fin d₂ → α) :
    Fin.append u w ∘ Fin.natAdd d₁ = w := by ext; simp

private lemma kuhnVertex_insertBlockPerm_inr_natAdd {d₁ d₂ : ℕ} (k : Fin (d₂ + 1))
    (σ₁ : Equiv.Perm (Fin d₁)) (σ₂ : Equiv.Perm (Fin d₂))
    (m₁ : Fin d₁ → ℤ) (m₂ : Fin d₂ → ℤ) (r' : Fin d₂) :
    let hdim : d₁ + 1 + d₂ = d₁ + d₂ + 1 := by omega
    let rowPerm : Equiv.Perm (Fin (d₁ + 1 + d₂)) := insertBlockPerm k 1 1
    let e_row : Fin (d₁ + 1) ⊕ Fin d₂ ≃ Fin (d₁ + d₂ + 1) :=
      (finSumFinEquiv (m := d₁ + 1) (n := d₂)).trans (rowPerm.symm.trans (finCongr hdim))
    kuhnVertex (Fin.append m₁ m₂) (insertBlockPerm k σ₁ σ₂) (e_row (Sum.inr r')) ∘ Fin.natAdd d₁ =
      kuhnVertex m₂ σ₂ (k.succAbove r') := by
  intro hdim rowPerm e_row
  have hval : (e_row (Sum.inr r') : ℕ) =
      if (r' : ℕ) < (k : ℕ) then (r' : ℕ) else (r' : ℕ) + (d₁ + 1) :=
    insertBlockPerm_symm_natAdd k (1 : Equiv.Perm (Fin (d₁ + 1))) (1 : Equiv.Perm (Fin d₂)) r'
  by_cases hr' : (r' : ℕ) < (k : ℕ)
  · have hp : e_row (Sum.inr r') = ⟨(r' : ℕ), lt_of_lt_of_le (lt_trans hr' k.isLt) (by omega)⟩ :=
      Fin.ext (by simp [hval, hr'])
    have hsa : k.succAbove r' = ⟨(r' : ℕ), lt_trans hr' k.isLt⟩ := by
      ext; rw [Fin.succAbove_of_castSucc_lt k r' (Fin.lt_def.mpr hr'), Fin.val_castSucc]
    rw [hp, hsa, kuhnVertex_insertBlockPerm_lt k σ₁ σ₂ m₁ m₂ (by simpa using hr'),
      finAppend_comp_natAdd]
  · have hsa_eq : k.succAbove r' = r'.succ :=
      Fin.succAbove_of_le_castSucc k r' (Fin.le_def.mpr (not_lt.mp hr'))
    have hsa_lt : (k : ℕ) < (k.succAbove r' : ℕ) := by rw [hsa_eq, Fin.val_succ]; omega
    have hsa_val : (k.succAbove r' : ℕ) = (r' : ℕ) + 1 := by rw [hsa_eq, Fin.val_succ]
    have hp : e_row (Sum.inr r') = ⟨d₁ + (k.succAbove r' : ℕ), by
        have := (k.succAbove r').isLt; omega⟩ := by
      apply Fin.ext
      rw [hval, ite_eq_right_iff.mpr fun h ↦ absurd h hr']
      dsimp; omega
    rw [hp, kuhnVertex_insertBlockPerm_gt k σ₁ σ₂ m₁ m₂ hsa_lt, finAppend_comp_natAdd]

private lemma simplexDet_insertBlockPerm {d₁ d₂ : ℕ} (hd₁ : 0 < d₁)
    (F₁ : (Fin d₁ → ℤ) → (Fin d₁ → ℝ)) (F₂ : (Fin d₂ → ℤ) → (Fin d₂ → ℝ))
    (m₁ : Fin d₁ → ℤ) (m₂ : Fin d₂ → ℤ) (k : Fin (d₂ + 1))
    (σ₁ : Equiv.Perm (Fin d₁)) (σ₂ : Equiv.Perm (Fin d₂))
    [Decidable (spernerVec (F₂ (kuhnVertex m₂ σ₂ k)) = 0)] :
    simplexDet
      (fun v ↦ spernerVec (Fin.append (F₁ (v ∘ Fin.castAdd d₂)) (F₂ (v ∘ Fin.natAdd d₁))))
      (kuhnVertex (Fin.append m₁ m₂) (insertBlockPerm k σ₁ σ₂)) =
      if spernerVec (F₂ (kuhnVertex m₂ σ₂ k)) = 0 then
        (-1 : ℤ) ^ ((k : ℕ) * (d₁ + 1)) *
          simplexDet (fun u ↦ spernerVec (F₁ u)) (kuhnVertex m₁ σ₁) *
          facetDet (fun w ↦ spernerVec (F₂ w)) (kuhnVertex m₂ σ₂ ∘ k.succAbove)
      else 0 := by
  classical
  let s₁ : (Fin d₁ → ℤ) → (Fin d₁ → ℤ) := fun u ↦ spernerVec (F₁ u)
  let s₂ : (Fin d₂ → ℤ) → (Fin d₂ → ℤ) := fun w ↦ spernerVec (F₂ w)
  let s : (Fin (d₁ + d₂) → ℤ) → (Fin (d₁ + d₂) → ℤ) :=
    fun v ↦ spernerVec (Fin.append (F₁ (v ∘ Fin.castAdd d₂)) (F₂ (v ∘ Fin.natAdd d₁)))
  let u := kuhnVertex m₁ σ₁
  let w := kuhnVertex m₂ σ₂
  let v := kuhnVertex (Fin.append m₁ m₂) (insertBlockPerm k σ₁ σ₂)
  by_cases hwk : s₂ (w k) = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hwk h, simplexDet_eq_det]
    let M : Matrix (Fin (d₁ + d₂ + 1)) (Fin (d₁ + d₂ + 1)) ℤ :=
      Matrix.of fun p j ↦ Fin.cases (1 : ℤ) (s (v p)) j
    have hdim : d₁ + 1 + d₂ = d₁ + d₂ + 1 := by omega
    let e_col : Fin (d₁ + 1) ⊕ Fin d₂ ≃ Fin (d₁ + d₂ + 1) :=
      (finSumFinEquiv (m := d₁ + 1) (n := d₂)).trans (finCongr hdim)
    let rowPerm : Equiv.Perm (Fin (d₁ + 1 + d₂)) := insertBlockPerm k 1 1
    let e_row : Fin (d₁ + 1) ⊕ Fin d₂ ≃ Fin (d₁ + d₂ + 1) :=
      (finSumFinEquiv (m := d₁ + 1) (n := d₂)).trans (rowPerm.symm.trans (finCongr hdim))
    have hdet_reind := Matrix.det_reindex e_row.symm e_col.symm M
    have hperm_eq : e_col.symm.trans e_row.symm.symm =
        (finCongr hdim).permCongr rowPerm.symm := by
      ext x; simp [e_col, e_row, Equiv.permCongr_apply]
    have hsign_reind : (Equiv.Perm.sign (e_col.symm.trans e_row.symm.symm) : ℤ) =
        (-1 : ℤ) ^ ((k : ℕ) * (d₁ + 1)) := by
      rw [hperm_eq, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_symm]
      simp [rowPerm]
    let A : Matrix (Fin (d₁ + 1)) (Fin (d₁ + 1)) ℤ :=
      Matrix.of fun q j ↦ Fin.cases (1 : ℤ) (s₁ (u q)) j
    let C : Matrix (Fin d₂) (Fin (d₁ + 1)) ℤ :=
      Matrix.of fun r' j ↦ M (e_row (Sum.inr r')) (e_col (Sum.inl j))
    let D : Matrix (Fin d₂) (Fin d₂) ℤ :=
      Matrix.of fun r' j ↦ s₂ (w (k.succAbove r')) j
    have hcol_inl : ∀ j : Fin (d₁ + 1), (e_col (Sum.inl j) : Fin (d₁ + d₂ + 1)) =
        Fin.cases 0 (fun i : Fin d₁ ↦ (Fin.castAdd d₂ i).succ) j := by
      intro j; cases j using Fin.cases <;> (ext; simp [e_col])
    have hcol_inr : ∀ j : Fin d₂,
        (e_col (Sum.inr j) : Fin (d₁ + d₂ + 1)) = (Fin.natAdd d₁ j).succ := fun j ↦ by
      ext; simp [e_col]; omega
    have hrow_inl : ∀ q : Fin (d₁ + 1),
        e_row (Sum.inl q) = ⟨(k : ℕ) + (q : ℕ), by have := k.isLt; have := q.isLt; omega⟩ :=
      fun q ↦ Fin.ext (insertBlockPerm_symm_castAdd k
        (1 : Equiv.Perm (Fin (d₁ + 1))) (1 : Equiv.Perm (Fin d₂)) q)
    have hblocks : Matrix.reindex e_row.symm e_col.symm M = Matrix.fromBlocks A 0 C D := by
      ext (q | r') (j | j')
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₁, M, A, Matrix.of_apply, hrow_inl, hcol_inl]
        cases j using Fin.cases with
        | zero => rfl
        | succ i =>
          rw [Fin.cases_succ]
          dsimp only [v]
          rw [kuhnVertex_insertBlockPerm_mid k σ₁ σ₂ m₁ m₂ q]
          dsimp [s, s₁]
          rw [finAppend_comp_castAdd, finAppend_comp_natAdd, spernerVec_finAppend,
            ite_eq_left_iff.mpr fun h ↦ absurd hwk h]
          simp [u]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, M, Matrix.of_apply, hrow_inl, hcol_inr,
          Fin.cases_succ]
        dsimp only [v]
        rw [kuhnVertex_insertBlockPerm_mid k σ₁ σ₂ m₁ m₂ q]
        dsimp [s]
        rw [finAppend_comp_natAdd, spernerVec_finAppend_natAdd]
        exact congrFun hwk j'
      · rfl
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₂, M, D, Matrix.of_apply, hcol_inr, Fin.cases_succ]
        dsimp [s, s₂, v]
        rw [spernerVec_finAppend_natAdd, kuhnVertex_insertBlockPerm_inr_natAdd k σ₁ σ₂ m₁ m₂ r']
    have hdetA : A.det = simplexDet s₁ u := (simplexDet_eq_det s₁ u).symm
    have hdetD : D.det = facetDet s₂ (w ∘ k.succAbove) := (facetDet_apply s₂ (w ∘ k.succAbove)).symm
    rw [hblocks, Matrix.det_fromBlocks_zero₁₂, Int.cast_id, hsign_reind, hdetA, hdetD] at hdet_reind
    have hsign_sq : (-1 : ℤ) ^ ((k : ℕ) * (d₁ + 1)) * (-1 : ℤ) ^ ((k : ℕ) * (d₁ + 1)) = 1 := by
      rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
    calc M.det = (-1 : ℤ) ^ ((k : ℕ) * (d₁ + 1)) *
          ((-1 : ℤ) ^ ((k : ℕ) * (d₁ + 1)) * M.det) := by
          rw [← mul_assoc, hsign_sq, one_mul]
      _ = (-1 : ℤ) ^ ((k : ℕ) * (d₁ + 1)) *
          (simplexDet s₁ u * facetDet s₂ (w ∘ k.succAbove)) := by rw [← hdet_reind]
      _ = (-1 : ℤ) ^ ((k : ℕ) * (d₁ + 1)) * simplexDet s₁ u *
          facetDet s₂ (w ∘ k.succAbove) := by ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwk]
    let q₀ : Fin (d₁ + 1) := 0
    let q₁ : Fin (d₁ + 1) := ⟨1, Nat.succ_lt_succ hd₁⟩
    let p₀ : Fin (d₁ + d₂ + 1) := ⟨(k : ℕ) + (q₀ : ℕ), by have := k.isLt; have := q₀.isLt; omega⟩
    let p₁ : Fin (d₁ + d₂ + 1) := ⟨(k : ℕ) + (q₁ : ℕ), by have := k.isLt; have := q₁.isLt; omega⟩
    refine simplexDet_eq_zero_of_eq (p₁ := p₀) (p₂ := p₁)
      (by intro h; have := congrArg Fin.val h; simp [p₀, p₁, q₀, q₁] at this) ?_
    rw [kuhnVertex_insertBlockPerm_mid k σ₁ σ₂ m₁ m₂ q₀,
      kuhnVertex_insertBlockPerm_mid k σ₁ σ₂ m₁ m₂ q₁, finAppend_comp_natAdd,
      finAppend_comp_natAdd, spernerVec_finAppend, spernerVec_finAppend,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hwk),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hwk)]

end SimplexDeterminantBlockFactorization

section SumOverBlockInsertionPositions

private lemma sum_insertBlockPerm_over_k {d₁ d₂ : ℕ} (hd₁ : 0 < d₁)
    (F₁ : (Fin d₁ → ℤ) → (Fin d₁ → ℝ)) (F₂ : (Fin d₂ → ℤ) → (Fin d₂ → ℝ))
    (m₁ : Fin d₁ → ℤ) (m₂ : Fin d₂ → ℤ)
    (σ₁ : Equiv.Perm (Fin d₁)) (σ₂ : Equiv.Perm (Fin d₂)) :
    (∑ k : Fin (d₂ + 1),
      (Equiv.Perm.sign (insertBlockPerm k σ₁ σ₂) : ℤ) *
        simplexDet
          (fun v ↦ spernerVec (Fin.append (F₁ (v ∘ Fin.castAdd d₂)) (F₂ (v ∘ Fin.natAdd d₁))))
          (kuhnVertex (Fin.append m₁ m₂) (insertBlockPerm k σ₁ σ₂))) =
      ((Equiv.Perm.sign σ₁ : ℤ) * simplexDet (fun u ↦ spernerVec (F₁ u)) (kuhnVertex m₁ σ₁)) *
        ((Equiv.Perm.sign σ₂ : ℤ) * simplexDet (fun w ↦ spernerVec (F₂ w)) (kuhnVertex m₂ σ₂)) := by
  classical
  let s₁ : (Fin d₁ → ℤ) → (Fin d₁ → ℤ) := fun u ↦ spernerVec (F₁ u)
  let s₂ : (Fin d₂ → ℤ) → (Fin d₂ → ℤ) := fun w ↦ spernerVec (F₂ w)
  let u := kuhnVertex m₁ σ₁
  let w := kuhnVertex m₂ σ₂
  have hterm : ∀ k : Fin (d₂ + 1),
      (Equiv.Perm.sign (insertBlockPerm k σ₁ σ₂) : ℤ) *
        simplexDet
          (fun v ↦ spernerVec (Fin.append (F₁ (v ∘ Fin.castAdd d₂)) (F₂ (v ∘ Fin.natAdd d₁))))
          (kuhnVertex (Fin.append m₁ m₂) (insertBlockPerm k σ₁ σ₂)) =
      ((Equiv.Perm.sign σ₁ : ℤ) * simplexDet s₁ u) * ((Equiv.Perm.sign σ₂ : ℤ) *
        (if s₂ (w k) = 0 then (-1 : ℤ) ^ (k : ℕ) * facetDet s₂ (w ∘ k.succAbove) else 0)) := by
    intro k
    rw [sign_insertBlockPerm, simplexDet_insertBlockPerm hd₁]
    by_cases hwk : s₂ (w k) = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hwk h, ite_eq_left_iff.mpr fun h ↦ absurd hwk h]
      have hpow : (-1 : ℤ) ^ ((k : ℕ) * d₁) * (-1 : ℤ) ^ ((k : ℕ) * (d₁ + 1)) =
          (-1 : ℤ) ^ (k : ℕ) := by
        have hexp : (k : ℕ) * d₁ + (k : ℕ) * (d₁ + 1) = 2 * ((k : ℕ) * d₁) + (k : ℕ) := by ring
        rw [← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      calc ((-1 : ℤ) ^ ((k : ℕ) * d₁) * (Equiv.Perm.sign σ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) *
            ((-1 : ℤ) ^ ((k : ℕ) * (d₁ + 1)) * simplexDet s₁ u *
              facetDet s₂ (w ∘ k.succAbove)) =
              ((-1 : ℤ) ^ ((k : ℕ) * d₁) * (-1 : ℤ) ^ ((k : ℕ) * (d₁ + 1))) *
                ((Equiv.Perm.sign σ₁ : ℤ) * simplexDet s₁ u) *
                ((Equiv.Perm.sign σ₂ : ℤ) * facetDet s₂ (w ∘ k.succAbove)) := by ring
        _ = ((Equiv.Perm.sign σ₁ : ℤ) * simplexDet s₁ u) *
              ((Equiv.Perm.sign σ₂ : ℤ) * ((-1 : ℤ) ^ (k : ℕ) *
                facetDet s₂ (w ∘ k.succAbove))) := by rw [hpow]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hwk, mul_zero, mul_zero, mul_zero]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  suffices hsum : (∑ k : Fin (d₂ + 1),
      if s₂ (w k) = 0 then (-1 : ℤ) ^ (k : ℕ) * facetDet s₂ (w ∘ k.succAbove) else 0) =
      simplexDet s₂ w by
    rw [hsum]
  let Z0 : Finset (Fin (d₂ + 1)) := Finset.univ.filter fun k ↦ s₂ (w k) = 0
  rcases Nat.lt_trichotomy Z0.card 1 with hcard0 | hcard1 | hcard2
  · have hZ0 : Z0 = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hcard0)
    have hall_ne : ∀ k : Fin (d₂ + 1), s₂ (w k) ≠ 0 := fun k hk ↦ by
      have hmem : k ∈ Z0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      rw [hZ0] at hmem; exact Finset.notMem_empty k hmem
    have hlhs : (∑ k : Fin (d₂ + 1),
        if s₂ (w k) = 0 then (-1 : ℤ) ^ (k : ℕ) * facetDet s₂ (w ∘ k.succAbove) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hk ↦ absurd hk (hall_ne k)
    have hex : ∀ k : Fin (d₂ + 1), ∃ g : Fin d₂, s₂ (w k) = Pi.single g 1 := fun k ↦
      (spernerVec_eq_zero_or_exists_single (F₂ (w k))).resolve_left (hall_ne k)
    choose g hg using hex
    obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    rw [hlhs, simplexDet_eq_zero_of_eq hne (by rw [hg k₁, hg k₂, heq])]
  · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard1
    have hk₀_mem : k₀ ∈ Z0 := by rw [hk₀]; exact Finset.mem_singleton_self k₀
    have hk₀_zero : s₂ (w k₀) = 0 := (Finset.mem_filter.mp hk₀_mem).2
    have hne_zero : ∀ k : Fin (d₂ + 1), k ≠ k₀ → s₂ (w k) ≠ 0 := fun k hk h0 ↦
      hk (Finset.mem_singleton.mp (hk₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
    have hlhs : (∑ k : Fin (d₂ + 1),
        if s₂ (w k) = 0 then (-1 : ℤ) ^ (k : ℕ) * facetDet s₂ (w ∘ k.succAbove) else 0) =
        (-1 : ℤ) ^ (k₀ : ℕ) * facetDet s₂ (w ∘ k₀.succAbove) := by
      rw [Finset.sum_eq_single k₀]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd hk₀_zero h
      · exact fun k _ hk ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (hne_zero k hk)
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hlhs, simplexDet_apply, Finset.sum_eq_single k₀]
    · intro k _ hk
      obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hk.symm
      refine mul_eq_zero_of_right _ ?_
      rw [facetDet_apply]
      exact Matrix.det_eq_zero_of_row_eq_zero r' fun _ ↦ by
        simp [Function.comp_apply, hr', hk₀_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp hcard2
    have hz₁ : s₂ (w k₁) = 0 := (Finset.mem_filter.mp hk₁).2
    have hz₂ : s₂ (w k₂) = 0 := (Finset.mem_filter.mp hk₂).2
    have hlhs : (∑ k : Fin (d₂ + 1),
        if s₂ (w k) = 0 then (-1 : ℤ) ^ (k : ℕ) * facetDet s₂ (w ∘ k.succAbove) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : s₂ (w k) = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
        by_cases hkk₁ : k = k₁
        · subst hkk₁
          obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hne.symm
          refine mul_eq_zero_of_right _ ?_; rw [facetDet_apply]
          exact Matrix.det_eq_zero_of_row_eq_zero r' fun _ ↦ by
            simp [Function.comp_apply, hr', hz₂]
        · obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq (Ne.symm hkk₁)
          refine mul_eq_zero_of_right _ ?_; rw [facetDet_apply]
          exact Matrix.det_eq_zero_of_row_eq_zero r' fun _ ↦ by
            simp [Function.comp_apply, hr', hz₁]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hk
    rw [hlhs, simplexDet_eq_zero_of_eq hne (hz₁.trans hz₂.symm)]

end SumOverBlockInsertionPositions

section NonzeroSimplexBlockCharacterization

private noncomputable def zeroSecondBlockPositions {d₁ d₂ : ℕ}
    (F₂ : (Fin d₂ → ℤ) → (Fin d₂ → ℝ)) (m₁ : Fin d₁ → ℤ) (m₂ : Fin d₂ → ℤ)
    (σ : Equiv.Perm (Fin (d₁ + d₂))) : Finset (Fin (d₁ + d₂ + 1)) := by
  classical
  exact Finset.univ.filter fun p ↦
    spernerVec (F₂ (kuhnVertex (Fin.append m₁ m₂) σ p ∘ Fin.natAdd d₁)) = 0

private lemma mem_zeroSecondBlockPositions_iff {d₁ d₂ : ℕ}
    {F₂ : (Fin d₂ → ℤ) → (Fin d₂ → ℝ)} {m₁ : Fin d₁ → ℤ} {m₂ : Fin d₂ → ℤ}
    {σ : Equiv.Perm (Fin (d₁ + d₂))} {p : Fin (d₁ + d₂ + 1)} :
    p ∈ zeroSecondBlockPositions F₂ m₁ m₂ σ ↔
      spernerVec (F₂ (kuhnVertex (Fin.append m₁ m₂) σ p ∘ Fin.natAdd d₁)) = 0 := by
  classical simp [zeroSecondBlockPositions]

private lemma spernerVec_finAppend_kuhnVertex_ne {d₁ d₂ : ℕ}
    {F₁ : (Fin d₁ → ℤ) → (Fin d₁ → ℝ)} {F₂ : (Fin d₂ → ℤ) → (Fin d₂ → ℝ)}
    {m₁ : Fin d₁ → ℤ} {m₂ : Fin d₂ → ℤ} {σ : Equiv.Perm (Fin (d₁ + d₂))}
    (hdet : simplexDet
      (fun v ↦ spernerVec (Fin.append (F₁ (v ∘ Fin.castAdd d₂)) (F₂ (v ∘ Fin.natAdd d₁))))
      (kuhnVertex (Fin.append m₁ m₂) σ) ≠ 0)
    {p₁ p₂ : Fin (d₁ + d₂ + 1)} (hne : p₁ ≠ p₂) :
    spernerVec (Fin.append (F₁ (kuhnVertex (Fin.append m₁ m₂) σ p₁ ∘ Fin.castAdd d₂))
        (F₂ (kuhnVertex (Fin.append m₁ m₂) σ p₁ ∘ Fin.natAdd d₁))) ≠
      spernerVec (Fin.append (F₁ (kuhnVertex (Fin.append m₁ m₂) σ p₂ ∘ Fin.castAdd d₂))
        (F₂ (kuhnVertex (Fin.append m₁ m₂) σ p₂ ∘ Fin.natAdd d₁))) :=
  fun heq ↦ hdet (simplexDet_eq_zero_of_eq hne heq)

private lemma card_zeroSecondBlockPositions_eq {d₁ d₂ : ℕ}
    (F₁ : (Fin d₁ → ℤ) → (Fin d₁ → ℝ)) (F₂ : (Fin d₂ → ℤ) → (Fin d₂ → ℝ))
    (m₁ : Fin d₁ → ℤ) (m₂ : Fin d₂ → ℤ) {σ : Equiv.Perm (Fin (d₁ + d₂))}
    (hdet : simplexDet
      (fun v ↦ spernerVec (Fin.append (F₁ (v ∘ Fin.castAdd d₂)) (F₂ (v ∘ Fin.natAdd d₁))))
      (kuhnVertex (Fin.append m₁ m₂) σ) ≠ 0) :
    (zeroSecondBlockPositions F₂ m₁ m₂ σ).card = d₁ + 1 := by
  classical
  let v := kuhnVertex (Fin.append m₁ m₂) σ
  let Z := zeroSecondBlockPositions F₂ m₁ m₂ σ
  let Zc : Finset (Fin (d₁ + d₂ + 1)) := Finset.univ \ Z
  have hcard_sum : Z.card + Zc.card = d₁ + d₂ + 1 := by
    have hdisj : Disjoint Z Zc := disjoint_sdiff_self_right
    have hunion : Z ∪ Zc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Z)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hZc_le : Zc.card ≤ d₂ := by
    have hex : ∀ p : Zc, ∃ g : Fin d₂, spernerVec (F₂ (v p.1 ∘ Fin.natAdd d₁)) = Pi.single g 1 :=
      fun p ↦ (spernerVec_eq_zero_or_exists_single _).resolve_left
        (mem_zeroSecondBlockPositions_iff.not.mp (Finset.mem_sdiff.mp p.2).2)
    choose g hg using hex
    have hinj : Function.Injective g := fun p₁ p₂ hgp ↦ by
      by_contra hne
      have hz₁ : spernerVec (F₂ (v p₁.1 ∘ Fin.natAdd d₁)) ≠ 0 :=
        mem_zeroSecondBlockPositions_iff.not.mp (Finset.mem_sdiff.mp p₁.2).2
      have hz₂ : spernerVec (F₂ (v p₂.1 ∘ Fin.natAdd d₁)) ≠ 0 :=
        mem_zeroSecondBlockPositions_iff.not.mp (Finset.mem_sdiff.mp p₂.2).2
      refine spernerVec_finAppend_kuhnVertex_ne hdet (Subtype.coe_ne_coe.mpr hne) ?_
      rw [spernerVec_finAppend, spernerVec_finAppend,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hz₁),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hz₂), hg p₁, hg p₂, hgp]
    simpa using Fintype.card_le_of_injective g hinj
  have hZ_le : Z.card ≤ d₁ + 1 := by
    have hex : ∀ p : Z, ∃ o : Option (Fin d₁),
        spernerVec (F₁ (v p.1 ∘ Fin.castAdd d₂)) = Option.elim o 0 (fun g ↦ Pi.single g 1) :=
      fun p ↦ by
        rcases spernerVec_eq_zero_or_exists_single (F₁ (v p.1 ∘ Fin.castAdd d₂)) with h0 | ⟨g, hg⟩
        · exact ⟨none, h0⟩
        · exact ⟨some g, hg⟩
    choose o ho using hex
    have hinj : Function.Injective o := fun p₁ p₂ hop ↦ by
      by_contra hne
      have hz₁ : spernerVec (F₂ (v p₁.1 ∘ Fin.natAdd d₁)) = 0 :=
        mem_zeroSecondBlockPositions_iff.mp p₁.2
      have hz₂ : spernerVec (F₂ (v p₂.1 ∘ Fin.natAdd d₁)) = 0 :=
        mem_zeroSecondBlockPositions_iff.mp p₂.2
      refine spernerVec_finAppend_kuhnVertex_ne hdet (Subtype.coe_ne_coe.mpr hne) ?_
      rw [spernerVec_finAppend, spernerVec_finAppend,
        ite_eq_left_iff.mpr (fun h ↦ absurd hz₁ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hz₂ h), ho p₁, ho p₂, hop]
    simpa using Fintype.card_le_of_injective o hinj
  dsimp only [Z] at hcard_sum hZ_le
  omega

private lemma exists_min_eq_Icc_of_card_succ {n d₁ : ℕ} (hd₁ : 0 < d₁)
    {Z : Finset (Fin (n + 1))} {A : Finset (Fin n)}
    (hZ_card : Z.card = d₁ + 1) (hA_card : A.card = d₁)
    (hA_Z : ∀ r ∈ A, r.castSucc ∈ Z ∧ r.succ ∈ Z) :
    ∃ p_min : Fin (n + 1), (p_min : ℕ) + d₁ < n + 1 ∧
      ∀ p : Fin (n + 1), p ∈ Z ↔ (p_min : ℕ) ≤ (p : ℕ) ∧ (p : ℕ) ≤ (p_min : ℕ) + d₁ := by
  have hZ_ne : Z.Nonempty := Finset.card_pos.mp (by omega)
  let p_min := Z.min' hZ_ne
  let p_max := Z.max' hZ_ne
  have hstep_Z : ∀ (p : Fin (n + 1)), p ∈ Z → (hp_lt : p < p_max) →
      (⟨(p : ℕ) + 1, Nat.succ_lt_succ (lt_of_lt_of_le (Fin.lt_def.mp hp_lt)
        (Nat.le_of_lt_succ p_max.isLt))⟩ : Fin (n + 1)) ∈ Z := by
    intro p hp hp_lt
    by_contra hp_not
    let B := A.image Fin.castSucc
    have hB_card : B.card = d₁ := by
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective _), hA_card]
    have hB_sub : B ⊆ (Z.erase p_max).erase p := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
      have hrZ := hA_Z r hr
      have hne_max : r.castSucc ≠ p_max :=
        (lt_of_lt_of_le Fin.castSucc_lt_succ (Z.le_max' r.succ hrZ.2)).ne
      have hne_p : r.castSucc ≠ p := fun heq ↦ by
        have hval : (r.succ : ℕ) = (p : ℕ) + 1 := by
          rw [Fin.val_succ, ← congrArg Fin.val heq, Fin.val_castSucc]
        have hsucc : r.succ = ⟨(p : ℕ) + 1, Nat.succ_lt_succ (lt_of_lt_of_le (Fin.lt_def.mp hp_lt)
            (Nat.le_of_lt_succ p_max.isLt))⟩ := Fin.ext hval
        exact hp_not (hsucc ▸ hrZ.2)
      exact Finset.mem_erase.mpr ⟨hne_p, Finset.mem_erase.mpr ⟨hne_max, hrZ.1⟩⟩
    have hcard_le := Finset.card_le_card hB_sub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp_lt.ne, hp⟩),
      Finset.card_erase_of_mem (Z.max'_mem hZ_ne), hZ_card, hB_card] at hcard_le
    omega
  have hmem_range : ∀ q : ℕ, (hq : (p_min : ℕ) + q ≤ (p_max : ℕ)) →
      (⟨(p_min : ℕ) + q, lt_of_le_of_lt hq p_max.isLt⟩ : Fin (n + 1)) ∈ Z := by
    intro q hq
    induction q with
    | zero => simpa using Z.min'_mem hZ_ne
    | succ q ih =>
      have hq' : (p_min : ℕ) + q < (p_max : ℕ) := by omega
      simpa [Nat.add_assoc] using hstep_Z _ (ih hq'.le) (Fin.lt_def.mpr hq')
  have hmax_le : (p_max : ℕ) ≤ (p_min : ℕ) + d₁ := by
    by_contra hgt
    let emb : Fin (d₁ + 2) → Z := fun t ↦
      ⟨⟨(p_min : ℕ) + (t : ℕ), by have := t.isLt; have := p_max.isLt; omega⟩,
        hmem_range (t : ℕ) (by have := t.isLt; omega)⟩
    have hemb_inj : Function.Injective emb := fun t₁ t₂ ht ↦ by
      have hval := congrArg (fun z : Z ↦ (z.1 : ℕ)) ht
      dsimp [emb] at hval; exact Fin.ext (Nat.add_left_cancel hval)
    have hle := Fintype.card_le_of_injective emb hemb_inj
    simp [hZ_card] at hle
  have hmin_ge : (p_min : ℕ) + d₁ ≤ (p_max : ℕ) := by
    have hle := Finset.card_le_card (s := Z) (t := Finset.Icc p_min p_max)
      fun p hp ↦ Finset.mem_Icc.mpr ⟨Z.min'_le p hp, Z.le_max' p hp⟩
    rw [Fin.card_Icc, hZ_card] at hle; omega
  have hp_max_eq : (p_max : ℕ) = (p_min : ℕ) + d₁ := le_antisymm hmax_le hmin_ge
  refine ⟨p_min, hp_max_eq ▸ p_max.isLt, fun p ↦ ⟨fun hp ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩⟩
  · exact ⟨Fin.le_def.mp (Z.min'_le p hp), hp_max_eq ▸ Fin.le_def.mp (Z.le_max' p hp)⟩
  · have hq : (p_min : ℕ) + ((p : ℕ) - (p_min : ℕ)) ≤ (p_max : ℕ) := by omega
    have hp_eq : (⟨(p_min : ℕ) + ((p : ℕ) - (p_min : ℕ)),
        lt_of_le_of_lt hq p_max.isLt⟩ : Fin (n + 1)) = p := Fin.ext (by dsimp; omega)
    exact hp_eq ▸ hmem_range _ hq

private lemma exists_contiguous_bounds_of_simplexDet_ne_zero {d₁ d₂ : ℕ} (hd₁ : 0 < d₁)
    (F₁ : (Fin d₁ → ℤ) → (Fin d₁ → ℝ)) (F₂ : (Fin d₂ → ℤ) → (Fin d₂ → ℝ))
    (m₁ : Fin d₁ → ℤ) (m₂ : Fin d₂ → ℤ) {σ : Equiv.Perm (Fin (d₁ + d₂))}
    (hdet : simplexDet
      (fun v ↦ spernerVec (Fin.append (F₁ (v ∘ Fin.castAdd d₂)) (F₂ (v ∘ Fin.natAdd d₁))))
      (kuhnVertex (Fin.append m₁ m₂) σ) ≠ 0) :
    ∃ k : Fin (d₂ + 1),
      (∀ i : Fin d₁, (k : ℕ) ≤ (σ.symm (Fin.castAdd d₂ i) : ℕ) ∧
        (σ.symm (Fin.castAdd d₂ i) : ℕ) < (k : ℕ) + d₁) ∧
      ∀ j : Fin d₂, (σ.symm (Fin.natAdd d₁ j) : ℕ) < (k : ℕ) ∨
        (k : ℕ) + d₁ ≤ (σ.symm (Fin.natAdd d₁ j) : ℕ) := by
  classical
  let v := kuhnVertex (Fin.append m₁ m₂) σ
  let Z := zeroSecondBlockPositions F₂ m₁ m₂ σ
  let A : Finset (Fin (d₁ + d₂)) :=
    Finset.univ.image fun i : Fin d₁ ↦ σ.symm (Fin.castAdd d₂ i)
  have hA_card : A.card = d₁ := by
    rw [Finset.card_image_of_injective _ fun i₁ i₂ h ↦ Fin.castAdd_inj.mp (σ.symm.injective h)]
    simp
  have hA_Z : ∀ r ∈ A, r.castSucc ∈ Z ∧ r.succ ∈ Z := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨i, _, hi⟩
    have hw_eq : v r.succ ∘ Fin.natAdd d₁ = v r.castSucc ∘ Fin.natAdd d₁ := by
      ext j; simp only [Function.comp_apply, v, kuhnVertex_apply]
      have hne : (σ.symm (Fin.natAdd d₁ j) : ℕ) ≠ (r : ℕ) := fun hval ↦ by
        have := congrArg Fin.val
          (σ.symm.injective (Fin.ext (hval.trans (congrArg Fin.val hi).symm)))
        simp at this; omega
      have hiff : ((σ.symm (Fin.natAdd d₁ j) : ℕ) < (r.succ : ℕ)) ↔
          ((σ.symm (Fin.natAdd d₁ j) : ℕ) < (r.castSucc : ℕ)) := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      simp only [hiff]
    have hz : spernerVec (F₂ (v r.castSucc ∘ Fin.natAdd d₁)) = 0 := by
      by_contra hnz
      have hnz' : spernerVec (F₂ (v r.succ ∘ Fin.natAdd d₁)) ≠ 0 := hw_eq ▸ hnz
      refine spernerVec_finAppend_kuhnVertex_ne hdet (p₁ := r.castSucc) (p₂ := r.succ)
        (by simp [Fin.ext_iff]) ?_
      rw [spernerVec_finAppend, spernerVec_finAppend,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnz),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnz'), hw_eq]
    exact ⟨mem_zeroSecondBlockPositions_iff.mpr hz,
      mem_zeroSecondBlockPositions_iff.mpr (hw_eq ▸ hz)⟩
  have hnotA_Z : ∀ r : Fin (d₁ + d₂), r ∉ A → ¬ (r.castSucc ∈ Z ∧ r.succ ∈ Z) := by
    intro r hr ⟨hz₁, hz₂⟩
    rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective (σ r) with ⟨i | j, hσr⟩
    · exact hr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, σ.symm_apply_eq.mpr hσr⟩)
    · have hj : σ.symm (Fin.natAdd d₁ j) = r := σ.symm_apply_eq.mpr hσr
      have hu_eq : v r.succ ∘ Fin.castAdd d₂ = v r.castSucc ∘ Fin.castAdd d₂ := by
        ext i; simp only [Function.comp_apply, v, kuhnVertex_apply]
        have hne : (σ.symm (Fin.castAdd d₂ i) : ℕ) ≠ (r : ℕ) := fun hval ↦ by
          have := congrArg Fin.val (σ.symm.injective
            (Fin.ext (hval.trans (congrArg Fin.val hj).symm)))
          simp at this; omega
        have hiff : ((σ.symm (Fin.castAdd d₂ i) : ℕ) < (r.succ : ℕ)) ↔
            ((σ.symm (Fin.castAdd d₂ i) : ℕ) < (r.castSucc : ℕ)) := by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega
        simp only [hiff]
      refine spernerVec_finAppend_kuhnVertex_ne hdet (p₁ := r.castSucc) (p₂ := r.succ)
        (by simp [Fin.ext_iff]) ?_
      rw [spernerVec_finAppend, spernerVec_finAppend,
        ite_eq_left_iff.mpr (fun h ↦ absurd (mem_zeroSecondBlockPositions_iff.mp hz₁) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (mem_zeroSecondBlockPositions_iff.mp hz₂) h), hu_eq]
  obtain ⟨p_min, hp_lt, hZ_iff⟩ := exists_min_eq_Icc_of_card_succ hd₁
    (card_zeroSecondBlockPositions_eq F₁ F₂ m₁ m₂ hdet) hA_card hA_Z
  let k : Fin (d₂ + 1) := ⟨(p_min : ℕ), by omega⟩
  refine ⟨k, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hrZ := hA_Z _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hlo := ((hZ_iff _).mp hrZ.1).1
    have hhi := ((hZ_iff _).mp hrZ.2).2
    rw [Fin.val_castSucc] at hlo; rw [Fin.val_succ] at hhi
    exact ⟨hlo, by dsimp [k]; omega⟩
  · by_contra! hmid
    let r := σ.symm (Fin.natAdd d₁ j)
    have hr_notA : r ∉ A := by
      rintro hrA
      rcases Finset.mem_image.mp hrA with ⟨i, _, hi⟩
      have := congrArg Fin.val (σ.symm.injective hi)
      simp at this; omega
    exact hnotA_Z r hr_notA
      ⟨(hZ_iff r.castSucc).mpr ⟨hmid.1, by simp [Fin.val_castSucc]; dsimp [k] at hmid; omega⟩,
       (hZ_iff r.succ).mpr ⟨by simp [Fin.val_succ]; dsimp [k] at hmid; omega,
         by simp [Fin.val_succ]; dsimp [k] at hmid; omega⟩⟩

end NonzeroSimplexBlockCharacterization

section ProductCubeIndexMultiplicativity

private lemma exists_insertBlockPerm_of_simplexDet_ne_zero {d₁ d₂ : ℕ} (hd₁ : 0 < d₁)
    (F₁ : (Fin d₁ → ℤ) → (Fin d₁ → ℝ)) (F₂ : (Fin d₂ → ℤ) → (Fin d₂ → ℝ))
    (m₁ : Fin d₁ → ℤ) (m₂ : Fin d₂ → ℤ) {σ : Equiv.Perm (Fin (d₁ + d₂))}
    (hdet : simplexDet
      (fun v ↦ spernerVec (Fin.append (F₁ (v ∘ Fin.castAdd d₂)) (F₂ (v ∘ Fin.natAdd d₁))))
      (kuhnVertex (Fin.append m₁ m₂) σ) ≠ 0) :
    ∃ p : Fin (d₂ + 1) × Equiv.Perm (Fin d₁) × Equiv.Perm (Fin d₂),
      insertBlockPerm p.1 p.2.1 p.2.2 = σ := by
  classical
  obtain ⟨k, hcast_bounds, hnat_bounds⟩ :=
    exists_contiguous_bounds_of_simplexDet_ne_zero hd₁ F₁ F₂ m₁ m₂ hdet
  let f₁ : Fin d₁ → Fin d₁ := fun i ↦
    ⟨(σ.symm (Fin.castAdd d₂ i) : ℕ) - (k : ℕ), by have := hcast_bounds i; omega⟩
  have hf₁_inj : Function.Injective f₁ := fun i₁ i₂ h ↦ by
    have hval := congrArg Fin.val h; dsimp [f₁] at hval
    have hb₁ := (hcast_bounds i₁).1; have hb₂ := (hcast_bounds i₂).1
    exact Fin.castAdd_inj.mp (σ.symm.injective (Fin.ext (by omega)))
  let σ₁ : Equiv.Perm (Fin d₁) :=
    (Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁_inj)).symm
  let f₂ : Fin d₂ → Fin d₂ := fun j ↦
    if hlt : (σ.symm (Fin.natAdd d₁ j) : ℕ) < (k : ℕ) then
      ⟨(σ.symm (Fin.natAdd d₁ j) : ℕ), lt_of_lt_of_le hlt (Nat.le_of_lt_succ k.isLt)⟩
    else
      ⟨(σ.symm (Fin.natAdd d₁ j) : ℕ) - d₁, by
        have := (σ.symm (Fin.natAdd d₁ j)).isLt; have := hnat_bounds j; omega⟩
  have hf₂_inj : Function.Injective f₂ := fun j₁ j₂ h ↦ by
    have hval := congrArg Fin.val h; dsimp [f₂] at hval
    have hb₁ := hnat_bounds j₁; have hb₂ := hnat_bounds j₂
    by_cases h1 : (σ.symm (Fin.natAdd d₁ j₁) : ℕ) < (k : ℕ) <;>
      by_cases h2 : (σ.symm (Fin.natAdd d₁ j₂) : ℕ) < (k : ℕ)
    · simp only [h1, h2, ↓reduceDIte] at hval
      have hEq := congrArg Fin.val (σ.symm.injective (Fin.ext hval))
      simp only [Fin.val_natAdd] at hEq
      exact Fin.ext (Nat.add_left_cancel hEq)
    · simp only [h1, h2, ↓reduceDIte] at hval
      rcases hb₂ with hlt₂ | hge₂; · exact absurd hlt₂ h2
      omega
    · simp only [h1, h2, ↓reduceDIte] at hval
      rcases hb₁ with hlt₁ | hge₁; · exact absurd hlt₁ h1
      omega
    · simp only [h1, h2, ↓reduceDIte] at hval
      rcases hb₁ with hlt₁ | hge₁; · exact absurd hlt₁ h1
      rcases hb₂ with hlt₂ | hge₂; · exact absurd hlt₂ h2
      have hval' : (σ.symm (Fin.natAdd d₁ j₁) : ℕ) = (σ.symm (Fin.natAdd d₁ j₂) : ℕ) := by omega
      have hEq := congrArg Fin.val (σ.symm.injective (Fin.ext hval'))
      simp only [Fin.val_natAdd] at hEq
      exact Fin.ext (Nat.add_left_cancel hEq)
  let σ₂ : Equiv.Perm (Fin d₂) :=
    (Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂_inj)).symm
  refine ⟨(k, σ₁, σ₂), Equiv.symm_bijective.injective ?_⟩
  ext x
  rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective x with ⟨i | j, rfl⟩
  · simp only [finSumFinEquiv_apply_left, insertBlockPerm_symm_castAdd]
    have hσ₁ : σ₁.symm i = f₁ i := rfl
    rw [hσ₁]; dsimp [f₁]; have hb := (hcast_bounds i).1; omega
  · simp only [finSumFinEquiv_apply_right, insertBlockPerm_symm_natAdd]
    have hσ₂ : σ₂.symm j = f₂ j := rfl
    rw [hσ₂]
    by_cases hlt : (σ.symm (Fin.natAdd d₁ j) : ℕ) < (k : ℕ)
    · have hf₂_val : (f₂ j : ℕ) = (σ.symm (Fin.natAdd d₁ j) : ℕ) := by simp [f₂, hlt]
      simp [hf₂_val, hlt]
    · rcases hnat_bounds j with hlt' | hge
      · exact absurd hlt' hlt
      · have hf₂_val : (f₂ j : ℕ) = (σ.symm (Fin.natAdd d₁ j) : ℕ) - d₁ := by simp [f₂, hlt]
        have hnot : ¬ ((σ.symm (Fin.natAdd d₁ j) : ℕ) - d₁ < (k : ℕ)) := by omega
        rw [hf₂_val, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        omega

private lemma cubeIndex_finCongr {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (s : (Fin d₂ → ℤ) → (Fin d₂ → ℤ)) (m : Fin d₂ → ℤ) :
    cubeIndex (fun v ↦ s (v ∘ (finCongr h).symm) ∘ finCongr h) (m ∘ finCongr h) = cubeIndex s m :=
  by subst h; rfl
private lemma spernerVec_finCongr {d₁ d₂ : ℕ} (h : d₁ = d₂) (y : Fin d₂ → ℝ) :
    spernerVec (y ∘ finCongr h) = spernerVec y ∘ finCongr h := by subst h; rfl

/-- Product multiplicativity of the Kuhn cubical Sperner index: for grid vector fields
`F₁ : (Fin d₁ → ℤ) → (Fin d₁ → ℝ)` and `F₂ : (Fin d₂ → ℤ) → (Fin d₂ → ℝ)` concatenated via
`Fin.append`, the cube index on `Fin.append m₁ m₂` equals the product of the factor cube indices. -/
theorem cubeIndex_spernerVec_finAppend {d₁ d₂ : ℕ}
    (F₁ : (Fin d₁ → ℤ) → (Fin d₁ → ℝ)) (F₂ : (Fin d₂ → ℤ) → (Fin d₂ → ℝ))
    (m₁ : Fin d₁ → ℤ) (m₂ : Fin d₂ → ℤ) :
    cubeIndex
      (fun v ↦ spernerVec (Fin.append (F₁ (v ∘ Fin.castAdd d₂)) (F₂ (v ∘ Fin.natAdd d₁))))
      (Fin.append m₁ m₂) =
      cubeIndex (fun u ↦ spernerVec (F₁ u)) m₁ *
        cubeIndex (fun w ↦ spernerVec (F₂ w)) m₂ := by
  rcases Nat.eq_zero_or_pos d₁ with rfl | hd₁
  · rw [cubeIndex_dim_zero, one_mul]
    have h0 : 0 + d₂ = d₂ := Nat.zero_add d₂
    rw [← cubeIndex_finCongr h0 (fun w ↦ spernerVec (F₂ w)) m₂]
    have hnat0 : ∀ j : Fin d₂, finCongr h0 (Fin.natAdd 0 j) = j := fun j ↦
      Fin.ext (by simp [finCongr])
    have hm : m₂ ∘ finCongr h0 = Fin.append m₁ m₂ := by
      ext k
      rcases (finSumFinEquiv (m := 0) (n := d₂)).surjective k with ⟨i | j, rfl⟩
      · exact Fin.elim0 i
      · rw [Function.comp_apply, finSumFinEquiv_apply_right, Fin.append_right, hnat0]
    rw [← hm]
    refine cubeIndex_congr fun v _ ↦ ?_
    rw [← spernerVec_finCongr h0]
    congr 1; ext k
    rcases (finSumFinEquiv (m := 0) (n := d₂)).surjective k with ⟨i | j, rfl⟩
    · exact Fin.elim0 i
    · rw [Function.comp_apply, finSumFinEquiv_apply_right, Fin.append_right, hnat0]
      congr 1; ext j'
      exact congrArg v ((finCongr h0).symm_apply_eq.mpr (hnat0 j').symm).symm
  · classical
    rw [cubeIndex_apply]
    let emb : (Fin (d₂ + 1) × Equiv.Perm (Fin d₁)) × Equiv.Perm (Fin d₂) →
        Equiv.Perm (Fin (d₁ + d₂)) := fun p ↦ insertBlockPerm p.1.1 p.1.2 p.2
    have emb_inj : Function.Injective emb := fun ⟨⟨k₁, σ₁⟩, σ₂⟩ ⟨⟨k₂, τ₁⟩, τ₂⟩ h ↦ by
      rcases Prod.mk.inj (@insertBlockPerm_injective d₁ d₂ hd₁ (k₁, σ₁, σ₂) (k₂, τ₁, τ₂) h) with
        ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
    have hsub : (Finset.univ.image emb) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ emb_inj h,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      dsimp only [emb]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      simp_rw [sum_insertBlockPerm_over_k hd₁ F₁ F₂ m₁ m₂, ← Finset.mul_sum, ← Finset.sum_mul,
        cubeIndex_apply]
    · intro σ _ hnot
      refine mul_eq_zero_of_right _ ?_
      by_contra hdet
      obtain ⟨p, hp⟩ := exists_insertBlockPerm_of_simplexDet_ne_zero hd₁ F₁ F₂ m₁ m₂ hdet
      exact hnot (Finset.mem_image.mpr ⟨((p.1, p.2.1), p.2.2), Finset.mem_univ _, hp⟩)

/-- Concrete non-vacuity witness on nontrivial two-dimensional grid fields (`d₁ = 1, d₂ = 1`):
concatenating an outward 1D field (`cubeIndex = 1`) with an inward 1D field (`cubeIndex = -1`)
yields product `cubeIndex = -1`. -/
theorem exists_cubeIndex_spernerVec_finAppend_eq_neg_one :
    ∃ (F₁ F₂ : (Fin 1 → ℤ) → (Fin 1 → ℝ)),
      cubeIndex (fun u ↦ spernerVec (F₁ u)) 0 = 1 ∧
      cubeIndex (fun w ↦ spernerVec (F₂ w)) 0 = -1 ∧
      cubeIndex
        (fun v ↦ spernerVec (Fin.append (F₁ (v ∘ Fin.castAdd 1)) (F₂ (v ∘ Fin.natAdd 1))))
        (Fin.append (0 : Fin 1 → ℤ) (0 : Fin 1 → ℤ)) = -1 := by
  let F₁ : (Fin 1 → ℤ) → (Fin 1 → ℝ) := fun u i ↦ (u i : ℝ) - 1 / 2
  let F₂ : (Fin 1 → ℤ) → (Fin 1 → ℝ) := fun w j ↦ 1 / 2 - (w j : ℝ)
  have h₁ : cubeIndex (fun u ↦ spernerVec (F₁ u)) 0 = 1 :=
    cubeIndex_eq_one_of_spernerVec_unit_cube fun v _ i ↦
      ⟨fun h0 ↦ by simp [F₁, h0], fun h1 ↦ by simp [F₁, h1]; norm_num⟩
  have h₂ : cubeIndex (fun w ↦ spernerVec (F₂ w)) 0 = -1 := by
    rw [cubeIndex_apply, Finset.univ_unique, Finset.sum_singleton]
    have hd : (default : Equiv.Perm (Fin 1)) = 1 := Subsingleton.elim _ _
    rw [hd, Equiv.Perm.sign_one, Units.val_one, one_mul, simplexDet_apply, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, facetDet_apply, facetDet_apply,
      Matrix.det_fin_one, Matrix.det_fin_one]
    have hsa1 : Fin.succAbove (1 : Fin 2) 0 = 0 := rfl
    simp only [Matrix.of_apply, Function.comp_apply, Fin.succAbove_zero, hsa1, Fin.succ_zero_eq_one]
    rw [kuhnVertex_zero 0 1, show (1 : Fin 2) = Fin.last 1 from rfl, kuhnVertex_last 0 1,
      spernerVec_eq_one (y := F₂ 0) (by simp [F₂]) (fun _ hj ↦ absurd hj (by omega)),
      spernerVec_eq_zero_of_nonpos (y := F₂ fun i ↦ (0 : Fin 1 → ℤ) i + 1) (by simp [F₂]; norm_num)]
    ring
  exact ⟨F₁, F₂, h₁, h₂, by rw [cubeIndex_spernerVec_finAppend, h₁, h₂]; ring⟩

end ProductCubeIndexMultiplicativity

end Dynamics
