module

public import PaperLib.Dynamics.FixedPoints.IntervalDegree
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Global Real Brouwer Degree and Simple-Root Derivative Sign Formula

This module constructs the global one-dimensional Brouwer topological degree
`Dynamics.brouwerDegree1D` on arbitrary bounded open subsets of `ℝ` via dyadic grid stabilization
of `Dynamics.intervalBrouwerDegree`, proves all five Browder degree axioms
(`Dynamics.IsBrouwerDegree`), registers the canonical instance
`Dynamics.instBrouwerDegreeTheoryReal : Dynamics.BrouwerDegreeTheory ℝ`, deduces uniqueness
corollaries identifying every one-dimensional Brouwer degree with `Dynamics.brouwerDegree1D`, and
establishes the derivative-sign formula `realSignInt f'` at isolated simple roots (`HasDerivAt`
with `f' ≠ 0`).

## Main declarations

- `Dynamics.EventuallyConstantSeq`, `Dynamics.eventualValue`, `Dynamics.gridTerm`,
  `Dynamics.gridDegree`, `Dynamics.dyadicStep`, `Dynamics.brouwerDegree1D`: eventually constant
  integer sequences, dyadic grid degree sums, and the global one-dimensional Brouwer degree.
- `Dynamics.gridDegree_half_eq`, `Dynamics.gridDegree_dyadicStep_eq_of_ge`,
  `Dynamics.eventuallyConstantSeq_gridDegree`: halving invariance and dyadic stabilization of the
  grid degree on admissible triples.
- `Dynamics.isBrouwerDegree_brouwerDegree1D`, `Dynamics.instBrouwerDegreeTheoryReal`,
  `Dynamics.brouwerDegree_real_eq_brouwerDegree1D`, `Dynamics.isBrouwerDegree_eq_brouwerDegree1D`,
  `Dynamics.brouwerDegree_eq_brouwerDegree1D`, `Dynamics.existsUnique_oneDimBrouwerDegree`:
  verification of the Browder axioms on `ℝ`, the canonical `BrouwerDegreeTheory ℝ` instance, and
  existence and uniqueness on admissible triples.
- `Dynamics.brouwerDegree_Ioo_eq_realSignInt_of_hasDerivAt`,
  `Dynamics.brouwerDegree_eq_realSignInt_of_hasDerivAt`,
  `Dynamics.exists_Ioo_subset_and_brouwerDegree_ne_zero_of_hasDerivAt`: local and global
  derivative-sign formulas at isolated simple roots.
-/

@[expose] public section

namespace Dynamics

section DyadicGridStabilization

/-- A sequence `a : ℕ → ℤ` is eventually constant if there exists `M : ℕ` such that `a m = a M` for
all `m ≥ M`. -/
def EventuallyConstantSeq (a : ℕ → ℤ) : Prop := ∃ M : ℕ, ∀ m ≥ M, a m = a M

/-- Characterization of `Dynamics.EventuallyConstantSeq` via an eventual stabilization index. -/
@[simp, grind =]
theorem eventuallyConstantSeq_iff (a : ℕ → ℤ) :
    EventuallyConstantSeq a ↔ ∃ M : ℕ, ∀ m ≥ M, a m = a M := Iff.rfl

/-- Every constant sequence satisfies `Dynamics.EventuallyConstantSeq`. -/
theorem eventuallyConstantSeq_const (c : ℤ) : EventuallyConstantSeq (fun _ ↦ c) :=
  ⟨0, fun _ _ ↦ rfl⟩

/-- The strictly increasing sequence `n ↦ (n : ℤ)` does not satisfy
`Dynamics.EventuallyConstantSeq`. -/
theorem not_eventuallyConstantSeq_natCast : ¬ EventuallyConstantSeq (fun n : ℕ ↦ (n : ℤ)) := by
  rintro ⟨M, hM⟩; have h := hM (M + 1) (Nat.le_succ M); dsimp at h; omega

/-- The eventual value of `a : ℕ → ℤ`, or `0` if `a` is not eventually constant. -/
noncomputable def eventualValue (a : ℕ → ℤ) : ℤ :=
  @dite ℤ (EventuallyConstantSeq a) (Classical.propDecidable _)
    (fun h ↦ a (Classical.choose h)) (fun _ ↦ 0)

/-- Definitional equality for `Dynamics.eventualValue`. -/
theorem eventualValue_def (a : ℕ → ℤ) :
    eventualValue a =
      @dite ℤ (EventuallyConstantSeq a) (Classical.propDecidable _)
        (fun h ↦ a (Classical.choose h)) (fun _ ↦ 0) := rfl

/-- If `a m = c` for all `m ≥ M`, then `eventualValue a = c`. -/
theorem eventualValue_eq_of_forall_ge {a : ℕ → ℤ} {M : ℕ} {c : ℤ} (hM : ∀ m ≥ M, a m = c) :
    eventualValue a = c := by
  classical
  have hev : EventuallyConstantSeq a := ⟨M, fun m hm ↦ (hM m hm).trans (hM M le_rfl).symm⟩
  simp only [eventualValue_def, hev, ↓reduceDIte]
  have h_spec := Classical.choose_spec hev
  rw [← h_spec (max M (Classical.choose hev)) (le_max_right M _),
    hM (max M (Classical.choose hev)) (le_max_left M _)]

/-- The eventual value of a constant integer sequence is that constant. -/
@[simp]
lemma eventualValue_const (c : ℤ) : eventualValue (fun _ ↦ c) = c :=
  eventualValue_eq_of_forall_ge (M := 0) fun _ _ ↦ rfl

/-- When `a` is not eventually constant, `eventualValue a = 0`. -/
theorem eventualValue_of_not {a : ℕ → ℤ} (h : ¬ EventuallyConstantSeq a) :
    eventualValue a = 0 := by
  classical simp only [eventualValue_def, h, ↓reduceDIte]

/-- The interval degree contribution of a single grid cell `Set.Icc (k * h) ((k + 1) * h)`. -/
noncomputable def gridTerm (f : ℝ → ℝ) (y₀ h : ℝ) (k : ℤ) : ℤ :=
  intervalBrouwerDegree f ((k : ℝ) * h) (((k : ℝ) + 1) * h) y₀

/-- Definitional equality for `Dynamics.gridTerm`. -/
theorem gridTerm_def (f : ℝ → ℝ) (y₀ h : ℝ) :
    gridTerm f y₀ h = fun (k : ℤ) ↦ intervalBrouwerDegree f ((k : ℝ) * h) (((k : ℝ) + 1) * h) y₀ :=
  rfl

/-- Pointwise evaluation formula for `Dynamics.gridTerm`. -/
@[simp, grind =]
lemma gridTerm_eq (f : ℝ → ℝ) (y₀ h : ℝ) (k : ℤ) :
    gridTerm f y₀ h k = intervalBrouwerDegree f ((k : ℝ) * h) (((k : ℝ) + 1) * h) y₀ := rfl

/-- The grid approximation to the one-dimensional Brouwer degree on `V` at `y₀` with step `h`. -/
noncomputable def gridDegree (f : ℝ → ℝ) (V : Set ℝ) (y₀ h : ℝ) : ℤ :=
  ∑ k ∈ activeGrid V h, gridTerm f y₀ h k

/-- Definitional equality for `Dynamics.gridDegree`. -/
theorem gridDegree_def (f : ℝ → ℝ) (V : Set ℝ) (y₀ : ℝ) :
    gridDegree f V y₀ = fun h ↦ ∑ k ∈ activeGrid V h, gridTerm f y₀ h k := rfl

/-- Pointwise evaluation formula for `Dynamics.gridDegree`. -/
@[simp, grind =]
lemma gridDegree_eq (f : ℝ → ℝ) (V : Set ℝ) (y₀ h : ℝ) :
    gridDegree f V y₀ h = ∑ k ∈ activeGrid V h, gridTerm f y₀ h k := rfl

private lemma Icc_half_subset_Icc_div_two {h : ℝ} (hh : 0 ≤ h) (j : ℤ) :
    Set.Icc ((j : ℝ) * (h / 2)) (((j : ℝ) + 1) * (h / 2)) ⊆
      Set.Icc (((j / 2 : ℤ) : ℝ) * h) ((((j / 2 : ℤ) : ℝ) + 1) * h) := fun _ hx ↦ by
  let k : ℤ := j / 2; have hk : j / 2 = k := rfl; rw [hk]
  rcases (by omega : j = 2 * k ∨ j = 2 * k + 1) with hj | hj <;>
    · rw [hj] at hx; push_cast at hx; exact ⟨by nlinarith [hx.1, hh], by nlinarith [hx.2, hh]⟩

private lemma intCast_add_one_mul (k : ℤ) (h : ℝ) : ((k + 1 : ℤ) : ℝ) * h = ((k : ℝ) + 1) * h := by
  push_cast; ring

/-- Halving invariance of `gridDegree` when `f x ≠ y₀` for all `x ∈ closure V` within distance `h`
of `frontier V`. -/
theorem gridDegree_half_eq {f : ℝ → ℝ} {V : Set ℝ} {y₀ h : ℝ} (hV_open : IsOpen V)
    (hV_bdd : Bornology.IsBounded V) (hf : ContinuousOn f (closure V)) (hh : 0 < h)
    (h_sep : ∀ x ∈ closure V, ∀ z ∈ frontier V, |x - z| ≤ h → f x ≠ y₀) :
    gridDegree f V y₀ (h / 2) = gridDegree f V y₀ h := by
  classical
  have he₀ : Function.Injective (fun k : ℤ ↦ 2 * k) := fun _ _ hEq ↦ by dsimp at hEq; omega
  have he₁ : Function.Injective (fun k : ℤ ↦ 2 * k + 1) := fun _ _ hEq ↦ by dsimp at hEq; omega
  let e₀ : ℤ ↪ ℤ := ⟨fun k ↦ 2 * k, he₀⟩
  let e₁ : ℤ ↪ ℤ := ⟨fun k ↦ 2 * k + 1, he₁⟩
  let S := activeGrid V h
  have h_disj : Disjoint (S.map e₀) (S.map e₁) := Finset.disjoint_left.mpr fun j hj₀ hj₁ ↦ by
    rcases Finset.mem_map.mp hj₀ with ⟨k₀, _, rfl⟩
    rcases Finset.mem_map.mp hj₁ with ⟨k₁, _, hEq⟩
    simp only [e₀, e₁, Function.Embedding.coeFn_mk] at hEq; omega
  have h_sub : S.map e₀ ∪ S.map e₁ ⊆ activeGrid V (h / 2) := fun j hj ↦ by
    rw [mem_activeGrid_iff hV_bdd (half_pos hh)]
    rcases Finset.mem_union.mp hj with hj₀ | hj₁
    · rcases Finset.mem_map.mp hj₀ with ⟨k, hk, rfl⟩
      exact (Icc_half_subset_Icc_div_two hh.le (2 * k)).trans
        (by simpa [show (2 * k) / 2 = k by omega] using (mem_activeGrid_iff hV_bdd hh).mp hk)
    · rcases Finset.mem_map.mp hj₁ with ⟨k, hk, rfl⟩
      exact (Icc_half_subset_Icc_div_two hh.le (2 * k + 1)).trans
        (by simpa [show (2 * k + 1) / 2 = k by omega] using (mem_activeGrid_iff hV_bdd hh).mp hk)
  have h_sum_sub : ∑ j ∈ S.map e₀ ∪ S.map e₁, gridTerm f y₀ (h / 2) j =
      gridDegree f V y₀ (h / 2) := by
    refine Finset.sum_subset h_sub fun j hj h_not_u ↦ ?_
    rw [mem_activeGrid_iff hV_bdd (half_pos hh)] at hj
    have hk_not : j / 2 ∉ S := fun hk_mem ↦ by
      rcases (by omega : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1) with hj_eq | hj_eq
      · exact h_not_u (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j / 2, hk_mem, hj_eq.symm⟩))
      · exact h_not_u (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j / 2, hk_mem, hj_eq.symm⟩))
    have h_cell := Icc_half_subset_Icc_div_two hh.le j
    have h_l : (j : ℝ) * (h / 2) ∈ Set.Icc ((j : ℝ) * (h / 2)) (((j : ℝ) + 1) * (h / 2)) :=
      ⟨le_rfl, by linarith⟩
    obtain ⟨z, hz_Icc, hz_fr⟩ := nonempty_Icc_inter_frontier_of_not_subset hV_open
      ⟨(j : ℝ) * (h / 2), h_cell h_l, hj h_l⟩ (by rwa [mem_activeGrid_iff hV_bdd hh] at hk_not)
    exact intervalBrouwerDegree_eq_zero_of_forall_ne (hf.mono (hj.trans subset_closure)) fun x hx ↦
      h_sep x (subset_closure (hj hx)) z hz_fr
        (abs_le.mpr ⟨by linarith [(h_cell hx).1, hz_Icc.2], by linarith [(h_cell hx).2, hz_Icc.1]⟩)
  rw [← h_sum_sub, Finset.sum_union h_disj, Finset.sum_map, Finset.sum_map,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [gridTerm_eq, e₀, e₁, Function.Embedding.coeFn_mk]
  rw [← intCast_add_one_mul (2 * k), ← intCast_add_one_mul (2 * k + 1),
    show ((2 * k : ℤ) : ℝ) * (h / 2) = (k : ℝ) * h by push_cast; ring,
    show ((2 * k + 1 + 1 : ℤ) : ℝ) * (h / 2) = ((k : ℝ) + 1) * h by push_cast; ring]
  exact intervalBrouwerDegree_add_adjacent f (by push_cast; linarith) (by push_cast; linarith) y₀

/-- The `m`-th dyadic grid step `(1 / 2) ^ m`. -/
noncomputable def dyadicStep (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ m

/-- Definitional equality for `Dynamics.dyadicStep`. -/
theorem dyadicStep_def (m : ℕ) : dyadicStep m = (1 / 2 : ℝ) ^ m := rfl

/-- At scale $0$, the dyadic step equals $1$. -/
@[simp, grind =]
lemma dyadicStep_zero : dyadicStep 0 = 1 := by simp [dyadicStep_def]

/-- Advancing the dyadic scale halves the step size. -/
lemma dyadicStep_succ (m : ℕ) : dyadicStep (m + 1) = dyadicStep m / 2 := by
  rw [dyadicStep_def, dyadicStep_def, pow_succ]; ring

/-- Every dyadic grid step is strictly positive. -/
lemma dyadicStep_pos (m : ℕ) : 0 < dyadicStep m := by rw [dyadicStep_def]; positivity

/-- The dyadic grid step is antitone in the scale index. -/
lemma dyadicStep_anti {m n : ℕ} (hmn : m ≤ n) : dyadicStep n ≤ dyadicStep m := by
  rw [dyadicStep_def, dyadicStep_def]
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) hmn

/-- For any $\delta > 0$, there exists a dyadic scale $M$ with `dyadicStep M ≤ δ`. -/
lemma exists_dyadicStep_le {δ : ℝ} (hδ : 0 < δ) : ∃ M : ℕ, dyadicStep M ≤ δ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have h_lt : (1 : ℝ) / δ < (2 : ℝ) ^ M := hM.trans (by exact_mod_cast Nat.lt_two_pow_self)
  refine ⟨M, ?_⟩
  rw [dyadicStep_def, one_div, inv_pow, inv_eq_one_div, div_le_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ hδ).mp h_lt]

/-- Stabilization of `gridDegree` along `dyadicStep` once the step is below the boundary separation
threshold `δ`. -/
theorem gridDegree_dyadicStep_eq_of_ge {f : ℝ → ℝ} {V : Set ℝ} {y₀ : ℝ} (hV_open : IsOpen V)
    (hV_bdd : Bornology.IsBounded V) (hf : ContinuousOn f (closure V))
    {δ : ℝ} (h_sep : ∀ x ∈ closure V, ∀ z ∈ frontier V, |x - z| ≤ δ → f x ≠ y₀)
    {M : ℕ} (hM : dyadicStep M ≤ δ) {m : ℕ} (hm : M ≤ m) :
    gridDegree f V y₀ (dyadicStep m) = gridDegree f V y₀ (dyadicStep M) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, dyadicStep_succ,
      gridDegree_half_eq hV_open hV_bdd hf (dyadicStep_pos (M + k)) fun x hx z hz hle ↦
        h_sep x hx z hz (hle.trans ((dyadicStep_anti (Nat.le_add_right M k)).trans hM)),
      ih (Nat.le_add_right M k)]

/-- For any admissible triple `IsAdmissibleTriple`, the dyadic grid degree sequence satisfies
`EventuallyConstantSeq`. -/
theorem eventuallyConstantSeq_gridDegree {f : ℝ → ℝ} {V : Set ℝ} {y₀ : ℝ}
    (h : IsAdmissibleTriple f V y₀) :
    EventuallyConstantSeq (fun m ↦ gridDegree f V y₀ (dyadicStep m)) := by
  obtain ⟨δ, hδ_pos, h_sep⟩ :=
    exists_pos_forall_ne_of_notMem_image_frontier h.isBounded h.continuousOn h.notMem_image_frontier
  obtain ⟨M, hM⟩ := exists_dyadicStep_le hδ_pos
  exact ⟨M, fun m hm ↦ gridDegree_dyadicStep_eq_of_ge h.isOpen h.isBounded h.continuousOn h_sep
    hM hm⟩

/-- The global one-dimensional Brouwer degree on bounded open subsets `V ⊆ ℝ`, defined as the
eventual value of `gridDegree` along `dyadicStep`. -/
noncomputable def brouwerDegree1D (f : ℝ → ℝ) (V : Set ℝ) (y₀ : ℝ) : ℤ :=
  eventualValue (fun m ↦ gridDegree f V y₀ (dyadicStep m))

/-- Definitional equality for `Dynamics.brouwerDegree1D`. -/
theorem brouwerDegree1D_def (f : ℝ → ℝ) (V : Set ℝ) (y₀ : ℝ) :
    brouwerDegree1D f V y₀ = eventualValue (fun m ↦ gridDegree f V y₀ (dyadicStep m)) := rfl

/-- The one-dimensional Brouwer degree on the empty domain is $0$. -/
@[simp, grind =]
theorem brouwerDegree1D_empty (f : ℝ → ℝ) (y₀ : ℝ) : brouwerDegree1D f ∅ y₀ = 0 := by
  refine eventualValue_eq_of_forall_ge (M := 0) fun m _ ↦ ?_
  rw [gridDegree_eq, activeGrid_empty (dyadicStep_pos m).le, Finset.sum_empty]

/-- `brouwerDegree1D` depends on `f` only through its restriction to `closure V`. -/
theorem brouwerDegree1D_congr_closure {f g : ℝ → ℝ} {V : Set ℝ} {y₀ : ℝ}
    (hfg : Set.EqOn f g (closure V)) : brouwerDegree1D f V y₀ = brouwerDegree1D g V y₀ := by
  classical
  dsimp only [brouwerDegree1D]; congr 1; ext m; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hh := dyadicStep_pos m
  by_cases hfin : (activeGridSet V (dyadicStep m)).Finite
  · simp only [activeGrid_def, hfin, ↓reduceDIte, Set.Finite.mem_toFinset,
      mem_activeGridSet_iff] at hk
    exact intervalBrouwerDegree_congr (hfg (subset_closure (hk ⟨le_rfl, by linarith⟩)))
      (hfg (subset_closure (hk ⟨by linarith, le_rfl⟩)))
  · simp [activeGrid_def, hfin] at hk

end DyadicGridStabilization

section GlobalBrouwerDegree

/-- Solution property for `brouwerDegree1D`: if `V ⊆ ℝ` is bounded, `f` is continuous on
`closure V`, and `brouwerDegree1D` is nonzero, then `y₀ ∈ f '' V`. -/
theorem mem_image_of_brouwerDegree1D_ne_zero {f : ℝ → ℝ} {V : Set ℝ} {y₀ : ℝ}
    (hV_bdd : Bornology.IsBounded V) (hf : ContinuousOn f (closure V))
    (hdeg : brouwerDegree1D f V y₀ ≠ 0) : y₀ ∈ f '' V := by
  by_contra hy₀_not
  refine hdeg (eventualValue_eq_of_forall_ge (M := 0) fun m _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_)
  rw [mem_activeGrid_iff hV_bdd (dyadicStep_pos m)] at hk
  exact intervalBrouwerDegree_eq_zero_of_forall_ne (hf.mono (hk.trans subset_closure))
    fun x hx hfx ↦ hy₀_not ⟨x, hk hx, hfx⟩

private lemma posSignInt_mul_sub_eq_ite {y₀ h : ℝ} (hh : 0 < h) (j : ℤ) :
    posSignInt ((j : ℝ) * h - y₀) = if ⌈y₀ / h⌉ ≤ j then 1 else -1 := by
  have h_iff : 0 ≤ (j : ℝ) * h - y₀ ↔ ⌈y₀ / h⌉ ≤ j := by
    rw [sub_nonneg, ← div_le_iff₀ hh, Int.ceil_le]
  split_ifs with hj
  · exact posSignInt_of_nonneg (h_iff.mpr hj)
  · exact posSignInt_of_neg (not_le.mp (mt h_iff.mp hj))

/-- Normalization of `brouwerDegree1D`: for every bounded open set `V ⊆ ℝ` and `y₀ ∈ V`, the degree
of `id` on `V` at `y₀` equals `1`. -/
theorem brouwerDegree1D_id {V : Set ℝ} {y₀ : ℝ} (hV_open : IsOpen V)
    (hV_bdd : Bornology.IsBounded V) (hy₀ : y₀ ∈ V) : brouwerDegree1D id V y₀ = 1 := by
  obtain ⟨ε, hε_pos, h_ball⟩ := Metric.isOpen_iff.mp hV_open y₀ hy₀
  obtain ⟨M, hM⟩ := exists_dyadicStep_le (half_pos hε_pos)
  refine eventualValue_eq_of_forall_ge (M := M) fun m hm ↦ ?_
  let h := dyadicStep m
  have hh : 0 < h := dyadicStep_pos m
  have hh_le : h ≤ ε / 2 := (dyadicStep_anti hm).trans hM
  let k₀ : ℤ := ⌈y₀ / h⌉ - 1
  have hk₀_mem : k₀ ∈ activeGrid V h := by
    rw [mem_activeGrid_iff hV_bdd hh]; intro x hx; apply h_ball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : ((⌈y₀ / h⌉ : ℝ) - 1) * h < y₀ :=
      (lt_div_iff₀ hh).mp (by linarith [Int.ceil_lt_add_one (y₀ / h)])
    have h2 : y₀ ≤ (⌈y₀ / h⌉ : ℝ) * h := (div_le_iff₀ hh).mp (Int.le_ceil (y₀ / h))
    dsimp [k₀] at hx; push_cast at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h_term : ∀ k : ℤ, gridTerm id y₀ h k = if k = k₀ then 1 else 0 := fun k ↦ by
    simp only [gridTerm_eq]; dsimp [k₀]
    rw [intervalBrouwerDegree_of_lt id (by linarith), id_eq, id_eq,
      show ((k : ℝ) + 1) * h = ((k + 1 : ℤ) : ℝ) * h by push_cast; ring,
      posSignInt_mul_sub_eq_ite hh (k + 1), posSignInt_mul_sub_eq_ite hh k]
    split_ifs <;> omega
  simp only [gridDegree_eq]; rw [Finset.sum_congr rfl fun k _ ↦ h_term k]
  dsimp [k₀, h] at hk₀_mem ⊢; simp [hk₀_mem]

/-- Finite additivity of `gridDegree` on disjoint open subsets $V_1, V_2 \subseteq V$ whenever
`f x ≠ y₀` within distance `h` of `closure V \ (V₁ ∪ V₂)`. -/
lemma gridDegree_add_of_disjoint {f : ℝ → ℝ} {V V₁ V₂ : Set ℝ} {y₀ h : ℝ}
    (hV_bdd : Bornology.IsBounded V) (hf : ContinuousOn f (closure V))
    (hV₁_open : IsOpen V₁) (hV₂_open : IsOpen V₂) (hdisj : Disjoint V₁ V₂)
    (hV₁V : V₁ ⊆ V) (hV₂V : V₂ ⊆ V) (hh : 0 < h)
    (h_sep : ∀ x ∈ closure V, ∀ z ∈ closure V \ (V₁ ∪ V₂), |x - z| ≤ h → f x ≠ y₀) :
    gridDegree f V y₀ h = gridDegree f V₁ y₀ h + gridDegree f V₂ y₀ h := by
  classical
  have hV₁_bdd : Bornology.IsBounded V₁ := hV_bdd.subset hV₁V
  have hV₂_bdd : Bornology.IsBounded V₂ := hV_bdd.subset hV₂V
  have h_sub₁ : activeGrid V₁ h ⊆ activeGrid V h := fun k hk ↦
    (mem_activeGrid_iff hV_bdd hh).mpr (((mem_activeGrid_iff hV₁_bdd hh).mp hk).trans hV₁V)
  have h_sub₂ : activeGrid V₂ h ⊆ activeGrid V h := fun k hk ↦
    (mem_activeGrid_iff hV_bdd hh).mpr (((mem_activeGrid_iff hV₂_bdd hh).mp hk).trans hV₂V)
  have h_gdisj : Disjoint (activeGrid V₁ h) (activeGrid V₂ h) :=
    Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦
      have h_mem : (k : ℝ) * h ∈ Set.Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) := ⟨le_rfl, by linarith⟩
      Set.disjoint_left.mp hdisj (((mem_activeGrid_iff hV₁_bdd hh).mp hk₁) h_mem)
        (((mem_activeGrid_iff hV₂_bdd hh).mp hk₂) h_mem)
  simp only [gridDegree_eq]; rw [← Finset.sum_union h_gdisj]; symm
  refine Finset.sum_subset (Finset.union_subset h_sub₁ h_sub₂) fun k hk hk_not_u ↦ ?_
  rw [Finset.mem_union, not_or] at hk_not_u; rw [mem_activeGrid_iff hV_bdd hh] at hk
  have h_not_u : ¬ Set.Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) ⊆ V₁ ∪ V₂ := fun h_sub ↦
    (isPreconnected_Icc.subset_or_subset hV₁_open hV₂_open hdisj h_sub).elim
      (hk_not_u.1 ∘ (mem_activeGrid_iff hV₁_bdd hh).mpr)
      (hk_not_u.2 ∘ (mem_activeGrid_iff hV₂_bdd hh).mpr)
  obtain ⟨z, hz_Icc, hz_not_u⟩ := Set.not_subset.mp h_not_u
  exact intervalBrouwerDegree_eq_zero_of_forall_ne (hf.mono (hk.trans subset_closure)) fun x hx ↦
    h_sep x (subset_closure (hk hx)) z ⟨subset_closure (hk hz_Icc), hz_not_u⟩
      (abs_le.mpr ⟨by linarith [hx.1, hz_Icc.2], by linarith [hx.2, hz_Icc.1]⟩)

/-- Domain additivity of `brouwerDegree1D` over disjoint open subsets `V₁, V₂ ⊆ V`. -/
theorem brouwerDegree1D_add_of_disjoint {f : ℝ → ℝ} {V V₁ V₂ : Set ℝ} {y₀ : ℝ}
    (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hf : ContinuousOn f (closure V))
    (hV₁_open : IsOpen V₁) (hV₂_open : IsOpen V₂) (hdisj : Disjoint V₁ V₂)
    (hV₁V : V₁ ⊆ V) (hV₂V : V₂ ⊆ V) (hy₀ : y₀ ∉ f '' (closure V \ (V₁ ∪ V₂))) :
    brouwerDegree1D f V y₀ = brouwerDegree1D f V₁ y₀ + brouwerDegree1D f V₂ y₀ := by
  obtain ⟨δ, hδ_pos, h_sep⟩ := exists_pos_forall_ne_of_isClosed_subset_closure hV_bdd hf
    (isClosed_closure.sdiff (hV₁_open.union hV₂_open)) Set.sdiff_subset hy₀
  obtain ⟨M, hM⟩ := exists_dyadicStep_le hδ_pos
  have h_fr_V : frontier V ⊆ closure V \ (V₁ ∪ V₂) := fun z ⟨hz_cl, hz_ni⟩ ↦ ⟨hz_cl,
    fun hz_u ↦ hz_ni (by rw [hV_open.interior_eq]; exact Set.union_subset hV₁V hV₂V hz_u)⟩
  have h_fr_V₁ : frontier V₁ ⊆ closure V \ (V₁ ∪ V₂) := fun z ⟨hz_cl, hz_ni⟩ ↦
    ⟨closure_mono hV₁V hz_cl, fun h ↦ h.elim (fun hz₁ ↦ hz_ni (by rwa [hV₁_open.interior_eq]))
      (fun hz₂ ↦ Set.disjoint_left.mp (hdisj.closure_left hV₂_open) hz_cl hz₂)⟩
  have h_fr_V₂ : frontier V₂ ⊆ closure V \ (V₁ ∪ V₂) := fun z ⟨hz_cl, hz_ni⟩ ↦
    ⟨closure_mono hV₂V hz_cl, fun h ↦ h.elim
      (fun hz₁ ↦ Set.disjoint_right.mp (hdisj.closure_right hV₁_open) hz_cl hz₁)
      (fun hz₂ ↦ hz_ni (by rwa [hV₂_open.interior_eq]))⟩
  dsimp only [brouwerDegree1D]
  rw [eventualValue_eq_of_forall_ge fun m hm ↦ gridDegree_dyadicStep_eq_of_ge hV_open hV_bdd hf
        (fun x hx z hz ↦ h_sep x hx z (h_fr_V hz)) hM hm,
      eventualValue_eq_of_forall_ge fun m hm ↦ gridDegree_dyadicStep_eq_of_ge hV₁_open
        (hV_bdd.subset hV₁V) (hf.mono (closure_mono hV₁V))
        (fun x hx z hz ↦ h_sep x (closure_mono hV₁V hx) z (h_fr_V₁ hz)) hM hm,
      eventualValue_eq_of_forall_ge fun m hm ↦ gridDegree_dyadicStep_eq_of_ge hV₂_open
        (hV_bdd.subset hV₂V) (hf.mono (closure_mono hV₂V))
        (fun x hx z hz ↦ h_sep x (closure_mono hV₂V hx) z (h_fr_V₂ hz)) hM hm]
  exact gridDegree_add_of_disjoint hV_bdd hf hV₁_open hV₂_open hdisj hV₁V hV₂V (dyadicStep_pos M)
    fun x hx z hz hle ↦ h_sep x hx z hz (hle.trans hM)

private lemma sum_sub_shift_congr_of_boundary {S : Finset ℤ} {φ₁ φ₂ : ℤ → ℤ}
    (h_right : ∀ k ∈ S, k + 1 ∉ S → φ₁ (k + 1) = φ₂ (k + 1))
    (h_left : ∀ k ∈ S, k - 1 ∉ S → φ₁ k = φ₂ k) :
    ∑ k ∈ S, (φ₁ (k + 1) - φ₁ k) = ∑ k ∈ S, (φ₂ (k + 1) - φ₂ k) := by
  classical
  let ψ : ℤ → ℤ := fun k ↦ φ₁ k - φ₂ k
  have he : Function.Injective (fun k : ℤ ↦ k + 1) := fun _ _ hEq ↦ by dsimp at hEq; omega
  let e : ℤ ↪ ℤ := ⟨fun k ↦ k + 1, he⟩
  have h1 : ∑ j ∈ S.map e ∩ S, ψ j = ∑ j ∈ S.map e, ψ j :=
    Finset.sum_subset Finset.inter_subset_left fun j hj hj_not ↦ by
      rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩
      exact sub_eq_zero.mpr (h_right k hk fun hk1 ↦ hj_not (Finset.mem_inter.mpr ⟨hj, hk1⟩))
  have h2 : ∑ j ∈ S.map e ∩ S, ψ j = ∑ k ∈ S, ψ k :=
    Finset.sum_subset Finset.inter_subset_right fun k hk hk_not ↦ sub_eq_zero.mpr
      (h_left k hk fun hp ↦ hk_not (Finset.mem_inter.mpr
        ⟨Finset.mem_map.mpr ⟨k - 1, hp, by simp only [e, Function.Embedding.coeFn_mk]; omega⟩, hk⟩))
  have h_map : ∑ j ∈ S.map e, ψ j = ∑ k ∈ S, ψ (k + 1) := Finset.sum_map S e ψ
  have h_zero : ∑ k ∈ S, (ψ (k + 1) - ψ k) = 0 := by
    rw [Finset.sum_sub_distrib, ← h_map, ← h1, ← h2, sub_self]
  have h_eq : ∑ k ∈ S, (ψ (k + 1) - ψ k) =
      ∑ k ∈ S, (φ₁ (k + 1) - φ₁ k) - ∑ k ∈ S, (φ₂ (k + 1) - φ₂ k) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [ψ]; ring
  linarith

private lemma exists_pos_forall_homotopy_ne_of_notMem_image_frontier {H : ℝ → ℝ → ℝ} {V : Set ℝ}
    {y : ℝ → ℝ} (hV_bdd : Bornology.IsBounded V)
    (hH : ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure V))
    (hy : ContinuousOn y (Set.Icc 0 1)) (h_front : ∀ t ∈ Set.Icc 0 1, y t ∉ H t '' frontier V) :
    ∃ δ > 0, ∀ s ∈ Set.Icc 0 1, ∀ x ∈ closure V, ∀ z ∈ frontier V, |x - z| ≤ δ → H s x ≠ y s := by
  have h_cl : IsCompact (closure V) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hV_bdd.closure⟩
  have h_fr : IsCompact (frontier V) :=
    h_cl.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let G : ℝ × ℝ → ℝ := fun p ↦ H p.1 p.2 - y p.1
  have hy_fst : ContinuousOn (fun p : ℝ × ℝ ↦ y p.1) (Set.Icc 0 1 ×ˢ closure V) :=
    hy.comp continuousOn_fst fun _ hp ↦ hp.1
  have hZ : IsCompact ((Set.Icc 0 1 ×ˢ closure V) ∩ G ⁻¹' {0}) :=
    (isCompact_Icc.prod h_cl).of_isClosed_subset
      ((hH.sub hy_fst).preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_closure)
        isClosed_singleton) Set.inter_subset_left
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lt_of_isCompact_of_forall_pos (hZ.prod h_fr)
    ((continuous_snd.comp continuous_fst).sub continuous_snd).abs.continuousOn
    fun ⟨⟨s, x⟩, z⟩ ⟨⟨⟨hs, _⟩, hGx⟩, hz⟩ ↦ by
      have hGx0 : H s x - y s = 0 := Set.mem_singleton_iff.mp hGx
      dsimp; rw [abs_pos, sub_ne_zero]; rintro rfl
      exact h_front s hs ⟨x, hz, sub_eq_zero.mp hGx0⟩
  exact ⟨δ, hδ_pos, fun s hs x hx z hz hle hEq ↦
    not_lt_of_ge hle
      (hδ ((s, x), z) ⟨⟨⟨hs, hx⟩, Set.mem_singleton_iff.mpr (sub_eq_zero.mpr hEq)⟩, hz⟩)⟩

/-- Homotopy invariance of `Dynamics.brouwerDegree1D`. -/
theorem brouwerDegree1D_homotopy_invariant {H : ℝ → ℝ → ℝ} {V : Set ℝ} {y : ℝ → ℝ}
    (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hH : ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure V))
    (hy : ContinuousOn y (Set.Icc 0 1)) (h_front : ∀ t ∈ Set.Icc 0 1, y t ∉ H t '' frontier V)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    brouwerDegree1D (H t) V (y t) = brouwerDegree1D (H 0) V (y 0) := by
  obtain ⟨δ, hδ_pos, h_sep⟩ :=
    exists_pos_forall_homotopy_ne_of_notMem_image_frontier hV_bdd hH hy h_front
  obtain ⟨M, hM⟩ := exists_dyadicStep_le hδ_pos
  have hHt : ∀ s ∈ Set.Icc 0 1, ContinuousOn (H s) (closure V) := fun s hs ↦
    hH.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hs, hx⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  dsimp only [brouwerDegree1D]
  rw [eventualValue_eq_of_forall_ge fun m hm ↦
        gridDegree_dyadicStep_eq_of_ge hV_open hV_bdd (hHt t ht) (h_sep t ht) hM hm,
      eventualValue_eq_of_forall_ge fun m hm ↦
        gridDegree_dyadicStep_eq_of_ge hV_open hV_bdd (hHt 0 h0) (h_sep 0 h0) hM hm]
  let h := dyadicStep M; have hh : 0 < h := dyadicStep_pos M
  have h_step : ∀ (f : ℝ → ℝ) (y₀ : ℝ) (k : ℤ), gridTerm f y₀ h k =
      nonnegStepInt (f (((k + 1 : ℤ) : ℝ) * h) - y₀) -
        nonnegStepInt (f ((k : ℝ) * h) - y₀) := fun f y₀ k ↦ by
    simp only [gridTerm_eq]
    rw [intervalBrouwerDegree_of_lt f (by linarith),
      show ((k : ℝ) + 1) * h = ((k + 1 : ℤ) : ℝ) * h by push_cast; ring]
    exact posSignInt_sub_div_two_eq_nonnegStepInt_sub _ _
  simp only [gridDegree_eq]; rw [Finset.sum_congr rfl fun k _ ↦ h_step (H t) (y t) k,
    Finset.sum_congr rfl fun k _ ↦ h_step (H 0) (y 0) k]
  have h_pt_sign : ∀ x ∈ V, (∃ z ∈ frontier V, |x - z| ≤ h) →
      nonnegStepInt (H t x - y t) = nonnegStepInt (H 0 x - y 0) := fun x hx ⟨z, hz, hxz⟩ ↦ by
    apply nonnegStepInt_eq_of_posSignInt_eq
    have h_sub : Set.Icc 0 t ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right ht.2
    have hHx : ContinuousOn (fun s ↦ H s x) (Set.Icc 0 1) :=
      hH.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, subset_closure hx⟩
    simpa using posSignInt_sub_eq_of_continuousOn_ne (f := fun s ↦ H s x - y s) (y₀ := 0) ht.1
      ((hHx.sub hy).mono h_sub) fun s hs ↦
        sub_ne_zero.mpr (h_sep s (h_sub hs) x (subset_closure hx) z hz (hxz.trans hM))
  refine sum_sub_shift_congr_of_boundary (S := activeGrid V h)
    (φ₁ := fun k ↦ nonnegStepInt (H t ((k : ℝ) * h) - y t))
    (φ₂ := fun k ↦ nonnegStepInt (H 0 ((k : ℝ) * h) - y 0))
    (fun k hk hk_s ↦ ?_) (fun k hk hk_p ↦ ?_)
  · rcases exists_frontier_dist_le_of_succ_not_mem_activeGrid hV_open hV_bdd hh hk hk_s
      with ⟨hx_V, h_fr_k⟩
    exact h_pt_sign (((k + 1 : ℤ) : ℝ) * h) hx_V h_fr_k
  · rcases exists_frontier_dist_le_of_pred_not_mem_activeGrid hV_open hV_bdd hh hk hk_p
      with ⟨hx_V, h_fr_k⟩
    exact h_pt_sign ((k : ℝ) * h) hx_V h_fr_k

/-- `Dynamics.brouwerDegree1D` satisfies all five Browder axioms of `Dynamics.IsBrouwerDegree` on
`ℝ`. -/
theorem isBrouwerDegree_brouwerDegree1D : IsBrouwerDegree brouwerDegree1D := by
  rw [isBrouwerDegree_iff]
  exact ⟨fun hfg ↦ brouwerDegree1D_congr_closure hfg,
    fun _ hV_bdd hf _ hdeg ↦ mem_image_of_brouwerDegree1D_ne_zero hV_bdd hf hdeg,
    fun hV_open hV_bdd hy₀ ↦ brouwerDegree1D_id hV_open hV_bdd hy₀,
    fun hV_open hV_bdd hf hV₁_open hV₂_open hdisj hV₁V hV₂V hy₀ ↦
      brouwerDegree1D_add_of_disjoint hV_open hV_bdd hf hV₁_open hV₂_open hdisj hV₁V hV₂V hy₀,
    fun hV_open hV_bdd hH hy h_front _ ht ↦
      brouwerDegree1D_homotopy_invariant hV_open hV_bdd hH hy h_front ht⟩

/- Safe global instance: `ℝ` is a concrete ground type with a unique Browder degree theory on
admissible triples (`isBrouwerDegree_unique`), so no typeclass loop or diamond can arise. -/
/-- Canonical `BrouwerDegreeTheory` instance on `ℝ` constructed via `Dynamics.brouwerDegree1D`. -/
noncomputable instance instBrouwerDegreeTheoryReal : BrouwerDegreeTheory ℝ :=
  BrouwerDegreeTheory.ofIsBrouwerDegree brouwerDegree1D isBrouwerDegree_brouwerDegree1D

/-- Evaluating `brouwerDegree` on `ℝ` gives `brouwerDegree1D`. -/
theorem brouwerDegree_real_eq_brouwerDegree1D (f : ℝ → ℝ) (V : Set ℝ) (y₀ : ℝ) :
    brouwerDegree f V y₀ = brouwerDegree1D f V y₀ := rfl

/-- Any function `d` satisfying `IsBrouwerDegree` agrees with `brouwerDegree1D` on every bounded
open subset `V ⊆ ℝ` when `f` is continuous on `closure V` and `y₀ ∉ f '' frontier V`. -/
theorem isBrouwerDegree_eq_brouwerDegree1D {d : (ℝ → ℝ) → Set ℝ → ℝ → ℤ} (hd : IsBrouwerDegree d)
    {f : ℝ → ℝ} {V : Set ℝ} {y₀ : ℝ} (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hf : ContinuousOn f (closure V)) (hy₀ : y₀ ∉ f '' frontier V) :
    d f V y₀ = brouwerDegree1D f V y₀ :=
  isBrouwerDegree_unique hd isBrouwerDegree_brouwerDegree1D hV_open hV_bdd hf hy₀

/-- Any function `d` satisfying `IsBrouwerDegree` agrees with `brouwerDegree1D` on every
`IsAdmissibleTriple`. -/
theorem isBrouwerDegree_eq_brouwerDegree1D_of_isAdmissibleTriple {d : (ℝ → ℝ) → Set ℝ → ℝ → ℤ}
    (hd : IsBrouwerDegree d) {f : ℝ → ℝ} {V : Set ℝ} {y₀ : ℝ} (ht : IsAdmissibleTriple f V y₀) :
    d f V y₀ = brouwerDegree1D f V y₀ :=
  isBrouwerDegree_eq_brouwerDegree1D hd ht.isOpen ht.isBounded ht.continuousOn
    ht.notMem_image_frontier

/-- For any `BrouwerDegreeTheory` structure `inst` on `ℝ`, `brouwerDegree` equals `brouwerDegree1D`
on admissible triples. -/
theorem brouwerDegree_eq_brouwerDegree1D {inst : BrouwerDegreeTheory ℝ} {f : ℝ → ℝ} {V : Set ℝ}
    {y₀ : ℝ} (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hf : ContinuousOn f (closure V))
    (hy₀ : y₀ ∉ f '' frontier V) : @brouwerDegree ℝ _ _ inst f V y₀ = brouwerDegree1D f V y₀ :=
  isBrouwerDegree_eq_brouwerDegree1D (@BrouwerDegreeTheory.isBrouwerDegree_deg ℝ _ _ inst)
    hV_open hV_bdd hf hy₀

/-- Existence and uniqueness of the one-dimensional Brouwer degree on the subtype of admissible
triples `IsAdmissibleTriple` in `ℝ`. -/
theorem existsUnique_oneDimBrouwerDegree :
    ∃! d_adm : {t : (ℝ → ℝ) × Set ℝ × ℝ // IsAdmissibleTriple t.1 t.2.1 t.2.2} → ℤ,
      ∃ d : (ℝ → ℝ) → Set ℝ → ℝ → ℤ, IsBrouwerDegree d ∧
        ∀ t : {t : (ℝ → ℝ) × Set ℝ × ℝ // IsAdmissibleTriple t.1 t.2.1 t.2.2},
          d_adm t = d t.1.1 t.1.2.1 t.1.2.2 := by
  refine ⟨fun t ↦ brouwerDegree1D t.1.1 t.1.2.1 t.1.2.2,
    ⟨brouwerDegree1D, isBrouwerDegree_brouwerDegree1D, fun _ ↦ rfl⟩, ?_⟩
  rintro d_adm ⟨d, hd, hd_eq⟩; funext t
  exact (hd_eq t).trans (isBrouwerDegree_eq_brouwerDegree1D_of_isAdmissibleTriple hd t.2)

end GlobalBrouwerDegree

section SimpleRootDegree

private lemma eventually_lt_and_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {x₀ y₀ f' : ℝ}
    (hd : HasDerivAt f f' x₀) (hx₀ : f x₀ = y₀) (hf' : 0 < f') :
    ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), f (x₀ - r) < y₀ ∧ y₀ < f (x₀ + r) := by
  have h_nhds : {w : ℝ | |w - f'| < f' / 2} ∈ nhds f' := Metric.ball_mem_nhds f' (half_pos hf')
  have h_neg : Filter.Tendsto (fun r : ℝ ↦ -r) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
       by filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using neg_ne_zero.mpr hr.ne'⟩
  filter_upwards [self_mem_nhdsWithin, hd.tendsto_slope_zero_right h_nhds,
    (hd.tendsto_slope_zero.comp h_neg) h_nhds] with r (hr : 0 < r) hpos hneg
  dsimp at hpos hneg; rw [hx₀, inv_mul_eq_div] at hpos hneg
  rw [show x₀ + -r = x₀ - r by ring] at hneg
  have h1 : f' / 2 < (f (x₀ + r) - y₀) / r := by linarith [(abs_lt.mp hpos).1]
  have h2 : f' / 2 < (y₀ - f (x₀ - r)) / r := by
    linarith [(abs_lt.mp hneg).1, show (f (x₀ - r) - y₀) / (-r) = (y₀ - f (x₀ - r)) / r by ring]
  have h3 : 0 < (f' / 2) * r := mul_pos (half_pos hf') hr
  exact ⟨by linarith [(lt_div_iff₀ hr).mp h2], by linarith [(lt_div_iff₀ hr).mp h1]⟩

private lemma eventually_gt_and_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {x₀ y₀ f' : ℝ}
    (hd : HasDerivAt f f' x₀) (hx₀ : f x₀ = y₀) (hf' : f' < 0) :
    ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), y₀ < f (x₀ - r) ∧ f (x₀ + r) < y₀ := by
  filter_upwards [eventually_lt_and_gt_of_hasDerivAt_pos hd.neg (neg_inj.mpr hx₀) (neg_pos.mpr hf')]
    with r ⟨h1, h2⟩ using ⟨neg_lt_neg_iff.mp h1, neg_lt_neg_iff.mp h2⟩

/-- At a simple root `f x₀ = y₀` with `HasDerivAt f f' x₀` and `f' ≠ 0`, for all sufficiently small
`r > 0`, `intervalBrouwerDegree` on `(x₀ - r, x₀ + r)` equals `realSignInt f'`. -/
theorem eventually_intervalBrouwerDegree_eq_realSignInt_of_hasDerivAt
    {f : ℝ → ℝ} {x₀ y₀ f' : ℝ} (hd : HasDerivAt f f' x₀) (hx₀ : f x₀ = y₀) (hf' : f' ≠ 0) :
    ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0),
      intervalBrouwerDegree f (x₀ - r) (x₀ + r) y₀ = realSignInt f' := by
  rcases lt_or_gt_of_ne hf' with hf'_n | hf'_p
  · filter_upwards [self_mem_nhdsWithin, eventually_gt_and_lt_of_hasDerivAt_neg hd hx₀ hf'_n]
      with r (hr : 0 < r) ⟨h1, h2⟩
    rw [intervalBrouwerDegree_eq_neg_one_of_gt_of_lt (by linarith) h1 h2, realSignInt_of_neg hf'_n]
  · filter_upwards [self_mem_nhdsWithin, eventually_lt_and_gt_of_hasDerivAt_pos hd hx₀ hf'_p]
      with r (hr : 0 < r) ⟨h1, h2⟩
    rw [intervalBrouwerDegree_eq_one_of_lt_of_lt (by linarith) h1 h2, realSignInt_of_pos hf'_p]

/-- At a simple root `f x₀ = y₀` with `HasDerivAt f f' x₀` and `f' ≠ 0`, for all sufficiently small
`r > 0`, `f` omits `y₀` at `x₀ - r` and `x₀ + r`. -/
theorem eventually_endpoint_ne_of_hasDerivAt
    {f : ℝ → ℝ} {x₀ y₀ f' : ℝ} (hd : HasDerivAt f f' x₀) (hx₀ : f x₀ = y₀) (hf' : f' ≠ 0) :
    ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), f (x₀ - r) ≠ y₀ ∧ f (x₀ + r) ≠ y₀ := by
  rcases lt_or_gt_of_ne hf' with hf'_n | hf'_p
  · filter_upwards [eventually_gt_and_lt_of_hasDerivAt_neg hd hx₀ hf'_n] with r ⟨h1, h2⟩
      using ⟨h1.ne', h2.ne⟩
  · filter_upwards [eventually_lt_and_gt_of_hasDerivAt_pos hd hx₀ hf'_p] with r ⟨h1, h2⟩
      using ⟨h1.ne, h2.ne'⟩

/-- At a simple root `f x₀ = y₀` with `HasDerivAt f f' x₀` and `f' ≠ 0`, there exists `r > 0` such
that `f (x₀ ± r) ≠ y₀` and `intervalBrouwerDegree` equals `realSignInt f'`. -/
theorem exists_pos_intervalBrouwerDegree_eq_realSignInt_of_hasDerivAt
    {f : ℝ → ℝ} {x₀ y₀ f' : ℝ} (hd : HasDerivAt f f' x₀) (hx₀ : f x₀ = y₀) (hf' : f' ≠ 0) :
    ∃ r > 0, f (x₀ - r) ≠ y₀ ∧ f (x₀ + r) ≠ y₀ ∧
      intervalBrouwerDegree f (x₀ - r) (x₀ + r) y₀ = realSignInt f' := by
  rcases (eventually_mem_nhdsWithin.and ((eventually_endpoint_ne_of_hasDerivAt hd hx₀ hf').and
    (eventually_intervalBrouwerDegree_eq_realSignInt_of_hasDerivAt hd hx₀ hf'))).exists
    with ⟨r, hr, ⟨h1, h2⟩, h3⟩
  exact ⟨r, hr, h1, h2, h3⟩

/-- For continuous `f` at a simple root `f x₀ = y₀` with `HasDerivAt f f' x₀` and `f' ≠ 0`, there
exists `r > 0` such that `y₀ ∉ f '' frontier (Set.Ioo (x₀ - r) (x₀ + r))` and `brouwerDegree`
equals `realSignInt f'`. -/
theorem exists_pos_brouwerDegree_Ioo_eq_realSignInt_of_hasDerivAt
    {f : ℝ → ℝ} {x₀ y₀ f' : ℝ} (hf : Continuous f) (hd : HasDerivAt f f' x₀) (hx₀ : f x₀ = y₀)
    (hf' : f' ≠ 0) : ∃ r > 0, y₀ ∉ f '' frontier (Set.Ioo (x₀ - r) (x₀ + r)) ∧
      brouwerDegree f (Set.Ioo (x₀ - r) (x₀ + r)) y₀ = realSignInt f' := by
  obtain ⟨r, hr, hne1, hne2, hdeg⟩ :=
    exists_pos_intervalBrouwerDegree_eq_realSignInt_of_hasDerivAt hd hx₀ hf'
  refine ⟨r, hr, ?_, by rw [brouwerDegree_Ioo_eq_intervalBrouwerDegree hf.continuousOn hne1 hne2,
    hdeg]⟩
  rw [frontier_Ioo (by linarith : x₀ - r < x₀ + r)]; rintro ⟨x, rfl | rfl, hEq⟩
  · exact hne1 hEq
  · exact hne2 hEq

/-- At an isolated root `a ∈ Set.Ioo u v` of `f x = y₀` where `f` is continuous on `Set.Icc u v`
and has `HasDerivAt f f' a` with `f' ≠ 0`, `brouwerDegree` on `Set.Ioo u v` equals
`realSignInt f'`. -/
theorem brouwerDegree_Ioo_eq_realSignInt_of_hasDerivAt
    {f : ℝ → ℝ} {u v a y₀ f' : ℝ} (ha : a ∈ Set.Ioo u v) (hf : ContinuousOn f (Set.Icc u v))
    (hfa : f a = y₀) (hne : ∀ z ∈ Set.Icc u v \ {a}, f z ≠ y₀) (hd : HasDerivAt f f' a)
    (hf' : f' ≠ 0) : brouwerDegree f (Set.Ioo u v) y₀ = realSignInt f' := by
  have huv : u < v := ha.1.trans ha.2
  have hδ_pos : 0 < min (a - u) (v - a) := lt_min (sub_pos.mpr ha.1) (sub_pos.mpr ha.2)
  have h_ev : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r ∈ Set.Ioo 0 (min (a - u) (v - a)) ∧
      (f (a - r) ≠ y₀ ∧ f (a + r) ≠ y₀) ∧
      intervalBrouwerDegree f (a - r) (a + r) y₀ = realSignInt f' := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos, eventually_endpoint_ne_of_hasDerivAt hd hfa hf',
      eventually_intervalBrouwerDegree_eq_realSignInt_of_hasDerivAt hd hfa hf']
      with r hr h_end h_deg using ⟨hr, h_end, h_deg⟩
  rcases h_ev.exists with ⟨r, ⟨_, hr_lt⟩, ⟨hne1, hne2⟩, h_int_deg⟩
  have hr_au : r < a - u := hr_lt.trans_le (min_le_left _ _)
  have hr_va : r < v - a := hr_lt.trans_le (min_le_right _ _)
  have h_Ioo : Set.Ioo (a - r) (a + r) ⊆ Set.Ioo u v :=
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [brouwerDegree_excision isOpen_Ioo (Metric.isBounded_Ioo u v) (by rwa [closure_Ioo huv.ne])
      isOpen_Ioo h_Ioo (by
        rw [closure_Ioo huv.ne]; rintro ⟨z, ⟨hz_Icc, hz_not⟩, hfz⟩
        exact hne z ⟨hz_Icc, fun (hza : z = a) ↦ hz_not (hza ▸ ⟨by linarith, by linarith⟩)⟩ hfz),
    brouwerDegree_Ioo_eq_intervalBrouwerDegree
      (hf.mono fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) hne1 hne2, h_int_deg]

/-- At an isolated simple root `a ∈ Set.Ioo u v` of `f x = y₀` with `HasDerivAt f f' a` (`f' ≠ 0`),
`brouwerDegree` on `Set.Ioo u v` is nonzero. -/
theorem brouwerDegree_Ioo_ne_zero_of_hasDerivAt
    {f : ℝ → ℝ} {u v a y₀ f' : ℝ} (ha : a ∈ Set.Ioo u v) (hf : ContinuousOn f (Set.Icc u v))
    (hfa : f a = y₀) (hne : ∀ z ∈ Set.Icc u v \ {a}, f z ≠ y₀) (hd : HasDerivAt f f' a)
    (hf' : f' ≠ 0) : brouwerDegree f (Set.Ioo u v) y₀ ≠ 0 := by
  rw [brouwerDegree_Ioo_eq_realSignInt_of_hasDerivAt ha hf hfa hne hd hf']
  exact realSignInt_ne_zero hf'

/-- On any bounded open set `V ⊆ ℝ`, at an isolated simple root `a ∈ V` of `f x = y₀` with
`HasDerivAt f f' a` (`f' ≠ 0`), `brouwerDegree` on `V` equals `realSignInt f'`. -/
theorem brouwerDegree_eq_realSignInt_of_hasDerivAt {f : ℝ → ℝ} {V : Set ℝ}
    {a y₀ f' : ℝ} (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V) (ha : a ∈ V)
    (hf : ContinuousOn f (closure V)) (hfa : f a = y₀) (hne : ∀ z ∈ closure V \ {a}, f z ≠ y₀)
    (hd : HasDerivAt f f' a) (hf' : f' ≠ 0) : brouwerDegree f V y₀ = realSignInt f' := by
  obtain ⟨δ, hδ_pos, h_ball⟩ := Metric.isOpen_iff.mp hV_open a ha
  have hr_pos : 0 < δ / 2 := half_pos hδ_pos
  have h_sub_V : Set.Icc (a - δ / 2) (a + δ / 2) ⊆ V := fun z hz ↦ h_ball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have ha_Ioo : a ∈ Set.Ioo (a - δ / 2) (a + δ / 2) := ⟨by linarith, by linarith⟩
  rw [brouwerDegree_excision hV_open hV_bdd hf isOpen_Ioo (Set.Ioo_subset_Icc_self.trans h_sub_V)
    fun ⟨z, ⟨hz_cl, hz_not⟩, hfz⟩ ↦ hne z ⟨hz_cl, fun hza ↦ hz_not (hza ▸ ha_Ioo)⟩ hfz]
  exact brouwerDegree_Ioo_eq_realSignInt_of_hasDerivAt ha_Ioo
    (hf.mono (h_sub_V.trans subset_closure)) hfa
    (fun z ⟨hz_Icc, hza⟩ ↦ hne z ⟨subset_closure (h_sub_V hz_Icc), hza⟩) hd hf'

/-- On any bounded open set `V ⊆ ℝ`, at an isolated simple root `a ∈ V` of `f x = y₀` with
`HasDerivAt f f' a` (`f' ≠ 0`), `brouwerDegree` on `V` is nonzero. -/
theorem brouwerDegree_ne_zero_of_hasDerivAt {f : ℝ → ℝ} {V : Set ℝ}
    {a y₀ f' : ℝ} (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V) (ha : a ∈ V)
    (hf : ContinuousOn f (closure V)) (hfa : f a = y₀) (hne : ∀ z ∈ closure V \ {a}, f z ≠ y₀)
    (hd : HasDerivAt f f' a) (hf' : f' ≠ 0) : brouwerDegree f V y₀ ≠ 0 := by
  rw [brouwerDegree_eq_realSignInt_of_hasDerivAt hV_open hV_bdd ha hf hfa hne hd hf']
  exact realSignInt_ne_zero hf'

/-- If `D ∈ nhds a`, `f` is continuous on `D` with `f a = 0`, and `HasDerivAt f f' a` holds with
`f' ≠ 0`, then there exists `r > 0` such that `closure (Set.Ioo (a - r) (a + r)) ⊆ D`, `a` is the
unique zero on `[a - r, a + r]`, and `brouwerDegree` is nonzero. -/
theorem exists_Ioo_subset_and_brouwerDegree_ne_zero_of_hasDerivAt
    {f : ℝ → ℝ} {D : Set ℝ} {a f' : ℝ} (hD : D ∈ nhds a) (hf : ContinuousOn f D) (hfa : f a = 0)
    (hd : HasDerivAt f f' a) (hf' : f' ≠ 0) :
    ∃ r > 0, closure (Set.Ioo (a - r) (a + r)) ⊆ D ∧ a ∈ Set.Ioo (a - r) (a + r) ∧
      (∀ z ∈ closure (Set.Ioo (a - r) (a + r)) \ {a}, f z ≠ 0) ∧
      brouwerDegree f (Set.Ioo (a - r) (a + r)) 0 ≠ 0 := by
  rcases Metric.mem_nhdsWithin_iff.mp (hd.tendsto_slope_zero (isOpen_ne.mem_nhds hf'))
    with ⟨δ₁, hδ₁_pos, hδ₁⟩
  rcases Metric.mem_nhds_iff.mp hD with ⟨δ₂, hδ₂_pos, hδ₂⟩
  let r := min δ₁ δ₂ / 2
  have hr_pos : 0 < r := half_pos (lt_min hδ₁_pos hδ₂_pos)
  have hr_δ₁ : r < δ₁ := (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_left _ _)
  have hr_δ₂ : r < δ₂ := (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_right _ _)
  have h_cl : closure (Set.Ioo (a - r) (a + r)) = Set.Icc (a - r) (a + r) :=
    closure_Ioo (by linarith : a - r < a + r).ne
  have h_sub_D : Set.Icc (a - r) (a + r) ⊆ D := fun z hz ↦ hδ₂ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have h_iso : ∀ z ∈ Set.Icc (a - r) (a + r) \ {a}, f z ≠ 0 := fun z ⟨hz_Icc, hza⟩ hfz ↦ by
    have h_nz := hδ₁ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
                         exact ⟨by linarith [hz_Icc.1], by linarith [hz_Icc.2]⟩,
      sub_ne_zero.mpr hza⟩
    dsimp at h_nz; rw [add_sub_cancel, hfz, hfa, sub_zero, mul_zero] at h_nz; exact h_nz rfl
  have ha_mem : a ∈ Set.Ioo (a - r) (a + r) := ⟨by linarith, by linarith⟩
  exact ⟨r, hr_pos, h_cl.symm ▸ h_sub_D, ha_mem, h_cl.symm ▸ h_iso,
    brouwerDegree_Ioo_ne_zero_of_hasDerivAt ha_mem (hf.mono h_sub_D) hfa h_iso hd hf'⟩

/-- Concrete non-vacuity witness on `ℝ`: the reflection map `x ↦ -x` on `Metric.ball 0 1` has
Brouwer degree `-1` at `0`. -/
theorem brouwerDegree_neg_unit_ball :
    brouwerDegree (fun x : ℝ ↦ -x) (Metric.ball (0 : ℝ) 1) 0 = -1 := by
  have hd : HasDerivAt (fun x : ℝ ↦ -x) (-1) 0 := by simpa using hasDerivAt_neg (0 : ℝ)
  rw [brouwerDegree_eq_realSignInt_of_hasDerivAt Metric.isOpen_ball Metric.isBounded_ball
    (Metric.mem_ball_self zero_lt_one) continuous_neg.continuousOn neg_zero
    (fun z hz h0 ↦ hz.2 (neg_eq_zero.mp h0)) hd (by norm_num), realSignInt_of_neg (by norm_num)]

end SimpleRootDegree

end Dynamics
