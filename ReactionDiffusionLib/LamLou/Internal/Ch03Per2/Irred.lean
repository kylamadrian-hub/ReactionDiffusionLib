/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Irreducibility and the spreading of positivity (internal)

* `IsIrred R`: every nonempty proper set `Z` of components has a coupling `R k l` from some
  `l ∈ Z` to some `k ∉ Z`;
* `isIrred_of_pow_pos`: a cooperative matrix `M` (off-diagonal entries `≥ 0`) with
  `(α I + M)^m` componentwise positive is irreducible for `R k l := 0 < M k l` (a reducible
  matrix has a zero block, which its powers keep: `pow_apply_eq_zero_of_block`);
* `iterate_univ`: if a map `f` keeps a property `nn`, enlarges the set `Pos v` of positive
  components and adds every component coupled to it, then `Pos (f^[K] v) = univ` once
  `Pos v ≠ ∅` (each step adds a component until all `K` are reached).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.isIrred_of_pow_pos`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.iterate_univ`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per2

open Set

variable {K : ℕ}

/-- **Irreducibility of a coupling relation** on the components `Fin K`. -/
def IsIrred (R : Fin K → Fin K → Prop) : Prop :=
  ∀ Z : Set (Fin K), Z.Nonempty → Z ≠ univ → ∃ k ∉ Z, ∃ l ∈ Z, R k l

/-- Matrices with a zero block `A_{ℓm} = 0` (`ℓ ∈ Z`, `m ∉ Z`) are closed under powers. -/
theorem pow_apply_eq_zero_of_block (Z : Set (Fin K)) (A : Matrix (Fin K) (Fin K) ℝ)
    (hA : ∀ l ∈ Z, ∀ m ∉ Z, A l m = 0) (n : ℕ) : ∀ l ∈ Z, ∀ m ∉ Z, (A ^ n) l m = 0 := by
  induction n with
  | zero =>
    intro l hl m hm
    have hlm : l ≠ m := fun h => hm (h ▸ hl)
    simp [Matrix.one_apply_ne hlm]
  | succ n ih =>
    intro l hl m hm
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ Z
    · rw [hA j hj m hm, mul_zero]
    · rw [ih l hl j hj, zero_mul]

/-- **Irreducibility from a positive power** (Theorem 3.2.6's definition). -/
theorem isIrred_of_pow_pos {M : Matrix (Fin K) (Fin K) ℝ} (hM : ∀ k l, k ≠ l → 0 ≤ M k l)
    {m : ℕ} {α : ℝ} (hpos : ∀ k l, 0 < ((α • (1 : Matrix (Fin K) (Fin K) ℝ) + M) ^ m) k l) :
    IsIrred fun k l => 0 < M k l := by
  intro Z ⟨l₀, hl₀⟩ hZ
  by_contra hcon
  push Not at hcon
  obtain ⟨k₀, hk₀⟩ : ∃ k, k ∉ Z := by
    by_contra h
    push Not at h
    exact hZ (eq_univ_of_forall h)
  have hblock : ∀ k ∈ Zᶜ, ∀ l ∉ Zᶜ, (α • (1 : Matrix (Fin K) (Fin K) ℝ) + M) k l = 0 := by
    intro k hk l hl
    have hl' : l ∈ Z := not_not.1 hl
    have hkl : k ≠ l := fun h => hk (h ▸ hl')
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hkl, smul_zero,
      zero_add]
    exact le_antisymm (hcon k hk l hl') (hM k l hkl)
  have h := pow_apply_eq_zero_of_block Zᶜ _ hblock m k₀ hk₀ l₀ (fun h => h hl₀)
  exact (hpos k₀ l₀).ne' h

/-- **The supremum of a nonnegative family is positive** unless all values vanish. -/
theorem exists_pos_of_isLUB_pos {ι : Type*} {f : ι → ℝ} {S : Set ι} {M : ℝ}
    (hM : IsLUB (f '' S) M) (hpos : 0 < M) : ∃ i ∈ S, 0 < f i := by
  by_contra hcon
  push Not at hcon
  have : M ≤ 0 := hM.2 fun y ⟨i, hi, hy⟩ => hy ▸ hcon i hi
  linarith

/-- **Spreading of positivity.** See the module docstring. -/
theorem iterate_univ {V : Type*} (f : V → V) (nn : V → Prop) (Pos : V → Set (Fin K))
    (R : Fin K → Fin K → Prop) (hR : IsIrred R) (hnn : ∀ v, nn v → nn (f v))
    (hmono : ∀ v, nn v → Pos v ⊆ Pos (f v))
    (hcoup : ∀ v, nn v → ∀ k l, l ∈ Pos v → R k l → k ∈ Pos (f v)) {v : V} (hv : nn v)
    (hne : (Pos v).Nonempty) : Pos (f^[K] v) = univ := by
  have key : ∀ j : ℕ, nn (f^[j] v) ∧ (Pos (f^[j] v) = univ ∨ j < (Pos (f^[j] v)).ncard) := by
    intro j
    induction j with
    | zero =>
      refine ⟨hv, Or.inr ?_⟩
      simpa using (Set.ncard_pos (toFinite _)).2 hne
    | succ j ih =>
      obtain ⟨hj, hcase⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨hnn _ hj, ?_⟩
      by_cases hU : Pos (f^[j] v) = univ
      · exact Or.inl (eq_univ_of_univ_subset (hU ▸ hmono _ hj))
      · right
        have hjlt := hcase.resolve_left hU
        have hSne : (Pos (f^[j] v)).Nonempty :=
          (Set.ncard_pos (toFinite _)).1 (lt_of_le_of_lt (Nat.zero_le j) hjlt)
        obtain ⟨k, hk, l, hl, hkl⟩ := hR _ hSne hU
        have hsub : Pos (f^[j] v) ⊂ Pos (f (f^[j] v)) :=
          ssubset_of_subset_not_subset (hmono _ hj) fun h => hk (h (hcoup _ hj k l hl hkl))
        have := Set.ncard_lt_ncard hsub (toFinite _)
        omega
  obtain ⟨-, hcase⟩ := key K
  rcases hcase with h | h
  · exact h
  · exfalso
    have : (Pos (f^[K] v)).ncard ≤ K := by
      calc (Pos (f^[K] v)).ncard ≤ (univ : Set (Fin K)).ncard := Set.ncard_le_ncard
            (subset_univ _) (toFinite _)
        _ = K := by simp
    omega

end ReactionDiffusionLib.LamLou.Internal.Ch03Per2

end
