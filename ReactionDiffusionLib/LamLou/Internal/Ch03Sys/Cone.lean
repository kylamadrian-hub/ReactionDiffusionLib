/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppB.IsSolidCone
public import ReactionDiffusionLib.LamLou.AppB.IsTotalCone
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContCone

/-!
# The cone of componentwise nonnegative vectors in `C(S)^K`

Lam–Lou, §3.2 (pp. 62–64): the cooperative systems of Chapter 3 are studied on `[C(Ω̄)]^K`
with the order of componentwise nonnegative functions. Here `S` is a compact space (`Ω̄`) and
`C(S)^K` is the Banach space `Fin K → C(S, ℝ)` with the sup norm.

## Main statements

* `sysCone`: `{φ | φ_j(x) ≥ 0 for all j, x}`.
* `isSolidCone_sysCone`, `isTotalCone_sysCone`, `mem_interior_sysCone` (interior = strictly
  positive components).
* `norm_le_of_mem_sysCone`: the cone is normal (`0 ≤ φ ≤ ψ ⇒ ‖φ‖ ≤ ‖ψ‖`).
* `norm_le_norm_apply_one`: a positive operator `T` on `C(S)` has `‖T‖ ≤ ‖T 1‖`.
* `cone_add_mem`, `cone_zero_mem`, `cone_smul_mem`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.2.
-/

public section

open Set
open scoped Pointwise

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

/-- A cone contains `0`. -/
theorem cone_zero_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hK : IsCone K) : (0 : X) ∈ K := by
  have h : (0 : X) ∈ K ∩ -K := by rw [hK.2.2]; rfl
  exact h.1

/-- A cone is closed under addition. -/
theorem cone_add_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hK : IsCone K) {x y : X} (hx : x ∈ K) (hy : y ∈ K) : x + y ∈ K := by
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ K :=
    hK.1.2 hx hy (by norm_num) (by norm_num) (by norm_num)
  have h2 := hK.2.1 2 (by norm_num) (Set.smul_mem_smul_set hm)
  have : (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = x + y := by module
  rwa [this] at h2

/-- A cone is closed under multiplication by nonnegative scalars. -/
theorem cone_smul_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hK : IsCone K) {x : X} (hx : x ∈ K) {t : ℝ} (ht : 0 ≤ t) : t • x ∈ K :=
  hK.2.1 t ht (Set.smul_mem_smul_set hx)

/-- The cone of componentwise nonnegative vectors in `C(S)^K = Fin K → C(S, ℝ)`. -/
@[expose] def sysCone (S : Type*) [TopologicalSpace S] (K : ℕ) : Set (Fin K → C(S, ℝ)) :=
  {φ | ∀ j x, 0 ≤ φ j x}

variable {S : Type*} [TopologicalSpace S] {K : ℕ}

theorem mem_sysCone {φ : Fin K → C(S, ℝ)} : φ ∈ sysCone S K ↔ ∀ j x, 0 ≤ φ j x := Iff.rfl

theorem sysCone_eq_pi : sysCone S K = univ.pi fun _ => nonnegCone S := by
  ext φ
  simp [sysCone, nonnegCone, mem_pi]

variable [CompactSpace S]

/-- `sysCone` is a cone (Lam–Lou, Definition B.2.1(1)). -/
theorem isCone_sysCone : IsCone (sysCone S K) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [sysCone_eq_pi]
    exact isClosed_set_pi fun _ _ => isCone_nonnegCone.1.1
  · intro φ hφ ψ hψ s t hs ht _ j x
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hφ j x)) (mul_nonneg ht (hψ j x))
  · rintro μ hμ _ ⟨φ, hφ, rfl⟩ j x
    simp only [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_nonneg hμ (hφ j x)
  · ext φ
    simp only [mem_inter_iff, mem_neg, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      funext j
      ext x
      have := h2 j x
      simp only [Pi.neg_apply, ContinuousMap.neg_apply] at this
      simp only [Pi.zero_apply, ContinuousMap.zero_apply]
      linarith [h1 j x]
    · rintro rfl
      exact ⟨fun _ _ => le_rfl, fun _ _ => by simp⟩

/-- The interior of `sysCone` consists of the vectors with strictly positive components. -/
theorem mem_interior_sysCone {φ : Fin K → C(S, ℝ)} :
    φ ∈ interior (sysCone S K) ↔ ∀ j x, 0 < φ j x := by
  rw [sysCone_eq_pi, interior_pi_set finite_univ]
  simp only [mem_pi, mem_univ, true_implies, mem_interior_nonnegCone]

/-- `sysCone` is a solid cone (Lam–Lou, Definition B.2.1(3)). -/
theorem isSolidCone_sysCone : IsSolidCone (sysCone S K) :=
  ⟨isCone_sysCone, ⟨fun _ => 1, mem_interior_sysCone.2 fun _ _ => one_pos⟩⟩

/-- `sysCone` is a total cone (Lam–Lou, Definition B.2.1(2)): `K − K` is the whole space. -/
theorem isTotalCone_sysCone : IsTotalCone (sysCone S K) := by
  refine ⟨isCone_sysCone, ?_⟩
  have huniv : {z : Fin K → C(S, ℝ) | ∃ x ∈ sysCone S K, ∃ y ∈ sysCone S K, z = x - y} =
      univ := by
    refine eq_univ_of_forall fun z => ?_
    refine ⟨fun j => z j + ‖z j‖ • 1, fun j x => ?_, fun j => ‖z j‖ • 1, fun j x => ?_, ?_⟩
    · have h := (abs_le.1 ((Real.norm_eq_abs _).symm ▸ (z j).norm_coe_le_norm x)).1
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
      linarith
    · simp
    · funext j
      simp
  rw [huniv]
  exact dense_univ

/-- Strong positivity in `C(S)^K`: `T(K \ {0}) ⊆ int K` from pointwise positivity. -/
theorem image_diff_subset_interior_sysCone {T : (Fin K → C(S, ℝ)) → Fin K → C(S, ℝ)}
    (hT : ∀ f ∈ sysCone S K, f ≠ 0 → ∀ j x, 0 < T f j x) :
    T '' (sysCone S K \ {0}) ⊆ interior (sysCone S K) := by
  rintro _ ⟨f, ⟨hf, hf0⟩, rfl⟩
  exact mem_interior_sysCone.2 (hT f hf hf0)

/-- The cone `sysCone` is normal: `0 ≤ φ ≤ ψ` componentwise gives `‖φ‖ ≤ ‖ψ‖`. -/
theorem norm_le_of_mem_sysCone {φ ψ : Fin K → C(S, ℝ)} (hφ : φ ∈ sysCone S K)
    (hψφ : ψ - φ ∈ sysCone S K) : ‖φ‖ ≤ ‖ψ‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg ψ)).2 fun j => ?_
  refine (ContinuousMap.norm_le _ (norm_nonneg ψ)).2 fun x => ?_
  have h1 := hφ j x
  have h2 := hψφ j x
  simp only [Pi.sub_apply, ContinuousMap.sub_apply] at h2
  have h3 : ψ j x ≤ ‖ψ‖ := (le_abs_self _).trans
    (((Real.norm_eq_abs _).symm ▸ (ψ j).norm_coe_le_norm x).trans (norm_le_pi_norm ψ j))
  rw [Real.norm_eq_abs, abs_of_nonneg h1]
  linarith

/-- A positive operator on `C(S)` satisfies `|T f| ≤ ‖f‖ T 1`, hence `‖T‖ ≤ ‖T 1‖`. -/
theorem norm_le_norm_apply_one {T : C(S, ℝ) →L[ℝ] C(S, ℝ)}
    (hT : ∀ f : C(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T f x) : ‖T‖ ≤ ‖T 1‖ := by
  refine T.opNorm_le_bound (norm_nonneg _) fun f => ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  have hb : ∀ y, |f y| ≤ ‖f‖ := fun y => (Real.norm_eq_abs _) ▸ f.norm_coe_le_norm y
  have h1 := hT (‖f‖ • 1 - f) (fun y => by
    have := (abs_le.1 (hb y)).2
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one]
    linarith) x
  have h2 := hT (‖f‖ • 1 + f) (fun y => by
    have := (abs_le.1 (hb y)).1
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one]
    linarith) x
  rw [map_sub, map_smul] at h1
  rw [map_add, map_smul] at h2
  simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul] at h1 h2
  have h3 : T 1 x ≤ ‖T 1‖ := (le_abs_self _).trans
    ((Real.norm_eq_abs _) ▸ (T 1).norm_coe_le_norm x)
  have hn : 0 ≤ ‖f‖ := norm_nonneg f
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
