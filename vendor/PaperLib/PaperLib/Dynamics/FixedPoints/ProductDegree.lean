/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.FixedPoints.EuclideanDegree
public import PaperLib.Dynamics.FixedPoints.ProductDomain
public import PaperLib.Dynamics.FixedPoints.RealDegree
public import Mathlib.Analysis.CStarAlgebra.Matrix

import PaperLib.Dynamics.FixedPoints.IndexPullback
import PaperLib.Dynamics.FixedPoints.Linearization
import PaperLib.Dynamics.FixedPoints.ProductSperner

/-!
# Product Multiplicativity, Skew-Product Factorization, and Linear Orientation Sign

This module proves product multiplicativity, identity-suspension invariance, and skew-product
admissibility and homotopy factorization for the Euclidean fixed-point index and Brouwer degree on
`EuclideanSpace ℝ (Fin d)`, transfers 1D Euclidean degree computations to `ℝ` via
`PaperLib.Dynamics.euclideanFinOneEquiv`, and evaluates the Brouwer degree of invertible matrices
and linear operators on open balls around `0` as `SignType.sign (LinearMap.det L)`.

## Main declarations

- `PaperLib.Dynamics.fixedPointIndex_euclideanProdMap`,
  `PaperLib.Dynamics.brouwerTopologicalDegree_euclideanProdMap`,
  `PaperLib.Dynamics.brouwerDegree_euclideanProdMap`,
  `PaperLib.Dynamics.brouwerDegree_euclideanProdMap_id_right`,
  `PaperLib.Dynamics.brouwerDegree_euclideanProdMap_id_left`: product multiplicativity and
  suspension.
- `PaperLib.Dynamics.isAdmissiblePair_euclideanSkewProdMap`,
  `PaperLib.Dynamics.isAdmissibleTriple_euclideanSkewProdMap`,
  `PaperLib.Dynamics.brouwerDegree_euclideanSkewProdMap`: skew-product admissibility and homotopy
  factorization on star-shaped domains.
- `PaperLib.Dynamics.euclideanFinOneEquiv`, `PaperLib.Dynamics.brouwerDegree_fin_one_eq`,
  `PaperLib.Dynamics.brouwerDegree_fin_one_smul_sub_ball`,
  `PaperLib.Dynamics.brouwerDegree_fin_one_smul_sub`,
  `PaperLib.Dynamics.brouwerDegree_euclideanSkewProdMap_sub`,
  `PaperLib.Dynamics.brouwerDegree_euclideanSkewProdMap_rev_sub`,
  `PaperLib.Dynamics.brouwerDegree_euclideanSkewProdMap_sub_ball`,
  `PaperLib.Dynamics.brouwerDegree_euclideanSkewProdMap_rev_sub_ball`: 1D Euclidean transfer,
  scalar affine degrees, and 1D-base skew-product formulas.
- `PaperLib.Dynamics.isAdmissibleTriple_toEuclideanCLM_ball`,
  `PaperLib.Dynamics.brouwerDegree_toEuclideanCLM_ball`,
  `PaperLib.Dynamics.isAdmissibleTriple_linearMap_ball`,
  `PaperLib.Dynamics.brouwerDegree_linearMap_ball`,
  `PaperLib.Dynamics.brouwerDegree_linearMap_ball_eq_one_or_neg_one`,
  `PaperLib.Dynamics.isAdmissibleTriple_continuousLinearMap_ball`,
  `PaperLib.Dynamics.brouwerDegree_continuousLinearMap_ball`,
  `PaperLib.Dynamics.isAdmissibleTriple_continuousLinearEquiv_ball`,
  `PaperLib.Dynamics.brouwerDegree_continuousLinearEquiv_ball`: admissibility and determinant-sign
  Brouwer degree formulas for invertible matrices and linear operators on
  `EuclideanSpace ℝ (Fin d)`.
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics

section ProductCubicalCoverMultiplicativity

open Function Set

private lemma dyadicPoint_comp_castAdd {d₁ d₂ : ℕ} (k : ℕ) (v : Fin (d₁ + d₂) → ℤ) :
    dyadicPoint k v ∘ Fin.castAdd d₂ = dyadicPoint k (v ∘ Fin.castAdd d₂) := by ext i; simp
private lemma dyadicPoint_comp_natAdd {d₁ d₂ : ℕ} (k : ℕ) (v : Fin (d₁ + d₂) → ℤ) :
    dyadicPoint k v ∘ Fin.natAdd d₁ = dyadicPoint k (v ∘ Fin.natAdd d₁) := by ext j; simp

private def piAppendHomeomorph (d₁ d₂ : ℕ) :
    (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin d₁ → ℝ) × (Fin d₂ → ℝ) where
  toFun x := (x ∘ Fin.castAdd d₂, x ∘ Fin.natAdd d₁)
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    ext k; rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective k with ⟨i | j, rfl⟩ <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_pi fun k ↦ by
    rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective k with ⟨i | j, rfl⟩
    · simp only [finSumFinEquiv_apply_left, Fin.append_left]
      exact (continuous_apply i).comp continuous_fst
    · simp only [finSumFinEquiv_apply_right, Fin.append_right]
      exact (continuous_apply j).comp continuous_snd

private lemma isCubicalIndexCover_prod {d₁ d₂ : ℕ} {g₁ : (Fin d₁ → ℝ) → (Fin d₁ → ℝ)}
    {V₁ : Set (Fin d₁ → ℝ)} {g₂ : (Fin d₂ → ℝ) → (Fin d₂ → ℝ)} {V₂ : Set (Fin d₂ → ℝ)}
    {k : ℕ} {A₁ : Finset (Fin d₁ → ℤ)} {A₂ : Finset (Fin d₂ → ℤ)}
    (h₁ : IsCubicalIndexCover g₁ V₁ k A₁) (h₂ : IsCubicalIndexCover g₂ V₂ k A₂) :
    IsCubicalIndexCover
      (fun x ↦ Fin.append (g₁ (x ∘ Fin.castAdd d₂)) (g₂ (x ∘ Fin.natAdd d₁)))
      (piAppendHomeomorph d₁ d₂ ⁻¹' (V₁ ×ˢ V₂)) k
      ((A₁ ×ˢ A₂).image fun p ↦ Fin.append p.1 p.2) := by
  classical
  rcases isCubicalIndexCover_iff.mp h₁ with ⟨h₁_sub, h₁_sep, h₁_disj⟩
  rcases isCubicalIndexCover_iff.mp h₂ with ⟨h₂_sub, h₂_sep, h₂_disj⟩
  let g : (Fin (d₁ + d₂) → ℝ) → (Fin (d₁ + d₂) → ℝ) :=
    fun x ↦ Fin.append (g₁ (x ∘ Fin.castAdd d₂)) (g₂ (x ∘ Fin.natAdd d₁))
  let A : Finset (Fin (d₁ + d₂) → ℤ) := (A₁ ×ˢ A₂).image fun p ↦ Fin.append p.1 p.2
  have hmem_A (m : Fin (d₁ + d₂) → ℤ) :
      m ∈ A ↔ m ∘ Fin.castAdd d₂ ∈ A₁ ∧ m ∘ Fin.natAdd d₁ ∈ A₂ := by
    simp only [A, Finset.mem_image, Finset.mem_product, Prod.exists]
    refine ⟨?_, fun ⟨hm₁, hm₂⟩ ↦ ⟨m ∘ Fin.castAdd d₂, m ∘ Fin.natAdd d₁, ⟨hm₁, hm₂⟩, ?_⟩⟩
    · rintro ⟨m₁, m₂, ⟨hm₁, hm₂⟩, rfl⟩
      have hfst : Fin.append m₁ m₂ ∘ Fin.castAdd d₂ = m₁ := by ext; simp
      have hsnd : Fin.append m₁ m₂ ∘ Fin.natAdd d₁ = m₂ := by ext; simp
      rw [hfst, hsnd]; exact ⟨hm₁, hm₂⟩
    · ext x; rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective x with ⟨i | j, rfl⟩ <;> simp
  have hcube (m : Fin (d₁ + d₂) → ℤ) (y : Fin (d₁ + d₂) → ℝ) :
      y ∈ dyadicCube k m ↔ y ∘ Fin.castAdd d₂ ∈ dyadicCube k (m ∘ Fin.castAdd d₂) ∧
        y ∘ Fin.natAdd d₁ ∈ dyadicCube k (m ∘ Fin.natAdd d₁) := by
    simp only [mem_dyadicCube_iff, Function.comp_apply]
    refine ⟨fun hy ↦ ⟨fun i ↦ hy (Fin.castAdd d₂ i), fun j ↦ hy (Fin.natAdd d₁ j)⟩,
      fun ⟨hy₁, hy₂⟩ x ↦ ?_⟩
    rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective x with ⟨i | j, rfl⟩
    · exact hy₁ i
    · exact hy₂ j
  refine isCubicalIndexCover_iff.mpr ⟨fun m hm y hy ↦
    ⟨h₁_sub _ ((hmem_A m).mp hm).1 ((hcube m y).mp hy).1,
      h₂_sub _ ((hmem_A m).mp hm).2 ((hcube m y).mp hy).2⟩,
    fun m hm ⟨m', hnbhd, hm'_not⟩ ↦ ?_, fun m hm_not ↦ ?_⟩
  · rcases (hmem_A m).mp hm with ⟨hm₁, hm₂⟩
    rw [hmem_A, not_and_or] at hm'_not; rw [mem_cubeNeighborhood_iff] at hnbhd
    rcases hm'_not with hm'₁ | hm'₂
    · obtain ⟨i₀, hor⟩ := isSignSeparatedOn_iff.mp
        (h₁_sep _ hm₁ ⟨_, mem_cubeNeighborhood_iff.mpr fun i ↦ hnbhd (Fin.castAdd d₂ i), hm'₁⟩)
      exact isSignSeparatedOn_iff.mpr ⟨Fin.castAdd d₂ i₀, hor.imp
        (fun hle y hy ↦ by simpa [g] using hle (y ∘ Fin.castAdd d₂) ((hcube m y).mp hy).1)
        (fun hgt y hy ↦ by simpa [g] using hgt (y ∘ Fin.castAdd d₂) ((hcube m y).mp hy).1)⟩
    · obtain ⟨j₀, hor⟩ := isSignSeparatedOn_iff.mp
        (h₂_sep _ hm₂ ⟨_, mem_cubeNeighborhood_iff.mpr fun j ↦ hnbhd (Fin.natAdd d₁ j), hm'₂⟩)
      exact isSignSeparatedOn_iff.mpr ⟨Fin.natAdd d₁ j₀, hor.imp
        (fun hle y hy ↦ by simpa [g] using hle (y ∘ Fin.natAdd d₁) ((hcube m y).mp hy).2)
        (fun hgt y hy ↦ by simpa [g] using hgt (y ∘ Fin.natAdd d₁) ((hcube m y).mp hy).2)⟩
  · rw [hmem_A, not_and_or] at hm_not
    refine Set.disjoint_left.mpr fun y hy ⟨hfix, hyV⟩ ↦ ?_
    rcases (hcube m y).mp hy with ⟨hy₁, hy₂⟩
    have hfix₁ : y ∘ Fin.castAdd d₂ ∈ fixedPoints g₁ :=
      funext fun i ↦ by simpa [g] using congrFun hfix (Fin.castAdd d₂ i)
    have hfix₂ : y ∘ Fin.natAdd d₁ ∈ fixedPoints g₂ :=
      funext fun j ↦ by simpa [g] using congrFun hfix (Fin.natAdd d₁ j)
    exact hm_not.elim (fun hm₁ ↦ Set.disjoint_left.mp (h₁_disj _ hm₁) hy₁ ⟨hfix₁, hyV.1⟩)
      (fun hm₂ ↦ Set.disjoint_left.mp (h₂_disj _ hm₂) hy₂ ⟨hfix₂, hyV.2⟩)

private lemma piFixedPointIndex_prod {d₁ d₂ : ℕ} {g₁ : (Fin d₁ → ℝ) → (Fin d₁ → ℝ)}
    {V₁ : Set (Fin d₁ → ℝ)} {g₂ : (Fin d₂ → ℝ) → (Fin d₂ → ℝ)} {V₂ : Set (Fin d₂ → ℝ)}
    (hg₁ : IsIterateAdmissiblePair 1 g₁ V₁) (hg₂ : IsIterateAdmissiblePair 1 g₂ V₂) :
    piFixedPointIndex (d₁ + d₂)
      (fun x ↦ Fin.append (g₁ (x ∘ Fin.castAdd d₂)) (g₂ (x ∘ Fin.natAdd d₁)))
      (piAppendHomeomorph d₁ d₂ ⁻¹' (V₁ ×ˢ V₂)) =
      piFixedPointIndex d₁ g₁ V₁ * piFixedPointIndex d₂ g₂ V₂ := by
  classical
  obtain ⟨⟨k₁, M₁⟩, hcov₁⟩ := hg₁.exists_isCubicalIndexCover
  obtain ⟨⟨k₂, M₂⟩, hcov₂⟩ := hg₂.exists_isCubicalIndexCover
  have hA₁ : IsCubicalIndexCover g₁ V₁ (k₁ + k₂) (cubicalRefine^[k₂] M₁) := hcov₁.iterate_refine k₂
  have hA₂ : IsCubicalIndexCover g₂ V₂ (k₁ + k₂) (cubicalRefine^[k₁] M₂) := by
    simpa [Nat.add_comm] using hcov₂.iterate_refine k₁
  let k := k₁ + k₂
  have hc₁ : ContinuousOn g₁ V₁ := by simpa using hg₁.continuousOn.mono subset_closure
  have hc₂ : ContinuousOn g₂ V₂ := by simpa using hg₂.continuousOn.mono subset_closure
  have hc : ContinuousOn
      (fun x : Fin (d₁ + d₂) → ℝ ↦ Fin.append (g₁ (x ∘ Fin.castAdd d₂)) (g₂ (x ∘ Fin.natAdd d₁)))
      (piAppendHomeomorph d₁ d₂ ⁻¹' (V₁ ×ˢ V₂)) :=
    (piAppendHomeomorph d₁ d₂).symm.continuous.comp_continuousOn
      ((hc₁.prodMap hc₂).comp (piAppendHomeomorph d₁ d₂).continuous.continuousOn fun _ hx ↦ hx)
  rw [piFixedPointIndex_eq_of_isCubicalIndexCover hc (isCubicalIndexCover_prod hA₁ hA₂),
    piFixedPointIndex_eq_of_isCubicalIndexCover hc₁ hA₁,
    piFixedPointIndex_eq_of_isCubicalIndexCover hc₂ hA₂]
  have hinj : Function.Injective (fun p : (Fin d₁ → ℤ) × (Fin d₂ → ℤ) ↦ Fin.append p.1 p.2) := by
    rintro ⟨m₁, m₂⟩ ⟨n₁, n₂⟩ h
    exact Prod.ext (funext fun i ↦ by simpa using congrFun h (Fin.castAdd d₂ i))
      (funext fun j ↦ by simpa using congrFun h (Fin.natAdd d₁ j))
  rw [cubicalIndexSum_def, cubicalIndexSum_def, cubicalIndexSum_def,
    Finset.sum_image fun _ _ _ _ h ↦ hinj h, Finset.sum_product]
  have hterm (m₁ : Fin d₁ → ℤ) (m₂ : Fin d₂ → ℤ) :
      cubeIndex (mapLabeling
        (fun x ↦ Fin.append (g₁ (x ∘ Fin.castAdd d₂)) (g₂ (x ∘ Fin.natAdd d₁))) k)
        (Fin.append m₁ m₂) =
        cubeIndex (mapLabeling g₁ k) m₁ * cubeIndex (mapLabeling g₂ k) m₂ := by
    have hlbl : mapLabeling
        (fun x ↦ Fin.append (g₁ (x ∘ Fin.castAdd d₂)) (g₂ (x ∘ Fin.natAdd d₁))) k =
        fun v ↦ spernerVec (Fin.append
          (dyadicPoint k (v ∘ Fin.castAdd d₂) - g₁ (dyadicPoint k (v ∘ Fin.castAdd d₂)))
          (dyadicPoint k (v ∘ Fin.natAdd d₁) - g₂ (dyadicPoint k (v ∘ Fin.natAdd d₁)))) := by
      ext v x; rw [mapLabeling_apply]; congr 1; ext y
      rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective y with ⟨i | j, rfl⟩ <;>
        simp [dyadicPoint_comp_castAdd, dyadicPoint_comp_natAdd]
    rw [hlbl, mapLabeling_def g₁ k, mapLabeling_def g₂ k]
    exact cubeIndex_spernerVec_finAppend (fun u ↦ dyadicPoint k u - g₁ (dyadicPoint k u))
      (fun w ↦ dyadicPoint k w - g₂ (dyadicPoint k w)) m₁ m₂
  rw [Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ hterm m₁ m₂,
    ← Finset.sum_mul_sum]

end ProductCubicalCoverMultiplicativity

section ProductMultiplicativityAndSuspension

open Set

/-- Product multiplicativity of the Euclidean fixed-point index: for `1`-admissible pairs
`(g₁, U₁)` on `EuclideanSpace ℝ (Fin d₁)` and `(g₂, U₂)` on `EuclideanSpace ℝ (Fin d₂)`,
`fixedPointIndex (euclideanProdMap g₁ g₂) (euclideanProdSet U₁ U₂)` equals
`fixedPointIndex g₁ U₁ * fixedPointIndex g₂ U₂`. -/
theorem fixedPointIndex_euclideanProdMap {d₁ d₂ : ℕ}
    {g₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {U₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {g₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    {U₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (hg₁ : IsIterateAdmissiblePair 1 g₁ U₁) (hg₂ : IsIterateAdmissiblePair 1 g₂ U₂) :
    fixedPointIndex (euclideanProdMap g₁ g₂) (euclideanProdSet U₁ U₂) =
      fixedPointIndex g₁ U₁ * fixedPointIndex g₂ U₂ := by
  rw [fixedPointIndex_euclideanSpace_apply, fixedPointIndex_euclideanSpace_apply,
    fixedPointIndex_euclideanSpace_apply, euclideanFixedPointIndex_apply,
    euclideanFixedPointIndex_apply, euclideanFixedPointIndex_apply]
  let e₁ := (EuclideanSpace.equiv (Fin d₁) ℝ).toHomeomorph
  let e₂ := (EuclideanSpace.equiv (Fin d₂) ℝ).toHomeomorph
  let e := (EuclideanSpace.equiv (Fin (d₁ + d₂)) ℝ).toHomeomorph
  have h1 (x : Fin (d₁ + d₂) → ℝ) :
      (euclideanProdEquiv d₁ d₂ (e.symm x)).1 = e₁.symm (x ∘ Fin.castAdd d₂) := by
    ext i; simp [e, e₁]
  have h2 (x : Fin (d₁ + d₂) → ℝ) :
      (euclideanProdEquiv d₁ d₂ (e.symm x)).2 = e₂.symm (x ∘ Fin.natAdd d₁) := by
    ext j; simp [e, e₂]
  have hset : e.symm ⁻¹' euclideanProdSet U₁ U₂ =
      piAppendHomeomorph d₁ d₂ ⁻¹' ((e₁.symm ⁻¹' U₁) ×ˢ (e₂.symm ⁻¹' U₂)) := by
    ext x; simp only [mem_preimage, mem_euclideanProdSet_iff, mem_prod, h1, h2]; rfl
  have hfun : (e ∘ euclideanProdMap g₁ g₂ ∘ e.symm) =
      fun x ↦ Fin.append ((e₁ ∘ g₁ ∘ e₁.symm) (x ∘ Fin.castAdd d₂))
        ((e₂ ∘ g₂ ∘ e₂.symm) (x ∘ Fin.natAdd d₁)) := by
    ext x k; rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective k with ⟨i | j, rfl⟩
    · simp only [Function.comp_apply, finSumFinEquiv_apply_left, Fin.append_left,
        euclideanProdMap_def, h1, h2]
      change euclideanProdVec _ _ (Fin.castAdd d₂ i) = g₁ (e₁.symm (x ∘ Fin.castAdd d₂)) i
      rw [euclideanProdVec_castAdd]
    · simp only [Function.comp_apply, finSumFinEquiv_apply_right, Fin.append_right,
        euclideanProdMap_def, h1, h2]
      change euclideanProdVec _ _ (Fin.natAdd d₁ j) = g₂ (e₂.symm (x ∘ Fin.natAdd d₁)) j
      rw [euclideanProdVec_natAdd]
  rw [hset, hfun]
  exact piFixedPointIndex_prod (hg₁.comapHomeomorph e₁) (hg₂.comapHomeomorph e₂)

/-- Product multiplicativity of the Euclidean Brouwer topological degree at `0`: for
degree-admissible pairs `(f₁, U₁)` and `(f₂, U₂)`,
`brouwerTopologicalDegree (euclideanProdMap f₁ f₂) (euclideanProdSet U₁ U₂)` equals
`brouwerTopologicalDegree f₁ U₁ * brouwerTopologicalDegree f₂ U₂`. -/
theorem brouwerTopologicalDegree_euclideanProdMap {d₁ d₂ : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {U₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {f₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    {U₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (hf₁ : IsDegreeAdmissiblePair f₁ U₁) (hf₂ : IsDegreeAdmissiblePair f₂ U₂) :
    brouwerTopologicalDegree (euclideanProdMap f₁ f₂) (euclideanProdSet U₁ U₂) =
      brouwerTopologicalDegree f₁ U₁ * brouwerTopologicalDegree f₂ U₂ := by
  have hd : displacementMap (euclideanProdMap f₁ f₂) =
      euclideanProdMap (displacementMap f₁) (displacementMap f₂) := by
    ext x : 1
    rw [displacementMap_apply, euclideanProdMap_def, euclideanProdMap_def,
      displacementMap_apply, displacementMap_apply, euclideanProdVec_sub, euclideanProdVec_fst_snd]
  have hg₁ : IsIterateAdmissiblePair 1 (displacementMap f₁) U₁ := by
    rwa [isIterateAdmissiblePair_one_iff_isDegreeAdmissiblePair, displacementMap_involutive]
  have hg₂ : IsIterateAdmissiblePair 1 (displacementMap f₂) U₂ := by
    rwa [isIterateAdmissiblePair_one_iff_isDegreeAdmissiblePair, displacementMap_involutive]
  rw [brouwerTopologicalDegree_euclideanSpace_apply, brouwerTopologicalDegree_euclideanSpace_apply,
    brouwerTopologicalDegree_euclideanSpace_apply, ← fixedPointIndex_euclideanSpace_apply,
    ← fixedPointIndex_euclideanSpace_apply, ← fixedPointIndex_euclideanSpace_apply, hd]
  exact fixedPointIndex_euclideanProdMap hg₁ hg₂

/-- Product multiplicativity of the Euclidean Brouwer topological degree: for admissible triples
`(f₁, U₁, y₁)` on `EuclideanSpace ℝ (Fin d₁)` and `(f₂, U₂, y₂)` on `EuclideanSpace ℝ (Fin d₂)`,
`brouwerDegree (euclideanProdMap f₁ f₂) (euclideanProdSet U₁ U₂) (euclideanProdVec y₁ y₂)` equals
`brouwerDegree f₁ U₁ y₁ * brouwerDegree f₂ U₂ y₂`. -/
theorem brouwerDegree_euclideanProdMap {d₁ d₂ : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {U₁ : Set (EuclideanSpace ℝ (Fin d₁))} {y₁ : EuclideanSpace ℝ (Fin d₁)}
    {f₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    {U₂ : Set (EuclideanSpace ℝ (Fin d₂))} {y₂ : EuclideanSpace ℝ (Fin d₂)}
    (h₁ : IsAdmissibleTriple f₁ U₁ y₁) (h₂ : IsAdmissibleTriple f₂ U₂ y₂) :
    brouwerDegree (euclideanProdMap f₁ f₂) (euclideanProdSet U₁ U₂) (euclideanProdVec y₁ y₂) =
      brouwerDegree f₁ U₁ y₁ * brouwerDegree f₂ U₂ y₂ := by
  rw [brouwerDegree_euclideanSpace_eq, brouwerDegree_euclideanSpace_eq,
    brouwerDegree_euclideanSpace_eq, affineShift_euclideanProdMap]
  exact brouwerTopologicalDegree_euclideanProdMap
    h₁.isDegreeAdmissiblePair_affineShift h₂.isDegreeAdmissiblePair_affineShift

/-- Right identity-suspension invariance of the Euclidean Brouwer degree on open balls at `0`. -/
theorem brouwerDegree_euclideanProdMap_id_right {d₁ d₂ : ℕ}
    {f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {U : Set (EuclideanSpace ℝ (Fin d₁))} {y : EuclideanSpace ℝ (Fin d₁)}
    (hf : IsAdmissibleTriple f U y) {r : ℝ} (hr : 0 < r) :
    brouwerDegree
      (euclideanProdMap f (id : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)))
      (euclideanProdSet U (Metric.ball 0 r)) (euclideanProdVec y 0) = brouwerDegree f U y := by
  rw [brouwerDegree_euclideanProdMap hf
      (isAdmissibleTriple_id Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self hr)),
    brouwerDegree_id Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self hr), mul_one]

/-- Left identity-suspension invariance of the Euclidean Brouwer degree on open balls around `0`. -/
theorem brouwerDegree_euclideanProdMap_id_left {d₁ d₂ : ℕ}
    {f : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    {U : Set (EuclideanSpace ℝ (Fin d₂))} {y : EuclideanSpace ℝ (Fin d₂)}
    (hf : IsAdmissibleTriple f U y) {r : ℝ} (hr : 0 < r) :
    brouwerDegree
      (euclideanProdMap (id : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)) f)
      (euclideanProdSet (Metric.ball 0 r) U) (euclideanProdVec 0 y) = brouwerDegree f U y := by
  rw [brouwerDegree_euclideanProdMap
      (isAdmissibleTriple_id Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self hr)) hf,
    brouwerDegree_id Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self hr), one_mul]

end ProductMultiplicativityAndSuspension

section SkewProductHomotopyFactorization

open Set

/-- Admissibility at `0` of `euclideanSkewProdMap f₁ f₂` on `euclideanProdSet U₁ U₂` when `f₁` has
no zeros on `closure U₁ \ {a₁}` for `a₁ ∈ U₁` and `f₂ a₁` omits `0` on `frontier U₂`. -/
theorem isAdmissiblePair_euclideanSkewProdMap {d₁ d₂ : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {f₂ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    {U₁ : Set (EuclideanSpace ℝ (Fin d₁))} {U₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    {a₁ : EuclideanSpace ℝ (Fin d₁)}
    (hU₁_open : IsOpen U₁) (hU₁_bdd : Bornology.IsBounded U₁)
    (hU₂_open : IsOpen U₂) (hU₂_bdd : Bornology.IsBounded U₂) (ha₁ : a₁ ∈ U₁)
    (hf₁ : ContinuousOn f₁ (closure U₁)) (hf₁_iso : ∀ x₁ ∈ closure U₁ \ {a₁}, f₁ x₁ ≠ 0)
    (hf₂ : ContinuousOn (Function.uncurry f₂) (closure U₁ ×ˢ closure U₂))
    (hf₂_fr : (0 : EuclideanSpace ℝ (Fin d₂)) ∉ f₂ a₁ '' frontier U₂) :
    IsAdmissiblePair (euclideanSkewProdMap f₁ f₂) (euclideanProdSet U₁ U₂) := by
  rw [isAdmissiblePair_iff]
  refine ⟨isOpen_euclideanProdSet hU₁_open hU₂_open,
    isBounded_euclideanProdSet hU₁_bdd hU₂_bdd, ?_, ?_⟩
  · rw [closure_euclideanProdSet]
    exact (euclideanProdEquiv d₁ d₂).symm.continuous.comp_continuousOn
      (((hf₁.comp continuousOn_fst mapsTo_fst_prod).prodMk hf₂).comp
        (euclideanProdEquiv d₁ d₂).continuous.continuousOn fun _ hx ↦ hx)
  · rw [frontier_euclideanProdSet]
    rintro ⟨x, hx | hx, hEq⟩
    · have hEq' := congrArg (euclideanProdEquiv d₁ d₂) hEq
      rw [euclideanProdEquiv_euclideanSkewProdMap, map_zero] at hEq'
      have hx₁_eq : (euclideanProdEquiv d₁ d₂ x).1 = a₁ := by
        by_contra hne; exact hf₁_iso _ ⟨hx.1, hne⟩ (congrArg Prod.fst hEq')
      have hEq₂ := congrArg Prod.snd hEq'; dsimp only at hEq₂; rw [hx₁_eq] at hEq₂
      exact hf₂_fr ⟨(euclideanProdEquiv d₁ d₂ x).2, hx.2, hEq₂⟩
    · have hEq' := congrArg (euclideanProdEquiv d₁ d₂) hEq
      rw [euclideanProdEquiv_euclideanSkewProdMap, map_zero] at hEq'
      exact hf₁_iso _ ⟨hx.1.1, fun heq ↦ hx.1.2 (hU₁_open.interior_eq.symm ▸ (heq ▸ ha₁))⟩
        (congrArg Prod.fst hEq')

/-- Admissibility at target `0` of `(euclideanSkewProdMap f₁ f₂, euclideanProdSet U₁ U₂, 0)`. -/
theorem isAdmissibleTriple_euclideanSkewProdMap {d₁ d₂ : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {f₂ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    {U₁ : Set (EuclideanSpace ℝ (Fin d₁))} {U₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    {a₁ : EuclideanSpace ℝ (Fin d₁)}
    (hU₁_open : IsOpen U₁) (hU₁_bdd : Bornology.IsBounded U₁)
    (hU₂_open : IsOpen U₂) (hU₂_bdd : Bornology.IsBounded U₂) (ha₁ : a₁ ∈ U₁)
    (hf₁ : ContinuousOn f₁ (closure U₁)) (hf₁_iso : ∀ x₁ ∈ closure U₁ \ {a₁}, f₁ x₁ ≠ 0)
    (hf₂ : ContinuousOn (Function.uncurry f₂) (closure U₁ ×ˢ closure U₂))
    (hf₂_fr : (0 : EuclideanSpace ℝ (Fin d₂)) ∉ f₂ a₁ '' frontier U₂) :
    IsAdmissibleTriple (euclideanSkewProdMap f₁ f₂) (euclideanProdSet U₁ U₂) 0 :=
  (isAdmissiblePair_euclideanSkewProdMap hU₁_open hU₁_bdd hU₂_open hU₂_bdd ha₁ hf₁ hf₁_iso hf₂
    hf₂_fr).isAdmissibleTriple

/-- Skew-product homotopy factorization of the Euclidean Brouwer degree on star-shaped domains: if
`closure U₁` is star-shaped at `a₁ ∈ U₁`, `f₁` has no zeros on `closure U₁ \ {a₁}`, and `f₂ a₁`
omits `0` on `frontier U₂`, then
`brouwerDegree (euclideanSkewProdMap f₁ f₂) (euclideanProdSet U₁ U₂) 0` equals
`brouwerDegree f₁ U₁ 0 * brouwerDegree (f₂ a₁) U₂ 0`. -/
theorem brouwerDegree_euclideanSkewProdMap {d₁ d₂ : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {f₂ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    {U₁ : Set (EuclideanSpace ℝ (Fin d₁))} {U₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    {a₁ : EuclideanSpace ℝ (Fin d₁)}
    (hU₁_open : IsOpen U₁) (hU₁_bdd : Bornology.IsBounded U₁)
    (hU₂_open : IsOpen U₂) (hU₂_bdd : Bornology.IsBounded U₂)
    (ha₁ : a₁ ∈ U₁) (hstar : StarConvex ℝ a₁ (closure U₁))
    (hf₁ : ContinuousOn f₁ (closure U₁)) (hf₁_iso : ∀ x₁ ∈ closure U₁ \ {a₁}, f₁ x₁ ≠ 0)
    (hf₂ : ContinuousOn (Function.uncurry f₂) (closure U₁ ×ˢ closure U₂))
    (hf₂_fr : (0 : EuclideanSpace ℝ (Fin d₂)) ∉ f₂ a₁ '' frontier U₂) :
    brouwerDegree (euclideanSkewProdMap f₁ f₂) (euclideanProdSet U₁ U₂) 0 =
      brouwerDegree f₁ U₁ 0 * brouwerDegree (f₂ a₁) U₂ 0 := by
  let H : ℝ → EuclideanSpace ℝ (Fin (d₁ + d₂)) → EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
    fun t x ↦
      let p := euclideanProdEquiv d₁ d₂ x
      euclideanProdVec (f₁ p.1) (f₂ ((1 - t) • a₁ + t • p.1) p.2)
  have hline_mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ ∈ closure U₁,
      (1 - t) • a₁ + t • x₁ ∈ closure U₁ := fun t ht x₁ hx₁ ↦
    hstar hx₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hH_cont : ContinuousOn (Function.uncurry H)
      (Icc (0 : ℝ) 1 ×ˢ closure (euclideanProdSet U₁ U₂)) := by
    rw [closure_euclideanProdSet]
    let φ : ℝ × EuclideanSpace ℝ (Fin (d₁ + d₂)) →
        EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) :=
      fun q ↦ ((1 - q.1) • a₁ + q.1 • (euclideanProdEquiv d₁ d₂ q.2).1,
        (euclideanProdEquiv d₁ d₂ q.2).2)
    have hφ_cont : Continuous φ :=
      (((continuous_const.sub continuous_fst).smul continuous_const).add
        (continuous_fst.smul (continuous_fst.comp
          ((euclideanProdEquiv d₁ d₂).continuous.comp continuous_snd)))).prodMk
        (continuous_snd.comp ((euclideanProdEquiv d₁ d₂).continuous.comp continuous_snd))
    have hf₁_comp : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin (d₁ + d₂)) ↦
        f₁ (euclideanProdEquiv d₁ d₂ q.2).1)
        (Icc (0 : ℝ) 1 ×ˢ euclideanProdSet (closure U₁) (closure U₂)) :=
      hf₁.comp (continuous_fst.comp
        ((euclideanProdEquiv d₁ d₂).continuous.comp continuous_snd)).continuousOn
        fun _ (hq : _ ∈ Icc (0 : ℝ) 1 ×ˢ euclideanProdSet (closure U₁) (closure U₂)) ↦ hq.2.1
    have hf₂_comp : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin (d₁ + d₂)) ↦
        f₂ ((1 - q.1) • a₁ + q.1 • (euclideanProdEquiv d₁ d₂ q.2).1)
          (euclideanProdEquiv d₁ d₂ q.2).2)
        (Icc (0 : ℝ) 1 ×ˢ euclideanProdSet (closure U₁) (closure U₂)) :=
      hf₂.comp hφ_cont.continuousOn fun q ⟨ht, hx⟩ ↦ ⟨hline_mem q.1 ht _ hx.1, hx.2⟩
    exact (euclideanProdEquiv d₁ d₂).symm.continuous.comp_continuousOn (hf₁_comp.prodMk hf₂_comp)
  have hH_fr : ∀ t ∈ Icc (0 : ℝ) 1,
      (0 : EuclideanSpace ℝ (Fin (d₁ + d₂))) ∉ H t '' frontier (euclideanProdSet U₁ U₂) := by
    intro t _; rw [frontier_euclideanProdSet]; rintro ⟨x, hx | hx, hEq⟩
    · have hEq' := congrArg (euclideanProdEquiv d₁ d₂) hEq
      dsimp only [H] at hEq'; rw [euclideanProdEquiv_euclideanProdVec, map_zero] at hEq'
      have hx₁_eq : (euclideanProdEquiv d₁ d₂ x).1 = a₁ := by
        by_contra hne; exact hf₁_iso _ ⟨hx.1, hne⟩ (congrArg Prod.fst hEq')
      have hlin : (1 - t) • a₁ + t • (euclideanProdEquiv d₁ d₂ x).1 = a₁ := by
        rw [hx₁_eq, ← add_smul, sub_add_cancel, one_smul]
      have hEq₂ := congrArg Prod.snd hEq'; dsimp only at hEq₂; rw [hlin] at hEq₂
      exact hf₂_fr ⟨(euclideanProdEquiv d₁ d₂ x).2, hx.2, hEq₂⟩
    · have hEq' := congrArg (euclideanProdEquiv d₁ d₂) hEq
      dsimp only [H] at hEq'; rw [euclideanProdEquiv_euclideanProdVec, map_zero] at hEq'
      exact hf₁_iso _ ⟨hx.1.1, fun heq ↦ hx.1.2 (hU₁_open.interior_eq.symm ▸ (heq ▸ ha₁))⟩
        (congrArg Prod.fst hEq')
  have hhom := brouwerDegree_homotopy_invariant
    (isOpen_euclideanProdSet hU₁_open hU₂_open) (isBounded_euclideanProdSet hU₁_bdd hU₂_bdd)
    hH_cont (y := fun _ ↦ 0) continuousOn_const hH_fr (right_mem_Icc.mpr zero_le_one)
  have hH1 : H 1 = euclideanSkewProdMap f₁ f₂ := by
    ext x : 1; dsimp only [H]
    rw [euclideanSkewProdMap_def, sub_self, zero_smul, one_smul, zero_add]
  have hH0 : H 0 = euclideanProdMap f₁ (f₂ a₁) := by
    ext x : 1; dsimp only [H]; rw [euclideanProdMap_def, sub_zero, one_smul, zero_smul, add_zero]
  have hadm₁ : IsAdmissibleTriple f₁ U₁ 0 := (isAdmissibleTriple_iff _ _ _).mpr ⟨hU₁_open, hU₁_bdd,
    hf₁, fun ⟨x₁, hx₁, hfx₁⟩ ↦ hf₁_iso x₁
      ⟨hx₁.1, fun heq ↦ hx₁.2 (hU₁_open.interior_eq.symm ▸ (heq ▸ ha₁))⟩ hfx₁⟩
  have hadm₂ : IsAdmissibleTriple (f₂ a₁) U₂ 0 := (isAdmissibleTriple_iff _ _ _).mpr ⟨hU₂_open,
    hU₂_bdd, hf₂.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hx₂ ↦ ⟨subset_closure ha₁, hx₂⟩, hf₂_fr⟩
  rw [hH1, hH0] at hhom
  rw [hhom, ← euclideanProdVec_zero, brouwerDegree_euclideanProdMap hadm₁ hadm₂]

end SkewProductHomotopyFactorization

section OneDimensionalEuclideanDegree

/-- Canonical continuous linear equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
@[expose] noncomputable def euclideanFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- Definitional equality for `PaperLib.Dynamics.euclideanFinOneEquiv`. -/
theorem euclideanFinOneEquiv_def :
    euclideanFinOneEquiv =
      (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ) := rfl

/-- Coordinate evaluation of `PaperLib.Dynamics.euclideanFinOneEquiv`. -/
@[simp, grind =]
theorem euclideanFinOneEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) : euclideanFinOneEquiv x = x 0 :=
  rfl

/-- Inverse coordinate evaluation of `PaperLib.Dynamics.euclideanFinOneEquiv`. -/
@[simp, grind =]
theorem euclideanFinOneEquiv_symm_apply (t : ℝ) (i : Fin 1) :
    euclideanFinOneEquiv.symm t i = t := rfl

/-- `PaperLib.Dynamics.euclideanFinOneEquiv` preserves norms. -/
theorem norm_euclideanFinOneEquiv (x : EuclideanSpace ℝ (Fin 1)) :
    ‖euclideanFinOneEquiv x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq]; simp [euclideanFinOneEquiv_apply, Real.sqrt_sq_eq_abs]

/-- Preimage of an open ball in `EuclideanSpace ℝ (Fin 1)` under `euclideanFinOneEquiv.symm`. -/
theorem preimage_euclideanFinOneEquiv_symm_ball (a : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    euclideanFinOneEquiv.symm ⁻¹' Metric.ball a r = Metric.ball (euclideanFinOneEquiv a) r := by
  ext t
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ← norm_euclideanFinOneEquiv,
    map_sub, ContinuousLinearEquiv.apply_symm_apply]

/-- Transfer of `brouwerDegree` on `EuclideanSpace ℝ (Fin 1)` to `ℝ` via
`PaperLib.Dynamics.euclideanFinOneEquiv` on any admissible triple. -/
theorem brouwerDegree_fin_one_eq {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {U : Set (EuclideanSpace ℝ (Fin 1))} {y : EuclideanSpace ℝ (Fin 1)}
    (h : IsAdmissibleTriple f U y) :
    brouwerDegree f U y =
      brouwerDegree (euclideanFinOneEquiv ∘ f ∘ euclideanFinOneEquiv.symm)
        (euclideanFinOneEquiv.symm ⁻¹' U) (euclideanFinOneEquiv y) := by
  have hd := isBrouwerDegree_map_continuousLinearEquiv
    _root_.Dynamics.BrouwerDegreeTheory.isBrouwerDegree_deg euclideanFinOneEquiv
  have ht : IsAdmissibleTriple (euclideanFinOneEquiv ∘ f ∘ euclideanFinOneEquiv.symm)
      (euclideanFinOneEquiv.symm ⁻¹' U) (euclideanFinOneEquiv y) :=
    IsAdmissibleTriple.preimage_continuousLinearEquiv h euclideanFinOneEquiv.symm
  have heq := isBrouwerDegree_eq_of_isAdmissibleTriple hd
    _root_.Dynamics.BrouwerDegreeTheory.isBrouwerDegree_deg ht
  have h1 : (euclideanFinOneEquiv.symm ∘
      (euclideanFinOneEquiv ∘ f ∘ euclideanFinOneEquiv.symm) ∘ euclideanFinOneEquiv) = f := by
    funext x; simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  have h2 : euclideanFinOneEquiv ⁻¹' (euclideanFinOneEquiv.symm ⁻¹' U) = U := by ext x; simp
  rw [brouwerDegree_def, brouwerDegree_def]
  simpa only [h1, h2, euclideanFinOneEquiv.symm_apply_apply] using heq

/-- For `c ≠ 0` and `r > 0`, `x ↦ c • (x - a)` on `EuclideanSpace ℝ (Fin 1)` has Brouwer degree
`SignType.sign c` on `Metric.ball a r`. -/
theorem brouwerDegree_fin_one_smul_sub_ball (a : EuclideanSpace ℝ (Fin 1)) {c r : ℝ}
    (hc : c ≠ 0) (hr : 0 < r) :
    brouwerDegree (fun x : EuclideanSpace ℝ (Fin 1) ↦ c • (x - a)) (Metric.ball a r) 0 =
      (SignType.sign c : ℤ) := by
  have hadm : IsAdmissibleTriple (fun x : EuclideanSpace ℝ (Fin 1) ↦ c • (x - a))
      (Metric.ball a r) 0 := by
    rw [isAdmissibleTriple_iff]
    refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, by fun_prop, fun ⟨x, hx, hEq⟩ ↦ ?_⟩
    have hx_eq : x = a := sub_eq_zero.mp ((smul_eq_zero.mp hEq).resolve_left hc)
    have hx_not : x ∉ interior (Metric.ball a r) := hx.2
    rw [Metric.isOpen_ball.interior_eq] at hx_not; exact hx_not (hx_eq ▸ Metric.mem_ball_self hr)
  rw [brouwerDegree_fin_one_eq hadm, preimage_euclideanFinOneEquiv_symm_ball, map_zero]
  have hfun : (euclideanFinOneEquiv ∘ (fun x : EuclideanSpace ℝ (Fin 1) ↦ c • (x - a)) ∘
      euclideanFinOneEquiv.symm) = fun t : ℝ ↦ c * (t - a 0) := by ext t; simp [Function.comp_apply]
  rw [hfun, euclideanFinOneEquiv_apply, Real.ball_eq_Ioo,
    brouwerDegree_Ioo_eq_intervalBrouwerDegree (by fun_prop)
      (fun h ↦ hc (by nlinarith [hr])) (fun h ↦ hc (by nlinarith [hr]))]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · rw [intervalBrouwerDegree_eq_neg_one_of_gt_of_lt (by linarith) (by nlinarith) (by nlinarith),
      sign_neg hc_neg]; rfl
  · rw [intervalBrouwerDegree_eq_one_of_lt_of_lt (by linarith) (by nlinarith) (by nlinarith),
      sign_pos hc_pos]; rfl

/-- For `c ≠ 0` and any bounded open `U₁ ⊆ EuclideanSpace ℝ (Fin 1)` containing `a`,
`x ↦ c • (x - a)` has Brouwer degree `SignType.sign c` on `U₁`. -/
theorem brouwerDegree_fin_one_smul_sub {U₁ : Set (EuclideanSpace ℝ (Fin 1))}
    {a : EuclideanSpace ℝ (Fin 1)} {c : ℝ}
    (hU₁_open : IsOpen U₁) (hU₁_bdd : Bornology.IsBounded U₁) (ha : a ∈ U₁) (hc : c ≠ 0) :
    brouwerDegree (fun x : EuclideanSpace ℝ (Fin 1) ↦ c • (x - a)) U₁ 0 =
      (SignType.sign c : ℤ) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU₁_open a ha
  rw [← brouwerDegree_fin_one_smul_sub_ball a hc hr_pos]
  refine brouwerDegree_excision hU₁_open hU₁_bdd (by fun_prop) Metric.isOpen_ball hr_sub ?_
  rintro ⟨x, ⟨_, hx_not⟩, hEq⟩
  have hx_eq : x = a := sub_eq_zero.mp ((smul_eq_zero.mp hEq).resolve_left hc)
  exact hx_not (hx_eq ▸ Metric.mem_ball_self hr_pos)

/-- Skew-product degree factorization when the first factor is `x₁ ↦ x₁ - a₁` in dimension `1`. -/
theorem brouwerDegree_euclideanSkewProdMap_sub {d₂ : ℕ}
    {f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    {U₁ : Set (EuclideanSpace ℝ (Fin 1))} {U₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    {a₁ : EuclideanSpace ℝ (Fin 1)}
    (hU₁_open : IsOpen U₁) (hU₁_bdd : Bornology.IsBounded U₁)
    (hU₂_open : IsOpen U₂) (hU₂_bdd : Bornology.IsBounded U₂)
    (ha₁ : a₁ ∈ U₁) (hstar : StarConvex ℝ a₁ (closure U₁))
    (hf₂ : ContinuousOn (Function.uncurry f₂) (closure U₁ ×ˢ closure U₂))
    (hf₂_fr : (0 : EuclideanSpace ℝ (Fin d₂)) ∉ f₂ a₁ '' frontier U₂) :
    brouwerDegree (euclideanSkewProdMap (fun x₁ ↦ x₁ - a₁) f₂) (euclideanProdSet U₁ U₂) 0 =
      brouwerDegree (f₂ a₁) U₂ 0 := by
  rw [brouwerDegree_euclideanSkewProdMap hU₁_open hU₁_bdd hU₂_open hU₂_bdd ha₁ hstar (by fun_prop)
    (fun _ hx₁ hEq ↦ hx₁.2 (Set.mem_singleton_iff.mpr (sub_eq_zero.mp hEq))) hf₂ hf₂_fr]
  have h1 : brouwerDegree (fun x₁ : EuclideanSpace ℝ (Fin 1) ↦ x₁ - a₁) U₁ 0 = 1 := by
    simpa using brouwerDegree_fin_one_smul_sub hU₁_open hU₁_bdd ha₁ (c := 1) one_ne_zero
  rw [h1, one_mul]

/-- Skew-product degree factorization when the first factor is `x₁ ↦ a₁ - x₁` in dimension `1`. -/
theorem brouwerDegree_euclideanSkewProdMap_rev_sub {d₂ : ℕ}
    {f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    {U₁ : Set (EuclideanSpace ℝ (Fin 1))} {U₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    {a₁ : EuclideanSpace ℝ (Fin 1)}
    (hU₁_open : IsOpen U₁) (hU₁_bdd : Bornology.IsBounded U₁)
    (hU₂_open : IsOpen U₂) (hU₂_bdd : Bornology.IsBounded U₂)
    (ha₁ : a₁ ∈ U₁) (hstar : StarConvex ℝ a₁ (closure U₁))
    (hf₂ : ContinuousOn (Function.uncurry f₂) (closure U₁ ×ˢ closure U₂))
    (hf₂_fr : (0 : EuclideanSpace ℝ (Fin d₂)) ∉ f₂ a₁ '' frontier U₂) :
    brouwerDegree (euclideanSkewProdMap (fun x₁ ↦ a₁ - x₁) f₂) (euclideanProdSet U₁ U₂) 0 =
      -brouwerDegree (f₂ a₁) U₂ 0 := by
  rw [brouwerDegree_euclideanSkewProdMap hU₁_open hU₁_bdd hU₂_open hU₂_bdd ha₁ hstar (by fun_prop)
    (fun _ hx₁ hEq ↦ hx₁.2 (Set.mem_singleton_iff.mpr (sub_eq_zero.mp hEq).symm)) hf₂ hf₂_fr]
  have hfun : (fun x₁ : EuclideanSpace ℝ (Fin 1) ↦ a₁ - x₁) = fun x₁ ↦ (-1 : ℝ) • (x₁ - a₁) := by
    ext x₁ i; simp
  rw [hfun, brouwerDegree_fin_one_smul_sub hU₁_open hU₁_bdd ha₁ (by norm_num),
    sign_neg (by norm_num : (-1 : ℝ) < 0)]; simp

/-- Skew-product degree factorization on open balls when the first factor is `x₁ ↦ x₁ - a₁`. -/
theorem brouwerDegree_euclideanSkewProdMap_sub_ball {d₂ : ℕ}
    {f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    {a₁ : EuclideanSpace ℝ (Fin 1)} {a₂ : EuclideanSpace ℝ (Fin d₂)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hf₂ : ContinuousOn (Function.uncurry f₂) (Metric.closedBall a₁ r₁ ×ˢ Metric.closedBall a₂ r₂))
    (hf₂_fr : (0 : EuclideanSpace ℝ (Fin d₂)) ∉ f₂ a₁ '' frontier (Metric.ball a₂ r₂)) :
    brouwerDegree (euclideanSkewProdMap (fun x₁ ↦ x₁ - a₁) f₂)
      (euclideanProdSet (Metric.ball a₁ r₁) (Metric.ball a₂ r₂)) 0 =
      brouwerDegree (f₂ a₁) (Metric.ball a₂ r₂) 0 := by
  refine brouwerDegree_euclideanSkewProdMap_sub Metric.isOpen_ball Metric.isBounded_ball
    Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self hr₁) ?_
    (hf₂.mono (Set.prod_mono Metric.closure_ball_subset_closedBall
      Metric.closure_ball_subset_closedBall)) hf₂_fr
  rw [closure_ball a₁ hr₁.ne']
  exact (convex_closedBall a₁ r₁).starConvex (Metric.mem_closedBall_self hr₁.le)

/-- Skew-product degree factorization on open balls when the first factor is `x₁ ↦ a₁ - x₁`. -/
theorem brouwerDegree_euclideanSkewProdMap_rev_sub_ball {d₂ : ℕ}
    {f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    {a₁ : EuclideanSpace ℝ (Fin 1)} {a₂ : EuclideanSpace ℝ (Fin d₂)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hf₂ : ContinuousOn (Function.uncurry f₂) (Metric.closedBall a₁ r₁ ×ˢ Metric.closedBall a₂ r₂))
    (hf₂_fr : (0 : EuclideanSpace ℝ (Fin d₂)) ∉ f₂ a₁ '' frontier (Metric.ball a₂ r₂)) :
    brouwerDegree (euclideanSkewProdMap (fun x₁ ↦ a₁ - x₁) f₂)
      (euclideanProdSet (Metric.ball a₁ r₁) (Metric.ball a₂ r₂)) 0 =
      -brouwerDegree (f₂ a₁) (Metric.ball a₂ r₂) 0 := by
  refine brouwerDegree_euclideanSkewProdMap_rev_sub Metric.isOpen_ball Metric.isBounded_ball
    Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self hr₁) ?_
    (hf₂.mono (Set.prod_mono Metric.closure_ball_subset_closedBall
      Metric.closure_ball_subset_closedBall)) hf₂_fr
  rw [closure_ball a₁ hr₁.ne']
  exact (convex_closedBall a₁ r₁).starConvex (Metric.mem_closedBall_self hr₁.le)

end OneDimensionalEuclideanDegree

section InvertibleLinearOperatorDegree

open Set

private lemma eq_zero_of_toEuclideanCLM_eq_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.det ≠ 0) {x : EuclideanSpace ℝ (Fin d)}
    (hx : Matrix.toEuclideanCLM (𝕜 := ℝ) M x = 0) : x = 0 := by
  have hdet : LinearMap.det (Matrix.toEuclideanCLM (𝕜 := ℝ) M :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = M.det := by
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact LinearMap.det_toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis M
  have hu : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) M :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hdet.symm ▸ hM))
  exact (LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hu)) (by simpa using hx)

/-- An invertible real square matrix `M` (`M.det ≠ 0`) acting via `Matrix.toEuclideanCLM` forms an
admissible triple at `0` on `Metric.ball 0 r` for every `r > 0`. -/
theorem isAdmissibleTriple_toEuclideanCLM_ball {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.det ≠ 0) {r : ℝ} (hr : 0 < r) :
    IsAdmissibleTriple (Matrix.toEuclideanCLM (𝕜 := ℝ) M) (Metric.ball 0 r) 0 := by
  rw [isAdmissibleTriple_iff]
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball,
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.continuousOn, fun ⟨x, hx, hEq⟩ ↦ ?_⟩
  have hx_not : x ∉ interior (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := hx.2
  rw [Metric.isOpen_ball.interior_eq] at hx_not
  exact hx_not ((eq_zero_of_toEuclideanCLM_eq_zero hM hEq) ▸ Metric.mem_ball_self hr)

private lemma brouwerDegree_toEuclideanCLM_add_eq {d : ℕ} {E N : Matrix (Fin d) (Fin d) ℝ}
    (hdet : ∀ s ∈ Icc (0 : ℝ) 1, (E + s • N).det ≠ 0) {r : ℝ} (hr : 0 < r) :
    brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) (E + N)) (Metric.ball 0 r) 0 =
      brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) E) (Metric.ball 0 r) 0 := by
  let H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun s x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (E + s • N) x
  have hH_cont : Continuous (Function.uncurry H) := by
    have heq : Function.uncurry H = fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) E p.2 + p.1 • Matrix.toEuclideanCLM (𝕜 := ℝ) N p.2 := by
      ext p : 1; simp [Function.uncurry, H]
    rw [heq]; fun_prop
  have hH_fr : ∀ s ∈ Icc (0 : ℝ) 1,
      (0 : EuclideanSpace ℝ (Fin d)) ∉ H s '' frontier (Metric.ball 0 r) := by
    intro s hs ⟨x, hx, hEq⟩
    have hx_not : x ∉ interior (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := hx.2
    rw [Metric.isOpen_ball.interior_eq] at hx_not
    exact hx_not ((eq_zero_of_toEuclideanCLM_eq_zero (hdet s hs) hEq) ▸ Metric.mem_ball_self hr)
  have hhom := brouwerDegree_homotopy_invariant Metric.isOpen_ball Metric.isBounded_ball
    hH_cont.continuousOn (y := fun _ ↦ 0) continuousOn_const hH_fr (right_mem_Icc.mpr zero_le_one)
  have h1 : H 1 = Matrix.toEuclideanCLM (𝕜 := ℝ) (E + N) := by ext x : 1; simp [H]
  have h0 : H 0 = Matrix.toEuclideanCLM (𝕜 := ℝ) E := by ext x : 1; simp [H]
  rwa [h1, h0] at hhom

private lemma transvection_mul_eq_add_smul {d : ℕ} (t : Matrix.TransvectionStruct (Fin d) ℝ)
    (E : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    Matrix.transvection t.i t.j (s * t.c) * E =
      E + s • (t.c • (Matrix.single t.i t.j (1 : ℝ) * E)) := by
  have hsingle : Matrix.single t.i t.j (s * t.c) = (s * t.c) • Matrix.single t.i t.j (1 : ℝ) := by
    ext a b; simp [Matrix.single_apply]
  rw [Matrix.transvection, add_mul, one_mul, hsingle, smul_mul_assoc, smul_smul]

private lemma mul_transvection_eq_add_smul {d : ℕ} (t : Matrix.TransvectionStruct (Fin d) ℝ)
    (E : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    E * Matrix.transvection t.i t.j (s * t.c) =
      E + s • (t.c • (E * Matrix.single t.i t.j (1 : ℝ))) := by
  have hsingle : Matrix.single t.i t.j (s * t.c) = (s * t.c) • Matrix.single t.i t.j (1 : ℝ) := by
    ext a b; simp [Matrix.single_apply]
  rw [Matrix.transvection, mul_add, mul_one, hsingle, mul_smul_comm, smul_smul]

private lemma brouwerDegree_toEuclideanCLM_transvection_mul_left {d : ℕ}
    (t : Matrix.TransvectionStruct (Fin d) ℝ)
    {E : Matrix (Fin d) (Fin d) ℝ} (hE : E.det ≠ 0) {r : ℝ} (hr : 0 < r) :
    brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) (t.toMatrix * E)) (Metric.ball 0 r) 0 =
      brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) E) (Metric.ball 0 r) 0 := by
  have h1 : t.toMatrix * E = E + t.c • (Matrix.single t.i t.j (1 : ℝ) * E) := by
    simpa [Matrix.TransvectionStruct.toMatrix] using transvection_mul_eq_add_smul t E 1
  rw [h1]; refine brouwerDegree_toEuclideanCLM_add_eq (fun s _ ↦ ?_) hr
  rwa [← transvection_mul_eq_add_smul, Matrix.det_mul,
    Matrix.det_transvection_of_ne t.i t.j t.hij, one_mul]

private lemma brouwerDegree_toEuclideanCLM_transvection_mul_right {d : ℕ}
    (t : Matrix.TransvectionStruct (Fin d) ℝ)
    {E : Matrix (Fin d) (Fin d) ℝ} (hE : E.det ≠ 0) {r : ℝ} (hr : 0 < r) :
    brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) (E * t.toMatrix)) (Metric.ball 0 r) 0 =
      brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) E) (Metric.ball 0 r) 0 := by
  have h1 : E * t.toMatrix = E + t.c • (E * Matrix.single t.i t.j (1 : ℝ)) := by
    simpa [Matrix.TransvectionStruct.toMatrix] using mul_transvection_eq_add_smul t E 1
  rw [h1]; refine brouwerDegree_toEuclideanCLM_add_eq (fun s _ ↦ ?_) hr
  rwa [← mul_transvection_eq_add_smul, Matrix.det_mul,
    Matrix.det_transvection_of_ne t.i t.j t.hij, mul_one]

private lemma ball_subset_euclideanProdSet_ball {d₁ d₂ : ℕ}
    (a₁ : EuclideanSpace ℝ (Fin d₁)) (a₂ : EuclideanSpace ℝ (Fin d₂)) (r : ℝ) :
    Metric.ball (euclideanProdVec a₁ a₂) r ⊆
      euclideanProdSet (Metric.ball a₁ r) (Metric.ball a₂ r) := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm, ← euclideanProdVec_fst_snd x, ← euclideanProdVec_sub] at hx
  have hsq := norm_euclideanProdVec_sq
    ((euclideanProdEquiv d₁ d₂ x).1 - a₁) ((euclideanProdEquiv d₁ d₂ x).2 - a₂)
  have hr : 0 < r := (norm_nonneg _).trans_lt hx
  have hsq_lt : ‖(euclideanProdEquiv d₁ d₂ x).1 - a₁‖ ^ 2 +
      ‖(euclideanProdEquiv d₁ d₂ x).2 - a₂‖ ^ 2 < r ^ 2 := by
    rw [← hsq]; exact sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hr])
  have h1 : ‖(euclideanProdEquiv d₁ d₂ x).1 - a₁‖ < r := by
    have := sq_lt_sq.mp (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hsq_lt)
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hr] at this
  have h2 : ‖(euclideanProdEquiv d₁ d₂ x).2 - a₂‖ < r := by
    have := sq_lt_sq.mp (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hsq_lt)
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hr] at this
  exact mem_euclideanProdSet_iff.mpr
    ⟨by rwa [Metric.mem_ball, dist_eq_norm], by rwa [Metric.mem_ball, dist_eq_norm]⟩

private lemma brouwerDegree_toEuclideanCLM_diagonal {d : ℕ} {D : Fin d → ℝ}
    (hD : (Matrix.diagonal D).det ≠ 0) {r : ℝ} (hr : 0 < r) :
    brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal D)) (Metric.ball 0 r) 0 =
      (SignType.sign (Matrix.diagonal D).det : ℤ) := by
  induction d with
  | zero =>
    have hfun : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal D) :
        EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)) = id := by ext x i; exact Fin.elim0 i
    rw [hfun, brouwerDegree_id Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self hr),
      Matrix.det_isEmpty, sign_one]; rfl
  | succ d ih =>
    let D₁ : Fin d → ℝ := fun i ↦ D i.castSucc
    let c : ℝ := D (Fin.last d)
    have hdet_split : (Matrix.diagonal D).det = (Matrix.diagonal D₁).det * c := by
      rw [Matrix.det_diagonal, Matrix.det_diagonal, Fin.prod_univ_castSucc]
    have hD₁ : (Matrix.diagonal D₁).det ≠ 0 := left_ne_zero_of_mul (hdet_split ▸ hD)
    have hc : c ≠ 0 := right_ne_zero_of_mul (hdet_split ▸ hD)
    let f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal D₁)
    let f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ c • (x - 0)
    have hfun : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal D) :
        EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) =
        euclideanProdMap f₁ f₂ := by
      ext x k; rcases (finSumFinEquiv (m := d) (n := 1)).surjective k with ⟨i | j, rfl⟩
      · simp only [finSumFinEquiv_apply_left, euclideanProdMap_def, euclideanProdVec_castAdd,
          f₁, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, D₁, euclideanProdEquiv_fst_apply]
        rfl
      · fin_cases j
        simp only [finSumFinEquiv_apply_right, euclideanProdMap_def, euclideanProdVec_natAdd, f₂,
          sub_zero, PiLp.smul_apply, smul_eq_mul, Matrix.ofLp_toEuclideanCLM,
          Matrix.mulVec_diagonal, c, euclideanProdEquiv_snd_apply]
        rw [show Fin.natAdd d ⟨0, Nat.zero_lt_one⟩ = Fin.last d from Fin.ext (by simp)]
    have hadm₂ : IsAdmissibleTriple f₂ (Metric.ball 0 r) 0 := by
      rw [isAdmissibleTriple_iff]
      refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, by fun_prop, fun ⟨x, hx, hEq⟩ ↦ ?_⟩
      have hx0 : x = 0 := by simpa [f₂] using (smul_eq_zero.mp hEq).resolve_left hc
      have hx_not : x ∉ interior (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r) := hx.2
      rw [Metric.isOpen_ball.interior_eq] at hx_not; exact hx_not (hx0 ▸ Metric.mem_ball_self hr)
    have hexc : brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal D))
        (euclideanProdSet (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)) 0 =
        brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal D)) (Metric.ball 0 r) 0 := by
      refine brouwerDegree_excision (isOpen_euclideanProdSet Metric.isOpen_ball Metric.isOpen_ball)
        (isBounded_euclideanProdSet Metric.isBounded_ball Metric.isBounded_ball)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal D)).continuous.continuousOn
        Metric.isOpen_ball (by
          have hsub := ball_subset_euclideanProdSet_ball
            (0 : EuclideanSpace ℝ (Fin d)) (0 : EuclideanSpace ℝ (Fin 1)) r
          rwa [euclideanProdVec_zero] at hsub) fun ⟨x, ⟨_, hx_not⟩, hEq⟩ ↦
          hx_not ((eq_zero_of_toEuclideanCLM_eq_zero hD hEq) ▸ Metric.mem_ball_self hr)
    rw [← hexc, hfun, ← euclideanProdVec_zero,
      brouwerDegree_euclideanProdMap (isAdmissibleTriple_toEuclideanCLM_ball hD₁ hr) hadm₂,
      ih hD₁, brouwerDegree_fin_one_smul_sub_ball 0 hc hr, hdet_split, sign_mul, SignType.coe_mul]

end InvertibleLinearOperatorDegree

section InvertibleLinearOperatorDegreeFormulas

/-- Orientation-sign degree formula for invertible real square matrices acting on
`EuclideanSpace ℝ (Fin d)` via `Matrix.toEuclideanCLM`. -/
theorem brouwerDegree_toEuclideanCLM_ball {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.det ≠ 0) {r : ℝ} (hr : 0 < r) :
    brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) M) (Metric.ball 0 r) 0 =
      (SignType.sign M.det : ℤ) := by
  obtain ⟨L₁, L₂, D, hdecomp⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hdet_list (L : List (Matrix.TransvectionStruct (Fin d) ℝ)) :
      (L.map Matrix.TransvectionStruct.toMatrix).prod.det = 1 := by
    induction L with
    | nil => simp
    | cons t L ih => simp [Matrix.det_mul, ih]
  have hleft (L : List (Matrix.TransvectionStruct (Fin d) ℝ)) :
      ∀ (E : Matrix (Fin d) (Fin d) ℝ), E.det ≠ 0 →
      brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((L.map Matrix.TransvectionStruct.toMatrix).prod * E)) (Metric.ball 0 r) 0 =
        brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) E) (Metric.ball 0 r) 0 := by
    induction L with
    | nil => intro E _; simp
    | cons t L ih =>
      intro E hE; simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
      rw [brouwerDegree_toEuclideanCLM_transvection_mul_left t
        (by rwa [Matrix.det_mul, hdet_list, one_mul]) hr, ih E hE]
  have hright (L : List (Matrix.TransvectionStruct (Fin d) ℝ)) :
      ∀ (E : Matrix (Fin d) (Fin d) ℝ), E.det ≠ 0 →
      brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (E * (L.map Matrix.TransvectionStruct.toMatrix).prod)) (Metric.ball 0 r) 0 =
        brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) E) (Metric.ball 0 r) 0 := by
    induction L with
    | nil => intro E _; simp
    | cons t L ih =>
      intro E hE; simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
      rw [ih (E * t.toMatrix) (by rwa [Matrix.det_mul, t.det, mul_one]),
        brouwerDegree_toEuclideanCLM_transvection_mul_right t hE hr]
  have hdet_eq : M.det = (Matrix.diagonal D).det := by
    rw [hdecomp, Matrix.det_mul, Matrix.det_mul, hdet_list, hdet_list, one_mul, mul_one]
  have hD_ne : (Matrix.diagonal D).det ≠ 0 := hdet_eq ▸ hM
  rw [hdet_eq, hdecomp, Matrix.mul_assoc,
    hleft L₁ _ (by rwa [Matrix.det_mul, hdet_list, mul_one]), hright L₂ _ hD_ne,
    brouwerDegree_toEuclideanCLM_diagonal hD_ne hr]

private lemma toEuclideanCLM_toMatrix_eq {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = L := by
  ext x i
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hcoe : (Matrix.toEuclideanCLM (𝕜 := ℝ) (LinearMap.toMatrix b b L) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = L := by
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; exact Matrix.toLin_toMatrix b b L
  exact congrArg (fun φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) ↦ φ x i) hcoe

/-- Every invertible linear map `L` on `EuclideanSpace ℝ (Fin d)` (`LinearMap.det L ≠ 0`) forms an
admissible triple at `0` on `Metric.ball 0 r` for every `r > 0`. -/
theorem isAdmissibleTriple_linearMap_ball {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hL : LinearMap.det L ≠ 0) {r : ℝ} (hr : 0 < r) :
    IsAdmissibleTriple L (Metric.ball 0 r) 0 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hM_det : (LinearMap.toMatrix b b L).det = LinearMap.det L := LinearMap.det_toMatrix b L
  rw [← toEuclideanCLM_toMatrix_eq L]
  exact isAdmissibleTriple_toEuclideanCLM_ball (hM_det.symm ▸ hL) hr

/-- Orientation-sign degree formula for invertible linear maps on `EuclideanSpace ℝ (Fin d)`. -/
theorem brouwerDegree_linearMap_ball {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hL : LinearMap.det L ≠ 0) {r : ℝ} (hr : 0 < r) :
    brouwerDegree L (Metric.ball 0 r) 0 = (SignType.sign (LinearMap.det L) : ℤ) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hM_det : (LinearMap.toMatrix b b L).det = LinearMap.det L := LinearMap.det_toMatrix b L
  rw [← toEuclideanCLM_toMatrix_eq L, ← hM_det,
    brouwerDegree_toEuclideanCLM_ball (hM_det.symm ▸ hL) hr]

/-- The Brouwer degree of an invertible linear map `L` on `EuclideanSpace ℝ (Fin d)` on any open
ball `Metric.ball 0 r` (`r > 0`) is either `1` or `-1`. -/
theorem brouwerDegree_linearMap_ball_eq_one_or_neg_one {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hL : LinearMap.det L ≠ 0) {r : ℝ} (hr : 0 < r) :
    brouwerDegree L (Metric.ball 0 r) 0 = 1 ∨ brouwerDegree L (Metric.ball 0 r) 0 = -1 := by
  rw [brouwerDegree_linearMap_ball hL hr]
  rcases lt_or_gt_of_ne hL with hneg | hpos
  · right; rw [sign_neg hneg]; rfl
  · left; rw [sign_pos hpos]; rfl

/-- Every invertible continuous linear map `L` on `EuclideanSpace ℝ (Fin d)` (`L.det ≠ 0`) forms an
admissible triple at `0` on `Metric.ball 0 r` for every `r > 0`. -/
theorem isAdmissibleTriple_continuousLinearMap_ball {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hL : L.det ≠ 0) {r : ℝ} (hr : 0 < r) : IsAdmissibleTriple L (Metric.ball 0 r) 0 :=
  isAdmissibleTriple_linearMap_ball hL hr

/-- Orientation-sign degree formula for invertible continuous linear maps on
`EuclideanSpace ℝ (Fin d)`. -/
theorem brouwerDegree_continuousLinearMap_ball {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hL : L.det ≠ 0) {r : ℝ} (hr : 0 < r) :
    brouwerDegree L (Metric.ball 0 r) 0 = (SignType.sign L.det : ℤ) :=
  brouwerDegree_linearMap_ball hL hr

/-- Every continuous linear equivalence `L` on `EuclideanSpace ℝ (Fin d)` forms an admissible
triple at `0` on `Metric.ball 0 r` for every `r > 0`. -/
theorem isAdmissibleTriple_continuousLinearEquiv_ball {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    IsAdmissibleTriple L (Metric.ball 0 r) 0 :=
  isAdmissibleTriple_continuousLinearMap_ball
    (L := (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    L.toLinearEquiv.isUnit_det'.ne_zero hr

/-- Orientation-sign degree formula for continuous linear equivalences on
`EuclideanSpace ℝ (Fin d)`. -/
theorem brouwerDegree_continuousLinearEquiv_ball {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    brouwerDegree L (Metric.ball 0 r) 0 =
      (SignType.sign (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).det : ℤ) :=
  brouwerDegree_continuousLinearMap_ball
    (L := (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    L.toLinearEquiv.isUnit_det'.ne_zero hr

end InvertibleLinearOperatorDegreeFormulas

section ConcreteWitnesses

/-- Concrete two-dimensional orientation-reversing witness: the reflection matrix
`!![(-1 : ℝ), 0; 0, 1]` on `EuclideanSpace ℝ (Fin 2)` has determinant `-1` and Brouwer degree `-1`
on `Metric.ball 0 1`. -/
theorem brouwerDegree_reflection_fin_two_ball :
    brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) !![(-1 : ℝ), 0; 0, 1]) (Metric.ball 0 1) 0 =
      -1 := by
  have hdet : (!![(-1 : ℝ), 0; 0, 1]).det = -1 := by rw [Matrix.det_fin_two_of]; ring
  rw [brouwerDegree_toEuclideanCLM_ball (by rw [hdet]; norm_num) zero_lt_one, hdet,
    sign_neg (by norm_num : (-1 : ℝ) < 0)]; rfl

/-- Concrete two-dimensional non-diagonal orientation-preserving witness: the quarter-turn rotation
matrix `!![(0 : ℝ), -1; 1, 0]` on `EuclideanSpace ℝ (Fin 2)` has determinant `1` and Brouwer degree
`1` on `Metric.ball 0 1`. -/
theorem brouwerDegree_rotation_fin_two_ball :
    brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) !![(0 : ℝ), -1; 1, 0]) (Metric.ball 0 1) 0 =
      1 := by
  have hdet : (!![(0 : ℝ), -1; 1, 0]).det = 1 := by rw [Matrix.det_fin_two_of]; ring
  rw [brouwerDegree_toEuclideanCLM_ball (by rw [hdet]; norm_num) zero_lt_one, hdet,
    sign_pos zero_lt_one]; rfl

/-- Concrete nonlinear two-dimensional skew-product witness: the quadratic shear-reflection map
`(x₁, x₂) ↦ (-x₁, x₂ + ‖x₁‖ ^ 2 • 1)` on the product of unit balls in
`EuclideanSpace ℝ (Fin (1 + 1))` is admissible at `0` and has Brouwer degree `-1`. -/
theorem brouwerDegree_nonlinear_skewProd_fin_two_ball :
    let f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x₁ x₂ ↦ x₂ + (‖x₁‖ ^ 2) • euclideanFinOneEquiv.symm 1
    IsAdmissiblePair (euclideanSkewProdMap (fun x₁ ↦ 0 - x₁) f₂)
      (euclideanProdSet (Metric.ball 0 1) (Metric.ball 0 1)) ∧
    brouwerDegree (euclideanSkewProdMap (fun x₁ ↦ 0 - x₁) f₂)
      (euclideanProdSet (Metric.ball 0 1) (Metric.ball 0 1)) 0 = -1 := by
  intro f₂
  have hf₂_cont : Continuous (Function.uncurry f₂) := by
    have heq : Function.uncurry f₂ = fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        p.2 + (‖p.1‖ ^ 2) • euclideanFinOneEquiv.symm 1 := rfl
    rw [heq]; fun_prop
  have hf₂_zero : f₂ 0 = id := by ext x₂ : 1; simp [f₂]
  have hf₂_fr : (0 : EuclideanSpace ℝ (Fin 1)) ∉ f₂ 0 '' frontier (Metric.ball 0 1) := by
    rw [hf₂_zero]; rintro ⟨x₂, hx₂, hEq⟩
    have hx_not : x₂ ∉ interior (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := hx₂.2
    rw [Metric.isOpen_ball.interior_eq] at hx_not
    exact hx_not ((show x₂ = 0 from hEq) ▸ Metric.mem_ball_self zero_lt_one)
  refine ⟨isAdmissiblePair_euclideanSkewProdMap Metric.isOpen_ball Metric.isBounded_ball
    Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self zero_lt_one) (by fun_prop)
    (fun _ hx₁ hEq ↦ hx₁.2 (Set.mem_singleton_iff.mpr (sub_eq_zero.mp hEq).symm))
    hf₂_cont.continuousOn hf₂_fr, ?_⟩
  rw [brouwerDegree_euclideanSkewProdMap_rev_sub_ball zero_lt_one hf₂_cont.continuousOn hf₂_fr,
    hf₂_zero,
    brouwerDegree_id Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self zero_lt_one)]

end ConcreteWitnesses

end PaperLib.Dynamics
