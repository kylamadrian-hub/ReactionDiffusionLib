/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Cylinder
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A finite flattening cover of a `C^{1,1}` domain and its cut-offs

Flattening layer of the bounded-domain assembly.
- `IsFlatNbhd p hd Ω W`: the open set `W` carries a global flattening chart in the sense of
  `exists_flatten_parabolicCyl` (every `u ∈ W^{1,2}_p(ℝ × Ω)` times a cut-off supported over
  `W` flattens into `W^{1,2}_p({y_0 > 0})`); the property passes to open subsets
  (`IsFlatNbhd.mono`).
- `exists_finite_flat_cover`: the compact boundary `∂Ω` is covered by finitely many bounded
  open sets `W x`, `x ∈ s ⊆ ∂Ω`, each with `IsFlatNbhd`.
- `exists_flat_partition`: a smooth partition of unity on `Ω̄` subordinate to `Ω` and the
  `W x` (Mathlib's `SmoothPartitionOfUnity.exists_isSubordinate`), with compactly supported
  pieces; `isC2Bdd_comp_toLp`: such a piece, as a function of `(t, x)`, is a cut-off of class
  `IsC2Bdd` (Krylov's smooth bounded multipliers).

## References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 and the proof of Theorem 9.15 (localisation by a partition of
  unity).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal Manifold

variable {d : ℕ}

/-- `W` carries a global flattening chart of `ℝ × Ω` (the conclusion of
`exists_flatten_parabolicCyl` for this `W`). -/
def IsFlatNbhd (p : ℝ≥0∞) (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (W : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (Ψ : (Fin d → ℝ) → Fin d → ℝ) (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (K L : ℝ≥0) (M : ℝ) (y₀ : Fin d → ℝ) (r : ℝ),
    0 < r ∧ (∀ y, HasFDerivAt Ψ (DΨ y) y) ∧ LipschitzWith K DΨ ∧ (∀ y, ‖DΨ y‖ ≤ M) ∧
    AntilipschitzWith L Ψ ∧
    (∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ parabolicCyl Ω ⊥ ↔ 0 < y ⟨0, hd⟩) ∧
    (∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4)) ∧
    ∀ {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
      {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ},
      IsW12pSobolev p (parabolicCyl Ω ⊥) u ut ux uxx →
      ∀ {φ : ℝ × (Fin d → ℝ) → ℝ}, IsC2Bdd φ →
        tsupport φ ⊆ {z | WithLp.toLp 2 z.2 ∈ W} →
        IsW12pSobolev p (halfCyl ⟨0, hd⟩)
          (cut ⟨0, hd⟩ y₀ r fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z))
          (cut ⟨0, hd⟩ y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ))
          (fun i => cut ⟨0, hd⟩ y₀ r
            (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
          (fun i j => cut ⟨0, hd⟩ y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
            (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
              u z * dXX φ i j z)) Ψ DΨ i j))

theorem IsFlatNbhd.mono {p : ℝ≥0∞} {hd : 0 < d} {Ω W W' : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsFlatNbhd p hd Ω W) (hW : W' ⊆ W) : IsFlatNbhd p hd Ω W' := by
  obtain ⟨Ψ, DΨ, K, L, M, y₀, r, hr, hΨ, hDΨ, hM, hanti, hflat, hWb, hfl⟩ := h
  exact ⟨Ψ, DΨ, K, L, M, y₀, r, hr, hΨ, hDΨ, hM, hanti, hflat, fun y hy => hWb y (hW hy),
    fun {_ _ _ _} hu {_} hφ hsupp => hfl hu hφ (hsupp.trans fun _ hz => hW hz)⟩

/-- Each boundary point has a bounded open flattening neighbourhood. -/
theorem exists_isFlatNbhd {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W ∧ x₀ ∈ W ∧ Bornology.IsBounded W ∧
      IsFlatNbhd p hd Ω W := by
  obtain ⟨Ψ, DΨ, K, L, M, y₀, r, W, hr, hΨ, hDΨ, hM, hanti, -, hflat, hWo, hx₀W, hWb, hfl⟩ :=
    exists_flatten_parabolicCyl hp1 hp hd hΩ hx₀
  refine ⟨W ∩ ball x₀ 1, hWo.inter isOpen_ball, ⟨hx₀W, mem_ball_self one_pos⟩,
    isBounded_ball.subset inter_subset_right, IsFlatNbhd.mono ?_ inter_subset_left⟩
  exact ⟨Ψ, DΨ, K, L, M, y₀, r, hr, hΨ, hDΨ, hM, hanti, hflat, hWb, hfl⟩

/-- **Finite flattening cover of the boundary.** -/
theorem exists_finite_flat_cover {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω) :
    ∃ (s : Finset (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin d) →
        Set (EuclideanSpace ℝ (Fin d))),
      (∀ x ∈ s, x ∈ frontier Ω ∧ IsOpen (W x) ∧ Bornology.IsBounded (W x) ∧
        IsFlatNbhd p hd Ω (W x)) ∧ frontier Ω ⊆ ⋃ x ∈ s, W x := by
  classical
  have hW : ∀ x, ∃ W : Set (EuclideanSpace ℝ (Fin d)), x ∈ frontier Ω → IsOpen W ∧ x ∈ W ∧
      Bornology.IsBounded W ∧ IsFlatNbhd p hd Ω W := by
    intro x
    by_cases hx : x ∈ frontier Ω
    · obtain ⟨W, h⟩ := exists_isFlatNbhd hp1 hp hd hΩ hx
      exact ⟨W, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose W hW using hW
  have hcpt : IsCompact (frontier Ω) := isCompact_of_isClosed_isBounded isClosed_frontier
    (hΩ.isBounded.closure.subset frontier_subset_closure)
  obtain ⟨s, hs⟩ := hcpt.elim_finite_subcover (fun x : frontier Ω => W x)
    (fun x => (hW x x.2).1) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, (hW x hx).2.1⟩
  refine ⟨s.image Subtype.val, W, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨y.2, (hW y y.2).1, (hW y y.2).2.2.1, (hW y y.2).2.2.2⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion₂.2 ⟨y, Finset.mem_image_of_mem _ hy, hxy⟩

/-- **Partition of unity subordinate to the flattening cover.** -/
theorem exists_flat_partition {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {s : Finset (EuclideanSpace ℝ (Fin d))}
    {W : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hWo : ∀ x ∈ s, IsOpen (W x)) (hWb : ∀ x ∈ s, Bornology.IsBounded (W x))
    (hcov : frontier Ω ⊆ ⋃ x ∈ s, W x) :
    ∃ η : Option s → EuclideanSpace ℝ (Fin d) → ℝ, (∀ o, ContDiff ℝ 2 (η o)) ∧
      (∀ o, HasCompactSupport (η o)) ∧ (∀ o y, 0 ≤ η o y ∧ η o y ≤ 1) ∧
      tsupport (η none) ⊆ Ω ∧ (∀ x : s, tsupport (η (some x)) ⊆ W x) ∧
      ∀ y ∈ closure Ω, ∑ o, η o y = 1 := by
  set U : Option s → Set (EuclideanSpace ℝ (Fin d)) := fun o => o.elim Ω fun x => W x
    with hU
  have hUo : ∀ o, IsOpen (U o) := fun o => by
    rcases o with _ | x
    · exact hΩo
    · exact hWo x x.2
  have hUb : ∀ o, Bornology.IsBounded (U o) := fun o => by
    rcases o with _ | x
    · exact hΩb
    · exact hWb x x.2
  have hcl : closure Ω ⊆ ⋃ o, U o := by
    intro y hy
    rw [closure_eq_self_union_frontier] at hy
    rcases hy with hy | hy
    · exact mem_iUnion.2 ⟨none, hy⟩
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
      exact mem_iUnion.2 ⟨some ⟨x, hx⟩, hyx⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
    isClosed_closure U hUo hcl
  refine ⟨fun o => ρ o, fun o => (ρ o).contMDiff.contDiff.of_le (by simp),
    fun o => isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hUb o).subset (hρ o)),
    fun o y => ⟨ρ.nonneg o y, ρ.le_one o y⟩, hρ none, fun x => hρ (some x), fun y hy => ?_⟩
  simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hy

/-- A compactly supported `C²` function of `x ∈ EuclideanSpace`, viewed as a function of
`(t, x)`, is a smooth bounded multiplier (`IsC2Bdd`). -/
theorem isC2Bdd_comp_toLp {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ 2 η)
    (hc : HasCompactSupport η) :
    IsC2Bdd fun z : ℝ × (Fin d → ℝ) => η (WithLp.toLp 2 z.2) := by
  set Lz : ℝ × (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (euc d).symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ)) with hLz
  have hφ : (fun z : ℝ × (Fin d → ℝ) => η (WithLp.toLp 2 z.2)) = η ∘ Lz := rfl
  have hd1 : Differentiable ℝ η := hη.differentiable (by norm_num)
  -- the first derivative
  have hD : ∀ z, fderiv ℝ (η ∘ Lz) z = (fderiv ℝ η (Lz z)).comp Lz := fun z =>
    ((hd1 (Lz z)).hasFDerivAt.comp z Lz.hasFDerivAt).fderiv
  obtain ⟨C0, hC0⟩ := hη.continuous.bounded_above_of_compact_support hc
  obtain ⟨C1, hC1⟩ := (hη.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  -- the second derivative: `dX φ i = g_i ∘ Lz`
  set g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x => fderiv ℝ η x (Lz (dirX i))
    with hg
  have hgc : ∀ i, ContDiff ℝ 1 (g i) := fun i =>
    (hη.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgs : ∀ i, HasCompactSupport (g i) := fun i => by
    refine hc.fderiv (𝕜 := ℝ) |>.mono' fun x hx => ?_
    by_contra h
    exact hx (by simp [hg, image_eq_zero_of_notMem_tsupport h])
  have hdX : ∀ i, dX (η ∘ Lz) i = g i ∘ Lz := fun i => funext fun z => by
    simp only [dX, hD, ContinuousLinearMap.comp_apply, hg, comp_apply]
  obtain ⟨C2, hC2⟩ : ∃ C, ∀ i x, ‖fderiv ℝ (g i) x‖ ≤ C := by
    choose C hC using fun i =>
      ((hgc i).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
        ((hgs i).fderiv (𝕜 := ℝ))
    exact ⟨∑ i, max (C i) 0, fun i x => (hC i x).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (f := fun i => max (C i) 0) (fun i _ => le_max_right _ _)
        (Finset.mem_univ i)))⟩
  rw [hφ]
  refine ⟨hη.comp Lz.contDiff, ⟨C0, fun z => by simpa using hC0 (Lz z)⟩, ⟨0, fun z => ?_⟩,
    fun i => ⟨C1 * ‖Lz (dirX i)‖, fun z => ?_⟩,
    fun i j => ⟨C2 * ‖Lz (dirX j)‖, fun z => ?_⟩⟩
  · have h0 : Lz dirT = 0 := by simp [hLz, dirT]
    simp [dT, hD, h0]
  · rw [dX, hD, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
    exact ((fderiv ℝ η (Lz z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC1 _) (norm_nonneg _))
  · have hDg : fderiv ℝ (g i ∘ Lz) z = (fderiv ℝ (g i) (Lz z)).comp Lz :=
      ((((hgc i).differentiable one_ne_zero) (Lz z)).hasFDerivAt.comp z Lz.hasFDerivAt).fderiv
    rw [dXX, hdX i, hDg, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
    exact ((fderiv ℝ (g i) (Lz z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC2 i _) (norm_nonneg _))

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
