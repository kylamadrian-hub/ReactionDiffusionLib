module

public import PaperLib.Dynamics.FixedPoints.Defs
public import PaperLib.Dynamics.FixedPoints.FixedPointIndex
public import PaperLib.Dynamics.FixedPoints.KuhnSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cubical Sperner Refinement and the Euclidean Brouwer Degree

Construction of the $d$-dimensional cubical Sperner fixed-point index and Brouwer topological degree
on `Fin d → ℝ` and `EuclideanSpace ℝ (Fin d)`, the `[ProperSpace E]` bridge to Browder's axioms, and
the canonical `Dynamics.BrouwerDegreeTheory (EuclideanSpace ℝ (Fin d))` instance.

## Main declarations

- `Dynamics.dyadicPoint`, `Dynamics.dyadicCube`, `Dynamics.IsSignSeparatedOn`,
  `Dynamics.mapLabeling`, `Dynamics.cubicalIndexSum`, `Dynamics.IsCubicalIndexCover`.
- `Dynamics.piFixedPointIndex`, `Dynamics.euclideanFixedPointIndex`,
  `Dynamics.IsTopologicalDegree.isBrouwerDegree`,
  `Dynamics.instBrouwerDegreeTheoryEuclideanSpace`.
-/

@[expose] public section

namespace Dynamics

open Function Set Filter Topology

section DyadicCubesAndSignSeparation

private lemma dyadicCoord_le_iff (k : ℕ) (m n : ℤ) :
    (m : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ (n : ℝ) * (2 : ℝ)⁻¹ ^ k ↔ m ≤ n := by
  rw [mul_le_mul_iff_left₀ (by positivity), Int.cast_le]
private lemma dyadicCoord_lt_iff (k : ℕ) (m n : ℤ) :
    (m : ℝ) * (2 : ℝ)⁻¹ ^ k < (n : ℝ) * (2 : ℝ)⁻¹ ^ k ↔ m < n := by
  rw [mul_lt_mul_iff_left₀ (by positivity), Int.cast_lt]
private lemma dyadicCoord_succ_two_mul (k : ℕ) (m : ℤ) :
    ((2 * m : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) = (m : ℝ) * (2 : ℝ)⁻¹ ^ k := by
  push_cast; rw [pow_succ']; ring
private lemma dyadicCoord_ediv_two_subset (k : ℕ) (n : ℤ) {x : ℝ}
    (hx : x ∈ Icc ((n : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)) (((n + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1))) :
    x ∈ Icc (((n / 2 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k) (((n / 2 + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k) := by
  have h2 : (2 * (n / 2 + 1) : ℤ) = 2 * (n / 2) + 2 := by omega
  exact ⟨by rw [← dyadicCoord_succ_two_mul k (n / 2)]
            exact ((dyadicCoord_le_iff (k + 1) (2 * (n / 2)) n).mpr (by omega)).trans hx.1,
    by rw [← dyadicCoord_succ_two_mul k (n / 2 + 1), h2]
       exact hx.2.trans ((dyadicCoord_le_iff (k + 1) (n + 1) (2 * (n / 2) + 2)).mpr (by omega))⟩
private lemma dist_le_of_mem_dyadicIcc_aux {k : ℕ} {m : ℤ} {x y : ℝ}
    (hx : x ∈ Icc ((m : ℝ) * (2 : ℝ)⁻¹ ^ k) (((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k))
    (hy : y ∈ Icc ((m : ℝ) * (2 : ℝ)⁻¹ ^ k) (((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k)) :
    dist x y ≤ (1 / 2 : ℝ) ^ k := by
  have hsub : ((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k - (m : ℝ) * (2 : ℝ)⁻¹ ^ k = (1 / 2 : ℝ) ^ k := by
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]; push_cast; ring
  rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

variable {d : ℕ}

/-- Dyadic grid point $i \mapsto v_i 2^{-k}$ in `Fin d → ℝ` at scale $k$ and integer vertex `v`. -/
noncomputable def dyadicPoint (k : ℕ) (v : Fin d → ℤ) (i : Fin d) : ℝ := (v i : ℝ) * (2 : ℝ)⁻¹ ^ k
/-- Definitional equality for `Dynamics.dyadicPoint`. -/
theorem dyadicPoint_def (k : ℕ) (v : Fin d → ℤ) :
    dyadicPoint k v = fun i ↦ (v i : ℝ) * (2 : ℝ)⁻¹ ^ k := rfl
/-- Coordinate evaluation of `Dynamics.dyadicPoint`. -/
@[simp, grind =] theorem dyadicPoint_apply (k : ℕ) (v : Fin d → ℤ) (i : Fin d) :
    dyadicPoint k v i = (v i : ℝ) * (2 : ℝ)⁻¹ ^ k := rfl

/-- Compact $d$-dimensional dyadic cube $\prod_i [m_i 2^{-k}, (m_i + 1) 2^{-k}]$ in `Fin d → ℝ`. -/
noncomputable def dyadicCube (k : ℕ) (m : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Icc ((m i : ℝ) * (2 : ℝ)⁻¹ ^ k) (((m i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k)
/-- Definitional equality for `Dynamics.dyadicCube`. -/
theorem dyadicCube_def (k : ℕ) (m : Fin d → ℤ) : dyadicCube k m = Set.univ.pi fun i ↦
    Icc ((m i : ℝ) * (2 : ℝ)⁻¹ ^ k) (((m i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k) := rfl
/-- Coordinate-wise membership characterization for `Dynamics.dyadicCube`. -/
@[simp, grind =] theorem mem_dyadicCube_iff {k : ℕ} {m : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ dyadicCube k m ↔ ∀ i : Fin d,
      (m i : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ x i ∧ x i ≤ ((m i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
  simp only [dyadicCube, mem_univ_pi, mem_Icc]

/-- Every dyadic cube `dyadicCube k m` is compact. -/
theorem isCompact_dyadicCube (k : ℕ) (m : Fin d → ℤ) : IsCompact (dyadicCube k m) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every vertex $v$ of cube $m$ (`InCubeVertices m v`) has `dyadicPoint k v ∈ dyadicCube k m`. -/
theorem dyadicPoint_mem_dyadicCube_of_inCubeVertices (k : ℕ) {m v : Fin d → ℤ}
    (hv : InCubeVertices m v) : dyadicPoint k v ∈ dyadicCube k m := by
  rw [mem_dyadicCube_iff]; intro i; rw [dyadicPoint_apply]
  rcases (inCubeVertices_iff m v).mp hv i with h | h <;> rw [h]
  · exact ⟨le_rfl, (dyadicCoord_le_iff k (m i) (m i + 1)).mpr (by omega)⟩
  · exact ⟨(dyadicCoord_le_iff k (m i) (m i + 1)).mpr (by omega), le_rfl⟩

/-- The base grid point `dyadicPoint k m` belongs to `dyadicCube k m`. -/
theorem dyadicPoint_self_mem_dyadicCube (k : ℕ) (m : Fin d → ℤ) :
    dyadicPoint k m ∈ dyadicCube k m := dyadicPoint_mem_dyadicCube_of_inCubeVertices k
  ((inCubeVertices_iff m m).mpr fun _ ↦ Or.inl rfl)

/-- Single-step coarsening inclusion `dyadicCube (k + 1) m' ⊆ dyadicCube k (coarsenVertex m')`. -/
theorem dyadicCube_subset_coarsenVertex (k : ℕ) (m' : Fin d → ℤ) :
    dyadicCube (k + 1) m' ⊆ dyadicCube k (coarsenVertex m') :=
  fun _ hx i hi ↦ dyadicCoord_ediv_two_subset k (m' i) (hx i hi)

/-- Iterated coarsening inclusion `dyadicCube (k + r) m' ⊆ dyadicCube k (coarsenVertex^[r] m')`. -/
theorem dyadicCube_subset_iterate_coarsenVertex (k r : ℕ) (m' : Fin d → ℤ) :
    dyadicCube (k + r) m' ⊆ dyadicCube k (coarsenVertex^[r] m') := by
  induction r generalizing k m' with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', show k + (r + 1) = (k + 1) + r by omega]
    exact (ih (k + 1) m').trans (dyadicCube_subset_coarsenVertex k _)

/-- Any two points $x, y$ in `dyadicCube k m` have sup-distance at most $(1 / 2)^k$. -/
theorem dist_le_of_mem_dyadicCube {k : ℕ} {m : Fin d → ℤ} {x y : Fin d → ℝ}
    (hx : x ∈ dyadicCube k m) (hy : y ∈ dyadicCube k m) : dist x y ≤ (1 / 2 : ℝ) ^ k :=
  (dist_pi_le_iff (by positivity)).mpr fun i ↦
    dist_le_of_mem_dyadicIcc_aux (hx i trivial) (hy i trivial)

/-- Any two neighboring cubes `m₂ ∈ cubeNeighborhood m₁` share a common cube vertex. -/
theorem exists_inCubeVertices_of_mem_cubeNeighborhood {m₁ m₂ : Fin d → ℤ}
    (h : m₂ ∈ cubeNeighborhood m₁) :
    ∃ v : Fin d → ℤ, InCubeVertices m₁ v ∧ InCubeVertices m₂ v := by
  rw [mem_cubeNeighborhood_iff] at h
  refine ⟨fun i ↦ max (m₁ i) (m₂ i), (inCubeVertices_iff m₁ _).mpr fun i ↦ ?_,
    (inCubeVertices_iff m₂ _).mpr fun i ↦ ?_⟩ <;> (have := h i; omega)

/-- Sign-separation of `f` on `S`: some coordinate of $x - f(x)$ is $\le 0$ or $> 0$ on `S`. -/
def IsSignSeparatedOn (f : (Fin d → ℝ) → (Fin d → ℝ)) (S : Set (Fin d → ℝ)) : Prop :=
  ∃ i₀ : Fin d, (∀ x ∈ S, x i₀ - f x i₀ ≤ 0) ∨ (∀ x ∈ S, 0 < x i₀ - f x i₀)
/-- Definitional equality for `Dynamics.IsSignSeparatedOn`. -/
theorem isSignSeparatedOn_def (f : (Fin d → ℝ) → (Fin d → ℝ)) (S : Set (Fin d → ℝ)) :
    IsSignSeparatedOn f S =
      (∃ i₀ : Fin d, (∀ x ∈ S, x i₀ - f x i₀ ≤ 0) ∨ (∀ x ∈ S, 0 < x i₀ - f x i₀)) := rfl
/-- Characterization of `Dynamics.IsSignSeparatedOn`. -/
@[simp, grind =] theorem isSignSeparatedOn_iff {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {S : Set (Fin d → ℝ)} : IsSignSeparatedOn f S ↔
      ∃ i₀ : Fin d, (∀ x ∈ S, x i₀ - f x i₀ ≤ 0) ∨ (∀ x ∈ S, 0 < x i₀ - f x i₀) := Iff.rfl

/-- Subset monotonicity of `Dynamics.IsSignSeparatedOn`. -/
theorem IsSignSeparatedOn.mono {f : (Fin d → ℝ) → (Fin d → ℝ)} {S₁ S₂ : Set (Fin d → ℝ)}
    (h : IsSignSeparatedOn f S₂) (hsub : S₁ ⊆ S₂) : IsSignSeparatedOn f S₁ := let ⟨i₀, hor⟩ := h
  ⟨i₀, hor.imp (fun hle x hx ↦ hle x (hsub hx)) (fun hgt x hx ↦ hgt x (hsub hx))⟩

/-- Sperner vertex labeling induced by `f : (Fin d → ℝ) → (Fin d → ℝ)` at dyadic scale $k$. -/
noncomputable def mapLabeling (f : (Fin d → ℝ) → (Fin d → ℝ)) (k : ℕ) (v : Fin d → ℤ) :
    Fin d → ℤ := spernerVec (dyadicPoint k v - f (dyadicPoint k v))
/-- Definitional equality for `Dynamics.mapLabeling`. -/
theorem mapLabeling_def (f : (Fin d → ℝ) → (Fin d → ℝ)) (k : ℕ) :
    mapLabeling f k = fun v ↦ spernerVec (dyadicPoint k v - f (dyadicPoint k v)) := rfl
/-- Pointwise evaluation of `Dynamics.mapLabeling`. -/
@[simp, grind =] theorem mapLabeling_apply (f : (Fin d → ℝ) → (Fin d → ℝ)) (k : ℕ)
    (v : Fin d → ℤ) : mapLabeling f k v = spernerVec (dyadicPoint k v - f (dyadicPoint k v)) := rfl

/-- Cubical fixed-point index sum of $f$ at scale $k$ over a finite set of cubes $M$. -/
noncomputable def cubicalIndexSum (f : (Fin d → ℝ) → (Fin d → ℝ)) (k : ℕ)
    (M : Finset (Fin d → ℤ)) : ℤ := ∑ m ∈ M, cubeIndex (mapLabeling f k) m
/-- Definitional equality for `Dynamics.cubicalIndexSum`. -/
@[grind =] theorem cubicalIndexSum_def (f : (Fin d → ℝ) → (Fin d → ℝ)) (k : ℕ)
    (M : Finset (Fin d → ℤ)) : cubicalIndexSum f k M = ∑ m ∈ M, cubeIndex (mapLabeling f k) m := rfl
/-- The cubical fixed-point index sum over the empty set of cubes is zero. -/
@[simp, grind =] theorem cubicalIndexSum_empty (f : (Fin d → ℝ) → (Fin d → ℝ)) (k : ℕ) :
    cubicalIndexSum f k ∅ = 0 := by simp [cubicalIndexSum_def]

/-- If $f$ is sign-separated on `dyadicCube k m`, then `cubeIndex (mapLabeling f k) m = 0`. -/
theorem cubeIndex_mapLabeling_eq_zero_of_isSignSeparatedOn {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {k : ℕ} {m : Fin d → ℤ} (h : IsSignSeparatedOn f (dyadicCube k m)) :
    cubeIndex (mapLabeling f k) m = 0 :=
  let ⟨i₀, hor⟩ := h
  cubeIndex_eq_zero_of_spernerVec_const_sign (fun v ↦ dyadicPoint k v - f (dyadicPoint k v)) i₀
    (fun _ _ ↦ rfl) (hor.imp
      (fun hle _ hv ↦ hle _ (dyadicPoint_mem_dyadicCube_of_inCubeVertices k hv))
      (fun hgt _ hv ↦ hgt _ (dyadicPoint_mem_dyadicCube_of_inCubeVertices k hv)))

/-- Scale refinement invariance of `cubicalIndexSum` under sign-separated boundary cubes. -/
theorem cubicalIndexSum_cubicalRefine {f : (Fin d → ℝ) → (Fin d → ℝ)} {k : ℕ}
    {M : Finset (Fin d → ℤ)} (hbdry : ∀ m ∈ M, (∃ m' ∈ cubeNeighborhood m, m' ∉ M) →
      IsSignSeparatedOn f (dyadicCube k m)) :
    cubicalIndexSum f (k + 1) (cubicalRefine M) = cubicalIndexSum f k M := by
  classical
  rw [cubicalIndexSum_def, cubicalIndexSum_def,
    ← sum_cubicalRefine_cubeIndex_comp_coarsenVertex (mapLabeling f k) M]
  symm; refine sum_cubeIndex_eq_of_boundary_zero fun m' hm' ⟨m'', hm'', hnot⟩ ↦ ?_
  rcases hbdry (coarsenVertex m') (mem_cubicalRefine_iff.mp hm')
    ⟨coarsenVertex m'', mem_cubeNeighborhood_coarsenVertex hm'', by rwa [← mem_cubicalRefine_iff]⟩
    with ⟨i₀, hor⟩
  let pt : (Fin d → ℤ) → (Fin d → ℝ) := fun v' ↦
    if ∃ n' ∉ cubicalRefine M, InCubeVertices n' v' then dyadicPoint k (coarsenVertex v')
    else dyadicPoint (k + 1) v'
  have hpt (v' : Fin d → ℤ) (hv' : InCubeVertices m' v') :
      pt v' ∈ dyadicCube k (coarsenVertex m') := by
    dsimp [pt]; split_ifs
    · exact dyadicPoint_mem_dyadicCube_of_inCubeVertices k (inCubeVertices_coarsenVertex hv')
    · exact dyadicCube_subset_coarsenVertex k m'
        (dyadicPoint_mem_dyadicCube_of_inCubeVertices (k + 1) hv')
  have hhyb : ∀ v', InCubeVertices m' v' →
      hybridLabeling (cubicalRefine M) (mapLabeling f k ∘ coarsenVertex)
        (mapLabeling f (k + 1)) v' = spernerVec (pt v' - f (pt v')) := by
    intro _ _; rw [hybridLabeling_def]; dsimp [pt, Function.comp, mapLabeling]; split_ifs <;> rfl
  exact ⟨cubeIndex_eq_zero_of_spernerVec_const_sign (fun v' ↦ pt v' - f (pt v')) i₀ hhyb
      (hor.imp (fun hle _ hv' ↦ hle _ (hpt _ hv')) (fun hgt _ hv' ↦ hgt _ (hpt _ hv'))),
    cubeIndex_mapLabeling_eq_zero_of_isSignSeparatedOn
      (IsSignSeparatedOn.mono ⟨i₀, hor⟩ (dyadicCube_subset_coarsenVertex k m'))⟩

/-- Cubical index cover $(k, M)$ for $(f, U)$: cubes lie in $U$, boundary cubes are sign-separated,
and exterior cubes miss `fixedPoints f ∩ U`. -/
def IsCubicalIndexCover (f : (Fin d → ℝ) → (Fin d → ℝ)) (U : Set (Fin d → ℝ))
    (k : ℕ) (M : Finset (Fin d → ℤ)) : Prop :=
  (∀ m ∈ M, dyadicCube k m ⊆ U) ∧
    (∀ m ∈ M, (∃ m' ∈ cubeNeighborhood m, m' ∉ M) → IsSignSeparatedOn f (dyadicCube k m)) ∧
    (∀ m ∉ M, Disjoint (dyadicCube k m) (fixedPoints f ∩ U))
/-- Definitional equality for `Dynamics.IsCubicalIndexCover`. -/
theorem isCubicalIndexCover_def (f : (Fin d → ℝ) → (Fin d → ℝ)) (U : Set (Fin d → ℝ))
    (k : ℕ) (M : Finset (Fin d → ℤ)) : IsCubicalIndexCover f U k M =
      ((∀ m ∈ M, dyadicCube k m ⊆ U) ∧
        (∀ m ∈ M, (∃ m' ∈ cubeNeighborhood m, m' ∉ M) → IsSignSeparatedOn f (dyadicCube k m)) ∧
        (∀ m ∉ M, Disjoint (dyadicCube k m) (fixedPoints f ∩ U))) := rfl
/-- Characterization of `Dynamics.IsCubicalIndexCover`. -/
@[simp, grind =] theorem isCubicalIndexCover_iff {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : Set (Fin d → ℝ)} {k : ℕ} {M : Finset (Fin d → ℤ)} :
    IsCubicalIndexCover f U k M ↔ (∀ m ∈ M, dyadicCube k m ⊆ U) ∧
      (∀ m ∈ M, (∃ m' ∈ cubeNeighborhood m, m' ∉ M) → IsSignSeparatedOn f (dyadicCube k m)) ∧
      (∀ m ∉ M, Disjoint (dyadicCube k m) (fixedPoints f ∩ U)) := Iff.rfl

/-- Dyadic refinement `cubicalRefine` preserves `IsCubicalIndexCover`. -/
theorem IsCubicalIndexCover.refine {f : (Fin d → ℝ) → (Fin d → ℝ)} {U : Set (Fin d → ℝ)}
    {k : ℕ} {M : Finset (Fin d → ℤ)} (h : IsCubicalIndexCover f U k M) :
    IsCubicalIndexCover f U (k + 1) (cubicalRefine M) :=
  ⟨fun m' hm' ↦ (dyadicCube_subset_coarsenVertex k m').trans (h.1 _ (mem_cubicalRefine_iff.mp hm')),
    fun m' hm' ⟨m'', hm'', hnot⟩ ↦ (h.2.1 (coarsenVertex m') (mem_cubicalRefine_iff.mp hm')
      ⟨coarsenVertex m'', mem_cubeNeighborhood_coarsenVertex hm'',
        by rwa [← mem_cubicalRefine_iff]⟩).mono (dyadicCube_subset_coarsenVertex k m'),
    fun m' hm' ↦ (h.2.2 _ (by rwa [mem_cubicalRefine_iff] at hm')).mono_left
      (dyadicCube_subset_coarsenVertex k m')⟩

/-- Iterated dyadic refinement `cubicalRefine^[r]` preserves `IsCubicalIndexCover`. -/
theorem IsCubicalIndexCover.iterate_refine {f : (Fin d → ℝ) → (Fin d → ℝ)} {U : Set (Fin d → ℝ)}
    {k : ℕ} {M : Finset (Fin d → ℤ)} (h : IsCubicalIndexCover f U k M) (r : ℕ) :
    IsCubicalIndexCover f U (k + r) (cubicalRefine^[r] M) := by
  induction r generalizing k M with
  | zero => simpa using h
  | succ r ih =>
    rw [Function.iterate_succ_apply, show k + (r + 1) = (k + 1) + r by omega]; exact ih h.refine

/-- Iterated refinement `cubicalRefine^[r]` of a cubical index cover preserves `cubicalIndexSum`. -/
theorem IsCubicalIndexCover.cubicalIndexSum_iterate_refine {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : Set (Fin d → ℝ)} {k : ℕ} {M : Finset (Fin d → ℤ)} (h : IsCubicalIndexCover f U k M)
    (r : ℕ) : cubicalIndexSum f (k + r) (cubicalRefine^[r] M) = cubicalIndexSum f k M := by
  induction r generalizing k M with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, show k + (r + 1) = (k + 1) + r by omega]
    exact (ih h.refine).trans (cubicalIndexSum_cubicalRefine h.2.1)

/-- Cubical index covers on disjoint open domains `U₁, U₂` at the same scale `k` are disjoint. -/
theorem IsCubicalIndexCover.disjoint_of_disjoint {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {U₁ U₂ : Set (Fin d → ℝ)} {k : ℕ} {M₁ M₂ : Finset (Fin d → ℤ)} (hdisj : Disjoint U₁ U₂)
    (h₁ : IsCubicalIndexCover f U₁ k M₁) (h₂ : IsCubicalIndexCover f U₂ k M₂) : Disjoint M₁ M₂ :=
  Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ hdisj.le_bot
    ⟨h₁.1 m hm₁ (dyadicPoint_self_mem_dyadicCube k m),
      h₂.1 m hm₂ (dyadicPoint_self_mem_dyadicCube k m)⟩

/-- Union of cubical index covers at scale `k` across subdomains covering `fixedPoints f ∩ U`. -/
theorem IsCubicalIndexCover.union_of_disjoint {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {U U₁ U₂ : Set (Fin d → ℝ)} {k : ℕ} {M₁ M₂ : Finset (Fin d → ℤ)} (hsub₁ : U₁ ⊆ U)
    (hsub₂ : U₂ ⊆ U) (hfix : fixedPoints f ∩ U ⊆ U₁ ∪ U₂) (h₁ : IsCubicalIndexCover f U₁ k M₁)
    (h₂ : IsCubicalIndexCover f U₂ k M₂) : IsCubicalIndexCover f U k (M₁ ∪ M₂) :=
  ⟨fun m hm ↦ (Finset.mem_union.mp hm).elim (fun hm₁ ↦ (h₁.1 m hm₁).trans hsub₁)
      (fun hm₂ ↦ (h₂.1 m hm₂).trans hsub₂),
    fun m hm ⟨m', hnbhd, hm'_not⟩ ↦ (Finset.mem_union.mp hm).elim
      (fun hm₁ ↦ h₁.2.1 m hm₁ ⟨m', hnbhd, fun h ↦ hm'_not (Finset.mem_union_left _ h)⟩)
      (fun hm₂ ↦ h₂.2.1 m hm₂ ⟨m', hnbhd, fun h ↦ hm'_not (Finset.mem_union_right _ h)⟩),
    fun m hm_not ↦ Set.disjoint_left.mpr fun _ hxm hxU ↦ (hfix hxU).elim
      (fun hx₁ ↦ Set.disjoint_left.mp (h₁.2.2 m fun h ↦ hm_not (Finset.mem_union_left _ h))
        hxm ⟨hxU.1, hx₁⟩)
      (fun hx₂ ↦ Set.disjoint_left.mp (h₂.2.2 m fun h ↦ hm_not (Finset.mem_union_right _ h))
        hxm ⟨hxU.1, hx₂⟩)⟩

end DyadicCubesAndSignSeparation

section CoverInvarianceAndExistence
variable {d : ℕ}
/-- Uniform sign-separation modulus for a continuous homotopy fixed-point-free on `[0, 1] × C`. -/
theorem exists_delta_sign_separated_homotopy {H : ℝ × (Fin d → ℝ) → (Fin d → ℝ)}
    {C : Set (Fin d → ℝ)} (hC : IsCompact C) (hH : ContinuousOn H (Icc 0 1 ×ˢ C))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, H (t, x) ≠ x) :
    ∃ δ > 0, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ z ∈ C, ∃ i₀ : Fin d,
      (∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < δ → ∀ y ∈ C, dist y z < δ → y i₀ - H (t, y) i₀ ≤ 0) ∨
      (∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < δ → ∀ y ∈ C, dist y z < δ → 0 < y i₀ - H (t, y) i₀) := by
  let K : Set (ℝ × (Fin d → ℝ)) := Icc 0 1 ×ˢ C
  by_cases hK : K.Nonempty
  · let g : ℝ × (Fin d → ℝ) → Fin d → ℝ := fun q ↦ q.2 - H q
    have hg : ContinuousOn g K := continuousOn_snd.sub hH
    obtain ⟨p₀, hp₀, hmin⟩ :=
      (isCompact_Icc.prod hC).exists_isMinOn hK (continuous_norm.comp_continuousOn hg)
    have hpos : 0 < ‖g p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne p₀.1 hp₀.1 p₀.2 hp₀.2).symm)
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod hC).uniformContinuousOn_of_continuous hg) ‖g p₀‖ hpos
    refine ⟨δ, hδ, fun t₀ ht₀ z hz ↦ ?_⟩
    have hex : ∃ i₀ : Fin d, ‖g p₀‖ ≤ |g (t₀, z) i₀| := by
      by_contra hlt; push Not at hlt
      exact ((pi_norm_lt_iff hpos).mpr fun i ↦ by simpa [Real.norm_eq_abs] using hlt i).not_ge
        (isMinOn_iff.mp hmin (t₀, z) ⟨ht₀, hz⟩)
    obtain ⟨i₀, hi₀⟩ := hex
    have hdiff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htd : |t - t₀| < δ) {y : Fin d → ℝ} (hy : y ∈ C)
        (hyd : dist y z < δ) : |g (t, y) i₀ - g (t₀, z) i₀| < |g (t₀, z) i₀| :=
      ((Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist (g (t, y)) (g (t₀, z)) i₀)).trans_lt
        ((huc (t, y) ⟨ht, hy⟩ (t₀, z) ⟨ht₀, hz⟩ (max_lt htd hyd)).trans_le hi₀)
    have hne₀ : g (t₀, z) i₀ ≠ 0 :=
      fun h0 ↦ hpos.ne' (norm_le_zero_iff.mp (by simpa [h0] using hi₀))
    refine ⟨i₀, (lt_or_gt_of_ne hne₀).imp (fun hneg t ht htd y hy hyd ↦ ?_)
      (fun hpos₀ t ht htd y hy hyd ↦ ?_)⟩
    · have h := hdiff ht htd hy hyd; rw [abs_of_neg hneg] at h
      dsimp [g] at h; linarith [(abs_lt.mp h).2]
    · have h := hdiff ht htd hy hyd; rw [abs_of_pos hpos₀] at h
      dsimp [g] at h; linarith [(abs_lt.mp h).1]
  · exact ⟨1, zero_lt_one, fun t₀ ht₀ z hz ↦ (hK ⟨(t₀, z), ht₀, hz⟩).elim⟩

/-- Fine-scale sign-separation on compact `C` disjoint from `fixedPoints f`. -/
theorem exists_scale_isSignSeparatedOn_of_isCompact_disjoint {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {C : Set (Fin d → ℝ)} (hC : IsCompact C) (hf : ContinuousOn f C)
    (hdisj : Disjoint C (fixedPoints f)) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ m : Fin d → ℤ,
      dyadicCube k m ⊆ C → IsSignSeparatedOn f (dyadicCube k m) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_delta_sign_separated_homotopy hC
    (hf.comp continuousOn_snd fun _ hp ↦ hp.2) fun _ _ _ hx ↦ Set.disjoint_left.mp hdisj hx
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k₀, fun k hk m hsub ↦ ?_⟩
  obtain ⟨i₀, hor⟩ := hsep 0 (left_mem_Icc.mpr zero_le_one) (dyadicPoint k m)
    (hsub (dyadicPoint_self_mem_dyadicCube k m))
  have hd {y : Fin d → ℝ} (hy : y ∈ dyadicCube k m) : dist y (dyadicPoint k m) < δ :=
    (dist_le_of_mem_dyadicCube hy (dyadicPoint_self_mem_dyadicCube k m)).trans_lt
      ((pow_le_pow_of_le_one (by positivity) (by norm_num) hk).trans_lt hk₀)
  exact ⟨i₀, hor.imp
    (fun hle y hy ↦ hle 0 (left_mem_Icc.mpr zero_le_one) (by simpa using hδ) y (hsub hy) (hd hy))
    (fun hgt y hy ↦ hgt 0 (left_mem_Icc.mpr zero_le_one) (by simpa using hδ) y (hsub hy) (hd hy))⟩

private lemma cubicalIndexSum_eq_of_isCubicalIndexCover_same {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : Set (Fin d → ℝ)} (hf : ContinuousOn f U) {k : ℕ} {A₁ A₂ : Finset (Fin d → ℤ)}
    (hA₁ : IsCubicalIndexCover f U k A₁) (hA₂ : IsCubicalIndexCover f U k A₂) :
    cubicalIndexSum f k A₁ = cubicalIndexSum f k A₂ := by
  classical
  let D := (A₁ \ A₂) ∪ (A₂ \ A₁); let C : Set (Fin d → ℝ) := ⋃ m ∈ D, dyadicCube k m
  have hC_sub : C ⊆ U := iUnion₂_subset fun m hm ↦ (Finset.mem_union.mp hm).elim
    (fun hm₁ ↦ hA₁.1 m (Finset.mem_sdiff.mp hm₁).1) (fun hm₂ ↦ hA₂.1 m (Finset.mem_sdiff.mp hm₂).1)
  have hC_disj : Disjoint C (fixedPoints f) := Set.disjoint_left.mpr fun x hx hfix ↦ by
    rcases mem_iUnion₂.mp hx with ⟨m, hm, hxm⟩
    exact (Finset.mem_union.mp hm).elim
      (fun hm₁ ↦ Set.disjoint_left.mp (hA₂.2.2 m (Finset.mem_sdiff.mp hm₁).2) hxm ⟨hfix, hC_sub hx⟩)
      (fun hm₂ ↦ Set.disjoint_left.mp (hA₁.2.2 m (Finset.mem_sdiff.mp hm₂).2) hxm ⟨hfix, hC_sub hx⟩)
  obtain ⟨r, hk_sep⟩ := exists_scale_isSignSeparatedOn_of_isCompact_disjoint
    (D.finite_toSet.isCompact_biUnion fun m _ ↦ isCompact_dyadicCube k m) (hf.mono hC_sub) hC_disj
  rw [← hA₁.cubicalIndexSum_iterate_refine r, ← hA₂.cubicalIndexSum_iterate_refine r]
  have hzero {E₁ E₂ : Finset (Fin d → ℤ)} (hD_sub : E₁ \ E₂ ⊆ D) :
      ∀ m' ∈ cubicalRefine^[r] E₁, m' ∉ cubicalRefine^[r] E₁ ∩ cubicalRefine^[r] E₂ →
        cubeIndex (mapLabeling f (k + r)) m' = 0 := fun m' hm₁ hm₁₂ ↦ by
    have hm₂ : coarsenVertex^[r] m' ∉ E₂ := fun h ↦
      hm₁₂ (Finset.mem_inter.mpr ⟨hm₁, (mem_iterate_cubicalRefine_iff E₂ r m').mpr h⟩)
    have hD := hD_sub (Finset.mem_sdiff.mpr ⟨(mem_iterate_cubicalRefine_iff E₁ r m').mp hm₁, hm₂⟩)
    exact cubeIndex_mapLabeling_eq_zero_of_isSignSeparatedOn (hk_sep (k + r) (by omega) m'
      ((dyadicCube_subset_iterate_coarsenVertex k r m').trans (subset_biUnion_of_mem hD)))
  rw [cubicalIndexSum_def, cubicalIndexSum_def,
    ← Finset.sum_subset Finset.inter_subset_left (hzero Finset.subset_union_left),
    ← Finset.sum_subset Finset.inter_subset_right
      (fun m' hm₂ hm₁₂ ↦ hzero Finset.subset_union_right m' hm₂ (by rwa [Finset.inter_comm]))]

/-- Any two cubical index covers $(k_1, M_1)$ and $(k_2, M_2)$ of $(f, U)$ yield the same
`cubicalIndexSum`. -/
theorem cubicalIndexSum_eq_of_isCubicalIndexCover {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : Set (Fin d → ℝ)} (hf : ContinuousOn f U) {k₁ k₂ : ℕ} {M₁ M₂ : Finset (Fin d → ℤ)}
    (h₁ : IsCubicalIndexCover f U k₁ M₁) (h₂ : IsCubicalIndexCover f U k₂ M₂) :
    cubicalIndexSum f k₁ M₁ = cubicalIndexSum f k₂ M₂ := by
  have hA₂ : IsCubicalIndexCover f U (k₁ + k₂) (cubicalRefine^[k₁] M₂) :=
    add_comm k₂ k₁ ▸ h₂.iterate_refine k₁
  have hsum₂ : cubicalIndexSum f (k₁ + k₂) (cubicalRefine^[k₁] M₂) = cubicalIndexSum f k₂ M₂ :=
    add_comm k₂ k₁ ▸ h₂.cubicalIndexSum_iterate_refine k₁
  rw [← h₁.cubicalIndexSum_iterate_refine k₂, ← hsum₂]
  exact cubicalIndexSum_eq_of_isCubicalIndexCover_same hf (h₁.iterate_refine k₂) hA₂

private lemma mem_cubeNeighborhood_iterate_coarsenVertex {m₁ m₂ : Fin d → ℤ}
    (h : m₁ ∈ cubeNeighborhood m₂) (r : ℕ) :
    coarsenVertex^[r] m₁ ∈ cubeNeighborhood (coarsenVertex^[r] m₂) := by
  induction r generalizing m₁ m₂ with
  | zero => simpa using h
  | succ r ih =>
    simpa only [Function.iterate_succ_apply] using ih (mem_cubeNeighborhood_coarsenVertex h)
private def cubicalBox (d k N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(((N : ℤ) + 1) * 2 ^ k)) (((N : ℤ) + 1) * 2 ^ k)
private lemma mem_cubicalBox_of_norm_le {k N : ℕ} {m : Fin d → ℤ} {x : Fin d → ℝ}
    (hx : ‖x‖ ≤ N) (hm : x ∈ dyadicCube k m) : m ∈ cubicalBox d k N := by
  simp only [cubicalBox, Fintype.mem_piFinset, Finset.mem_Icc]; intro i
  obtain ⟨hx1, hx2⟩ :=
    abs_le.mp ((Real.norm_eq_abs (x i)).symm.trans_le ((norm_le_pi_norm x i).trans hx))
  obtain ⟨hlo_i, hhi_i⟩ := (mem_dyadicCube_iff.mp hm) i
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hc (z : ℤ) : (z : ℝ) * (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = z := by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]
  have hm1 : (m i : ℝ) ≤ x i * (2 : ℝ) ^ k := by
    have h := mul_le_mul_of_nonneg_right hlo_i (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    rwa [hc] at h
  have hm2 : x i * (2 : ℝ) ^ k ≤ (m i : ℝ) + 1 := by
    have h := mul_le_mul_of_nonneg_right hhi_i (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    rw [hc] at h; exact_mod_cast h
  exact ⟨(Int.cast_le (R := ℝ)).mp (by push_cast; nlinarith),
    (Int.cast_le (R := ℝ)).mp (by push_cast; nlinarith)⟩
private noncomputable def cubicalActiveCubes (K : Set (Fin d → ℝ)) (k N : ℕ) : Finset (Fin d → ℤ) :=
  by classical exact (cubicalBox d k N).filter fun m ↦ (K ∩ dyadicCube k m).Nonempty
private lemma mem_cubicalActiveCubes_iff {K : Set (Fin d → ℝ)} {k N : ℕ}
    (hK : ∀ x ∈ K, ‖x‖ ≤ N) (m : Fin d → ℤ) :
    m ∈ cubicalActiveCubes K k N ↔ (K ∩ dyadicCube k m).Nonempty := by
  classical rw [cubicalActiveCubes, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun ⟨x, hxK, hxm⟩ ↦ ⟨mem_cubicalBox_of_norm_le (hK x hxK) hxm, x, hxK, hxm⟩⟩
private lemma dist_le_two_mul_of_mem_cubeNeighborhood {k : ℕ} {m m' : Fin d → ℤ}
    {x y : Fin d → ℝ} (hm : m ∈ cubeNeighborhood m')
    (hx : x ∈ dyadicCube k m') (hy : y ∈ dyadicCube k m) : dist x y ≤ 2 * (1 / 2 : ℝ) ^ k := by
  obtain ⟨n, hnm', hnm⟩ := exists_inCubeVertices_of_mem_cubeNeighborhood hm
  have hd₁ := dist_le_of_mem_dyadicCube hx (dyadicPoint_mem_dyadicCube_of_inCubeVertices k hnm')
  have hd₂ := dist_le_of_mem_dyadicCube (dyadicPoint_mem_dyadicCube_of_inCubeVertices k hnm) hy
  linarith [dist_triangle x (dyadicPoint k n) y]

/-- Norm bound and active-neighbor scale for compact $K \subseteq U$ with $U$ open. -/
theorem exists_cubicalScale_and_bound {K U : Set (Fin d → ℝ)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ k N : ℕ, (∀ x ∈ K, ‖x‖ ≤ N) ∧ ∀ m m' : Fin d → ℤ,
      (K ∩ dyadicCube k m').Nonempty → m ∈ cubeNeighborhood m' → dyadicCube k m ⊆ U := by
  obtain ⟨δ, hδ, hth⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0; obtain ⟨N, hN⟩ := exists_nat_ge R
  refine ⟨k, N, fun x hx ↦ (by simpa [Metric.mem_closedBall] using hR hx : ‖x‖ ≤ R).trans hN,
    fun m m' ⟨x, hxK, hxm'⟩ hm y hym ↦ hth (Metric.mem_thickening_iff.mpr ⟨x, hxK, ?_⟩)⟩
  have hd := dist_le_two_mul_of_mem_cubeNeighborhood hm hxm' hym; rw [dist_comm]; linarith

private lemma cubicalIndexSum_eq_of_homotopy_step {H : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    {C : Set (Fin d → ℝ)} {k : ℕ} {M : Finset (Fin d → ℤ)} {δ : ℝ} (hδ : 0 < δ)
    (hk : (1 / 2 : ℝ) ^ k < δ)
    (hsep : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ z ∈ C, ∃ i₀ : Fin d,
      (∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < δ → ∀ y ∈ C, dist y z < δ → y i₀ - H t y i₀ ≤ 0) ∨
      (∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < δ → ∀ y ∈ C, dist y z < δ → 0 < y i₀ - H t y i₀))
    (hbdry : ∀ m ∈ M, (∃ m' ∈ cubeNeighborhood m, m' ∉ M) → dyadicCube k m ⊆ C)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (hdist : |t₁ - t₀| < δ) :
    cubicalIndexSum (H t₀) k M = cubicalIndexSum (H t₁) k M := by
  classical
  rw [cubicalIndexSum_def, cubicalIndexSum_def]
  refine sum_cubeIndex_eq_of_boundary_zero fun m hm hnbhd ↦ ?_
  have hmd {y : Fin d → ℝ} (hy : y ∈ dyadicCube k m) : y ∈ C ∧ dist y (dyadicPoint k m) < δ :=
    ⟨hbdry m hm hnbhd hy,
      (dist_le_of_mem_dyadicCube hy (dyadicPoint_self_mem_dyadicCube k m)).trans_lt hk⟩
  have hv {v : Fin d → ℤ} (hv : InCubeVertices m v) :=
    hmd (dyadicPoint_mem_dyadicCube_of_inCubeVertices k hv)
  let τ : (Fin d → ℤ) → ℝ := fun v ↦ if ∃ m' ∉ M, InCubeVertices m' v then t₀ else t₁
  have hτ (v : Fin d → ℤ) : τ v ∈ Icc (0 : ℝ) 1 ∧ |τ v - t₀| < δ := by
    dsimp [τ]; split_ifs; exacts [⟨ht₀, by simpa using hδ⟩, ⟨ht₁, hdist⟩]
  have hhyb : ∀ v, InCubeVertices m v →
      hybridLabeling M (mapLabeling (H t₀) k) (mapLabeling (H t₁) k) v =
        spernerVec (dyadicPoint k v - H (τ v) (dyadicPoint k v)) := by
    intro _ _; rw [hybridLabeling_def]; dsimp [τ, mapLabeling]; split_ifs <;> rfl
  obtain ⟨i₀, hor⟩ := hsep t₀ ht₀ (dyadicPoint k m) (hmd (dyadicPoint_self_mem_dyadicCube k m)).1
  exact ⟨cubeIndex_eq_zero_of_spernerVec_const_sign _ i₀ hhyb (hor.imp
      (fun hle v hvv ↦ hle (τ v) (hτ v).1 (hτ v).2 _ (hv hvv).1 (hv hvv).2)
      (fun hgt v hvv ↦ hgt (τ v) (hτ v).1 (hτ v).2 _ (hv hvv).1 (hv hvv).2)),
    cubeIndex_mapLabeling_eq_zero_of_isSignSeparatedOn ⟨i₀, hor.imp
      (fun hle y hy ↦ hle t₁ ht₁ hdist y (hmd hy).1 (hmd hy).2)
      (fun hgt y hy ↦ hgt t₁ ht₁ hdist y (hmd hy).1 (hmd hy).2)⟩⟩
private lemma exists_uniform_isCubicalIndexCover {H : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    {U : Set (Fin d → ℝ)} (hH : IsIterateAdmissibleHomotopy 1 H U) :
    ∃ (k : ℕ) (M : Finset (Fin d → ℤ)) (δ : ℝ), 0 < δ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsCubicalIndexCover (H t) U k M) ∧
      (∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1, |t₁ - t₀| < δ →
        cubicalIndexSum (H t₀) k M = cubicalIndexSum (H t₁) k M) := by
  let K := Prod.snd '' homotopyIterateFixedLocus 1 H U
  obtain ⟨k₀, N, hN, hsub⟩ := exists_cubicalScale_and_bound
    (hH.isCompact.image continuous_snd) hH.isOpen (by rintro x ⟨p, hp, rfl⟩; exact (hH.subset hp).2)
  let M₀ := cubicalActiveCubes K k₀ N
  let NB := M₀.biUnion cubeNeighborhood; let EB := NB \ M₀
  let C : Set (Fin d → ℝ) := ⋃ m₀ ∈ EB, dyadicCube k₀ m₀
  have hC_sub : C ⊆ U := iUnion₂_subset fun m₀ hm₀ ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hm₀).1 with ⟨m', hm', hnb⟩
    exact hsub m₀ m' ((mem_cubicalActiveCubes_iff hN m').mp hm') hnb
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, H t x ≠ x := fun t ht x hx hfix ↦ by
    rcases mem_iUnion₂.mp hx with ⟨m₀, hm₀, hxm₀⟩
    exact (Finset.mem_sdiff.mp hm₀).2 ((mem_cubicalActiveCubes_iff hN m₀).mpr
      ⟨x, ⟨(t, x), (mem_homotopyIterateFixedLocus 1 H U (t, x)).mpr
        ⟨ht, subset_closure (hC_sub hx), hfix⟩, rfl⟩, hxm₀⟩)
  obtain ⟨δ, hδ, hsep⟩ := exists_delta_sign_separated_homotopy
    (EB.finite_toSet.isCompact_biUnion fun m₀ _ ↦ isCompact_dyadicCube k₀ m₀)
    ((hH.continuousOn.mono (prod_mono_right (hC_sub.trans subset_closure))).congr fun _ _ ↦ rfl) hne
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have hr' : (1 / 2 : ℝ) ^ (k₀ + r) < δ :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left r k₀)).trans_lt hr
  have hbdry : ∀ m ∈ cubicalRefine^[r] NB,
      (∃ m' ∈ cubeNeighborhood m, m' ∉ cubicalRefine^[r] NB) → dyadicCube (k₀ + r) m ⊆ C := by
    rintro m hm ⟨m', hm'_nb, hm'_not⟩
    have hmEB : coarsenVertex^[r] m ∈ EB := Finset.mem_sdiff.mpr
      ⟨(mem_iterate_cubicalRefine_iff NB r m).mp hm, fun hm₀ ↦ hm'_not <|
        (mem_iterate_cubicalRefine_iff NB r m').mpr <| Finset.mem_biUnion.mpr
          ⟨coarsenVertex^[r] m, hm₀, mem_cubeNeighborhood_iterate_coarsenVertex hm'_nb r⟩⟩
    exact (dyadicCube_subset_iterate_coarsenVertex k₀ r m).trans (subset_biUnion_of_mem hmEB)
  refine ⟨k₀ + r, cubicalRefine^[r] NB, δ, hδ, fun t ht ↦ ⟨fun m hm ↦ ?_, fun m hm hnb ↦ ?_,
    fun m hm_not ↦ Set.disjoint_left.mpr fun x hxm ⟨hx_fix, hxU⟩ ↦ ?_⟩,
    fun t₀ ht₀ t₁ ht₁ hdist ↦ cubicalIndexSum_eq_of_homotopy_step hδ hr' hsep hbdry ht₀ ht₁ hdist⟩
  · rcases Finset.mem_biUnion.mp ((mem_iterate_cubicalRefine_iff NB r m).mp hm) with ⟨m', hm', hnb⟩
    exact (dyadicCube_subset_iterate_coarsenVertex k₀ r m).trans
      (hsub _ _ ((mem_cubicalActiveCubes_iff hN _).mp hm') hnb)
  · have hmC := hbdry m hm hnb
    obtain ⟨i₀, hor⟩ :=
      hsep t ht (dyadicPoint (k₀ + r) m) (hmC (dyadicPoint_self_mem_dyadicCube (k₀ + r) m))
    exact ⟨i₀, hor.imp
      (fun hle y hy ↦ hle t ht (by simpa using hδ) y (hmC hy)
        ((dist_le_of_mem_dyadicCube hy (dyadicPoint_self_mem_dyadicCube _ _)).trans_lt hr'))
      (fun hgt y hy ↦ hgt t ht (by simpa using hδ) y (hmC hy)
        ((dist_le_of_mem_dyadicCube hy (dyadicPoint_self_mem_dyadicCube _ _)).trans_lt hr'))⟩
  · have hm₀ : coarsenVertex^[r] m ∉ NB := by rwa [← mem_iterate_cubicalRefine_iff NB r m]
    exact hm₀ (Finset.mem_biUnion.mpr ⟨coarsenVertex^[r] m, (mem_cubicalActiveCubes_iff hN _).mpr
      ⟨x, ⟨(t, x), (mem_homotopyIterateFixedLocus 1 H U (t, x)).mpr
        ⟨ht, subset_closure hxU, hx_fix⟩, rfl⟩, dyadicCube_subset_iterate_coarsenVertex k₀ r m hxm⟩,
      self_mem_cubeNeighborhood _⟩)

/-- Every $1$-admissible pair $(f, U)$ on `Fin d → ℝ` admits a cubical index cover $(k, M)$. -/
theorem IsIterateAdmissiblePair.exists_isCubicalIndexCover {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : Set (Fin d → ℝ)} (hf : IsIterateAdmissiblePair 1 f U) :
    ∃ p : ℕ × Finset (Fin d → ℤ), IsCubicalIndexCover f U p.1 p.2 := by
  have hloc : homotopyIterateFixedLocus 1 (fun _ : ℝ ↦ f) U = Icc 0 1 ×ˢ iterateFixedLocus 1 f U :=
    by ext ⟨t, x⟩; simp [and_comm]
  obtain ⟨k, M, _, _, hcov, _⟩ := exists_uniform_isCubicalIndexCover ⟨hf.isOpen,
    hf.continuousOn.comp continuousOn_snd fun _ (hp : _ ∈ Icc 0 1 ×ˢ closure U) ↦ hp.2,
    hloc ▸ prod_mono_right hf.subset, hloc ▸ isCompact_Icc.prod hf.isCompact⟩
  exact ⟨(k, M), hcov 0 (left_mem_Icc.mpr zero_le_one)⟩

end CoverInvarianceAndExistence

section EuclideanFixedPointIndexAndDegree
/-- Cubical Sperner fixed-point index on `Fin d → ℝ`. -/
noncomputable def piFixedPointIndex (d : ℕ) (f : (Fin d → ℝ) → (Fin d → ℝ))
    (U : Set (Fin d → ℝ)) : ℤ := by
  classical exact if h : ∃ p : ℕ × Finset (Fin d → ℤ), IsCubicalIndexCover f U p.1 p.2 then
    cubicalIndexSum f h.choose.1 h.choose.2 else 0
/-- Definitional equality for `Dynamics.piFixedPointIndex`. -/
theorem piFixedPointIndex_def (d : ℕ) (f : (Fin d → ℝ) → (Fin d → ℝ)) (U : Set (Fin d → ℝ))
    [Decidable (∃ p : ℕ × Finset (Fin d → ℤ), IsCubicalIndexCover f U p.1 p.2)] :
    piFixedPointIndex d f U = if h : ∃ p : ℕ × Finset (Fin d → ℤ), IsCubicalIndexCover f U p.1 p.2
      then cubicalIndexSum f h.choose.1 h.choose.2 else 0 := by
  dsimp only [piFixedPointIndex]; split_ifs <;> rfl

/-- Evaluation of `piFixedPointIndex d f U` on any cubical index cover $(k, M)$. -/
theorem piFixedPointIndex_eq_of_isCubicalIndexCover {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : Set (Fin d → ℝ)} (hf : ContinuousOn f U) {k : ℕ} {M : Finset (Fin d → ℤ)}
    (hM : IsCubicalIndexCover f U k M) : piFixedPointIndex d f U = cubicalIndexSum f k M := by
  classical
  have hex : ∃ p : ℕ × Finset (Fin d → ℤ), IsCubicalIndexCover f U p.1 p.2 := ⟨(k, M), hM⟩
  rw [piFixedPointIndex_def]; simp only [hex, ↓reduceDIte]
  exact cubicalIndexSum_eq_of_isCubicalIndexCover hf hex.choose_spec hM

private lemma isCubicalIndexCover_congr_eqOn {d : ℕ} {f g : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : Set (Fin d → ℝ)} (hfg : EqOn f g U) {k : ℕ} {M : Finset (Fin d → ℤ)}
    (h : IsCubicalIndexCover f U k M) : IsCubicalIndexCover g U k M :=
  ⟨h.1, fun m hm hnb ↦ let ⟨i₀, hor⟩ := h.2.1 m hm hnb; ⟨i₀, hor.imp
    (fun hle x hx ↦ by rw [← hfg (h.1 m hm hx)]; exact hle x hx)
    (fun hgt x hx ↦ by rw [← hfg (h.1 m hm hx)]; exact hgt x hx)⟩,
    fun m hm ↦ Set.disjoint_left.mpr fun x hxm ⟨hxg, hxU⟩ ↦ Set.disjoint_left.mp (h.2.2 m hm) hxm
      ⟨by rw [mem_fixedPoints, IsFixedPt, hfg hxU]; exact hxg, hxU⟩⟩

/-- Pointwise congruence of `piFixedPointIndex` on $U$. -/
theorem piFixedPointIndex_congr_eqOn {d : ℕ} {f g : (Fin d → ℝ) → (Fin d → ℝ)} {U : Set (Fin d → ℝ)}
    (hfg : EqOn f g U) : piFixedPointIndex d f U = piFixedPointIndex d g U := by
  classical
  have hfun : (fun p : ℕ × Finset (Fin d → ℤ) ↦ IsCubicalIndexCover f U p.1 p.2) =
      (fun p ↦ IsCubicalIndexCover g U p.1 p.2) := funext fun _ ↦
    propext ⟨isCubicalIndexCover_congr_eqOn hfg, isCubicalIndexCover_congr_eqOn hfg.symm⟩
  rw [piFixedPointIndex_def, piFixedPointIndex_def]
  by_cases hex : ∃ p : ℕ × Finset (Fin d → ℤ), IsCubicalIndexCover g U p.1 p.2
  · have hexf : ∃ p : ℕ × Finset (Fin d → ℤ), IsCubicalIndexCover f U p.1 p.2 := hfun ▸ hex
    simp only [hexf, hex, ↓reduceDIte]
    rw [show hexf.choose = hex.choose by congr 1, cubicalIndexSum_def, cubicalIndexSum_def]
    refine Finset.sum_congr rfl fun m hm ↦ cubeIndex_congr fun v hv ↦ ?_
    rw [mapLabeling_apply, mapLabeling_apply,
      hfg (hex.choose_spec.1 m hm (dyadicPoint_mem_dyadicCube_of_inCubeVertices _ hv))]
  · have hexf : ¬ ∃ p : ℕ × Finset (Fin d → ℤ), IsCubicalIndexCover f U p.1 p.2 := hfun ▸ hex
    simp only [hexf, hex, ↓reduceDIte]

private noncomputable def dyadicFloorCube {d : ℕ} (k : ℕ) (c : Fin d → ℝ) (i : Fin d) : ℤ :=
  ⌊c i * (2 : ℝ) ^ k⌋
private lemma dyadicFloorCube_bounds {d : ℕ} (k : ℕ) (c : Fin d → ℝ) (i : Fin d) :
    (dyadicFloorCube k c i : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ c i ∧
      c i < ((dyadicFloorCube k c i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
  have hc : c i * (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = c i := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (c i * (2 : ℝ) ^ k))
    (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)
  have hlt : c i * (2 : ℝ) ^ k < ((dyadicFloorCube k c i + 1 : ℤ) : ℝ) := by
    push_cast [dyadicFloorCube]; exact Int.lt_floor_add_one (c i * (2 : ℝ) ^ k)
  have h2 := mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)
  rw [hc] at h1 h2; exact ⟨h1, h2⟩
private lemma isSignSeparatedOn_const_of_ne_dyadicFloorCube {d : ℕ} (k : ℕ) (c : Fin d → ℝ)
    {m' : Fin d → ℤ} (hne : m' ≠ dyadicFloorCube k c) :
    IsSignSeparatedOn (fun _ ↦ c) (dyadicCube k m') := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne; obtain ⟨hb₁, hb₂⟩ := dyadicFloorCube_bounds k c i₀
  refine ⟨i₀, (lt_or_gt_of_ne hi₀).imp (fun hlt y hy ↦ ?_) (fun hgt y hy ↦ ?_)⟩
  · have h := ((mem_dyadicCube_iff.mp hy) i₀).2.trans
      ((dyadicCoord_le_iff k (m' i₀ + 1) (dyadicFloorCube k c i₀)).mpr (by omega)); linarith
  · have h := ((dyadicCoord_le_iff k (dyadicFloorCube k c i₀ + 1) (m' i₀)).mpr (by omega)).trans
      ((mem_dyadicCube_iff.mp hy) i₀).1; linarith
private lemma notMem_dyadicCube_of_notMem_cubeNeighborhood_dyadicFloorCube {d : ℕ} (k : ℕ)
    (c : Fin d → ℝ) {m' : Fin d → ℤ}
    (hm' : m' ∉ cubeNeighborhood (dyadicFloorCube k c)) : c ∉ dyadicCube k m' := fun hc ↦ by
  rcases not_forall.mp (mt mem_cubeNeighborhood_iff.mpr hm') with ⟨i₀, hi₀⟩
  obtain ⟨hb₁, hb₂⟩ := dyadicFloorCube_bounds k c i₀; have hc_i := (mem_dyadicCube_iff.mp hc) i₀
  have h₁ : dyadicFloorCube k c i₀ < m' i₀ + 2 := (dyadicCoord_lt_iff k _ _).mp
    ((hb₁.trans hc_i.2).trans_lt ((dyadicCoord_lt_iff k _ _).mpr (by omega)))
  have h₂ : m' i₀ < dyadicFloorCube k c i₀ + 2 := (dyadicCoord_lt_iff k _ _).mp
    ((hc_i.1.trans_lt hb₂).trans ((dyadicCoord_lt_iff k _ _).mpr (by omega)))
  exact hi₀ ⟨by omega, by omega⟩
private lemma piFixedPointIndex_norm_in {d : ℕ} {U : Set (Fin d → ℝ)} {c : Fin d → ℝ}
    (hU : IsOpen U) (hc : c ∈ U) : piFixedPointIndex d (fun _ ↦ c) U = 1 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU c hc
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1 / 2 : ℝ) < 1)
  let m₀ := dyadicFloorCube k c
  have hcm₀ : c ∈ dyadicCube k m₀ := mem_dyadicCube_iff.mpr fun i ↦
    ⟨(dyadicFloorCube_bounds k c i).1, (dyadicFloorCube_bounds k c i).2.le⟩
  have hcov : IsCubicalIndexCover (fun _ ↦ c) U k (cubeNeighborhood m₀) :=
    ⟨fun m hm y hy ↦ hball (Metric.mem_ball.mpr (by
        have hd := dist_le_two_mul_of_mem_cubeNeighborhood hm hcm₀ hy; rw [dist_comm]; linarith)),
      fun m _ ⟨m', hm'_nbhd, hm'_not⟩ ↦ isSignSeparatedOn_const_of_ne_dyadicFloorCube k c
        (fun h : m = m₀ ↦ hm'_not (h ▸ hm'_nbhd)),
      fun m hm_not ↦ Set.disjoint_left.mpr fun x hxm ⟨hx_fix, _⟩ ↦
        notMem_dyadicCube_of_notMem_cubeNeighborhood_dyadicFloorCube k c hm_not
          ((show c = x from hx_fix) ▸ hxm)⟩
  rw [piFixedPointIndex_eq_of_isCubicalIndexCover continuousOn_const hcov,
    cubicalIndexSum_def, Finset.sum_eq_single m₀]
  · refine cubeIndex_eq_one_of_spernerVec_unit_cube fun v _ i ↦ ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · have hb := (dyadicFloorCube_bounds k c i).1; dsimp [dyadicPoint]; rw [h0]; linarith
    · have hb := (dyadicFloorCube_bounds k c i).2; dsimp [dyadicPoint]; rw [h1]; linarith
  · exact fun _ _ hne ↦ cubeIndex_mapLabeling_eq_zero_of_isSignSeparatedOn
      (isSignSeparatedOn_const_of_ne_dyadicFloorCube k c hne)
  · exact fun hm₀ ↦ absurd (self_mem_cubeNeighborhood m₀) hm₀
private lemma piFixedPointIndex_norm_out {d : ℕ} {U : Set (Fin d → ℝ)} {c : Fin d → ℝ}
    (hc : c ∉ closure U) : piFixedPointIndex d (fun _ ↦ c) U = 0 := by
  have hcov : IsCubicalIndexCover (fun _ ↦ c) U 0 ∅ :=
    ⟨fun _ hm ↦ False.elim (Finset.notMem_empty _ hm),
      fun _ hm _ ↦ False.elim (Finset.notMem_empty _ hm),
      fun _ _ ↦ Set.disjoint_left.mpr fun x _ ⟨hx_fix, hxU⟩ ↦
        hc (subset_closure ((show c = x from hx_fix).symm ▸ hxU))⟩
  rw [piFixedPointIndex_eq_of_isCubicalIndexCover continuousOn_const hcov, cubicalIndexSum_empty]
private lemma piFixedPointIndex_additivity {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {U U₁ U₂ : Set (Fin d → ℝ)} (hf : IsIterateAdmissiblePair 1 f U) (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) (hsub₁ : U₁ ⊆ U) (hsub₂ : U₂ ⊆ U) (hdisj : Disjoint U₁ U₂)
    (hfix : iterateFixedLocus 1 f U ⊆ U₁ ∪ U₂) :
    piFixedPointIndex d f U = piFixedPointIndex d f U₁ + piFixedPointIndex d f U₂ := by
  have hfix' : fixedPoints f ∩ U ⊆ U₁ ∪ U₂ := hf.iterateFixedLocus_one_eq_fixedPoints_inter ▸ hfix
  obtain ⟨⟨k₁, M₁⟩, hM₁⟩ :=
    (hf.of_subset_union_disjoint_left hU₁ hU₂ hsub₁ hdisj hfix').exists_isCubicalIndexCover
  obtain ⟨⟨k₂, M₂⟩, hM₂⟩ :=
    (hf.of_subset_union_disjoint_right hU₁ hU₂ hsub₂ hdisj hfix').exists_isCubicalIndexCover
  have hM₁' := hM₁.iterate_refine k₂
  have hM₂' : IsCubicalIndexCover f U₂ (k₁ + k₂) (cubicalRefine^[k₁] M₂) :=
    add_comm k₂ k₁ ▸ hM₂.iterate_refine k₁
  have hcont : ContinuousOn f U := by simpa using hf.continuousOn.mono subset_closure
  rw [piFixedPointIndex_eq_of_isCubicalIndexCover hcont
      (IsCubicalIndexCover.union_of_disjoint hsub₁ hsub₂ hfix' hM₁' hM₂'),
    piFixedPointIndex_eq_of_isCubicalIndexCover (hcont.mono hsub₁) hM₁',
    piFixedPointIndex_eq_of_isCubicalIndexCover (hcont.mono hsub₂) hM₂',
    cubicalIndexSum_def, cubicalIndexSum_def, cubicalIndexSum_def,
    Finset.sum_union (IsCubicalIndexCover.disjoint_of_disjoint hdisj hM₁' hM₂')]
private lemma eq_of_abs_sub_lt_on_Icc {α : Type*} {φ : ℝ → α} {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1, |t₁ - t₀| < δ → φ t₀ = φ t₁) :
    φ 0 = φ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have h_ind : ∀ n ≤ N + 1, φ 0 = φ ((n : ℝ) / ((N : ℝ) + 1)) := fun n hn ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      refine (ih (Nat.le_of_succ_le hn)).trans (hstep _
        ⟨by positivity, (div_le_one hpos).mpr (by exact_mod_cast Nat.le_of_succ_le hn)⟩ _
        ⟨by positivity, (div_le_one hpos).mpr (by exact_mod_cast hn)⟩ ?_)
      rw [show ((n + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) - (n : ℝ) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1)
        by push_cast; ring, abs_of_pos (by positivity)]; exact hN
  have h := h_ind (N + 1) le_rfl; rwa [Nat.cast_add_one, div_self (by positivity)] at h
private lemma piFixedPointIndex_homotopy {d : ℕ} {H : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    {U : Set (Fin d → ℝ)} (hH : IsIterateAdmissibleHomotopy 1 H U) :
    piFixedPointIndex d (H 0) U = piFixedPointIndex d (H 1) U := by
  obtain ⟨k, M, δ, hδ, hcov, hstep⟩ := exists_uniform_isCubicalIndexCover hH
  have hcont (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousOn (H t) U :=
    (hH.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨ht, subset_closure hx⟩).congr fun _ _ ↦ rfl
  rw [piFixedPointIndex_eq_of_isCubicalIndexCover
      (hcont 0 (left_mem_Icc.mpr zero_le_one)) (hcov 0 (left_mem_Icc.mpr zero_le_one)),
    piFixedPointIndex_eq_of_isCubicalIndexCover
      (hcont 1 (right_mem_Icc.mpr zero_le_one)) (hcov 1 (right_mem_Icc.mpr zero_le_one))]
  exact eq_of_abs_sub_lt_on_Icc (φ := fun t ↦ cubicalIndexSum (H t) k M) hδ hstep

/-- For every dimension $d$, `piFixedPointIndex d` satisfies `IsFixedPointIndex` on `Fin d → ℝ`. -/
theorem isFixedPointIndex_piFixedPointIndex (d : ℕ) : IsFixedPointIndex (piFixedPointIndex d) :=
  ⟨fun hU hc ↦ piFixedPointIndex_norm_in hU hc, fun _ hc ↦ piFixedPointIndex_norm_out hc,
    fun hf hU₁ hU₂ hsub₁ hsub₂ hdisj hfix ↦
      piFixedPointIndex_additivity hf hU₁ hU₂ hsub₁ hsub₂ hdisj hfix,
    fun hH ↦ piFixedPointIndex_homotopy hH⟩

/-- Canonical `FixedPointIndexTheory` instance on `Fin d → ℝ` induced by `piFixedPointIndex d`. -/
noncomputable instance instFixedPointIndexTheoryPi (d : ℕ) : FixedPointIndexTheory (Fin d → ℝ) :=
  FixedPointIndexTheory.ofIsFixedPointIndex (piFixedPointIndex d)
    (isFixedPointIndex_piFixedPointIndex d)
/-- Evaluation of `fixedPointIndex` on `Fin d → ℝ` as `piFixedPointIndex`. -/
@[simp, grind =] theorem fixedPointIndex_pi_apply (d : ℕ) (f : (Fin d → ℝ) → (Fin d → ℝ))
    (U : Set (Fin d → ℝ)) : fixedPointIndex f U = piFixedPointIndex d f U := rfl

/-- Canonical `TopologicalDegreeTheory` instance on `Fin d → ℝ` induced via displacement. -/
noncomputable instance instTopologicalDegreeTheoryPi (d : ℕ) :
    TopologicalDegreeTheory (Fin d → ℝ) := (instFixedPointIndexTheoryPi d).toTopologicalDegreeTheory
/-- Evaluation of `brouwerTopologicalDegree` on `Fin d → ℝ` via `piFixedPointIndex`. -/
@[simp, grind =] theorem brouwerTopologicalDegree_pi_apply (d : ℕ) (f : (Fin d → ℝ) → (Fin d → ℝ))
    (U : Set (Fin d → ℝ)) :
    brouwerTopologicalDegree f U = piFixedPointIndex d (displacementMap f) U := rfl

private lemma isIterateAdmissiblePair_one_comap {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {g : Y → Y} {V : Set Y} (hg : IsIterateAdmissiblePair 1 g V)
    (e : Y ≃ₜ Z) : IsIterateAdmissiblePair 1 (e ∘ g ∘ e.symm) (e.symm ⁻¹' V) := by
  have he (y : Y) (z : Z) : e y = z ↔ y = e.symm z :=
    ⟨fun h ↦ e.injective (by simp [h]), fun h ↦ by simp [h]⟩
  have hloc : iterateFixedLocus 1 (e ∘ g ∘ e.symm) (e.symm ⁻¹' V) =
      e.symm ⁻¹' iterateFixedLocus 1 g V := by
    ext z; simp only [mem_iterateFixedLocus, iterate_one, comp_apply, mem_preimage,
      ← e.symm.preimage_closure, he]
  refine ⟨hg.isOpen.preimage e.symm.continuous, ?_, hloc ▸ preimage_mono hg.subset,
    hloc ▸ e.image_eq_preimage_symm _ ▸ hg.isCompact.image e.continuous⟩
  rw [← e.symm.preimage_closure]
  exact e.continuous.comp_continuousOn (hg.continuousOn.comp e.symm.continuous.continuousOn
    fun _ hx ↦ hx)
private lemma isIterateAdmissibleHomotopy_one_comap {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {H : ℝ → Y → Y} {V : Set Y} (hH : IsIterateAdmissibleHomotopy 1 H V)
    (e : Y ≃ₜ Z) : IsIterateAdmissibleHomotopy 1 (fun t ↦ e ∘ H t ∘ e.symm) (e.symm ⁻¹' V) := by
  let ψ : ℝ × Z ≃ₜ ℝ × Y := (Homeomorph.refl ℝ).prodCongr e.symm
  have he (y : Y) (z : Z) : e y = z ↔ y = e.symm z :=
    ⟨fun h ↦ e.injective (by simp [h]), fun h ↦ by simp [h]⟩
  have hloc : homotopyIterateFixedLocus 1 (fun t ↦ e ∘ H t ∘ e.symm) (e.symm ⁻¹' V) =
      ψ ⁻¹' homotopyIterateFixedLocus 1 H V := by
    ext ⟨t, z⟩; rw [mem_preimage, show ψ (t, z) = (t, e.symm z) from rfl]
    simp only [mem_homotopyIterateFixedLocus, iterate_one, comp_apply, mem_preimage,
      ← e.symm.preimage_closure, he]
  refine ⟨hH.isOpen.preimage e.symm.continuous, ?_, hloc ▸ preimage_mono hH.subset,
    hloc ▸ ψ.symm.image_eq_preimage_symm _ ▸ hH.isCompact.image ψ.symm.continuous⟩
  exact e.continuous.comp_continuousOn (hH.continuousOn.comp ψ.continuous.continuousOn
    fun p (hp : _ ∈ Icc 0 1 ×ˢ _) ↦ ⟨hp.1, by simpa [ψ, ← e.symm.preimage_closure] using hp.2⟩)
private lemma isFixedPointIndex_comap_homeomorph {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {idx : (Z → Z) → Set Z → ℤ} (hidx : IsFixedPointIndex idx) (e : Y ≃ₜ Z) :
    IsFixedPointIndex (fun g V ↦ idx (e ∘ g ∘ e.symm) (e.symm ⁻¹' V)) where
  norm_in {U c} hU hc := by
    change idx (fun _ : Z ↦ e c) (e.symm ⁻¹' U) = 1
    exact hidx.norm (hU.preimage e.symm.continuous) (by simpa using hc)
  norm_out {U c} hU hc := by
    change idx (fun _ : Z ↦ e c) (e.symm ⁻¹' U) = 0
    exact hidx.norm_of_notMem_closure (hU.preimage e.symm.continuous)
      (by rw [← e.symm.preimage_closure U]; simpa using hc)
  add_disjoint hg hV₁ hV₂ hsub₁ hsub₂ hdisj hcov :=
    hidx.additivity (isIterateAdmissiblePair_one_comap hg e)
      (hV₁.preimage e.symm.continuous) (hV₂.preimage e.symm.continuous)
      (preimage_mono hsub₁) (preimage_mono hsub₂) (hdisj.preimage e.symm) fun z ⟨hz_fix, hz_V⟩ ↦
        hcov (hg.iterateFixedLocus_one_eq_fixedPoints_inter.symm ▸
          ⟨e.injective (by simpa [IsFixedPt] using hz_fix), hz_V⟩)
  homotopy_invariant hH := hidx.homotopy (isIterateAdmissibleHomotopy_one_comap hH e)

/-- Fixed-point index on `EuclideanSpace ℝ (Fin d)` transported from `piFixedPointIndex d`. -/
noncomputable def euclideanFixedPointIndex (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d))) : ℤ :=
  piFixedPointIndex d ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ∘ f ∘
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.symm)
    ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.symm ⁻¹' U)
/-- Definitional equality for `Dynamics.euclideanFixedPointIndex`. -/
theorem euclideanFixedPointIndex_def (d : ℕ) : euclideanFixedPointIndex d = fun f U ↦
    piFixedPointIndex d ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ∘ f ∘
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.symm)
      ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.symm ⁻¹' U) := rfl
/-- Pointwise evaluation of `Dynamics.euclideanFixedPointIndex`. -/
@[simp, grind =] theorem euclideanFixedPointIndex_apply (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d))) : euclideanFixedPointIndex d f U =
      piFixedPointIndex d ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ∘ f ∘
        (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.symm)
        ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.symm ⁻¹' U) := rfl

/-- Pointwise congruence of `euclideanFixedPointIndex` on $U$. -/
theorem euclideanFixedPointIndex_congr_eqOn {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hfg : EqOn f g U) : euclideanFixedPointIndex d f U = euclideanFixedPointIndex d g U :=
  piFixedPointIndex_congr_eqOn fun _ hx ↦ congrArg _ (hfg hx)

/-- For every dimension $d$, `euclideanFixedPointIndex d` satisfies `IsFixedPointIndex`. -/
theorem isFixedPointIndex_euclideanFixedPointIndex (d : ℕ) :
    IsFixedPointIndex (euclideanFixedPointIndex d) := isFixedPointIndex_comap_homeomorph
  (isFixedPointIndex_piFixedPointIndex d) (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph

/-- Canonical `FixedPointIndexTheory` instance on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable instance instFixedPointIndexTheoryEuclideanSpace (d : ℕ) :
    FixedPointIndexTheory (EuclideanSpace ℝ (Fin d)) :=
  FixedPointIndexTheory.ofIsFixedPointIndex (euclideanFixedPointIndex d)
    (isFixedPointIndex_euclideanFixedPointIndex d)
/-- Evaluation of `fixedPointIndex` on `EuclideanSpace ℝ (Fin d)` as
`euclideanFixedPointIndex`. -/
@[simp, grind =] theorem fixedPointIndex_euclideanSpace_apply (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d))) :
    fixedPointIndex f U = euclideanFixedPointIndex d f U := rfl

/-- Canonical `TopologicalDegreeTheory` instance on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable instance instTopologicalDegreeTheoryEuclideanSpace (d : ℕ) :
    TopologicalDegreeTheory (EuclideanSpace ℝ (Fin d)) :=
  (instFixedPointIndexTheoryEuclideanSpace d).toTopologicalDegreeTheory
/-- Evaluation of `brouwerTopologicalDegree` on `EuclideanSpace ℝ (Fin d)` via
`euclideanFixedPointIndex`. -/
@[simp, grind =] theorem brouwerTopologicalDegree_euclideanSpace_apply (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d))) :
    brouwerTopologicalDegree f U = euclideanFixedPointIndex d (displacementMap f) U := rfl

/-- Pointwise congruence of `brouwerTopologicalDegree` on `U ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem brouwerTopologicalDegree_euclideanSpace_congr_eqOn {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hfg : EqOn f g U) :
    brouwerTopologicalDegree f U = brouwerTopologicalDegree g U := by
  rw [brouwerTopologicalDegree_euclideanSpace_apply, brouwerTopologicalDegree_euclideanSpace_apply]
  exact euclideanFixedPointIndex_congr_eqOn fun x hx ↦ by
    rw [displacementMap_apply, displacementMap_apply, hfg hx]

/-- On a proper normed additive group, any admissible triple induces a degree-admissible shift. -/
theorem IsAdmissibleTriple.isDegreeAdmissiblePair_affineShift {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {f : E → E} {U : Set E} {p : E} (h : IsAdmissibleTriple f U p) :
    IsDegreeAdmissiblePair (affineShift f p) U := by
  have hcont : ContinuousOn (affineShift f p) (closure U) := by
    rw [affineShift_def]; exact h.continuousOn.sub continuousOn_const
  have hcl : IsClosed (degreeZeroLocus (affineShift f p) U) := by
    rw [degreeZeroLocus_def, inter_comm]
    exact hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  refine ⟨h.isOpen, hcont, fun x hx ↦ ?_, (Metric.isCompact_of_isClosed_isBounded isClosed_closure
    h.isBounded.closure).of_isClosed_subset hcl fun x hx ↦ ((mem_degreeZeroLocus _ _ x).mp hx).2⟩
  obtain ⟨hfx, hx_cl⟩ := (mem_degreeZeroLocus _ _ x).mp hx
  rw [affineShift_apply] at hfx; by_contra hxU
  exact h.notMem_image_frontier ⟨x, ⟨hx_cl, by rwa [h.isOpen.interior_eq]⟩, sub_eq_zero.mp hfx⟩

/-- On a proper normed additive group, any topological degree `deg` satisfying closure congruence
induces a Browder Brouwer degree `(f, U, p) ↦ deg (affineShift f p) U`. -/
theorem IsTopologicalDegree.isBrouwerDegree {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {deg : (E → E) → Set E → ℤ} (hdeg : IsTopologicalDegree deg)
    (hcongr : ∀ {f g : E → E} {U : Set E}, EqOn f g (closure U) → deg f U = deg g U) :
    IsBrouwerDegree (fun f U p ↦ deg (affineShift f p) U) := by
  refine ⟨fun hfg ↦ hcongr fun x hx ↦ by rw [affineShift_apply, affineShift_apply, hfg hx],
    fun {f U p} hU hU_bdd hf hp hne ↦ ?_,
    fun hU _ hp ↦ by dsimp only; rw [affineShift_def]; exact hdeg.norm hU hp,
    fun {f U U₁ U₂ p} hU hU_bdd hf hU₁ hU₂ hdisj hU₁U hU₂U hp ↦ ?_,
    fun {H U y} hU hU_bdd hH hy hfront t ht ↦ ?_⟩
  · by_contra hnot
    refine hne (hdeg.apply_eq_zero_of_disjoint
      (IsAdmissibleTriple.isDegreeAdmissiblePair_affineShift ⟨hU, hU_bdd, hf, hp⟩)
      (eq_empty_iff_forall_notMem.mpr fun x ⟨hfx, hxU⟩ ↦ ?_))
    rw [mem_preimage, mem_singleton_iff, affineShift_apply] at hfx
    exact hnot ⟨x, hxU, sub_eq_zero.mp hfx⟩
  · have hadm : IsDegreeAdmissiblePair (affineShift f p) U :=
      IsAdmissibleTriple.isDegreeAdmissiblePair_affineShift ⟨hU, hU_bdd, hf, fun ⟨x, hxfr, hfx⟩ ↦
        hp ⟨x, ⟨hxfr.1, fun hx ↦ hxfr.2 (hU.interior_eq.symm ▸
          hx.elim (fun h1 ↦ hU₁U h1) (fun h2 ↦ hU₂U h2))⟩, hfx⟩⟩
    refine hdeg.additivity_of_degreeZeroLocus_subset hadm hU₁ hU₂ hU₁U hU₂U hdisj fun x hx ↦ ?_
    obtain ⟨hfx, hxcl⟩ := (mem_degreeZeroLocus _ _ x).mp hx
    rw [affineShift_apply] at hfx; by_contra hxnot; exact hp ⟨x, ⟨hxcl, hxnot⟩, sub_eq_zero.mp hfx⟩
  · let h : ℝ → E → E := fun s x ↦ affineShift (H (s * t)) (y (s * t)) x
    have hmul : ∀ s ∈ Icc (0 : ℝ) 1, s * t ∈ Icc (0 : ℝ) 1 := fun s hs ↦
      ⟨mul_nonneg hs.1 ht.1, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
    have hh_cont : ContinuousOn (fun p : ℝ × E ↦ h p.1 p.2) (Icc 0 1 ×ˢ closure U) :=
      ((hH.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd).continuousOn
        fun p (hp : p ∈ Icc 0 1 ×ˢ closure U) ↦ ⟨hmul p.1 hp.1, hp.2⟩).sub
        (hy.comp (continuous_fst.mul continuous_const).continuousOn
          fun p (hp : p ∈ Icc 0 1 ×ˢ closure U) ↦ hmul p.1 hp.1)).congr fun _ _ ↦ by
            simp [h, affineShift_apply]
    have hcl : IsClosed (homotopyZeroLocus h U) := by
      have heq : homotopyZeroLocus h U =
          (Icc 0 1 ×ˢ closure U) ∩ (fun p : ℝ × E ↦ h p.1 p.2) ⁻¹' {0} := by
        ext p; simp [mem_homotopyZeroLocus, and_assoc]
      rw [heq]; exact hh_cont.preimage_isClosed_of_isClosed
        (isClosed_Icc.prod isClosed_closure) isClosed_singleton
    have hadmH : IsDegreeAdmissibleHomotopy h U := ⟨hU, hh_cont, fun p hp ↦ by
      obtain ⟨hs, hxcl, hp0⟩ := (mem_homotopyZeroLocus h U p).mp hp
      rw [show h p.1 p.2 = affineShift (H (p.1 * t)) (y (p.1 * t)) p.2 from rfl,
        affineShift_apply] at hp0
      refine ⟨hs, ?_⟩; by_contra hxU
      exact hfront (p.1 * t) (hmul p.1 hs)
        ⟨p.2, ⟨hxcl, by rwa [hU.interior_eq]⟩, sub_eq_zero.mp hp0⟩,
      (isCompact_Icc.prod (Metric.isCompact_of_isClosed_isBounded isClosed_closure
        hU_bdd.closure)).of_isClosed_subset hcl fun p hp ↦
          let ⟨hs, hxcl, _⟩ := (mem_homotopyZeroLocus h U p).mp hp; ⟨hs, hxcl⟩⟩
    have heq := (hdeg.homotopy hadmH).symm
    rwa [show h 0 = affineShift (H 0) (y 0) by ext; simp [h],
      show h 1 = affineShift (H t) (y t) by ext; simp [h]] at heq

/-- Construct `BrouwerDegreeTheory E` on a proper normed space from `TopologicalDegreeTheory E`. -/
@[instance_reducible]
def TopologicalDegreeTheory.toBrouwerDegreeTheory {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (D : TopologicalDegreeTheory E)
    (hcongr : ∀ {f g : E → E} {U : Set E}, EqOn f g (closure U) → D.deg f U = D.deg g U) :
    BrouwerDegreeTheory E :=
  BrouwerDegreeTheory.ofIsBrouwerDegree (fun f U p ↦ D.deg (affineShift f p) U)
    (IsTopologicalDegree.isBrouwerDegree
      ⟨D.norm_in, D.norm_out, D.add_disjoint, D.homotopy_invariant⟩ hcongr)

/-- Evaluation of `TopologicalDegreeTheory.toBrouwerDegreeTheory`. -/
@[grind =] theorem TopologicalDegreeTheory.toBrouwerDegreeTheory_deg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (D : TopologicalDegreeTheory E)
    (hcongr : ∀ {f g : E → E} {U : Set E}, EqOn f g (closure U) → D.deg f U = D.deg g U)
    (f : E → E) (U : Set E) (p : E) :
    (D.toBrouwerDegreeTheory hcongr).deg f U p = D.deg (affineShift f p) U := rfl

/-- Canonical `BrouwerDegreeTheory` instance on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable instance instBrouwerDegreeTheoryEuclideanSpace (d : ℕ) :
    BrouwerDegreeTheory (EuclideanSpace ℝ (Fin d)) :=
  (instTopologicalDegreeTheoryEuclideanSpace d).toBrouwerDegreeTheory
    fun hfg ↦ brouwerTopologicalDegree_euclideanSpace_congr_eqOn (hfg.mono subset_closure)

/-- Evaluation of `brouwerDegree f U p` on `EuclideanSpace ℝ (Fin d)`. -/
theorem brouwerDegree_euclideanSpace_eq (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d)) :
    brouwerDegree f U p = brouwerTopologicalDegree (affineShift f p) U := rfl

end EuclideanFixedPointIndexAndDegree

section ProperBallWitnesses
/-- Positive witness: $x \mapsto 2x + 3$ on `Fin 2 → ℝ` is sign-separated on `Metric.ball 0 1`. -/
theorem isSignSeparatedOn_two_mul_add_three_ball :
    IsSignSeparatedOn (fun (x : Fin 2 → ℝ) i ↦ 2 * x i + 3) (Metric.ball 0 1) := by
  refine ⟨0, Or.inl fun x hx ↦ ?_⟩
  have hx0 : |x 0| < 1 := (Real.norm_eq_abs (x 0)).symm.trans_lt
    ((norm_le_pi_norm x 0).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx))
  linarith [(abs_lt.mp hx0).1]

/-- Negative witness: $x \mapsto -x$ on `Fin 2 → ℝ` is not sign-separated on `Metric.ball 0 1`. -/
theorem not_isSignSeparatedOn_neg_ball :
    ¬ IsSignSeparatedOn (fun x : Fin 2 → ℝ ↦ -x) (Metric.ball 0 1) := by
  rintro ⟨i₀, hle | hgt⟩
  · have hm : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ Metric.ball 0 1 := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]; intro _; norm_num
    have h := hle (fun _ ↦ 1 / 2) hm; norm_num at h
  · have h := hgt 0 (Metric.mem_ball_self zero_lt_one); norm_num at h

/-- Positive witness: `cubeNeighborhood 0` covers $\frac{1}{2} x$ on `ball 0 3` at scale $0$. -/
theorem isCubicalIndexCover_half_smul_ball_cubeNeighborhood :
    IsCubicalIndexCover (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • x) (Metric.ball 0 3) 0
      (cubeNeighborhood (0 : Fin 2 → ℤ)) := by
  have h0 : dyadicFloorCube 0 (0 : Fin 2 → ℝ) = 0 := by ext i; simp [dyadicFloorCube]
  have hpt : dyadicPoint 0 (0 : Fin 2 → ℤ) = 0 := by ext i; simp
  refine ⟨fun m hm y hy ↦ Metric.mem_ball.mpr ?_, fun m _ ⟨m', hm'_nbhd, hm'_not⟩ ↦ ?_,
    fun m hm_not ↦ Set.disjoint_left.mpr fun x hxm ⟨hx_fix, _⟩ ↦ ?_⟩
  · have hd := dist_le_two_mul_of_mem_cubeNeighborhood hm
      (hpt ▸ dyadicPoint_self_mem_dyadicCube 0 0) hy
    rw [dist_comm]; linarith
  · rcases isSignSeparatedOn_const_of_ne_dyadicFloorCube 0 (0 : Fin 2 → ℝ)
      (h0.symm ▸ fun h : m = 0 ↦ hm'_not (h ▸ hm'_nbhd)) with ⟨i₀, hor⟩
    exact ⟨i₀, hor.imp (fun hle y hy ↦ by have h := hle y hy; simp at h ⊢; linarith)
      (fun hgt y hy ↦ by have h := hgt y hy; simp at h ⊢; linarith)⟩
  · have hx0 : x = 0 := funext fun i ↦ by
      have hi : (1 / 2 : ℝ) * x i = x i := congrFun hx_fix i; simp only [Pi.zero_apply]; linarith
    exact notMem_dyadicCube_of_notMem_cubeNeighborhood_dyadicFloorCube 0 0
      (h0.symm ▸ hm_not) (hx0 ▸ hxm)

/-- Negative witness: `∅` is not a scale-$0$ cubical cover for $\frac{1}{2} x$ on `ball 0 3`. -/
theorem not_isCubicalIndexCover_half_smul_ball_empty :
    ¬ IsCubicalIndexCover (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • x) (Metric.ball 0 3) 0 ∅ := fun h ↦
  Set.disjoint_left.mp (h.2.2 0 (Finset.notMem_empty 0))
    ((show dyadicPoint 0 (0 : Fin 2 → ℤ) = 0 by ext; simp) ▸ dyadicPoint_self_mem_dyadicCube 0 0)
    ⟨by simp [IsFixedPt], Metric.mem_ball_self (by norm_num : (0 : ℝ) < 3)⟩

end ProperBallWitnesses

end Dynamics
