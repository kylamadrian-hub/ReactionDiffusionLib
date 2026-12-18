module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Extra-Dimension Product Stabilization, Linear Trace Invariance, and Periodic Homotopy Traces

This module formalizes product extensions $\bar{f}(x, y) = (f(x), y_0)$ with constant dynamics in
extra dimensions (`Dynamics.extraDimMap`, `Dynamics.extraDimHomotopy`), their `Prod.map` bridge,
periodic-point factorization, minimal-period invariance, Fréchet derivative block structure, and
invariance of linear trace (`LinearMap.trace`) and Lefschetz determinant $\det(\mathrm{id} - L)$
under stabilization, together with $k$-periodic homotopy trace sets
(`Dynamics.generalizedHomotopyFixedPts`), closedness and compactness criteria, slice decompositions
via `Prod.mk` preimages, Wallace tube neighborhoods around compact slices, and global constancy of
locally constant invariants on preconnected sets and closed intervals $[a, b]$.

## Main declarations

- `Dynamics.extraDimMap`, `Dynamics.extraDimMap_def`, `Dynamics.extraDimMap_apply`,
  `Dynamics.extraDimMap_eq_prod_map`, `Dynamics.iterate_extraDimMap`,
  `Dynamics.fixedPoints_iterate_extraDimMap`, `Dynamics.biUnion_fixedPoints_iterate_extraDimMap`,
  `Dynamics.periodicPts_extraDimMap`, `Dynamics.minimalPeriod_extraDimMap`: product extension
  $\bar{f}(x, y) = (f(x), y_0)$, `Prod.map` bridge, periodic-point factorization, and
  minimal-period stabilization.
- `Dynamics.hasFDerivAt_extraDimMap`, `Dynamics.trace_prodMap_zero`,
  `Dynamics.det_id_sub_prodMap_zero`, `Dynamics.trace_fderiv_extraDimMap`,
  `Dynamics.det_id_sub_fderiv_extraDimMap`: Fréchet derivative and invariance of linear trace and
  Lefschetz determinant under extra-dimension product stabilization.
- `Dynamics.extraDimHomotopy`, `Dynamics.extraDimHomotopy_def`, `Dynamics.extraDimHomotopy_apply`,
  `Dynamics.continuous_uncurry_extraDimHomotopy`, `Dynamics.generalizedHomotopyFixedPts`,
  `Dynamics.generalizedHomotopyFixedPts_def`, `Dynamics.mem_generalizedHomotopyFixedPts`,
  `Dynamics.mem_generalizedHomotopyFixedPts_extraDimHomotopy`,
  `Dynamics.isClosed_generalizedHomotopyFixedPts`,
  `Dynamics.isCompact_generalizedHomotopyFixedPts`,
  `Dynamics.isCompact_generalizedHomotopyFixedPts_of_isBounded`: lifted homotopies and
  closedness/compactness of $k$-periodic homotopy trace loci.
- `Dynamics.mem_generalizedHomotopyFixedPts_sub`, `Dynamics.mem_closure_prod_Ioo_add_one`,
  `Dynamics.notMem_generalizedHomotopyFixedPts_sub`,
  `Dynamics.exists_closedBall_prod_subset_of_isCompact`,
  `Dynamics.apply_eq_of_isPreconnected_nhdsWithin`, `Dynamics.eq_of_locally_constant_Icc`:
  example homotopy trace evaluations on $\mathbb{R}$, Wallace tube neighborhoods on metric
  parameter spaces, and preconnected constancy.

## Source correspondence

- Section `\label{sec:homotopy_periodic_trace}`: `Dynamics.extraDimMap`,
  `Dynamics.extraDimHomotopy`, `Dynamics.generalizedHomotopyFixedPts`
- Definition `\label{def:extra_dimension_map}`: `Dynamics.extraDimMap`, `Dynamics.extraDimMap_def`,
  `Dynamics.extraDimMap_apply`, `Dynamics.extraDimMap_eq_prod_map`, `Dynamics.extraDimHomotopy`,
  `Dynamics.extraDimHomotopy_def`, `Dynamics.extraDimHomotopy_apply`
- Proposition `\label{prop:extra_dimension_map_periodic_points}`: `Dynamics.extraDimMap_const`,
  `Dynamics.iterate_const_eq`, `Dynamics.iterate_extraDimMap`,
  `Dynamics.fixedPoints_iterate_extraDimMap`, `Dynamics.fixedPoints_extraDimMap`,
  `Dynamics.biUnion_fixedPoints_iterate_extraDimMap`, `Dynamics.periodicPts_extraDimMap`,
  `Dynamics.minimalPeriod_extraDimMap`, `Dynamics.hasFDerivAt_extraDimMap`,
  `Dynamics.trace_prodMap_zero`, `Dynamics.det_id_sub_prodMap_zero`,
  `Dynamics.trace_fderiv_extraDimMap`, `Dynamics.det_id_sub_fderiv_extraDimMap`
- Definition `\label{def:generalized_homotopy_slices}`: `Dynamics.generalizedHomotopyFixedPts`,
  `Dynamics.generalizedHomotopyFixedPts_def`, `Dynamics.mem_generalizedHomotopyFixedPts`
- Proposition `\label{prop:generalized_homotopy_slices_and_tube_lemma}`:
  `Dynamics.isOpen_preimage_prod_mk`, `Dynamics.continuous_uncurry_extraDimHomotopy`,
  `Dynamics.continuous_iterate_uncurry`, `Dynamics.isClosed_generalizedHomotopyFixedPts`,
  `Dynamics.isCompact_generalizedHomotopyFixedPts`,
  `Dynamics.isCompact_generalizedHomotopyFixedPts_of_isBounded`,
  `Dynamics.preimage_prod_mk_generalizedHomotopyFixedPts_of_mem_Icc`,
  `Dynamics.preimage_prod_mk_generalizedHomotopyFixedPts_of_notMem_Icc`,
  `Dynamics.mem_generalizedHomotopyFixedPts_extraDimHomotopy`,
  `Dynamics.mem_generalizedHomotopyFixedPts_sub`, `Dynamics.mem_closure_prod_Ioo_add_one`,
  `Dynamics.notMem_generalizedHomotopyFixedPts_sub`,
  `Dynamics.exists_closedBall_prod_subset_of_isCompact`,
  `Dynamics.apply_eq_of_isPreconnected_nhdsWithin`, `Dynamics.eq_of_locally_constant_Icc`
-/

section ExtraDimensionMaps

open Set Function

namespace Dynamics

variable {X Y : Type*}

/-- The product map $\bar{f}(x, y) = (f(x), y_0)$ on $X \times Y$ with constant dynamics
$y \mapsto y_0$ in the second factor. -/
@[expose] public def extraDimMap (f : X → X) (y₀ : Y) (p : X × Y) : X × Y :=
  (f p.1, y₀)

/-- Definitional unfolding of `Dynamics.extraDimMap` as a self-map on $X \times Y$. -/
public theorem extraDimMap_def (f : X → X) (y₀ : Y) :
    extraDimMap f y₀ = fun p : X × Y ↦ (f p.1, y₀) :=
  rfl

/-- Pointwise evaluation of `Dynamics.extraDimMap`. -/
@[simp, grind =]
public theorem extraDimMap_apply (f : X → X) (y₀ : Y) (p : X × Y) :
    extraDimMap f y₀ p = (f p.1, y₀) :=
  rfl

/-- `Dynamics.extraDimMap` coincides with `Prod.map` with `Function.const`. -/
public theorem extraDimMap_eq_prod_map (f : X → X) (y₀ : Y) :
    extraDimMap f y₀ = Prod.map f (const Y y₀) :=
  rfl

/-- `Dynamics.extraDimMap` of a constant map `Function.const` is the constant map
`Function.const` on $X \times Y$. -/
@[simp]
public theorem extraDimMap_const (x₀ : X) (y₀ : Y) :
    extraDimMap (const X x₀) y₀ = const (X × Y) (x₀, y₀) :=
  rfl

/-- For $k \ge 1$, the $k$-th iterate of `Function.const` on $Y$ equals `Function.const`. -/
public lemma iterate_const_eq {k : ℕ} (hk : 1 ≤ k) (y₀ : Y) :
    (const Y y₀)^[k] = const Y y₀ := by
  cases k with
  | zero => omega
  | succ m =>
    clear hk
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iterate_succ', ih]
      rfl

/-- The $k$-th iterate ($k \ge 1$) of `Dynamics.extraDimMap` is `Dynamics.extraDimMap` of
$f^{[k]}$. -/
@[simp]
public theorem iterate_extraDimMap {k : ℕ} (hk : 1 ≤ k) (f : X → X) (y₀ : Y) :
    (extraDimMap f y₀)^[k] = extraDimMap (f^[k]) y₀ := by
  rw [extraDimMap_eq_prod_map, extraDimMap_eq_prod_map, Prod.map_iterate, iterate_const_eq hk]

/-- For $k \ge 1$, the fixed points of the $k$-th iterate of `Dynamics.extraDimMap` are
$\mathrm{Fix}(f^{[k]}) \times \{y_0\}$. -/
public theorem fixedPoints_iterate_extraDimMap {k : ℕ} (hk : 1 ≤ k) (f : X → X) (y₀ : Y) :
    fixedPoints ((extraDimMap f y₀)^[k]) = fixedPoints (f^[k]) ×ˢ {y₀} := by
  ext ⟨x, y⟩
  rw [iterate_extraDimMap hk, extraDimMap_eq_prod_map, mem_fixedPoints, isFixedPt_prodMap]
  simp [IsFixedPt, eq_comm (a := y₀)]

/-- The fixed points of `Dynamics.extraDimMap` are $\mathrm{Fix}(f) \times \{y_0\}$. -/
@[simp]
public theorem fixedPoints_extraDimMap (f : X → X) (y₀ : Y) :
    fixedPoints (extraDimMap f y₀) = fixedPoints f ×ˢ {y₀} := by
  simpa using fixedPoints_iterate_extraDimMap le_rfl f y₀

/-- The periodic points of period at most $n$ of `Dynamics.extraDimMap` are
$(\bigcup_{k \in \mathrm{Icc}\ 1\ n} \mathrm{Fix}(f^{[k]})) \times \{y_0\}$. -/
public theorem biUnion_fixedPoints_iterate_extraDimMap (f : X → X) (y₀ : Y) (n : ℕ) :
    (⋃ k ∈ Finset.Icc 1 n, fixedPoints ((extraDimMap f y₀)^[k])) =
      (⋃ k ∈ Finset.Icc 1 n, fixedPoints (f^[k])) ×ˢ {y₀} := by
  ext ⟨x, y⟩
  simp only [mem_iUnion, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, hfix⟩
    rw [fixedPoints_iterate_extraDimMap (Finset.mem_Icc.mp hk).1] at hfix
    exact ⟨⟨k, hk, hfix.1⟩, hfix.2⟩
  · rintro ⟨⟨k, hk, hfix⟩, hy⟩
    refine ⟨k, hk, ?_⟩
    rw [fixedPoints_iterate_extraDimMap (Finset.mem_Icc.mp hk).1]
    exact ⟨hfix, hy⟩

/-- The periodic points of `Dynamics.extraDimMap` are $\mathrm{Per}(f) \times \{y_0\}$. -/
@[simp]
public theorem periodicPts_extraDimMap (f : X → X) (y₀ : Y) :
    periodicPts (extraDimMap f y₀) = periodicPts f ×ˢ {y₀} := by
  ext ⟨x, y⟩
  simp only [extraDimMap_eq_prod_map, mem_periodicPts, isPeriodicPt_prodMap, mem_prod,
    mem_singleton_iff]
  refine ⟨fun ⟨k, hk, hfx, hfy⟩ ↦ ⟨⟨k, hk, hfx⟩, ?_⟩, fun ⟨⟨k, hk, hfx⟩, rfl⟩ ↦ ⟨k, hk, hfx, ?_⟩⟩
  · rw [IsPeriodicPt, iterate_const_eq hk, IsFixedPt, const_apply] at hfy
    exact hfy.symm
  · rw [IsPeriodicPt, iterate_const_eq hk, IsFixedPt, const_apply]

/-- For every $x \in X$ and $y_0 \in Y$, the minimal period `Function.minimalPeriod` of $(x, y_0)$
under `Dynamics.extraDimMap` coincides with the minimal period of $x$ under $f$. -/
@[simp]
public theorem minimalPeriod_extraDimMap (f : X → X) (x : X) (y₀ : Y) :
    minimalPeriod (extraDimMap f y₀) (x, y₀) = minimalPeriod f x := by
  have hfix : IsFixedPt (const Y y₀) y₀ := rfl
  rw [extraDimMap_eq_prod_map, minimalPeriod_prodMap, minimalPeriod_eq_one_iff_isFixedPt.mpr hfix,
    Nat.lcm_one_right]

/-- The lifted homotopy $\bar{H}_t(x, y) = (H_t(x), y_0)$ on $X \times Y$ over an arbitrary
parameter type $T$. -/
@[expose]
public def extraDimHomotopy {T : Type*} (H : T → X → X) (y₀ : Y) (t : T) : X × Y → X × Y :=
  extraDimMap (H t) y₀

/-- Definitional unfolding of `Dynamics.extraDimHomotopy` in terms of `Dynamics.extraDimMap`. -/
public theorem extraDimHomotopy_def {T : Type*} (H : T → X → X) (y₀ : Y) (t : T) :
    extraDimHomotopy H y₀ t = extraDimMap (H t) y₀ :=
  rfl

/-- Pointwise evaluation of `Dynamics.extraDimHomotopy`. -/
@[simp, grind =]
public theorem extraDimHomotopy_apply {T : Type*} (H : T → X → X) (y₀ : Y) (t : T) (p : X × Y) :
    extraDimHomotopy H y₀ t p = (H t p.1, y₀) :=
  rfl

end Dynamics

end ExtraDimensionMaps

section LinearTraceAndLefschetzStabilization

namespace Dynamics

/-- Adding a zero block in an extra free finite-rank module preserves `LinearMap.trace`. -/
@[simp]
theorem trace_prodMap_zero {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Free R M] [Module.Finite R M]
    [Module.Free R N] [Module.Finite R N] (L : M →ₗ[R] M) :
    LinearMap.trace R (M × N) (L.prodMap (0 : N →ₗ[R] N)) = LinearMap.trace R M L := by
  rw [LinearMap.trace_prodMap', map_zero, add_zero]

/-- Adding a zero block in an extra free finite-rank module preserves the Lefschetz determinant
$\det(\mathrm{id} - L)$. -/
@[simp]
theorem det_id_sub_prodMap_zero {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Free R M] [Module.Finite R M]
    [Module.Free R N] [Module.Finite R N] (L : M →ₗ[R] M) :
    (LinearMap.id - L.prodMap (0 : N →ₗ[R] N)).det = (LinearMap.id - L).det := by
  have hsub : (LinearMap.id : (M × N) →ₗ[R] M × N) - L.prodMap (0 : N →ₗ[R] N) =
      (LinearMap.id - L).prodMap LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨m, n⟩
    simp
  rw [hsub, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

/-- Fréchet derivative of `Dynamics.extraDimMap` at $p = (x, y)$: if $f$ has Fréchet derivative $L$
at $p_1$, then `Dynamics.extraDimMap` has Fréchet derivative `ContinuousLinearMap.prodMap` with $0$
at $p$. -/
theorem hasFDerivAt_extraDimMap {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → E} {L : E →L[𝕜] E} (y₀ : F) {p : E × F} (hf : HasFDerivAt f L p.1) :
    HasFDerivAt (extraDimMap f y₀) (L.prodMap (0 : F →L[𝕜] F)) p := by
  rw [extraDimMap_eq_prod_map]
  exact HasFDerivAt.prodMap p hf (hasFDerivAt_const y₀ p.2)

/-- Linear trace invariance for the Fréchet derivative of `Dynamics.extraDimMap` at $p$: when $f$
has Fréchet derivative $L$ at $p_1$, the linear trace of the Fréchet derivative of
`Dynamics.extraDimMap` at $p$ equals $\mathrm{tr}(L)$. -/
theorem trace_fderiv_extraDimMap {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    {f : E → E} {L : E →L[𝕜] E} (y₀ : F) {p : E × F} (hf : HasFDerivAt f L p.1) :
    LinearMap.trace 𝕜 (E × F) (fderiv 𝕜 (extraDimMap f y₀) p).toLinearMap =
      LinearMap.trace 𝕜 E L.toLinearMap := by
  rw [(hasFDerivAt_extraDimMap y₀ hf).fderiv]
  exact trace_prodMap_zero L.toLinearMap

/-- Lefschetz determinant invariance for the Fréchet derivative of `Dynamics.extraDimMap` at $p$:
when $f$ has Fréchet derivative $L$ at $p_1$, the Lefschetz determinant of the Fréchet derivative
of `Dynamics.extraDimMap` at $p$ equals $\det(\mathrm{id} - L)$. -/
theorem det_id_sub_fderiv_extraDimMap {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    {f : E → E} {L : E →L[𝕜] E} (y₀ : F) {p : E × F} (hf : HasFDerivAt f L p.1) :
    (LinearMap.id - (fderiv 𝕜 (extraDimMap f y₀) p).toLinearMap).det =
      (LinearMap.id - L.toLinearMap).det := by
  rw [(hasFDerivAt_extraDimMap y₀ hf).fderiv]
  exact det_id_sub_prodMap_zero L.toLinearMap

end Dynamics

end LinearTraceAndLefschetzStabilization

section GeneralizedHomotopySlicesAndTubeLemma

open Set Function Topology Metric

namespace Dynamics

/-- If $V \subseteq T \times X$ is open in the product topology, then every parameter slice
$\{x \in X \mid (t, x) \in V\}$ under `Prod.mk` is open in $X$. -/
theorem isOpen_preimage_prod_mk {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    {V : Set (T × X)} (hV : IsOpen V) (t : T) :
    IsOpen (Prod.mk t ⁻¹' V) :=
  hV.preimage (continuous_const.prodMk continuous_id)

/-- If `Function.uncurry` of $H$ is continuous, then `Dynamics.extraDimHomotopy` is continuous on
$T \times (X \times Y)$. -/
theorem continuous_uncurry_extraDimHomotopy {T X Y : Type*} [TopologicalSpace T]
    [TopologicalSpace X] [TopologicalSpace Y] {H : T → X → X} (hH : Continuous (uncurry H))
    (y₀ : Y) :
    Continuous (uncurry (extraDimHomotopy H y₀)) :=
  (hH.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk continuous_const

/-- If `Function.uncurry` of $H$ is continuous, then for every $k \in \mathbb{N}$ the $k$-th
parameterized iterate $(t, x) \mapsto H_t^{[k]}(x)$ is continuous on $T \times X$. -/
theorem continuous_iterate_uncurry {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    {H : T → X → X} (hH : Continuous (uncurry H)) (k : ℕ) :
    Continuous (fun p : T × X ↦ (H p.1)^[k] p.2) := by
  induction k with
  | zero => exact continuous_snd
  | succ k ih =>
    have hstep : (fun p : T × X ↦ (H p.1)^[k + 1] p.2) =
        fun p : T × X ↦ uncurry H (p.1, (H p.1)^[k] p.2) := by
      ext p
      exact iterate_succ_apply' (H p.1) k p.2
    rw [hstep]
    exact hH.comp (continuous_fst.prodMk ih)

/-- The set of $k$-periodic trace points $(t, x) \in ([0, 1] \times X) \cap \overline{V}$ of a
family $H : \mathbb{R} \to X \to X$ inside $\overline{V}$. -/
def generalizedHomotopyFixedPts {X : Type*} [TopologicalSpace X] (H : ℝ → X → X)
    (V : Set (ℝ × X)) (k : ℕ) : Set (ℝ × X) :=
  {p : ℝ × X | p.1 ∈ Icc 0 1 ∧ p ∈ closure V ∧ (H p.1)^[k] p.2 = p.2}

/-- Definitional unfolding of `Dynamics.generalizedHomotopyFixedPts`. -/
theorem generalizedHomotopyFixedPts_def {X : Type*} [TopologicalSpace X] (H : ℝ → X → X)
    (V : Set (ℝ × X)) (k : ℕ) :
    generalizedHomotopyFixedPts H V k =
      {p : ℝ × X | p.1 ∈ Icc 0 1 ∧ p ∈ closure V ∧ (H p.1)^[k] p.2 = p.2} :=
  rfl

/-- Membership characterization for `Dynamics.generalizedHomotopyFixedPts`. -/
@[simp, grind =]
theorem mem_generalizedHomotopyFixedPts {X : Type*} [TopologicalSpace X] {H : ℝ → X → X}
    {V : Set (ℝ × X)} {k : ℕ} {p : ℝ × X} :
    p ∈ generalizedHomotopyFixedPts H V k ↔
      p.1 ∈ Icc 0 1 ∧ p ∈ closure V ∧ (H p.1)^[k] p.2 = p.2 :=
  Iff.rfl

/-- On a Hausdorff space $X$, if `Function.uncurry` of $H$ is continuous on $\mathbb{R} \times X$,
then `Dynamics.generalizedHomotopyFixedPts` is closed in $\mathbb{R} \times X$. -/
theorem isClosed_generalizedHomotopyFixedPts {X : Type*} [TopologicalSpace X] [T2Space X]
    {H : ℝ → X → X} (hH : Continuous (uncurry H)) (V : Set (ℝ × X)) (k : ℕ) :
    IsClosed (generalizedHomotopyFixedPts H V k) :=
  (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_closure.inter (isClosed_eq (continuous_iterate_uncurry hH k) continuous_snd))

/-- On a Hausdorff space $X$, if `Function.uncurry` of $H$ is continuous and $\overline{V}$ is
compact, then `Dynamics.generalizedHomotopyFixedPts` is compact. -/
theorem isCompact_generalizedHomotopyFixedPts {X : Type*} [TopologicalSpace X] [T2Space X]
    {H : ℝ → X → X} {V : Set (ℝ × X)} (hH : Continuous (uncurry H))
    (hV : IsCompact (closure V)) (k : ℕ) :
    IsCompact (generalizedHomotopyFixedPts H V k) :=
  hV.of_isClosed_subset (isClosed_generalizedHomotopyFixedPts hH V k) fun _ hp ↦ hp.2.1

/-- In a proper metric space $X$, if `Function.uncurry` of $H$ is continuous and
$V \subseteq \mathbb{R} \times X$ is metrically bounded, then
`Dynamics.generalizedHomotopyFixedPts` is compact. -/
theorem isCompact_generalizedHomotopyFixedPts_of_isBounded {X : Type*} [MetricSpace X]
    [ProperSpace X] {H : ℝ → X → X} {V : Set (ℝ × X)} (hH : Continuous (uncurry H))
    (hV : Bornology.IsBounded V) (k : ℕ) :
    IsCompact (generalizedHomotopyFixedPts H V k) :=
  isCompact_generalizedHomotopyFixedPts hH hV.isCompact_closure k

/-- For $t \in [0, 1]$, the `Prod.mk` preimage of `Dynamics.generalizedHomotopyFixedPts` at $t$
equals $\{x \in X \mid (t, x) \in \overline{V}\} \cap \mathrm{Fix}(H_t^{[k]})$. -/
theorem preimage_prod_mk_generalizedHomotopyFixedPts_of_mem_Icc {X : Type*} [TopologicalSpace X]
    (H : ℝ → X → X) (V : Set (ℝ × X)) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Prod.mk t ⁻¹' generalizedHomotopyFixedPts H V k =
      (Prod.mk t ⁻¹' closure V) ∩ fixedPoints ((H t)^[k]) := by
  ext x
  simp [ht, mem_fixedPoints, IsFixedPt]

/-- For $t \notin [0, 1]$, the `Prod.mk` preimage of `Dynamics.generalizedHomotopyFixedPts` at $t$
is empty. -/
theorem preimage_prod_mk_generalizedHomotopyFixedPts_of_notMem_Icc {X : Type*}
    [TopologicalSpace X] (H : ℝ → X → X) (V : Set (ℝ × X)) (k : ℕ) {t : ℝ}
    (ht : t ∉ Icc 0 1) :
    Prod.mk t ⁻¹' generalizedHomotopyFixedPts H V k = ∅ := by
  ext x
  simp [ht]

/-- Factorization of $k$-periodic homotopy trace points ($k \ge 1$) for `Dynamics.extraDimHomotopy`
on a product cylinder $\{q \in \mathbb{R} \times (X \times Y) \mid (q_1, q_{2,1}) \in V\}$. -/
theorem mem_generalizedHomotopyFixedPts_extraDimHomotopy {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (H : ℝ → X → X) (y₀ : Y) (V : Set (ℝ × X)) {k : ℕ} (hk : 1 ≤ k)
    (t : ℝ) (x : X) (y : Y) :
    (t, (x, y)) ∈ generalizedHomotopyFixedPts (extraDimHomotopy H y₀)
        {q : ℝ × (X × Y) | (q.1, q.2.1) ∈ V} k ↔
      (t, x) ∈ generalizedHomotopyFixedPts H V k ∧ y = y₀ := by
  have hset : {q : ℝ × (X × Y) | (q.1, q.2.1) ∈ V} =
      (Homeomorph.prodAssoc ℝ X Y).symm ⁻¹' (V ×ˢ (univ : Set Y)) := by
    ext ⟨s, z, w⟩
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, and_true]
    rfl
  have hcl : (t, (x, y)) ∈ closure {q : ℝ × (X × Y) | (q.1, q.2.1) ∈ V} ↔
      (t, x) ∈ closure V := by
    rw [hset, ← (Homeomorph.prodAssoc ℝ X Y).symm.preimage_closure, closure_prod_eq, closure_univ]
    simp only [mem_preimage, mem_prod, mem_univ, and_true]
    rfl
  simp only [mem_generalizedHomotopyFixedPts, hcl, extraDimHomotopy_def, iterate_extraDimMap hk,
    extraDimMap_apply, Prod.ext_iff]
  tauto

/-- Positive non-vacuity witness for `Dynamics.generalizedHomotopyFixedPts`: for the non-identity
affine reflection homotopy $H_t(x) = t - x$ on $\mathbb{R}$ and the bounded open rectangle
$V = (-1, 2) \times (-1, 2)$, every pair $(t, t / 2)$ with $t \in [0, 1]$ belongs to
`Dynamics.generalizedHomotopyFixedPts` for $(s, x) \mapsto s - x$ on $V$. -/
theorem mem_generalizedHomotopyFixedPts_sub {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t, t / 2) ∈ generalizedHomotopyFixedPts (fun s x : ℝ ↦ s - x)
      (Ioo (-1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 2) 1 := by
  refine ⟨ht, ?_, ?_⟩
  · rw [closure_prod_eq, closure_Ioo (by norm_num)]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  · simp only [iterate_one]
    ring

/-- For $t \in [0, 1]$, the point $(t, t / 2 + 1)$ lies in the closure of the bounded open
rectangle $(-1, 2) \times (-1, 2) \subseteq \mathbb{R} \times \mathbb{R}$. -/
theorem mem_closure_prod_Ioo_add_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t, t / 2 + 1) ∈ closure (Ioo (-1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 2) := by
  rw [closure_prod_eq, closure_Ioo (by norm_num)]
  exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- Negative non-tautology witness for `Dynamics.generalizedHomotopyFixedPts`: for any
$t \in \mathbb{R}$ (and in particular for $t \in [0, 1]$, where
$(t, t / 2 + 1) \in \overline{(-1, 2) \times (-1, 2)}$), $(t, t / 2 + 1)$ does not belong to
`Dynamics.generalizedHomotopyFixedPts` for $(s, x) \mapsto s - x$ on $(-1, 2) \times (-1, 2)$
because $H_t(t / 2 + 1) = t / 2 - 1 \ne t / 2 + 1$. -/
theorem notMem_generalizedHomotopyFixedPts_sub (t : ℝ) :
    (t, t / 2 + 1) ∉ generalizedHomotopyFixedPts (fun s x : ℝ ↦ s - x)
      (Ioo (-1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 2) 1 := by
  intro hmem
  have hfix : t - (t / 2 + 1) = t / 2 + 1 := hmem.2.2
  linarith

/-- Wallace tube lemma for a compact slice $K \subseteq \{x \in X \mid (t_0, x) \in V\}$ inside an
open set $V \subseteq T \times X$ over a pseudometric parameter space $T$: there exists
$\delta_1 > 0$ such that $\overline{B}(t_0, \delta_1) \times K \subseteq V$. -/
theorem exists_closedBall_prod_subset_of_isCompact {T X : Type*} [PseudoMetricSpace T]
    [TopologicalSpace X] {V : Set (T × X)} {K : Set X} {t₀ : T} (hV : IsOpen V)
    (hK : IsCompact K) (hsub : K ⊆ Prod.mk t₀ ⁻¹' V) :
    ∃ δ₁ > 0, closedBall t₀ δ₁ ×ˢ K ⊆ V := by
  have hprod : ({t₀} : Set T) ×ˢ K ⊆ V := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rcases mem_singleton_iff.mp ht with rfl
    exact hsub hx
  obtain ⟨N₁, N₂, hN₁_open, _, ht₀_N₁, hK_N₂, hN_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hK hV hprod
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hN₁_open t₀ (ht₀_N₁ (mem_singleton t₀))
  refine ⟨r / 2, half_pos hr_pos, ?_⟩
  exact (prod_mono (closedBall_subset_ball (half_lt_self hr_pos) |>.trans hr_sub) hK_N₂).trans
    hN_sub

/-- Preconnected local-constancy principle: if $s \subseteq T$ is preconnected and
$g : T \to \alpha$ is locally constant along $s$ (in the sense that $g(t) = g(t_0)$ eventually in
$\mathcal{N}_s(t_0)$ for every $t_0 \in s$), then $g(x) = g(y)$ for all $x, y \in s$. -/
theorem apply_eq_of_isPreconnected_nhdsWithin {T α : Type*} [TopologicalSpace T] {s : Set T}
    (hs : IsPreconnected s) {g : T → α} (hloc : ∀ t₀ ∈ s, ∀ᶠ t in 𝓝[s] t₀, g t = g t₀)
    {x y : T} (hx : x ∈ s) (hy : y ∈ s) :
    g x = g y := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have hlc : IsLocallyConstant (s.domRestrict g) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨t₀, ht₀⟩
    have hmap := hloc t₀ ht₀
    rw [nhdsWithin_eq_map_subtype_coe] at hmap
    exact hmap
  exact hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- Connectedness principle on $[a, b]$ ($a \le b$): any function $g : \mathbb{R} \to \alpha$ that
is locally constant on $[a, b]$ satisfies $g(a) = g(b)$. -/
theorem eq_of_locally_constant_Icc {α : Type*} {a b : ℝ} (hab : a ≤ b) {g : ℝ → α}
    (hloc : ∀ t₀ ∈ Icc a b, ∃ δ > 0, ∀ t ∈ Icc a b, |t - t₀| ≤ δ → g t = g t₀) :
    g a = g b := by
  refine apply_eq_of_isPreconnected_nhdsWithin isPreconnected_Icc (fun t₀ ht₀ ↦ ?_)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  obtain ⟨δ, hδ_pos, hδ⟩ := hloc t₀ ht₀
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds t₀ hδ_pos] with t ht ht_Icc
  exact hδ t ht_Icc (le_of_lt (Real.dist_eq t t₀ ▸ mem_ball.mp ht))

end Dynamics

end GeneralizedHomotopySlicesAndTubeLemma
