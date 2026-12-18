module

public import PaperLib.Topology.Algebra.OrbitSpaceCompact.ProperProjection
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.NumberTheory.Real.Irrational

/-!
# Orbital Metrics, Invariant Compatible Metrics, and Metrizability of Compact Group Quotients

Given a continuous action of a compact group $G$ on a (pseudo)metric space $X$, the supremum
$\mathrm{supDist}_G(x, y) = \sup_{g \in G} \mathrm{dist}(g \cdot x, g \cdot y)$ defines a
$G$-invariant (pseudo)metric compatible with the ambient topology of $X$ and preserving Cauchy
completeness. When $G$ acts by isometries on $X$, the orbital infimum distance
$\mathrm{orbitDist}_G([x], [y]) = \inf_{g \in G} \mathrm{dist}(g \cdot x, y)$ descends to the orbit
space `MulAction.orbitRel.Quotient G X` as a metric submetry compatible with the quotient topology,
preserving completeness and properness. Combining both constructions yields pseudometrizability,
metrizability, complete (pseudo)metrizability, and Polishness of compact-group orbit spaces,
contrasted against the non-metrizable quotient $\mathbb{R} / \mathbb{Q}$.

## Main declarations

- `PaperLib.MulAction.supDist`, `PaperLib.MulAction.supDistPseudoMetricSpace`,
  `PaperLib.MulAction.supDistMetricSpace`: the supremum distance
  $\sup_{g \in G} \mathrm{dist}(g \cdot x, g \cdot y)$ for a scalar action of $G$ on $X$, and the
  resulting $G$-invariant (pseudo)metric for compact group actions whose underlying topology is
  definitionally equal to the ambient topology of $X$.
- `PaperLib.MulAction.exists_forall_supDist_lt_of_pos`,
  `PaperLib.MulAction.isIsometricSMul_supDist`, `PaperLib.MulAction.completeSpace_supDist`:
  uniform equicontinuity at a point, isometric $G$-invariance, and preservation of completeness
  under `PaperLib.MulAction.supDistPseudoMetricSpace`.
- `PaperLib.MulAction.orbitDist`, `PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace`,
  `PaperLib.MulAction.orbitDist_mk_eq_zero_iff`,
  `PaperLib.MulAction.forall_orbitDist_eq_zero_imp_eq_iff`,
  `PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit`,
  `PaperLib.MulAction.orbitRelQuotientMetricSpace`: the orbital (pseudo)metric on
  `MulAction.orbitRel.Quotient G X` with underlying topology `instTopologicalSpaceQuotient`,
  together with the closed-orbit characterization of the metric axiom for general isometric group
  actions.
- `PaperLib.MulAction.image_quotientMk_ball`, `PaperLib.MulAction.image_quotientMk_closedBall`,
  `PaperLib.MulAction.completeSpace_orbitRelQuotient_of_isIsometricSMul`,
  `PaperLib.MulAction.properSpace_orbitRelQuotient_of_isIsometricSMul`: open/closed ball submetry
  identities and preservation of completeness and properness for isometric actions.
- `PaperLib.MulAction.pseudoMetrizableSpace_orbitRelQuotient`,
  `PaperLib.MulAction.metrizableSpace_orbitRelQuotient`,
  `PaperLib.MulAction.isCompletelyPseudoMetrizableSpace_orbitRelQuotient`,
  `PaperLib.MulAction.isCompletelyMetrizableSpace_orbitRelQuotient`,
  `PaperLib.MulAction.polishSpace_orbitRelQuotient`: preservation of metrizability, complete
  metrizability, and Polishness under continuous actions of compact groups.
- `PaperLib.MulAction.orbitDist_units_int_real_mk`,
  `PaperLib.MulAction.polishSpace_orbitRelQuotient_units_int_real`,
  `PaperLib.MulAction.properSpace_orbitRelQuotient_units_int_real`,
  `PaperLib.AddAction.quotientMk_rat_real_zero_ne_sqrt_two`,
  `PaperLib.AddAction.nontrivial_orbitRelQuotient_rat_real`,
  `PaperLib.AddAction.indiscreteTopology_orbitRelQuotient_rat_real`,
  `PaperLib.AddAction.csInf_range_dist_vadd_rat_real`,
  `PaperLib.AddAction.not_t2Space_orbitRelQuotient_rat_real`,
  `PaperLib.AddAction.not_metrizableSpace_orbitRelQuotient_rat_real`,
  `PaperLib.AddAction.not_polishSpace_orbitRelQuotient_rat_real`: domain-authentic nontrivial
  positive and negative witnesses on $\mathbb{R} / \mathbb{Z}^\times$ and $\mathbb{R} / \mathbb{Q}$.

## Source correspondence

- `\label{sec:orbital_metric_and_metrizability}`: `PaperLib.MulAction.supDist`,
  `PaperLib.MulAction.orbitDist`, `PaperLib.MulAction.metrizableSpace_orbitRelQuotient`,
  `PaperLib.MulAction.polishSpace_orbitRelQuotient`
- `\label{def:sup_dist_and_orbital_dist}`: `PaperLib.MulAction.bddAbove_range_dist_smul`,
  `PaperLib.MulAction.supDist`, `PaperLib.MulAction.supDist_def`,
  `PaperLib.MulAction.bddBelow_range_dist_smul_left`, `PaperLib.MulAction.orbitDist`,
  `PaperLib.MulAction.orbitDist_def`, `PaperLib.MulAction.orbitDist_mk`
- `\label{thm:sup_dist_invariant_compatible}`: `PaperLib.MulAction.exists_dist_smul_eq_supDist`,
  `PaperLib.MulAction.dist_smul_le_supDist`, `PaperLib.MulAction.dist_le_supDist`,
  `PaperLib.MulAction.supDist_nonneg`, `PaperLib.MulAction.supDist_self`,
  `PaperLib.MulAction.supDist_comm`, `PaperLib.MulAction.supDist_triangle`,
  `PaperLib.MulAction.supDist_smul`, `PaperLib.MulAction.exists_forall_supDist_lt_of_pos`,
  `PaperLib.MulAction.supDistPseudoMetricSpace`,
  `PaperLib.MulAction.supDistPseudoMetricSpace_dist`,
  `PaperLib.MulAction.supDistPseudoMetricSpace_toTopologicalSpace`,
  `PaperLib.MulAction.supDist_eq_zero_iff`, `PaperLib.MulAction.supDistMetricSpace`,
  `PaperLib.MulAction.supDistMetricSpace_toPseudoMetricSpace`,
  `PaperLib.MulAction.supDistMetricSpace_dist`,
  `PaperLib.MulAction.supDistMetricSpace_toTopologicalSpace`,
  `PaperLib.MulAction.isIsometricSMul_supDist`, `PaperLib.MulAction.completeSpace_supDist`
- `\label{thm:orbital_dist_submetry_and_topology}`:
  `PaperLib.MulAction.exists_dist_smul_eq_orbitDist`,
  `PaperLib.MulAction.orbitDist_mk_eq_infDist_orbit`,
  `PaperLib.MulAction.orbitDist_mk_le_dist_smul`, `PaperLib.MulAction.orbitDist_mk_le_dist`,
  `PaperLib.MulAction.orbitDist_nonneg`, `PaperLib.MulAction.orbitDist_self`,
  `PaperLib.MulAction.orbitDist_comm`, `PaperLib.MulAction.orbitDist_triangle`,
  `PaperLib.MulAction.orbitDist_mk_eq_zero_iff`,
  `PaperLib.MulAction.forall_orbitDist_eq_zero_imp_eq_iff`,
  `PaperLib.MulAction.orbitDist_eq_zero_iff`, `PaperLib.MulAction.image_quotientMk_ball`,
  `PaperLib.MulAction.image_quotientMk_closedBall`,
  `PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace`,
  `PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace_dist`,
  `PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace_toTopologicalSpace`,
  `PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit`,
  `PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit_toPseudoMetricSpace`,
  `PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit_dist`,
  `PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit_toTopologicalSpace`,
  `PaperLib.MulAction.orbitRelQuotientMetricSpace`,
  `PaperLib.MulAction.orbitRelQuotientMetricSpace_toPseudoMetricSpace`,
  `PaperLib.MulAction.orbitRelQuotientMetricSpace_dist`,
  `PaperLib.MulAction.orbitRelQuotientMetricSpace_toTopologicalSpace`,
  `PaperLib.MulAction.completeSpace_orbitRelQuotient_of_isIsometricSMul`,
  `PaperLib.MulAction.properSpace_orbitRelQuotient_of_isIsometricSMul`
- `\label{thm:orbit_space_metrizable_and_polish}`:
  `PaperLib.MulAction.pseudoMetrizableSpace_orbitRelQuotient`,
  `PaperLib.MulAction.metrizableSpace_orbitRelQuotient`,
  `PaperLib.MulAction.isCompletelyPseudoMetrizableSpace_orbitRelQuotient`,
  `PaperLib.MulAction.isCompletelyMetrizableSpace_orbitRelQuotient`,
  `PaperLib.MulAction.polishSpace_orbitRelQuotient`
- `\label{prop:orbital_metric_non_tautology}`:
  `PaperLib.MulAction.instIsIsometricSMulUnitsInt`,
  `PaperLib.MulAction.orbitDist_units_int_real_mk`,
  `PaperLib.MulAction.instNontrivialOrbitRelQuotientUnitsIntReal`,
  `PaperLib.MulAction.polishSpace_orbitRelQuotient_units_int_real`,
  `PaperLib.MulAction.properSpace_orbitRelQuotient_units_int_real`,
  `PaperLib.AddAction.quotientMk_rat_real_zero_ne_sqrt_two`,
  `PaperLib.AddAction.instNontrivialOrbitRelQuotientRatReal`,
  `PaperLib.AddAction.nontrivial_orbitRelQuotient_rat_real`,
  `PaperLib.AddAction.indiscreteTopology_orbitRelQuotient_rat_real`,
  `PaperLib.AddAction.csInf_range_dist_vadd_rat_real`,
  `PaperLib.AddAction.not_t2Space_orbitRelQuotient_rat_real`,
  `PaperLib.AddAction.not_metrizableSpace_orbitRelQuotient_rat_real`,
  `PaperLib.AddAction.not_polishSpace_orbitRelQuotient_rat_real`
-/

public section

open Filter Function Metric Set Topology

namespace PaperLib.MulAction

open _root_.MulAction

/-! ### Supremum invariant compatible metric -/

section SupDistSMul

variable {G X : Type*} [PseudoMetricSpace X] [SMul G X]

variable (G) in
/-- The supremum distance
$\mathrm{supDist}_G(x, y) = \sup_{g \in G} \mathrm{dist}(g \cdot x, g \cdot y)$ associated with a
scalar action of $G$ on a pseudometric space $X$. -/
@[expose] noncomputable def supDist (x y : X) : ℝ :=
  sSup (Set.range fun g : G ↦ dist (g • x) (g • y))

/-- Definitional unfolding of `PaperLib.MulAction.supDist` as the supremum of
$g \mapsto \mathrm{dist}(g \cdot x, g \cdot y)$ over $G$. -/
theorem supDist_def (x y : X) :
    supDist G x y = sSup (Set.range fun g : G ↦ dist (g • x) (g • y)) := rfl

/-- For any scalar action of $G$ on a pseudometric space $X$, `PaperLib.MulAction.supDist` is
symmetric. -/
theorem supDist_comm (x y : X) : supDist G x y = supDist G y x := by
  simp_rw [supDist_def, dist_comm]

end SupDistSMul

section SupDistCompactSMul

variable {G X : Type*} [TopologicalSpace G] [CompactSpace G] [PseudoMetricSpace X] [SMul G X]
  [ContinuousSMul G X]

/-- For a continuous scalar action of a compact space $G$ on a pseudometric space $X$, the set
$\{\mathrm{dist}(g \cdot x, g \cdot y) \mid g \in G\}$ is bounded above in $\mathbb{R}$. -/
theorem bddAbove_range_dist_smul (x y : X) :
    BddAbove (Set.range fun g : G ↦ dist (g • x) (g • y)) :=
  (isCompact_range ((continuous_id.smul continuous_const).dist
    (continuous_id.smul continuous_const))).bddAbove

/-- For a continuous scalar action of a compact space $G$ on a pseudometric space $X$, every
translated distance $\mathrm{dist}(g \cdot x, g \cdot y)$ is bounded above by
`PaperLib.MulAction.supDist`. -/
theorem dist_smul_le_supDist (g : G) (x y : X) : dist (g • x) (g • y) ≤ supDist G x y :=
  le_csSup (bddAbove_range_dist_smul x y) (Set.mem_range_self g)

end SupDistCompactSMul

section SupDistCompactNonemptySMul

variable {G X : Type*} [TopologicalSpace G] [CompactSpace G] [Nonempty G] [PseudoMetricSpace X]
  [SMul G X] [ContinuousSMul G X]

/-- For a continuous scalar action of a nonempty compact space $G$ on a pseudometric space $X$,
`PaperLib.MulAction.supDist` is attained at some $g \in G$. -/
theorem exists_dist_smul_eq_supDist (x y : X) :
    ∃ g : G, dist (g • x) (g • y) = supDist G x y :=
  (isCompact_range ((continuous_id.smul continuous_const).dist
    (continuous_id.smul continuous_const))).sSup_mem (Set.range_nonempty _)

end SupDistCompactNonemptySMul

section SupDistAlgebraic

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [_root_.MulAction G X]

/-- For an action of a group $G$ on a pseudometric space $X$, `PaperLib.MulAction.supDist` is
invariant under simultaneous left scalar multiplication by $g \in G$. -/
@[simp, grind =]
theorem supDist_smul (g : G) (x y : X) : supDist G (g • x) (g • y) = supDist G x y := by
  rw [supDist_def, supDist_def]
  have hrange : (fun h : G ↦ dist (h • (g • x)) (h • (g • y))) =
      (fun k : G ↦ dist (k • x) (k • y)) ∘ Equiv.mulRight g := by ext h; simp [mul_smul]
  rw [hrange, (Equiv.mulRight g).surjective.range_comp]

end SupDistAlgebraic

section SupDistPseudoMetric

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [PseudoMetricSpace X]
  [_root_.MulAction G X] [ContinuousSMul G X]

/-- For a continuous action of a compact group $G$ on a pseudometric space $X$, the original
distance $\mathrm{dist}(x, y)$ is bounded above by `PaperLib.MulAction.supDist`. -/
theorem dist_le_supDist (x y : X) : dist x y ≤ supDist G x y := by
  simpa only [one_smul] using dist_smul_le_supDist (1 : G) x y

/-- For a continuous action of a compact group $G$ on a pseudometric space $X$,
`PaperLib.MulAction.supDist` is nonnegative for all $x, y \in X$. -/
theorem supDist_nonneg (x y : X) : 0 ≤ supDist G x y :=
  dist_nonneg.trans (dist_le_supDist (G := G) x y)

/-- For a continuous action of a compact group $G$ on a pseudometric space $X$,
`PaperLib.MulAction.supDist` vanishes on the diagonal. -/
@[simp, grind =]
theorem supDist_self (x : X) : supDist G x x = 0 := by
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (supDist_nonneg x x)
  rintro _ ⟨g, rfl⟩; exact (dist_self _).le

/-- For a continuous action of a compact group $G$ on a pseudometric space $X$,
`PaperLib.MulAction.supDist` satisfies the triangle inequality. -/
theorem supDist_triangle (x y z : X) : supDist G x z ≤ supDist G x y + supDist G y z := by
  obtain ⟨g, hg⟩ := exists_dist_smul_eq_supDist (G := G) x z
  rw [← hg]
  exact (dist_triangle (g • x) (g • y) (g • z)).trans
    (add_le_add (dist_smul_le_supDist g x y) (dist_smul_le_supDist g y z))

/-- Uniform equicontinuity of the orbit at a point for a continuous action of a compact group $G$
on a pseudometric space $X$: for every $x_0 \in X$ and $\varepsilon > 0$, there exists $\delta > 0$
such that $\mathrm{dist}(x, x_0) < \delta$ implies $\mathrm{supDist}_G(x, x_0) < \varepsilon$. -/
theorem exists_forall_supDist_lt_of_pos (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : X, dist x x₀ < δ → supDist G x x₀ < ε := by
  let W : Set (G × X) := {p | dist (p.1 • p.2) (p.1 • x₀) < ε}
  have hW : IsOpen W :=
    isOpen_lt (continuous_smul.dist (continuous_fst.smul continuous_const)) continuous_const
  have hsub : (Set.univ : Set G) ×ˢ ({x₀} : Set X) ⊆ W := by
    rintro ⟨g, _⟩ ⟨-, rfl⟩; simpa [W] using hε
  obtain ⟨U, V, -, hV, hunivU, hx₀V, hVW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV x₀ (hx₀V (Set.mem_singleton x₀))
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_dist_smul_eq_supDist (G := G) x x₀
  rw [← hg]
  exact @hVW (g, x) (Set.mk_mem_prod (hunivU (Set.mem_univ g)) (hball (Metric.mem_ball.mpr hx)))

variable (G X) in
/-- The $G$-invariant `PseudoMetricSpace` structure on $X$ with distance
`PaperLib.MulAction.supDist`, constructed via `PseudoMetricSpace.replaceTopology` so its
underlying topology is definitionally equal to the ambient pseudometric topology of $X$. -/
@[expose, instance_reducible]
noncomputable def supDistPseudoMetricSpace : PseudoMetricSpace X :=
  @PseudoMetricSpace.replaceTopology X ‹PseudoMetricSpace X›.toUniformSpace.toTopologicalSpace
    { dist := supDist G
      dist_self := supDist_self
      dist_comm := supDist_comm
      dist_triangle := supDist_triangle }
    (by
      refine TopologicalSpace.ext_iff.mpr fun s ↦
        (@Metric.isOpen_iff X ‹PseudoMetricSpace X› s).trans <|
          (forall₂_congr fun x _ ↦ ?_).trans
            (@Metric.isOpen_iff X
              { dist := supDist G
                dist_self := supDist_self
                dist_comm := supDist_comm
                dist_triangle := supDist_triangle } s).symm
      refine ⟨fun ⟨ε, hε, hb⟩ ↦ ⟨ε, hε, fun y hy ↦
        hb (Metric.mem_ball.mpr ((dist_le_supDist (G := G) y x).trans_lt hy))⟩,
        fun ⟨ε, hε, hb⟩ ↦ ?_⟩
      obtain ⟨δ, hδ, hsup⟩ := exists_forall_supDist_lt_of_pos (G := G) x hε
      exact ⟨δ, hδ, fun y hy ↦ hb (hsup y (Metric.mem_ball.mp hy))⟩)

/-- The distance function of `PaperLib.MulAction.supDistPseudoMetricSpace` is
`PaperLib.MulAction.supDist`. -/
theorem supDistPseudoMetricSpace_dist (x y : X) :
    @dist X (supDistPseudoMetricSpace G X).toDist x y = supDist G x y := rfl

/-- The topological space underlying `PaperLib.MulAction.supDistPseudoMetricSpace` is
definitionally equal to the ambient pseudometric topology on $X$. -/
theorem supDistPseudoMetricSpace_toTopologicalSpace :
    (supDistPseudoMetricSpace G X).toUniformSpace.toTopologicalSpace =
      ‹PseudoMetricSpace X›.toUniformSpace.toTopologicalSpace := rfl

/-- Left scalar multiplication by $G$ is isometric under
`PaperLib.MulAction.supDistPseudoMetricSpace`. -/
theorem isIsometricSMul_supDist :
    @IsIsometricSMul G X (supDistPseudoMetricSpace G X).toPseudoEMetricSpace _ :=
  @IsIsometricSMul.mk G X (supDistPseudoMetricSpace G X).toPseudoEMetricSpace _ fun g ↦
    @Isometry.of_dist_eq X X (supDistPseudoMetricSpace G X) (supDistPseudoMetricSpace G X)
      (g • ·) fun x y ↦ supDist_smul g x y

/-- If $X$ is complete under its ambient pseudometric, then $X$ remains complete under
`PaperLib.MulAction.supDistPseudoMetricSpace`. -/
theorem completeSpace_supDist [CompleteSpace X] :
    @CompleteSpace X (supDistPseudoMetricSpace G X).toUniformSpace := by
  refine @CompleteSpace.mk X (supDistPseudoMetricSpace G X).toUniformSpace fun {f} hf ↦ ?_
  obtain ⟨hne, hmem⟩ := (@Metric.cauchy_iff X (supDistPseudoMetricSpace G X)).mp hf
  refine CompleteSpace.complete ((@Metric.cauchy_iff X ‹PseudoMetricSpace X›).mpr ⟨hne, ?_⟩)
  intro ε hε
  obtain ⟨t, htf, ht⟩ := hmem ε hε
  exact ⟨t, htf, fun x hx y hy ↦ (dist_le_supDist (G := G) x y).trans_lt (ht x hx y hy)⟩

end SupDistPseudoMetric

section SupDistMetric

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MetricSpace X]
  [_root_.MulAction G X] [ContinuousSMul G X]

/-- On a metric space $X$, `PaperLib.MulAction.supDist` vanishes if and only if the points
coincide. -/
@[simp, grind =]
theorem supDist_eq_zero_iff {x y : X} : supDist G x y = 0 ↔ x = y :=
  ⟨fun h ↦ eq_of_dist_eq_zero (le_antisymm ((dist_le_supDist (G := G) x y).trans_eq h) dist_nonneg),
    fun h ↦ h ▸ supDist_self x⟩

variable (G X) in
/-- The $G$-invariant `MetricSpace` structure on $X$ with distance `PaperLib.MulAction.supDist`,
whose underlying topology is definitionally equal to the ambient metric topology of $X$. -/
@[expose, instance_reducible]
noncomputable def supDistMetricSpace : MetricSpace X :=
  { supDistPseudoMetricSpace G X with
    eq_of_dist_eq_zero := fun {x y} h ↦ (supDist_eq_zero_iff (G := G) (x := x) (y := y)).mp h }

/-- The underlying `PseudoMetricSpace` of `PaperLib.MulAction.supDistMetricSpace` is definitionally
`PaperLib.MulAction.supDistPseudoMetricSpace`. -/
theorem supDistMetricSpace_toPseudoMetricSpace :
    (supDistMetricSpace G X).toPseudoMetricSpace = supDistPseudoMetricSpace G X := rfl

/-- The distance function of `PaperLib.MulAction.supDistMetricSpace` is
`PaperLib.MulAction.supDist`. -/
theorem supDistMetricSpace_dist (x y : X) :
    @dist X (supDistMetricSpace G X).toDist x y = supDist G x y := rfl

/-- The topological space underlying `PaperLib.MulAction.supDistMetricSpace` is definitionally
equal to the ambient metric topology on $X$. -/
theorem supDistMetricSpace_toTopologicalSpace :
    (supDistMetricSpace G X).toUniformSpace.toTopologicalSpace =
      ‹MetricSpace X›.toUniformSpace.toTopologicalSpace := rfl

end SupDistMetric

/-! ### Orbital metric on `orbitRel.Quotient G X` -/

section OrbitDistBddBelow

variable {G X : Type*} [PseudoMetricSpace X] [SMul G X]

/-- For any scalar action of $G$ on a pseudometric space $X$, the set of left-orbit distances
$\{\mathrm{dist}(g \cdot x, y) \mid g \in G\}$ is bounded below in $\mathbb{R}$ by $0$. -/
theorem bddBelow_range_dist_smul_left (x y : X) :
    BddBelow (Set.range fun g : G ↦ dist (g • x) y) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩

end OrbitDistBddBelow

section OrbitDistIsometric

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [_root_.MulAction G X] [IsIsometricSMul G X]

variable (G) in
/-- The orbital pseudometric on `MulAction.orbitRel.Quotient G X` induced by an isometric action
of $G$ on $X$, defined by
$\mathrm{orbitDist}_G([x], [y]) = \inf_{g \in G} \mathrm{dist}(g \cdot x, y)$. -/
@[expose] noncomputable def orbitDist (q₁ q₂ : orbitRel.Quotient G X) : ℝ :=
  Quotient.lift₂ (fun x y : X ↦ sInf (Set.range fun g : G ↦ dist (g • x) y))
    (fun _ _ x₂ y₂ hx hy ↦ by
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      let e : G ≃ G := (Equiv.mulRight a).trans (Equiv.mulLeft b⁻¹)
      have hfun : (fun g : G ↦ dist (g • (a • x₂)) (b • y₂)) =
          (fun k : G ↦ dist (k • x₂) y₂) ∘ e := by
        ext g
        change dist (g • (a • x₂)) (b • y₂) = dist ((b⁻¹ * (g * a)) • x₂) y₂
        rw [← dist_smul b⁻¹, mul_smul, mul_smul, inv_smul_smul]
      rw [hfun, e.surjective.range_comp]) q₁ q₂

/-- Evaluation of `PaperLib.MulAction.orbitDist` on quotient representatives $x, y \in X$. -/
theorem orbitDist_mk (x y : X) :
    orbitDist G (Quotient.mk (orbitRel G X) x) (Quotient.mk (orbitRel G X) y) =
      sInf (Set.range fun g : G ↦ dist (g • x) y) := rfl

/-- Definitional unfolding of `PaperLib.MulAction.orbitDist` as a `Quotient.lift₂` of orbital
infima. -/
theorem orbitDist_def (q₁ q₂ : orbitRel.Quotient G X) :
    orbitDist G q₁ q₂ =
      Quotient.lift₂ (fun x y : X ↦ sInf (Set.range fun g : G ↦ dist (g • x) y))
        (fun x₁ y₁ x₂ y₂ hx hy ↦ by
          change orbitDist G (Quotient.mk (orbitRel G X) x₁) (Quotient.mk (orbitRel G X) y₁) =
            orbitDist G (Quotient.mk (orbitRel G X) x₂) (Quotient.mk (orbitRel G X) y₂)
          rw [Quotient.sound hx, Quotient.sound hy]) q₁ q₂ := rfl

/-- On representatives $x, y \in X$, `PaperLib.MulAction.orbitDist` agrees with `Metric.infDist`
from $y$ to `MulAction.orbit G x`. -/
theorem orbitDist_mk_eq_infDist_orbit (x y : X) :
    orbitDist G (Quotient.mk (orbitRel G X) x) (Quotient.mk (orbitRel G X) y) =
      Metric.infDist y (orbit G x) := by
  have horb : (orbit G x).Nonempty := ⟨x, mem_orbit_self x⟩
  have himg : (dist y ·) '' orbit G x = Set.range fun g : G ↦ dist (g • x) y := by
    ext d; simp [orbit, dist_comm]
  rw [orbitDist_mk, ← himg]
  exact (Metric.isGLB_infDist horb).csInf_eq (horb.image _)

/-- For every $g \in G$, `PaperLib.MulAction.orbitDist` between $[x]$ and $[y]$ is bounded above by
$\mathrm{dist}(g \cdot x, y)$. -/
theorem orbitDist_mk_le_dist_smul (g : G) (x y : X) :
    orbitDist G (Quotient.mk (orbitRel G X) x) (Quotient.mk (orbitRel G X) y) ≤ dist (g • x) y :=
  csInf_le (bddBelow_range_dist_smul_left x y) (Set.mem_range_self g)

/-- `PaperLib.MulAction.orbitDist` is $1$-Lipschitz under the quotient projection:
$\mathrm{orbitDist}_G([x], [y]) \le \mathrm{dist}(x, y)$. -/
theorem orbitDist_mk_le_dist (x y : X) :
    orbitDist G (Quotient.mk (orbitRel G X) x) (Quotient.mk (orbitRel G X) y) ≤ dist x y := by
  simpa only [one_smul] using orbitDist_mk_le_dist_smul (1 : G) x y

/-- `PaperLib.MulAction.orbitDist` is nonnegative on all pairs of orbits. -/
theorem orbitDist_nonneg (q₁ q₂ : orbitRel.Quotient G X) : 0 ≤ orbitDist G q₁ q₂ := by
  refine Quotient.inductionOn₂ q₁ q₂ fun x y ↦ le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨_, rfl⟩; exact dist_nonneg

/-- `PaperLib.MulAction.orbitDist` vanishes on equal orbits. -/
@[simp, grind =]
theorem orbitDist_self (q : orbitRel.Quotient G X) : orbitDist G q q = 0 :=
  Quotient.inductionOn q fun x ↦
    le_antisymm ((orbitDist_mk_le_dist (G := G) x x).trans_eq (dist_self x)) (orbitDist_nonneg _ _)

/-- `PaperLib.MulAction.orbitDist` is symmetric. -/
theorem orbitDist_comm (q₁ q₂ : orbitRel.Quotient G X) :
    orbitDist G q₁ q₂ = orbitDist G q₂ q₁ := by
  refine Quotient.inductionOn₂ q₁ q₂ fun x y ↦ ?_
  rw [orbitDist_mk, orbitDist_mk]
  have hfun : (fun g : G ↦ dist (g • x) y) = (fun k : G ↦ dist (k • y) x) ∘ Equiv.inv G := by
    ext g
    simp only [Function.comp_apply, Equiv.inv_apply]
    rw [← dist_smul g⁻¹, inv_smul_smul, dist_comm]
  rw [hfun, (Equiv.inv G).surjective.range_comp]

/-- `PaperLib.MulAction.orbitDist` satisfies the triangle inequality on
`MulAction.orbitRel.Quotient G X`. -/
theorem orbitDist_triangle (q₁ q₂ q₃ : orbitRel.Quotient G X) :
    orbitDist G q₁ q₃ ≤ orbitDist G q₁ q₂ + orbitDist G q₂ q₃ := by
  refine Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z ↦ ?_
  rw [← sub_le_iff_le_add']
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨h, rfl⟩
  rw [sub_le_comm]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨g, rfl⟩
  rw [sub_le_iff_le_add]
  calc
    orbitDist G (Quotient.mk (orbitRel G X) x) (Quotient.mk (orbitRel G X) z)
      ≤ dist ((h * g) • x) z := orbitDist_mk_le_dist_smul (h * g) x z
    _ = dist (h • (g • x)) z := by rw [mul_smul]
    _ ≤ dist (h • (g • x)) (h • y) + dist (h • y) z := dist_triangle _ _ _
    _ = dist (g • x) y + dist (h • y) z := by rw [dist_smul]

/-- Open-ball submetry property: the quotient image of any open ball $B(x_0, r) \subseteq X$ equals
the open `PaperLib.MulAction.orbitDist`-ball of radius $r$ around $[x_0]$. -/
theorem image_quotientMk_ball (x₀ : X) (r : ℝ) :
    Quotient.mk (orbitRel G X) '' Metric.ball x₀ r =
      {q : orbitRel.Quotient G X | orbitDist G q (Quotient.mk (orbitRel G X) x₀) < r} := by
  ext q
  refine Quotient.inductionOn q fun x ↦ ?_
  simp only [Set.mem_image, Metric.mem_ball, Set.mem_ofPred_eq, orbitDist_mk,
    csInf_lt_iff (bddBelow_range_dist_smul_left (G := G) x x₀) (Set.range_nonempty _),
    Set.mem_range, exists_exists_eq_and]
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ⟨g • x, hg, orbitRel.Quotient.quotient_smul_eq⟩⟩
  rintro ⟨y, hy, hxy⟩
  obtain ⟨g, rfl⟩ := Quotient.exact hxy
  exact ⟨g, hy⟩

variable (G X) in
/-- The `PseudoMetricSpace` structure on `MulAction.orbitRel.Quotient G X` with distance
`PaperLib.MulAction.orbitDist`, constructed via `PseudoMetricSpace.replaceTopology` so its
underlying topology is definitionally `instTopologicalSpaceQuotient`. -/
@[expose, instance_reducible]
noncomputable def orbitRelQuotientPseudoMetricSpace : PseudoMetricSpace (orbitRel.Quotient G X) :=
  @PseudoMetricSpace.replaceTopology (orbitRel.Quotient G X) instTopologicalSpaceQuotient
    { dist := orbitDist G
      dist_self := orbitDist_self
      dist_comm := orbitDist_comm
      dist_triangle := orbitDist_triangle }
    (by
      let π : X → orbitRel.Quotient G X := Quotient.mk (orbitRel G X)
      refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
      refine isOpen_coinduced.trans <|
        Metric.isOpen_iff.trans <| Iff.trans ?_
          (@Metric.isOpen_iff (orbitRel.Quotient G X)
            { dist := orbitDist G
              dist_self := orbitDist_self
              dist_comm := orbitDist_comm
              dist_triangle := orbitDist_triangle } U).symm
      constructor
      · intro hU q hq
        refine Quotient.inductionOn q (fun x hx ↦ ?_) hq
        obtain ⟨ε, hε, hball⟩ := hU x hx
        refine ⟨ε, hε, fun q' hq' ↦ ?_⟩
        have hlt : orbitDist G q' (π x) < ε := hq'
        have hmem : q' ∈ π '' Metric.ball x ε := (image_quotientMk_ball (G := G) x ε).symm ▸ hlt
        rcases hmem with ⟨y, hy, rfl⟩
        exact hball hy
      · intro hU x hx
        obtain ⟨ε, hε, hball⟩ := hU (π x) hx
        refine ⟨ε, hε, fun y hy ↦ hball ?_⟩
        exact (orbitDist_mk_le_dist (G := G) y x).trans_lt (Metric.mem_ball.mp hy))

/-- The distance function of `PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace` is
`PaperLib.MulAction.orbitDist`. -/
theorem orbitRelQuotientPseudoMetricSpace_dist (q₁ q₂ : orbitRel.Quotient G X) :
    @dist (orbitRel.Quotient G X) (orbitRelQuotientPseudoMetricSpace G X).toDist q₁ q₂ =
      orbitDist G q₁ q₂ := rfl

/-- The topological space underlying `PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace` is
definitionally equal to `instTopologicalSpaceQuotient`. -/
theorem orbitRelQuotientPseudoMetricSpace_toTopologicalSpace :
    (orbitRelQuotientPseudoMetricSpace G X).toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceQuotient := rfl

/-- For an isometric action of a group $G$ on a pseudometric space $X$,
`PaperLib.MulAction.orbitDist` between the orbits of $x$ and $y$ vanishes if and only if $y$ lies
in the closure of `MulAction.orbit G x`. -/
theorem orbitDist_mk_eq_zero_iff (x y : X) :
    orbitDist G (Quotient.mk (orbitRel G X) x) (Quotient.mk (orbitRel G X) y) = 0 ↔
      y ∈ closure (orbit G x) := by
  have horb : (orbit G x).Nonempty := ⟨x, mem_orbit_self x⟩
  rw [orbitDist_mk_eq_infDist_orbit, ← Metric.mem_closure_iff_infDist_zero horb]

/-- For an isometric action of a group $G$ on a pseudometric space $X$,
`PaperLib.MulAction.orbitDist` separates distinct orbits if and only if every `G`-orbit in $X$ is
closed. -/
theorem forall_orbitDist_eq_zero_imp_eq_iff :
    (∀ q₁ q₂ : orbitRel.Quotient G X, orbitDist G q₁ q₂ = 0 → q₁ = q₂) ↔
      ∀ x : X, IsClosed (orbit G x) := by
  refine ⟨fun h x ↦ isClosed_of_closure_subset fun y hy ↦ ?_, fun hclosed q₁ q₂ ↦ ?_⟩
  · have hq : Quotient.mk (orbitRel G X) x = Quotient.mk (orbitRel G X) y :=
      h _ _ ((orbitDist_mk_eq_zero_iff x y).mpr hy)
    exact Quotient.exact hq.symm
  · refine Quotient.inductionOn₂ q₁ q₂ fun x y h0 ↦ ?_
    have hy : y ∈ orbit G x :=
      (hclosed x).closure_eq ▸ (orbitDist_mk_eq_zero_iff x y).mp h0
    exact (Quotient.sound hy).symm

variable (G X) in
/-- The `MetricSpace` structure on `MulAction.orbitRel.Quotient G X` with distance
`PaperLib.MulAction.orbitDist` induced by an isometric action of a group $G$ on a pseudometric
space $X$ whose orbits are all closed, with underlying topology definitionally
`instTopologicalSpaceQuotient`. -/
@[expose, instance_reducible]
noncomputable def orbitRelQuotientMetricSpaceOfIsClosedOrbit
    (hclosed : ∀ x : X, IsClosed (orbit G x)) : MetricSpace (orbitRel.Quotient G X) :=
  { orbitRelQuotientPseudoMetricSpace G X with
    eq_of_dist_eq_zero := fun {q₁ q₂} h ↦
      forall_orbitDist_eq_zero_imp_eq_iff.mpr hclosed q₁ q₂ h }

/-- The underlying `PseudoMetricSpace` of
`PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit` is definitionally
`PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace`. -/
theorem orbitRelQuotientMetricSpaceOfIsClosedOrbit_toPseudoMetricSpace
    (hclosed : ∀ x : X, IsClosed (orbit G x)) :
    (orbitRelQuotientMetricSpaceOfIsClosedOrbit G X hclosed).toPseudoMetricSpace =
      orbitRelQuotientPseudoMetricSpace G X := rfl

/-- The distance function of `PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit` is
`PaperLib.MulAction.orbitDist`. -/
theorem orbitRelQuotientMetricSpaceOfIsClosedOrbit_dist
    (hclosed : ∀ x : X, IsClosed (orbit G x)) (q₁ q₂ : orbitRel.Quotient G X) :
    @dist (orbitRel.Quotient G X)
        (orbitRelQuotientMetricSpaceOfIsClosedOrbit G X hclosed).toDist q₁ q₂ =
      orbitDist G q₁ q₂ := rfl

/-- The topological space underlying
`PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit` is definitionally equal to
`instTopologicalSpaceQuotient`. -/
theorem orbitRelQuotientMetricSpaceOfIsClosedOrbit_toTopologicalSpace
    (hclosed : ∀ x : X, IsClosed (orbit G x)) :
    (orbitRelQuotientMetricSpaceOfIsClosedOrbit G X hclosed).toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceQuotient := rfl

/-- If a group $G$ acts by isometries on a complete pseudometric space $X$, then the orbit space
`MulAction.orbitRel.Quotient G X` is complete under
`PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace`. -/
theorem completeSpace_orbitRelQuotient_of_isIsometricSMul [CompleteSpace X] :
    @CompleteSpace (orbitRel.Quotient G X)
      (orbitRelQuotientPseudoMetricSpace G X).toUniformSpace := by
  refine @Metric.complete_of_convergent_controlled_sequences (orbitRel.Quotient G X)
    (orbitRelQuotientPseudoMetricSpace G X) (fun n ↦ (1 / 2 : ℝ) ^ n)
    (fun n ↦ by positivity) fun u hu ↦ ?_
  have hstep : ∀ n : ℕ, ∃ h : G, dist (h • (u (n + 1)).out) (u n).out < (1 / 2 : ℝ) ^ n := by
    intro n
    have hlt : orbitDist G (Quotient.mk (orbitRel G X) (u (n + 1)).out)
        (Quotient.mk (orbitRel G X) (u n).out) < (1 / 2 : ℝ) ^ n := by
      rw [Quotient.out_eq, Quotient.out_eq, orbitDist_comm]
      exact hu n n (n + 1) le_rfl (Nat.le_succ n)
    rw [orbitDist_mk,
      csInf_lt_iff (bddBelow_range_dist_smul_left _ _) (Set.range_nonempty _)] at hlt
    rcases hlt with ⟨_, ⟨h, rfl⟩, hh⟩
    exact ⟨h, hh⟩
  choose h hh using hstep
  let γ : ℕ → G := fun n ↦ Nat.rec 1 (fun k gk ↦ gk * h k) n
  let x : ℕ → X := fun n ↦ γ n • (u n).out
  have hx_step : ∀ n : ℕ, dist (x n) (x (n + 1)) ≤ 1 * (1 / 2 : ℝ) ^ n := fun n ↦ by
    have hγ : γ (n + 1) = γ n * h n := rfl
    calc
      dist (x n) (x (n + 1))
        = dist (γ n • (u n).out) ((γ n * h n) • (u (n + 1)).out) := by rw [← hγ]
      _ = dist (γ n • (u n).out) (γ n • (h n • (u (n + 1)).out)) := by rw [mul_smul]
      _ = dist (h n • (u (n + 1)).out) (u n).out := by rw [dist_smul, dist_comm]
      _ ≤ 1 * (1 / 2 : ℝ) ^ n := by linarith [hh n]
  obtain ⟨x_lim, hx_lim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) hx_step)
  have hmk : (fun n ↦ Quotient.mk (orbitRel G X) (x n)) = u :=
    funext fun n ↦ orbitRel.Quotient.quotient_smul_eq.trans (Quotient.out_eq (u n))
  exact ⟨Quotient.mk (orbitRel G X) x_lim,
    hmk ▸ (continuous_quotient_mk'.tendsto x_lim).comp hx_lim⟩

end OrbitDistIsometric

section OrbitDistCompact

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [PseudoMetricSpace X]
  [_root_.MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]

/-- Compactness of $G$ guarantees that `PaperLib.MulAction.orbitDist` on representatives
$x, y \in X$ is attained at some group element $g \in G$. -/
theorem exists_dist_smul_eq_orbitDist (x y : X) :
    ∃ g : G, dist (g • x) y =
      orbitDist G (Quotient.mk (orbitRel G X) x) (Quotient.mk (orbitRel G X) y) :=
  (isCompact_range ((continuous_id.smul continuous_const).dist continuous_const)).sInf_mem
    (Set.range_nonempty _)

/-- Closed-ball submetry property: for a continuous isometric action of a compact group $G$, the
quotient image of any closed ball $\overline{B}(x_0, r) \subseteq X$ equals the closed
`PaperLib.MulAction.orbitDist`-ball of radius $r$ around $[x_0]$. -/
theorem image_quotientMk_closedBall (x₀ : X) (r : ℝ) :
    Quotient.mk (orbitRel G X) '' Metric.closedBall x₀ r =
      {q : orbitRel.Quotient G X | orbitDist G q (Quotient.mk (orbitRel G X) x₀) ≤ r} := by
  ext q
  refine Quotient.inductionOn q fun x ↦ ?_
  simp only [Set.mem_image, Metric.mem_closedBall, Set.mem_ofPred_eq]
  refine ⟨?_, fun hle ↦
    let ⟨g, hg⟩ := exists_dist_smul_eq_orbitDist (G := G) x x₀
    ⟨g • x, hg.trans_le hle, orbitRel.Quotient.quotient_smul_eq⟩⟩
  rintro ⟨y, hy, hxy⟩
  obtain ⟨g, rfl⟩ := Quotient.exact hxy
  exact (orbitDist_mk_le_dist_smul g x x₀).trans hy

/-- If a compact group $G$ acts continuously and by isometries on a proper pseudometric space $X$,
then `MulAction.orbitRel.Quotient G X` is proper under
`PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace`. -/
theorem properSpace_orbitRelQuotient_of_isIsometricSMul [ProperSpace X] :
    @ProperSpace (orbitRel.Quotient G X) (orbitRelQuotientPseudoMetricSpace G X) :=
  @ProperSpace.mk (orbitRel.Quotient G X) (orbitRelQuotientPseudoMetricSpace G X) <|
    fun q r ↦ Quotient.inductionOn q fun x₀ ↦ by
      have hball : @Metric.closedBall (orbitRel.Quotient G X)
          (orbitRelQuotientPseudoMetricSpace G X) (Quotient.mk (orbitRel G X) x₀) r =
          Quotient.mk (orbitRel G X) '' Metric.closedBall x₀ r :=
        (image_quotientMk_closedBall (G := G) x₀ r).symm
      rw [hball]
      exact (isCompact_closedBall x₀ r).image continuous_quotient_mk'

end OrbitDistCompact

section OrbitDistMetric

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MetricSpace X]
  [_root_.MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]

/-- For a continuous isometric action of a compact group $G$ on a metric space $X$,
`PaperLib.MulAction.orbitDist` vanishes if and only if the two orbits coincide. -/
@[simp, grind =]
theorem orbitDist_eq_zero_iff {q₁ q₂ : orbitRel.Quotient G X} :
    orbitDist G q₁ q₂ = 0 ↔ q₁ = q₂ := by
  refine ⟨Quotient.inductionOn₂ q₁ q₂ fun x y h ↦ ?_, fun h ↦ h ▸ orbitDist_self q₁⟩
  obtain ⟨g, hg⟩ := exists_dist_smul_eq_orbitDist (G := G) x y
  exact (dist_eq_zero.mp (hg.trans h)) ▸ orbitRel.Quotient.quotient_smul_eq.symm

variable (G X) in
/-- The `MetricSpace` structure on `MulAction.orbitRel.Quotient G X` with distance
`PaperLib.MulAction.orbitDist` for a continuous isometric action of a compact group $G$ on a metric
space $X$, whose underlying topology is definitionally `instTopologicalSpaceQuotient`. -/
@[expose, instance_reducible]
noncomputable def orbitRelQuotientMetricSpace : MetricSpace (orbitRel.Quotient G X) :=
  { orbitRelQuotientPseudoMetricSpace G X with
    eq_of_dist_eq_zero := fun {q₁ q₂} h ↦
      (orbitDist_eq_zero_iff (G := G) (q₁ := q₁) (q₂ := q₂)).mp h }

/-- The underlying `PseudoMetricSpace` of `PaperLib.MulAction.orbitRelQuotientMetricSpace` is
definitionally `PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace`. -/
theorem orbitRelQuotientMetricSpace_toPseudoMetricSpace :
    (orbitRelQuotientMetricSpace G X).toPseudoMetricSpace =
      orbitRelQuotientPseudoMetricSpace G X := rfl

/-- The distance function of `PaperLib.MulAction.orbitRelQuotientMetricSpace` is
`PaperLib.MulAction.orbitDist`. -/
theorem orbitRelQuotientMetricSpace_dist (q₁ q₂ : orbitRel.Quotient G X) :
    @dist (orbitRel.Quotient G X) (orbitRelQuotientMetricSpace G X).toDist q₁ q₂ =
      orbitDist G q₁ q₂ := rfl

/-- The topological space underlying `PaperLib.MulAction.orbitRelQuotientMetricSpace` is
definitionally equal to `instTopologicalSpaceQuotient`. -/
theorem orbitRelQuotientMetricSpace_toTopologicalSpace :
    (orbitRelQuotientMetricSpace G X).toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceQuotient := rfl

end OrbitDistMetric

/-! ### General metrizability, complete metrizability, and Polishness -/

section Metrizability

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [_root_.MulAction G X] [ContinuousSMul G X]

/-- The orbit space `MulAction.orbitRel.Quotient G X` of a pseudometrizable space $X$ under a
continuous action of a compact group $G$ is pseudometrizable. -/
theorem pseudoMetrizableSpace_orbitRelQuotient [TopologicalSpace.PseudoMetrizableSpace X] :
    TopologicalSpace.PseudoMetrizableSpace (orbitRel.Quotient G X) := by
  let m₀ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  let mQ : PseudoMetricSpace (orbitRel.Quotient G X) :=
    @orbitRelQuotientPseudoMetricSpace G X _ (@supDistPseudoMetricSpace G X _ _ _ m₀ _ ‹_›) _
      (@isIsometricSMul_supDist G X _ _ _ m₀ _ ‹_›)
  exact @PseudoEMetricSpace.pseudoMetrizableSpace (orbitRel.Quotient G X) mQ.toPseudoEMetricSpace

/-- The orbit space `MulAction.orbitRel.Quotient G X` of a metrizable space $X$ under a continuous
action of a compact group $G$ is metrizable. -/
theorem metrizableSpace_orbitRelQuotient [TopologicalSpace.MetrizableSpace X] :
    TopologicalSpace.MetrizableSpace (orbitRel.Quotient G X) := by
  let m₀ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let mQ : MetricSpace (orbitRel.Quotient G X) :=
    @orbitRelQuotientMetricSpace G X _ _ _ (@supDistMetricSpace G X _ _ _ m₀ _ ‹_›) _ ‹_›
      (@isIsometricSMul_supDist G X _ _ _ m₀.toPseudoMetricSpace _ ‹_›)
  exact @EMetricSpace.metrizableSpace (orbitRel.Quotient G X) mQ.toEMetricSpace

/-- The orbit space `MulAction.orbitRel.Quotient G X` of a completely pseudometrizable space $X$
under a continuous action of a compact group $G$ is completely pseudometrizable. -/
theorem isCompletelyPseudoMetrizableSpace_orbitRelQuotient
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace X] :
    TopologicalSpace.IsCompletelyPseudoMetrizableSpace (orbitRel.Quotient G X) := by
  let m₀ : PseudoMetricSpace X := TopologicalSpace.completelyPseudoMetrizableMetric X
  let m₁ : PseudoMetricSpace X := @supDistPseudoMetricSpace G X _ _ _ m₀ _ ‹_›
  have hIso : @IsIsometricSMul G X m₁.toPseudoEMetricSpace _ :=
    @isIsometricSMul_supDist G X _ _ _ m₀ _ ‹_›
  have hc₁ : @CompleteSpace X m₁.toUniformSpace :=
    @completeSpace_supDist G X _ _ _ m₀ _ ‹_›
      (TopologicalSpace.complete_completelyPseudoMetrizableMetric X)
  exact ⟨⟨@orbitRelQuotientPseudoMetricSpace G X _ m₁ _ hIso, rfl,
    @completeSpace_orbitRelQuotient_of_isIsometricSMul G X _ m₁ _ hIso hc₁⟩⟩

/-- The orbit space `MulAction.orbitRel.Quotient G X` of a completely metrizable space $X$ under a
continuous action of a compact group $G$ is completely metrizable. -/
theorem isCompletelyMetrizableSpace_orbitRelQuotient
    [TopologicalSpace.IsCompletelyMetrizableSpace X] :
    TopologicalSpace.IsCompletelyMetrizableSpace (orbitRel.Quotient G X) := by
  let m₀ : MetricSpace X := TopologicalSpace.completelyMetrizableMetric X
  let m₁ : MetricSpace X := @supDistMetricSpace G X _ _ _ m₀ _ ‹_›
  have hIso : @IsIsometricSMul G X m₁.toPseudoEMetricSpace _ :=
    @isIsometricSMul_supDist G X _ _ _ m₀.toPseudoMetricSpace _ ‹_›
  have hc₁ : @CompleteSpace X m₁.toUniformSpace :=
    @completeSpace_supDist G X _ _ _ m₀.toPseudoMetricSpace _ ‹_›
      (TopologicalSpace.complete_completelyMetrizableMetric X)
  exact ⟨⟨@orbitRelQuotientMetricSpace G X _ _ _ m₁ _ ‹_› hIso, rfl,
    @completeSpace_orbitRelQuotient_of_isIsometricSMul G X _ m₁.toPseudoMetricSpace _ hIso hc₁⟩⟩

/-- The orbit space `MulAction.orbitRel.Quotient G X` of a Polish space $X$ under a continuous
action of a compact group $G$ is Polish. -/
theorem polishSpace_orbitRelQuotient [PolishSpace X] : PolishSpace (orbitRel.Quotient G X) :=
  { toSecondCountableTopology := ContinuousConstSMul.secondCountableTopology
    toIsCompletelyMetrizableSpace := isCompletelyMetrizableSpace_orbitRelQuotient }

end Metrizability

/-! ### Positive domain-authentic witness: $\mathbb{Z}^\times$ acting on $\mathbb{R}$ -/

/-- The group of integer units $\mathbb{Z}^\times = \{\pm 1\}$ acts by isometries on any additive
group equipped with a bi-translation-invariant extended pseudometric. -/
scoped instance instIsIsometricSMulUnitsInt {E : Type*} [AddGroup E] [PseudoEMetricSpace E]
    [IsIsometricVAdd E E] [IsIsometricVAdd Eᵃᵒᵖ E] : IsIsometricSMul ℤˣ E where
  isometry_smul u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · have hact : (fun x : E ↦ (1 : ℤˣ) • x) = id := by ext x; simp
      exact hact ▸ isometry_id
    · have hact : (fun x : E ↦ (-1 : ℤˣ) • x) = Neg.neg := by ext x; simp [Units.smul_def]
      exact hact ▸ isometry_neg

/-- On $\mathbb{R} / \mathbb{Z}^\times$, `PaperLib.MulAction.orbitDist` between the sign orbits of
$x, y \in \mathbb{R}$ equals $| |x| - |y| |$. -/
theorem orbitDist_units_int_real_mk (x y : ℝ) :
    orbitDist ℤˣ (Quotient.mk (orbitRel ℤˣ ℝ) x) (Quotient.mk (orbitRel ℤˣ ℝ) y) =
      |(|x| - |y|)| := by
  refine le_antisymm ?_ ?_
  · rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · exact (orbitDist_mk_le_dist_smul (1 : ℤˣ) x y).trans_eq
        (by simp [Real.dist_eq, abs_of_nonneg hx, abs_of_nonneg hy])
    · refine (orbitDist_mk_le_dist_smul (-1 : ℤˣ) x y).trans_eq ?_
      rw [Units.neg_smul, one_smul, Real.dist_eq, abs_of_nonneg hx, abs_of_nonpos hy]
      simpa only [sub_neg_eq_add, ← neg_add'] using abs_neg (x + y)
    · exact (orbitDist_mk_le_dist_smul (-1 : ℤˣ) x y).trans_eq
        (by simp [Units.neg_smul, Real.dist_eq, abs_of_nonpos hx, abs_of_nonneg hy])
    · refine (orbitDist_mk_le_dist_smul (1 : ℤˣ) x y).trans_eq ?_
      rw [one_smul, Real.dist_eq, abs_of_nonpos hx, abs_of_nonpos hy]
      simpa only [neg_sub_neg] using abs_sub_comm x y
  · rw [orbitDist_mk]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    have habs : |u • x| = |x| := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.neg_smul]
    rw [Real.dist_eq, ← habs]
    exact abs_abs_sub_abs_le_abs_sub (u • x) y

/-- Scoped nontriviality instance for the sign-orbit quotient $\mathbb{R} / \mathbb{Z}^\times$. -/
scoped instance instNontrivialOrbitRelQuotientUnitsIntReal :
    Nontrivial (orbitRel.Quotient ℤˣ ℝ) :=
  nontrivial_orbitRelQuotient_units_int_real

/-- The sign-orbit quotient $\mathbb{R} / \mathbb{Z}^\times$ is a Polish space. -/
theorem polishSpace_orbitRelQuotient_units_int_real : PolishSpace (orbitRel.Quotient ℤˣ ℝ) :=
  polishSpace_orbitRelQuotient

/-- The sign-orbit quotient $\mathbb{R} / \mathbb{Z}^\times$ is metrically proper under
`PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace`. -/
theorem properSpace_orbitRelQuotient_units_int_real :
    @ProperSpace (orbitRel.Quotient ℤˣ ℝ) (orbitRelQuotientPseudoMetricSpace ℤˣ ℝ) :=
  properSpace_orbitRelQuotient_of_isIsometricSMul

end PaperLib.MulAction

/-! ### Negative domain-authentic witness: $\mathbb{Q}$ acting by translation on $\mathbb{R}$ -/

namespace PaperLib.AddAction

open _root_.AddAction
open scoped PaperLib.AddAction

/-- In the rational translation quotient $\mathbb{R} / \mathbb{Q}$, the orbits of $0$ and
$\sqrt{2}$ are distinct. -/
theorem quotientMk_rat_real_zero_ne_sqrt_two :
    Quotient.mk (orbitRel ℚ ℝ) (0 : ℝ) ≠
      Quotient.mk (orbitRel ℚ ℝ) (Real.sqrt 2) := fun h ↦
  let ⟨q, hq⟩ := Quotient.exact h.symm
  irrational_sqrt_two ⟨q, by simpa [vadd_rat_real_def] using hq⟩

/-- Scoped nontriviality instance for the rational translation quotient
$\mathbb{R} / \mathbb{Q}$. -/
scoped instance instNontrivialOrbitRelQuotientRatReal :
    Nontrivial (orbitRel.Quotient ℚ ℝ) :=
  ⟨Quotient.mk (orbitRel ℚ ℝ) (0 : ℝ),
    Quotient.mk (orbitRel ℚ ℝ) (Real.sqrt 2), quotientMk_rat_real_zero_ne_sqrt_two⟩

/-- The orbit space $\mathbb{R} / \mathbb{Q}$ of rational translation on $\mathbb{R}$ is nontrivial,
witnessed by the distinct orbits of $0$ and $\sqrt{2}$. -/
theorem nontrivial_orbitRelQuotient_rat_real : Nontrivial (orbitRel.Quotient ℚ ℝ) :=
  inferInstance

/-- Because every $\mathbb{Q}$-orbit is dense in $\mathbb{R}$, the quotient topology on
$\mathbb{R} / \mathbb{Q}$ is indiscrete. -/
theorem indiscreteTopology_orbitRelQuotient_rat_real :
    IndiscreteTopology (orbitRel.Quotient ℚ ℝ) where
  eq_top := TopologicalSpace.ext_iff.mpr fun W ↦ by
    rw [TopologicalSpace.isOpen_top_iff]
    refine ⟨fun hW ↦ ?_, ?_⟩
    · rcases W.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
      · exact .inl rfl
      · right
        refine Quotient.inductionOn w₀ (fun x₀ hx₀ ↦ Set.eq_univ_of_forall fun z ↦ ?_) hw₀
        refine Quotient.inductionOn z fun y ↦ ?_
        let π : ℝ → orbitRel.Quotient ℚ ℝ := Quotient.mk (orbitRel ℚ ℝ)
        let V : Set ℝ := (fun u : ℝ ↦ u + y) ⁻¹' (π ⁻¹' W)
        have hV_open : IsOpen V :=
          (hW.preimage continuous_quotient_mk').preimage (continuous_id.add continuous_const)
        have hV_ne : V.Nonempty := ⟨x₀ - y, by simpa [V, π, sub_add_cancel] using hx₀⟩
        obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hV_open hV_ne
        have hmem : π (q +ᵥ y) ∈ W := by simpa [V, π, vadd_rat_real_def] using hq
        exact orbitRel.Quotient.quotient_vadd_eq (g := q) (a := y) ▸ hmem
    · rintro (rfl | rfl)
      exacts [isOpen_empty, isOpen_univ]

/-- For rational translation on $\mathbb{R}$, the infimal orbital distance
$\inf_{q \in \mathbb{Q}} \mathrm{dist}(q + x, y)$ vanishes identically for all
$x, y \in \mathbb{R}$. -/
theorem csInf_range_dist_vadd_rat_real (x y : ℝ) :
    sInf (Set.range fun q : ℚ ↦ dist (q +ᵥ x) y) = 0 := by
  refine le_antisymm (not_lt.mp fun hpos ↦ ?_)
    (le_csInf (Set.range_nonempty _) fun _ ⟨_, h⟩ ↦ h ▸ dist_nonneg)
  let ε : ℝ := sInf (Set.range fun q : ℚ ↦ dist (q +ᵥ x) y)
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open
    (Metric.isOpen_ball (x := y - x) (ε := ε)) (Metric.nonempty_ball.mpr hpos)
  have hdist : dist (q +ᵥ x) y = dist (q : ℝ) (y - x) := by
    rw [vadd_rat_real_def, Real.dist_eq, Real.dist_eq]
    exact congr_arg abs (by ring)
  have hle : ε ≤ dist (q +ᵥ x) y :=
    csInf_le ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ dist_nonneg⟩ (Set.mem_range_self q)
  exact (hle.trans_lt (hdist ▸ Metric.mem_ball.mp hq)).false

/-- Because $\mathbb{R} / \mathbb{Q}$ is nontrivial and carries the indiscrete topology, it is not
Hausdorff. -/
theorem not_t2Space_orbitRelQuotient_rat_real :
    ¬ T2Space (orbitRel.Quotient ℚ ℝ) := by
  intro hT2
  have : Subsingleton (orbitRel.Quotient ℚ ℝ) :=
    subsingleton_iff_indiscreteTopology.mpr indiscreteTopology_orbitRelQuotient_rat_real
  exact false_of_nontrivial_of_subsingleton (orbitRel.Quotient ℚ ℝ)

/-- Because $\mathbb{Q}$ is non-compact with dense orbits in $\mathbb{R}$, the orbit space
$\mathbb{R} / \mathbb{Q}$ fails to be metrizable despite $\mathbb{Q}$ acting continuously and by
isometries on the Polish metric space $\mathbb{R}$. -/
theorem not_metrizableSpace_orbitRelQuotient_rat_real :
    ¬ TopologicalSpace.MetrizableSpace (orbitRel.Quotient ℚ ℝ) := fun hM ↦
  not_t2Space_orbitRelQuotient_rat_real (@TopologicalSpace.t2Space_of_metrizableSpace _ _ hM)

/-- The orbit space $\mathbb{R} / \mathbb{Q}$ of rational translation on $\mathbb{R}$ is not
Polish. -/
theorem not_polishSpace_orbitRelQuotient_rat_real :
    ¬ PolishSpace (orbitRel.Quotient ℚ ℝ) := fun hP ↦
  have : TopologicalSpace.IsCompletelyMetrizableSpace (orbitRel.Quotient ℚ ℝ) :=
    hP.toIsCompletelyMetrizableSpace
  not_metrizableSpace_orbitRelQuotient_rat_real inferInstance

end PaperLib.AddAction
