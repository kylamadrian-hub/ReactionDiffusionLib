/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import PaperLib.Topology.FixedPoint.Kakutani

import Mathlib.Topology.Algebra.Group.Pointwise
import PaperLib.Topology.FixedPoint.FanGlicksberg

/-!
# Graph Adherence, Hemicontinuity Gluing, and Himmelberg's Fixed-Point Theorem

This module develops correspondence graph adherence, Yuan's zero-neighborhood adherence lemma,
Zheng's compact-sum upper-hemicontinuity lemma, piecewise gluing and arbitrary indexed product
stability for upper and lower hemicontinuous correspondences, and Himmelberg's fixed-point theorem
(1972) on non-compact convex subsets of Hausdorff locally convex real topological vector spaces.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.correspondenceAdherenceOn`: graph adherence of a correspondence `Φ : X → Set Y`
  relative to `(S, M)`.

## Main results

- `PaperLib.mem_correspondenceAdherenceOn_iff_mem_closure_subspace`,
  `PaperLib.closure_inter_subset_correspondenceAdherenceOn`,
  `PaperLib.mem_closure_of_forall_nhds_zero_add`,
  `PaperLib.mem_correspondenceAdherenceOn_of_forall_nhds_zero`,
  `PaperLib.mem_correspondenceAdherenceOn_univ_of_forall_nhds_zero`: graph adherence and Yuan's
  zero-neighborhood adherence lemma.
- `PaperLib.IsCompact.sub_isClosed`,
  `PaperLib.UpperHemicontinuousOn.add_isClosed_inter_isCompact`,
  `PaperLib.UpperHemicontinuous.add_isClosed_inter_isCompact`,
  `PaperLib.closure_add_eq_closure_add_closure_of_isCompact_closure`: Zheng's compact-sum upper
  hemicontinuity and closure additivity for sets with compact closure.
- `PaperLib.UpperHemicontinuousOn.ite_of_isOpen`, `PaperLib.UpperHemicontinuous.ite_of_isOpen`,
  `PaperLib.LowerHemicontinuousOn.ite_of_isClosed`,
  `PaperLib.LowerHemicontinuous.ite_of_isClosed`,
  `PaperLib.hasClosedGraphOn_pi_of_upperHemicontinuousOn`,
  `PaperLib.upperHemicontinuousOn_pi_of_isCompact`, `PaperLib.LowerHemicontinuousOn.pi`,
  `PaperLib.LowerHemicontinuous.pi`: piecewise gluing and indexed product stability for upper
  and lower hemicontinuity.
- `PaperLib.exists_approx_fixedPt_of_upperHemicontinuousOn_of_subset_isCompact`,
  `PaperLib.exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn_of_subset_isCompact`,
  `PaperLib.exists_isKakutaniFixedPtOn_of_subset_isCompact`,
  `PaperLib.exists_isFixedPt_of_mapsTo_isCompact`: Himmelberg's fixed-point theorem for
  compact-range correspondences on non-compact convex sets and its single-valued specialization,
  together with non-compact interval and sharpness witnesses
  (`PaperLib.exists_isKakutaniFixedPtOn_Ici_Icc_inv_add_one`,
  `PaperLib.not_exists_isKakutaniFixedPtOn_Ici_add_one`,
  `PaperLib.not_exists_isCompact_subset_Ici_add_one`).

## References

- C. J. Himmelberg, *Fixed points of compact multifunctions*, J. Math. Anal. Appl. **38** (1972),
  205–207, `doi:10.1016/0022-247x(72)90128-x`.
- K. Fan, *Fixed-point and Minimax Theorems in Locally Convex Topological Linear Spaces*, Proc.
  Natl. Acad. Sci. **38** (1952), 121–126, `doi:10.1073/pnas.38.2.121`.
- P. Deguire, K.-K. Tan, and G. X.-Z. Yuan, *The study of maximal elements, fixed points for
  Φ-majorized mappings and their applications to minimax and variational inequalities in product
  topological spaces*, Nonlinear Anal. **37** (1999), 933–951,
  `doi:10.1016/s0362-546x(98)00084-4`.
- N. Bourbaki, *Topological Vector Spaces. Chapters 1–5*, Springer-Verlag, Berlin, 1987,
  `doi:10.1007/978-3-642-61715-7`, `ISBN 3-540-13627-4`, `MR910295`.
- K. C. Border, *Fixed Point Theorems with Applications to Economics and Game Theory*, Cambridge
  Univ. Press, 1985, `doi:10.1017/cbo9780511625756`, `ISBN 978-0-521-26564-5`.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer, New York, 2003,
  `doi:10.1007/978-0-387-21593-8`, `ISBN 978-1-4419-1805-5`.

## Tags

Himmelberg fixed-point theorem, upper hemicontinuity, lower hemicontinuity, graph adherence,
locally convex space
-/

public section

namespace PaperLib

section CorrespondenceAdherence

open Filter Topology
open scoped Pointwise

/-- Let $X$ and $Y$ be topological spaces, $S \subseteq X$, $M \subseteq Y$, and
$\Phi : X \to \mathcal{P}(Y)$. The graph adherence of $\Phi$ at $x \in X$ relative to $(S, M)$ is
$\{y \in M \mid (x, y) \in \overline{\{(x', y') \in S \times M \mid y' \in \Phi(x')\}}\}$. -/
@[expose]
def correspondenceAdherenceOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (M : Set Y) (Φ : X → Set Y) (x : X) : Set Y :=
  {y ∈ M | (x, y) ∈ closure {p : X × Y | p.1 ∈ S ∧ p.2 ∈ M ∧ p.2 ∈ Φ p.1}}

/-- Definitional unfolding of `PaperLib.correspondenceAdherenceOn`. -/
lemma correspondenceAdherenceOn_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (M : Set Y) (Φ : X → Set Y) (x : X) :
    correspondenceAdherenceOn S M Φ x =
      {y ∈ M | (x, y) ∈ closure {p : X × Y | p.1 ∈ S ∧ p.2 ∈ M ∧ p.2 ∈ Φ p.1}} :=
  rfl

/-- A point $y \in Y$ belongs to `PaperLib.correspondenceAdherenceOn S M Φ x` if and only if
$y \in M$ and $(x, y)$ lies in the closure of $\{(x', y') \in S \times M \mid y' \in \Phi(x')\}$. -/
@[grind =]
lemma mem_correspondenceAdherenceOn_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {M : Set Y} {Φ : X → Set Y} {x : X} {y : Y} :
    y ∈ correspondenceAdherenceOn S M Φ x ↔
      y ∈ M ∧ (x, y) ∈ closure {p : X × Y | p.1 ∈ S ∧ p.2 ∈ M ∧ p.2 ∈ Φ p.1} :=
  Iff.rfl

/-- Every fiber of `PaperLib.correspondenceAdherenceOn S M Φ` is contained in $M$. -/
lemma correspondenceAdherenceOn_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (M : Set Y) (Φ : X → Set Y) (x : X) :
    correspondenceAdherenceOn S M Φ x ⊆ M :=
  fun _ hy ↦ hy.1

/-- Monotonicity of `PaperLib.correspondenceAdherenceOn` under pointwise inclusion on $S$. -/
lemma correspondenceAdherenceOn_mono {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {M : Set Y} {Φ₁ Φ₂ : X → Set Y} (hΦ : ∀ x ∈ S, Φ₁ x ⊆ Φ₂ x) (x : X) :
    correspondenceAdherenceOn S M Φ₁ x ⊆ correspondenceAdherenceOn S M Φ₂ x := by
  rintro y ⟨hyM, hy_cl⟩
  refine ⟨hyM, closure_mono ?_ hy_cl⟩
  rintro ⟨x', y'⟩ ⟨hx'S, hy'M, hy'Φ⟩
  exact ⟨hx'S, hy'M, hΦ x' hx'S hy'Φ⟩

/-- For $x \in S$ and $y \in M$, membership $y \in \Phi^{\mathrm{adh}}(x)$ defined by
`PaperLib.correspondenceAdherenceOn` is equivalent to $(x, y)$ belonging to the closure of
$\{(x', y') \in S \times M \mid y' \in \Phi(x')\}$ in the product subtype $S \times M$. -/
lemma mem_correspondenceAdherenceOn_iff_mem_closure_subspace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {S : Set X} {M : Set Y} {Φ : X → Set Y} {x : X} {y : Y}
    (hx : x ∈ S) (hy : y ∈ M) :
    y ∈ correspondenceAdherenceOn S M Φ x ↔
      ((⟨x, hx⟩, ⟨y, hy⟩) : S × M) ∈ closure {p : S × M | (p.2 : Y) ∈ Φ (p.1 : X)} := by
  let ι : S × M → X × Y := fun p ↦ (p.1.1, p.2.1)
  have hι_ind : Topology.IsInducing ι :=
    (Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.subtypeVal)
  have himg : ι '' {p : S × M | (p.2 : Y) ∈ Φ (p.1 : X)} =
      {p : X × Y | p.1 ∈ S ∧ p.2 ∈ M ∧ p.2 ∈ Φ p.1} := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩, hab, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨ha', hb', hab⟩
    · rintro ⟨ha, hb, hab⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
  rw [mem_correspondenceAdherenceOn_iff, and_iff_right hy,
    hι_ind.closure_eq_preimage_closure_image, himg, Set.mem_preimage]

/-- For $x \in S$, a point $y \in Y$ belongs to `PaperLib.correspondenceAdherenceOn S M Φ x` if and
only if there exists a proof $y \in M$ placing
$(\langle x, \cdot \rangle, \langle y, \cdot \rangle)$ in the closure of the subtype graph on
$S \times M$. -/
lemma mem_correspondenceAdherenceOn_iff_exists_mem_closure_subspace {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {M : Set Y} {Φ : X → Set Y}
    {x : X} {y : Y} (hx : x ∈ S) :
    y ∈ correspondenceAdherenceOn S M Φ x ↔
      ∃ hy : y ∈ M,
        ((⟨x, hx⟩, ⟨y, hy⟩) : S × M) ∈ closure {p : S × M | (p.2 : Y) ∈ Φ (p.1 : X)} := by
  constructor
  · intro hy_mem
    exact ⟨hy_mem.1, (mem_correspondenceAdherenceOn_iff_mem_closure_subspace hx hy_mem.1).mp hy_mem⟩
  · rintro ⟨hyM, hcl⟩
    exact (mem_correspondenceAdherenceOn_iff_mem_closure_subspace hx hyM).mpr hcl

/-- For every $x \in S$, $\overline{\Phi(x) \cap M} \cap M$ is contained in
`PaperLib.correspondenceAdherenceOn S M Φ x`. -/
lemma closure_inter_subset_correspondenceAdherenceOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {S : Set X} {M : Set Y} {Φ : X → Set Y} {x : X} (hx : x ∈ S) :
    closure (Φ x ∩ M) ∩ M ⊆ correspondenceAdherenceOn S M Φ x := by
  rintro y ⟨hy_cl, hyM⟩
  refine ⟨hyM, ?_⟩
  have hcont : Continuous (fun y' : Y ↦ (x, y')) := continuous_const.prodMk continuous_id
  have himg : (x, y) ∈ (fun y' : Y ↦ (x, y')) '' closure (Φ x ∩ M) := ⟨y, hy_cl, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont himg)
  rintro _ ⟨y', ⟨hy'Φ, hy'M⟩, rfl⟩
  exact ⟨hx, hy'M, hy'Φ⟩

/-- When $M$ is closed in $Y$, $x \in S$, and $\Phi(x) \subseteq M$, the fiber closure
$\overline{\Phi(x)}$ is contained in `PaperLib.correspondenceAdherenceOn S M Φ x`. -/
lemma closure_subset_correspondenceAdherenceOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {S : Set X} {M : Set Y} {Φ : X → Set Y} {x : X} (hx : x ∈ S)
    (hM : IsClosed M) (hΦ : Φ x ⊆ M) :
    closure (Φ x) ⊆ correspondenceAdherenceOn S M Φ x := by
  intro y hy
  have hyM : y ∈ M := hM.closure_subset_iff.mpr hΦ hy
  rw [← Set.inter_eq_left.mpr hΦ] at hy
  exact closure_inter_subset_correspondenceAdherenceOn hx ⟨hy, hyM⟩

/-- In a topological additive group $E$, if $\mathcal{B}$ is a filter basis of $\mathcal{N}(0)$
and $y \in \overline{A + B_i}$ for every basis member $B_i$, then $y \in \overline{A}$. -/
theorem mem_closure_of_forall_nhds_zero_add {E ι : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {p : ι → Prop} {B : ι → Set E} (hB : (𝓝 (0 : E)).HasBasis p B)
    {A : Set E} {y : E} (h : ∀ i, p i → y ∈ closure (A + B i)) :
    y ∈ closure A := by
  rw [← hB.iInter_closure_add_right_eq_closure]
  exact Set.mem_iInter₂.mpr h

/-- Yuan's zero-neighborhood adherence lemma: let $X$ be a topological space, $E$ be a topological
additive group, $S \subseteq X$, $M \subseteq E$, and $\mathcal{B}$ be a basis of
$\mathcal{N}(0)$ in $E$. If $A : X \to \mathcal{P}(E)$ satisfies $A(x) \subseteq M$ for all
$x \in S$, $\hat{y} \in M$, and $\hat{y}$ belongs to the adherence of
$x \mapsto (A(x) + B_i) \cap M$ at $\hat{x}$ relative to $(S, M)$ for every basis element $B_i$,
then $\hat{y}$ belongs to the adherence of $A$ at $\hat{x}$ relative to $(S, M)$. -/
theorem mem_correspondenceAdherenceOn_of_forall_nhds_zero {X E ι : Type*} [TopologicalSpace X]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] {S : Set X} {M : Set E}
    {p : ι → Prop} {B : ι → Set E} (hB : (𝓝 (0 : E)).HasBasis p B) {A : X → Set E}
    (hsub : ∀ x ∈ S, A x ⊆ M) {xHat : X} {yHat : E} (hyHat : yHat ∈ M)
    (h : ∀ i, p i → yHat ∈ correspondenceAdherenceOn S M (fun x ↦ (A x + B i) ∩ M) xHat) :
    yHat ∈ correspondenceAdherenceOn S M A xHat := by
  refine ⟨hyHat, mem_closure_iff_nhds.mpr fun W hW ↦ ?_⟩
  rcases mem_nhds_prod_iff.mp hW with ⟨U, hU, V, hV, hUV⟩
  have hsub_cont : ContinuousAt (fun q : E × E ↦ q.1 - q.2) (yHat, 0) :=
    (continuous_fst.sub continuous_snd).continuousAt
  have hV_pre : (fun q : E × E ↦ q.1 - q.2) ⁻¹' V ∈ 𝓝 (yHat, (0 : E)) :=
    hsub_cont (by dsimp only; rw [sub_zero]; exact hV)
  rcases mem_nhds_prod_iff.mp hV_pre with ⟨V₁, hV₁, V₂, hV₂, hV₁₂⟩
  obtain ⟨i, hi, hBi⟩ := hB.mem_iff.mp hV₂
  have hcl := (mem_correspondenceAdherenceOn_iff.mp (h i hi)).2
  rcases mem_closure_iff_nhds.mp hcl (U ×ˢ V₁) (prod_mem_nhds hU hV₁) with
    ⟨⟨x, y⟩, ⟨hxU, hyV₁⟩, hxS, _, hy_add, _⟩
  rcases hy_add with ⟨a, haA, b, hbB, rfl⟩
  have haV : a ∈ V := by
    have hdiff : (a + b) - b ∈ V := hV₁₂ (Set.mk_mem_prod hyV₁ (hBi hbB))
    rwa [add_sub_cancel_right] at hdiff
  exact ⟨(x, a), hUV (Set.mk_mem_prod hxU haV), hxS, hsub x hxS haA, haA⟩

/-- Global ($S = \mathrm{univ}$) specialization of Yuan's zero-neighborhood adherence lemma. -/
theorem mem_correspondenceAdherenceOn_univ_of_forall_nhds_zero {X E ι : Type*} [TopologicalSpace X]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] {M : Set E} {p : ι → Prop}
    {B : ι → Set E} (hB : (𝓝 (0 : E)).HasBasis p B) {A : X → Set E} (hsub : ∀ x, A x ⊆ M)
    {xHat : X} {yHat : E} (hyHat : yHat ∈ M)
    (h : ∀ i, p i → yHat ∈ correspondenceAdherenceOn Set.univ M (fun x ↦ (A x + B i) ∩ M) xHat) :
    yHat ∈ correspondenceAdherenceOn Set.univ M A xHat :=
  mem_correspondenceAdherenceOn_of_forall_nhds_zero hB (fun x _ ↦ hsub x) hyHat h

end CorrespondenceAdherence

section CompactSumUpperHemicontinuity

open Filter Topology
open scoped Pointwise

/-- In any topological additive group $E$, if $L \subseteq E$ is compact and $C \subseteq E$ is
closed, then the Minkowski difference $L - C$ is closed. -/
theorem IsCompact.sub_isClosed {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {L C : Set E} (hL : IsCompact L) (hC : IsClosed C) :
    IsClosed (L - C) := by
  rw [sub_eq_add_neg]
  exact hC.neg.add_left_of_isCompact hL

/-- Zheng's compact-sum upper-hemicontinuity lemma: let $X$ be a topological space, $E$ be a
topological additive group, $S \subseteq X$, $A : X \to \mathcal{P}(E)$ be upper hemicontinuous
on $S$, $C \subseteq E$ be closed, and $K \subseteq E$ be compact. Then the correspondence
$x \mapsto (A(x) + C) \cap K$ is upper hemicontinuous on $S$. -/
theorem UpperHemicontinuousOn.add_isClosed_inter_isCompact {X E : Type*} [TopologicalSpace X]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] {S : Set X} {A : X → Set E}
    {C K : Set E} (hA : UpperHemicontinuousOn A S) (hC : IsClosed C) (hK : IsCompact K) :
    UpperHemicontinuousOn (fun x ↦ (A x + C) ∩ K) S := by
  rw [upperHemicontinuousOn_iff_forall_isOpen] at hA ⊢
  intro x hx W hW hsub
  let U : Set E := ((K \ W) - C)ᶜ
  have hU_open : IsOpen U := isOpen_compl_iff.mpr (IsCompact.sub_isClosed (hK.diff hW) hC)
  have hiff : ∀ y : X, (A y + C) ∩ K ⊆ W ↔ A y ⊆ U := by
    intro y
    constructor
    · intro hyW a haA haKC
      rcases haKC with ⟨k, ⟨hkK, hkW⟩, c, hcC, rfl⟩
      have hk_mem : (k - c) + c ∈ (A y + C) ∩ K :=
        ⟨Set.add_mem_add haA hcC, by rwa [sub_add_cancel]⟩
      rw [sub_add_cancel] at hk_mem
      exact hkW (hyW hk_mem)
    · rintro hyU k ⟨⟨a, haA, c, hcC, rfl⟩, hkK⟩
      by_contra hkW
      have ha_sub : a ∈ (K \ W) - C :=
        ⟨a + c, ⟨hkK, hkW⟩, c, hcC, add_sub_cancel_right a c⟩
      exact hyU haA ha_sub
  exact (hA x hx U hU_open ((hiff x).mp hsub)).mono fun x' hx' ↦ (hiff x').mpr hx'

/-- Global ($S = \mathrm{univ}$) specialization of Zheng's compact-sum upper-hemicontinuity
lemma. -/
theorem UpperHemicontinuous.add_isClosed_inter_isCompact {X E : Type*} [TopologicalSpace X]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] {A : X → Set E} {C K : Set E}
    (hA : UpperHemicontinuous A) (hC : IsClosed C) (hK : IsCompact K) :
    UpperHemicontinuous (fun x ↦ (A x + C) ∩ K) := by
  rw [← upperHemicontinuousOn_univ_iff] at hA ⊢
  exact UpperHemicontinuousOn.add_isClosed_inter_isCompact hA hC hK

/-- In a topological additive group $E$, if $A, V \subseteq E$ and $\overline{A}$ is compact,
then $\overline{A + V} = \overline{A} + \overline{V}$. -/
theorem closure_add_eq_closure_add_closure_of_isCompact_closure {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {A V : Set E} (hA : IsCompact (closure A)) :
    closure (A + V) = closure A + closure V := by
  refine Set.Subset.antisymm ?_ ?_
  · exact closure_minimal (Set.add_subset_add subset_closure subset_closure)
      (isClosed_closure.add_left_of_isCompact hA)
  · rintro _ ⟨a, ha, v, hv, rfl⟩
    exact map_mem_closure₂ continuous_add ha hv fun _ ha' _ hv' ↦ Set.add_mem_add ha' hv'

end CompactSumUpperHemicontinuity

section PiecewiseAndProductHemicontinuity

open Filter Topology

/-- Piecewise gluing of an upper hemicontinuous correspondence with a continuous selector on a
relatively open subset: if $W = S \cap O$ for an open set $O \subseteq X$, $f : X \to Y$ is
continuous on $W$, $\Phi : X \to \mathcal{P}(Y)$ is upper hemicontinuous on $S$, and
$f(x) \in \Phi(x)$ for all $x \in W$, then the glued correspondence mapping $x$ to $\{f(x)\}$ on
$W$ and $\Phi(x)$ outside $W$ is upper hemicontinuous on $S$. -/
theorem UpperHemicontinuousOn.ite_of_isOpen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S W : Set X} [DecidablePred (· ∈ W)] {f : X → Y} {Φ : X → Set Y}
    (hW : ∃ O : Set X, IsOpen O ∧ S ∩ O = W) (hf : ContinuousOn f W)
    (hΦ : UpperHemicontinuousOn Φ S) (hfΦ : ∀ x ∈ W, f x ∈ Φ x) :
    UpperHemicontinuousOn (fun x ↦ if x ∈ W then {f x} else Φ x) S := by
  rw [upperHemicontinuousOn_iff_forall_isOpen] at hΦ ⊢
  rcases hW with ⟨O, hO_open, hSO⟩
  intro x hxS U hU hsub
  by_cases hxW : x ∈ W
  · have hxO : x ∈ O := (hSO ▸ hxW).2
    have hW_mem : ∀ᶠ x' in 𝓝[S] x, x' ∈ W := by
      change W ∈ 𝓝[S] x
      rw [← hSO]
      exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hO_open.mem_nhds hxO))
    have hfxU : f x ∈ U := by
      rw [ite_eq_left hxW, Set.singleton_subset_iff] at hsub
      exact hsub
    have hf_ev : ∀ᶠ x' in 𝓝[W] x, f x' ∈ U :=
      (hf x hxW).tendsto (hU.mem_nhds hfxU)
    have hnhds_eq : 𝓝[W] x = 𝓝[S] x := by
      rw [← hSO]
      exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hO_open.mem_nhds hxO))
    rw [hnhds_eq] at hf_ev
    refine (hW_mem.and hf_ev).mono fun x' ⟨hx'W, hx'U⟩ ↦ ?_
    rw [ite_eq_left hx'W, Set.singleton_subset_iff]
    exact hx'U
  · have hΦU : Φ x ⊆ U := by rwa [ite_eq_right hxW] at hsub
    refine (hΦ x hxS U hU hΦU).mono fun x' hx' ↦ ?_
    by_cases hx'W : x' ∈ W
    · rw [ite_eq_left hx'W, Set.singleton_subset_iff]
      exact hx' (hfΦ x' hx'W)
    · rwa [ite_eq_right hx'W]

/-- Global ($S = \mathrm{univ}$) specialization of piecewise open gluing for upper hemicontinuous
correspondences. -/
theorem UpperHemicontinuous.ite_of_isOpen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {W : Set X} [DecidablePred (· ∈ W)] {f : X → Y} {Φ : X → Set Y} (hW : IsOpen W)
    (hf : ContinuousOn f W) (hΦ : UpperHemicontinuous Φ) (hfΦ : ∀ x ∈ W, f x ∈ Φ x) :
    UpperHemicontinuous (fun x ↦ if x ∈ W then {f x} else Φ x) := by
  rw [← upperHemicontinuousOn_univ_iff] at hΦ ⊢
  exact UpperHemicontinuousOn.ite_of_isOpen ⟨W, hW, Set.univ_inter W⟩ hf hΦ hfΦ

/-- Piecewise gluing of a lower hemicontinuous correspondence with a continuous selector on a
relatively closed subset: if $W = S \cap C$ for a closed set $C \subseteq X$, $f : X \to Y$ is
continuous on $W$, $\Phi : X \to \mathcal{P}(Y)$ is lower hemicontinuous on $S$, and
$f(x) \in \Phi(x)$ for all $x \in W$, then $x \mapsto \{f(x)\}$ on $W$ and $\Phi(x)$ off $W$ is
lower hemicontinuous on $S$. -/
theorem LowerHemicontinuousOn.ite_of_isClosed {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {S W : Set X} [DecidablePred (· ∈ W)] {f : X → Y} {Φ : X → Set Y}
    (hW : ∃ C : Set X, IsClosed C ∧ S ∩ C = W) (hf : ContinuousOn f W)
    (hΦ : LowerHemicontinuousOn Φ S) (hfΦ : ∀ x ∈ W, f x ∈ Φ x) :
    LowerHemicontinuousOn (fun x ↦ if x ∈ W then {f x} else Φ x) S := by
  rw [lowerHemicontinuousOn_iff] at hΦ ⊢
  rcases hW with ⟨C, hC_closed, hSC⟩
  intro x hxS
  rw [lowerHemicontinuousWithinAt_iff]
  intro U hU hne
  by_cases hxW : x ∈ W
  · have hfxU : f x ∈ U := by
      rcases hne with ⟨y, hy_ite, hyU⟩
      simp only [hxW, ↓reduceIte, Set.mem_singleton_iff] at hy_ite
      rwa [← hy_ite]
    have hΦ_ev : ∀ᶠ x' in 𝓝[S] x, (Φ x' ∩ U).Nonempty :=
      lowerHemicontinuousWithinAt_iff.mp (hΦ x hxS) U hU ⟨f x, hfΦ x hxW, hfxU⟩
    have hf_ev : ∀ᶠ x' in 𝓝[S] x, x' ∈ W → f x' ∈ U := by
      have hW_ev : ∀ᶠ x' in 𝓝[W] x, f x' ∈ U := (hf x hxW).tendsto (hU.mem_nhds hfxU)
      exact nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp hW_ev)
    refine (hΦ_ev.and hf_ev).mono fun x' ⟨hΦx', hfx'⟩ ↦ ?_
    by_cases hx'W : x' ∈ W
    · simp only [hx'W, ↓reduceIte]
      exact ⟨f x', rfl, hfx' hx'W⟩
    · simp only [hx'W, ↓reduceIte]
      exact hΦx'
  · have hxC : x ∉ C := fun hxc ↦ hxW (hSC ▸ ⟨hxS, hxc⟩)
    have hnotW : ∀ᶠ x' in 𝓝[S] x, x' ∉ W := by
      have hnotC : ∀ᶠ x' in 𝓝 x, x' ∉ C := hC_closed.isOpen_compl.mem_nhds hxC
      refine nhdsWithin_le_nhds (hnotC.mono fun x' hx'C hx'W ↦ ?_)
      exact hx'C (hSC ▸ hx'W).2
    have hΦ_ne : (Φ x ∩ U).Nonempty := by rwa [ite_eq_right hxW] at hne
    have hΦ_ev : ∀ᶠ x' in 𝓝[S] x, (Φ x' ∩ U).Nonempty :=
      lowerHemicontinuousWithinAt_iff.mp (hΦ x hxS) U hU hΦ_ne
    refine (hnotW.and hΦ_ev).mono fun x' ⟨hx'W, hΦx'⟩ ↦ ?_
    rwa [ite_eq_right hx'W]

/-- Global ($S = \mathrm{univ}$) specialization of piecewise closed gluing for lower hemicontinuous
correspondences. -/
theorem LowerHemicontinuous.ite_of_isClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {W : Set X} [DecidablePred (· ∈ W)] {f : X → Y} {Φ : X → Set Y} (hW : IsClosed W)
    (hf : ContinuousOn f W) (hΦ : LowerHemicontinuous Φ) (hfΦ : ∀ x ∈ W, f x ∈ Φ x) :
    LowerHemicontinuous (fun x ↦ if x ∈ W then {f x} else Φ x) := by
  rw [← lowerHemicontinuousOn_univ_iff] at hΦ ⊢
  exact LowerHemicontinuousOn.ite_of_isClosed ⟨W, hW, Set.univ_inter W⟩ hf hΦ hfΦ

/-- For any index type $I$, Hausdorff spaces $(E_i)_{i \in I}$, compact subsets $K_i \subseteq E_i$
with $S := \prod_{i \in I} K_i$, and coordinate correspondences $\Phi_i$ that are upper
hemicontinuous on $S$ with closed values $\Phi_i(x) \subseteq K_i$ for all $x \in S$, the indexed
product correspondence $x \mapsto \prod_{i \in I} \Phi_i(x)$ satisfies `HasClosedGraphOn` on $S$. -/
theorem hasClosedGraphOn_pi_of_upperHemicontinuousOn {I : Type*} {E : I → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, T2Space (E i)] {K : ∀ i, Set (E i)}
    (hK : ∀ i, IsCompact (K i)) {Φ : (∀ i, E i) → ∀ i, Set (E i)}
    (hΦ_uhc : ∀ i, UpperHemicontinuousOn (fun x ↦ Φ x i) (Set.pi Set.univ K))
    (hΦ_closed : ∀ i, ∀ x ∈ Set.pi Set.univ K, IsClosed (Φ x i))
    (hΦ_sub : ∀ i, ∀ x ∈ Set.pi Set.univ K, Φ x i ⊆ K i) :
    HasClosedGraphOn (Set.pi Set.univ K) (fun x ↦ Set.pi Set.univ (fun i ↦ Φ x i)) := by
  let S : Set (∀ i, E i) := Set.pi Set.univ K
  rw [hasClosedGraphOn_iff]
  have hsub_eq : correspondenceSubspaceGraph S (fun x ↦ Set.pi Set.univ (fun i ↦ Φ x i)) =
      ⋂ i : I, {p : S × S | (p.2 : ∀ j, E j) i ∈ Φ (p.1 : ∀ j, E j) i} := by
    ext p
    simp [S, Set.mem_pi]
  rw [hsub_eq]
  refine isClosed_iInter fun i ↦ ?_
  have hcpt : ∀ x ∈ S, IsCompact (Φ x i) := fun x hx ↦
    (hK i).of_isClosed_subset (hΦ_closed i x hx) (hΦ_sub i x hx)
  have hcl_i : IsClosed {q : S × K i | (q.2 : E i) ∈ Φ (q.1 : ∀ j, E j) i} :=
    isClosed_subspace_graph_of_upperHemicontinuousOn_of_isCompact (hΦ_uhc i) hcpt
  let proj : S × S → S × K i :=
    fun p ↦ (p.1, ⟨(p.2 : ∀ j, E j) i, p.2.2 i (Set.mem_univ i)⟩)
  have hproj_cont : Continuous proj :=
    continuous_fst.prodMk
      (((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  exact hcl_i.preimage hproj_cont

/-- Under the hypotheses of `PaperLib.hasClosedGraphOn_pi_of_upperHemicontinuousOn`, the indexed
product correspondence $x \mapsto \prod_{i \in I} \Phi_i(x)$ is upper hemicontinuous on
$S := \prod_{i \in I} K_i$. -/
theorem upperHemicontinuousOn_pi_of_isCompact {I : Type*} {E : I → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, T2Space (E i)] {K : ∀ i, Set (E i)}
    (hK : ∀ i, IsCompact (K i)) {Φ : (∀ i, E i) → ∀ i, Set (E i)}
    (hΦ_uhc : ∀ i, UpperHemicontinuousOn (fun x ↦ Φ x i) (Set.pi Set.univ K))
    (hΦ_closed : ∀ i, ∀ x ∈ Set.pi Set.univ K, IsClosed (Φ x i))
    (hΦ_sub : ∀ i, ∀ x ∈ Set.pi Set.univ K, Φ x i ⊆ K i) :
    UpperHemicontinuousOn (fun x ↦ Set.pi Set.univ (fun i ↦ Φ x i)) (Set.pi Set.univ K) := by
  have hcg := hasClosedGraphOn_pi_of_upperHemicontinuousOn hK hΦ_uhc hΦ_closed hΦ_sub
  exact hcg.upperHemicontinuousOn (isCompact_univ_pi hK) fun x hx y hy i hi ↦
    hΦ_sub i x hx (hy i hi)

/-- Arbitrary indexed product stability for lower hemicontinuity: if each coordinate
correspondence $z \mapsto \Phi_i(z)$ is lower hemicontinuous on $S \subseteq Z$ and has nonempty
values for all $z \in S$, then $z \mapsto \prod_{i \in I} \Phi_i(z)$ is lower hemicontinuous on
$S$. -/
theorem LowerHemicontinuousOn.pi {Z I : Type*} [TopologicalSpace Z] {E : I → Type*}
    [∀ i, TopologicalSpace (E i)] {S : Set Z} {Φ : Z → ∀ i, Set (E i)}
    (hΦ_lhc : ∀ i, LowerHemicontinuousOn (fun z ↦ Φ z i) S)
    (hΦ_ne : ∀ i, ∀ z ∈ S, (Φ z i).Nonempty) :
    LowerHemicontinuousOn (fun z ↦ Set.pi Set.univ (fun i ↦ Φ z i)) S := by
  classical
  rw [lowerHemicontinuousOn_iff]
  intro z hzS
  rw [lowerHemicontinuousWithinAt_iff]
  intro U hU ⟨y, hyΦ, hyU⟩
  rcases isOpen_pi_iff.mp hU y hyU with ⟨s, V, hV, hVsU⟩
  have hcoord : ∀ i ∈ s, ∀ᶠ z' in 𝓝[S] z, (Φ z' i ∩ V i).Nonempty := by
    intro i hi
    exact lowerHemicontinuousWithinAt_iff.mp (hΦ_lhc i z hzS) (V i) (hV i hi).1
      ⟨y i, hyΦ i (Set.mem_univ i), (hV i hi).2⟩
  have hzS_ev : ∀ᶠ z' in 𝓝[S] z, z' ∈ S := self_mem_nhdsWithin
  have hall : ∀ᶠ z' in 𝓝[S] z, z' ∈ S ∧ ∀ i ∈ s, (Φ z' i ∩ V i).Nonempty :=
    hzS_ev.and ((Filter.eventually_all_finset s).mpr hcoord)
  refine hall.mono fun z' ⟨hz'S, hz'⟩ ↦ ?_
  have hw_ex : ∀ i : I, ∃ w : E i, w ∈ Φ z' i ∧ (i ∈ s → w ∈ V i) := by
    intro i
    by_cases his : i ∈ s
    · rcases hz' i his with ⟨w, hwΦ, hwV⟩
      exact ⟨w, hwΦ, fun _ ↦ hwV⟩
    · rcases hΦ_ne i z' hz'S with ⟨w, hwΦ⟩
      exact ⟨w, hwΦ, fun h ↦ absurd h his⟩
  choose w hwΦ hwV using hw_ex
  exact ⟨w, fun i _ ↦ hwΦ i, hVsU (fun i hi ↦ hwV i hi)⟩

/-- Global ($S = \mathrm{univ}$) specialization of indexed product lower hemicontinuity. -/
theorem LowerHemicontinuous.pi {Z I : Type*} [TopologicalSpace Z] {E : I → Type*}
    [∀ i, TopologicalSpace (E i)] {Φ : Z → ∀ i, Set (E i)}
    (hΦ_lhc : ∀ i, LowerHemicontinuous (fun z ↦ Φ z i))
    (hΦ_ne : ∀ i z, (Φ z i).Nonempty) :
    LowerHemicontinuous (fun z ↦ Set.pi Set.univ (fun i ↦ Φ z i)) := by
  rw [← lowerHemicontinuousOn_univ_iff]
  exact LowerHemicontinuousOn.pi (fun i ↦ (hΦ_lhc i).lowerHemicontinuousOn Set.univ)
    (fun i z _ ↦ hΦ_ne i z)

end PiecewiseAndProductHemicontinuity

section HimmelbergFixedPoint

open Filter Topology
open scoped Pointwise

/-- Approximate fixed-point lemma for Himmelberg's theorem: if $E$ is a Hausdorff locally convex
real topological vector space, $X \subseteq E$ is nonempty and convex, $C \subseteq X$ is compact,
and $T : X \to \mathcal{P}(E)$ is upper hemicontinuous on $X$ with nonempty closed convex values
contained in $C$, then for every zero neighborhood $U \in \mathcal{N}(0)$ there exist $x \in X$
and $y \in T(x)$ with $y - x \in U$. -/
theorem exists_approx_fixedPt_of_upperHemicontinuousOn_of_subset_isCompact {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] {X C : Set E} {T : E → Set E}
    (hne : X.Nonempty) (hX_convex : Convex ℝ X) (hC_compact : IsCompact C) (hCX : C ⊆ X)
    (hT_uhc : UpperHemicontinuousOn T X) (hT_closed : ∀ x ∈ X, IsClosed (T x))
    (hT_ne : ∀ x ∈ X, (T x).Nonempty) (hT_convex : ∀ x ∈ X, Convex ℝ (T x))
    (hT_sub : ∀ x ∈ X, T x ⊆ C) {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ x ∈ X, ∃ y ∈ T x, y - x ∈ U := by
  -- Step 1: Cover `C` by finitely many symmetric convex open translates around `t ⊆ C`.
  have hU_neg : Neg.neg ⁻¹' U ∈ 𝓝 (0 : E) :=
    continuous_neg.continuousAt (by rw [neg_zero]; exact hU)
  obtain ⟨W, hW_open, h0W, hW_conv, hW_symm, hW_clos⟩ :=
    exists_convex_open_symm_closure_subset hU_neg
  have hcover_nhds : ∀ z ∈ C, {y : E | y - z ∈ W} ∈ 𝓝 z := fun z _ ↦
    (hW_open.preimage (continuous_id.sub continuous_const)).mem_nhds
      (by change z - z ∈ W; rw [sub_self]; exact h0W)
  obtain ⟨t, htC, ht_cov⟩ := hC_compact.elim_nhds_subcover _ hcover_nhds
  have hC_ne : C.Nonempty := by
    rcases hne with ⟨x₀, hx₀⟩
    obtain ⟨y₀, hy₀⟩ := hT_ne x₀ hx₀
    exact ⟨y₀, hT_sub x₀ hx₀ hy₀⟩
  have ht_ne : t.Nonempty := by
    rcases hC_ne with ⟨y₀, hy₀⟩
    rcases Set.mem_iUnion₂.mp (ht_cov hy₀) with ⟨z, hzt, -⟩
    exact ⟨z, hzt⟩
  -- Step 2: Apply Fan–Glicksberg to `(T x + closure W) ∩ K` on `K := convexHull ℝ t ⊆ X`.
  let K : Set E := convexHull ℝ (t : Set E)
  have hK_ne : K.Nonempty := by
    rcases ht_ne with ⟨z₀, hz₀⟩
    exact ⟨z₀, subset_convexHull ℝ (t : Set E) hz₀⟩
  have hK_compact : IsCompact K := t.finite_toSet.isCompact_convexHull ℝ
  have hK_convex : Convex ℝ K := convex_convexHull ℝ (t : Set E)
  have hKX : K ⊆ X := convexHull_min (fun z hz ↦ hCX (htC z hz)) hX_convex
  let Φ : E → Set E := fun x ↦ (T x + closure W) ∩ K
  have hΦ_uhc : UpperHemicontinuousOn Φ K :=
    UpperHemicontinuousOn.add_isClosed_inter_isCompact (hT_uhc.mono hKX) isClosed_closure
      hK_compact
  have hΦ_closed : ∀ x ∈ K, IsClosed (Φ x) := by
    intro x hxK
    have hxX : x ∈ X := hKX hxK
    have hTx_compact : IsCompact (T x) :=
      hC_compact.of_isClosed_subset (hT_closed x hxX) (hT_sub x hxX)
    exact (isClosed_closure.add_left_of_isCompact hTx_compact).inter hK_compact.isClosed
  have hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty := by
    intro x hxK
    have hxX : x ∈ X := hKX hxK
    obtain ⟨y, hyT⟩ := hT_ne x hxX
    have hyC : y ∈ C := hT_sub x hxX hyT
    rcases Set.mem_iUnion₂.mp (ht_cov hyC) with ⟨z, hzt, hyzW⟩
    have hzyW : z - y ∈ closure W := by
      have hmem : -(y - z) ∈ W := hW_symm _ hyzW
      rw [neg_sub] at hmem
      exact subset_closure hmem
    refine ⟨z, ⟨y, hyT, z - y, hzyW, add_sub_cancel y z⟩, subset_convexHull ℝ (t : Set E) hzt⟩
  have hΦ_convex : ∀ x ∈ K, Convex ℝ (Φ x) := fun x hxK ↦
    ((hT_convex x (hKX hxK)).add hW_conv.closure).inter hK_convex
  have hΦ_sub : ∀ x ∈ K, Φ x ⊆ K := fun _ _ ↦ Set.inter_subset_right
  -- Step 3: Extract the approximate fixed point `(xStar, y)` with `y - xStar ∈ U`.
  obtain ⟨xStar, hxStar⟩ := exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn hK_ne hK_compact
    hK_convex hΦ_uhc hΦ_closed hΦ_ne hΦ_convex hΦ_sub
  rcases Set.mem_add.mp hxStar.mem_apply.1 with ⟨y, hyT, w, hw_clos, hyw⟩
  refine ⟨xStar, hKX hxStar.mem, y, hyT, ?_⟩
  have hnegw : y - xStar = -w := by
    rw [← hyw]
    abel
  rw [hnegw]
  exact hW_clos hw_clos

/-- Local neighborhood separation around a non-fixed point `c ∈ C ⊆ X` for an upper
hemicontinuous closed-valued correspondence `T`. -/
private lemma exists_upperHemicontinuousOn_separation_nhds {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {X : Set E} {T : E → Set E}
    (hT_uhc : UpperHemicontinuousOn T X) (hT_closed : ∀ x ∈ X, IsClosed (T x)) {c : E}
    (hcX : c ∈ X) (hnc : c ∉ T c) :
    ∃ W V N : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ IsOpen V ∧ (0 : E) ∈ V ∧ W ⊆ V ∧
      (∀ v₁ ∈ V, ∀ v₂ ∈ V, c + (v₁ - v₂) ∉ T c) ∧ IsOpen N ∧ c ∈ N ∧
      (∀ x ∈ X, x ∈ N → T x ⊆ T c + V) ∧ (∀ w₁ ∈ W, ∀ w₂ ∈ W, c + w₁ - w₂ ∈ N) := by
  let A : Set E := (fun v : E ↦ c + v) ⁻¹' T c
  have hA_closed : IsClosed A := (hT_closed c hcX).preimage (continuous_const.add continuous_id)
  have h0_notA : (0 : E) ∉ A := by simpa [A] using hnc
  have hsub_cont : ContinuousAt (fun q : E × E ↦ q.1 - q.2) (0, 0) :=
    (continuous_fst.sub continuous_snd).continuousAt
  have hV_pre : (fun q : E × E ↦ q.1 - q.2) ⁻¹' Aᶜ ∈ 𝓝 ((0 : E), (0 : E)) :=
    hsub_cont (by dsimp only; rw [sub_zero]; exact hA_closed.isOpen_compl.mem_nhds h0_notA)
  rcases mem_nhds_prod_iff.mp hV_pre with ⟨V₁, hV₁, V₂, hV₂, hV₁₂⟩
  rcases mem_nhds_iff.mp (Filter.inter_mem hV₁ hV₂) with ⟨V, hV_sub, hV_open, h0V⟩
  have hTcV_open : IsOpen (T c + V) := hV_open.add_left
  have hTc_sub : T c ⊆ T c + V := fun z hz ↦ ⟨z, hz, 0, h0V, add_zero z⟩
  obtain ⟨N, hN_open, hcN, hN_uhc⟩ :=
    (upperHemicontinuousOn_iff_exists_open.mp hT_uhc) c hcX (T c + V) hTcV_open hTc_sub
  have hN_cont : ContinuousAt (fun q : E × E ↦ c + q.1 - q.2) (0, 0) :=
    ((continuous_const.add continuous_fst).sub continuous_snd).continuousAt
  have hW_pre : (fun q : E × E ↦ c + q.1 - q.2) ⁻¹' N ∈ 𝓝 ((0 : E), (0 : E)) :=
    hN_cont (by dsimp only; rw [add_zero, sub_zero]; exact hN_open.mem_nhds hcN)
  rcases mem_nhds_prod_iff.mp hW_pre with ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩
  rcases mem_nhds_iff.mp (Filter.inter_mem hW₁ hW₂) with ⟨W₀, hW₀_sub, hW₀_open, h0W₀⟩
  refine ⟨W₀ ∩ V, V, N, hW₀_open.inter hV_open, ⟨h0W₀, h0V⟩, hV_open, h0V,
    Set.inter_subset_right, ?_, hN_open, hcN, hN_uhc, ?_⟩
  · intro v₁ hv₁ v₂ hv₂
    exact hV₁₂ (Set.mk_mem_prod (hV_sub hv₁).1 (hV_sub hv₂).2)
  · intro w₁ hw₁ w₂ hw₂
    exact hW₁₂ (Set.mk_mem_prod (hW₀_sub hw₁.1).1 (hW₀_sub hw₂.1).2)

/-- Himmelberg's fixed-point theorem (1972): let $E$ be a Hausdorff locally convex real topological
vector space, $X \subseteq E$ be nonempty and convex, $C \subseteq X$ be compact, and
$T : E \to \mathcal{P}(E)$ be an upper hemicontinuous correspondence on $X$ such that $T(x)$ is
nonempty, closed, convex, and contained in $C$ for every $x \in X$. Then there exists a Kakutani
fixed point $x^* \in C$ of $T$ on $X$. -/
theorem exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn_of_subset_isCompact {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] {X C : Set E} {T : E → Set E}
    (hne : X.Nonempty) (hX_convex : Convex ℝ X) (hC_compact : IsCompact C) (hCX : C ⊆ X)
    (hT_uhc : UpperHemicontinuousOn T X) (hT_closed : ∀ x ∈ X, IsClosed (T x))
    (hT_ne : ∀ x ∈ X, (T x).Nonempty) (hT_convex : ∀ x ∈ X, Convex ℝ (T x))
    (hT_sub : ∀ x ∈ X, T x ⊆ C) :
    ∃ xStar ∈ C, IsKakutaniFixedPtOn X T xStar := by
  classical
  -- Step 1: Assume no fixed point in `C` and pick separating neighborhoods `(W c, V c, N c)`.
  by_contra! hno
  have hcover_data : ∀ c ∈ C, ∃ W V N : Set E,
      IsOpen W ∧ (0 : E) ∈ W ∧ IsOpen V ∧ (0 : E) ∈ V ∧ W ⊆ V ∧
      (∀ v₁ ∈ V, ∀ v₂ ∈ V, c + (v₁ - v₂) ∉ T c) ∧
      IsOpen N ∧ c ∈ N ∧ (∀ x ∈ X, x ∈ N → T x ⊆ T c + V) ∧
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, c + w₁ - w₂ ∈ N) := fun c hc ↦
    exists_upperHemicontinuousOn_separation_nhds hT_uhc hT_closed (hCX hc)
      fun hTc ↦ hno c hc ⟨hCX hc, hTc⟩
  choose W V N hW_open h0W _ _ hWV hsep _ _ hN_uhc hWN using hcover_data
  -- Step 2: Cover `C` by finitely many `c + W c` and intersect `W c` into a zero neighborhood `U`.
  let cover : E → Set E := fun c ↦
    if hc : c ∈ C then {y : E | y - c ∈ W c hc} else ∅
  have hcover_open : ∀ c ∈ C, IsOpen (cover c) := by
    intro c hc
    dsimp only [cover]
    rw [dite_eq_left hc]
    exact (hW_open c hc).preimage (continuous_id.sub continuous_const)
  have hcover_mem : ∀ c ∈ C, cover c ∈ 𝓝 c := by
    intro c hc
    refine (hcover_open c hc).mem_nhds ?_
    dsimp only [cover]
    rw [dite_eq_left hc, Set.mem_ofPred_eq, sub_self]
    exact h0W c hc
  obtain ⟨s, hsC, hs_cov⟩ := hC_compact.elim_nhds_subcover cover hcover_mem
  let U : Set E := ⋂ c ∈ s, ⋂ (hc : c ∈ C), W c hc
  have hU_nhds : U ∈ 𝓝 (0 : E) := by
    refine (Filter.biInter_finset_mem s).mpr fun c _ ↦ ?_
    rw [Filter.iInter_mem]
    intro hc'
    exact (hW_open c hc').mem_nhds (h0W c hc')
  -- Step 3: Derive a contradiction from a `U`-approximate fixed point `(x, y)` with `y ∈ C`.
  obtain ⟨x, hxX, y, hyT, hyxU⟩ :=
    exists_approx_fixedPt_of_upperHemicontinuousOn_of_subset_isCompact hne hX_convex hC_compact
      hCX hT_uhc hT_closed hT_ne hT_convex hT_sub hU_nhds
  have hyC : y ∈ C := hT_sub x hxX hyT
  rcases Set.mem_iUnion₂.mp (hs_cov hyC) with ⟨c, hcs, hy_cov⟩
  have hcC : c ∈ C := hsC c hcs
  have hycW : y - c ∈ W c hcC := by
    dsimp only [cover] at hy_cov
    rwa [dite_eq_left hcC] at hy_cov
  have hyxW : y - x ∈ W c hcC := Set.mem_iInter.mp (Set.mem_iInter₂.mp hyxU c hcs) hcC
  have hxN : x ∈ N c hcC := by
    have hmem := hWN c hcC (y - c) hycW (y - x) hyxW
    have heq : c + (y - c) - (y - x) = x := by abel
    rwa [heq] at hmem
  have hy_add : y ∈ T c + V c hcC := hN_uhc c hcC x hxX hxN hyT
  rcases Set.mem_add.mp hy_add with ⟨z, hzT, v, hvV, hzy⟩
  have heq_z : c + ((y - c) - v) = z := by
    rw [← hzy]
    abel
  exact hsep c hcC (y - c) (hWV c hcC hycW) v hvV (heq_z.symm ▸ hzT)

/-- Himmelberg's fixed-point theorem (unlocated fixed point corollary). -/
theorem exists_isKakutaniFixedPtOn_of_subset_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] {X C : Set E} {T : E → Set E} (hne : X.Nonempty) (hX_convex : Convex ℝ X)
    (hC_compact : IsCompact C) (hCX : C ⊆ X) (hT_uhc : UpperHemicontinuousOn T X)
    (hT_closed : ∀ x ∈ X, IsClosed (T x)) (hT_ne : ∀ x ∈ X, (T x).Nonempty)
    (hT_convex : ∀ x ∈ X, Convex ℝ (T x)) (hT_sub : ∀ x ∈ X, T x ⊆ C) :
    ∃ xStar : E, IsKakutaniFixedPtOn X T xStar := by
  obtain ⟨xStar, _, hxStar⟩ :=
    exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn_of_subset_isCompact hne hX_convex hC_compact
      hCX hT_uhc hT_closed hT_ne hT_convex hT_sub
  exact ⟨xStar, hxStar⟩

/-- Single-valued Himmelberg fixed-point theorem: every continuous map $f : E \to E$ on a
nonempty convex subset $X$ of a Hausdorff locally convex real topological vector space $E$ sending
$X$ into a compact subset $C \subseteq X$ admits a fixed point $x^* \in C$. -/
theorem exists_isFixedPt_of_mapsTo_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] {X C : Set E} {f : E → E} (hne : X.Nonempty) (hX_convex : Convex ℝ X)
    (hC_compact : IsCompact C) (hCX : C ⊆ X) (hf_cont : ContinuousOn f X)
    (hf_maps : Set.MapsTo f X C) :
    ∃ xStar ∈ C, Function.IsFixedPt f xStar := by
  obtain ⟨xStar, hxC, hxStar⟩ :=
    exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn_of_subset_isCompact hne hX_convex hC_compact
      hCX hf_cont.upperHemicontinuousOn (fun _ _ ↦ isClosed_singleton)
      (fun x _ ↦ Set.singleton_nonempty (f x)) (fun x _ ↦ convex_singleton (f x))
      (fun x hx ↦ Set.singleton_subset_iff.mpr (hf_maps hx))
  exact ⟨xStar, hxC, (isKakutaniFixedPtOn_singleton_iff.mp hxStar).2⟩

/-- The half-line $[0, \infty) \subseteq \mathbb{R}$ is not compact. -/
lemma not_isCompact_Ici_zero : ¬ IsCompact (Set.Ici (0 : ℝ)) :=
  fun hc ↦ not_bddAbove_Ici (0 : ℝ) hc.bddAbove

/-- On the non-compact convex ray $[0, \infty) \subseteq \mathbb{R}$, the interval correspondence
$x \mapsto [0, 1 / (x + 1)]$ satisfies `UpperHemicontinuousOn`. -/
lemma upperHemicontinuousOn_Ici_Icc_inv_add_one :
    UpperHemicontinuousOn (fun x : ℝ ↦ Set.Icc 0 (1 / (x + 1))) (Set.Ici 0) := by
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  intro x hx U hU hsub
  have hg_cont : ContinuousWithinAt (fun t : ℝ ↦ 1 / (t + 1)) (Set.Ici 0) x := by
    have hne : x + 1 ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    exact (continuousAt_const.div (continuousAt_id.add continuousAt_const) hne).continuousWithinAt
  have ha_mem : 1 / (x + 1) ∈ U := by
    refine hsub ⟨?_, le_rfl⟩
    have hx1 : 0 < x + 1 := by linarith [Set.mem_Ici.mp hx]
    positivity
  rcases Metric.isOpen_iff.mp hU (1 / (x + 1)) ha_mem with ⟨ε, hε, hball⟩
  have hev : ∀ᶠ x' in 𝓝[Set.Ici 0] x, 1 / (x' + 1) < 1 / (x + 1) + ε :=
    hg_cont.tendsto.eventually (gt_mem_nhds (by linarith))
  refine hev.mono fun x' hx' y hy ↦ ?_
  by_cases hyle : y ≤ 1 / (x + 1)
  · exact hsub ⟨hy.1, hyle⟩
  · refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [lt_of_not_ge hyle], by linarith [hy.2]⟩

/-- Positive witness of Himmelberg's theorem on the non-compact convex ray
$[0, \infty) \subseteq \mathbb{R}$: the correspondence $x \mapsto [0, 1 / (x + 1)]$ maps
$[0, \infty)$ into the compact subset $[0, 1] \subseteq [0, \infty)$ and admits a fixed point
$x^* \in [0, 1]$. -/
lemma exists_isKakutaniFixedPtOn_Ici_Icc_inv_add_one :
    ∃ xStar ∈ Set.Icc (0 : ℝ) 1,
      IsKakutaniFixedPtOn (Set.Ici 0) (fun x ↦ Set.Icc 0 (1 / (x + 1))) xStar := by
  refine exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn_of_subset_isCompact
    ⟨0, Set.self_mem_Ici⟩ (convex_Ici 0) isCompact_Icc Set.Icc_subset_Ici_self
    upperHemicontinuousOn_Ici_Icc_inv_add_one (fun _ _ ↦ isClosed_Icc) ?_
    (fun _ _ ↦ convex_Icc _ _) ?_
  · intro x hx
    have hx1 : 0 < x + 1 := by linarith [Set.mem_Ici.mp hx]
    exact Set.nonempty_Icc.mpr (by positivity)
  · intro x hx y hy
    have hx1 : 1 ≤ x + 1 := by linarith [Set.mem_Ici.mp hx]
    have hle1 : 1 / (x + 1) ≤ 1 := div_le_one_of_le₀ hx1 (by positivity)
    exact ⟨hy.1, hy.2.trans hle1⟩

/-- The translation correspondence $x \mapsto \{x + 1\}$ is upper hemicontinuous on
$[0, \infty) \subseteq \mathbb{R}$. -/
lemma upperHemicontinuousOn_Ici_singleton_add_one :
    UpperHemicontinuousOn (fun x : ℝ ↦ ({x + 1} : Set ℝ)) (Set.Ici 0) :=
  (continuous_id.add continuous_const).continuousOn.upperHemicontinuousOn

/-- Sharpness counterexample for Himmelberg's theorem: on the non-compact convex ray
$[0, \infty) \subseteq \mathbb{R}$, the upper hemicontinuous singleton correspondence
$x \mapsto \{x + 1\}$ has nonempty closed convex values contained in $[0, \infty)$ yet admits no
fixed point. -/
lemma not_exists_isKakutaniFixedPtOn_Ici_add_one :
    ¬ ∃ xStar : ℝ, IsKakutaniFixedPtOn (Set.Ici 0) (fun x ↦ {x + 1}) xStar := by
  rintro ⟨xStar, _, hmem⟩
  simp only [Set.mem_singleton_iff] at hmem
  linarith

/-- The translation correspondence $x \mapsto \{x + 1\}$ on $[0, \infty) \subseteq \mathbb{R}$
cannot be uniformly contained in any compact subset of $[0, \infty)$. -/
lemma not_exists_isCompact_subset_Ici_add_one :
    ¬ ∃ C ⊆ Set.Ici (0 : ℝ), IsCompact C ∧ ∀ x ∈ Set.Ici 0, ({x + 1} : Set ℝ) ⊆ C := by
  rintro ⟨C, _, hC_compact, hC_sub⟩
  rcases hC_compact.bddAbove with ⟨B, hB⟩
  have hmem : max B 0 + 1 ∈ C :=
    hC_sub (max B 0) (Set.mem_Ici.mpr (le_max_right B 0)) rfl
  linarith [hB hmem, le_max_left B 0]

end HimmelbergFixedPoint

end PaperLib
