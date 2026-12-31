/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.AppC.ConeOrder
public import ReactionDiffusionLib.LamLou.AppE.IsCompetitionSystem
public import ReactionDiffusionLib.LamLou.AppE.OrderIntervalK

/-!
# Monotone iteration between strict sub- and superequilibria (Lam–Lou, Lemma D.1.2)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Appendix D, Definition D.1.1 and Lemma D.1.2 (pp. 281–282):

Lemma D.1.2, in the book: let `S : C → C` be order compact and strictly monotone, and let
`u₁ < u₂` in `C` be a strict subequilibrium and a strict superequilibrium. Then
`xₙ = Sⁿ(u₁)` increases to the minimal fixed point `E̲` in `Ĩ` and `yₙ = Sⁿ(u₂)` decreases to
the maximal fixed point `Ē` in `Ĩ` (`n ∈ ℕ`); every `xₙ` is a strict subequilibrium and every
`yₙ` a strict superequilibrium.

Here `Ĩ = [u₁, u₂] = {x ∈ C : u₁ ≤_K x ≤_K u₂}` (p. 282).

## Encoding

* `X` is a real normed space (completeness is not used); the order cone `K` is a cone in the
  sense of Definition B.2.1(1) (`IsCone`: closed, convex, `μK ⊆ K`, `K ∩ (−K) = {0}`);
  `x ≤_K y`, `x <_K y`, `x ≪_K y` are `y − x ∈ K`, `∈ K \ {0}`, `∈ interior K` (p. 281).
* `S : X → X` with `MapsTo S C C`; only its values on `C` are used. `Sⁿ` is `S^[n]`.
* The order interval `[x, y]` is `orderInterval K C x y`; for the competitive order of
  Appendix E it is `orderIntervalK` (`orderIntervalK_eq_orderInterval`, by `rfl`).
* Convexity of `C` (part of the setting of Definition D.1.1) is not used and not assumed.

## Continuity and closedness

The proof uses that `S` is continuous and that the limits lie in `C`; these are the
hypotheses `hcont` (`ContinuousOn S C`) and `hcl` (`closure (S '' Ĩ) ⊆ C`, which holds when `C`
is closed, see `lem_D_1_2_of_isClosed`). Both hold in every application in the book (in
Lemma D.1.3 `S` is continuous and `S(Ĩ)` has compact closure in `Ĩ`; in Appendix E, `S` is
continuous and `C = C₁ × C₂` is closed).

Order compactness is used only for the interval `[u₁, u₂]` (`IsCompact (closure (S '' Ĩ))`);
the core statements `tendsto_minimal_fixedPoint` and `tendsto_maximal_fixedPoint` assume only
this instance.

## Main definitions

* `ReactionDiffusionLib.LamLou.DancerHess.orderInterval`
* `ReactionDiffusionLib.LamLou.DancerHess.IsMonotoneOn`
* `ReactionDiffusionLib.LamLou.DancerHess.IsStrictlyMonotoneOn`
* `ReactionDiffusionLib.LamLou.DancerHess.IsStronglyMonotoneOn`
* `ReactionDiffusionLib.LamLou.DancerHess.IsOrderCompactOn`

## Main results

* `ReactionDiffusionLib.LamLou.DancerHess.IsMonotoneOn.mapsTo_orderInterval`
* `ReactionDiffusionLib.LamLou.DancerHess.tendsto_minimal_fixedPoint`
* `ReactionDiffusionLib.LamLou.DancerHess.tendsto_maximal_fixedPoint`
* `ReactionDiffusionLib.LamLou.DancerHess.lem_D_1_2`
* `ReactionDiffusionLib.LamLou.DancerHess.lem_D_1_2_of_isClosed`
* `ReactionDiffusionLib.LamLou.DancerHess.lem_D_1_2_nonvacuous`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix D, Definition D.1.1 and Lemma D.1.2.
-/

public section

namespace ReactionDiffusionLib.LamLou.DancerHess

open Set Filter Topology
open scoped Pointwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Order interval** (Lam–Lou, p. 282): `[x, y] = {z ∈ C : x ≤_K z ≤_K y}`. Defined for all
`x, y` (the book writes it when `x <_K y`). -/
@[expose] def orderInterval (K C : Set X) (x y : X) : Set X :=
  {z ∈ C | z - x ∈ K ∧ y - z ∈ K}

/-- **Monotone map** (Lam–Lou, Definition D.1.1(1)): `x <_K x̄` implies `S(x) ≤_K S(x̄)`, for
`x, x̄ ∈ C`. -/
@[expose] def IsMonotoneOn (K C : Set X) (S : X → X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, y - x ∈ K \ {0} → S y - S x ∈ K

/-- **Strictly monotone map** (Lam–Lou, Definition D.1.1(2)): `x <_K x̄` implies
`S(x) <_K S(x̄)`, for `x, x̄ ∈ C`. -/
@[expose] def IsStrictlyMonotoneOn (K C : Set X) (S : X → X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, y - x ∈ K \ {0} → S y - S x ∈ K \ {0}

/-- **Strongly monotone map** (Lam–Lou, Definition D.1.1(3)): `x <_K x̄` implies
`S(x) ≪_K S(x̄)`, for `x, x̄ ∈ C`. -/
@[expose] def IsStronglyMonotoneOn (K C : Set X) (S : X → X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, y - x ∈ K \ {0} → S y - S x ∈ interior K

/-- **Order compact map** (Lam–Lou, p. 282): "`S([x₁, x₂])` has compact closure in `X` for
every `x₁ <_K x₂`" (with `x₁, x₂ ∈ C`). -/
@[expose] def IsOrderCompactOn (K C : Set X) (S : X → X) : Prop :=
  ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → IsCompact (closure (S '' orderInterval K C x₁ x₂))

/-- The order interval `[x, y]_K` of Appendix E is the order interval for the cone
`K = X₁⁺ × (−X₂⁺)` in `C = C₁ × C₂`. -/
theorem orderIntervalK_eq_orderInterval {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] (P₁ : Set X₁) (P₂ : Set X₂)
    (C₁ : Set X₁) (C₂ : Set X₂) (x y : X₁ × X₂) :
    orderIntervalK P₁ P₂ C₁ C₂ x y = orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) x y :=
  rfl

/-- A competition system (Appendix E, (H1)) is strictly monotone for the competitive order. -/
theorem isStrictlyMonotoneOn_of_isCompetitionSystem {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] {P₁ C₁ : Set X₁}
    {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    IsStrictlyMonotoneOn (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) S :=
  hS.h1_strictMono

variable {K C : Set X} {S : X → X}

omit [NormedSpace ℝ X] in
theorem mem_orderInterval_iff {x y z : X} :
    z ∈ orderInterval K C x y ↔ z ∈ C ∧ z - x ∈ K ∧ y - z ∈ K :=
  Iff.rfl

omit [NormedSpace ℝ X] in
theorem orderInterval_subset (x y : X) : orderInterval K C x y ⊆ C :=
  fun _ hz => hz.1

/-- Strongly monotone maps are strictly monotone. -/
theorem IsStronglyMonotoneOn.isStrictlyMonotoneOn (hK : IsCone K)
    (hS : IsStronglyMonotoneOn K C S) : IsStrictlyMonotoneOn K C S := by
  intro x hx y hy hxy
  have h := hS x hx y hy hxy
  refine ⟨interior_subset h, fun h0 => ?_⟩
  have h0' : S y - S x = 0 := h0
  rw [h0'] at h
  -- `0 ∈ interior K` would make `K` a neighbourhood of `0`, so `K = −K`, contradicting
  -- `K ∩ (−K) = {0}` and `y − x ∈ K \ {0}`.
  have hnbhd : K ∈ 𝓝 (0 : X) := mem_interior_iff_mem_nhds.1 h
  have hneg : ∀ᶠ t : ℝ in 𝓝 0, t • -(y - x) ∈ K := by
    have hc : Tendsto (fun t : ℝ => t • -(y - x)) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id.smul_const (-(y - x)) : Tendsto (fun t : ℝ => t • -(y - x))
        (𝓝 0) (𝓝 ((0 : ℝ) • -(y - x))))
    exact hc hnbhd
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t • -(y - x) ∈ K ∧ 0 < t :=
    (hneg.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, ht, htpos⟩ := hev.exists
  have hmem : -(y - x) ∈ K := by
    have := AppC.smul_mem hK (inv_nonneg.2 htpos.le) ht
    rwa [smul_smul, inv_mul_cancel₀ htpos.ne', one_smul] at this
  exact hxy.2 (AppC.eq_zero_of_neg_mem hK hxy.1 hmem)

omit [NormedSpace ℝ X] in
/-- Strictly monotone maps are monotone. -/
theorem IsStrictlyMonotoneOn.isMonotoneOn (hS : IsStrictlyMonotoneOn K C S) :
    IsMonotoneOn K C S :=
  fun x hx y hy hxy => (hS x hx y hy hxy).1

/-- A monotone map preserves `≤_K` (not only `<_K`). -/
theorem IsMonotoneOn.sub_mem (hK : IsCone K) (hS : IsMonotoneOn K C S) {x y : X} (hx : x ∈ C)
    (hy : y ∈ C) (hxy : y - x ∈ K) : S y - S x ∈ K := by
  by_cases h0 : y - x = 0
  · rw [sub_eq_zero.1 h0, sub_self]
    exact AppC.zero_mem hK
  · exact hS x hx y hy ⟨hxy, h0⟩

/-- A monotone map preserves `≤_K` along iterates. -/
theorem IsMonotoneOn.iterate_sub_mem (hK : IsCone K) (hS : IsMonotoneOn K C S)
    (hmaps : MapsTo S C C) {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy : y - x ∈ K) (n : ℕ) :
    S^[n] y - S^[n] x ∈ K := by
  induction n with
  | zero => simpa using hxy
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact hS.sub_mem hK (hmaps.iterate n hx) (hmaps.iterate n hy) ih

/-- **`S` maps `Ĩ` into itself** (Lam–Lou, p. 282): if `S` is monotone, `u₁` is a
subequilibrium and `u₂` a superequilibrium, then `S` maps `[u₁, u₂]` into itself. -/
theorem IsMonotoneOn.mapsTo_orderInterval (hK : IsCone K) (hS : IsMonotoneOn K C S)
    (hmaps : MapsTo S C C) {u₁ u₂ : X} (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C) (h₁ : S u₁ - u₁ ∈ K)
    (h₂ : u₂ - S u₂ ∈ K) : MapsTo S (orderInterval K C u₁ u₂) (orderInterval K C u₁ u₂) := by
  intro z hz
  refine ⟨hmaps hz.1, ?_, ?_⟩
  · exact AppC.sub_mem_trans hK h₁ (hS.sub_mem hK hu₁ hz.1 hz.2.1)
  · exact AppC.sub_mem_trans hK (hS.sub_mem hK hz.1 hu₂ hz.2.2) h₂

omit [NormedSpace ℝ X] in
/-- The iterates of a strict subequilibrium are strict subequilibria. -/
theorem IsStrictlyMonotoneOn.iterate_strictSub (hS : IsStrictlyMonotoneOn K C S)
    (hmaps : MapsTo S C C) {u : X} (hu : u ∈ C) (h : S u - u ∈ K \ {0}) (n : ℕ) :
    S (S^[n] u) - S^[n] u ∈ K \ {0} := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hS _ (hmaps.iterate n hu) _ (hmaps (hmaps.iterate n hu)) ih

omit [NormedSpace ℝ X] in
/-- The iterates of a strict superequilibrium are strict superequilibria. -/
theorem IsStrictlyMonotoneOn.iterate_strictSuper (hS : IsStrictlyMonotoneOn K C S)
    (hmaps : MapsTo S C C) {u : X} (hu : u ∈ C) (h : u - S u ∈ K \ {0}) (n : ℕ) :
    S^[n] u - S (S^[n] u) ∈ K \ {0} := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hS _ (hmaps (hmaps.iterate n hu)) _ (hmaps.iterate n hu) ih

omit [NormedSpace ℝ X] in
/-- An orbit in a set `I` mapped into itself, with `S(I)` precompact, has precompact range. -/
theorem isCompact_closure_range_iterate {I : Set X} (hmaps : MapsTo S I I) {x : X} (hx : x ∈ I)
    (hc : IsCompact (closure (S '' I))) :
    IsCompact (closure (range fun n : ℕ => S^[n] x)) := by
  refine (hc.insert x).closure_of_subset ?_
  rintro _ ⟨n, rfl⟩
  rcases n with _ | m
  · exact mem_insert _ _
  · refine mem_insert_of_mem _ (subset_closure ⟨S^[m] x, hmaps.iterate m hx, ?_⟩)
    simp only [Function.iterate_succ_apply']

omit [NormedSpace ℝ X] in
/-- A limit of an orbit in `I` lies in `closure (S '' I)`; if this closure lies in `C` and `S`
is continuous on `C`, the limit is a fixed point in `C`. -/
theorem fixedPoint_of_tendsto_iterate {I : Set X} (hmaps : MapsTo S I I) (hIC : I ⊆ C)
    (hcl : closure (S '' I) ⊆ C) (hcont : ContinuousOn S C) {x L : X} (hx : x ∈ I)
    (hL : Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 L)) : L ∈ C ∧ S L = L := by
  have hL' : Tendsto (fun n : ℕ => S (S^[n] x)) atTop (𝓝 L) := by
    refine ((tendsto_add_atTop_iff_nat 1).2 hL).congr fun n => ?_
    rw [Function.iterate_succ_apply']
  have hLC : L ∈ C := hcl (mem_closure_of_tendsto hL' (Eventually.of_forall fun n =>
    ⟨S^[n] x, hmaps.iterate n hx, rfl⟩))
  refine ⟨hLC, ?_⟩
  have h1 : Tendsto (fun n : ℕ => S (S^[n] x)) atTop (𝓝 (S L)) :=
    ((hcont L hLC).tendsto).comp (tendsto_nhdsWithin_iff.2
      ⟨hL, Eventually.of_forall fun n => hIC (hmaps.iterate n hx)⟩)
  exact tendsto_nhds_unique h1 hL'

/-- **Lam–Lou, Lemma D.1.2, lower half.** If `S` is strictly monotone and continuous on `C`,
`u₁` is a strict subequilibrium, `u₂` a superequilibrium, `u₁ ≤_K u₂`, and `S([u₁, u₂])` has
compact closure contained in `C`, then `xₙ = Sⁿ(u₁)` is increasing, each `xₙ` is a strict
subequilibrium, and `xₙ` converges to the minimal fixed point `E̲` of `S` in `[u₁, u₂]`. -/
theorem tendsto_minimal_fixedPoint (hK : IsCone K) (hS : IsStrictlyMonotoneOn K C S)
    (hmaps : MapsTo S C C) (hcont : ContinuousOn S C) {u₁ u₂ : X} (hu₁ : u₁ ∈ C)
    (hu₂ : u₂ ∈ C) (h₁ : S u₁ - u₁ ∈ K \ {0}) (h₂ : u₂ - S u₂ ∈ K) (h₁₂ : u₂ - u₁ ∈ K)
    (hc : IsCompact (closure (S '' orderInterval K C u₁ u₂)))
    (hcl : closure (S '' orderInterval K C u₁ u₂) ⊆ C) :
    (∀ n : ℕ, S^[n + 1] u₁ - S^[n] u₁ ∈ K) ∧
    (∀ n : ℕ, S (S^[n] u₁) - S^[n] u₁ ∈ K \ {0}) ∧
    ∃ E ∈ orderInterval K C u₁ u₂, S E = E ∧
      (∀ E' ∈ orderInterval K C u₁ u₂, S E' = E' → E' - E ∈ K) ∧
      Tendsto (fun n : ℕ => S^[n] u₁) atTop (𝓝 E) := by
  set I := orderInterval K C u₁ u₂
  have hmono := hS.isMonotoneOn
  have hI : MapsTo S I I := hmono.mapsTo_orderInterval hK hmaps hu₁ hu₂ h₁.1 h₂
  have hu₁I : u₁ ∈ I := ⟨hu₁, by simpa using AppC.zero_mem hK, h₁₂⟩
  have hsub := hS.iterate_strictSub hmaps hu₁ h₁
  have hinc : ∀ n : ℕ, S^[n + 1] u₁ - S^[n] u₁ ∈ K := fun n => by
    rw [Function.iterate_succ_apply']
    exact (hsub n).1
  refine ⟨hinc, hsub, ?_⟩
  obtain ⟨E, hE, hup⟩ := AppC.exists_tendsto_of_monotone hK hinc
    (isCompact_closure_range_iterate hI hu₁I hc)
  obtain ⟨hEC, hfix⟩ := fixedPoint_of_tendsto_iterate hI (orderInterval_subset _ _) hcl hcont
    hu₁I hE
  have hEI : E ∈ I := by
    refine ⟨hEC, by simpa using hup 0, ?_⟩
    exact AppC.sub_mem_of_tendsto hK hE tendsto_const_nhds fun n => (hI.iterate n hu₁I).2.2
  refine ⟨E, hEI, hfix, fun E' hE' hfix' => ?_, hE⟩
  have hn : ∀ n : ℕ, E' - S^[n] u₁ ∈ K := fun n => by
    have := hmono.iterate_sub_mem hK hmaps hu₁ hE'.1 hE'.2.1 n
    rwa [Function.iterate_fixed hfix'] at this
  exact AppC.sub_mem_of_tendsto hK hE tendsto_const_nhds hn

/-- **Lam–Lou, Lemma D.1.2, upper half.** If `S` is strictly monotone and continuous on `C`,
`u₂` is a strict superequilibrium, `u₁` a subequilibrium, `u₁ ≤_K u₂`, and `S([u₁, u₂])` has
compact closure contained in `C`, then `yₙ = Sⁿ(u₂)` is decreasing, each `yₙ` is a strict
superequilibrium, and `yₙ` converges to the maximal fixed point `Ē` of `S` in `[u₁, u₂]`. -/
theorem tendsto_maximal_fixedPoint (hK : IsCone K) (hS : IsStrictlyMonotoneOn K C S)
    (hmaps : MapsTo S C C) (hcont : ContinuousOn S C) {u₁ u₂ : X} (hu₁ : u₁ ∈ C)
    (hu₂ : u₂ ∈ C) (h₁ : S u₁ - u₁ ∈ K) (h₂ : u₂ - S u₂ ∈ K \ {0}) (h₁₂ : u₂ - u₁ ∈ K)
    (hc : IsCompact (closure (S '' orderInterval K C u₁ u₂)))
    (hcl : closure (S '' orderInterval K C u₁ u₂) ⊆ C) :
    (∀ n : ℕ, S^[n] u₂ - S^[n + 1] u₂ ∈ K) ∧
    (∀ n : ℕ, S^[n] u₂ - S (S^[n] u₂) ∈ K \ {0}) ∧
    ∃ E ∈ orderInterval K C u₁ u₂, S E = E ∧
      (∀ E' ∈ orderInterval K C u₁ u₂, S E' = E' → E - E' ∈ K) ∧
      Tendsto (fun n : ℕ => S^[n] u₂) atTop (𝓝 E) := by
  set I := orderInterval K C u₁ u₂
  have hmono := hS.isMonotoneOn
  have hI : MapsTo S I I := hmono.mapsTo_orderInterval hK hmaps hu₁ hu₂ h₁ h₂.1
  have hu₂I : u₂ ∈ I := ⟨hu₂, h₁₂, by simpa using AppC.zero_mem hK⟩
  have hsup := hS.iterate_strictSuper hmaps hu₂ h₂
  have hdec : ∀ n : ℕ, S^[n] u₂ - S^[n + 1] u₂ ∈ K := fun n => by
    rw [Function.iterate_succ_apply']
    exact (hsup n).1
  refine ⟨hdec, hsup, ?_⟩
  obtain ⟨E, hE, hlow⟩ := AppC.exists_tendsto_of_antitone hK hdec
    (isCompact_closure_range_iterate hI hu₂I hc)
  obtain ⟨hEC, hfix⟩ := fixedPoint_of_tendsto_iterate hI (orderInterval_subset _ _) hcl hcont
    hu₂I hE
  have hEI : E ∈ I := by
    refine ⟨hEC, ?_, by simpa using hlow 0⟩
    exact AppC.sub_mem_of_tendsto hK tendsto_const_nhds hE fun n => (hI.iterate n hu₂I).2.1
  refine ⟨E, hEI, hfix, fun E' hE' hfix' => ?_, hE⟩
  have hn : ∀ n : ℕ, S^[n] u₂ - E' ∈ K := fun n => by
    have := hmono.iterate_sub_mem hK hmaps hE'.1 hu₂ hE'.2.2 n
    rwa [Function.iterate_fixed hfix'] at this
  exact AppC.sub_mem_of_tendsto hK tendsto_const_nhds hE hn

/-- **Lam–Lou, Lemma D.1.2** (p. 282). Let `S : C → C` be order compact and strictly monotone,
and let `u₁ < u₂` in `C` be a strict subequilibrium and a strict superequilibrium. Then
`xₙ = Sⁿ(u₁)` increases to the minimal fixed point `E̲` in `Ĩ` and `yₙ = Sⁿ(u₂)` decreases to
the maximal fixed point `Ē` in `Ĩ` (`n ∈ ℕ`); every `xₙ` is a strict subequilibrium and every
`yₙ` a strict superequilibrium.

The proof uses that `S` is continuous and that the limits lie in `C`; these are `hcont`
and `hcl` (see the module docstring). -/
theorem lem_D_1_2 (hK : IsCone K) (hmaps : MapsTo S C C) (hoc : IsOrderCompactOn K C S)
    (hS : IsStrictlyMonotoneOn K C S) (hcont : ContinuousOn S C) {u₁ u₂ : X} (hu₁ : u₁ ∈ C)
    (hu₂ : u₂ ∈ C) (h₁ : S u₁ - u₁ ∈ K \ {0}) (h₂ : u₂ - S u₂ ∈ K \ {0})
    (h₁₂ : u₂ - u₁ ∈ K \ {0}) (hcl : closure (S '' orderInterval K C u₁ u₂) ⊆ C) :
    ((∀ n : ℕ, S^[n + 1] u₁ - S^[n] u₁ ∈ K) ∧
      ∃ E ∈ orderInterval K C u₁ u₂, S E = E ∧
        (∀ E' ∈ orderInterval K C u₁ u₂, S E' = E' → E' - E ∈ K) ∧
        Tendsto (fun n : ℕ => S^[n] u₁) atTop (𝓝 E)) ∧
    ((∀ n : ℕ, S^[n] u₂ - S^[n + 1] u₂ ∈ K) ∧
      ∃ E ∈ orderInterval K C u₁ u₂, S E = E ∧
        (∀ E' ∈ orderInterval K C u₁ u₂, S E' = E' → E - E' ∈ K) ∧
        Tendsto (fun n : ℕ => S^[n] u₂) atTop (𝓝 E)) ∧
    ∀ n : ℕ, S (S^[n] u₁) - S^[n] u₁ ∈ K \ {0} ∧ S^[n] u₂ - S (S^[n] u₂) ∈ K \ {0} := by
  have hc := hoc u₁ hu₁ u₂ hu₂ h₁₂
  obtain ⟨hinc, hsub, hlo⟩ :=
    tendsto_minimal_fixedPoint hK hS hmaps hcont hu₁ hu₂ h₁ h₂.1 h₁₂.1 hc hcl
  obtain ⟨hdec, hsup, hhi⟩ :=
    tendsto_maximal_fixedPoint hK hS hmaps hcont hu₁ hu₂ h₁.1 h₂ h₁₂.1 hc hcl
  exact ⟨⟨hinc, hlo⟩, ⟨hdec, hhi⟩, fun n => ⟨hsub n, hsup n⟩⟩

/-- **Lam–Lou, Lemma D.1.2, for closed `C`** (as in Appendix E, where `C = C₁ × C₂` is
closed): the hypothesis that the limits lie in `C` is automatic. -/
theorem lem_D_1_2_of_isClosed (hK : IsCone K) (hC : IsClosed C) (hmaps : MapsTo S C C)
    (hoc : IsOrderCompactOn K C S) (hS : IsStrictlyMonotoneOn K C S) (hcont : ContinuousOn S C)
    {u₁ u₂ : X} (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C) (h₁ : S u₁ - u₁ ∈ K \ {0})
    (h₂ : u₂ - S u₂ ∈ K \ {0}) (h₁₂ : u₂ - u₁ ∈ K \ {0}) :
    ((∀ n : ℕ, S^[n + 1] u₁ - S^[n] u₁ ∈ K) ∧
      ∃ E ∈ orderInterval K C u₁ u₂, S E = E ∧
        (∀ E' ∈ orderInterval K C u₁ u₂, S E' = E' → E' - E ∈ K) ∧
        Tendsto (fun n : ℕ => S^[n] u₁) atTop (𝓝 E)) ∧
    ((∀ n : ℕ, S^[n] u₂ - S^[n + 1] u₂ ∈ K) ∧
      ∃ E ∈ orderInterval K C u₁ u₂, S E = E ∧
        (∀ E' ∈ orderInterval K C u₁ u₂, S E' = E' → E - E' ∈ K) ∧
        Tendsto (fun n : ℕ => S^[n] u₂) atTop (𝓝 E)) ∧
    ∀ n : ℕ, S (S^[n] u₁) - S^[n] u₁ ∈ K \ {0} ∧ S^[n] u₂ - S (S^[n] u₂) ∈ K \ {0} :=
  lem_D_1_2 hK hmaps hoc hS hcont hu₁ hu₂ h₁ h₂ h₁₂ <|
    closure_minimal ((image_mono (orderInterval_subset u₁ u₂)).trans (image_subset_iff.2 hmaps))
      hC

/-! ### Non-vacuity -/

private theorem isCone_Ici_zero : IsCone (Ici (0 : ℝ)) := by
  refine ⟨⟨isClosed_Ici, convex_Ici 0⟩, ?_, ?_⟩
  · rintro μ hμ _ ⟨x, hx, rfl⟩
    exact mul_nonneg hμ hx
  · ext x
    simp only [mem_inter_iff, mem_Ici, Set.mem_neg, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      linarith
    · rintro rfl
      simp

/-- **Non-vacuity of Lemma D.1.2.** On `X = ℝ` with `K = C = [0, ∞)`, the map
`S(x) = (x + 1)/2` satisfies all hypotheses with `u₁ = 0`, `u₂ = 2`; both orbits converge to
the fixed point `1`. -/
theorem lem_D_1_2_nonvacuous :
    let S : ℝ → ℝ := fun x => (x + 1) / 2
    IsOrderCompactOn (Ici 0) (Ici 0) S ∧ IsStrictlyMonotoneOn (Ici 0) (Ici 0) S ∧
      Tendsto (fun n : ℕ => S^[n] 0) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => S^[n] 2) atTop (𝓝 1) := by
  intro S
  have hK := isCone_Ici_zero
  have hmaps : MapsTo S (Ici 0) (Ici 0) := fun x (hx : (0 : ℝ) ≤ x) => by
    change (0 : ℝ) ≤ (x + 1) / 2
    positivity
  have hoc : IsOrderCompactOn (Ici 0) (Ici 0) S := by
    intro x₁ _ x₂ _ _
    have hb : Bornology.IsBounded (S '' orderInterval (Ici 0) (Ici 0) x₁ x₂) := by
      refine ((Metric.isBounded_Icc ((x₁ + 1) / 2) ((x₂ + 1) / 2))).subset ?_
      rintro _ ⟨z, ⟨-, hz₁, hz₂⟩, rfl⟩
      simp only [mem_Ici, sub_nonneg] at hz₁ hz₂
      exact ⟨by change (x₁ + 1) / 2 ≤ (z + 1) / 2; linarith,
        by change (z + 1) / 2 ≤ (x₂ + 1) / 2; linarith⟩
    exact hb.isCompact_closure
  have hS : IsStrictlyMonotoneOn (Ici 0) (Ici 0) S := by
    rintro x - y - ⟨hxy, hne⟩
    simp only [mem_Ici, sub_nonneg, mem_singleton_iff, sub_eq_zero] at hxy hne
    refine ⟨?_, fun h => hne ?_⟩
    · change (0 : ℝ) ≤ (y + 1) / 2 - (x + 1) / 2
      linarith
    · change (y + 1) / 2 - (x + 1) / 2 = 0 at h
      linarith
  have hcont : ContinuousOn S (Ici 0) := by fun_prop
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := le_refl 0
  have h2 : (2 : ℝ) ∈ Ici (0 : ℝ) := by norm_num
  have key := lem_D_1_2_of_isClosed hK isClosed_Ici hmaps hoc hS hcont h0 h2
    (by refine ⟨?_, ?_⟩ <;> norm_num [S]) (by refine ⟨?_, ?_⟩ <;> norm_num [S])
    (by refine ⟨?_, ?_⟩ <;> norm_num)
  obtain ⟨⟨-, E, -, hE, -, hlim⟩, ⟨-, F, -, hF, -, hlim'⟩, -⟩ := key
  have hfix : ∀ p : ℝ, S p = p → p = 1 := fun p hp => by
    change (p + 1) / 2 = p at hp
    linarith
  rw [hfix E hE] at hlim
  rw [hfix F hF] at hlim'
  exact ⟨hoc, hS, hlim, hlim'⟩

end ReactionDiffusionLib.LamLou.DancerHess

end
