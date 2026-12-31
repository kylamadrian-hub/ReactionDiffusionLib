/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Dynamics.OmegaLimit
public import ReactionDiffusionLib.LamLou.AppE.Internal.BoundaryEigenvector

/-!
# Omega limit sets lie in `I = [E₂, E₁]_K` (first assertion of Lam–Lou, Theorem E.1.7)

Under (H1)–(H4) of Lam–Lou, Section E.1, every orbit of `S` in `C` has its omega limit set in
the order interval `I = [E₂, E₁]_K`. As in the book: `(0, x₂) ≤_K (x₁, x₂) ≤_K (x₁, 0)`, so by
monotonicity (H1) `Sⁿ(0, x₂) ≤_K Sⁿ(x) ≤_K Sⁿ(x₁, 0)` (E.1), and by (H3) the outer orbits converge
to `E₂` (or to `E₀` when `x₂ = 0`) and to `E₁` (or to `E₀`); `K` is closed.

This is the first conjunct of the statements of Theorems E.1.7 and E.1.15. A fixed point
in `C` is `E₀`, `E₁`, `E₂` or positive (from (H3) and (H4)).

## Main results

* `ReactionDiffusionLib.LamLou.AppE.sub_mem_of_sub_mem`
* `ReactionDiffusionLib.LamLou.AppE.map_zero_of_isCompetitionSystem`
* `ReactionDiffusionLib.LamLou.AppE.omegaLimit_subset_orderIntervalK`
* `ReactionDiffusionLib.LamLou.AppE.fixed_mem_orderIntervalK_cases`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Theorem E.1.7 (first paragraph of the proof, (E.1)).
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE

open Set Filter Topology
open scoped Pointwise

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

/-- The competitive cone `K = X₁^+ × (−X₂^+)` is a cone. -/
theorem isCone_K (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    IsCone (P₁ ×ˢ (-P₂)) :=
  isCone_prod hS.solid_P₁.1 (isCone_neg hS.solid_P₂.1)

/-- Monotonicity (from (H1)): `x ≤_K y` in `C` implies `S(x) ≤_K S(y)`. -/
theorem sub_mem_of_sub_mem (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x y : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) (hy : y ∈ C₁ ×ˢ C₂) (hxy : y - x ∈ P₁ ×ˢ (-P₂)) :
    S y - S x ∈ P₁ ×ˢ (-P₂) := by
  by_cases h : y - x = 0
  · rw [sub_eq_zero.1 h, sub_self]
    exact AppC.zero_mem (isCone_K hS)
  · exact (hS.h1_strictMono x hx y hy ⟨hxy, h⟩).1

/-- Monotonicity of the iterates. -/
theorem iterate_sub_mem_of_sub_mem (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x y : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) (hy : y ∈ C₁ ×ˢ C₂) (hxy : y - x ∈ P₁ ×ˢ (-P₂))
    (n : ℕ) : S^[n] y - S^[n] x ∈ P₁ ×ˢ (-P₂) := by
  induction n with
  | zero => simpa using hxy
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact sub_mem_of_sub_mem hS (hS.mapsTo.iterate n hx) (hS.mapsTo.iterate n hy) ih

/-- Under (H3), `S(E₀) = E₀`. -/
theorem map_zero_of_isCompetitionSystem (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    S 0 = 0 := by
  have h1 := hS.h3_mapsTo₁ (x := ((0 : X₁), (0 : X₂)))
    ⟨AppC.zero_mem hS.solid_C₁.1, mem_singleton _⟩
  have h2 := hS.h3_mapsTo₂ (x := ((0 : X₁), (0 : X₂)))
    ⟨mem_singleton _, AppC.zero_mem hS.solid_C₂.1⟩
  exact Prod.ext h2.1 h1.2

/-- The orbit of `(0, x₂)` converges to some `L ≥_K E₂` (namely `E₂`, or `E₀` if `x₂ = 0`). -/
theorem exists_tendsto_axis₂ (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x₂ : X₂} (hx₂ : x₂ ∈ C₂) :
    ∃ L, Tendsto (fun n : ℕ => S^[n] ((0 : X₁), x₂)) atTop (𝓝 L) ∧
      L - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂) := by
  by_cases h : x₂ = 0
  · subst h
    refine ⟨0, ?_, ?_⟩
    · have : ∀ n : ℕ, S^[n] ((0 : X₁), (0 : X₂)) = 0 := fun n =>
        Function.iterate_fixed (map_zero_of_isCompetitionSystem hS) n
      simp only [this]
      exact tendsto_const_nhds
    · refine ⟨?_, ?_⟩
      · change (0 : X₁) - 0 ∈ P₁
        rw [sub_zero]
        exact AppC.zero_mem hS.solid_P₁.1
      · change (0 : X₂) - xhat₂ ∈ -P₂
        rw [Set.mem_neg, zero_sub, neg_neg]
        exact hS.C₂_subset (interior_subset hS.h3_mem₂)
  · refine ⟨((0 : X₁), xhat₂), hS.h3_tendsto₂ x₂ ⟨hx₂, h⟩, ?_⟩
    rw [sub_self]
    exact AppC.zero_mem (isCone_K hS)

/-- The orbit of `(x₁, 0)` converges to some `L ≤_K E₁` (namely `E₁`, or `E₀` if `x₁ = 0`). -/
theorem exists_tendsto_axis₁ (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x₁ : X₁} (hx₁ : x₁ ∈ C₁) :
    ∃ L, Tendsto (fun n : ℕ => S^[n] (x₁, (0 : X₂))) atTop (𝓝 L) ∧
      (xhat₁, (0 : X₂)) - L ∈ P₁ ×ˢ (-P₂) := by
  by_cases h : x₁ = 0
  · subst h
    refine ⟨0, ?_, ?_⟩
    · have : ∀ n : ℕ, S^[n] ((0 : X₁), (0 : X₂)) = 0 := fun n =>
        Function.iterate_fixed (map_zero_of_isCompetitionSystem hS) n
      simp only [this]
      exact tendsto_const_nhds
    · refine ⟨?_, ?_⟩
      · change xhat₁ - 0 ∈ P₁
        rw [sub_zero]
        exact hS.C₁_subset (interior_subset hS.h3_mem₁)
      · change (0 : X₂) - 0 ∈ -P₂
        rw [sub_zero]
        exact AppC.zero_mem (isCone_neg hS.solid_P₂.1)
  · refine ⟨(xhat₁, (0 : X₂)), hS.h3_tendsto₁ x₁ ⟨hx₁, h⟩, ?_⟩
    rw [sub_self]
    exact AppC.zero_mem (isCone_K hS)

/-- **First assertion of Lam–Lou, Theorem E.1.7**: `ω(x) ⊂ I = [E₂, E₁]_K` for `x ∈ C`. -/
theorem omegaLimit_subset_orderIntervalK
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    ∀ x ∈ C₁ ×ˢ C₂, omegaLimit atTop (fun n : ℕ => S^[n]) {x} ⊆
      orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0) := by
  intro x hx y hy
  have hK := isCone_K hS
  rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hy
  obtain ⟨ψ, hψ, hlim⟩ := hy.tendsto_subseq
  have hψt := hψ.tendsto_atTop
  have hC : IsClosed (C₁ ×ˢ C₂) :=
    (AppC.isClosed hS.solid_C₁.1).prod (AppC.isClosed hS.solid_C₂.1)
  have hyC : y ∈ C₁ ×ˢ C₂ :=
    hC.mem_of_tendsto hlim (Eventually.of_forall fun n => hS.mapsTo.iterate (ψ n) hx)
  -- lower bound `(0, x₂) ≤_K x`
  have ha : ((0 : X₁), x.2) ∈ C₁ ×ˢ C₂ := ⟨AppC.zero_mem hS.solid_C₁.1, hx.2⟩
  have hax : x - ((0 : X₁), x.2) ∈ P₁ ×ˢ (-P₂) := by
    refine ⟨?_, ?_⟩
    · change x.1 - 0 ∈ P₁
      rw [sub_zero]
      exact hS.C₁_subset hx.1
    · change x.2 - x.2 ∈ -P₂
      rw [sub_self]
      exact AppC.zero_mem (isCone_neg hS.solid_P₂.1)
  -- upper bound `x ≤_K (x₁, 0)`
  have hb : (x.1, (0 : X₂)) ∈ C₁ ×ˢ C₂ := ⟨hx.1, AppC.zero_mem hS.solid_C₂.1⟩
  have hxb : (x.1, (0 : X₂)) - x ∈ P₁ ×ˢ (-P₂) := by
    refine ⟨?_, ?_⟩
    · change x.1 - x.1 ∈ P₁
      rw [sub_self]
      exact AppC.zero_mem hS.solid_P₁.1
    · change (0 : X₂) - x.2 ∈ -P₂
      rw [Set.mem_neg, zero_sub, neg_neg]
      exact hS.C₂_subset hx.2
  obtain ⟨L, hL, hLE⟩ := exists_tendsto_axis₂ hS hx.2
  obtain ⟨U, hU, hUE⟩ := exists_tendsto_axis₁ hS hx.1
  have hyL : y - L ∈ P₁ ×ˢ (-P₂) :=
    (AppC.isClosed hK).mem_of_tendsto (hlim.sub (hL.comp hψt))
      (Eventually.of_forall fun n => iterate_sub_mem_of_sub_mem hS ha hx hax (ψ n))
  have hUy : U - y ∈ P₁ ×ˢ (-P₂) :=
    (AppC.isClosed hK).mem_of_tendsto ((hU.comp hψt).sub hlim)
      (Eventually.of_forall fun n => iterate_sub_mem_of_sub_mem hS hx hb hxb (ψ n))
  exact ⟨hyC, AppC.sub_mem_trans hK hLE hyL, AppC.sub_mem_trans hK hUy hUE⟩

/-- A fixed point of `S` in `C` is `E₀`, `E₁`, `E₂`, or positive (it lies in `Int C`), by (H3)
and (H4). -/
theorem fixed_mem_orderIntervalK_cases (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {p : X₁ × X₂} (hp : p ∈ C₁ ×ˢ C₂) (hfix : S p = p) :
    p = 0 ∨ p = (xhat₁, 0) ∨ p = (0, xhat₂) ∨ p ∈ interior (C₁ ×ˢ C₂) := by
  have hconst : ∀ n : ℕ, S^[n] p = p := fun n => Function.iterate_fixed hfix n
  by_cases h1 : p.1 = 0
  · by_cases h2 : p.2 = 0
    · exact Or.inl (Prod.ext h1 h2)
    · refine Or.inr (Or.inr (Or.inl ?_))
      have hpe : ((0 : X₁), p.2) = p := Prod.ext h1.symm rfl
      have hlim := hS.h3_tendsto₂ p.2 ⟨hp.2, h2⟩
      rw [hpe] at hlim
      simp only [hconst] at hlim
      exact tendsto_nhds_unique tendsto_const_nhds hlim
  · by_cases h2 : p.2 = 0
    · refine Or.inr (Or.inl ?_)
      have hpe : (p.1, (0 : X₂)) = p := Prod.ext rfl h2.symm
      have hlim := hS.h3_tendsto₁ p.1 ⟨hp.1, h1⟩
      rw [hpe] at hlim
      simp only [hconst] at hlim
      exact tendsto_nhds_unique tendsto_const_nhds hlim
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [← hfix]
      exact hS.h4_interior p hp h1 h2

end ReactionDiffusionLib.LamLou.AppE

end
