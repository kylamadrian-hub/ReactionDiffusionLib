/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.Internal.ThmE17.Convergence
public import ReactionDiffusionLib.LamLou.Internal.DancerHess.ConnectingOrbit
public import ReactionDiffusionLib.LamLou.Internal.IndexE15.HypothesisII
public import ReactionDiffusionLib.LamLou.AppE.LemE_1_4

/-!
# Dichotomy for competition systems (Lam–Lou, Theorem E.1.7)

Lam–Lou, proof of Theorem E.1.7, in outline: from this point on `S` is assumed to have no fixed
point in `I \ {E₀, E₁, E₂}`; Lemmas E.1.4 and E.1.5 make Lemma D.1.3 applicable, so that
alternative (b) or (c) of Lemma D.1.3 holds.

Lemma D.1.3 (`DancerHess.lem_D_1_3`) is applied with `K = X₁⁺ × (−X₂⁺)`, `C = C₁ × C₂`,
`u₁ = E₂`, `u₂ = E₁`, `Θ = {E₀}`:

* `E₁`, `E₂` are isolated fixed points in `I`: the fixed points of `S` in `I` are `E₀`, `E₁`,
  `E₂` (the additional hypothesis), three distinct points (`x̂_i ≠ 0` by (H2));
* `S(I)` has compact closure in `I`: (H1) at `(x̂₁, x̂₂)`, `S(I) ⊆ I` and `I` is closed;
* hypothesis (i) at `θ = E₀` is Lemma E.1.4 (`lamlou_lem_E_1_4`);
* hypothesis (ii) at `θ = E₀` is Lemma E.1.5 (`IndexE15.hypothesisII_E₀`).

Alternative (a) is excluded by the hypothesis; (b) and (c) give alternatives 1 and 2 of the
theorem (Step 2, `ThmE17.Convergence`). Step 1 of the book's proof ((b) and (c) do not both
hold) is replaced by the direct observation that alternatives 1 and 2 are incompatible at the
point `(x̂₁, x̂₂) ∈ I`, because `E₁ ≠ E₂`. Step 3 is `tendsto_of_alternative₁`,
`tendsto_of_alternative₂`.

## Main results

* `ReactionDiffusionLib.LamLou.AppE.ThmE17.alternative₁_or_alternative₂`
* `ReactionDiffusionLib.LamLou.AppE.ThmE17.thm_E_1_7`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Lemmas E.1.4, E.1.5 and Theorem E.1.7; Appendix D, Lemma D.1.3.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE.ThmE17

open Set Filter Topology Metric
open scoped Pointwise

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

/-- `I = [E₂, E₁]_K` is closed. -/
theorem isClosed_I (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    IsClosed (orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)) := by
  have hK := AppC.isClosed (isCone_K hS)
  exact (isClosed_prod_of_isCompetitionSystem hS).inter
    ((hK.preimage (continuous_id.sub continuous_const)).inter
      (hK.preimage (continuous_const.sub continuous_id)))

/-- A fixed point `a` is isolated in `I` when every fixed point of `S` in `I` is `a`, `b` or
`c`, with `b, c ≠ a`. -/
theorem isIsolatedFixedPointIn_of_three {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} {J : Set X} {a b c : X} (ha : T a = a) (hb : b ≠ a) (hc : c ≠ a)
    (h : ∀ x ∈ J, T x = x → x = a ∨ x = b ∨ x = c) :
    DancerHess.IsIsolatedFixedPointIn T J a := by
  refine ⟨ha, min ‖b - a‖ ‖c - a‖,
    lt_min (norm_pos_iff.2 (sub_ne_zero.2 hb)) (norm_pos_iff.2 (sub_ne_zero.2 hc)),
    fun x hx hTx hδ => ?_⟩
  rcases h x hx hTx with rfl | rfl | rfl
  · rfl
  · exact absurd hδ (not_lt.2 (min_le_left _ _))
  · exact absurd hδ (not_lt.2 (min_le_right _ _))

/-- **Lam–Lou, proof of Theorem E.1.7 (application of Lemma D.1.3 and Step 2).** If the only
fixed points of `S` in `I` are `E₀`, `E₁`, `E₂`, then alternative 1 or alternative 2 of
Theorem E.1.7 holds. -/
theorem alternative₁_or_alternative₂ [CompleteSpace X₁] [CompleteSpace X₂]
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hfix : ∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
      S x = x → x = 0 ∨ x = (xhat₁, 0) ∨ x = (0, xhat₂)) :
    (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0), x.1 ≠ 0 → x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂)))) ∨
      (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0), x.1 ≠ 0 → x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂))) := by
  have hK := isCone_K hS
  have hx1 := xhat₁_ne_zero hS
  have hx2 := xhat₂_ne_zero hS
  have hE₁E₂ : (xhat₁, (0 : X₂)) ≠ ((0 : X₁), xhat₂) := fun h => hx1 (congrArg Prod.fst h)
  have hE₁0 : (xhat₁, (0 : X₂)) ≠ 0 := fun h => hx1 (congrArg Prod.fst h)
  have hE₂0 : ((0 : X₁), xhat₂) ≠ 0 := fun h => hx2 (congrArg Prod.snd h)
  have hiso₂ : DancerHess.IsIsolatedFixedPointIn S
      (DancerHess.orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) (xhat₁, (0 : X₂)))
      ((0 : X₁), xhat₂) :=
    isIsolatedFixedPointIn_of_three hS.h3_fixed₂ hE₂0.symm hE₁E₂ fun x hx hSx => by
      rcases hfix x hx hSx with h | h | h <;> tauto
  have hiso₁ : DancerHess.IsIsolatedFixedPointIn S
      (DancerHess.orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) (xhat₁, (0 : X₂)))
      (xhat₁, (0 : X₂)) :=
    isIsolatedFixedPointIn_of_three hS.h3_fixed₁ hE₁0.symm hE₁E₂.symm fun x hx hSx => by
      rcases hfix x hx hSx with h | h | h <;> tauto
  have h₁₂ : (xhat₁, (0 : X₂)) - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂) \ {0} := by
    refine ⟨?_, fun h => hE₁E₂ (sub_eq_zero.1 h)⟩
    rw [sub_mem_K_iff]
    exact ⟨by simpa using hS.C₁_subset (interior_subset hS.h3_mem₁),
      by simpa using hS.C₂_subset (interior_subset hS.h3_mem₂)⟩
  have hc : IsCompact (closure (S '' DancerHess.orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂)
      ((0 : X₁), xhat₂) (xhat₁, (0 : X₂)))) :=
    hS.h1_orderCompact (xhat₁, xhat₂) ⟨interior_subset hS.h3_mem₁, interior_subset hS.h3_mem₂⟩
  have hcl : closure (S '' DancerHess.orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂)
      ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) ⊆
      DancerHess.orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) (xhat₁, (0 : X₂)) :=
    closure_minimal (image_subset_iff.2 (mapsTo_I hS)) (isClosed_I hS)
  have h0I : (0 : X₁ × X₂) ∈
      DancerHess.orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) (xhat₁, (0 : X₂)) := by
    refine (mem_I_iff (P₁ := P₁) (P₂ := P₂) (C₁ := C₁) (C₂ := C₂)).2
      ⟨⟨AppC.zero_mem hS.solid_C₁.1, AppC.zero_mem hS.solid_C₂.1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact AppC.zero_mem hS.solid_P₁.1
    · simpa using hS.C₂_subset (interior_subset hS.h3_mem₂)
    · simpa using hS.C₁_subset (interior_subset hS.h3_mem₁)
    · exact AppC.zero_mem hS.solid_P₂.1
  have hΘ : ∀ θ ∈ ({0} : Finset (X₁ × X₂)), θ ∈
      DancerHess.orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) (xhat₁, (0 : X₂)) \
        {((0 : X₁), xhat₂), (xhat₁, (0 : X₂))} ∧ S θ = θ := by
    intro θ hθ
    rw [Finset.mem_singleton] at hθ
    subst hθ
    refine ⟨⟨h0I, ?_⟩, map_zero_of_isCompetitionSystem hS⟩
    rintro (h | h)
    · exact hE₂0 h.symm
    · exact hE₁0 h.symm
  have hi : ∀ θ ∈ ({0} : Finset (X₁ × X₂)), ∀ x ∈
      DancerHess.orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) (xhat₁, (0 : X₂)),
      (θ - x ∈ P₁ ×ˢ (-P₂) \ {0} ∨ x - θ ∈ P₁ ×ˢ (-P₂) \ {0}) →
        ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 θ) := by
    intro θ hθ x hx
    rw [Finset.mem_singleton] at hθ
    subst hθ
    exact lamlou_lem_E_1_4 hS.solid_P₁ hS.solid_P₂ hS.solid_C₁ hS.solid_C₂ hS.C₁_subset
      hS.C₂_subset hS.mapsTo hS.continuousOn
      ⟨hS.h3_mapsTo₁, hS.h3_mem₁, hS.h3_fixed₁, hS.h3_tendsto₁⟩
      ⟨hS.h3_mapsTo₂, hS.h3_mem₂, hS.h3_fixed₂, hS.h3_tendsto₂⟩ x hx.1
  have hii : ∀ θ ∈ ({0} : Finset (X₁ × X₂)), DancerHess.IsIsolatedFixedPointIn S
      (DancerHess.orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) (xhat₁, (0 : X₂)))
      θ ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
        FixedPointIndex.index S
          (DancerHess.orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂)
            (xhat₁, (0 : X₂)) ∩ ball θ δ)
          (DancerHess.orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂)
            (xhat₁, (0 : X₂))) = 0 := by
    intro θ hθ
    rw [Finset.mem_singleton] at hθ
    subst hθ
    exact IndexE15.hypothesisII_E₀ hS.solid_P₁ hS.solid_P₂ hS.solid_C₁ hS.solid_C₂ hS.C₁_subset
      hS.C₂_subset hS.mapsTo hS.continuousOn hS.h2 ⟨hS.h3_mem₁, hS.h3_mem₂⟩ hc hcl
  have hconv : Convex ℝ (C₁ ×ˢ C₂) := hS.solid_C₁.1.1.2.prod hS.solid_C₂.1.1.2
  rcases DancerHess.lem_D_1_3 hK hconv (DancerHess.isStrictlyMonotoneOn_of_isCompetitionSystem hS)
      hS.continuousOn (E₂_mem hS) (E₁_mem hS) hiso₂ hiso₁ h₁₂ hc hcl {0} hΘ hi hii with
    ⟨x, hxI, hSx, hxu₁, hxu₂, hxΘ⟩ | ⟨z, hz⟩ | ⟨y, hy⟩
  · exfalso
    rcases hfix x hxI hSx with h | h | h
    · exact hxΘ (by rw [h]; exact Finset.mem_singleton_self _)
    · exact hxu₂ h
    · exact hxu₁ h
  · exact Or.inl (tendsto_E₁_of_increasing hS hz)
  · exact Or.inr (tendsto_E₂_of_decreasing hS hy)

/-- **Lam–Lou, Theorem E.1.7** (internal form, the exact statement of the theorem
`ReactionDiffusionLib.LamLou.lamlou_thm_E_1_7`). -/
theorem thm_E_1_7 [CompleteSpace X₁] [CompleteSpace X₂]
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    (∀ x ∈ C₁ ×ˢ C₂, omegaLimit atTop (fun n : ℕ => S^[n]) {x} ⊆
      orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)) ∧
    ((∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
        S x = x → x = 0 ∨ x = (xhat₁, 0) ∨ x = (0, xhat₂)) →
      (∀ x ∈ C₁ ×ˢ C₂ \ {0}, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂))) ∨
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂))) ∧
      Xor (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
          x.1 ≠ 0 → x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂))))
        (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
          x.1 ≠ 0 → x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂)))) := by
  refine ⟨omegaLimit_subset_orderIntervalK hS, fun hfix => ?_⟩
  have halt := alternative₁_or_alternative₂ hS hfix
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨hxC, hx0⟩ := hx
    have hx0' : x ≠ 0 := fun h => hx0 (mem_singleton_iff.2 h)
    by_cases h1 : x.1 = 0
    · have h2 : x.2 ≠ 0 := fun h2 => hx0' (Prod.ext h1 h2)
      have hxe : ((0 : X₁), x.2) = x := Prod.ext h1.symm rfl
      have := hS.h3_tendsto₂ x.2 ⟨hxC.2, h2⟩
      rw [hxe] at this
      exact Or.inr this
    by_cases h2 : x.2 = 0
    · have hxe : (x.1, (0 : X₂)) = x := Prod.ext rfl h2.symm
      have := hS.h3_tendsto₁ x.1 ⟨hxC.1, h1⟩
      rw [hxe] at this
      exact Or.inl this
    rcases halt with hA | hA
    · exact tendsto_of_alternative₁ hS hA hxC h1 h2
    · exact tendsto_of_alternative₂ hS hA hxC h1 h2
  · -- the two alternatives are incompatible at `(x̂₁, x̂₂)`
    have hx1 := xhat₁_ne_zero hS
    have hx2 := xhat₂_ne_zero hS
    have hE₁E₂ : (xhat₁, (0 : X₂)) ≠ ((0 : X₁), xhat₂) := fun h => hx1 (congrArg Prod.fst h)
    have hw : (xhat₁, xhat₂) ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0) := by
      rw [mem_I_iff]
      refine ⟨⟨interior_subset hS.h3_mem₁, interior_subset hS.h3_mem₂⟩,
        ⟨hS.C₁_subset (interior_subset hS.h3_mem₁), ?_⟩,
        ⟨?_, hS.C₂_subset (interior_subset hS.h3_mem₂)⟩⟩
      · simpa using AppC.zero_mem hS.solid_P₂.1
      · simpa using AppC.zero_mem hS.solid_P₁.1
    rcases halt with hA | hA
    · exact Or.inl ⟨hA, fun hB => hE₁E₂ (tendsto_nhds_unique (hA _ hw hx1 hx2)
        (hB _ hw hx1 hx2))⟩
    · exact Or.inr ⟨hA, fun hB => hE₁E₂ (tendsto_nhds_unique (hB _ hw hx1 hx2)
        (hA _ hw hx1 hx2))⟩

end ReactionDiffusionLib.LamLou.AppE.ThmE17

end
