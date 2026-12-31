/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.Internal.Monotone
import ReactionDiffusionLib.LamLou.Internal.AppC.Eigen

/-!
# Exchanging the two species in a competition system (Lam–Lou, Appendix E.1)

If `S` satisfies (H1)–(H4) of Lam–Lou, Section E.1, on `C₁ × C₂` with fixed points
`E₁ = (x̂₁, 0)`, `E₂ = (0, x̂₂)`, then the conjugate `T = σ ∘ S ∘ σ`, `σ(x₁, x₂) = (x₂, x₁)`,
satisfies (H1)–(H4) on `C₂ × C₁` with the roles of the species exchanged; the competitive
order is reversed: `b − a ∈ X₂⁺ × (−X₁⁺)` iff `σ a − σ b ∈ X₁⁺ × (−X₂⁺)`.

Applied to `T`, the lower fixed point of `Monotone.lean` gives the upper fixed point `E_hi` of
`S` under the analogue of (E.4) at `E₁`: a fixed point with `E_hi ≤_K E₁` and nonzero second
component, above every subsequential limit of an orbit `Sⁿ(x)`, `x_i ≠ 0`.

## Main results

* `ReactionDiffusionLib.LamLou.AppE.isCompetitionSystem_swap`
* `ReactionDiffusionLib.LamLou.AppE.exists_upperFixed_of_E4`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Section E.1 (hypotheses (H1)–(H4); "a symmetric statement holds for `E₁`",
  Corollary E.1.10).
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE

open Set Filter Topology
open scoped Pointwise

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

omit [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
/-- The swap reverses the competitive order. -/
private theorem sub_mem_K_swap_iff {a b : X₂ × X₁} :
    b - a ∈ P₂ ×ˢ (-P₁) ↔ a.swap - b.swap ∈ P₁ ×ˢ (-P₂) := by
  rw [sub_mem_K_iff, sub_mem_K_iff]
  simp only [Prod.fst_swap, Prod.snd_swap]
  exact And.comm

omit [NormedAddCommGroup X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
/-- `a ∈ B × A` iff `σ a ∈ A × B` (a restatement of `Set.preimage_swap_prod`). -/
private theorem mem_prod_swap_iff {A : Set X₁} {B : Set X₂} {a : X₂ × X₁} :
    a ∈ B ×ˢ A ↔ a.swap ∈ A ×ˢ B := by
  rw [← preimage_swap_prod, mem_preimage]

omit [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
/-- The swap is an isometry of `X₁ × X₂` (sup norm). -/
private theorem norm_swap (p : X₁ × X₂) : ‖p.swap‖ = ‖p‖ := by
  simp [Prod.norm_def, max_comm]

/-- `v ∈ Int P` implies `−v ∈ Int (−P)`. -/
private theorem neg_mem_interior_neg {X : Type*} [NormedAddCommGroup X] {P : Set X} {v : X}
    (h : v ∈ interior P) : -v ∈ interior (-P) :=
  interior_maximal (t := -interior P)
    (fun _ hw => Set.mem_neg.2 (interior_subset (s := P) (Set.mem_neg.1 hw)))
    isOpen_interior.neg (Set.neg_mem_neg.2 h)

/-- `v ∈ Int (−P)` implies `−v ∈ Int P`. -/
private theorem neg_mem_interior_of_mem_interior_neg {X : Type*} [NormedAddCommGroup X] {P : Set X}
    {v : X} (h : v ∈ interior (-P)) : -v ∈ interior P := by
  simpa using neg_mem_interior_neg h

omit [NormedAddCommGroup X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
/-- Iterates of the conjugate map: `(σ ∘ S ∘ σ)ⁿ = σ ∘ Sⁿ ∘ σ`. -/
private theorem iterate_swap_conj (n : ℕ) (z : X₂ × X₁) :
    (Prod.swap ∘ S ∘ Prod.swap)^[n] z = (S^[n] z.swap).swap := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    simp

/-- **Exchanging the species**: `σ ∘ S ∘ σ` satisfies (H1)–(H4) on `C₂ × C₁`. -/
theorem isCompetitionSystem_swap (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    IsCompetitionSystem P₂ P₁ C₂ C₁ (Prod.swap ∘ S ∘ Prod.swap) xhat₂ xhat₁ := by
  have hintC : ∀ a : X₂ × X₁, a ∈ interior (C₂ ×ˢ C₁) ↔ a.swap ∈ interior (C₁ ×ˢ C₂) := by
    intro a
    rw [interior_prod_eq, interior_prod_eq]
    exact mem_prod_swap_iff
  refine
    { solid_P₁ := hS.solid_P₂
      solid_P₂ := hS.solid_P₁
      solid_C₁ := hS.solid_C₂
      solid_C₂ := hS.solid_C₁
      C₁_subset := hS.C₂_subset
      C₂_subset := hS.C₁_subset
      mapsTo := fun z hz => mem_prod_swap_iff.2 (by
        simpa using hS.mapsTo (mem_prod_swap_iff.1 hz))
      continuousOn := ?_
      h1_orderCompact := ?_
      h1_strictMono := ?_
      h2 := ?_
      h3_mapsTo₁ := fun z hz => mem_prod_swap_iff.2 (by
        simpa using hS.h3_mapsTo₂ (mem_prod_swap_iff.1 hz))
      h3_mem₁ := hS.h3_mem₂
      h3_fixed₁ := by simp [hS.h3_fixed₂]
      h3_tendsto₁ := fun x₁ hx₁ => by
        simp only [iterate_swap_conj, Prod.swap_prod_mk]
        exact (continuous_swap.tendsto _).comp (hS.h3_tendsto₂ x₁ hx₁)
      h3_mapsTo₂ := fun z hz => mem_prod_swap_iff.2 (by
        simpa using hS.h3_mapsTo₁ (mem_prod_swap_iff.1 hz))
      h3_mem₂ := hS.h3_mem₁
      h3_fixed₂ := by simp [hS.h3_fixed₁]
      h3_tendsto₂ := fun x₂ hx₂ => by
        simp only [iterate_swap_conj, Prod.swap_prod_mk]
        exact (continuous_swap.tendsto _).comp (hS.h3_tendsto₁ x₂ hx₂)
      h4_strong := ?_
      h4_interior := fun z hz h1 h2 => (hintC _).2 (by
        simpa using hS.h4_interior z.swap (mem_prod_swap_iff.1 hz) h2 h1) }
  · refine (continuous_swap.comp_continuousOn
      (hS.continuousOn.comp continuous_swap.continuousOn ?_))
    exact fun z hz => mem_prod_swap_iff.1 hz
  · intro x hx
    set J := orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), x.1) (x.2, (0 : X₂)) with hJ
    have hcpt : IsCompact (Prod.swap '' closure (S '' J)) :=
      (hS.h1_orderCompact x.swap (mem_prod_swap_iff.1 hx)).image continuous_swap
    refine hcpt.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcpt.isClosed)
    rintro _ ⟨z, ⟨hzC, hz1, hz2⟩, rfl⟩
    refine ⟨S z.swap, subset_closure ⟨z.swap, ⟨mem_prod_swap_iff.1 hzC, ?_, ?_⟩, rfl⟩, rfl⟩
    · have := sub_mem_K_swap_iff.1 hz2
      simpa using this
    · have := sub_mem_K_swap_iff.1 hz1
      simpa using this
  · rintro x hx y hy ⟨hxy, hne⟩
    have h := hS.h1_strictMono y.swap (mem_prod_swap_iff.1 hy) x.swap (mem_prod_swap_iff.1 hx)
      ⟨sub_mem_K_swap_iff.1 hxy, fun h0 => hne (by
        have h0' : x.swap - y.swap = 0 := h0
        have : x = y := by simpa using congrArg Prod.swap (sub_eq_zero.1 h0')
        rw [this, sub_self]; rfl)⟩
    refine ⟨sub_mem_K_swap_iff.2 (by simpa using h.1), fun h0 => h.2 ?_⟩
    have h0' : (Prod.swap ∘ S ∘ Prod.swap) y - (Prod.swap ∘ S ∘ Prod.swap) x = 0 := h0
    have : S x.swap = S y.swap := by
      simpa using congrArg Prod.swap (sub_eq_zero.1 h0').symm
    rw [this, sub_self]; rfl
  · obtain ⟨f₁, f₂, h₁, h₂, hlim⟩ := hS.h2
    refine ⟨f₂, f₁, h₂, h₁, ?_⟩
    have hsw : Tendsto (Prod.swap : X₂ × X₁ → X₁ × X₂) (𝓝[C₂ ×ˢ C₁ \ {0}] 0)
        (𝓝[C₁ ×ˢ C₂ \ {0}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (continuous_swap.tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        refine ⟨mem_prod_swap_iff.1 hz.1, fun h0 => hz.2 ?_⟩
        have : z = 0 := by simpa using congrArg Prod.swap (mem_singleton_iff.1 h0)
        exact this
    refine (hlim.comp hsw).congr fun z => ?_
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    rw [← norm_swap z, ← norm_swap (S z.swap - (f₁ z.2, f₂ z.1))]
    simp
  · rintro x hx y hy ⟨hxy, hne⟩ hint
    have h := hS.h4_strong y.swap (mem_prod_swap_iff.1 hy) x.swap (mem_prod_swap_iff.1 hx)
      ⟨sub_mem_K_swap_iff.1 hxy, fun h0 => hne (by
        have h0' : x.swap - y.swap = 0 := h0
        have : x = y := by simpa using congrArg Prod.swap (sub_eq_zero.1 h0')
        rw [this, sub_self]; rfl)⟩ (by
        rcases hint with h | h
        · exact Or.inr ((hintC x).1 h)
        · exact Or.inl ((hintC y).1 h))
    rw [interior_prod_eq] at h ⊢
    refine ⟨?_, ?_⟩
    · have := neg_mem_interior_of_mem_interior_neg h.2
      simpa using this
    · have := neg_mem_interior_neg h.1
      simpa using this

/-- **The upper fixed point under the analogue of (E.4) at `E₁`**: there is a fixed point
`E_hi ∈ C` with `E_hi ≤_K E₁` and nonzero second component, the limit of an orbit starting at a
point with both components nonzero, such that every subsequential limit of an orbit `Sⁿ(x)`,
`x_i ≠ 0`, lies below `E_hi`. (`X₁ ≠ 0` is used to exclude a degenerate case.) -/
theorem exists_upperFixed_of_E4 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hE4 : ∃ δ > 0, ∃ u₂ ∈ C₂ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ ∈ C₁,
      ‖(x₁, (0 : X₂)) - (xhat₁, (0 : X₂))‖ ≤ δ → (S (x₁, t • u₂)).2 - t • u₂ ∈ P₂)
    {e : X₁} (he : e ≠ 0) :
    ∃ Ehi ∈ C₁ ×ˢ C₂, S Ehi = Ehi ∧ Ehi.2 ≠ 0 ∧ (xhat₁, (0 : X₂)) - Ehi ∈ P₁ ×ˢ (-P₂) ∧
      (∃ y ∈ C₁ ×ˢ C₂, y.1 ≠ 0 ∧ y.2 ≠ 0 ∧ Tendsto (fun n : ℕ => S^[n] y) atTop (𝓝 Ehi)) ∧
      ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 → ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop →
        ∀ c : X₁ × X₂, Tendsto (fun k => S^[ψ k] x) atTop (𝓝 c) →
          Ehi - c ∈ P₁ ×ˢ (-P₂) := by
  obtain ⟨δ, hδ, u₂, hu₂, hE4⟩ := hE4
  have hT := isCompetitionSystem_swap hS
  obtain ⟨E, hEC, hfix, hE1, hEE₂, ⟨y, hyC, hy1, hy2, hylim⟩, hb⟩ :=
    exists_lowerFixed_of_E4 hT ⟨δ, hδ, u₂, hu₂, fun t ht x₂ hx₂ hn => by
      simp only [Function.comp_apply, Prod.swap_prod_mk, Prod.fst_swap]
      exact hE4 t ht x₂ hx₂ (by simpa [Prod.norm_def, max_comm] using hn)⟩ he
  refine ⟨E.swap, mem_prod_swap_iff.1 hEC, ?_, hE1, ?_,
    ⟨y.swap, mem_prod_swap_iff.1 hyC, hy2, hy1, ?_⟩, ?_⟩
  · have := congrArg Prod.swap hfix
    simpa using this
  · simpa using sub_mem_K_swap_iff.1 hEE₂
  · have := (continuous_swap.tendsto _).comp hylim
    simp only [iterate_swap_conj] at this
    simpa [Function.comp_def] using this
  · intro x hx hx1 hx2 ψ hψ c hc
    have := hb x.swap (mem_prod_swap_iff.2 (by simpa using hx)) hx2 hx1 ψ hψ c.swap (by
      simp only [iterate_swap_conj, Prod.swap_swap]
      exact (continuous_swap.tendsto _).comp hc)
    simpa using sub_mem_K_swap_iff.1 this

end ReactionDiffusionLib.LamLou.AppE

end
