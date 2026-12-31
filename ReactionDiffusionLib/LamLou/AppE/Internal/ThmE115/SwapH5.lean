/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.CompetitionH5
public import ReactionDiffusionLib.LamLou.AppE.Internal.MonotoneSwap
import ReactionDiffusionLib.LamLou.AppE.Internal.LemE114
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Exchanging the species in (H5); `E₁` is repelling (Lam–Lou, Appendix E.1)

If `S` satisfies (H1)–(H5) of Lam–Lou, Section E.1, then so does the conjugate
`T = σ ∘ S ∘ σ`, `σ(x₁, x₂) = (x₂, x₁)`, on `C₂ × C₁` with the roles of the species exchanged
(`competitionH5_swap`; (H1)–(H4) is `isCompetitionSystem_swap`). The derivative of `T` within
`C₂ × C₁` at `p` is the conjugate `σ ∘ DS(σ p) ∘ σ` (`fderivWithin_swap_conj`), which has the same
compactness and the same Gelfand spectral radius (`gelfandRadius_swapConj`); the vector `v` of
(H5) for `T` is `−σ v`.

Applied to `T`, Lemma E.1.14 (`lem_E_1_14`) gives its mirror image at `E₁` (`lem_E_1_14_E₁`):
the book's "symmetric statement" used in the proof of Theorem E.1.15 ("Suppose for definiteness
that `E₁` is the stable fixed point relative to `I`") and in Theorem E.1.16 ("`E₂` (and
similarly `E₁`) is repelling").

## Main results

* `ReactionDiffusionLib.LamLou.AppE.gelfandRadius_swapConj`
* `ReactionDiffusionLib.LamLou.AppE.fderivWithin_swap_conj`
* `ReactionDiffusionLib.LamLou.AppE.competitionH5_swap`
* `ReactionDiffusionLib.LamLou.AppE.lem_E_1_14_E₁`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Section E.1 (hypothesis (H5), Lemma E.1.14, Theorems E.1.15 and E.1.16).
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE

open Set Filter Topology ContinuousLinearMap
open scoped Pointwise

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

/-- The conjugate `σ ∘ D ∘ σ` of an operator on `X₁ × X₂` by the exchange of the factors. -/
@[expose] noncomputable def swapConj (D : X₁ × X₂ →L[ℝ] X₁ × X₂) : X₂ × X₁ →L[ℝ] X₂ × X₁ :=
  (ContinuousLinearEquiv.prodComm ℝ X₁ X₂ : X₁ × X₂ →L[ℝ] X₂ × X₁) ∘L D ∘L
    (ContinuousLinearEquiv.prodComm ℝ X₂ X₁ : X₂ × X₁ →L[ℝ] X₁ × X₂)

theorem swapConj_apply (D : X₁ × X₂ →L[ℝ] X₁ × X₂) (z : X₂ × X₁) :
    swapConj D z = (D z.swap).swap :=
  rfl

theorem swapConj_pow (D : X₁ × X₂ →L[ℝ] X₁ × X₂) (n : ℕ) :
    swapConj D ^ n = swapConj (D ^ n) := by
  induction n with
  | zero => ext z <;> simp [swapConj_apply]
  | succ n ih =>
    ext z <;> simp [pow_succ, ih, swapConj_apply]

omit [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
private theorem norm_swap' (p : X₁ × X₂) : ‖p.swap‖ = ‖p‖ := by
  simp [Prod.norm_def, max_comm]

theorem norm_swapConj (D : X₁ × X₂ →L[ℝ] X₁ × X₂) : ‖swapConj D‖ = ‖D‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun z => ?_)
    (opNorm_le_bound _ (norm_nonneg _) fun z => ?_)
  · rw [swapConj_apply, norm_swap', ← norm_swap' z]
    exact D.le_opNorm _
  · have h : D z = (swapConj D z.swap).swap := by simp [swapConj_apply]
    rw [h, norm_swap', ← norm_swap' z]
    exact (swapConj D).le_opNorm _

/-- Conjugation by the exchange of the factors preserves the Gelfand spectral radius. -/
theorem gelfandRadius_swapConj (D : X₁ × X₂ →L[ℝ] X₁ × X₂) :
    gelfandRadius (swapConj D) = gelfandRadius D :=
  tendsto_nhds_unique ((tendsto_gelfandRadius (swapConj D)).congr fun k => by
    rw [swapConj_pow, norm_swapConj]) (tendsto_gelfandRadius D)

theorem isCompactOperator_swapConj {D : X₁ × X₂ →L[ℝ] X₁ × X₂} (hD : IsCompactOperator D) :
    IsCompactOperator (swapConj D) := by
  rw [swapConj, coe_comp, coe_comp]
  exact (hD.comp_clm _).clm_comp _

/-- The derivative of `σ ∘ S ∘ σ` within `C₂ × C₁` is the conjugate of that of `S`. -/
theorem fderivWithin_swap_conj {s : Set (X₁ × X₂)} {p : X₂ × X₁}
    (hp : UniqueDiffWithinAt ℝ (Prod.swap ⁻¹' s) p) :
    fderivWithin ℝ (Prod.swap ∘ S ∘ Prod.swap) (Prod.swap ⁻¹' s) p =
      swapConj (fderivWithin ℝ S s p.swap) := by
  have h₁ : (Prod.swap ∘ S ∘ Prod.swap : X₂ × X₁ → X₂ × X₁) =
      ContinuousLinearEquiv.prodComm ℝ X₁ X₂ ∘
        (S ∘ ContinuousLinearEquiv.prodComm ℝ X₂ X₁) := rfl
  have h₂ : (Prod.swap ⁻¹' s : Set (X₂ × X₁)) = ContinuousLinearEquiv.prodComm ℝ X₂ X₁ ⁻¹' s :=
    rfl
  rw [h₁, h₂, ContinuousLinearEquiv.comp_fderivWithin _ (h₂ ▸ hp),
    ContinuousLinearEquiv.comp_right_fderivWithin _ (h₂ ▸ hp)]
  rfl

/-- `C₁ × C₂` is a convex set with nonempty interior, hence a set of unique differentiability. -/
theorem uniqueDiffOn_prod (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    UniqueDiffOn ℝ (C₁ ×ˢ C₂) := by
  refine uniqueDiffOn_convex (hS.solid_C₁.1.1.2.prod hS.solid_C₂.1.1.2) ?_
  rw [interior_prod_eq]
  exact hS.solid_C₁.2.prod hS.solid_C₂.2

omit [NormedAddCommGroup X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
private theorem preimage_swap_prod' :
    (Prod.swap ⁻¹' (C₁ ×ˢ C₂) : Set (X₂ × X₁)) = C₂ ×ˢ C₁ :=
  preimage_swap_prod _ _

/-- `v ∈ Int P` implies `−v ∈ Int (−P)`. -/
theorem neg_mem_interior_neg_of_mem {X : Type*} [NormedAddCommGroup X] {P : Set X} {v : X}
    (h : v ∈ interior P) : -v ∈ interior (-P) :=
  interior_maximal (t := -interior P)
    (fun _ hw => Set.mem_neg.2 (interior_subset (s := P) (Set.mem_neg.1 hw)))
    isOpen_interior.neg (Set.neg_mem_neg.2 h)

/-- `v ∈ Int (−P)` implies `−v ∈ Int P`. -/
theorem neg_mem_interior_of_mem_interior_neg' {X : Type*} [NormedAddCommGroup X] {P : Set X}
    {v : X} (h : v ∈ interior (-P)) : -v ∈ interior P := by
  simpa using neg_mem_interior_neg_of_mem h

/-- The vector of (H5) for the exchanged system: `−σ v`. -/
private theorem swap_vector {A₁ B₁ : Set X₁} {A₂ B₂ : Set X₂} {D : X₁ × X₂ →L[ℝ] X₁ × X₂}
    {v : X₁ × X₂} (hv : v ∈ A₁ ×ˢ (-A₂)) (hDv : D v - v ∈ B₁ ×ˢ (-B₂)) :
    -v.swap ∈ A₂ ×ˢ (-A₁) ∧ swapConj D (-v.swap) - -v.swap ∈ B₂ ×ˢ (-B₁) := by
  refine ⟨⟨hv.2, by simpa using hv.1⟩, ?_⟩
  have h : swapConj D (-v.swap) - -v.swap = (-(D v - v)).swap := by
    rw [map_neg, swapConj_apply, Prod.swap_swap]
    ext <;> simp <;> abel
  rw [h]
  exact ⟨hDv.2, by simpa using hDv.1⟩

/-- `C¹` near a point of `C₁ × C₂` transfers to the exchanged system. -/
private theorem contDiffOn_swap_conj {U : Set (X₁ × X₂)} {q : X₁ × X₂} (hU : U ∈ 𝓝 q)
    (hS1 : ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂)) :
    ∃ V ∈ 𝓝 q.swap, ContDiffOn ℝ 1 (Prod.swap ∘ S ∘ Prod.swap) (V ∩ C₂ ×ˢ C₁) := by
  refine ⟨Prod.swap ⁻¹' U, continuous_swap.continuousAt.preimage_mem_nhds (by simpa using hU),
    ?_⟩
  have hσ : ContDiff ℝ 1 (Prod.swap : X₂ × X₁ → X₁ × X₂) := contDiff_snd.prodMk contDiff_fst
  have hσ' : ContDiff ℝ 1 (Prod.swap : X₁ × X₂ → X₂ × X₁) := contDiff_snd.prodMk contDiff_fst
  refine hσ'.comp_contDiffOn (hS1.comp hσ.contDiffOn fun z hz => ⟨hz.1, ?_⟩)
  have h := hz.2
  rw [← preimage_swap_prod'] at h
  exact h

/-- **Exchanging the species in (H5)**: `σ ∘ S ∘ σ` satisfies (H5) on `C₂ × C₁`. -/
theorem competitionH5_swap (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hH5 : CompetitionH5 P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    CompetitionH5 P₂ P₁ C₂ C₁ (Prod.swap ∘ S ∘ Prod.swap) xhat₂ xhat₁ := by
  obtain ⟨⟨⟨U₁, hU₁, hS₁⟩, ⟨U₂, hU₂, hS₂⟩⟩, ⟨hc₂, hr₂, hv₂⟩, ⟨hc₁, hr₁, hv₁⟩⟩ := hH5
  have hT := isCompetitionSystem_swap hS
  have hD : ∀ p ∈ C₂ ×ˢ C₁, fderivWithin ℝ (Prod.swap ∘ S ∘ Prod.swap) (C₂ ×ˢ C₁) p =
      swapConj (fderivWithin ℝ S (C₁ ×ˢ C₂) p.swap) := by
    intro p hp
    rw [← preimage_swap_prod']
    exact fderivWithin_swap_conj (by rw [preimage_swap_prod']; exact uniqueDiffOn_prod hT p hp)
  have hE₂ : ((0 : X₂), xhat₁) ∈ C₂ ×ˢ C₁ :=
    ⟨AppC.zero_mem hS.solid_C₂.1, interior_subset hS.h3_mem₁⟩
  have hE₁ : (xhat₂, (0 : X₁)) ∈ C₂ ×ˢ C₁ :=
    ⟨interior_subset hS.h3_mem₂, AppC.zero_mem hS.solid_C₁.1⟩
  unfold CompetitionH5
  rw [hD _ hE₂, hD _ hE₁]
  simp only [Prod.swap_prod_mk]
  refine ⟨⟨contDiffOn_swap_conj hU₂ hS₂, contDiffOn_swap_conj hU₁ hS₁⟩,
    ⟨isCompactOperator_swapConj hc₁, ?_, ?_⟩, ⟨isCompactOperator_swapConj hc₂, ?_, ?_⟩⟩
  · convert hr₁ using 2
    ext y; simp [swapConj_apply]
  · intro h
    rw [gelfandRadius_swapConj] at h
    obtain ⟨v, hv, hDv⟩ := hv₁ h
    have hv' : v ∈ interior P₁ ×ˢ (-interior C₂) := hv
    obtain ⟨hw, hDw⟩ := swap_vector hv' hDv
    exact ⟨_, hw, hDw⟩
  · convert hr₂ using 2
    ext y; simp [swapConj_apply]
  · intro h
    rw [gelfandRadius_swapConj] at h
    obtain ⟨v, hv, hDv⟩ := hv₂ h
    obtain ⟨hw, hDw⟩ := swap_vector hv hDv
    exact ⟨_, hw, hDw⟩

omit [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
/-- The swap reverses the competitive order. -/
theorem sub_mem_K_swap_iff' {a b : X₂ × X₁} :
    b - a ∈ P₂ ×ˢ (-P₁) ↔ a.swap - b.swap ∈ P₁ ×ˢ (-P₂) := by
  simp only [Set.mem_prod, Set.mem_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_swap,
    Prod.snd_swap, neg_sub]
  exact And.comm

omit [NormedAddCommGroup X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
/-- Iterates of the conjugate map: `(σ ∘ S ∘ σ)ⁿ = σ ∘ Sⁿ ∘ σ`. -/
theorem iterate_swap_conj'' (n : ℕ) (z : X₂ × X₁) :
    (Prod.swap ∘ S ∘ Prod.swap)^[n] z = (S^[n] z.swap).swap := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    simp

/-- **Lam–Lou, Lemma E.1.14 at `E₁`** (the symmetric statement): if a fixed point `E*` with
`E* ≪_K E₁` (with `E* ∈ C`) attracts every `x ∈ [E*, E₁]_K` with `x₂ ≠ 0`, then
`Sⁿ(x₁, x₂) ↛ E₁` whenever `x_i ≠ 0` for `i = 1, 2`. Obtained from `lem_E_1_14` applied to the
exchanged system. -/
theorem lem_E_1_14_E₁ (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hH5 : CompetitionH5 P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {Es : X₁ × X₂} (hEsC : Es ∈ C₁ ×ˢ C₂)
    (hEs₁ : (xhat₁, (0 : X₂)) - Es ∈ interior (P₁ ×ˢ (-P₂)))
    (hEsattr : ∀ x ∈ C₁ ×ˢ C₂, (xhat₁, (0 : X₂)) - x ∈ P₁ ×ˢ (-P₂) → x - Es ∈ P₁ ×ˢ (-P₂) →
      x.2 ≠ 0 → Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Es)) :
    ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
      ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂))) := by
  have hT := isCompetitionSystem_swap hS
  have hT5 := competitionH5_swap hS hH5
  have hEs₂ : Es.swap - ((0 : X₂), xhat₁) ∈ interior (P₂ ×ˢ (-P₁)) := by
    rw [interior_prod_eq] at hEs₁ ⊢
    obtain ⟨h1, h2⟩ := hEs₁
    refine ⟨?_, ?_⟩
    · have := neg_mem_interior_of_mem_interior_neg' h2
      simpa using this
    · have := neg_mem_interior_neg_of_mem h1
      simpa using this
  have key := lem_E_1_14 hT hT5 (Es := Es.swap) ⟨hEsC.2, hEsC.1⟩ hEs₂ (fun x hx h₁ h₂ hx1 => by
    have hlim := hEsattr x.swap ⟨hx.2, hx.1⟩ (by simpa using sub_mem_K_swap_iff'.1 h₁)
      (by simpa using sub_mem_K_swap_iff'.1 h₂) hx1
    have := (continuous_swap.tendsto _).comp hlim
    simp only [iterate_swap_conj'']
    simpa [Function.comp_def] using this)
  intro x hx hx1 hx2 hlim
  refine key x.swap ⟨hx.2, hx.1⟩ hx2 hx1 ?_
  have := (continuous_swap.tendsto _).comp hlim
  simp only [iterate_swap_conj'', Prod.swap_swap]
  simpa [Function.comp_def] using this

end ReactionDiffusionLib.LamLou.AppE

end
