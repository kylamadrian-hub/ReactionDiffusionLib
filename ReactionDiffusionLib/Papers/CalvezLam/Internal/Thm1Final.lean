/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm1Core
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ValueLipschitz
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL1
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Theorem 1: the continuation argument

Calvez–Lam (arXiv:1809.05317v1), proof of Theorem 1 (p. 12): "let
`t₀ := sup{t ≥ 0 : μ(s) = 0 a.e. in (0, t)}`. If `t₀ = 0`, we are done. If `t₀ > 0`, then the
variational solutions `V₁(t, x) ≡ V₂(t, x)` are identical for `(t, x) ∈ [0, t₀] × ℝᵈ`. By Lemma 7,
`x ↦ Vⱼ(t₀, x)` is coercive, and the other conditions in (G) are clearly satisfied. Thus we may
re-label the initial time to be `t₀`."

* `variationalSolution_le_of_ae_eq`: `V` depends on `I` only through its a.e. class on `(0, t)`;
* `thm1_internal`: the statement of Theorem 1 (same hypotheses and conclusion as
  `CalvezLam.thm1`).
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology
open scoped Interval

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {g : 𝔼 → ℝ} {T : ℝ} {I₁ I₂ : ℝ → ℝ}

/-- `V` depends on `I` only through its a.e. class on `(0, t)`. -/
theorem variationalSolution_le_of_ae_eq {L : ℝ → 𝔼 → 𝔼 → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : I₁ =ᵐ[volume.restrict (Ioo 0 t)] I₂) (x : 𝔼) :
    variationalSolution L I₁ g t x ≤ variationalSolution L I₂ g t x := by
  refine le_iInf₂ fun γ hγ ↦ ?_
  have h' : (fun s ↦ L (I₂ s) (γ s) (deriv γ s)) =ᵐ[volume.restrict (Ι 0 t)]
      fun s ↦ L (I₁ s) (γ s) (deriv γ s) := by
    rw [uIoc_of_le ht, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [h] with s hs
    rw [hs]
  have h1 := variationalSolution_le (L := L) (I := I₁) (g := g) hγ.1 hγ.2.1
    (hγ.2.2.congr_ae h')
  rwa [← intervalIntegral.integral_congr_ae_restrict h'] at h1

/-- Translation of an a.e. equality. -/
theorem ae_eq_restrict_Ioo_of_shift {t₀ τ : ℝ}
    (h : (fun r ↦ I₁ (t₀ + r)) =ᵐ[volume.restrict (Ioo 0 τ)] fun r ↦ I₂ (t₀ + r)) :
    I₁ =ᵐ[volume.restrict (Ioo t₀ (t₀ + τ))] I₂ := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff] at h ⊢
  have e : (fun r ↦ t₀ + r) ⁻¹' {s | ¬(s ∈ Ioo t₀ (t₀ + τ) → I₁ s = I₂ s)} =
      {r | ¬(r ∈ Ioo 0 τ → I₁ (t₀ + r) = I₂ (t₀ + r))} := by
    ext r
    simp only [mem_preimage, mem_ofPred_eq, mem_Ioo]
    constructor
    · exact fun hh hc ↦ hh fun hm ↦ hc ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · exact fun hh hc ↦ hh fun hm ↦ hc ⟨by linarith [hm.1], by linarith [hm.2]⟩
  rw [← measure_preimage_add volume t₀, e]
  exact h

/-- **Theorem 1** (internal form: the hypotheses and the conclusion of `CalvezLam.thm1`). -/
theorem thm1_internal (H : ℝ → 𝔼 → 𝔼 → ℝ) (g : 𝔼 → ℝ) (T : ℝ) (I₁ I₂ : ℝ → ℝ)
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 => H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (_hL1 : SatisfiesL1 (lagrangian H)) (hL2 : SatisfiesL2 (lagrangian H))
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H)) (hg : SatisfiesG g)
    (hI₁ : BoundedVariationOn I₁ (Set.Ioo 0 T)) (hI₂ : BoundedVariationOn I₂ (Set.Ioo 0 T))
    (hV₁ : ∀ t ∈ Set.Ioo 0 T, (∀ x, 0 ≤ variationalSolution (lagrangian H) I₁ g t x) ∧
      ∃ x, variationalSolution (lagrangian H) I₁ g t x = 0)
    (hV₂ : ∀ t ∈ Set.Ioo 0 T, (∀ x, 0 ≤ variationalSolution (lagrangian H) I₂ g t x) ∧
      ∃ x, variationalSolution (lagrangian H) I₂ g t x = 0) :
    I₁ =ᵐ[volume.restrict (Set.Ioo 0 T)] I₂ ∧
      ∀ t ∈ Set.Ioo 0 T, ∀ x,
        variationalSolution (lagrangian H) I₁ g t x =
          variationalSolution (lagrangian H) I₂ g t x := by
  have hVeq : ∀ t, 0 ≤ t → I₁ =ᵐ[volume.restrict (Ioo 0 t)] I₂ → ∀ x,
      variationalSolution (lagrangian H) I₁ g t x =
        variationalSolution (lagrangian H) I₂ g t x := fun t ht h x ↦
    le_antisymm (variationalSolution_le_of_ae_eq ht h x)
      (variationalSolution_le_of_ae_eq ht h.symm x)
  suffices hmain : I₁ =ᵐ[volume.restrict (Ioo 0 T)] I₂ from
    ⟨hmain, fun t ht x ↦ hVeq t ht.1.le
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le) hmain) x⟩
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty (not_lt.mpr hT), Measure.restrict_empty, Filter.EventuallyEq, ae_zero]
    exact Filter.eventually_bot
  have hL := continuous_lagrangian hH hH1
  have hLx := fun i v ↦ differentiable_lagrangian_x hH hH1 i v
  -- the set of good times
  set A : Set ℝ := {t | t ∈ Ioc 0 T ∧ I₁ =ᵐ[volume.restrict (Ioo 0 t)] I₂} with hA
  obtain ⟨t₁, ht₁, hP₁⟩ := exists_ae_eq_near_zero hH hH1 hL2 hL3 hL4 hg hT hI₁ hI₂ hV₁ hV₂
  have hAne : A.Nonempty := ⟨t₁, ⟨ht₁.1, ht₁.2.le⟩, hP₁⟩
  have hAbdd : BddAbove A := ⟨T, fun t ht ↦ ht.1.2⟩
  set ts : ℝ := sSup A with hts
  have hts0 : 0 < ts := ht₁.1.trans_le (le_csSup hAbdd ⟨⟨ht₁.1, ht₁.2.le⟩, hP₁⟩)
  have htsT : ts ≤ T := csSup_le hAne fun t ht ↦ ht.1.2
  -- the supremum is a good time
  have hPts : I₁ =ᵐ[volume.restrict (Ioo 0 ts)] I₂ := by
    obtain ⟨u, -, hu, huA⟩ := exists_seq_tendsto_sSup hAne hAbdd
    have hsub : Ioo 0 ts ⊆ ⋃ n, Ioo 0 (u n) := fun s hs ↦ by
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hu).1 s hs.2).exists
      exact mem_iUnion.mpr ⟨n, hs.1, hn⟩
    exact ae_restrict_of_ae_restrict_of_subset hsub
      ((ae_restrict_iUnion_iff _ _).mpr fun n ↦ (huA n).2)
  rcases htsT.eq_or_lt with heq | hlt
  · rwa [heq] at hPts
  -- otherwise restart at `ts`
  exfalso
  have htsI : ts ∈ Ioo 0 T := ⟨hts0, hlt⟩
  have htsI' : ts ∈ Ico 0 T := ⟨hts0.le, hlt⟩
  set g' : 𝔼 → ℝ := fun y ↦ (variationalSolution (lagrangian H) I₁ g ts y).toReal with hg'
  have hg'G : SatisfiesG g' :=
    satisfiesG_toReal_variationalSolution hL hLx hL3 hL4 hg hI₁ htsI' (hV₁ ts htsI)
  have h₀₁ : ∀ y, variationalSolution (lagrangian H) I₁ g ts y = (g' y : EReal) := fun y ↦
    (coe_toReal_variationalSolution hL hL3 hg.2.1 hI₁ htsI' y).symm
  have h₀₂ : ∀ y, variationalSolution (lagrangian H) I₂ g ts y = (g' y : EReal) := fun y ↦
    (hVeq ts hts0.le hPts y).symm.trans (h₀₁ y)
  have hT' : 0 < T - ts := sub_pos.mpr hlt
  have hshift : ∀ {I : ℝ → ℝ},
      (∀ y, variationalSolution (lagrangian H) I g ts y = (g' y : EReal)) →
      (∀ t ∈ Ioo 0 T, (∀ x, 0 ≤ variationalSolution (lagrangian H) I g t x) ∧
        ∃ x, variationalSolution (lagrangian H) I g t x = 0) →
      ∀ s ∈ Ioo 0 (T - ts),
        (∀ x, 0 ≤ variationalSolution (lagrangian H) (fun r ↦ I (ts + r)) g' s x) ∧
        ∃ x, variationalSolution (lagrangian H) (fun r ↦ I (ts + r)) g' s x = 0 :=
    fun {I} h₀ hV s hs ↦ by
      have hmem : ts + s ∈ Ioo 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have he := fun x ↦ variationalSolution_add_eq (L := lagrangian H) hts0.le hs.1.le h₀ x
      obtain ⟨h1, x, hx⟩ := hV (ts + s) hmem
      exact ⟨fun y ↦ (he y) ▸ h1 y, x, (he x) ▸ hx⟩
  obtain ⟨τ, hτ, hPτ⟩ := exists_ae_eq_near_zero hH hH1 hL2 hL3 hL4 hg'G hT'
    (boundedVariationOn_shift hI₁ hts0.le) (boundedVariationOn_shift hI₂ hts0.le)
    (hshift h₀₁ hV₁) (hshift h₀₂ hV₂)
  have hP2 := ae_eq_restrict_Ioo_of_shift hPτ
  have hsub : Ioo 0 (ts + τ) ⊆ (Ioo 0 ts ∪ {ts}) ∪ Ioo ts (ts + τ) := fun s hs ↦ by
    rcases lt_trichotomy s ts with h | h | h
    · exact Or.inl (Or.inl ⟨hs.1, h⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨h, hs.2⟩
  have hsing : I₁ =ᵐ[volume.restrict {ts}] I₂ := by
    rw [Measure.restrict_eq_zero.mpr (measure_singleton ts), Filter.EventuallyEq, ae_zero]
    exact Filter.eventually_bot
  have hP3 : I₁ =ᵐ[volume.restrict (Ioo 0 (ts + τ))] I₂ :=
    ae_restrict_of_ae_restrict_of_subset hsub ((ae_restrict_union_iff _ _ _).mpr
      ⟨(ae_restrict_union_iff _ _ _).mpr ⟨hPts, hsing⟩, hP2⟩)
  have hmemA : ts + τ ∈ A := ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hP3⟩
  linarith [le_csSup hAbdd hmemA, hτ.1]

end CalvezLam.Internal
