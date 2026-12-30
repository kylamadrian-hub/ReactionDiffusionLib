/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.MonotoneRepBV
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm5Super
public import ReactionDiffusionLib.Papers.CalvezLam.IsSolutionPair
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesG
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL1
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL2
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL3
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL4
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Theorem 9 (pessimization principle), internal form

Calvez–Lam (arXiv:1809.05317v1), Theorem 9 (p. 13) and Section 4. `thm5_internal` has the
hypotheses and the conclusion of `CalvezLam.thm5`.

Route: the paper identifies `u` with the variational solution (Theorem 2) and argues on
minimising curves. Here Steps #1 and #2 of Section 4 are obtained directly from the two viscosity
inequalities of the solution pair (`integral_lagrangian_zero_le`,
`sub_le_integral_lagrangian_zero`) at a zero `xᵗ` of `u(t, ·)`, and Step #3 is
`exists_monotoneOn_ae_eq`. Hypotheses (L1), (L3), (L4), (G) and `u(0, ·) = g` are not used.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

/-- **Theorem 9** (internal form: the hypotheses and the conclusion of `CalvezLam.thm5`). -/
theorem thm5_internal (H : ℝ → 𝔼 → 𝔼 → ℝ) (g : 𝔼 → ℝ) (T : ℝ) (u : ℝ → 𝔼 → ℝ) (I : ℝ → ℝ)
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 => H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (_hL1 : SatisfiesL1 (lagrangian H)) (hL2 : SatisfiesL2 (lagrangian H))
    (_hL3 : SatisfiesL3 (lagrangian H)) (_hL4 : SatisfiesL4 (lagrangian H))
    (hL5 : SatisfiesL5 (lagrangian H)) (_hg : SatisfiesG g) (h : IsSolutionPair H g T u I) :
    ∃ J : ℝ → ℝ, MonotoneOn J (Set.Ioo 0 T) ∧ I =ᵐ[volume.restrict (Set.Ioo 0 T)] J := by
  obtain ⟨hu, hsub, hsup, -, hcon, hI⟩ := h
  have hLc := continuous_lagrangian hH hH1
  have hex : ∀ t, ∃ x : 𝔼, t ∈ Ioo 0 T → u t x = 0 := fun t ↦ by
    by_cases ht : t ∈ Ioo 0 T
    · obtain ⟨x, hx⟩ := (hcon t ht).2
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose z hzero using hex
  have hc : ∀ x : 𝔼, Continuous fun i : ℝ ↦ lagrangian H i x 0 := fun x ↦ by
    have h1 := hLc.comp (Continuous.prodMk_left (x, (0 : 𝔼)))
    simpa only [Function.comp_def] using h1
  have hm : ∀ x : 𝔼, StrictMono fun i : ℝ ↦ lagrangian H i x 0 := fun x ↦
    strictMono_of_deriv_pos fun i ↦ hL2 i x 0
  have hint : ∀ t ∈ Ioo 0 T, ∀ a b, 0 < a → a ≤ b → b < T →
      IntervalIntegrable (fun s ↦ lagrangian H (I s) (z t) 0) volume a b :=
    fun t _ a b ha hab hb ↦ by
      have hb' : b ∈ Ico 0 T := ⟨ha.le.trans hab, hb⟩
      exact (intervalIntegrable_comp_of_bounded hLc hI hb' aestronglyMeasurable_const
        aestronglyMeasurable_const (K := ‖z t‖) (R := 0) (fun _ _ ↦ le_rfl)
        (fun _ _ ↦ by simp)).mono_set
        (uIcc_subset_uIcc (by rw [uIcc_of_le hb'.1]; exact ⟨ha.le, hab⟩) right_mem_uIcc)
  have hA : ∀ t ∈ Ioo 0 T, ∀ t' ∈ Ioo t T,
      0 ≤ ∫ s in t..t', lagrangian H (I s) (z t) 0 := fun t ht t' ht' ↦ by
    have h1 := sub_le_integral_lagrangian_zero hH hH1 hu hsub hI ht.1 ht'.1.le ht'.2 (z t)
    have h2 := (hcon t' ⟨ht.1.trans ht'.1, ht'.2⟩).1 (z t)
    rw [hzero t ht, sub_zero] at h1
    exact h2.trans h1
  have hB : ∀ t ∈ Ioo 0 T, ∀ η > 0, ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, 0 < t - h ∧
      ∫ s in (t - h)..t, lagrangian H (I s) (z t) 0 ≤ η * h := fun t ht η hη ↦
    integral_lagrangian_zero_le hH hH1 hL5 hu hsup hI (fun s hs ↦ (hcon s hs).1) ht
      (hzero t ht) hη
  exact exists_monotoneOn_ae_eq (X := 𝔼) hI (fun i x ↦ lagrangian H i x 0) hc hm z hint hA hB

end CalvezLam.Internal
