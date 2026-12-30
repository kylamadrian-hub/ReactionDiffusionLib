/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAMinBarrier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Comparison with the minimum of a classical solution and a line, and the continuity argument

Internal lemmas for Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a
competition–diffusion model with three species* (arXiv:1910.04217v2), Lemma 3.9 and Steps 2–4 of
the proof of Proposition 3.13:

* `le_of_le_line_of_isSpeedSuper`: a super-solution `ρu` on `(a, b)` with `ρu(a) ≥ 0` and
  `ρu(b) ≥ f(b)`, where `f` is a classical `C¹` sub-solution with constant `R₂ ≥ R*` and `ν` is a
  root of `dν² − aν + R₂ = 0`, satisfies `ρu ≥ f` wherever `f(s) ≤ ν(s − a)` (comparison with
  `min(f, ν(s − a))`);
* `le_on_Ioc_of_push`: the continuity argument on the set of speeds `𝓓_μ` (with half-open
  intervals, so that no closedness of `𝓓_μ` is needed): a lower bound that holds at `c₂` and can
  be pushed to the left of the infimum of the set where it holds, holds on `(b₁, c₂]`.
-/

public section

namespace LiuLiuLam.Internal

open Filter Topology Set

variable {d : ℝ} {R : ℝ → ℝ} {f ρu : ℝ → ℝ}

/-- **Comparison with `min(f, ν(s − a))`** (Lemma 3.9 and Step 4 of the proof of
Proposition 3.13). -/
theorem le_of_le_line_of_isSpeedSuper {a b ν R₂ : ℝ} (hd : 0 ≤ d) (hab : a < b)
    (hν : d * ν ^ 2 - a * ν + R₂ = 0) (hR : ∀ s ∈ Ioo a b, limsup R (𝓝 s) ≤ R₂)
    (hf : ContDiff ℝ 1 f)
    (hfs : ∀ s ∈ Ioo a b, f s - s * deriv f s + d * deriv f s ^ 2 + R₂ ≤ 0)
    (hsup : IsSpeedSuper d R (Ioo a b) ρu) (hlsc : LowerSemicontinuousOn ρu (Icc a b))
    (ha0 : 0 ≤ ρu a) (hb : f b ≤ ρu b) :
    ∀ s ∈ Ioo a b, f s ≤ ν * (s - a) → f s ≤ ρu s := by
  set L : ℝ → ℝ := fun s => ν * (s - a) with hL
  have hLc : ContDiff ℝ 1 L := by simp only [hL]; fun_prop
  have hLd : ∀ s, deriv L s = ν := fun s => by
    have : HasDerivAt L (ν * 1) s := ((hasDerivAt_id s).sub_const a).const_mul ν
    rw [this.deriv, mul_one]
  have hfs' : ∀ s ∈ Ioo a b,
      f s - s * deriv f s + d * deriv f s ^ 2 + limsup R (𝓝 s) ≤ 0 := fun s hs => by
    linarith [hfs s hs, hR s hs]
  have hLs : ∀ s ∈ Ioo a b,
      L s - s * deriv L s + d * deriv L s ^ 2 + limsup R (𝓝 s) ≤ 0 := fun s hs => by
    rw [hLd]
    have := hR s hs
    simp only [hL]
    nlinarith
  have hleft : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] a, min (f s) (L s) ≤ ρu s + ε := by
    intro ε hε
    have h1 : ∀ᶠ s in 𝓝[>] a, ρu a - ε / 2 < ρu s := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
        (hlsc a ⟨le_rfl, hab.le⟩ _ (by linarith))
    have hLa : Tendsto L (𝓝 a) (𝓝 0) := by
      have := (hLc.continuous.tendsto a)
      simpa [hL] using this
    have h2 : ∀ᶠ s in 𝓝[>] a, L s < ε / 2 :=
      (hLa.eventually (gt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, h2] with s hs1 hs2
    linarith [min_le_right (f s) (L s)]
  have hright : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[<] b, min (f s) (L s) ≤ ρu s + ε := by
    intro ε hε
    have h1 : ∀ᶠ s in 𝓝[<] b, ρu b - ε / 2 < ρu s := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hab]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
        (hlsc b ⟨hab.le, le_rfl⟩ _ (by linarith))
    have h2 : ∀ᶠ s in 𝓝[<] b, f s < f b + ε / 2 :=
      ((hf.continuous.tendsto b).eventually (gt_mem_nhds (by linarith))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [h1, h2] with s hs1 hs2
    linarith [min_le_left (f s) (L s)]
  intro s hs hfL
  have := min_le_of_isSpeedSuper hd hf hLc hfs' hLs hsup hleft hright s hs
  rwa [min_eq_left hfL] at this

/-- **The continuity argument** (proof of Proposition 3.13, with half-open intervals): if
`ρ ≤ F` can always be pushed to the left of a point `ĉ ∈ (b₁, c₂]` below which it is not known,
then `ρ ≤ F` on `(b₁, c₂]`. -/
theorem le_on_Ioc_of_push {b₁ c₂ : ℝ} {ρ F : ℝ → ℝ} (hb : b₁ ≤ c₂)
    (hpush : ∀ ĉ ∈ Ioc b₁ c₂, (∀ s ∈ Ioc ĉ c₂, ρ s ≤ F s) →
      ∃ δ > 0, ∀ s ∈ Ioc (ĉ - δ) ĉ, ρ s ≤ F s) :
    ∀ s ∈ Ioc b₁ c₂, ρ s ≤ F s := by
  set S : Set ℝ := {c | b₁ ≤ c ∧ ∀ s ∈ Ioc c c₂, ρ s ≤ F s} with hS
  have hne : c₂ ∈ S := ⟨hb, fun s hs => absurd hs.2 (not_le.2 hs.1)⟩
  have hbdd : BddBelow S := ⟨b₁, fun c hc => hc.1⟩
  set ĉ := sInf S with hĉ
  have hĉb : b₁ ≤ ĉ := le_csInf ⟨c₂, hne⟩ fun c hc => hc.1
  have hĉc : ĉ ≤ c₂ := csInf_le hbdd hne
  have hright : ∀ s ∈ Ioc ĉ c₂, ρ s ≤ F s := by
    intro s hs
    obtain ⟨c, hc, hcs⟩ := exists_lt_of_csInf_lt ⟨c₂, hne⟩ hs.1
    exact hc.2 s ⟨hcs, hs.2⟩
  rcases eq_or_lt_of_le hĉb with h | h
  · rw [h]; exact hright
  obtain ⟨δ, hδ, hpush'⟩ := hpush ĉ ⟨h, hĉc⟩ hright
  set c'' := max b₁ (ĉ - δ / 2) with hc''
  have hmem : c'' ∈ S := by
    refine ⟨le_max_left _ _, fun s hs => ?_⟩
    rcases le_or_gt s ĉ with hsĉ | hsĉ
    · exact hpush' s ⟨by linarith [hs.1, le_max_right b₁ (ĉ - δ / 2)], hsĉ⟩
    · exact hright s ⟨hsĉ, hs.2⟩
  have : ĉ ≤ c'' := csInf_le hbdd hmem
  have : c'' < ĉ := max_lt h (by linarith)
  linarith

end LiuLiuLam.Internal

end
