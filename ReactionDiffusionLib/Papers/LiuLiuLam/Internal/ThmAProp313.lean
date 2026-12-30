/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAStep
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmASpeedSel
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Propositions 3.13 and 3.14 of part III: the continuity argument in the speed

Internal lemma for Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Propositions 3.13
and 3.14, in an abstract form that isolates the inputs from the parabolic system. The number `c̄`
plays the role of `c̄₃`, `F` that of the lower rate `w_{3,*}(1, ·)` of `u₃`, and `f` that of the
classical (`C¹`) piece of `ρ^μ_nlp` on `(β^μ₃, c₂]`, a solution of
`ρ − sρ' + d|ρ'|² + R₂ = 0` (`R₂ = r₃(1 − a₃₂)`). With `R = r₃(1 − a₃₂(1 − a₂₁)) > R₂` and a speed
`c_W` of a wave of (1.11) (`4dR ≤ c_W²`), the inputs are:

* `hsuper`: `F` is a super-solution on `(c', c₂)` with `R* ≤ R₂` for every `c' ∈ (c̄, c₂)` (where
  `u₂ → 1`);
* `h312`: Lemma 3.12 in the form used: if `c̄ < b < c₂`, `0 < μ < F(b)`, `c_W < c < b` and
  `λ₋(c)(b − c) < μ`, then `c̄ ≤ c`;
* `h314`: Proposition 3.14 in the form used: `f ≤ F` on `(ĉ, c₂]` with `ĉ ∈ [b₁, c₂)` gives
  `c̄ ≤ ĉ`.

Then `f(c₂) ≤ F(c₂)` (that is, `μ ∈ 𝓔`) gives `c̄ ≤ b₁` for every `b₁ ∈ (c_W, c₂)` above which `f`
is positive (`cbar_le_of_push`). The number `s^μ(ĉ)` of the paper is replaced by a speed chosen
by `exists_speed_sel`, and the closed set `𝓓_μ` by half-open intervals (`le_on_Ioc_of_push`).
-/

public section

namespace LiuLiuLam.Internal.ThmAMu

open Set Filter Topology Real LiuLiuLam.Internal

/-- **Propositions 3.13 and 3.14, abstract form.** -/
theorem cbar_le_of_push {d R R₂ cW b₁ c₂ cbar : ℝ} {Rf f F : ℝ → ℝ} (hd : 0 < d)
    (hR₂ : 0 < R₂) (hR : R₂ < R) (hcW0 : 0 < cW) (hcW : 4 * d * R ≤ cW ^ 2) (hcWb : cW < b₁)
    (hb₁ : b₁ < c₂) (hcbar : cbar < c₂)
    (hf : ContDiff ℝ 1 f)
    (hfs : ∀ s ∈ Ioo b₁ c₂, f s - s * deriv f s + d * deriv f s ^ 2 + R₂ ≤ 0)
    (hfpos : ∀ s ∈ Icc b₁ c₂, 0 < f s)
    (hFlsc : LowerSemicontinuousOn F (Icc b₁ c₂)) (hF0 : ∀ s ∈ Icc b₁ c₂, 0 ≤ F s)
    (hc₂ : f c₂ ≤ F c₂)
    (hsuper : ∀ c', cbar < c' → c' < c₂ →
      IsSpeedSuper d Rf (Ioo c' c₂) F ∧ ∀ s ∈ Ioo c' c₂, limsup Rf (𝓝 s) ≤ R₂)
    (h312 : ∀ b, cbar < b → b < c₂ → ∀ μ, 0 < μ → μ < F b → ∀ c, cW < c → c < b →
      lamM d R c * (b - c) < μ → cbar ≤ c)
    (h314 : ∀ ĉ, b₁ ≤ ĉ → ĉ < c₂ → (∀ s ∈ Ioc ĉ c₂, f s ≤ F s) → cbar ≤ ĉ) :
    cbar ≤ b₁ := by
  by_contra hcon
  push Not at hcon
  have hR0 : 0 < R := hR₂.trans hR
  have key := le_on_Ioc_of_push (ρ := f) (F := F) hb₁.le fun ĉ hĉ hright => by
    -- `c̄ ≤ ĉ`
    have hcĉ : cbar ≤ ĉ := by
      rcases eq_or_lt_of_le hĉ.2 with h | h
      · rw [h]; exact hcbar.le
      · exact h314 ĉ hĉ.1.le h hright
    have hĉmem : ĉ ∈ Icc b₁ c₂ := ⟨hĉ.1.le, hĉ.2⟩
    set rh := f ĉ with hrh
    have hrh0 : 0 < rh := hfpos ĉ hĉmem
    -- points `b` near `ĉ` with `F b` almost `f ĉ`
    have hnear : ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ b, cbar < b ∧ b < c₂ ∧ |b - ĉ| < δ ∧
        rh - ε < F b := by
      intro ε hε δ hδ
      rcases eq_or_lt_of_le hĉ.2 with h | h
      · -- `ĉ = c₂`: lower semicontinuity at `c₂`
        have hl := hFlsc c₂ ⟨hb₁.le, le_rfl⟩ (rh - ε) (by rw [hrh, h]; linarith)
        have hl' : ∀ᶠ s in 𝓝[<] c₂, rh - ε < F s := by
          rw [← nhdsWithin_Ioo_eq_nhdsLT hb₁]
          exact nhdsWithin_mono _ Ioo_subset_Icc_self hl
        have hlo : ∀ᶠ s in 𝓝[<] c₂, max cbar (c₂ - δ) < s :=
          Filter.mem_of_superset (Ioo_mem_nhdsLT (max_lt hcbar (by linarith : c₂ - δ < c₂)))
            fun s hs => hs.1
        obtain ⟨b, hb1, hb2, hb3⟩ := (hl'.and (hlo.and self_mem_nhdsWithin)).exists
        have hb3' : b < c₂ := hb3
        refine ⟨b, (le_max_left _ _).trans_lt hb2, hb3', ?_, hb1⟩
        rw [h, abs_lt]; constructor <;> linarith [le_max_right cbar (c₂ - δ)]
      · -- `ĉ < c₂`: continuity of `f` and `f ≤ F` to the right of `ĉ`
        have hfc := (hf.continuous.tendsto ĉ).eventually (lt_mem_nhds (by linarith :
          rh - ε < f ĉ))
        obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 hfc
        set b := ĉ + min (min δ δ₁) (c₂ - ĉ) / 2 with hb
        have hm0 : 0 < min (min δ δ₁) (c₂ - ĉ) := lt_min (lt_min hδ hδ₁) (by linarith)
        have hm1 := min_le_left (min δ δ₁) (c₂ - ĉ)
        have hm2 := min_le_right (min δ δ₁) (c₂ - ĉ)
        have hm3 := min_le_left δ δ₁
        have hm4 := min_le_right δ δ₁
        have hbĉ : ĉ < b := by rw [hb]; linarith
        have hbc : b < c₂ := by rw [hb]; linarith
        have hdist : |b - ĉ| < min δ δ₁ := by
          rw [abs_lt]; constructor <;> rw [hb] <;> linarith
        refine ⟨b, hcĉ.trans_lt hbĉ, hbc, hdist.trans_le hm3, ?_⟩
        have h1 : rh - ε < f b := hball (by rw [Real.dist_eq]; exact hdist.trans_le hm4)
        linarith [hright b ⟨hbĉ, hbc.le⟩]
    -- the hypothesis of the speed selection at `ĉ`
    have hP : ∀ c, cW < c → c < ĉ → lamM d R c * (ĉ - c) < rh → cbar ≤ c := by
      intro c hc1 hc2 hc3
      have hl0 : 0 ≤ lamM d R c := by
        have hc2' : 4 * d * R ≤ c ^ 2 := hcW.trans (pow_le_pow_left₀ hcW0.le hc1.le 2)
        exact (lamM_pos hd hR0 (hcW0.trans hc1) hc2').le
      set ε := (rh - lamM d R c * (ĉ - c)) / 3 with hε
      have hε0 : 0 < ε := by rw [hε]; linarith
      have hcont : Continuous fun b : ℝ => lamM d R c * (b - c) := by fun_prop
      have hev := (hcont.tendsto ĉ).eventually (gt_mem_nhds (by linarith :
        lamM d R c * (ĉ - c) < lamM d R c * (ĉ - c) + ε))
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 hev
      obtain ⟨b, hb1, hb2, hb3, hb4⟩ := hnear ε hε0 (min δ₁ (ĉ - c)) (lt_min hδ₁ (by linarith))
      have hb3' : |b - ĉ| < δ₁ := hb3.trans_le (min_le_left _ _)
      have hb3'' : |b - ĉ| < ĉ - c := hb3.trans_le (min_le_right _ _)
      have hcb : c < b := by have := (abs_lt.1 hb3'').1; linarith
      have hlb : lamM d R c * (b - c) < lamM d R c * (ĉ - c) + ε :=
        hball (by rw [Real.dist_eq]; exact hb3')
      have hpos : 0 < rh - 2 * ε := by
        have := mul_nonneg hl0 (by linarith : (0 : ℝ) ≤ ĉ - c); rw [hε]; linarith
      exact h312 b hb1 hb2 (rh - 2 * ε) hpos (by linarith) c hc1 hcb (by rw [hε] at hlb ⊢; linarith)
    obtain ⟨c', hc'1, hc'2, hc'3, -, hc'5⟩ := exists_speed_sel hd hR0 hR hcW0 hcW
      (hcWb.trans hĉ.1) hrh0 (hcWb.trans hcon) hP
    -- comparison on `(c', c₂)`
    obtain ⟨hsup, hRle⟩ := hsuper c' hc'1 (hc'2.trans_le hĉ.2)
    have hc'b : b₁ < c' := hcon.trans hc'1
    have hc'2' : 4 * d * R₂ ≤ c' ^ 2 := by
      have := hcW.trans (pow_le_pow_left₀ hcW0.le hc'3.le 2)
      nlinarith
    set ν := lamP d R₂ c' with hν
    have hroot : d * ν ^ 2 - c' * ν + R₂ = 0 := lamP_root hd hc'2'
    have hcmp := le_of_le_line_of_isSpeedSuper hd.le (hc'2.trans_le hĉ.2) hroot hRle hf
      (fun s hs => hfs s ⟨hc'b.trans hs.1, hs.2⟩) hsup
      (hFlsc.mono (Icc_subset_Icc hc'b.le le_rfl))
      (hF0 c' ⟨hc'b.le, (hc'2.trans_le hĉ.2).le⟩) hc₂
    -- near `ĉ`, `f < ν(s − c')`
    have hlt : f ĉ < ν * (ĉ - c') := hc'5
    have hev := ((hf.continuous.sub (by fun_prop : Continuous fun s => ν * (s - c'))).tendsto
      ĉ).eventually (gt_mem_nhds (by simp only [Pi.sub_apply]; linarith :
        (f - fun s => ν * (s - c')) ĉ < 0))
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min δ₀ (ĉ - c'), lt_min hδ₀ (by linarith), fun s hs => ?_⟩
    have hsc' : c' < s := by linarith [hs.1, min_le_right δ₀ (ĉ - c')]
    have hfL : f s < ν * (s - c') := by
      have := hball (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, min_le_left δ₀ (ĉ - c')])
      simp only [Pi.sub_apply] at this; linarith
    rcases eq_or_lt_of_le (hs.2.trans hĉ.2) with h | h
    · rw [h]; exact hc₂
    · exact hcmp s ⟨hsc', h⟩ hfL.le
  have := h314 b₁ le_rfl hb₁ fun s hs => key s hs
  linarith

end LiuLiuLam.Internal.ThmAMu

end
