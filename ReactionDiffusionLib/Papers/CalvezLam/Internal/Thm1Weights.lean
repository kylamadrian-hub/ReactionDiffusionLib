/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Lemma9
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.WeightPhi

/-!
# Theorem 1: the weighted integral inequalities (3.2), (3.4)

Calvez–Lam (arXiv:1809.05317v1), pp. 10–11: "The optimality of `γ₁ᵗ` and `γ₂ᵗ`, together with
the constraints `min V₁(t, ·) = 0` and `min V₂(t, ·) = 0` implies the following set of
inequalities: [...] `∫₀ᵗ φ₁(t, s) (I₂(s) − I₁(s)) ds ≤ 0`" (3.2), with `φ₁ ≥ λ > 0` (3.6) and, by
the proof of Lemma 8, `[φ₁(t, ·)]_BV(0,t) ≤ C ([I₁]_BV(0,t) + [I₂]_BV(0,t) + t)`.

`exists_weight_of_pair` gives these three facts for an ordered pair `(I_a, I_b)`: the weight is
built on a minimising curve of the problem for `I_b` ending at a zero of `V_b(t, ·)`, with the
bounded-variation representative of its velocity (`lemma9`).
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {H : ℝ → 𝔼 → 𝔼 → ℝ} {g : 𝔼 → ℝ} {T : ℝ}

/-- The weight of (3.2)/(3.4) for the ordered pair `(I_a, I_b)`. -/
theorem exists_weight_of_pair (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2))
    (hH1 : SatisfiesH1 H) (hL2 : SatisfiesL2 (lagrangian H)) (hL3 : SatisfiesL3 (lagrangian H))
    (hL4 : SatisfiesL4 (lagrangian H)) (hg : SatisfiesG g) {Ia Ib : ℝ → ℝ}
    (hIa : BoundedVariationOn Ia (Ioo 0 T)) (hIb : BoundedVariationOn Ib (Ioo 0 T))
    (hVa : ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ variationalSolution (lagrangian H) Ia g t x)
    (hVb : ∀ t ∈ Ioo 0 T, ∃ x, variationalSolution (lagrangian H) Ib g t x = 0) :
    ∃ lam > (0 : ℝ), ∃ Cv : ℝ≥0, ∀ t ∈ Ioo 0 T, ∃ φ : ℝ → ℝ, (∀ s ∈ Ioo 0 t, lam ≤ φ s) ∧
      eVariationOn φ (Ioo 0 t) ≤ Cv * (eVariationOn Ia (Ioo 0 t) + eVariationOn Ib (Ioo 0 t) +
        ENNReal.ofReal t) ∧
      0 ≤ ∫ s in (0 : ℝ)..t, φ s * (Ia s - Ib s) := by
  have hLc := contDiff_lagrangian hH hH1
  have hL := continuous_lagrangian hH hH1
  obtain ⟨K, hK⟩ := exists_norm_le_of_variationalSolution_le hL3 hg hIb 0
  obtain ⟨R₀, C, C₁, C₂, C₃, h9⟩ := lemma9 hH hH1 hL3 hL4 hg.1 hg.2.1 hIb K
  obtain ⟨Ja, hJa, hIaJ⟩ := exists_mem_Ioo_of_boundedVariationOn hIa
  obtain ⟨Jb, hJb, hIbJ⟩ := exists_mem_Ioo_of_boundedVariationOn hIb
  set J : ℝ := max Ja Jb with hJ
  have hJ0 : 0 ≤ J := hJa.le.trans (le_max_left _ _)
  obtain ⟨lam, hlam, LW, hlow, hLip⟩ := exists_weight_bounds hLc hL2 hJ0 (abs_nonneg C)
    (abs_nonneg C₃)
  refine ⟨lam, hlam, 5 * LW * (1 + C₁ + R₀ + C₂), fun t ht ↦ ?_⟩
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  obtain ⟨x, hx⟩ := hVb t ht
  obtain ⟨γ, w, hγ, hγx, hval, hγC, hw, hwb, hvar⟩ := h9 t ht x
    (hK t ht' x (by rw [hx]; exact le_of_eq (by norm_cast)))
  have hmemI : ∀ s ∈ Ioo 0 t, Ia s ∈ Icc (-J) J ∧ Ib s ∈ Icc (-J) J := fun s hs ↦ by
    have h1 := hIaJ s ⟨hs.1, hs.2.trans ht.2⟩
    have h2 := hIbJ s ⟨hs.1, hs.2.trans ht.2⟩
    exact ⟨⟨by linarith [h1.1, le_max_left Ja Jb], by linarith [h1.2, le_max_left Ja Jb]⟩,
      ⟨by linarith [h2.1, le_max_right Ja Jb], by linarith [h2.2, le_max_right Ja Jb]⟩⟩
  have hbox : ∀ s ∈ Ioo 0 t, ‖γ s‖ ≤ |C| ∧ ‖w s‖ ≤ |C₃| := fun s hs ↦
    ⟨(hγC s ⟨hs.1.le, hs.2.le⟩).trans (le_abs_self C), (hwb s hs).trans (le_abs_self C₃)⟩
  set G : ℝ → ℝ × ℝ × 𝔼 × 𝔼 := fun s ↦ (Ia s, Ib s, γ s, w s) with hG
  refine ⟨fun s ↦ weight (lagrangian H) (Ia s) (Ib s) (γ s) (w s), fun s hs ↦
    hlow _ (hmemI s hs).1 _ (hmemI s hs).2 _ _ (hbox s hs).1 (hbox s hs).2, ?_, ?_⟩
  · have hmaps : MapsTo G (Ioo 0 t) (Icc (-J) J ×ˢ (Icc (-J) J ×ˢ
        (closedBall (0 : 𝔼) |C| ×ˢ closedBall (0 : 𝔼) |C₃|))) := fun s hs ↦
      ⟨(hmemI s hs).1, (hmemI s hs).2, by simpa using (hbox s hs).1, by simpa using (hbox s hs).2⟩
    have h1 := hLip.comp_eVariationOn_le hmaps
    have h2 := eVariationOn_prodMk_le Ia (fun s ↦ (Ib s, γ s, w s)) (Ioo 0 t)
    have h3 := eVariationOn_prodMk_le Ib (fun s ↦ (γ s, w s)) (Ioo 0 t)
    have h4 := eVariationOn_prodMk_le γ w (Ioo 0 t)
    have h5 := eVariationOn_Ioo_le_of_lipschitzOnWith (hγ.lipschitzOnWith (s := Ioo 0 t))
    rw [sub_zero] at h5
    set A := eVariationOn Ia (Ioo 0 t) with hA
    set B := eVariationOn Ib (Ioo 0 t) with hB
    set τ := ENNReal.ofReal t with hτ
    have h6 : eVariationOn G (Ioo 0 t) ≤ A + (B + ((R₀ : ℝ≥0∞) * τ + (C₁ * B + C₂ * τ))) :=
      h2.trans (add_le_add le_rfl (h3.trans (add_le_add le_rfl (h4.trans
        (add_le_add h5 hvar)))))
    set c : ℝ≥0∞ := 1 + C₁ + R₀ + C₂ with hc
    have hk1 : (1 : ℝ≥0∞) ≤ c := le_add_right (le_add_right le_self_add)
    have hk2 : (C₁ : ℝ≥0∞) ≤ c := le_add_right (le_add_right le_add_self)
    have hk3 : (R₀ : ℝ≥0∞) ≤ c := le_add_right le_add_self
    have hk4 : (C₂ : ℝ≥0∞) ≤ c := le_add_self
    have hA' : A ≤ A + B + τ := le_add_right le_self_add
    have hB' : B ≤ A + B + τ := le_add_right le_add_self
    have hτ' : τ ≤ A + B + τ := le_add_self
    have e1 : A ≤ c * (A + B + τ) := by simpa using mul_le_mul' hk1 hA'
    have e2 : B ≤ c * (A + B + τ) := by simpa using mul_le_mul' hk1 hB'
    have e3 : (R₀ : ℝ≥0∞) * τ ≤ c * (A + B + τ) := mul_le_mul' hk3 hτ'
    have e4 : (C₁ : ℝ≥0∞) * B ≤ c * (A + B + τ) := mul_le_mul' hk2 hB'
    have e5 : (C₂ : ℝ≥0∞) * τ ≤ c * (A + B + τ) := mul_le_mul' hk4 hτ'
    have h7 : eVariationOn G (Ioo 0 t) ≤ 5 * (c * (A + B + τ)) :=
      h6.trans ((add_le_add e1 (add_le_add e2 (add_le_add e3 (add_le_add e4 e5)))).trans
        (le_of_eq (by ring)))
    have h8 : (LW : ℝ≥0∞) * eVariationOn G (Ioo 0 t) ≤ LW * (5 * (c * (A + B + τ))) := by
      gcongr
    refine h1.trans (h8.trans (le_of_eq ?_))
    rw [hc]
    push_cast
    ring
  · have hia := intervalIntegrable_action_of_lipschitzWith hL hIa ht' hγ
    have hib := intervalIntegrable_action_of_lipschitzWith hL hIb ht' hγ
    have h1 := variationalSolution_le (L := lagrangian H) (I := Ia) (g := g)
      hγ.lipschitzOnWith.absolutelyContinuousOnInterval hγx hia
    have h2 := (hVa t ht x).trans h1
    rw [hx] at hval
    have h3 : (∫ s in (0 : ℝ)..t, lagrangian H (Ib s) (γ s) (deriv γ s)) + g (γ 0) = 0 := by
      exact_mod_cast hval.symm
    have h4 : (0 : ℝ) ≤ (∫ s in (0 : ℝ)..t, lagrangian H (Ia s) (γ s) (deriv γ s)) + g (γ 0) := by
      exact_mod_cast h2
    have h5 : (∫ s in (0 : ℝ)..t, weight (lagrangian H) (Ia s) (Ib s) (γ s) (w s) *
        (Ia s - Ib s)) = ∫ s in (0 : ℝ)..t, (lagrangian H (Ia s) (γ s) (deriv γ s) -
          lagrangian H (Ib s) (γ s) (deriv γ s)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hw] with s hs hmem
      rw [uIoc_of_le ht.1.le] at hmem
      rw [← hs hmem, sub_eq_weight_mul hLc]
    rw [h5, intervalIntegral.integral_sub hia hib]
    linarith

end CalvezLam.Internal
