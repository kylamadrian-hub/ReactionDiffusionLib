/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ConstrainedDPP
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# An a-priori bound on the velocity of constrained minimisers

Calvez–Lam (arXiv:1809.05317v1), Lemma 6, Steps #1–#2 (pp. 8–9): `L^∞` bounds on `γ` and `γ̇`
for a minimizing curve ending in `B(0, K)` ("the boundedness of `γ̇` is a consequence of
Lemma 5"). The paper derives the bound on `γ̇` from the Euler–Lagrange equation (Step #2).
Here it is proved for the minimisers of the Lipschitz-constrained problem,
with a constant independent of the constraint `R`, by dynamic programming: along a minimiser,
`∫ₐᵇ L(I, γ, γ̇) = V_R(b, γ(b)) − V_R(a, γ(a)) ≤ Λ ∫ₐᵇ |γ̇| + C (b − a)`
(Lipschitz bound of `V_R` in `x`, and staying at `γ(a)`), so that
`L(I, γ, γ̇) ≤ Λ |γ̇| + C` almost everywhere, and (L3) bounds `|γ̇|`
(`exists_norm_deriv_le_of_minimizer`).
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped NNReal RealInnerProductSpace

/-- If `∫ₐᵇ f ≤ 0` for all `0 ≤ a ≤ b ≤ t`, then `f ≤ 0` almost everywhere on `(0, t)`. -/
theorem ae_nonpos_of_forall_integral_nonpos {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t)
    (h : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → ∫ x in a..b, f x ≤ 0) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 t), f s ≤ 0 := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hf.ae_hasDerivAt_integral,
    compl_mem_ae_iff.mpr (measure_singleton t)] with s hs hne hmem
  have hst : s < t := lt_of_le_of_ne hmem.2 hne
  have hsm : s ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact ⟨hmem.1.le, hmem.2⟩
  have hd := hs hsm 0 left_mem_uIcc
  refine le_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hst)] with h' hh
  have hmem' : s + h' ∈ uIcc 0 t := by
    rw [uIcc_of_le ht]
    exact ⟨by linarith [hmem.1, hh.1], by linarith [hh.2]⟩
  have h1 : (∫ x in (0 : ℝ)..(s + h'), f x) - ∫ x in (0 : ℝ)..s, f x = ∫ x in s..(s + h'), f x :=
    intervalIntegral.integral_interval_sub_left
      (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem'))
      (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hsm))
  rw [smul_eq_mul, h1]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh.1.le)
    (h s (s + h') hmem.1.le (by linarith [hh.1]) (by linarith [hh.2]))

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {L : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {g : 𝔼 → ℝ} {T : ℝ}

/-- **A-priori velocity bound.** The minimisers of the `R`-Lipschitz-constrained problem ending
in `B̄(0, K)` have `|γ̇| ≤ R₀` almost everywhere, with `R₀` independent of `R` and of the time. -/
theorem exists_norm_deriv_le_of_minimizer
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2)) {p : ℝ → 𝔼 → 𝔼 → 𝔼}
    (hp : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ p z.1 z.2.1 z.2.2))
    (hsub : ∀ i y v v', L i y v + ⟪p i y v, v' - v⟫_ℝ ≤ L i y v')
    (hLx : ∀ i v, Differentiable ℝ (fun y ↦ L i y v)) (hL3 : SatisfiesL3 L)
    (hL4 : SatisfiesL4 L) (hgL : LocallyLipschitz g) (hg0 : ∀ x, 0 ≤ g x)
    (hI : BoundedVariationOn I (Ioo 0 T)) (K : ℝ) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R : ℝ≥0, ∀ t ∈ Ico 0 T, ∀ γ : ℝ → 𝔼, LipschitzWith R γ → ‖γ t‖ ≤ K →
      (∫ r in (0 : ℝ)..t, L (I r) (γ r) (deriv γ r)) + g (γ 0) =
        constrainedValue L I g R t (γ t) →
      ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖deriv γ s‖ ≤ R₀ := by
  have hg := hgL.continuous
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  obtain ⟨CΘ, hCΘ, Θ, hΘ, hΘs, hLb⟩ := hL3 J hJ
  obtain ⟨C₀, hC₀, hup⟩ := exists_abs_integral_const_le hL hI K
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : 𝔼) K).exists_bound_of_continuousOn
    hg.continuousOn
  set M : ℝ := |G| + C₀ * |T| + 1 with hM
  obtain ⟨K', hK'⟩ := exists_bound_of_action_le hL3 hI hg0 K M
  obtain ⟨Λ, hΛ, hlip⟩ := exists_constrainedValue_le_add_mul hL hp hsub hg hI hLx hL3 hL4 hgL
    hg0 |K'|
  obtain ⟨Cc, hCc⟩ := exists_norm_le_of_continuous hL J |K'| 0
  obtain ⟨Cs, hCs, hsup⟩ := exists_mul_sub_le_of_superlinear hΘ hΘs (Λ + 1)
  refine ⟨Cs + CΘ + |Cc|, by positivity, fun R t ht γ hγ hγK hval ↦ ?_⟩
  have hγac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval γ a b := fun a b ↦
    hγ.lipschitzOnWith.absolutelyContinuousOnInterval
  have hint := intervalIntegrable_action_of_lipschitzWith hL hI ht hγ
  have htT : t ≤ |T| := ht.2.le.trans (le_abs_self T)
  -- confinement of the minimiser
  have hAM : (∫ r in (0 : ℝ)..t, L (I r) (γ r) (deriv γ r)) + g (γ 0) ≤ M := by
    have h1 := constrainedValue_le (g := g) hL hp hsub hg hI ht
      ((LipschitzWith.const (γ t)).weaken (bot_le : (0 : ℝ≥0) ≤ R)) rfl
    simp only [deriv_const'] at h1
    have h2 := hup t ht (γ t) hγK
    have h3 : g (γ t) ≤ |G| := by
      have := hG (γ t) (by simpa using hγK)
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self G))
    have h4 : C₀ * t ≤ C₀ * |T| := mul_le_mul_of_nonneg_left htT hC₀
    rw [hval]
    linarith [le_abs_self (∫ r in (0 : ℝ)..t, L (I r) (γ t) 0)]
  obtain ⟨-, hsupγ⟩ := hK' t ht γ (hγac 0 t) hint hγK hAM
  have hγK' : ∀ r ∈ Icc 0 t, ‖γ r‖ ≤ |K'| := fun r hr ↦ (hsupγ r hr).trans (le_abs_self K')
  -- the function `f = L − Λ|γ̇| − C`
  have hdn : ∀ a b : ℝ, IntervalIntegrable (fun r ↦ ‖deriv γ r‖) volume a b := fun a b ↦
    (hγac a b).intervalIntegrable_deriv_of_finiteDimensional.norm
  have hLint : ∀ a ∈ Icc 0 t, ∀ b ∈ Icc 0 t,
      IntervalIntegrable (fun r ↦ L (I r) (γ r) (deriv γ r)) volume a b := fun a ha b hb ↦
    hint.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le ht.1]) (by rwa [uIcc_of_le ht.1]))
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
  have htt : t ∈ Icc 0 t := ⟨ht.1, le_rfl⟩
  have hfint : IntervalIntegrable
      (fun r ↦ L (I r) (γ r) (deriv γ r) - Λ * ‖deriv γ r‖ - |Cc|) volume 0 t :=
    ((hLint 0 h0t t htt).sub ((hdn 0 t).const_mul Λ)).sub intervalIntegrable_const
  have hkey : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t →
      ∫ r in a..b, (L (I r) (γ r) (deriv γ r) - Λ * ‖deriv γ r‖ - |Cc|) ≤ 0 :=
    fun a b ha hab hb ↦ by
      have haI : a ∈ Icc 0 t := ⟨ha, hab.trans hb⟩
      have hbI : b ∈ Icc 0 t := ⟨ha.trans hab, hb⟩
      have hbT : b ∈ Ico 0 T := ⟨hbI.1, hb.trans_lt ht.2⟩
      have h1 := constrainedValue_restrict hL hp hsub hg hI ht ha (hab.trans hb) hγ hval
      have h2 := constrainedValue_restrict hL hp hsub hg hI ht hbI.1 hb hγ hval
      have h3 := intervalIntegral.integral_add_adjacent_intervals (hLint 0 h0t a haI)
        (hLint a haI b hbI)
      have h4 := hlip R b hbT (γ a) (γ b) (hγK' a haI) (hγK' b hbI)
      have h5 := constrainedValue_le_add_integral_const (g := g) hL hp hsub hg hI hbT ha hab R
        (γ a)
      have h6 := norm_sub_le_integral_norm_deriv_of_le hab (hγac a b)
      have h7 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (C := |Cc|) (f := fun r ↦ L (I r) (γ a) 0) (fun r hr ↦ by
          rw [uIoc_of_le hab] at hr
          exact (hCc (I r) (hIJ r ⟨ha.trans_lt hr.1, (hr.2.trans hb).trans_lt ht.2⟩) (γ a) 0
            (hγK' a haI) (by simp)).trans (le_abs_self Cc))
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h7
      rw [intervalIntegral.integral_sub ((hLint a haI b hbI).sub ((hdn a b).const_mul Λ))
        intervalIntegrable_const, intervalIntegral.integral_sub (hLint a haI b hbI)
        ((hdn a b).const_mul Λ), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      have h8 := mul_le_mul_of_nonneg_left h6 hΛ
      linarith [le_abs_self (∫ r in a..b, L (I r) (γ a) 0)]
  filter_upwards [ae_nonpos_of_forall_integral_nonpos ht.1 hfint hkey,
    ae_restrict_mem measurableSet_Ioc] with s hs hmem
  have h1 := hLb (I s) (hIJ s ⟨hmem.1, hmem.2.trans_lt ht.2⟩) (γ s) (deriv γ s)
  have h2 := hsup ‖deriv γ s‖ (norm_nonneg _)
  linarith

end CalvezLam.Internal
