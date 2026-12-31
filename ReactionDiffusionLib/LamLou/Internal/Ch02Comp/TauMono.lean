/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Comp.TauEig
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm.Thm2213

/-!
# `λ(τ, d, c)` as a function of `τ` (internal)

With
`λ(τ, d, c) = d Λ(τ/d)` (`isTauEig_eq_freq`, `Λ` the frequency function of Theorem 2.2.13 for
the potential `c/d`), Theorem 2.2.13 (internal `Ch02Thm.thm_2_2_13`) gives, for `c` Hölder on
`Ω̄ × ℝ` and `1`-periodic:

* `isTauEig_mono_tau`: `τ ↦ λ(τ, d, c)` is non-decreasing on `(0, ∞)`;
* `isTauEig_lt_tau`: if `c ≠ ĉ(x) + g(t)` (no periodic `g`), it is strictly increasing;
* `isTauEig_split_of_eq`: `λ(τ₁, d, c) = λ(τ₂, d, c)` with `τ₁ ≠ τ₂` forces
  `c(x, t) = ĉ(x) + g(t)` with `g` `1`-periodic (the step "`λ_{E₁} = 0` implies
  `m − ũ = a(x) + b(t)`" of the proof of Theorem 2.3.2, p. 53).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Comp

open MeasureTheory Set Filter Topology TauCeti.PDE
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Dividing a Hölder function by a constant. -/
theorem holderOnWith_div_const {s : Set (E × ℝ)} {K α : ℝ≥0} {f : E × ℝ → ℝ}
    (h : HolderOnWith K α f s) (d : ℝ) : HolderOnWith (‖d⁻¹‖₊ * K) α (fun X => f X / d) s := by
  intro x hx y hy
  have e : ∀ z, f z / d = d⁻¹ • f z := fun z => by rw [smul_eq_mul, div_eq_inv_mul]
  change edist (f x / d) (f y / d) ≤ _
  rw [e, e, edist_smul₀, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
  gcongr
  exact h x hx y hy

/-- A function that is monotone on `(0, ∞)` with a positive derivative at every point is
strictly increasing there. -/
theorem lt_of_monotoneOn_of_hasDerivAt {f : ℝ → ℝ} (hmono : MonotoneOn f (Ioi 0))
    (hder : ∀ τ : ℝ, 0 < τ → ∃ D : ℝ, 0 < D ∧ HasDerivAt f D τ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : f a < f b := by
  have hb : (0 : ℝ) < b := ha.trans hab
  refine lt_of_le_of_ne (hmono ha hb hab.le) fun heq => ?_
  have hm1 : a < (a + b) / 2 := by linarith
  have hm2 : (a + b) / 2 < b := by linarith
  obtain ⟨D, hD, hf⟩ := hder ((a + b) / 2) (ha.trans hm1)
  have hconst : ∀ t ∈ Ioo a b, f t = f a := fun t ht =>
    le_antisymm (heq ▸ hmono (ha.trans ht.1) hb ht.2.le) (hmono ha (ha.trans ht.1) ht.1.le)
  have hf2 : HasDerivAt f 0 ((a + b) / 2) :=
    (hasDerivAt_const ((a + b) / 2) (f a)).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hm1 hm2) hconst)
  exact hD.ne' (hf.unique hf2)

/-- The split condition of Theorem 2.2.13 for `c/d` gives it for `c`. -/
theorem split_of_split_div {Ω : Set E} {c : E × ℝ → ℝ} {d : ℝ} (hd : d ≠ 0)
    (h : ∃ g : ℝ → ℝ, (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) / d = (∫ s in (0 : ℝ)..1, c (x, s) / d) + g t) :
    ∃ g : ℝ → ℝ, (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) = (∫ s in (0 : ℝ)..1, c (x, s)) + g t := by
  obtain ⟨g, hg, hs⟩ := h
  refine ⟨fun t => d * g t, fun t => by simp only [hg], fun x hx t => ?_⟩
  have h1 := hs x hx t
  rw [intervalIntegral.integral_div] at h1
  field_simp at h1
  linear_combination h1

/-- **`τ ↦ λ(τ, d, c)` is non-decreasing** (Theorem 2.2.13). -/
theorem isTauEig_mono_tau {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    {α : ℝ≥0} (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d)
    {τ₁ τ₂ l₁ l₂ : ℝ} (hτ₁ : 0 < τ₁) (h12 : τ₁ ≤ τ₂) (h₁ : IsTauEig Ω τ₁ d c l₁)
    (h₂ : IsTauEig Ω τ₂ d c l₂) : l₁ ≤ l₂ := by
  obtain ⟨K, hK⟩ := hc
  have hcI : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    (hK.continuousOn hα).mono (prod_mono subset_rfl (subset_univ _))
  obtain ⟨Λ, hΛ⟩ := exists_freq_family hΩ hcI hcper hd
  have hT := Ch02Thm.thm_2_2_13 (c := fun X => c X / d) hΩ hα ⟨_, holderOnWith_div_const hK d⟩
    (fun x hx t => by simp only [hcper x hx t]) hΛ
  have hτ₂ : 0 < τ₂ := hτ₁.trans_le h12
  rw [isTauEig_eq_freq hΩ.isOpen hΩ.nonempty hτ₁ hd hΛ h₁,
    isTauEig_eq_freq hΩ.isOpen hΩ.nonempty hτ₂ hd hΛ h₂]
  exact mul_le_mul_of_nonneg_left (hT.1 (div_pos hτ₁ hd) (div_pos hτ₂ hd)
    (div_le_div_of_nonneg_right h12 hd.le)) hd.le

/-- **`τ ↦ λ(τ, d, c)` is strictly increasing if `c` does not split** (Theorem 2.2.13 (ii)). -/
theorem isTauEig_lt_tau {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    {α : ℝ≥0} (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    (hns : ¬ ∃ g : ℝ → ℝ, (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) = (∫ s in (0 : ℝ)..1, c (x, s)) + g t) {d : ℝ} (hd : 0 < d)
    {τ₁ τ₂ l₁ l₂ : ℝ} (hτ₁ : 0 < τ₁) (h12 : τ₁ < τ₂) (h₁ : IsTauEig Ω τ₁ d c l₁)
    (h₂ : IsTauEig Ω τ₂ d c l₂) : l₁ < l₂ := by
  obtain ⟨K, hK⟩ := hc
  have hcI : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    (hK.continuousOn hα).mono (prod_mono subset_rfl (subset_univ _))
  obtain ⟨Λ, hΛ⟩ := exists_freq_family hΩ hcI hcper hd
  have hT := Ch02Thm.thm_2_2_13 (c := fun X => c X / d) hΩ hα ⟨_, holderOnWith_div_const hK d⟩
    (fun x hx t => by simp only [hcper x hx t]) hΛ
  have hτ₂ : 0 < τ₂ := hτ₁.trans h12
  rw [isTauEig_eq_freq hΩ.isOpen hΩ.nonempty hτ₁ hd hΛ h₁,
    isTauEig_eq_freq hΩ.isOpen hΩ.nonempty hτ₂ hd hΛ h₂]
  exact mul_lt_mul_of_pos_left (lt_of_monotoneOn_of_hasDerivAt hT.1
    (hT.2.2 fun h => hns (split_of_split_div hd.ne' h)) (div_pos hτ₁ hd)
    (div_lt_div_of_pos_right h12 hd)) hd

/-- **Equality at two frequencies forces the split** `c(x, t) = ĉ(x) + g(t)`. -/
theorem isTauEig_split_of_eq {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    {α : ℝ≥0} (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d)
    {τ₁ τ₂ l₁ l₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hne : τ₁ ≠ τ₂)
    (h₁ : IsTauEig Ω τ₁ d c l₁) (h₂ : IsTauEig Ω τ₂ d c l₂) (heq : l₁ = l₂) :
    ∃ g : ℝ → ℝ, (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) = (∫ s in (0 : ℝ)..1, c (x, s)) + g t := by
  by_contra hns
  rcases lt_or_gt_of_ne hne with h | h
  · exact (isTauEig_lt_tau hΩ hα hc hcper hns hd hτ₁ h h₁ h₂).ne heq
  · exact (isTauEig_lt_tau hΩ hα hc hcper hns hd hτ₂ h h₂ h₁).ne heq.symm

end ReactionDiffusionLib.LamLou.Internal.Ch02Comp

end
