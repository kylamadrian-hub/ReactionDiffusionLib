/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.DerivWeakLimit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The Euler–Lagrange equation in integral form (Du Bois-Reymond lemma)

Calvez–Lam (arXiv:1809.05317v1), (2.4) (p. 8): "Since `γ` is a minimizing curve, it satisfies
the following Euler-Lagrange condition in the distributional sense:
`−d/ds (dᵥL(I(s), γ(s), γ̇(s))) + dₓL(I(s), γ(s), γ̇(s)) = 0`."

This file contains the step from the weak form to the integral form. Let `p, q : (0, t] → ℝᵈ` be
bounded and measurable. If
`∫₀ᵗ (q(s) · ζ(s) + p(s) · ρ(s)) ds = 0` for all bounded measurable `ρ` with `∫₀ᵗ ρ = 0`, where
`ζ(s) = ∫₀ˢ ρ`, then `p(s) = c + ∫₀ˢ q` for almost every `s ∈ (0, t)`
(`exists_eq_const_add_integral`). The proof tests with `ρ = m − m̄`, `m = p − ∫₀ q`, and
integrates by parts.

## Main statements

* `lipschitzWith_integral`, `ae_hasDerivAt_integral_of_norm_le`: primitives of bounded functions;
* `exists_eq_const_add_integral`
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped NNReal RealInnerProductSpace Interval

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

/-! ### Primitives of bounded functions -/

section Primitive

variable {u : ℝ → 𝔼} {C : ℝ}

/-- A bounded a.e. measurable function is interval integrable. -/
theorem intervalIntegrable_of_aestronglyMeasurable_of_norm_le
    (hum : AEStronglyMeasurable u volume) (hu : ∀ s, ‖u s‖ ≤ C) (a b : ℝ) :
    IntervalIntegrable u volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hum.restrict (Eventually.of_forall hu)

/-- The primitive of a function bounded by `C` is bounded by `C |s|`. -/
theorem norm_integral_le_mul_abs (hu : ∀ s, ‖u s‖ ≤ C) (s : ℝ) :
    ‖∫ r in (0 : ℝ)..s, u r‖ ≤ C * |s| := by
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := C)
    (f := u) fun r _ ↦ hu r

/-- The primitive of a function bounded by `C` is `C`-Lipschitz. -/
theorem lipschitzWith_integral (hum : AEStronglyMeasurable u volume) (hu : ∀ s, ‖u s‖ ≤ C) :
    LipschitzWith C.toNNReal (fun s ↦ ∫ r in (0 : ℝ)..s, u r) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hu 0)
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  have hi := intervalIntegrable_of_aestronglyMeasurable_of_norm_le hum hu
  rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left (hi 0 a) (hi 0 b),
    Real.coe_toNNReal _ hC, Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦ hu r

/-- Lebesgue differentiation for the primitive of a bounded function. -/
theorem ae_hasDerivAt_integral_of_norm_le (hum : AEStronglyMeasurable u volume)
    (hu : ∀ s, ‖u s‖ ≤ C) :
    ∀ᵐ s, HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, u r) (u s) s := by
  have hloc : LocallyIntegrable u volume :=
    (locallyIntegrable_const C).mono hum (Eventually.of_forall fun s ↦
      (hu s).trans (by rw [Real.norm_eq_abs]; exact le_abs_self C))
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with s hs
  exact hs 0

end Primitive

/-! ### The integral form -/

/-- **Du Bois-Reymond lemma, integral form.** If `∫₀ᵗ (q · ζ + p · ρ) = 0` for all bounded
measurable `ρ` with `∫₀ᵗ ρ = 0` and `ζ(s) = ∫₀ˢ ρ`, then `p(s) = c + ∫₀ˢ q` for a.e.
`s ∈ (0, t)`. -/
theorem exists_eq_const_add_integral {pc qc : ℝ → 𝔼} {t Cp Cq : ℝ} (ht : 0 < t)
    (hpm : AEStronglyMeasurable pc (volume.restrict (Ioc 0 t)))
    (hqm : AEStronglyMeasurable qc (volume.restrict (Ioc 0 t)))
    (hpb : ∀ s ∈ Ioc 0 t, ‖pc s‖ ≤ Cp) (hqb : ∀ s ∈ Ioc 0 t, ‖qc s‖ ≤ Cq)
    (h : ∀ ρ : ℝ → 𝔼, AEStronglyMeasurable ρ volume → (∃ M, ∀ s, ‖ρ s‖ ≤ M) →
      (∫ s in (0 : ℝ)..t, ρ s) = 0 →
      ∫ s in (0 : ℝ)..t, (⟪qc s, ∫ r in (0 : ℝ)..s, ρ r⟫_ℝ + ⟪pc s, ρ s⟫_ℝ) = 0) :
    ∃ c : 𝔼, ∀ᵐ s ∂volume.restrict (Ioc 0 t), pc s = c + ∫ r in (0 : ℝ)..s, qc r := by
  have hCq : 0 ≤ Cq := (norm_nonneg _).trans (hqb t ⟨ht, le_rfl⟩)
  have hCp : 0 ≤ Cp := (norm_nonneg _).trans (hpb t ⟨ht, le_rfl⟩)
  have hI : Ι (0 : ℝ) t = Ioc 0 t := uIoc_of_le ht.le
  -- the primitive `Q` of `q`
  set q' : ℝ → 𝔼 := (Ioc 0 t).indicator qc with hq'
  have hq'm : AEStronglyMeasurable q' volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr hqm
  have hq'b : ∀ s, ‖q' s‖ ≤ Cq := fun s ↦ by
    by_cases hs : s ∈ Ioc 0 t
    · rw [hq', indicator_of_mem hs]
      exact hqb s hs
    · rw [hq', indicator_of_notMem hs, norm_zero]
      exact hCq
  set Q : ℝ → 𝔼 := fun s ↦ ∫ r in (0 : ℝ)..s, q' r with hQ
  have hQlip := lipschitzWith_integral hq'm hq'b
  have hQb : ∀ s ∈ Icc 0 t, ‖Q s‖ ≤ Cq * t := fun s hs ↦
    (norm_integral_le_mul_abs hq'b s).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hs.1]; exact hs.2) hCq)
  have hQeq : ∀ s ∈ Ioc 0 t, Q s = ∫ r in (0 : ℝ)..s, qc r := fun s hs ↦
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ by
      rw [uIoc_of_le hs.1.le] at hr
      exact indicator_of_mem (show r ∈ Ioc 0 t from ⟨hr.1, hr.2.trans hs.2⟩) qc)
  -- `m = p − Q`, its average, and the test function `ρ = m − m̄`
  set m : ℝ → 𝔼 := fun s ↦ pc s - Q s with hm
  have hmm : AEStronglyMeasurable m (volume.restrict (Ioc 0 t)) :=
    hpm.sub hQlip.continuous.aestronglyMeasurable
  have hmb : ∀ s ∈ Ioc 0 t, ‖m s‖ ≤ Cp + Cq * t := fun s hs ↦
    (norm_sub_le _ _).trans (add_le_add (hpb s hs) (hQb s ⟨hs.1.le, hs.2⟩))
  have hmi : IntervalIntegrable m volume 0 t :=
    (intervalIntegrable_const (c := Cp + Cq * t)).mono_fun' (by rw [hI]; exact hmm)
      (by rw [hI]; exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hmb))
  set mbar : 𝔼 := t⁻¹ • ∫ s in (0 : ℝ)..t, m s with hmbar
  set ρ : ℝ → 𝔼 := (Ioc 0 t).indicator (fun s ↦ m s - mbar) with hρ
  have hρm : AEStronglyMeasurable ρ volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr (hmm.sub aestronglyMeasurable_const)
  have hρb : ∀ s, ‖ρ s‖ ≤ Cp + Cq * t + ‖mbar‖ := fun s ↦ by
    by_cases hs : s ∈ Ioc 0 t
    · rw [hρ, indicator_of_mem hs]
      exact (norm_sub_le _ _).trans (add_le_add (hmb s hs) le_rfl)
    · rw [hρ, indicator_of_notMem hs, norm_zero]
      positivity
  have hρeq : ∀ s ∈ Ioc 0 t, ρ s = m s - mbar := fun s hs ↦ by rw [hρ, indicator_of_mem hs]
  have hρi := intervalIntegrable_of_aestronglyMeasurable_of_norm_le hρm hρb
  have hρ0 : (∫ s in (0 : ℝ)..t, ρ s) = 0 := by
    have h1 : (∫ s in (0 : ℝ)..t, ρ s) = ∫ s in (0 : ℝ)..t, (m s - mbar) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ hρeq s (hI ▸ hs))
    rw [h1, intervalIntegral.integral_sub hmi intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, hmbar, smul_smul, mul_inv_cancel₀ ht.ne',
      one_smul, sub_self]
  set ζ : ℝ → 𝔼 := fun s ↦ ∫ r in (0 : ℝ)..s, ρ r with hζ
  have hζlip := lipschitzWith_integral hρm hρb
  have hζb : ∀ s ∈ Icc 0 t, ‖ζ s‖ ≤ (Cp + Cq * t + ‖mbar‖) * t := fun s hs ↦
    (norm_integral_le_mul_abs hρb s).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hs.1]; exact hs.2) (by positivity))
  have hstar := h ρ hρm ⟨_, hρb⟩ hρ0
  -- integration by parts for `s ↦ Q(s) · ζ(s)`
  have hder : ∀ᵐ s, s ∈ Ι (0 : ℝ) t →
      HasDerivAt (fun s ↦ ⟪Q s, ζ s⟫_ℝ) (⟪Q s, ρ s⟫_ℝ + ⟪q' s, ζ s⟫_ℝ) s := by
    filter_upwards [ae_hasDerivAt_integral_of_norm_le hq'm hq'b,
      ae_hasDerivAt_integral_of_norm_le hρm hρb] with s h1 h2 _
    exact h1.inner ℝ h2
  have hac : AbsolutelyContinuousOnInterval (fun s ↦ ⟪Q s, ζ s⟫_ℝ) 0 t := by
    have hlip : LipschitzOnWith (Cq * ((Cp + Cq * t + ‖mbar‖) * t) +
        Cq * t * (Cp + Cq * t + ‖mbar‖)).toNNReal (fun s ↦ ⟪Q s, ζ s⟫_ℝ) (uIcc 0 t) := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
      rw [uIcc_of_le ht.le] at ha hb
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
      have e : ⟪Q a, ζ a⟫_ℝ - ⟪Q b, ζ b⟫_ℝ = ⟪Q a - Q b, ζ a⟫_ℝ + ⟪Q b, ζ a - ζ b⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right]
        ring
      have h1 := hQlip.dist_le_mul a b
      have h2 := hζlip.dist_le_mul a b
      rw [dist_eq_norm, Real.coe_toNNReal _ hCq] at h1
      rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h2
      have h3 := abs_real_inner_le_norm (Q a - Q b) (ζ a)
      have h4 := abs_real_inner_le_norm (Q b) (ζ a - ζ b)
      have h5 := mul_le_mul h1 (hζb a ha) (norm_nonneg _) (by positivity)
      have h6 := mul_le_mul (hQb b hb) h2 (norm_nonneg _) (by positivity)
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [Real.dist_eq] at h5 h6 ⊢
      linarith
    exact hlip.absolutelyContinuousOnInterval
  have hB := hac.integral_eq_sub_of_ae_hasDerivAt hder
  have hBi := hac.intervalIntegrable_of_ae_hasDerivAt hder
  have hζt : ζ t = 0 := hρ0
  have hQ0 : Q 0 = 0 := intervalIntegral.integral_same
  rw [hζt, hQ0, inner_zero_right, inner_zero_left, sub_self] at hB
  -- the two integral identities give `∫₀ᵗ |ρ|² = 0`
  set M : ℝ := Cp + Cq * t + ‖mbar‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have hAi : IntervalIntegrable (fun s ↦ ⟪qc s, ζ s⟫_ℝ + ⟪pc s, ρ s⟫_ℝ) volume 0 t := by
    refine (intervalIntegrable_const (c := Cq * (M * t) + Cp * M)).mono_fun' ?_ ?_
    · rw [hI]
      exact (hqm.inner hζlip.continuous.aestronglyMeasurable).add (hpm.inner hρm.restrict)
    · rw [hI]
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_)
      have h1 := (abs_real_inner_le_norm (qc s) (ζ s)).trans
        (mul_le_mul (hqb s hs) (hζb s ⟨hs.1.le, hs.2⟩) (norm_nonneg _) hCq)
      have h2 := (abs_real_inner_le_norm (pc s) (ρ s)).trans
        (mul_le_mul (hpb s hs) (hρb s) (norm_nonneg _) hCp)
      beta_reduce
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hρ2i : IntervalIntegrable (fun s ↦ ‖ρ s‖ ^ 2) volume 0 t :=
    (intervalIntegrable_const (c := M ^ 2)).mono_fun' (hρm.norm.pow 2).restrict
      (Eventually.of_forall fun s ↦ by
        beta_reduce
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hρb s) 2)
  have hmρi : IntervalIntegrable (fun s ↦ ⟪mbar, ρ s⟫_ℝ) volume 0 t :=
    (intervalIntegrable_const (c := ‖mbar‖ * M)).mono_fun'
      (aestronglyMeasurable_const.inner hρm).restrict (Eventually.of_forall fun s ↦ by
        beta_reduce
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hρb s) (norm_nonneg _)))
  have e : (∫ s in (0 : ℝ)..t, ((⟪qc s, ζ s⟫_ℝ + ⟪pc s, ρ s⟫_ℝ) -
      (⟪Q s, ρ s⟫_ℝ + ⟪q' s, ζ s⟫_ℝ))) = ∫ s in (0 : ℝ)..t, (‖ρ s‖ ^ 2 + ⟪mbar, ρ s⟫_ℝ) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
      rw [hI] at hs
      have h1 : q' s = qc s := indicator_of_mem hs qc
      have h2 : pc s = ρ s + mbar + Q s := by
        rw [hρeq s hs, sub_add_cancel]
        simp only [hm, sub_add_cancel]
      rw [h1, h2, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq]
      ring)
  have e2 : (∫ s in (0 : ℝ)..t, ⟪mbar, ρ s⟫_ℝ) = 0 := by
    have := (innerSL ℝ mbar).intervalIntegral_comp_comm (hρi 0 t)
    simp only [innerSL_apply_apply] at this
    rw [this, hρ0, inner_zero_right]
  rw [intervalIntegral.integral_sub hAi hBi, hstar, hB, sub_zero,
    intervalIntegral.integral_add hρ2i hmρi, e2, add_zero,
    intervalIntegral.integral_of_le ht.le] at e
  have hzero := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun s ↦ by positivity)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hρ2i)).mp e.symm
  refine ⟨mbar, ?_⟩
  filter_upwards [hzero, ae_restrict_mem measurableSet_Ioc] with s hs hmem
  have h1 : ρ s = 0 := by simpa using hs
  have h2 : m s = mbar := by
    have := hρeq s hmem
    rw [h1] at this
    exact (sub_eq_zero.mp this.symm)
  rw [← hQeq s hmem, ← h2]
  simp only [hm, sub_add_cancel]

end CalvezLam.Internal
