/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Leibniz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A one-dimensional subsolution estimate (internal)

The dimension-zero case of Lam–Lou, Theorem 1.2.7: on the point space the equation
`u_t + L u ≤ f` reads `φ' − c φ ≤ f` for a function `φ ∈ W^{1,1}(a, b)` of time. With `c ≤ Λ`,
`Λ ≥ 0`, its continuous representative `v` satisfies, for `a ≤ s ≤ t ≤ b`,

`v(t) ≤ e^{Λ(b−a)} (v(s)⁺ + ∫_a^b |f|)`.

Proof: `w = e^{−Λ(t−a)} φ` has weak derivative `e^{−Λ(t−a)} (φ' − Λ φ) ≤ |f|` wherever `φ > 0`
(Tau Ceti's Leibniz rule), and the fundamental theorem of calculus
(`TauCeti.HasWeakLineDerivOn.integral_eq_sub`) is applied from the last zero of `v` before `t`
(or from `s` if there is none).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.ode_core`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  1.2.7, p. 13.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti
open scoped ContDiff

/-- **One-dimensional subsolution estimate.** If `φ ∈ W^{1,1}(a, b)` (weak derivative `φ'`,
both integrable), `φ' − c φ ≤ f` almost everywhere with `c ≤ Λ`, `Λ ≥ 0`, and `f` integrable,
then the continuous representative `v` of `φ` satisfies
`v(t) ≤ e^{Λ(b−a)} (v(s)⁺ + ∫_a^b |f|)` for `a ≤ s ≤ t ≤ b`. -/
theorem ode_core {a b Λ : ℝ} (hab : a ≤ b) (hΛ : 0 ≤ Λ) {φ φ' c f : ℝ → ℝ}
    (hw : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ φ φ' 1)
    (hφ' : IntegrableOn φ' (Ioo a b)) (hφ : IntegrableOn φ (Ioo a b))
    (hcb : ∀ t ∈ Ioo a b, c t ≤ Λ)
    (hineq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), φ' t - c t * φ t ≤ f t)
    (hf : IntegrableOn f (Ioo a b)) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc a b) ∧ φ =ᵐ[volume.restrict (Ioo a b)] v ∧
      ∀ s t, a ≤ s → s ≤ t → t ≤ b →
        v t ≤ Real.exp (Λ * (b - a)) * (max (v s) 0 + ∫ τ in a..b, |f τ|) := by
  obtain ⟨v, hvc, hae⟩ := hw.exists_continuousOn_ae_eq hφ'
  refine ⟨v, hvc, hae, fun s t has hst htb => ?_⟩
  set ψ : ℝ → ℝ := fun τ => Real.exp (-Λ * (τ - a)) with hψ
  have hψc : ContDiff ℝ ∞ ψ :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hψd : ∀ τ, HasDerivAt ψ (-Λ * ψ τ) τ := fun τ => by
    have h := (((hasDerivAt_id τ).sub_const a).const_mul (-Λ)).exp
    simpa [hψ, mul_comm] using h
  have hψ0 : ∀ τ, 0 < ψ τ := fun τ => Real.exp_pos _
  have hψ1 : ∀ τ, a ≤ τ → ψ τ ≤ 1 := fun τ hτ => by
    rw [hψ, Real.exp_le_one_iff]; nlinarith
  -- the weak derivative of `w = ψ φ`
  set w' : ℝ → ℝ := fun τ => ψ τ * φ' τ + -Λ * ψ τ * φ τ with hw'
  have hww : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun τ => ψ τ * φ τ) w' 1 := by
    have h := hw.contDiff_smul hψc
    refine (h.congr_ae_deriv (Eventually.of_forall fun τ => ?_))
    simp only [smul_eq_mul, hw']
    rw [show fderiv ℝ ψ τ 1 = -Λ * ψ τ by rw [(hψd τ).hasFDerivAt.fderiv]; simp]
  have hbdd : ∀ᵐ τ ∂(volume.restrict (Ioo a b)), ‖ψ τ‖ ≤ 1 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ => by
      rw [Real.norm_eq_abs, abs_of_pos (hψ0 τ)]; exact hψ1 τ hτ.1.le
  have hψm : AEStronglyMeasurable ψ (volume.restrict (Ioo a b)) :=
    hψc.continuous.aestronglyMeasurable
  have hw'i : IntegrableOn w' (Ioo a b) := by
    refine (hφ'.bdd_mul hψm hbdd).add ?_
    have := hφ.bdd_mul (hψm.const_mul (-Λ)) (c := Λ) ((ae_restrict_mem measurableSet_Ioo).mono
      fun τ hτ => by
        rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hΛ, Real.norm_eq_abs,
          abs_of_pos (hψ0 τ)]
        exact mul_le_of_le_one_right hΛ (hψ1 τ hτ.1.le))
    simpa [mul_assoc] using this
  have hvw : (fun τ => ψ τ * φ τ) =ᵐ[volume.restrict (Ioo a b)] fun τ => ψ τ * v τ :=
    hae.mono fun τ h => by simp only [h]
  have hψvc : ContinuousOn (fun τ => ψ τ * v τ) (Icc a b) := hψc.continuous.continuousOn.mul hvc
  have hFTC : ∀ x y, x ∈ Icc a b → y ∈ Icc a b →
      ∫ r in x..y, w' r = ψ y * v y - ψ x * v x := fun x y hx hy =>
    hww.integral_eq_sub hw'i hψvc hvw hx hy
  set F : ℝ := ∫ τ in a..b, |f τ| with hF
  have hfi : IntervalIntegrable (fun τ => |f τ|) volume a b :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hf).abs
  have hF0 : 0 ≤ F := intervalIntegral.integral_nonneg hab fun τ _ => abs_nonneg _
  -- the key bound from a point after which `v > 0`
  have hkey : ∀ x, a ≤ x → x ≤ t → (∀ τ ∈ Ioc x t, 0 < v τ) →
      ψ t * v t - ψ x * v x ≤ F := by
    intro x hax hxt hpos
    have hxI : x ∈ Icc a b := ⟨hax, hxt.trans htb⟩
    have htI : t ∈ Icc a b := ⟨has.trans hst, htb⟩
    rw [← hFTC x t hxI htI]
    have hw'ii : IntervalIntegrable w' volume x t :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hw'i).mono_set
        (by rw [uIcc_of_le hxt, uIcc_of_le hab]; exact Icc_subset_Icc hax htb)
    have hfii : IntervalIntegrable (fun τ => |f τ|) volume x t :=
      hfi.mono_set (by rw [uIcc_of_le hxt, uIcc_of_le hab]; exact Icc_subset_Icc hax htb)
    calc ∫ r in x..t, w' r ≤ ∫ r in x..t, |f r| := by
          refine intervalIntegral.integral_mono_ae_restrict hxt hw'ii hfii ?_
          have hsub : Ioo x t ⊆ Ioo a b := Ioo_subset_Ioo hax htb
          have h1 := ae_restrict_of_ae_restrict_of_subset hsub hineq
          have h2 := ae_restrict_of_ae_restrict_of_subset hsub hae
          refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc ?_
          filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioo] with τ hτ1 hτ2 hτ
          have hvpos : 0 < φ τ := hτ2 ▸ hpos τ ⟨hτ.1, hτ.2.le⟩
          have hc := hcb τ (hsub hτ)
          have hψτ := hψ1 τ (hax.trans hτ.1.le)
          simp only [hw']
          have h3 : φ' τ - Λ * φ τ ≤ f τ := by nlinarith
          calc ψ τ * φ' τ + -Λ * ψ τ * φ τ = ψ τ * (φ' τ - Λ * φ τ) := by ring
            _ ≤ ψ τ * f τ := mul_le_mul_of_nonneg_left h3 (hψ0 τ).le
            _ ≤ ψ τ * |f τ| := mul_le_mul_of_nonneg_left (le_abs_self _) (hψ0 τ).le
            _ ≤ 1 * |f τ| := mul_le_mul_of_nonneg_right hψτ (abs_nonneg _)
            _ = |f τ| := one_mul _
      _ ≤ F := intervalIntegral.integral_mono_interval hax hxt htb
          (Eventually.of_forall fun τ => abs_nonneg _) hfi
  -- `1/ψ(t) ≤ e^{Λ(b−a)}`
  have hinv : 1 / ψ t ≤ Real.exp (Λ * (b - a)) := by
    rw [hψ, one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hE0 : 0 < Real.exp (Λ * (b - a)) := Real.exp_pos _
  have hfinal : ∀ y, ψ t * v t ≤ y → 0 ≤ y → v t ≤ Real.exp (Λ * (b - a)) * y := by
    intro y hy hy0
    have : v t ≤ y / ψ t := by rw [le_div_iff₀ (hψ0 t)]; linarith
    calc v t ≤ y / ψ t := this
      _ = 1 / ψ t * y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv hy0
  -- case distinction on the zeros of `v` in `[s, t]`
  set Z := {τ ∈ Icc s t | v τ ≤ 0} with hZ
  by_cases hZe : Z.Nonempty
  · have hZc : IsClosed Z := by
      have : Z = Icc s t ∩ v ⁻¹' Iic 0 := rfl
      exact ((hvc.mono (Icc_subset_Icc has htb)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Iic)
    have hZb : BddAbove Z := ⟨t, fun τ hτ => hτ.1.2⟩
    set s' := sSup Z with hs'
    have hs'Z : s' ∈ Z := hZc.csSup_mem hZe hZb
    have hpos : ∀ τ ∈ Ioc s' t, 0 < v τ := by
      intro τ hτ
      by_contra hneg
      have hτZ : τ ∈ Z := ⟨⟨hs'Z.1.1.trans hτ.1.le, hτ.2⟩, not_lt.mp hneg⟩
      exact absurd (le_csSup hZb hτZ) (not_le.mpr hτ.1)
    have h1 := hkey s' (has.trans hs'Z.1.1) hs'Z.1.2 hpos
    have h2 : ψ t * v t ≤ F := by nlinarith [hψ0 s', hs'Z.2]
    calc v t ≤ Real.exp (Λ * (b - a)) * F := hfinal F h2 hF0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [le_max_right (v s) 0]) hE0.le
  · have hpos : ∀ τ ∈ Ioc s t, 0 < v τ := fun τ hτ => by
      by_contra hneg
      exact hZe ⟨τ, ⟨hτ.1.le, hτ.2⟩, not_lt.mp hneg⟩
    have h1 := hkey s has hst hpos
    have hvs : ψ s * v s ≤ max (v s) 0 := by
      rcases le_total (v s) 0 with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos (hψ0 s).le h).trans (le_max_right _ _)
      · exact (mul_le_of_le_one_left h (hψ1 s has)).trans (le_max_left _ _)
    exact hfinal _ (by linarith) (by positivity)

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
