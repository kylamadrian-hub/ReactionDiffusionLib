/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Large.TimeEst
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Est
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux

/-!
# Bounds on the spatial average for large diffusion (internal)

Lam–Lou, Remark 2.2.12 (p. 45). Let `u > 0` be a
periodic Neumann solution (`PerData`) of `u_t − d Δu − c u = ℓ u` with `|c|, |ℓ| ≤ M`, and
`a(t) = ⨍_Ω u(·, t)` (`savg`). Then:

* `abs_sder_le`: `|a'(t)| ≤ 2 M a(t)` (positivity of `u`);
* `savg_le_exp_mul`: `a(t) ≤ e^{2M} a(s)` for `s, t ∈ [0, 1]` (for every `d`);
* `integral_sq_le_savg`: `∫∫ u² ≤ 4 e^{4M} a(t)² |Ω × (0, 1)|` once `d² ≥ 16 M² C_P²`
  (from `Energy.dev_bound`).

With the weight `w = a/b` of `Assembly`, no variation-of-constants estimate of `a` and no limit
`λ → λ∞` are needed.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.le_exp_mul_of_abs_deriv_le`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.abs_sder_le`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.savg_le_exp_mul`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.integral_sq_le_savg`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Large

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- **A Grönwall-type ratio bound**: if `g > 0` on `[0, 1]` and `|g'| ≤ K g` on `(0, 1)`, then
`g(t) ≤ e^K g(s)` for `s, t ∈ [0, 1]`. -/
theorem le_exp_mul_of_abs_deriv_le {g g' : ℝ → ℝ} {K : ℝ} (hgc : ContinuousOn g (Icc 0 1))
    (hgpos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < g r) (hg : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' r) r)
    (hK : ∀ r ∈ Ioo (0 : ℝ) 1, |g' r| ≤ K * g r) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : g t ≤ Real.exp K * g s := by
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hK0 : 0 ≤ K := by
    have h1 := (abs_nonneg _).trans (hK _ hh)
    have h2 := hgpos (1 / 2) (Ioo_subset_Icc_self hh)
    exact nonneg_of_mul_nonneg_left h1 h2
  have key : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t →
      |Real.log (g t) - Real.log (g s)| ≤ K := by
    intro s t hs ht hst
    rcases hst.eq_or_lt with h | h
    · rw [h, sub_self, abs_zero]; exact hK0
    have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.1 ht.2
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r => Real.log (g r))
      (fun r => g' r / g r) h ((hgc.mono hsub).log fun r hr => (hgpos r (hsub hr)).ne')
      fun r hr => (hg r ⟨lt_of_le_of_lt hs.1 hr.1, lt_of_lt_of_le hr.2 ht.2⟩).log
        (hgpos r (hsub (Ioo_subset_Icc_self hr))).ne'
    have hξ' : ξ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hs.1 hξ.1, lt_of_lt_of_le hξ.2 ht.2⟩
    have hgξ := hgpos ξ (Ioo_subset_Icc_self hξ')
    have hb : |g' ξ / g ξ| ≤ K := by
      rw [abs_div, abs_of_pos hgξ, div_le_iff₀ hgξ]; exact hK ξ hξ'
    have hts : 0 < t - s := by linarith
    have e : Real.log (g t) - Real.log (g s) = g' ξ / g ξ * (t - s) := by
      rw [hξeq]; field_simp
    rw [e, abs_mul, abs_of_pos hts]
    calc _ ≤ K * (t - s) := mul_le_mul_of_nonneg_right hb hts.le
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) hK0
      _ = K := mul_one K
  have hlog : Real.log (g t) ≤ Real.log (g s) + K := by
    rcases le_total s t with h | h
    · have := key s t hs ht h; rw [abs_le] at this; linarith
    · have := key t s ht hs h; rw [abs_le] at this; linarith
  calc g t = Real.exp (Real.log (g t)) := (Real.exp_log (hgpos t ht)).symm
    _ ≤ Real.exp (Real.log (g s) + K) := Real.exp_le_exp.2 hlog
    _ = Real.exp K * g s := by rw [Real.exp_add, Real.exp_log (hgpos s hs), mul_comm]

/-- A positive function continuous on `Ω̄ × [0, 1]` has a positive lower bound there. -/
theorem exists_pos_le {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {f : E × ℝ → ℝ}
    (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 1))
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < f X) :
    ∃ m : ℝ, 0 < m ∧ ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, m ≤ f X := by
  have hK : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) :=
    hΩ.isBounded.isCompact_closure.prod isCompact_Icc
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hne : (closure Ω ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(x₀, 0), subset_closure hx₀, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨X₀, hX₀, hmin⟩ := hK.exists_isMinOn hne hf
  exact ⟨f X₀, hpos X₀ hX₀, fun X hX => hmin hX⟩

/-- A lower bound on a slice passes to the spatial average. -/
theorem le_savg {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {f : E × ℝ → ℝ}
    (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 1)) {m t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hm : ∀ x ∈ closure Ω, m ≤ f (x, t)) : m ≤ savg Ω f t := by
  have hV0 : 0 < volume.real Ω :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm (volume_real_ne_zero hΩ))
  have hfin : volume Ω ≠ ∞ := hΩ.isBounded.measure_lt_top.ne
  have hi : IntegrableOn (fun x => f (x, t)) Ω :=
    ParamDependence.integrableOn_of_continuousOn_closure hΩ.isBounded
      (hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, ht⟩)
  rw [savg_eq, le_div_iff₀ hV0]
  have h1 : ∫ x in Ω, m ≤ ∫ x in Ω, f (x, t) :=
    setIntegral_mono_on (integrableOn_const hfin) hi hΩ.isOpen.measurableSet fun x hx =>
      hm x (subset_closure hx)
  rw [setIntegral_const, smul_eq_mul] at h1
  linarith

variable {Ω : Set E} {O : Opens (E × ℝ)} {u : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

/-- The spatial average of a positive `PerData` function is positive on `[0, 1]`. -/
theorem savg_pos (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < savg Ω u t := by
  obtain ⟨m, hm0, hm⟩ := exists_pos_le hΩ hu.cont hpos
  exact lt_of_lt_of_le hm0 (le_savg hΩ hu.cont ht fun x hx => hm (x, t) ⟨hx, ht⟩)

/-- **`|a'(t)| ≤ 2 M a(t)`** for `|c|, |ℓ| ≤ M` and `u > 0`. -/
theorem abs_sder_le (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {M : ℝ}
    (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) {ℓ : ℝ} (hℓ : |ℓ| ≤ M) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : |sder Ω c ℓ u t| ≤ 2 * M * savg Ω u t := by
  have hV0 : 0 < volume.real Ω :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm (volume_real_ne_zero hΩ))
  have hsl : ∀ {f : E × ℝ → ℝ}, ContinuousOn f (closure Ω ×ˢ Icc 0 1) →
      IntegrableOn (fun x => f (x, t)) Ω := fun hf =>
    ParamDependence.integrableOn_of_continuousOn_closure hu.bdd
      (hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, ht⟩)
  have h1 : |∫ x in Ω, (c (x, t) + ℓ) * u (x, t)| ≤ ∫ x in Ω, 2 * M * u (x, t) := by
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
      (hsl ((hcc.add continuousOn_const).mul hu.cont)).abs
      (hsl (continuousOn_const.mul hu.cont)) hu.isOpen.measurableSet fun x hx => ?_)
    have hX : (x, t) ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 := ⟨subset_closure hx, ht⟩
    rw [abs_mul, abs_of_pos (hpos _ hX)]
    have : |c (x, t) + ℓ| ≤ 2 * M := (abs_add_le _ _).trans (by linarith [hM _ hX])
    exact mul_le_mul_of_nonneg_right this (hpos _ hX).le
  rw [integral_const_mul] at h1
  rw [sder, savg_eq, abs_div, abs_of_pos hV0, mul_div_assoc']
  exact div_le_div_of_nonneg_right h1 hV0.le

/-- **`a(t) ≤ e^{2M} a(s)`** for `s, t ∈ [0, 1]` (every `d`). -/
theorem savg_le_exp_mul (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * u X = ℓ * u X) {M : ℝ}
    (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) (hℓ : |ℓ| ≤ M) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    savg Ω u t ≤ Real.exp (2 * M) * savg Ω u s :=
  le_exp_mul_of_abs_deriv_le (continuousOn_savg hu.isOpen hu.bdd hu.cont)
    (fun _ hr => savg_pos hΩ hu hpos hr) (savg_hasDerivAt hΩ hu hpos hcc heq)
    (fun _ hr => abs_sder_le hΩ hu hpos hcc hM hℓ (Ioo_subset_Icc_self hr)) hs ht

/-- **`∫∫ u² ≤ 4 e^{4M} a(t)² |Ω × (0, 1)|`** once `d² ≥ 16 M² C_P²` (`d > 0`). -/
theorem integral_sq_le_savg (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * u X = ℓ * u X) {M : ℝ}
    (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) (hℓ : |ℓ| ≤ M) {CP : ℝ} (hCP0 : 0 ≤ CP)
    (hCP : ∀ (f : E → ℝ) (Df : E → E →L[ℝ] ℝ), ContinuousOn f (closure Ω) →
      ContinuousOn Df (closure Ω) → (∀ x ∈ Ω, HasFDerivAt f (Df x) x) →
      ∫ x in Ω, (f x - ⨍ y in Ω, f y) ^ 2 ≤
        CP * ∫ x in Ω, ∑ i, (Df x (EuclideanSpace.single i 1)) ^ 2)
    (hd : 0 < d) (hdM : 16 * M ^ 2 * CP ^ 2 ≤ d ^ 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, u X ^ 2 ≤
      4 * Real.exp (4 * M) * savg Ω u t ^ 2 * volume.real (Ω ×ˢ Ioo (0 : ℝ) 1) := by
  have hΩb := hu.bdd
  have hcyl : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hu.measurableSet
  have hfin : volume (Ω ×ˢ Ioo (0 : ℝ) 1) ≠ ∞ :=
    (hΩb.prod (Metric.isBounded_Ioo (0 : ℝ) 1)).measure_lt_top.ne
  set S := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, u X ^ 2 with hS
  set P := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (u X - savg Ω u X.2) ^ 2 with hP
  set A := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, savg Ω u X.2 ^ 2 with hA
  set K := Real.exp (2 * M) * savg Ω u t with hK
  have hdev := dev_bound hΩ hu hpos hcc heq hM hℓ hCP0 hCP
  have hS0 : 0 ≤ S := setIntegral_nonneg hcyl fun X _ => sq_nonneg _
  have hd2 : 0 < d ^ 2 := by positivity
  have hP4 : 4 * P ≤ S := by
    have h1 : d ^ 2 * (4 * P) ≤ d ^ 2 * S := by
      have h2 : 16 * M ^ 2 * CP ^ 2 * S ≤ d ^ 2 * S := mul_le_mul_of_nonneg_right hdM hS0
      nlinarith
    exact le_of_mul_le_mul_left h1 hd2
  have hac := continuousOn_savg' hu
  have hdc := continuousOn_dev hu.isOpen hΩb hu.cont
  have i1 : IntegrableOn (fun X => (u X - savg Ω u X.2) ^ 2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (hdc.pow 2)
  have i2 : IntegrableOn (fun X => savg Ω u X.2 ^ 2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (hac.pow 2)
  have i3 : IntegrableOn (fun X => u X ^ 2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (hu.cont.pow 2)
  have hSPA : S ≤ 2 * P + 2 * A := by
    rw [hS, hP, hA, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine setIntegral_mono_on i3 ((i1.const_mul 2).add (i2.const_mul 2)) hcyl fun X _ => ?_
    nlinarith [sq_nonneg (u X - 2 * savg Ω u X.2)]
  have hAK : A ≤ K ^ 2 * volume.real (Ω ×ˢ Ioo (0 : ℝ) 1) := by
    have h1 : A ≤ ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, K ^ 2 :=
      setIntegral_mono_on i2 (integrableOn_const hfin) hcyl fun X hX => by
          have hX2 : X.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hX.2
          have h0 := savg_pos hΩ hu hpos hX2
          have h1 := savg_le_exp_mul hΩ hu hpos hcc heq hM hℓ ht hX2
          exact pow_le_pow_left₀ h0.le h1 2
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1
  have hK2 : K ^ 2 = Real.exp (4 * M) * savg Ω u t ^ 2 := by
    rw [hK, mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
  rw [hK2] at hAK
  nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
