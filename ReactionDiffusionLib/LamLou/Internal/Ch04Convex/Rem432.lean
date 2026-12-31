/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Convex.Smooth
public import ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.HasDeriv
import ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.SliceIdentity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Continuous

/-!
# The relative entropy for convex `G` without differentiability (Lam–Lou, Remark 4.3.2, internal)

`rem432`: for every convex `G : ℝ → ℝ` and every classical solution `u` of (4.23),
`I(t₂) − I(t₁) ≤ −∫_{t₁}^{t₂} ∫_Ω ψ φ G''(u/φ) a^{ij} ∂_i(u/φ) ∂_j(u/φ)`, `I(t) = ∫_Ω ψ φ G(u/φ)`,
where `G'' = (G'_+)'` (junk value `0` where `G'_+` is not differentiable).

Route: `G_n = smoothG (1/(n+1)) G` (`C²`, convex, `G_n'' = d2 ≥ 0`); the entropy identity
(`entropy_hasDerivAt`) and the fundamental theorem of calculus (the derivative `−J_n ≤ 0` of `I_n`
is integrable since it has a sign) give `I_n(t₁) − I_n(t₂) = ∫ J_n`; `I_n(t) → I(t)` by dominated
convergence; Fatou's lemma in `x` and in `t`, with `liminf G_n''(s) ≥ G''(s)` at every `s`
(`tendsto_d2` where `G'_+` is differentiable, `G'' = 0 ≤ G_n''` elsewhere).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Convex

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

section

variable {β : ℝ} {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
  {c p0 φ ψ : E × ℝ → ℝ} {H : ℝ → ℝ} {t₀ : ℝ} {u₀ : E → ℝ} {u : E × ℝ → ℝ}

/-- Ellipticity: the quadratic form is nonnegative in `Ω`. -/
theorem quad_nonneg (hA : IsCoeffX β Ω a b c p0) {x : E} (hx : x ∈ Ω) (t : ℝ) (f : E → ℝ) :
    0 ≤ ∑ i, ∑ j, a (x, t) i j * fderiv ℝ f x (EuclideanSpace.single i 1) *
      fderiv ℝ f x (EuclideanSpace.single j 1) := by
  obtain ⟨Λ, hΛ, hell⟩ := hA.2.2.2.2.2.2
  set ξ : E := WithLp.toLp 2 (fun i => fderiv ℝ f x (EuclideanSpace.single i 1))
  have hξ : ∀ i, ξ i = fderiv ℝ f x (EuclideanSpace.single i 1) := fun i =>
    PiLp.toLp_apply _ _ _ _
  have hq := (hell (x, t) ⟨hx, mem_univ _⟩ ξ).1
  simp only [hξ] at hq
  have hΛ0 : 0 < Λ := by linarith
  exact le_trans (by positivity) hq

/-- The weighted quadratic form `ψ φ g(u/φ) a^{ij} ∂_i(u/φ) ∂_j(u/φ)` is integrable on `Ω` for
continuous `g`. -/
theorem integrableOn_weighted (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) {g : ℝ → ℝ} (hg : Continuous g)
    {t : ℝ} (ht : t₀ < t) :
    IntegrableOn (fun x => ψ (x, t) * φ (x, t) * g (u (x, t) / φ (x, t)) *
      ∑ i, ∑ j, a (x, t) i j *
        fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
        fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1)) Ω := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  obtain ⟨ha1, -⟩ := hA
  obtain ⟨hφC21, -, -, ⟨Dφ, hDφc, hDφ, -⟩, hφpos, -⟩ := h418
  obtain ⟨hψC21, -⟩ := h419
  obtain ⟨huC21, -, ⟨Du, hDuc, hDu, -⟩, -⟩ := hu
  have htu : t ∈ Ioi t₀ := ht
  have hφsc := continuousOn_slice hφC21.2.1 (mem_univ t)
  have hψsc := continuousOn_slice hψC21.2.1 (mem_univ t)
  have husc := continuousOn_slice huC21.2.1 htu
  have hφne : ∀ y ∈ closure Ω, φ (y, t) ≠ 0 := fun y hy =>
    (hφpos (y, t) ⟨hy, mem_univ _⟩).ne'
  set w : E → ℝ := fun y => u (y, t) / φ (y, t) with hw
  have hwc : ContinuousOn w (closure Ω) := husc.div hφsc hφne
  have hDusc := continuousOn_slice hDuc htu
  have hDφsc := continuousOn_slice hDφc (mem_univ t)
  set wvf : Fin N → E → ℝ := fun i y =>
    (Du (y, t) (EuclideanSpace.single i 1) - w y * Dφ (y, t) (EuclideanSpace.single i 1)) /
      φ (y, t) with hwvf
  have hwvc : ∀ i, ContinuousOn (wvf i) (closure Ω) := fun i =>
    ((hDusc.clm_apply continuousOn_const).sub (hwc.mul (hDφsc.clm_apply continuousOn_const))).div
      hφsc hφne
  have hwveq : ∀ x ∈ Ω, ∀ i, fderiv ℝ w x (EuclideanSpace.single i 1) = wvf i x := by
    intro x hx i
    have hux : HasFDerivAt (fun y => u (y, t)) (Du (x, t)) x := hDu (x, t) ⟨hx, htu⟩
    have hφx : HasFDerivAt (fun y => φ (y, t)) (Dφ (x, t)) x := hDφ (x, t) ⟨hx, mem_univ _⟩
    have hne := hφne x (subset_closure hx)
    have hwd : DifferentiableAt ℝ w x := by
      have := DifferentiableAt.mul hux.differentiableAt
        (DifferentiableAt.inv hφx.differentiableAt hne)
      rw [show w = (fun y => u (y, t)) * (fun y => φ (y, t))⁻¹ from
        funext fun y => by simp [hw, div_eq_mul_inv]]
      exact this
    have hd := hwd.hasFDerivAt.mul hφx
    have hev : (fun y => u (y, t)) =ᶠ[𝓝 x] fun y => w y * φ (y, t) := by
      filter_upwards [hΩo.mem_nhds hx] with y hy
      exact (div_mul_cancel₀ _ (hφne y (subset_closure hy))).symm
    have hm := (hd.congr_of_eventuallyEq hev).fderiv
    rw [hux.fderiv] at hm
    have h2 := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hm
    simp only [add_apply, smul_apply, smul_eq_mul] at h2
    simp only [hwvf]
    field_simp
    linarith
  set qf : E → ℝ := fun y => ψ (y, t) * φ (y, t) * g (w y) *
    ∑ i, ∑ j, a (y, t) i j * wvf i y * wvf j y with hqf
  have haS : ∀ i j, ContinuousOn (fun y => a (y, t) i j) (closure Ω) := fun i j =>
    continuousOn_slice (ha1 i j).1 (mem_univ t)
  have hqfc : ContinuousOn qf (closure Ω) :=
    ((hψsc.mul hφsc).mul (hg.comp_continuousOn hwc)).mul
      (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ((haS i j).mul (hwvc i)).mul (hwvc j))
  refine (integrableOn_of_continuousOn_closure hΩb hqfc).congr_fun (fun x hx => ?_)
    hΩo.measurableSet
  simp only [hqf]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hwveq x hx i, hwveq x hx j]

/-- **Remark 4.3.2** (internal form): the entropy inequality for convex `G`. -/
theorem rem432 (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) {G : ℝ → ℝ} (hGconv : ConvexOn ℝ univ G)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) :
    ∀ t₁ t₂ : ℝ, t₀ < t₁ → t₁ ≤ t₂ →
      (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s))) t₂ -
          (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s))) t₁ ≤
        -∫ t in t₁..t₂, ∫ x in Ω, ψ (x, t) * φ (x, t) *
          deriv (fun s => derivWithin G (Set.Ioi s) s) (u (x, t) / φ (x, t)) *
        ∑ i, ∑ j, a (x, t) i j *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1) := by
  intro t₁ t₂ ht₁ ht₁₂
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hGc : Continuous G := continuousOn_univ.1 (ConvexOn.continuousOn isOpen_univ hGconv)
  have hφpos := h418.2.2.2.2.1
  have hψpos := h419.2.2.2.2
  set f : ℝ → ℝ := fun s => derivWithin G (Ioi s) s with hf
  have hmono : Monotone f := by
    have := hGconv.monotoneOn_rightDeriv
    rw [interior_univ] at this
    exact fun x y hxy => this (mem_univ x) (mem_univ y) hxy
  have hG2 : ∀ s, 0 ≤ deriv f s := fun s => hmono.deriv_nonneg
  set hn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hhn
  have hnpos : ∀ n, 0 < hn n := fun n => by positivity
  have hnle : ∀ n, hn n ≤ 1 := fun n => by
    rw [hhn]
    simp only
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hntend : Tendsto hn atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hnpos⟩
  set Gn : ℕ → ℝ → ℝ := fun n => smoothG (hn n) G with hGn
  have hGnC : ∀ n, ContDiff ℝ 2 (Gn n) := fun n => contDiff_smoothG hGc _
  have hGn2 : ∀ n, deriv (deriv (Gn n)) = d2 (hn n) G := fun n =>
    funext (deriv_deriv_smoothG hGc (hnpos n).ne')
  have hd2c : ∀ n, Continuous (d2 (hn n) G) := fun n => continuous_d2 hGc _
  -- the entropies and their derivatives
  set I : (ℝ → ℝ) → ℝ → ℝ := fun g s => ∫ x in Ω, ψ (x, s) * φ (x, s) * g (u (x, s) / φ (x, s))
    with hI
  set J : (ℝ → ℝ) → ℝ → ℝ := fun g t => ∫ x in Ω, ψ (x, t) * φ (x, t) *
    g (u (x, t) / φ (x, t)) * ∑ i, ∑ j, a (x, t) i j *
      fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
      fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1) with hJ
  have hderN : ∀ n, ∀ t, t₀ < t → HasDerivAt (I (Gn n)) (-J (deriv (deriv (Gn n))) t) t :=
    fun n t ht => entropy_hasDerivAt hΩ hA h418 h419 hu (hGnC n) ht
  have hinteg0 : ∀ (g : ℝ → ℝ), (∀ s, 0 ≤ g s) → ∀ t, ∀ x ∈ Ω, 0 ≤ ψ (x, t) * φ (x, t) *
      g (u (x, t) / φ (x, t)) * ∑ i, ∑ j, a (x, t) i j *
        fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
        fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1) :=
    fun g hg t x hx => by
      have h1 := hψpos (x, t) ⟨subset_closure hx, mem_univ _⟩
      have h2 := hφpos (x, t) ⟨subset_closure hx, mem_univ _⟩
      exact mul_nonneg (mul_nonneg (mul_nonneg h1.le h2.le) (hg _)) (quad_nonneg hA hx t _)
  have hJn0 : ∀ n, ∀ t, 0 ≤ J (deriv (deriv (Gn n))) t := fun n t =>
    setIntegral_nonneg hΩo.measurableSet (hinteg0 _ (fun s => by
      rw [hGn2 n]; exact d2_nonneg hGconv _ _) t)
  -- the fundamental theorem of calculus for each `n`
  have hFTC : ∀ n, IntegrableOn (J (deriv (deriv (Gn n)))) (Ioc t₁ t₂) ∧
      ∫ t in t₁..t₂, J (deriv (deriv (Gn n))) t = I (Gn n) t₁ - I (Gn n) t₂ := fun n => by
    have hd : ∀ t ∈ Icc t₁ t₂, HasDerivAt (fun s => -I (Gn n) s)
        (J (deriv (deriv (Gn n))) t) t := fun t ht => by
      have := (hderN n t (by linarith [ht.1])).neg
      rwa [neg_neg] at this
    have hcont : ContinuousOn (fun s => -I (Gn n) s) (Icc t₁ t₂) := fun t ht =>
      (hd t ht).continuousAt.continuousWithinAt
    have hint : IntegrableOn (J (deriv (deriv (Gn n)))) (Ioc t₁ t₂) :=
      intervalIntegral.integrableOn_deriv_of_nonneg hcont
        (fun t ht => hd t (Ioo_subset_Icc_self ht)) (fun t _ => hJn0 n t)
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂ hcont
      (fun t ht => hd t (Ioo_subset_Icc_self ht))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁₂).2 hint)]
    ring
  -- `I_n(t) → I(t)`
  have hIlim : ∀ t, t₀ < t → Tendsto (fun n => I (Gn n) t) atTop (𝓝 (I G t)) := by
    intro t ht
    have hφs := continuousOn_slice h418.1.2.1 (mem_univ t)
    have hψs := continuousOn_slice h419.1.2.1 (mem_univ t)
    have hus := continuousOn_slice hu.1.2.1 (show t ∈ Ioi t₀ from ht)
    have hwc : ContinuousOn (fun x => u (x, t) / φ (x, t)) (closure Ω) :=
      hus.div hφs fun y hy => (hφpos (y, t) ⟨hy, mem_univ _⟩).ne'
    obtain ⟨R, hR⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hwc
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R - 1) (b := R + 1)).exists_bound_of_continuousOn
      hGc.continuousOn
    obtain ⟨P, hP⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn (hψs.mul hφs)
    refine tendsto_integral_of_dominated_convergence (fun _ => |P| * |B|) (fun n => ?_)
      (integrable_const _) (fun n => ?_) ?_
    · exact (((hψs.mul hφs).mul ((hGnC n).continuous.comp_continuousOn hwc)).mono
        subset_closure).aestronglyMeasurable hΩo.measurableSet
    · rw [ae_restrict_iff' hΩo.measurableSet]
      refine Eventually.of_forall fun x hx => ?_
      have hPx := hP x (subset_closure hx)
      have hRx := hR x (subset_closure hx)
      rw [Real.norm_eq_abs] at hPx hRx
      have hGx : |Gn n (u (x, t) / φ (x, t))| ≤ |B| := by
        refine abs_smoothG_le hGc (hnpos n) fun z hz => ?_
        have hz' : z ∈ Icc (-R - 1) (R + 1) := by
          have := abs_le.1 hRx
          have := hnle n
          constructor <;> linarith [hz.1, hz.2]
        exact (Real.norm_eq_abs _ ▸ hB z hz').trans (le_abs_self _)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hPx.trans (le_abs_self _)) hGx (abs_nonneg _) (abs_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      exact ((tendsto_smoothG hGc _).comp hntend).const_mul _
  have hLlim : Tendsto (fun n => ∫ t in t₁..t₂, J (deriv (deriv (Gn n))) t) atTop
      (𝓝 (I G t₁ - I G t₂)) := by
    have e : (fun n => ∫ t in t₁..t₂, J (deriv (deriv (Gn n))) t) =
        fun n => I (Gn n) t₁ - I (Gn n) t₂ := funext fun n => (hFTC n).2
    rw [e]
    exact (hIlim t₁ ht₁).sub (hIlim t₂ (by linarith))
  have hL0 : 0 ≤ I G t₁ - I G t₂ := ge_of_tendsto' hLlim fun n =>
    intervalIntegral.integral_nonneg ht₁₂ fun t _ => hJn0 n t
  -- Fatou
  change I G t₂ - I G t₁ ≤ -∫ t in t₁..t₂, J (deriv f) t
  suffices hJ : ∫ t in t₁..t₂, J (deriv f) t ≤ I G t₁ - I G t₂ by linarith
  rw [intervalIntegral.integral_of_le ht₁₂]
  by_cases hJint : IntegrableOn (J (deriv f)) (Ioc t₁ t₂)
  swap
  · rw [integral_undef hJint]; exact hL0
  have hJ0 : ∀ t, 0 ≤ J (deriv f) t := fun t =>
    setIntegral_nonneg hΩo.measurableSet (hinteg0 _ hG2 t)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hJ0) hJint.aestronglyMeasurable]
  -- Fatou in `x`
  have hpt : ∀ t ∈ Ioc t₁ t₂, ENNReal.ofReal (J (deriv f) t) ≤
      liminf (fun n => ENNReal.ofReal (J (deriv (deriv (Gn n))) t)) atTop := by
    intro t ht
    have ht0 : t₀ < t := by linarith [ht.1]
    by_cases hF : IntegrableOn (fun x => ψ (x, t) * φ (x, t) * deriv f (u (x, t) / φ (x, t)) *
        ∑ i, ∑ j, a (x, t) i j *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1)) Ω
    swap
    · have h0 : J (deriv f) t = 0 := integral_undef hF
      rw [h0, ENNReal.ofReal_zero]
      exact bot_le
    have hFn : ∀ n, IntegrableOn (fun x => ψ (x, t) * φ (x, t) *
        deriv (deriv (Gn n)) (u (x, t) / φ (x, t)) * ∑ i, ∑ j, a (x, t) i j *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1)) Ω := fun n => by
      rw [hGn2 n]
      exact integrableOn_weighted hΩ hA h418 h419 hu (hd2c n) ht0
    have hae0 : ∀ (g : ℝ → ℝ), (∀ s, 0 ≤ g s) → 0 ≤ᵐ[volume.restrict Ω] fun x =>
        ψ (x, t) * φ (x, t) * g (u (x, t) / φ (x, t)) * ∑ i, ∑ j, a (x, t) i j *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1) := fun g hg => by
      rw [EventuallyLE, ae_restrict_iff' hΩo.measurableSet]
      exact Eventually.of_forall fun x hx => hinteg0 g hg t x hx
    have hd2n : ∀ n s, 0 ≤ deriv (deriv (Gn n)) s := fun n s => by
      rw [hGn2 n]; exact d2_nonneg hGconv _ _
    simp only [hJ]
    rw [ofReal_integral_eq_lintegral_ofReal hF (hae0 _ hG2)]
    calc ∫⁻ x in Ω, ENNReal.ofReal (ψ (x, t) * φ (x, t) * deriv f (u (x, t) / φ (x, t)) *
          ∑ i, ∑ j, a (x, t) i j *
            fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
            fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1))
        ≤ ∫⁻ x in Ω, liminf (fun n => ENNReal.ofReal (ψ (x, t) * φ (x, t) *
            deriv (deriv (Gn n)) (u (x, t) / φ (x, t)) * ∑ i, ∑ j, a (x, t) i j *
              fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
              fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1))) atTop := by
          refine lintegral_mono_ae ((ae_restrict_iff' hΩo.measurableSet).2
            (Eventually.of_forall fun x hx => ?_))
          set s := u (x, t) / φ (x, t)
          set q := ∑ i, ∑ j, a (x, t) i j *
            fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
            fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1)
          by_cases hdiff : DifferentiableAt ℝ f s
          · have htend := (tendsto_d2 hGconv hGc hdiff.hasDerivAt).comp hntend
            have h2 : Tendsto (fun n => ENNReal.ofReal (ψ (x, t) * φ (x, t) *
                deriv (deriv (Gn n)) s * q)) atTop
                (𝓝 (ENNReal.ofReal (ψ (x, t) * φ (x, t) * deriv f s * q))) := by
              simp only [hGn2]
              exact ENNReal.tendsto_ofReal ((htend.const_mul _).mul_const _)
            rw [h2.liminf_eq]
          · rw [deriv_zero_of_not_differentiableAt hdiff, mul_zero, zero_mul,
              ENNReal.ofReal_zero]
            exact bot_le
      _ ≤ liminf (fun n => ∫⁻ x in Ω, ENNReal.ofReal (ψ (x, t) * φ (x, t) *
            deriv (deriv (Gn n)) (u (x, t) / φ (x, t)) * ∑ i, ∑ j, a (x, t) i j *
              fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
              fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1))) atTop :=
          lintegral_liminf_le' fun n => (hFn n).aemeasurable.ennreal_ofReal
      _ = liminf (fun n => ENNReal.ofReal (J (deriv (deriv (Gn n))) t)) atTop := by
          congr 1
          funext n
          rw [ofReal_integral_eq_lintegral_ofReal (hFn n) (hae0 _ (hd2n n))]
  -- Fatou in `t`
  have hlint : ∫⁻ t in Ioc t₁ t₂, ENNReal.ofReal (J (deriv f) t) ≤
      ENNReal.ofReal (I G t₁ - I G t₂) := by
    calc ∫⁻ t in Ioc t₁ t₂, ENNReal.ofReal (J (deriv f) t)
        ≤ ∫⁻ t in Ioc t₁ t₂, liminf (fun n => ENNReal.ofReal (J (deriv (deriv (Gn n))) t))
            atTop :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hpt))
      _ ≤ liminf (fun n => ∫⁻ t in Ioc t₁ t₂, ENNReal.ofReal (J (deriv (deriv (Gn n))) t))
            atTop :=
          lintegral_liminf_le' fun n => (hFTC n).1.aemeasurable.ennreal_ofReal
      _ = liminf (fun n => ENNReal.ofReal (∫ t in t₁..t₂, J (deriv (deriv (Gn n))) t)) atTop := by
          congr 1
          funext n
          rw [intervalIntegral.integral_of_le ht₁₂,
            ofReal_integral_eq_lintegral_ofReal (hFTC n).1
              (Eventually.of_forall fun t => hJn0 n t)]
      _ = ENNReal.ofReal (I G t₁ - I G t₂) := (ENNReal.tendsto_ofReal hLlim).liminf_eq
  calc (∫⁻ t in Ioc t₁ t₂, ENNReal.ofReal (J (deriv f) t)).toReal
      ≤ (ENNReal.ofReal (I G t₁ - I G t₂)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    _ = I G t₁ - I G t₂ := ENNReal.toReal_ofReal hL0

end

end ReactionDiffusionLib.LamLou.Internal.Ch04Convex

end
