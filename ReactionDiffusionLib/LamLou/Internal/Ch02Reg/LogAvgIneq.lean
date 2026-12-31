/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.LogAvgW2

/-!
# The differential inequality for `w = exp ∫_0^1 log φ dt` (internal)

Lam–Lou, proof of Lemma 2.2.5 (p. 39): if `φ > 0` solves `φ_t − d Δφ − c φ = λ φ` almost
everywhere in `Ω × (0, 1)` and is `1`-periodic, then
`−d Δw − ĉ w ≥ λ w` almost everywhere in `Ω`, `ĉ(x) = ∫_0^1 c(x, t) dt` (`ae_ineq`).

Proof: `Δw / w = |∫ ∇φ/φ|² + ∫ (Δφ/φ − |∇φ/φ|²)`; dividing the equation by `φ` and integrating
in `t`, `∫ d Δφ / φ = ∫ φ_t / φ − ĉ − λ = −ĉ − λ` (`ae_integral_dt_log`); so
`−d Δw − ĉ w = w (λ + d (∫ |∇φ/φ|² − |∫ ∇φ/φ|²)) ≥ λ w` by Cauchy–Schwarz.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti TopologicalSpace
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- An interval integral over `[0, 1]` as a set integral over `(0, 1)`. -/
theorem intervalIntegral_eq_Ioo (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t in Ioo (0 : ℝ) 1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

namespace LogAvgHyp

variable {Ω : Set E} {O : Opens (E × ℝ)} {φ : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

theorem prod_eq (_h : LogAvgHyp Ω O φ Du uxx ut) :
    volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1) =
      (volume.restrict Ω).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- `φ_t / φ ∈ L¹(Ω × (0, 1))`. -/
theorem memLp_dt_log (h : LogAvgHyp Ω O φ Du uxx ut) :
    MemLp (fun X => ut X / φ X) 1 (volume.restrict (Ω ×ˢ Ioo 0 1)) := by
  have := h.finite_restrict
  obtain ⟨C, hC⟩ := h.isCompact_closure.exists_bound_of_continuousOn h.cont_inv
  have ht := h.memLp_t
  exact ht.of_le_mul (c := C) ((ht.aestronglyMeasurable.mul
    ((h.cont_inv.mono h.cyl_subset).aestronglyMeasurable h.measurableSet_cyl)).congr
      (ae_of_all _ fun X => (div_eq_mul_inv _ _).symm))
    (ae_restrict_of_forall_mem h.measurableSet_cyl fun X hX => by
      rw [div_eq_mul_inv, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC X (h.cyl_subset hX)) (norm_nonneg _))

/-- **The differential inequality** `−d Δw − ĉ w ≥ λ w` a.e. in `Ω`. -/
theorem ae_ineq (h : LogAvgHyp Ω O φ Du uxx ut) {d lam : ℝ} (hd : 0 ≤ d)
    {c : E × ℝ → ℝ} (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * φ X = lam * φ X) :
    ∀ᵐ x ∂(volume.restrict Ω), lam * wAvg φ x ≤
      -(∑ i, d * D2w φ Du uxx i i x) - (∫ t in (0 : ℝ)..1, c (x, t)) * wAvg φ x := by
  have hA := Measure.ae_ae_of_ae_prod (h.prod_eq ▸ heq)
  have hB : ∀ i, ∀ᵐ x ∂(volume.restrict Ω),
      Integrable (fun t => ddlog φ Du uxx i i (x, t)) (volume.restrict (Ioo 0 1)) := fun i =>
    (h.prod_eq ▸ memLp_one_iff_integrable.1
      (h.memLp_ddlog le_rfl ENNReal.one_ne_top i i)).prod_right_ae
  have hC : ∀ᵐ x ∂(volume.restrict Ω),
      Integrable (fun t => ut (x, t) / φ (x, t)) (volume.restrict (Ioo 0 1)) :=
    (h.prod_eq ▸ memLp_one_iff_integrable.1 h.memLp_dt_log).prod_right_ae
  have hD := (ae_restrict_iff' h.isOpen.measurableSet).2 h.ae_integral_dt_log
  filter_upwards [hA, ae_all_iff.2 hB, hC, hD, ae_restrict_mem h.isOpen.measurableSet] with
    x hxA hxB hxC hxD hxΩ
  have hD' := hxD
  rw [intervalIntegral_eq_Ioo] at hD'
  set w := wAvg φ x
  have hw : 0 < w := h.w_pos x
  have hIcc : ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ closure Ω ×ˢ Icc 0 1 :=
    fun t ht => ⟨subset_closure hxΩ, ht⟩
  have hcont : ∀ {f : E × ℝ → ℝ}, ContinuousOn f (closure Ω ×ˢ Icc 0 1) →
      ContinuousOn (fun t => f (x, t)) (Icc 0 1) :=
    fun hf => hf.comp (continuousOn_const.prodMk continuousOn_id) hIcc
  have hint : ∀ {f : E × ℝ → ℝ}, ContinuousOn f (closure Ω ×ˢ Icc 0 1) →
      IntegrableOn (fun t => f (x, t)) (Ioo 0 1) :=
    fun hf => ((hcont hf).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  -- the pointwise identity
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      d * ∑ i, ddlog φ Du uxx i i (x, t) =
        ut (x, t) / φ (x, t) - c (x, t) - lam - d * ∑ i, dlog φ Du i (x, t) ^ 2 := by
    filter_upwards [hxA, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have hφ : 0 < φ (x, t) := h.pos _ (hIcc t (Ioo_subset_Icc_self htI))
    have hφ0 := hφ.ne'
    have e : ∀ i, d * ddlog φ Du uxx i i (x, t) =
        d * uxx i i (x, t) / φ (x, t) - d * dlog φ Du i (x, t) ^ 2 := fun i => by
      simp only [ddlog, dlog]
      field_simp
      ring
    have hs : ∑ i, d * uxx i i (x, t) = ut (x, t) - c (x, t) * φ (x, t) - lam * φ (x, t) := by
      linarith
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib,
      ← Finset.sum_div, hs, Finset.mul_sum]
    field_simp
  -- integrate it
  have hInt : d * ∑ i, G2 φ Du uxx i i x =
      -(∫ t in (0 : ℝ)..1, c (x, t)) - lam - d * ∑ i, ∫ t in Ioo (0 : ℝ) 1,
        dlog φ Du i (x, t) ^ 2 := by
    have e1 : d * ∑ i, G2 φ Du uxx i i x =
        ∫ t in Ioo (0 : ℝ) 1, d * ∑ i, ddlog φ Du uxx i i (x, t) := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hxB i]
      simp only [G2, intervalIntegral_eq_Ioo]
    have hsqi : ∀ i ∈ Finset.univ, IntegrableOn (fun t => dlog φ Du i (x, t) ^ 2) (Ioo 0 1) :=
      fun i _ => hint ((h.cont_dlog i).pow 2)
    rw [e1, integral_congr_ae hpt, integral_sub, integral_sub, integral_sub, hD',
      integral_const_mul, integral_finsetSum _ hsqi, intervalIntegral_eq_Ioo]
    · simp
    · exact hxC
    · exact hint hcc
    · exact hxC.sub (hint hcc)
    · exact integrableOn_const (by simp [Real.volume_Ioo])
    · exact (hxC.sub (hint hcc)).sub (integrableOn_const (by simp [Real.volume_Ioo]))
    · exact (integrable_finsetSum _ hsqi).const_mul d
  -- Cauchy–Schwarz
  have hcs : ∑ i, G1 φ Du i x ^ 2 ≤ ∑ i, ∫ t in Ioo (0 : ℝ) 1, dlog φ Du i (x, t) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← intervalIntegral_eq_Ioo]
    exact sq_intervalIntegral_le ((hcont (h.cont_dlog i)).intervalIntegrable_of_Icc zero_le_one)
      ((hcont ((h.cont_dlog i).pow 2)).intervalIntegrable_of_Icc zero_le_one)
  have e2 : ∑ i, d * D2w φ Du uxx i i x =
      w * (d * ∑ i, G1 φ Du i x ^ 2) + w * (d * ∑ i, G2 φ Du uxx i i x) := by
    simp only [D2w, Dw, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2, hInt]
  nlinarith [mul_nonneg (mul_nonneg hw.le hd) (sub_nonneg.2 hcs)]

end LogAvgHyp

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
