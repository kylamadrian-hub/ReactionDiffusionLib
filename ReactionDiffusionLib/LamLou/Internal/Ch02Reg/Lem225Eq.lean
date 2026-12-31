/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225Le
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.TimeConst
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux

/-!
# Lam–Lou, Lemma 2.2.5, equality case: the vanishing defect (internal)

Lam–Lou, proof of Lemma 2.2.5 (p. 39). The defect of `w = exp ∫_0^1 log φ dt` is
`E = w d ∑ᵢ (∫_0^1 (Dᵢφ/φ)² − (∫_0^1 Dᵢφ/φ)²)` almost everywhere (`LogAvgHyp.defect_eq`), the
Cauchy–Schwarz defect. If `E = 0` almost everywhere, equality holds in Cauchy–Schwarz, so
`Dᵢφ/φ (x, t) = G1ᵢ(x)` does not depend on `t` (`LogAvgHyp.dlog_eq_of_defect`), at every
`x ∈ Ω`, `t ∈ (0, 1)` by continuity. Then the second spatial weak derivatives of `log φ` are those
of the time-independent `∫_0^1 log φ dt`, and the equation divided by `φ` gives
`φ_t / φ = c − ĉ` almost everywhere in `Ω × (0, 1)` (`LogAvgHyp.ae_dt_log_eq`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti TopologicalSpace
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

namespace LogAvgHyp

variable {Ω : Set E} {O : Opens (E × ℝ)} {φ : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

/-- **The time-integrated equation**: for a.e. `x ∈ Ω`,
`d ∑ᵢ G2ᵢᵢ(x) = −ĉ(x) − λ − d ∑ᵢ ∫_0^1 (Dᵢφ/φ)²`. -/
theorem ae_integrated (h : LogAvgHyp Ω O φ Du uxx ut) {d lam : ℝ}
    {c : E × ℝ → ℝ} (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * φ X = lam * φ X) :
    ∀ᵐ x ∂(volume.restrict Ω), x ∈ Ω ∧ d * ∑ i, G2 φ Du uxx i i x =
      -(∫ t in (0 : ℝ)..1, c (x, t)) - lam - d * ∑ i, ∫ t in Ioo (0 : ℝ) 1,
        dlog φ Du i (x, t) ^ 2 := by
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
  refine ⟨hxΩ, ?_⟩
  have hD' := hxD
  rw [intervalIntegral_eq_Ioo] at hD'
  have hIcc : ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ closure Ω ×ˢ Icc 0 1 :=
    fun t ht => ⟨subset_closure hxΩ, ht⟩
  have hint : ∀ {f : E × ℝ → ℝ}, ContinuousOn f (closure Ω ×ˢ Icc 0 1) →
      IntegrableOn (fun t => f (x, t)) (Ioo 0 1) := fun hf =>
    ((hf.comp (continuousOn_const.prodMk continuousOn_id) hIcc).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      d * ∑ i, ddlog φ Du uxx i i (x, t) =
        ut (x, t) / φ (x, t) - c (x, t) - lam - d * ∑ i, dlog φ Du i (x, t) ^ 2 := by
    filter_upwards [hxA, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have hφ0 : φ (x, t) ≠ 0 := (h.pos _ (hIcc t (Ioo_subset_Icc_self htI))).ne'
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

/-- **The defect is the Cauchy–Schwarz defect.** -/
theorem defect_eq (_h : LogAvgHyp Ω O φ Du uxx ut) {d lam : ℝ} {c : E × ℝ → ℝ} {x : E}
    (hI : d * ∑ i, G2 φ Du uxx i i x =
      -(∫ t in (0 : ℝ)..1, c (x, t)) - lam - d * ∑ i, ∫ t in Ioo (0 : ℝ) 1,
        dlog φ Du i (x, t) ^ 2) :
    defect φ Du uxx c d lam x = wAvg φ x * (d * ((∑ i, ∫ t in Ioo (0 : ℝ) 1,
      dlog φ Du i (x, t) ^ 2) - ∑ i, G1 φ Du i x ^ 2)) := by
  have e2 : ∑ i, d * D2w φ Du uxx i i x =
      wAvg φ x * (d * ∑ i, G1 φ Du i x ^ 2) + wAvg φ x * (d * ∑ i, G2 φ Du uxx i i x) := by
    simp only [D2w, Dw, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [defect, e2, hI]
  ring

/-- A continuous nonnegative function with zero integral over `(0, 1)` vanishes there. -/
theorem eq_zero_of_integral_Ioo {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hf0 : ∀ t, 0 ≤ f t) (hI : ∫ t in Ioo (0 : ℝ) 1, f t = 0) : ∀ t ∈ Ioo (0 : ℝ) 1, f t = 0 := by
  have hi : IntegrableOn f (Ioo 0 1) := hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hae := (integral_eq_zero_iff_of_nonneg (fun t => hf0 t) hi).1 hI
  exact Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hf.mono Ioo_subset_Icc_self)
    continuousOn_const

/-- **Equality in Cauchy–Schwarz.** If the defect vanishes a.e., then for a.e. `x ∈ Ω`,
`Dᵢφ/φ (x, t) = G1ᵢ(x)` for all `t ∈ (0, 1)`. -/
theorem ae_dlog_eq (h : LogAvgHyp Ω O φ Du uxx ut) {d lam : ℝ} (hd : 0 < d)
    {c : E × ℝ → ℝ} (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * φ X = lam * φ X)
    (h0 : ∀ᵐ x ∂(volume.restrict Ω), defect φ Du uxx c d lam x = 0) :
    ∀ᵐ x ∂(volume.restrict Ω), ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, dlog φ Du i (x, t) = G1 φ Du i x := by
  filter_upwards [h.ae_integrated hcc heq, h0] with x ⟨hxΩ, hI⟩ hx0 i t ht
  rw [h.defect_eq hI] at hx0
  have hS : ∑ i, ((∫ t in Ioo (0 : ℝ) 1, dlog φ Du i (x, t) ^ 2) - G1 φ Du i x ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hw := (h.w_pos x).ne'
    have := (mul_eq_zero.1 hx0).resolve_left hw
    exact (mul_eq_zero.1 this).resolve_left hd.ne'
  have hIcc : ∀ s ∈ Icc (0 : ℝ) 1, (x, s) ∈ closure Ω ×ˢ Icc 0 1 :=
    fun s hs => ⟨subset_closure hxΩ, hs⟩
  have hcont : ∀ {f : E × ℝ → ℝ}, ContinuousOn f (closure Ω ×ˢ Icc 0 1) →
      ContinuousOn (fun s => f (x, s)) (Icc 0 1) :=
    fun hf => hf.comp (continuousOn_const.prodMk continuousOn_id) hIcc
  have hcs : ∀ j ∈ Finset.univ,
      0 ≤ (∫ t in Ioo (0 : ℝ) 1, dlog φ Du j (x, t) ^ 2) - G1 φ Du j x ^ 2 := by
    intro j _
    rw [sub_nonneg, ← intervalIntegral_eq_Ioo]
    exact sq_intervalIntegral_le ((hcont (h.cont_dlog j)).intervalIntegrable_of_Icc zero_le_one)
      ((hcont ((h.cont_dlog j).pow 2)).intervalIntegrable_of_Icc zero_le_one)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hcs).1 hS i (Finset.mem_univ i)
  -- `∫ (V − m)² = ∫ V² − m²`
  set V : ℝ → ℝ := fun s => dlog φ Du i (x, s) with hV
  set m := G1 φ Du i x with hm
  have hVi : IntervalIntegrable V volume 0 1 :=
    (hcont (h.cont_dlog i)).intervalIntegrable_of_Icc zero_le_one
  have hV2i : IntervalIntegrable (fun s => V s ^ 2) volume 0 1 :=
    (hcont ((h.cont_dlog i).pow 2)).intervalIntegrable_of_Icc zero_le_one
  have hmV : ∫ s in (0 : ℝ)..1, V s = m := rfl
  have hsq : ∫ s in Ioo (0 : ℝ) 1, (V s - m) ^ 2 = 0 := by
    rw [← intervalIntegral_eq_Ioo]
    have e : (fun s => (V s - m) ^ 2) = fun s => V s ^ 2 - 2 * m * V s + m ^ 2 := by
      funext s; ring
    rw [e, intervalIntegral.integral_add (hV2i.sub (hVi.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hV2i (hVi.const_mul _), intervalIntegral.integral_const_mul,
      hmV]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    rw [intervalIntegral_eq_Ioo]
    linarith
  have hz := eq_zero_of_integral_Ioo (((hcont (h.cont_dlog i)).sub continuousOn_const).pow 2)
    (fun s => sq_nonneg _) hsq t ht
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz)

/-- `Dᵢφ/φ (x, t) = G1ᵢ(x)` at every `x ∈ Ω`, `t ∈ (0, 1)`, by continuity. -/
theorem dlog_eq_of_ae (h : LogAvgHyp Ω O φ Du uxx ut)
    (hae : ∀ᵐ x ∂(volume.restrict Ω), ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      dlog φ Du i (x, t) = G1 φ Du i x) :
    ∀ i, ∀ x ∈ Ω, ∀ t ∈ Ioo (0 : ℝ) 1, dlog φ Du i (x, t) = G1 φ Du i x := by
  intro i x hx t ht
  have h1 : (fun y => dlog φ Du i (y, t)) =ᵐ[volume.restrict Ω] G1 φ Du i := by
    filter_upwards [hae] with y hy
    exact hy i t ht
  have hc : ContinuousOn (fun y => dlog φ Du i (y, t)) Ω :=
    (h.cont_dlog i).comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy => ⟨subset_closure hy, Ioo_subset_Icc_self ht⟩
  exact Measure.eqOn_open_of_ae_eq h1 h.isOpen hc ((h.contOn_G1 i).mono subset_closure) hx

/-- **`φ_t / φ = c − ĉ`** almost everywhere in `Ω × (0, 1)` when `Dᵢφ/φ` does not depend on `t`. -/
theorem ae_dt_log_eq (h : LogAvgHyp Ω O φ Du uxx ut) {d lam : ℝ}
    {c : E × ℝ → ℝ} (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * φ X = lam * φ X)
    (hG : ∀ i, ∀ x ∈ Ω, ∀ t ∈ Ioo (0 : ℝ) 1, dlog φ Du i (x, t) = G1 φ Du i x) :
    ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X / φ X = c X - ∫ t in (0 : ℝ)..1, c (X.1, t) := by
  have hΩo := h.isOpen
  have hOeq : O = ⟨Ω ×ˢ Ioo 0 1, hΩo.prod isOpen_Ioo⟩ := Opens.ext h.hO
  have := h.finite_restrict
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 h.bdd.measure_lt_top.ne
  -- `D_i (D_i φ / φ) = G2ᵢᵢ(x)` a.e. in the cylinder
  have hdd : ∀ i, ddlog φ Du uxx i i =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 1)]
      fun X => G2 φ Du uxx i i X.1 := by
    intro i
    have h1 := h.weak_dlog i i
    rw [hOeq] at h1
    have h2 : HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo 0 1, hΩo.prod isOpen_Ioo⟩
        (fun X => G1 φ Du i X.1) (ddlog φ Du uxx i i) (EuclideanSpace.single i 1, 0) :=
      h1.congr_ae (ae_restrict_of_forall_mem (hΩo.measurableSet.prod measurableSet_Ioo)
        fun X hX => hG i X.1 hX.1 X.2 hX.2)
    have hG1i : IntegrableOn (G1 φ Du i) Ω :=
      ParamDependence.integrableOn_of_continuousOn_closure h.bdd (h.contOn_G1 i)
    have hG2i : IntegrableOn (G2 φ Du uxx i i) Ω :=
      (h.memLp_G2 le_rfl ENNReal.one_ne_top i i).integrable le_rfl
    have h3 := (PrincipalEigen.hasWeakLineDerivOn_prod_space hΩo (h.weak_G1 i i) hG1i
      hG2i).clm_comp Complex.reCLM
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at h3
    exact h2.ae_eq h3
  -- the integrated equation, lifted to the cylinder
  have hint : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)),
      lam + d * ∑ i, (G2 φ Du uxx i i X.1 + G1 φ Du i X.1 ^ 2) =
        -∫ t in (0 : ℝ)..1, c (X.1, t) := by
    have hI := h.ae_integrated hcc heq
    have h1 : ∀ᵐ x ∂(volume.restrict Ω), lam + d * ∑ i, (G2 φ Du uxx i i x + G1 φ Du i x ^ 2) =
        -∫ t in (0 : ℝ)..1, c (x, t) := by
      filter_upwards [hI] with x ⟨hxΩ, hx⟩
      have hsq : ∀ i, (∫ t in Ioo (0 : ℝ) 1, dlog φ Du i (x, t) ^ 2) = G1 φ Du i x ^ 2 :=
        fun i => by
          have e : (∫ t in Ioo (0 : ℝ) 1, dlog φ Du i (x, t) ^ 2) =
              ∫ _ in Ioo (0 : ℝ) 1, G1 φ Du i x ^ 2 :=
            setIntegral_congr_fun measurableSet_Ioo fun t ht => by
              simp only [hG i x hxΩ t ht]
          rw [e, setIntegral_const]
          simp
      simp only [hsq] at hx
      rw [Finset.sum_add_distrib, mul_add, hx]
      ring
    exact (PrincipalEigen.measurePreserving_fst_restrict (Ω := Ω)
      (I := Ioo (0 : ℝ) 1)).quasiMeasurePreserving.ae h1
  filter_upwards [heq, ae_all_iff.2 hdd, hint,
    ae_restrict_mem (hΩo.measurableSet.prod measurableSet_Ioo)] with X hX hXd hXi hXm
  have hφ0 : φ X ≠ 0 := (h.pos X (h.cyl_subset hXm)).ne'
  have e : ∀ i, uxx i i X = φ X * (ddlog φ Du uxx i i X + dlog φ Du i X ^ 2) := fun i => by
    simp only [ddlog, dlog]
    field_simp
    ring
  have e' : ∀ i, uxx i i X = φ X * (G2 φ Du uxx i i X.1 + G1 φ Du i X.1 ^ 2) := fun i => by
    rw [e i, hXd i]
    congr 3
    exact hG i X.1 hXm.1 X.2 hXm.2
  simp only [e'] at hX
  rw [div_eq_iff hφ0]
  have hs : ∑ i, d * (φ X * (G2 φ Du uxx i i X.1 + G1 φ Du i X.1 ^ 2)) =
      φ X * (d * ∑ i, (G2 φ Du uxx i i X.1 + G1 φ Du i X.1 ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs] at hX
  have : d * ∑ i, (G2 φ Du uxx i i X.1 + G1 φ Du i X.1 ^ 2) =
      -(∫ t in (0 : ℝ)..1, c (X.1, t)) - lam := by linarith
  rw [this] at hX
  linarith

end LogAvgHyp

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
