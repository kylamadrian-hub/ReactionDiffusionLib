/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.FreqDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Monotonicity of the frequency eigenvalue (internal, Theorem 2.2.13, first claim)

Lam–Lou, proof of Theorem 2.2.13 (pp. 48–49), with identity (2.32)
`λ'(τ) = (1/2τ) ∫∫ u v |∇ log(v/u)|² / ∫∫ u v` proved directly for positive periodic strong
solutions (no use of the class `𝕊₊` of Lemma 2.2.14):

* (`integral_sq_eq_lap`) for positive `u, v` with `PerData` and `w = log v − log u`:
  `∫∫ u v |∇w|² = ∫∫ w (v Δu − u Δv)` (Green's identity with the multipliers `u w`, `v w`);
* (`integral_log_time`) `∫∫ w (v u_t + u v_t) = ∫∫ (v u_t − u v_t)` (periodicity of `w u v`);
* (`integral_sq_eq_time`) for an eigenfunction `u` and an adjoint eigenfunction `v` with the same
  diffusion `d` and eigenvalue: `d ∫∫ u v |∇w|² = 2 ∫∫ v u_t`.

With `exists_hasDerivAt_lam_freq` this gives `λ'(τ) ≥ 0` and `λ` nondecreasing on `(0, ∞)`
(`monotoneOn_lam_freq`), for continuous periodic `c`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.integral_sq_eq_time`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.monotoneOn_lam_freq`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

namespace PerData

variable {Ω : Set E} {O : Opens (E × ℝ)} {u v : E × ℝ → ℝ} {Du Dv : E × ℝ → E →L[ℝ] ℝ}
  {uxx vxx : Fin N → Fin N → E × ℝ → ℝ} {ut vt : E × ℝ → ℝ}

/-- `LogAvgHyp` for a positive `PerData` function. -/
theorem logAvgHyp_of_pos (h : PerData Ω O u Du uxx ut)
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) : LogAvgHyp Ω O u Du uxx ut := by
  have := h.isFiniteMeasure
  exact ⟨h.isOpen, h.bdd, h.hO, h.cont, hpos, h.contD, h.hasFDeriv, h.weak_xx, h.memLp_xx,
    h.weak_t, h.memLp_t.mono_exponent (by norm_num), h.per⟩

/-- `f / u ∈ L²` for `f ∈ L²` and `u` positive continuous. -/
theorem memLp_div (h : PerData Ω O u Du uxx ut)
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) {f : E × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω ×ˢ Ioo 0 1))) :
    MemLp (fun X => f X / u X) 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) := by
  have h1 := memLp_contOn_mul h.isOpen h.bdd (h.cont.inv₀ fun X hX => (hpos X hX).ne') hf
  refine h1.ae_eq (ae_of_all _ fun X => ?_)
  simp only [div_eq_mul_inv, Pi.inv_apply, mul_comm]

end PerData

/-- **The time identity for a product**: `∫∫ (f' g + f g') = 0` for periodic `f, g` continuous on
`Ω̄ × [0, 1]` with weak time derivatives `f', g' ∈ L²`. -/
theorem integral_time_prod {Ω : Set E} {O : Opens (E × ℝ)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hO : (O : Set (E × ℝ)) = Ω ×ˢ Ioo 0 1) {f f' g g' : E × ℝ → ℝ}
    (hfc : ContinuousOn f (closure Ω ×ˢ Icc 0 1)) (hgc : ContinuousOn g (closure Ω ×ˢ Icc 0 1))
    (hf : HasWeakLineDerivOn volume O f f' (0, 1)) (hg : HasWeakLineDerivOn volume O g g' (0, 1))
    (hf' : MemLp f' 2 (volume.restrict (Ω ×ˢ Ioo 0 1)))
    (hg' : MemLp g' 2 (volume.restrict (Ω ×ˢ Ioo 0 1)))
    (hfp : ∀ x ∈ Ω, f (x, 0) = f (x, 1)) (hgp : ∀ x ∈ Ω, g (x, 0) = g (x, 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (f' X * g X + f X * g' X) = 0 := by
  have hOc : (O : Set (E × ℝ)) ⊆ closure Ω ×ˢ Icc 0 1 := by
    rw [hO]; exact prod_mono subset_closure Ioo_subset_Icc_self
  have hK : ∀ {F : E × ℝ → ℝ}, ContinuousOn F (closure Ω ×ˢ Icc 0 1) →
      ∀ K, IsCompact K → K ⊆ (O : Set (E × ℝ)) → MemLp F 2 (volume.restrict K) :=
    fun hF _ hK hKO => memLp_of_continuousOn_compact hK (hF.mono (hKO.trans hOc)) 2
  have hK' : ∀ {F : E × ℝ → ℝ}, MemLp F 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) →
      ∀ K, IsCompact K → K ⊆ (O : Set (E × ℝ)) → MemLp F 2 (volume.restrict K) :=
    fun hF _ _ hKO => hF.mono_measure (Measure.restrict_mono (hKO.trans hO.le) le_rfl)
  have h1 := hf.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2)
    (q := 2) (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ENNReal.inv_two_add_inv_two]) (by norm_num [ENNReal.inv_two_add_inv_two])
    (by norm_num [ENNReal.inv_two_add_inv_two]) hg (hK hfc) (hK' hf') (hK hgc) (hK' hg')
  simp only [ContinuousLinearMap.mul_apply'] at h1
  have hfin : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (hΩb.prod (Metric.isBounded_Ioo 0 1)).measure_lt_top.ne
  have hint : IntegrableOn (fun X => f' X * g X + f X * g' X) (Ω ×ˢ Ioo (0 : ℝ) 1) := by
    have a1 := (memLp_contOn_mul hΩo hΩb hgc hf').mono_exponent (p := 1) (by norm_num)
    have a2 := (memLp_contOn_mul hΩo hΩb hfc hg').mono_exponent (p := 1) (by norm_num)
    exact ((memLp_one_iff_integrable.1 a1).add (memLp_one_iff_integrable.1 a2)).congr
      (ae_of_all _ fun X => by simp only [Pi.add_apply]; ring)
  have hfgc : ContinuousOn (fun X => f X * g X) (closure Ω ×ˢ Icc 0 1) := hfc.mul hgc
  have hae := ae_integral_timeDeriv_eq_zero (Ω := ⟨Ω, hΩo⟩) hO.ge h1
    (fun _ _ hKΩ => (integrableOn_cyl_of_continuousOn hΩb hfgc).mono_set
      (prod_mono hKΩ subset_rfl))
    (fun _ _ hKΩ => hint.mono_set (prod_mono hKΩ subset_rfl))
    (hfgc.mono (prod_mono subset_closure subset_rfl))
    (fun x hx => by simp only [hfp x hx, hgp x hx])
  rw [integral_cyl_space hint]
  refine integral_eq_zero_of_ae ?_
  rw [EventuallyEq, ae_restrict_iff' hΩo.measurableSet]
  exact hae

/-- `w = log v − log u`. -/
@[expose] def wlogq (u v : E × ℝ → ℝ) (X : E × ℝ) : ℝ := Real.log (v X) - Real.log (u X)

/-- The spatial derivative of `w = log v − log u`. -/
@[expose] def Dwlogq (u v : E × ℝ → ℝ) (Du Dv : E × ℝ → E →L[ℝ] ℝ) (X : E × ℝ) : E →L[ℝ] ℝ :=
  (v X)⁻¹ • Dv X - (u X)⁻¹ • Du X

/-- **`∫∫ w (v u_t + u v_t) = ∫∫ (v u_t − u v_t)`**, `w = log v − log u`. -/
theorem integral_log_time {Ω : Set E} {O : Opens (E × ℝ)} {u v : E × ℝ → ℝ}
    {Du Dv : E × ℝ → E →L[ℝ] ℝ} {uxx vxx : Fin N → Fin N → E × ℝ → ℝ} {ut vt : E × ℝ → ℝ}
    (hu : PerData Ω O u Du uxx ut) (hv : PerData Ω O v Dv vxx vt)
    (hupos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X)
    (hvpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < v X) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, wlogq u v X * (v X * ut X + u X * vt X) =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (v X * ut X - u X * vt X) := by
  have hLu := hu.logAvgHyp_of_pos hupos
  have hLv := hv.logAvgHyp_of_pos hvpos
  have hw : HasWeakLineDerivOn volume O (wlogq u v) (fun X => vt X / v X - ut X / u X) (0, 1) :=
    hLv.weak_log_t.sub hLu.weak_log_t
  have hw' : MemLp (fun X => vt X / v X - ut X / u X) 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) :=
    (hv.memLp_div hvpos hv.memLp_t).sub (hu.memLp_div hupos hu.memLp_t)
  have hwc : ContinuousOn (wlogq u v) (closure Ω ×ˢ Icc 0 1) := hLv.cont_log.sub hLu.cont_log
  have huv := hu.weak_t.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2)
    (q := 2) (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ENNReal.inv_two_add_inv_two]) (by norm_num [ENNReal.inv_two_add_inv_two])
    (by norm_num [ENNReal.inv_two_add_inv_two]) hv.weak_t (hu.memLp_K hu.cont)
    (hu.memLp_K' hu.memLp_t) (hu.memLp_K hv.cont) (hu.memLp_K' hv.memLp_t)
  simp only [ContinuousLinearMap.mul_apply'] at huv
  have huv' : MemLp (fun X => ut X * v X + u X * vt X) 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) :=
    ((memLp_contOn_mul hu.isOpen hu.bdd hv.cont hu.memLp_t).add
      (memLp_contOn_mul hu.isOpen hu.bdd hu.cont hv.memLp_t)).ae_eq
      (ae_of_all _ fun X => by simp only [Pi.add_apply]; ring)
  have h0 := integral_time_prod hu.isOpen hu.bdd hu.hO hwc (hu.cont.mul hv.cont) hw huv hw' huv'
    (fun x hx => by
      change Real.log (v (x, 0)) - Real.log (u (x, 0)) = Real.log (v (x, 1)) - Real.log (u (x, 1))
      rw [hu.per x hx, hv.per x hx])
    (fun x hx => by
      change u (x, 0) * v (x, 0) = u (x, 1) * v (x, 1)
      rw [hu.per x hx, hv.per x hx])
  have hQm := hu.measurableSet
  have I1 : IntegrableOn (fun X => wlogq u v X * (v X * ut X + u X * vt X))
      (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    ((hu.integrableOn_mul_t (hwc.mul hv.cont)).add
      (hv.integrableOn_mul_t (hwc.mul hu.cont))).congr_fun
      (fun X _ => by simp only [Pi.add_apply, Pi.mul_apply]; ring) hQm
  have I2 : IntegrableOn (fun X => v X * ut X - u X * vt X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    (hu.integrableOn_mul_t hv.cont).sub (hv.integrableOn_mul_t hu.cont)
  have hpt : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1,
      (vt X / v X - ut X / u X) * (u X * v X) + wlogq u v X * (ut X * v X + u X * vt X) =
        wlogq u v X * (v X * ut X + u X * vt X) - (v X * ut X - u X * vt X) := by
    intro X hX
    have hu0 := (hupos X (hu.O_subset (hu.hO ▸ hX))).ne'
    have hv0 := (hvpos X (hu.O_subset (hu.hO ▸ hX))).ne'
    field_simp
    ring
  simp only [Pi.mul_apply] at h0
  rw [setIntegral_congr_fun hQm hpt, integral_sub I1 I2] at h0
  linarith

/-- **`∫∫ u v |∇w|² = ∫∫ w (v Δu − u Δv)`**, `w = log v − log u` (Green's identity with the
multipliers `u w` and `v w`). -/
theorem integral_sq_eq_lap {Ω : Set E} {O : Opens (E × ℝ)} (hΩ : IsSmoothConnectedDomain Ω)
    {u v : E × ℝ → ℝ} {Du Dv : E × ℝ → E →L[ℝ] ℝ} {uxx vxx : Fin N → Fin N → E × ℝ → ℝ}
    {ut vt : E × ℝ → ℝ} (hu : PerData Ω O u Du uxx ut) (hv : PerData Ω O v Dv vxx vt)
    (hupos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X)
    (hvpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < v X) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        u X * v X * ∑ i, (Dwlogq u v Du Dv X (EuclideanSpace.single i 1)) ^ 2 =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        wlogq u v X * (v X * ∑ i, uxx i i X - u X * ∑ i, vxx i i X) := by
  have hLu := hu.logAvgHyp_of_pos hupos
  have hLv := hv.logAvgHyp_of_pos hvpos
  have hQm := hu.measurableSet
  have hwc : ContinuousOn (wlogq u v) (closure Ω ×ˢ Icc 0 1) := hLv.cont_log.sub hLu.cont_log
  have hDwc : ContinuousOn (Dwlogq u v Du Dv) (closure Ω ×ˢ Icc 0 1) :=
    (hLv.cont_inv.smul hv.contD).sub (hLu.cont_inv.smul hu.contD)
  have hwF : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 1,
      HasFDerivAt (fun y => wlogq u v (y, X.2)) (Dwlogq u v Du Dv X) X.1 := fun X hX => by
    have hXc : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 := ⟨subset_closure hX.1, hX.2⟩
    exact ((hv.hasFDeriv X hX).log (hvpos X hXc).ne').sub
      ((hu.hasFDeriv X hX).log (hupos X hXc).ne')
  -- the multipliers `u w` and `v w`
  have h1 := hv.integral_mul_lap_eq hΩ (v := fun X => u X * wlogq u v X)
    (Dv := fun X => u X • Dwlogq u v Du Dv X + wlogq u v X • Du X) (hu.cont.mul hwc)
    ((hu.cont.smul hDwc).add (hwc.smul hu.contD))
    (fun X hX => (hu.hasFDeriv X hX).mul (hwF X hX))
  have h2 := hu.integral_mul_lap_eq hΩ (v := fun X => v X * wlogq u v X)
    (Dv := fun X => v X • Dwlogq u v Du Dv X + wlogq u v X • Dv X) (hv.cont.mul hwc)
    ((hv.cont.smul hDwc).add (hwc.smul hv.contD))
    (fun X hX => (hv.hasFDeriv X hX).mul (hwF X hX))
  have I1 := hv.integrableOn_mul_lap (f := fun X => u X * wlogq u v X) (hu.cont.mul hwc)
  have I2 := hu.integrableOn_mul_lap (f := fun X => v X * wlogq u v X) (hv.cont.mul hwc)
  have G1 : IntegrableOn (fun X => ∑ i, (u X • Dwlogq u v Du Dv X + wlogq u v X • Du X)
      (EuclideanSpace.single i 1) * Dv X (EuclideanSpace.single i 1)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hu.bdd (continuousOn_finsetSum _ fun i _ =>
      (((hu.cont.smul hDwc).add (hwc.smul hu.contD)).clm_apply continuousOn_const).mul
        (hv.contDi i))
  have G2 : IntegrableOn (fun X => ∑ i, (v X • Dwlogq u v Du Dv X + wlogq u v X • Dv X)
      (EuclideanSpace.single i 1) * Du X (EuclideanSpace.single i 1)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hu.bdd (continuousOn_finsetSum _ fun i _ =>
      (((hv.cont.smul hDwc).add (hwc.smul hv.contD)).clm_apply continuousOn_const).mul
        (hu.contDi i))
  have e1 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
      wlogq u v X * (v X * ∑ i, uxx i i X - u X * ∑ i, vxx i i X) =
      (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, v X * wlogq u v X * ∑ i, uxx i i X) -
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, u X * wlogq u v X * ∑ i, vxx i i X := by
    rw [← integral_sub I2 I1]
    exact integral_congr_ae (ae_of_all _ fun X => by ring)
  rw [e1, h1, h2, neg_sub_neg, ← integral_sub G1 G2]
  refine setIntegral_congr_fun hQm fun X hX => ?_
  have hXc : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
  have hu0 := (hupos X hXc).ne'
  have hv0 := (hvpos X hXc).ne'
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Dwlogq, add_apply, smul_apply, sub_apply, smul_eq_mul]
  field_simp
  ring

/-- **The time–gradient identity**: for `u` with `u_t − d Δu − c u = l u` and `v` with
`−v_t − d Δv − c v = l v` (both positive, `PerData`), `d ∫∫ u v |∇ log(v/u)|² = 2 ∫∫ v u_t`. -/
theorem integral_sq_eq_time {Ω : Set E} {O : Opens (E × ℝ)} (hΩ : IsSmoothConnectedDomain Ω)
    {u v : E × ℝ → ℝ} {Du Dv : E × ℝ → E →L[ℝ] ℝ} {uxx vxx : Fin N → Fin N → E × ℝ → ℝ}
    {ut vt : E × ℝ → ℝ} (hu : PerData Ω O u Du uxx ut) (hv : PerData Ω O v Dv vxx vt)
    (hupos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X)
    (hvpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < v X) {c : E × ℝ → ℝ} {d l : ℝ}
    (hueq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * u X = l * u X)
    (hveq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -vt X - ∑ i, d * vxx i i X - c X * v X = l * v X) :
    d * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        u X * v X * ∑ i, (Dwlogq u v Du Dv X (EuclideanSpace.single i 1)) ^ 2 =
      2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, v X * ut X := by
  rw [integral_sq_eq_lap hΩ hu hv hupos hvpos, ← integral_const_mul]
  have hae : (fun X => d * (wlogq u v X * (v X * ∑ i, uxx i i X - u X * ∑ i, vxx i i X))) =ᵐ[
      volume.restrict (Ω ×ˢ Ioo 0 1)] fun X => wlogq u v X * (v X * ut X + u X * vt X) := by
    filter_upwards [hueq, hveq] with X h1 h2
    rw [← Finset.mul_sum] at h1 h2
    linear_combination (-(wlogq u v X * v X)) * h1 + wlogq u v X * u X * h2
  rw [integral_congr_ae hae, integral_log_time hu hv hupos hvpos]
  have hT := hu.integral_time_pair hv
  have I1 := hu.integrableOn_mul_t hv.cont
  have I2 := hv.integrableOn_mul_t hu.cont
  rw [integral_sub I1 I2]
  rw [integral_add I1 I2] at hT
  linarith

/-- **`λ'(τ₀) ≥ 0`** for the frequency eigenvalue of Theorem 2.2.13 (continuous periodic `c`):
by (2.32), `λ'(τ₀) ∫∫ φ ψ = ∫∫ ψ φ_t = (2 τ₀)⁻¹ ∫∫ φ ψ |∇ log(ψ/φ)|²` for the rescaled
principal and adjoint eigenfunctions. -/
theorem hasDerivAt_lam_freq_nonneg (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {lam : ℝ → ℝ}
    (hlam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam τ))
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) : ∃ D : ℝ, 0 ≤ D ∧ HasDerivAt lam D τ₀ := by
  obtain ⟨φ, ψ, Dφ, Dψ, φxx, ψxx, φt, ψt, hφD, hψD, hφpos, hψpos, hφeq, hψeq, hder⟩ :=
    exists_hasDerivAt_lam_freq hN hΩ hc hcper hlam hτ₀
  refine ⟨_, ?_, hder⟩
  have hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    hc.mono (prod_mono subset_rfl (subset_univ _))
  set I := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * ψ X with hI
  set K := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * (c X * ψ X) with hK
  set G := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
    ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) with hG
  set S := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
    φ X * ψ X * ∑ i, (Dwlogq φ ψ Dφ Dψ X (EuclideanSpace.single i 1)) ^ 2 with hSdef
  have hIpos : 0 < I := integral_pos_of_pos hΩ (hφD.cont.mul hψD.cont) fun X hX =>
    mul_pos (hφpos X hX) (hψpos X hX)
  have hS0 : 0 ≤ S := setIntegral_nonneg hφD.measurableSet fun X hX => by
    have hXc : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    exact mul_nonneg (mul_pos (hφpos X hXc) (hψpos X hXc)).le
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hSeq := integral_sq_eq_time hΩ hφD hψD hφpos hψpos (c := fun X => τ₀⁻¹ * c X)
    hφeq hψeq
  -- `∫∫ ψ φ_t` from the equation of `φ`
  have hlapG : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψ X * ∑ i, φxx i i X = -G := by
    rw [hφD.integral_mul_lap_eq hΩ hψD.cont hψD.contD hψD.hasFDeriv, hG]
    congr 2
    funext X
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have I1 := hφD.integrableOn_mul_lap hψD.cont
  have I2 : IntegrableOn (fun X => φ X * (c X * ψ X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hφD.bdd (hφD.cont.mul (hcc.mul hψD.cont))
  have I3 : IntegrableOn (fun X => φ X * ψ X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hφD.bdd (hφD.cont.mul hψD.cont)
  have J1 : IntegrableOn (fun X => τ₀⁻¹ * (ψ X * ∑ i, φxx i i X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    I1.const_mul _
  have J2 : IntegrableOn (fun X => τ₀⁻¹ * (φ X * (c X * ψ X))) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    I2.const_mul _
  have J3 : IntegrableOn (fun X => τ₀⁻¹ * lam τ₀ * (φ X * ψ X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    I3.const_mul _
  have hae : (fun X => ψ X * φt X) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 1)] fun X =>
      τ₀⁻¹ * (ψ X * ∑ i, φxx i i X) + τ₀⁻¹ * (φ X * (c X * ψ X)) +
        τ₀⁻¹ * lam τ₀ * (φ X * ψ X) := by
    filter_upwards [hφeq] with X h
    rw [← Finset.mul_sum] at h
    linear_combination ψ X * h
  have hψφ : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψ X * φt X =
      τ₀⁻¹ * (-G) + τ₀⁻¹ * K + τ₀⁻¹ * lam τ₀ * I := by
    have J12 : IntegrableOn (fun X => τ₀⁻¹ * (ψ X * ∑ i, φxx i i X) +
        τ₀⁻¹ * (φ X * (c X * ψ X))) (Ω ×ˢ Ioo (0 : ℝ) 1) := J1.add J2
    rw [integral_congr_ae hae, integral_add J12 J3, integral_add J1 J2,
      integral_const_mul, integral_const_mul, integral_const_mul, hlapG]
  have hVI : (τ₀⁻¹ * lam τ₀ + τ₀ * ((K - G) / (τ₀ ^ 2 * I))) * I =
      τ₀⁻¹ * lam τ₀ * I + τ₀⁻¹ * (K - G) := by
    field_simp
  have hnn : 0 ≤ (τ₀⁻¹ * lam τ₀ + τ₀ * ((K - G) / (τ₀ ^ 2 * I))) * I := by
    rw [hVI]
    have h2 : τ₀⁻¹ * S = 2 * (τ₀⁻¹ * (-G) + τ₀⁻¹ * K + τ₀⁻¹ * lam τ₀ * I) := by
      rw [← hψφ]; exact hSeq
    have h3 : 0 ≤ τ₀⁻¹ * S := mul_nonneg (inv_pos.2 hτ₀).le hS0
    linarith
  exact nonneg_of_mul_nonneg_left hnn hIpos

/-- **Theorem 2.2.13, first claim (internal)**: `λ(τ)` is nondecreasing in `τ > 0`, for `c`
continuous on `Ω̄ × ℝ` and `1`-periodic. -/
theorem monotoneOn_lam_freq (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {lam : ℝ → ℝ}
    (hlam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam τ)) :
    MonotoneOn lam (Ioi 0) := by
  have hd : ∀ τ ∈ Ioi (0 : ℝ), ∃ D : ℝ, 0 ≤ D ∧ HasDerivAt lam D τ := fun τ hτ =>
    hasDerivAt_lam_freq_nonneg hN hΩ hc hcper hlam hτ
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun τ hτ => ?_) ?_ ?_
  · obtain ⟨D, -, h⟩ := hd τ hτ
    exact h.continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro τ hτ
    obtain ⟨D, -, h⟩ := hd τ hτ
    exact h.differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro τ hτ
    obtain ⟨D, hD, h⟩ := hd τ hτ
    rw [h.deriv]
    exact hD

end ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

end
