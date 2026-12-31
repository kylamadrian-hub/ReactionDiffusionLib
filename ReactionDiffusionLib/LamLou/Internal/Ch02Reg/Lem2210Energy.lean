/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem221Mass
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# The energy identity for the periodic eigenfunction (internal)

Lam–Lou, proof of Lemma 2.2.10 (p. 43): "Multiplying the equation of `φ₁` by `φ₁` and
integrating the results, `∫_Ω ∫_0^1 |∇_x φ₁|² = (1/d) ∫_Ω ∫_0^1 (c(x, t) + λ₁) φ₁²`."

For `φ` as in `LogAvgHyp`, the square `φ²` satisfies `LogAvgHyp` again (`LogAvgHyp.sq`; weak
product rule of Tau Ceti), with the Neumann condition. The identities `∫ Δ(φ²) = 0` and
`∫ (φ²)_t = 0` on `Ω × (0, 1)` are then the cases `χ ≡ 1` of `LogAvgHyp.integral_chi_laplacian`
and `LogAvgHyp.integral_chi_dt`; together with the equation they give the energy identity
`LogAvgHyp.energy_eq`. No slicing of `φ` in time is needed.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal NNReal ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- A function continuous on `Ω̄ × [0, 1]` times a function in `L^q(Ω × (0, 1))` is in
`L^q(Ω × (0, 1))`. -/
theorem memLp_contOn_mul {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {f g : E × ℝ → ℝ} (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 1)) {q : ℝ≥0∞}
    (hg : MemLp g q (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1))) :
    MemLp (fun X => f X * g X) q (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := (hΩb.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hf
  have hsub : Ω ×ˢ Ioo (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioo_subset_Icc_self
  have hm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioo
  refine hg.of_le_mul (c := C) (((hf.mono hsub).aestronglyMeasurable hm).mul
    hg.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem hm fun X hX => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC X (hsub hX)) (norm_nonneg _)

namespace LogAvgHyp

variable {Ω : Set E} {O : Opens (E × ℝ)} {φ : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

/-- The space-time weak derivative of `φ` in a spatial direction (classical). -/
theorem weak_phi (h : LogAvgHyp Ω O φ Du uxx ut) (j : Fin N) :
    HasWeakLineDerivOn volume O φ (fun X => Du X (EuclideanSpace.single j 1))
      (EuclideanSpace.single j 1, 0) := by
  have hOc := h.O_subset.trans h.subset_closure_Icc
  exact hasWeakLineDerivOn_of_hasLineDerivAt
    ((h.cont.mono hOc).locallyIntegrableOn O.isOpen.measurableSet)
    (((h.contDi j).mono hOc).locallyIntegrableOn O.isOpen.measurableSet)
    fun X hX => h.hasLineDerivAt (h.O_subset hX) _

/-- `L²` on compact subsets of `O` for functions continuous on `Ω̄ × [0, 1]`. -/
theorem memLp_K (h : LogAvgHyp Ω O φ Du uxx ut) {f : E × ℝ → ℝ}
    (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 1)) :
    ∀ K, IsCompact K → K ⊆ (O : Set (E × ℝ)) → MemLp f 2 (volume.restrict K) :=
  fun _ hK hKO =>
    memLp_of_continuousOn_compact hK (hf.mono (hKO.trans (h.O_subset.trans h.subset_closure_Icc)))
      2

/-- `L²` on compact subsets of `O` for functions in `L²(Ω × (0, 1))`. -/
theorem memLp_K' (h : LogAvgHyp Ω O φ Du uxx ut) {f : E × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω ×ˢ Ioo 0 1))) :
    ∀ K, IsCompact K → K ⊆ (O : Set (E × ℝ)) → MemLp f 2 (volume.restrict K) :=
  fun _ _ hKO => hf.mono_measure (Measure.restrict_mono (hKO.trans h.hO.le) le_rfl)

/-- **The square of `φ`** satisfies `LogAvgHyp`, given `φ_t ∈ L²`. -/
theorem sq (h : LogAvgHyp Ω O φ Du uxx ut) (hut : MemLp ut 2 (volume.restrict (Ω ×ˢ Ioo 0 1))) :
    LogAvgHyp Ω O (fun X => φ X * φ X) (fun X => (2 * φ X) • Du X)
      (fun i j X => 2 * (Du X (EuclideanSpace.single j 1) * Du X (EuclideanSpace.single i 1) +
        φ X * uxx i j X))
      (fun X => 2 * (φ X * ut X)) where
  isOpen := h.isOpen
  bdd := h.bdd
  hO := h.hO
  cont := h.cont.mul h.cont
  pos := fun X hX => mul_pos (h.pos X hX) (h.pos X hX)
  contD := (continuousOn_const.mul h.cont).smul h.contD
  hasFDeriv := fun X hX => by
    have h1 := (h.hasFDeriv X hX).mul (h.hasFDeriv X hX)
    convert h1 using 1
    rw [← add_smul, two_mul]
  weak_xx := fun i j => by
    have h1 := (h.weak_phi j).bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2)
      (q := 2) (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [ENNReal.inv_two_add_inv_two]) (by norm_num [ENNReal.inv_two_add_inv_two])
      (by norm_num [ENNReal.inv_two_add_inv_two]) (h.weak_xx i j) (h.memLp_K h.cont)
      (h.memLp_K (h.contDi j)) (h.memLp_K (h.contDi i))
      (h.memLp_K' (h.memLp_xx 2 (by norm_num) (by norm_num) i j))
    have h2 := h1.const_smul (2 : ℝ)
    simp only [ContinuousLinearMap.mul_apply'] at h2
    convert h2 using 1
    funext X
    simp [mul_assoc]
  memLp_xx := fun q hq hq' i j => by
    have h1 : MemLp (fun X => Du X (EuclideanSpace.single j 1) * Du X (EuclideanSpace.single i 1))
        q (volume.restrict (Ω ×ˢ Ioo 0 1)) := by
      exact (memLp_of_continuousOn_compact (h.bdd.isCompact_closure.prod isCompact_Icc)
        ((h.contDi j).mul (h.contDi i)) q).mono_measure
        (Measure.restrict_mono (Set.prod_mono subset_closure Ioo_subset_Icc_self) le_rfl)
    exact (h1.add (memLp_contOn_mul h.isOpen h.bdd h.cont (h.memLp_xx q hq hq' i j))).const_mul 2
  weak_t := by
    have h1 := h.weak_t.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2)
      (q := 2) (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [ENNReal.inv_two_add_inv_two]) (by norm_num [ENNReal.inv_two_add_inv_two])
      (by norm_num [ENNReal.inv_two_add_inv_two]) h.weak_t (h.memLp_K h.cont)
      (h.memLp_K' hut) (h.memLp_K h.cont) (h.memLp_K' hut)
    simp only [ContinuousLinearMap.mul_apply'] at h1
    convert h1 using 1
    funext X
    ring
  memLp_t := (memLp_contOn_mul h.isOpen h.bdd h.cont h.memLp_t).const_mul 2
  per := fun x hx => by simp only [h.per x hx]

/-- `φ_t ∈ L²(Ω × (0, 1))`, from the equation `φ_t = d Δφ + (c + λ) φ` a.e. -/
theorem memLp_ut (h : LogAvgHyp Ω O φ Du uxx ut) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d lam : ℝ}
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * φ X = lam * φ X) :
    MemLp ut 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) := by
  have h1 : MemLp (fun X => ∑ i, d * uxx i i X + (c X + lam) * φ X) 2
      (volume.restrict (Ω ×ˢ Ioo 0 1)) := by
    refine (memLp_finsetSum _ fun i _ =>
      (h.memLp_xx 2 (by norm_num) (by norm_num) i i).const_mul d).add ?_
    have h2 := memLp_contOn_mul (f := fun X => c X + lam) h.isOpen h.bdd
      (hcc.add continuousOn_const)
      (memLp_of_continuousOn_compact (h.bdd.isCompact_closure.prod isCompact_Icc) h.cont 2
        |>.mono_measure (Measure.restrict_mono (Set.prod_mono subset_closure
          Ioo_subset_Icc_self) le_rfl))
    exact h2
  refine h1.ae_eq ?_
  filter_upwards [heq] with X hX
  linear_combination -hX

/-- **The energy identity**: `d ∫_{Ω × (0, 1)} |∇φ|² = ∫_{Ω × (0, 1)} (c + λ) φ²`. -/
theorem energy_eq (hΩ : IsSmoothConnectedDomain Ω) (h : LogAvgHyp Ω O φ Du uxx ut)
    (hB : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) 1, Du (x, t) (inwardUnitNormal Ω x) = 0)
    {c : E × ℝ → ℝ} (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d lam : ℝ}
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * φ X = lam * φ X) :
    d * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (Du X (EuclideanSpace.single i 1)) ^ 2 =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + lam) * φ X ^ 2 := by
  have hsq := h.sq (h.memLp_ut hcc heq)
  have hB' : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) 1,
      ((2 * φ (x, t)) • Du (x, t)) (inwardUnitNormal Ω x) = 0 := fun x hx t ht => by
    simp [hB x hx t ht]
  have hL := hsq.integral_chi_laplacian hΩ (χ := fun _ => 1) contDiff_const hB'
  have hT := hsq.integral_chi_dt (χ := fun _ => 1) contDiff_const rfl
  -- integrability
  have I1 : IntegrableOn (fun X => ∑ i, (Du X (EuclideanSpace.single i 1)) ^ 2)
      (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn h.bdd
      (continuousOn_finsetSum _ fun i _ => (h.contDi i).pow 2)
  have I2' : ∀ i, IntegrableOn (fun X => φ X * uxx i i X) (Ω ×ˢ Ioo (0 : ℝ) 1) := fun i =>
    memLp_one_iff_integrable.1 (memLp_contOn_mul h.isOpen h.bdd h.cont
      (h.memLp_xx 1 le_rfl ENNReal.one_ne_top i i))
  have I2 : IntegrableOn (fun X => ∑ i, φ X * uxx i i X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrable_finsetSum _ fun i _ => I2' i
  have I3 : IntegrableOn (fun X => (c X + lam) * φ X ^ 2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn h.bdd ((hcc.add continuousOn_const).mul (h.cont.pow 2))
  have hL' : (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (Du X (EuclideanSpace.single i 1)) ^ 2) +
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, φ X * uxx i i X = 0 := by
    have e : (fun X : E × ℝ => (1 : ℝ) * ∑ i, 2 * (Du X (EuclideanSpace.single i 1) *
        Du X (EuclideanSpace.single i 1) + φ X * uxx i i X)) = fun X =>
        2 * ((∑ i, (Du X (EuclideanSpace.single i 1)) ^ 2) + ∑ i, φ X * uxx i i X) := by
      funext X
      rw [one_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, integral_const_mul, integral_add I1 I2] at hL
    linarith
  have hT' : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * ut X = 0 := by
    simp only [deriv_const', zero_mul, integral_zero, one_mul, integral_const_mul] at hT
    linarith
  have hE : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * ut X =
      d * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, φ X * uxx i i X) +
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + lam) * φ X ^ 2 := by
    have hae : (fun X => φ X * ut X) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 1)]
        fun X => d * (∑ i, φ X * uxx i i X) + (c X + lam) * φ X ^ 2 := by
      filter_upwards [heq] with X hX
      have e : ∑ i, φ X * uxx i i X = φ X * ∑ i, uxx i i X := Finset.mul_sum _ _ _ |>.symm
      have e' : ∑ i, d * uxx i i X = d * ∑ i, uxx i i X := Finset.mul_sum _ _ _ |>.symm
      rw [e', ← sub_eq_zero] at hX
      rw [e]
      linear_combination φ X * hX
    rw [integral_congr_ae hae, integral_add (I2.const_mul d) I3, integral_const_mul]
  linear_combination d * hL' + hE - hT'

end LogAvgHyp

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
