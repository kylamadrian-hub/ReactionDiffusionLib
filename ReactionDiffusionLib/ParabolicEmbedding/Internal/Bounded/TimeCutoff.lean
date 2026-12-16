/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.TimeReflect
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Time cut-offs of `W^{2,1}_p` functions (internal)

On `ℝⁿ × ℝ`, multiplying a function of Chen's weak class `IsW21pSobolev` on `Ω × (a, b)` by a smooth
cut-off `η(t)` with `tsupport η ⊆ (a, b)` gives a function of the class on `Ω × ℝ`
(`IsW21pSobolev.mul_timeCutoff`), with the Leibniz derivatives
`D_t (η u) = η u_t + η' u`, `D_i (η u) = η D_i u`, and `L^p` bounds by `sup |η|`, `sup |η'|`
(`eLpNorm_smul_timeCutoff_le`).

The cut-off used for the time extension is `timeCutoff T₀ T t = χ(t/T₀) χ((T − t)/T₀)`,
`χ(s) = smoothTransition(2 s + 1)`: it equals one on `[0, T]`, vanishes outside
`[−T₀/2, T + T₀/2]`, and `|η'| ≤ 4 B / T₀` with `B = sup |smoothTransition'|`, uniformly in `T`
(`timeCutoff_eq_one`, `tsupport_timeCutoff_subset`, `abs_deriv_timeCutoff_le`).

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Definition 1.1 and Theorem 1.1.
* See also L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.Bounded

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ContDiff

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ

/-! ### Derivatives of a function of time -/

private theorem hasFDerivAt_comp_snd {η : ℝ → ℝ} (hη : Differentiable ℝ η) (y : 𝕏) :
    HasFDerivAt (fun y : 𝕏 => η y.2)
      (deriv η y.2 • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) y :=
  (hη y.2).hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_snd)

theorem fderiv_comp_snd_apply {η : ℝ → ℝ} (hη : Differentiable ℝ η) (y v : 𝕏) :
    fderiv ℝ (fun y : 𝕏 => η y.2) y v = deriv η y.2 * v.2 := by
  rw [(hasFDerivAt_comp_snd hη y).fderiv]
  simp

/-! ### Weak derivatives of the cut-off product -/

/-- A weak derivative on `Ω × (a, b)` of functions vanishing for `t ∉ tsupport η ⊆ (a, b)` is a
weak derivative on `Ω × ℝ`. -/
theorem hasWeakLineDerivOn_prod_univ {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a b : ℝ} {η : ℝ → ℝ} (hηs : tsupport η ⊆ Ioo a b) {f f' : 𝕏 → ℂ} {v : 𝕏}
    (h : HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo a b, isOpen_prod_Ioo hΩ a b⟩ f f' v)
    (hf : ∀ y : 𝕏, y.2 ∉ tsupport η → f y = 0) (hf' : ∀ y : 𝕏, y.2 ∉ tsupport η → f' y = 0) :
    HasWeakLineDerivOn volume ⟨interior (Ω ×ˢ univ), isOpen_interior⟩ f f' v := by
  have hVo : IsOpen (Ω ×ˢ (tsupport η)ᶜ) := hΩ.prod (isClosed_tsupport η).isOpen_compl
  set V : Opens 𝕏 := ⟨Ω ×ˢ (tsupport η)ᶜ, hVo⟩
  have hV : HasWeakLineDerivOn volume V f f' v := by
    have h0 := hasWeakLineDerivOn_zero (μ := (volume : Measure 𝕏)) (Ω := V) (v := v)
      (F := ℂ)
    have hae : ∀ g : 𝕏 → ℂ, (∀ y : 𝕏, y.2 ∉ tsupport η → g y = 0) →
        (0 : 𝕏 → ℂ) =ᵐ[volume.restrict (V : Set 𝕏)] g := fun g hg =>
      (ae_restrict_mem hVo.measurableSet).mono fun y hy => (hg y hy.2).symm
    exact (h0.congr_ae (hae f hf)).congr_ae_deriv (hae f' hf')
  have hsup := h.sup hV
  have hO : (⟨Ω ×ˢ Ioo a b, isOpen_prod_Ioo hΩ a b⟩ ⊔ V : Opens 𝕏) =
      ⟨interior (Ω ×ˢ univ), isOpen_interior⟩ := by
    ext y
    simp only [Opens.coe_sup, Opens.coe_mk, (hΩ.prod isOpen_univ).interior_eq, mem_union,
      mem_prod, mem_univ, and_true, V, mem_compl_iff]
    constructor
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> exact h1
    · intro h1
      by_cases h2 : y.2 ∈ tsupport η
      · exact Or.inl ⟨h1, hηs h2⟩
      · exact Or.inr ⟨h1, h2⟩
  rwa [hO] at hsup

variable {p : ℝ}

/-- `L^p` bound for a cut-off product: on `Ω × ℝ` its norm is at most `M` times the norm of the
factor on `Ω × (a, b)`. -/
theorem eLpNorm_smul_timeCutoff_le {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a b : ℝ} {η : ℝ → ℝ} (hη : Continuous η) (hηs : tsupport η ⊆ Ioo a b) {M : ℝ}
    (hM : ∀ t, |η t| ≤ M) {f : 𝕏 → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ω ×ˢ Ioo a b))) (q : ℝ≥0∞) :
    eLpNorm (fun y : 𝕏 => η y.2 • f y) q (volume.restrict (Ω ×ˢ univ)) ≤
      ENNReal.ofReal M * eLpNorm f q (volume.restrict (Ω ×ˢ Ioo a b)) := by
  have hm : MeasurableSet (Ω ×ˢ Ioo a b) := (isOpen_prod_Ioo hΩ a b).measurableSet
  have hmeas : AEStronglyMeasurable (fun y : 𝕏 => η y.2 • f y)
      (volume.restrict (Ω ×ˢ Ioo a b)) :=
    (hη.comp continuous_snd).aestronglyMeasurable.smul hf
  have hind : (fun y : 𝕏 => η y.2 • f y) =ᵐ[volume.restrict (Ω ×ˢ univ)]
      (Ω ×ˢ Ioo a b).indicator (fun y : 𝕏 => η y.2 • f y) := by
    refine (ae_restrict_mem (hΩ.prod isOpen_univ).measurableSet).mono fun y hy => ?_
    by_cases h2 : y.2 ∈ Ioo a b
    · rw [indicator_of_mem (show y ∈ Ω ×ˢ Ioo a b from ⟨hy.1, h2⟩)]
    · rw [indicator_of_notMem (fun h => h2 (show y ∈ Ω ×ˢ Ioo a b from h).2)]
      have : η y.2 = 0 := image_eq_zero_of_notMem_tsupport (fun h => h2 (hηs h))
      simp [this]
  have hset : (Ω ×ˢ Ioo a b : Set 𝕏) ∩ Ω ×ˢ univ = Ω ×ˢ Ioo a b := by
    ext y; simp only [mem_inter_iff, mem_prod, mem_univ, and_true]; tauto
  rw [eLpNorm_congr_ae hind, eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,
    Measure.restrict_restrict hm, hset]
  have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := M.toNNReal) hmeas
    (g := f) (Eventually.of_forall fun y => ?_) q
  · rwa [ENNReal.smul_def, smul_eq_mul] at h
  · rw [nnNorm_smul]
    gcongr
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal _ ((abs_nonneg _).trans (hM 0))]
    exact hM _

/-- **Cut-off in time.** For `u ∈ W^{2,1}_p(Ω × (a, b))` and a smooth `η` with
`tsupport η ⊆ (a, b)`, `η(t) u ∈ W^{2,1}_p(Ω × ℝ)` with the Leibniz derivatives. -/
theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev.mul_timeCutoff
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a b : ℝ} {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ Ioo a b) {M₀ M₁ : ℝ}
    (hM₀ : ∀ t, |η t| ≤ M₀) (hM₁ : ∀ t, |deriv η t| ≤ M₁) {u ut : 𝕏 → ℂ}
    {ux : Fin n → 𝕏 → ℂ} {uxx : Fin n → Fin n → 𝕏 → ℂ}
    (h : IsW21pSobolev p (Ω ×ˢ Ioo a b) u ut ux uxx) :
    IsW21pSobolev p (Ω ×ˢ univ) (fun y => η y.2 • u y)
      (fun y => η y.2 • ut y + deriv η y.2 • u y) (fun i y => η y.2 • ux i y)
      (fun i j y => η y.2 • uxx i j y) := by
  obtain ⟨hu, hux, huxx, hut, hdu, hdux, hdt⟩ := h
  have hd : Differentiable ℝ η := hη.differentiable (by simp)
  have hdc : Continuous (deriv η) := hη.continuous_deriv (by simp)
  have hψ : ContDiff ℝ ∞ (fun y : 𝕏 => η y.2) := hη.comp contDiff_snd
  have hint := opens_interior_prod_Ioo (n := n) hΩ a b
  rw [hint] at hdu hdux hdt
  have hz : ∀ y : 𝕏, y.2 ∉ tsupport η → η y.2 = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport hy
  have hz' : ∀ y : 𝕏, y.2 ∉ tsupport η → deriv η y.2 = 0 := fun y hy =>
    deriv_of_notMem_tsupport hy
  have hL {f : 𝕏 → ℂ} (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ Ioo a b)))
      {M : ℝ} (hM : ∀ t, |η t| ≤ M) :
      MemLp (fun y : 𝕏 => η y.2 • f y) (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ univ)) :=
    lt_of_le_of_lt (eLpNorm_smul_timeCutoff_le hΩ hη.continuous hηs hM hf.aestronglyMeasurable _)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  have hL' {f : 𝕏 → ℂ} (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ Ioo a b))) :
      MemLp (fun y : 𝕏 => deriv η y.2 • f y) (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ univ)) :=
    lt_of_le_of_lt (eLpNorm_smul_timeCutoff_le hΩ hdc
      ((tsupport_deriv_subset (𝕜 := ℝ) (f := η)).trans hηs) hM₁ hf.aestronglyMeasurable _)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  have hsp (i : Fin n) (y : 𝕏) :
      fderiv ℝ (fun y : 𝕏 => η y.2) y ((EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) : 𝕏) = 0 := by
    rw [fderiv_comp_snd_apply hd]; simp
  have htm (y : 𝕏) :
      fderiv ℝ (fun y : 𝕏 => η y.2) y (((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) : 𝕏) =
        deriv η y.2 := by
    rw [fderiv_comp_snd_apply hd]; simp
  refine ⟨hL hu hM₀, fun i => hL (hux i) hM₀, fun i j => hL (huxx i j) hM₀,
    ?_, fun i => ?_, fun i j => ?_, ?_⟩
  · have h1 := hL hut hM₀
    have h2 := hL' hu
    exact (h1.add h2 : MemLp ((fun y : 𝕏 => η y.2 • ut y) + fun y => deriv η y.2 • u y) _ _)
  · refine hasWeakLineDerivOn_prod_univ hΩ hηs ?_ (fun y hy => by simp [hz y hy])
      (fun y hy => by simp [hz y hy])
    refine ((hdu i).contDiff_smul hψ).congr_ae_deriv (Eventually.of_forall fun y => ?_)
    simp [hsp i y]
  · refine hasWeakLineDerivOn_prod_univ hΩ hηs ?_ (fun y hy => by simp [hz y hy])
      (fun y hy => by simp [hz y hy])
    refine ((hdux i j).contDiff_smul hψ).congr_ae_deriv (Eventually.of_forall fun y => ?_)
    simp [hsp j y]
  · refine hasWeakLineDerivOn_prod_univ hΩ hηs ?_ (fun y hy => by simp [hz y hy])
      (fun y hy => by simp [hz y hy, hz' y hy])
    refine (hdt.contDiff_smul hψ).congr_ae_deriv (Eventually.of_forall fun y => ?_)
    simp [htm y]

/-! ### The time cut-off of the extension -/

/-- `χ(s) = smoothTransition(2 s + 1)`: zero for `s ≤ -1/2`, one for `s ≥ 0`. -/
def stepUp (s : ℝ) : ℝ := Real.smoothTransition (2 * s + 1)

/-- The time cut-off `η(t) = χ(t/T₀) χ((T − t)/T₀)`. -/
def timeCutoff (T₀ T t : ℝ) : ℝ := stepUp (t / T₀) * stepUp ((T - t) / T₀)

theorem contDiff_stepUp : ContDiff ℝ ∞ stepUp :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

theorem contDiff_timeCutoff (T₀ T : ℝ) : ContDiff ℝ ∞ (timeCutoff T₀ T) :=
  (contDiff_stepUp.comp (contDiff_id.div_const T₀)).mul
    (contDiff_stepUp.comp ((contDiff_const.sub contDiff_id).div_const T₀))

theorem stepUp_eq_one {s : ℝ} (hs : 0 ≤ s) : stepUp s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem stepUp_eq_zero {s : ℝ} (hs : s ≤ -1 / 2) : stepUp s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem abs_stepUp_le (s : ℝ) : |stepUp s| ≤ 1 := by
  unfold stepUp
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem hasDerivAt_stepUp (s : ℝ) :
    HasDerivAt stepUp (deriv Real.smoothTransition (2 * s + 1) * 2) s := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * s + 1) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).add_const 1
  exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp s h1

theorem timeCutoff_eq_one {T₀ T t : ℝ} (hT₀ : 0 < T₀) (ht : t ∈ Icc 0 T) :
    timeCutoff T₀ T t = 1 := by
  rw [timeCutoff, stepUp_eq_one (div_nonneg ht.1 hT₀.le),
    stepUp_eq_one (div_nonneg (by linarith [ht.2]) hT₀.le), one_mul]

theorem abs_timeCutoff_le (T₀ T t : ℝ) : |timeCutoff T₀ T t| ≤ 1 := by
  rw [timeCutoff, abs_mul]
  calc |stepUp (t / T₀)| * |stepUp ((T - t) / T₀)| ≤ 1 * 1 :=
        mul_le_mul (abs_stepUp_le _) (abs_stepUp_le _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem tsupport_timeCutoff_subset {T₀ T : ℝ} (hT₀ : 0 < T₀) :
    tsupport (timeCutoff T₀ T) ⊆ Icc (-T₀ / 2) (T + T₀ / 2) := by
  refine closure_minimal (fun t ht => ?_) isClosed_Icc
  have ht' : timeCutoff T₀ T t ≠ 0 := ht
  rw [timeCutoff] at ht'
  constructor
  · by_contra h
    have h' : t / T₀ ≤ -1 / 2 := by
      rw [div_le_iff₀ hT₀]; linarith
    exact ht' (by rw [stepUp_eq_zero h', zero_mul])
  · by_contra h
    have h' : (T - t) / T₀ ≤ -1 / 2 := by
      rw [div_le_iff₀ hT₀]; linarith
    exact ht' (by rw [stepUp_eq_zero h', mul_zero])

theorem tsupport_timeCutoff_subset_Ioo {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : T₀ ≤ T) :
    tsupport (timeCutoff T₀ T) ⊆ Ioo (-T) (3 * T) := fun t ht => by
  have h := tsupport_timeCutoff_subset (T := T) hT₀ ht
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **The derivative of the time cut-off is `O(1/T₀)`, uniformly in `T`.** -/
theorem abs_deriv_timeCutoff_le {T₀ : ℝ} (hT₀ : 0 < T₀) {B : ℝ}
    (hB : ∀ τ, ‖deriv Real.smoothTransition τ‖ ≤ B) (T t : ℝ) :
    |deriv (timeCutoff T₀ T) t| ≤ 4 * B / T₀ := by
  have h1 : HasDerivAt (fun t => stepUp (t / T₀))
      (deriv Real.smoothTransition (2 * (t / T₀) + 1) * 2 * (1 / T₀)) t :=
    HasDerivAt.comp (h₂ := stepUp) (h := fun t => t / T₀) t (hasDerivAt_stepUp (t / T₀))
      (by simpa using (hasDerivAt_id t).div_const T₀)
  have h2 : HasDerivAt (fun t => stepUp ((T - t) / T₀))
      (deriv Real.smoothTransition (2 * ((T - t) / T₀) + 1) * 2 * (-1 / T₀)) t :=
    HasDerivAt.comp (h₂ := stepUp) (h := fun t => (T - t) / T₀) t
      (hasDerivAt_stepUp ((T - t) / T₀))
      (by simpa [neg_div] using ((hasDerivAt_id t).const_sub T).div_const T₀)
  have h := (h1.mul h2).deriv
  have hfun : ((fun t => stepUp (t / T₀)) * fun t => stepUp ((T - t) / T₀)) =
      timeCutoff T₀ T := rfl
  rw [hfun] at h
  rw [h]
  have hB1 := hB (2 * (t / T₀) + 1)
  have hB2 := hB (2 * ((T - t) / T₀) + 1)
  rw [Real.norm_eq_abs] at hB1 hB2
  have hs1 := abs_stepUp_le (t / T₀)
  have hs2 := abs_stepUp_le ((T - t) / T₀)
  have hinv : 0 < 1 / T₀ := by positivity
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB1
  calc |deriv Real.smoothTransition (2 * (t / T₀) + 1) * 2 * (1 / T₀) * stepUp ((T - t) / T₀) +
        stepUp (t / T₀) * (deriv Real.smoothTransition (2 * ((T - t) / T₀) + 1) * 2 *
          (-1 / T₀))|
      ≤ |deriv Real.smoothTransition (2 * (t / T₀) + 1)| * 2 * (1 / T₀) *
          |stepUp ((T - t) / T₀)| + |stepUp (t / T₀)| *
          (|deriv Real.smoothTransition (2 * ((T - t) / T₀) + 1)| * 2 * (1 / T₀)) := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hinv,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), show -1 / T₀ = -(1 / T₀) by ring, abs_neg,
          abs_of_pos hinv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ B * 2 * (1 / T₀) * 1 + 1 * (B * 2 * (1 / T₀)) := by gcongr
    _ = 4 * B / T₀ := by ring

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end
