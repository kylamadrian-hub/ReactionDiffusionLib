/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.ChartFamily

/-!
# `L^q` bounds for the operations of a boundary chart (internal)

Bounds for the sum `W21Fam.fnorm` of the `L^q` norms of the components of a family under
multiplication by a spatial factor (`W21Fam.fnorm_smulSpace_le`) and under a spatial change of
variables on `S × ℝ`, where `S` carries bounds of the Jacobian entries, of their derivatives and
a lower bound of the Jacobian determinant (`W21Fam.fnorm_comp_le`). The change of variables
formula enters through `MeasureTheory.eLpNorm_comp_restrict_le`.

## References

* See also L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.Bounded

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ContDiff

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

namespace W21Fam

theorem image_spaceMap_prod (F : 𝔼 → 𝔼) (S : Set 𝔼) :
    spaceMap F '' (S ×ˢ (univ : Set ℝ)) = (F '' S) ×ˢ (univ : Set ℝ) := by
  ext ⟨y, t⟩
  simp only [mem_image, mem_prod, mem_univ, and_true, spaceMap, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨x, s, hx, rfl, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, t, hx, rfl, rfl⟩

/-- **Change of variables bound for one term.** -/
theorem eLpNorm_coef_comp_le {A S : Set 𝔼} (hA : IsOpen A) (hS : MeasurableSet S)
    (hSA : S ⊆ A) {F : 𝔼 → 𝔼} (hF : DifferentiableOn ℝ F A) (hinj : InjOn F A) {c : ℝ}
    (hc : 0 < c) (hdet : ∀ x ∈ S, c ≤ |(fderiv ℝ F x).det|) {a : 𝕏 → ℝ}
    (ham : ContinuousOn a (A ×ˢ (univ : Set ℝ))) {M : ℝ≥0}
    (ha : ∀ z ∈ S ×ˢ (univ : Set ℝ), |a z| ≤ M)
    {g : 𝕏 → ℂ} (hg : AEStronglyMeasurable g (volume.restrict ((F '' S) ×ˢ (univ : Set ℝ))))
    (q : ℝ≥0∞) :
    eLpNorm (fun z => a z • g (spaceMap F z)) q (volume.restrict (S ×ˢ (univ : Set ℝ))) ≤
      M * ((ENNReal.ofReal c)⁻¹ ^ (1 / q).toReal *
        eLpNorm g q (volume.restrict ((F '' S) ×ˢ (univ : Set ℝ)))) := by
  have hO : IsOpen (A ×ˢ (univ : Set ℝ)) := hA.prod isOpen_univ
  have hsub : S ×ˢ (univ : Set ℝ) ⊆ A ×ˢ (univ : Set ℝ) := prod_mono hSA le_rfl
  have hSm : MeasurableSet (S ×ˢ (univ : Set ℝ)) := hS.prod MeasurableSet.univ
  have hFd : ∀ x ∈ A, DifferentiableAt ℝ F x := fun x hx =>
    (hF x hx).differentiableAt (hA.mem_nhds hx)
  have hGd : DifferentiableOn ℝ (spaceMap F) (A ×ˢ (univ : Set ℝ)) := fun z hz =>
    ((hasFDerivAt_spaceMap (hFd _ hz.1)).differentiableAt).differentiableWithinAt
  have hGinj : InjOn (spaceMap F) (S ×ˢ (univ : Set ℝ)) := fun z hz z' hz' hzz => by
    simp only [spaceMap, Prod.mk.injEq] at hzz
    exact Prod.ext (hinj (hSA hz.1) (hSA hz'.1) hzz.1) hzz.2
  have hGdet : ∀ z ∈ S ×ˢ (univ : Set ℝ), c ≤ |(fderiv ℝ (spaceMap F) z).det| :=
    fun z hz => by
    rw [det_fderiv_spaceMap (hFd _ (hSA hz.1))]; exact hdet _ hz.1
  have hmap := map_restrict_le_smul_restrict_image_of_differentiableOn volume hO hGd hGinj hsub
    hSm hc hGdet
  rw [image_spaceMap_prod] at hmap
  have hGae : AEMeasurable (spaceMap F) (volume.restrict (S ×ˢ (univ : Set ℝ))) :=
    (hGd.continuousOn.mono hsub).aemeasurable hSm
  have hgG : AEStronglyMeasurable (fun z => g (spaceMap F z))
      (volume.restrict (S ×ˢ (univ : Set ℝ))) :=
    (hg.mono_ac (Measure.absolutelyContinuous_of_le_smul hmap)).comp_aemeasurable hGae
  refine (eLpNorm_smul_le_of_ae_le ((ham.mono hsub).aestronglyMeasurable hSm) hgG
    ((ae_restrict_iff' hSm).2 (Eventually.of_forall ha)) q).trans ?_
  gcongr
  have key := eLpNorm_comp_restrict_le (μ := volume) (p := q) hO hGd hGinj hsub hSm hc hGdet g
  rwa [image_spaceMap_prod] at key

theorem eLpNorm_fun_add_le {μ : Measure 𝕏} {q : ℝ≥0∞} (hq : 1 ≤ q) (f g : 𝕏 → ℂ) :
    eLpNorm (fun z => f z + g z) q μ ≤ eLpNorm f q μ + eLpNorm g q μ :=
  eLpNorm_add_le hq

theorem eLpNorm_fun_sum_le {μ : Measure 𝕏} {q : ℝ≥0∞} (hq : 1 ≤ q) {ι : Type*} [Fintype ι]
    (T : ι → 𝕏 → ℂ) : eLpNorm (fun z => ∑ i, T i z) q μ ≤ ∑ i, eLpNorm (T i) q μ := by
  have h := eLpNorm_sum_le (s := Finset.univ) (f := T) (μ := μ) hq
  rwa [Finset.sum_fn] at h

/-- One term of the Leibniz formulas. -/
theorem eLpNorm_space_smul_le {μ : Measure 𝕏} {a : 𝔼 → ℝ} (ha : Continuous a) {M : ℝ≥0}
    (haM : ∀ x, |a x| ≤ M) {g : 𝕏 → ℂ} (hg : AEStronglyMeasurable g μ) (q : ℝ≥0∞) :
    eLpNorm (fun z => a z.1 • g z) q μ ≤ M * eLpNorm g q μ :=
  eLpNorm_smul_le_of_ae_le (ha.comp continuous_fst).aestronglyMeasurable hg
    (Eventually.of_forall fun z => haM z.1) q

/-- All components of a family are almost everywhere strongly measurable. -/
def AEMeas (μ : Measure 𝕏) (f : W21Fam n) : Prop :=
  AEStronglyMeasurable f.u μ ∧ AEStronglyMeasurable f.ut μ ∧
    (∀ i, AEStronglyMeasurable (f.ux i) μ) ∧ ∀ i j, AEStronglyMeasurable (f.uxx i j) μ

/-- **Bound for a spatial factor.** -/
theorem fnorm_smulSpace_le {μ : Measure 𝕏} {q : ℝ≥0∞} (hq : 1 ≤ q) {f : W21Fam n}
    (hf : f.AEMeas μ) {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ 2 ψ) {M : ℝ≥0} (h0 : ∀ x, |ψ x| ≤ M)
    (h1 : ∀ i x, |sd ψ i x| ≤ M) (h2 : ∀ i j x, |sd (sd ψ i) j x| ≤ M) :
    (f.smulSpace ψ).fnorm q μ ≤ ncomp n * (4 * (M * f.fnorm q μ)) := by
  obtain ⟨hu, hut, hux, huxx⟩ := hf
  have hsd : ∀ i, ContDiff ℝ 1 (sd ψ i) := fun i =>
    (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have c0 : Continuous ψ := hψ.continuous
  have c1 : ∀ i, Continuous (sd ψ i) := fun i => (hsd i).continuous
  have c2 : ∀ i j, Continuous (sd (sd ψ i) j) := fun i j =>
    ((hsd i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  set N := f.fnorm q μ
  have hT : ∀ {a : 𝔼 → ℝ} {g : 𝕏 → ℂ}, Continuous a → (∀ x, |a x| ≤ M) →
      AEStronglyMeasurable g μ → eLpNorm g q μ ≤ N →
      eLpNorm (fun z => a z.1 • g z) q μ ≤ M * N := fun ha haM hg hgN =>
    (eLpNorm_space_smul_le ha haM hg q).trans (by gcongr)
  have hM1 : M * N ≤ 4 * (M * N) := le_mul_of_one_le_left zero_le (by norm_num)
  refine fnorm_le_of_forall ?_ ?_ (fun i => ?_) (fun i j => ?_)
  · exact (hT c0 h0 hu (eLpNorm_u_le_fnorm q μ f)).trans hM1
  · exact (hT c0 h0 hut (eLpNorm_ut_le_fnorm q μ f)).trans hM1
  · refine (eLpNorm_fun_add_le hq _ _).trans ?_
    calc _ ≤ M * N + M * N := add_le_add (hT c0 h0 (hux i) (eLpNorm_ux_le_fnorm q μ f i))
          (hT (c1 i) (h1 i) hu (eLpNorm_u_le_fnorm q μ f))
      _ ≤ 4 * (M * N) := by
          rw [← two_mul]; gcongr; norm_num
  · refine (eLpNorm_fun_add_le hq _ _).trans ?_
    refine (add_le_add (eLpNorm_fun_add_le hq _ _) (eLpNorm_fun_add_le hq _ _)).trans ?_
    calc _ ≤ M * N + M * N + (M * N + M * N) :=
          add_le_add (add_le_add (hT c0 h0 (huxx i j) (eLpNorm_uxx_le_fnorm q μ f i j))
            (hT (c1 j) (h1 j) (hux i) (eLpNorm_ux_le_fnorm q μ f i)))
            (add_le_add (hT (c1 i) (h1 i) (hux j) (eLpNorm_ux_le_fnorm q μ f j))
              (hT (c2 i j) (h2 i j) hu (eLpNorm_u_le_fnorm q μ f)))
      _ = 4 * (M * N) := by ring

/-- **Bound for a spatial change of variables on `S × ℝ`.** -/
theorem fnorm_comp_le {A S : Set 𝔼} (hA : IsOpen A) (hS : MeasurableSet S) (hSA : S ⊆ A)
    {F : 𝔼 → 𝔼} (hF : ContDiffOn ℝ 2 F A) (hinj : InjOn F A) {c : ℝ} (hc : 0 < c)
    (hdet : ∀ x ∈ S, c ≤ |(fderiv ℝ F x).det|) {M : ℝ≥0}
    (hJ : ∀ x ∈ S, ∀ k i, |jac F k i x| ≤ M) (hJ' : ∀ x ∈ S, ∀ k i l, |sd (jac F k i) l x| ≤ M)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {f : W21Fam n}
    (hf : f.AEMeas (volume.restrict ((F '' S) ×ˢ (univ : Set ℝ)))) :
    (f.comp F).fnorm q (volume.restrict (S ×ˢ (univ : Set ℝ))) ≤
      ncomp n * ((1 + n * M + n * (n * (M * M) + M)) *
        ((ENNReal.ofReal c)⁻¹ ^ (1 / q).toReal *
          f.fnorm q (volume.restrict ((F '' S) ×ˢ (univ : Set ℝ))))) := by
  obtain ⟨hu, hut, hux, huxx⟩ := hf
  have hFd : DifferentiableOn ℝ F A := hF.differentiableOn (by norm_num)
  have hjac : ∀ k i, ContDiffOn ℝ 1 (jac F k i) A := fun k i =>
    contDiffOn_sd hA (contDiffOn_component hF i) k
  have cJ : ∀ k i, ContinuousOn (fun z : 𝕏 => jac F k i z.1) (A ×ˢ (univ : Set ℝ)) :=
    fun k i => (hjac k i).continuousOn.comp continuousOn_fst fun z hz => hz.1
  have cJ' : ∀ k i l, ContinuousOn (fun z : 𝕏 => sd (jac F k i) l z.1)
      (A ×ˢ (univ : Set ℝ)) := fun k i l =>
    (((hjac k i).continuousOn_fderiv_of_isOpen hA le_rfl).clm_apply
      continuousOn_const).comp continuousOn_fst fun z hz => hz.1
  set D := (ENNReal.ofReal c)⁻¹ ^ (1 / q).toReal
  set N := f.fnorm q (volume.restrict ((F '' S) ×ˢ (univ : Set ℝ)))
  set K : ℝ≥0∞ := 1 + n * M + n * (n * (M * M) + M)
  have hT : ∀ {a : 𝕏 → ℝ} {g : 𝕏 → ℂ} {M' : ℝ≥0}, ContinuousOn a (A ×ˢ (univ : Set ℝ)) →
      (∀ z ∈ S ×ˢ (univ : Set ℝ), |a z| ≤ M') →
      AEStronglyMeasurable g (volume.restrict ((F '' S) ×ˢ (univ : Set ℝ))) →
      eLpNorm g q (volume.restrict ((F '' S) ×ˢ (univ : Set ℝ))) ≤ N →
      eLpNorm (fun z => a z • g (spaceMap F z)) q (volume.restrict (S ×ˢ (univ : Set ℝ))) ≤
        M' * (D * N) := fun ha haM hg hgN =>
    (eLpNorm_coef_comp_le hA hS hSA hFd hinj hc hdet ha haM hg q).trans (by gcongr)
  have h1 : ∀ {g : 𝕏 → ℂ},
      AEStronglyMeasurable g (volume.restrict ((F '' S) ×ˢ (univ : Set ℝ))) →
      eLpNorm g q (volume.restrict ((F '' S) ×ˢ (univ : Set ℝ))) ≤ N →
      eLpNorm (fun z => g (spaceMap F z)) q (volume.restrict (S ×ˢ (univ : Set ℝ))) ≤
        K * (D * N) := fun hg hgN => by
    have := hT (a := fun _ => 1) (M' := 1) continuousOn_const (fun _ _ => by simp) hg hgN
    simp only [one_smul, ENNReal.coe_one, one_mul] at this
    exact this.trans (le_mul_of_one_le_left zero_le (le_add_right (le_add_right le_rfl)))
  refine fnorm_le_of_forall (h1 hu (eLpNorm_u_le_fnorm _ _ f))
    (h1 hut (eLpNorm_ut_le_fnorm _ _ f)) (fun k => ?_) (fun k l => ?_)
  · change eLpNorm (fun z => ∑ i, jac F k i z.1 • f.ux i (spaceMap F z)) _ _ ≤ _
    refine (eLpNorm_fun_sum_le hq _).trans ?_
    calc _ ≤ ∑ _i : Fin n, (M : ℝ≥0∞) * (D * N) := Finset.sum_le_sum fun i _ =>
          hT (cJ k i) (fun z hz => hJ z.1 hz.1 k i) (hux i) (eLpNorm_ux_le_fnorm _ _ f i)
      _ = (n * M) * (D * N) := by simp [Finset.sum_const, mul_assoc]
      _ ≤ K * (D * N) := by gcongr; exact le_add_right le_add_self
  · change eLpNorm (fun z => ∑ i, (jac F k i z.1 • ∑ j, jac F l j z.1 •
      f.uxx i j (spaceMap F z) + sd (jac F k i) l z.1 • f.ux i (spaceMap F z))) _ _ ≤ _
    refine (eLpNorm_fun_sum_le hq _).trans ?_
    have hi : ∀ i, eLpNorm (fun z => jac F k i z.1 • ∑ j, jac F l j z.1 •
        f.uxx i j (spaceMap F z) + sd (jac F k i) l z.1 • f.ux i (spaceMap F z)) q
        (volume.restrict (S ×ˢ (univ : Set ℝ))) ≤
        (n * (M * M) + M) * (D * N) := by
      intro i
      refine (eLpNorm_fun_add_le hq _ _).trans ?_
      have he : (fun z => jac F k i z.1 • ∑ j, jac F l j z.1 • f.uxx i j (spaceMap F z)) =
          fun z => ∑ j, (jac F k i z.1 * jac F l j z.1) • f.uxx i j (spaceMap F z) := by
        funext z; rw [Finset.smul_sum]; simp only [smul_smul]
      rw [he, add_mul]
      refine add_le_add ((eLpNorm_fun_sum_le hq _).trans ?_)
        (hT (cJ' k i l) (fun z hz => hJ' z.1 hz.1 k i l) (hux i) (eLpNorm_ux_le_fnorm _ _ f i))
      calc _ ≤ ∑ _j : Fin n, ((M * M : ℝ≥0) : ℝ≥0∞) * (D * N) := Finset.sum_le_sum fun j _ =>
            hT ((cJ k i).mul (cJ l j)) (fun z hz => by
              rw [Pi.mul_apply, abs_mul, NNReal.coe_mul]
              exact mul_le_mul (hJ z.1 hz.1 k i) (hJ z.1 hz.1 l j) (abs_nonneg _) M.2)
              (huxx i j) (eLpNorm_uxx_le_fnorm _ _ f i j)
        _ = n * (M * M) * (D * N) := by simp [Finset.sum_const, mul_assoc]
    calc _ ≤ ∑ _i : Fin n, (n * (M * M) + M) * (D * N) := Finset.sum_le_sum fun i _ => hi i
      _ = n * (n * (M * M) + M) * (D * N) := by simp [Finset.sum_const, mul_assoc]
      _ ≤ K * (D * N) := by gcongr; exact le_add_self

theorem fnorm_indicator {μ : Measure 𝕏} {S : Set 𝕏} (hS : MeasurableSet S) (q : ℝ≥0∞)
    (f : W21Fam n) : (f.indicator S).fnorm q μ = f.fnorm q (μ.restrict S) := by
  simp only [fnorm, indicator, eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]

/-- The constant of `eLpNorm_reflS_le` with `a` normal derivatives. -/
def reflC (q : ℝ≥0∞) (a : ℕ) : ℝ≥0∞ :=
  1 + ∑ j, ‖hlWt a j‖ₑ * ENNReal.ofReal |(hlS j)⁻¹| ^ (1 / q).toReal

/-- A constant for all reflections of a family. -/
def reflR (q : ℝ≥0∞) : ℝ≥0∞ := reflC q 0 + reflC q 1 + reflC q 2

theorem reflC_le_reflR (q : ℝ≥0∞) {a : ℕ} (ha : a ≤ 2) : reflC q a ≤ reflR q := by
  unfold reflR
  interval_cases a
  · exact le_add_right (le_add_right le_rfl)
  · exact le_add_right le_add_self
  · exact le_add_self

theorem nrm_le_one (k i : Fin n) : nrm k i ≤ 1 := by
  unfold nrm; split_ifs <;> simp

/-- **Bound for the reflection.** -/
theorem fnorm_reflect_le (k : Fin n) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ⊤) {f : W21Fam n}
    (hf : f.AEMeas (volume.restrict (spaceHalf k))) :
    (f.reflect k).fnorm q volume ≤
      ncomp n * (reflR q * f.fnorm q (volume.restrict (spaceHalf k))) := by
  obtain ⟨hu, hut, hux, huxx⟩ := hf
  have hT : ∀ {a : ℕ} {g : 𝕏 → ℂ}, a ≤ 2 →
      AEStronglyMeasurable g (volume.restrict (spaceHalf k)) →
      eLpNorm g q (volume.restrict (spaceHalf k)) ≤ f.fnorm q (volume.restrict (spaceHalf k)) →
      eLpNorm (reflS k a g) q volume ≤ reflR q * f.fnorm q (volume.restrict (spaceHalf k)) :=
    fun ha hg hgN => (eLpNorm_reflS_le k _ hq1 hq hg).trans
      (mul_le_mul' (reflC_le_reflR q ha) hgN)
  refine fnorm_le_of_forall (hT (by norm_num) hu (eLpNorm_u_le_fnorm _ _ f))
    (hT (by norm_num) hut (eLpNorm_ut_le_fnorm _ _ f))
    (fun i => hT (by linarith [nrm_le_one k i]) (hux i) (eLpNorm_ux_le_fnorm _ _ f i))
    (fun i j => hT (by linarith [nrm_le_one k i, nrm_le_one k j]) (huxx i j)
      (eLpNorm_uxx_le_fnorm _ _ f i j))

end W21Fam

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end

end
