/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.WeakToStrong
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.LineChainRule
import TauCeti.Analysis.Sobolev.Leibniz

/-!
# Spatial changes of variables and spatial factors in `W^{2,1}_p` (internal)

On `ℝⁿ × ℝ`, `IsW21Weak O u ut ux uxx` records the weak derivatives of Chen's class
`IsW21pSobolev` on an open set `O` (without the `L^p` conditions): `D_i u = ux i`,
`D_j D_i u = uxx i j`, `D_t u = ut`. Two operations preserve it.

* Multiplication by a spatial factor `ψ(x)` of class `C²` (`IsW21Weak.smul_space`), with the
  Leibniz derivatives `D_i (ψ u) = ψ D_i u + D_i ψ u` and
  `D_j D_i (ψ u) = ψ D_j D_i u + D_j ψ D_i u + D_i ψ D_j u + D_j D_i ψ u`.
* A spatial change of variables `(y, t) ↦ (F y, t)` with `F` of class `C²`, injective and with
  invertible derivative (`IsW21Weak.comp_spaceMap`), with the chain rule
  `D_k (u ∘ F) = ∑ᵢ ∂_k Fᵢ (D_i u) ∘ F` and
  `D_l D_k (u ∘ F) = ∑ᵢ (∂_k Fᵢ ∑ⱼ ∂_l Fⱼ (D_j D_i u) ∘ F + ∂_l ∂_k Fᵢ (D_i u) ∘ F)`.

The class has no mixed derivative `D_t D_x`, so the chain rule is the directional one of
`LineChainRule.lean`.

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Definition 1.1.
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

/-- The weak derivatives of the class `W^{2,1}_p` on an open set `O`, without integrability. -/
def IsW21Weak (O : Opens 𝕏) (u ut : 𝕏 → ℂ) (ux : Fin n → 𝕏 → ℂ)
    (uxx : Fin n → Fin n → 𝕏 → ℂ) : Prop :=
  (∀ i, HasWeakLineDerivOn volume O u (ux i) (EuclideanSpace.single i 1, 0)) ∧
    (∀ i j, HasWeakLineDerivOn volume O (ux i) (uxx i j) (EuclideanSpace.single j 1, 0)) ∧
    HasWeakLineDerivOn volume O u ut (0, 1)

theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev.isW21Weak
    {p : ℝ} {Q : Set 𝕏} {u ut : 𝕏 → ℂ} {ux : Fin n → 𝕏 → ℂ}
    {uxx : Fin n → Fin n → 𝕏 → ℂ} (h : IsW21pSobolev p Q u ut ux uxx) :
    IsW21Weak ⟨interior Q, isOpen_interior⟩ u ut ux uxx :=
  ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem IsW21Weak.mono {O O' : Opens 𝕏} {u ut : 𝕏 → ℂ} {ux : Fin n → 𝕏 → ℂ}
    {uxx : Fin n → Fin n → 𝕏 → ℂ} (h : IsW21Weak O u ut ux uxx) (hO : O' ≤ O) :
    IsW21Weak O' u ut ux uxx :=
  ⟨fun i => (h.1 i).mono hO, fun i j => (h.2.1 i j).mono hO, h.2.2.mono hO⟩

/-- The spatial partial derivative `D_i ψ`. -/
def sd (ψ : 𝔼 → ℝ) (i : Fin n) (x : 𝔼) : ℝ := fderiv ℝ ψ x (EuclideanSpace.single i 1)

/-- The entries `∂_k F_i` of the Jacobian matrix. -/
def jac (F : 𝔼 → 𝔼) (k i : Fin n) (y : 𝔼) : ℝ := sd (fun y => F y i) k y

/-- The spatial change of variables `(y, t) ↦ (F y, t)`. -/
def spaceMap (F : 𝔼 → 𝔼) (z : 𝕏) : 𝕏 := (F z.1, z.2)

theorem contDiffOn_sd {A : Set 𝔼} (hA : IsOpen A) {ψ : 𝔼 → ℝ} (hψ : ContDiffOn ℝ 2 ψ A)
    (i : Fin n) : ContDiffOn ℝ 1 (sd ψ i) A :=
  (hψ.fderiv_of_isOpen hA (m := 1) (by norm_num)).clm_apply contDiffOn_const

theorem contDiffOn_component {A : Set 𝔼} {F : 𝔼 → 𝔼} {m : WithTop ℕ∞}
    (hF : ContDiffOn ℝ m F A) (i : Fin n) : ContDiffOn ℝ m (fun y => F y i) A :=
  (EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ).contDiff.comp_contDiffOn hF

theorem fderiv_comp_fst_apply {ψ : 𝔼 → ℝ} {z : 𝕏} (hψ : DifferentiableAt ℝ ψ z.1) (v : 𝕏) :
    fderiv ℝ (fun z : 𝕏 => ψ z.1) z v = fderiv ℝ ψ z.1 v.1 := by
  rw [HasFDerivAt.fderiv (f := fun z : 𝕏 => ψ z.1) (hψ.hasFDerivAt.comp z hasFDerivAt_fst)]
  simp

theorem fderiv_apply_single_eq_sum {F : 𝔼 → 𝔼} {y : 𝔼} (hF : DifferentiableAt ℝ F y)
    (k : Fin n) : fderiv ℝ F y (EuclideanSpace.single k 1) =
      ∑ i, jac F k i y • EuclideanSpace.single i (1 : ℝ) := by
  have hall : ∀ m, fderiv ℝ (fun y => F y m) y =
      (EuclideanSpace.proj m : 𝔼 →L[ℝ] ℝ).comp (fderiv ℝ F y) := fun m =>
    ((EuclideanSpace.proj m : 𝔼 →L[ℝ] ℝ).hasFDerivAt.comp y hF.hasFDerivAt).fderiv
  ext m
  simp [jac, sd, hall, Pi.single_apply]

theorem hasFDerivAt_spaceMap {F : 𝔼 → 𝔼} {z : 𝕏} (hF : DifferentiableAt ℝ F z.1) :
    HasFDerivAt (spaceMap F) ((fderiv ℝ F z.1).prodMap (ContinuousLinearMap.id ℝ ℝ)) z :=
  hF.hasFDerivAt.prodMap z (hasFDerivAt_id z.2)

theorem det_fderiv_spaceMap {F : 𝔼 → 𝔼} {z : 𝕏} (hF : DifferentiableAt ℝ F z.1) :
    (fderiv ℝ (spaceMap F) z).det = (fderiv ℝ F z.1).det := by
  rw [(hasFDerivAt_spaceMap hF).fderiv]
  change LinearMap.det _ = LinearMap.det _
  rw [ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]
  simp

/-- **Leibniz rule with a spatial `C²` factor.** -/
theorem IsW21Weak.smul_space {O : Opens 𝕏} {A : Set 𝔼} (hA : IsOpen A)
    (hOA : ∀ z ∈ (O : Set 𝕏), z.1 ∈ A) {ψ : 𝔼 → ℝ} (hψ : ContDiffOn ℝ 2 ψ A)
    {u ut : 𝕏 → ℂ} {ux : Fin n → 𝕏 → ℂ} {uxx : Fin n → Fin n → 𝕏 → ℂ}
    (h : IsW21Weak O u ut ux uxx) :
    IsW21Weak O (fun z => ψ z.1 • u z) (fun z => ψ z.1 • ut z)
      (fun i z => ψ z.1 • ux i z + sd ψ i z.1 • u z)
      (fun i j z => ψ z.1 • uxx i j z + sd ψ j z.1 • ux i z +
        (sd ψ i z.1 • ux j z + sd (sd ψ i) j z.1 • u z)) := by
  obtain ⟨hdu, hdux, hdt⟩ := h
  have hd1 : ∀ i, ContDiffOn ℝ 1 (sd ψ i) A := fun i => contDiffOn_sd hA hψ i
  have hdiff : ∀ {φ : 𝔼 → ℝ} {m : WithTop ℕ∞}, ContDiffOn ℝ m φ A → m ≠ 0 →
      ∀ x ∈ A, DifferentiableAt ℝ φ x := fun hφ hm x hx =>
    (hφ.differentiableOn hm x hx).differentiableAt (hA.mem_nhds hx)
  have hlift : ∀ {φ : 𝔼 → ℝ} {m : WithTop ℕ∞}, ContDiffOn ℝ m φ A →
      ContDiffOn ℝ m (fun z : 𝕏 => φ z.1) O := fun hφ =>
    hφ.comp contDiffOn_fst fun z hz => hOA z hz
  have hae : ∀ {f g : 𝕏 → ℂ}, (∀ z ∈ (O : Set 𝕏), f z = g z) →
      f =ᵐ[volume.restrict (O : Set 𝕏)] g := fun hfg =>
    (ae_restrict_mem O.isOpen.measurableSet).mono fun z hz => hfg z hz
  have hsp : ∀ {φ : 𝔼 → ℝ} (z : 𝕏), DifferentiableAt ℝ φ z.1 → ∀ i,
      fderiv ℝ (fun z : 𝕏 => φ z.1) z ((EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) : 𝕏) =
        sd φ i z.1 := fun z hz i => by
    rw [fderiv_comp_fst_apply hz]; rfl
  have htm : ∀ {φ : 𝔼 → ℝ} (z : 𝕏), DifferentiableAt ℝ φ z.1 →
      fderiv ℝ (fun z : 𝕏 => φ z.1) z (((0 : 𝔼), (1 : ℝ)) : 𝕏) = 0 := fun z hz => by
    rw [fderiv_comp_fst_apply hz]; simp
  refine ⟨fun i => ?_, fun i j => ?_, ?_⟩
  · refine ((hdu i).contDiffOn_smul_of_ne_zero (hlift hψ) (by norm_num)).congr_ae_deriv
      (hae fun z hz => ?_)
    rw [hsp z (hdiff hψ (by norm_num) _ (hOA z hz)) i]
  · have h1 := (hdux i j).contDiffOn_smul_of_ne_zero (hlift hψ) (by norm_num)
    have h2 := (hdu j).contDiffOn_smul_of_ne_zero (hlift (hd1 i)) one_ne_zero
    refine (h1.add h2).congr_ae_deriv (hae fun z hz => ?_)
    simp only [Pi.add_apply]
    rw [hsp z (hdiff hψ (by norm_num) _ (hOA z hz)) j,
      hsp z (hdiff (hd1 i) one_ne_zero _ (hOA z hz)) j]
  · refine (hdt.contDiffOn_smul_of_ne_zero (hlift hψ) (by norm_num)).congr_ae_deriv
      (hae fun z hz => ?_)
    rw [htm z (hdiff hψ (by norm_num) _ (hOA z hz))]
    simp

/-- **Chain rule for a spatial `C²` change of variables.** -/
theorem IsW21Weak.comp_spaceMap {A B : Set 𝔼} (hA : IsOpen A) (hB : IsOpen B) {F : 𝔼 → 𝔼}
    (hF : ContDiffOn ℝ 2 F A) (hinj : InjOn F A) (hdet : ∀ y ∈ A, (fderiv ℝ F y).det ≠ 0)
    (hmaps : MapsTo F A B) {u ut : 𝕏 → ℂ} {ux : Fin n → 𝕏 → ℂ}
    {uxx : Fin n → Fin n → 𝕏 → ℂ}
    (h : IsW21Weak ⟨B ×ˢ univ, hB.prod isOpen_univ⟩ u ut ux uxx) :
    IsW21Weak ⟨A ×ˢ univ, hA.prod isOpen_univ⟩ (fun z => u (spaceMap F z))
      (fun z => ut (spaceMap F z)) (fun k z => ∑ i, jac F k i z.1 • ux i (spaceMap F z))
      (fun k l z => ∑ i, (jac F k i z.1 • ∑ j, jac F l j z.1 • uxx i j (spaceMap F z) +
        sd (jac F k i) l z.1 • ux i (spaceMap F z))) := by
  obtain ⟨hdu, hdux, hdt⟩ := h
  set UA : Opens 𝕏 := ⟨A ×ˢ univ, hA.prod isOpen_univ⟩
  set UB : Opens 𝕏 := ⟨B ×ˢ univ, hB.prod isOpen_univ⟩
  have hFd : ∀ y ∈ A, DifferentiableAt ℝ F y := fun y hy =>
    (hF.differentiableOn (by norm_num) y hy).differentiableAt (hA.mem_nhds hy)
  have hG : ContDiffOn ℝ 1 (spaceMap F) UA :=
    ((hF.of_le (by norm_num)).comp contDiffOn_fst
      (fun z hz => (mem_prod.1 hz).1 : MapsTo Prod.fst (A ×ˢ univ) A)).prodMk contDiffOn_snd
  have hGinj : InjOn (spaceMap F) UA := fun z hz z' hz' hzz => by
    simp only [spaceMap, Prod.mk.injEq] at hzz
    exact Prod.ext (hinj hz.1 hz'.1 hzz.1) hzz.2
  have hGdet : ∀ z ∈ (UA : Set 𝕏), (fderiv ℝ (spaceMap F) z).det ≠ 0 := fun z hz => by
    rw [det_fderiv_spaceMap (hFd _ hz.1)]; exact hdet _ hz.1
  have hGmaps : MapsTo (spaceMap F) UA UB := fun z hz =>
    mem_prod.2 ⟨hmaps (mem_prod.1 hz).1, mem_univ _⟩
  have hjac : ∀ k i, ContDiffOn ℝ 1 (jac F k i) A := fun k i =>
    contDiffOn_sd hA (contDiffOn_component hF i) k
  have hjacc : ∀ k i, ContinuousOn (fun z : 𝕏 => jac F k i z.1) UA := fun k i =>
    (hjac k i).continuousOn.comp continuousOn_fst fun z hz => hz.1
  have hsp : ∀ z ∈ (UA : Set 𝕏), ∀ k,
      fderiv ℝ (spaceMap F) z ((EuclideanSpace.single k (1 : ℝ), (0 : ℝ)) : 𝕏) =
        ∑ i, jac F k i z.1 • ((EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) : 𝕏) := by
    intro z hz k
    rw [(hasFDerivAt_spaceMap (hFd _ hz.1)).fderiv]
    simp only [ContinuousLinearMap.coe_prodMap', Prod.map_apply]
    rw [fderiv_apply_single_eq_sum (hFd _ hz.1) k]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hfirst : ∀ k, HasWeakLineDerivOn volume UA (fun z => u (spaceMap F z))
      (fun z => ∑ i, jac F k i z.1 • ux i (spaceMap F z))
      ((EuclideanSpace.single k (1 : ℝ), (0 : ℝ)) : 𝕏) := fun k =>
    hasWeakLineDerivOn_comp_of_fderiv_apply_eq_sum hG hGinj hGdet hGmaps
      hdt.locallyIntegrableOn hdu (hjacc k) fun z hz => hsp z hz k
  have hsecond : ∀ i l, HasWeakLineDerivOn volume UA (fun z => ux i (spaceMap F z))
      (fun z => ∑ j, jac F l j z.1 • uxx i j (spaceMap F z))
      ((EuclideanSpace.single l (1 : ℝ), (0 : ℝ)) : 𝕏) := fun i l =>
    hasWeakLineDerivOn_comp_of_fderiv_apply_eq_sum hG hGinj hGdet hGmaps
      (hdu i).locallyIntegrableOn_deriv (hdux i) (hjacc l) fun z hz => hsp z hz l
  refine ⟨hfirst, fun k l => ?_, ?_⟩
  · have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasWeakLineDerivOn volume UA
        (fun z => jac F k i z.1 • ux i (spaceMap F z))
        (fun z => jac F k i z.1 • ∑ j, jac F l j z.1 • uxx i j (spaceMap F z) +
          sd (jac F k i) l z.1 • ux i (spaceMap F z))
        ((EuclideanSpace.single l (1 : ℝ), (0 : ℝ)) : 𝕏) := by
      intro i _
      have hc : ContDiffOn ℝ 1 (fun z : 𝕏 => jac F k i z.1) UA :=
        (hjac k i).comp contDiffOn_fst fun z hz => (mem_prod.1 hz).1
      refine ((hsecond i l).contDiffOn_smul_of_ne_zero hc one_ne_zero).congr_ae_deriv
        ((ae_restrict_mem UA.isOpen.measurableSet).mono fun z hz => ?_)
      have hd : DifferentiableAt ℝ (jac F k i) z.1 :=
        ((hjac k i).differentiableOn one_ne_zero _ hz.1).differentiableAt (hA.mem_nhds hz.1)
      beta_reduce
      rw [fderiv_comp_fst_apply hd]
      rfl
    refine (HasWeakLineDerivOn.sum _ hterm).congr_ae ?_ |>.congr_ae_deriv ?_ <;>
      exact Eventually.of_forall fun z => by simp
  · refine (hasWeakLineDerivOn_comp_of_fderiv_apply_eq_sum (ι := Fin 1) (b := fun _ => (0, 1))
      (g' := fun _ => ut) (c := fun _ _ => 1) hG hGinj hGdet hGmaps hdt.locallyIntegrableOn
      (fun _ => hdt) (fun _ => continuousOn_const) fun z hz => ?_).congr_ae_deriv
      (Eventually.of_forall fun z => by simp)
    rw [(hasFDerivAt_spaceMap (hFd _ hz.1)).fderiv]
    simp

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end

end
