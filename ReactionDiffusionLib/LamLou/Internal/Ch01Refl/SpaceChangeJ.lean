/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.SpaceChange
import TauCeti.Analysis.Sobolev.Leibniz

/-!
# Spatial changes of variables on a time interval, and the reflection `x₀ ↦ −x₀` (internal)

`IsW21Weak.comp_spaceMap` (`ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.SpaceChange`)
is stated on `A × ℝ`. This file proves the same chain rule on `A × J` for an open interval set
`J ⊆ ℝ` (`IsW21Weak.comp_spaceMap_J`); the proof is that of `IsW21Weak.comp_spaceMap` with `ℝ`
replaced by `J`. It also records the reflection `σ(x) = x − 2 x₀ e₀` in the first coordinate
(`refl0`) and the weak derivatives of `u ∘ σ` (`IsW21Weak.comp_refl0`), with the signs
`s_k = −1` for `k = 0` and `s_k = 1` otherwise.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.IsW21Weak.comp_spaceMap_J`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.IsW21Weak.comp_refl0`

## References

* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 2, Definition 1.1.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open MeasureTheory Set Filter TopologicalSpace TauCeti
open ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal NNReal Topology ContDiff

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Chain rule for a spatial `C²` change of variables, on `A × J`.** -/
theorem IsW21Weak.comp_spaceMap_J {A B : Set 𝔼} {J : Set ℝ} (hA : IsOpen A) (hB : IsOpen B)
    (hJ : IsOpen J) {F : 𝔼 → 𝔼}
    (hF : ContDiffOn ℝ 2 F A) (hinj : InjOn F A) (hdet : ∀ y ∈ A, (fderiv ℝ F y).det ≠ 0)
    (hmaps : MapsTo F A B) {u ut : 𝕏 → ℂ} {ux : Fin n → 𝕏 → ℂ}
    {uxx : Fin n → Fin n → 𝕏 → ℂ}
    (h : IsW21Weak ⟨B ×ˢ J, hB.prod hJ⟩ u ut ux uxx) :
    IsW21Weak ⟨A ×ˢ J, hA.prod hJ⟩ (fun z => u (spaceMap F z))
      (fun z => ut (spaceMap F z)) (fun k z => ∑ i, jac F k i z.1 • ux i (spaceMap F z))
      (fun k l z => ∑ i, (jac F k i z.1 • ∑ j, jac F l j z.1 • uxx i j (spaceMap F z) +
        sd (jac F k i) l z.1 • ux i (spaceMap F z))) := by
  obtain ⟨hdu, hdux, hdt⟩ := h
  set UA : Opens 𝕏 := ⟨A ×ˢ J, hA.prod hJ⟩
  set UB : Opens 𝕏 := ⟨B ×ˢ J, hB.prod hJ⟩
  have hFd : ∀ y ∈ A, DifferentiableAt ℝ F y := fun y hy =>
    (hF.differentiableOn (by norm_num) y hy).differentiableAt (hA.mem_nhds hy)
  have hG : ContDiffOn ℝ 1 (spaceMap F) UA :=
    ((hF.of_le (by norm_num)).comp contDiffOn_fst
      (fun z hz => (mem_prod.1 hz).1 : MapsTo Prod.fst (A ×ˢ J) A)).prodMk contDiffOn_snd
  have hGinj : InjOn (spaceMap F) UA := fun z hz z' hz' hzz => by
    simp only [spaceMap, Prod.mk.injEq] at hzz
    exact Prod.ext (hinj hz.1 hz'.1 hzz.1) hzz.2
  have hGdet : ∀ z ∈ (UA : Set 𝕏), (fderiv ℝ (spaceMap F) z).det ≠ 0 := fun z hz => by
    rw [det_fderiv_spaceMap (hFd _ hz.1)]; exact hdet _ hz.1
  have hGmaps : MapsTo (spaceMap F) UA UB := fun z hz =>
    mem_prod.2 ⟨hmaps (mem_prod.1 hz).1, (mem_prod.1 hz).2⟩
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

/-! ### The reflection in the first coordinate -/

/-- The reflection `σ(x) = x − 2 x₀ e₀` of `ℝⁿ` in the first coordinate. -/
def refl0 (hn : 0 < n) : 𝔼 →L[ℝ] 𝔼 :=
  ContinuousLinearMap.id ℝ 𝔼 -
    (2 • (EuclideanSpace.proj (⟨0, hn⟩ : Fin n) : 𝔼 →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ))

/-- The sign `s_k`: `−1` for `k = 0`, `1` otherwise. -/
def sgn0 (hn : 0 < n) (k : Fin n) : ℝ := if k = ⟨0, hn⟩ then -1 else 1

theorem refl0_apply (hn : 0 < n) (x : 𝔼) (k : Fin n) : refl0 hn x k = sgn0 hn k * x k := by
  simp only [refl0, sgn0, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.coe_proj, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply]
  split_ifs with h <;> simp [h]; ring

theorem refl0_refl0 (hn : 0 < n) (x : 𝔼) : refl0 hn (refl0 hn x) = x := by
  ext k; rw [refl0_apply, refl0_apply, ← mul_assoc]; simp only [sgn0]; split_ifs <;> simp

theorem sgn0_zero (hn : 0 < n) : sgn0 hn ⟨0, hn⟩ = -1 := by simp [sgn0]

theorem sgn0_of_ne (hn : 0 < n) {k : Fin n} (hk : k ≠ ⟨0, hn⟩) : sgn0 hn k = 1 := by
  simp [sgn0, hk]

theorem sgn0_mul_self (hn : 0 < n) (k : Fin n) : sgn0 hn k * sgn0 hn k = 1 := by
  simp only [sgn0]; split_ifs <;> norm_num

theorem refl0_single (hn : 0 < n) (k : Fin n) :
    refl0 hn (EuclideanSpace.single k (1 : ℝ)) = sgn0 hn k • EuclideanSpace.single k (1 : ℝ) := by
  ext m; rw [refl0_apply]
  simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

theorem refl0_zero_coord (hn : 0 < n) (x : 𝔼) : refl0 hn x ⟨0, hn⟩ = -x ⟨0, hn⟩ := by
  rw [refl0_apply]; simp [sgn0]

/-- `u ∘ σ` has the reflected weak derivatives `s_k (D_k u) ∘ σ`, `s_k s_l (D_l D_k u) ∘ σ`. -/
theorem IsW21Weak.comp_refl0 (hn : 0 < n) {A B : Set 𝔼} {J : Set ℝ} (hA : IsOpen A)
    (hB : IsOpen B) (hJ : IsOpen J) (hmaps : MapsTo (refl0 hn) A B)
    {u ut : 𝕏 → ℂ} {ux : Fin n → 𝕏 → ℂ} {uxx : Fin n → Fin n → 𝕏 → ℂ}
    (h : IsW21Weak ⟨B ×ˢ J, hB.prod hJ⟩ u ut ux uxx) :
    IsW21Weak ⟨A ×ˢ J, hA.prod hJ⟩ (fun z => u (refl0 hn z.1, z.2))
      (fun z => ut (refl0 hn z.1, z.2)) (fun k z => (sgn0 hn k : ℂ) * ux k (refl0 hn z.1, z.2))
      (fun k l z => (sgn0 hn k : ℂ) * (sgn0 hn l : ℂ) * uxx k l (refl0 hn z.1, z.2)) := by
  obtain ⟨hdu, hdux, hdt⟩ := h
  set UA : Opens 𝕏 := ⟨A ×ˢ J, hA.prod hJ⟩
  set UB : Opens 𝕏 := ⟨B ×ˢ J, hB.prod hJ⟩
  set G : 𝕏 →L[ℝ] 𝕏 := (refl0 hn).prodMap (ContinuousLinearMap.id ℝ ℝ) with hGdef
  have hGc : ContDiffOn ℝ 1 G UA := G.contDiff.contDiffOn
  have hGG : ∀ w : 𝕏, G (G w) = w := fun w => by
    obtain ⟨x, t⟩ := w; simp [hGdef, refl0_refl0]
  have hGinj : InjOn G UA := fun z _ z' _ hzz => by rw [← hGG z, hzz, hGG]
  have hGdet : ∀ z ∈ (UA : Set 𝕏), (fderiv ℝ G z).det ≠ 0 := fun z _ => by
    rw [G.fderiv]
    intro h0
    change LinearMap.det (G : 𝕏 →ₗ[ℝ] 𝕏) = 0 at h0
    have h1 : LinearMap.det ((G : 𝕏 →ₗ[ℝ] 𝕏) ∘ₗ (G : 𝕏 →ₗ[ℝ] 𝕏)) = 1 := by
      have : (G : 𝕏 →ₗ[ℝ] 𝕏) ∘ₗ (G : 𝕏 →ₗ[ℝ] 𝕏) = LinearMap.id := LinearMap.ext fun w => hGG w
      rw [this, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hGmaps : MapsTo G UA UB := fun z hz => ⟨hmaps hz.1, hz.2⟩
  have hGe : ∀ z, G z = (refl0 hn z.1, z.2) := fun z => rfl
  have hsp : ∀ k, ∀ z ∈ (UA : Set 𝕏),
      fderiv ℝ G z ((EuclideanSpace.single k (1 : ℝ), (0 : ℝ)) : 𝕏) =
        ∑ _j : Fin 1, sgn0 hn k • ((EuclideanSpace.single k (1 : ℝ), (0 : ℝ)) : 𝕏) := by
    intro k z _
    rw [G.fderiv]
    simp [hGdef, refl0_single]
  have hfirst : ∀ k, HasWeakLineDerivOn volume UA (fun z => u (refl0 hn z.1, z.2))
      (fun z => (sgn0 hn k : ℂ) * ux k (refl0 hn z.1, z.2))
      ((EuclideanSpace.single k (1 : ℝ), (0 : ℝ)) : 𝕏) := fun k => by
    have := hasWeakLineDerivOn_comp_of_fderiv_apply_eq_sum (ι := Fin 1) hGc hGinj hGdet hGmaps
      hdt.locallyIntegrableOn (fun _ => hdu k) (fun _ => continuousOn_const) (hsp k)
    refine this.congr_ae_deriv (Eventually.of_forall fun z => ?_)
    simp [hGe, Complex.real_smul]
  have hsecond : ∀ k l, HasWeakLineDerivOn volume UA (fun z => ux k (refl0 hn z.1, z.2))
      (fun z => (sgn0 hn l : ℂ) * uxx k l (refl0 hn z.1, z.2))
      ((EuclideanSpace.single l (1 : ℝ), (0 : ℝ)) : 𝕏) := fun k l => by
    have := hasWeakLineDerivOn_comp_of_fderiv_apply_eq_sum (ι := Fin 1) hGc hGinj hGdet hGmaps
      (hdu k).locallyIntegrableOn_deriv (fun _ => hdux k l) (fun _ => continuousOn_const)
      (hsp l)
    refine this.congr_ae_deriv (Eventually.of_forall fun z => ?_)
    simp [hGe, Complex.real_smul]
  refine ⟨hfirst, fun k l => ?_, ?_⟩
  · refine ((hsecond k l).const_smul (sgn0 hn k : ℂ)).congr_ae ?_ |>.congr_ae_deriv ?_ <;>
      exact Eventually.of_forall fun z => by simp [smul_eq_mul, mul_assoc]
  · refine (hasWeakLineDerivOn_comp_of_fderiv_apply_eq_sum (ι := Fin 1) (b := fun _ => (0, 1))
      (g' := fun _ => ut) (c := fun _ _ => 1) hGc hGinj hGdet hGmaps hdt.locallyIntegrableOn
      (fun _ => hdt) (fun _ => continuousOn_const) fun z _ => ?_).congr_ae_deriv
      (Eventually.of_forall fun z => by simp [hGe])
    rw [G.fderiv]
    simp [hGdef]

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
