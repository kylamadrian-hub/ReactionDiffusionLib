/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.Fold
public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.Fields
public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.Glue
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# The even reflection of a pulled-back function has the weak derivatives (internal)

For a Neumann chart `F` (`IsNeumannChart`) and `u` with weak derivatives `u_t`, `D_i u = Dx i`,
`D_j D_i u` on `Ω × J`, the pull-back `v = u ∘ F` (`pbU`, with the chain-rule derivatives `pbX`,
`pbXX`, `pbT`) is reflected evenly across `{z₀ = 0}`: `rfU = v ∘ fold`, with the derivatives
`rfX k = s_k (D_k v) ∘ fold`, `rfXX k l = s_k s_l (D_l D_k v) ∘ fold`, `rfT = v_t ∘ fold`.
On each side of the hyperplane these are the weak derivatives (chain rule for `F`, then for the
reflection `σ`); if `rfU` and `rfX k` are continuous on `B_ρ × J` and the second derivatives are
locally integrable, the gluing lemma `hasWeakLineDerivOn_glue` gives them on all of `B_ρ × J`
(`isW21Weak_rf`). Continuity of `rfX 0` across the hyperplane is the Neumann condition.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.isW21Weak_rf`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open MeasureTheory Set Filter TopologicalSpace TauCeti Metric
open ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `v = u ∘ F`. -/
def pbU (F : 𝔼 → 𝔼) (u : 𝕏 → ℝ) (z : 𝕏) : ℝ := u (F z.1, z.2)

/-- `v_t = u_t ∘ F`. -/
def pbT (F : 𝔼 → 𝔼) (ut : 𝕏 → ℝ) (z : 𝕏) : ℝ := ut (F z.1, z.2)

/-- `D_k v = ∑ᵢ ∂_k Fᵢ (D_i u) ∘ F`. -/
def pbX (F : 𝔼 → 𝔼) (Dx : Fin n → 𝕏 → ℝ) (k : Fin n) (z : 𝕏) : ℝ :=
  ∑ i, jac F k i z.1 * Dx i (F z.1, z.2)

/-- `D_l D_k v = ∑ᵢ (∂_k Fᵢ ∑ⱼ ∂_l Fⱼ (D_j D_i u) ∘ F + ∂_l ∂_k Fᵢ (D_i u) ∘ F)`. -/
def pbXX (F : 𝔼 → 𝔼) (Dx : Fin n → 𝕏 → ℝ) (uxx : Fin n → Fin n → 𝕏 → ℝ) (k l : Fin n)
    (z : 𝕏) : ℝ :=
  ∑ i, (jac F k i z.1 * ∑ j, jac F l j z.1 * uxx i j (F z.1, z.2) +
    sd (jac F k i) l z.1 * Dx i (F z.1, z.2))

/-- The even reflection `v ∘ fold`. -/
def rfU (hn : 0 < n) (F : 𝔼 → 𝔼) (u : 𝕏 → ℝ) (z : 𝕏) : ℝ := pbU F u (fold hn z.1, z.2)

/-- `v_t ∘ fold`. -/
def rfT (hn : 0 < n) (F : 𝔼 → 𝔼) (ut : 𝕏 → ℝ) (z : 𝕏) : ℝ := pbT F ut (fold hn z.1, z.2)

/-- `s_k (D_k v) ∘ fold`. -/
def rfX (hn : 0 < n) (F : 𝔼 → 𝔼) (Dx : Fin n → 𝕏 → ℝ) (k : Fin n) (z : 𝕏) : ℝ :=
  sg hn k z.1 * pbX F Dx k (fold hn z.1, z.2)

/-- `s_k s_l (D_l D_k v) ∘ fold`. -/
def rfXX (hn : 0 < n) (F : 𝔼 → 𝔼) (Dx : Fin n → 𝕏 → ℝ) (uxx : Fin n → Fin n → 𝕏 → ℝ)
    (k l : Fin n) (z : 𝕏) : ℝ :=
  sg hn k z.1 * sg hn l z.1 * pbXX F Dx uxx k l (fold hn z.1, z.2)

/-- The functional `ℓ (x, t) = x₀` on `ℝⁿ × ℝ`. -/
def ell0 (hn : 0 < n) : 𝕏 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (⟨0, hn⟩ : Fin n) : 𝔼 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ 𝔼 ℝ)

theorem ell0_apply (hn : 0 < n) (z : 𝕏) : ell0 hn z = z.1 ⟨0, hn⟩ := rfl

theorem ell0_nu (hn : 0 < n) : ell0 hn ((e0 hn, 0) : 𝕏) = 1 := by
  simp [ell0_apply]

/-- **The reflected family has the weak derivatives on `B_ρ × J`.** -/
theorem isW21Weak_rf (hn : 0 < n) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {x₀ : 𝔼} {ρ ρ₁ : ℝ}
    {F : 𝔼 → 𝔼} (hF : IsNeumannChart hn Ω x₀ ρ F) (hρ₁ : ρ₁ ≤ ρ) {T : ℝ}
    {u ut : 𝕏 → ℝ} {Dx : Fin n → 𝕏 → ℝ} {uxx : Fin n → Fin n → 𝕏 → ℝ}
    (hW : IsW21Weak ⟨Ω ×ˢ Ioo 0 T, hΩ.prod isOpen_Ioo⟩ (fun X => (u X : ℂ))
      (fun X => (ut X : ℂ)) (fun i X => (Dx i X : ℂ)) (fun i j X => (uxx i j X : ℂ)))
    (hcU : ContinuousOn (rfU hn F u) (ball 0 ρ₁ ×ˢ Ioo 0 T))
    (hcX : ∀ k, ContinuousOn (rfX hn F Dx k) (ball 0 ρ₁ ×ˢ Ioo 0 T))
    (hlT : LocallyIntegrableOn (fun z => (rfT hn F ut z : ℂ)) (ball 0 ρ₁ ×ˢ Ioo 0 T))
    (hlXX : ∀ k l, LocallyIntegrableOn (fun z => (rfXX hn F Dx uxx k l z : ℂ))
      (ball 0 ρ₁ ×ˢ Ioo 0 T)) :
    IsW21Weak ⟨ball 0 ρ₁ ×ˢ Ioo 0 T, isOpen_ball.prod isOpen_Ioo⟩
      (fun z => (rfU hn F u z : ℂ)) (fun z => (rfT hn F ut z : ℂ))
      (fun k z => (rfX hn F Dx k z : ℂ)) (fun k l z => (rfXX hn F Dx uxx k l z : ℂ)) := by
  set i0 : Fin n := ⟨0, hn⟩ with hi0
  set J : Set ℝ := Ioo 0 T with hJ
  set Ap : Set 𝔼 := ball 0 ρ₁ ∩ {x | 0 < x i0} with hAp
  set Am : Set 𝔼 := ball 0 ρ₁ ∩ {x | x i0 < 0} with hAm
  have hAo : IsOpen Ap :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj i0).continuous)
  have hAmo : IsOpen Am :=
    isOpen_ball.inter (isOpen_lt (EuclideanSpace.proj i0).continuous continuous_const)
  have hApρ : Ap ⊆ ball 0 ρ := fun x hx => ball_subset_ball hρ₁ hx.1
  -- the upper half
  have hup0 := IsW21Weak.comp_spaceMap_J hAo hΩ isOpen_Ioo (hF.contDiffOn.mono hApρ)
    (hF.injOn.mono hApρ) (fun y hy => hF.det_ne y (hApρ hy))
    (fun y hy => hF.mem_of_pos y (hApρ hy) hy.2) hW
  have hup : IsW21Weak ⟨Ap ×ˢ J, hAo.prod isOpen_Ioo⟩ (fun z => (pbU F u z : ℂ))
      (fun z => (pbT F ut z : ℂ)) (fun k z => (pbX F Dx k z : ℂ))
      (fun k l z => (pbXX F Dx uxx k l z : ℂ)) := by
    refine IsW21Weak.congr_on hup0 (fun z _ => rfl) (fun z _ => rfl) (fun k z _ => ?_)
      (fun k l z _ => ?_)
    · simp [pbX, spaceMap, Complex.real_smul]
    · simp [pbXX, spaceMap, Complex.real_smul, Finset.mul_sum]
  -- the lower half
  have hmaps : MapsTo (refl0 hn) Am Ap := fun x hx =>
    ⟨by simpa [mem_ball, dist_zero_right, norm_refl0] using hx.1,
      by change 0 < refl0 hn x i0; rw [refl0_zero_coord]; exact neg_pos.2 hx.2⟩
  have hlow := IsW21Weak.comp_refl0 hn hAmo hAo isOpen_Ioo hmaps hup
  -- both halves for the reflected family
  have hup' : IsW21Weak ⟨Ap ×ˢ J, hAo.prod isOpen_Ioo⟩ (fun z => (rfU hn F u z : ℂ))
      (fun z => (rfT hn F ut z : ℂ)) (fun k z => (rfX hn F Dx k z : ℂ))
      (fun k l z => (rfXX hn F Dx uxx k l z : ℂ)) := by
    have hf : ∀ z ∈ Ap ×ˢ J, fold hn z.1 = z.1 := fun z hz => fold_of_nonneg hn hz.1.2.le
    refine IsW21Weak.congr_on hup (fun z hz => ?_) (fun z hz => ?_) (fun k z hz => ?_)
      (fun k l z hz => ?_)
    · simp [rfU, hf z hz]
    · simp [rfT, hf z hz]
    · simp [rfX, hf z hz, sg_of_nonneg hn k hz.1.2.le]
    · simp [rfXX, hf z hz, sg_of_nonneg hn k hz.1.2.le, sg_of_nonneg hn l hz.1.2.le]
  have hlow' : IsW21Weak ⟨Am ×ˢ J, hAmo.prod isOpen_Ioo⟩ (fun z => (rfU hn F u z : ℂ))
      (fun z => (rfT hn F ut z : ℂ)) (fun k z => (rfX hn F Dx k z : ℂ))
      (fun k l z => (rfXX hn F Dx uxx k l z : ℂ)) := by
    have hf : ∀ z ∈ Am ×ˢ J, fold hn z.1 = refl0 hn z.1 := fun z hz => fold_of_neg hn hz.1.2
    refine IsW21Weak.congr_on hlow (fun z hz => ?_) (fun z hz => ?_) (fun k z hz => ?_)
      (fun k l z hz => ?_)
    · simp [rfU, hf z hz]
    · simp [rfT, hf z hz]
    · simp [rfX, hf z hz, sg_of_neg hn k hz.1.2]
    · simp [rfXX, hf z hz, sg_of_neg hn k hz.1.2, sg_of_neg hn l hz.1.2]
  -- gluing
  set O : Opens 𝕏 := ⟨ball 0 ρ₁ ×ˢ J, isOpen_ball.prod isOpen_Ioo⟩ with hO
  have hOeq : O ⊓ offHyp (ell0 hn) =
      (⟨Ap ×ˢ J, hAo.prod isOpen_Ioo⟩ : Opens 𝕏) ⊔ ⟨Am ×ˢ J, hAmo.prod isOpen_Ioo⟩ := by
    ext ⟨x, t⟩
    simp only [hO, offHyp, Opens.coe_inf, Opens.coe_sup, Opens.coe_mk, mem_inter_iff,
      mem_prod, mem_ofPred_eq, mem_union, ell0_apply, hAp, hAm]
    constructor
    · rintro ⟨⟨hx, ht⟩, h0⟩
      rcases lt_or_gt_of_ne h0 with h | h
      · exact Or.inr ⟨⟨hx, h⟩, ht⟩
      · exact Or.inl ⟨⟨hx, h⟩, ht⟩
    · rintro (⟨⟨hx, h⟩, ht⟩ | ⟨⟨hx, h⟩, ht⟩)
      · exact ⟨⟨hx, ht⟩, h.ne'⟩
      · exact ⟨⟨hx, ht⟩, h.ne⟩
  have hglue : ∀ {g h : 𝕏 → ℂ} {w : 𝕏}, ContinuousOn g O → LocallyIntegrableOn h O volume →
      HasWeakLineDerivOn volume ⟨Ap ×ˢ J, hAo.prod isOpen_Ioo⟩ g h w →
      HasWeakLineDerivOn volume ⟨Am ×ˢ J, hAmo.prod isOpen_Ioo⟩ g h w →
      HasWeakLineDerivOn volume O g h w := fun hg hh h1 h2 => by
    refine hasWeakLineDerivOn_glue volume (ell0_nu hn) hg hh ?_
    rw [hOeq]; exact h1.sup h2
  have hcC : ∀ {g : 𝕏 → ℝ}, ContinuousOn g O → ContinuousOn (fun z => (g z : ℂ)) O :=
    fun hg => Complex.continuous_ofReal.comp_continuousOn hg
  refine ⟨fun k => hglue (hcC hcU) ((hcC (hcX k)).locallyIntegrableOn O.isOpen.measurableSet)
      (hup'.1 k) (hlow'.1 k), fun k l => hglue (hcC (hcX k)) (hlXX k l) (hup'.2.1 k l)
      (hlow'.2.1 k l), hglue (hcC hcU) hlT hup'.2.2 hlow'.2.2⟩

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
