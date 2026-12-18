module

public import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
public import PaperLib.Analysis.ParabolicEllipticSchauder.HolderMollifier
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# $C^{1,\theta}$ and $C^{2,\theta}$ Closure Algebra

This module provides a reusable closure algebra for globally $C^{1,\theta}$ maps
(`IsGlobalC1Holder`) and locally $C^{2,\theta}$ maps on compact convex sets (`IsC2HolderOn`),
together with a direct membership criterion for `MemSpatialC2Holder`.

## Main declarations

* `TauCeti.PDE.IsGlobalC1Holder`: globally bounded, globally $C^{1,\theta}$ maps, closed under
  `.holder`, `.bilinear`, `.inv_of_one_le`, and `.comp`.
* `TauCeti.PDE.IsC2HolderOn`: globally $C^2$ maps whose second Fréchet derivative is
  $\theta$-Hölder on a set $K$, closed under `.of_contDiff3`, `.mono`, `.add`, `.neg`, `.sub`,
  `.const_smul`, `.sum`, `.prodMk`, `.mul`, and `.comp_global`.
* `TauCeti.PDE.memSpatialC2Holder_of_isC2HolderOn`: criterion transferring `IsC2HolderOn` on
  `closure Ω` to `MemSpatialC2Holder`.
-/

public section

noncomputable section

open Metric Set ContinuousLinearMap
open scoped ENNReal Topology

namespace TauCeti.PDE

section HolderRegularityAlgebra

/-- Predicate for globally bounded, globally $C^{1,\theta}$ maps between normed spaces. -/
def IsGlobalC1Holder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (θ : ℝ) (f : E → F) : Prop :=
  ContDiff ℝ 1 f ∧ ∃ B : ℝ, 0 ≤ B ∧
    (∀ x, ‖f x‖ ≤ B) ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ B) ∧
    (∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ B * ‖x - y‖ ^ θ)

/-- Characterization of `IsGlobalC1Holder`. -/
@[simp, grind =] theorem isGlobalC1Holder_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : ℝ} {f : E → F} :
    IsGlobalC1Holder θ f ↔
      ContDiff ℝ 1 f ∧ ∃ B : ℝ, 0 ≤ B ∧
        (∀ x, ‖f x‖ ≤ B) ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ B) ∧
        (∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ B * ‖x - y‖ ^ θ) := by
  rfl

/-- Every globally $C^{1,\theta}$ map is globally $\theta$-Hölder ($\theta \in (0, 1]$). -/
theorem IsGlobalC1Holder.holder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : ℝ} {f : E → F}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hf : IsGlobalC1Holder θ f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖f x - f y‖ ≤ K * ‖x - y‖ ^ θ := by
  obtain ⟨hc1, B, hB, hf0, hf1, _⟩ := hf
  have hlip : ∀ x y, ‖f x - f y‖ ≤ B * ‖x - y‖ := fun x y ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hc1.differentiable one_ne_zero z) (fun z _ ↦ hf1 z) (mem_univ y) (mem_univ x)
  refine ⟨max B (2 * B), le_trans hB (le_max_left _ _), fun x y ↦ ?_⟩
  exact holder_of_bounded_and_lipschitz hθ0 hθ1 hB hB hf0 hlip x y

/-- Bilinear pairing preserves `IsGlobalC1Holder`. -/
theorem IsGlobalC1Holder.bilinear {E U V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (B : U →L[ℝ] V →L[ℝ] W) {f : E → U} {g : E → V}
    (hf : IsGlobalC1Holder θ f) (hg : IsGlobalC1Holder θ g) :
    IsGlobalC1Holder θ (fun x ↦ B (f x) (g x)) := by
  obtain ⟨hfc1, Bf, hBf, hf0, hf1, hf2⟩ := hf
  obtain ⟨hgc1, Bg, hBg, hg0, hg1, hg2⟩ := hg
  obtain ⟨Kf, hKf, hfh⟩ := (isGlobalC1Holder_iff.mpr ⟨hfc1, Bf, hBf, hf0, hf1, hf2⟩).holder
    hθ0 hθ1
  obtain ⟨Kg, hKg, hgh⟩ := (isGlobalC1Holder_iff.mpr ⟨hgc1, Bg, hBg, hg0, hg1, hg2⟩).holder
    hθ0 hθ1
  have hcd : ContDiff ℝ 1 (fun x ↦ B (f x) (g x)) := B.isBoundedBilinearMap.contDiff.comp
    (hfc1.prodMk hgc1)
  have hfd : ∀ x : E, fderiv ℝ (fun y ↦ B (f y) (g y)) x =
      (B (f x)).comp (fderiv ℝ g x) + (B.flip (g x)).comp (fderiv ℝ f x) := by
    intro x
    have hd := B.isBoundedBilinearMap.hasFDerivAt (f x, g x)
    have hfg := (hfc1.differentiable one_ne_zero x).hasFDerivAt.prodMk
      (hgc1.differentiable one_ne_zero x).hasFDerivAt
    have hcomp := hd.comp x hfg
    refine hcomp.fderiv.trans (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [IsBoundedBilinearMap.deriv_apply]
  set M : ℝ := max (‖B‖ * Bf * Bg)
    (max (‖B‖ * (Bf * Bg + Bg * Bf))
      (‖B‖ * (Bf * Bg + Bg * Kf + Bg * Bf + Bf * Kg)))
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  refine ⟨hcd, M, hM, fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · calc ‖B (f x) (g x)‖ ≤ ‖B‖ * ‖f x‖ * ‖g x‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * Bf * Bg := by
          gcongr
          · exact hf0 x
          · exact hg0 x
      _ ≤ M := le_max_left _ _
  · rw [hfd x]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_).trans
      ((le_max_left _ _).trans (le_max_right _ _))
    simp only [add_apply, comp_apply, flip_apply]
    calc ‖B (f x) (fderiv ℝ g x v) + B (fderiv ℝ f x v) (g x)‖
        ≤ ‖B (f x) (fderiv ℝ g x v)‖ + ‖B (fderiv ℝ f x v) (g x)‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖f x‖ * ‖fderiv ℝ g x v‖ +
            ‖B‖ * ‖fderiv ℝ f x v‖ * ‖g x‖ :=
          add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
      _ ≤ ‖B‖ * Bf * (Bg * ‖v‖) + ‖B‖ * (Bf * ‖v‖) * Bg := by
          gcongr
          · exact hf0 x
          · exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hg1 x) (norm_nonneg v))
          · exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hf1 x) (norm_nonneg v))
          · exact hg0 x
      _ = ‖B‖ * (Bf * Bg + Bg * Bf) * ‖v‖ := by ring
  · rw [hfd x, hfd y]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg (norm_nonneg _) θ))
    have hsplit : ((B (f x)).comp (fderiv ℝ g x) + (B.flip (g x)).comp (fderiv ℝ f x) -
          ((B (f y)).comp (fderiv ℝ g y) + (B.flip (g y)).comp (fderiv ℝ f y))) v =
        B (f x) ((fderiv ℝ g x - fderiv ℝ g y) v) + B (f x - f y) (fderiv ℝ g y v) +
          (B (fderiv ℝ f x v - fderiv ℝ f y v) (g x) + B (fderiv ℝ f y v) (g x - g y)) := by
      simp only [sub_apply, add_apply, comp_apply, flip_apply, map_sub]
      abel
    rw [hsplit]
    have ht1 : ‖B (f x) ((fderiv ℝ g x - fderiv ℝ g y) v)‖ ≤
        ‖B‖ * Bf * (Bg * ‖x - y‖ ^ θ * ‖v‖) := by
      calc ‖B (f x) ((fderiv ℝ g x - fderiv ℝ g y) v)‖
          ≤ ‖B‖ * ‖f x‖ * ‖(fderiv ℝ g x - fderiv ℝ g y) v‖ := B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * Bf * (Bg * ‖x - y‖ ^ θ * ‖v‖) := by
            gcongr
            · exact hf0 x
            · exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hg2 x y) (norm_nonneg v))
    have ht2 : ‖B (f x - f y) (fderiv ℝ g y v)‖ ≤
        ‖B‖ * (Kf * ‖x - y‖ ^ θ) * (Bg * ‖v‖) := by
      calc ‖B (f x - f y) (fderiv ℝ g y v)‖
          ≤ ‖B‖ * ‖f x - f y‖ * ‖fderiv ℝ g y v‖ := B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * (Kf * ‖x - y‖ ^ θ) * (Bg * ‖v‖) := by
            gcongr
            · exact hfh x y
            · exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hg1 y) (norm_nonneg v))
    have ht3 : ‖B (fderiv ℝ f x v - fderiv ℝ f y v) (g x)‖ ≤
        ‖B‖ * (Bf * ‖x - y‖ ^ θ * ‖v‖) * Bg := by
      calc ‖B (fderiv ℝ f x v - fderiv ℝ f y v) (g x)‖
          ≤ ‖B‖ * ‖(fderiv ℝ f x - fderiv ℝ f y) v‖ * ‖g x‖ := by
            simpa [sub_apply] using B.le_opNorm₂ ((fderiv ℝ f x - fderiv ℝ f y) v) (g x)
        _ ≤ ‖B‖ * (Bf * ‖x - y‖ ^ θ * ‖v‖) * Bg := by
            gcongr
            · exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hf2 x y) (norm_nonneg v))
            · exact hg0 x
    have ht4 : ‖B (fderiv ℝ f y v) (g x - g y)‖ ≤
        ‖B‖ * (Bf * ‖v‖) * (Kg * ‖x - y‖ ^ θ) := by
      calc ‖B (fderiv ℝ f y v) (g x - g y)‖
          ≤ ‖B‖ * ‖fderiv ℝ f y v‖ * ‖g x - g y‖ := B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * (Bf * ‖v‖) * (Kg * ‖x - y‖ ^ θ) := by
            gcongr
            · exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hf1 y) (norm_nonneg v))
            · exact hgh x y
    calc ‖B (f x) ((fderiv ℝ g x - fderiv ℝ g y) v) + B (f x - f y) (fderiv ℝ g y v) +
            (B (fderiv ℝ f x v - fderiv ℝ f y v) (g x) + B (fderiv ℝ f y v) (g x - g y))‖
        ≤ (‖B (f x) ((fderiv ℝ g x - fderiv ℝ g y) v)‖ +
              ‖B (f x - f y) (fderiv ℝ g y v)‖) +
            (‖B (fderiv ℝ f x v - fderiv ℝ f y v) (g x)‖ +
              ‖B (fderiv ℝ f y v) (g x - g y)‖) :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ (‖B‖ * Bf * (Bg * ‖x - y‖ ^ θ * ‖v‖) +
              ‖B‖ * (Kf * ‖x - y‖ ^ θ) * (Bg * ‖v‖)) +
            (‖B‖ * (Bf * ‖x - y‖ ^ θ * ‖v‖) * Bg +
              ‖B‖ * (Bf * ‖v‖) * (Kg * ‖x - y‖ ^ θ)) :=
          add_le_add (add_le_add ht1 ht2) (add_le_add ht3 ht4)
      _ = ‖B‖ * (Bf * Bg + Bg * Kf + Bg * Bf + Bf * Kg) * ‖x - y‖ ^ θ * ‖v‖ := by ring

/-- Reciprocal preserves `IsGlobalC1Holder` when bounded below by $1$. -/
theorem IsGlobalC1Holder.inv_of_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} {d : E → ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hd : IsGlobalC1Holder θ d) (hd1 : ∀ x, 1 ≤ d x) :
    IsGlobalC1Holder θ (fun x ↦ (d x)⁻¹) := by
  obtain ⟨hdc1, Bd, hBd, hd0, hd_f1, hd_f2⟩ := hd
  obtain ⟨Kd, hKd, hdh⟩ :=
    (isGlobalC1Holder_iff.mpr ⟨hdc1, Bd, hBd, hd0, hd_f1, hd_f2⟩).holder
    hθ0 hθ1
  have hne : ∀ x, d x ≠ 0 := fun x ↦ by linarith [hd1 x]
  have hcd : ContDiff ℝ 1 (fun x ↦ (d x)⁻¹) := hdc1.inv hne
  have hfd : ∀ x : E,
      fderiv ℝ (fun y ↦ (d y)⁻¹) x = (-(d x ^ 2)⁻¹) • fderiv ℝ d x := by
    intro x
    have hinv := (hasDerivAt_inv (hne x)).comp_hasFDerivAt x
      (hdc1.differentiable one_ne_zero x).hasFDerivAt
    exact hinv.fderiv
  set M : ℝ := max 1 (max Bd (Bd + 2 * Bd * Bd * Kd))
  refine ⟨hcd, M, le_trans zero_le_one (le_max_left _ _),
    fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hpos : 0 < d x := lt_of_lt_of_le zero_lt_one (hd1 x)
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
    exact (inv_le_one_of_one_le₀ (hd1 x)).trans (le_max_left _ _)
  · rw [hfd x, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv,
      abs_of_pos (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (hd1 x)))]
    have hsq1 : 1 ≤ d x ^ 2 := by nlinarith [hd1 x]
    calc (d x ^ 2)⁻¹ * ‖fderiv ℝ d x‖ ≤ 1 * Bd :=
          mul_le_mul (inv_le_one_of_one_le₀ hsq1) (hd_f1 x) (norm_nonneg _) zero_le_one
      _ = Bd := one_mul _
      _ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  · rw [hfd x, hfd y]
    have hx1 : 1 ≤ d x := hd1 x
    have hy1 : 1 ≤ d y := hd1 y
    have hsq_x : 1 ≤ d x ^ 2 := by nlinarith
    have hsq_y : 1 ≤ d y ^ 2 := by nlinarith
    have hinv_diff : |(d x ^ 2)⁻¹ - (d y ^ 2)⁻¹| ≤ 2 * Bd * Kd * ‖x - y‖ ^ θ := by
      have hrew : (d x ^ 2)⁻¹ - (d y ^ 2)⁻¹ =
          ((d y - d x) * (d y + d x)) / (d x ^ 2 * d y ^ 2) := by
        have hx0 : d x ≠ 0 := hne x
        have hy0 : d y ≠ 0 := hne y
        field_simp [hx0, hy0]
        ring
      have hden : 1 ≤ d x ^ 2 * d y ^ 2 := by nlinarith
      have hden_pos : 0 < d x ^ 2 * d y ^ 2 := lt_of_lt_of_le zero_lt_one hden
      rw [hrew, abs_div, abs_mul, abs_of_pos hden_pos]
      have hsum : |d y + d x| ≤ 2 * Bd := by
        have h1 : |d x| ≤ Bd := by simpa [Real.norm_eq_abs] using hd0 x
        have h2 : |d y| ≤ Bd := by simpa [Real.norm_eq_abs] using hd0 y
        calc |d y + d x| ≤ |d y| + |d x| := abs_add_le _ _
          _ ≤ Bd + Bd := add_le_add h2 h1
          _ = 2 * Bd := by ring
      have hdiff : |d y - d x| ≤ Kd * ‖x - y‖ ^ θ := by
        simpa [Real.norm_eq_abs, abs_sub_comm] using hdh x y
      calc |d y - d x| * |d y + d x| / (d x ^ 2 * d y ^ 2)
          ≤ |d y - d x| * |d y + d x| := div_le_self (by positivity) hden
        _ ≤ (Kd * ‖x - y‖ ^ θ) * (2 * Bd) :=
            mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
        _ = 2 * Bd * Kd * ‖x - y‖ ^ θ := by ring
    have hsplit : (-(d x ^ 2)⁻¹) • fderiv ℝ d x - (-(d y ^ 2)⁻¹) • fderiv ℝ d y =
        (-(d x ^ 2)⁻¹) • (fderiv ℝ d x - fderiv ℝ d y) -
          ((d x ^ 2)⁻¹ - (d y ^ 2)⁻¹) • fderiv ℝ d y := by
      module
    rw [hsplit]
    calc ‖(-(d x ^ 2)⁻¹) • (fderiv ℝ d x - fderiv ℝ d y) -
            ((d x ^ 2)⁻¹ - (d y ^ 2)⁻¹) • fderiv ℝ d y‖
        ≤ ‖(-(d x ^ 2)⁻¹) • (fderiv ℝ d x - fderiv ℝ d y)‖ +
            ‖((d x ^ 2)⁻¹ - (d y ^ 2)⁻¹) • fderiv ℝ d y‖ := norm_sub_le _ _
      _ = (d x ^ 2)⁻¹ * ‖fderiv ℝ d x - fderiv ℝ d y‖ +
            |(d x ^ 2)⁻¹ - (d y ^ 2)⁻¹| * ‖fderiv ℝ d y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_inv,
            abs_of_pos (by linarith)]
      _ ≤ 1 * (Bd * ‖x - y‖ ^ θ) + (2 * Bd * Kd * ‖x - y‖ ^ θ) * Bd :=
          add_le_add (mul_le_mul (inv_le_one_of_one_le₀ hsq_x) (hd_f2 x y)
              (norm_nonneg _) zero_le_one)
            (mul_le_mul hinv_diff (hd_f1 y) (norm_nonneg _) (by positivity))
      _ = (Bd + 2 * Bd * Bd * Kd) * ‖x - y‖ ^ θ := by ring
      _ ≤ M * ‖x - y‖ ^ θ :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
            (Real.rpow_nonneg (norm_nonneg _) θ)

/-- Composition of a globally $C^{1,\theta}$ map `f` with a $C^1$ map `g` having globally
bounded and globally $\theta$-Hölder derivative is globally $C^{1,\theta}$. -/
theorem IsGlobalC1Holder.comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {θ : ℝ} {f : F → G} {g : E → F} (hθ0 : 0 < θ) (hf : IsGlobalC1Holder θ f)
    (hgc1 : ContDiff ℝ 1 g) {Kg : ℝ} (hKg : 0 ≤ Kg)
    (hg1 : ∀ x, ‖fderiv ℝ g x‖ ≤ Kg)
    (hg2 : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ Kg * ‖x - y‖ ^ θ) :
    IsGlobalC1Holder θ (f ∘ g) := by
  obtain ⟨hfc1, Bf, hBf, hf0, hf1, hf2⟩ := hf
  have hlip : ∀ x y, ‖g x - g y‖ ≤ Kg * ‖x - y‖ := fun x y ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hgc1.differentiable one_ne_zero z) (fun z _ ↦ hg1 z) (mem_univ y) (mem_univ x)
  have hfd : ∀ x : E,
      fderiv ℝ (f ∘ g) x = (fderiv ℝ f (g x)).comp (fderiv ℝ g x) := fun x ↦
    ((hfc1.differentiable one_ne_zero (g x)).hasFDerivAt.comp x
      (hgc1.differentiable one_ne_zero x).hasFDerivAt).fderiv
  set M : ℝ := max Bf (max (Bf * Kg) (Bf * Kg ^ θ * Kg + Bf * Kg))
  refine ⟨hfc1.comp hgc1, M, le_trans hBf (le_max_left _ _),
    fun x ↦ (hf0 (g x)).trans (le_max_left _ _), fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hfd x]
    calc ‖(fderiv ℝ f (g x)).comp (fderiv ℝ g x)‖
        ≤ ‖fderiv ℝ f (g x)‖ * ‖fderiv ℝ g x‖ := opNorm_comp_le _ _
      _ ≤ Bf * Kg := mul_le_mul (hf1 _) (hg1 _) (norm_nonneg _) hBf
      _ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  · rw [hfd x, hfd y]
    have hsplit : (fderiv ℝ f (g x)).comp (fderiv ℝ g x) -
          (fderiv ℝ f (g y)).comp (fderiv ℝ g y) =
        (fderiv ℝ f (g x) - fderiv ℝ f (g y)).comp (fderiv ℝ g x) +
          (fderiv ℝ f (g y)).comp (fderiv ℝ g x - fderiv ℝ g y) :=
      ContinuousLinearMap.ext fun v ↦ by
        simp only [sub_apply, add_apply, comp_apply, map_sub]; abel
    rw [hsplit]
    calc ‖(fderiv ℝ f (g x) - fderiv ℝ f (g y)).comp (fderiv ℝ g x) +
            (fderiv ℝ f (g y)).comp (fderiv ℝ g x - fderiv ℝ g y)‖
        ≤ ‖fderiv ℝ f (g x) - fderiv ℝ f (g y)‖ * ‖fderiv ℝ g x‖ +
            ‖fderiv ℝ f (g y)‖ * ‖fderiv ℝ g x - fderiv ℝ g y‖ :=
          (norm_add_le _ _).trans (add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _))
      _ ≤ (Bf * (Kg * ‖x - y‖) ^ θ) * Kg + Bf * (Kg * ‖x - y‖ ^ θ) := by
          refine add_le_add ?_ (mul_le_mul (hf1 _) (hg2 x y) (norm_nonneg _) hBf)
          refine mul_le_mul ?_ (hg1 x) (norm_nonneg _) (by positivity)
          exact (hf2 (g x) (g y)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (hlip x y) hθ0.le) hBf)
      _ = (Bf * Kg ^ θ * Kg + Bf * Kg) * ‖x - y‖ ^ θ := by
          rw [Real.mul_rpow hKg (norm_nonneg _)]; ring
      _ ≤ M * ‖x - y‖ ^ θ :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
            (Real.rpow_nonneg (norm_nonneg _) θ)

/-- Predicate for globally $C^2$ maps whose second Fréchet derivative is $\theta$-Hölder on a
set $K$. -/
def IsC2HolderOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (θ : ℝ) (K : Set E) (f : E → F) : Prop :=
  ContDiff ℝ 2 f ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ C * ‖x - y‖ ^ θ

/-- Characterization of `IsC2HolderOn`. -/
@[simp, grind =] theorem isC2HolderOn_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {θ : ℝ} {K : Set E} {f : E → F} :
    IsC2HolderOn θ K f ↔
      ContDiff ℝ 2 f ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ x ∈ K, ∀ y ∈ K,
          ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
            C * ‖x - y‖ ^ θ := by
  rfl

/-- Every $C^1$ map is bounded and $\theta$-Hölder on any compact convex set $K$. -/
private lemma c1_bounded_holder_on {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : ℝ} {K : Set E} {f : E → F}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hf : ContDiff ℝ 1 f) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x ∈ K, ‖f x‖ ≤ B) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ B * ‖x - y‖ ^ θ) := by
  obtain ⟨B0, hB0⟩ := hKc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B1, hB1⟩ := hKc.exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  set M0 : ℝ := max B0 0
  set M1 : ℝ := max B1 0
  have hM0 : 0 ≤ M0 := le_max_right _ _
  have hM1 : 0 ≤ M1 := le_max_right _ _
  have hlip : ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ M1 * ‖x - y‖ := fun x hx y hy ↦
    hKv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hf.differentiable one_ne_zero z)
      (fun z hz ↦ (hB1 z hz).trans (le_max_left _ _)) hy hx
  set B : ℝ := max M0 (max M1 (2 * M0))
  refine ⟨B, le_trans hM0 (le_max_left _ _),
    fun x hx ↦ ((hB0 x hx).trans (le_max_left _ _)).trans (le_max_left _ _),
    fun x hx y hy ↦ ?_⟩
  rcases le_or_gt ‖x - y‖ 1 with hle | hgt
  · rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
    · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
      subst hxy
      simp [hθ0.ne']
    · calc ‖f x - f y‖ ≤ M1 * ‖x - y‖ := hlip x hx y hy
        _ ≤ M1 * ‖x - y‖ ^ θ := mul_le_mul_of_nonneg_left
            (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle hθ1) hM1
        _ ≤ B * ‖x - y‖ ^ θ := mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hpos.le θ)
  · calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ M0 + M0 := add_le_add ((hB0 x hx).trans (le_max_left _ _))
          ((hB0 y hy).trans (le_max_left _ _))
      _ = (2 * M0) * 1 := by ring
      _ ≤ (2 * M0) * ‖x - y‖ ^ θ :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hgt.le hθ0.le) (by positivity)
      _ ≤ B * ‖x - y‖ ^ θ := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) θ)

/-- Bilinear pairing of bounded $\theta$-Hölder maps on $K$ is $\theta$-Hölder on $K$. -/
private lemma bilinear_holder_on {E U V W : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {θ : ℝ} {K : Set E}
    (B : U →L[ℝ] V →L[ℝ] W) {f : E → U} {g : E → V} {Bf Bg : ℝ}
    (hBf : 0 ≤ Bf) (_hBg : 0 ≤ Bg)
    (hf0 : ∀ x ∈ K, ‖f x‖ ≤ Bf)
    (hfh : ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ Bf * ‖x - y‖ ^ θ)
    (hg0 : ∀ x ∈ K, ‖g x‖ ≤ Bg)
    (hgh : ∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ Bg * ‖x - y‖ ^ θ) :
    ∀ x ∈ K, ∀ y ∈ K,
      ‖B (f x) (g x) - B (f y) (g y)‖ ≤ (2 * ‖B‖ * Bf * Bg) * ‖x - y‖ ^ θ := by
  intro x hx y hy
  have hsplit : B (f x) (g x) - B (f y) (g y) = B (f x - f y) (g x) + B (f y) (g x - g y) := by
    rw [map_sub, sub_apply, map_sub]; abel
  rw [hsplit]
  calc ‖B (f x - f y) (g x) + B (f y) (g x - g y)‖
      ≤ ‖B (f x - f y) (g x)‖ + ‖B (f y) (g x - g y)‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ‖f x - f y‖ * ‖g x‖ + ‖B‖ * ‖f y‖ * ‖g x - g y‖ :=
        add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
    _ ≤ ‖B‖ * (Bf * ‖x - y‖ ^ θ) * Bg + ‖B‖ * Bf * (Bg * ‖x - y‖ ^ θ) := by
        gcongr
        · exact hfh x hx y hy
        · exact hg0 x hx
        · exact hf0 y hy
        · exact hgh x hx y hy
    _ = (2 * ‖B‖ * Bf * Bg) * ‖x - y‖ ^ θ := by ring

/-- Every $C^3$ map satisfies `IsC2HolderOn θ K` on any compact convex set $K$. -/
theorem IsC2HolderOn.of_contDiff3 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : ℝ} {K : Set E} {f : E → F}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hf : ContDiff ℝ 3 f) :
    IsC2HolderOn θ K f := by
  have hc2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hfd2_c1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  obtain ⟨B, hB, _, hhold⟩ := c1_bounded_holder_on hθ0 hθ1 hKc hKv hfd2_c1
  exact ⟨hc2, B, hB, hhold⟩

/-- Monotonicity of `IsC2HolderOn` in the set $K$. -/
theorem IsC2HolderOn.mono {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : ℝ} {K₁ K₂ : Set E} {f : E → F}
    (hsub : K₁ ⊆ K₂) (hf : IsC2HolderOn θ K₂ f) : IsC2HolderOn θ K₁ f := by
  obtain ⟨hc2, C, hC, hh⟩ := hf
  exact ⟨hc2, C, hC, fun x hx y hy ↦ hh x (hsub hx) y (hsub hy)⟩

/-- Addition preserves `IsC2HolderOn`. -/
theorem IsC2HolderOn.add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : ℝ} {K : Set E} {f g : E → F}
    (hf : IsC2HolderOn θ K f) (hg : IsC2HolderOn θ K g) :
    IsC2HolderOn θ K (fun x ↦ f x + g x) := by
  obtain ⟨hfc2, Cf, hCf, hfh⟩ := hf
  obtain ⟨hgc2, Cg, hCg, hgh⟩ := hg
  have hfd1 : fderiv ℝ (fun x ↦ f x + g x) = fun x ↦ fderiv ℝ f x + fderiv ℝ g x :=
    funext fun x ↦ ((hfc2.differentiable (by norm_num) x).hasFDerivAt.fun_add
      (hgc2.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have hfd2 : ∀ x : E, fderiv ℝ (fderiv ℝ (fun y ↦ f y + g y)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := fun x ↦ by
    rw [hfd1]
    have h1 := ((hfc2.fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x).hasFDerivAt
    have h2 := ((hgc2.fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x).hasFDerivAt
    exact (h1.fun_add h2).fderiv
  refine ⟨hfc2.add hgc2, Cf + Cg, add_nonneg hCf hCg, fun x hx y hy ↦ ?_⟩
  rw [hfd2 x, hfd2 y]
  have hrew : (fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x) -
      (fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y) =
      (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) +
      (fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y) := by abel
  rw [hrew]
  calc ‖(fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) +
          (fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y)‖
      ≤ ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ +
          ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖ := norm_add_le _ _
    _ ≤ Cf * ‖x - y‖ ^ θ + Cg * ‖x - y‖ ^ θ :=
        add_le_add (hfh x hx y hy) (hgh x hx y hy)
    _ = (Cf + Cg) * ‖x - y‖ ^ θ := by ring

/-- Negation preserves `IsC2HolderOn`. -/
theorem IsC2HolderOn.neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : ℝ} {K : Set E} {f : E → F}
    (hf : IsC2HolderOn θ K f) : IsC2HolderOn θ K (fun x ↦ -f x) := by
  obtain ⟨hfc2, Cf, hCf, hfh⟩ := hf
  have hfd1 : fderiv ℝ (fun x ↦ -f x) = fun x ↦ -fderiv ℝ f x :=
    funext fun x ↦ ((hfc2.differentiable (by norm_num) x).hasFDerivAt.neg).fderiv
  have hfd2 : ∀ x : E, fderiv ℝ (fderiv ℝ (fun y ↦ -f y)) x =
      -fderiv ℝ (fderiv ℝ f) x := fun x ↦ by
    rw [hfd1]
    exact (((hfc2.fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x).hasFDerivAt.neg).fderiv
  refine ⟨hfc2.neg, Cf, hCf, fun x hx y hy ↦ ?_⟩
  rw [hfd2 x, hfd2 y, neg_sub_neg, norm_sub_rev]
  exact hfh x hx y hy

/-- Subtraction preserves `IsC2HolderOn`. -/
theorem IsC2HolderOn.sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : ℝ} {K : Set E} {f g : E → F}
    (hf : IsC2HolderOn θ K f) (hg : IsC2HolderOn θ K g) :
    IsC2HolderOn θ K (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Constant scalar multiplication preserves `IsC2HolderOn`. -/
theorem IsC2HolderOn.const_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : ℝ} {K : Set E} {f : E → F} (c : ℝ)
    (hf : IsC2HolderOn θ K f) : IsC2HolderOn θ K (fun x ↦ c • f x) := by
  obtain ⟨hfc2, Cf, hCf, hfh⟩ := hf
  have hfd1 : fderiv ℝ (fun x ↦ c • f x) = fun x ↦ c • fderiv ℝ f x :=
    funext fun x ↦ ((hfc2.differentiable (by norm_num) x).hasFDerivAt.const_smul c).fderiv
  have hfd2 : ∀ x : E, fderiv ℝ (fderiv ℝ (fun y ↦ c • f y)) x =
      c • fderiv ℝ (fderiv ℝ f) x := fun x ↦ by
    rw [hfd1]
    exact (((hfc2.fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x).hasFDerivAt.const_smul c).fderiv
  refine ⟨hfc2.const_smul c, |c| * Cf, mul_nonneg (abs_nonneg c) hCf, fun x hx y hy ↦ ?_⟩
  rw [hfd2 x, hfd2 y, ← smul_sub, norm_smul, Real.norm_eq_abs]
  calc |c| * ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖
      ≤ |c| * (Cf * ‖x - y‖ ^ θ) := mul_le_mul_of_nonneg_left (hfh x hx y hy) (abs_nonneg c)
    _ = (|c| * Cf) * ‖x - y‖ ^ θ := by ring

/-- Finite sums preserve `IsC2HolderOn`. -/
theorem IsC2HolderOn.sum {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : ℝ} {K : Set E} {s : Finset ι}
    {f : ι → E → F} (hf : ∀ i ∈ s, IsC2HolderOn θ K (f i)) :
    IsC2HolderOn θ K (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨contDiff_const, 0, le_rfl, fun x _ y _ ↦ ?_⟩
    simp
  | cons a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_cons ha
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Product of two `IsC2HolderOn` maps into `F₁ × F₂` is `IsC2HolderOn`. -/
theorem IsC2HolderOn.prodMk {E F₁ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {θ : ℝ} {K : Set E} {f : E → F₁} {g : E → F₂}
    (hf : IsC2HolderOn θ K f) (hg : IsC2HolderOn θ K g) :
    IsC2HolderOn θ K (fun x ↦ (f x, g x)) := by
  obtain ⟨hfc2, Cf, hCf, hfh⟩ := hf
  obtain ⟨hgc2, Cg, hCg, hgh⟩ := hg
  have hfd1 : fderiv ℝ (fun x ↦ (f x, g x)) =
      fun x ↦ (fderiv ℝ f x).prod (fderiv ℝ g x) :=
    funext fun x ↦ ((hfc2.differentiable (by norm_num) x).hasFDerivAt.prodMk
      (hgc2.differentiable (by norm_num) x).hasFDerivAt).fderiv
  let hprodL : (E →L[ℝ] F₁) × (E →L[ℝ] F₂) →L[ℝ] (E →L[ℝ] F₁ × F₂) :=
    LinearMap.mkContinuous
      { toFun := fun p ↦ p.1.prod p.2
        map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
      1 fun p ↦ by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun v ↦ ?_
        rw [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.prod_apply, Prod.norm_def]
        exact max_le
          ((ContinuousLinearMap.le_opNorm p.1 v).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)))
          ((ContinuousLinearMap.le_opNorm p.2 v).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)))
  have hfd2 : ∀ x : E, fderiv ℝ (fderiv ℝ (fun y ↦ (f y, g y))) x =
      hprodL.comp ((fderiv ℝ (fderiv ℝ f) x).prod (fderiv ℝ (fderiv ℝ g) x)) := fun x ↦ by
    have hcomp : fderiv ℝ (fun y ↦ (f y, g y)) =
        fun y ↦ hprodL (fderiv ℝ f y, fderiv ℝ g y) := hfd1
    rw [hcomp]
    have hp := ((hfc2.fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x).hasFDerivAt.prodMk
      ((hgc2.fderiv_right (m := 1) (by norm_num)).differentiable
        one_ne_zero x).hasFDerivAt
    exact (hprodL.hasFDerivAt.comp x hp).fderiv
  refine ⟨hfc2.prodMk hgc2, ‖hprodL‖ * max Cf Cg,
    mul_nonneg (norm_nonneg _) (le_trans hCf (le_max_left _ _)), fun x hx y hy ↦ ?_⟩
  rw [hfd2 x, hfd2 y]
  have hsub : hprodL.comp ((fderiv ℝ (fderiv ℝ f) x).prod (fderiv ℝ (fderiv ℝ g) x)) -
      hprodL.comp ((fderiv ℝ (fderiv ℝ f) y).prod (fderiv ℝ (fderiv ℝ g) y)) =
      hprodL.comp ((fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y).prod
        (fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y)) :=
    ContinuousLinearMap.ext fun v ↦ by
      rw [sub_apply, comp_apply, comp_apply, comp_apply, ← map_sub]
      rfl
  rw [hsub]
  refine (opNorm_comp_le _ _).trans ?_
  have hprod_le : ‖(fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y).prod
        (fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y)‖ ≤
      max Cf Cg * ‖x - y‖ ^ θ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (le_trans hCf (le_max_left _ _)) (Real.rpow_nonneg (norm_nonneg _) θ))
      fun v ↦ ?_
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
    exact max_le
      ((ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right ((hfh x hx y hy).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) θ)))
          (norm_nonneg v)))
      ((ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right ((hgh x hx y hy).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) θ)))
          (norm_nonneg v)))
  calc ‖hprodL‖ * ‖(fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y).prod
          (fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y)‖
      ≤ ‖hprodL‖ * (max Cf Cg * ‖x - y‖ ^ θ) :=
        mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
    _ = (‖hprodL‖ * max Cf Cg) * ‖x - y‖ ^ θ := by ring

/-- Pointwise scalar multiplication of real-valued `IsC2HolderOn` functions on a compact convex
set $K$ preserves `IsC2HolderOn`. -/
theorem IsC2HolderOn.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} {K : Set E} {f g : E → ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hf : IsC2HolderOn θ K f) (hg : IsC2HolderOn θ K g) :
    IsC2HolderOn θ K (fun x ↦ f x * g x) := by
  obtain ⟨hfc2, Cf2, hCf2, hfh2⟩ := hf
  obtain ⟨hgc2, Cg2, hCg2, hgh2⟩ := hg
  have hfc1 : ContDiff ℝ 1 f := hfc2.of_le (by norm_num)
  have hgc1 : ContDiff ℝ 1 g := hgc2.of_le (by norm_num)
  have hdf_c1 : ContDiff ℝ 1 (fderiv ℝ f) := hfc2.fderiv_right (m := 1) (by norm_num)
  have hdg_c1 : ContDiff ℝ 1 (fderiv ℝ g) := hgc2.fderiv_right (m := 1) (by norm_num)
  obtain ⟨Bf0, hBf0, hf0, hfh0⟩ := c1_bounded_holder_on hθ0 hθ1 hKc hKv hfc1
  obtain ⟨Bg0, hBg0, hg0, hgh0⟩ := c1_bounded_holder_on hθ0 hθ1 hKc hKv hgc1
  obtain ⟨Bf1, hBf1, hf1, hfh1⟩ := c1_bounded_holder_on hθ0 hθ1 hKc hKv hdf_c1
  obtain ⟨Bg1, hBg1, hg1, hgh1⟩ := c1_bounded_holder_on hθ0 hθ1 hKc hKv hdg_c1
  obtain ⟨Bf2_raw, hBf2_raw⟩ := hKc.exists_bound_of_continuousOn
    (hdf_c1.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨Bg2_raw, hBg2_raw⟩ := hKc.exists_bound_of_continuousOn
    (hdg_c1.continuous_fderiv one_ne_zero).continuousOn
  set Bf2 : ℝ := max (max Bf2_raw 0) Cf2
  set Bg2 : ℝ := max (max Bg2_raw 0) Cg2
  have hBf2_nn : 0 ≤ Bf2 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hBg2_nn : 0 ≤ Bg2 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hf2_bd : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ Bf2 := fun x hx ↦
    ((hBf2_raw x hx).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hg2_bd : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ Bg2 := fun x hx ↦
    ((hBg2_raw x hx).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hfh2' : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ Bf2 * ‖x - y‖ ^ θ :=
    fun x hx y hy ↦ (hfh2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) θ))
  have hgh2' : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖ ≤ Bg2 * ‖x - y‖ ^ θ :=
    fun x hx y hy ↦ (hgh2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) θ))
  let smL : ℝ →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.lsmul ℝ ℝ
  let srL : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)
  have hfd1 : fderiv ℝ (fun x ↦ f x * g x) =
      fun x ↦ f x • fderiv ℝ g x + g x • fderiv ℝ f x := funext fun x ↦ by
    have hm := (hfc1.differentiable one_ne_zero x).hasFDerivAt.fun_mul
      (hgc1.differentiable one_ne_zero x).hasFDerivAt
    exact hm.fderiv
  have hfd2 : ∀ x : E, fderiv ℝ (fderiv ℝ (fun y ↦ f y * g y)) x =
      (smL (f x) (fderiv ℝ (fderiv ℝ g) x) + srL (fderiv ℝ f x) (fderiv ℝ g x)) +
        (smL (g x) (fderiv ℝ (fderiv ℝ f) x) + srL (fderiv ℝ g x) (fderiv ℝ f x)) := by
    intro x
    rw [hfd1]
    have h1 := (hfc1.differentiable one_ne_zero x).hasFDerivAt.fun_smul
      (hdg_c1.differentiable one_ne_zero x).hasFDerivAt
    have h2 := (hgc1.differentiable one_ne_zero x).hasFDerivAt.fun_smul
      (hdf_c1.differentiable one_ne_zero x).hasFDerivAt
    exact (h1.fun_add h2).fderiv.trans (ContinuousLinearMap.ext fun v ↦
      ContinuousLinearMap.ext fun w ↦ by simp [smL, srL])
  set Ctot : ℝ := 2 * ‖smL‖ * Bf0 * Bg2 + 2 * ‖srL‖ * Bf1 * Bg1 +
      (2 * ‖smL‖ * Bg0 * Bf2 + 2 * ‖srL‖ * Bg1 * Bf1)
  refine ⟨hfc2.mul hgc2, Ctot, by positivity, fun x hx y hy ↦ ?_⟩
  rw [hfd2 x, hfd2 y]
  have h1 := bilinear_holder_on smL hBf0 hBg2_nn hf0 hfh0 hg2_bd hgh2' x hx y hy
  have h2 := bilinear_holder_on srL hBf1 hBg1 hf1 hfh1 hg1 hgh1 x hx y hy
  have h3 := bilinear_holder_on smL hBg0 hBf2_nn hg0 hgh0 hf2_bd hfh2' x hx y hy
  have h4 := bilinear_holder_on srL hBg1 hBf1 hg1 hgh1 hf1 hfh1 x hx y hy
  have hrew : ((smL (f x) (fderiv ℝ (fderiv ℝ g) x) + srL (fderiv ℝ f x) (fderiv ℝ g x)) +
        (smL (g x) (fderiv ℝ (fderiv ℝ f) x) + srL (fderiv ℝ g x) (fderiv ℝ f x))) -
      ((smL (f y) (fderiv ℝ (fderiv ℝ g) y) + srL (fderiv ℝ f y) (fderiv ℝ g y)) +
        (smL (g y) (fderiv ℝ (fderiv ℝ f) y) + srL (fderiv ℝ g y) (fderiv ℝ f y))) =
      ((smL (f x) (fderiv ℝ (fderiv ℝ g) x) - smL (f y) (fderiv ℝ (fderiv ℝ g) y)) +
        (srL (fderiv ℝ f x) (fderiv ℝ g x) - srL (fderiv ℝ f y) (fderiv ℝ g y))) +
      ((smL (g x) (fderiv ℝ (fderiv ℝ f) x) - smL (g y) (fderiv ℝ (fderiv ℝ f) y)) +
        (srL (fderiv ℝ g x) (fderiv ℝ f x) - srL (fderiv ℝ g y) (fderiv ℝ f y))) := by abel
  rw [hrew]
  calc ‖_‖
      ≤ (‖smL (f x) (fderiv ℝ (fderiv ℝ g) x) - smL (f y) (fderiv ℝ (fderiv ℝ g) y)‖ +
          ‖srL (fderiv ℝ f x) (fderiv ℝ g x) - srL (fderiv ℝ f y) (fderiv ℝ g y)‖) +
        (‖smL (g x) (fderiv ℝ (fderiv ℝ f) x) - smL (g y) (fderiv ℝ (fderiv ℝ f) y)‖ +
          ‖srL (fderiv ℝ g x) (fderiv ℝ f x) - srL (fderiv ℝ g y) (fderiv ℝ f y)‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ ((2 * ‖smL‖ * Bf0 * Bg2) * ‖x - y‖ ^ θ +
            (2 * ‖srL‖ * Bf1 * Bg1) * ‖x - y‖ ^ θ) +
        ((2 * ‖smL‖ * Bg0 * Bf2) * ‖x - y‖ ^ θ +
            (2 * ‖srL‖ * Bg1 * Bf1) * ‖x - y‖ ^ θ) :=
        add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
    _ = Ctot * ‖x - y‖ ^ θ := by dsimp [Ctot]; ring

/-- Composition `Φ ∘ Ψ` of a globally $C^{2,\theta}$ map `Φ` with a locally $C^{2,\theta}$
map `Ψ` on a compact convex set $K$ is `IsC2HolderOn θ K`. -/
theorem IsC2HolderOn.comp_global {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {θ : ℝ} {K : Set E}
    {Φ : P → ℝ} {Ψ : E → P} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hΦc2 : ContDiff ℝ 2 Φ) {KΦ : ℝ} (hKΦ : 0 ≤ KΦ)
    (hΦ2_bd : ∀ p, ‖fderiv ℝ (fderiv ℝ Φ) p‖ ≤ KΦ)
    (hΦ2_hold : ∀ p q,
      ‖fderiv ℝ (fderiv ℝ Φ) p - fderiv ℝ (fderiv ℝ Φ) q‖ ≤ KΦ * ‖p - q‖ ^ θ)
    (hΨ : IsC2HolderOn θ K Ψ) :
    IsC2HolderOn θ K (Φ ∘ Ψ) := by
  obtain ⟨hΨc2, CΨ2, hCΨ2, hΨh2⟩ := hΨ
  have hΨc1 : ContDiff ℝ 1 Ψ := hΨc2.of_le (by norm_num)
  have hdΨ_c1 : ContDiff ℝ 1 (fderiv ℝ Ψ) := hΨc2.fderiv_right (m := 1) (by norm_num)
  have hdΦ_c1 : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦc2.fderiv_right (m := 1) (by norm_num)
  obtain ⟨BΨ1, hBΨ1, hΨ1_bd, hΨ1_h⟩ := c1_bounded_holder_on hθ0 hθ1 hKc hKv hdΨ_c1
  obtain ⟨BdΦ_c, hBdΦ_c, hdΦ_bd, hdΦ_h⟩ := c1_bounded_holder_on hθ0 hθ1 hKc hKv
    (hdΦ_c1.comp hΨc1)
  obtain ⟨BΨ2_raw, hBΨ2_raw⟩ := hKc.exists_bound_of_continuousOn
    (hdΨ_c1.continuous_fderiv one_ne_zero).continuousOn
  set BΨ2 : ℝ := max (max BΨ2_raw 0) CΨ2
  have hBΨ2_nn : 0 ≤ BΨ2 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hΨ2_bd : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ Ψ) x‖ ≤ BΨ2 := fun x hx ↦
    ((hBΨ2_raw x hx).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hΨ2_h : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ Ψ) x - fderiv ℝ (fderiv ℝ Ψ) y‖ ≤
        BΨ2 * ‖x - y‖ ^ θ :=
    fun x hx y hy ↦ (hΨh2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) θ))
  have hΨ_lip : ∀ x ∈ K, ∀ y ∈ K, ‖Ψ x - Ψ y‖ ≤ BΨ1 * ‖x - y‖ :=
    fun x hx y hy ↦
    hKv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hΨc1.differentiable one_ne_zero z) hΨ1_bd hy hx
  set KΦ_comp : ℝ := max KΦ (KΦ * BΨ1 ^ θ)
  have hKΦc_nn : 0 ≤ KΦ_comp := le_trans hKΦ (le_max_left _ _)
  have hΦ2_comp_bd : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ Φ) (Ψ x)‖ ≤ KΦ_comp :=
    fun x _ ↦
    (hΦ2_bd (Ψ x)).trans (le_max_left _ _)
  have hΦ2_comp_h : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ Φ) (Ψ x) - fderiv ℝ (fderiv ℝ Φ) (Ψ y)‖ ≤
        KΦ_comp * ‖x - y‖ ^ θ := fun x hx y hy ↦ by
    calc ‖fderiv ℝ (fderiv ℝ Φ) (Ψ x) - fderiv ℝ (fderiv ℝ Φ) (Ψ y)‖
        ≤ KΦ * ‖Ψ x - Ψ y‖ ^ θ := hΦ2_hold (Ψ x) (Ψ y)
      _ ≤ KΦ * (BΨ1 * ‖x - y‖) ^ θ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hΨ_lip x hx y hy) hθ0.le) hKΦ
      _ = (KΦ * BΨ1 ^ θ) * ‖x - y‖ ^ θ := by rw [Real.mul_rpow hBΨ1 (norm_nonneg _)]; ring
      _ ≤ KΦ_comp * ‖x - y‖ ^ θ := mul_le_mul_of_nonneg_right
          (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) θ)
  let cL : (P →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] P) →L[ℝ] (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ E P ℝ
  let bil1' : (P →L[ℝ] P →L[ℝ] ℝ) →L[ℝ]
      (E →L[ℝ] P) →L[ℝ] (E →L[ℝ] P →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ E P (P →L[ℝ] ℝ)
  let postL : (P →L[ℝ] ℝ) →L[ℝ]
      (E →L[ℝ] E →L[ℝ] P) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] P) (E →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.compL ℝ E P ℝ)
  let preL : (E →L[ℝ] P →L[ℝ] ℝ) →L[ℝ]
      (E →L[ℝ] P) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ E (P →L[ℝ] ℝ) (E →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.compL ℝ E P ℝ).flip).flip
  have hfd1 : fderiv ℝ (Φ ∘ Ψ) = fun x ↦ cL (fderiv ℝ Φ (Ψ x)) (fderiv ℝ Ψ x) :=
    funext fun x ↦
    ((hΦc2.differentiable (by norm_num) (Ψ x)).hasFDerivAt.comp x
      (hΨc1.differentiable one_ne_zero x).hasFDerivAt).fderiv
  have hfd2 : ∀ x : E, fderiv ℝ (fderiv ℝ (Φ ∘ Ψ)) x =
      preL (bil1' (fderiv ℝ (fderiv ℝ Φ) (Ψ x)) (fderiv ℝ Ψ x)) (fderiv ℝ Ψ x) +
        postL (fderiv ℝ Φ (Ψ x)) (fderiv ℝ (fderiv ℝ Ψ) x) := by
    intro x
    rw [hfd1]
    have hd1 : HasFDerivAt (fun y ↦ fderiv ℝ Φ (Ψ y))
        (bil1' (fderiv ℝ (fderiv ℝ Φ) (Ψ x)) (fderiv ℝ Ψ x)) x :=
      (hdΦ_c1.differentiable one_ne_zero (Ψ x)).hasFDerivAt.comp x
        (hΨc1.differentiable one_ne_zero x).hasFDerivAt
    have hd2 : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) x) x :=
      (hdΨ_c1.differentiable one_ne_zero x).hasFDerivAt
    have hbil :=
      (cL.isBoundedBilinearMap.hasFDerivAt (fderiv ℝ Φ (Ψ x), fderiv ℝ Ψ x)).comp x
      (hd1.prodMk hd2)
    refine hbil.fderiv.trans
      (ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_)
    simp [cL, bil1', preL, postL, IsBoundedBilinearMap.deriv_apply]
    ring
  have hb1_bd : ∀ x ∈ K, ‖bil1' (fderiv ℝ (fderiv ℝ Φ) (Ψ x)) (fderiv ℝ Ψ x)‖ ≤
      ‖bil1'‖ * KΦ_comp * BΨ1 := fun x hx ↦
    (bil1'.le_opNorm₂ _ _).trans (by
      gcongr
      · exact hΦ2_comp_bd x hx
      · exact hΨ1_bd x hx)
  have hb1_h : ∀ x ∈ K, ∀ y ∈ K,
      ‖bil1' (fderiv ℝ (fderiv ℝ Φ) (Ψ x)) (fderiv ℝ Ψ x) -
          bil1' (fderiv ℝ (fderiv ℝ Φ) (Ψ y)) (fderiv ℝ Ψ y)‖ ≤
        (2 * ‖bil1'‖ * KΦ_comp * BΨ1) * ‖x - y‖ ^ θ :=
    bilinear_holder_on bil1' hKΦc_nn hBΨ1 hΦ2_comp_bd hΦ2_comp_h hΨ1_bd hΨ1_h
  set M1 : ℝ := 2 * ‖bil1'‖ * KΦ_comp * BΨ1
  have hM1_nn : 0 ≤ M1 := by positivity
  have hb1_bd' : ∀ x ∈ K,
      ‖bil1' (fderiv ℝ (fderiv ℝ Φ) (Ψ x)) (fderiv ℝ Ψ x)‖ ≤ M1 :=
    fun x hx ↦ (hb1_bd x hx).trans (by
      dsimp [M1]
      linarith [mul_nonneg (mul_nonneg (norm_nonneg bil1') hKΦc_nn) hBΨ1])
  set Ctot : ℝ := 2 * ‖preL‖ * M1 * BΨ1 + 2 * ‖postL‖ * BdΦ_c * BΨ2
  refine ⟨hΦc2.comp hΨc2, Ctot, by positivity, fun x hx y hy ↦ ?_⟩
  rw [hfd2 x, hfd2 y]
  have ht1 := bilinear_holder_on preL hM1_nn hBΨ1 hb1_bd' hb1_h hΨ1_bd hΨ1_h x hx y hy
  have ht2 := bilinear_holder_on postL hBdΦ_c hBΨ2_nn hdΦ_bd hdΦ_h hΨ2_bd hΨ2_h x hx y hy
  have hrew :
      (preL (bil1' (fderiv ℝ (fderiv ℝ Φ) (Ψ x)) (fderiv ℝ Ψ x)) (fderiv ℝ Ψ x) +
        postL (fderiv ℝ Φ (Ψ x)) (fderiv ℝ (fderiv ℝ Ψ) x)) -
      (preL (bil1' (fderiv ℝ (fderiv ℝ Φ) (Ψ y)) (fderiv ℝ Ψ y)) (fderiv ℝ Ψ y) +
        postL (fderiv ℝ Φ (Ψ y)) (fderiv ℝ (fderiv ℝ Ψ) y)) =
      (preL (bil1' (fderiv ℝ (fderiv ℝ Φ) (Ψ x)) (fderiv ℝ Ψ x)) (fderiv ℝ Ψ x) -
        preL (bil1' (fderiv ℝ (fderiv ℝ Φ) (Ψ y)) (fderiv ℝ Ψ y)) (fderiv ℝ Ψ y)) +
      (postL (fderiv ℝ Φ (Ψ x)) (fderiv ℝ (fderiv ℝ Ψ) x) -
        postL (fderiv ℝ Φ (Ψ y)) (fderiv ℝ (fderiv ℝ Ψ) y)) := by abel
  rw [hrew]
  calc ‖_‖
      ≤ ‖preL (bil1' (fderiv ℝ (fderiv ℝ Φ) (Ψ x)) (fderiv ℝ Ψ x)) (fderiv ℝ Ψ x) -
          preL (bil1' (fderiv ℝ (fderiv ℝ Φ) (Ψ y)) (fderiv ℝ Ψ y)) (fderiv ℝ Ψ y)‖ +
        ‖postL (fderiv ℝ Φ (Ψ x)) (fderiv ℝ (fderiv ℝ Ψ) x) -
          postL (fderiv ℝ Φ (Ψ y)) (fderiv ℝ (fderiv ℝ Ψ) y)‖ := norm_add_le _ _
    _ ≤ (2 * ‖preL‖ * M1 * BΨ1) * ‖x - y‖ ^ θ +
          (2 * ‖postL‖ * BdΦ_c * BΨ2) * ‖x - y‖ ^ θ := add_le_add ht1 ht2
    _ = Ctot * ‖x - y‖ ^ θ := by dsimp [Ctot]; ring

/-- Membership criterion for `MemSpatialC2Holder`: on any bounded domain $\Omega$, every
function satisfying `IsC2HolderOn θ (closure Ω) v` belongs to `MemSpatialC2Holder θ Ω v`. -/
theorem memSpatialC2Holder_of_isC2HolderOn {n : ℕ} {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hΩ : Bornology.IsBounded Ω)
    (hv : IsC2HolderOn θ (closure Ω) v) :
    MemSpatialC2Holder θ Ω v := by
  obtain ⟨hvc2, C, hC, hhold⟩ := hv
  rw [memSpatialC2Holder_iff]
  refine ⟨hθ0, hθ1, hvc2, ?_⟩
  rw [spatialC2HolderENorm_apply]
  have hv_h : spatialHolderENorm θ Ω v < ⊤ :=
    (memSpatialHolder_iff.mp (MemSpatialHolder.of_contDiff hθ0 hθ1 hΩ
      (hvc2.of_le (by norm_num)))).2.2.2
  have hgrad_h : ∀ i : Fin n, spatialHolderENorm θ Ω (fun x ↦ gradient v x i) < ⊤ :=
    fun i ↦ by
    have hfun : (fun x ↦ gradient v x i) =
        fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1) :=
      funext fun x ↦ gradient_apply_eq_fderiv v x i
    have hg1 : ContDiff ℝ 1 (fun x ↦ gradient v x i) := by
      rw [hfun]
      exact (hvc2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact (memSpatialHolder_iff.mp (MemSpatialHolder.of_contDiff hθ0 hθ1 hΩ hg1)).2.2.2
  have hsec_eq : ∀ i j : Fin n, ∀ x : EuclideanSpace ℝ (Fin n),
      spatialSecondPartial i j v x =
        fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro i j x
    rw [spatialSecondPartial_apply]
    have hfun : (fun y ↦ gradient v y j) =
        fun y ↦ fderiv ℝ v y (EuclideanSpace.single j 1) :=
      funext fun y ↦ gradient_apply_eq_fderiv v y j
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (fderiv ℝ v) x :=
      (hvc2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hc :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
        hdiff.hasFDerivAt
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘
      fderiv ℝ v) x (EuclideanSpace.single i 1) = _
    rw [hc.fderiv]; rfl
  have hKc : IsCompact (closure Ω) := hΩ.isCompact_closure
  obtain ⟨B2, hB2⟩ := hKc.exists_bound_of_continuousOn
    ((hvc2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).continuousOn
  have hsec_h : ∀ i j : Fin n, spatialHolderENorm θ Ω (spatialSecondPartial i j v) < ⊤ := by
    intro i j
    have hei : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.single, PiLp.norm_single]
    have hej : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.single, PiLp.norm_single]
    rw [spatialHolderENorm_apply]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · rw [spatialC0ENorm_apply]
      refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ ?_) (ENNReal.ofReal_lt_top (r := B2))
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hsec_eq i j x]
      calc |fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
          = ‖fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)‖ *
              ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ v) x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) *
              ‖EuclideanSpace.single j (1 : ℝ)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ B2 := by rw [hei, hej, mul_one, mul_one]; exact hB2 x hx
    · refine lt_of_le_of_lt
        (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
      refine ENNReal.ofReal_le_ofReal ?_
      have hne : x ≠ y := fun h ↦ hy.2 h.symm
      have hpos : 0 < ‖x - y‖ ^ θ := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne) θ
      refine (div_le_iff₀ hpos).mpr ?_
      rw [hsec_eq i j x, hsec_eq i j y]
      calc |fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
            fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
          = ‖(fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ := by
            rw [sub_apply, sub_apply, Real.norm_eq_abs]
        _ ≤ ‖(fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y)
              (EuclideanSpace.single i 1)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ *
              ‖EuclideanSpace.single i (1 : ℝ)‖) * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ C * ‖x - y‖ ^ θ := by
            rw [hei, hej, mul_one, mul_one]; exact hhold x hx y hy.1
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hv_h, ?_⟩, ?_⟩
  · exact ENNReal.sum_lt_top.mpr fun i _ ↦ hgrad_h i
  · exact ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.sum_lt_top.mpr fun j _ ↦ hsec_h i j

end HolderRegularityAlgebra

end TauCeti.PDE

end
