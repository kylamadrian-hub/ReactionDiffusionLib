/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.DomainInterpolation
public import PaperLib.Analysis.EllipticPDE.SchauderBoundaryPullback
import Mathlib.Analysis.Calculus.MeanValue

/-!
# `C^{1,α}` bounds: composition with a `C²` map and bilinear application

For a function `f` on a set `s`, `C1AlphaBoundOn α M f s` records the `C^{1,α}` bound with
constant `M`: `f` is `C¹` on `s`, `‖f‖ ≤ M`, `‖Df‖ ≤ M` on `s`, and `Df` is `α`-Hölder on `s`
with constant `M`. We show that these bounds are stable, with explicit constants,

* under composition `f ∘ Ψ` with a `C²` map `Ψ` defined on an open convex set, whose first and
  second derivatives are bounded by `N ≥ 1` (`C1AlphaBoundOn.comp`);
* under the pointwise application `y ↦ G y (b y)` of an operator-valued `C^{1,α}` function to a
  vector-valued one on an open convex set (`C1AlphaBoundOn.clm_apply`).

These are the Hölder-algebra facts behind the transformation of the coefficients of an oblique
boundary condition under a boundary-flattening chart.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Metric
open scoped NNReal

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {α : ℝ≥0}

/-- The `C^{1,α}` bound with constant `M` on `s`: `f` is `C¹` on `s`, `‖f x‖ ≤ M` and
`‖Df(x)‖ ≤ M` for `x ∈ s`, and `Df` is `α`-Hölder on `s` with constant `M`. -/
@[expose] def C1AlphaBoundOn (α : ℝ≥0) (M : ℝ) (f : E → F) (s : Set E) : Prop :=
  ContDiffOn ℝ 1 f s ∧ (∀ x ∈ s, ‖f x‖ ≤ M) ∧ (∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ M) ∧
    HolderOnWith M.toNNReal α (fderiv ℝ f) s

/-- Enlarging the constant preserves a `C^{1,α}` bound. -/
theorem C1AlphaBoundOn.mono {M M' : ℝ} {f : E → F} {s : Set E}
    (hf : C1AlphaBoundOn α M f s) (hMM' : M ≤ M') : C1AlphaBoundOn α M' f s :=
  ⟨hf.1, fun x hx ↦ (hf.2.1 x hx).trans hMM', fun x hx ↦ (hf.2.2.1 x hx).trans hMM',
    hf.2.2.2.mono_const (Real.toNNReal_le_toNNReal hMM')⟩

/-- A function with value bound `A` and derivative bound `B` on a convex set is `α`-Hölder there
with constant `B + 2 A`, for `α ≤ 1`. -/
theorem holderOnWith_of_norm_le_of_norm_fderiv_le {f : E → F} {s : Set E} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfA : ∀ x ∈ s, ‖f x‖ ≤ A) (hfB : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ B) (hα : α ≤ 1) :
    HolderOnWith (B + 2 * A).toNNReal α f s := by
  have hlip : LipschitzOnWith B.toNNReal f s :=
    hs.lipschitzOnWith_of_nnNorm_fderiv_le hf fun x hx ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hB]
      exact hfB x hx
  have h := hlip.holderOnWith_of_norm_le (M := A.toNNReal)
    (fun x hx ↦ by rw [Real.coe_toNNReal _ hA]; exact hfA x hx) hα
  refine h.mono_const (le_of_eq ?_)
  rw [Real.toNNReal_add hB (by positivity), Real.toNNReal_mul (by norm_num)]
  simp

/-- Hölder bound for a pointwise composition of operator-valued functions. -/
theorem holderOnWith_clm_comp_of_le {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {L : X → F →L[ℝ] G} {T : X → E →L[ℝ] F} {A AL B BT : ℝ}
    (hA : 0 ≤ A) (hAL : 0 ≤ AL) (hB : 0 ≤ B) (hBT : 0 ≤ BT)
    (hL_b : ∀ x ∈ s, ‖L x‖ ≤ A) (hL_h : HolderOnWith AL.toNNReal α L s)
    (hT_b : ∀ x ∈ s, ‖T x‖ ≤ B) (hT_h : HolderOnWith BT.toNNReal α T s) :
    HolderOnWith (A * BT + AL * B).toNNReal α (fun x ↦ (L x).comp (T x)) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have h1 : ‖L x - L y‖ ≤ AL * dist x y ^ (α : ℝ) := by
    simpa [dist_eq_norm, Real.coe_toNNReal _ hAL] using hL_h.dist_le hx hy
  have h2 : ‖T x - T y‖ ≤ BT * dist x y ^ (α : ℝ) := by
    simpa [dist_eq_norm, Real.coe_toNNReal _ hBT] using hT_h.dist_le hx hy
  have hsplit : (L x).comp (T x) - (L y).comp (T y) =
      (L x).comp (T x - T y) + (L x - L y).comp (T y) := by
    simp [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
  rw [hsplit]
  calc ‖(L x).comp (T x - T y) + (L x - L y).comp (T y)‖
      ≤ ‖L x‖ * ‖T x - T y‖ + ‖L x - L y‖ * ‖T y‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ A * (BT * dist x y ^ (α : ℝ)) + (AL * dist x y ^ (α : ℝ)) * B :=
        add_le_add (mul_le_mul (hL_b x hx) h2 (norm_nonneg _) hA)
          (mul_le_mul h1 (hT_b y hy) (norm_nonneg _) (by positivity))
    _ = (A * BT + AL * B) * dist x y ^ (α : ℝ) := by ring

/-- Transfer of a Hölder bound along a pointwise equality on the set. -/
theorem holderOnWith_congr_eqOn {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {C r : ℝ≥0} {f g : X → Y} {s : Set X} (hf : HolderOnWith C r f s) (hfg : EqOn f g s) :
    HolderOnWith C r g s := fun x hx y hy ↦ by
  rw [← hfg hx, ← hfg hy]
  exact hf x hx y hy

/-- **Composition with a `C²` map.** Let `Ψ` be `C²` on an open convex set `S`, with
`‖DΨ‖, ‖D²Ψ‖ ≤ N` on `S` and `N ≥ 1`, mapping `S` into an open set `D`. If `f` has the
`C^{1,α}` bound `M` on `D`, then `f ∘ Ψ` has the `C^{1,α}` bound `4 N² M` on `S`. -/
theorem C1AlphaBoundOn.comp {D : Set E} {S : Set H} {f : E → F} {Ψ : H → E} {M N : ℝ}
    (hα1 : α ≤ 1) (hM : 0 ≤ M) (hN : 1 ≤ N) (hD : IsOpen D) (hS : IsOpen S)
    (hSc : Convex ℝ S) (hf : C1AlphaBoundOn α M f D) (hΨ : ContDiffOn ℝ 2 Ψ S)
    (hΨS : MapsTo Ψ S D) (hΨ1 : ∀ y ∈ S, ‖fderiv ℝ Ψ y‖ ≤ N)
    (hΨ2 : ∀ y ∈ S, ‖iteratedFDeriv ℝ 2 Ψ y‖ ≤ N) :
    C1AlphaBoundOn α (4 * N ^ 2 * M) (f ∘ Ψ) S := by
  obtain ⟨hf1, hfb, hfd, hfh⟩ := hf
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hΨd : ∀ y ∈ S, DifferentiableAt ℝ Ψ y := fun y hy ↦
    (hΨ.contDiffAt (hS.mem_nhds hy)).differentiableAt two_ne_zero
  have hfdiff : ∀ y ∈ S, DifferentiableAt ℝ f (Ψ y) := fun y hy ↦
    (hf1.contDiffAt (hD.mem_nhds (hΨS hy))).differentiableAt one_ne_zero
  have hderiv : ∀ y ∈ S, fderiv ℝ (f ∘ Ψ) y = (fderiv ℝ f (Ψ y)).comp (fderiv ℝ Ψ y) :=
    fun y hy ↦ fderiv_comp y (hfdiff y hy) (hΨd y hy)
  -- Hölder bound of `y ↦ Df(Ψ y)`.
  have hlipΨ : LipschitzOnWith N.toNNReal Ψ S :=
    hSc.lipschitzOnWith_of_nnNorm_fderiv_le hΨd fun y hy ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hN0]
      exact hΨ1 y hy
  have hL : HolderOnWith (M * N ^ (α : ℝ)).toNNReal α (fun y ↦ fderiv ℝ f (Ψ y)) S := by
    have h := hfh.comp hlipΨ.holderOnWith hΨS
    rw [mul_one] at h
    refine h.mono_const (le_of_eq ?_)
    rw [Real.toNNReal_mul hM, Real.toNNReal_rpow_of_nonneg hN0]
  -- Hölder bound of `DΨ`.
  have hΨ'cd : ContDiffOn ℝ 1 (fderiv ℝ Ψ) S := hΨ.fderiv_of_isOpen hS (by norm_num)
  have hT : HolderOnWith (N + 2 * N).toNNReal α (fderiv ℝ Ψ) S :=
    holderOnWith_of_norm_le_of_norm_fderiv_le hSc
      (fun y hy ↦ (hΨ'cd.contDiffAt (hS.mem_nhds hy)).differentiableAt one_ne_zero) hN0 hN0
      hΨ1 (fun y hy ↦ by
        rw [TauCeti.PDE.norm_fderiv_fderiv_eq_iteratedFDeriv_two]; exact hΨ2 y hy)
      hα1
  have hprod := holderOnWith_clm_comp_of_le hM (by positivity) hN0 (by positivity)
    (fun y hy ↦ hfd _ (hΨS hy)) hL hΨ1 hT
  have hNα : N ^ (α : ℝ) ≤ N := by
    calc N ^ (α : ℝ) ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN (by exact_mod_cast hα1)
      _ = N := Real.rpow_one N
  refine ⟨hf1.comp (hΨ.of_le (by norm_num)) hΨS, fun y hy ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · calc ‖(f ∘ Ψ) y‖ ≤ M := hfb _ (hΨS hy)
      _ ≤ 4 * N ^ 2 * M := le_mul_of_one_le_left hM (by nlinarith)
  · rw [hderiv y hy]
    calc ‖(fderiv ℝ f (Ψ y)).comp (fderiv ℝ Ψ y)‖ ≤ M * N :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hfd _ (hΨS hy)) (hΨ1 y hy) (norm_nonneg _) hM)
      _ ≤ 4 * N ^ 2 * M := by nlinarith [mul_nonneg hM hN0]
  · refine holderOnWith_congr_eqOn (hprod.mono_const (Real.toNNReal_le_toNNReal ?_))
      fun y hy ↦ (hderiv y hy).symm
    have : M * N ^ (α : ℝ) * N ≤ M * N * N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNα hM) hN0
    nlinarith [mul_nonneg hM hN0]

/-- **Bilinear application.** On an open convex set `S`, if `L` (operator-valued) has the
`C^{1,α}` bound `A` and `b` has the `C^{1,α}` bound `B`, then `y ↦ L y (b y)` has the
`C^{1,α}` bound `8 A B`. -/
theorem C1AlphaBoundOn.clm_apply {S : Set E} {L : E → F →L[ℝ] G} {b : E → F} {A B : ℝ}
    (hα1 : α ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hS : IsOpen S) (hSc : Convex ℝ S)
    (hL : C1AlphaBoundOn α A L S) (hb : C1AlphaBoundOn α B b S) :
    C1AlphaBoundOn α (8 * A * B) (fun y ↦ L y (b y)) S := by
  obtain ⟨hL1, hLb, hLd, hLh⟩ := hL
  obtain ⟨hb1, hbb, hbd, hbh⟩ := hb
  have hLdiff : ∀ y ∈ S, DifferentiableAt ℝ L y := fun y hy ↦
    (hL1.contDiffAt (hS.mem_nhds hy)).differentiableAt one_ne_zero
  have hbdiff : ∀ y ∈ S, DifferentiableAt ℝ b y := fun y hy ↦
    (hb1.contDiffAt (hS.mem_nhds hy)).differentiableAt one_ne_zero
  have hderiv : ∀ y ∈ S, fderiv ℝ (fun y ↦ L y (b y)) y =
      (L y).comp (fderiv ℝ b y) + (fderiv ℝ L y).flip (b y) := fun y hy ↦
    ((hLdiff y hy).hasFDerivAt.clm_apply (hbdiff y hy).hasFDerivAt).fderiv
  have hLh0 : HolderOnWith (A + 2 * A).toNNReal α L S :=
    holderOnWith_of_norm_le_of_norm_fderiv_le hSc hLdiff hA hA hLb hLd hα1
  have hbh0 : HolderOnWith (B + 2 * B).toNNReal α b S :=
    holderOnWith_of_norm_le_of_norm_fderiv_le hSc hbdiff hB hB hbb hbd hα1
  have h1 := holderOnWith_clm_comp_of_le hA (by positivity) hB hB hLb hLh0 hbd hbh
  have hflip : HolderOnWith A.toNNReal α (fun y ↦ (fderiv ℝ L y).flip) S := fun x hx y hy ↦ by
    change edist (ContinuousLinearMap.flipₗᵢ ℝ E F G (fderiv ℝ L x))
      (ContinuousLinearMap.flipₗᵢ ℝ E F G (fderiv ℝ L y)) ≤ _
    rw [LinearIsometryEquiv.edist_map]
    exact hLh x hx y hy
  have h2 := TauCeti.PDE.holderOnWith_clm_apply_of_le hA hA hB (by positivity)
    (fun y hy ↦ by rw [ContinuousLinearMap.opNorm_flip]; exact hLd y hy) hflip hbb hbh0
  have hsum := TauCeti.PDE.holderOnWith_add_pb (by positivity) (by positivity) h1 h2
  refine ⟨hL1.clm_apply hb1, fun y hy ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · calc ‖L y (b y)‖ ≤ ‖L y‖ * ‖b y‖ := (L y).le_opNorm _
      _ ≤ A * B := mul_le_mul (hLb y hy) (hbb y hy) (norm_nonneg _) hA
      _ ≤ 8 * A * B := by nlinarith [mul_nonneg hA hB]
  · rw [hderiv y hy]
    calc ‖(L y).comp (fderiv ℝ b y) + (fderiv ℝ L y).flip (b y)‖
        ≤ ‖L y‖ * ‖fderiv ℝ b y‖ + ‖fderiv ℝ L y‖ * ‖b y‖ := by
          refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) ?_)
          refine ((fderiv ℝ L y).flip.le_opNorm _).trans ?_
          rw [ContinuousLinearMap.opNorm_flip]
      _ ≤ A * B + A * B := add_le_add
          (mul_le_mul (hLb y hy) (hbd y hy) (norm_nonneg _) hA)
          (mul_le_mul (hLd y hy) (hbb y hy) (norm_nonneg _) hA)
      _ ≤ 8 * A * B := by nlinarith [mul_nonneg hA hB]
  · refine holderOnWith_congr_eqOn (hsum.mono_const (Real.toNNReal_le_toNNReal ?_))
      fun y hy ↦ (hderiv y hy).symm
    nlinarith [mul_nonneg hA hB]

end ReactionDiffusionLib.ObliqueProblem
