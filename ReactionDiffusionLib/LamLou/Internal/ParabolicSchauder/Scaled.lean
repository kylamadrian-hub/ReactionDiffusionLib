/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Mul
import PaperLib.Analysis.NonlinearParabolicRegularity.InteriorSchauder

/-!
# Interior Schauder estimate for `u_t − dΔu = F` on a small backward cylinder (internal)

Translated and scaled form of the interior parabolic Schauder estimate
(Ladyzhenskaya–Solonnikov–Ural'ceva, *Linear and quasi-linear equations of parabolic type*,
Ch. IV §10; Lieberman, *Second order parabolic differential equations*, Thm. 4.9), as proved
in PaperLib (`TauCeti.PDE.linear_parabolic_schauder_interior`, vendored) on the unit backward
cylinder. For a `C³` solution of `u_t − dΔu = F` on the backward cylinder
`cyl Y ρ = B̄(y, ρ) × [s − ρ², s]`, `Y = (y, s)`, `0 < ρ ≤ 1`, the first and second spatial
derivatives and the time derivative at the top centre `Y` are bounded by
`C (sup |u| + sup |F| + [F]_β)`, where `[F]_β` is the `β`-Hölder seminorm for the product
metric of `ℝ^N × ℝ`.

## Main definitions

* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.cyl`

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.exists_schauder_top`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

open Metric Set
open scoped NNReal ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The closed backward parabolic cylinder `B̄(y, ρ) × [s − ρ², s]` with top centre
`Y = (y, s)`. -/
@[expose] def cyl (Y : E × ℝ) (ρ : ℝ) : Set (E × ℝ) :=
  closedBall Y.1 ρ ×ˢ Icc (Y.2 - ρ ^ 2) Y.2

/-- Chain rule for the affine change of variables `z ↦ a + ρ z`. -/
private lemma fderiv_comp_affine {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h : E → G} (hh : Differentiable ℝ h) (a : E) (ρ : ℝ) :
    fderiv ℝ (fun z => h (a + ρ • z)) = fun z => ρ • fderiv ℝ h (a + ρ • z) := by
  funext z
  have hA : HasFDerivAt (fun z : E => a + ρ • z) (ρ • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id z).const_smul ρ).const_add a
  refine ((hh (a + ρ • z)).hasFDerivAt.comp z hA).fderiv.trans ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp

/-- Chain rule for the affine change of time `τ ↦ s + ρ² τ`. -/
private lemma deriv_comp_affine {k : ℝ → ℝ} (hk : Differentiable ℝ k) (s ρ t : ℝ) :
    deriv (fun τ => k (s + ρ ^ 2 * τ)) t = ρ ^ 2 * deriv k (s + ρ ^ 2 * t) := by
  have hA : HasDerivAt (fun τ : ℝ => s + ρ ^ 2 * τ) (ρ ^ 2 * 1) t :=
    HasDerivAt.const_add s (HasDerivAt.const_mul (ρ ^ 2) (hasDerivAt_id t))
  refine ((hk (s + ρ ^ 2 * t)).hasDerivAt.comp t hA).deriv.trans ?_
  ring

/-- **Interior Schauder estimate at the top centre of a small backward cylinder.** For
`0 < β < 1`, `d > 0`, `0 < ρ ≤ 1` there is `C` such that every `C³` solution of
`u_t − dΔu = F` on `cyl Y ρ` with `|u| ≤ M₀`, `|F| ≤ M_f` and
`|F X − F X'| ≤ H_f dist(X, X')^β` on `cyl Y ρ` satisfies
`|D_x u(Y)|, |D_x² u(Y)|, |u_t(Y)| ≤ C (M₀ + M_f + H_f)`. Scaled from PaperLib's
`TauCeti.PDE.linear_parabolic_schauder_interior`. -/
theorem exists_schauder_top {d β ρ : ℝ} (hd : 0 < d) (hβ : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u F : E × ℝ → ℝ) (Y : E × ℝ) (M₀ Mf Hf : ℝ), 0 ≤ M₀ → 0 ≤ Mf →
      0 ≤ Hf → ContDiff ℝ 3 u →
      (∀ X ∈ cyl Y ρ, deriv (fun s => u (X.1, s)) X.2 -
          d * ∑ i, fderiv ℝ (fderiv ℝ (fun y => u (y, X.2))) X.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = F X) →
      (∀ X ∈ cyl Y ρ, |u X| ≤ M₀) → (∀ X ∈ cyl Y ρ, |F X| ≤ Mf) →
      (∀ X ∈ cyl Y ρ, ∀ X' ∈ cyl Y ρ, |F X - F X'| ≤ Hf * dist X X' ^ β) →
      ‖fderiv ℝ (fun y => u (y, Y.2)) Y.1‖ ≤ C * (M₀ + Mf + Hf) ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => u (y, Y.2))) Y.1‖ ≤ C * (M₀ + Mf + Hf) ∧
      |deriv (fun s => u (Y.1, s)) Y.2| ≤ C * (M₀ + Mf + Hf) := by
  set α : ℝ≥0 := ⟨β, hβ.le⟩
  have hα : 0 < α := hβ
  have hα1 : α < 1 := hβ1
  have hαβ : (α : ℝ) = β := rfl
  obtain ⟨C_S, hCS, hS⟩ :=
    TauCeti.PDE.linear_parabolic_schauder_interior (n := N) hα hα1 hd le_rfl hd.le
  refine ⟨C_S / ρ ^ 2, by positivity, ?_⟩
  intro u F Y M₀ Mf Hf hM₀ hMf hHf hu heq hbd hFbd hFH
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
  -- the affine map of the unit cylinder into `cyl Y ρ`
  have hT : ∀ z : E × ℝ, ‖z.1‖ ≤ 1 → -1 ≤ z.2 → z.2 ≤ 0 →
      (Y.1 + ρ • z.1, Y.2 + ρ ^ 2 * z.2) ∈ cyl Y ρ := by
    intro z h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm]
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      nlinarith
    · dsimp only; nlinarith
    · dsimp only; nlinarith [sq_nonneg ρ]
  have hQ : ∀ z ∈ closedBall (0 : E) (3 / 4) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      (Y.1 + ρ • z.1, Y.2 + ρ ^ 2 * z.2) ∈ cyl Y ρ := by
    rintro z ⟨h1, h2, h3⟩
    rw [mem_closedBall, dist_zero_right] at h1
    exact hT z (by linarith) (by nlinarith) h3
  have hgC : ∀ s, ContDiff ℝ 3 (fun y : E => u (y, s)) := fun s =>
    hu.comp (contDiff_id.prodMk contDiff_const)
  have hgD : ∀ s, Differentiable ℝ (fun y : E => u (y, s)) := fun s =>
    (hgC s).differentiable (by norm_num)
  have hgD2 : ∀ s, Differentiable ℝ (fderiv ℝ (fun y : E => u (y, s))) := fun s =>
    ((hgC s).fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hkD : ∀ x : E, Differentiable ℝ (fun s : ℝ => u (x, s)) := fun x =>
    (hu.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hD1 : ∀ s (z : E), fderiv ℝ (fun y => u (Y.1 + ρ • y, s)) z =
      ρ • fderiv ℝ (fun y => u (y, s)) (Y.1 + ρ • z) := fun s z =>
    congrFun (fderiv_comp_affine (hgD s) Y.1 ρ) z
  have hD2 : ∀ s (z : E), fderiv ℝ (fderiv ℝ (fun y => u (Y.1 + ρ • y, s))) z =
      ρ • ρ • fderiv ℝ (fderiv ℝ (fun y => u (y, s))) (Y.1 + ρ • z) := by
    intro s z
    rw [fderiv_comp_affine (hgD s) Y.1 ρ]
    have h := ((hgD2 s (Y.1 + ρ • z)).hasFDerivAt.comp z
      (((hasFDerivAt_id z).const_smul ρ).const_add Y.1)).const_smul ρ
    refine h.fderiv.trans ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  have hDt : ∀ (x : E) (t : ℝ), deriv (fun τ => u (Y.1 + ρ • x, Y.2 + ρ ^ 2 * τ)) t =
      ρ ^ 2 * deriv (fun s => u (Y.1 + ρ • x, s)) (Y.2 + ρ ^ 2 * t) := fun x t =>
    deriv_comp_affine (hkD _) Y.2 ρ t
  -- the hypotheses of the unit-cylinder estimate for the rescaled problem
  have hsum : ∀ (M : E →L[ℝ] E →L[ℝ] ℝ), ∑ i, ∑ j, (if i = j then d else 0) *
      M (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      d * ∑ i, M (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    intro M
    simp [ite_mul, Finset.mul_sum]
  have hell : ∀ ξ : E, ∑ i, ∑ j, (if i = j then d else 0) * ξ i * ξ j = d * ‖ξ‖ ^ 2 := by
    intro ξ
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ite_mul, Real.norm_eq_abs, sq_abs]
    ring
  have hdist : ∀ z₁ ∈ closedBall (0 : E) (3 / 4) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ∀ z₂ ∈ closedBall (0 : E) (3 / 4) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      dist ((Y.1 + ρ • z₁.1, Y.2 + ρ ^ 2 * z₁.2) : E × ℝ) (Y.1 + ρ • z₂.1, Y.2 + ρ ^ 2 * z₂.2) ≤
        TauCeti.PDE.parabolicDist z₁ z₂ := by
    rintro z₁ ⟨-, ht₁, ht₁'⟩ z₂ ⟨-, ht₂, ht₂'⟩
    rw [TauCeti.PDE.parabolicDist_def, Prod.dist_eq]
    have hδ : |z₁.2 - z₂.2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    have hsq : |z₁.2 - z₂.2| ≤ √|z₁.2 - z₂.2| := by
      rw [Real.le_sqrt (abs_nonneg _) (abs_nonneg _)]
      nlinarith [abs_nonneg (z₁.2 - z₂.2)]
    refine max_le ?_ ?_
    · rw [dist_add_left, dist_smul₀, dist_eq_norm, Real.norm_eq_abs, abs_of_pos hρ]
      nlinarith [norm_nonneg (z₁.1 - z₂.1), Real.sqrt_nonneg |z₁.2 - z₂.2|]
    · rw [dist_add_left, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ρ)]
      nlinarith [norm_nonneg (z₁.1 - z₂.1), abs_nonneg (z₁.2 - z₂.2)]
  have hU : ContDiff ℝ 3 (fun p : E × ℝ => u (Y.1 + ρ • p.1, Y.2 + ρ ^ 2 * p.2)) :=
    hu.comp (by fun_prop)
  have hnn : ∀ z₁ z₂ : E × ℝ, 0 ≤ d * TauCeti.PDE.parabolicDist z₁ z₂ ^ (α : ℝ) := fun z₁ z₂ =>
    mul_nonneg hd.le (Real.rpow_nonneg (TauCeti.PDE.parabolicDist_nonneg _ _) _)
  have key := hS (a := fun i j _ _ => if i = j then d else 0)
    (b := fun _ _ _ => 0) (c := fun _ _ => 0)
    (f := fun z τ => ρ ^ 2 * F (Y.1 + ρ • z, Y.2 + ρ ^ 2 * τ))
    (u := fun z τ => u (Y.1 + ρ • z, Y.2 + ρ ^ 2 * τ)) hM₀ hMf hHf
    (fun z _ => hU.contDiffAt)
    (fun z _ ξ => by rw [hell ξ]; exact ⟨le_rfl, le_rfl⟩)
    (fun i j z _ => by split_ifs <;> simp [abs_of_pos hd, hd.le])
    (fun i j z₁ _ z₂ _ => by simp only [sub_self, abs_zero]; exact hnn _ _)
    (fun i z _ => by simp [hd.le])
    (fun i z₁ _ z₂ _ => by simp only [sub_self, abs_zero]; exact hnn _ _)
    (fun z _ => by simp [hd.le])
    (fun z₁ _ z₂ _ => by simp only [sub_self, abs_zero]; exact hnn _ _)
    (fun x hx t ht => by
      have hX := heq _ (hQ (x, t) ⟨hx, ht⟩)
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      rw [hDt, hD2, hsum]
      simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum] at hX ⊢
      rw [← hX]
      ring)
    (fun z hz => hbd _ (hQ z hz))
    (fun z hz => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hρ2).trans (hFbd _ (hQ z hz)))
    (fun z₁ hz₁ z₂ hz₂ => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ρ)]
      refine (mul_le_of_le_one_left (abs_nonneg _) hρ2).trans
        ((hFH _ (hQ z₁ hz₁) _ (hQ z₂ hz₂)).trans ?_)
      rw [hαβ]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hdist z₁ hz₁ z₂ hz₂) hβ.le) hHf)
  -- read off the bounds at the top centre `(0, 0)` and undo the scaling
  obtain ⟨h1, h2, h3, -⟩ := key
  have h0 : ((0 : E), (0 : ℝ)) ∈ closedBall (0 : E) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ) ^ 2) 0 :=
    ⟨mem_closedBall_self (by norm_num), by norm_num, le_rfl⟩
  have e1 := h1 _ h0
  have e2 := h2 _ h0
  have e3 := h3 _ h0
  beta_reduce at e1 e2 e3
  rw [hD1] at e1
  rw [hD2] at e2
  rw [hDt] at e3
  simp only [smul_zero, add_zero, mul_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
    abs_mul, abs_of_nonneg (sq_nonneg ρ)] at e1 e3
  simp only [smul_zero, add_zero, mul_zero] at e2
  -- (on bilinear maps `norm_smul` does not find its instance: use `opNorm_smul_le`)
  have e2' : ‖fderiv ℝ (fderiv ℝ fun y => u (y, Y.2)) Y.1‖ ≤
      ρ⁻¹ * (ρ⁻¹ * (C_S * (M₀ + Mf + Hf))) := by
    set L := fderiv ℝ (fderiv ℝ fun y => u (y, Y.2)) Y.1
    have hL : L = ρ⁻¹ • ρ⁻¹ • ρ • ρ • L := by
      rw [inv_smul_smul₀ hρ.ne', inv_smul_smul₀ hρ.ne']
    have hn : ‖ρ⁻¹‖ = ρ⁻¹ := by rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
    calc ‖L‖ = ‖ρ⁻¹ • ρ⁻¹ • ρ • ρ • L‖ := by rw [← hL]
      _ ≤ ‖ρ⁻¹‖ * (‖ρ⁻¹‖ * ‖ρ • ρ • L‖) := by
        refine (ContinuousLinearMap.opNorm_smul_le ρ⁻¹ (ρ⁻¹ • ρ • ρ • L)).trans ?_
        gcongr
        exact ContinuousLinearMap.opNorm_smul_le ρ⁻¹ (ρ • ρ • L)
      _ ≤ ρ⁻¹ * (ρ⁻¹ * (C_S * (M₀ + Mf + Hf))) := by
        rw [hn]
        gcongr
  have hS0 : 0 ≤ M₀ + Mf + Hf := by positivity
  have hρρ : ρ ^ 2 ≤ ρ := by nlinarith
  have hρ2p : 0 < ρ ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> rw [div_mul_eq_mul_div, le_div_iff₀ hρ2p]
  · nlinarith [norm_nonneg (fderiv ℝ (fun y => u (y, Y.2)) Y.1)]
  · have h := mul_le_mul_of_nonneg_right e2' hρ2p.le
    rw [show ρ⁻¹ * (ρ⁻¹ * (C_S * (M₀ + Mf + Hf))) * ρ ^ 2 = C_S * (M₀ + Mf + Hf) by
      field_simp] at h
    exact h
  · linarith

end ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

end
