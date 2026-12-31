/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive

/-!
# Smooth approximation and the time corrector (internal)

Lam–Lou, Remark 2.2.15 (p. 50), first part (`λ(τ) → μ₁` as `τ → ∞`). Tools for the averaging
step:

* `exists_contDiff_near`: a function continuous on a compact set `K ⊆ ℝᴺ × ℝ` is uniformly within
  `δ` on `K` of a smooth function on `ℝᴺ × ℝ` (Stone–Weierstrass, with the subalgebra of
  restrictions of smooth functions);
* `corr g`: for a smooth `g`, the corrector `G(x, t) = ∫_0^t g(x, s) ds − t ĝ(x)`,
  `ĝ(x) = ∫_0^1 g(x, s) ds`; it is smooth, vanishes at `t = 0` and `t = 1`, and
  `∂_t G = g − ĝ` (`corr_fderiv_t`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Lim

open Set Filter Topology
open scoped ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Smooth uniform approximation on a compact set** (Stone–Weierstrass). -/
theorem exists_contDiff_near {K : Set (E × ℝ)} (hK : IsCompact K) {f : E × ℝ → ℝ}
    (hf : ContinuousOn f K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : E × ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ X ∈ K, |f X - g X| < δ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let A : Subalgebra ℝ C(K, ℝ) :=
    { carrier := {h | ∃ g : E × ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ X : K, h X = g X}
      mul_mem' := by
        rintro a b ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
        exact ⟨fun X => g₁ X * g₂ X, hg₁.mul hg₂, fun X => by simp [h₁, h₂]⟩
      add_mem' := by
        rintro a b ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
        exact ⟨fun X => g₁ X + g₂ X, hg₁.add hg₂, fun X => by simp [h₁, h₂]⟩
      algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun X => by simp⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : (x : E × ℝ) ≠ y := fun h => hxy (Subtype.ext h)
    set q : E × ℝ → ℝ := fun Z => ‖Z.1 - (x : E × ℝ).1‖ ^ 2 + (Z.2 - (x : E × ℝ).2) ^ 2
      with hq
    have hqs : ContDiff ℝ ∞ q :=
      ((contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_const)).add
        ((contDiff_snd.sub contDiff_const).pow 2)
    let qK : C(K, ℝ) := ⟨fun Z => q Z, hqs.continuous.comp continuous_subtype_val⟩
    refine ⟨qK, ⟨qK, ⟨q, hqs, fun _ => rfl⟩, rfl⟩, ?_⟩
    change q x ≠ q y
    have hx : q x = 0 := by simp [hq]
    rw [hx]
    intro h0
    have h1 : ‖(y : E × ℝ).1 - (x : E × ℝ).1‖ ^ 2 = 0 ∧ ((y : E × ℝ).2 - (x : E × ℝ).2) ^ 2 = 0 :=
      (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h0.symm
    have e1 : (y : E × ℝ).1 = (x : E × ℝ).1 := by
      have := h1.1
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this
      exact this
    have e2 : (y : E × ℝ).2 = (x : E × ℝ).2 := by
      have := h1.2
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact this
    exact hne (Prod.ext e1.symm e2.symm)
  obtain ⟨⟨h, ⟨g, hg, hgh⟩⟩, hclose⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
      (fun X : K => f X) hf.domRestrict δ hδ
  refine ⟨g, hg, fun X hX => ?_⟩
  have h1 := hclose ⟨X, hX⟩
  simp only [Real.norm_eq_abs] at h1
  rw [abs_sub_comm]
  change |h ⟨X, hX⟩ - f X| < δ at h1
  rwa [hgh] at h1

/-- The time average `ĝ(x) = ∫_0^1 g(x, s) ds`. -/
@[expose] def tavg (g : E × ℝ → ℝ) (x : E) : ℝ := ∫ s in (0 : ℝ)..1, g (x, s)

/-- The corrector `G(x, t) = ∫_0^t g(x, s) ds − t ĝ(x)`. -/
@[expose] def corr (g : E × ℝ → ℝ) (X : E × ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..X.2, g (X.1, s)) - X.2 * tavg g X.1

theorem contDiff_prim {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun X : E × ℝ => ∫ s in (0 : ℝ)..X.2, g (X.1, s) := by
  have h := intervalIntegral.contDiff_parametric_primitive_of_contDiff
    (f := fun (x : E) (s : ℝ) => g (x, s)) (n := ⊤) (by
      change ContDiff ℝ ∞ (Function.uncurry (Function.curry g))
      rw [Function.uncurry_curry]; exact hg) 0
  exact h

theorem contDiff_tavg {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (tavg g) :=
  (contDiff_prim hg).comp (contDiff_id.prodMk contDiff_const)

theorem contDiff_corr {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (corr g) :=
  (contDiff_prim hg).sub (contDiff_snd.mul ((contDiff_tavg hg).comp contDiff_fst))

theorem corr_zero (g : E × ℝ → ℝ) (x : E) : corr g (x, 0) = 0 := by
  simp [corr]

theorem corr_one (g : E × ℝ → ℝ) (x : E) : corr g (x, 1) = 0 := by
  simp [corr, tavg]

/-- `∂_t G = g − ĝ` along the time line. -/
theorem hasDerivAt_corr {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : E) (t : ℝ) :
    HasDerivAt (fun s => corr g (x, s)) (g (x, t) - tavg g x) t := by
  have hc : Continuous fun s => g (x, s) := hg.continuous.comp (continuous_const.prodMk
    continuous_id)
  have h1 := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 := (hasDerivAt_id t).mul_const (tavg g x)
  simp only [id, one_mul] at h2
  exact h1.sub h2

/-- The derivative of a differentiable `F` in the direction `(0, 1)` is the time derivative. -/
theorem fderiv_t_eq {F : E × ℝ → ℝ} {X : E × ℝ} (hF : DifferentiableAt ℝ F X) {a : ℝ}
    (ha : HasDerivAt (fun s => F (X.1, s)) a X.2) : fderiv ℝ F X ((0 : E), (1 : ℝ)) = a := by
  have hcurve : HasDerivAt (fun s : ℝ => ((X.1, s) : E × ℝ)) ((0 : E), (1 : ℝ)) X.2 :=
    (hasDerivAt_const X.2 X.1).prodMk (hasDerivAt_id X.2)
  have h := hF.hasFDerivAt.comp_hasDerivAt (x := X.2) (by simpa using hcurve)
  exact h.unique ha

/-- **`∂_t G = g − ĝ`** (as the derivative in the direction `(0, 1)`). -/
theorem corr_fderiv_t {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (X : E × ℝ) :
    fderiv ℝ (corr g) X ((0 : E), (1 : ℝ)) = g X - tavg g X.1 :=
  fderiv_t_eq ((contDiff_corr hg).differentiable (by simp) X) (hasDerivAt_corr hg X.1 X.2)

/-- The spatial derivative of a function on `ℝᴺ × ℝ`. -/
@[expose] def dx (F : E × ℝ → ℝ) (X : E × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ F X).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem hasFDerivAt_dx {F : E × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (X : E × ℝ) :
    HasFDerivAt (fun y => F (y, X.2)) (dx F X) X.1 :=
  ((hF.differentiable (by simp) _).hasFDerivAt).comp X.1 (hasFDerivAt_prodMk_left X.1 X.2)

theorem continuous_dx {F : E × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : Continuous (dx F) :=
  (hF.continuous_fderiv (by simp)).clm_comp continuous_const

end ReactionDiffusionLib.LamLou.Internal.Ch02Lim

end
