/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Operator
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Touching calculus at a parabolic local maximum

A point `X₀ = (x₀, t₀)` is a *parabolic local maximum* of `θ` if `θ ≤ θ(X₀)` near `X₀` among the
points with `t ≤ t₀` (`IsLocalMaxOn θ {Y | Y.2 ≤ X₀.2} X₀`). For `θ ∈ C^{2,1}` near `X₀`:

* `isLocalMax_slice_of_isLocalMaxOn_past`: the space slice has a local maximum at `x₀`;
* `fderiv_slice_eq_zero_of_isLocalMaxOn_past`, `gradient_slice_eq_zero_of_isLocalMaxOn_past`:
  `D_x θ(X₀) = 0`;
* `sum_mul_hessian_nonpos_of_isLocalMaxOn_past`: `∑ Aᵢⱼ Dᵢⱼθ(X₀) ≤ 0` for `A ≥ 0`;
* `deriv_time_nonneg_of_isLocalMaxOn_past`: `θ_t(X₀) ≥ 0` (one-sided: only `t ≤ t₀` is used);
* `neg_mul_le_parabolicOp_of_isLocalMaxOn_past`: `−c θ ≤ θ_t + L θ` at `X₀`, and the minimum
  version `parabolicOp_le_neg_mul_of_isLocalMinOn_past`;
* `isLocalMaxOn_past_of_touch`: a function touching `u` from below at a local maximum of `u` on a
  set `R` that is a parabolic neighbourhood of `X₀` has a parabolic local maximum there;
* `prod_Ioc_mem_nhdsWithin_past`: `Ω × (0, T]` is a parabolic neighbourhood of its points when
  `Ω` is open.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Gen

open Filter Set Topology

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {V : Set (E × ℝ)} {θ u : E × ℝ → ℝ} {X₀ : E × ℝ}

/-- `Ω × (0, T]` is a parabolic neighbourhood (`t ≤ t₀`) of each of its points, `Ω` open. -/
theorem prod_Ioc_mem_nhdsWithin_past {Ω : Set E} (hΩ : IsOpen Ω) {T : ℝ}
    (hX₀ : X₀ ∈ Ω ×ˢ Ioc 0 T) : Ω ×ˢ Ioc 0 T ∈ 𝓝[{Y | Y.2 ≤ X₀.2}] X₀ := by
  rw [mem_nhdsWithin]
  refine ⟨Ω ×ˢ Ioi 0, hΩ.prod isOpen_Ioi, ⟨hX₀.1, hX₀.2.1⟩, fun Y hY => ?_⟩
  exact ⟨hY.1.1, hY.1.2, hY.2.trans hX₀.2.2⟩

/-- A function touching `u` from below on `V ∩ R` at a local maximum of `u` on `R`, where `R` is
a parabolic neighbourhood of `X₀`, has a parabolic local maximum at `X₀`. -/
theorem isLocalMaxOn_past_of_touch {R : Set (E × ℝ)} (hV : IsOpen V) (hX₀V : X₀ ∈ V)
    (hle : ∀ X ∈ V ∩ R, θ X ≤ u X) (heq : θ X₀ = u X₀) (hmax : IsLocalMaxOn u R X₀)
    (hR : R ∈ 𝓝[{Y | Y.2 ≤ X₀.2}] X₀) : IsLocalMaxOn θ {Y | Y.2 ≤ X₀.2} X₀ := by
  obtain ⟨U, hU, hUR⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmax
  filter_upwards [hR, nhdsWithin_le_nhds hU, nhdsWithin_le_nhds (hV.mem_nhds hX₀V)] with
    Y hYR hYU hYV
  have h1 := hle Y ⟨hYV, hYR⟩
  have h2 : u Y ≤ u X₀ := hUR ⟨hYU, hYR⟩
  rw [heq]
  exact h1.trans h2

/-- At a parabolic local maximum the space slice has a local maximum. -/
theorem isLocalMax_slice_of_isLocalMaxOn_past (hmax : IsLocalMaxOn θ {Y | Y.2 ≤ X₀.2} X₀) :
    IsLocalMax (fun y => θ (y, X₀.2)) X₀.1 := by
  have ht : Tendsto (fun y : E => (y, X₀.2)) (𝓝 X₀.1) (𝓝[{Y | Y.2 ≤ X₀.2}] X₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).tendsto' _ _ rfl,
      Eventually.of_forall fun y => le_refl X₀.2⟩
  exact ht.eventually hmax

theorem fderiv_slice_eq_zero_of_isLocalMaxOn_past
    (hmax : IsLocalMaxOn θ {Y | Y.2 ≤ X₀.2} X₀) :
    fderiv ℝ (fun y => θ (y, X₀.2)) X₀.1 = 0 :=
  (isLocalMax_slice_of_isLocalMaxOn_past hmax).fderiv_eq_zero

theorem gradient_slice_eq_zero_of_isLocalMaxOn_past
    (hmax : IsLocalMaxOn θ {Y | Y.2 ≤ X₀.2} X₀) :
    gradient (fun y => θ (y, X₀.2)) X₀.1 = 0 := by
  simp only [gradient, fderiv_slice_eq_zero_of_isLocalMaxOn_past hmax, map_zero]

/-- `∑ Aᵢⱼ Dᵢⱼ θ(X₀) ≤ 0` at a parabolic local maximum, for `A` with nonnegative quadratic form
(not necessarily symmetric). -/
theorem sum_mul_hessian_nonpos_of_isLocalMaxOn_past (hθ : IsC21On V θ) (hX₀ : X₀ ∈ V)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ ξ : E, 0 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j)
    (hmax : IsLocalMaxOn θ {Y | Y.2 ≤ X₀.2} X₀) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (fun y => θ (y, X₀.2))) X₀.1
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 := by
  refine TauCeti.PDE.sum_mul_fderiv_fderiv_nonpos_of_isLocalMax (fun ξ => ?_)
    (IsC21On.contDiffAt_slice hθ hX₀) (isLocalMax_slice_of_isLocalMaxOn_past hmax)
  have h := hA ξ
  simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  convert h using 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `θ_t(X₀) ≥ 0` at a parabolic local maximum (only times `t ≤ t₀` are compared). -/
theorem deriv_time_nonneg_of_isLocalMaxOn_past (hθ : IsC21On V θ) (hX₀ : X₀ ∈ V)
    (hmax : IsLocalMaxOn θ {Y | Y.2 ≤ X₀.2} X₀) :
    0 ≤ deriv (fun s => θ (X₀.1, s)) X₀.2 := by
  set d := deriv (fun s => θ (X₀.1, s)) X₀.2
  have ht : Tendsto (fun s : ℝ => (X₀.1, s)) (𝓝[Iic X₀.2] X₀.2) (𝓝[{Y | Y.2 ≤ X₀.2}] X₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.prodMk continuous_id).tendsto' _ _
      rfl).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs => hs⟩
  have hmax' : IsLocalMaxOn (fun s => θ (X₀.1, s)) (Iic X₀.2) X₀.2 := ht.eventually hmax
  have hd := (IsC21On.hasDerivAt_time hθ hX₀).hasFDerivAt.hasFDerivWithinAt
    (s := Iic X₀.2)
  have hcone : (-1 : ℝ) ∈ posTangentConeAt (Iic X₀.2) X₀.2 := by
    refine mem_posTangentConeAt_of_segment_subset ?_
    rw [segment_symm, segment_eq_Icc (by linarith)]
    exact fun s hs => hs.2
  have := hmax'.hasFDerivWithinAt_nonpos hd hcone
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at this
  linarith

variable {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}

/-- **The touching inequality at a parabolic local maximum.** If `θ ∈ C^{2,1}` near `X₀` has a
parabolic local maximum at `X₀` and `a(X₀) ≥ 0`, then `−c(X₀) θ(X₀) ≤ θ_t(X₀) + L θ(X₀)`. -/
theorem neg_mul_le_parabolicOp_of_isLocalMaxOn_past (hθ : IsC21On V θ) (hX₀ : X₀ ∈ V)
    (hA : ∀ ξ : E, 0 ≤ ∑ i, ∑ j, a X₀ i j * ξ i * ξ j)
    (hmax : IsLocalMaxOn θ {Y | Y.2 ≤ X₀.2} X₀) :
    -(c X₀ * θ X₀) ≤ parabolicOp a b c θ X₀ := by
  rw [parabolicOp_apply', fderiv_slice_eq_zero_of_isLocalMaxOn_past hmax]
  have h1 := deriv_time_nonneg_of_isLocalMaxOn_past hθ hX₀ hmax
  have h2 := sum_mul_hessian_nonpos_of_isLocalMaxOn_past hθ hX₀ hA hmax
  simp only [zero_apply]
  linarith

/-- The minimum version: at a parabolic local minimum, `θ_t + L θ ≤ −c θ`. -/
theorem parabolicOp_le_neg_mul_of_isLocalMinOn_past (hθ : IsC21On V θ) (hX₀ : X₀ ∈ V)
    (hA : ∀ ξ : E, 0 ≤ ∑ i, ∑ j, a X₀ i j * ξ i * ξ j)
    (hmin : IsLocalMinOn θ {Y | Y.2 ≤ X₀.2} X₀) :
    parabolicOp a b c θ X₀ ≤ -(c X₀ * θ X₀) := by
  have h := neg_mul_le_parabolicOp_of_isLocalMaxOn_past (b := b) (c := c)
    (IsC21On.neg hθ) hX₀ hA hmin.neg
  rw [parabolicOp_neg] at h
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Gen

end
