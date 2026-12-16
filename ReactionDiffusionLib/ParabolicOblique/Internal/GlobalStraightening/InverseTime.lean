/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.InverseFamily
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The inverse of a time-dependent `C^{1,1}` family is again such a family

Let `Φ` be an `IsC11Family Φ DΦ Φt K L M H` with every `Φ(t, ·)` onto, and assume that for almost
every `t` the time derivative `∂_tΦ(t, x) = Φt(t, x)` exists for **all** `x` (this holds for the
globalised straightening map, whose time derivative exists off two times). Then:
* `norm_sub_sub_deriv_le`: `‖Φ(t, a) − Φ(t, b) − DΦ(t, b)(a − b)‖ ≤ K ‖a − b‖²`;
* `hasDerivAt_invFam_time`: `∂_t Φ(t, ·)⁻¹ y = −DΦ(t, x)⁻¹ Φt(t, x)` with `x = Φ(t, ·)⁻¹ y`, at
  every such `t`;
* `isC11Family_invFam`: `(t, y) ↦ Φ(t, ·)⁻¹ y` is an `IsC11Family` with constants
  `L³ K`, `M`, `L`, `L H`.

## References

* See also L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  revised ed., CRC Press, 2015.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function Metric Asymptotics
open scoped NNReal

variable {d : ℕ}

/-- The candidate time derivative `−DΦ(t, x)⁻¹ Φt(t, x)`, `x = Φ(t, ·)⁻¹ y`, of the inverse. -/
noncomputable def invFamT (Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (t : ℝ) (y : Fin d → ℝ) :
    Fin d → ℝ :=
  -DinvFam DΦ Φ t y (Φt t (invFam Φ t y))

namespace IsC11Family

variable {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
  (h : IsC11Family Φ DΦ Φt K L M H) (hs : ∀ t, Surjective (Φ t))
include h

/-- The second-order Taylor bound `‖Φ(a) − Φ(b) − DΦ(b)(a − b)‖ ≤ K ‖a − b‖²`. -/
theorem norm_sub_sub_deriv_le (t : ℝ) (a b : Fin d → ℝ) :
    ‖Φ t a - Φ t b - DΦ t b (a - b)‖ ≤ K * ‖a - b‖ ^ 2 := by
  set s := closedBall b ‖a - b‖
  have hd : ∀ z ∈ s, HasFDerivWithinAt (fun z => Φ t z - DΦ t b z) (DΦ t z - DΦ t b) s z :=
    fun z _ => ((h.hasFDerivAt t z).sub (DΦ t b).hasFDerivAt).hasFDerivWithinAt
  have hbd : ∀ z ∈ s, ‖DΦ t z - DΦ t b‖ ≤ K * ‖a - b‖ := fun z hz => by
    have := (h.lipschitz_deriv t).dist_le_mul z b
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hz) K.coe_nonneg)
  have hb : b ∈ s := mem_closedBall_self (norm_nonneg _)
  have ha : a ∈ s := by rw [mem_closedBall, dist_eq_norm]
  have := (convex_closedBall b ‖a - b‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hbd hb ha
  calc ‖Φ t a - Φ t b - DΦ t b (a - b)‖ = ‖(Φ t a - DΦ t b a) - (Φ t b - DΦ t b b)‖ := by
        rw [map_sub]; abel_nf
    _ ≤ K * ‖a - b‖ * ‖a - b‖ := this
    _ = K * ‖a - b‖ ^ 2 := by ring

include hs in
/-- **Time derivative of the inverse** at every `t` where `∂_tΦ(t, ·) = Φt(t, ·)` everywhere. -/
theorem hasDerivAt_invFam_time {t : ℝ} (ht : ∀ x, HasDerivAt (fun s => Φ s x) (Φt t x) t)
    (y : Fin d → ℝ) :
    HasDerivAt (fun s => invFam Φ s y) (invFamT Φ Φt DΦ t y) t := by
  set x := invFam Φ t y
  set e := h.derivEquiv t x
  set v := Φt t x
  have hBinv : DinvFam DΦ Φ t y = (e.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) := h.DinvFam_eq t y
  have he : ((e : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = DΦ t x :=
    h.coe_derivEquiv t x
  set Q : ℝ := L * (L * H + 1 + K * (L * H) ^ 2)
  have hH := h.H_nonneg
  have hQ : 0 ≤ Q := by positivity
  refine HasDerivAt.of_isLittleO (isLittleO_iff.2 fun c hc => ?_)
  set δ := c / (Q + 1)
  have hδ : 0 < δ := div_pos hc (by linarith)
  have hQδ : Q * δ ≤ c := by
    change Q * (c / (Q + 1)) ≤ c
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  -- (i) continuity of `s ↦ DΦ(s, x)`
  have hc1 : ∀ᶠ s in 𝓝 t, ‖DΦ t x - DΦ s x‖ ≤ δ := by
    have hcont : Continuous fun s => DΦ s x :=
      h.continuous_deriv.comp (continuous_id.prodMk continuous_const)
    filter_upwards [(Metric.tendsto_nhds.1 (hcont.tendsto t)) δ hδ] with s hs
    rw [dist_eq_norm, norm_sub_rev] at hs; exact hs.le
  -- (ii) the time derivative of `Φ` at `(t, x)`
  have hc2 : ∀ᶠ s in 𝓝 t, ‖Φ s x - Φ t x - (s - t) • v‖ ≤ δ * ‖s - t‖ :=
    isLittleO_iff.1 (ht x).isLittleO hδ
  -- (iii) closeness of `s`
  have hc3 : ∀ᶠ s in 𝓝 t, |s - t| ≤ δ := by
    filter_upwards [Metric.closedBall_mem_nhds t hδ] with s hs
    rwa [mem_closedBall, Real.dist_eq] at hs
  filter_upwards [hc1, hc2, hc3] with s h1 h2 h3
  set w := invFam Φ s y - x
  have hw : ‖w‖ ≤ L * H * |s - t| := h.norm_invFam_sub_time_le hs s t y
  set R1 := Φ s (invFam Φ s y) - Φ s x - DΦ s x w
  set R2 := Φ s x - Φ t x - (s - t) • v
  have hR1 : ‖R1‖ ≤ K * ‖w‖ ^ 2 := by
    have := h.norm_sub_sub_deriv_le s (invFam Φ s y) x
    simpa [R1, w] using this
  have hy : Φ s (invFam Φ s y) = Φ t x := by rw [apply_invFam hs, apply_invFam hs]
  have hinv : ∀ u, (e.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (DΦ t x u) = u := fun u => by
    rw [← he]; exact e.symm_apply_apply u
  have halg : (DΦ t x - DΦ s x) w - R2 - R1 = DΦ t x w + (s - t) • v := by
    simp only [R1, R2, hy, sub_apply]; abel
  have key : invFam Φ s y - invFam Φ t y - (s - t) • invFamT Φ Φt DΦ t y =
      (e.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) ((DΦ t x - DΦ s x) w - R2 - R1) := by
    rw [halg, map_add, map_smul, hinv, invFamT, hBinv]
    simp only [smul_neg, sub_neg_eq_add]
    rfl
  rw [key]
  have hst : 0 ≤ |s - t| := abs_nonneg _
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
  have hL := L.coe_nonneg
  have hK := K.coe_nonneg
  have hnorm := h.norm_derivEquiv_symm_le t x
  have hsum : ‖(DΦ t x - DΦ s x) w - R2 - R1‖ ≤ δ * ‖w‖ + δ * |s - t| + K * ‖w‖ ^ 2 := by
    refine (_root_.norm_sub_le _ _).trans
      (add_le_add ((_root_.norm_sub_le _ _).trans (add_le_add ?_ ?_)) hR1)
    · exact ((DΦ t x - DΦ s x).le_opNorm w).trans (mul_le_mul_of_nonneg_right h1 hw0)
    · simpa [Real.norm_eq_abs] using h2
  have hw2 : K * ‖w‖ ^ 2 ≤ K * (L * H) ^ 2 * |s - t| * δ := by
    have : ‖w‖ ^ 2 ≤ (L * H * |s - t|) ^ 2 := pow_le_pow_left₀ hw0 hw 2
    calc K * ‖w‖ ^ 2 ≤ K * (L * H * |s - t|) ^ 2 := mul_le_mul_of_nonneg_left this hK
      _ = K * (L * H) ^ 2 * |s - t| * |s - t| := by ring
      _ ≤ K * (L * H) ^ 2 * |s - t| * δ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hw1 : δ * ‖w‖ ≤ δ * (L * H * |s - t|) := mul_le_mul_of_nonneg_left hw hδ.le
  rw [Real.norm_eq_abs]
  calc ‖(e.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) ((DΦ t x - DΦ s x) w - R2 - R1)‖
      ≤ L * ‖(DΦ t x - DΦ s x) w - R2 - R1‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    _ ≤ L * (δ * (L * H * |s - t|) + δ * |s - t| + K * (L * H) ^ 2 * |s - t| * δ) :=
        mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) hL
    _ = Q * δ * |s - t| := by ring
    _ ≤ c * |s - t| := mul_le_mul_of_nonneg_right hQδ hst

include hs in
/-- **The inverse family.** If every `Φ(t, ·)` is onto and, for almost every `t`, `∂_tΦ(t, x)`
exists for all `x`, then `(t, y) ↦ Φ(t, ·)⁻¹ y` is an `IsC11Family` with derivative
`(DΦ ∘ Φ⁻¹)⁻¹`, time derivative `−(DΦ ∘ Φ⁻¹)⁻¹ Φt ∘ Φ⁻¹` and constants `L³ K`, `M`, `L`, `L H`. -/
theorem isC11Family_invFam
    (htime : ∀ᵐ t : ℝ, ∀ x, HasDerivAt (fun s => Φ s x) (Φt t x) t) :
    IsC11Family (invFam Φ) (DinvFam DΦ Φ) (invFamT Φ Φt DΦ) (L * K * L * L) M.toNNReal L
      (L * H) where
  hasFDerivAt t y := h.hasFDerivAt_invFam hs t y
  lipschitz_deriv t := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [dist_eq_norm, dist_eq_norm]
    simpa using h.norm_DinvFam_sub_le hs t y y'
  norm_deriv_le t y := h.norm_DinvFam_le t y
  continuous_deriv := h.continuous_DinvFam hs
  antilipschitz t := h.antilipschitz_invFam hs t
  lip_time t t' y := h.norm_invFam_sub_time_le hs t t' y
  hasDerivAt_time := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst.ae htime).mono fun z hz =>
      h.hasDerivAt_invFam_time hs hz z.2
  measurable_time := by
    have hv : Measurable fun z : ℝ × (Fin d → ℝ) => Φt z.1 (invFam Φ z.1 z.2) :=
      h.measurable_time.comp (measurable_fst.prodMk (h.continuous_invFam hs).measurable)
    exact (Continuous.measurable2 (c := fun (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) w => A w)
      (continuous_fst.clm_apply continuous_snd) (h.continuous_DinvFam hs).measurable hv).neg
  norm_time_le t y := by
    rw [invFamT, norm_neg]
    calc ‖DinvFam DΦ Φ t y (Φt t (invFam Φ t y))‖
        ≤ ‖DinvFam DΦ Φ t y‖ * ‖Φt t (invFam Φ t y)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * H := mul_le_mul (h.norm_DinvFam_le t y) (h.norm_time_le t _) (norm_nonneg _)
          L.coe_nonneg

end IsC11Family

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
