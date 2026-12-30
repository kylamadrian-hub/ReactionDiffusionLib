/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Regularity.Diff
public import ReactionDiffusionLib.Competition.Internal.Cauchy.KernelHelpers

/-!
# The space derivative of a mild solution is a mild solution

`lv_dx_mild`: let `st_Mild w Q a b M`, `T > 0`, and on the slab `(a + T, b) × ℝ` let `w_x(t, ·)`
be bounded and Lipschitz, `Q(t, ·)` Lipschitz with derivative `Q_x(t, ·)`, where `Q_x` is
measurable and bounded. Then `w_x` is a mild solution of `(w_x)_t − (w_x)_xx = Q_x` on
`(a + T, b)`.

Proof: differentiate the restarted Duhamel formula in `x`. The derivative of `G_T ⋆ w(t₁)` is
`G_T ⋆ w_x(t₁)` (`st_conv_deriv`); the derivative of the Duhamel term is obtained by
differentiating the kernel (`eq_pot_hasDerivAt`), and for each `τ` the kernel derivative is moved
back onto `Q` (`st_conv_hasDerivAt1` against `st_conv_deriv`, uniqueness of derivatives).
-/

public section

open ReactionDiffusionLib.Cauchy

namespace ReactionDiffusionLib.Competition.Internal.Regularity

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Competition.Internal.Cauchy

/-- Derivative in `x` of the Duhamel term of a mild solution (kernel differentiated). -/
theorem lv_duh_hasDerivAt {Q : ℝ × ℝ → ℝ} {M : ℝ} (hQm : Measurable Q) (hQM : ∀ q, |Q q| ≤ M)
    {t₁ T : ℝ} (hT : 0 < T) (x : ℝ) :
    HasDerivAt (fun y => ∫ τ in (0 : ℝ)..T, ∫ z, heatKernel (T - τ) (y - z) * Q (t₁ + τ, z))
      (∫ τ in (0 : ℝ)..T, ∫ z, eqK (T - τ) (x - z) * Q (t₁ + τ, z)) x := by
  have hQm' : Measurable (fun p : ℝ × ℝ => Q (t₁ + p.1, p.2)) :=
    hQm.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  obtain ⟨-, -, h2⟩ := hasDerivAt_heatPotential_drift (T := T) (M := M) (MA := 0) hT (a := fun _ =>
      0)
    (c := fun _ => 0) (f := fun τ z => Q (t₁ + τ, z)) continuousOn_const continuousOn_const
    (fun _ _ => le_rfl) hQm'.aestronglyMeasurable
    (fun τ _ => (hQm.comp measurable_prodMk_left).aestronglyMeasurable)
    (fun τ _ z => hQM _) x
  simp only [Real.exp_zero, one_mul, sub_zero] at h2
  exact h2

/-- **The space derivative of a mild solution is a mild solution.** -/
theorem lv_dx_mild {w Q Qx : ℝ × ℝ → ℝ} {a b M T Λ B M' : ℝ} (hw : IsWholeLineMild w Q a b M)
    (hT : 0 < T) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) (hM' : 0 ≤ M')
    (hwxL : ∀ t ∈ Ioo (a + T) b, ∀ x y,
      |deriv (fun z => w (t, z)) x - deriv (fun z => w (t, z)) y| ≤ Λ * |x - y|)
    (hwxM : ∀ t ∈ Ioo (a + T) b, ∀ x, |deriv (fun z => w (t, z)) x| ≤ M')
    (hQL : ∀ t ∈ Ioo (a + T) b, ∀ x y, |Q (t, x) - Q (t, y)| ≤ B * |x - y|)
    (hQx : ∀ t ∈ Ioo (a + T) b, ∀ x, HasDerivAt (fun y => Q (t, y)) (Qx (t, x)) x)
    (hQxm : Measurable Qx) (hQxM : ∀ q, |Qx q| ≤ M') :
    IsWholeLineMild (fun q => deriv (fun y => w (q.1, y)) q.2) Qx (a + T) b M' where
  src_measurable := hQxm
  src_bound := hQxM
  continuousOn := wholeLineMild_deriv_continuousOn (hw.mono (by linarith) le_rfl) hΛ
    fun t ht x x' => hwxL t ht x' x
  bound := hwxM
  restart t₁ T' x h1 h2 h3 := by
    have ht₁ : t₁ ∈ Ioo (a + T) b := ⟨h1, by linarith⟩
    have hat : a < t₁ - T := by linarith
    have hφm : Measurable (fun y => w (t₁, y)) :=
      (IsWholeLineMild.continuous_slice hw ⟨by linarith, by linarith⟩).measurable
    have hφd : ∀ y, HasDerivAt (fun y => w (t₁, y)) (deriv (fun z => w (t₁, z)) y) y :=
      fun y => (wholeLineMild_hasDerivAt_space hw hT hat (by linarith) y).1
    have hφlip := lip_of_hasDerivAt hφd (hwxM t₁ ht₁)
    have hA : HasDerivAt (heatConv T' fun y => w (t₁, y))
        (heatConv T' (fun y => deriv (fun z => w (t₁, z)) y) x) x :=
      hasDerivAt_heatConv_of_lipschitz h2 hM' hφm (measurable_deriv _)
        (fun x => integrable_heatKernel_mul T' x hφm.aestronglyMeasurable (hw.bound t₁
          ⟨by linarith, by linarith⟩)) hφlip (ae_of_all _ hφd) x
    have hBd := lv_duh_hasDerivAt (t₁ := t₁) hw.src_measurable hw.src_bound h2 x
    have hEq : (∫ τ in (0 : ℝ)..T', ∫ z, eqK (T' - τ) (x - z) * Q (t₁ + τ, z)) =
        ∫ τ in (0 : ℝ)..T', ∫ z, heatKernel (T' - τ) (x - z) * Qx (t₁ + τ, z) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(MeasureTheory.Measure.ae_ne MeasureTheory.volume) T'] with τ hne hτ
      rw [uIoc_of_le h2.le] at hτ
      have hs : 0 < T' - τ := sub_pos.2 (lt_of_le_of_ne hτ.2 hne)
      have hτm : t₁ + τ ∈ Ioo (a + T) b := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hQτm : Measurable (fun z => Q (t₁ + τ, z)) :=
        hw.src_measurable.comp (measurable_const.prodMk measurable_id)
      have hQxτm : Measurable (fun z => Qx (t₁ + τ, z)) :=
        hQxm.comp (measurable_const.prodMk measurable_id)
      have e1 := st_conv_hasDerivAt1 hs hQτm (fun y => hw.src_bound _) x
      have e2 := hasDerivAt_heatConv_of_lipschitz hs hB hQτm hQxτm
        (fun x => integrable_heatKernel_mul _ x hQτm.aestronglyMeasurable fun y => hw.src_bound _)
        (hQL _ hτm) (ae_of_all _ (hQx _ hτm)) x
      exact e1.unique e2
    have hfun : (fun y => w (t₁ + T', y)) = fun y => heatConv T' (fun y => w (t₁, y)) y +
        ∫ τ in (0 : ℝ)..T', ∫ z, heatKernel (T' - τ) (y - z) * Q (t₁ + τ, z) := by
      funext y
      exact hw.restart t₁ T' y (by linarith) h2 h3
    have hD : HasDerivAt (fun y => w (t₁ + T', y))
        (heatConv T' (fun y => deriv (fun z => w (t₁, z)) y) x +
          ∫ τ in (0 : ℝ)..T', ∫ z, heatKernel (T' - τ) (x - z) * Qx (t₁ + τ, z)) x := by
      rw [hfun, ← hEq]; exact hA.add hBd
    exact hD.deriv

end ReactionDiffusionLib.Competition.Internal.Regularity
