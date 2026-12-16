/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Scaling
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Oscillation on `Q_1` by the first derivatives

Infrastructure for Krylov, GSM 96, Theorem 4.2.6 (p. 103): "the left-hand side of (10) with
`r = 1` is obviously less than a constant `N = N(d)` times `max_{Q_1}(|u_xxx|² + |u_txx|²)`".

* `convex_eBall`: Euclidean balls are convex.
* `norm_sub_le_of_deriv_le`: if `|D_k g| ≤ M` and `|g_t| ≤ M` on `Q_1`, then
  `|g(z) - g(z')| ≤ (2d + 1) M` for `z, z' ∈ Q_1` (mean value theorem along a segment in `x` and
  one in `t`).
* `norm_sub_setAverage_le`: if `|g(z) - g(z')| ≤ D` on `Q`, then `|g(z) - g_Q| ≤ D` on `Q`.
* `setAverage_le_of_le`: `⨍_Q f ≤ C` if `f ≤ C` on `Q`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ}

theorem convex_eBall (r : ℝ) : Convex ℝ (eBall d r) := by
  set L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have : eBall d r = L.toLinearEquiv.toLinearMap ⁻¹' Metric.ball 0 r := by
    ext x
    simp [eBall, L, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rw [this]
  exact (convex_ball 0 r).linear_preimage _

theorem abs_coord_lt_of_mem_eBall {r : ℝ} {x : Fin d → ℝ} (hx : x ∈ eBall d r) (k : Fin d) :
    |x k| < r := by
  have h1 : x k ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
  have h2 : |x k| ≤ Real.sqrt (∑ j, x j ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
  exact h2.trans_lt hx

theorem integrableOn_cyl_of_continuous' {G : Type*} [NormedAddCommGroup G]
    {g : ℝ × (Fin d → ℝ) → G} (hg : Continuous g) (S R : ℝ) : IntegrableOn g (cyl d S R) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Fin d → ℝ) R)
    ).exists_bound_of_continuousOn (f := g) (s := Icc 0 S ×ˢ Metric.closedBall 0 R)
    hg.continuousOn
  exact Measure.integrableOn_of_bounded (M := M) (volume_cyl_lt_top S R).ne
    hg.aestronglyMeasurable (ae_restrict_of_forall_mem (measurableSet_cyl S R) fun z hz =>
      hM z ⟨Ioo_subset_Icc_self hz.1, eBall_subset_closedBall R hz.2⟩)

/-- The derivative of `g` along `(0, w)` in terms of the partial derivatives. -/
theorem dd_space_eq_sum {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℝ × (Fin d → ℝ) → G) (w : Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) :
    dd ((0 : ℝ), w) g z = ∑ k, w k • dd (dirX k) g z := by
  have hv : ((0 : ℝ), w) = ∑ k, w k • dirX (d := d) k := by
    refine Prod.ext ?_ ?_
    · simp [dirX, Prod.fst_sum]
    · funext l
      simp [dirX, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  simp only [dd]
  rw [hv, map_sum]
  simp

/-- **Oscillation by the first derivatives on `Q_1`.** -/
theorem norm_sub_le_of_deriv_le {g : ℝ × (Fin d → ℝ) → ℂ} (hg : Differentiable ℝ g) {M : ℝ}
    (hx : ∀ z ∈ cylQ d 1, ∀ k, ‖dd (dirX k) g z‖ ≤ M)
    (ht : ∀ z ∈ cylQ d 1, ‖dd dirT g z‖ ≤ M) :
    ∀ z ∈ cylQ d 1, ∀ z' ∈ cylQ d 1, ‖g z - g z'‖ ≤ (2 * d + 1) * M := by
  rintro ⟨t, x⟩ ⟨htI, hxB⟩ ⟨t', x'⟩ ⟨htI', hxB'⟩
  rw [one_pow] at htI htI'
  -- the segment in `x`
  have hspace : ‖g (t, x) - g (t, x')‖ ≤ 2 * d * M := by
    set v : ℝ × (Fin d → ℝ) := ((0 : ℝ), x - x')
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (t, x') + s • v ∈ cylQ d 1 := by
      intro s hs
      refine ⟨by simpa [v, one_pow] using htI, ?_⟩
      have := (convex_eBall (d := d) 1).add_smul_sub_mem hxB' hxB hs
      simpa [v] using this
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
      (f := fun s => g ((t, x') + s • v)) (f' := fun s => dd v g ((t, x') + s • v))
      (C := 2 * d * M) (fun s _ => (hasDerivAt_dd hg _ v s).hasDerivWithinAt) (fun s hs => ?_)
      1 ⟨zero_le_one, le_rfl⟩
    · simpa [v] using h
    · rw [dd_space_eq_sum]
      refine (norm_sum_le _ _).trans ?_
      have : ∀ k, ‖(x - x') k • dd (dirX k) g ((t, x') + s • v)‖ ≤ 2 * M := by
        intro k
        rw [norm_smul, Real.norm_eq_abs]
        have hk : |(x - x') k| ≤ 2 := by
          have := abs_coord_lt_of_mem_eBall hxB k
          have := abs_coord_lt_of_mem_eBall hxB' k
          simp only [Pi.sub_apply]
          linarith [abs_sub (x k) (x' k)]
        exact mul_le_mul hk (hx _ (hmem s (Ico_subset_Icc_self hs)) k) (norm_nonneg _)
          zero_le_two
      refine (Finset.sum_le_sum fun k _ => this k).trans (le_of_eq ?_)
      simp; ring
  -- the segment in `t`
  have htime : ‖g (t, x') - g (t', x')‖ ≤ M := by
    set v : ℝ × (Fin d → ℝ) := (t - t', 0)
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (t', x') + s • v ∈ cylQ d 1 := by
      intro s hs
      refine ⟨?_, by simpa [v] using hxB'⟩
      have := (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem htI' htI hs
      simpa [v, one_pow] using this
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
      (f := fun s => g ((t', x') + s • v)) (f' := fun s => dd v g ((t', x') + s • v))
      (C := M) (fun s _ => (hasDerivAt_dd hg _ v s).hasDerivWithinAt) (fun s hs => ?_)
      1 ⟨zero_le_one, le_rfl⟩
    · simpa [v] using h
    · have hv : v = (t - t') • dirT (d := d) := by simp [v, dirT]
      have : dd v g ((t', x') + s • v) = (t - t') • dd dirT g ((t', x') + s • v) := by
        simp only [dd, hv, map_smul]
      rw [this, norm_smul, Real.norm_eq_abs]
      have hk : |t - t'| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [htI.1, htI.2, htI'.1, htI'.2]
      exact (mul_le_mul hk (ht _ (hmem s (Ico_subset_Icc_self hs))) (norm_nonneg _)
        zero_le_one).trans (by simp)
  calc ‖g (t, x) - g (t', x')‖ ≤ ‖g (t, x) - g (t, x')‖ + ‖g (t, x') - g (t', x')‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * d * M + M := add_le_add hspace htime
    _ = (2 * d + 1) * M := by ring

/-- `|g(z) - g_Q| ≤ D` on `Q` if the oscillation of `g` on `Q` is at most `D`. -/
theorem norm_sub_setAverage_le {g : ℝ × (Fin d → ℝ) → ℂ} (hg : Continuous g) {D : ℝ}
    (hD : ∀ z ∈ cylQ d 1, ∀ z' ∈ cylQ d 1, ‖g z - g z'‖ ≤ D) :
    ∀ z ∈ cylQ d 1, ‖g z - ⨍ w in cylQ d 1, g w‖ ≤ D := by
  intro z hz
  have hV : 0 < volume.real (cylQ d 1) := volume_cyl_pos (d := d) (by norm_num) (by norm_num)
  have hV' := hV.ne'
  have hfin : volume (cylQ d 1) < ⊤ := volume_cyl_lt_top _ _
  have hgi : IntegrableOn g (cylQ d 1) := integrableOn_cyl_of_continuous' hg _ _
  have hc : IntegrableOn (fun _ : ℝ × (Fin d → ℝ) => g z) (cylQ d 1) := integrableOn_const hfin.ne
  have h1 : g z - ⨍ w in cylQ d 1, g w =
      (volume.real (cylQ d 1))⁻¹ • ∫ w in cylQ d 1, (g z - g w) := by
    rw [integral_sub hc hgi, setIntegral_const, setAverage_eq, smul_sub, smul_smul,
      inv_mul_cancel₀ hV.ne', one_smul]
  rw [h1, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hV]
  have h2 := norm_setIntegral_le_of_norm_le_const hfin fun w hw => hD z hz w hw
  calc (volume.real (cylQ d 1))⁻¹ * ‖∫ w in cylQ d 1, (g z - g w)‖
      ≤ (volume.real (cylQ d 1))⁻¹ * (D * volume.real (cylQ d 1)) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hV.le)
    _ = D := by field_simp

/-- `⨍_Q f ≤ C` if `f ≤ C` on `Q`. -/
theorem setAverage_le_of_le {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ × (Fin d → ℝ) → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ z ∈ cylQ d ρ, f z ≤ C) : ⨍ z in cylQ d ρ, f z ≤ C := by
  have hV : 0 < volume.real (cylQ d ρ) := volume_cyl_pos (d := d) (by positivity) hρ
  have hV' := hV.ne'
  have hfin : volume (cylQ d ρ) < ⊤ := volume_cyl_lt_top _ _
  rw [setAverage_eq, smul_eq_mul]
  have h := setIntegral_mono_on (integrableOn_cyl_of_continuous hf _ _)
    (integrableOn_const (C := C) hfin.ne) (measurableSet_cylQ ρ) hC
  rw [setIntegral_const, smul_eq_mul] at h
  calc (volume.real (cylQ d ρ))⁻¹ * ∫ z in cylQ d ρ, f z
      ≤ (volume.real (cylQ d ρ))⁻¹ * (volume.real (cylQ d ρ) * C) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hV.le)
    _ = C := by field_simp

end ReactionDiffusionLib.Krylov

end
