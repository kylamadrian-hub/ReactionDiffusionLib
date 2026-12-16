/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LipschitzApprox

/-!
# Mollification on a finite-dimensional inner product space

Standard mollifiers `ρ_j` (normed bump functions with radii `1/(j+1)`, `2/(j+1)`) and the
mollifications `moll j g = ρ_j ⋆ g` of functions with values in a real Banach space: smoothness,
sup bounds, convergence (everywhere for continuous `g`, almost everywhere for locally integrable
`g`, by the Lebesgue differentiation theorem), vanishing away from the support, Lipschitz bounds,
and the directional derivative `D(ρ_j ⋆ g)(z) e = (ρ_j ⋆ G)(z)` for `g` Lipschitz along the
direction `e` with almost-everywhere line derivative `G`.

These are the elliptic (`ℝ^d`) counterparts of the mollifier lemmas of
`ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LipschitzApprox`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Appendix C.5 (mollifiers) (item number not
  verified).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, §7.2.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Internal

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
open scoped ENNReal Convolution NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The bump function with radii `1/(j+1)` and `2/(j+1)`. -/
noncomputable def mollBump (j : ℕ) : ContDiffBump (0 : E) :=
  ⟨1 / ((j : ℝ) + 1), 2 / ((j : ℝ) + 1), by positivity, by
    apply div_lt_div_of_pos_right (by norm_num) (by positivity)⟩

omit [InnerProductSpace ℝ E] in
theorem mollBump_rOut (j : ℕ) : (mollBump (E := E) j).rOut = 2 / ((j : ℝ) + 1) := rfl

omit [InnerProductSpace ℝ E] in
theorem tendsto_mollBump_rOut :
    Tendsto (fun j : ℕ => (mollBump (E := E) j).rOut) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  simp only [mollBump_rOut]
  field_simp

omit [InnerProductSpace ℝ E] in
theorem mollBump_rOut_le (j : ℕ) :
    (mollBump (E := E) j).rOut ≤ 2 * (mollBump (E := E) j).rIn := by
  simp only [mollBump]
  rw [mul_one_div]

omit [InnerProductSpace ℝ E] in
theorem mollBump_rOut_anti {j k : ℕ} (hjk : j ≤ k) :
    (mollBump (E := E) k).rOut ≤ (mollBump (E := E) j).rOut := by
  simp only [mollBump_rOut]
  have : (j : ℝ) ≤ k := by exact_mod_cast hjk
  gcongr

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

/-- The mollification `ρ_j ⋆ g`. -/
noncomputable def moll (j : ℕ) (g : E → E') : E → E' :=
  (mollBump j).normed volume ⋆[lsmul ℝ ℝ, volume] g

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [CompleteSpace E'] in
theorem moll_apply (j : ℕ) (g : E → E') (z : E) :
    moll j g z = ∫ t, (mollBump (E := E) j).normed volume t • g (z - t) := by
  simp [moll, convolution_def, lsmul_apply]

omit [CompleteSpace E'] in
theorem contDiff_moll {g : E → E'} (hg : LocallyIntegrable g volume) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (moll j g) :=
  (mollBump j).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (mollBump j).contDiff_normed hg

omit [CompleteSpace E'] in
theorem norm_moll_le {g : E → E'} {K : ℝ} (hK : ∀ z, ‖g z‖ ≤ K) (j : ℕ) (z : E) :
    ‖moll j g z‖ ≤ K := by
  set ρ := (mollBump (E := E) j).normed volume
  rw [moll_apply]
  calc ‖∫ t, ρ t • g (z - t)‖ ≤ ∫ t, ρ t * K :=
        norm_integral_le_of_norm_le ((mollBump j).integrable_normed.mul_const K)
          (Eventually.of_forall fun t => by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((mollBump j).nonneg_normed t)]
            exact mul_le_mul_of_nonneg_left (hK _) ((mollBump j).nonneg_normed t))
    _ = K := by rw [integral_mul_const, (mollBump j).integral_normed, one_mul]

theorem ae_tendsto_moll {g : E → E'} (hg : LocallyIntegrable g volume) :
    ∀ᵐ z, Tendsto (fun j => moll j g z) atTop (𝓝 (g z)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    tendsto_mollBump_rOut (Eventually.of_forall mollBump_rOut_le) hg

theorem tendsto_moll_of_continuous {g : E → E'} (hg : Continuous g) (z : E) :
    Tendsto (fun j => moll j g z) atTop (𝓝 (g z)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous tendsto_mollBump_rOut hg z

/-- `ρ_j ⋆ g = g(z)` at `z` if `g` is constant on the ball `B(z, r_j)`. -/
theorem moll_eq_of_forall_ball {g : E → E'} {j : ℕ} {z : E}
    (hg : ∀ y ∈ ball z (mollBump (E := E) j).rOut, g y = g z) : moll j g z = g z :=
  ContDiffBump.normed_convolution_eq_right hg

theorem moll_eq_zero {g : E → E'} {j : ℕ} {z : E}
    (hg : ∀ y ∈ ball z (mollBump (E := E) j).rOut, g y = 0) : moll j g z = 0 := by
  have hz : g z = 0 := hg z (mem_ball_self (mollBump j).rOut_pos)
  rw [moll_eq_of_forall_ball fun y hy => (hg y hy).trans hz.symm, hz]

omit [CompleteSpace E'] in
/-- Mollification preserves Lipschitz bounds. -/
theorem norm_moll_sub_le {g : E → E'} (hg : Continuous g) {L : ℝ}
    (hL : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (j : ℕ) (x y : E) :
    ‖moll j g x - moll j g y‖ ≤ L * ‖x - y‖ := by
  set ρ := (mollBump (E := E) j).normed volume
  have hρc : Continuous ρ := (mollBump j).continuous_normed
  have hρs : HasCompactSupport ρ := (mollBump j).hasCompactSupport_normed
  have hint : ∀ z, Integrable (fun t => ρ t • g (z - t)) := fun z =>
    (hρc.smul (hg.comp (by fun_prop))).integrable_of_hasCompactSupport (hρs.smul_right)
  rw [moll_apply, moll_apply, ← integral_sub (hint x) (hint y)]
  calc ‖∫ t, (ρ t • g (x - t) - ρ t • g (y - t))‖ ≤ ∫ t, ρ t * (L * ‖x - y‖) :=
        norm_integral_le_of_norm_le ((mollBump j).integrable_normed.mul_const _)
          (Eventually.of_forall fun t => by
            rw [← smul_sub, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg ((mollBump j).nonneg_normed t)]
            refine mul_le_mul_of_nonneg_left ?_ ((mollBump j).nonneg_normed t)
            have := hL (x - t) (y - t)
            rwa [sub_sub_sub_cancel_right] at this)
    _ = L * ‖x - y‖ := by rw [integral_mul_const, (mollBump j).integral_normed, one_mul]

omit [CompleteSpace E'] in
/-- `D(ρ_j ⋆ g)(z) e = (ρ_j ⋆ G)(z)`, for `g` Lipschitz along `e` with a.e. line derivative
`G`. -/
theorem fderiv_moll_dir {g G : E → E'} (hg : Continuous g) (hG : AEStronglyMeasurable G volume)
    (e : E) {B : ℝ} (hB0 : 0 ≤ B)
    (hL : ∀ z (s s' : ℝ), ‖g (z + s • e) - g (z + s' • e)‖ ≤ B * |s - s'|)
    (hGd : ∀ᵐ z, HasDerivAt (fun s : ℝ => g (z + s • e)) (G z) 0) (j : ℕ) (z : E) :
    fderiv ℝ (moll j g) z e = moll j G z := by
  set ρ := (mollBump (E := E) j).normed volume with hρ_def
  have hρc : Continuous ρ := (mollBump j).continuous_normed
  have hρs : HasCompactSupport ρ := (mollBump j).hasCompactSupport_normed
  have hρ0 : ∀ t, 0 ≤ ρ t := (mollBump j).nonneg_normed
  have hshift : ∀ (h : ℝ) (t : E), z + h • e - t = (z - t) + h • e := by
    intro h t; abel
  have h1 : HasDerivAt (fun h : ℝ => moll j g (z + h • e)) (∫ t, ρ t • G (z - t)) 0 := by
    simp_rw [moll_apply]
    refine (hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun t => ρ t * B)
      (s := univ) univ_mem ?_ ?_ ?_ ?_ ((mollBump j).integrable_normed.mul_const B) ?_).2
    · exact Eventually.of_forall fun h =>
        (hρc.smul (hg.comp (by fun_prop))).aestronglyMeasurable
    · exact (hρc.smul (hg.comp (by fun_prop))).integrable_of_hasCompactSupport
        hρs.smul_right
    · exact hρc.aestronglyMeasurable.smul
        (hG.comp_measurePreserving (Measure.measurePreserving_sub_left volume z))
    · refine Eventually.of_forall fun t => LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_
      rw [dist_eq_norm, hshift, hshift, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hρ0 t), Real.coe_nnabs, abs_of_nonneg (mul_nonneg (hρ0 t) hB0),
        mul_assoc, Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (hL _ _ _) (hρ0 t)
    · have hae := (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae hGd
      filter_upwards [hae] with t ht
      have h3 : (fun h : ℝ => ρ t • g (z + h • e - t)) =
          fun h => ρ t • g ((z - t) + h • e) := by
        funext h; rw [hshift]
      rw [h3]
      exact ht.const_smul (ρ t)
  have hline : HasDerivAt (fun h : ℝ => z + h • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have hd : DifferentiableAt ℝ (moll j g) (z + (0 : ℝ) • e) := by
    simpa using (contDiff_moll hg.locallyIntegrable j).differentiable (by simp) z
  have h2 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have := h2.unique h1
  simp only [zero_smul, add_zero] at this
  rw [this, moll_apply]

/-- `D(ρ_j ⋆ g) e → G` almost everywhere, for bounded measurable `G`. -/
theorem ae_tendsto_fderiv_moll_dir {g G : E → E'} (hg : Continuous g)
    (hG : AEStronglyMeasurable G volume) (e : E) {B : ℝ} (hB0 : 0 ≤ B)
    (hL : ∀ z (s s' : ℝ), ‖g (z + s • e) - g (z + s' • e)‖ ≤ B * |s - s'|)
    (hGd : ∀ᵐ z, HasDerivAt (fun s : ℝ => g (z + s • e)) (G z) 0) {C : ℝ}
    (hGC : ∀ z, ‖G z‖ ≤ C) :
    ∀ᵐ z, Tendsto (fun j => fderiv ℝ (moll j g) z e) atTop (𝓝 (G z)) := by
  have hloc : LocallyIntegrable G volume :=
    (memLp_top_of_bound hG C (Eventually.of_forall hGC)).locallyIntegrable le_top
  filter_upwards [ae_tendsto_moll hloc] with z hz
  simp_rw [fderiv_moll_dir hg hG e hB0 hL hGd]
  exact hz

end ReactionDiffusionLib.EllipticOblique.Internal

end
