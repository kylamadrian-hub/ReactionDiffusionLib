/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.SmoothLift
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ReflectApprox

/-!
# The half-space lift of smooth data: the boundary condition

For a smooth lift kernel `ψ` with `∫ ψ = 1`, `λ ≥ 1` and `g` of class `C²` with compact support,
the lift `w = x_k χ(√λ x_k) P_ψ g` satisfies `D_k w = g` on `{x_k = 0}`
(`liftWx_self_sub_eq_zero`), and in the trace form (`isW01pZeroWith_liftWx_sub`)
`D_k w − g ∈ W̊^{0,1}_p(Q)`, `Q = {t > T, x_k > 0}`, with derivatives `D_i D_k w − ∂_i g`.

Proof: `F = D_k w − g` is continuous with compact support, vanishes on `{x_k = 0}` and has a
bounded `e_k`-derivative on `{x_k > 0}`, so `|F| ≤ M x_k` (`norm_le_mul_coord_of_boundary`). Then
`BoundaryStraightening.exists_smooth_approx_reflect` and
`BoundaryStraightening.isW01pZero_of_vanishing` give
`F ∈ W̊^{0,1}_p({x_k > 0})`, `Assembly.IsW01pZero.restrict_neumannCyl` restricts to `Q`, and the
derivative witnesses are identified with the classical ones by
`Assembly.IsW01pZero.isW01pZeroWith_of_weak` (`F` is `C¹` along lines in `Q`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (the spaces `W̊`, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set Metric
    ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.Assembly
open scoped ENNReal

variable {d : ℕ}

attribute [local instance] volume_isAddRightInvariant_prod

/-- The derivative of a `C¹` function along `e_i`. -/
theorem hasDerivAt_line_of_contDiff {h : ℝ × (Fin d → ℝ) → ℂ} (hh : ContDiff ℝ 1 h)
    (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    HasDerivAt (fun s => h (z.1, Function.update z.2 i s)) (dXc h i z) (z.2 i) := by
  have hp : HasDerivAt (fun s => (z.1, Function.update z.2 i s))
      ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) (z.2 i) :=
    (hasDerivAt_const _ z.1).prodMk (hasDerivAt_update z.2 i (z.2 i))
  exact (hh.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq (z.2 i) hp (by simp)

/-- `D_k w = g` on `{x_k = 0}` (for `∫ ψ = 1`). -/
theorem liftWx_self_sub_eq_zero (k : Fin d) {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ1 : ∫ q, ψ q = 1)
    (lam : ℝ) (g : ℝ × (Fin d → ℝ) → ℂ) {z : ℝ × (Fin d → ℝ)} (hz : z.2 k = 0) :
    liftWx k ψ lam g k z - g z = 0 := by
  simp [liftWx, liftMult, liftMult1, hz, kr, liftMollify_of_eq_zero k ψ g hz, hψ1, liftCut_zero]

/-- A continuous function vanishing on `{x_k = 0}` with `‖D_k F‖ ≤ M` on `{x_k > 0}` satisfies
`‖F‖ ≤ M x_k` there. -/
theorem norm_le_mul_coord_of_boundary (k : Fin d) {F Fk : ℝ × (Fin d → ℝ) → ℂ}
    (hF : Continuous F) (h0 : ∀ z, z.2 k = 0 → F z = 0)
    (hd : ∀ z, 0 < z.2 k → HasDerivAt (fun s => F (z.1, Function.update z.2 k s)) (Fk z) (z.2 k))
    {M : ℝ} (hM : ∀ z, ‖Fk z‖ ≤ M) {z : ℝ × (Fin d → ℝ)} (hz : 0 < z.2 k) :
    ‖F z‖ ≤ M * z.2 k := by
  set f : ℝ → ℂ := fun s => F (z.1, Function.update z.2 k s) with hf
  have hfc : Continuous f := hF.comp (by fun_prop)
  have hfx : f (z.2 k) = F z := by simp [hf]
  have hf0 : f 0 = 0 := h0 _ (by simp)
  have hder : ∀ s, 0 < s → HasDerivAt f (Fk (z.1, Function.update z.2 k s)) s := fun s hs => by
    have := hd (z.1, Function.update z.2 k s) (by simpa using hs)
    simpa [hf, Function.update_idem] using this
  have key : ∀ ε ∈ Ioo 0 (z.2 k), ‖f (z.2 k)‖ ≤ M * z.2 k + ‖f ε‖ := fun ε hε => by
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := f) (f' := fun s => Fk (z.1, Function.update z.2 k s)) (C := M)
      (fun s hs => (hder s (hε.1.trans_le hs.1)).hasDerivWithinAt) (fun s _ => hM _)
      (z.2 k) ⟨hε.2.le, le_rfl⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z)
    calc ‖f (z.2 k)‖ ≤ ‖f (z.2 k) - f ε‖ + ‖f ε‖ := norm_le_norm_sub_add _ _
      _ ≤ M * (z.2 k - ε) + ‖f ε‖ := by gcongr
      _ ≤ M * z.2 k + ‖f ε‖ := by nlinarith [hε.1]
  have hlim : Tendsto (fun ε => M * z.2 k + ‖f ε‖) (𝓝[>] 0) (𝓝 (M * z.2 k + 0)) := by
    have := (hfc.tendsto 0).norm
    rw [hf0, norm_zero] at this
    exact (tendsto_const_nhds.add this).mono_left nhdsWithin_le_nhds
  rw [← hfx, ← add_zero (M * z.2 k)]
  exact ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hz) key)

section Smooth

variable {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) {k : Fin d} {ψ : ℝ × (Fin d → ℝ) → ℝ}
  (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψk : IsLiftKernel k ψ) (hψ1 : ∫ q, ψ q = 1) {lam : ℝ}
  (hlam : 1 ≤ lam) {g : ℝ × (Fin d → ℝ) → ℂ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
include hp1 hpt hψ hψk hψ1 hlam hg hgc

/-- **Boundary condition of the lift in trace form:** `D_k w − g ∈ W̊^{0,1}_p(Q)`, with derivative
witnesses `D_i D_k w − ∂_i g`. -/
theorem isW01pZeroWith_liftWx_sub (T : WithBot ℝ) :
    IsW01pZeroWith p (neumannCyl k T) (fun z => liftWx k ψ lam g k z - g z)
      (fun i z => liftWxx k ψ lam g k i z - dXc g i z) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  set F : ℝ × (Fin d → ℝ) → ℂ := fun z => liftWx k ψ lam g k z - g z with hFdef
  set Fx : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i z => liftWxx k ψ lam g k i z - dXc g i z
    with hFxdef
  obtain ⟨-, -, cX, cXX⟩ := continuous_lift hψ hψk (lam := lam) hg hgc
  obtain ⟨R₁, hR₁⟩ := exists_lift_eq_zero_of_far hψ hψk hlam hgc
  obtain ⟨R₂, hR₂⟩ := exists_radius_of_hasCompactSupport hgc
  set R := max R₁ R₂
  have hFc : Continuous F := (cX k).sub hg1.continuous
  have hFxc : ∀ i, Continuous (Fx i) := fun i => (cXX k i).sub (continuous_dXc hg1 le_rfl i)
  have hF0 : ∀ z, R < ‖z‖ → F z = 0 := fun z hz => by
    simp [hFdef, (hR₁ z ((le_max_left _ _).trans_lt hz)).2.2.1 k,
      (hR₂ z ((le_max_right _ _).trans_lt hz)).1]
  have hFx0 : ∀ i z, R < ‖z‖ → Fx i z = 0 := fun i z hz => by
    simp [hFxdef, (hR₁ z ((le_max_left _ _).trans_lt hz)).2.2.2 k i,
      (hR₂ z ((le_max_right _ _).trans_lt hz)).2.2 i]
  have hcs : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, (∀ z, R < ‖z‖ → f z = 0) → HasCompactSupport f :=
    fun hf => HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz => hf z (by
      rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz)
  have hder : ∀ i, ∀ z, 0 < z.2 k →
      HasDerivAt (fun s => F (z.1, Function.update z.2 i s)) (Fx i z) (z.2 i) := fun i z hz =>
    (hasDerivAt_liftWx_line k k i lam hψ1' hψk.hasCompactSupport hg hgc hz).sub
      (hasDerivAt_line_of_contDiff hg1 z i)
  -- `|F| ≤ M x_k`
  obtain ⟨M, hM⟩ := (hFxc k).bounded_above_of_compact_support (hcs (hFx0 k))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hbd : ∀ z, 0 < z.2 k → ‖F z‖ ≤ M * z.2 k := fun z hz =>
    norm_le_mul_coord_of_boundary k hFc (fun w hw => liftWx_self_sub_eq_zero k hψ1 lam g hw)
      (hder k) hM hz
  -- the dominating function
  set G : ℝ × (Fin d → ℝ) → ℂ := (closedBall (0 : ℝ × (Fin d → ℝ)) R).indicator fun _ => (M : ℂ)
  have hG : MemLp G p (volume.restrict (halfCyl k)) :=
    memLp_indicator_const p measurableSet_closedBall.nullMeasurableSet _
      (Or.inr (lt_of_le_of_lt (Measure.restrict_le_self _) measure_closedBall_lt_top).ne)
  have hFG : ∀ᵐ z ∂(volume.restrict (halfCyl k)), ‖F z‖ ≤ z.2 k * ‖G z‖ := by
    filter_upwards [ae_restrict_mem (isOpen_halfCyl k).measurableSet] with z hz
    by_cases hzR : z ∈ closedBall (0 : ℝ × (Fin d → ℝ)) R
    · have hGz : G z = (M : ℂ) := Set.indicator_of_mem hzR _
      rw [hGz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM0,
        mul_comm]
      exact hbd z hz
    · rw [hF0 z (by rw [mem_closedBall, dist_zero_right, not_le] at hzR; exact hzR), norm_zero]
      exact mul_nonneg (le_of_lt hz) (norm_nonneg _)
  have bdd : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, Continuous f → (∀ z, R < ‖z‖ → f z = 0) →
      IsBddContExtendsToClosure (halfCyl k) f := fun hf h0 => by
    obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support (hcs h0)
    exact ⟨⟨C, fun z _ => hC z⟩, hf.continuousOn, _, hf.continuousOn, fun _ _ => rfl⟩
  have memS : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, Continuous f → (∀ z, R < ‖z‖ → f z = 0) →
      ∀ S, MemLp f p (volume.restrict S) := fun hf h0 S =>
    (hf.memLp_of_hasCompactSupport (hcs h0)).restrict _
  have happ : ∀ n : ℕ, ∃ φ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      eLpNorm (φ - F) p (volume.restrict (halfCyl k)) ≤ (n : ℝ≥0∞)⁻¹ ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ φ z (dirX i) - Fx i z) p
        (volume.restrict (halfCyl k)) ≤ (n : ℝ≥0∞)⁻¹ := fun n =>
    exists_smooth_approx_reflect hp1 hpt (bdd hFc hF0) (fun i => bdd (hFxc i) (hFx0 i))
      (fun i z hz => hder i z hz) (fun z _ hz => hF0 z hz)
      (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  choose φ hφs hφc hφ0 hφ1 using happ
  have sq : ∀ {a : ℕ → ℝ≥0∞}, (∀ n, a n ≤ (n : ℝ≥0∞)⁻¹) → Tendsto a atTop (𝓝 0) := fun h =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) h
  have H1 : IsW01pZero p (halfCyl k) F :=
    isW01pZero_of_vanishing k hp1 hpt (memS hFc hF0 _) (fun i => memS (hFxc i) (hFx0 i) _) hG
      hFG hφs hφc (sq hφ0) (fun i => sq fun n => hφ1 n i)
  have H2 : IsW01pZero p (neumannCyl k T) F := by
    have h1 : IsW01pZero p ({z : ℝ × (Fin d → ℝ) | 0 < z.2 k} ∩ univ) F := by
      rw [inter_univ]; exact H1
    simpa using IsW01pZero.restrict_neumannCyl hp1 hpt h1 T
  refine IsW01pZero.isW01pZeroWith_of_weak hp1 (isOpen_neumannCyl k T) H2
    (fun i => memS (hFxc i) (hFx0 i) _) fun i φ₀ hφ₀ hφ₀s hφ₀Q => ?_
  refine integral_mul_eq_neg_of_tendsto volume (isOpen_neumannCyl k T) hp1 (v := fun _ => F)
    (w := fun _ => Fx i) (fun _ z hz => ?_) (fun _ => hFc.continuousOn)
    (fun _ => (hFxc i).continuousOn) (fun _ => memS hFc hF0 _)
    (fun _ => memS (hFxc i) (hFx0 i) _) (memS hFc hF0 _) (memS (hFxc i) (hFx0 i) _)
    (by simp) (by simp) (hφ₀.of_le (by simp)) hφ₀s hφ₀Q
  have h := hder i z hz.2
  rw [← add_zero (z.2 i)] at h
  have h2 := h.comp_const_add (z.2 i) 0
  have heq : (fun s : ℝ => F (z + s • eX i)) =
      fun s => F (z.1, Function.update z.2 i (z.2 i + s)) := by
    funext s
    congr 1
    refine Prod.ext (by simp) (funext fun l => ?_)
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl]
  rw [heq]
  exact h2

end Smooth

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
