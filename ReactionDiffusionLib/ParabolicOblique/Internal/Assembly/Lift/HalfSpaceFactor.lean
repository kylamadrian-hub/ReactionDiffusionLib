/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.Boundary
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.HasLift

/-!
# The half-space lift and its factorisation

The half-space lift vanishes on the boundary with its tangential derivatives, and is `x_k`
times a `W^{0,1}_p` function.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The half-space lift vanishes on the boundary, with its tangential derivatives
* The half-space lift as `x_k` times a `W^{0,1}_p` function

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## The half-space lift vanishes on the boundary, with its tangential derivatives

For the half-space lift `w = x_k χ(√λ x_k) P_ψ g` (`HalfSpaceLift.liftW`) of boundary data
`g ∈ G(Q)`, `Q = {t > T, x_k > 0}`, besides `D_k w − g ∈ W̊^{0,1}_p(Q)` one has
`w ∈ W̊^{0,1}_p(Q)` and `D_j w ∈ W̊^{0,1}_p(Q)` for `j ≠ k`: both carry the factor `x_k`
(for `j ≠ k`, `D_j w = x_k χ(√λ x_k) D_j P_ψ g` has no `δ_{jk}` term).

* `isW01pZeroWith_of_continuous_vanishing`: a continuous function with compact support,
  vanishing on `{x_k = 0}`, with continuous compactly supported line derivatives on
  `{x_k > 0}`, is in `W̊^{0,1}_p(Q)` with these derivatives (the argument of
  `HalfSpaceLift.isW01pZeroWith_liftWx_sub`, with the data abstracted).
* `isW01pZeroWith_liftW`, `isW01pZeroWith_liftWx_of_ne`: the case of smooth data.
* `exists_halfSpaceLift_vanishing`: for `g ∈ G(Q)` and `λ ≥ 1` some `w ∈ W^{1,2}_p(Q)` has
  `D_k w − g ∈ W̊^{0,1}_p(Q)`, `w ∈ W̊^{0,1}_p(Q)` with derivatives `D w`, and
  `D_j w ∈ W̊^{0,1}_p(Q)` with derivatives `D D_j w` for `j ≠ k` (the closure argument of
  `HalfSpaceLift.exists_hasHalfSpaceLift`, with the two extra limits).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (the spaces `W̊`, Chapter 2; the lift, Lemma 9.3.1).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric
    ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift
open scoped ENNReal

variable {d : ℕ}

attribute [local instance] volume_isAddRightInvariant_prod

/-- **Vanishing on the boundary gives `W̊^{0,1}_p`**: `F` continuous, vanishing outside a ball
and on `{x_k = 0}`, with continuous line derivatives `Fx i` (vanishing outside the ball) on
`{x_k > 0}` ⇒ `F ∈ W̊^{0,1}_p({t > T, x_k > 0})` with derivatives `Fx`. -/
theorem isW01pZeroWith_of_continuous_vanishing {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞)
    (k : Fin d) (T : WithBot ℝ) {F : ℝ × (Fin d → ℝ) → ℂ} {Fx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hFc : Continuous F) (hFxc : ∀ i, Continuous (Fx i)) {R : ℝ}
    (hF0 : ∀ z, R < ‖z‖ → F z = 0) (hFx0 : ∀ i z, R < ‖z‖ → Fx i z = 0)
    (hbd : ∀ z, z.2 k = 0 → F z = 0)
    (hder : ∀ i, ∀ z, 0 < z.2 k →
      HasDerivAt (fun s => F (z.1, Function.update z.2 i s)) (Fx i z) (z.2 i)) :
    IsW01pZeroWith p (neumannCyl k T) F Fx := by
  have hcs : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, (∀ z, R < ‖z‖ → f z = 0) → HasCompactSupport f :=
    fun hf => HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz => hf z (by
      rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz)
  -- `|F| ≤ M x_k`
  obtain ⟨M, hM⟩ := (hFxc k).bounded_above_of_compact_support (hcs (hFx0 k))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hbdM : ∀ z, 0 < z.2 k → ‖F z‖ ≤ M * z.2 k := fun z hz =>
    norm_le_mul_coord_of_boundary k hFc hbd (hder k) hM hz
  set G : ℝ × (Fin d → ℝ) → ℂ := (closedBall (0 : ℝ × (Fin d → ℝ)) R).indicator fun _ => (M : ℂ)
  have hG : MemLp G p (volume.restrict (halfCyl k)) :=
    memLp_indicator_const p measurableSet_closedBall.nullMeasurableSet _
      (Or.inr (lt_of_le_of_lt (Measure.restrict_le_self _) measure_closedBall_lt_top).ne)
  have hFG : ∀ᵐ z ∂(volume.restrict (halfCyl k)), ‖F z‖ ≤ z.2 k * ‖G z‖ := by
    filter_upwards [ae_restrict_mem (isOpen_halfCyl k).measurableSet] with z hz
    by_cases hzR : z ∈ closedBall (0 : ℝ × (Fin d → ℝ)) R
    · have hGz : G z = (M : ℂ) := Set.indicator_of_mem hzR _
      rw [hGz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM0, mul_comm]
      exact hbdM z hz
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

section Smooth

variable {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) {k : Fin d} {ψ : ℝ × (Fin d → ℝ) → ℝ}
  (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψk : IsLiftKernel k ψ) {lam : ℝ}
  (hlam : 1 ≤ lam) {g : ℝ × (Fin d → ℝ) → ℂ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
include hp1 hpt hψ hψk hlam hg hgc

/-- The lift of smooth data is in `W̊^{0,1}_p(Q)`, with derivatives `liftWx`. -/
theorem isW01pZeroWith_liftW (T : WithBot ℝ) :
    IsW01pZeroWith p (neumannCyl k T) (liftW k ψ lam g) (liftWx k ψ lam g) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  obtain ⟨c0, -, cX, -⟩ := continuous_lift hψ hψk (lam := lam) hg hgc
  obtain ⟨R, hR⟩ := exists_lift_eq_zero_of_far hψ hψk hlam hgc
  exact isW01pZeroWith_of_continuous_vanishing hp1 hpt k T c0 cX (fun z hz => (hR z hz).1)
    (fun i z hz => (hR z hz).2.2.1 i) (fun z hz => by simp [liftW, liftMult, hz])
    fun i z _ => hasDerivAt_liftW_line k i lam hψ.continuous hψk.hasCompactSupport hg1 hgc z

/-- The tangential derivatives `D_j w` (`j ≠ k`) of the lift of smooth data are in
`W̊^{0,1}_p(Q)`, with derivatives `liftWxx`. -/
theorem isW01pZeroWith_liftWx_of_ne {j : Fin d} (hj : j ≠ k) (T : WithBot ℝ) :
    IsW01pZeroWith p (neumannCyl k T) (liftWx k ψ lam g j) (liftWxx k ψ lam g j) := by
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  obtain ⟨-, -, cX, cXX⟩ := continuous_lift hψ hψk (lam := lam) hg hgc
  obtain ⟨R, hR⟩ := exists_lift_eq_zero_of_far hψ hψk hlam hgc
  have hkr : kr j k = 0 := by simp [kr, Ne.symm hj]
  exact isW01pZeroWith_of_continuous_vanishing hp1 hpt k T (cX j) (cXX j)
    (fun z hz => (hR z hz).2.2.1 j) (fun i z hz => (hR z hz).2.2.2 j i)
    (fun z hz => by simp [liftWx, liftMult, hz, hkr])
    fun i z hz => hasDerivAt_liftWx_line k j i lam hψ1' hψk.hasCompactSupport hg hgc hz

end Smooth

/-- **The half-space lift with vanishing tangential part.** For `1 ≤ p < ∞`, `λ ≥ 1` and
`g ∈ G(Q)`, `Q = {t > T, x_k > 0}`, some `w ∈ W^{1,2}_p(Q)` has `D_k w − g ∈ W̊^{0,1}_p(Q)`,
`w ∈ W̊^{0,1}_p(Q)` with derivatives `D w`, and `D_j w ∈ W̊^{0,1}_p(Q)` with derivatives
`D D_j w` for every `j ≠ k`. -/
theorem exists_halfSpaceLift_vanishing {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (k : Fin d)
    (T : WithBot ℝ) {lam : ℝ} (hlam : 1 ≤ lam) {g gt : ℝ × (Fin d → ℝ) → ℂ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ} (hG : IsLiftClassG p (neumannCyl k T) g gt gx) :
    ∃ (U Ut : ℝ × (Fin d → ℝ) → ℂ) (Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsW12pSobolev p (neumannCyl k T) U Ut Ux Uxx ∧
      IsW01pZero p (neumannCyl k T) (fun z => Ux k z - g z) ∧
      IsW01pZeroWith p (neumannCyl k T) U Ux ∧
      ∀ j, j ≠ k → IsW01pZeroWith p (neumannCyl k T) (Ux j) (Uxx j) := by
  obtain ⟨ψ, hψ, hψc, -, hψ1, hψs⟩ := exists_liftKernel k
  have hψk : IsLiftKernel k ψ := ⟨hψ.continuous, hψc, hψs⟩
  obtain ⟨N0, hN0, hN⟩ := exists_wNormLam_liftW_le hp1 hpt k hψ hψk
  set Q := neumannCyl k T
  obtain ⟨gs, hgs, he⟩ := exists_fast_smooth_data hp1 hpt lam hG
  have hgs2 : ∀ n, ContDiff ℝ 2 (gs n) := fun n => (hgs n).1.of_le (by simp)
  set u : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun n => liftW k ψ lam (gs n)
  set ut : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun n => liftW k ψ lam (dTc (gs n))
  set ux : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun n => liftWx k ψ lam (gs n)
  set uxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun n => liftWxx k ψ lam (gs n)
  have hW : ∀ n, IsW12pSobolev p Q (u n) (ut n) (ux n) (uxx n) := fun n =>
    isW12pSobolev_liftW hψ hψk hlam (hgs2 n) (hgs n).2 T
  have hB : ∀ n, IsW01pZeroWith p Q (fun z => ux n k z - gs n z)
      (fun i z => uxx n k i z - dXc (gs n) i z) := fun n =>
    isW01pZeroWith_liftWx_sub hp1 hpt hψ hψk hψ1 hlam (hgs2 n) (hgs n).2 T
  have hcau : ∀ n m, wNormLam p Q lam (u n - u m) (ut n - ut m) (ux n - ux m) (uxx n - uxx m) ≤
      N0 * ((1 / 2) ^ n + (1 / 2) ^ m) := fun n m =>
    (wNormLam_lift_sub_le hp1 T hψ hψk hN hlam (hgs2 n) (hgs2 m)).trans
      (mul_le_mul' le_rfl (add_le_add (he n) (he m)))
  obtain ⟨U, hUm, hU⟩ := exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).1) hN0
    fun n m => (eLpNorm_le_wNormLam_0 hlam _ _ _ _).trans (hcau n m)
  obtain ⟨Ut, hUtm, hUt⟩ := exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).2.1) hN0
    fun n m => (eLpNorm_le_wNormLam_t _ _ _ _).trans (hcau n m)
  have hx := fun i => exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).2.2.1 i) hN0
    fun n m => (eLpNorm_le_wNormLam_x hlam _ _ _ _ i).trans (hcau n m)
  choose Ux hUxm hUx using hx
  have hxx := fun i j => exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).2.2.2.1 i j) hN0
    fun n m => (eLpNorm_le_wNormLam_xx _ _ _ _ i j).trans (hcau n m)
  choose Uxx hUxxm hUxx using hxx
  have hWlim : IsW12pSobolev p Q U Ut Ux Uxx := by
    refine BoundaryStraightening.IsW12pSobolev.of_tendsto_p hp1 hpt hW hUm hUtm hUxm hUxxm ?_
    unfold w12pNorm
    simpa using ((hU.add hUt).add (tendsto_finsetSum Finset.univ fun i _ => hUx i)).add
      (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => hUxx i j)
  -- data errors
  have hpow : Tendsto (fun n : ℕ => ((1 : ℝ≥0∞) / 2) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hs1 : 1 ≤ ENNReal.ofReal (Real.sqrt lam) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.2 hlam)
  have hg0 : ∀ n, eLpNorm (gs n - g) p (volume.restrict Q) ≤ (1 / 2) ^ n := fun n =>
    ((le_mul_of_one_le_left zero_le hs1).trans (le_add_right le_add_self)).trans (he n)
  have hgx0 : ∀ n i, eLpNorm (dXc (gs n) i - gx i) p (volume.restrict Q) ≤ (1 / 2) ^ n :=
    fun n i => ((Finset.single_le_sum
      (f := fun i => eLpNorm (dXc (gs n) i - gx i) p (volume.restrict Q)) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans (le_add_right (le_add_right le_rfl))).trans (he n)
  have sq : ∀ {a : ℕ → ℝ≥0∞}, (∀ n, a n ≤ (1 / 2) ^ n) → Tendsto a atTop (𝓝 0) := fun h =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun _ => zero_le) h
  have hsub : ∀ {a b : ℕ → ℝ × (Fin d → ℝ) → ℂ} {F G : ℝ × (Fin d → ℝ) → ℂ},
      Tendsto (fun n => eLpNorm (a n - F) p (volume.restrict Q)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (b n - G) p (volume.restrict Q)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm ((fun z => a n z - b n z) - fun z => F z - G z) p
        (volume.restrict Q)) atTop (𝓝 0) := fun {a b F G} ha hb => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ha.add hb) (fun _ => zero_le) fun n => ?_
    have : ((fun z => a n z - b n z) - fun z => F z - G z) = (a n - F) - (b n - G) := by
      funext z; simp only [Pi.sub_apply]; ring
    rw [this]
    exact eLpNorm_sub_le hp1
  have hBlim : IsW01pZeroWith p Q (fun z => Ux k z - g z) (fun i z => Uxx k i z - gx i z) :=
    IsW01pZeroWith.of_tendsto hp1 hB ((hUxm k).sub hG.1) (fun i => (hUxxm k i).sub (hG.2.2.1 i))
      (hsub (hUx k) (sq hg0))
      (fun i => hsub (hUxx k i) (sq fun n => hgx0 n i))
  refine ⟨U, Ut, Ux, Uxx, hWlim, hBlim.isW01pZero, ?_, fun j hj => ?_⟩
  · exact IsW01pZeroWith.of_tendsto hp1
      (fun n => isW01pZeroWith_liftW hp1 hpt hψ hψk hlam (hgs2 n) (hgs n).2 T) hUm hUxm hU hUx
  · exact IsW01pZeroWith.of_tendsto hp1
      (fun n => isW01pZeroWith_liftWx_of_ne hp1 hpt hψ hψk hlam (hgs2 n) (hgs n).2 hj T)
      (hUxm j) (hUxxm j) (hUx j) (hUxx j)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The half-space lift as `x_k` times a `W^{0,1}_p` function

The lift `w = x_k χ(√λ x_k) P_ψ g` (`HalfSpaceLift.liftW`) factors as `w = x_k H` with
`H = χ(√λ x_k) P_ψ g` (`liftH`). For smooth data, `H` is continuous with compact support and
has the continuous line derivatives
`D_j H = δ_{jk} √λ χ'(√λ x_k) P_ψ g + χ(√λ x_k) D_j P_ψ g` (`liftHx`), bounded in `L_p(Q)` by
the data norm `‖g‖_{G,λ}` (no factor `1 / x_k` appears). By closure, for `g ∈ G(Q)` the lift
`w` of `exists_halfSpaceLift_vanishing` can be chosen with `w = x_k H` a.e. on `Q`, where
`H, D H ∈ L_p(Q)` are limits of `C^∞_c` functions together with their spatial derivatives.

* `liftW_eq_coord_mul_liftH`: `w = x_k H` pointwise.
* `hasDerivAt_liftH_line`, `continuous_liftH`, `continuous_liftHx`,
  `exists_liftH_eq_zero_of_far`: smooth data.
* `eLpNorm_liftH_le`, `eLpNorm_liftHx_le`: `L_p(Q)` bounds by `liftGNorm`.
* `exists_halfSpaceLift_factor`: the closure statement.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (the spaces `W̊`, Chapter 2; the lift, Lemma 9.3.1).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric
    ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift
open scoped ENNReal

variable {d : ℕ}

/-- The lift divided by `x_k`: `H = χ(√λ x_k) P_ψ g`. -/
noncomputable def liftH (k : Fin d) (ψ : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (g : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  (liftCut (Real.sqrt lam * z.2 k) : ℂ) * liftMollify k ψ g z

/-- `D_j H = δ_{jk} √λ χ'(√λ x_k) P_ψ g + χ(√λ x_k) D_j P_ψ g`. -/
noncomputable def liftHx (k : Fin d) (ψ : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (g : ℝ × (Fin d → ℝ) → ℂ) (j : Fin d) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ((kr j k * (Real.sqrt lam * liftCut1 (Real.sqrt lam * z.2 k)) : ℝ) : ℂ) *
      liftMollify k ψ g z +
    (liftCut (Real.sqrt lam * z.2 k) : ℂ) * liftDP k ψ g j z

/-- `w = x_k H`. -/
theorem liftW_eq_coord_mul_liftH (k : Fin d) (ψ : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (g : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    liftW k ψ lam g z = (z.2 k : ℂ) * liftH k ψ lam g z := by
  simp only [liftW, liftH, liftMult]
  push_cast
  ring

/-- `χ(√λ x_k)` along `e_j`. -/
theorem hasDerivAt_liftCut_line (k j : Fin d) (lam : ℝ) (z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun s => liftCut (Real.sqrt lam * Function.update z.2 j s k))
      (kr j k * (Real.sqrt lam * liftCut1 (Real.sqrt lam * z.2 k))) (z.2 j) := by
  have hc := hasDerivAt_coord_line k j z.2 (z.2 j)
  have h1 := (hasDerivAt_liftCut (Real.sqrt lam * z.2 k)).comp_of_eq (z.2 j)
    (hc.const_mul (Real.sqrt lam)) (by simp)
  refine h1.congr_deriv ?_
  ring

/-- `D_j H = liftHx`, at every point. -/
theorem hasDerivAt_liftH_line (k j : Fin d) (lam : ℝ) {ψ : ℝ × (Fin d → ℝ) → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun s => liftH k ψ lam g (z.1, Function.update z.2 j s))
      (liftHx k ψ lam g j z) (z.2 j) := by
  have h1 := (hasDerivAt_liftCut_line k j lam z).ofReal_comp
  have h2 := hasDerivAt_liftMollify_line k j hψ hψc hg hgc z
  have h3 := h1.mul h2
  refine h3.congr_deriv ?_
  simp [liftHx]

section Smooth

variable {k : Fin d} {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
  (hψk : IsLiftKernel k ψ) {lam : ℝ} {g : ℝ × (Fin d → ℝ) → ℂ}
  (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
include hψ hψk hg hgc

/-- Continuity of `H` and `D H` for smooth data. -/
theorem continuous_liftH_liftHx :
    Continuous (liftH k ψ lam g) ∧ ∀ j, Continuous (liftHx k ψ lam g j) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hT := contDiff_dTc hg
  have hTc := hasCompactSupport_dTc hgc
  have hX := contDiff_dXc hg
  have hXc := hasCompactSupport_dXc hgc
  have hb := mem_liftKernels_of_mem_liftBase (self_mem_liftBase ψ)
  have hs := mem_liftKernels_of_mem_liftBase (sKer_mem_liftBase ψ)
  have hzk := fun l => mem_liftKernels_of_mem_liftBase (zKer_mem_liftBase ψ l)
  have c0 := continuous_liftMollify_family hψ hψk (k := k) hb hg1 hgc
  have cTs := continuous_liftMollify_family hψ hψk (k := k) hs hT hTc
  have cXb := fun l => continuous_liftMollify_family hψ hψk (k := k) hb (hX l) (hXc l)
  have cXz := fun l => continuous_liftMollify_family hψ hψk (k := k) (hzk l) (hX l) (hXc l)
  have hc := continuous_liftCut_comp k lam
  have hc1 : Continuous fun z : ℝ × (Fin d → ℝ) => liftCut1 (Real.sqrt lam * z.2 k) :=
    contDiff_liftCut1.continuous.comp (continuous_const.mul (continuous_coord k))
  have hx := continuous_coord k
  refine ⟨by unfold liftH; fun_prop, fun j => ?_⟩
  have cXj := cXb j
  unfold liftHx liftDP
  fun_prop

omit hg in
/-- `H` and `D H` vanish outside a ball. -/
theorem exists_liftH_eq_zero_of_far (hlam : 1 ≤ lam) : ∃ R : ℝ, ∀ z, R < ‖z‖ →
    liftH k ψ lam g z = 0 ∧ ∀ j, liftHx k ψ lam g j z = 0 := by
  obtain ⟨Rk, hRk⟩ := exists_liftKernels_radius hψ hψk
  obtain ⟨Rg, hRg⟩ := exists_radius_of_hasCompactSupport hgc
  refine ⟨Rg + Rk, fun z hz => ?_⟩
  by_cases hk : 1 < |z.2 k|
  · have hc := liftCut_sqrt_mul_eq_zero hlam k hk
    have hc1 := liftCut1_of_one_lt_abs (one_lt_abs_sqrt_mul hlam k hk)
    exact ⟨by simp [liftH, hc], fun j => by simp [liftHx, hc, hc1]⟩
  push Not at hk
  have hP : ∀ φ ∈ liftKernels ψ, ∀ h : ℝ × (Fin d → ℝ) → ℂ, (∀ p, Rg < ‖p‖ → h p = 0) →
      liftMollify k φ h z = 0 := fun φ hφ h hh =>
    liftMollify_eq_zero_of_far k (hRk φ hφ) hh hk hz
  have hb := mem_liftKernels_of_mem_liftBase (self_mem_liftBase ψ)
  have hs := mem_liftKernels_of_mem_liftBase (sKer_mem_liftBase ψ)
  have hzk := fun l => mem_liftKernels_of_mem_liftBase (zKer_mem_liftBase ψ l)
  have e0 := hP ψ hb g fun p hp => (hRg p hp).1
  have eT := hP _ hs (dTc g) fun p hp => (hRg p hp).2.1
  have eX := fun {φ} (hφ : φ ∈ liftKernels ψ) (l : Fin d) =>
    hP φ hφ (dXc g l) fun p hp => (hRg p hp).2.2 l
  exact ⟨by simp [liftH, e0], fun j => by
    simp [liftHx, liftDP, e0, eT, eX hb, fun l => eX (hzk l) l]⟩

omit hψ hψk hgc in
theorem liftH_sub {g₂ : ℝ × (Fin d → ℝ) → ℂ} (hψk : IsLiftKernel k ψ) (hg₂ : ContDiff ℝ 2 g₂) :
    liftH k ψ lam (g - g₂) = liftH k ψ lam g - liftH k ψ lam g₂ := by
  funext z
  simp only [liftH, liftMollify_sub_fun hψk hg.continuous hg₂.continuous, Pi.sub_apply]
  ring

omit hgc in
theorem liftHx_sub {g₂ : ℝ × (Fin d → ℝ) → ℂ} (hg₂ : ContDiff ℝ 2 g₂) (j : Fin d) :
    liftHx k ψ lam (g - g₂) j = liftHx k ψ lam g j - liftHx k ψ lam g₂ j := by
  have d₁ := hg.differentiable (by norm_num)
  have d₂ := hg₂.differentiable (by norm_num)
  have K := fun {φ} (hφ : φ ∈ liftKernels ψ) => isLiftKernel_of_mem_liftKernels hψ hψk hφ
  have hb := K (mem_liftKernels_of_mem_liftBase (self_mem_liftBase ψ))
  have hs := K (mem_liftKernels_of_mem_liftBase (sKer_mem_liftBase ψ))
  have hz := fun l => K (mem_liftKernels_of_mem_liftBase (zKer_mem_liftBase ψ l))
  have cT₁ := continuous_dTc hg (by norm_num)
  have cT₂ := continuous_dTc hg₂ (by norm_num)
  have cX₁ := continuous_dXc hg (by norm_num)
  have cX₂ := continuous_dXc hg₂ (by norm_num)
  funext z
  simp only [liftHx, liftDP, dTc_sub d₁ d₂, dXc_sub d₁ d₂,
    liftMollify_sub_fun hb hg.continuous hg₂.continuous, liftMollify_sub_fun hb (cX₁ j) (cX₂ j),
    liftMollify_sub_fun hs cT₁ cT₂, fun l => liftMollify_sub_fun (hz l) (cX₁ l) (cX₂ l),
    Pi.sub_apply, Finset.sum_sub_distrib]
  ring

end Smooth

/-- `D_j H` as a sum of multiplier terms. -/
theorem liftHx_eq (k : Fin d) (ψ : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ) (g : ℝ × (Fin d → ℝ) → ℂ)
    (j : Fin d) :
    liftHx k ψ lam g j = fun z =>
      ((kr j k * (Real.sqrt lam * liftCut1 (Real.sqrt lam * z.2 k)) : ℝ) : ℂ) *
        liftMollify k ψ g z +
      ((liftCut (Real.sqrt lam * z.2 k) : ℝ) : ℂ) * liftMollify k ψ (dXc g j) z +
      ((-2 * kr j k * liftMult k lam z : ℝ) : ℂ) * liftMollify k (sKer ψ) (dTc g) z +
      ((-kr j k * liftCut (Real.sqrt lam * z.2 k) : ℝ) : ℂ) *
        ∑ l, liftMollify k (zKer ψ l) (dXc g l) z := by
  funext z
  simp only [liftHx, liftDP, liftMult]
  push_cast
  ring

section Bounds

variable {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) {k : Fin d} (T : WithBot ℝ)
  {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψk : IsLiftKernel k ψ)
  {K : ℝ≥0∞} (hK : ∀ φ ∈ liftKernels ψ, 2 * ∫⁻ q, ‖φ q‖ₑ ≤ K)
  {lam : ℝ} (hlam : 1 ≤ lam) {g : ℝ × (Fin d → ℝ) → ℂ} (hg : ContDiff ℝ 1 g)
include hp1 hpt hψ hψk hK hlam hg

/-- `‖H‖_{L_p(Q)} ≤ K ‖g‖_{G,λ}`. -/
theorem eLpNorm_liftH_le :
    eLpNorm (liftH k ψ lam g) p (volume.restrict (neumannCyl k T)) ≤
      K * liftGNorm p k T lam g := by
  have hQ := measurableSet_neumannCyl k T
  have hs1 : 1 ≤ ENNReal.ofReal (Real.sqrt lam) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.2 hlam)
  have h1 := eLpNorm_mul_le_of_abs_le (p := p) hQ (continuous_liftCut_comp k lam)
    (measurable_liftMollify k hψk.measurable hg.continuous.measurable).aestronglyMeasurable
    (c := 1) fun z _ => by
      rw [abs_of_nonneg (liftCut_nonneg _)]; exact liftCut_le_one _
  have h2 := eLpNorm_liftMollify_le_K hp1 hpt T hψ hψk hK
    (mem_liftKernels_of_mem_liftBase (self_mem_liftBase ψ)) hg.continuous.measurable
  rw [ENNReal.ofReal_one, one_mul] at h1
  refine h1.trans (h2.trans (mul_le_mul_right ?_ _))
  unfold liftGNorm
  calc eLpNorm g p (volume.restrict (neumannCyl k T))
      ≤ ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict (neumannCyl k T)) :=
        le_mul_of_one_le_left zero_le hs1
    _ ≤ _ := le_add_right le_add_self

/-- `‖D_j H‖_{L_p(Q)} ≤ (B + 4) K ‖g‖_{G,λ}`, `B` a bound of `|χ'|`. -/
theorem eLpNorm_liftHx_le {B : ℝ} (hB : ∀ r, |liftCut1 r| ≤ B) (j : Fin d) :
    eLpNorm (liftHx k ψ lam g j) p (volume.restrict (neumannCyl k T)) ≤
      (ENNReal.ofReal B + 4) * K * liftGNorm p k T lam g := by
  set μ := volume.restrict (neumannCyl k T)
  have hQ := measurableSet_neumannCyl k T
  have hlam0 : 0 < lam := by linarith
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam0
  have hψm := hψk.measurable
  have hsm : Measurable (sKer ψ) := (continuous_fst.mul hψk.continuous).measurable
  have hzm : ∀ l, Measurable (zKer ψ l) := fun l =>
    (((continuous_apply l).comp continuous_snd).mul hψk.continuous).measurable
  have hPψ := fun {h} (hh : Measurable h) => eLpNorm_liftMollify_le_K hp1 hpt T hψ hψk hK
    (mem_liftKernels_of_mem_liftBase (self_mem_liftBase ψ)) (h := h) hh
  have hPs := eLpNorm_liftMollify_le_K hp1 hpt T hψ hψk hK
    (mem_liftKernels_of_mem_liftBase (sKer_mem_liftBase ψ)) (measurable_dTc hg)
  have hPz := fun l => eLpNorm_liftMollify_le_K hp1 hpt T hψ hψk hK
    (mem_liftKernels_of_mem_liftBase (zKer_mem_liftBase ψ l)) (measurable_dXc hg l)
  have hc1 : Continuous fun z : ℝ × (Fin d → ℝ) => liftCut1 (Real.sqrt lam * z.2 k) :=
    contDiff_liftCut1.continuous.comp (continuous_const.mul (continuous_coord k))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have t1 : eLpNorm (fun z => ((kr j k * (Real.sqrt lam * liftCut1 (Real.sqrt lam * z.2 k)) :
      ℝ) : ℂ) * liftMollify k ψ g z) p μ ≤
      ENNReal.ofReal B * K * (ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p μ) := by
    refine (eLpNorm_mul_le_of_abs_le hQ (continuous_const.mul (continuous_const.mul hc1))
      (measurable_liftMollify k hψm hg.continuous.measurable).aestronglyMeasurable
      (c := Real.sqrt lam * B) fun z _ => ?_).trans ?_
    · simp only [Pi.mul_apply]
      rw [abs_mul, abs_mul, abs_of_pos hs0]
      calc |kr j k| * (Real.sqrt lam * |liftCut1 (Real.sqrt lam * z.2 k)|)
          ≤ 1 * (Real.sqrt lam * B) :=
            mul_le_mul (abs_kr_le j k) (mul_le_mul_of_nonneg_left (hB _) hs0.le)
              (by positivity) zero_le_one
        _ = Real.sqrt lam * B := one_mul _
    · rw [ENNReal.ofReal_mul hs0.le]
      calc ENNReal.ofReal (Real.sqrt lam) * ENNReal.ofReal B *
            eLpNorm (liftMollify k ψ g) p μ
          ≤ ENNReal.ofReal (Real.sqrt lam) * ENNReal.ofReal B * (K * eLpNorm g p μ) :=
            mul_le_mul_right (hPψ hg.continuous.measurable) _
        _ = _ := by ring
  have t2 : eLpNorm (fun z => ((liftCut (Real.sqrt lam * z.2 k) : ℝ) : ℂ) *
      liftMollify k ψ (dXc g j) z) p μ ≤ K * eLpNorm (dXc g j) p μ := by
    have := eLpNorm_mul_le_of_abs_le (p := p) hQ (continuous_liftCut_comp k lam)
      (measurable_liftMollify k hψm (measurable_dXc hg j)).aestronglyMeasurable
      (c := 1) fun z _ => by
        rw [abs_of_nonneg (liftCut_nonneg _)]; exact liftCut_le_one _
    rw [ENNReal.ofReal_one, one_mul] at this
    exact this.trans (hPψ (measurable_dXc hg j))
  have t3 : eLpNorm (fun z => ((-2 * kr j k * liftMult k lam z : ℝ) : ℂ) *
      liftMollify k (sKer ψ) (dTc g) z) p μ ≤
      2 * K * (ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm (dTc g) p μ) := by
    refine (eLpNorm_mul_le_of_abs_le hQ (continuous_const.mul (continuous_liftMult k lam))
      (measurable_liftMollify k hsm (measurable_dTc hg)).aestronglyMeasurable
      (c := 2 * (Real.sqrt lam)⁻¹) fun z hz => ?_).trans ?_
    · simp only [Pi.mul_apply]
      rw [abs_mul, abs_mul, abs_neg, abs_two]
      have := abs_liftMult_le k hlam0 hz.2.le
      nlinarith [abs_kr_le j k, abs_nonneg (kr j k), abs_nonneg (liftMult k lam z)]
    · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      calc 2 * ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm (liftMollify k (sKer ψ) (dTc g)) p μ
          ≤ 2 * ENNReal.ofReal (Real.sqrt lam)⁻¹ * (K * eLpNorm (dTc g) p μ) :=
            mul_le_mul_right hPs _
        _ = _ := by ring
  have t4 : eLpNorm (fun z => ((-kr j k * liftCut (Real.sqrt lam * z.2 k) : ℝ) : ℂ) *
      ∑ l, liftMollify k (zKer ψ l) (dXc g l) z) p μ ≤
      K * ∑ l, eLpNorm (dXc g l) p μ := by
    have := eLpNorm_mul_le_of_abs_le (p := p) hQ
      (a := fun z => -kr j k * liftCut (Real.sqrt lam * z.2 k))
      (continuous_const.mul (continuous_liftCut_comp k lam))
      (measurable_sum_liftMollify k hzm fun l => measurable_dXc hg l).aestronglyMeasurable
      (c := 1) fun z _ => by
        rw [abs_mul, abs_neg, abs_of_nonneg (liftCut_nonneg _)]
        nlinarith [abs_kr_le j k, abs_nonneg (kr j k), liftCut_le_one (Real.sqrt lam * z.2 k),
          liftCut_nonneg (Real.sqrt lam * z.2 k)]
    rw [ENNReal.ofReal_one, one_mul] at this
    refine this.trans (((eLpNorm_sum_liftMollify_le hp1 k).trans
      (Finset.sum_le_sum fun l _ => hPz l)).trans_eq ?_)
    rw [Finset.mul_sum]
  have hX : eLpNorm (dXc g j) p μ ≤ ∑ l, eLpNorm (dXc g l) p μ :=
    Finset.single_le_sum (f := fun l => eLpNorm (dXc g l) p μ) (fun _ _ => zero_le)
      (Finset.mem_univ j)
  set G := liftGNorm p k T lam g
  have hG1 : ∑ l, eLpNorm (dXc g l) p μ ≤ G := le_add_right le_self_add
  have hG2 : ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p μ ≤ G :=
    le_add_right le_add_self
  have hG3 : ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm (dTc g) p μ ≤ G := le_add_self
  rw [liftHx_eq]
  calc _ ≤ ENNReal.ofReal B * K * (ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p μ) +
        K * eLpNorm (dXc g j) p μ +
        2 * K * (ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm (dTc g) p μ) +
        K * ∑ l, eLpNorm (dXc g l) p μ :=
        (eLpNorm_add_le hp1).trans (add_le_add ((eLpNorm_add_le hp1).trans (add_le_add
          ((eLpNorm_add_le hp1).trans (add_le_add t1 t2)) t3)) t4)
    _ ≤ ENNReal.ofReal B * K * G + K * G + 2 * K * G + K * G := by
        gcongr
        exact hX.trans hG1
    _ = _ := by ring

end Bounds

/-- `‖a − b‖_{G,λ} ≤ ‖a − g‖_{G,λ} + ‖b − g‖_{G,λ}` for smooth `a`, `b`. -/
theorem liftGNorm_sub_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (k : Fin d) (T : WithBot ℝ) (lam : ℝ)
    {a b g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) :
    liftGNorm p k T lam (a - b) ≤
      gNormLam p (neumannCyl k T) lam (a - g) (dTc a - gt) (fun i => dXc a i - gx i) +
        gNormLam p (neumannCyl k T) lam (b - g) (dTc b - gt) (fun i => dXc b i - gx i) := by
  have da := ha.differentiable one_ne_zero
  have db := hb.differentiable one_ne_zero
  unfold liftGNorm gNormLam
  set μ := volume.restrict (neumannCyl k T)
  have hs : ∀ (f₁ f₂ F : ℝ × (Fin d → ℝ) → ℂ),
      eLpNorm (f₁ - f₂) p μ ≤ eLpNorm (f₁ - F) p μ + eLpNorm (f₂ - F) p μ := fun f₁ f₂ F => by
    rw [← sub_sub_sub_cancel_right f₁ f₂ F]; exact eLpNorm_sub_le hp1
  have hX : ∑ l, eLpNorm (dXc (a - b) l) p μ ≤ ∑ l, eLpNorm (dXc a l - gx l) p μ +
      ∑ l, eLpNorm (dXc b l - gx l) p μ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ => by rw [dXc_sub da db]; exact hs _ _ _
  have hT : eLpNorm (dTc (a - b)) p μ ≤ eLpNorm (dTc a - gt) p μ + eLpNorm (dTc b - gt) p μ := by
    rw [dTc_sub da db]; exact hs _ _ _
  have h0 := hs a b g
  calc _ ≤ (∑ l, eLpNorm (dXc a l - gx l) p μ + ∑ l, eLpNorm (dXc b l - gx l) p μ) +
        ENNReal.ofReal (Real.sqrt lam) * (eLpNorm (a - g) p μ + eLpNorm (b - g) p μ) +
        ENNReal.ofReal (Real.sqrt lam)⁻¹ * (eLpNorm (dTc a - gt) p μ +
          eLpNorm (dTc b - gt) p μ) := by gcongr
    _ = _ := by ring

/-- **The half-space lift, factored.** For `1 ≤ p < ∞`, `λ ≥ 1` and `g ∈ G(Q)`,
`Q = {t > T, x_k > 0}`, some `w ∈ W^{1,2}_p(Q)` has the properties of
`exists_halfSpaceLift_vanishing` and moreover `w = x_k H` a.e. on `Q`, where `H, D H ∈ L_p(Q)`
and some `C^∞_c` functions converge to `H` in `L_p(Q)` with their spatial derivatives
converging to `D H`. -/
theorem exists_halfSpaceLift_factor {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (k : Fin d)
    (T : WithBot ℝ) {lam : ℝ} (hlam : 1 ≤ lam) {g gt : ℝ × (Fin d → ℝ) → ℂ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ} (hG : IsLiftClassG p (neumannCyl k T) g gt gx) :
    ∃ (U Ut : ℝ × (Fin d → ℝ) → ℂ) (Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsW12pSobolev p (neumannCyl k T) U Ut Ux Uxx ∧
      IsW01pZero p (neumannCyl k T) (fun z => Ux k z - g z) ∧
      IsW01pZeroWith p (neumannCyl k T) U Ux ∧
      (∀ j, j ≠ k → IsW01pZeroWith p (neumannCyl k T) (Ux j) (Uxx j)) ∧
      ∃ (H : ℝ × (Fin d → ℝ) → ℂ) (Hx : Fin d → ℝ × (Fin d → ℝ) → ℂ),
        MemLp H p (volume.restrict (neumannCyl k T)) ∧
        (∀ i, MemLp (Hx i) p (volume.restrict (neumannCyl k T))) ∧
        (U =ᵐ[volume.restrict (neumannCyl k T)] fun z => (z.2 k : ℂ) * H z) ∧
        ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
          (∀ n, HasCompactSupport (φ n)) ∧
          Tendsto (fun n => eLpNorm (φ n - H) p (volume.restrict (neumannCyl k T))) atTop
            (𝓝 0) ∧
          ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
            Hx i z) p (volume.restrict (neumannCyl k T))) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hψc, -, hψ1, hψs⟩ := exists_liftKernel k
  have hψk : IsLiftKernel k ψ := ⟨hψ.continuous, hψc, hψs⟩
  obtain ⟨N0, hN0, hN⟩ := exists_wNormLam_liftW_le hp1 hpt k hψ hψk
  set Q := neumannCyl k T
  obtain ⟨gs, hgs, he⟩ := exists_fast_smooth_data hp1 hpt lam hG
  have hgs2 : ∀ n, ContDiff ℝ 2 (gs n) := fun n => (hgs n).1.of_le (by simp)
  set u : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun n => liftW k ψ lam (gs n)
  set ut : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun n => liftW k ψ lam (dTc (gs n))
  set ux : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun n => liftWx k ψ lam (gs n)
  set uxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun n => liftWxx k ψ lam (gs n)
  have hW : ∀ n, IsW12pSobolev p Q (u n) (ut n) (ux n) (uxx n) := fun n =>
    isW12pSobolev_liftW hψ hψk hlam (hgs2 n) (hgs n).2 T
  have hB : ∀ n, IsW01pZeroWith p Q (fun z => ux n k z - gs n z)
      (fun i z => uxx n k i z - dXc (gs n) i z) := fun n =>
    isW01pZeroWith_liftWx_sub hp1 hpt hψ hψk hψ1 hlam (hgs2 n) (hgs n).2 T
  have hcau : ∀ n m, wNormLam p Q lam (u n - u m) (ut n - ut m) (ux n - ux m) (uxx n - uxx m) ≤
      N0 * ((1 / 2) ^ n + (1 / 2) ^ m) := fun n m =>
    (wNormLam_lift_sub_le hp1 T hψ hψk hN hlam (hgs2 n) (hgs2 m)).trans
      (mul_le_mul' le_rfl (add_le_add (he n) (he m)))
  obtain ⟨U, hUm, hU⟩ := exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).1) hN0
    fun n m => (eLpNorm_le_wNormLam_0 hlam _ _ _ _).trans (hcau n m)
  obtain ⟨Ut, hUtm, hUt⟩ := exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).2.1) hN0
    fun n m => (eLpNorm_le_wNormLam_t _ _ _ _).trans (hcau n m)
  have hx := fun i => exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).2.2.1 i) hN0
    fun n m => (eLpNorm_le_wNormLam_x hlam _ _ _ _ i).trans (hcau n m)
  choose Ux hUxm hUx using hx
  have hxx := fun i j => exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).2.2.2.1 i j) hN0
    fun n m => (eLpNorm_le_wNormLam_xx _ _ _ _ i j).trans (hcau n m)
  choose Uxx hUxxm hUxx using hxx
  have hWlim : IsW12pSobolev p Q U Ut Ux Uxx := by
    refine BoundaryStraightening.IsW12pSobolev.of_tendsto_p hp1 hpt hW hUm hUtm hUxm hUxxm ?_
    unfold w12pNorm
    simpa using ((hU.add hUt).add (tendsto_finsetSum Finset.univ fun i _ => hUx i)).add
      (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => hUxx i j)
  -- data errors
  have hpow : Tendsto (fun n : ℕ => ((1 : ℝ≥0∞) / 2) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hs1 : 1 ≤ ENNReal.ofReal (Real.sqrt lam) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.2 hlam)
  have hg0 : ∀ n, eLpNorm (gs n - g) p (volume.restrict Q) ≤ (1 / 2) ^ n := fun n =>
    ((le_mul_of_one_le_left zero_le hs1).trans (le_add_right le_add_self)).trans (he n)
  have hgx0 : ∀ n i, eLpNorm (dXc (gs n) i - gx i) p (volume.restrict Q) ≤ (1 / 2) ^ n :=
    fun n i => ((Finset.single_le_sum
      (f := fun i => eLpNorm (dXc (gs n) i - gx i) p (volume.restrict Q)) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans (le_add_right (le_add_right le_rfl))).trans (he n)
  have sq : ∀ {a : ℕ → ℝ≥0∞}, (∀ n, a n ≤ (1 / 2) ^ n) → Tendsto a atTop (𝓝 0) := fun h =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun _ => zero_le) h
  have hsub : ∀ {a b : ℕ → ℝ × (Fin d → ℝ) → ℂ} {F G : ℝ × (Fin d → ℝ) → ℂ},
      Tendsto (fun n => eLpNorm (a n - F) p (volume.restrict Q)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (b n - G) p (volume.restrict Q)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm ((fun z => a n z - b n z) - fun z => F z - G z) p
        (volume.restrict Q)) atTop (𝓝 0) := fun {a b F G} ha hb => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ha.add hb) (fun _ => zero_le) fun n => ?_
    have : ((fun z => a n z - b n z) - fun z => F z - G z) = (a n - F) - (b n - G) := by
      funext z; simp only [Pi.sub_apply]; ring
    rw [this]
    exact eLpNorm_sub_le hp1
  have hBlim : IsW01pZeroWith p Q (fun z => Ux k z - g z) (fun i z => Uxx k i z - gx i z) :=
    IsW01pZeroWith.of_tendsto hp1 hB ((hUxm k).sub hG.1) (fun i => (hUxxm k i).sub (hG.2.2.1 i))
      (hsub (hUx k) (sq hg0))
      (fun i => hsub (hUxx k i) (sq fun n => hgx0 n i))
  refine ⟨U, Ut, Ux, Uxx, hWlim, hBlim.isW01pZero, ?_, fun j hj => ?_, ?_⟩
  · exact IsW01pZeroWith.of_tendsto hp1
      (fun n => isW01pZeroWith_liftW hp1 hpt hψ hψk hlam (hgs2 n) (hgs n).2 T) hUm hUxm hU hUx
  · exact IsW01pZeroWith.of_tendsto hp1
      (fun n => isW01pZeroWith_liftWx_of_ne hp1 hpt hψ hψk hlam (hgs2 n) (hgs n).2 hj T)
      (hUxm j) (hUxxm j) (hUx j) (hUxx j)
  -- the factor `H = χ(√λ x_k) P_ψ g`
  set μ := volume.restrict Q
  obtain ⟨K, hKt, hK⟩ := exists_liftKernels_bound hψ hψk
  obtain ⟨B, -, hBc⟩ := exists_liftCut_bound
  have hcs : ∀ {f : ℝ × (Fin d → ℝ) → ℂ} {R : ℝ}, (∀ z, R < ‖z‖ → f z = 0) →
      HasCompactSupport f := fun {f R} hf =>
    HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz => hf z (by
      rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz)
  have memQ : ∀ {f : ℝ × (Fin d → ℝ) → ℂ} {R : ℝ}, Continuous f →
      (∀ z, R < ‖z‖ → f z = 0) → MemLp f p μ := fun hf h0 =>
    (hf.memLp_of_hasCompactSupport (hcs h0)).restrict _
  have bdd : ∀ {f : ℝ × (Fin d → ℝ) → ℂ} {R : ℝ}, Continuous f → (∀ z, R < ‖z‖ → f z = 0) →
      IsBddContExtendsToClosure (halfCyl k) f := fun hf h0 => by
    obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support (hcs h0)
    exact ⟨⟨C, fun z _ => hC z⟩, hf.continuousOn, _, hf.continuousOn, fun _ _ => rfl⟩
  have hcont := fun n => continuous_liftH_liftHx hψ hψk (lam := lam) (hgs2 n) (hgs n).2
  have hfar := fun n => exists_liftH_eq_zero_of_far hψ hψk (g := gs n) (hgs n).2 hlam
  choose R hR using hfar
  have hd12 : ∀ n m, ContDiff ℝ 1 (gs n - gs m) := fun n m =>
    ((hgs2 n).sub (hgs2 m)).of_le (by norm_num)
  have hgN : ∀ n m, liftGNorm p k T lam (gs n - gs m) ≤ (1 / 2) ^ n + (1 / 2) ^ m :=
    fun n m => (liftGNorm_sub_le hp1 k T lam (g := g) (gt := gt) (gx := gx)
      ((hgs2 n).of_le (by norm_num)) ((hgs2 m).of_le (by norm_num))).trans
      (add_le_add (he n) (he m))
  obtain ⟨H, hHm, hH⟩ := exists_tendsto_of_eLpNorm_sub_le hp1
    (f := fun n => liftH k ψ lam (gs n)) (fun n => memQ (hcont n).1 fun z hz => (hR n z hz).1)
    hKt fun n m => by
      rw [← liftH_sub (hg := hgs2 n) (hψk := hψk) (hg₂ := hgs2 m)]
      exact (eLpNorm_liftH_le hp1 hpt T hψ hψk hK hlam (hd12 n m)).trans
        (mul_le_mul_right (hgN n m) _)
  have hCt : (ENNReal.ofReal B + 4) * K ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, by norm_num⟩) hKt
  have hHx := fun i => exists_tendsto_of_eLpNorm_sub_le hp1
    (f := fun n => liftHx k ψ lam (gs n) i)
    (fun n => memQ ((hcont n).2 i) fun z hz => (hR n z hz).2 i) hCt fun n m => by
      rw [← liftHx_sub (hψ := hψ) (hψk := hψk) (hg := hgs2 n) (hg₂ := hgs2 m)]
      exact (eLpNorm_liftHx_le hp1 hpt T hψ hψk hK hlam (hd12 n m) (fun r => (hBc r).1)
        i).trans (mul_le_mul_right (hgN n m) _)
  choose Hx hHxm hHx using hHx
  -- smooth approximants of `H`
  have happ : ∀ n : ℕ, ∃ φ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ ∧
      HasCompactSupport φ ∧
      eLpNorm (φ - liftH k ψ lam (gs n)) p (volume.restrict (halfCyl k)) ≤ (n : ℝ≥0∞)⁻¹ ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ φ z (dirX i) - liftHx k ψ lam (gs n) i z) p
        (volume.restrict (halfCyl k)) ≤ (n : ℝ≥0∞)⁻¹ := fun n =>
    exists_smooth_approx_reflect hp1 hpt (bdd (hcont n).1 fun z hz => (hR n z hz).1)
      (fun i => bdd ((hcont n).2 i) fun z hz => (hR n z hz).2 i)
      (fun i z _ => hasDerivAt_liftH_line k i lam hψ.continuous hψc
        ((hgs n).1.of_le (by simp)) (hgs n).2 z)
      (fun z _ hz => (hR n z hz).1) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  choose φ hφs hφc hφ0 hφ1 using happ
  have hμν : μ ≤ volume.restrict (halfCyl k) := Measure.restrict_mono
    (inter_subset_right : neumannCyl k T ⊆ {z | 0 < z.2 k}) le_rfl
  have key : ∀ {a b c : ℝ × (Fin d → ℝ) → ℂ}, eLpNorm (fun z => a z - c z) p μ ≤
      eLpNorm (fun z => a z - b z) p (volume.restrict (halfCyl k)) +
        eLpNorm (fun z => b z - c z) p μ := fun {a b c} => by
    calc eLpNorm (fun z => a z - c z) p μ =
          eLpNorm ((fun z => a z - b z) + fun z => b z - c z) p μ := by
          congr 1; funext z; simp
      _ ≤ eLpNorm (fun z => a z - b z) p μ + eLpNorm (fun z => b z - c z) p μ :=
          eLpNorm_add_le hp1
      _ ≤ _ := add_le_add (eLpNorm_mono_measure _ hμν) le_rfl
  have lim : ∀ {e : ℕ → ℝ≥0∞} {f : ℕ → ℝ≥0∞}, (∀ n, e n ≤ (n : ℝ≥0∞)⁻¹ + f n) →
      Tendsto f atTop (𝓝 0) → Tendsto e atTop (𝓝 0) := fun {e f} h hf =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_inv_nat_nhds_zero.add hf) (fun _ => zero_le) h
  refine ⟨H, Hx, hHm, hHxm, ?_, φ, hφs, hφc, lim (fun n => (key (b := liftH k ψ lam (gs n))).trans
    (add_le_add (hφ0 n) le_rfl)) hH, fun i => lim (fun n =>
      (key (b := liftHx k ψ lam (gs n) i)).trans (add_le_add (hφ1 n i) le_rfl)) (hHx i)⟩
  -- `U = x_k H` a.e.
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp0 hU).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hae2⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp0
    (f := fun i => liftH k ψ lam (gs (ns i))) (hH.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hae, hae2] with z hz1 hz2
  refine tendsto_nhds_unique (hz1.comp hms.tendsto_atTop) ?_
  exact (hz2.const_mul (z.2 k : ℂ)).congr fun i =>
    (liftW_eq_coord_mul_liftH k ψ lam (gs (ns (ms i))) z).symm

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
