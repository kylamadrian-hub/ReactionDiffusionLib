/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.VanishingFactor
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ReflectApprox
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Reflection
public import ReactionDiffusionLib.Krylov.Internal.Ch02.DensityW12p

/-!
# Even functions satisfy the Neumann condition in trace form (whole time line)

If `U ∈ W^{1,2}_p(ℝ × ℝ^d)`, `1 ≤ p < ∞`, is even in `x_k` (`U ∘ σ_k = U` a.e.), then
`D_k U ∈ W̊^{0,1}_p({x_k > 0})` with spatial derivatives `D_i D_k U`
(`isW01pZeroWith_dK_of_even`).

Proof. Take compactly supported `C^{1,2}` witnesses `v_n` of `U` (Krylov's density lemma) and
let `F_n = (D_k v_n − (D_k v_n) ∘ σ_k)/2`, the odd part of `D_k v_n`. It is continuous with
compact support, has bounded continuous spatial derivatives, and vanishes on `{x_k = 0}`; hence
`|F_n| ≤ x_k sup|D_k F_n|` there and `F_n ∈ W̊^{0,1}_p({x_k > 0})`
(`isW01pZeroWith_halfCyl_of_vanishing`, from `BoundaryStraightening.isW01pZero_of_vanishing`). Since
`U` is
even, `D_k U` is odd and `F_n → D_k U`, with derivatives, in `L_p`; closedness of `W̊^{0,1}_p`
concludes.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Definition 2.2.1 and the density of `C_0^∞`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Assembly
open scoped ENNReal

variable {d : ℕ}

attribute [local instance] volume_isAddRightInvariant_prod

theorem norm_reflK (k : Fin d) (x : Fin d → ℝ) : ‖reflK k x‖ = ‖x‖ := by
  have h : ∀ y : Fin d → ℝ, ‖reflK k y‖ ≤ ‖y‖ := fun y => by
    refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun i => ?_
    by_cases hi : i = k
    · subst hi; simpa using norm_le_pi_norm y i
    · rw [reflK_apply_of_ne hi]; exact norm_le_pi_norm y i
  refine le_antisymm (h x) ?_
  have := h (reflK k x)
  have hh : reflK k (reflK k x) = x := by
    ext i; by_cases hi : i = k
    · subst hi; simp
    · simp [reflK_apply_of_ne hi]
  rwa [hh] at this

theorem norm_reflZ (k : Fin d) (z : ℝ × (Fin d → ℝ)) : ‖reflZ k z‖ = ‖z‖ := by
  simp [reflZ, Prod.norm_def, norm_reflK]

theorem reflZ_of_eq_zero {k : Fin d} {z : ℝ × (Fin d → ℝ)} (hz : z.2 k = 0) : reflZ k z = z := by
  ext i
  · rfl
  · by_cases hi : i = k
    · subst hi; simp [reflZ, hz]
    · simp [reflZ, reflK_apply_of_ne hi]

/-- A derivative of a function vanishing near the point is `0`. -/
theorem eq_zero_of_hasDerivAt_of_eventually {f : ℝ → ℂ} {c : ℂ} {x : ℝ} (h : HasDerivAt f c x)
    (hf : f =ᶠ[𝓝 x] fun _ => 0) : c = 0 :=
  h.unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hf)

/-- The line derivatives of a function vanishing outside a ball vanish outside the ball. -/
theorem lineDeriv_eq_zero_of_far {F : ℝ × (Fin d → ℝ) → ℂ} {Fx : ℝ × (Fin d → ℝ) → ℂ}
    {i : Fin d} {R : ℝ} (hR : ∀ z, R < ‖z‖ → F z = 0)
    (hder : ∀ z, HasDerivAt (fun s => F (z.1, Function.update z.2 i s)) (Fx z) (z.2 i))
    {z : ℝ × (Fin d → ℝ)} (hz : R < ‖z‖) : Fx z = 0 := by
  refine eq_zero_of_hasDerivAt_of_eventually (hder z) ?_
  have hc : Continuous fun s : ℝ => ((z.1, Function.update z.2 i s) : ℝ × (Fin d → ℝ)) :=
    continuous_const.prodMk (continuous_const.update i continuous_id)
  have : ∀ᶠ s in 𝓝 (z.2 i), R < ‖((z.1, Function.update z.2 i s) : ℝ × (Fin d → ℝ))‖ := by
    refine (hc.norm.tendsto (z.2 i)).eventually (lt_mem_nhds ?_)
    simpa using hz
  filter_upwards [this] with s hs
  exact hR _ hs

/-- **Functions vanishing on `{x_k = 0}` are in `W̊^{0,1}_p({x_k > 0})`** (`1 ≤ p < ∞`): `F`
continuous, vanishing outside a ball and on `{x_k = 0}`, with bounded continuous line derivatives
`Fx i` along the coordinate axes. -/
theorem isW01pZeroWith_halfCyl_of_vanishing {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d)
    {F : ℝ × (Fin d → ℝ) → ℂ} {Fx : Fin d → ℝ × (Fin d → ℝ) → ℂ} (hFc : Continuous F)
    (hFxc : ∀ i, Continuous (Fx i)) (hFxb : ∀ i, ∃ C, ∀ z, ‖Fx i z‖ ≤ C)
    (hder : ∀ i z, HasDerivAt (fun s => F (z.1, Function.update z.2 i s)) (Fx i z) (z.2 i))
    {R : ℝ} (hR : ∀ z, R < ‖z‖ → F z = 0) (h0 : ∀ z, z.2 k = 0 → F z = 0) :
    IsW01pZeroWith p (BoundaryStraightening.halfCyl k) F Fx := by
  set Q := BoundaryStraightening.halfCyl k
  have hQo : IsOpen Q := BoundaryStraightening.isOpen_halfCyl k
  have hFx0 : ∀ i z, R < ‖z‖ → Fx i z = 0 := fun i z hz => lineDeriv_eq_zero_of_far hR (hder i) hz
  have hcs : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, (∀ z, R < ‖z‖ → f z = 0) → HasCompactSupport f :=
    fun {f} hf => HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz => hf z (by
      simpa [mem_closedBall, dist_zero_right] using hz)
  have hFL : MemLp F p (volume.restrict Q) := (hFc.memLp_of_hasCompactSupport (hcs hR)).restrict Q
  have hFxL : ∀ i, MemLp (Fx i) p (volume.restrict Q) := fun i =>
    ((hFxc i).memLp_of_hasCompactSupport (hcs (hFx0 i))).restrict Q
  obtain ⟨CF, hCF⟩ := (hcs hR).exists_bound_of_continuous hFc
  have hbc : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, Continuous f → (∃ C, ∀ z, ‖f z‖ ≤ C) →
      Krylov.IsBddContExtendsToClosure Q f := fun {f} hf ⟨C, hC⟩ =>
    ⟨⟨C, fun z _ => hC z⟩, hf.continuousOn, f, hf.continuousOn, fun _ _ => rfl⟩
  -- smooth approximants
  have happ : ∀ j : ℕ, ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      eLpNorm (ψ - F) p (volume.restrict Q) ≤ ((j : ℝ≥0∞) + 1)⁻¹ ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ ψ z (Krylov.dirX i) - Fx i z) p
        (volume.restrict Q) ≤ ((j : ℝ≥0∞) + 1)⁻¹ := fun j =>
    BoundaryStraightening.exists_smooth_approx_reflect hp1 hp (hbc hFc ⟨CF, hCF⟩)
      (fun i => hbc (hFxc i) (hFxb i)) (fun i z _ => hder i z) (fun z _ hz => hR z hz)
      (ENNReal.inv_pos.2 (by simp))
  choose ψ hψs hψc hψ0 hψ1 using happ
  have hlim : Tendsto (fun j : ℕ => ((j : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  -- the vanishing bound
  obtain ⟨B, hB⟩ := hFxb k
  set G : ℝ × (Fin d → ℝ) → ℂ := (closedBall 0 R).indicator fun _ => (B : ℂ)
  have hGL : MemLp G p (volume.restrict Q) :=
    (memLp_indicator_const p measurableSet_closedBall.nullMeasurableSet (B : ℂ)
      (Or.inr (measure_closedBall_lt_top (x := (0 : ℝ × (Fin d → ℝ))) (r := R)).ne)).restrict Q
  have hFG : ∀ᵐ z ∂(volume.restrict Q), ‖F z‖ ≤ z.2 k * ‖G z‖ := by
    filter_upwards [ae_restrict_mem hQo.measurableSet] with z hz
    have hzk : 0 < z.2 k := hz
    by_cases hzR : R < ‖z‖
    · rw [hR z hzR, norm_zero]; positivity
    · have hzb : z ∈ closedBall (0 : ℝ × (Fin d → ℝ)) R := by
        simpa [mem_closedBall, dist_zero_right] using not_lt.1 hzR
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z)
      rw [show G z = (B : ℂ) from indicator_of_mem hzb _, Complex.norm_real,
        Real.norm_of_nonneg hB0]
      set f : ℝ → ℂ := fun s => F (z.1, Function.update z.2 k s)
      have hfd : ∀ s, HasDerivAt f (Fx k (z.1, Function.update z.2 k s)) s := fun s => by
        have := hder k (z.1, Function.update z.2 k s)
        simpa [f, Function.update_idem] using this
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (a := 0) (b := z.2 k)
        (C := B) (fun s _ => (hfd s).hasDerivWithinAt) (fun s _ => hB _) (z.2 k)
        ⟨hzk.le, le_rfl⟩
      have hf0 : f 0 = 0 := h0 _ (by simp)
      have hfz : f (z.2 k) = F z := by simp [f]
      rw [hf0, hfz, sub_zero, sub_zero] at hmv
      linarith
  have hW := BoundaryStraightening.isW01pZero_of_vanishing k hp1 hp hFL hFxL hGL hFG hψs hψc
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hψ0)
    (fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) fun j => hψ1 j i)
  -- the weak derivatives of `F` are `Fx`
  refine hW.isW01pZeroWith_of_weak hp1 hQo hFxL fun i φ hφ hφs hφQ => ?_
  exact integral_mul_eq_neg_of_tendsto volume hQo hp1 (v := fun _ => F) (w := fun _ => Fx i)
    (fun _ z _ => hasDerivAt_dir_space i (hder i z)) (fun _ => hFc.continuousOn)
    (fun _ => (hFxc i).continuousOn) (fun _ => hFL) (fun _ => hFxL i) hFL (hFxL i)
    (by simp) (by simp) (hφ.of_le (by simp)) hφs hφQ

/-- Symmetrization does not increase `L_p(ℝ^{d+1})` norms: `‖(g − c g ∘ σ_k)/2‖ ≤ ‖g‖`,
`|c| = 1`. -/
theorem eLpNorm_half_sub_comp_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (k : Fin d) (g : ℝ × (Fin d → ℝ) → ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) :
    eLpNorm (fun z => (1 / 2 : ℂ) * (g z - c * g (reflZ k z))) p volume ≤ eLpNorm g p volume := by
  have hσ : eLpNorm (fun z => g (reflZ k z)) p volume = eLpNorm g p volume := by
    simpa using eLpNorm_comp_reflZ k univ g p
  have e : (fun z => (1 / 2 : ℂ) * (g z - c * g (reflZ k z))) =
      (1 / 2 : ℂ) • (g + (-c) • fun z => g (reflZ k z)) := by
    funext z; simp [sub_eq_add_neg]
  rw [e, eLpNorm_const_smul]
  calc ‖(1 / 2 : ℂ)‖ₑ * eLpNorm (g + (-c) • fun z => g (reflZ k z)) p volume
      ≤ ‖(1 / 2 : ℂ)‖ₑ * (eLpNorm g p volume + eLpNorm g p volume) := by
        gcongr
        refine (eLpNorm_add_le hp1).trans (add_le_add le_rfl ?_)
        rw [eLpNorm_const_smul, hσ]
        have : ‖-c‖ₑ = 1 := by rw [← ofReal_norm, norm_neg, hc, ENNReal.ofReal_one]
        rw [this, one_mul]
    _ = eLpNorm g p volume := by
        rw [← two_mul, ← mul_assoc]
        have : ‖(1 / 2 : ℂ)‖ₑ * 2 = 1 := by
          rw [← ofReal_norm]
          norm_num
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        rw [this, one_mul]

/-- **Even functions satisfy the Neumann condition in trace form** (whole time line,
`1 ≤ p < ∞`): if `U ∈ W^{1,2}_p(ℝ × ℝ^d)` and `U ∘ σ_k = U` a.e., then
`D_k U ∈ W̊^{0,1}_p({x_k > 0})` with spatial derivatives `D_i D_k U`. -/
theorem isW01pZeroWith_dK_of_even {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d)
    {U ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hU : IsW12pSobolev p univ U ut ux uxx)
    (heven : (fun z => U (reflZ k z)) =ᵐ[volume] U) :
    IsW01pZeroWith p (BoundaryStraightening.halfCyl k) (ux k) (fun i => uxx k i) := by
  obtain ⟨v, vt, vx, vxx, hv, hsupp, -, hconv⟩ := hU.exists_C0_seq hp1 hp
  -- the component convergences
  have hcx : Tendsto (fun n => eLpNorm (vx n k - ux k) p volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => bot_le)
      fun n => ?_
    simp only [w12pNorm, Measure.restrict_univ]
    refine le_trans ?_ (le_add_right (le_add_self))
    exact Finset.single_le_sum (f := fun i => eLpNorm ((vx n - ux) i) p volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)
  have hcxx : ∀ i, Tendsto (fun n => eLpNorm (vxx n k i - uxx k i) p volume) atTop (𝓝 0) := by
    intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => bot_le)
      fun n => ?_
    simp only [w12pNorm, Measure.restrict_univ]
    refine le_trans ?_ le_add_self
    exact (Finset.single_le_sum (f := fun j => eLpNorm ((vxx n - uxx) k j) p volume)
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun l => ∑ j, eLpNorm ((vxx n - uxx) l j) p volume)
        (fun _ _ => Finset.sum_nonneg fun _ _ => zero_le) (Finset.mem_univ k))
  -- `D_k U` is odd
  have hR := HalfSpaceNeumann.IsW12pSobolev.comp_reflZ hU k
  rw [preimage_univ] at hR
  have hR' := HalfSpaceNeumann.IsW12pSobolev.congr_ae (u' := U) hR (by rwa [Measure.restrict_univ])
  obtain ⟨-, hxe, hxxe⟩ := Krylov.IsW12pSobolev.ae_eq hp1 isOpen_univ hU hR'
  simp only [Measure.restrict_univ] at hxe hxxe
  -- the odd parts of the witnesses
  set F : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun n z => (1 / 2 : ℂ) * (vx n k z - vx n k (reflZ k z))
  set Fx : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun n i z =>
    (1 / 2 : ℂ) * (vxx n k i z - sgnK k i * vxx n k i (reflZ k z))
  have hcont : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, Krylov.IsBddContExtendsToClosure univ f →
      Continuous f := fun hf => continuousOn_univ.1 hf.2.1
  have hA : ∀ n, IsW01pZeroWith p (BoundaryStraightening.halfCyl k) (F n) (Fx n) := by
    intro n
    obtain ⟨R, hR⟩ := hsupp n
    have hR0 : ∀ z : ℝ × (Fin d → ℝ), R < ‖z‖ → v n z = 0 := fun z hz => hR z (by
      have h1 : ‖z‖ ≤ |z.1| + ‖z.2‖ := by
        rw [Prod.norm_def, ← Real.norm_eq_abs]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _))
      linarith)
    have hvx0 : ∀ z : ℝ × (Fin d → ℝ), R < ‖z‖ → vx n k z = 0 := fun z hz =>
      lineDeriv_eq_zero_of_far hR0 (fun z => (hv n).2.1 k z (mem_univ _)) hz
    have hc1 := hcont (((hv n).2.2.2.2.2.1) k)
    have hc2 : ∀ i, Continuous (vxx n k i) := fun i => hcont ((hv n).2.2.2.2.2.2 k i)
    refine isW01pZeroWith_halfCyl_of_vanishing hp1 hp k
      (continuous_const.mul (hc1.sub (hc1.comp (continuous_reflZ k))))
      (fun i => continuous_const.mul ((hc2 i).sub
        (continuous_const.mul ((hc2 i).comp (continuous_reflZ k))))) (fun i => ?_)
      (fun i z => ?_) (R := R) (fun z hz => ?_) (fun z hz => ?_)
    · obtain ⟨C, hC⟩ := ((hv n).2.2.2.2.2.2 k i).1
      refine ⟨C, fun z => ?_⟩
      have h1 := hC z (mem_univ _)
      have h2 := hC (reflZ k z) (mem_univ _)
      simp only [Fx, norm_mul]
      calc ‖(1 / 2 : ℂ)‖ * ‖vxx n k i z - sgnK k i * vxx n k i (reflZ k z)‖
          ≤ (1 / 2) * (C + C) := by
            have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
            rw [this]
            gcongr
            refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
            rw [norm_mul, norm_sgnK, one_mul]; exact h2
        _ = C := by ring
    · have h1 := (hv n).2.2.1 k i z (mem_univ _)
      have h2 := hasDerivAt_comp_reflZ k i ((hv n).2.2.1 k i (reflZ k z) (mem_univ _))
      exact (h1.sub h2).const_mul (1 / 2 : ℂ)
    · have hz' : R < ‖reflZ k z‖ := by rwa [norm_reflZ]
      simp [F, hvx0 z hz, hvx0 _ hz']
    · simp [F, reflZ_of_eq_zero hz]
  -- convergence
  have hF : Tendsto (fun n => eLpNorm (F n - ux k) p (volume.restrict (BoundaryStraightening.halfCyl
      k)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcx (fun _ => bot_le)
      fun n => ?_
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    refine le_of_eq_of_le (eLpNorm_congr_ae ?_)
      (eLpNorm_half_sub_comp_le hp1 k (vx n k - ux k) (c := 1) (by simp))
    filter_upwards [hxe k] with z hz
    simp only [Pi.sub_apply, F, one_mul]
    rw [hz]
    simp only [sgnK, ↓reduceIte]
    ring
  have hFx : ∀ i, Tendsto (fun n => eLpNorm (Fx n i - uxx k i) p
      (volume.restrict (BoundaryStraightening.halfCyl k))) atTop (𝓝 0) := by
    intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcxx i)
      (fun _ => bot_le) fun n => ?_
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    refine le_of_eq_of_le (eLpNorm_congr_ae ?_)
      (eLpNorm_half_sub_comp_le hp1 k (vxx n k i - uxx k i) (norm_sgnK k i))
    filter_upwards [hxxe k i] with z hz
    simp only [Pi.sub_apply, Fx]
    rw [hz]
    simp only [sgnK, ↓reduceIte]
    ring
  have hL1 : MemLp (ux k) p (volume.restrict (BoundaryStraightening.halfCyl k)) := by
    have := hU.2.2.1 k; rw [Measure.restrict_univ] at this; exact this.restrict _
  have hL2 : ∀ i, MemLp (uxx k i) p (volume.restrict (BoundaryStraightening.halfCyl k)) := fun i =>
      by
    have := hU.2.2.2.1 k i; rw [Measure.restrict_univ] at this; exact this.restrict _
  exact IsW01pZeroWith.of_tendsto hp1 hA hL1 hL2 hF hFx

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

end
