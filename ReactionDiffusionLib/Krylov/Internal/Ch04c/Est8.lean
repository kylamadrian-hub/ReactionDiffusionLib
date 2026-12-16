/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04c.Lift
public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Thm438i
public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Interp

/-!
# The estimate (8) and an interpolation inequality in `W^2_p(ℝ^d)`

Krylov, GSM 96, Theorem 4.3.8(ii) (p. 109): "for an `N = N(d,κ,p)` and any `u ∈ W^2_p` we have
`‖u_xx‖_{L_p} + λ‖u‖_{L_p} ≤ N‖Lu − λu‖_{L_p}`. (8)"

Both facts are obtained from their parabolic counterparts by lifting:

* `est8`: for `u ∈ W^2_p(ℝ^d)` and `μ = λ/2`, the function `U(t, x) = e^{−μt} u(x)` is in
  `W^{1,2}_p(ℝ^{d+1}_0)` with `U_t = −μU`, so `LU + U_t − μU = e^{−μt}(Lu − λu)`; the estimate (7)
  of part (i) with `λ` replaced by `μ`, and the factorisation of the norms, give (8) with `2N`.
* `eLpNorm_ux_le_W2p`: `‖D_i u‖ ≤ 2‖u‖ + ‖D_i D_i u‖`, from the same inequality in `ℝ^{d+1}`
  (`Ch04b.eLpNorm_ux_le_W12p`) applied to `ζ(t) u(x)` with a smooth bump `ζ`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04c

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ}

theorem halfLine_coe (t : ℝ) : halfLine (t : WithBot ℝ) = Ioi t := by
  ext s
  simp [halfLine]

theorem halfLine_bot' : halfLine (⊥ : WithBot ℝ) = univ := by
  ext s
  simp [halfLine]

/-! ### The exponential weight -/

/-- `e^{−μt}`. -/
noncomputable def expW (μ : ℝ) (t : ℝ) : ℝ := Real.exp (-μ * t)

/-- `(e^{−μt})' = −μ e^{−μt}`. -/
noncomputable def expW' (μ : ℝ) (t : ℝ) : ℝ := -μ * Real.exp (-μ * t)

theorem continuous_expW (μ : ℝ) : Continuous (expW μ) := by
  unfold expW
  fun_prop

theorem memLp_expW {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) :
    MemLp (expW μ) p (volume.restrict (halfLine ((0 : ℝ) : WithBot ℝ))) := by
  rw [halfLine_coe]
  refine (integrable_norm_rpow_iff (continuous_expW μ).aestronglyMeasurable hp0 hpt).1 ?_
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have e : (fun t => ‖expW μ t‖ ^ p.toReal) = fun t => Real.exp (-(μ * p.toReal) * t) := by
    funext t
    rw [Real.norm_eq_abs, expW, abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
    ring_nf
  rw [e]
  exact exp_neg_integrableOn_Ioi 0 (mul_pos hμ hr)

theorem isWeight_expW {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) :
    IsWeight p ((0 : ℝ) : WithBot ℝ) (expW μ) (expW' μ) where
  hasDerivAt t := by
    have h := ((hasDerivAt_id t).const_mul (-μ)).exp
    simp only [id, mul_one] at h
    unfold expW expW'
    convert h using 1
    ring
  continuous' := by
    unfold expW'
    fun_prop
  bdd := ⟨1, fun t ht => by
    rw [halfLine_coe] at ht
    rw [expW, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.2 ?_
    nlinarith [mem_Ioi.1 ht]⟩
  bdd' := ⟨μ, fun t ht => by
    rw [halfLine_coe] at ht
    rw [expW', abs_mul, abs_neg, abs_of_pos hμ, abs_of_pos (Real.exp_pos _)]
    refine mul_le_of_le_one_right hμ.le (Real.exp_le_one_iff.2 ?_)
    nlinarith [mem_Ioi.1 ht]⟩
  memLp := memLp_expW hμ hp0 hpt
  memLp' := by
    have := (memLp_expW hμ hp0 hpt).const_mul (-μ)
    exact this

theorem eLpNorm_expW_ne_zero {μ : ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    eLpNorm (expW μ) p (volume.restrict (halfLine ((0 : ℝ) : WithBot ℝ))) ≠ 0 := by
  intro h0
  rw [eLpNorm_eq_zero_iff hp0] at h0
  have hne : ∀ᵐ t ∂(volume.restrict (halfLine ((0 : ℝ) : WithBot ℝ))), False :=
    h0.mono fun t ht => (Real.exp_pos _).ne' ht
  rw [ae_iff, halfLine_coe] at hne
  simp at hne

/-! ### The estimate (8) -/

theorem aestronglyMeasurable_constOp (A : Matrix (Fin d) (Fin d) ℝ)
    {uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ} (huxx : ∀ i j, AEStronglyMeasurable (uxx i j) volume) :
    AEStronglyMeasurable (constOp A uxx) volume := by
  unfold constOp
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => (huxx i j).const_mul _

theorem modelOp_liftT (A : Matrix (Fin d) (Fin d) ℝ) (ζ : ℝ → ℝ)
    (uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    modelOp (fun _ => A) (fun i j => liftT ζ (uxx i j)) z = (ζ z.1 : ℂ) * constOp A uxx z.2 := by
  simp only [modelOp, constOp, liftT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable {κ : ℝ} {p : ℝ≥0∞}

/-- **Krylov, Theorem 4.3.8(ii), estimate (8)**, from part (i). -/
theorem est8 (hκ : 0 < κ ∧ κ < 1) (hp : 1 < p) (hp' : p < ∞) :
    ∃ N : ℝ≥0, ∀ A : Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ lam : ℝ, 0 < lam → ∀ u ux uxx, IsW2pSobolev p u ux uxx →
        eLpNorm (hessNorm uxx) p volume + ENNReal.ofReal lam * eLpNorm u p volume ≤
          (N : ℝ≥0∞) * eLpNorm (fun x => constOp A uxx x - (lam : ℂ) * u x) p volume := by
  obtain ⟨N, hN⟩ := Ch04b.krylov_thm_4_3_8_i d hκ hp hp'
  refine ⟨2 * N, fun A hA lam hlam u ux uxx hu => ?_⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpt : p ≠ ∞ := hp'.ne
  have hμ : 0 < lam / 2 := half_pos hlam
  have hw := isWeight_expW hμ hp0 hpt
  have h := (hN (fun _ => A) hA (lam / 2) hμ ((0 : ℝ) : WithBot ℝ)).2 _ _ _ _
    (isW12pSobolev_liftT hp0 hpt hw hu)
  have hu1 := hu.1.aestronglyMeasurable
  have hu3 := fun i j => (hu.2.2.1 i j).aestronglyMeasurable
  set c := eLpNorm (expW (lam / 2)) p (volume.restrict (halfLine ((0 : ℝ) : WithBot ℝ)))
  have hc0 : c ≠ 0 := eLpNorm_expW_ne_zero hp0
  have hct : c ≠ ∞ := hw.memLp.ne
  have hR : (fun z => modelOp (fun _ => A) (fun i j => liftT (expW (lam / 2)) (uxx i j)) z +
      liftT (expW' (lam / 2)) u z - ((lam / 2 : ℝ) : ℂ) * liftT (expW (lam / 2)) u z) =
      liftT (expW (lam / 2)) (fun x => constOp A uxx x - (lam : ℂ) * u x) := by
    funext z
    rw [modelOp_liftT]
    simp only [liftT, expW, expW']
    push_cast
    ring
  rw [hR, eLpNorm_hessNorm_liftT hp0 hpt _ (continuous_expW _) hu3,
    eLpNorm_liftT hp0 hpt _ (continuous_expW _) hu1,
    eLpNorm_liftT (g := fun x => constOp A uxx x - (lam : ℂ) * u x) hp0 hpt _ (continuous_expW _)
      ((aestronglyMeasurable_constOp A hu3).sub (hu1.const_mul _))] at h
  set H := eLpNorm (hessNorm uxx) p volume
  set U := eLpNorm u p volume
  set R := eLpNorm (fun x => constOp A uxx x - (lam : ℂ) * u x) p volume
  have h2 : c * (H + ENNReal.ofReal (lam / 2) * U) ≤ c * (N * R) := by
    calc c * (H + ENNReal.ofReal (lam / 2) * U)
        = c * H + ENNReal.ofReal (lam / 2) * (c * U) := by ring
      _ ≤ _ := le_add_self.trans ((add_assoc _ _ _).symm.le.trans h)
      _ = c * (N * R) := by ring
  have h3 := (ENNReal.mul_le_mul_iff_right hc0 hct).1 h2
  have hl : ENNReal.ofReal lam = 2 * ENNReal.ofReal (lam / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  calc H + ENNReal.ofReal lam * U ≤ 2 * (H + ENNReal.ofReal (lam / 2) * U) := by
        rw [hl, mul_add, two_mul H, mul_assoc]
        exact add_le_add_left le_self_add _
    _ ≤ 2 * (N * R) := by gcongr
    _ = ((2 * N : ℝ≥0) : ℝ≥0∞) * R := by push_cast; ring

/-! ### Interpolation -/

/-- A smooth bump weight on `ℝ`. -/
noncomputable def bumpW : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

theorem isWeight_bumpW (p : ℝ≥0∞) : IsWeight p ⊥ bumpW (deriv bumpW) := by
  have hc1 : ContDiff ℝ 1 bumpW := bumpW.contDiff
  have hs := bumpW.hasCompactSupport
  have hcd : Continuous (deriv bumpW) := hc1.continuous_deriv le_rfl
  have bd : ∀ {f : ℝ → ℝ}, Continuous f → HasCompactSupport f →
      ∃ C, ∀ t ∈ halfLine (⊥ : WithBot ℝ), |f t| ≤ C := fun hf hfs => by
    obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfs
    exact ⟨C, fun t _ => by simpa [Real.norm_eq_abs] using hC t⟩
  refine ⟨fun t => ((hc1.differentiable one_ne_zero) t).hasDerivAt, hcd, bd hc1.continuous hs,
    bd hcd hs.deriv, ?_, ?_⟩
  · rw [halfLine_bot', Measure.restrict_univ]
    exact hc1.continuous.memLp_of_hasCompactSupport hs
  · rw [halfLine_bot', Measure.restrict_univ]
    exact hcd.memLp_of_hasCompactSupport hs.deriv

theorem eLpNorm_bumpW_ne_zero {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    eLpNorm (bumpW : ℝ → ℝ) p (volume.restrict (halfLine (⊥ : WithBot ℝ))) ≠ 0 := by
  have hc : Continuous (bumpW : ℝ → ℝ) := bumpW.contDiff (n := 0).continuous
  intro h0
  rw [halfLine_bot', Measure.restrict_univ,
    eLpNorm_eq_zero_iff hp0] at h0
  have h := congrFun ((hc.ae_eq_iff_eq volume continuous_const).1 h0) 0
  rw [bumpW.one_of_mem_closedBall (Metric.mem_closedBall_self bumpW.rIn_pos.le)] at h
  exact one_ne_zero h

/-- **Interpolation in `W^2_p(ℝ^d)`**: `‖D_i u‖_{L_p} ≤ 2‖u‖_{L_p} + ‖D_i D_i u‖_{L_p}`. -/
theorem eLpNorm_ux_le_W2p (hp : 1 < p) (hpt : p ≠ ∞) {u : (Fin d → ℝ) → ℂ}
    {ux : Fin d → (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ}
    (hu : IsW2pSobolev p u ux uxx) (i : Fin d) :
    eLpNorm (ux i) p volume ≤ 2 * eLpNorm u p volume + eLpNorm (uxx i i) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hw := isWeight_bumpW p
  have hl := isW12pSobolev_liftT hp0 hpt hw hu
  rw [halfSpace_bot] at hl
  have h := Ch04b.eLpNorm_ux_le_W12p hp hpt hl i
  have E : ∀ {g : (Fin d → ℝ) → ℂ}, AEStronglyMeasurable g volume →
      eLpNorm (liftT bumpW g) p volume =
        eLpNorm (bumpW : ℝ → ℝ) p (volume.restrict (halfLine ⊥)) * eLpNorm g p volume :=
    fun hg => by
      rw [← eLpNorm_liftT hp0 hpt ⊥ hw.continuous hg, Ch04b.volume_restrict_halfSpace_bot]
  rw [E (hu.2.1 i).aestronglyMeasurable, E hu.1.aestronglyMeasurable,
    E (hu.2.2.1 i i).aestronglyMeasurable] at h
  refine (ENNReal.mul_le_mul_iff_right (eLpNorm_bumpW_ne_zero hp0) hw.memLp.ne).1 (h.trans_eq ?_)
  ring

end ReactionDiffusionLib.Krylov.Ch04c

end
