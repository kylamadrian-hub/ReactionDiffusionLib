/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.DissipSlice

/-!
# The `L_p` dissipativity of `∂_t + L`: the inequality for fixed `ε`

Infrastructure for Krylov, GSM 96, proof of Theorem 4.3.8 (p. 110, estimate (9)). For
`v ∈ C^{1,2}(Ω̄)`, `Ω = ℝ^{d+1}_T`, vanishing for large `|t| + |x|`, `g = Lv + v_t − λv`,
`ε > 0`, `1 < p` and `w = (|v|² + ε)^{(p−2)/2}`, integrating `w⟨v, g⟩` over `Ω` and using the slice
inequalities (`space_slice_nonpos` in `x` for each `t`, `time_slice_nonpos` in `t` for each `x`)
gives `λ ∫_Ω w|v|² ≤ ∫_Ω w|v||g|` (`dissip_eps`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ} {T : WithBot ℝ} {v vt : ℝ × (Fin d → ℝ) → ℂ}
  {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}

theorem measurableSet_halfSpace (d : ℕ) (T : WithBot ℝ) : MeasurableSet (halfSpace d T) :=
  (isOpen_halfSpace d T).measurableSet

theorem norm_modelOp_le_bound {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {F : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} {C : ℝ}
    {z : ℝ × (Fin d → ℝ)} (hC : ∀ i j, ‖F i j z‖ ≤ C) :
    ‖modelOp a F z‖ ≤ κ⁻¹ * d ^ 2 * (d * d * C) := by
  refine (norm_modelOp_le ha hκ F z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (hessNorm_le_sum F z).trans ?_
  calc ∑ i, ∑ j, ‖F i j z‖ ≤ ∑ _i : Fin d, ∑ _j : Fin d, C :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hC i j
    _ = d * d * C := by simp; ring

theorem not_mem_closedBall_lt {R : ℝ} {z : ℝ × (Fin d → ℝ)}
    (hz : z ∉ Metric.closedBall (0 : ℝ × (Fin d → ℝ)) R) : R < |z.1| + ‖z.2‖ := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le, Prod.norm_def, lt_max_iff] at hz
  rcases hz with h | h
  · rw [Real.norm_eq_abs] at h; linarith [norm_nonneg z.2]
  · linarith [abs_nonneg z.1]

/-- **The dissipativity inequality for fixed `ε > 0`**:
`λ ∫_Ω w|v|² ≤ ∫_Ω w|v||Lv + v_t − λv|`, `w = (|v|² + ε)^{(p−2)/2}`. -/
theorem dissip_eps {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (hv : IsC12BarWitness (halfSpace d T) v vt vx vxx) {R : ℝ}
    (hR : ∀ z, R < |z.1| + ‖z.2‖ → v z = 0) {ε : ℝ} (hε : 0 < ε) {p : ℝ} (hp : 1 < p)
    (lam : ℝ) :
    lam * ∫ z in halfSpace d T, (‖v z‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖v z‖ ^ 2 ≤
      ∫ z in halfSpace d T, (‖v z‖ ^ 2 + ε) ^ ((p - 2) / 2) *
        (‖v z‖ * ‖modelOp a vxx z + vt z - (lam : ℂ) * v z‖) := by
  obtain ⟨C, hC0, hC⟩ := hv.exists_bound
  set Ω := halfSpace d T
  have hΩ := measurableSet_halfSpace d T
  set q := (p - 2) / 2
  set w : ℝ × (Fin d → ℝ) → ℝ := fun z => (‖v z‖ ^ 2 + ε) ^ q
  set g : ℝ × (Fin d → ℝ) → ℂ := fun z => modelOp a vxx z + vt z - (lam : ℂ) * v z
  set K : Set (ℝ × (Fin d → ℝ)) := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hv0 : ∀ z, z ∉ K → v z = 0 := fun z hz => hR z (not_mem_closedBall_lt hz)
  -- measurability
  have mv : AEStronglyMeasurable v (volume.restrict Ω) :=
    hv.2.2.2.1.2.1.aestronglyMeasurable hΩ
  have mvt : AEStronglyMeasurable vt (volume.restrict Ω) :=
    hv.2.2.2.2.1.2.1.aestronglyMeasurable hΩ
  have mL : AEStronglyMeasurable (modelOp a vxx) (volume.restrict Ω) :=
    aestronglyMeasurable_modelOp ha fun i j => (hv.2.2.2.2.2.2 i j).2.1.aestronglyMeasurable hΩ
  have mw : AEStronglyMeasurable w (volume.restrict Ω) := by
    have : ContinuousOn w Ω := ((hv.2.2.2.1.2.1.norm.pow 2).add continuousOn_const).rpow_const
      fun z _ => Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne'
    exact this.aestronglyMeasurable hΩ
  -- bounds
  set Bw := ε ^ q + (C ^ 2 + ε) ^ q
  have hw : ∀ z ∈ Ω, ‖w z‖ ≤ Bw := fun z hz => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact rpow_le_add_of_mem hε (le_add_of_nonneg_left (by positivity))
      (by gcongr; exact (hC z hz).1)
  have hBw : 0 ≤ Bw := by positivity
  set BL := κ⁻¹ * d ^ 2 * (d * d * C)
  have hL : ∀ z ∈ Ω, ‖modelOp a vxx z‖ ≤ BL := fun z hz =>
    norm_modelOp_le_bound hκ ha fun i j => (hC z hz).2.2.2 i j
  have hBL : 0 ≤ BL := by positivity
  have hint : ∀ F : ℝ × (Fin d → ℝ) → ℝ, AEStronglyMeasurable F (volume.restrict Ω) →
      ∀ B : ℝ, (∀ z ∈ Ω, ‖F z‖ ≤ B) → (∀ z, v z = 0 → F z = 0) → Integrable F (volume.restrict Ω) :=
    fun F hF B hB h0 => integrableOn_of_bound_of_compact hΩ hK hF hB fun z _ hz => h0 z (hv0 z hz)
  -- the three integrals
  have i1 : Integrable (fun z => w z * inner ℝ (v z) (modelOp a vxx z)) (volume.restrict Ω) :=
    hint _ (mw.mul (mv.inner mL)) (Bw * (C * BL)) (fun z hz => by
      rw [norm_mul]
      exact mul_le_mul (hw z hz) ((norm_inner_le_norm _ _).trans
        (mul_le_mul (hC z hz).1 (hL z hz) (norm_nonneg _) hC0)) (norm_nonneg _) hBw)
      fun z h => by simp [h]
  have i2 : Integrable (fun z => w z * inner ℝ (v z) (vt z)) (volume.restrict Ω) :=
    hint _ (mw.mul (mv.inner mvt)) (Bw * (C * C)) (fun z hz => by
      rw [norm_mul]
      exact mul_le_mul (hw z hz) ((norm_inner_le_norm _ _).trans
        (mul_le_mul (hC z hz).1 (hC z hz).2.1 (norm_nonneg _) hC0)) (norm_nonneg _) hBw)
      fun z h => by simp [h]
  have i3 : Integrable (fun z => w z * ‖v z‖ ^ 2) (volume.restrict Ω) :=
    hint _ (mw.mul (mv.norm.pow 2)) (Bw * C ^ 2) (fun z hz => by
      rw [norm_mul, norm_pow, norm_norm]
      exact mul_le_mul (hw z hz) (pow_le_pow_left₀ (norm_nonneg _) (hC z hz).1 2)
        (by positivity) hBw)
      fun z h => by simp [h]
  -- the space part
  have hS : ∫ z in Ω, w z * inner ℝ (v z) (modelOp a vxx z) ≤ 0 := by
    have e := integral_prod (μ := volume.restrict (halfLine T)) (ν := volume)
      (fun z => w z * inner ℝ (v z) (modelOp a vxx z))
      (by rw [← volume_restrict_halfSpace]; exact i1)
    rw [volume_restrict_halfSpace, e]
    refine integral_nonpos_of_ae (ae_restrict_of_forall_mem (isOpen_halfLine T).measurableSet
      fun t ht => ?_)
    refine space_slice_nonpos hv hR hε hp (a t) (fun ξ => ?_) ht
    exact (mul_nonneg hκ.le (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans (ha.2.2 t ξ).1
  -- the time part
  have hT : ∫ z in Ω, w z * inner ℝ (v z) (vt z) ≤ 0 := by
    have e := integral_prod_symm (μ := volume.restrict (halfLine T)) (ν := volume)
      (fun z => w z * inner ℝ (v z) (vt z)) (by rw [← volume_restrict_halfSpace]; exact i2)
    rw [volume_restrict_halfSpace, e]
    exact integral_nonpos_of_ae (Eventually.of_forall fun x =>
      time_slice_nonpos hv hR hε (zero_lt_one.trans hp) x)
  -- combine
  have hsplit : ∀ z, w z * inner ℝ (v z) (g z) = w z * inner ℝ (v z) (modelOp a vxx z) +
      w z * inner ℝ (v z) (vt z) - lam * (w z * ‖v z‖ ^ 2) := fun z => by
    simp only [g, inner_sub_right, inner_add_right]
    rw [← Complex.real_smul, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hg : ∫ z in Ω, w z * inner ℝ (v z) (g z) = (∫ z in Ω, w z * inner ℝ (v z) (modelOp a vxx z))
      + (∫ z in Ω, w z * inner ℝ (v z) (vt z)) - lam * ∫ z in Ω, w z * ‖v z‖ ^ 2 := by
    simp_rw [hsplit]
    rw [integral_sub (f := fun z => w z * inner ℝ (v z) (modelOp a vxx z) +
        w z * inner ℝ (v z) (vt z)) (g := fun z => lam * (w z * ‖v z‖ ^ 2)) (i1.add i2)
      (i3.const_mul lam), integral_add i1 i2, integral_const_mul]
  have mg : AEStronglyMeasurable g (volume.restrict Ω) :=
    (mL.add mvt).sub (aestronglyMeasurable_const.mul mv)
  have hgB : ∀ z ∈ Ω, ‖g z‖ ≤ BL + C + |lam| * C := fun z hz => by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hL z hz) (hC z hz).2.1)) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC z hz).1 (abs_nonneg _)
  have hG : Integrable (fun z => w z * (‖v z‖ * ‖g z‖)) (volume.restrict Ω) :=
    hint _ (mw.mul (mv.norm.mul mg.norm)) (Bw * (C * (BL + C + |lam| * C))) (fun z hz => by
      rw [norm_mul, norm_mul, norm_norm, norm_norm]
      exact mul_le_mul (hw z hz) (mul_le_mul (hC z hz).1 (hgB z hz) (norm_nonneg _) hC0)
        (by positivity) hBw)
      fun z h => by simp [h]
  have hle : -∫ z in Ω, w z * inner ℝ (v z) (g z) ≤ ∫ z in Ω, w z * (‖v z‖ * ‖g z‖) := by
    calc -∫ z in Ω, w z * inner ℝ (v z) (g z)
        ≤ ‖∫ z in Ω, w z * inner ℝ (v z) (g z)‖ := by
          rw [Real.norm_eq_abs]; exact neg_le_abs _
      _ ≤ ∫ z in Ω, ‖w z * inner ℝ (v z) (g z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in Ω, w z * (‖v z‖ * ‖g z‖) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _) hG
            (Eventually.of_forall fun z => ?_)
          beta_reduce
          rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _)
            (Real.rpow_nonneg (by positivity) _)
  linarith

end ReactionDiffusionLib.Krylov.Ch04b

end
