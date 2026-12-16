/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04d.Core
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Uniqueness across exponents (Krylov, proof of Theorem 4.3.12)

`ae_eq_of_heat_eq`: let `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` and `v ∈ W^{1,2}_q(ℝ^{d+1}_T)` with
`Lu + u_t − λu = Lv + v_t − λv`, and let `1 < r ≤ min(p, q)` with `(d + 1)(1/r − 1/p) < 1` and
`(d + 1)(1/r − 1/q) < 1`. Then `u = v` a.e.

For `w_n = uζ_n − vζ_n ∈ W^{1,2}_r` (`isW12pSobolev_mul_cutoff`) the function
`Lw_n + ∂_t w_n − λw_n` equals the cut-off terms `remT u − remT v` a.e., so (7) in `L_r` gives
`λ‖w_n‖_{L_r} ≤ N‖remT u − remT v‖_{L_r} → 0`; since `w_n → u − v` pointwise, Fatou's lemma
gives `‖u − v‖_{L_r} = 0`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04d

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `ζ_{c_n}(z) = 1` for all large `n`. -/
theorem eventually_cutoff_eq_one (z : ℝ × (Fin d → ℝ)) :
    ∀ᶠ n in atTop, cutoff (d := d) (scale n) z = 1 := by
  obtain ⟨C, -, hC⟩ := cutoff_props (d := d)
  have hz : (0 : ℝ) < 1 / (‖z‖ + 1) := by positivity
  filter_upwards [tendsto_scale.eventually (gt_mem_nhds hz)] with n hn
  have hs := scale_pos n
  refine (hC _ hs.le).2.2.1 z ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖z‖ + 1)).1 hn
  nlinarith [norm_nonneg z]

/-- The equation for `w = uζ − vζ`: `Lw + w_t − λw = remT u − remT v` where
`Lu + u_t − λu = Lv + v_t − λv`. -/
theorem heat_mul_cutoff_sub (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (lam c : ℝ)
    {u ut v vt : ℝ × (Fin d → ℝ) → ℂ} {ux vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} {z : ℝ × (Fin d → ℝ)}
    (hz : modelOp a uxx z + ut z - (lam : ℂ) * u z = modelOp a vxx z + vt z - (lam : ℂ) * v z) :
    modelOp a ((fun i j z => uxx i j z * cutoff c z + ux i z * dX (cutoff c) j z +
        (ux j z * dX (cutoff c) i z + u z * dXX (cutoff c) i j z)) -
      fun i j z => vxx i j z * cutoff c z + vx i z * dX (cutoff c) j z +
        (vx j z * dX (cutoff c) i z + v z * dXX (cutoff c) i j z)) z +
      ((fun z => ut z * cutoff c z + u z * dT (cutoff c) z) -
        fun z => vt z * cutoff c z + v z * dT (cutoff c) z) z -
      (lam : ℂ) * ((fun z => u z * cutoff c z) - fun z => v z * cutoff c z) z =
    (remT a c u ux - remT a c v vx) z := by
  simp only [modelOp, remT, Pi.sub_apply] at hz ⊢
  set φ : ℂ := (cutoff c z : ℂ)
  have h1 : ∑ i, ∑ j, (a z.1 i j : ℂ) * (uxx i j z * φ + ux i z * dX (cutoff c) j z +
        (ux j z * dX (cutoff c) i z + u z * dXX (cutoff c) i j z) -
        (vxx i j z * φ + vx i z * dX (cutoff c) j z +
        (vx j z * dX (cutoff c) i z + v z * dXX (cutoff c) i j z))) =
      ∑ i, ∑ j, (φ * ((a z.1 i j : ℂ) * uxx i j z) - φ * ((a z.1 i j : ℂ) * vxx i j z) +
        ((a z.1 i j : ℂ) * (ux i z * dX (cutoff c) j z + ux j z * dX (cutoff c) i z +
          u z * dXX (cutoff c) i j z) -
        (a z.1 i j : ℂ) * (vx i z * dX (cutoff c) j z + vx j z * dX (cutoff c) i z +
          v z * dXX (cutoff c) i j z))) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination φ * hz

variable {κ : ℝ}

/-- **Solutions in `W^{1,2}_p` and `W^{1,2}_q` of the same equation coincide**, for exponents
close enough. -/
theorem ae_eq_of_heat_eq (hκ : 0 < κ ∧ κ < 1) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam) {T : WithBot ℝ} {p q r : ℝ≥0∞}
    (hr : 1 < r) (hrp : r ≤ p) (hrq : r ≤ q) (hpt : p ≠ ∞) (hqt : q ≠ ∞)
    (hθp : ((d : ℝ) + 1) * (1 / r.toReal - 1 / p.toReal) < 1)
    (hθq : ((d : ℝ) + 1) * (1 / r.toReal - 1 / q.toReal) < 1)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx)
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hv : IsW12pSobolev q (halfSpace d T) v vt vx vxx)
    (he : (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) =ᵐ[volume.restrict (halfSpace d T)]
      fun z => modelOp a vxx z + vt z - (lam : ℂ) * v z) :
    u =ᵐ[volume.restrict (halfSpace d T)] v := by
  set μ := volume.restrict (halfSpace d T)
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  obtain ⟨N, hN⟩ := Ch04b.krylov_thm_4_3_8_i d hκ hr (lt_of_le_of_lt hrp hpt.lt_top)
  have hW := fun n => (isW12pSobolev_mul_cutoff hr.le hrp hpt hu (scale_pos n)).sub
    (isW12pSobolev_mul_cutoff hr.le hrq hqt hv (scale_pos n))
  have hest : ∀ n, eLpNorm ((fun z => u z * cutoff (scale n) z) -
      fun z => v z * cutoff (scale n) z) r μ ≤
        (N : ℝ≥0∞) * eLpNorm (remT a (scale n) u ux - remT a (scale n) v vx) r μ /
          ENNReal.ofReal lam := by
    intro n
    have h := (hN a ha lam hlam T).2 _ _ _ _ (hW n)
    have hg := eLpNorm_congr_ae (p := r) (he.mono fun z hz => heat_mul_cutoff_sub a lam
      (scale n) (ux := ux) (vx := vx) hz)
    rw [hg] at h
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hlam).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact le_add_self.trans h
  have hR := tendsto_eLpNorm_sub_zero (tendsto_remT hκ.1 ha hr0 hrp hpt hθp hu.1 hu.2.2.1)
    (tendsto_remT hκ.1 ha hr0 hrq hqt hθq hv.1 hv.2.2.1)
  have hR' : Tendsto (fun n => (N : ℝ≥0∞) * eLpNorm (remT a (scale n) u ux -
      remT a (scale n) v vx) r μ / ENNReal.ofReal lam) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul hR
      (Or.inr ENNReal.coe_ne_top)) (Or.inr (ENNReal.ofReal_pos.2 hlam).ne')
  have hw : Tendsto (fun n => eLpNorm ((fun z => u z * cutoff (scale n) z) -
      fun z => v z * cutoff (scale n) z) r μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR' (fun _ => zero_le) hest
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := r) (μ := μ)
    (fun n => (hW n).1.aestronglyMeasurable) (u - v)
    (hu.1.aestronglyMeasurable.sub hv.1.aestronglyMeasurable) (ae_of_all _ fun z => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_cutoff_eq_one (d := d) z] with n hn
      simp [hn])
  rw [hw.liminf_eq, nonpos_iff_eq_zero, eLpNorm_eq_zero_iff hr0] at hlim
  filter_upwards [hlim] with z hz
  exact sub_eq_zero.1 hz

end ReactionDiffusionLib.Krylov.Ch04d

end
