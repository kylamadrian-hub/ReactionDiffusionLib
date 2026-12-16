/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04d.Prod
public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Thm438i
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Theorem2_2_12
public import ReactionDiffusionLib.Krylov.Internal.Ch02.SolvEst

/-!
# Solutions in different spaces coincide (Krylov, proof of Theorem 4.3.12)

Krylov, GSM 96, proof of Theorem 4.3.12 (pp. 111–113): "owing to uniqueness, assertion (i)
means that if `f ∈ 𝓛_p(ℝ^{d+1}_T) ∩ 𝓛_q(ℝ^{d+1}_T)` and the functions `u ∈ W^{1,2}_p(ℝ^{d+1}_T)`
and `v ∈ W^{1,2}_q(ℝ^{d+1}_T)` satisfy (6), then `u = v`". The proof multiplies by
`ζ_n(t,x) = ζ(t/n,x/n)`:
`(L + ∂_t − λ)(uζ_n) = fζ_n + u(L + ∂_t)ζ_n + 2a^{ij}u_{x^i}ζ_{n x^j}`, and Hölder's inequality
bounds the last two terms when `1/r − 1/p < 1/(d+1)`.

This file proves that the cut-off terms vanish in the limit (`tendsto_remT`); they are
used in `Uniq.lean` for `ae_eq_of_heat_eq`: if `u ∈ W^{1,2}_p`, `v ∈ W^{1,2}_q` have the
same `Lu + u_t − λu`, and
`1 < r ≤ min(p, q)` with `(d + 1)(1/r − 1/p) < 1` and `(d + 1)(1/r − 1/q) < 1`, then `u = v`.
The function `w_n = (u − v)ζ_n` is in `W^{1,2}_r`, `Lw_n + ∂_t w_n − λw_n` consists of the
cut-off terms only, which tend to `0` in `L_r` (`tendsto_remT`); the estimate (7) in `L_r` gives
`‖w_n‖_{L_r} → 0`, and Fatou's lemma gives `‖u − v‖_{L_r} = 0`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04d

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### Sums of vanishing sequences -/

section Sums

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}

theorem tendsto_eLpNorm_sub_zero {f g : ℕ → X → ℂ}
    (hf : Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0))
    (hg : Tendsto (fun n => eLpNorm (g n) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n - g n) p μ) atTop (𝓝 0) := by
  simp_rw [sub_eq_add_neg]
  exact tendsto_eLpNorm_add_zero hf (by simpa [eLpNorm_neg] using hg)

theorem tendsto_eLpNorm_sum_zero {ι : Type*} (s : Finset ι) {F : ι → ℕ → X → ℂ}
    (h : ∀ i ∈ s, Tendsto (fun n => eLpNorm (F i n) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => ∑ i ∈ s, F i n x) p μ) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact tendsto_eLpNorm_add_zero (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Sums

/-! ### The cut-off terms -/

/-- The terms `a^{ij}(u_{x^i} D_j ζ + u_{x^j} D_i ζ + u D_{ij} ζ) + u ∂_t ζ` of
`(L + ∂_t)(uζ) − ζ(L + ∂_t)u` for `ζ = ζ_c`. -/
noncomputable def remT (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (u : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ∑ i, ∑ j, (a z.1 i j : ℂ) * (ux i z * dX (cutoff c) j z + ux j z * dX (cutoff c) i z +
    u z * dXX (cutoff c) i j z) + u z * dT (cutoff c) z

theorem aestronglyMeasurable_coeff {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (T : WithBot ℝ) (i j : Fin d) :
    AEStronglyMeasurable (fun z : ℝ × (Fin d → ℝ) => (a z.1 i j : ℂ))
      (volume.restrict (halfSpace d T)) := by
  have h : AEMeasurable (fun z : ℝ × (Fin d → ℝ) => a z.1 i j)
      (volume.restrict (halfSpace d T)) := by
    rw [volume_restrict_halfSpace]
    exact ((ha.1 i j).mono_measure Measure.restrict_le_self).comp_fst
  exact (Complex.measurable_ofReal.comp_aemeasurable h).aestronglyMeasurable

/-- One cut-off term `g b ψ_n` with `|b| ≤ B` and `ψ_n` one of the derivatives of `ζ_{c_n}`. -/
theorem tendsto_term {T : WithBot ℝ} {p r : ℝ≥0∞} (hr0 : r ≠ 0) (hrp : r ≤ p) (hpt : p ≠ ∞)
    (hθ : ((d : ℝ) + 1) * (1 / r.toReal - 1 / p.toReal) < 1) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : MemLp g p (volume.restrict (halfSpace d T))) {b : ℝ × (Fin d → ℝ) → ℂ}
    (hb : AEStronglyMeasurable b (volume.restrict (halfSpace d T))) {B : ℝ} (hB : 0 ≤ B)
    (hbB : ∀ z, ‖b z‖ ≤ B) {ψ : ℕ → ℝ × (Fin d → ℝ) → ℝ} (hψc : ∀ n, Continuous (ψ n))
    {C : ℝ} (hC : 0 ≤ C) (hψB : ∀ n z, |ψ n z| ≤ scale n * C)
    (hψR : ∀ n z, 2 / scale n < ‖z‖ → ψ n z = 0) :
    Tendsto (fun n => eLpNorm (fun z => g z * (b z * ψ n z)) r
      (volume.restrict (halfSpace d T))) atTop (𝓝 0) := by
  refine tendsto_mul_decay hr0 hrp hpt hg (fun n => hb.mul
    (Complex.continuous_ofReal.comp (hψc n)).aestronglyMeasurable) (mul_nonneg hB hC)
    (fun n z => ?_) (fun n z hz => by simp [hψR n z hz]) hθ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖b z‖ * |ψ n z| ≤ B * (scale n * C) :=
        mul_le_mul (hbB z) (hψB n z) (abs_nonneg _) hB
    _ = scale n * (B * C) := by ring

/-- **The cut-off terms tend to `0` in `L_r`** when `(d + 1)(1/r − 1/p) < 1`. -/
theorem tendsto_remT {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {T : WithBot ℝ} {p r : ℝ≥0∞} (hr0 : r ≠ 0) (hrp : r ≤ p)
    (hpt : p ≠ ∞) (hθ : ((d : ℝ) + 1) * (1 / r.toReal - 1 / p.toReal) < 1)
    {u : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : MemLp u p (volume.restrict (halfSpace d T)))
    (hux : ∀ i, MemLp (ux i) p (volume.restrict (halfSpace d T))) :
    Tendsto (fun n => eLpNorm (remT a (scale n) u ux) r (volume.restrict (halfSpace d T)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := cutoff_props (d := d)
  have hL := fun n => isLoc_cutoff (d := d) (scale_pos n)
  have hc1 : ∀ n, scale n * (scale n * C) ≤ scale n * C := fun n =>
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hC0 (scale_le_one n)) (scale_pos n).le
  have hκ0 : 0 ≤ κ⁻¹ := (inv_pos.2 hκ).le
  have hab : ∀ i j z, ‖(a (z : ℝ × (Fin d → ℝ)).1 i j : ℂ)‖ ≤ κ⁻¹ := fun i j z => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact ha.abs_entry_le hκ _ i j
  have tX : ∀ {g : ℝ × (Fin d → ℝ) → ℂ}, MemLp g p (volume.restrict (halfSpace d T)) →
      ∀ i j k, Tendsto (fun n => eLpNorm (fun z => g z * ((a z.1 i j : ℂ) *
        dX (cutoff (scale n)) k z)) r (volume.restrict (halfSpace d T))) atTop (𝓝 0) :=
    fun hg i j k => tendsto_term hr0 hrp hpt hθ hg (aestronglyMeasurable_coeff ha T i j) hκ0
      (hab i j) (fun n => ((hL n).2.2.1 k).1) hC0
      (fun n z => (hC _ (scale_pos n).le).2.2.2.2.2.1 k z) (fun n z hz => ((hL n).2.2.1 k).2.2 z hz)
  have tXX : ∀ i j, Tendsto (fun n => eLpNorm (fun z => u z * ((a z.1 i j : ℂ) *
      dXX (cutoff (scale n)) i j z)) r (volume.restrict (halfSpace d T))) atTop (𝓝 0) :=
    fun i j => tendsto_term hr0 hrp hpt hθ hu (aestronglyMeasurable_coeff ha T i j) hκ0
      (hab i j) (fun n => ((hL n).2.2.2 i j).1) hC0
      (fun n z => ((hC _ (scale_pos n).le).2.2.2.2.2.2 i j z).trans (hc1 n))
      (fun n z hz => ((hL n).2.2.2 i j).2.2 z hz)
  have tT : Tendsto (fun n => eLpNorm (fun z => u z * ((1 : ℂ) * dT (cutoff (scale n)) z)) r
      (volume.restrict (halfSpace d T))) atTop (𝓝 0) :=
    tendsto_term hr0 hrp hpt hθ hu aestronglyMeasurable_const zero_le_one (fun _ => by simp)
      (fun n => (hL n).2.1.1) hC0 (fun n z => (hC _ (scale_pos n).le).2.2.2.2.1 z)
      (fun n z hz => (hL n).2.1.2.2 z hz)
  have e : ∀ n, remT a (scale n) u ux = (fun z => ∑ i, ∑ j,
      ((ux i z * ((a z.1 i j : ℂ) * dX (cutoff (scale n)) j z) +
        ux j z * ((a z.1 i j : ℂ) * dX (cutoff (scale n)) i z)) +
        u z * ((a z.1 i j : ℂ) * dXX (cutoff (scale n)) i j z))) +
      fun z => u z * ((1 : ℂ) * dT (cutoff (scale n)) z) := fun n => by
    funext z
    simp only [remT, Pi.add_apply, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [e]
  refine tendsto_eLpNorm_add_zero (tendsto_eLpNorm_sum_zero (F := fun i n z => ∑ j,
    ((ux i z * ((a z.1 i j : ℂ) * dX (cutoff (scale n)) j z) +
      ux j z * ((a z.1 i j : ℂ) * dX (cutoff (scale n)) i z)) +
      u z * ((a z.1 i j : ℂ) * dXX (cutoff (scale n)) i j z))) _ fun i _ => ?_) tT
  refine tendsto_eLpNorm_sum_zero _ fun j _ => ?_
  exact tendsto_eLpNorm_add_zero (tendsto_eLpNorm_add_zero (tX (hux i) i j j) (tX (hux j) i j i))
    (tXX i j)

end ReactionDiffusionLib.Krylov.Ch04d

end
