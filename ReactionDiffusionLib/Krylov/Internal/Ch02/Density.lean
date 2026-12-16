/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.Cutoff
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Density of `C_0^{1,2}(Ω̄)` in `W^{1,2}_p(Ω)` (Krylov, p. 51)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, p. 51,
after Definition 2.2.1: "the set `C_0^{r,k+2r}(\bar{ℝ}^{d+1}_T)` turns out to be dense in
`W^{r,k+2r}_p(ℝ^{d+1}_T)`."

For `p ∈ [1, ∞)` and any `Ω`, every `u ∈ W^{1,2}_p(Ω)` has a defining sequence of functions in
`C^{1,2}(Ω̄)` vanishing for large `|t| + |x|` (`IsW12pSobolev.exists_C0_seq`): multiply a defining
sequence by the cut-offs `ζ(c z)`, `c ↓ 0`, and pass to a diagonal sequence.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {d : ℕ}

section Dominated

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}

/-- Dominated convergence in `L_p`, `0 < p < ∞`: `|h_n| ≤ |f| ∈ L_p`, `h_n → 0` pointwise. -/
theorem tendsto_eLpNorm_zero_of_dominated (hp0 : p ≠ 0) (hpt : p ≠ ⊤) {h : ℕ → X → ℂ}
    {f : X → ℂ} (hf : MemLp f p μ) (hm : ∀ n, AEStronglyMeasurable (h n) μ)
    (hb : ∀ n x, ‖h n x‖ ≤ ‖f x‖) (hl : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (h n) p μ) atTop (𝓝 0) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (hm _)]
  have hI : Tendsto (fun n => ∫⁻ x, ‖h n x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (fun x => ‖f x‖ₑ ^ p.toReal)
      (fun n => ((hm n).eNorm.pow_const _)) (fun n => Eventually.of_forall fun x =>
        ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.2 (hb n x)) hq.le)
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hpt hf.eLpNorm_lt_top).ne
      (Eventually.of_forall fun x => by
        have := ((continuous_eNorm.tendsto 0).comp (hl x)).ennrpow_const p.toReal
        simpa [ENNReal.zero_rpow_of_pos hq] using this)
    simpa using this
  have := hI.ennrpow_const (1 / p.toReal)
  simpa [ENNReal.zero_rpow_of_pos (one_div_pos.2 hq), ENNReal.zero_rpow_of_pos (inv_pos.2 hq)]
    using this

theorem tendsto_eLpNorm_add_zero {f g : ℕ → X → ℂ}
    (hf : Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0))
    (hg : Tendsto (fun n => eLpNorm (g n) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n + g n) p μ) atTop (𝓝 0) := by
  simpa using tendsto_eLpNorm_add_sub_add (F := 0) (G := 0) (by simpa using hf)
    (by simpa using hg)

end Dominated

/-- The scales `c_k = 1/(k+1)`. -/
noncomputable def scale (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem scale_pos (k : ℕ) : 0 < scale k := Nat.one_div_pos_of_nat

theorem scale_le_one (k : ℕ) : scale k ≤ 1 := by
  unfold scale
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem tendsto_scale : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

section Approx

variable {μ : Measure (ℝ × (Fin d → ℝ))} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
include hp0 hpt

/-- `g ζ_{c_k} → g` in `L_p`. -/
theorem tendsto_mul_cutoff_sub {g : ℝ × (Fin d → ℝ) → ℂ} (hg : MemLp g p μ) :
    Tendsto (fun k => eLpNorm (fun z => g z * cutoff (scale k) z - g z) p μ) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := cutoff_props (d := d)
  refine tendsto_eLpNorm_zero_of_dominated hp0 hpt hg (fun k => ?_) (fun k z => ?_)
    (fun z => ?_)
  · exact (hg.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp
      (hC _ (scale_pos k).le).1.1.continuous).aestronglyMeasurable).sub hg.aestronglyMeasurable
  · obtain ⟨h0, h1⟩ := (hC _ (scale_pos k).le).2.1 z
    rw [← mul_sub_one, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    linarith
  · refine tendsto_const_nhds.congr' ?_
    have hev : ∀ᶠ k in atTop, scale k * ‖z‖ ≤ 1 := by
      have := (tendsto_scale.mul_const ‖z‖).eventually
        (Iio_mem_nhds (by simp : (0 : ℝ) * ‖z‖ < 1))
      exact this.mono fun k hk => le_of_lt hk
    filter_upwards [hev] with k hk
    rw [(hC _ (scale_pos k).le).2.2.1 z (by
      rwa [norm_smul, Real.norm_of_nonneg (scale_pos k).le]), Complex.ofReal_one, mul_one,
      sub_self]

/-- `g ψ_k → 0` in `L_p` if `|ψ_k| ≤ c_k C`. -/
theorem tendsto_mul_small {g : ℝ × (Fin d → ℝ) → ℂ} (hg : MemLp g p μ)
    {ψ : ℕ → ℝ × (Fin d → ℝ) → ℝ} (hψ : ∀ k, Continuous (ψ k)) {C : ℝ} (hC : 0 ≤ C)
    (hψC : ∀ k z, |ψ k z| ≤ scale k * C) :
    Tendsto (fun k => eLpNorm (fun z => g z * ψ k z) p μ) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_zero_of_dominated hp0 hpt (hg.const_smul (C : ℂ)) (fun k =>
    hg.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp (hψ k)).aestronglyMeasurable)
    (fun k z => ?_) (fun z => ?_)
  · rw [norm_mul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm,
      Complex.norm_real, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right ((hψC k z).trans (mul_le_of_le_one_left hC
      (scale_le_one k))) (norm_nonneg _)
  · have h0 : Tendsto (fun k => scale k * C * ‖g z‖) atTop (𝓝 0) := by
      simpa using (tendsto_scale.mul_const C).mul_const ‖g z‖
    refine squeeze_zero_norm (fun k => ?_) h0
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hψC k z) (norm_nonneg _)

end Approx

/-- The cut-off approximations of a function of `C^{1,2}(Ω̄)` with derivatives in `L_p(Ω)`:
`v ζ_{c_k}` is in `C^{1,2}(Ω̄)`, vanishes for `|t| + |x| > 4/c_k`, its derivatives are in
`L_p(Ω)`, and it converges to `v` in the norm (1) of Definition 2.2.1. -/
theorem IsC12BarWitness.exists_cutoff_approx {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {Ω : Set (ℝ × (Fin d → ℝ))} {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness Ω v vt vx vxx)
    (hL : MemLp v p (volume.restrict Ω) ∧ MemLp vt p (volume.restrict Ω) ∧
      (∀ i, MemLp (vx i) p (volume.restrict Ω)) ∧ ∀ i j, MemLp (vxx i j) p (volume.restrict Ω)) :
    ∃ (w wt : ℕ → ℝ × (Fin d → ℝ) → ℂ) (wx : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (wxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      (∀ k, IsC12BarWitness Ω (w k) (wt k) (wx k) (wxx k)) ∧
      (∀ k, ∃ R : ℝ, ∀ z : ℝ × (Fin d → ℝ), R < |z.1| + ‖z.2‖ → w k z = 0) ∧
      (∀ k, MemLp (w k) p (volume.restrict Ω) ∧ MemLp (wt k) p (volume.restrict Ω) ∧
        (∀ i, MemLp (wx k i) p (volume.restrict Ω)) ∧
        ∀ i j, MemLp (wxx k i j) p (volume.restrict Ω)) ∧
      Tendsto (fun k => w12pNorm p Ω (w k - v) (wt k - vt) (wx k - vx) (wxx k - vxx)) atTop
        (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  obtain ⟨C, hC0, hC⟩ := cutoff_props (d := d)
  obtain ⟨hL1, hL2, hL3, hL4⟩ := hL
  set ζ : ℕ → ℝ × (Fin d → ℝ) → ℝ := fun k => cutoff (scale k)
  have hζ : ∀ k, IsC2Bdd (ζ k) := fun k => (hC _ (scale_pos k).le).1
  -- membership in `L_p` of products with bounded continuous functions
  have hmem : ∀ {g : ℝ × (Fin d → ℝ) → ℂ}, MemLp g p (volume.restrict Ω) →
      ∀ {ψ : ℝ × (Fin d → ℝ) → ℝ}, Continuous ψ → (∃ D, ∀ z, |ψ z| ≤ D) →
      MemLp (fun z => g z * ψ z) p (volume.restrict Ω) := fun hg ψ hψ ⟨D, hD⟩ =>
    hg.of_le_mul (hg.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp hψ).aestronglyMeasurable) (Eventually.of_forall fun z => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hD z) (norm_nonneg _))
  refine ⟨fun k z => v z * ζ k z, fun k z => vt z * ζ k z + v z * dT (ζ k) z,
    fun k i z => vx i z * ζ k z + v z * dX (ζ k) i z,
    fun k i j z => vxx i j z * ζ k z + vx i z * dX (ζ k) j z + (vx j z * dX (ζ k) i z +
      v z * dXX (ζ k) i j z), fun k => hv.mul_smooth (hζ k), fun k => ⟨4 / scale k, fun z hz => ?_⟩,
    fun k => ?_, ?_⟩
  · have hs := scale_pos k
    have hz2 : 2 ≤ ‖scale k • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, Prod.norm_def]
      have : 4 / scale k ≤ 2 * max ‖z.1‖ ‖z.2‖ := by
        rw [Real.norm_eq_abs] at *
        linarith [le_max_left |z.1| ‖z.2‖, le_max_right |z.1| ‖z.2‖]
      rw [div_le_iff₀ hs] at this
      nlinarith
    simp [ζ, (hC _ hs.le).2.2.2.1 z hz2]
  · obtain ⟨hc2, hb0, hbt, hbx, hbxx⟩ := hζ k
    have hc : Continuous (ζ k) := hc2.continuous
    have hct := (hζ k).continuous_dT
    have hcx : ∀ i, Continuous (dX (ζ k) i) := fun i => ((hζ k).differentiable_dX i).continuous
    have hcxx := (hζ k).continuous_dXX
    exact ⟨hmem hL1 hc hb0, (hmem hL2 hc hb0).add (hmem hL1 hct hbt),
      fun i => (hmem (hL3 i) hc hb0).add (hmem hL1 (hcx i) (hbx i)),
      fun i j => ((hmem (hL4 i j) hc hb0).add (hmem (hL3 i) (hcx j) (hbx j))).add
        ((hmem (hL3 j) (hcx i) (hbx i)).add (hmem hL1 (hcxx i j) (hbxx i j)))⟩
  -- convergence
  have hA := fun {g} (hg : MemLp g p (volume.restrict Ω)) =>
    tendsto_mul_cutoff_sub hp0 hpt hg
  have hB := fun {g} (hg : MemLp g p (volume.restrict Ω)) {ψ} hψ hψC =>
    tendsto_mul_small hp0 hpt (μ := volume.restrict Ω) (g := g) hg (ψ := ψ) hψ hC0 hψC
  have hdT : ∀ k z, |dT (ζ k) z| ≤ scale k * C := fun k => (hC _ (scale_pos k).le).2.2.2.2.1
  have hdX : ∀ i k z, |dX (ζ k) i z| ≤ scale k * C := fun i k z =>
    (hC _ (scale_pos k).le).2.2.2.2.2.1 i z
  have hdXX : ∀ i j k z, |dXX (ζ k) i j z| ≤ scale k * C := fun i j k z =>
    ((hC _ (scale_pos k).le).2.2.2.2.2.2 i j z).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hC0 (scale_le_one k)) (scale_pos k).le)
  have h1 := hA hL1
  have h2 := tendsto_eLpNorm_add_zero (hA hL2) (hB hL1 (fun k => (hζ k).continuous_dT) (hdT))
  have h3 := fun i => tendsto_eLpNorm_add_zero (hA (hL3 i))
    (hB hL1 (fun k => ((hζ k).differentiable_dX i).continuous) (hdX i))
  have h4 := fun i j => tendsto_eLpNorm_add_zero (tendsto_eLpNorm_add_zero (hA (hL4 i j))
    (hB (hL3 i) (fun k => ((hζ k).differentiable_dX j).continuous) (hdX j)))
    (tendsto_eLpNorm_add_zero (hB (hL3 j) (fun k => ((hζ k).differentiable_dX i).continuous)
      (hdX i)) (hB hL1 (fun k => (hζ k).continuous_dXX i j) (hdXX i j)))
  have e2 : ∀ k, ((fun z => vt z * ζ k z + v z * dT (ζ k) z) - vt) =
      (fun z => vt z * ζ k z - vt z) + fun z => v z * dT (ζ k) z := fun k => by
    funext z; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have e3 : ∀ k i, ((fun i z => vx i z * ζ k z + v z * dX (ζ k) i z) - vx) i =
      (fun z => vx i z * ζ k z - vx i z) + fun z => v z * dX (ζ k) i z := fun k i => by
    funext z; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have e4 : ∀ k i j, ((fun i j z => vxx i j z * ζ k z + vx i z * dX (ζ k) j z +
      (vx j z * dX (ζ k) i z + v z * dXX (ζ k) i j z)) - vxx) i j =
      ((fun z => vxx i j z * ζ k z - vxx i j z) + fun z => vx i z * dX (ζ k) j z) +
        ((fun z => vx j z * dX (ζ k) i z) + fun z => v z * dXX (ζ k) i j z) := fun k i j => by
    funext z; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have e1 : ∀ k, ((fun z => v z * ζ k z) - v) = fun z => v z * ζ k z - v z := fun k => rfl
  simp only [w12pNorm, e1, e2, e3, e4]
  have s3 : Tendsto (fun k => ∑ i, eLpNorm ((fun z => vx i z * ζ k z - vx i z) +
      fun z => v z * dX (ζ k) i z) p (volume.restrict Ω)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => h3 i
  have s4 : Tendsto (fun k => ∑ i, ∑ j, eLpNorm (((fun z => vxx i j z * ζ k z - vxx i j z) +
      fun z => vx i z * dX (ζ k) j z) + ((fun z => vx j z * dX (ζ k) i z) +
      fun z => v z * dXX (ζ k) i j z)) p (volume.restrict Ω)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => h4 i j
  simpa using ((h1.add h2).add s3).add s4

end ReactionDiffusionLib.Krylov

end
