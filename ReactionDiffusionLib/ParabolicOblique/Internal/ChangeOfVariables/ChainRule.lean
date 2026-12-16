/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.SmoothCompComplex

/-!
# Change of the space variables in `W^{1,2}_p` under a `C^{1,1}` map

Let `Φ : ℝ^d → ℝ^d` be differentiable with `‖DΦ‖ ≤ M`, `DΦ` Lipschitz (constant `K`) and `Φ`
antilipschitz, and `Ψ(t, x) = (t, Φ(x))`. Let `Ω` be measurable and `u ∈ W^{1,2}_p(Ω)`,
`1 ≤ p < ∞`, approximable in the `W^{1,2}_p(Ω)` norm by functions in `C_c²(ℝ^{d+1})`
(`HasSmoothW12pApprox`; such approximants exist e.g. for `Ω = ℝ^{d+1}` and, by reflection,
for half-spaces). Then `u ∘ Ψ ∈ W^{1,2}_p(Ψ⁻¹(Ω))` with the chain-rule derivatives
(`IsW12pSobolev.comp_spaceMap`):

* `∂_t(u ∘ Ψ) = (∂_t u) ∘ Ψ`,
* `D_i(u ∘ Ψ) = Σ_k (D_k u ∘ Ψ) D_iΦ^k`,
* `D_jD_i(u ∘ Ψ) = Σ_{k,l} (D_lD_k u ∘ Ψ) D_iΦ^k D_jΦ^l + Σ_k (D_k u ∘ Ψ) D_jD_iΦ^k`,

`D_jD_iΦ^k` being the a.e. derivative of the Lipschitz `DΦ` (Rademacher). Moreover each
`W^{1,2}_p(Ψ⁻¹(Ω))`-component of `u ∘ Ψ` is bounded by `N(d, p, M, K, L)` times the
`W^{1,2}_p(Ω)` norm of `u` (`eLpNorm_chainDX_le`, `eLpNorm_chainDXX_le`, and
`eLpNorm_comp_spaceMap_le` for the value and `∂_t`).

Proof: `φ_n ∘ Ψ ∈ W^{1,2}_p(Ψ⁻¹(Ω))` (`isW12pSobolev_comp_spaceMap_complex`), the chain-rule
derivatives depend linearly on the derivatives of `φ_n` with bounded coefficients, composition
with `Ψ` is bounded on `L_p` (`eLpNorm_comp_spaceMap_le`), and `W^{1,2}_p` is closed
(`IsW12pSobolev.of_tendsto_p`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 7.5 (chain rule) and §7.4 (density).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `u` (with derivatives `ut, ux, uxx`) is the limit in the `W^{1,2}_p(Ω)` norm of complex
`C²` functions vanishing outside balls. -/
def HasSmoothW12pApprox (p : ℝ≥0∞) (Ω : Set (ℝ × (Fin d → ℝ))) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ,
    (∀ n, ContDiff ℝ 2 (φ n) ∧ ∃ R : ℝ, ∀ y, R < ‖y‖ → φ n y = 0) ∧
    Tendsto (fun n => w12pNorm p Ω (φ n - u) (cDT (φ n) - ut) (cDX (φ n) - ux)
      (cDXX (φ n) - uxx)) atTop (𝓝 0)

section Bounds

variable {Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}

theorem abs_dPhi_le {M : ℝ} (hM : ∀ x, ‖DΦ x‖ ≤ M) (i k : Fin d) (x : Fin d → ℝ) :
    |dPhi DΦ i k x| ≤ M := by
  rw [dPhi, ← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ k).trans (((DΦ x).le_opNorm _).trans ?_)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  exact (mul_le_mul (hM x) (norm_single_le i) (norm_nonneg _) hM0).trans (le_of_eq (mul_one M))

theorem abs_d2Phi_le {K : ℝ≥0} (hDΦ : LipschitzWith K DΦ) (i j k : Fin d) (x : Fin d → ℝ) :
    |d2Phi DΦ i j k x| ≤ K := by
  rw [d2Phi, ← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ k).trans (((fderiv ℝ DΦ x (Pi.single j 1)).le_opNorm _).trans ?_)
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le i)).trans ?_
  exact ((fderiv ℝ DΦ x).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (norm_single_le j)).trans (norm_fderiv_le_of_lipschitz ℝ hDΦ))

theorem continuous_dPhi (hDΦ : Continuous DΦ) (i k : Fin d) :
    Continuous fun z : ℝ × (Fin d → ℝ) => dPhi DΦ i k z.2 :=
  (continuous_apply k).comp ((hDΦ.comp continuous_snd).clm_apply continuous_const)

theorem measurable_d2Phi (i j k : Fin d) :
    Measurable fun z : ℝ × (Fin d → ℝ) => d2Phi DΦ i j k z.2 := by
  have hA : Measurable fun z : ℝ × (Fin d → ℝ) => fderiv ℝ DΦ z.2 :=
    (measurable_fderiv ℝ DΦ).comp measurable_snd
  have e1 : Continuous fun A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) =>
      A (Pi.single j 1) (Pi.single i 1) k :=
    (continuous_apply k).comp
      ((continuous_id.clm_apply continuous_const).clm_apply continuous_const)
  exact e1.measurable.comp hA

variable {L : ℝ≥0} (hΦm : Measurable Φ) (hanti : AntilipschitzWith L Φ)
  {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω) {p : ℝ≥0∞} (hp : p ≠ ∞)
include hΦm hanti hΩ hp

/-- `‖(f ∘ Ψ) c‖_{L_p(Ψ⁻¹Ω)} ≤ B L^{d/p} ‖f‖_{L_p(Ω)}` for `|c| ≤ B`. -/
theorem eLpNorm_comp_mul_le {f : ℝ × (Fin d → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) {c : ℝ × (Fin d → ℝ) → ℝ}
    (hc : Measurable c) {B : ℝ≥0} (hcB : ∀ z, |c z| ≤ B) :
    eLpNorm (fun z => f (spaceMap Φ z) * c z) p (volume.restrict (spaceMap Φ ⁻¹' Ω)) ≤
      B * (((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal * eLpNorm f p (volume.restrict Ω)) := by
  have hfm := AEStronglyMeasurable.comp_spaceMap hΦm hanti hΩ hf
  have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := B)
    (g := fun z => f (spaceMap Φ z))
    (hfm.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hc.aestronglyMeasurable))
    (Eventually.of_forall fun z => by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, Pi.mul_apply, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hcB z) (norm_nonneg _)) p
  refine h.trans ?_
  rw [ENNReal.smul_def, smul_eq_mul]
  gcongr
  exact eLpNorm_comp_spaceMap_le hΦm hanti hΩ hp hf

/-- `‖(f_n ∘ Ψ) c‖_{L_p(Ψ⁻¹Ω)} → 0` when `‖f_n‖_{L_p(Ω)} → 0` and `c` is bounded. -/
theorem tendsto_eLpNorm_comp_mul {f : ℕ → ℝ × (Fin d → ℝ) → ℂ}
    (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict Ω))
    (hl : Tendsto (fun n => eLpNorm (f n) p (volume.restrict Ω)) atTop (𝓝 0))
    {c : ℝ × (Fin d → ℝ) → ℝ} (hc : Measurable c) {B : ℝ≥0} (hcB : ∀ z, |c z| ≤ B) :
    Tendsto (fun n => eLpNorm (fun z => f n (spaceMap Φ z) * c z) p
      (volume.restrict (spaceMap Φ ⁻¹' Ω))) atTop (𝓝 0) := by
  have hC : ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top)
  have h := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hl (Or.inr hC))
    (Or.inr (ENNReal.coe_ne_top (r := B)))
  rw [mul_zero, mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => eLpNorm_comp_mul_le hΦm hanti hΩ hp (hf n) hc hcB

end Bounds

/-- Finite sums of sequences tending to `0` in `L_p` (`1 ≤ p`). -/
theorem tendsto_eLpNorm_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {ι : Type*} (s : Finset ι) {g : ι → ℕ → α → ℂ}
    (hg : ∀ k ∈ s, Tendsto (fun n => eLpNorm (g k n) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (∑ k ∈ s, g k n) p μ) atTop (𝓝 0) := by
  have h := tendsto_finsetSum s hg
  rw [Finset.sum_const_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => eLpNorm_sum_le hp1

/-- `D_i(φ ∘ Ψ) − D_i(u ∘ Ψ)` in coordinates. -/
theorem chainDX_sub (a b : Fin d → ℝ × (Fin d → ℝ) → ℂ) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i : Fin d) :
    (chainDX a Φ DΦ - chainDX b Φ DΦ) i =
      ∑ k, fun z => (a k - b k) (spaceMap Φ z) * dPhi DΦ i k z.2 := by
  funext z
  simp only [Pi.sub_apply, chainDX, Finset.sum_apply, ← Finset.sum_sub_distrib, sub_mul]

theorem chainDXX_sub (a b : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (aa bb : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i j : Fin d) :
    (chainDXX a aa Φ DΦ - chainDXX b bb Φ DΦ) i j =
      (∑ k, ∑ l, fun z => (aa k l - bb k l) (spaceMap Φ z) *
        (dPhi DΦ i k z.2 * dPhi DΦ j l z.2 : ℝ)) +
      ∑ k, fun z => (a k - b k) (spaceMap Φ z) * d2Phi DΦ i j k z.2 := by
  funext z
  simp only [Pi.sub_apply, Pi.add_apply, chainDXX, Finset.sum_apply, sub_mul,
    Finset.sum_sub_distrib]
  ring

/-- **Change of the space variables in `W^{1,2}_p` (`C^{1,1}`, time-independent).** -/
theorem IsW12pSobolev.comp_spaceMap {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) (happ : HasSmoothW12pApprox p Ω u ut ux uxx)
    {Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith K DΦ)
    (hM : ∀ x, ‖DΦ x‖ ≤ M) (hanti : AntilipschitzWith L Φ) :
    IsW12pSobolev p (spaceMap Φ ⁻¹' Ω) (fun z => u (spaceMap Φ z)) (chainDT ut Φ)
      (chainDX ux Φ DΦ) (chainDXX ux uxx Φ DΦ) := by
  obtain ⟨φ, hφ, hlim⟩ := happ
  choose hφ2 R hR using hφ
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦ x).continuousAt
  have hΦm : Measurable Φ := hΦc.measurable
  have hDΦc : Continuous DΦ := hDΦ.continuous
  have hn := fun n => isW12pSobolev_comp_spaceMap_complex hp1 hp (spaceMap Φ ⁻¹' Ω) (hφ2 n)
    (hR n) hΦ hDΦ hM hanti
  obtain ⟨hu1, hu2, hu3, hu4, -⟩ := hu
  set M' : ℝ≥0 := M.toNNReal
  have hdP : ∀ i k z, |dPhi DΦ i k (z : ℝ × (Fin d → ℝ)).2| ≤ M' := fun i k z =>
    (abs_dPhi_le hM i k z.2).trans (Real.le_coe_toNNReal M)
  have hdPP : ∀ i j k l z, |dPhi DΦ i k (z : ℝ × (Fin d → ℝ)).2 * dPhi DΦ j l z.2| ≤
      (M' * M' : ℝ≥0) := fun i j k l z => by
    rw [abs_mul, NNReal.coe_mul]
    exact mul_le_mul (hdP i k z) (hdP j l z) (abs_nonneg _) M'.coe_nonneg
  have hd2 : ∀ i j k z, |d2Phi DΦ i j k (z : ℝ × (Fin d → ℝ)).2| ≤ K := fun i j k z =>
    abs_d2Phi_le hDΦ i j k z.2
  have hdPm : ∀ i k, Measurable fun z : ℝ × (Fin d → ℝ) => dPhi DΦ i k z.2 := fun i k =>
    (continuous_dPhi hDΦc i k).measurable
  have hdPPm : ∀ i j k l, Measurable fun z : ℝ × (Fin d → ℝ) =>
      dPhi DΦ i k z.2 * dPhi DΦ j l z.2 := fun i j k l => (hdPm i k).mul (hdPm j l)
  -- the components of the defining convergence
  set e := fun n => w12pNorm p Ω (φ n - u) (cDT (φ n) - ut) (cDX (φ n) - ux)
    (cDXX (φ n) - uxx)
  have sq : ∀ {f : ℕ → ℝ≥0∞}, (∀ n, f n ≤ e n) → Tendsto f atTop (𝓝 0) := fun hf =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hf
  have e0 := sq fun n => (le_w12pNorm (p := p) (Ω := Ω) (u := φ n - u) (ut := cDT (φ n) - ut)
    (ux := cDX (φ n) - ux) (uxx := cDXX (φ n) - uxx)).1
  have e1 := sq fun n => (le_w12pNorm (p := p) (Ω := Ω) (u := φ n - u) (ut := cDT (φ n) - ut)
    (ux := cDX (φ n) - ux) (uxx := cDXX (φ n) - uxx)).2.1
  have e2 := fun k => sq fun n => (le_w12pNorm (p := p) (Ω := Ω) (u := φ n - u)
    (ut := cDT (φ n) - ut) (ux := cDX (φ n) - ux) (uxx := cDXX (φ n) - uxx)).2.2.1 k
  have e3 := fun k l => sq fun n => (le_w12pNorm (p := p) (Ω := Ω) (u := φ n - u)
    (ut := cDT (φ n) - ut) (ux := cDX (φ n) - ux) (uxx := cDXX (φ n) - uxx)).2.2.2 k l
  -- measurability of the differences
  have hφc : ∀ n, Continuous (φ n) := fun n => (hφ2 n).continuous
  have hcDT : ∀ n, Continuous (cDT (φ n)) := fun n =>
    ((hφ2 n).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcDX : ∀ n k, Continuous (cDX (φ n) k) := fun n k =>
    (differentiable_cDX (hφ2 n) k).continuous
  have hcDXX : ∀ n k l, Continuous (cDXX (φ n) k l) := fun n k l =>
    ((contDiff_cDX (hφ2 n) k).continuous_fderiv one_ne_zero).clm_apply continuous_const
  set μ' := volume.restrict (spaceMap Φ ⁻¹' Ω)
  set C : ℝ≥0∞ := ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top)
  -- limits of compositions
  have T0 : ∀ {f : ℕ → ℝ × (Fin d → ℝ) → ℂ},
      (∀ n, AEStronglyMeasurable (f n) (volume.restrict Ω)) →
      Tendsto (fun n => eLpNorm (f n) p (volume.restrict Ω)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun z => f n (spaceMap Φ z)) p μ') atTop (𝓝 0) := by
    intro f hf hl
    have h := ENNReal.Tendsto.const_mul hl (Or.inr hC)
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => eLpNorm_comp_spaceMap_le hΦm hanti hΩ hp (hf n)
  have T1 : ∀ {f : ℕ → ℝ × (Fin d → ℝ) → ℂ},
      (∀ n, AEStronglyMeasurable (f n) (volume.restrict Ω)) →
      Tendsto (fun n => eLpNorm (f n) p (volume.restrict Ω)) atTop (𝓝 0) →
      ∀ {c : ℝ × (Fin d → ℝ) → ℝ} {B : ℝ≥0}, Measurable c → (∀ z, |c z| ≤ B) →
      Tendsto (fun n => eLpNorm (fun z => f n (spaceMap Φ z) * c z) p μ') atTop (𝓝 0) := by
    intro f hf hl c B hc hcB
    have h := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hl (Or.inr hC))
      (Or.inr (ENNReal.coe_ne_top (r := B)))
    rw [mul_zero, mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => eLpNorm_comp_mul_le hΦm hanti hΩ hp (hf n) hc hcB
  have Tsum : ∀ {ι : Type} (s : Finset ι) {g : ι → ℕ → ℝ × (Fin d → ℝ) → ℂ},
      (∀ k ∈ s, Tendsto (fun n => eLpNorm (g k n) p μ') atTop (𝓝 0)) →
      Tendsto (fun n => eLpNorm (∑ k ∈ s, g k n) p μ') atTop (𝓝 0) := by
    intro ι s g hg
    have h := tendsto_finsetSum s hg
    rw [Finset.sum_const_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => eLpNorm_sum_le hp1
  have Tadd : ∀ {f g : ℕ → ℝ × (Fin d → ℝ) → ℂ},
      Tendsto (fun n => eLpNorm (f n) p μ') atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (g n) p μ') atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (f n + g n) p μ') atTop (𝓝 0) := by
    intro f g hf hg
    have h := hf.add hg
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => eLpNorm_add_le hp1
  -- membership of the limits
  have memSum : ∀ {ι : Type} (s : Finset ι) (g : ι → ℝ × (Fin d → ℝ) → ℂ),
      (∀ k ∈ s, MemLp (g k) p μ') → MemLp (∑ k ∈ s, g k) p μ' := fun s g h =>
    memLp_iff.2 ((eLpNorm_sum_le hp1).trans_lt
      (ENNReal.sum_lt_top.2 fun k hk => (h k hk).eLpNorm_lt_top))
  have hux : ∀ k, MemLp (fun z => ux k (spaceMap Φ z)) p μ' := fun k =>
    MemLp.comp_spaceMap hΦm hanti hΩ hp (hu3 k)
  have huxx : ∀ k l, MemLp (fun z => uxx k l (spaceMap Φ z)) p μ' := fun k l =>
    MemLp.comp_spaceMap hΦm hanti hΩ hp (hu4 k l)
  have eX : ∀ (a : Fin d → ℝ × (Fin d → ℝ) → ℂ) i, chainDX a Φ DΦ i =
      ∑ k, fun z => a k (spaceMap Φ z) * dPhi DΦ i k z.2 := fun a i => by
    funext z; simp [chainDX, Finset.sum_apply]
  have eXX : ∀ (a : Fin d → ℝ × (Fin d → ℝ) → ℂ) aa i j, chainDXX a aa Φ DΦ i j =
      (∑ k, ∑ l, fun z => aa k l (spaceMap Φ z) *
        (dPhi DΦ i k z.2 * dPhi DΦ j l z.2 : ℝ)) +
      ∑ k, fun z => a k (spaceMap Φ z) * d2Phi DΦ i j k z.2 := fun a aa i j => by
    funext z; simp [chainDXX, Finset.sum_apply]
  refine IsW12pSobolev.of_tendsto_p hp1 hp hn (MemLp.comp_spaceMap hΦm hanti hΩ hp hu1)
    (MemLp.comp_spaceMap hΦm hanti hΩ hp hu2) (fun i => ?_) (fun i j => ?_) ?_
  · rw [eX]
    exact memSum _ _ fun k _ => memLp_mul_ofReal (hux k) (hdPm i k).aestronglyMeasurable
      (Eventually.of_forall (hdP i k))
  · rw [eXX]
    refine (memSum _ _ fun k _ => memSum _ _ fun l _ => memLp_mul_ofReal (huxx k l)
      (hdPPm i j k l).aestronglyMeasurable (Eventually.of_forall (hdPP i j k l))).add
      (memSum _ _ fun k _ => memLp_mul_ofReal (hux k)
        (measurable_d2Phi i j k).aestronglyMeasurable (Eventually.of_forall (hd2 i j k)))
  -- convergence
  have m0 : ∀ n, AEStronglyMeasurable (φ n - u) (volume.restrict Ω) := fun n =>
    (hφc n).aestronglyMeasurable.sub hu1.aestronglyMeasurable
  have m1 : ∀ n, AEStronglyMeasurable (cDT (φ n) - ut) (volume.restrict Ω) := fun n =>
    (hcDT n).aestronglyMeasurable.sub hu2.aestronglyMeasurable
  have m2 : ∀ n k, AEStronglyMeasurable (cDX (φ n) k - ux k) (volume.restrict Ω) := fun n k =>
    (hcDX n k).aestronglyMeasurable.sub (hu3 k).aestronglyMeasurable
  have m3 : ∀ n k l, AEStronglyMeasurable (cDXX (φ n) k l - uxx k l)
      (volume.restrict Ω) := fun n k l =>
    (hcDXX n k l).aestronglyMeasurable.sub (hu4 k l).aestronglyMeasurable
  have c0 := T0 m0 e0
  have c1 := T0 m1 e1
  have c2 : ∀ i, Tendsto (fun n => eLpNorm ((chainDX (cDX (φ n)) Φ DΦ -
      chainDX ux Φ DΦ) i) p μ') atTop (𝓝 0) := fun i => by
    simp_rw [chainDX_sub]
    exact Tsum _ fun k _ => T1 (fun n => m2 n k) (e2 k) (hdPm i k) (hdP i k)
  have c3 : ∀ i j, Tendsto (fun n => eLpNorm ((chainDXX (cDX (φ n)) (cDXX (φ n)) Φ DΦ -
      chainDXX ux uxx Φ DΦ) i j) p μ') atTop (𝓝 0) := fun i j => by
    simp_rw [chainDXX_sub]
    exact Tadd (Tsum _ fun k _ => Tsum _ fun l _ => T1 (fun n => m3 n k l) (e3 k l)
      (hdPPm i j k l) (hdPP i j k l))
      (Tsum _ fun k _ => T1 (fun n => m2 n k) (e2 k) (measurable_d2Phi i j k) (hd2 i j k))
  have h3 := tendsto_finsetSum Finset.univ fun i _ => c2 i
  have h4 := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => c3 i j
  simp only [Finset.sum_const_zero] at h3 h4
  have hall := ((c0.add c1).add h3).add h4
  simp only [add_zero] at hall
  unfold w12pNorm
  exact hall

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
