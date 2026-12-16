/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.SmoothCompComplexT
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.ChainRule

/-!
# Time-dependent change of the space variables in `W^{1,2}_p`

Time-dependent change of variables. Let `IsC11Family Φ DΦ Φt K L M H` (`Φ(t, ·)` `C^{1,1}` and
antilipschitz uniformly in `t`, `Φ` Lipschitz in `t` with a.e. time derivative `Φt`),
`Ψ(t, x) = (t, Φ(t, x))`, `Ω` measurable, `u ∈ W^{1,2}_p(Ω)` with `C_c²` approximants
(`HasSmoothW12pApprox`). Then `u ∘ Ψ ∈ W^{1,2}_p(Ψ⁻¹Ω)` (`IsW12pSobolev.comp_timeMap`) with

* `∂_t(u ∘ Ψ) = (∂_t u) ∘ Ψ + Σ_k (D_k u ∘ Ψ) ∂_tΦ^k` (the drift term),
* `D_i(u ∘ Ψ) = Σ_k (D_k u ∘ Ψ) D_iΦ^k`,
* `D_jD_i(u ∘ Ψ) = Σ_{k,l} (D_lD_k u ∘ Ψ) D_iΦ^k D_jΦ^l + Σ_k (D_k u ∘ Ψ) D_jD_iΦ^k`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

theorem measurable_d2PhiT {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ DΦ Φt K L M H) (i j k : Fin d) :
    Measurable fun z : ℝ × (Fin d → ℝ) => d2PhiT DΦ i j k z := by
  have hA : Measurable fun z : ℝ × (Fin d → ℝ) => fderiv ℝ (DΦ z.1) z.2 :=
    measurable_fderiv_with_param ℝ (f := DΦ) hfam.continuous_deriv
  have e1 : Continuous fun A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) =>
      A (Pi.single j 1) (Pi.single i 1) k :=
    (continuous_apply k).comp
      ((continuous_id.clm_apply continuous_const).clm_apply continuous_const)
  exact e1.measurable.comp hA

/-- `‖(f ∘ Ψ) c‖_{L_p(Ψ⁻¹Ω)} ≤ B L^{d/p} ‖f‖_{L_p(Ω)}` for `|c| ≤ B`. -/
theorem eLpNorm_comp_mul_leT {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ DΦ Φt K L M H) {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω)
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : ℝ × (Fin d → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) {c : ℝ × (Fin d → ℝ) → ℝ}
    (hc : Measurable c) {B : ℝ≥0} (hcB : ∀ z, |c z| ≤ B) :
    eLpNorm (fun z => f (timeMap Φ z) * c z) p (volume.restrict (timeMap Φ ⁻¹' Ω)) ≤
      B * (((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal * eLpNorm f p (volume.restrict Ω)) := by
  have hfm := hfam.aestronglyMeasurable_comp hΩ hf
  have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := B)
    (g := fun z => f (timeMap Φ z))
    (hfm.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hc.aestronglyMeasurable))
    (Eventually.of_forall fun z => by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, Pi.mul_apply, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hcB z) (norm_nonneg _)) p
  refine h.trans ?_
  rw [ENNReal.smul_def, smul_eq_mul]
  gcongr
  exact hfam.eLpNorm_comp_le hΩ hp hf

theorem chainDXT_sub (a b : Fin d → ℝ × (Fin d → ℝ) → ℂ) (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i : Fin d) :
    (chainDXT a Φ DΦ - chainDXT b Φ DΦ) i =
      ∑ k, fun z => (a k - b k) (timeMap Φ z) * dPhiT DΦ i k z := by
  funext z
  simp only [Pi.sub_apply, chainDXT, Finset.sum_apply, ← Finset.sum_sub_distrib, sub_mul]

theorem chainDXXT_sub (a b : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (aa bb : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i j : Fin d) :
    (chainDXXT a aa Φ DΦ - chainDXXT b bb Φ DΦ) i j =
      (∑ k, ∑ l, fun z => (aa k l - bb k l) (timeMap Φ z) *
        (dPhiT DΦ i k z * dPhiT DΦ j l z : ℝ)) +
      ∑ k, fun z => (a k - b k) (timeMap Φ z) * d2PhiT DΦ i j k z := by
  funext z
  simp only [Pi.sub_apply, Pi.add_apply, chainDXXT, Finset.sum_apply, sub_mul,
    Finset.sum_sub_distrib]
  ring

/-- **Time-dependent change of the space variables in `W^{1,2}_p`.** -/
theorem IsW12pSobolev.comp_timeMap {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) (happ : HasSmoothW12pApprox p Ω u ut ux uxx)
    {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ DΦ Φt K L M H) :
    IsW12pSobolev p (timeMap Φ ⁻¹' Ω) (fun z => u (timeMap Φ z)) (chainDTT ut ux Φ Φt)
      (chainDXT ux Φ DΦ) (chainDXXT ux uxx Φ DΦ) := by
  obtain ⟨φ, hφ, hlim⟩ := happ
  choose hφ2 R hR using hφ
  have hM := hfam.norm_deriv_le
  have hDΦ := hfam.lipschitz_deriv
  have hn := fun n => isW12pSobolev_comp_timeMap_complex hp1 hp (timeMap Φ ⁻¹' Ω) (hφ2 n)
    (hR n) hfam
  obtain ⟨hu1, hu2, hu3, hu4, -⟩ := hu
  set M' : ℝ≥0 := M.toNNReal
  have hdP : ∀ i k z, |dPhiT DΦ i k (z : ℝ × (Fin d → ℝ))| ≤ M' := fun i k z =>
    (abs_dPhi_le (hM z.1) i k z.2).trans (Real.le_coe_toNNReal M)
  have hdPP : ∀ i j k l z, |dPhiT DΦ i k (z : ℝ × (Fin d → ℝ)) * dPhiT DΦ j l z| ≤
      (M' * M' : ℝ≥0) := fun i j k l z => by
    rw [abs_mul, NNReal.coe_mul]
    exact mul_le_mul (hdP i k z) (hdP j l z) (abs_nonneg _) M'.coe_nonneg
  have hd2 : ∀ i j k z, |d2PhiT DΦ i j k (z : ℝ × (Fin d → ℝ))| ≤ K := fun i j k z =>
    abs_d2Phi_le (hDΦ z.1) i j k z.2
  have hdPm : ∀ i k, Measurable fun z : ℝ × (Fin d → ℝ) => dPhiT DΦ i k z := fun i k =>
    ((continuous_apply k).comp (hfam.continuous_deriv.clm_apply continuous_const)).measurable
  have hdPPm : ∀ i j k l, Measurable fun z : ℝ × (Fin d → ℝ) =>
      dPhiT DΦ i k z * dPhiT DΦ j l z := fun i j k l => (hdPm i k).mul (hdPm j l)
  have hd2m : ∀ i j k, Measurable fun z : ℝ × (Fin d → ℝ) => d2PhiT DΦ i j k z :=
    fun i j k => measurable_d2PhiT hfam i j k
  set H' : ℝ≥0 := H.toNNReal
  have hTB : ∀ k z, |Φt (z : ℝ × (Fin d → ℝ)).1 z.2 k| ≤ H' := fun k z =>
    ((norm_le_pi_norm _ k).trans (hfam.norm_time_le _ _)).trans (Real.le_coe_toNNReal H)
  have hTm : ∀ k, Measurable fun z : ℝ × (Fin d → ℝ) => Φt z.1 z.2 k := fun k =>
    (measurable_pi_apply k).comp hfam.measurable_time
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
  set μ' := volume.restrict (timeMap Φ ⁻¹' Ω)
  set C : ℝ≥0∞ := ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top)
  -- limits of compositions
  have T0 : ∀ {f : ℕ → ℝ × (Fin d → ℝ) → ℂ},
      (∀ n, AEStronglyMeasurable (f n) (volume.restrict Ω)) →
      Tendsto (fun n => eLpNorm (f n) p (volume.restrict Ω)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun z => f n (timeMap Φ z)) p μ') atTop (𝓝 0) := by
    intro f hf hl
    have h := ENNReal.Tendsto.const_mul hl (Or.inr hC)
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => hfam.eLpNorm_comp_le hΩ hp (hf n)
  have T1 : ∀ {f : ℕ → ℝ × (Fin d → ℝ) → ℂ},
      (∀ n, AEStronglyMeasurable (f n) (volume.restrict Ω)) →
      Tendsto (fun n => eLpNorm (f n) p (volume.restrict Ω)) atTop (𝓝 0) →
      ∀ {c : ℝ × (Fin d → ℝ) → ℝ} {B : ℝ≥0}, Measurable c → (∀ z, |c z| ≤ B) →
      Tendsto (fun n => eLpNorm (fun z => f n (timeMap Φ z) * c z) p μ') atTop (𝓝 0) := by
    intro f hf hl c B hc hcB
    have h := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hl (Or.inr hC))
      (Or.inr (ENNReal.coe_ne_top (r := B)))
    rw [mul_zero, mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => eLpNorm_comp_mul_leT hfam hΩ hp (hf n) hc hcB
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
  have hux : ∀ k, MemLp (fun z => ux k (timeMap Φ z)) p μ' := fun k =>
    hfam.memLp_comp hΩ hp (hu3 k)
  have huxx : ∀ k l, MemLp (fun z => uxx k l (timeMap Φ z)) p μ' := fun k l =>
    hfam.memLp_comp hΩ hp (hu4 k l)
  have eT : ∀ (a : ℝ × (Fin d → ℝ) → ℂ) (b : Fin d → ℝ × (Fin d → ℝ) → ℂ),
      chainDTT a b Φ Φt = (fun z => a (timeMap Φ z)) +
        ∑ k, fun z => b k (timeMap Φ z) * Φt z.1 z.2 k := fun a b => by
    funext z; simp [chainDTT, Finset.sum_apply]
  have eX : ∀ (a : Fin d → ℝ × (Fin d → ℝ) → ℂ) i, chainDXT a Φ DΦ i =
      ∑ k, fun z => a k (timeMap Φ z) * dPhiT DΦ i k z := fun a i => by
    funext z; simp [chainDXT, Finset.sum_apply]
  have eXX : ∀ (a : Fin d → ℝ × (Fin d → ℝ) → ℂ) aa i j, chainDXXT a aa Φ DΦ i j =
      (∑ k, ∑ l, fun z => aa k l (timeMap Φ z) *
        (dPhiT DΦ i k z * dPhiT DΦ j l z : ℝ)) +
      ∑ k, fun z => a k (timeMap Φ z) * d2PhiT DΦ i j k z := fun a aa i j => by
    funext z; simp [chainDXXT, Finset.sum_apply]
  refine IsW12pSobolev.of_tendsto_p hp1 hp hn (hfam.memLp_comp hΩ hp hu1) ?_
    (fun i => ?_) (fun i j => ?_) ?_
  · rw [eT]
    exact (hfam.memLp_comp hΩ hp hu2).add (memSum _ _ fun k _ => memLp_mul_ofReal (hux k)
      (hTm k).aestronglyMeasurable (Eventually.of_forall (hTB k)))
  · rw [eX]
    exact memSum _ _ fun k _ => memLp_mul_ofReal (hux k) (hdPm i k).aestronglyMeasurable
      (Eventually.of_forall (hdP i k))
  · rw [eXX]
    refine (memSum _ _ fun k _ => memSum _ _ fun l _ => memLp_mul_ofReal (huxx k l)
      (hdPPm i j k l).aestronglyMeasurable (Eventually.of_forall (hdPP i j k l))).add
      (memSum _ _ fun k _ => memLp_mul_ofReal (hux k)
        (hd2m i j k).aestronglyMeasurable (Eventually.of_forall (hd2 i j k)))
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
  have c1 : Tendsto (fun n => eLpNorm (chainDTT (cDT (φ n)) (cDX (φ n)) Φ Φt -
      chainDTT ut ux Φ Φt) p μ') atTop (𝓝 0) := by
    have e : ∀ n, chainDTT (cDT (φ n)) (cDX (φ n)) Φ Φt - chainDTT ut ux Φ Φt =
        (fun z => (cDT (φ n) - ut) (timeMap Φ z)) +
          ∑ k, fun z => (cDX (φ n) k - ux k) (timeMap Φ z) * Φt z.1 z.2 k := fun n => by
      funext z
      simp only [Pi.sub_apply, Pi.add_apply, chainDTT, Finset.sum_apply, sub_mul,
        Finset.sum_sub_distrib]
      ring
    simp_rw [e]
    exact Tadd (T0 m1 e1) (Tsum _ fun k _ => T1 (fun n => m2 n k) (e2 k) (hTm k) (hTB k))
  have c2 : ∀ i, Tendsto (fun n => eLpNorm ((chainDXT (cDX (φ n)) Φ DΦ -
      chainDXT ux Φ DΦ) i) p μ') atTop (𝓝 0) := fun i => by
    simp_rw [chainDXT_sub]
    exact Tsum _ fun k _ => T1 (fun n => m2 n k) (e2 k) (hdPm i k) (hdP i k)
  have c3 : ∀ i j, Tendsto (fun n => eLpNorm ((chainDXXT (cDX (φ n)) (cDXX (φ n)) Φ DΦ -
      chainDXXT ux uxx Φ DΦ) i j) p μ') atTop (𝓝 0) := fun i j => by
    simp_rw [chainDXXT_sub]
    exact Tadd (Tsum _ fun k _ => Tsum _ fun l _ => T1 (fun n => m3 n k l) (e3 k l)
      (hdPPm i j k l) (hdPP i j k l))
      (Tsum _ fun k _ => T1 (fun n => m2 n k) (e2 k) (hd2m i j k) (hd2 i j k))
  have h3 := tendsto_finsetSum Finset.univ fun i _ => c2 i
  have h4 := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => c3 i j
  simp only [Finset.sum_const_zero] at h3 h4
  have hall := ((c0.add c1).add h3).add h4
  simp only [add_zero] at hall
  unfold w12pNorm
  exact hall

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
